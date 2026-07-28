(** * Decidable equality for normal forms (the Decide.v stretch goal)

    [nf_eq_dec : {v = v'} + {v <> v'}] for [v v' : nf Γ T], the missing piece
    between [defeq_iff_norm] and an actual decision procedure for definitional
    equality. Plain [decide equality] fails on the indexed families, and the
    obstruction named in Decide.v is real: at [napp] (and [nfst]/[nsnd]) a
    subterm's type is existential — not determined by the result type — so it
    must be compared explicitly with [ty_eq_dec] before the subterms can even
    be compared at a common type.

    The development stays axiom-free by the same discipline as the rest of the
    repo, split into a shape/proof phase so that no dependent inversion is ever
    needed:

    1. A *fully heterogeneous* boolean comparison ([var_eqb], [nf_eqb]/[ne_eqb])
       that just walks the shapes. Because both arguments have free indices,
       these are ordinary [Fixpoint]s — no index to invert. [ty_beq] is inserted
       exactly at the three existential-type sites.
    2. Reflexivity ([nf_eqb v v = true]) by the stock mutual induction.
    3. Soundness, stated with the index equations as *plain premises* and
       sigma-type ([existT]) conclusions, so that induction on one argument and
       [destruct] on the other never meets a non-variable index: the premises
       are inverted by ordinary [injection]/[subst], and payload equalities are
       recovered from the sigma equalities with [inj_pair2_eq_dec] over the
       decidable [ty]/[cxt * ty] — a theorem, not an axiom (the same
       decidability-buys-UIP currency as [ope_cons_case]).

    The decision path of [nf_eq_dec] is just [nf_eqb] plus a [sumbool] wrapper,
    so it computes; the opaque soundness proofs ride inside the [left]/[right]
    payloads where they cannot block reduction. [Decide.v] builds [defeq_dec]
    on top. *)

From Stdlib Require Import List Eqdep_dec.
Import ListNotations.
From NbE Require Import Syntax OPE NormalForms.

Open Scope ty_scope.

(** ** Heterogeneous shape comparison *)

Definition ty_beq (X Y : ty) : bool := if ty_eq_dec X Y then true else false.

Lemma ty_beq_sound : forall X Y, ty_beq X Y = true -> X = Y.
Proof. intros X Y; unfold ty_beq; destruct (ty_eq_dec X Y); [ auto | discriminate ]. Qed.

Lemma ty_beq_refl : forall X, ty_beq X X = true.
Proof. intros X; unfold ty_beq; destruct (ty_eq_dec X X); [ reflexivity | contradiction ]. Qed.

Fixpoint var_eqb {Γ T Γ' T'} (x : var Γ T) (y : var Γ' T') {struct x} : bool :=
  match x, y with
  | vz, vz => true
  | vs x', vs y' => var_eqb x' y'
  | _, _ => false
  end.

(** At [napp] the domain [S], at [nfst] the discarded component [B], at [nsnd]
    the discarded component [A] are existential: they do not occur in the
    result type, so shape recursion alone would conflate e.g. two η-long
    identities at different base types. [ty_beq] pins them down. *)
Fixpoint nf_eqb {Γ T Γ' T'} (v : nf Γ T) (v' : nf Γ' T') {struct v} : bool :=
  match v, v' with
  | nzero, nzero => true
  | nsuc a, nsuc a' => nf_eqb a a'
  | nunit, nunit => true
  | ntrue, ntrue => true
  | nfalse, nfalse => true
  | nne u, nne u' => ne_eqb u u'
  | nlam b, nlam b' => nf_eqb b b'
  | npair a c, npair a' c' => nf_eqb a a' && nf_eqb c c'
  | _, _ => false
  end
with ne_eqb {Γ T Γ' T'} (u : ne Γ T) (u' : ne Γ' T') {struct u} : bool :=
  match u, u' with
  | nvar x, nvar y => var_eqb x y
  | @napp _ Sd _ f w, @napp _ Sd' _ f' w' =>
      ty_beq Sd Sd' && ne_eqb f f' && nf_eqb w w'
  | nrec z s n, nrec z' s' n' => nf_eqb z z' && nf_eqb s s' && ne_eqb n n'
  | nif a c n, nif a' c' n' => nf_eqb a a' && nf_eqb c c' && ne_eqb n n'
  | @nfst _ _ B p, @nfst _ _ B' p' => ty_beq B B' && ne_eqb p p'
  | @nsnd _ A _ p, @nsnd _ A' _ p' => ty_beq A A' && ne_eqb p p'
  | _, _ => false
  end.

(** ** Reflexivity *)

Lemma var_eqb_refl : forall {Γ T} (x : var Γ T), var_eqb x x = true.
Proof. induction x; simpl; auto. Qed.

Lemma nf_ne_eqb_refl :
  (forall Γ T (v : nf Γ T), nf_eqb v v = true) /\
  (forall Γ T (u : ne Γ T), ne_eqb u u = true).
Proof.
  apply nf_ne_mutind; intros; simpl; try reflexivity.
  - exact H.
  - exact H.
  - exact H.
  - now rewrite H, H0.
  - apply var_eqb_refl.
  - now rewrite ty_beq_refl, H, H0.
  - now rewrite H, H0, H1.
  - now rewrite H, H0, H1.
  - now rewrite ty_beq_refl, H.
  - now rewrite ty_beq_refl, H.
Qed.

Definition nf_eqb_refl {Γ T} := proj1 nf_ne_eqb_refl Γ T.

(** ** Soundness

    Stated with the index equations as *plain premises* and sigma-type
    ([existT]) conclusions, so that the equations appear nowhere else: both
    scrutinees keep variable indices at [destruct] time, every premise is
    inverted by ordinary [injection]/[subst], and the component equalities are
    recovered from the sigma equalities with [inj_pair2_eq_dec] — a theorem
    given decidable equality of the index ([ty_eq_dec]/[cxt_eq_dec]), not an
    axiom. *)

Definition cxtty_eq_dec : forall p q : cxt * ty, {p = q} + {p <> q}.
Proof. decide equality; [ apply ty_eq_dec | apply cxt_eq_dec ]. Defined.

(* Recover the payload equality from a sigma equality over a decidable index. *)
Ltac sig_inj H :=
  apply inj_pair2_eq_dec in H;
  [ subst | apply ty_eq_dec || apply cxtty_eq_dec ].

Lemma var_eqb_sound : forall {Γ T} (x : var Γ T) {Γ' T'} (y : var Γ' T'),
    Γ' = Γ -> T' = T -> var_eqb x y = true ->
    existT (fun p : cxt * ty => var (fst p) (snd p)) (Γ, T) x
    = existT (fun p : cxt * ty => var (fst p) (snd p)) (Γ', T') y.
Proof.
  induction x as [Γ0 S | Γ0 S T0 x IH];
    intros Γ' T' y eG eT Heq; destruct y as [Γ1 S1 | Γ1 S1 T1 y];
    try discriminate Heq.
  - (* vz / vz *)
    injection eG as eS eC. subst S1 Γ1. reflexivity.
  - (* vs / vs *)
    injection eG as eS eC. subst S1 Γ1 T1.
    pose proof (IH _ _ y eq_refl eq_refl Heq) as E. sig_inj E. reflexivity.
Qed.

Lemma nf_ne_eqb_sound :
  (forall Γ T (v : nf Γ T), forall T' (v' : nf Γ T'),
      T' = T -> nf_eqb v v' = true ->
      existT (nf Γ) T v = existT (nf Γ) T' v') /\
  (forall Γ T (u : ne Γ T), forall T' (u' : ne Γ T'),
      T' = T -> ne_eqb u u' = true ->
      existT (ne Γ) T u = existT (ne Γ) T' u').
Proof.
  apply nf_ne_mutind.
  - (* nzero *)
    intros Γ T' v'; destruct v'; intros e Heq; try discriminate Heq.
    reflexivity.
  - (* nsuc *)
    intros Γ a IH T' v'; destruct v'; intros e Heq; try discriminate Heq.
    simpl in Heq. pose proof (IH _ _ eq_refl Heq) as E. sig_inj E. reflexivity.
  - (* nunit *)
    intros Γ T' v'; destruct v'; intros e Heq; try discriminate Heq.
    reflexivity.
  - (* ntrue *)
    intros Γ T' v'; destruct v'; intros e Heq; try discriminate Heq.
    reflexivity.
  - (* nfalse *)
    intros Γ T' v'; destruct v'; intros e Heq; try discriminate Heq.
    reflexivity.
  - (* nne *)
    intros Γ b u IH T' v'; destruct v' as [ | | | | | Γ0 b' u' | | ];
      intros e Heq; try discriminate Heq.
    injection e as eb. subst b'. simpl in Heq.
    pose proof (IH _ _ eq_refl Heq) as E. sig_inj E. reflexivity.
  - (* nlam *)
    intros Γ S B b IH T' v'; destruct v' as [ | | | | | | Γ0 S' B' b' | ];
      intros e Heq; try discriminate Heq.
    injection e as eS eB. subst S' B'. simpl in Heq.
    pose proof (IH _ _ eq_refl Heq) as E. sig_inj E. reflexivity.
  - (* npair *)
    intros Γ A B a IHa c IHc T' v';
      destruct v' as [ | | | | | | | Γ0 A' B' a' c' ];
      intros e Heq; try discriminate Heq.
    injection e as eA eB. subst A' B'. simpl in Heq.
    apply andb_prop in Heq as [H1 H2].
    pose proof (IHa _ _ eq_refl H1) as E1. sig_inj E1.
    pose proof (IHc _ _ eq_refl H2) as E2. sig_inj E2.
    reflexivity.
  - (* nvar *)
    intros Γ T x T' u'; destruct u' as [ Γ0 T0 y | | | | | ];
      intros e Heq; try discriminate Heq.
    subst T0. simpl in Heq.
    pose proof (var_eqb_sound x _ eq_refl eq_refl Heq) as E. sig_inj E.
    reflexivity.
  - (* napp *)
    intros Γ Sd T f IHf w IHw T' u';
      destruct u' as [ | Γ0 Sd' T'0 f' w' | | | | ];
      intros e Heq; try discriminate Heq.
    subst T'0. simpl in Heq.
    apply andb_prop in Heq as [Heq Hw].
    apply andb_prop in Heq as [HS Hf].
    apply ty_beq_sound in HS. subst Sd'.
    pose proof (IHf _ _ eq_refl Hf) as Ef. sig_inj Ef.
    pose proof (IHw _ _ eq_refl Hw) as Ew. sig_inj Ew.
    reflexivity.
  - (* nrec *)
    intros Γ T z IHz s IHs n IHn T' u';
      destruct u' as [ | | Γ0 T'0 z' s' n' | | | ];
      intros e Heq; try discriminate Heq.
    subst T'0. simpl in Heq.
    apply andb_prop in Heq as [Heq Hn].
    apply andb_prop in Heq as [Hz Hs].
    pose proof (IHz _ _ eq_refl Hz) as Ez. sig_inj Ez.
    pose proof (IHs _ _ eq_refl Hs) as Es. sig_inj Es.
    pose proof (IHn _ _ eq_refl Hn) as En. sig_inj En.
    reflexivity.
  - (* nif *)
    intros Γ T a IHa c IHc n IHn T' u';
      destruct u' as [ | | | Γ0 T'0 a' c' n' | | ];
      intros e Heq; try discriminate Heq.
    subst T'0. simpl in Heq.
    apply andb_prop in Heq as [Heq Hn].
    apply andb_prop in Heq as [Ha Hc].
    pose proof (IHa _ _ eq_refl Ha) as Ea. sig_inj Ea.
    pose proof (IHc _ _ eq_refl Hc) as Ec. sig_inj Ec.
    pose proof (IHn _ _ eq_refl Hn) as En. sig_inj En.
    reflexivity.
  - (* nfst *)
    intros Γ Sd B p IHp T' u'; destruct u' as [ | | | | Γ0 Sd' B' p' | ];
      intros e Heq; try discriminate Heq.
    subst Sd'. simpl in Heq.
    apply andb_prop in Heq as [HB Hp].
    apply ty_beq_sound in HB. subst B'.
    pose proof (IHp _ _ eq_refl Hp) as E. sig_inj E. reflexivity.
  - (* nsnd *)
    intros Γ A B p IHp T' u'; destruct u' as [ | | | | | Γ0 A' B' p' ];
      intros e Heq; try discriminate Heq.
    subst B'. simpl in Heq.
    apply andb_prop in Heq as [HA Hp].
    apply ty_beq_sound in HA. subst A'.
    pose proof (IHp _ _ eq_refl Hp) as E. sig_inj E. reflexivity.
Qed.

Lemma nf_eqb_sound {Γ T} (v v' : nf Γ T) : nf_eqb v v' = true -> v = v'.
Proof.
  intros H.
  pose proof (proj1 nf_ne_eqb_sound Γ T v T v' eq_refl H) as E.
  apply inj_pair2_eq_dec in E; [ exact E | apply ty_eq_dec ].
Qed.

(** ** The decider

    The decision path is [nf_eqb] (an ordinary boolean program) plus the
    [sumbool] wrapper, so [nf_eq_dec] — and everything built from it —
    computes by [reflexivity]. The soundness/reflexivity lemmas only appear
    inside the [left]/[right] payloads. *)
Definition nf_eq_dec {Γ T} (v v' : nf Γ T) : {v = v'} + {v <> v'}.
Proof.
  destruct (nf_eqb v v') eqn:E.
  - left. exact (nf_eqb_sound v v' E).
  - right. intros He. subst v'. rewrite nf_eqb_refl in E. discriminate.
Defined.
