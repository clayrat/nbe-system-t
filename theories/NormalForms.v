(** * Normal and neutral terms (Abel Ch. 2, Fig. 2.3)

    Two mutually defined families:

      - [nf Γ T] is Abel's [Γ ⊢ v ⇐ T]: a term in normal form. At function type
        a normal form is a λ; at [N] it is [zero], a successor, or a *neutral*.
      - [ne Γ T] is Abel's [Γ ⊢ u ⇒ T]: a *blocked* term — a variable, or a
        blocked elimination of one. §2.3: "an unknown function blocks
        application, an unknown number blocks recursion", which is exactly the
        [napp] and [nrec] constructors.

    The neutral recursor [nrec] is fully applied: its scrutinee is a *neutral*
    natural, and its [z] and [s] arguments are already normal. And note [nne]
    embeds neutrals into normal forms only at a base type
    — a neutral of function (resp. product) type must still be η-expanded
    to a [nlam] (resp. [npair]), which is what makes the normal forms η-long.
    Products follow the same pattern as arrows: at product type a normal form
    is a pair, and an unknown pair blocks projection ([nfst]/[nsnd]). *)

From Stdlib Require Import List.
Import ListNotations.
From NbE Require Import Syntax OPE.

Inductive nf : cxt -> ty -> Type :=
| nzero : forall {Γ}, nf Γ tN
| nsuc  : forall {Γ}, nf Γ tN -> nf Γ tN
| nunit : forall {Γ}, nf Γ tUnit
| ntrue : forall {Γ}, nf Γ tBool
| nfalse : forall {Γ}, nf Γ tBool
| nne   : forall {Γ b}, ne Γ (tbase b) -> nf Γ (tbase b)
| nlam  : forall {Γ S T}, nf (S :: Γ) T -> nf Γ (S ⇒ T)
| npair : forall {Γ S T}, nf Γ S -> nf Γ T -> nf Γ (S × T)

with ne : cxt -> ty -> Type :=
| nvar  : forall {Γ T}, var Γ T -> ne Γ T
| napp  : forall {Γ S T}, ne Γ (S ⇒ T) -> nf Γ S -> ne Γ T
| nrec  : forall {Γ T}, nf Γ T -> nf Γ (tN ⇒ T ⇒ T) -> ne Γ tN -> ne Γ T
| nif   : forall {Γ T}, nf Γ T -> nf Γ T -> ne Γ tBool -> ne Γ T
| nfst  : forall {Γ S T}, ne Γ (S × T) -> ne Γ S
| nsnd  : forall {Γ S T}, ne Γ (S × T) -> ne Γ T.

(** ** Renaming along OPEs

    This is what makes [nf] and [ne] *presheaves* on the category of OPEs, and
    it is the operation that replaces Abel's liftable terms (§2.5): rather than
    a neutral being a function [(Γ ∈ Cxt) → Ne_Γ ⊎ {⊥}] that must cope with
    every context, a neutral lives in one context and is *transported* along an
    embedding into a bigger one. Nothing is ever undefined. *)

Fixpoint nf_ren {Δ Γ T} (o : ope Δ Γ) (v : nf Γ T) {struct v} : nf Δ T :=
  match v in nf G T' return ope Δ G -> nf Δ T' with
  | nzero    => fun _ => nzero
  | nsuc v'  => fun o => nsuc (nf_ren o v')
  | nunit    => fun _ => nunit
  | ntrue    => fun _ => ntrue
  | nfalse   => fun _ => nfalse
  | nne u    => fun o => nne (ne_ren o u)
  | nlam v'  => fun o => nlam (nf_ren (ope_keep o) v')
  | npair v1 v2 => fun o => npair (nf_ren o v1) (nf_ren o v2)
  end o

with ne_ren {Δ Γ T} (o : ope Δ Γ) (u : ne Γ T) {struct u} : ne Δ T :=
  match u in ne G T' return ope Δ G -> ne Δ T' with
  | nvar x        => fun o => nvar (var_ren o x)
  | napp u' v     => fun o => napp (ne_ren o u') (nf_ren o v)
  | nrec vz' vs' u' => fun o => nrec (nf_ren o vz') (nf_ren o vs') (ne_ren o u')
  | nif vt vf u'  => fun o => nif (nf_ren o vt) (nf_ren o vf) (ne_ren o u')
  | nfst u'       => fun o => nfst (ne_ren o u')
  | nsnd u'       => fun o => nsnd (ne_ren o u')
  end o.

(** Going under the binder in [nlam] uses [ope_keep], which is the OPE
    counterpart of "shift the free variables to make room for a new bound one" —
    compare Abel's liftable-term machinery in §2.5, which has to shift free
    variables explicitly. *)

(** ** Embedding back into terms

    Normal forms are terms; this inclusion is what lets us *state* soundness
    ([Γ ⊢ nf_emb (nf t) = t]). It is not used by the normalizer. *)

Fixpoint nf_emb {Γ T} (v : nf Γ T) {struct v} : tm Γ T :=
  match v with
  | nzero   => tzero
  | nsuc v' => tsuc (nf_emb v')
  | nunit   => tunit
  | ntrue   => ttrue
  | nfalse  => tfalse
  | nne u   => ne_emb u
  | nlam v' => tlam (nf_emb v')
  | npair v1 v2 => tpair (nf_emb v1) (nf_emb v2)
  end

with ne_emb {Γ T} (u : ne Γ T) {struct u} : tm Γ T :=
  match u with
  | nvar x          => tvar x
  | napp u' v       => tapp (ne_emb u') (nf_emb v)
  | nrec vz' vs' u' => trec (nf_emb vz') (nf_emb vs') (ne_emb u')
  | nif vt vf u'    => tif (ne_emb u') (nf_emb vt) (nf_emb vf)
  | nfst u'         => tfst (ne_emb u')
  | nsnd u'         => tsnd (ne_emb u')
  end.

(** ** Functoriality of [nf_ren]/[ne_ren]

    These make [nf]/[ne] genuine presheaves and supply the renaming
    infrastructure used by the metatheory. The combined mutual induction scheme
    is the clean way to prove a statement about both families at once. The [nlam]
    cases hold because [ope_keep] commutes with [ope_id]/[ope_comp]
    *definitionally* (that is exactly how [ope_id]/[ope_comp] are written), so no
    OPE lemma is needed there; the [nvar] cases use [var_ren_id]/[var_ren_comp]. *)

Scheme nf_mutind := Induction for nf Sort Prop
  with ne_mutind := Induction for ne Sort Prop.
Combined Scheme nf_ne_mutind from nf_mutind, ne_mutind.

(** A specialized, axiom-free induction principle for natural normal forms.
    [nf] has both its context and type as indices, so dependent induction on
    [n : nf Γ tN] otherwise tends to introduce an equality-elimination axiom.
    By defining the motive on every [nf] and making non-Nat cases trivially
    [True], ordinary structural recursion supplies exactly the three reachable
    Nat cases. *)
Fixpoint nf_nat_ind_internal
    (P : forall Γ, nf Γ tN -> Prop)
    (Hz : forall Γ, P Γ nzero)
    (Hs : forall Γ (n : nf Γ tN), P Γ n -> P Γ (nsuc n))
    (Hne : forall Γ (u : ne Γ tN), P Γ (nne u))
    {Γ U} (n : nf Γ U) {struct n} :
    match U as U0 return nf Γ U0 -> Prop with
    | tbase bNat => fun n0 => P Γ n0
    | _ => fun _ => True
    end n.
Proof.
  destruct n.
  - apply Hz.
  - apply Hs. exact (@nf_nat_ind_internal P Hz Hs Hne Γ tN n).
  - exact I.
  - exact I.
  - exact I.
  - destruct b; [ apply Hne | exact I | exact I ].
  - exact I.
  - exact I.
Defined.

Definition nf_nat_ind
    (P : forall Γ, nf Γ tN -> Prop)
    (Hz : forall Γ, P Γ nzero)
    (Hs : forall Γ (n : nf Γ tN), P Γ n -> P Γ (nsuc n))
    (Hne : forall Γ (u : ne Γ tN), P Γ (nne u))
    Γ (n : nf Γ tN) : P Γ n :=
  nf_nat_ind_internal P Hz Hs Hne n.

(** The Bool counterpart of [nf_nat_ind]. It exposes [true], [false], and a
    neutral Bool as the only possible normal forms at [tBool]. *)
Fixpoint nf_bool_ind_internal
    (P : forall Γ, nf Γ tBool -> Prop)
    (Ht : forall Γ, P Γ ntrue)
    (Hf : forall Γ, P Γ nfalse)
    (Hne : forall Γ (u : ne Γ tBool), P Γ (nne u))
    {Γ U} (n : nf Γ U) {struct n} :
    match U as U0 return nf Γ U0 -> Prop with
    | tbase bBool => fun n0 => P Γ n0
    | _ => fun _ => True
    end n.
Proof.
  destruct n.
  - exact I.
  - exact I.
  - exact I.
  - apply Ht.
  - apply Hf.
  - destruct b; [ exact I | exact I | apply Hne ].
  - exact I.
  - exact I.
Defined.

Definition nf_bool_ind
    (P : forall Γ, nf Γ tBool -> Prop)
    (Ht : forall Γ, P Γ ntrue)
    (Hf : forall Γ, P Γ nfalse)
    (Hne : forall Γ (u : ne Γ tBool), P Γ (nne u))
    Γ (n : nf Γ tBool) : P Γ n :=
  nf_bool_ind_internal P Ht Hf Hne n.

Lemma nf_ne_ren_id :
  (forall Γ T (v : nf Γ T), nf_ren ope_id v = v) /\
  (forall Γ T (u : ne Γ T), ne_ren ope_id u = u).
Proof.
  apply nf_ne_mutind; intros; simpl; try reflexivity.
  - now rewrite H.
  - now rewrite H.
  - simpl in *; now rewrite H.
  - now rewrite H, H0.
  - now rewrite var_ren_id.
  - now rewrite H, H0.
  - now rewrite H, H0, H1.
  - now rewrite H, H0, H1.
  - now rewrite H.
  - now rewrite H.
Qed.

Lemma nf_ne_ren_comp :
  (forall Γ T (v : nf Γ T) Δ Δ' (o1 : ope Δ Δ') (o2 : ope Δ' Γ),
     nf_ren (ope_comp o1 o2) v = nf_ren o1 (nf_ren o2 v)) /\
  (forall Γ T (u : ne Γ T) Δ Δ' (o1 : ope Δ Δ') (o2 : ope Δ' Γ),
     ne_ren (ope_comp o1 o2) u = ne_ren o1 (ne_ren o2 u)).
Proof.
  apply nf_ne_mutind; intros; simpl; try reflexivity.
  - now rewrite H.
  - now rewrite H.
  - rewrite <- H; reflexivity.
  - now rewrite H, H0.
  - now rewrite var_ren_comp.
  - now rewrite H, H0.
  - now rewrite H, H0, H1.
  - now rewrite H, H0, H1.
  - now rewrite H.
  - now rewrite H.
Qed.

(** Named projections, for readable [rewrite]s downstream. *)
Definition nf_ren_id {Γ T} := proj1 nf_ne_ren_id Γ T.
Definition ne_ren_id {Γ T} := proj2 nf_ne_ren_id Γ T.
Definition nf_ren_comp {Γ T} := proj1 nf_ne_ren_comp Γ T.
Definition ne_ren_comp {Γ T} := proj2 nf_ne_ren_comp Γ T.

(** (Naturality of the embeddings [nf_emb]/[ne_emb] w.r.t. renaming is proved in
    Soundness.v, where [tm_ren] is in scope — it relates [tm_ren] (Subst.v) with
    the [nf_ren] here, so it cannot live in this earlier file.) *)

(** ** Closed canonicity *)

(** Closed neutral terms are impossible because their elimination spine must
    ultimately end in a variable, while the empty context has none. *)
Lemma ne_closed_empty : forall T, ne [] T -> False.
Proof.
  assert (H : forall Γ T, ne Γ T -> Γ = [] -> False).
  { intros Γ T u; induction u as
      [ Γ T x
      | Γ S T u IH v
      | Γ T z s u IH
      | Γ T vt vf u IH
      | Γ S T u IH
      | Γ S T u IH ].
    - intros HΓ; subst Γ; inversion x.
    - exact IH.
    - exact IH.
    - exact IH.
    - exact IH.
    - exact IH. }
  intros T u; exact (H [] T u eq_refl).
Qed.

(** Every closed Boolean normal form is one of the two Boolean
    constructors. *)
Lemma nf_closed_bool : forall (n : nf [] tBool), n = ntrue \/ n = nfalse.
Proof.
  intros n.
  refine (nf_bool_ind (fun Γ n0 => Γ = [] -> n0 = ntrue \/ n0 = nfalse)
            _ _ _ [] n eq_refl).
  - intros; left; reflexivity.
  - intros; right; reflexivity.
  - intros Γ u HΓ; subst Γ; destruct (ne_closed_empty _ u).
Qed.
