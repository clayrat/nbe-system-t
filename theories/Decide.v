(** * Deciding definitional equality (plan.md M6, packaging)

    The payoff of putting soundness and completeness together: definitional
    equality *is* equality of normal forms. Since [norm t] is a concrete,
    finite [nf Γ T] (computed with no proofs — [Compute norm t] runs), this
    turns the undecidable-looking judgment [Γ ⊢ t = t'] into a check on two
    normal forms.

      soundness    : Γ ⊢ nf_emb (norm t) = t
      completeness : Γ ⊢ t = t' -> norm t = norm t'

    give the two directions below.

    The full decision procedure [defeq_dec] closes the loop: EqDec.v supplies
    decidable equality on [nf] (the intrinsically-typed dependent decidable
    equality that plain [decide equality] cannot produce), and composing it
    with [defeq_iff_norm] decides the judgment outright. Its decision path is
    [norm] plus a boolean comparison of normal forms, so it *computes*: the
    examples below are discharged by [reflexivity]. *)

From Stdlib Require Import List.
Import ListNotations.
From NbE Require Import Syntax OPE NormalForms EqDec Model DefEq Soundness Completeness.
Open Scope ty_scope.

Theorem defeq_iff_norm : forall {Γ T} (t t' : tm Γ T),
    defeq Γ T t t' <-> norm t = norm t'.
Proof.
  intros Γ T t t'. split; [ apply completeness | ].
  intros Heq.
  assert (Hs : defeq Γ T t (nf_emb (norm t'))).
  { rewrite <- Heq. apply deq_sym. apply (soundness t). }
  eapply deq_trans; [ exact Hs | apply (soundness t') ].
Qed.

(** A couple of worked checks (compare with Tests.v). [2+2] and [4] are
    definitionally equal iff they normalize to the same thing — and they do. *)
Example decide_2_2 :
  defeq [] tN (tadd (numeral 2) (numeral 2)) (numeral 4).
Proof. apply defeq_iff_norm. reflexivity. Qed.

Example decide_eta :
  defeq [tN ⇒ tN] (tN ⇒ tN)
    (tlam (tapp (tvar (vs vz)) (tvar vz))) (tvar vz).
Proof. apply defeq_iff_norm. reflexivity. Qed.

(** Surjective pairing, decided by normalization. *)
Example decide_pair_eta :
  defeq [tN × tN] (tN × tN)
    (tpair (tfst (tvar vz)) (tsnd (tvar vz))) (tvar vz).
Proof. apply defeq_iff_norm. reflexivity. Qed.

Example decide_unit :
  defeq [] tUnit tunit tunit.
Proof. apply defeq_iff_norm. reflexivity. Qed.

(** Intensional Unit has no η-law: an open Unit variable is not definitionally
    equal to [tt]. *)
Example unit_no_eta :
  ~ defeq [tUnit] tUnit (tvar vz) tunit.
Proof.
  intro H. apply completeness in H. discriminate H.
Qed.

Example decide_if_true :
  defeq [] tN (tif ttrue (numeral 1) (numeral 2)) (numeral 1).
Proof. apply defeq_iff_norm. reflexivity. Qed.

Example bool_no_eta :
  ~ defeq [tBool] tBool (tvar vz) ttrue.
Proof.
  intro H. apply completeness in H. discriminate H.
Qed.

(** The sharper no-η witness: intensional Bool does not validate
    [if b then true else false = b] — the left side normalizes to a neutral
    [nif] and the right to a bare neutral variable. *)
Example bool_no_eta' :
  ~ defeq [tBool] tBool (tif (tvar vz) ttrue tfalse) (tvar vz).
Proof.
  intro H. apply completeness in H. discriminate H.
Qed.

(** ** The decision procedure

    Normalize both sides, compare the normal forms with [nf_eq_dec] (EqDec.v),
    and transport the verdict through [defeq_iff_norm]. Everything on the
    decision path — [norm], [nf_eqb], the [sumbool] dispatch — is a transparent
    program, so the decider runs inside Coq. *)
Definition defeq_dec {Γ T} (t t' : tm Γ T) :
    { defeq Γ T t t' } + { ~ defeq Γ T t t' }.
Proof.
  destruct (nf_eq_dec (norm t) (norm t')) as [ e | ne ].
  - left. apply defeq_iff_norm. exact e.
  - right. intro H. exact (ne (completeness t t' H)).
Defined.

(** The decider computes: kernel reduction alone reaches the verdict. *)
Example defeq_dec_runs_yes :
  (if defeq_dec (tadd (numeral 2) (numeral 2) : tm [] tN) (numeral 4)
   then true else false) = true.
Proof. reflexivity. Qed.

Example defeq_dec_runs_no :
  (if defeq_dec (tvar vz : tm [tBool] tBool) ttrue
   then true else false) = false.
Proof. reflexivity. Qed.

(** An η-instance decided positively at higher type, where the two sides are
    syntactically very different terms. *)
Example defeq_dec_runs_eta :
  (if defeq_dec (tlam (tapp (tvar (vs vz)) (tvar vz)) : tm [tN ⇒ tN] (tN ⇒ tN))
                (tvar vz)
   then true else false) = true.
Proof. reflexivity. Qed.
