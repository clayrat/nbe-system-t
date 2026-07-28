(** * The Kripke model and the normalizer (Abel Ch. 2, §2.3 and §2.5)

    This is Abel's §2.5 NbE algorithm with liftable terms replaced by a
    Kripke/presheaf model over OPEs. The one idea that drives everything:

      a semantic function at [Γ] is not a single function, but a *family* of
      functions, one for every context [Δ] reachable from [Γ] by an embedding
      [ope Δ Γ].

    Because a semantic value already knows how to travel to bigger contexts,
    reflection and reification never need Abel's freshness gymnastics: the fresh
    variable in [reify] at function type is literally [vz] in the context
    extended by [wk] (contrast Abel §2.4–2.5, where a fresh name must be invented
    and the whole liftable-term / [⊥] apparatus exists to make that safe). There
    is no [⊥] and no junk clause [↓Nat(û)(Γ) = zero] anywhere below.

    Order of definitions follows plan.md M2. *)

From Stdlib Require Import List.
Import ListNotations.
From NbE Require Import Syntax OPE NormalForms.

Open Scope ty_scope.

(** ** The type interpretation, by recursion on the type

    [sem T Γ] is Abel's [[[T]]] refined to "at context [Γ]". Every base type is
    interpreted directly by its normal forms; at function type it is a Kripke
    function — quantifying over all extensions [Δ] of [Γ]. This is a [Fixpoint]
    returning [Type], not an inductive; see plan.md pitfall (a) about universes
    (we keep [Type]). *)

Fixpoint sem (T : ty) (Γ : cxt) : Type :=
  match T with
  | tbase b => nf Γ (tbase b)
  | A ⇒ B  => forall Δ, ope Δ Γ -> sem A Δ -> sem B Δ
  | A × B  => (sem A Γ * sem B Γ)%type
  end.

(** ** Renaming of semantic values along OPEs

    This is what makes each [sem T] a presheaf. At base type this is [nf_ren];
    at function type we simply *precompose* the stored OPE with the incoming one
    — a Kripke function already carries its own renaming, so transporting it is
    composition, not a traversal. At product type it is componentwise (the
    product of presheaves is pointwise), the one case where [sem_ren] recurses
    on itself. *)

Fixpoint sem_ren (T : ty) {Δ Γ} (o : ope Δ Γ) : sem T Γ -> sem T Δ :=
  match T return sem T Γ -> sem T Δ with
  | tbase _ => nf_ren o
  | A ⇒ B  => fun f => fun Δ' (o' : ope Δ' Δ) a => f Δ' (ope_comp o' o) a
  | A × B  => fun p => (sem_ren A o (fst p), sem_ren B o (snd p))
  end.

(** ** Reflection and reification (Abel §2.3, the [↑]/[↓] pair)

    Defined by mutual recursion on the *type* (plan.md pitfall (b): the type must
    be the decreasing argument of both, and Coq checks this syntactically — hence
    the [{struct T}] on each and the calls on the subterms [S] / [T0]).

      - [reflect] maps a neutral [u : ne Γ T] to a semantic value. At a base
        type it is the normal form [nne u]; at [S ⇒ T0] it becomes the Kripke
        function that, given an argument, reifies it and blocks [u] on it —
        Abel's [↑^{S→T}(u)(a) = ↑^T(u (↓^S a))].
      - [reify] maps a semantic value to a normal form. At a base type it is the
        identity; at [S ⇒ T0] it goes under a binder — and here is the payoff:
        the fresh argument is [reflect S (nvar vz)] in the context [S :: Γ]
        reached by [wk]. No freshness side condition, no liftable variable. *)

Fixpoint reflect (T : ty) {Γ} (u : ne Γ T) {struct T} : sem T Γ :=
  match T as T0 return ne Γ T0 -> sem T0 Γ with
  | tbase _ => fun u => nne u
  | A ⇒ B  => fun u => fun Δ (o : ope Δ Γ) a =>
                reflect B (napp (ne_ren o u) (reify A a))
  | A × B  => fun u => (reflect A (nfst u), reflect B (nsnd u))
  end u

with reify (T : ty) {Γ} (v : sem T Γ) {struct T} : nf Γ T :=
  match T as T0 return sem T0 Γ -> nf Γ T0 with
  | tbase _ => fun v => v
  | A ⇒ B  => fun v => nlam (reify B (v (A :: Γ) wk (reflect A (nvar vz))))
  | A × B  => fun v => npair (reify A (fst v)) (reify B (snd v))
  end v.

(** ** Environments

    [Env Δ Γ] valuates the variables of [Γ] by semantic values in [Δ]
    (plan.md §4: environments as functions, not heterogeneous lists — extension
    and lookup are then trivial). *)

Definition Env (Δ Γ : cxt) : Type := forall T, var Γ T -> sem T Δ.

(** Pointwise renaming, and extension by one value (the [tlam] case of [eval]
    builds exactly [env_ext (env_ren o ρ) a]). *)
Definition env_ren {Δ' Δ Γ} (o : ope Δ' Δ) (ρ : Env Δ Γ) : Env Δ' Γ :=
  fun T x => sem_ren T o (ρ T x).

Definition env_ext {Δ Γ S} (ρ : Env Δ Γ) (a : sem S Δ) : Env Δ (S :: Γ) :=
  fun T x =>
    match x in var G T'
          return sem (hd S G) Δ -> Env Δ (tl G) -> sem T' Δ with
    | vz   => fun a _ => a
    | vs y => fun _ ρ' => ρ' _ y
    end a ρ.

(** ** The semantic recursor (Abel §2.5's updated [rec])

    Structural recursion on the natural normal form. The [nne] case is where the
    algorithm "produces the code of the recursive function" (§2.3): it reifies
    [z] and [s] and reflects a neutral [nrec], with no [⊥] plumbing. In the
    [nsuc] case, applying the step function [s] to the predecessor and the
    recursive result uses identity OPEs (plan.md: "Mind the identity OPEs when
    applying [s]").

    Matching a [nf Γ tN] must invert the type index, and this definition is in
    the *computational path* of [norm], so we cannot afford an inversion tactic
    that might smuggle in an axiom ([dependent destruction] gives no guarantee)
    or an opaque generated term. Instead, the same trivial-motive trick as
    [nf_nat_ind] (NormalForms.v), at the definition level: the motive is
    meaningful at [tN] and trivially [unit] elsewhere, so plain structural
    recursion on every [nf] supplies exactly the three reachable Nat cases, and
    the whole thing is a transparent, manifestly axiom-free [Fixpoint] that
    reduces by ordinary ι/β. [z] and [s] sit to the right of the motive (rather
    than as parameters) so the [nsuc] recursive call can re-supply them at the
    (unchanged) context of the subterm. *)

Definition semrec_motive (T U : ty) (G : cxt) : Type :=
  match U with
  | tbase bNat => sem T G -> sem (tN ⇒ T ⇒ T) G -> sem T G
  | _ => unit
  end.

Fixpoint semrec_internal {T Γ U} (n : nf Γ U) {struct n} : semrec_motive T U Γ :=
  match n in nf G U0 return semrec_motive T U0 G with
  | nzero => fun z _ => z
  | @nsuc G n' => fun z s => s G ope_id n' G ope_id (semrec_internal n' z s)
  | nunit => tt
  | ntrue => tt
  | nfalse => tt
  | @nne G b u =>
      (match b as b0 return ne G (tbase b0) -> semrec_motive T (tbase b0) G with
       | bNat  => fun u0 z s =>
           reflect T (nrec (reify T z) (reify (tN ⇒ T ⇒ T) s) u0)
       | _ => fun _ => tt
       end) u
  | nlam _ => tt
  | npair _ _ => tt
  end.

Definition semrec {T Γ} (z : sem T Γ) (s : sem (tN ⇒ T ⇒ T) Γ)
                  (n : nf Γ tN) : sem T Γ :=
  semrec_internal n z s.

(** ** Semantic Bool elimination

    Like [semrec_internal], this is a transparent indexed traversal with a
    meaningful motive only at Bool. A known constructor selects its branch; a
    neutral condition produces a neutral [nif] carrying reified branches. *)
Definition semif_motive (T U : ty) (G : cxt) : Type :=
  match U with
  | tbase bBool => sem T G -> sem T G -> sem T G
  | _ => unit
  end.

Definition semif_internal {T Γ U} (c : nf Γ U) : semif_motive T U Γ :=
  match c in nf G U0 return semif_motive T U0 G with
  | nzero => tt
  | nsuc _ => tt
  | nunit => tt
  | ntrue => fun vt _ => vt
  | nfalse => fun _ vf => vf
  | @nne G b u =>
      (match b as b0 return ne G (tbase b0) -> semif_motive T (tbase b0) G with
       | bBool => fun u0 vt vf =>
           reflect T (nif (reify T vt) (reify T vf) u0)
       | _ => fun _ => tt
       end) u
  | nlam _ => tt
  | npair _ _ => tt
  end.

Definition semif {T Γ} (c : nf Γ tBool) (vt vf : sem T Γ) : sem T Γ :=
  semif_internal c vt vf.

(** ** Evaluation (Abel §2.1's [[[t]]ρ], now producing NbE values)

    Structural recursion on the term. The [tlam] case is the one that beginners
    get wrong by capturing a stale environment (plan.md risk #3); the fix is to
    *rename* the captured environment to the use-site context with [env_ren o]
    before extending it. The convoy [match t in tm G T0 return Env Δ G -> ...]
    is needed because matching [t] refines [Γ], which appears in [ρ]'s type. *)

Fixpoint eval {Γ T Δ} (t : tm Γ T) (ρ : Env Δ Γ) {struct t} : sem T Δ :=
  match t in tm G T0 return Env Δ G -> sem T0 Δ with
  | tzero      => fun _ => nzero
  | tsuc t'    => fun ρ => nsuc (eval t' ρ)
  | trec z s n => fun ρ => semrec (eval z ρ) (eval s ρ) (eval n ρ)
  | tunit      => fun _ => nunit
  | ttrue      => fun _ => ntrue
  | tfalse     => fun _ => nfalse
  | tif c t f  => fun ρ => semif (eval c ρ) (eval t ρ) (eval f ρ)
  | tvar x     => fun ρ => ρ _ x
  | tlam t'    => fun ρ => fun Δ' o a => eval t' (env_ext (env_ren o ρ) a)
  | tapp r u   => fun ρ => (eval r ρ) Δ ope_id (eval u ρ)
  | tpair a b  => fun ρ => (eval a ρ, eval b ρ)
  | tfst t'    => fun ρ => fst (eval t' ρ)
  | tsnd t'    => fun ρ => snd (eval t' ρ)
  end ρ.

(** ** The normalizer

    The reflected identity environment sends each variable to the reflection of
    itself as a neutral (Abel's [↑^Γ]); normalizing is then "evaluate in it, then
    reify". Note the deliverable in plan.md calls this [nf]; that name is taken
    by the normal-form type (NormalForms.v), so the function is [norm]. It is
    total and proof-free — [Compute norm t] runs. *)

Definition env_id {Γ} : Env Γ Γ := fun T x => reflect T (nvar x).

Definition norm {Γ T} (t : tm Γ T) : nf Γ T := reify T (eval t env_id).
