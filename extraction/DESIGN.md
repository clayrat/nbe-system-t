# Why the extracted OCaml looks the way it does

The extracted `nbe.ml` has two cosmetic warts: `Obj.magic` casts around semantic
values, and a `cxt`/`ty` field on essentially every constructor of `var`, `tm`,
`nf`, `ne`. This note records why they are there, whether they can be removed,
and the decision we took. Short version: the casts and retained indices are
independent consequences of the semantic and syntactic design. The clean,
`Obj.magic`-free hand-written version lives at `../reference/nbe_native.ml`.

## The two problems have independent root causes

They are not one issue and cannot be fixed together by any clever Coq phrasing.
One follows from the higher-order Kripke semantics; the other follows from
intrinsically typed syntax.

### 1. `Obj.magic` ⟸ the Kripke higher-order semantics

`sem` in `Model.v` is

```coq
Fixpoint sem (T : ty) (Γ : cxt) : Type :=
  match T with
  | tbase b => nf Γ (tbase b)
  | A ⇒ B  => forall Δ, ope Δ Γ -> sem A Δ -> sem B Δ
  | A × B  => sem A Γ * sem B Γ
  end.
```

The function case puts `sem` to the *left* of an arrow — a **negative
occurrence**. The native OCaml `VFun of (ctx -> ope -> value -> value)` is exactly
that non-positive type, and OCaml accepts it. Coq does not: writing the semantic
values as an honest inductive is rejected by the positivity checker.

```coq
Inductive value : cxt -> ty -> Type :=
| VBase : forall Γ b, nf Γ (tbase b) -> value Γ (tbase b)
| VFun : forall Γ A B,
    (forall Δ, ope Δ Γ -> value Δ A -> value Δ B) -> value Γ (tarr A B).
(* Error: Non strictly positive occurrence of "value" in
     (forall Δ, ope Δ Γ -> value Δ A -> value Δ B) -> value Γ (tarr A B). *)
```

So Coq *forces* `sem` to be a `Fixpoint` into `Type` (a large elimination), and a
type computed by recursion is exactly what extraction cannot render as an OCaml
type. It sets `type sem = Obj.t` and inserts `Obj.magic` where semantic values
flow. **Within a Coq implementation, no restructuring keeps the Kripke
higher-order model and removes `Obj.magic` from extraction.** The Coq-extractable
escape is to make functions *first-order data* — defunctionalize them into
**closures** (`VClos of env * tm`), which is strictly positive (Coq accepts it)
and extracts with no casts, but is a *different algorithm* (an abstract machine,
not presheaf exponentials) rather than the higher-order semantics used here.

The hand-written `reference/nbe_native.ml` takes an option unavailable inside
Coq: OCaml accepts the negative recursive variant
`VFun of (ctx -> ope -> value -> value)`. It therefore keeps the higher-order
Kripke functions and avoids `Obj.magic`; it is not defunctionalized and does not
use closures.

### Base types, Unit, and Bool

The core separates the extensible base-type universe from the arrow and product
type formers:

```coq
Inductive base := bNat | bUnit | bBool.
Inductive ty := tbase (b : base) | tarr (A B : ty) | tprod (A B : ty).
```

All base types share one semantic clause: `sem (tbase b) Γ` is
`nf Γ (tbase b)`. Reflection is therefore `nne`, reification is the identity,
and semantic renaming is `nf_ren`. The base cases of the logical relation and
natural PER are generic too. The old `SemNat`, `semnat_ren`, and `reify_nat`
layer has disappeared; Nat-specific semantics is confined to `zero`, `suc`, and
the structural recursor.

Unit adds only `tunit`/`nunit` and the corresponding traversal and evaluator
cases. Bool adds `true`/`false` and its eliminator. A conditional with an open
condition normalizes to the neutral `nif`, whose branches are already normal.
The conditional-specific evaluator and preservation lemmas are local; the
presheaf and generic base reflection/reification infrastructure is unchanged.

Both additions are intentionally **intensional**. `tt`, `true`, and `false` are
canonical, while open base variables remain neutral. There is no Unit or Bool
η-law, which keeps all base types on the same normal-form semantics instead of
introducing special quotients.

### 2. `cxt`/`ty` on every constructor ⟸ intrinsic typing

The indices come from intrinsically-typed syntax (`tm : cxt -> ty -> Type`,
`var`, `nf`, `ne`). Extraction keeps them because they are informative
`Set`-data, not `Prop` and not type schemes — the only things it erases — and it
does no forcing/redundancy analysis (Agda and Idris 2 would drop them; Coq does
not). `Extraction Implicit` cannot remove them either: the `SafeImplicits` guard
rejects it because the indices are genuinely used at run time (NbE is
type-directed; the OPE formulation recurses on contexts). See the header of
`Extract.v` for that discussion in full.

The only way to make them disappear is **extrinsic** syntax: an untyped
`tm : Type` plus a typing judgment in `Prop`, which extraction erases. That
abandons the intrinsic typing used throughout this development — and is exactly
the switch Abel makes *after* this chapter (§2.7: intrinsic typing "does not
scale... we switch to an extrinsic, terms-first style").

### Numeric contexts in the native reference

The hand-written reference takes context erasure one step further:

```ocaml
type ctx = int
type tm = ... | Trec of ty * ... | Tif of ty * ... | Tvar of ty * var
type env = ty -> var -> value
```

OPEs, weakening, evaluation, recursion, and reification use only the context
length, so threading a full `ty list` through that operational core is
unnecessary. The reflected identity environment must know the type of a free
variable in order to choose the appropriate `reflect` clause, while a stuck
recursor or conditional must know its result type. The native version therefore
keeps load-bearing annotations on `Tvar`, `Trec`, and `Tif`, and makes the
environment functional. Its public `norm` receives a context length rather than
a list of types.

This is a better fit for the purpose of `nbe_native.ml`: it exposes the data the
algorithm actually consumes and demonstrates more clearly what the dependent
indices erase to. It is not an unconditional safety improvement. The old typed
context was a single source of truth for variable types and bounded every de
Bruijn index. With numeric contexts and an unchecked extrinsic syntax:

- two occurrences of the same variable can claim different types;
- the supplied context length can disagree with the variables in the term; and
- an out-of-scope variable can reach normalization unless a separate checker
  rejects it.

Those are acceptable trade-offs for this small, reference-only implementation,
which already documents its unchecked `assert false` invariants. A reusable
implementation should add scope and type checking, or retain a typed context at
the public normalization boundary while converting it to a length inside the
semantic core.

## The design space is a 2×2

|                       | Kripke functions (`sem`)            | Closures (defunctionalized)          |
| --------------------- | ----------------------------------- | ------------------------------------ |
| **Intrinsic** (now)   | `Obj.magic` + indices ← *we are here* | no magic, still indices              |
| **Extrinsic**         | `Obj.magic`, no indices             | **no magic, no indices**             |

For implementations written in Coq and then extracted:

- Kill `Obj.magic` ⟺ defunctionalize functions (changes the *semantic model*).
- Kill carried indices ⟺ go extrinsic (changes the *syntax/typing discipline*).

The two wins are independent, each costs a specific model change, and getting
both means the bottom-right cell. Making *extraction* produce that means
reimplementing the normalizer in Coq with extrinsic terms, a `Prop` typing
relation, and a closure model — a genuinely different development from Abel
Ch. 2.

`../reference/nbe_native.ml` sits outside this Coq-extraction table. It combines
extrinsic, unchecked terms with the original higher-order Kripke semantics,
using OCaml's support for negative recursive variants directly.

## Why it is not worth it here

The cost is not just rewriting `Model.v`. The logical relation, sandwich lemmas,
and fundamental lemmas are defined by recursion on the intrinsic `sem` and over
intrinsically typed terms. Going extrinsic + closures redoes every one of those
proofs against the new model, now also carrying well-typedness side conditions
that intrinsic typing gives for free. That trades pedagogical clarity and
fidelity to Abel for extraction quality, and requires rebuilding most of the
metatheory.

## Decision

Keep the Coq development as-is. The extracted `nbe.ml` is a *demonstration that
the verified code runs*, not a shipping artifact; its `Obj.magic`/index noise is
cosmetic and correct. Anyone wanting idiomatic, cast-free OCaml should read (or
run) `../reference/nbe_native.ml` instead.

If clean extraction ever becomes a primary goal, the sensible middle option is
the **intrinsic + closures** cell (top-right): it removes `Obj.magic` for a
moderate `Model.v` rewrite, keeps the indices, and — crucially — keeps intrinsic
typing so the existing proof architecture survives largely intact. Full
extrinsic + closures is warranted only if extraction quality outranks fidelity to
the chapter.
