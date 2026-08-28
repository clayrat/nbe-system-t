# Normalization by Evaluation for Gödel's System T, in Rocq

A small, pedagogically transparent formalization of **Normalization by
Evaluation (NbE)** for Gödel's System T — simply-typed λ-calculus with natural
numbers, intensional unit and Boolean base types, primitive recursion,
conditionals, and binary products — following the structure of Chapter 2 of
Andreas Abel's habilitation thesis *"Normalization by Evaluation: Dependent
Types and Impredicativity"*, but replacing his *liftable terms* (§2.5) with a
**Kripke/presheaf model over order-preserving embeddings (OPEs)**.

Everything is **plain Rocq** (tested with Rocq 9.1 / Coq-style) — no Equations,
MathComp, Autosubst, or any opam package. Both metatheorems are proved
**axiom-free** (no functional extensionality anywhere):

```coq
Theorem soundness    : forall Γ T (t : tm Γ T),    defeq Γ T (nf_emb (norm t)) t.
Theorem completeness : forall Γ T (t t' : tm Γ T), defeq Γ T t t' -> norm t = norm t'.
```

and their combination decides definitional equality by comparing normal forms:

```coq
Theorem defeq_iff_norm : forall Γ T (t t' : tm Γ T), defeq Γ T t t' <-> norm t = norm t'.
Definition defeq_dec : forall Γ T (t t' : tm Γ T), {defeq Γ T t t'} + {~ defeq Γ T t t'}.
```

`defeq_dec` is a genuine decision procedure: its decision path is `norm` plus a
boolean comparison of normal forms, so it runs by kernel reduction alone
(`reflexivity` discharges its test cases).

The normalizer `norm : tm Γ T -> nf Γ T` is **executable and total**, defined
with no proofs: `Compute norm t` runs, and it also extracts to runnable OCaml.

## Building

```sh
coq_makefile -f _CoqProject -o Makefile   # once
make                                       # builds everything
```

`_CoqProject` maps the `theories/` directory to the `NbE` logical prefix
(`-Q theories NbE`) and lists the files in dependency order.

## Guided tour (mapping to Abel Ch. 2)

Read the files in this order; each is a companion to a part of the chapter.

| File | Abel §  | What's in it |
|------|---------|--------------|
| `Syntax.v` | 2.1 (Fig. 2.1) | Intrinsically-typed syntax: extensible base types (`Nat`, `Unit`, `Bool`), `ty`, `cxt`, `var`, `tm`. Ill-typed terms don't exist, so there is no typing judgment. Reusable programs include `numeral`, arithmetic examples, `tdefault`, `tiszero`, and `teqb`. |
| `SetModel.v` | — | Standard set-theoretic semantics: object types as Rocq types, contexts as nested products, and the definitions-only evaluator `tmden`. |
| `OPE.v` | replaces 2.5 / 2.6's `Γ' ≤ Γ` | Order-preserving embeddings: `ope`, `ope_id`, one-binder `wk`, generic `drop_prefix`, `ope_comp`, `var_ren`; the category laws; the `ope_cons_case`/`var_cons_case` inversion principles (axiom-free via decidable equality). |
| `NormalForms.v` | 2.3 (Fig. 2.3) | Mutual `nf`/`ne` with a fully-applied neutral `nrec`; renaming `nf_ren`/`ne_ren`; embeddings `nf_emb`/`ne_emb`; closed-neutral impossibility and closed-Boolean canonicity. |
| `Model.v` | 2.3 + 2.5 | The Kripke model: base types interpreted directly as normal forms, `sem : ty -> cxt -> Type`, `reflect`/`reify`, environments, `semrec`, `eval`, and `norm`. This is Abel's §2.5 algorithm with OPEs in place of liftable terms — **no `⊥`, no junk clause**. |
| `Tests.v` | 2.2 | `Compute`-based smoke tests frozen as `reflexivity` (arithmetic, Unit, Bool conditionals, η, stuck eliminators, `K`, idempotence). |
| `Subst.v` | 2.2 | Parallel substitution `tm_ren`/`subst`/`subst1`, used **only to state** β and η. The normalizer never substitutes. Plus the renaming/substitution fusion lemmas the metatheory needs (funext-free). |
| `DefEq.v` | 2.2 (Fig. 2.2) | Definitional equality `defeq` (β, the two `rec` rules, η, congruences, equivalence), with sanity derivations. |
| `SetModelPER.v` | — | Axiom-free extensional PER for `SetModel`: evaluator respect, renaming/substitution commutation (including `drop_prefix`), semantics of equality/default programs, semantic casts/defaults, preservation under `defeq`, and PER-trivial types. |
| `Soundness.v` | 2.6 | The Kripke logical relation `LR`, the sandwich lemmas, the fundamental lemma, and `soundness`. Axiom-free. |
| `PER.v` | (see below) | The Kripke **natural PER** `SEq` used for completeness: congruence + a naturality square, PER laws, the sandwich, `semrec_SEq_ren`, and the environment relation `SEnv`. |
| `Completeness.v` | (see below) | `eval_fund` (fundamental lemma of the PER model), `eval_ren`/`eval_subst` up to `SEq`, `defeq_fund`, and `completeness`. Axiom-free. |
| `EqDec.v` | — | Decidable equality on `nf`/`ne`/`var` (intrinsically-typed, axiom-free: heterogeneous shape comparison + sigma-style soundness via `inj_pair2_eq_dec`). |
| `Decide.v` | 2.2 | `defeq_iff_norm`, the decision procedure `defeq_dec`, and worked decision examples. |

Roughly 3600 lines of Rocq across these files.

## The two design ideas worth knowing

1. **Kripke model over OPEs, not liftable terms.** A semantic function at
   context `Γ` is a *family* of functions, one for every extension `Δ` reachable
   by an embedding `ope Δ Γ`. This eliminates Abel's `⊥` cases and the junk
   clause `↓Nat(û)(Γ) = zero` entirely: every function in the development is
   total with no impossible branches, and reification at function type uses the
   fresh variable as plain `vz` in the context extended by `wk`. Abel credits
   this style to Coquand (his §2.4 survey).

2. **Completeness needs a *natural* PER, and funext does not help.** A tempting
   route is to prove completeness as a raw semantic equality using functional
   extensionality. In practice that is impossible for the naive Kripke
   exponential: the semantic substitution lemma is false as a raw equality (its
   λ-case recurses under an environment extended by an arbitrary Kripke
   argument, and arbitrariness breaks it), and functional extensionality does
   not rescue it. So the relation is unavoidable. `PER.v`'s `SEq` bakes the
   naturality *square* into the arrow clause (a countermodel in its header shows
   why congruence alone is insufficient for System T's `rec`), yielding an
   **axiom-free** completeness proof. This design also scales to dependent
   types.

## Running the normalizer as OCaml

`extraction/` extracts `norm` to OCaml and runs it on the `Tests.v` examples:

```sh
make -C extraction        # coqc-extract, dune-build, run
```

`extraction/DESIGN.md` explains why the extracted code carries `Obj.magic` and
per-node type/context indices (both intrinsic to extracting a type-directed,
intrinsically-typed normalizer), and `reference/nbe_native.ml` is a hand-written,
`Obj.magic`-free version for comparison.

## Docker development environment

You can build and run a ready-to-use containerized environment for this project:

```sh
./docker/run.sh
```

This opens a shell inside the container with the repository mounted at
`/workspace`.

To run a command directly instead of opening a shell:

```sh
./docker/run.sh make
./docker/run.sh make -C extraction
```

By default, the container runs as your current host user (`uid:gid`).  
To override it, set `DOCKER_RUN_USER`:

```sh
DOCKER_RUN_USER="0:0" ./docker/run.sh make
```

To run the full project flow in Docker (generate root makefile, build proofs,
then build/run extraction):

```sh
./docker/run-project.sh
```


