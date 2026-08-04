(* Hand-written, Obj.magic-free NbE for System T — REFERENCE ONLY.

   This is the answer to "how would one write the [sem] part in OCaml without the
   Obj.magic hack?" (contrast the extracted extraction/nbe.ml).

   The hack exists because Coq's [sem : ty -> cxt -> Type] is a *type computed by
   recursion on the type expression* — [sem (tbase b) Γ] is [nf Γ (tbase b)],
   [sem (A⇒B) Γ] is a Kripke function type — and OCaml has no type-level
   computation, so extraction collapses the whole family to [Obj.t] and casts.

   The native fix: stop treating [sem] as a computed type and make it one ordinary
   variant with a constructor per *shape* of type:

       VBase for values at base type      (was [sem (tbase b) Γ])
       VFun  for values at function type  (was [sem (A⇒B) Γ])
       VPair for values at product type   (was [sem (A×B) Γ])

   No type index to erase-and-recover, so no [Obj.magic]. The price is visible
   below as the [assert false] branches: facts the Coq dependent type proved
   statically ("a value at type [A⇒B] is a function", "a [keep] OPE never meets a
   [nil] one") become run-time invariants OCaml cannot check, so the "impossible"
   match arms must be written out. That trade — no casts, but manual dead
   branches — is the whole story. Everything else mirrors theories/Model.v.

   Note what run-time data survives and what does not. Contexts are just natural
   number lengths, which is all [ope_id]/[wk] use. Types survive at [Trec] and
   [Tif] (their result types are needed when elimination gets stuck), at [Tvar]
   (so the identity environment can reflect a free variable at the right type
   without retaining a typed context), and in [reify]/[reflect] (NbE is
   type-directed). The
   extracted code's context/type indices on every [Nsuc]/[Napp]/… node are gone;
   the hand-written version stores only the annotations it actually uses.

   Run it:  ocaml reference/nbe_native.ml *)

(* ===== Syntax ===== *)

type ty = TN | TUnit | TBool | Tarr of ty * ty | Tprod of ty * ty
type var = int

type tm =
  | Tzero
  | Tsuc of tm
  | Trec of ty * tm * tm * tm      (* motive type, z, s, scrutinee *)
  | Tunit
  | Ttrue
  | Tfalse
  | Tif of ty * tm * tm * tm       (* result type, condition, branches *)
  | Tvar of ty * var
  | Tlam of tm
  | Tapp of tm * tm
  | Tpair of tm * tm
  | Tfst of tm
  | Tsnd of tm

(* ===== Order-preserving embeddings (contexts erased to natural-number lengths) === *)

type ope = Ope_nil | Ope_drop of ope | Ope_keep of ope
type ctx = int

let rec ope_id (g : ctx) : ope =
  if g <= 0 then Ope_nil else Ope_keep (ope_id (g - 1))

let rec ope_comp (o1 : ope) (o2 : ope) : ope =
  match o1, o2 with
  | Ope_nil, o2 -> o2
  | Ope_drop o1', o2 -> Ope_drop (ope_comp o1' o2)
  | Ope_keep o1', Ope_drop o2' -> Ope_drop (ope_comp o1' o2')
  | Ope_keep o1', Ope_keep o2' -> Ope_keep (ope_comp o1' o2')
  | Ope_keep _, Ope_nil -> assert false   (* Coq: ruled out by the OPE indices *)

let rec var_ren (o : ope) (x : var) : var =
  match o with
  | Ope_nil -> x
  | Ope_drop o' -> 1 + var_ren o' x
  | Ope_keep o' ->
    if x = 0 then 0 else 1 + var_ren o' (x - 1)

let wk (g : ctx) : ope = Ope_drop (ope_id g)
let ext (o : ope) : ope = Ope_keep o

(* ===== Normal / neutral forms ===== *)

type nf =
  | Nzero | Nsuc of nf | Nunit | Ntrue | Nfalse
  | Nne of ne | Nlam of nf | Npair of nf * nf
and ne = Nvar of var | Napp of ne * nf | Nrec of nf * nf * ne
       | Nif of nf * nf * ne | Nfst of ne | Nsnd of ne

let rec nf_ren (o : ope) : nf -> nf = function
  | Nzero -> Nzero
  | Nsuc v -> Nsuc (nf_ren o v)
  | Nunit -> Nunit
  | Ntrue -> Ntrue
  | Nfalse -> Nfalse
  | Nne u -> Nne (ne_ren o u)
  | Nlam v -> Nlam (nf_ren (ext o) v)
  | Npair (v1, v2) -> Npair (nf_ren o v1, nf_ren o v2)
and ne_ren (o : ope) : ne -> ne = function
  | Nvar x -> Nvar (var_ren o x)
  | Napp (u, v) -> Napp (ne_ren o u, nf_ren o v)
  | Nrec (z, s, u) -> Nrec (nf_ren o z, nf_ren o s, ne_ren o u)
  | Nif (t, f, u) -> Nif (nf_ren o t, nf_ren o f, ne_ren o u)
  | Nfst u -> Nfst (ne_ren o u)
  | Nsnd u -> Nsnd (ne_ren o u)

(* ===== The model: one variant [value] in place of the computed [sem] ===== *)

type value =
  | VBase of nf
  | VFun of (ctx -> ope -> value -> value)   (* Kripke: forall Δ, ope Δ Γ -> … *)
  | VPair of value * value

(* sem_ren dispatches on the *value*, not the type — so, unlike the Coq
   [sem_ren], it needs no type argument. *)
let rec sem_ren (o : ope) : value -> value = function
  | VBase n -> VBase (nf_ren o n)
  | VFun f -> VFun (fun d o' a -> f d (ope_comp o' o) a)
  | VPair (a, b) -> VPair (sem_ren o a, sem_ren o b)

(* reflect needs no context; reify needs it to form [wk] under a binder. *)
let rec reflect (t : ty) (u : ne) : value =
  match t with
  | TN | TUnit | TBool -> VBase (Nne u)
  | Tarr (a, b) ->
    VFun (fun _d o arg -> reflect b (Napp (ne_ren o u, reify a _d arg)))
  | Tprod (a, b) -> VPair (reflect a (Nfst u), reflect b (Nsnd u))

and reify (t : ty) (g : ctx) (v : value) : nf =
  match t, v with
  | (TN | TUnit | TBool), VBase n -> n
  | Tarr (a, b), VFun f ->
    Nlam (reify b (g + 1) (f (g + 1) (wk g) (reflect a (Nvar 0))))
  | Tprod (a, b), VPair (x, y) -> Npair (reify a g x, reify b g y)
  | _ -> assert false          (* Coq: value shape matches type by construction *)

(* ===== Environments ===== *)

(* Variables carry their type at the term occurrence, so an environment can be a
   function and the reflected identity environment needs no typed context. *)
type env = ty -> var -> value

let env_ren (o : ope) (env : env) : env =
  fun t x -> sem_ren o (env t x)

let env_ext (env : env) (a : value) : env =
  fun t x -> if x = 0 then a else env t (x - 1)

let rec semrec (t : ty) (g : ctx) (z : value) (s : value) (n : nf) : value =
  match n with
  | Nzero -> z
  | Nsuc n' ->
    (match s with
     | VFun f ->
       (match f g (ope_id g) (VBase n') with
        | VFun step -> step g (ope_id g) (semrec t g z s n')
        | _ -> assert false)
     | _ -> assert false)
  | Nne u ->
    reflect t (Nrec (reify t g z, reify (Tarr (TN, Tarr (t, t))) g s, u))
  | Nunit | Ntrue | Nfalse | Nlam _ | Npair _ -> assert false

let semif (t : ty) (g : ctx) (c : nf) (vt : value) (vf : value) : value =
  match c with
  | Ntrue -> vt
  | Nfalse -> vf
  | Nne u -> reflect t (Nif (reify t g vt, reify t g vf, u))
  | Nzero | Nsuc _ | Nunit | Nlam _ | Npair _ -> assert false

(* [eval] recurses on the term rather than on a typing derivation. [Trec]/[Tif]
   carry result types and [Tvar] carries the type needed for environment lookup.
   [g] is only the target-context length used to build identity/weakening OPEs. *)
let rec eval (g : ctx) (env : env) (t : tm) : value =
  match t with
  | Tzero -> VBase Nzero
  | Tsuc t' -> (match eval g env t' with VBase n -> VBase (Nsuc n) | _ -> assert false)
  | Trec (ty, z, s, n) ->
    (match eval g env n with
     | VBase nn -> semrec ty g (eval g env z) (eval g env s) nn
     | _ -> assert false)
  | Tunit -> VBase Nunit
  | Ttrue -> VBase Ntrue
  | Tfalse -> VBase Nfalse
  | Tif (ty, c, t, f) ->
    (match eval g env c with
     | VBase b -> semif ty g b (eval g env t) (eval g env f)
     | _ -> assert false)
  | Tvar (ty, x) -> env ty x
  | Tlam t' -> VFun (fun d o arg -> eval d (env_ext (env_ren o env) arg) t')
  | Tapp (r, u) ->
    (match eval g env r with
     | VFun f -> f g (ope_id g) (eval g env u)
     | _ -> assert false)
  | Tpair (a, b) -> VPair (eval g env a, eval g env b)
  | Tfst t' ->
    (match eval g env t' with VPair (x, _) -> x | _ -> assert false)
  | Tsnd t' ->
    (match eval g env t' with VPair (_, y) -> y | _ -> assert false)

(* Reflected identity environment: a typed variable occurrence is reflected as
   its own neutral. No context-type list is retained. *)
let env_id : env = fun t x -> reflect t (Nvar x)

(* Unlike the inductive representation, [int] can represent negative variables.
   Reject those at the public boundary before evaluation. *)
let rec check_vars_nonnegative : tm -> unit = function
  | Tzero | Tunit | Ttrue | Tfalse -> ()
  | Tsuc t | Tlam t | Tfst t | Tsnd t -> check_vars_nonnegative t
  | Trec (_, z, s, n) ->
    check_vars_nonnegative z;
    check_vars_nonnegative s;
    check_vars_nonnegative n
  | Tif (_, c, t, f) ->
    check_vars_nonnegative c;
    check_vars_nonnegative t;
    check_vars_nonnegative f
  | Tvar (_, x) ->
    if x < 0 then invalid_arg "norm: negative variable index"
  | Tapp (r, u) | Tpair (r, u) ->
    check_vars_nonnegative r;
    check_vars_nonnegative u

(* Trust boundary. [env_id] is total, so a nonnegative variable beyond the
   declared context length [g] is not caught: it is silently reflected as a
   neutral, and [var_ren] on an exhausted OPE ([Ope_nil] case) leaves it
   unshifted — wrong input yields wrong output, not a crash. The context length,
   the [Tvar]/[Trec]/[Tif] type annotations, and term well-typedness remain
   trusted. *)
let norm (g : ctx) (t : ty) (tm : tm) : nf =
  check_vars_nonnegative tm;
  reify t g (eval g env_id tm)

(* ===== Examples (mirroring theories/Tests.v) and a pretty-printer ===== *)

(* Clamp nonpositive OCaml integers to zero. Coq naturals cannot be negative,
   but this unchecked reference exposes [int] directly to callers. *)
let rec numeral n = if n <= 0 then Tzero else Tsuc (numeral (n - 1))
let tadd m n = Trec (TN, m, Tlam (Tlam (Tsuc (Tvar (TN, 0)))), n)

(* Predecessor by pair recursion (invariant: rec ... k = (k-1, k)); the motive
   is the product type. Mirrors [tpred] in theories/Tests.v. *)
let tpred n =
  Tfst (Trec (Tprod (TN, TN),
              Tpair (Tzero, Tzero),
              Tlam (Tlam
                (Tpair (Tsnd (Tvar (Tprod (TN, TN), 0)),
                        Tsuc (Tsnd (Tvar (Tprod (TN, TN), 0)))))),
              n))

let rec pp_nf n =
  let rec count k = function Nsuc v -> count (k + 1) v | b -> (k, b) in
  match n with
  | Nzero -> "0"
  | Nsuc _ ->
    let k, b = count 0 n in
    (match b with
     | Nzero -> string_of_int k
     | Nne u -> Printf.sprintf "%d + %s" k (pp_ne u)
     | other -> Printf.sprintf "%d + %s" k (pp_nf other))
  | Nunit -> "tt"
  | Ntrue -> "true"
  | Nfalse -> "false"
  | Nne u -> pp_ne u
  | Nlam v -> "\206\187. " ^ pp_nf v
  | Npair (v1, v2) -> "(" ^ pp_nf v1 ^ ", " ^ pp_nf v2 ^ ")"
and pp_ne = function
  | Nvar x -> "#" ^ string_of_int x
  | Napp (u, v) -> "(" ^ pp_ne u ^ " " ^ pp_nf v ^ ")"
  | Nrec (z, s, u) -> Printf.sprintf "rec(%s, %s, %s)" (pp_nf z) (pp_nf s) (pp_ne u)
  | Nif (t, f, u) -> Printf.sprintf "if %s then %s else %s" (pp_ne u) (pp_nf t) (pp_nf f)
  | Nfst u -> "fst " ^ pp_ne u
  | Nsnd u -> "snd " ^ pp_ne u

let run_examples () =
  assert (numeral (-1) = Tzero);
  assert (
    try
      ignore (norm 0 TN (Tvar (TN, -1)));
      false
    with Invalid_argument _ -> true);
  let show name g t tm = Printf.printf "  %-10s ~> %s\n" name (pp_nf (norm g t tm)) in
  print_endline "Native (Obj.magic-free) System T normalizer:\n";
  show "2 + 2" 0 TN (tadd (numeral 2) (numeral 2));
  show "(1 + 1) + x" 1 TN
    (tadd (tadd (numeral 1) (numeral 1)) (Tvar (TN, 0)));
  show "\206\187x. f x" 1 (Tarr (TN, TN))
    (Tlam (Tapp (Tvar (Tarr (TN, TN), 1), Tvar (TN, 0))));
  show "f" 1 (Tarr (TN, TN)) (Tvar (Tarr (TN, TN), 0));
  show "K" 0 (Tarr (TN, Tarr (TN, TN))) (Tlam (Tlam (Tvar (TN, 1))));
  show "pred 3" 0 TN (tpred (numeral 3));
  show "pred x" 1 TN (tpred (Tvar (TN, 0)));
  show "p" 1 (Tprod (TN, TN)) (Tvar (Tprod (TN, TN), 0));
  show "tt" 0 TUnit Tunit;
  show "u" 1 TUnit (Tvar (TUnit, 0));
  show "true" 0 TBool Ttrue;
  show "b" 1 TBool (Tvar (TBool, 0));
  show "if true" 0 TN (Tif (TN, Ttrue, numeral 1, numeral 2));
  show "if b" 1 TN (Tif (TN, Tvar (TBool, 0), numeral 1, numeral 2))

(* Keep this file directly runnable while allowing [#mod_use] clients to load
   it without also running the demonstration program. *)
let () =
  if Filename.basename Sys.argv.(0) = "nbe_native.ml" then run_examples ()
