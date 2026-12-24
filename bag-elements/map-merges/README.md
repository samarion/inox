# Merges of maps next to bags

`gen.py` writes one input per kind of keys and values of a merge of maps (`map.merge`), each next
to a bag: `v_*` vary the values (keys `Int`), `k_*` the keys (values `Int`), `p_decl` merges at
declared types (type parameters of the constraints), `p_fun` merges in the body of a function with
type parameters. `t_*` are the same under `--assume-checked` (total functions). Each `.txt` is what
`inox --solvers=smt-cvc5` prints (the certificate, for `UNSAT`).

Run with Inox at semantics-next-joined-wip e7261602, cvc5 1.4.2.

| sample | partial | total | the type args of `mapMerge` in the certificate |
|---|---|---|---|
| v_int | UNSAT | UNSAT | (Int Int) |
| v_plain, v_opt, v_tup, v_map | UNSAT | UNSAT | (Int Pl), (Int (Opt Int)), (Int (Tuple Int Bool)), (Int (Array Int Int)) |
| k_bool, k_plain, k_opt, k_tup | UNSAT | UNSAT | (Bool Int), (Pl Int), ((Opt Int) Int), ((Tuple Int Bool) Int) |
| p_decl | UNSAT | UNSAT | (K V), declared types |
| p_fun | UNSAT | UNSAT | (K V) in the body of `mg`, (Int Int) at its call |
| v_fun, v_bag, v_inv, v_set, v_optbag, v_optfun | UNKNOWN | UNKNOWN | none |
| k_inv, k_set, k_bag | UNKNOWN | UNKNOWN | none |

The `UNKNOWN`s aren't about merges: the typing of a map whose keys or values have a typing to check
(functions, bags, sets, sorts with invariants) unrolls into `{* -> mapDefault}`, a map whose default
is a fresh variable (`TemplateGenerator`, `MapType`), and Inox's cvc5 target refuses it:
`Cannot encode map with non-constant default value`. The same maps without a merge, or without a bag,
fail the same way, so no certificate has merges at these types. z3 proves them.
