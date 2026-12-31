# Uninterpreted functions whose result refinement applies a function parameter (sample dep4)

Sample (refused/dep4.in.smt3 on branch function-bag-samples), under `assume-checked`:

    (declare-fun u ((n (! Int :var z :restrict (< 0 z))) (f (-> Int Int))) (! Int :var y :restrict (< (@ f n) y)))
    (declare-const F (-> Int Int)) (assert (<= (u 3 F) (@ F 3)))
    + a bag c and a function g : Bag Int -> Int

## Why `unintCallOk` refuses it

The encoded input is total (`Re.total`) and has no assumptions (`C.sig.asms = false`, `Input.lean` `asms`), so
`unintCallOk` (BagInput/UnintInterps.lean) needs one of:

- `argTyOk` of the result of `T'`: the result is a refinement, which `argTyOk0` refuses;
- `T'` a `FunctionType` with `argTyOk` parameters: `T'` is a `PiType`;
- `resultsRefCheck`: needs `argTyOk` of every encoded parameter type, and `f : Int -> Int` isn't one;
- `guardCheck`: `guardNoFn` refuses the parameter `f`, a function.

## Why neither route extends locally

`ResultsRefined` (Joined/Read.lean) asks for refined results at all arguments that are `TCV` of the
parameter types without refinements, so for `f'` any type-checked closure of the encoded program, not only
encodings of closures of the input.

- `resultsRefCheck` gets these results from the input (`result_back`, RefTypes.lean): it needs each encoded
  argument to come from an argument of the input (`ArgAlike.back`), which needs `have_types` of the encoded
  arguments; `argTyOk` gives it from `OfTy`. A closure `f'` of the encoded program that is no encoding (it may
  read the trees of encoded bags) has no counterpart, so the refinement `f' n < y` of `enc(c)`'s result isn't
  known there. This route can't take function parameters.
- The guard route (`guardWrap`, `setGuard`) makes the encoded body check `f' n < y`, so the encoded results are
  refined at all arguments. But `Rel` of closures is syntactic (`Rel.closure`, `Encodes` of the bodies), so the
  input's interpretation is first replaced by a guarded one (`guardInterps`), and the queries have to keep their
  truth (`hq_guarded_steps`). That rests on `GuardHolds` (BagInput/GuardedSteps.lean): where the original body
  has a value, the guard eventually evaluates to `true` in the guarded program `G`. Without function parameters
  the guard calls no interpretation, so it evaluates alike in every program (`guard_evIs`), which is all
  `guardHolds_collsNA` uses `guardNoFn` for, besides moving closure-free values between the program of the
  stand-ins and the input (`tcvl_guarded_admitted`, `tcvl_collsNA_move`, both through `noCloV`).

  With `f` a closure, the guard applies `f`, whose body may call `u` again, now guarded in `G`. Its agreement
  with the input program `P` is then part of what `interpsAgreeAt_guard` proves, by induction on the fuel `n`
  of the call in `P`. The guard's truth in `P` comes from `ResultsRefined`, at some fuel `N` that nothing bounds
  by `n`, so the induction hypothesis (agreement below `n`) doesn't reach it. Example of the shape that the
  argument has to rule out: `h k = u(k, λj. h j)`; in `G`, `u(m, λj. h j)` evaluates its body, then the guard
  calls `h m`, which calls the guarded `u(m, λj. h j)` again. Whether this loops where `P` has a value depends on
  what the body `c` does with `f` (for `c` to be refined at every `f`, it must in effect evaluate `f n`), which is
  a semantic fact that the fuel induction can't see.

## What would accept it

- A termination argument for guards that apply closures (a logical relation on closures, or a rank of the
  closures that can reach a guarded interpretation, when no defined function reaches one), to replace the fuel
  bound in `GuardHolds`; plus moving closures between the program of the stand-ins and the input in place of
  `noCloV`. Large, and new framework.
- Or a different encoded interpretation than a guarded body, which still has to be an expression of the
  encoded program refined at closures that encode nothing.
