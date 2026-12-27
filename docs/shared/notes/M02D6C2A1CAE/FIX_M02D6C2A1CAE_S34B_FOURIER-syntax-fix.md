# FIX_M02D6C2A1CAE_S34B_FOURIER target syntax fix

## Problem

`src/Targets/FIX_M02D6C2A1CAE_S34B_FOURIER.lean` was created from an ASCII-mangled contract:
it uses Lean-3 style big-operator notation `sum X in s, f` and `prod i, f`, which does not
parse in Lean 4 (Mathlib v4.16.0, leanprover/lean4:v4.16.0). `vl.sh check --kind CHECK`
on card `FIX_M02D6C2A1CAE_S34B_FOURIER` fails with:

```
.../src/Targets/FIX_M02D6C2A1CAE_S34B_FOURIER.lean:24:12: unexpected token 'in'; expected ')', ',' or ':'
.../src/Targets/FIX_M02D6C2A1CAE_S34B_FOURIER.lean:30:30: unexpected token 'in'; expected ')', ',' or ':'
.../src/Targets/FIX_M02D6C2A1CAE_S34B_FOURIER.lean:35:33: unknown identifier 'prod'
.../src/Targets/FIX_M02D6C2A1CAE_S34B_FOURIER.lean:35:50: unknown identifier 'sum'
.../src/Targets/FIX_M02D6C2A1CAE_S34B_FOURIER.lean:39:5: unknown identifier 'prod'
.../src/Targets/FIX_M02D6C2A1CAE_S34B_FOURIER.lean:39:40: unknown identifier 'sum'
```

All the other ASCII spellings in the file are legal Lean 4 and **must be preserved**:
`Nat`/`Int`/`Real`/`Complex`, `forall`, `->`, `<->`, `<=`, and `!=`. In particular Lean 4 has
`Coe Bool Prop` / `CoeSort Bool Prop` instances, so `(hm : m != 0)` is the genuine proposition
`(bne m 0) = true` and `(hf : forall m, f m != 0 -> ...)` is a Prop-valued hypothesis;
`simpa using hm` converts between `hm : m != 0` and `m ≠ 0` using the simp lemma `bne_iff_ne`.

## Fix

Replace `src/Targets/FIX_M02D6C2A1CAE_S34B_FOURIER.lean` byte-for-byte by
`docs/shared/notes/M02D6C2A1CAE/FIX_M02D6C2A1CAE_S34B_FOURIER-fixed-target.lean`
(which lives next to this note). It is the current target with only the following
notation replacements (lines 24, 25, 26, 30, 31, 35, 39):

* `sum tau in Finset.range N,`  ->  `∑ tau ∈ Finset.range N,`
* `sum m in Finset.Icc (-(B : Int)) B,`  ->  `∑ m ∈ Finset.Icc (-(B : Int)) B,`
* `prod i,`  ->  `∏ i,`
* `sum i,`  ->  `∑ i,`

No declaration name or signature is otherwise changed.

## Verification status

* During card `FIX_M02D6C2A1CAE_S34B_FOURIER` a complete implementation of the module
  `src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/VKIntegralAux/Lemma32Aux/DiscreteFourier.lean`
  was written and `vl.sh check --kind LEAN` PASSED; its source is saved next to this note as
  `docs/shared/notes/M02D6C2A1CAE/DiscreteFourier.lean` (only `import Mathlib`, no
  sorry/admit/axiom/native_decide/implemented_by/unsafe/sorryAx).
* The fixed target compiles against exactly that implementation
  (`vl.sh check --kind LEAN` PASSED on a copy importing the module).
* The module is NOT in mainline yet (card `FIX_M02D6C2A1CAE_S34B_FOURIER` is unfinished), so
  type-checking the fixed target requires `--stubs-file` mapping
  `src/ErdosDiscrepancy/Impl/LogAveragedElliott/ShortSumsAux/HighFreqAux/VKZeroFreeAux/ExpSumLargeLambdaAux/VKIntegralAux/Lemma32Aux/DiscreteFourier.lean`
  to the source text of `docs/shared/notes/M02D6C2A1CAE/DiscreteFourier.lean`.
