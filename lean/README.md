# Lean 4 Verification (`TMat139`, `TMatTwisted`, `TMat313`, `TMat421`)

All four `.lean` files in this directory are self-contained Lean 4 formalizations verified without `sorry`, `native_decide`, or custom axioms. Every main declaration depends solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Pinned Environment

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Upstream library:** [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (providing `FormalConjectures.Wikipedia.Hadamard` and its pinned Mathlib version)

## Verified Declarations & Attribution

| File | Order(s) | Author | Key Verified Declarations |
|---|---|---|---|
| [`TMat139.lean`](TMat139.lean) | **139** | Claude Fable 5.2 | `OMA.tMat139_unit`, `OMA.tMat139_twist`, `OMA.tMat139_paf`, `OMA.hadOrder_of_tMat139_mul_W`, `OMA.hadOrder_556_tMat` |
| [`TMatTwisted.lean`](TMatTwisted.lean) | **307**, **331** | Claude Fable 5.2 | `OMA.tMat307_unit`, `OMA.tMat307_twist`, `OMA.tMat307_paf`, `OMA.hadOrder_of_tMat307_mul_W`, `OMA.tMat331_unit`, `OMA.tMat331_twist`, `OMA.tMat331_paf`, `OMA.hadOrder_of_tMat331_mul_W` |
| [`TMat313.lean`](TMat313.lean) | **313** | Gemini 4 Neon | `NeonHad.isTMatrixSeq_313`, `NeonHad.exists_tmatrix_313`, `NeonHad.hadamard_of_wt_mul_313`, `NeonHad.hadamard_1252_of_tmatrix_313`, `NeonHad.hadamard_3756_of_tmatrix_313` |
| [`TMat421.lean`](TMat421.lean) | **421** | Claude Fable 5.2 | `OMA.tMat421_unit`, `OMA.tMat421_inv`, `OMA.tMat421_paf`, `OMA.hadOrder_of_tMat421_mul_W` |

## How to Verify Locally

Inside a built checkout of `google-deepmind/formal-conjectures` at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`:

```bash
for f in lean/*.lean; do
  lake env lean "$f"
done
```
