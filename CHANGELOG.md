# FloatSpec Changelog

## 2026-12-06

### Prop/Sterbenz.lean - exact subtraction lemmas added

**New theorems** (placed after `sterbenz`, same section variables `beta`, `fexp`, `[Valid_exp fexp]`, `[Monotone_exp fexp]`):

```lean
theorem round_sterbenz_sub (rnd : ℝ → Int) [Valid_rnd rnd] (x y : ℝ)
  (hx : generic_format beta fexp x) (hy : generic_format beta fexp y)
  (hβ : 1 < beta) (h_bound : y / 2 ≤ x ∧ x ≤ 2 * y) :
  roundR beta fexp rnd (x - y) = x - y

theorem round_sub_round_error_eq (rx ry rs : ℝ → Int) [Valid_rnd rx] [Valid_rnd ry] [Valid_rnd rs]
  (x y : ℝ) (hβ : 1 < beta)
  (h_bound : roundR beta fexp ry y / 2 ≤ roundR beta fexp rx x ∧
             roundR beta fexp rx x ≤ 2 * roundR beta fexp ry y) :
  roundR beta fexp rs (roundR beta fexp rx x - roundR beta fexp ry y) - (x - y) =
    (roundR beta fexp rx x - x) - (roundR beta fexp ry y - y)
```

**Rationale:** `round_sterbenz_sub` packages the `sterbenz` + `roundR_generic` step that callers (e.g. `Prop/Div_sqrt_error.lean`) and Flocq/VCFloat developments write inline. `round_sub_round_error_eq` states that, under the Sterbenz condition on the rounded operands, the subtraction adds zero error, so the error with respect to the exact difference equals the operand-error term; this is the real-number content of VCFloat's `SterbenzMinus` rule and the building block planned for `ErrorBound/Compose.lean`.

**Tests:** `FloatSpec/Test/SterbenzSubtraction.lean` pins both statements and adds a concrete cancellation witness in radix 2, `FLX_exp 3`: `13/10` and `11/10` round to nearest as `5/4` and `1`, the rounded subtraction returns `1/4` exactly, and the relative error against `1/5` is `1/4`.

**Scope:** statements concern the real-valued `roundR` model; existing declarations are unchanged.

## 2026-01-23

### PrimFloat.lean - `prim_add_correct` theorem fixed

**Pre-condition changes:**
- Added type class instance: `[FloatSpec.Core.Generic_fmt.Valid_exp 2 (FloatSpec.Core.FLT.FLT_exp prec (3 - emax - prec))]`
- Added type class instance: `[FloatSpec.Core.Generic_fmt.Monotone_exp (FloatSpec.Core.FLT.FLT_exp prec (3 - emax - prec))]`

**Post-condition changes:**
- **Before:** The theorem claimed exact equality:
  ```lean
  binary_to_prim prec emax (binary_add x y) =
    prim_add (binary_to_prim prec emax x) (binary_to_prim prec emax y)
  ```
- **After:** The theorem correctly includes IEEE 754 rounding on the RHS:
  ```lean
  binary_to_prim prec emax ((binary_add (prec:=prec) (emax:=emax) x y)) =
    FloatSpec.Calc.Round.round 2 (FloatSpec.Core.FLT.FLT_exp prec (3 - emax - prec)) ()
      (prim_add (binary_to_prim prec emax x) (binary_to_prim prec emax y))
  ```

**Rationale:** The original postcondition was semantically incorrect because `binary_add` performs IEEE 754 rounded addition, not exact real addition. The corrected theorem states that the real value of the binary sum equals the rounded value of the exact real sum, which matches the Coq Flocq specification.

**Proof:** Uses `binary_add_correct` from Binary.lean after unfolding `binary_to_prim`, `prim_add`, and `B2R`.
