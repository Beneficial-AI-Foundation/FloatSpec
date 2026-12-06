import FloatSpec.src.Prop.Sterbenz

/-! Regression checks for `round_sterbenz_sub` and `round_sub_round_error_eq`.

The concrete witness uses radix 2, `FLX_exp 3`, round-to-nearest operands with
arbitrary tie-breaks and an arbitrary valid rounding for the subtraction.
Each rounding result is computed through `roundR`, `cexp`, `mag` and
`Znearest`.  The subtraction of the rounded operands is exact, while the
relative error against the exact difference of the original operands is
`1/4`. -/

namespace FloatSpec.Test.SterbenzSubtraction

open FloatSpec.Core.Generic_fmt (roundR)

instance precThreePos : Prec_gt_0 (3 : Int) := ⟨by norm_num⟩

/-- Statement pin: `round_sterbenz_sub` at a fixed radix, format and mode. -/
example (choice : Int → Bool) (x y : ℝ)
    (hx : generic_format 2 (FLX_exp 3) x) (hy : generic_format 2 (FLX_exp 3) y)
    (h : y / 2 ≤ x ∧ x ≤ 2 * y) :
    roundR 2 (FLX_exp 3) (FloatSpec.Core.Generic_fmt.Znearest choice) (x - y) = x - y :=
  round_sterbenz_sub 2 (FLX_exp 3) _ x y hx hy (by norm_num) h

/-- Statement pin: the result composes with the `Calc.Round.round` wrapper. -/
example (choice : Int → Bool) (x y : ℝ)
    (hx : generic_format 2 (FLX_exp 3) x) (hy : generic_format 2 (FLX_exp 3) y)
    (h : y / 2 ≤ x ∧ x ≤ 2 * y) :
    FloatSpec.Calc.Round.round 2 (FLX_exp 3) (Znearest choice) (x - y) = x - y :=
  round_sterbenz_sub 2 (FLX_exp 3) _ x y hx hy (by norm_num) h

theorem mag_two_eq_one (x : ℝ) (h1 : 1 ≤ x) (h2 : x < 2) :
    FloatSpec.Core.Raux.mag 2 x = 1 :=
  FloatSpec.Core.Raux.mag_unique_pos 2 x 1 (by norm_num)
    ⟨by norm_num; exact h1, by norm_num; exact h2⟩

/-- On `[1, 2)`, radix 2 and precision 3, rounding is `rnd (4 * x) / 4`. -/
theorem roundR_prec3 (rnd : ℝ → Int) (x : ℝ) (h1 : 1 ≤ x) (h2 : x < 2) :
    roundR 2 (FLX_exp 3) rnd x = (rnd (4 * x) : ℝ) / 4 := by
  unfold roundR FloatSpec.Core.Generic_fmt.scaled_mantissa FloatSpec.Core.Generic_fmt.cexp
  rw [mag_two_eq_one x h1 h2]
  norm_num [FLX_exp, FloatSpec.Core.FLX.FLX_exp]
  ring_nf

theorem Znearest_below_half (choice : Int → Bool) (r : ℝ) (n : Int)
    (hlo : (n : ℝ) ≤ r) (hhi : r < n + 1/2) :
    FloatSpec.Core.Generic_fmt.Znearest choice r = n := by
  have hf : FloatSpec.Core.Raux.Zfloor r = n := by
    unfold FloatSpec.Core.Raux.Zfloor; rw [Int.floor_eq_iff]; constructor <;> linarith
  unfold FloatSpec.Core.Generic_fmt.Znearest
  have hlt : r - (n : ℝ) < 2⁻¹ := by linarith
  simp [hf, FloatSpec.Core.Raux.Rcompare, hlt]

theorem round_13_10 (choice : Int → Bool) :
    roundR 2 (FLX_exp 3) (FloatSpec.Core.Generic_fmt.Znearest choice) (13/10) = 5/4 := by
  rw [roundR_prec3 _ _ (by norm_num) (by norm_num),
    Znearest_below_half choice _ 5 (by norm_num) (by norm_num)]
  norm_num

theorem round_11_10 (choice : Int → Bool) :
    roundR 2 (FLX_exp 3) (FloatSpec.Core.Generic_fmt.Znearest choice) (11/10) = 1 := by
  rw [roundR_prec3 _ _ (by norm_num) (by norm_num),
    Znearest_below_half choice _ 4 (by norm_num) (by norm_num)]
  norm_num

/-- Cancellation witness.  `13/10` and `11/10` round to `5/4` and `1`; the
rounded subtraction returns `1/4` exactly, its error equals the operand-error
term, and its relative error against the exact difference `1/5` is `1/4`. -/
theorem cancellation_witness (cx cy : Int → Bool) (rs : ℝ → Int)
    [FloatSpec.Core.Generic_fmt.Valid_rnd rs] :
    let xt := roundR 2 (FLX_exp 3) (FloatSpec.Core.Generic_fmt.Znearest cx) (13/10)
    let yt := roundR 2 (FLX_exp 3) (FloatSpec.Core.Generic_fmt.Znearest cy) (11/10)
    let d := roundR 2 (FLX_exp 3) rs (xt - yt)
    d = 1/4 ∧
    d - (13/10 - 11/10) = (xt - 13/10) - (yt - 11/10) ∧
    |d - (13/10 - 11/10)| / |(13/10 - 11/10 : ℝ)| = 1/4 := by
  intro xt yt d
  have hx : xt = 5/4 := round_13_10 cx
  have hy : yt = 1 := round_11_10 cy
  have hS : yt / 2 ≤ xt ∧ xt ≤ 2 * yt := by rw [hx, hy]; norm_num
  have herr : d - (13/10 - 11/10) = (xt - 13/10) - (yt - 11/10) :=
    round_sub_round_error_eq 2 (FLX_exp 3) _ _ rs (13/10) (11/10) (by norm_num) hS
  have hd : d = 1/4 := by
    have h := round_sterbenz_sub 2 (FLX_exp 3) rs xt yt
      (FloatSpec.Core.Generic_fmt.generic_format_roundR 2 (FLX_exp 3) _ _ (by norm_num))
      (FloatSpec.Core.Generic_fmt.generic_format_roundR 2 (FLX_exp 3) _ _ (by norm_num))
      (by norm_num) hS
    change roundR 2 (FLX_exp 3) rs (xt - yt) = 1/4
    rw [h, hx, hy]; norm_num
  refine ⟨hd, herr, ?_⟩
  rw [hd]; norm_num [abs_of_pos]

end FloatSpec.Test.SterbenzSubtraction
