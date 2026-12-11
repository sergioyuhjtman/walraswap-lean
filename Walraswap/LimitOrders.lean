import Walraswap.Response

/-! # Continuous limit orders

Example 2.6(IV). Both orders use the same linear interpolation
between two positive price ratios. -/

open Filter
open scoped Topology

namespace Walraswap.Pairwise

noncomputable section

/-- The price interval over which a continuous limit order changes its fill. -/
structure PriceBand where
  low : PositiveRatio
  high : PositiveRatio
  lt : low < high

namespace PriceBand

variable (B : PriceBand)

private theorem width_pos : 0 < B.high.val - B.low.val := sub_pos.mpr B.lt

/-- Fraction of a sell order filled at this price. -/
def fraction (r : PositiveRatio) : ℝ :=
  min 1 (max 0 ((B.high.val - r.val) / (B.high.val - B.low.val)))

theorem fraction_low {r} (hr : r ≤ B.low) : B.fraction r = 1 := by
  change r.val ≤ B.low.val at hr
  apply min_eq_left
  apply le_trans _ (le_max_right ..)
  exact (one_le_div₀ B.width_pos).mpr (sub_le_sub_left hr _)

theorem fraction_high {r} (hr : B.high ≤ r) : B.fraction r = 0 := by
  change B.high.val ≤ r.val at hr
  simp [fraction, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) B.width_pos.le)]

theorem fraction_middle {r} (hl : B.low ≤ r) (hh : r ≤ B.high) :
    B.fraction r = (B.high.val - r.val) / (B.high.val - B.low.val) := by
  change B.low.val ≤ r.val at hl
  change r.val ≤ B.high.val at hh
  unfold fraction
  rw [max_eq_right (div_nonneg (sub_nonneg.mpr hh) B.width_pos.le), min_eq_right]
  exact (div_le_one B.width_pos).mpr (sub_le_sub_left hl _)

private theorem fraction_antitone : Antitone B.fraction := by
  intro x y h
  change x.val ≤ y.val at h
  exact min_le_min_left _ (max_le_max_left _ (div_le_div_of_nonneg_right
    (sub_le_sub_left h _) B.width_pos.le))

/-- Sell quantity of the first token, interpolating from the full order to zero. -/
def sell (b : ℝ) (r : PositiveRatio) : ℝ := b * B.fraction r

/-- Signed buy quantity of the first token, interpolating from zero to the full purchase. -/
def buy (d : ℝ) (r : PositiveRatio) : ℝ := d * B.fraction r - d

private theorem piecewise_order (a b : ℝ) :
    PiecewiseAffine (fun r => a * B.fraction r + b) := by
  let line := affine (a / (B.high.val - B.low.val))
    (a / (B.high.val - B.low.val) * B.high.val + b)
  let upper (r : PositiveRatio) := if r ≤ B.high then line r else b
  have line_eq (r) : line r = a * ((B.high.val - r.val) / (B.high.val - B.low.val)) + b := by
    dsimp [line, affine]
    ring
  have hu : PiecewiseAffine upper := by
    apply PiecewiseAffine.join B.high (.affine ..) (.affine 0 b)
    · intro r hr
      exact if_pos hr
    · intro r hr
      by_cases h : r ≤ B.high
      · have heq := le_antisymm h hr
        subst r
        simp [upper, line_eq, affine]
      · simp [upper, h, affine]
  apply PiecewiseAffine.join B.low (.affine 0 (a + b)) hu
  · intro r hr
    simp [B.fraction_low hr, affine]
  · intro r hr
    by_cases h : r ≤ B.high
    · simp [upper, h, line_eq, B.fraction_middle hr h]
    · simp [upper, h, B.fraction_high (le_of_not_ge h)]

private theorem order_tails {a b : ℝ} (ha : 0 ≤ a + b) :
    HasAffineTails (fun r => a * B.fraction r + b) := by
  refine ⟨0, a + b, 0, b, ha, le_rfl, ?_, ?_⟩
  · filter_upwards [(tendsto_comap : Tendsto (Subtype.val : PositiveRatio → ℝ) atZero (𝓝 0))
      |>.eventually_le_const B.low.property] with r hr
    simp [B.fraction_low hr, affine]
  · filter_upwards [eventually_ge_atTop B.high] with r hr
    simp [B.fraction_high hr, affine]

theorem piecewise_sell (b : ℝ) : PiecewiseAffine (B.sell b) := by
  unfold sell
  simpa only [add_zero] using B.piecewise_order b 0

theorem piecewise_buy (d : ℝ) : PiecewiseAffine (B.buy d) := by
  unfold buy
  simpa only [sub_eq_add_neg] using B.piecewise_order d (-d)

theorem isResponse_sell {b : ℝ} (hb : 0 ≤ b) : IsResponse (B.sell b) := by
  apply HasAffineTails.isResponse _ (B.piecewise_sell b).continuous
  unfold sell
  simpa only [add_zero] using B.order_tails (a := b) (b := 0) (by simpa using hb)

theorem isResponse_buy (d : ℝ) : IsResponse (B.buy d) := by
  apply HasAffineTails.isResponse _ (B.piecewise_buy d).continuous
  unfold buy
  simpa only [sub_eq_add_neg] using B.order_tails (a := d) (b := -d) (by simp)

theorem antitone_sell {b : ℝ} (hb : 0 ≤ b) : Antitone (B.sell b) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (B.fraction_antitone h) hb

theorem antitone_buy {d : ℝ} (hd : 0 ≤ d) : Antitone (B.buy d) :=
  fun _ _ h => sub_le_sub_right (mul_le_mul_of_nonneg_left (B.fraction_antitone h) hd) _

theorem antitone_dual_sell {b : ℝ} (hb : 0 ≤ b) : Antitone (dual (B.sell b)) := by
  intro r s h
  simp only [dual, neg_mul, neg_le_neg_iff]
  have hinv : reciprocal s ≤ reciprocal r := inv_anti₀ r.property (show r.val ≤ s.val from h)
  apply mul_le_mul (show r.val ≤ s.val from h) (B.antitone_sell hb hinv)
    (mul_nonneg hb ((le_min_iff).mpr ⟨zero_le_one, le_max_left ..⟩)) s.property.le

/-- The reversed buy order increases at small ratios and later returns to zero. -/
theorem dual_buy_not_monotone {d : ℝ} (hd : 0 < d) :
    ¬ Monotone (dual (B.buy d)) ∧ ¬ Antitone (dual (B.buy d)) := by
  let t := reciprocal B.high
  let u := reciprocal B.low
  let s : PositiveRatio := ⟨t.val / 2, half_pos t.property⟩
  have hst : s < t := half_lt_self t.property
  have htu : t ≤ u := inv_anti₀ B.low.property B.lt.le
  have early (r : PositiveRatio) (hr : r ≤ t) : dual (B.buy d) r = r.val * d := by
    have h : B.high ≤ reciprocal r := (le_inv_comm₀ B.high.property r.property).mpr hr
    simp [dual, buy, B.fraction_high h]
  have late : dual (B.buy d) u = 0 := by
    simp [u, dual, buy, B.fraction_low le_rfl]
  constructor
  · intro h
    have h' := h htu
    rw [early t le_rfl, late] at h'
    exact (mul_pos t.property hd).not_ge h'
  · intro h
    have h' := h hst.le
    rw [early t le_rfl, early s hst.le] at h'
    exact (mul_lt_mul_of_pos_right (show s.val < t.val from hst) hd).not_ge h'

end PriceBand

end
end Walraswap.Pairwise
