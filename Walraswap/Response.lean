import Walraswap.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reversing a trade and constructing responses

Definition 2.5 and Examples 2.6(I–III, V). -/

open Filter Set
open scoped Topology

namespace Walraswap.Pairwise

noncomputable section

/-- Reciprocal price ratio after exchanging the two tokens. -/
def reciprocal (r : PositiveRatio) : PositiveRatio := ⟨r.val⁻¹, inv_pos.mpr r.property⟩

@[simp] theorem reciprocal_reciprocal (r : PositiveRatio) : reciprocal (reciprocal r) = r :=
  Subtype.ext (inv_inv _)

/-- Definition 2.5. The response seen by the other token. -/
def dual (g : PositiveRatio → ℝ) (r : PositiveRatio) : ℝ := -r.val * g (reciprocal r)

@[simp] theorem dual_dual (g : PositiveRatio → ℝ) : dual (dual g) = g := by
  funext r
  simp [dual, reciprocal, r.property.ne']

theorem supply_one_eq_dual (g : PositiveRatio → ℝ) (p : PriceVector 2) :
    supply g p 1 = dual g (reciprocal (ratio p)) := by
  simp [dual, reciprocal, div_eq_mul_inv, mul_comm]

private theorem continuous_reciprocal : Continuous reciprocal :=
  (continuous_subtype_val.inv₀ (fun r : PositiveRatio => r.property.ne')).subtype_mk _

private theorem reciprocal_atZero : Tendsto reciprocal atZero atTop := by
  apply tendsto_Ioi_atTop.mpr
  exact tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap, Eventually.of_forall Subtype.property⟩ :
      Tendsto (Subtype.val : PositiveRatio → ℝ) atZero (𝓝[>] 0))

private theorem reciprocal_atTop : Tendsto reciprocal atTop atZero :=
  tendsto_comap_iff.mpr (tendsto_comp_val_Ioi_atTop.mpr tendsto_inv_atTop_zero)

private theorem dual_eq_neg_quotient (g : PositiveRatio → ℝ) (r : PositiveRatio) :
    dual g r = -(g (reciprocal r) / (reciprocal r).val) := by
  simp [dual, reciprocal, div_eq_mul_inv, mul_comm]

theorem IsResponse.dual {g : PositiveRatio → ℝ} (hg : IsResponse g) :
    IsResponse (dual g) := by
  obtain ⟨a, ha, h₀⟩ := hg.limit_zero
  obtain ⟨b, hb, htop⟩ := hg.limit_infinity
  obtain ⟨U, hU⟩ := hg.bounded_above
  obtain ⟨L, hL⟩ := hg.quotient_bounded_below
  have quot (r : PositiveRatio) : Pairwise.dual g r / r.val = -g (reciprocal r) := by
    unfold Pairwise.dual
    field_simp [r.property.ne']
  refine ⟨continuous_subtype_val.neg.mul (hg.continuous.comp continuous_reciprocal),
    ⟨-b, neg_nonneg.mpr hb, ?_⟩, ⟨-a, neg_nonpos.mpr ha, ?_⟩, ⟨-L, ?_⟩, ⟨-U, ?_⟩⟩
  · exact (htop.comp reciprocal_atZero).neg.congr fun r => (dual_eq_neg_quotient g r).symm
  · exact (h₀.comp reciprocal_atTop).neg.congr fun r => (quot r).symm
  · intro r
    rw [dual_eq_neg_quotient]
    exact neg_le_neg (hL _)
  · intro r
    rw [quot]
    exact neg_le_neg (hU _)

/-- The affine response with the paper's sign convention. -/
def affine (a b : ℝ) (r : PositiveRatio) : ℝ := b - a * r.val

@[simp] theorem dual_affine (a b : ℝ) : dual (affine a b) = affine b a := by
  funext r
  simp only [dual, affine, reciprocal]
  field_simp [r.property.ne']
  ring

/-- Example 2.6(II). Affine formulas on the two tails with the prescribed signs. -/
def HasAffineTails (g : PositiveRatio → ℝ) : Prop :=
  ∃ a b c d : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ g =ᶠ[atZero] affine a b ∧ g =ᶠ[atTop] affine c d

theorem HasAffineTails.dual {g : PositiveRatio → ℝ} (h : HasAffineTails g) :
    HasAffineTails (dual g) := by
  obtain ⟨a, b, c, d, hb, hc, h₀, htop⟩ := h
  refine ⟨d, c, b, a, hc, hb, ?_, ?_⟩
  · filter_upwards [reciprocal_atZero.eventually htop] with r hr
    rw [← dual_affine c d]
    exact congrArg (-r.val * ·) hr
  · filter_upwards [reciprocal_atTop.eventually h₀] with r hr
    rw [← dual_affine a b]
    exact congrArg (-r.val * ·) hr

private theorem bounded_of_tails {g : PositiveRatio → ℝ} (hg : Continuous g)
    {a U : ℝ} (h₀ : Tendsto g atZero (𝓝 a)) (htop : ∀ᶠ r in atTop, g r ≤ U) :
    ∃ M, ∀ r, g r ≤ M := by
  obtain ⟨s, hs, hs'⟩ := (h₀.eventually_le_const (show a < a + 1 by linarith) :
    {r | g r ≤ a + 1} ∈ comap Subtype.val (𝓝 (0 : ℝ)))
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨R, hR⟩ := eventually_atTop.mp htop
  let clip (x : ℝ) : PositiveRatio := ⟨max ε x, lt_of_lt_of_le hε (le_max_left ..)⟩
  have hclip : Continuous clip := (continuous_const.max continuous_id).subtype_mk _
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    ((hg.comp hclip).continuousOn : ContinuousOn (g ∘ clip) (Icc ε R.val))
  refine ⟨max (a + 1) (max B U), fun r => ?_⟩
  by_cases hr : r.val < ε
  · have hmem : r.val ∈ Metric.ball (0 : ℝ) ε := by
      simpa [Real.dist_eq, abs_of_pos r.property] using hr
    exact (hs' (he hmem) : g r ≤ a + 1).trans (le_max_left ..)
  by_cases ht : R ≤ r
  · exact (hR r ht).trans ((le_max_right B U).trans (le_max_right ..))
  · have h := hB (mem_image_of_mem _ (show r.val ∈ Icc ε R.val from
        ⟨le_of_not_gt hr, le_of_lt (lt_of_not_ge ht)⟩))
    change g (clip r.val) ≤ B at h
    have heq : clip r.val = r := Subtype.ext (max_eq_right (le_of_not_gt hr))
    rw [heq] at h
    exact h.trans ((le_max_left B U).trans (le_max_right ..))

private theorem affineTail_limits {g : PositiveRatio → ℝ} (h : HasAffineTails g) :
    (∃ a, 0 ≤ a ∧ Tendsto g atZero (𝓝 a)) ∧
    (∃ U, ∀ᶠ r in atTop, g r ≤ U) := by
  obtain ⟨a, b, c, d, hb, hc, h₀, htop⟩ := h
  refine ⟨⟨b, hb, ?_⟩, ⟨d, ?_⟩⟩
  · apply Tendsto.congr' h₀.symm
    change Tendsto (fun r : PositiveRatio => b - a * r.val) atZero (𝓝 b)
    simpa [affine, atZero] using (tendsto_const_nhds (x := b)).sub
      ((tendsto_comap : Tendsto (Subtype.val : PositiveRatio → ℝ) atZero (𝓝 0)).const_mul a)
  · filter_upwards [htop] with r hr
    exact hr.le.trans (sub_le_self _ (mul_nonneg hc r.property.le))

theorem HasAffineTails.isResponse {g : PositiveRatio → ℝ} (h : HasAffineTails g)
    (hg : Continuous g) : IsResponse g := by
  obtain ⟨h₀, U, hU⟩ := affineTail_limits h
  obtain ⟨a, ha, hga⟩ := h₀
  obtain ⟨⟨b, hb, hgb⟩, V, hV⟩ := affineTail_limits h.dual
  have hd := continuous_subtype_val.neg.mul (hg.comp continuous_reciprocal)
  obtain ⟨L, hL⟩ := bounded_of_tails (g := Pairwise.dual g) hd hgb hV
  have eqn (r : PositiveRatio) : -(Pairwise.dual g (reciprocal r)) = g r / r.val := by
    simp [Pairwise.dual, reciprocal, div_eq_mul_inv, mul_comm]
  refine ⟨hg, ⟨a, ha, hga⟩, ⟨-b, neg_nonpos.mpr hb, (hgb.comp reciprocal_atTop).neg.congr eqn⟩,
    bounded_of_tails hg hga hU, ⟨-L, fun r => ?_⟩⟩
  rw [← eqn]
  exact neg_le_neg (hL _)

theorem isResponse_affine {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsResponse (affine a b) :=
  HasAffineTails.isResponse ⟨a, b, a, b, hb, ha, .rfl, .rfl⟩
    (continuous_const.sub (continuous_const.mul continuous_subtype_val))

/-- Example 2.6(III). Finite continuous piecewise affine functions, built by joining
two pieces that agree at a positive breakpoint. -/
inductive PiecewiseAffine : (PositiveRatio → ℝ) → Prop
  | affine (a b : ℝ) : PiecewiseAffine (Pairwise.affine a b)
  | join {f g h : PositiveRatio → ℝ} (c : PositiveRatio) (hf : PiecewiseAffine f)
      (hg : PiecewiseAffine g) (left : ∀ r ≤ c, h r = f r) (right : ∀ r ≥ c, h r = g r) :
      PiecewiseAffine h

theorem PiecewiseAffine.continuous {g} (hg : PiecewiseAffine g) : Continuous g := by
  induction hg with
  | affine => exact continuous_const.sub (continuous_const.mul continuous_subtype_val)
  | join c _ _ hl hr hf hg =>
    exact (hf.if_le hg continuous_id continuous_const (fun x hx => (hl x hx.le).symm.trans
      (hr x hx.ge))).congr (fun r => by split_ifs with h <;>
        first | exact (hl r h).symm | exact (hr r (le_of_not_ge h)).symm)

theorem PiecewiseAffine.dual {g} (hg : PiecewiseAffine g) : PiecewiseAffine (dual g) := by
  induction hg with
  | affine a b => rw [dual_affine]; exact .affine b a
  | join c _ _ hl hr hf hg =>
    apply PiecewiseAffine.join (reciprocal c) hg hf
    · intro r h
      apply congrArg (-r.val * ·) (hr _ ?_)
      exact (le_inv_comm₀ c.property r.property).mpr h
    · intro r h
      apply congrArg (-r.val * ·) (hl _ ?_)
      exact (inv_le_comm₀ r.property c.property).mpr h

/-- Example 2.6(V), using the restriction of a real function to the closed half-line. -/
theorem isResponse_of_nonneg_limit {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hn : ∀ x ≥ 0, 0 ≤ f x) {b : ℝ} (hb : Tendsto f atTop (𝓝 b)) :
    IsResponse (fun r => f r.val) := by
  have hc := hf.comp_continuous continuous_subtype_val (fun r : PositiveRatio => r.property.le)
  have h₀ : Tendsto (fun r : PositiveRatio => f r.val) atZero (𝓝 (f 0)) :=
    (hf 0 (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_comap, Eventually.of_forall (fun r => r.property.le)⟩)
  have htop : Tendsto (fun r : PositiveRatio => f r.val) atTop (𝓝 b) := tendsto_comp_val_Ioi_atTop.mpr hb
  refine ⟨hc, ⟨_, hn 0 le_rfl, h₀⟩, ⟨0, le_rfl, ?_⟩,
    bounded_of_tails hc h₀ (htop.eventually_le_const (show b < b + 1 by linarith)),
    ⟨0, fun r => div_nonneg (hn _ r.property.le) r.property.le⟩⟩
  simpa [div_eq_mul_inv] using htop.mul (tendsto_comp_val_Ioi_atTop.mpr
    (tendsto_inv_atTop_zero (𝕜 := ℝ)))

end
end Walraswap.Pairwise
