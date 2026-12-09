import Walraswap.SupplyFunction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Order.Field

/-! # Pairwise supply functions

Proposition 2.4 of the Walraswap paper (pages 4–5). Lean indices `0` and `1`
correspond to the paper's first and second tokens.
-/

open Filter
open scoped Topology

namespace Walraswap.Pairwise

/-- The domain of the one-variable response in Proposition 2.4. -/
abbrev PositiveRatio := {r : ℝ // 0 < r}

/-- Positive ratios approaching zero from the right. -/
def atZero : Filter PositiveRatio := comap Subtype.val (𝓝 0)

/-- Continuity and conditions (a) and (b) of Proposition 2.4. -/
structure IsResponse (g : PositiveRatio → ℝ) : Prop where
  continuous : Continuous g
  limit_zero : ∃ a : ℝ, 0 ≤ a ∧ Tendsto g atZero (𝓝 a)
  limit_infinity : ∃ b : ℝ, b ≤ 0 ∧ Tendsto (fun r => g r / r.val) atTop (𝓝 b)
  bounded_above : ∃ U : ℝ, ∀ r, g r ≤ U
  quotient_bounded_below : ∃ L : ℝ, ∀ r, L ≤ g r / r.val

/-- The second price relative to the first. -/
noncomputable def ratio (p : PriceVector 2) : PositiveRatio :=
  ⟨p.val 1 / p.val 0, div_pos (p.property 1) (p.property 0)⟩

private theorem continuous_ratio : Continuous ratio := by
  apply Continuous.subtype_mk
  exact ((continuous_apply 1).comp continuous_subtype_val).div
    ((continuous_apply 0).comp continuous_subtype_val) (fun p => (p.property 0).ne')

/-- Equation (1). The second quantity is the negative of the first divided by the ratio. -/
noncomputable def supply (g : PositiveRatio → ℝ) (p : PriceVector 2) : Fin 2 → ℝ :=
  Fin.cases (g (ratio p)) (fun _ => -(g (ratio p) / (ratio p).val))

@[simp] theorem supply_zero (g : PositiveRatio → ℝ) (p : PriceVector 2) :
    supply g p 0 = g (ratio p) := rfl

@[simp] theorem supply_one (g : PositiveRatio → ℝ) (p : PriceVector 2) :
    supply g p 1 = -(g (ratio p) / (ratio p).val) := rfl

private theorem second_value (g : PositiveRatio → ℝ) (p : PriceVector 2) :
    g (ratio p) / (ratio p).val * p.val 1 = g (ratio p) * p.val 0 := by
  change g (ratio p) / (p.val 1 / p.val 0) * p.val 1 = _
  field_simp [(p.property 0).ne', (p.property 1).ne']

private theorem continuous_supply {g : PositiveRatio → ℝ} (hg : Continuous g) :
    Continuous (supply g) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact hg.comp continuous_ratio
  · exact ((hg.comp continuous_ratio).div (continuous_subtype_val.comp continuous_ratio)
      (fun p => (ratio p).property.ne')).neg

/-- Prices with the first token as numeraire. -/
def normalized (r : PositiveRatio) : PriceVector 2 :=
  ⟨Fin.cases 1 (fun _ => r.val), fun i => by fin_cases i <;> first | exact one_pos | exact r.property⟩

private theorem ratio_normalized (r : PositiveRatio) : ratio (normalized r) = r := by
  apply Subtype.ext
  exact div_one _

/-- The response of the first token at normalized prices. -/
def response (φ : PriceVector 2 → Fin 2 → ℝ) (r : PositiveRatio) : ℝ := φ (normalized r) 0

private theorem supply_response {φ : PriceVector 2 → Fin 2 → ℝ} (hφ : IsSupplyFunction φ) :
    supply (response φ) = φ := by
  funext p
  have hscale : (normalized (ratio p)).scale (p.val 0) (p.property 0) = p := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact mul_one _
    · change p.val 0 * (p.val 1 / p.val 0) = p.val 1
      field_simp [(p.property 0).ne']
  have hfirst : response φ (ratio p) = φ p 0 := by
    have h := hφ.scale_invariant _ (p.property 0) (normalized (ratio p))
    rw [hscale] at h
    exact congrFun h.symm 0
  funext i
  fin_cases i
  · exact hfirst
  · have hw := hφ.walras_law p
    rw [Fin.sum_univ_two] at hw
    change -(response φ (ratio p) / (p.val 1 / p.val 0)) = φ p 1
    rw [hfirst, div_div_eq_mul_div, ← neg_div]
    apply (div_eq_iff (p.property 1).ne').2
    exact (neg_eq_iff_add_eq_zero).2 hw

private def closedPair (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : NonnegativePriceVector 2 :=
  ⟨Fin.cases x (fun _ => y), fun i => by fin_cases i <;> assumption⟩

private theorem tendsto_closedPair {α : Type*} {l : Filter α} {q : α → PriceVector 2}
    {x y : ℝ} {hx : 0 ≤ x} {hy : 0 ≤ y} (h₀ : Tendsto (fun r => (q r).val 0) l (𝓝 x))
    (h₁ : Tendsto (fun r => (q r).val 1) l (𝓝 y)) :
    Tendsto (fun r => (q r).toNonnegative) l (𝓝 (closedPair x y hx hy)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i <;> assumption

/-- With the second price fixed at one, the first price is the reciprocal ratio. -/
private noncomputable def inverseNormalized (r : PositiveRatio) : PriceVector 2 :=
  ⟨Fin.cases r.val⁻¹ (fun _ => 1), fun i => by
    fin_cases i <;> first | exact inv_pos.mpr r.property | exact one_pos⟩

private theorem ratio_inverseNormalized (r : PositiveRatio) : ratio (inverseNormalized r) = r := by
  apply Subtype.ext
  change 1 / r.val⁻¹ = r.val
  simp

private theorem isResponse_of_supply {g : PositiveRatio → ℝ} (hs : IsSupplyFunction (supply g)) :
    IsResponse g := by
  have hnormalized : Continuous normalized := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_subtype_val
  constructor
  · have h := (continuous_apply 0).comp (hs.continuous.comp hnormalized)
    change Continuous (fun r => g (ratio (normalized r))) at h
    simpa only [ratio_normalized] using h
  · obtain ⟨ψi, hψi⟩ := hs.value_extends 1
    let p := closedPair 1 0 zero_le_one le_rfl
    refine ⟨-ψi p, neg_nonneg.mpr (hs.value_nonpos_of_price_zero hψi p rfl), ?_⟩
    have hp : Tendsto (fun r => (normalized r).toNonnegative) atZero (𝓝 p) :=
      tendsto_closedPair tendsto_const_nhds tendsto_comap
    refine ((hψi.1.tendsto p).comp hp).neg.congr (fun r => ?_)
    change -ψi (normalized r).toNonnegative = g r
    rw [hψi.2]
    change -(-(g (ratio (normalized r)) / (ratio (normalized r)).val) * r.val) = g r
    simp [ratio_normalized, r.property.ne']
  · obtain ⟨ψi, hψi⟩ := hs.value_extends 0
    let p := closedPair 0 1 le_rfl zero_le_one
    refine ⟨ψi p, hs.value_nonpos_of_price_zero hψi p rfl, ?_⟩
    have hp : Tendsto (fun r => (inverseNormalized r).toNonnegative) atTop (𝓝 p) :=
      tendsto_closedPair (tendsto_comp_val_Ioi_atTop.mpr tendsto_inv_atTop_zero) tendsto_const_nhds
    refine ((hψi.1.tendsto p).comp hp).congr (fun r => ?_)
    change ψi (inverseNormalized r).toNonnegative = g r / r.val
    rw [hψi.2]
    change g (ratio (inverseNormalized r)) * r.val⁻¹ = _
    rw [ratio_inverseNormalized, div_eq_mul_inv]
  · obtain ⟨U, hU⟩ := hs.bounded_above 0
    refine ⟨U, fun r => ?_⟩
    simpa only [supply_zero, ratio_normalized] using hU (normalized r)
  · obtain ⟨U, hU⟩ := hs.bounded_above 1
    refine ⟨-U, fun r => ?_⟩
    have h := hU (normalized r)
    change -(g (ratio (normalized r)) / (ratio (normalized r)).val) ≤ U at h
    simpa only [ratio_normalized, neg_le] using h

/-- Proposition 2.4, forward direction. Every two-token supply function is given by
equation (1) for a continuous response satisfying the limits and bounds. -/
theorem exists_response {φ : PriceVector 2 → Fin 2 → ℝ} (hφ : IsSupplyFunction φ) :
    ∃ g, IsResponse g ∧ supply g = φ := by
  have heq := supply_response hφ
  exact ⟨response φ, isResponse_of_supply (heq.symm ▸ hφ), heq⟩

/-- The first token's trade value has a limit at every nonnegative price vector. -/
private theorem value_hasLimit {g : PositiveRatio → ℝ} (hg : IsResponse g)
    (p : NonnegativePriceVector 2) :
    ∃ v, Tendsto (fun q => g (ratio q) * q.val 0)
      (comap PriceVector.toNonnegative (𝓝 p)) (𝓝 v) := by
  let F := comap PriceVector.toNonnegative (𝓝 p)
  have coord (i : Fin 2) : Tendsto (fun q : PriceVector 2 => q.val i) F (𝓝 (p.val i)) :=
    (((continuous_apply i).comp continuous_subtype_val).tendsto p).comp
      (tendsto_comap : Tendsto PriceVector.toNonnegative F (𝓝 p))
  rcases (p.property 0).lt_or_eq with hx | hx
  · have hr := (coord 1).div (coord 0) hx.ne'
    rcases (p.property 1).lt_or_eq with hy | hy
    · let r : PositiveRatio := ⟨p.val 1 / p.val 0, div_pos hy hx⟩
      have hratio : Tendsto ratio F (𝓝 r) := tendsto_subtype_rng.mpr hr
      exact ⟨_, ((hg.continuous.tendsto r).comp hratio).mul (coord 0)⟩
    · obtain ⟨a, _, ha⟩ := hg.limit_zero
      have hratio : Tendsto ratio F atZero := by
        rw [← hy, zero_div] at hr
        exact tendsto_comap_iff.mpr hr
      exact ⟨_, (ha.comp hratio).mul (coord 0)⟩
  · have hzero := coord 0
    rw [← hx] at hzero
    rcases (p.property 1).lt_or_eq with hy | hy
    · obtain ⟨b, _, hb⟩ := hg.limit_infinity
      have hright : Tendsto (fun q : PriceVector 2 => q.val 0) F (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hzero, Eventually.of_forall (fun q => q.property 0)⟩
      have hratio : Tendsto ratio F atTop := by
        apply tendsto_Ioi_atTop.mpr
        simpa only [ratio, div_eq_mul_inv, Pi.inv_apply] using
          (coord 1).pos_mul_atTop hy hright.inv_tendsto_nhdsGT_zero
      exact ⟨_, ((hb.comp hratio).mul (coord 1)).congr (second_value g)⟩
    · -- At the origin, squeeze the value between L times price 1 and U times price 0.
      obtain ⟨L, hL⟩ := hg.quotient_bounded_below
      obtain ⟨U, hU⟩ := hg.bounded_above
      have hone := coord 1
      rw [← hy] at hone
      refine ⟨0, tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [mul_zero] using hone.const_mul L)
        (by simpa only [mul_zero] using hzero.const_mul U) ?_ ?_⟩
      · intro q
        change L * q.val 1 ≤ g (ratio q) * q.val 0
        rw [← second_value g q]
        exact mul_le_mul_of_nonneg_right (hL (ratio q)) (q.property 1).le
      · intro q
        exact mul_le_mul_of_nonneg_right (hU (ratio q)) (q.property 0).le

/-- Proposition 2.4, converse. Equation (1) constructs a supply function from
any continuous response satisfying conditions (a) and (b). -/
theorem IsResponse.isSupplyFunction {g : PositiveRatio → ℝ} (hg : IsResponse g) :
    IsSupplyFunction (supply g) where
  two_le := le_rfl
  scale_invariant a ha p := by
    have hr : ratio (p.scale a ha) = ratio p := by
      apply Subtype.ext
      change (a * p.val 1) / (a * p.val 0) = p.val 1 / p.val 0
      field_simp [ha.ne', (p.property 0).ne']
    funext i
    fin_cases i
    · exact congrArg g hr
    · exact congrArg (fun r : PositiveRatio => -(g r / r.val)) hr
  continuous := continuous_supply hg.continuous
  walras_law p := by
    rw [Fin.sum_univ_two]
    change g (ratio p) * p.val 0 + (-(g (ratio p) / (ratio p).val)) * p.val 1 = 0
    rw [neg_mul, second_value, add_neg_cancel]
  bounded_above i := by
    fin_cases i
    · obtain ⟨U, hU⟩ := hg.bounded_above
      exact ⟨U, fun p => hU (ratio p)⟩
    · obtain ⟨L, hL⟩ := hg.quotient_bounded_below
      exact ⟨-L, fun p => neg_le_neg (hL (ratio p))⟩
  value_extends i := by
    have hd : IsDenseInducing (PriceVector.toNonnegative (n := 2)) :=
      ⟨Topology.IsInducing.subtypeVal.of_comp_iff.mp Topology.IsInducing.subtypeVal,
        PriceVector.denseRange_toNonnegative⟩
    let ψi := hd.extend (fun q => g (ratio q) * q.val 0)
    have hc : Continuous ψi := hd.continuous_extend (value_hasLimit hg)
    have heq (p : PriceVector 2) : ψi p.toNonnegative = g (ratio p) * p.val 0 :=
      hd.extend_eq' (value_hasLimit hg) p
    fin_cases i
    · exact ⟨ψi, hc, heq⟩
    · refine ⟨-ψi, hc.neg, fun p => ?_⟩
      change -ψi p.toNonnegative = -(g (ratio p) / (ratio p).val) * p.val 1
      rw [heq, neg_mul, second_value]

/-- Proposition 2.4. The two-token supply functions are exactly those described by equation (1)
with a response satisfying conditions (a) and (b). -/
theorem isSupplyFunction_iff (φ : PriceVector 2 → Fin 2 → ℝ) :
    IsSupplyFunction φ ↔ ∃ g, IsResponse g ∧ supply g = φ := by
  refine ⟨exists_response, ?_⟩
  rintro ⟨g, hg, rfl⟩
  exact hg.isSupplyFunction

end Walraswap.Pairwise
