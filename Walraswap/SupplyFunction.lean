import Walraswap.PriceVector

/-! # Walraswap supply functions

Definition 2.1 and Propositions 2.2–2.3 of the Walraswap paper (page 4).
-/

namespace Walraswap

/-- A continuous extension of the net trade value of token `i` in Definition 2.1(3). -/
def IsValueExtension {n : ℕ} (φ : PriceVector n → Fin n → ℝ) (i : Fin n)
    (ψi : NonnegativePriceVector n → ℝ) : Prop :=
  Continuous ψi ∧ ∀ p : PriceVector n, ψi p.toNonnegative = φ p i * p.val i

/-- `IsSupplyFunction φ` means that `φ p i` gives the net amount of token `i` supplied
at prices `p`, subject to the conditions of Definition 2.1. -/
structure IsSupplyFunction {n : ℕ} (φ : PriceVector n → Fin n → ℝ) : Prop where
  /-- The paper assumes at least two tokens throughout. -/
  -- Can we remove this requirement?
  two_le : 2 ≤ n
  /-- (0) Changing the common price scale preserves all supply quantities. -/
  scale_invariant : ∀ (a : ℝ) (ha : 0 < a) (p : PriceVector n), φ (p.scale a ha) = φ p
  /-- (0) Net supply varies continuously with prices. -/
  continuous : Continuous φ
  /-- (1) Walras's law: the total net value supplied is zero at each price vector. -/
  walras_law : ∀ p, ∑ i, φ p i * p.val i = 0
  /-- (2) Each token has an upper supply bound valid at all positive prices. -/
  bounded_above : ∀ i, ∃ M : ℝ, ∀ p, φ p i ≤ M
  /-- (3) Each token's net trade value extends continuously to all nonnegative prices. -/
  value_extends : ∀ i, ∃ ψi, IsValueExtension φ i ψi

/-- Proposition 2.2. The pointwise sum of two supply functions is a supply function. -/
theorem IsSupplyFunction.add {n : ℕ} {φ χ : PriceVector n → Fin n → ℝ}
    (hφ : IsSupplyFunction φ) (hχ : IsSupplyFunction χ) : IsSupplyFunction (φ + χ) where
  two_le := hφ.two_le
  scale_invariant a ha p := by
    change φ (p.scale a ha) + χ (p.scale a ha) = φ p + χ p
    rw [hφ.scale_invariant, hχ.scale_invariant]
  continuous := hφ.continuous.add hχ.continuous
  walras_law p := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hφ.walras_law, hχ.walras_law,
      add_zero]
  bounded_above i := by
    obtain ⟨M, hM⟩ := hφ.bounded_above i
    obtain ⟨N, hN⟩ := hχ.bounded_above i
    exact ⟨M + N, fun p => add_le_add (hM p) (hN p)⟩
  value_extends i := by
    obtain ⟨f, hf, hf_eq⟩ := hφ.value_extends i
    obtain ⟨g, hg, hg_eq⟩ := hχ.value_extends i
    refine ⟨f + g, hf.add hg, fun p => ?_⟩
    simp only [Pi.add_apply, hf_eq, hg_eq, add_mul]

namespace IsSupplyFunction

variable {n : ℕ} {φ : PriceVector n → Fin n → ℝ} {i : Fin n}
    {ψi : NonnegativePriceVector n → ℝ}

/-- Walras's law for the extended trade values, including at boundary prices. -/
theorem sum_value_eq_zero (hφ : IsSupplyFunction φ) {ψ : Fin n → NonnegativePriceVector n → ℝ}
    (hψ : ∀ j, IsValueExtension φ j (ψ j)) (p : NonnegativePriceVector n) :
    ∑ j, ψ j p = 0 := by
  refine PriceVector.denseRange_toNonnegative.induction_on p ?_ ?_
  · exact isClosed_eq (continuous_finsetSum _ (fun j _ => (hψ j).1)) continuous_const
  · intro q
    simpa only [fun j => (hψ j).2 q] using hφ.walras_law q

/-- Proposition 2.3(a). Each extended trade value is homogeneous of degree one,
including at boundary prices. -/
theorem value_scale (hφ : IsSupplyFunction φ) (hψi : IsValueExtension φ i ψi)
    (p : NonnegativePriceVector n) (a : ℝ) (ha : 0 < a) :
    ψi (p.scale a ha) = a * ψi p := by
  refine PriceVector.denseRange_toNonnegative.induction_on p ?_ ?_
  · exact isClosed_eq (hψi.1.comp (NonnegativePriceVector.continuous_scale a ha))
      (continuous_const.mul hψi.1)
  · intro q
    change ψi (q.scale a ha).toNonnegative = a * ψi q.toNonnegative
    rw [hψi.2, hψi.2, hφ.scale_invariant]
    exact mul_left_comm _ _ _

/-- Proposition 2.3(a), at the origin. Every extended trade value vanishes there. -/
theorem value_zero (hφ : IsSupplyFunction φ) (hψi : IsValueExtension φ i ψi) :
    ψi 0 = 0 := by
  have hscale : (0 : NonnegativePriceVector n).scale 2 zero_lt_two = 0 := by
    apply Subtype.ext
    funext j
    exact mul_zero _
  have h := hφ.value_scale hψi 0 2 zero_lt_two
  rw [hscale, two_mul] at h
  exact add_eq_left.mp h.symm

/-- Proposition 2.3(b). If token `i` has zero price, its extended trade value is at most zero. -/
theorem value_nonpos_of_price_zero (hφ : IsSupplyFunction φ) (hψi : IsValueExtension φ i ψi)
    (p : NonnegativePriceVector n) (hpi : p.val i = 0) : ψi p ≤ 0 := by
  obtain ⟨M, hM⟩ := hφ.bounded_above i
  have hbound : ψi p ≤ M * p.val i := by
    refine PriceVector.denseRange_toNonnegative.induction_on p ?_ ?_
    · exact isClosed_le hψi.1
        (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
    · intro q
      rw [hψi.2]
      exact mul_le_mul_of_nonneg_right (hM q) (q.property i).le
  simpa only [hpi, mul_zero] using hbound

end IsSupplyFunction

end Walraswap
