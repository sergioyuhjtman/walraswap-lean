import Mathlib.Topology.Instances.Real.Lemmas

/-! # Price vectors

The price spaces from the notation preceding Section 2 of the Walraswap paper.
`Fin n` indexes the tokens.
-/

namespace Walraswap

/-- The paper's price space: vectors with a strictly positive price for every token. -/
abbrev PriceVector (n : ℕ) := {p : Fin n → ℝ // ∀ i, 0 < p i}

/-- The closed price orthant, including the zero vector. -/
abbrev NonnegativePriceVector (n : ℕ) := {p : Fin n → ℝ // ∀ i, 0 ≤ p i}

/-- Multiply all prices by the same positive scalar. -/
def PriceVector.scale {n : ℕ} (p : PriceVector n) (a : ℝ) (ha : 0 < a) : PriceVector n :=
  ⟨fun i => a * p.val i, fun i => mul_pos ha (p.property i)⟩

/-- Regard a strictly positive price vector as a nonnegative one. -/
def PriceVector.toNonnegative {n : ℕ} (p : PriceVector n) : NonnegativePriceVector n :=
  ⟨p.val, fun i => (p.property i).le⟩

/-- The origin of the closed price orthant. -/
instance {n : ℕ} : Zero (NonnegativePriceVector n) := ⟨⟨0, fun _ => le_rfl⟩⟩

/-- Multiply every coordinate of a nonnegative price vector by a positive scalar. -/
def NonnegativePriceVector.scale {n : ℕ} (p : NonnegativePriceVector n) (a : ℝ)
    (ha : 0 < a) : NonnegativePriceVector n :=
  ⟨fun i => a * p.val i, fun i => mul_nonneg ha.le (p.property i)⟩

/-- Scaling by a fixed positive factor is continuous on the closed orthant. -/
theorem NonnegativePriceVector.continuous_scale {n : ℕ} (a : ℝ) (ha : 0 < a) :
    Continuous (fun p : NonnegativePriceVector n => p.scale a ha) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i =>
    continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)

/-- Strictly positive prices are dense in the closed price orthant. -/
theorem PriceVector.denseRange_toNonnegative {n : ℕ} :
    DenseRange (PriceVector.toNonnegative (n := n)) := by
  intro p
  rw [closure_subtype, ← Set.range_comp]
  have hrange : Set.range (Subtype.val ∘ PriceVector.toNonnegative (n := n)) =
      Set.univ.pi (fun _ : Fin n => Set.Ioi (0 : ℝ)) := by
    ext q
    constructor
    · rintro ⟨r, rfl⟩ i _
      exact r.property i
    · intro hq
      exact ⟨⟨q, fun i => hq i (Set.mem_univ i)⟩, rfl⟩
  rw [hrange, mem_closure_pi]
  intro i _
  simpa only [closure_Ioi, Set.mem_Ici] using p.property i

end Walraswap
