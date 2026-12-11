import Walraswap.Response
import Mathlib.Tactic.LinearCombination

/-! # The product-maximizing AMM in Example 2.8 -/

namespace Walraswap.Pairwise.ProductAMM

noncomputable section

variable (p : PriceVector 2) (x y : ℝ)

/-- Half the initial portfolio value buys each of the two optimal reserves. -/
def reserves : ℝ × ℝ :=
  let value := p.val 0 * x + p.val 1 * y
  (value / (2 * p.val 0), value / (2 * p.val 1))

/-- A feasible trade preserves portfolio value and leaves both reserves nonnegative. -/
def Feasible (u v : ℝ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ p.val 0 * (x - u) + p.val 1 * (y - v) = 0

theorem equal_values : p.val 0 * (reserves p x y).1 = p.val 1 * (reserves p x y).2 := by
  unfold reserves
  field_simp [(p.property 0).ne', (p.property 1).ne']

theorem feasible (hx : 0 < x) (hy : 0 < y) :
    Feasible p x y (reserves p x y).1 (reserves p x y).2 := by
  have hw := add_pos (mul_pos (p.property 0) hx) (mul_pos (p.property 1) hy)
  refine ⟨(div_pos hw (mul_pos zero_lt_two (p.property 0))).le,
    (div_pos hw (mul_pos zero_lt_two (p.property 1))).le, ?_⟩
  unfold reserves
  field_simp [(p.property 0).ne', (p.property 1).ne']
  ring

/-- Example 2.8. The equal-value reserves uniquely maximize the product under
the budget constraint. The product loss is proportional to a square. -/
theorem unique_maximum (hx : 0 < x) (hy : 0 < y) {u v : ℝ} (h : Feasible p x y u v) :
    u * v ≤ (reserves p x y).1 * (reserves p x y).2 ∧
      (u * v = (reserves p x y).1 * (reserves p x y).2 ↔ (u, v) = reserves p x y) := by
  let opt := reserves p x y
  have he : p.val 0 * opt.1 = p.val 1 * opt.2 := equal_values ..
  have budget := (feasible p x y hx hy).2.2
  change p.val 0 * (x - opt.1) + p.val 1 * (y - opt.2) = 0 at budget
  have hbalance : p.val 0 * (opt.1 - u) = p.val 1 * (v - opt.2) := by
    linarith only [budget, h.2.2]
  have gap : p.val 1 * (opt.1 * opt.2 - u * v) = p.val 0 * (opt.1 - u) ^ 2 := by
    linear_combination (opt.1 - u) * (-he) + u * hbalance
  have hp := p.property 1
  have hgap := mul_nonneg (p.property 0).le (sq_nonneg (opt.1 - u))
  change u * v ≤ opt.1 * opt.2 ∧ (u * v = opt.1 * opt.2 ↔ (u, v) = opt)
  refine ⟨sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hp).mp (gap.symm ▸ hgap)), ?_⟩
  constructor
  · intro heq
    rw [heq, sub_self, mul_zero] at gap
    have hu : opt.1 = u := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp gap.symm).resolve_left (p.property 0).ne'))
    rw [hu, sub_self, mul_zero] at hbalance
    have hv := sub_eq_zero.mp ((mul_eq_zero.mp hbalance.symm).resolve_left hp.ne')
    exact Prod.ext hu.symm hv
  · intro heq
    exact congrArg (fun z : ℝ × ℝ => z.1 * z.2) heq

/-- The net trades are precisely the two coordinates of the affine supply from Example 2.8. -/
theorem net_trades :
    (x - (reserves p x y).1, y - (reserves p x y).2) =
      (supply (affine (y / 2) (x / 2)) p 0, supply (affine (y / 2) (x / 2)) p 1) := by
  apply Prod.ext <;> simp [reserves, supply_zero, supply_one, affine, ratio] <;>
    field_simp [(p.property 0).ne', (p.property 1).ne'] <;> ring

end
end Walraswap.Pairwise.ProductAMM
