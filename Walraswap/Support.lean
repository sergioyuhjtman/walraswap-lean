import Walraswap.SupplyFunction
import Mathlib.Tactic.Linarith

/-! # Supply functions supported on a set of tokens

Section 2.2. An embedding enumerates the selected tokens. -/

namespace Walraswap

noncomputable section

variable {m n : ℕ}

/-- Definition 2.9. Prices agreeing on the support give the same supply vector. -/
def SupportedOn (φ : PriceVector n → Fin n → ℝ) (s : Set (Fin n)) : Prop :=
  ∀ p q : PriceVector n, Set.EqOn p.val q.val s → φ p = φ q

/-- Proposition 2.10. Changing a price off the support in Walras's law forces
the corresponding supply quantity to vanish. -/
theorem SupportedOn.zero_off {φ : PriceVector n → Fin n → ℝ} {s : Set (Fin n)}
    (hs : SupportedOn φ s) (hφ : IsSupplyFunction φ) {j : Fin n} (hj : j ∉ s)
    (p : PriceVector n) : φ p j = 0 := by
  let q : PriceVector n := ⟨fun i => p.val i + if i = j then 1 else 0, fun i => by
    dsimp only
    split_ifs <;> linarith [p.property i]⟩
  have heq : φ q = φ p := hs q p (fun i hi => by
    change p.val i + (if i = j then 1 else 0) = _
    simp [ne_of_mem_of_not_mem hi hj])
  have hw := hφ.walras_law q
  rw [heq] at hw
  change ∑ i, φ p i * (p.val i + if i = j then 1 else 0) = 0 at hw
  simpa [mul_add, Finset.sum_add_distrib, hφ.walras_law, mul_ite] using hw

namespace Tokens

variable (e : Fin m ↪ Fin n)

/-- Keep just the prices of the selected tokens. -/
def project (p : PriceVector n) : PriceVector m :=
  ⟨p.val ∘ e, fun i => p.property (e i)⟩

private def closedProject (p : NonnegativePriceVector n) : NonnegativePriceVector m :=
  ⟨p.val ∘ e, fun i => p.property (e i)⟩

private theorem continuous_extendCoord {α : Type*} [TopologicalSpace α]
    {f : α → Fin m → ℝ} (hf : Continuous f) (c : ℝ) (j : Fin n) :
    Continuous (fun x => Function.extend e (f x) (fun _ => c) j) := by
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    simpa only [e.injective.extend_apply, Function.comp_def] using (continuous_apply i).comp hf
  · simpa only [Function.extend_apply' _ _ _ hj] using (continuous_const : Continuous (fun _ : α => c))

private theorem extend_pos (p : PriceVector m) (j : Fin n) :
    0 < Function.extend e p.val (fun _ => 1) j := by
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    simpa only [e.injective.extend_apply] using p.property i
  · simp [Function.extend_apply' _ _ _ h]

/-- A canonical lift with unit prices outside the selected tokens. -/
def lift (p : PriceVector m) : PriceVector n :=
  ⟨Function.extend e p.val (fun _ => 1), extend_pos e p⟩

private def closedLift (p : NonnegativePriceVector m) : NonnegativePriceVector n :=
  ⟨Function.extend e p.val (fun _ => 1), fun j => by
    by_cases h : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := h
      simpa only [e.injective.extend_apply] using p.property i
    · simp [Function.extend_apply' _ _ _ h]⟩

@[simp] theorem lift_apply (p : PriceVector m) (i : Fin m) : (lift e p).val (e i) = p.val i :=
  e.injective.extend_apply p.val (fun _ => 1) i

/-- Supply on selected tokens, evaluated at the canonical lift. -/
def restrict (φ : PriceVector n → Fin n → ℝ) (p : PriceVector m) (i : Fin m) :=
  φ (lift e p) (e i)

/-- Proposition 2.10. The choice of lift does not affect the restriction. -/
theorem restrict_eq {φ : PriceVector n → Fin n → ℝ} (hs : SupportedOn φ (Set.range e))
    (q : PriceVector n) : restrict e φ (project e q) = φ q ∘ e := by
  have heq : φ (lift e (project e q)) = φ q :=
    hs _ _ (by rintro _ ⟨i, rfl⟩; exact lift_apply ..)
  exact congrArg (· ∘ e) heq

theorem isSupplyFunction_restrict {φ : PriceVector n → Fin n → ℝ} (hφ : IsSupplyFunction φ)
    (hs : SupportedOn φ (Set.range e)) (hm : 2 ≤ m) : IsSupplyFunction (restrict e φ) where
  two_le := hm
  scale_invariant a ha p := by
    have h : φ (lift e (p.scale a ha)) = φ ((lift e p).scale a ha) := by
      apply hs
      rintro _ ⟨i, rfl⟩
      change (lift e (p.scale a ha)).val (e i) = a * (lift e p).val (e i)
      simp only [lift_apply, PriceVector.scale]
    rw [hφ.scale_invariant] at h
    exact congrArg (· ∘ e) h
  continuous := continuous_pi fun i => (continuous_apply (e i)).comp (hφ.continuous.comp
    ((continuous_pi (continuous_extendCoord e continuous_subtype_val 1)).subtype_mk _))
  walras_law p := by
    refine Eq.trans ?_ (hφ.walras_law (lift e p))
    apply Fintype.sum_of_injective e e.injective
    · intro j hj
      simp [hs.zero_off hφ hj]
    · intro i
      simp [restrict]
  bounded_above i := by
    obtain ⟨M, hM⟩ := hφ.bounded_above (e i)
    exact ⟨M, fun p => hM _⟩
  value_extends i := by
    obtain ⟨f, hf, heq⟩ := hφ.value_extends (e i)
    refine ⟨f ∘ closedLift e, hf.comp
      ((continuous_pi (continuous_extendCoord e continuous_subtype_val 1)).subtype_mk _), fun p => ?_⟩
    change f (lift e p).toNonnegative = _
    rw [heq, lift_apply]
    rfl

/-- Lemma 2.11. Project prices to the selected tokens and extend the output by zero. -/
def extend (φ : PriceVector m → Fin m → ℝ) (p : PriceVector n) : Fin n → ℝ :=
  Function.extend e (φ (project e p)) (fun _ => 0)

@[simp] theorem extend_apply (φ : PriceVector m → Fin m → ℝ) (p : PriceVector n) (i : Fin m) :
    extend e φ p (e i) = φ (project e p) i := e.injective.extend_apply ..

theorem extend_off {j : Fin n} (hj : j ∉ Set.range e) (φ : PriceVector m → Fin m → ℝ)
    (p : PriceVector n) : extend e φ p j = 0 := Function.extend_apply' _ _ _ hj

theorem supportedOn_extend (φ : PriceVector m → Fin m → ℝ) :
    SupportedOn (extend e φ) (Set.range e) := by
  intro p q h
  have heq : project e p = project e q := Subtype.ext (funext (fun i => h ⟨i, rfl⟩))
  simp only [extend, heq]

theorem isSupplyFunction_extend {φ : PriceVector m → Fin m → ℝ} (hφ : IsSupplyFunction φ) :
    IsSupplyFunction (extend e φ) where
  two_le := hφ.two_le.trans (by simpa using Fintype.card_le_of_injective e e.injective)
  scale_invariant a ha p := by
    change Function.extend e (φ ((project e p).scale a ha)) _ = _
    rw [hφ.scale_invariant]; rfl
  continuous := continuous_pi (continuous_extendCoord e (hφ.continuous.comp
    (by apply Continuous.subtype_mk; exact continuous_pi fun i =>
      (continuous_apply (e i)).comp continuous_subtype_val)) 0)
  walras_law p := by
    refine Eq.trans ?_ (hφ.walras_law (project e p))
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      simp [extend_off e hi]
    · intro i
      simp [project]
  bounded_above j := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      obtain ⟨M, hM⟩ := hφ.bounded_above i
      exact ⟨M, fun p => by simpa only [extend_apply] using hM (project e p)⟩
    · exact ⟨0, fun p => (extend_off e hj φ p).le⟩
  value_extends j := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      obtain ⟨f, hf, heq⟩ := hφ.value_extends i
      have hc : Continuous (closedProject e) := by
        apply Continuous.subtype_mk
        exact continuous_pi fun k => (continuous_apply (e k)).comp continuous_subtype_val
      refine ⟨f ∘ closedProject e, hf.comp hc, fun p => ?_⟩
      rw [extend_apply]
      exact heq (project e p)
    · exact ⟨fun _ => 0, continuous_const, fun p => by simp [extend_off e hj]⟩

theorem extend_restrict {φ : PriceVector n → Fin n → ℝ} (hφ : IsSupplyFunction φ)
    (hs : SupportedOn φ (Set.range e)) : extend e (restrict e φ) = φ := by
  funext p j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    rw [extend_apply]
    exact congrFun (restrict_eq e hs p) i
  · rw [extend_off e h, hs.zero_off hφ h]

end Tokens

/-- Definition 2.12. A supply function supported on a pair of distinct tokens. -/
def IsPairwise (φ : PriceVector n → Fin n → ℝ) : Prop :=
  IsSupplyFunction φ ∧ ∃ e : Fin 2 ↪ Fin n, SupportedOn φ (Set.range e)

theorem isPairwise_iff_exists_extension (φ : PriceVector n → Fin n → ℝ) :
    IsPairwise φ ↔ ∃ (e : Fin 2 ↪ Fin n) (g : PriceVector 2 → Fin 2 → ℝ),
      IsSupplyFunction g ∧ Tokens.extend e g = φ := by
  constructor
  · rintro ⟨hφ, e, hs⟩
    exact ⟨e, _, Tokens.isSupplyFunction_restrict e hφ hs le_rfl, Tokens.extend_restrict e hφ hs⟩
  · rintro ⟨e, g, hg, rfl⟩
    exact ⟨Tokens.isSupplyFunction_extend e hg, e, Tokens.supportedOn_extend e g⟩

end
end Walraswap
