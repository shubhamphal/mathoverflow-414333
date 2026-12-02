module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.RepresentationTheory.Character

@[expose] public section

/-!
# Challenge: MathOverflow 414333 (Real-Character Kernels of Finite 2-Groups)

Pure-Mathlib statement module for independent kernel verification via `comparator`.
-/

namespace Mathoverflow414333

/-- The intersection of the kernels of the real-valued irreducible complex characters of `P`. -/
def realKernel (P : Type) [Group P] [Fintype P] : Set P :=
  {g | ∀ V : FDRep ℂ P, CategoryTheory.Simple V →
    (∀ h : P, (V.character h).im = 0) → V.ρ g = 1}

/-- `realKernel P` as a subgroup of `P`. -/
def realKernelSubgroup (P : Type) [Group P] [Fintype P] : Subgroup P where
  carrier := realKernel P
  one_mem' _ _ _ := map_one _
  mul_mem' {x y} hx hy V hS hR := by rw [map_mul, hx V hS hR, hy V hS hR, one_mul]
  inv_mem' {x} hx V hS hR := by
    calc V.ρ x⁻¹ = V.ρ x⁻¹ * 1 := (mul_one _).symm
      _ = V.ρ x⁻¹ * V.ρ x := by rw [hx V hS hR]
      _ = V.ρ (x⁻¹ * x) := (map_mul V.ρ x⁻¹ x).symm
      _ = 1 := by rw [inv_mul_cancel, map_one]

/-- Explicit finite `2`-group of order `2 ^ 25` with elementary abelian center whose
real-character kernel `realKernel P` is non-abelian. -/
theorem exists_counterexample_card_two_pow_25 :
    ∃ (P : Type) (_ : Group P) (_ : Fintype P),
      Fintype.card P = 2 ^ 25 ∧
      IsPGroup 2 P ∧
      (∀ z ∈ Subgroup.center P, z ^ 2 = 1) ∧
      ∃ x ∈ realKernel P, ∃ y ∈ realKernel P, x * y ≠ y * x := by
  sorry

/-- **Unbounded derived length of the real-character kernel.** For every `d : ℕ`, there exists a
finite `2`-group `P` whose center is elementary abelian (`∀ z ∈ Subgroup.center P, z ^ 2 = 1`)
such that the `d`-th derived subgroup `derivedSeries (realKernelSubgroup P) d` is nontrivial. -/
theorem exists_realKernel_derivedSeries_ne_bot (d : ℕ) :
    ∃ (P : Type) (_ : Group P) (_ : Fintype P),
      IsPGroup 2 P ∧
      (∀ z ∈ Subgroup.center P, z ^ 2 = 1) ∧
      derivedSeries (realKernelSubgroup P) d ≠ ⊥ := by
  sorry

/-- **Unbounded nilpotency class of the real-character kernel.** For every `c : ℕ`, there exists a
finite `2`-group `P` with elementary abelian center such that the `c`-th term of the lower central
series of `realKernelSubgroup P` is nontrivial. -/
theorem exists_realKernel_lowerCentralSeries_ne_bot (c : ℕ) :
    ∃ (P : Type) (_ : Group P) (_ : Fintype P),
      IsPGroup 2 P ∧
      (∀ z ∈ Subgroup.center P, z ^ 2 = 1) ∧
      Subgroup.lowerCentralSeries (⊤ : Subgroup (realKernelSubgroup P)) c ≠ ⊥ := by
  sorry

/-- **Negative resolution of MathOverflow 414333.** Not every finite `2`-group with elementary
abelian center has abelian real-character kernel. -/
theorem mathoverflow_414333 :
    ¬ ∀ (P : Type) [Group P] [Fintype P], IsPGroup 2 P →
      (∀ z ∈ Subgroup.center P, z ^ 2 = 1) →
      ∀ x ∈ realKernel P, ∀ y ∈ realKernel P, x * y = y * x := by
  sorry

end Mathoverflow414333

end
