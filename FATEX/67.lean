import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Set.Finite.Range
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

namespace Problem67

open scoped TensorProduct

open Algebra.TensorProduct

/-- Constant-coefficient projection, as a `k`-algebra homomorphism. -/
def constCoeffAlg {σ : Type*} {k : Type*} [Field k] : MvPowerSeries σ k →ₐ[k] k where
  toRingHom := MvPowerSeries.constantCoeff
  commutes' r := by simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C]

@[simp] lemma constCoeffAlg_apply {σ : Type*} {k : Type*} [Field k] (f : MvPowerSeries σ k) :
    constCoeffAlg f = MvPowerSeries.constantCoeff f := rfl

/--
Let $A$ be the ring $k[[x_1, \dots, x_n]]$, where $k$ is a field, $n \in \mathbb{N}$, $n \ne 0$.
Show that there is \textbf{no} isomorphism
    \[
    A \otimes_k A \cong k[[x_1, \dots, x_n, y_1, \dots, y_n]].
    \]
-/
theorem isEmpty_mvPowerSeries_tensor_mvPowerSeries_algEquiv
    {k : Type} [Field k] (n : ℕ) (hn : n ≠ 0) :
    IsEmpty ((MvPowerSeries (Fin n) k) ⊗[k] (MvPowerSeries (Fin n) k) ≃ₐ[k]
    (MvPowerSeries (Fin (n + n)) k)) := by
  -- `MvPowerSeries` over a field is local. The tensor product is not: along one variable
  -- `x`, both `x ⊗ x` and `1 - x ⊗ x` fail to be units. The second failure is the finite-rank
  -- obstruction for `∑ x^i ⊗ x^i`.
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  set x : MvPowerSeries (Fin n) k := MvPowerSeries.X i₀ with hx
  set a : MvPowerSeries (Fin n) k ⊗[k] MvPowerSeries (Fin n) k := x ⊗ₜ[k] x with ha
  have hlin : LinearIndependent k fun q : ℕ => x ^ q := by
    rw [linearIndependent_iff']
    intro s c hsum q hq
    have hc := congr_arg (⇑(MvPowerSeries.coeff (Finsupp.single i₀ q))) hsum
    rw [map_sum, MvPowerSeries.coeff_zero] at hc
    have hterm (r : ℕ) :
        MvPowerSeries.coeff (Finsupp.single i₀ q) (c r • x ^ r) =
          if r = q then c r else 0 := by
      rw [hx, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X_pow]
      by_cases hr : r = q
      · rw [hr, if_pos rfl, mul_one, if_pos rfl]
      · rw [if_neg (Ne.symm ((Finsupp.single_injective i₀).ne hr)), mul_zero, if_neg hr]
    have hvanish : ∀ r ∈ s, r ≠ q → (if r = q then c r else 0) = 0 := by
      intro r _ hr
      rw [if_neg hr]
    rw [Finset.sum_congr rfl (fun r hr => hterm r),
      Finset.sum_eq_single_of_mem q hq hvanish] at hc
    rw [if_pos rfl] at hc
    exact hc
  have not_unit_a : ¬ IsUnit a := by
    intro hu
    have hzero : productMap constCoeffAlg constCoeffAlg a = 0 := by
      simp only [ha, hx, productMap_apply_tmul, constCoeffAlg_apply,
        MvPowerSeries.constantCoeff_X, zero_mul]
    have hunit : IsUnit (productMap constCoeffAlg constCoeffAlg a) :=
      IsUnit.map (productMap constCoeffAlg constCoeffAlg) hu
    rw [hzero] at hunit
    exact not_isUnit_zero hunit
  have not_unit_one_sub : ¬ IsUnit (1 - a) := by
    intro h
    let z : MvPowerSeries (Fin n) k ⊗[k] MvPowerSeries (Fin n) k := h.unit.inv
    have hz : (1 - a) * z = 1 := by
      unfold z
      exact h.mul_val_inv
    let slice : ℕ → (MvPowerSeries (Fin n) k ⊗[k] MvPowerSeries (Fin n) k →ₗ[k]
        MvPowerSeries (Fin n) k) := fun q =>
      TensorProduct.lift (LinearMap.smulRightₗ (M := MvPowerSeries (Fin n) k)
        (M₂ := MvPowerSeries (Fin n) k) (MvPowerSeries.coeff (Finsupp.single i₀ q)))
    have slice_tmul (q : ℕ) (f g : MvPowerSeries (Fin n) k) :
        slice q (f ⊗ₜ[k] g) =
          MvPowerSeries.coeff (Finsupp.single i₀ q) g • f := by
      dsimp only [slice]
      rw [TensorProduct.lift.tmul]
      rfl
    have coeff_X_mul (q : ℕ) (g : MvPowerSeries (Fin n) k) :
        MvPowerSeries.coeff (Finsupp.single i₀ (q + 1)) (MvPowerSeries.X i₀ * g) =
          MvPowerSeries.coeff (Finsupp.single i₀ q) g := by
      unfold MvPowerSeries.X
      rw [MvPowerSeries.coeff_monomial_mul]
      have hle : Finsupp.single i₀ 1 ≤ Finsupp.single i₀ (q + 1) :=
        Finsupp.single_le_single.mpr (Nat.le_add_left 1 q)
      rw [if_pos hle, one_mul]
      have hsub : Finsupp.single i₀ (q + 1) - Finsupp.single i₀ 1 =
          Finsupp.single i₀ q := by
        rw [← Finsupp.single_tsub, Nat.add_sub_cancel]
      rw [hsub]
    have hrec (q : ℕ) (t : MvPowerSeries (Fin n) k ⊗[k] MvPowerSeries (Fin n) k) :
        slice (q + 1) (a * t) = x * slice q t := by
      induction t using TensorProduct.induction_on with
      | zero =>
        rw [mul_zero, map_zero, map_zero, mul_zero]
      | tmul f g =>
        rw [ha, tmul_mul_tmul, slice_tmul, slice_tmul, coeff_X_mul, ← mul_smul_comm]
      | add t₁ t₂ ih₁ ih₂ =>
        rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]
    have hslice0 (t : MvPowerSeries (Fin n) k ⊗[k] MvPowerSeries (Fin n) k) :
        slice 0 (a * t) = 0 := by
      induction t using TensorProduct.induction_on with
      | zero =>
        rw [mul_zero, map_zero]
      | tmul f g =>
        rw [ha, tmul_mul_tmul, slice_tmul, hx, Finsupp.single_zero,
          MvPowerSeries.coeff_zero_X_mul, zero_smul]
      | add t₁ t₂ ih₁ ih₂ =>
        rw [mul_add, map_add, ih₁, ih₂, add_zero]
    have slice_one (q : ℕ) : slice q 1 = if q = 0 then 1 else 0 := by
      rw [one_def, slice_tmul]
      by_cases hq : q = 0
      · subst hq
        rw [Finsupp.single_zero, MvPowerSeries.coeff_zero_one, one_smul, if_pos rfl]
      · rw [MvPowerSeries.coeff_one, if_neg ((Finsupp.single_eq_zero).not.mpr hq),
          zero_smul, if_neg hq]
    have hslice_pow (q : ℕ) : slice q z = x ^ q := by
      induction q with
      | zero =>
        have h0 : slice 0 z = 1 := by
          have thisEq := congr_arg (⇑(slice 0)) hz
          rw [sub_mul, one_mul, map_sub, hslice0 z, sub_zero, slice_one, if_pos rfl] at thisEq
          exact thisEq
        rw [h0, pow_zero]
      | succ q ih =>
        have h1 : slice (q + 1) z = x * slice q z := by
          have thisEq := congr_arg (⇑(slice (q + 1))) hz
          rw [sub_mul, one_mul, map_sub, hrec q z, slice_one, if_neg (Nat.succ_ne_zero q),
            sub_eq_zero] at thisEq
          exact thisEq
        rw [h1, ih, pow_succ']
    obtain ⟨r, f, g, hzsum⟩ := TensorProduct.exists_sum_tmul_eq z
    haveI : Module.Finite k (Submodule.span k (Set.range f)) :=
      Module.Finite.of_fg (Submodule.fg_span (Set.finite_range f))
    have hmem (q : ℕ) : x ^ q ∈ Submodule.span k (Set.range f) := by
      rw [← hslice_pow q, hzsum, map_sum]
      simp_rw [slice_tmul]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hindepSpan : LinearIndependent k (fun q : ℕ =>
        (⟨x ^ q, hmem q⟩ : Submodule.span k (Set.range f))) := by
      refine LinearIndependent.of_comp (Submodule.span k (Set.range f)).subtype ?_
      have hcomp :
          (Submodule.span k (Set.range f)).subtype ∘
            (fun q : ℕ => (⟨x ^ q, hmem q⟩ : Submodule.span k (Set.range f))) =
          fun q => x ^ q := by
        ext q
        rfl
      rw [hcomp]
      exact hlin
    have hfinite : Finite ℕ := LinearIndependent.finite hindepSpan
    exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ) hfinite
  constructor
  intro e
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (e a) with h | h
  · exact not_unit_a ((MulEquiv.isUnit_map e).mp h)
  · apply not_unit_one_sub
    apply (MulEquiv.isUnit_map e).mp
    rw [map_sub e 1 a, map_one e]
    exact h

end Problem67
