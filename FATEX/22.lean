import Mathlib.Algebra.Ring.CharZero
import Mathlib.Algebra.Ring.Commute
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

namespace Problem22

/--
Let $F$ be a field with $\mathbb{Q} \subseteq F \subseteq \mathbb{C}$, where $F/\mathbb{Q}$
is a finite \emph{abelian} Galois extension. Prove that $F$ contains only finitely many algebraic
integers (i.e. elements in $F$ whose minimal polynomial over $\mathbb{Q}$ have coefficients in
$\mathbb{Z}$) having absolute value $1$, and each of the algebraic integers is a root of unity.
-/
theorem finite_algebraic_integers_of_finite_module
    (F : IntermediateField ℚ ℂ) (h_fin : Module.Finite ℚ F) [IsGalois ℚ F]
    (h : IsMulCommutative (F ≃ₐ[ℚ] F)) : {x : F | IsIntegral ℤ x ∧ ‖(x : ℂ)‖ = 1}.Finite ∧
    (∀ x : F, IsIntegral ℤ x → ‖(x : ℂ)‖ = 1 → ∃ n,  x ^ n = 1) := by
  haveI : CharZero F := (algebraMap F ℂ).charZero
  haveI : NumberField F := @NumberField.mk _ _ inferInstance h_fin
  haveI := h
  let χ : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  let τ : F ≃ₐ[ℚ] F := χ.restrictNormal F
  have hτ (y : F) : (τ y : ℂ) = starRingEnd ℂ (y : ℂ) := by
    have hcomm :
        algebraMap F ℂ (χ.restrictNormal F y) = χ (algebraMap F ℂ y) :=
      AlgEquiv.restrictNormal_commutes (F := ℚ) (K₁ := ℂ) (K₂ := ℂ) (χ := χ) (E := F) y
    change algebraMap F ℂ (τ y) = starRingEnd ℂ (algebraMap F ℂ y)
    rw [show τ y = χ.restrictNormal F y from rfl, hcomm]
    rw [show χ = Complex.conjAe.restrictScalars ℚ from rfl, AlgEquiv.restrictScalars_apply,
      Complex.conjAe_coe, starRingEnd_apply]
  have hAll (x : F) (hx : ‖(x : ℂ)‖ = 1) (φ : F →+* ℂ) : ‖φ x‖ = 1 := by
    have hxτ : x * τ x = 1 := by
      apply Subtype.val_injective
      rw [IntermediateField.coe_mul, IntermediateField.coe_one, hτ x, Complex.mul_conj', hx]
      simp [one_pow, Complex.ofReal_one]
    let ψ : F →ₐ[ℚ] ℂ := φ.toRatAlgHom
    let e := Normal.algHomEquivAut ℚ ℂ F
    let σ : F ≃ₐ[ℚ] F := e ψ
    have hψ : e.symm σ = ψ := e.symm_apply_apply ψ
    have hσx : (σ x : ℂ) = φ x := by
      calc
        (σ x : ℂ) = (e.symm σ) x := by
          simp [e, Normal.algHomEquivAut, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
            IntermediateField.algebraMap_apply]
        _ = ψ x := congrArg (fun f : F →ₐ[ℚ] ℂ => f x) hψ
        _ = φ x := rfl
    have hcomm : τ (σ x) = σ (τ x) := by
      simpa [AlgEquiv.mul_apply] using
        congrArg (fun f : F ≃ₐ[ℚ] F => f x) (mul_comm τ σ)
    have hprod : (σ x : ℂ) * starRingEnd ℂ (σ x : ℂ) = 1 := by
      rw [← hτ (σ x), hcomm, ← IntermediateField.coe_mul, ← map_mul σ, hxτ, map_one,
        IntermediateField.coe_one]
    have hsq : ‖(σ x : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm]
      apply Complex.ofReal_injective
      rw [Complex.ofReal_one, Complex.normSq_eq_conj_mul_self, mul_comm]
      exact hprod
    rw [← hσx]
    rcases sq_eq_one_iff.mp hsq with hnorm | hnorm
    · exact hnorm
    · have hle : (1 : ℝ) ≤ 0 := by
        have hneg : (0 : ℝ) ≤ -1 := by simpa [hnorm] using norm_nonneg (σ x : ℂ)
        have := add_le_add_right hneg 1
        simpa using this
      exact absurd hle (not_le.mpr zero_lt_one)
  refine ⟨?_, ?_⟩
  · refine (NumberField.Embeddings.finite_of_norm_le F ℂ (1 : ℝ)).subset ?_
    intro x hx
    exact ⟨hx.1, fun φ => le_of_eq (hAll x hx.2 φ)⟩
  · intro x hxint hxnorm
    obtain ⟨n, -, hn⟩ :=
      NumberField.Embeddings.pow_eq_one_of_norm_eq_one F ℂ hxint (hAll x hxnorm)
    exact ⟨n, hn⟩

end Problem22
