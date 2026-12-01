import Mathlib.Algebra.Quaternion
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FinCases

namespace Problem8

open Quaternion

noncomputable def scaleEquiv {a b u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ℍ[ℝ, a * u ^ 2, b * v ^ 2] ≃ₐ[ℝ] ℍ[ℝ, a, b] where
  toFun x := ⟨x.1, u * x.2, v * x.3, u * v * x.4⟩
  invFun y := ⟨y.1, u⁻¹ * y.2, v⁻¹ * y.3, (u * v)⁻¹ * y.4⟩
  left_inv x := by
    ext <;> dsimp <;> field_simp [hu, hv]
  right_inv y := by
    ext <;> dsimp <;> field_simp [hu, hv]
  map_mul' x y := by
    ext <;> simp <;> ring
  map_add' x y := by
    ext <;> simp <;> ring
  commutes' r := by
    ext <;> simp [QuaternionAlgebra.algebraMap_eq]

noncomputable def splitPosEquiv {b : ℝ} (hb : b ≠ 0) :
    ℍ[ℝ, 1, b] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun x := ![![x.1 + x.2, x.3 + x.4], ![b * (x.3 - x.4), x.1 - x.2]]
  invFun M := ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / 2,
    (M 0 1 + b⁻¹ * M 1 0) / 2, (M 0 1 - b⁻¹ * M 1 0) / 2⟩
  left_inv x := by
    ext <;> dsimp <;> field_simp [hb] <;> ring
  right_inv M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [hb] <;> ring
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

noncomputable def castEquiv {a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    ℍ[ℝ, a₁, b₁] ≃ₐ[ℝ] ℍ[ℝ, a₂, b₂] := by
  subst ha; subst hb; exact AlgEquiv.refl

/--
Let $A, B \in \mathbb{Q}^\times$ be rational numbers. Consider the quaternion ring
$$
D_{A, B, \mathbb{R}} = \{a+b\boldsymbol{i} +c\boldsymbol{j}+d\boldsymbol{k}\;|\; a,b,c,d \in
\mathbb{R}\}$$
in which the multiplication satisfies relations: $\boldsymbol{i}^2 = A$, $\boldsymbol{j}^ 2 = B$,
and $\boldsymbol{i}\boldsymbol{j}= -\boldsymbol{j}\boldsymbol{i} = \boldsymbol{k}$.
Show that $D_{A, B, \mathbb{R}}$ is either isomorphic to $\mathbb{H}$ (Hamilton quaternion) or
isomorphic to $\mathrm{Mat}_{2\times 2}(\mathbb{R})$ as $\mathbb{R}$-algebras.
-/
theorem quaternionAlgebra_isomorphic_to_matrix_ring_or_quaternion_ring
    (A B : ℚ) (ha : A ≠ 0) (hb : B ≠ 0) :
    ((Nonempty (ℍ[ℝ, A, B] ≃ₐ[ℝ] ℍ[ℝ, -1, -1])) ∨ (Nonempty (ℍ[ℝ, A, B] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)))
    ∧ IsEmpty (Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ] ℍ[ℝ, -1, -1]) := by
  refine ⟨?_, ?_⟩
  · have haR : (A : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha
    have hbR : (B : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
    rcases lt_or_gt_of_ne haR with ha_neg | ha_pos
    · rcases lt_or_gt_of_ne hbR with hb_neg | hb_pos
      · left
        have hu_pos : 0 < -(A : ℝ) := neg_pos.mpr ha_neg
        have hv_pos : 0 < -(B : ℝ) := neg_pos.mpr hb_neg
        have hu_ne : Real.sqrt (-(A : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr hu_pos
        have hv_ne : Real.sqrt (-(B : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr hv_pos
        have hA : (A : ℝ) = (-1 : ℝ) * (Real.sqrt (-(A : ℝ))) ^ 2 := by
          rw [Real.sq_sqrt (le_of_lt hu_pos)]
          ring
        have hB : (B : ℝ) = (-1 : ℝ) * (Real.sqrt (-(B : ℝ))) ^ 2 := by
          rw [Real.sq_sqrt (le_of_lt hv_pos)]
          ring
        rw [hA, hB]
        exact ⟨scaleEquiv hu_ne hv_ne⟩
      · right
        have hv_ne : Real.sqrt (B : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hb_pos
        have hB : (B : ℝ) = (1 : ℝ) * (Real.sqrt (B : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (le_of_lt hb_pos)]
          ring
        have hA : (A : ℝ) = (A : ℝ) * 1 ^ 2 := by ring
        have e1 : ℍ[ℝ, (A : ℝ), (B : ℝ)] ≃ₐ[ℝ] ℍ[ℝ, (A : ℝ), 1] :=
          (castEquiv hA hB).trans (scaleEquiv one_ne_zero hv_ne)
        exact ⟨e1.trans ((QuaternionAlgebra.swapEquiv (A : ℝ) 1).trans (splitPosEquiv haR))⟩
    · right
      have hu_ne : Real.sqrt (A : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr ha_pos
      have hA : (A : ℝ) = (1 : ℝ) * (Real.sqrt (A : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt ha_pos)]
        ring
      have hB : (B : ℝ) = (B : ℝ) * 1 ^ 2 := by ring
      have e1 : ℍ[ℝ, (A : ℝ), (B : ℝ)] ≃ₐ[ℝ] ℍ[ℝ, 1, (B : ℝ)] :=
        (castEquiv hA hB).trans (scaleEquiv hu_ne one_ne_zero)
      exact ⟨e1.trans (splitPosEquiv hbR)⟩
  · refine ⟨fun e => ?_⟩
    let E00 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
    let E11 : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![0, 1]]
    have hmul : E00 * E11 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E00, E11, Matrix.mul_apply, Fin.sum_univ_two]
    have hE00 : E00 ≠ 0 := by
      intro h0
      have : E00 0 0 = 0 := by rw [h0]; rfl
      exact one_ne_zero this
    have hE11 : E11 ≠ 0 := by
      intro h0
      have : E11 1 1 = 0 := by rw [h0]; rfl
      exact one_ne_zero this
    have hprod : (e E00 : ℍ[ℝ]) * (e E11 : ℍ[ℝ]) = (0 : ℍ[ℝ]) := by
      change e E00 * e E11 = 0
      rw [← map_mul, hmul, map_zero]
    haveI : NoZeroDivisors ℍ[ℝ, -1, -1] := inferInstanceAs (NoZeroDivisors ℍ[ℝ])
    rcases mul_eq_zero.mp hprod with h0 | h1
    · exact hE00 (e.injective (h0.trans (map_zero e).symm))
    · exact hE11 (e.injective (h1.trans (map_zero e).symm))

end Problem8
