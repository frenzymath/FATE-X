import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.Ring

namespace Problem13

-- /--
-- Let $(R,+,\cdot)$ be a (not necessarily commutative) ring.
-- If we know that $R$ is not a field and $x^2=x$ for any $x\in R,$
-- where $x$ is not invertible. Prove that $x^2=x$ for any $x.$
-- -/
-- theorem sq_eq_self_of_not_unit {R : Type} [Ring R] (h : ¬ IsField R)
--     (h2 : ∀ x : R, ¬ IsUnit x → x^2 = x) (x : R) : x^2 = x
theorem sq_eq_self_of_not_unit_false :
    ¬ ∀ {R : Type} [Ring R], ¬ IsField R →
      (∀ x : R, ¬ IsUnit x → x^2 = x) → ∀ x : R, x^2 = x := by
  intro claim
  let i : Quaternion ℚ := ⟨0, 1, 0, 0⟩
  let j : Quaternion ℚ := ⟨0, 0, 1, 0⟩
  have i_re : i.re = 0 := rfl
  have i_imI : i.imI = 1 := rfl
  have i_imJ : i.imJ = 0 := rfl
  have i_imK : i.imK = 0 := rfl
  have j_re : j.re = 0 := rfl
  have j_imI : j.imI = 0 := rfl
  have j_imJ : j.imJ = 1 := rfl
  have j_imK : j.imK = 0 := rfl
  have ij_imK : (i * j).imK = 1 := by
    simp [Quaternion.imK_mul, i, j]
  have ji_imK : (j * i).imK = -1 := by
    simp [Quaternion.imK_mul, i, j]
  have notField : ¬ IsField (Quaternion ℚ) := by
    intro hF
    have hcomm : i * j = j * i := hF.mul_comm i j
    have hK : (i * j).imK = (j * i).imK :=
      congrArg (fun q : Quaternion ℚ => q.imK) hcomm
    rw [ij_imK, ji_imK] at hK
    have hZ : (1 : ℤ) = -1 := by
      have hnum : (1 : ℚ).num = (-(1 : ℚ)).num := congrArg Rat.num hK
      rw [Rat.num_one, Rat.num_neg_eq_neg_num, Rat.num_one] at hnum
      exact hnum
    have hstep : (1 : ℤ) + 1 = -1 + 1 := congrArg (· + 1) hZ
    have htwo : (2 : ℤ) = 0 := by
      calc
        (2 : ℤ) = 1 + 1 := one_add_one_eq_two.symm
        _ = -1 + 1 := hstep
        _ = 0 := neg_add_cancel 1
    exact NeZero.ne (2 : ℤ) htwo
  have nonunits : ∀ x : Quaternion ℚ, ¬ IsUnit x → x^2 = x := by
    intro x hx
    cases Classical.em (x = 0) with
    | inl hx0 =>
      rw [hx0, pow_two, zero_mul]
    | inr hne =>
      exact absurd (isUnit_iff_ne_zero.mpr hne) hx
  have sq_i : i^2 = i := claim notField nonunits i
  have ii_imI : (i * i).imI = 0 := by
    simp [Quaternion.imI_mul, i]
  have hQ : (0 : ℚ) = 1 := by
    have h : (i * i).imI = i.imI :=
      congrArg (fun q : Quaternion ℚ => q.imI) (by simpa [pow_two] using sq_i)
    rw [ii_imI, i_imI] at h
    exact h
  have hZ : (0 : ℤ) = 1 := by
    have hnum := congrArg Rat.num hQ
    rw [Rat.num_zero, Rat.num_one] at hnum
    exact hnum
  exact NeZero.ne' (1 : ℤ) hZ

end Problem13
