import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

open Ideal

namespace Problem54

/--
Let \( A \) be a $\mathbb{Q}$-algebra.
Suppose that \( x \in A \) and \( D \in \operatorname{Der}(A) \) are such that \( Dx = 1 \) and
\( \bigcap_{n=1}^{\infty} x^n A = (0) \).
Show that \( x \) is a non-zero-divisor of \( A \).
-/
theorem not_zero_divisor_of_hausdorff_of_der_eq_one (A : Type) [CommRing A] [Algebra ℚ A]
    (x : A) (D : Derivation ℤ A A) (h_dx : D x = 1) (h_hausdorff : IsHausdorff (Ideal.span {x}) A) :
    x ∈ nonZeroDivisors A := by
  have h_pow : ∀ (n : ℕ) (z : A), x * z = 0 → ∃ w : A, z = x ^ n * w := by
    intro n
    induction n with
    | zero =>
      intro z _
      exact ⟨z, by simp⟩
    | succ n ih =>
      intro z hz
      obtain ⟨w, rfl⟩ := ih z hz
      have hprod : x ^ (n + 1) * w = 0 := by
        calc
          x ^ (n + 1) * w = x * (x ^ n * w) := by ring
          _ = 0 := hz
      have hder := congrArg D hprod
      rw [map_zero, D.leibniz, D.leibniz_pow, h_dx] at hder
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        add_tsub_cancel_right, mul_one] at hder
      have hrel : ((n : A) + 1) * (x ^ n * w) = x ^ n * (x * (-D w)) := by
        calc
          ((n : A) + 1) * (x ^ n * w)
              = (x ^ (n + 1) * D w + w * (((n : A) + 1) * x ^ n)) - x ^ (n + 1) * D w := by ring
          _ = 0 - x ^ (n + 1) * D w := by rw [hder]
          _ = x ^ n * (x * (-D w)) := by ring
      let u : A := algebraMap ℚ A ((n : ℚ) + 1)⁻¹
      have hu : u * ((n : A) + 1) = 1 := by
        have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
        have hq : ((n : ℚ) + 1)⁻¹ * ((n : ℚ) + 1) = 1 := inv_mul_cancel₀ hne
        have hmap := congrArg (algebraMap ℚ A) hq
        simpa [u, map_mul, map_add, map_natCast, map_one] using hmap
      refine ⟨-u * D w, ?_⟩
      calc
        x ^ n * w = 1 * (x ^ n * w) := by ring
        _ = (u * ((n : A) + 1)) * (x ^ n * w) := by rw [hu]
        _ = u * (((n : A) + 1) * (x ^ n * w)) := by ring
        _ = u * (x ^ n * (x * (-D w))) := by rw [hrel]
        _ = x ^ (n + 1) * (-u * D w) := by ring
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  have hxy : x * y = 0 := by rw [mul_comm, hy]
  apply h_hausdorff.haus y
  intro n
  rw [SModEq.zero]
  obtain ⟨w, rfl⟩ := h_pow n y hxy
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨w, rfl⟩

end Problem54
