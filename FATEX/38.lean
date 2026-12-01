import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Ring

open Polynomial DualNumber Ideal

namespace Problem38

/- `DualNumber k` has two `Semiring` instances: `TrivSqZeroExt.semiring` and the
semiring projected out of `TrivSqZeroExt.commRing`. In Lean 4.28 those are not
definitionally equal, so `k[ε][X]` and `AdjoinRoot` land in different polynomial
types. Pin both to the semiring carried by `CommRing (DualNumber k)`. -/
section Pin

variable (k : Type) [Field k]

local instance (priority := 2000) : Semiring (DualNumber k) :=
  (inferInstance : CommRing (DualNumber k)).toSemiring

local instance (priority := 2000) : CommSemiring (DualNumber k) :=
  (inferInstance : CommRing (DualNumber k)).toCommSemiring

/--
Let \( k \) be a field, and let \( R = k[t]/(t^2) \). Set
\[
p(x) = tx^3 + tx^2 - x^2 - x \in R[x].
\]
Let \( S = R[x]/(p) \).
The `R`-module structure is the quotient algebra structure (`Ideal.Quotient.algebra`),
not a second `Module.compHom` instance.
-/
abbrev S : Type :=
  (DualNumber k)[X] ⧸
    span {((C ε) * X ^ 3 + (C ε) * X ^ 2 - X ^ 2 - X : (DualNumber k)[X])}

lemma span_eq_span_monic :
    span ({((C ε) * X ^ 3 + (C ε) * X ^ 2 - X ^ 2 - X : (DualNumber k)[X])} :
        Set ((DualNumber k)[X])) =
      span ({(X ^ 2 + X : (DualNumber k)[X])} : Set ((DualNumber k)[X])) := by
  have heps2 : (C (ε : DualNumber k)) * C (ε : DualNumber k) = (0 : (DualNumber k)[X]) := by
    rw [← map_mul, eps_mul_eps, map_zero]
  apply le_antisymm
  · rw [span_singleton_le_iff_mem, mem_span_singleton']
    refine ⟨C ε * X - (1 : (DualNumber k)[X]), ?_⟩
    ring
  · rw [span_singleton_le_iff_mem, mem_span_singleton']
    refine ⟨-C ε * X - (1 : (DualNumber k)[X]), ?_⟩
    have hmul :
        (-C ε * X - (1 : (DualNumber k)[X])) *
            (C ε * X ^ 3 + C ε * X ^ 2 - X ^ 2 - X) =
          (X ^ 2 + X) - (C ε * C ε) * (X ^ 4 + X ^ 3) := by ring
    rw [hmul, heps2, zero_mul, sub_zero]

lemma monic_X_sq_add_X :
    ((X ^ 2 + X : (DualNumber k)[X])).Monic := by
  have hdeg : ((X : (DualNumber k)[X])).degree < ((X ^ 2 : (DualNumber k)[X])).degree := by
    rw [degree_X_pow, degree_X]
    exact WithBot.coe_lt_coe.mpr (by decide)
  exact (monic_X_pow 2).add_of_left hdeg

lemma natDegree_X_sq_add_X :
    ((X ^ 2 + X : (DualNumber k)[X])).natDegree = 2 := by
  have hdeg : ((X : (DualNumber k)[X])).degree < ((X ^ 2 : (DualNumber k)[X])).degree := by
    rw [degree_X_pow, degree_X]
    exact WithBot.coe_lt_coe.mpr (by decide)
  rw [natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]

/--
Let \( k \) be a field, and let \( R = k[t]/(t^2) \). Set
\[
p(x) = tx^3 + tx^2 - x^2 - x \in R[x].
\]
Show that \( S = R[x]/(p) \) is a free \( R \)-module of rank \( 2 \).
-/
theorem free_dualNumber_and_rank_eq_2 :
    Module.Free (DualNumber k) (S k) ∧ Module.rank (DualNumber k) (S k) = 2 := by
  let g : (DualNumber k)[X] := X ^ 2 + X
  have hg_monic : g.Monic := monic_X_sq_add_X k
  have hg_deg : g.natDegree = 2 := natDegree_X_sq_add_X k
  let e : (S k) ≃ₐ[DualNumber k] AdjoinRoot g :=
    quotientEquivAlgOfEq (DualNumber k) (span_eq_span_monic k)
  let b : Module.Basis (Fin g.natDegree) (DualNumber k) (S k) :=
    (AdjoinRoot.powerBasis' hg_monic).basis.map e.symm.toLinearEquiv
  refine ⟨Module.Free.of_basis b, ?_⟩
  rw [rank_eq_card_basis b, Fintype.card_fin, hg_deg]
  rfl

end Pin

end Problem38
