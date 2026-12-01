import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.FieldTheory.Tower
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace Problem21

open Polynomial IntermediateField

/--
Let $F$ be a field and let $f(x) \in F[x]$ be an irreducible polynomial.
Suppose that $K$ is a splitting field for $f(x)$ over $F$ and assume that there exists an element
$\alpha \in K$ such that both $\alpha$ and $\alpha+1$ are roots of $f(x)$.
Prove that there exists an intermediate field $E$ between $K$ and $F$ such that $[K:E]$
is equal to the characteristic of $F$. (In particular, the characteristic of $F$ is not zero)
-/
theorem intermediateField_rank_eq_ringChar (F : Type) [Field F] (f : Polynomial F) (hf : Irreducible f)
    (K : Type) [Field K] [Algebra F K] (hK : f.IsSplittingField F K) (α : K)
    (hα : f.aeval α = 0) (hα1 : f.aeval (α + 1) = 0) :
    ∃ (E : IntermediateField F K), Module.rank E K = ringChar F := by
  haveI : f.IsSplittingField F K := hK
  haveI : Normal F K := Normal.of_isSplittingField f
  haveI : FiniteDimensional F K := Polynomial.IsSplittingField.finiteDimensional K f
  haveI : Fintype (K ≃ₐ[F] K) := AlgEquiv.fintype F K
  -- α and α + 1 are roots of the same irreducible, so they are conjugates.
  have hmin := minpoly.eq_of_irreducible (x := α) hf hα
  have hmin_eval : Polynomial.aeval (α + 1) (minpoly F α) = 0 := by
    rw [← hmin, aeval_mul (α + 1), hα1, zero_mul]
  have halg : IsAlgebraic F α := ⟨f, Irreducible.ne_zero hf, hα⟩
  obtain ⟨σ, hσ⟩ :=
    minpoly.exists_algEquiv_of_root' (x := α + 1) (y := α) halg hmin_eval
  -- Translation by 1 along the Galois orbit: σ^n(α) = α + n.
  have hiter : ∀ n : ℕ, (σ ^ n) α = α + (n : K) := by
    intro n
    induction n with
    | zero =>
        rw [pow_zero, AlgEquiv.one_apply, Nat.cast_zero, add_zero]
    | succ n ih =>
        rw [pow_succ, AlgEquiv.mul_apply, hσ, map_add (σ ^ n) α (1 : K), map_one (σ ^ n), ih,
          add_assoc, ← Nat.cast_succ]
  have hcast : (orderOf σ : K) = 0 := by
    have hfix := hiter (orderOf σ)
    rw [pow_orderOf_eq_one, AlgEquiv.one_apply] at hfix
    exact add_left_cancel <| show α + (orderOf σ : K) = α + 0 by
      rw [add_zero]
      exact hfix.symm
  have hdiv : ringChar F ∣ orderOf σ := by
    rw [Algebra.ringChar_eq F K]
    exact ringChar.dvd hcast
  -- The additive order of 1 divides orderOf σ, so a power has order exactly ringChar F.
  let τ : K ≃ₐ[F] K := σ ^ (orderOf σ / ringChar F)
  have hτdef : τ = σ ^ (orderOf σ / ringChar F) := rfl
  have hτ : orderOf τ = ringChar F := by
    rw [hτdef]
    exact orderOf_pow_orderOf_div (x := σ) (n := ringChar F)
      (Nat.ne_of_gt (orderOf_pos σ)) hdiv
  let E : IntermediateField F K := fixedField (Subgroup.zpowers τ)
  have hE : E = fixedField (Subgroup.zpowers τ) := rfl
  have hfin : Module.finrank E K = ringChar F := by
    rw [hE, finrank_fixedField_eq_card, Nat.card_zpowers, hτ]
  haveI : FiniteDimensional E K := Module.Finite.right F E K
  refine ⟨E, ?_⟩
  rw [← Module.finrank_eq_rank, hfin]

end Problem21
