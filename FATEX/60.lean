import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Set.CoeSort
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.PrincipalIdealDomain

namespace Problem60

open Problem60

/--
For a Noetherian domain \( R \), we say that an ideal \( I \subset R \) is invertible if
it is it not the zero ideal and there exists an ideal \( N \) such that \( N \cdot I \) is principal
and \( N \) is not the zero ideal.
-/
def Ideal.Invertible {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) : Prop :=
    I ≠ ⊥ ∧ ∃ (N : Ideal R), (N * I).IsPrincipal ∧ N ≠ ⊥

/-
Original statement, kept as a comment. It is not proved.

Let $R$ be a Noetherian domain, and suppose that for every maximal ideal $P$ of $R$ the ring $R_P$
is factorial. Let $I \subset R$ be an ideal. Prove that $I$ is an invertible module iff
$I$ has pure codimension $1$. (We say that an ideal $I$ in a ring $R$ has pure codimension $1$ if
every associated prime ideal of $I$ has codimension $1$. We include the case when $I$ has no
associated primes at all---that is, when $I = R$.)

theorem invertible_iff_codimension_one (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (h_ufd : ∀ (p : Ideal R), (h : p.IsMaximal) → UniqueFactorizationMonoid (Localization.AtPrime p))
    (I : Ideal R) : I.Invertible ↔ ∀ (p : associatedPrimes R I), ringKrullDim (R ⧸ p.1) = 1
-/

/-- The written biconditional is false. `ℤ` is a Noetherian domain, and localizing at a maximal
ideal yields a discrete valuation ring, hence a unique factorization monoid. The zero ideal fails
`Ideal.Invertible`. As a module it is a subsingleton, so it contributes no associated prime, and the
quantifier `ringKrullDim (ℤ ⧸ p.1) = 1` holds vacuously. -/
theorem not_invertible_iff_codimension_one :
    ¬ ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
      (h_ufd : ∀ (p : Ideal R), (h : p.IsMaximal) →
        UniqueFactorizationMonoid (Localization.AtPrime p))
      (I : Ideal R),
      I.Invertible ↔ ∀ (p : associatedPrimes R I), ringKrullDim (R ⧸ p.1) = 1 := by
  intro H
  have int_not_isField : ¬ IsField ℤ := by
    intro h
    have h2 : (2 : ℤ) ≠ 0 := by decide
    rcases h.mul_inv_cancel h2 with ⟨b, hb⟩
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hb with hb | hb
    · exact absurd hb (by decide)
    · exact absurd hb (by decide)
  have h_ufd :
      ∀ (p : Ideal ℤ), (h : p.IsMaximal) →
        UniqueFactorizationMonoid (Localization.AtPrime p) := by
    intro p h
    haveI : p.IsMaximal := h
    haveI : p.IsPrime := Ideal.IsMaximal.isPrime h
    have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h int_not_isField
    haveI : IsDomain (Localization.AtPrime p) :=
      IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
    haveI : IsDiscreteValuationRing (Localization.AtPrime p) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hp0
        (Localization.AtPrime p)
    exact PrincipalIdealRing.to_uniqueFactorizationMonoid (R := Localization.AtPrime p)
  have hiff :
      (⊥ : Ideal ℤ).Invertible ↔
        ∀ (p : associatedPrimes ℤ (⊥ : Ideal ℤ)), ringKrullDim (ℤ ⧸ p.1) = 1 :=
    @H ℤ inferInstance inferInstance inferInstance h_ufd ⊥
  have hR :
      ∀ (p : associatedPrimes ℤ (⊥ : Ideal ℤ)), ringKrullDim (ℤ ⧸ p.1) = 1 := by
    haveI : Subsingleton (⊥ : Ideal ℤ) :=
      (Submodule.subsingleton_iff_eq_bot (p := (⊥ : Ideal ℤ))).mpr rfl
    intro p
    exact (not_isAssociatedPrime_of_subsingleton (I := p.1) (M := (⊥ : Ideal ℤ)) p.2).elim
  have hL : ¬ (⊥ : Ideal ℤ).Invertible := by
    intro h
    unfold Ideal.Invertible at h
    exact h.left rfl
  exact hL (hiff.mpr hR)

end Problem60
