import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Noetherian.Defs

namespace Problem70

/--
All rings considered are noetherian.
Show that if \( R \) is an integral domain contained in the local ring \( (S, Q) \),
then there is a minimal prime of \( S \) contracting to \( 0 \) in \( R \).
-/
theorem exists_minimalPrime_map_zero (R S : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsNoetherianRing S] [IsLocalRing S] [Algebra R S] [NoZeroSMulDivisors R S] :
    ∃ (p : minimalPrimes S), Ideal.comap (algebraMap R S) p.1 = ⊥ := by
  have hinj : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  have hbot : (⊥ : Ideal R) ∈ ((⊥ : Ideal S).comap (algebraMap R S)).minimalPrimes := by
    rw [Ideal.comap_bot_of_injective (algebraMap R S) hinj]
    change (⊥ : Ideal R) ∈ minimalPrimes R
    rw [IsDomain.minimalPrimes_eq_singleton_bot]
    exact Set.mem_singleton ⊥
  obtain ⟨q, hq, hcomap⟩ := Ideal.exists_minimalPrimes_comap_eq (algebraMap R S) ⊥ hbot
  exact ⟨⟨q, hq⟩, hcomap⟩

end Problem70
