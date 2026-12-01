import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.QuasiFinite.Basic

namespace Problem39

/--
Let \( R \) be a normal Noetherian domain, \( K \) its fraction field, \( L/K \) a finite
field extension, and \( \overline{R} \) the integral closure of \( R \) in \( L \).
Prove that only finitely many primes \( \mathfrak{P} \) of \( \overline{R} \) lie over a given
prime \( \mathfrak{p} \) of \( R \).
-/
theorem finite_primes_lies_over_of_finite_extension (R : Type) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (L : Type) [Field L] [Algebra R L]
    [Algebra (FractionRing R) L] [IsScalarTower R (FractionRing R) L]
    [FiniteDimensional (FractionRing R) L] (p : Ideal R) [p.IsPrime] :
    (p.primesOver (integralClosure R L)).Finite := by
  -- `L/K` need not be separable. Module-finiteness is applied to the separable
  -- closure; a purely inseparable top makes primes over `p` inject into that fiber.
  let K := FractionRing R
  let E : IntermediateField K L := separableClosure K L
  haveI : FiniteDimensional K (↥E) := inferInstance
  haveI : Algebra.IsSeparable K (↥E) := separableClosure.isSeparable K L
  haveI : Algebra.IsAlgebraic K L := inferInstance
  haveI : IsPurelyInseparable (↥E) L := separableClosure.isPurelyInseparable K L
  haveI : ExpChar K (ringExpChar K) := ringExpChar.expChar K
  haveI : ExpChar (↥E) (ringExpChar K) := IntermediateField.expChar E (ringExpChar K)
  haveI : Module.Finite R (integralClosure R (↥E)) :=
    IsIntegralClosure.finite R K (↥E) (integralClosure R (↥E))
  have hfinS : (p.primesOver (integralClosure R (↥E))).Finite :=
    Algebra.QuasiFinite.finite_primesOver (S := integralClosure R (↥E)) p
  let φ : integralClosure R (↥E) →ₐ[R] integralClosure R L :=
    (E.val.restrictScalars R).mapIntegralClosure
  have hle {Q₁ Q₂ : Ideal (integralClosure R L)} (hQ₂ : Q₂.IsPrime)
      (hcomap : Q₁.comap φ ≤ Q₂.comap φ) : Q₁ ≤ Q₂ := by
    intro x hx
    obtain ⟨n, hn⟩ := IsPurelyInseparable.pow_mem (↥E) (ringExpChar K) (x : L)
    obtain ⟨y, hy⟩ := RingHom.mem_range.mp hn
    have hyint : IsIntegral R y :=
      (IntermediateField.coe_isIntegral_iff (x := y)).mp <| by
        have hpow : IsIntegral R ((x : L) ^ ringExpChar K ^ n) :=
          IsIntegral.pow x.2 (ringExpChar K ^ n)
        simpa [← hy] using hpow
    let z : integralClosure R (↥E) := ⟨y, hyint⟩
    have hz : φ z = x ^ ringExpChar K ^ n := by
      apply Subtype.ext
      rw [AlgHom.coe_mapIntegralClosure, AlgHom.restrictScalars_apply,
        show (z : ↥E) = y from rfl, IntermediateField.coe_val, Subalgebra.coe_pow]
      exact (IntermediateField.algebraMap_apply E y).symm.trans hy
    have hpos : 0 < ringExpChar K ^ n :=
      Nat.pow_pos (Nat.pos_of_ne_zero (expChar_ne_zero (R := K) (ringExpChar K)))
    have hxpow : x ^ ringExpChar K ^ n ∈ Q₁ :=
      Q₁.pow_mem_of_mem hx (ringExpChar K ^ n) hpos
    have hzQ₂ : z ∈ Q₂.comap φ := hcomap <| by
      rw [Ideal.mem_comap, hz]
      exact hxpow
    rw [Ideal.mem_comap, hz] at hzQ₂
    exact Ideal.IsPrime.mem_of_pow_mem hQ₂ (ringExpChar K ^ n) hzQ₂
  refine Set.Finite.of_injOn
      (f := fun Q : Ideal (integralClosure R L) => Q.comap φ)
      (s := p.primesOver (integralClosure R L))
      (t := p.primesOver (integralClosure R (↥E)))
      ?_ ?_ hfinS
  · rintro Q ⟨hQprime, hQover⟩
    haveI : Q.IsPrime := hQprime
    haveI : Q.LiesOver p := hQover
    exact ⟨inferInstance, inferInstance⟩
  · intro Q₁ hQ₁ Q₂ hQ₂ hcomap
    exact le_antisymm (hle hQ₂.1 (le_of_eq hcomap)) (hle hQ₁.1 (le_of_eq hcomap.symm))

end Problem39
