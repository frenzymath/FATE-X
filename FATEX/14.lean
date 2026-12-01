import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Real.Sqrt
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Tactic.Ring

namespace Problem14

/--
Show that if $R$ is a unique factorization domain such that the quotient field of $R$ is isomorphic
to $\mathbb{R}$, then R is isomorphic to $\mathbb{R}$.
-/
theorem isomorphic_real_of_fractionRing_isomorphic_real_of_UFD (R : Type) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (h : Nonempty ((FractionRing R) ≃+* ℝ)) :
    Nonempty (R ≃+* ℝ) := by
  obtain ⟨e⟩ := h
  have hField : IsField R := by
    by_contra hnot
    obtain ⟨x, hx0, hxu⟩ := Ring.exists_not_isUnit_of_not_isField hnot
    obtain ⟨q, hq_irr, -⟩ := WfDvdMonoid.exists_irreducible_factor hxu hx0
    have hq : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq0 : q ≠ 0 := hq.ne_zero
    let z : ℝ := e (algebraMap R (FractionRing R) q)
    have hz0 : z ≠ 0 := by
      have hmap : algebraMap R (FractionRing R) q ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hq0
      simpa [z, RingEquiv.map_eq_zero_iff] using hmap
    have hnn : 0 ≤ z ∨ 0 ≤ -z := by
      rcases le_total 0 z with hz | hz
      · exact Or.inl hz
      · exact Or.inr (neg_nonneg.mpr hz)
    have descent (u : R) (hu : u = q ∨ u = -q) (s : FractionRing R)
        (hs : s ^ 2 = algebraMap R (FractionRing R) u) : False := by
      obtain ⟨a, b, hrel, hab⟩ := IsFractionRing.exists_reduced_fraction (A := R) s
      have hb0 : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
      have hden : algebraMap R (FractionRing R) (b : R) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hb0
      have hmul : a ^ 2 = u * (b : R) ^ 2 := by
        have hdiv :
            algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) (b : R) = s := by
          simpa [IsFractionRing.mk'_eq_div] using hab
        have hsq :
            (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) (b : R)) ^ 2 =
              algebraMap R (FractionRing R) u := by
          rw [hdiv, hs]
        have hclear :
            algebraMap R (FractionRing R) (a ^ 2) =
              algebraMap R (FractionRing R) (u * (b : R) ^ 2) := by
          rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)] at hsq
          simpa [map_pow, map_mul] using hsq
        exact (IsFractionRing.injective R (FractionRing R)) hclear
      have hq_a2 : q ∣ a ^ 2 := by
        rcases hu with hu | hu
        · rw [hu] at hmul
          exact ⟨(b : R) ^ 2, hmul⟩
        · rw [hu] at hmul
          exact ⟨-((b : R) ^ 2), by simpa [mul_neg, neg_mul] using hmul⟩
      have hqa : q ∣ a := hq.dvd_of_dvd_pow hq_a2
      obtain ⟨c, hc⟩ := exists_eq_mul_right_of_dvd hqa
      have hqb : q ∣ (b : R) := by
        rcases hu with hu | hu
        · rw [hu] at hmul
          have hcancel : q * c ^ 2 = (b : R) ^ 2 := by
            apply mul_left_cancel₀ hq0
            calc
              q * (q * c ^ 2) = (q * c) ^ 2 := by ring
              _ = a ^ 2 := by rw [← hc]
              _ = q * (b : R) ^ 2 := hmul
          exact hq.dvd_of_dvd_pow ⟨c ^ 2, hcancel.symm⟩
        · rw [hu] at hmul
          have hcancel : q * c ^ 2 = -((b : R) ^ 2) := by
            apply mul_left_cancel₀ hq0
            calc
              q * (q * c ^ 2) = (q * c) ^ 2 := by ring
              _ = a ^ 2 := by rw [← hc]
              _ = (-q) * (b : R) ^ 2 := hmul
              _ = q * (-((b : R) ^ 2)) := by ring
          have hb2 : (b : R) ^ 2 = q * -(c ^ 2) := by
            calc
              (b : R) ^ 2 = -(-(b : R) ^ 2) := by ring
              _ = -(q * c ^ 2) := by rw [← hcancel]
              _ = q * -(c ^ 2) := by ring
          exact hq.dvd_of_dvd_pow ⟨-(c ^ 2), hb2⟩
      exact hq.not_unit (hrel hqa hqb)
    rcases hnn with hz | hz
    · exact descent q (Or.inl rfl) (e.symm √z) (by
        apply e.injective
        simp only [map_pow, RingEquiv.apply_symm_apply, z]
        exact Real.sq_sqrt hz)
    · exact descent (-q) (Or.inr rfl) (e.symm √(-z)) (by
        apply e.injective
        simp only [map_pow, RingEquiv.apply_symm_apply, map_neg, z]
        exact Real.sq_sqrt hz)
  exact ⟨(RingEquiv.ofBijective (algebraMap R (FractionRing R))
      ⟨IsFractionRing.injective R (FractionRing R),
        (IsFractionRing.surjective_iff_isField (R := R) (K := FractionRing R)).mpr hField⟩).trans
    e⟩

end Problem14
