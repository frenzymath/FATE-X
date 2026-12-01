import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

namespace Problem57

open Polynomial
open scoped nonZeroDivisors

attribute [local instance] Polynomial.algebra

private lemma isAlmostIntegral_coeff {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain R] [FaithfulSMul R S]
    {p : S[X]} (hp : _root_.IsAlmostIntegral R[X] p) (i : ℕ) :
    _root_.IsAlmostIntegral R (p.coeff i) := by
  have H {q : S[X]} (hq : _root_.IsAlmostIntegral R[X] q) :
      _root_.IsAlmostIntegral R q.leadingCoeff := by
    obtain ⟨p, hp, hp'⟩ := hq
    refine ⟨p.leadingCoeff, by simpa using hp, fun n ↦ ?_⟩
    obtain ⟨r, hr⟩ := hp' n
    simp only [Algebra.smul_def, algebraMap_def, coe_mapRingHom] at hr ⊢
    by_cases h : algebraMap R S p.leadingCoeff * q.leadingCoeff ^ n = 0
    · simp [h]
    have h' : q.leadingCoeff ^ n ≠ 0 := by aesop
    use r.leadingCoeff
    simp only [← leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective R S), hr] at h ⊢
    rw [← leadingCoeff_pow' h'] at h ⊢
    rw [leadingCoeff_mul' h]
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with | h n IH =>
  by_cases hp' : p.natDegree = 0
  · obtain ⟨p, rfl⟩ := natDegree_eq_zero.mp hp'
    simp only [coeff_C]
    split_ifs with h
    · simpa using H hp
    · exact (completeIntegralClosure R S).zero_mem
  by_cases hi : i = p.natDegree
  · simp [hi, H hp]
  have : _root_.IsAlmostIntegral R[X] p.eraseLead := by
    rw [← self_sub_monomial_natDegree_leadingCoeff, ← mem_completeIntegralClosure,
      ← C_mul_X_pow_eq_monomial, ← map_X (algebraMap R S), ← Polynomial.map_pow]
    refine sub_mem hp (mul_mem ?_ (algebraMap_mem (R := R[X]) _ _))
    obtain ⟨r, hr, hr'⟩ := H hp
    refine ⟨C r, by simpa using hr, fun n ↦ ?_⟩
    obtain ⟨s, hs⟩ := hr' n
    exact ⟨C s, by simp [Algebra.smul_def, hs]⟩
  simpa [hi, eraseLead_coeff_of_ne] using
    IH (p := p.eraseLead) _ (p.eraseLead_natDegree_le.trans_lt (by omega)) this rfl

/--
Let \( A \) be a domain and \( K \) its field of fractions.
\( x \in K \) is called almost integral if there exists an element \( r\in A, r \ne 0 \)
such that \( rx^n \in A \) for all \( n \ge 0 \).
-/
def IsAlmostIntegral {A : Type} [CommRing A] [IsDomain A] (x : FractionRing A) : Prop :=
  ∃ r : A, r ≠ 0 ∧ ∀ n : ℕ, ∃ y : A, r • (x ^ n) = algebraMap A (FractionRing A) y

/--
\( A \) is called \textit{completely integrally closed} if every almost integral element
of \( K \) is contained in \( A \).
-/
def IsCompletelyIntegrallyClosed (A : Type) [CommRing A] [IsDomain A] : Prop :=
  ∀ x : FractionRing A, IsAlmostIntegral x → ∃ y : A, x = algebraMap A (FractionRing A) y

lemma isIntegrallyClosed_of_isCompletelyIntegrallyClosed {A : Type} [CommRing A] [IsDomain A]
    (h : IsCompletelyIntegrallyClosed A) : IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  obtain ⟨r, hr, hr'⟩ := hx.isAlmostIntegral
  obtain ⟨y, hy⟩ := h x ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp hr, fun n => by
    obtain ⟨y, hy⟩ := hr' n
    exact ⟨y, hy.symm⟩⟩
  exact ⟨y, hy.symm⟩

attribute [local instance] Polynomial.algebra in
open scoped nonZeroDivisors in
/--
Let \( A \) be a domain. Show that if \( A \) is completely integrally closed, so is \( A[X] \).
-/
theorem completely_integrally_closed_polynomial_ring {A : Type} [CommRing A] [IsDomain A]
    (h : IsCompletelyIntegrallyClosed A) : IsCompletelyIntegrallyClosed (Polynomial A) := by
  classical
  let K := FractionRing A
  let mapAK : A[X] →+* K[X] := Polynomial.mapRingHom (algebraMap A K)
  have hmap_inj : Function.Injective mapAK :=
    Polynomial.map_injective _ (IsFractionRing.injective A K)
  intro x ⟨r, hr0, hrx⟩
  obtain ⟨f, ⟨g, hg⟩, rfl⟩ := IsLocalization.exists_mk'_eq (A[X])⁰ x
  have hg0 : g ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hg
  have hgK0 : mapAK g ≠ 0 := fun h0 => hg0 (hmap_inj (h0.trans (map_zero mapAK).symm))
  have h_eq : ∀ n : ℕ, ∃ y : A[X], r * f ^ n = y * g ^ n := by
    intro n
    obtain ⟨y, hy⟩ := hrx n
    use y
    apply IsFractionRing.injective A[X] (FractionRing A[X])
    have h1 : algebraMap A[X] (FractionRing A[X]) (r * f ^ n) =
        (r • (IsLocalization.mk' (FractionRing A[X]) f ⟨g, hg⟩) ^ n) *
          algebraMap A[X] (FractionRing A[X]) (g ^ n) := by
      have hcoe : (↑((⟨g, hg⟩ : A[X]⁰) ^ n) : A[X]) = g ^ n := rfl
      rw [Algebra.smul_def, ← IsLocalization.mk'_pow, mul_assoc, ← hcoe,
        IsLocalization.mk'_spec (FractionRing A[X]) (f ^ n) (⟨g, hg⟩ ^ n), ← map_mul]
    rw [h1, hy, ← map_mul]
  -- Now map `r * f ^ n = y_n * g ^ n` to `K[X]` via `mapAK`:
  -- In `K[X]`, `(mapAK g) ^ n ∣ mapAK r * (mapAK f) ^ n` for all `n : ℕ`!
  -- Since `K[X]` is a UniqueFactorizationMonoid (or PrincipalIdealRing), this implies `mapAK g ∣ mapAK f`!
  have hdvd_KX : mapAK g ∣ mapAK f := by
    -- For every n, g^n divides r * f^n in K[X]. In this UFD that forces g to divide f:
    -- at each prime the inequality n * v(g) ≤ v(r) + n * v(f) for every n yields v(g) ≤ v(f).
    by_cases hf0 : mapAK f = 0
    · rw [hf0]
      exact dvd_zero _
    have hrK0 : mapAK r ≠ 0 :=
      fun h0 => hr0 (hmap_inj (h0.trans (map_zero mapAK).symm))
    have hpow : ∀ n : ℕ, (mapAK g) ^ n ∣ mapAK r * (mapAK f) ^ n := by
      intro n
      obtain ⟨y, hy⟩ := h_eq n
      have hmap := congrArg mapAK hy
      simp only [map_mul, map_pow] at hmap
      exact ⟨mapAK y, hmap.trans (mul_comm _ _)⟩
    open UniqueFactorizationMonoid in
    rw [dvd_iff_normalizedFactors_le_normalizedFactors hgK0 hf0]
    rw [Multiset.le_iff_count]
    intro p
    by_cases hp : p ∈ UniqueFactorizationMonoid.normalizedFactors (mapAK g)
    · have hp_irr : Irreducible p :=
        UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
      have hp_prime : Prime p :=
        UniqueFactorizationMonoid.prime_of_normalized_factor p hp
      have hfin_g : FiniteMultiplicity p (mapAK g) :=
        FiniteMultiplicity.of_prime_left hp_prime hgK0
      have hfin_f : FiniteMultiplicity p (mapAK f) :=
        FiniteMultiplicity.of_prime_left hp_prime hf0
      have hfin_r : FiniteMultiplicity p (mapAK r) :=
        FiniteMultiplicity.of_prime_left hp_prime hrK0
      have hle_nat : ∀ n : ℕ,
          n * multiplicity p (mapAK g) ≤
            multiplicity p (mapAK r) + n * multiplicity p (mapAK f) := by
        intro n
        have hle : emultiplicity p ((mapAK g) ^ n) ≤
            emultiplicity p (mapAK r * (mapAK f) ^ n) :=
          emultiplicity_le_emultiplicity_of_dvd_right (hpow n)
        rw [emultiplicity_pow hp_prime] at hle
        rw [emultiplicity_mul hp_prime] at hle
        rw [emultiplicity_pow hp_prime] at hle
        rw [hfin_g.emultiplicity_eq_multiplicity, hfin_r.emultiplicity_eq_multiplicity,
          hfin_f.emultiplicity_eq_multiplicity] at hle
        exact_mod_cast hle
      have hval : multiplicity p (mapAK g) ≤ multiplicity p (mapAK f) := by
        set vg := multiplicity p (mapAK g)
        set vf := multiplicity p (mapAK f)
        set vr := multiplicity p (mapAK r)
        by_contra hgt
        have hgt' : vf + 1 ≤ vg := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        have hbig := hle_nat (vr + 1)
        have hge : (vr + 1) * (vf + 1) ≤ (vr + 1) * vg := Nat.mul_le_mul_left _ hgt'
        have hexpand : (vr + 1) * (vf + 1) = vr + (vr + 1) * vf + 1 := by
          rw [Nat.mul_succ, Nat.add_left_comm, Nat.add_assoc]
        have hcontra : vr + (vr + 1) * vf + 1 ≤ vr + (vr + 1) * vf :=
          calc
            vr + (vr + 1) * vf + 1 = (vr + 1) * (vf + 1) := hexpand.symm
            _ ≤ (vr + 1) * vg := hge
            _ ≤ vr + (vr + 1) * vf := hbig
        exact absurd hcontra (Nat.not_succ_le_self _)
      have hgcount :=
        UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hp_irr hgK0
      have hfcount :=
        UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hp_irr hf0
      have hnorm :=
        UniqueFactorizationMonoid.normalize_normalized_factor p hp
      rw [hnorm] at hgcount hfcount
      have hle_e : emultiplicity p (mapAK g) ≤ emultiplicity p (mapAK f) := by
        rw [hfin_g.emultiplicity_eq_multiplicity, hfin_f.emultiplicity_eq_multiplicity]
        exact_mod_cast hval
      rw [hgcount, hfcount] at hle_e
      exact_mod_cast hle_e
    · rw [Multiset.count_eq_zero.mpr hp]
      exact Nat.zero_le _
  obtain ⟨q, hq⟩ := hdvd_KX
  -- Now `q : K[X]` satisfies `mapAK f = mapAK g * q` (or `q * mapAK g`).
  -- And for every `n : ℕ`, `r * f ^ n = y_n * g ^ n` gives `mapAK r * q ^ n = mapAK y_n` in `K[X]`!
  have hq_ai : _root_.IsAlmostIntegral A[X] q := by
    refine ⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hr0, fun n => ?_⟩
    obtain ⟨y, hy⟩ := h_eq n
    refine ⟨y, ?_⟩
    change y.map (algebraMap A K) = r.map (algebraMap A K) * q ^ n
    have hmap_hy := congrArg mapAK hy
    simp only [map_mul, map_pow] at hmap_hy
    rw [hq, mul_pow] at hmap_hy
    have hcancel : (mapAK r * q ^ n) * (mapAK g) ^ n = mapAK y * (mapAK g) ^ n := by
      calc
        (mapAK r * q ^ n) * (mapAK g) ^ n = mapAK r * (mapAK g ^ n * q ^ n) := by ring
        _ = mapAK y * (mapAK g) ^ n := hmap_hy
    exact (mul_right_cancel₀ (pow_ne_zero n hgK0) hcancel).symm
  -- By `_root_.IsAlmostIntegral.coeff`, every coefficient `q.coeff i : K` is almost integral over `A`!
  have hcoeff_in_A : ∀ i : ℕ, ∃ a : A, algebraMap A K a = q.coeff i := by
    intro i
    have hci : _root_.IsAlmostIntegral A (q.coeff i) := isAlmostIntegral_coeff hq_ai i
    obtain ⟨s, hs, hs'⟩ := hci
    obtain ⟨a, ha⟩ := h (q.coeff i) ⟨s, mem_nonZeroDivisors_iff_ne_zero.mp hs, fun n => by
      obtain ⟨b, hb⟩ := hs' n
      exact ⟨b, hb.symm⟩⟩
    exact ⟨a, ha.symm⟩
  choose c hc using hcoeff_in_A
  let p : A[X] := ∑ i ∈ q.support, monomial i (c i)
  have hp_map : mapAK p = q := by
    ext i
    simp only [mapAK, coe_mapRingHom, coeff_map, p, finset_sum_coeff, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hi
    · exact hc i
    · rw [notMem_support_iff.mp hi]
      have h0 : algebraMap A K (c i) = 0 := by rw [hc i, notMem_support_iff.mp hi]
      have hc0 : c i = 0 := (injective_iff_map_eq_zero _).mp (IsFractionRing.injective A K) _ h0
      simp
  refine ⟨p, ?_⟩
  have hfg : f = g * p := hmap_inj (by rw [map_mul, hp_map, hq])
  rw [IsLocalization.mk'_eq_iff_eq_mul, hfg, map_mul, mul_comm]

end Problem57
