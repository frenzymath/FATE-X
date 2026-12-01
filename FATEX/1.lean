import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

namespace Problem1

open UniqueFactorizationMonoid

private lemma exists_factor_mem {R : Type} [CommRing R] {P : Ideal R} (hP : P.IsPrime)
    {s : Multiset R} (hs : s.prod ∈ P) : ∃ r ∈ s, r ∈ P := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    simp at hs
    exact (hP.ne_top (Ideal.eq_top_of_isUnit_mem P hs isUnit_one)).elim
  | cons r s ih =>
    rw [Multiset.prod_cons] at hs
    rcases hP.mem_or_mem hs with hr | hrest
    · exact ⟨r, Multiset.mem_cons_self _ _, hr⟩
    · obtain ⟨t, ht, htP⟩ := ih hrest
      exact ⟨t, Multiset.mem_cons_of_mem ht, htP⟩

private lemma prod_associated_pow {R : Type} [CommRing R] {o : R} (s : Multiset R)
    (hs : ∀ t ∈ s, Associated t o) : Associated s.prod (o ^ s.card) := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons t s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm (o ^ s.card) o]
    exact (hs t (Multiset.mem_cons_self t s)).mul_mul
      (ih fun u hu => hs u (Multiset.mem_cons_of_mem hu))

private lemma mem_of_pow_mem {R : Type} [CommRing R] {P : Ideal R} (hP : P.IsPrime)
    {o : R} {n : ℕ} (hn : 0 < n) (hm : o ^ n ∈ P) : o ∈ P := by
  induction n with
  | zero => cases hn
  | succ n ih =>
    rw [pow_succ] at hm
    rcases hP.mem_or_mem hm with hpow | ho
    · cases n with
      | zero =>
        simp at hpow
        exact (hP.ne_top (Ideal.eq_top_of_isUnit_mem P hpow isUnit_one)).elim
      | succ n => exact ih (Nat.succ_pos _) hpow
    · exact ho

/--
Let $R$ be a UFD with two nonassociate prime elements $p$ and $q$ such that every prime
element is an associate of either $p$ or $q$. Prove that $R$ is a PID.
-/
theorem isPrincipalIdealRing_of_associated_or_associated {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {p q : R} (hp : Prime p) (hq : Prime q) (hpq : ¬ Associated p q)
    (h : ∀ {x : R}, Prime x → Associated x p ∨ Associated x q) :
    IsPrincipalIdealRing R := by
  have add_unit : IsUnit (p + q) := by
    have hne : p + q ≠ 0 := by
      intro h0
      apply hpq
      have hpq' : p = -q := eq_neg_of_add_eq_zero_left h0
      refine ⟨-1, ?_⟩
      calc
        p * (-1 : R) = -p := by ring
        _ = -(-q) := by rw [hpq']
        _ = q := by ring
    by_contra hnu
    obtain ⟨r, hr, hrdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
    have hrprime : Prime r := irreducible_iff_prime.mp hr
    rcases h hrprime with hrp | hrq
    · have hps : p ∣ p + q := (hrp.dvd_iff_dvd_left).mp hrdvd
      have : p ∣ q := by simpa using dvd_sub hps (dvd_refl p)
      exact hpq (hp.associated_of_dvd hq this)
    · have hqs : q ∣ p + q := (hrq.dvd_iff_dvd_left).mp hrdvd
      have : q ∣ p := by simpa using dvd_sub hqs (dvd_refl q)
      exact hpq (hq.associated_of_dvd hp this).symm
  apply IsPrincipalIdealRing.of_prime_ne_bot
  intro P hP hPbot
  obtain ⟨x, hxP, hx0⟩ := P.ne_bot_iff.mp hPbot
  have hxu : ¬ IsUnit x := fun hu => hP.ne_top (Ideal.eq_top_of_isUnit_mem P hxP hu)
  obtain ⟨f, hf, hxf⟩ := exists_prime_factors x hx0
  have hprod : f.prod ∈ P := by
    obtain ⟨u, hu⟩ := hxf.symm
    rw [← hu]
    exact Ideal.mul_mem_right _ _ hxP
  obtain ⟨r, hrf, hrP⟩ := exists_factor_mem hP hprod
  have hone : p ∈ P ∨ q ∈ P := by
    rcases h (hf r hrf) with hrp | hrq
    · obtain ⟨u, hu⟩ := hrp
      exact Or.inl (hu ▸ Ideal.mul_mem_right _ _ hrP)
    · obtain ⟨u, hu⟩ := hrq
      exact Or.inr (hu ▸ Ideal.mul_mem_right _ _ hrP)
  have hnot_both : ¬ (p ∈ P ∧ q ∈ P) := by
    intro ⟨hpP, hqP⟩
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P (Ideal.add_mem P hpP hqP) add_unit)
  have span_of (g o : R) (hgP : g ∈ P) (hoP : o ∉ P)
      (hgo : ∀ {t : R}, Prime t → Associated t g ∨ Associated t o) : P = Ideal.span {g} := by
    apply le_antisymm
    · intro y hy
      rw [Ideal.mem_span_singleton]
      by_cases hy0 : y = 0
      · simp [hy0]
      obtain ⟨fy, hfy, hyf⟩ := exists_prime_factors y hy0
      have hyprod : fy.prod ∈ P := by
        obtain ⟨u, hu⟩ := hyf.symm
        rw [← hu]
        exact Ideal.mul_mem_right _ _ hy
      by_cases hall : ∀ t ∈ fy, Associated t o
      · have hassoc_pow := prod_associated_pow fy hall
        have hpow : o ^ fy.card ∈ P := by
          obtain ⟨u, hu⟩ := hassoc_pow
          rw [← hu]
          exact Ideal.mul_mem_right _ _ hyprod
        have hcard : 0 < fy.card := by
          by_contra h0
          have hempty : fy.card = 0 := Nat.eq_zero_of_not_pos h0
          have hunit : IsUnit y := by
            have hone' : Associated fy.prod 1 := by simpa [hempty] using hassoc_pow
            exact associated_one_iff_isUnit.mp (hyf.symm.trans hone')
          exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hy hunit)
        exact (hoP (mem_of_pow_mem hP hcard hpow)).elim
      · push_neg at hall
        obtain ⟨t, ht, ht_not⟩ := hall
        have ht_g : Associated t g := by
          rcases hgo (hfy t ht) with htg | hto
          · exact htg
          · exact (ht_not hto).elim
        have htdvd : t ∣ y := (hyf.dvd_iff_dvd_right).mp (Multiset.dvd_prod ht)
        exact (ht_g.dvd_iff_dvd_left).mp htdvd
    · rw [Ideal.span_singleton_le_iff_mem]
      exact hgP
  rcases hone with hpP | hqP
  · rw [span_of p q hpP (fun hqP' => hnot_both ⟨hpP, hqP'⟩) h]
    infer_instance
  · rw [span_of q p hqP (fun hpP' => hnot_both ⟨hpP', hqP⟩) (fun ht => (h ht).symm)]
    infer_instance

end Problem1
