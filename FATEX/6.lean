import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.Divisors
import FATEX.SylowCount

open SylowCount Subgroup Equiv

namespace Problem6

lemma exists_mem_dvd_lcm {p : ℕ} (hp : p.Prime) (s : Multiset ℕ) (hd : p ∣ s.lcm) :
    ∃ n ∈ s, p ∣ n := by
  induction s using Multiset.induction_on with
  | empty =>
      simp [Multiset.lcm_zero] at hd
      exact False.elim (hp.ne_one hd)
  | cons a s ih =>
      rw [Multiset.lcm_cons] at hd
      rcases hp.prime.dvd_lcm.mp hd with h | h
      · exact ⟨a, by simp, h⟩
      · obtain ⟨n, hn, hdn⟩ := ih h
        exact ⟨n, Multiset.mem_cons_of_mem hn, hdn⟩

lemma no_perm_order_33 {α : Type} [Fintype α] (hcard : Fintype.card α = 12) :
    ∀ σ : Perm α, orderOf σ ≠ 33 := by
  classical
  intro σ hσ
  have hlcm : σ.cycleType.lcm = 33 := by rw [Perm.lcm_cycleType, hσ]
  have hsum : σ.cycleType.sum = σ.support.card := Perm.sum_cycleType σ
  have hle : σ.support.card ≤ 12 := by simpa [hcard] using σ.support.card_le_univ
  obtain ⟨n, hn, hd11⟩ := exists_mem_dvd_lcm (by decide : Nat.Prime 11)
    σ.cycleType (by simp [hlcm])
  obtain ⟨m, hm, hd3⟩ := exists_mem_dvd_lcm (by decide : Nat.Prime 3)
    σ.cycleType (by simp [hlcm])
  have hn2 := Perm.two_le_of_mem_cycleType hn
  have hm2 := Perm.two_le_of_mem_cycleType hm
  have hnle : 11 ≤ n := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn2) hd11
  have hmle : 3 ≤ m := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) hm2) hd3
  have hlen : n ≤ σ.support.card := Perm.le_card_support_of_mem_cycleType hn
  have heq : n ::ₘ σ.cycleType.erase n = σ.cycleType := Multiset.cons_erase hn
  by_cases hnm : n = m
  · have h33 : 33 ∣ n :=
      (by decide : Nat.Coprime 11 3).mul_dvd_of_dvd_of_dvd hd11 (by simpa [hnm] using hd3)
    have hge : 33 ≤ n := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide) hn2) h33
    omega
  · have hmem : m ∈ σ.cycleType.erase n := by
      have hmcons : m ∈ n ::ₘ σ.cycleType.erase n := by simpa [heq] using hm
      simp only [Multiset.mem_cons] at hmcons
      rcases hmcons with h | h
      · exact False.elim (hnm h.symm)
      · exact h
    have hrest : m ::ₘ (σ.cycleType.erase n).erase m = σ.cycleType.erase n :=
      Multiset.cons_erase hmem
    have hsumN : σ.cycleType.sum = n + m + ((σ.cycleType.erase n).erase m).sum := by
      have h1 := congrArg Multiset.sum heq.symm
      have h2 := congrArg Multiset.sum hrest.symm
      simp [Multiset.sum_cons] at h1 h2
      omega
    have : 14 ≤ σ.cycleType.sum := by
      have hnn : 0 ≤ ((σ.cycleType.erase n).erase m).sum := Nat.zero_le _
      omega
    omega

theorem not_isSimpleGroup_of_card_eq_396 (G : Type) [Group G] [Finite G]
    (h_card : Nat.card G = 396) : ¬ IsSimpleGroup G := by
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI := finite_sylow (G := G) 11
  letI : Fintype (Sylow 11 G) := Fintype.ofFinite _
  have factorization_one (p : ℕ) (hp : p.Prime) (hdvd : p ∣ 396) (hnot : ¬ p ^ 2 ∣ 396) :
      (396).factorization p = 1 := by
    have hpos := Nat.Prime.factorization_pos_of_dvd hp (by decide : 396 ≠ 0) hdvd
    have hle : (396).factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (396).factorization p := by omega
      exact hnot ((hp.pow_dvd_iff_le_factorization (by decide)).2 h2)
    omega
  have hP (P : Sylow 11 G) : Nat.card (P : Subgroup G) = 11 := by
    rw [P.card_eq_multiplicity, h_card,
      factorization_one 11 (by decide) (by decide) (by decide), pow_one]
  have h11 : Nat.card (Sylow 11 G) = 1 ∨ Nat.card (Sylow 11 G) = 12 := by
    let P : Sylow 11 G := default
    have hidx : P.index = 36 := by
      have hmul := (P : Subgroup G).card_mul_index
      rw [hP P, h_card] at hmul
      omega
    have hdvd : Nat.card (Sylow 11 G) ∣ 36 := by
      have := P.card_dvd_index
      rwa [hidx] at this
    have hmod := card_sylow_modEq_one 11 G
    have hdivs : (36).divisors = {1, 2, 3, 4, 6, 9, 12, 18, 36} := by decide
    have hn : Nat.card (Sylow 11 G) ∈ (36).divisors := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
    rw [hdivs] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · exact Or.inr h
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
  have hnot : Nat.card G ≠ 11 ^ (Nat.card G).factorization 11 := by
    rw [h_card, factorization_one 11 (by decide) (by decide) (by decide), pow_one]
    decide
  rcases h11 with h11_1 | h11_12
  · exact not_isSimpleGroup_of_card_sylow_eq_one h11_1 (by rw [h_card]; decide) hnot
  · intro hS
    have hN : ∀ P : Sylow 11 G, Nat.card P.normalizer = 3 * 11 := by
      intro P
      have hidx : P.normalizer.index = 12 := by
        rw [← P.card_eq_index_normalizer, h11_12]
      have hmul := P.normalizer.card_mul_index
      rw [hidx, h_card] at hmul
      omega
    have h33 := ncard_orderOf_mul_over_sylow (G := G) (q := 3) (r := 11)
      (by decide : 3 < 11) (by decide : ¬ 3 ∣ 11 - 1) hN
    rw [h11_12] at h33
    have hpos : 0 <
        ({g : G | orderOf g = 33 ∧ ∃ P : Sylow 11 G, g ∈ P.normalizer} : Set G).ncard := by
      rw [h33]; decide
    obtain ⟨g, hg⟩ := (Set.ncard_pos).mp hpos
    let φ : G →* Perm (Sylow 11 G) := MulAction.toPermHom G (Sylow 11 G)
    have hker : φ.ker = ⊥ ∨ φ.ker = ⊤ :=
      hS.eq_bot_or_eq_top_of_normal φ.ker inferInstance
    have hnotTop : φ.ker ≠ ⊤ := by
      intro htop
      have hfix : ∀ (x : G) (P : Sylow 11 G), x • P = P := by
        intro x P
        have hx : φ x = 1 := by
          have : x ∈ φ.ker := by simp [htop]
          simpa using this
        simpa [MulAction.toPermHom_apply] using congrFun (congrArg DFunLike.coe hx) P
      haveI : Subsingleton (Sylow 11 G) :=
        ⟨fun P Q => by
          obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G P Q
          rw [← hx, hfix x P]⟩
      have hone : Nat.card (Sylow 11 G) = 1 :=
        Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
      omega
    rcases hker with hbot | htop
    · have hinj : Function.Injective φ := by
        rw [← MonoidHom.ker_eq_bot_iff]
        exact hbot
      have hord : orderOf (φ g) = 33 := by
        rw [orderOf_injective φ hinj, hg.1]
      have hcard : Fintype.card (Sylow 11 G) = 12 := by
        rw [← Nat.card_eq_fintype_card, h11_12]
      exact no_perm_order_33 hcard (φ g) hord
    · exact hnotTop htop

end Problem6
