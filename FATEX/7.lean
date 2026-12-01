import Mathlib.NumberTheory.Divisors
import FATEX.SylowCount

namespace Problem7

open SylowCount Subgroup

/--
Prove that if $\#G = 1785$ then $G$ is not simple.
`n_17 ∈ {1,35}`；若 `n_17 = 35`，正规化子阶为 51，51 阶元与 17 阶元占满后放不下 `n_5 > 1` 且 `n_7 > 1`。
-/
theorem not_isSimpleGroup_of_card_eq_1785 (G : Type) [Group G]
    [Finite G] (h_card : Nat.card G = 1785) : ¬ IsSimpleGroup G := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  haveI := finite_sylow (G := G) 5
  haveI := finite_sylow (G := G) 7
  haveI := finite_sylow (G := G) 17
  have factorization_one (p : ℕ) (hp : p.Prime) (hdvd : p ∣ 1785) (hnot : ¬ p ^ 2 ∣ 1785) :
      (1785).factorization p = 1 := by
    have hpos := Nat.Prime.factorization_pos_of_dvd hp (by decide : 1785 ≠ 0) hdvd
    have hle : (1785).factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (1785).factorization p := by omega
      exact hnot ((hp.pow_dvd_iff_le_factorization (by decide)).2 h2)
    omega
  have hP17 (P : Sylow 17 G) : Nat.card (P : Subgroup G) = 17 := by
    rw [P.card_eq_multiplicity, h_card,
      factorization_one 17 (by decide) (by decide) (by decide), pow_one]
  have hP5 (P : Sylow 5 G) : Nat.card (P : Subgroup G) = 5 := by
    rw [P.card_eq_multiplicity, h_card,
      factorization_one 5 (by decide) (by decide) (by decide), pow_one]
  have hP7 (P : Sylow 7 G) : Nat.card (P : Subgroup G) = 7 := by
    rw [P.card_eq_multiplicity, h_card,
      factorization_one 7 (by decide) (by decide) (by decide), pow_one]
  have h17 : Nat.card (Sylow 17 G) = 1 ∨ Nat.card (Sylow 17 G) = 35 := by
    let P : Sylow 17 G := default
    have hidx : P.index = 105 := by
      have hmul := (P : Subgroup G).card_mul_index
      rw [hP17 P, h_card] at hmul
      omega
    have hdvd : Nat.card (Sylow 17 G) ∣ 105 := by
      have := P.card_dvd_index
      rwa [hidx] at this
    have hmod := card_sylow_modEq_one 17 G
    have hdivs : (105).divisors = {1, 3, 5, 7, 15, 21, 35, 105} := by decide
    have hn : Nat.card (Sylow 17 G) ∈ (105).divisors := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
    rw [hdivs] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · exact Or.inr h
    · rw [h] at hmod; exact absurd hmod (by decide)
  have h5 : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 21 ∨
      Nat.card (Sylow 5 G) = 51 := by
    let P : Sylow 5 G := default
    have hidx : P.index = 357 := by
      have hmul := (P : Subgroup G).card_mul_index
      rw [hP5 P, h_card] at hmul
      omega
    have hdvd : Nat.card (Sylow 5 G) ∣ 357 := by
      have := P.card_dvd_index
      rwa [hidx] at this
    have hmod := card_sylow_modEq_one 5 G
    have hdivs : (357).divisors = {1, 3, 7, 17, 21, 51, 119, 357} := by decide
    have hn : Nat.card (Sylow 5 G) ∈ (357).divisors := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
    rw [hdivs] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
  have h7 : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 15 ∨
      Nat.card (Sylow 7 G) = 85 := by
    let P : Sylow 7 G := default
    have hidx : P.index = 255 := by
      have hmul := (P : Subgroup G).card_mul_index
      rw [hP7 P, h_card] at hmul
      omega
    have hdvd : Nat.card (Sylow 7 G) ∣ 255 := by
      have := P.card_dvd_index
      rwa [hidx] at this
    have hmod := card_sylow_modEq_one 7 G
    have hdivs : (255).divisors = {1, 3, 5, 15, 17, 51, 85, 255} := by decide
    have hn : Nat.card (Sylow 7 G) ∈ (255).divisors := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
    rw [hdivs] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · exact Or.inr (Or.inl h)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · exact Or.inr (Or.inr h)
    · rw [h] at hmod; exact absurd hmod (by decide)
  have hnot17 : Nat.card G ≠ 17 ^ (Nat.card G).factorization 17 := by
    rw [h_card, factorization_one 17 (by decide) (by decide) (by decide), pow_one]
    decide
  have hnot5 : Nat.card G ≠ 5 ^ (Nat.card G).factorization 5 := by
    rw [h_card, factorization_one 5 (by decide) (by decide) (by decide), pow_one]
    decide
  have hnot7 : Nat.card G ≠ 7 ^ (Nat.card G).factorization 7 := by
    rw [h_card, factorization_one 7 (by decide) (by decide) (by decide), pow_one]
    decide
  rcases h17 with h17_1 | h17_35
  · exact not_isSimpleGroup_of_card_sylow_eq_one h17_1 (by rw [h_card]; decide) hnot17
  · have h_or : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 7 G) = 1 := by
      by_contra hboth
      push_neg at hboth
      have h5ge : 21 ≤ Nat.card (Sylow 5 G) := by
        rcases h5 with h | h | h
        · exact absurd h hboth.1
        · omega
        · omega
      have h7ge : 15 ≤ Nat.card (Sylow 7 G) := by
        rcases h7 with h | h | h
        · exact absurd h hboth.2
        · omega
        · omega
      have hN : ∀ P : Sylow 17 G, Nat.card P.normalizer = 3 * 17 := by
        intro P
        have hidx : P.normalizer.index = 35 := by
          rw [← P.card_eq_index_normalizer, h17_35]
        have hmul := P.normalizer.card_mul_index
        rw [hidx, h_card] at hmul
        omega
      have h51 := ncard_orderOf_mul_over_sylow (G := G) (q := 3) (r := 17)
        (by decide : 3 < 17) (by decide : ¬ 3 ∣ 17 - 1) hN
      rw [h17_35] at h51
      have h17el := ncard_orderOf_eq_of_sylow_prime (G := G) (p := 17) hP17
      rw [h17_35] at h17el
      have h5el := ncard_orderOf_eq_of_sylow_prime (G := G) (p := 5) hP5
      have h7el := ncard_orderOf_eq_of_sylow_prime (G := G) (p := 7) hP7
      let S51 : Set G := {g | orderOf g = 51 ∧ ∃ P : Sylow 17 G, g ∈ P.normalizer}
      let S17 : Set G := {g | orderOf g = 17}
      let S5 : Set G := {g | orderOf g = 5}
      let S7 : Set G := {g | orderOf g = 7}
      have hd51_17 : Disjoint S51 S17 := by
        rw [Set.disjoint_left]; intro g ha hb
        exact absurd (ha.1.symm.trans hb) (by decide : (51 : ℕ) ≠ 17)
      have hd51_5 : Disjoint S51 S5 := by
        rw [Set.disjoint_left]; intro g ha hb
        exact absurd (ha.1.symm.trans hb) (by decide : (51 : ℕ) ≠ 5)
      have hd51_7 : Disjoint S51 S7 := by
        rw [Set.disjoint_left]; intro g ha hb
        exact absurd (ha.1.symm.trans hb) (by decide : (51 : ℕ) ≠ 7)
      have hd17_5 : Disjoint S17 S5 := by
        rw [Set.disjoint_left]; intro g ha hb
        exact absurd (ha.symm.trans hb) (by decide : (17 : ℕ) ≠ 5)
      have hd17_7 : Disjoint S17 S7 := by
        rw [Set.disjoint_left]; intro g ha hb
        exact absurd (ha.symm.trans hb) (by decide : (17 : ℕ) ≠ 7)
      have hd5_7 : Disjoint S5 S7 := by
        rw [Set.disjoint_left]; intro g ha hb
        exact absurd (ha.symm.trans hb) (by decide : (5 : ℕ) ≠ 7)
      have hU : (S51 ∪ S17 ∪ S5 ∪ S7).ncard =
          S51.ncard + S17.ncard + S5.ncard + S7.ncard := by
        have h1 : Disjoint (S51 ∪ S17) S5 := by
          rw [Set.disjoint_union_left]; exact ⟨hd51_5, hd17_5⟩
        have h2 : Disjoint (S51 ∪ S17 ∪ S5) S7 := by
          rw [Set.disjoint_union_left]
          refine ⟨?_, hd5_7⟩
          rw [Set.disjoint_union_left]
          exact ⟨hd51_7, hd17_7⟩
        rw [Set.ncard_union_eq h2, Set.ncard_union_eq h1, Set.ncard_union_eq hd51_17]
      have hle := Set.ncard_le_card (S51 ∪ S17 ∪ S5 ∪ S7)
      rw [hU, h_card] at hle
      have h51' : S51.ncard = 35 * (2 * 16) := by simpa using h51
      have h17' : S17.ncard = 35 * 16 := by simpa using h17el
      have h5' : 21 * 4 ≤ S5.ncard := by
        rw [h5el]; exact Nat.mul_le_mul_right _ h5ge
      have h7' : 15 * 6 ≤ S7.ncard := by
        rw [h7el]; exact Nat.mul_le_mul_right _ h7ge
      omega
    rcases h_or with h5_1 | h7_1
    · exact not_isSimpleGroup_of_card_sylow_eq_one h5_1 (by rw [h_card]; decide) hnot5
    · exact not_isSimpleGroup_of_card_sylow_eq_one h7_1 (by rw [h_card]; decide) hnot7

end Problem7
