import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Sylow

/-!
同一套 Sylow 计数：

* `n_p = 1` 时 Sylow 子群正规，群非单；
* Sylow 子群阶为素数 `p` 时，`p` 阶元恰有 `n_p * (p - 1)` 个；
* 若 Sylow `r`-子群的正规化子阶为 `q * r`（`q < r` 且 `q ∤ r - 1`），
  则每个正规化子贡献 `(q - 1) * (r - 1)` 个互不相交的 `q*r` 阶元。

1785、396、336 都走这三条，只换素数和阶。
-/

open Classical Subgroup

namespace SylowCount

variable {G : Type} [Group G] [Finite G]

lemma finite_sylow (p : ℕ) [Fact p.Prime] : Finite (Sylow p G) :=
  Finite.of_injective (fun P : Sylow p G => (P : Set G)) SetLike.coe_injective

theorem not_isSimpleGroup_of_card_sylow_eq_one {p : ℕ} [Fact p.Prime]
    (h₁ : Nat.card (Sylow p G) = 1) (hdvd : p ∣ Nat.card G)
    (hnot : Nat.card G ≠ p ^ (Nat.card G).factorization p) : ¬ IsSimpleGroup G := by
  intro hS
  haveI := finite_sylow (G := G) p
  haveI : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h₁).1
  let P : Sylow p G := default
  have hNorm : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
  have hbot : (P : Subgroup G) ≠ ⊥ := Sylow.ne_bot_of_dvd_card P hdvd
  have htop : (P : Subgroup G) ≠ ⊤ := by
    intro h
    have hc := P.card_eq_multiplicity
    rw [h, card_top] at hc
    exact hnot hc
  rcases Normal.eq_bot_or_eq_top hNorm with h | h
  · exact hbot h
  · exact htop h

/-- Sylow 子群的阶都是素数 `p` 时，`p` 阶元的个数是 `n_p * (p - 1)`。 -/
theorem ncard_orderOf_eq_of_sylow_prime {p : ℕ} [Fact p.Prime]
    (hcard : ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p) :
    {g : G | orderOf g = p}.ncard = Nat.card (Sylow p G) * (p - 1) := by
  haveI := finite_sylow (G := G) p
  haveI : Fintype (Sylow p G) := Fintype.ofFinite _
  let s : Sylow p G → Set G := fun P => {g | g ∈ (P : Set G) ∧ orderOf g = p}
  have hpow : p ^ (Nat.card G).factorization p = p := by
    rw [← (default : Sylow p G).card_eq_multiplicity, hcard default]
  have hs : ∀ P, (s P).ncard = p - 1 := by
    intro P
    have hone : (1 : G) ∈ (P : Set G) := one_mem _
    have hEq : s P = (P : Set G) \ {1} := by
      ext g
      constructor
      · rintro ⟨hg, ho⟩
        refine ⟨hg, ?_⟩
        rw [Set.mem_singleton_iff]
        intro h1
        have : orderOf g = 1 := by simpa [h1] using (orderOf_one : orderOf (1 : G) = 1)
        exact absurd (ho.symm.trans this) (by
          have : p ≠ 1 := (Fact.out : p.Prime).ne_one
          exact this)
      · rintro ⟨hg, hg1⟩
        refine ⟨hg, ?_⟩
        have hd := orderOf_dvd_natCard (s := (P : Subgroup G)) hg
        rw [hcard P] at hd
        rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hd with h1 | hp
        · exact absurd (orderOf_eq_one_iff.mp h1) (by simpa [Set.mem_singleton_iff] using hg1)
        · exact hp
    rw [hEq, Set.ncard_diff_singleton_of_mem hone]
    have : (P : Set G).ncard = p := by
      rw [← Nat.card_coe_set_eq]
      exact hcard P
    rw [this]
  have hdis : Pairwise (fun P Q => Disjoint (s P) (s Q)) := by
    intro P Q hPQ
    rw [Set.disjoint_left]
    intro g hgP hgQ
    apply hPQ
    have hZ : Nat.card (zpowers g) = p := by rw [Nat.card_zpowers, hgP.2]
    have hZP : zpowers g = (P : Subgroup G) :=
      eq_of_le_of_card_ge (zpowers_le.mpr hgP.1) (by rw [hZ, hcard P])
    have hZQ : zpowers g = (Q : Subgroup G) :=
      eq_of_le_of_card_ge (zpowers_le.mpr hgQ.1) (by rw [hZ, hcard Q])
    exact Sylow.ext (hZP.symm.trans hZQ)
  have hunion : {g : G | orderOf g = p} = ⋃ P, s P := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, s]
    constructor
    · intro hg
      let Z : Sylow p G := Sylow.ofCard (zpowers g) (by
        rw [Nat.card_zpowers, hg, hpow])
      refine ⟨Z, ?_, hg⟩
      have hsub : (Z : Subgroup G) = zpowers g :=
        Sylow.coe_ofCard (zpowers g) (by rw [Nat.card_zpowers, hg, hpow])
      have hgZ : g ∈ (Z : Subgroup G) := by
        rw [hsub]
        exact mem_zpowers_iff.mpr ⟨1, by simp⟩
      simpa [SetLike.mem_coe] using hgZ
    · rintro ⟨P, _, hg⟩
      exact hg
  rw [hunion, Set.ncard_iUnion_of_finite (fun P => Set.toFinite (s P)) hdis,
    finsum_eq_sum_of_fintype]
  simp only [hs, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
  rfl

/-- `n ∣ p*q` 且 `p`、`q` 为不同素数时，`n` 只可能是 `1`、`p`、`q` 或 `p*q`。 -/
lemma eq_one_or_eq_or_mul_of_dvd_mul_prime {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h : n ∣ p * q) : n = 1 ∨ n = p ∨ n = q ∨ n = p * q := by
  have hpq : p * q ≠ 0 := mul_ne_zero hp.ne_zero hq.ne_zero
  by_cases hpn : p ∣ n
  · by_cases hqn : q ∣ n
    · right; right; right
      exact Nat.dvd_antisymm h
        ((Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 hne) hpn hqn))
    · right; left
      obtain ⟨m, hm⟩ := hpn
      have hm_dvd : m ∣ q :=
        Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa [hm] using h)
      rcases (Nat.dvd_prime hq).mp hm_dvd with hm1 | hmq
      · rw [hm, hm1, mul_one]
      · exact False.elim <| hqn <| by rw [hm, hmq]; exact dvd_mul_left _ _
  · have hcop : Nat.Coprime n p :=
      (Nat.coprime_comm).mp <| (Nat.Prime.coprime_iff_not_dvd hp).2 hpn
    have hnq : n ∣ q := hcop.dvd_of_dvd_mul_left h
    rcases (Nat.dvd_prime hq).mp hnq with h1 | hq'
    · left; exact h1
    · right; right; left; exact hq'

lemma sylow_card_eq_prime_of_mul {N : Type} [Group N] [Finite N] {q r : ℕ}
    [Fact q.Prime] [Fact r.Prime] (hqlt : q < r) (hnd : ¬ q ∣ r - 1)
    (hcard : Nat.card N = q * r) :
    Nat.card (Sylow q N) = 1 ∧ Nat.card (Sylow r N) = 1 := by
  haveI := finite_sylow (G := N) q
  haveI := finite_sylow (G := N) r
  have hfacq : (q * r).factorization q = 1 := by
    have hne : q ≠ r := ne_of_lt hqlt
    rw [Nat.factorization_mul (Nat.Prime.ne_zero (Fact.out : q.Prime))
      (Nat.Prime.ne_zero (Fact.out : r.Prime)), Finsupp.add_apply,
      Nat.Prime.factorization_self (Fact.out : q.Prime),
      Nat.factorization_eq_zero_of_not_dvd (by
        intro hqr
        exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : r.Prime)).1 hqr))]
  have hfacr : (q * r).factorization r = 1 := by
    have hne : q ≠ r := ne_of_lt hqlt
    rw [Nat.factorization_mul (Nat.Prime.ne_zero (Fact.out : q.Prime))
      (Nat.Prime.ne_zero (Fact.out : r.Prime)), Finsupp.add_apply,
      Nat.Prime.factorization_self (Fact.out : r.Prime),
      Nat.factorization_eq_zero_of_not_dvd (by
        intro hrq
        exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : r.Prime)
          (Fact.out : q.Prime)).1 hrq).symm)]
  let Q : Sylow q N := default
  let R : Sylow r N := default
  have hQ : Nat.card (Q : Subgroup N) = q := by
    rw [Q.card_eq_multiplicity, hcard, hfacq, pow_one]
  have hR : Nat.card (R : Subgroup N) = r := by
    rw [R.card_eq_multiplicity, hcard, hfacr, pow_one]
  have hQidx : Q.index = r := by
    have hmul := (Q : Subgroup N).card_mul_index
    rw [hQ, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.Prime.pos (Fact.out : q.Prime)) hmul
  have hRidx : R.index = q := by
    have hmul := (R : Subgroup N).card_mul_index
    rw [hR, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.Prime.pos (Fact.out : r.Prime)) (by
      simpa [mul_comm] using hmul)
  have hnq : Nat.card (Sylow q N) = 1 := by
    have hdvd : Nat.card (Sylow q N) ∣ r := by
      have := Q.card_dvd_index
      rwa [hQidx] at this
    rcases (Nat.dvd_prime (Fact.out : r.Prime)).mp hdvd with h1 | hr
    · exact h1
    · have hmod := card_sylow_modEq_one q N
      rw [hr] at hmod
      have : q ∣ r - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ r)).mp hmod.symm
      exact absurd this hnd
  have hnr : Nat.card (Sylow r N) = 1 := by
    have hdvd : Nat.card (Sylow r N) ∣ q := by
      have := R.card_dvd_index
      rwa [hRidx] at this
    rcases (Nat.dvd_prime (Fact.out : q.Prime)).mp hdvd with h1 | hq
    · exact h1
    · have hmod := card_sylow_modEq_one r N
      rw [hq] at hmod
      have hmod' : q % r = 1 % r := hmod
      have : q = 1 := by
        have hqpos : 0 < q := Nat.Prime.pos (Fact.out : q.Prime)
        have : q < r := hqlt
        rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega : 1 < r)] at hmod'
        exact hmod'
      exact absurd this (Nat.Prime.ne_one (Fact.out : q.Prime))
  exact ⟨hnq, hnr⟩

lemma card_order_mul_arith (q r : ℕ) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    q * r - (q + r - 1) = (q - 1) * (r - 1) := by
  have h1 : (q - 1) * (r - 1) = q * (r - 1) - (r - 1) := by
    rw [Nat.sub_mul, one_mul]
  have h2 : q * (r - 1) = q * r - q := by
    rw [Nat.mul_sub, Nat.mul_one]
  have h3 : q * r - q - (r - 1) = q * r - (q + r - 1) := by omega
  calc
    q * r - (q + r - 1) = q * r - q - (r - 1) := h3.symm
    _ = q * (r - 1) - (r - 1) := by rw [h2]
    _ = (q - 1) * (r - 1) := h1.symm

/-- 阶为 `q * r`、两个 Sylow 数都是 1 的群里，`q*r` 阶元有 `(q-1)*(r-1)` 个。 -/
theorem ncard_orderOf_mul_of_card_mul {N : Type} [Group N] [Finite N] {q r : ℕ}
    [Fact q.Prime] [Fact r.Prime] (hqlt : q < r) (hnd : ¬ q ∣ r - 1)
    (hcard : Nat.card N = q * r) :
    {g : N | orderOf g = q * r}.ncard = (q - 1) * (r - 1) := by
  have huniq := sylow_card_eq_prime_of_mul (N := N) hqlt hnd hcard
  haveI := finite_sylow (G := N) q
  haveI := finite_sylow (G := N) r
  haveI : Subsingleton (Sylow q N) := (Nat.card_eq_one_iff_unique.mp huniq.1).1
  haveI : Subsingleton (Sylow r N) := (Nat.card_eq_one_iff_unique.mp huniq.2).1
  let Q : Sylow q N := default
  let R : Sylow r N := default
  have hfacq : (q * r).factorization q = 1 := by
    have hne : q ≠ r := ne_of_lt hqlt
    rw [Nat.factorization_mul (Nat.Prime.ne_zero (Fact.out : q.Prime))
      (Nat.Prime.ne_zero (Fact.out : r.Prime)), Finsupp.add_apply,
      Nat.Prime.factorization_self (Fact.out : q.Prime),
      Nat.factorization_eq_zero_of_not_dvd (by
        intro hqr
        exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : r.Prime)).1 hqr))]
  have hfacr : (q * r).factorization r = 1 := by
    have hne : q ≠ r := ne_of_lt hqlt
    rw [Nat.factorization_mul (Nat.Prime.ne_zero (Fact.out : q.Prime))
      (Nat.Prime.ne_zero (Fact.out : r.Prime)), Finsupp.add_apply,
      Nat.Prime.factorization_self (Fact.out : r.Prime),
      Nat.factorization_eq_zero_of_not_dvd (by
        intro hrq
        exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : r.Prime)
          (Fact.out : q.Prime)).1 hrq).symm)]
  have hQ : Nat.card (Q : Subgroup N) = q := by
    rw [Q.card_eq_multiplicity, hcard, hfacq, pow_one]
  have hR : Nat.card (R : Subgroup N) = r := by
    rw [R.card_eq_multiplicity, hcard, hfacr, pow_one]
  have hsetQ : {g : N | orderOf g = q} = (Q : Set N) \ {1} := by
    ext g
    constructor
    · rintro hg
      let Z : Sylow q N := Sylow.ofCard (zpowers g) (by
        rw [Nat.card_zpowers, hg, hcard, hfacq, pow_one])
      have hZ : Z = Q := Subsingleton.elim _ _
      have hgQ : g ∈ (Q : Subgroup N) := by
        rw [← hZ, Sylow.coe_ofCard]
        exact mem_zpowers_iff.mpr ⟨1, by simp⟩
      refine ⟨hgQ, ?_⟩
      rw [Set.mem_singleton_iff]
      intro h1
      have : orderOf g = 1 := by simpa [h1] using (orderOf_one : orderOf (1 : N) = 1)
      exact absurd (hg.symm.trans this) (Nat.Prime.ne_one (Fact.out : q.Prime))
    · rintro ⟨hg, hg1⟩
      have hd := orderOf_dvd_natCard (s := (Q : Subgroup N)) hg
      rw [hQ] at hd
      rcases (Nat.dvd_prime (Fact.out : q.Prime)).mp hd with h1 | hp
      · exact absurd (orderOf_eq_one_iff.mp h1) (by simpa [Set.mem_singleton_iff] using hg1)
      · exact hp
  have hsetR : {g : N | orderOf g = r} = (R : Set N) \ {1} := by
    ext g
    constructor
    · rintro hg
      let Z : Sylow r N := Sylow.ofCard (zpowers g) (by
        rw [Nat.card_zpowers, hg, hcard, hfacr, pow_one])
      have hZ : Z = R := Subsingleton.elim _ _
      have hgR : g ∈ (R : Subgroup N) := by
        rw [← hZ, Sylow.coe_ofCard]
        exact mem_zpowers_iff.mpr ⟨1, by simp⟩
      refine ⟨hgR, ?_⟩
      rw [Set.mem_singleton_iff]
      intro h1
      have : orderOf g = 1 := by simpa [h1] using (orderOf_one : orderOf (1 : N) = 1)
      exact absurd (hg.symm.trans this) (Nat.Prime.ne_one (Fact.out : r.Prime))
    · rintro ⟨hg, hg1⟩
      have hd := orderOf_dvd_natCard (s := (R : Subgroup N)) hg
      rw [hR] at hd
      rcases (Nat.dvd_prime (Fact.out : r.Prime)).mp hd with h1 | hp
      · exact absurd (orderOf_eq_one_iff.mp h1) (by simpa [Set.mem_singleton_iff] using hg1)
      · exact hp
  have hnQ : ({g : N | orderOf g = q}).ncard = q - 1 := by
    rw [hsetQ]
    have hsub : ((Q : Set N) \ {1}).ncard = (Q : Set N).ncard - 1 :=
      Set.ncard_diff_singleton_of_mem (show (1 : N) ∈ (Q : Set N) from one_mem _)
    rw [hsub]
    have hc : (Q : Set N).ncard = q := by
      rw [← Nat.card_coe_set_eq]
      exact hQ
    rw [hc]
  have hnR : ({g : N | orderOf g = r}).ncard = r - 1 := by
    rw [hsetR]
    have hsub : ((R : Set N) \ {1}).ncard = (R : Set N).ncard - 1 :=
      Set.ncard_diff_singleton_of_mem (show (1 : N) ∈ (R : Set N) from one_mem _)
    rw [hsub]
    have hc : (R : Set N).ncard = r := by
      rw [← Nat.card_coe_set_eq]
      exact hR
    rw [hc]
  have hn1 : ({g : N | orderOf g = 1}).ncard = 1 := by
    have : {g : N | orderOf g = 1} = {1} := by
      ext g
      simp [orderOf_eq_one_iff, Set.mem_singleton_iff]
    rw [this, Set.ncard_singleton]
  let A : Set N := {g | orderOf g = 1}
  let B : Set N := {g | orderOf g = q}
  let C : Set N := {g | orderOf g = r}
  let D : Set N := {g | orderOf g = q * r}
  have hsplit : ∀ g : N, orderOf g = 1 ∨ orderOf g = q ∨ orderOf g = r ∨ orderOf g = q * r := by
    intro g
    have hd := orderOf_dvd_natCard g
    rw [hcard] at hd
    have hne : q ≠ r := ne_of_lt hqlt
    rcases eq_one_or_eq_or_mul_of_dvd_mul_prime (Fact.out : q.Prime) (Fact.out : r.Prime) hne hd
      with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have huniv : (Set.univ : Set N) = A ∪ B ∪ C ∪ D := by
    ext g
    simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq, A, B, C, D, true_iff]
    rcases hsplit g with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro g hA hB
    exact absurd (hA.symm.trans hB) (by
      have : (1 : ℕ) ≠ q := (Nat.Prime.ne_one (Fact.out : q.Prime)).symm
      exact this)
  have hAC : Disjoint A C := by
    rw [Set.disjoint_left]
    intro g hA hC
    exact absurd (hA.symm.trans hC) (Nat.Prime.ne_one (Fact.out : r.Prime)).symm
  have hAD : Disjoint A D := by
    rw [Set.disjoint_left]
    intro g hA hD
    have hEq : (1 : ℕ) = q * r := hA.symm.trans hD
    have hlt : 1 < q * r :=
      lt_of_lt_of_le (Nat.Prime.one_lt (Fact.out : q.Prime))
        (Nat.le_mul_of_pos_right q (Nat.Prime.pos (Fact.out : r.Prime)))
    exact ne_of_lt hlt hEq
  have hBC : Disjoint B C := by
    rw [Set.disjoint_left]
    intro g hB hC
    exact absurd (hB.symm.trans hC) (ne_of_lt hqlt)
  have hBD : Disjoint B D := by
    rw [Set.disjoint_left]
    intro g hB hD
    exact ne_of_lt (lt_mul_of_one_lt_right (Nat.Prime.pos (Fact.out : q.Prime))
      (Nat.Prime.one_lt (Fact.out : r.Prime))) (hB.symm.trans hD)
  have hCD : Disjoint C D := by
    rw [Set.disjoint_left]
    intro g hC hD
    exact ne_of_lt (lt_mul_of_one_lt_left (Nat.Prime.pos (Fact.out : r.Prime))
      (Nat.Prime.one_lt (Fact.out : q.Prime))) (hC.symm.trans hD)
  have hcardU : (A ∪ B ∪ C ∪ D).ncard = A.ncard + B.ncard + C.ncard + D.ncard := by
    have hAB' := Set.ncard_union_eq hAB
    have hABC : Disjoint (A ∪ B) C := by
      rw [Set.disjoint_union_left]
      exact ⟨hAC, hBC⟩
    have hABCD : Disjoint (A ∪ B ∪ C) D := by
      rw [Set.disjoint_union_left]
      refine ⟨?_, hCD⟩
      rw [Set.disjoint_union_left]
      exact ⟨hAD, hBD⟩
    rw [Set.ncard_union_eq hABCD, Set.ncard_union_eq hABC, hAB']
  have : (q * r) = A.ncard + B.ncard + C.ncard + D.ncard := by
    rw [← hcardU, ← huniv, Set.ncard_univ, hcard]
  have hAn : A.ncard = 1 := by simpa [A] using hn1
  have hBn : B.ncard = q - 1 := by simpa [B] using hnQ
  have hCn : C.ncard = r - 1 := by simpa [C] using hnR
  rw [hAn, hBn, hCn] at this
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt (Nat.Prime.one_lt (Fact.out : q.Prime))
  have hr2 : 2 ≤ r := Nat.succ_le_of_lt (Nat.Prime.one_lt (Fact.out : r.Prime))
  have hD : D.ncard = (q - 1) * (r - 1) := by
    have hsum : 1 + (q - 1) + (r - 1) = q + r - 1 := by omega
    have hrest : D.ncard = q * r - (1 + (q - 1) + (r - 1)) := by
      omega
    rw [hsum] at hrest
    rw [card_order_mul_arith q r hq2 hr2] at hrest
    exact hrest
  simpa [D] using hD

lemma sylow_card_eq_of_normalizer_mul {q r : ℕ} [Fact q.Prime] [Fact r.Prime]
    (hqlt : q < r) (P : Sylow r G) (hN : Nat.card P.normalizer = q * r) :
    Nat.card (P : Subgroup G) = r := by
  have hdiv : Nat.card (P : Subgroup G) ∣ q * r := by
    rw [← hN]
    exact card_dvd_of_le (le_normalizer : (P : Subgroup G) ≤ P.normalizer)
  rw [P.card_eq_multiplicity] at hdiv ⊢
  set k := (Nat.card G).factorization r
  have hne : r ≠ q := (ne_of_lt hqlt).symm
  have hcop : Nat.Coprime (r ^ k) q :=
    (Nat.Coprime.pow_left k) <| (Nat.coprime_primes (Fact.out : r.Prime) (Fact.out : q.Prime)).2 hne
  have hdvd_r : r ^ k ∣ r := hcop.dvd_of_dvd_mul_left hdiv
  have hk_le : k ≤ 1 :=
    (Nat.pow_dvd_pow_iff_le_right (Nat.Prime.one_lt (Fact.out : r.Prime))).1 <| by
      simpa [pow_one] using hdvd_r
  have hk_pos : 0 < k := by
    refine Nat.Prime.factorization_pos_of_dvd (Fact.out : r.Prime) Nat.card_pos.ne' ?_
    have hmul := P.normalizer.card_mul_index
    rw [hN] at hmul
    exact dvd_trans (dvd_mul_left r q) ⟨P.normalizer.index, hmul.symm⟩
  have hk : k = 1 := by omega
  simp [hk]

/-- `g` 落在 Sylow `r`-子群 `P` 的正规化子里且阶为 `q*r` 时，`P = ⟨g ^ q⟩`。 -/
lemma sylow_eq_zpowers_pow {q r : ℕ} [Fact q.Prime] [Fact r.Prime]
    (hqlt : q < r) (hnd : ¬ q ∣ r - 1) (P : Sylow r G)
    (hN : Nat.card P.normalizer = q * r) {g : G}
    (hg : g ∈ P.normalizer) (hord : orderOf g = q * r) :
    (P : Subgroup G) = zpowers (g ^ q) := by
  haveI := finite_sylow (G := G) r
  have hPc := sylow_card_eq_of_normalizer_mul (G := G) hqlt P hN
  have hpow : orderOf (g ^ q) = r := by
    have hq0 : q ≠ 0 := Nat.Prime.ne_zero (Fact.out : q.Prime)
    have hdvd : q ∣ orderOf g := by rw [hord]; exact dvd_mul_right _ _
    rw [orderOf_pow_of_dvd hq0 hdvd, hord,
      Nat.mul_div_cancel_left _ (Nat.Prime.pos (Fact.out : q.Prime))]
  let N := P.normalizer
  have hcardN : Nat.card (↥N) = q * r := by simpa using hN
  have huniq := sylow_card_eq_prime_of_mul (N := ↥N) hqlt hnd hcardN
  haveI : Subsingleton (Sylow r (↥N)) := (Nat.card_eq_one_iff_unique.mp huniq.2).1
  have hfacr : (q * r).factorization r = 1 := by
    have hne : q ≠ r := ne_of_lt hqlt
    rw [Nat.factorization_mul (Nat.Prime.ne_zero (Fact.out : q.Prime))
        (Nat.Prime.ne_zero (Fact.out : r.Prime)), Finsupp.add_apply,
        Nat.Prime.factorization_self (Fact.out : r.Prime),
        Nat.factorization_eq_zero_of_not_dvd (by
          intro h
          exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : r.Prime)
            (Fact.out : q.Prime)).1 h).symm)]
  have hPle : (P : Subgroup G) ≤ N := le_normalizer
  let PS : Subgroup (↥N) := (P : Subgroup G).subgroupOf N
  have hPSc : Nat.card PS = r := by
    have h := Nat.card_congr (subgroupOfEquivOfLe hPle).toEquiv
    rw [h]
    exact hPc
  let gN : ↥N := ⟨g, hg⟩
  have hpowN : orderOf (gN ^ q) = r := by
    rw [← Subgroup.orderOf_coe]
    simpa using hpow
  let ZS : Subgroup (↥N) := zpowers (gN ^ q)
  have hZSc : Nat.card ZS = r := by rw [Nat.card_zpowers, hpowN]
  let SP : Sylow r (↥N) := Sylow.ofCard PS (by rw [hPSc, hcardN, hfacr, pow_one])
  let SZ : Sylow r (↥N) := Sylow.ofCard ZS (by rw [hZSc, hcardN, hfacr, pow_one])
  have hSZ : SP = SZ := Subsingleton.elim _ _
  have hPS : PS = ZS := by
    apply congrArg (fun S : Sylow r (↥N) => (S : Subgroup (↥N))) at hSZ
    simpa [SP, SZ, Sylow.coe_ofCard] using hSZ
  have hmapP : PS.map N.subtype = (P : Subgroup G) := map_subgroupOf_eq_of_le hPle
  have hmapZ : ZS.map N.subtype = zpowers (g ^ q) := by
    rw [show ZS = zpowers (gN ^ q) from rfl, MonoidHom.map_zpowers]
    congr 1
  rw [← hmapP, ← hmapZ, hPS]

/-- 各 Sylow `r`-正规化子中的 `q*r` 阶元两两不交，总数是 `n_r * (q-1)*(r-1)`。 -/
theorem ncard_orderOf_mul_over_sylow {q r : ℕ} [Fact q.Prime] [Fact r.Prime]
    (hqlt : q < r) (hnd : ¬ q ∣ r - 1)
    (hN : ∀ P : Sylow r G, Nat.card P.normalizer = q * r) :
    {g : G | orderOf g = q * r ∧ ∃ P : Sylow r G, g ∈ P.normalizer}.ncard =
      Nat.card (Sylow r G) * ((q - 1) * (r - 1)) := by
  haveI := finite_sylow (G := G) r
  haveI : Fintype (Sylow r G) := Fintype.ofFinite _
  let s : Sylow r G → Set G := fun P => {g | g ∈ P.normalizer ∧ orderOf g = q * r}
  have hs : ∀ P, (s P).ncard = (q - 1) * (r - 1) := by
    intro P
    have hcount := ncard_orderOf_mul_of_card_mul (N := ↥P.normalizer) hqlt hnd (hN P)
    have hcong := Set.ncard_congr (s := s P)
      (t := {g : ↥P.normalizer | orderOf g = q * r})
      (fun g hg => (⟨g, hg.1⟩ : ↥P.normalizer))
      (fun g hg => by
        show orderOf (⟨g, hg.1⟩ : ↥P.normalizer) = q * r
        rw [Subgroup.orderOf_mk]
        exact hg.2)
      (fun a b ha hb h => congrArg Subtype.val h)
      (fun b hb => ⟨(b : G), ⟨b.property, by
        rw [Subgroup.orderOf_coe]
        exact hb⟩, rfl⟩)
    rw [hcong]
    exact hcount
  have hdis : Pairwise (fun P Q => Disjoint (s P) (s Q)) := by
    intro P Q hPQ
    rw [Set.disjoint_left]
    intro g hgP hgQ
    apply hPQ
    have hPeq := sylow_eq_zpowers_pow (G := G) hqlt hnd P (hN P) hgP.1 hgP.2
    have hQeq := sylow_eq_zpowers_pow (G := G) hqlt hnd Q (hN Q) hgQ.1 hgQ.2
    exact Sylow.ext (hPeq.trans hQeq.symm)
  have hunion : {g : G | orderOf g = q * r ∧ ∃ P : Sylow r G, g ∈ P.normalizer} = ⋃ P, s P := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, s]
    constructor
    · rintro ⟨ho, P, hP⟩
      exact ⟨P, hP, ho⟩
    · rintro ⟨P, hP, ho⟩
      exact ⟨ho, P, hP⟩
  rw [hunion, Set.ncard_iUnion_of_finite (fun P => Set.toFinite (s P)) hdis,
    finsum_eq_sum_of_fintype]
  simp only [hs, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
  rfl

end SylowCount

