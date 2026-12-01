import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import FATEX.SylowCount

open Classical Subgroup Sylow SylowCount

namespace Problem4

/--
`n_p = p + 1`。`p` 阶元有 `(p + 1)(p - 1)` 个，和单位元一起是 `p^2` 个，
所以群里剩下 `p` 个元素。`p` 是奇素数，`2` 整除群阶。一个 2 阶元在某个
Sylow `p`-子群下的共轭互不相同，于是这 `p` 个元素的阶都是 2。
若还有奇素因子 `q`，Cauchy 会给出阶为 `q` 的元素，它也只能落在这 `p` 个里。
-/
theorem add_one_eq_two_pow_of_sylow_subgroup_not_normal (p : ℕ) (h_odd : Odd p) (G : Type)
    (hp : p.Prime) [Finite G] [Group G] (h_card : Nat.card G = p * (p + 1))
    (h_sylow : ∀ (H : Sylow p G), ¬ H.Normal) : ∃ (n : ℕ), p + 1 = 2 ^ n := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := finite_sylow (G := G) p
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at h_odd
    exact absurd h_odd (by decide : ¬ Odd 2)
  have hnotdiv : ¬ p ∣ p + 1 := by
    intro h
    rw [Nat.dvd_iff_mod_eq_zero] at h
    have hmod : (p + 1) % p = 1 := by
      rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt]
    rw [hmod] at h
    exact one_ne_zero h
  have hfac : (p * (p + 1)).factorization p = 1 := by
    rw [Nat.factorization_mul hp.ne_zero (Nat.succ_ne_zero p), Finsupp.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnotdiv, add_zero]
  have hPcard_all (Q : Sylow p G) : Nat.card (Q : Subgroup G) = p := by
    rw [Q.card_eq_multiplicity, h_card, hfac, pow_one]
  let P : Sylow p G := default
  have hPcard : Nat.card (P : Subgroup G) = p := hPcard_all P
  have hidx : P.index = p + 1 := by
    have hmul := (P : Subgroup G).card_mul_index
    rw [hPcard, h_card] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  have hdvd_n : Nat.card (Sylow p G) ∣ p + 1 := by
    have := P.card_dvd_index
    rwa [hidx] at this
  have hmod1 : Nat.card (Sylow p G) % p = 1 := by
    have hmeq : Nat.card (Sylow p G) % p = 1 % p := card_sylow_modEq_one p G
    rwa [Nat.mod_eq_of_lt hp.one_lt] at hmeq
  have hne1 : Nat.card (Sylow p G) ≠ 1 := by
    intro h1
    haveI : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact h_sylow P (normal_of_subsingleton P)
  have hn : Nat.card (Sylow p G) = p + 1 := by
    have hle : Nat.card (Sylow p G) ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hdvd_n
    have hsplit := Nat.mod_add_div (Nat.card (Sylow p G)) p
    rw [hmod1] at hsplit
    set t := Nat.card (Sylow p G) / p
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0, mul_zero, add_zero] at hsplit
      exact absurd hsplit.symm hne1
    · have ht1 : t = 1 := by
        by_contra hne
        have hge : 2 ≤ t := by omega
        have : p + 1 < Nat.card (Sylow p G) := by
          have : p * 2 ≤ p * t := Nat.mul_le_mul_left p hge
          omega
        exact not_lt_of_ge hle this
      rw [ht1, mul_one] at hsplit
      omega
  have hNidx : P.normalizer.index = p + 1 := by
    rw [← P.card_eq_index_normalizer, hn]
  have hNcard : Nat.card P.normalizer = p := by
    have hmul := P.normalizer.card_mul_index
    rw [hNidx, h_card] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos p) hmul
  have hNP : P.normalizer = P := by
    have hsubset : (P : Set G) ⊆ (P.normalizer : Set G) :=
      fun x hx => (le_normalizer : (P : Subgroup G) ≤ P.normalizer) hx
    have hset : (P : Set G) = (P.normalizer : Set G) := by
      apply Set.eq_of_subset_of_ncard_le hsubset
      have h1 : (P : Set G).ncard = p := by
        rw [← Nat.card_coe_set_eq]
        exact hPcard
      have h2 : (P.normalizer : Set G).ncard = p := by
        rw [← Nat.card_coe_set_eq]
        exact hNcard
      exact le_of_eq (h2.trans h1.symm)
    ext x
    exact (Set.ext_iff.mp hset x).symm
  haveI : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hPcard
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := (P : Subgroup G))
  let x : G := gen
  have hxord : orderOf x = p := by
    change orderOf (gen : G) = p
    rw [Subgroup.orderOf_coe]
    have htop : Subgroup.zpowers gen = ⊤ := by
      rw [eq_top_iff]
      intro y _
      exact hgen y
    have : Nat.card (Subgroup.zpowers gen) = p := by
      rw [htop, card_top, hPcard]
    rw [Nat.card_zpowers] at this
    exact this
  have hzpow : Subgroup.zpowers x = P := by
    apply le_antisymm
    · intro y hy
      obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hy
      rw [← hn]
      exact zpow_mem gen.property n
    · intro y hy
      have hyP : (⟨y, hy⟩ : (P : Subgroup G)) ∈ Subgroup.zpowers gen := hgen ⟨y, hy⟩
      obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hyP
      refine mem_zpowers_iff.mpr ⟨n, ?_⟩
      have hcoe := congrArg Subtype.val hn
      simpa [x, Subgroup.coe_zpow] using hcoe
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ Nat.card G := by
    rcases h_odd with ⟨k, hk⟩
    rw [h_card, hk]
    refine ⟨(2 * k + 1) * (k + 1), ?_⟩
    ring
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 h2dvd
  have hsq : g ^ 2 = 1 := by simpa [hg] using pow_orderOf_eq_one g
  have hginv : g⁻¹ = g := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hsq)
  have hgg : g * g = 1 := by simpa [pow_two] using hsq
  let U : Set G := {t : G | orderOf t = p} ∪ {1}
  have hU : U.ncard = p ^ 2 := by
    have hdis : Disjoint {t : G | orderOf t = p} ({1} : Set G) := by
      rw [Set.disjoint_singleton_right, Set.mem_setOf_eq, orderOf_one]
      exact hp.ne_one.symm
    have hcount := ncard_orderOf_eq_of_sylow_prime (G := G) (p := p) hPcard_all
    rw [Set.ncard_union_eq hdis, hcount, hn, Set.ncard_singleton]
    have hp1 : 1 ≤ p := hp.pos
    zify [hp1]
    ring
  have hS : (Set.univ \ U).ncard = p := by
    rw [Set.ncard_diff (Set.subset_univ U), Set.ncard_univ, h_card, hU]
    have hmul : p * (p + 1) = p ^ 2 + p := by ring
    rw [hmul, Nat.add_sub_cancel_left]
  let f : Fin p → G := fun i => x ^ (i : ℕ) * g * (x ^ (i : ℕ))⁻¹
  have hconjpow (y : G) : ∀ n : ℕ,
      (y * g * y⁻¹) ^ n = y * g ^ n * y⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      group
  have hordf : ∀ i : Fin p, orderOf (f i) = 2 := by
    intro i
    apply orderOf_eq_prime (p := 2)
    · rw [hconjpow, hsq, mul_one, mul_inv_cancel]
    · intro h1
      have h1' : x ^ (i : ℕ) * g * (x ^ (i : ℕ))⁻¹ = 1 := h1
      have hg1 : g = 1 := by
        calc
          g = (x ^ (i : ℕ))⁻¹ * (x ^ (i : ℕ) * g * (x ^ (i : ℕ))⁻¹) * x ^ (i : ℕ) := by group
          _ = (x ^ (i : ℕ))⁻¹ * 1 * x ^ (i : ℕ) := by rw [h1']
          _ = 1 := by group
      have : orderOf g = 1 := by rw [hg1, orderOf_one]
      rw [hg] at this
      exact absurd this (by decide)
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hval : (a : ℕ) ≠ (b : ℕ) := Fin.val_injective.ne hne
    have kill (u v : Fin p) (huv : f u = f v) (hlt : (u : ℕ) < (v : ℕ)) : False := by
      let k := (v : ℕ) - (u : ℕ)
      have hk0 : 0 < k := Nat.sub_pos_of_lt hlt
      have hkp : k < p := by
        have hv : (v : ℕ) < p := v.isLt
        omega
      have hvpow : x ^ (v : ℕ) = x ^ (u : ℕ) * x ^ k := by
        rw [← pow_add]
        congr 1
        omega
      have hcomm : x ^ k * g = g * x ^ k := by
        have h1 : x ^ (u : ℕ) * g * (x ^ (u : ℕ))⁻¹ =
            x ^ (u : ℕ) * x ^ k * g * (x ^ (u : ℕ) * x ^ k)⁻¹ := by
          change f u = x ^ (u : ℕ) * x ^ k * g * (x ^ (u : ℕ) * x ^ k)⁻¹
          rw [huv, ← hvpow]
        have h2 : g = x ^ k * g * (x ^ k)⁻¹ := by
          calc
            g = (x ^ (u : ℕ))⁻¹ * (x ^ (u : ℕ) * g * (x ^ (u : ℕ))⁻¹) * x ^ (u : ℕ) := by group
            _ = (x ^ (u : ℕ))⁻¹ * (x ^ (u : ℕ) * x ^ k * g * (x ^ (u : ℕ) * x ^ k)⁻¹) * x ^ (u : ℕ) := by rw [h1]
            _ = x ^ k * g * (x ^ k)⁻¹ := by group
        calc
          x ^ k * g = (x ^ k * g * (x ^ k)⁻¹) * x ^ k := by group
          _ = g * x ^ k := by rw [← h2]
      have hgcd : k.gcd (orderOf x) = 1 := by
        rw [hxord]
        exact (Nat.coprime_of_lt_prime hk0.ne' hkp hp).symm.gcd_eq_one
      have hleft : Subgroup.zpowers (x ^ k) ≤ P := by
        rw [← hzpow]
        exact zpowers_le.mpr <| mem_zpowers_iff.mpr ⟨(k : ℤ), by simp⟩
      have hright : P ≤ Subgroup.zpowers (x ^ k) := by
        rw [← hzpow]
        exact zpowers_le.mpr (mem_zpowers_pow_iff.mpr hgcd)
      have heq : Subgroup.zpowers (x ^ k) = P := le_antisymm hleft hright
      have hpowcomm : ∀ n : ℕ, (x ^ k) ^ n * g = g * (x ^ k) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          calc
            (x ^ k) ^ (n + 1) * g = (x ^ k) ^ n * (x ^ k * g) := by
              rw [pow_succ, mul_assoc]
            _ = (x ^ k) ^ n * (g * x ^ k) := by rw [hcomm]
            _ = ((x ^ k) ^ n * g) * x ^ k := by rw [← mul_assoc]
            _ = (g * (x ^ k) ^ n) * x ^ k := by rw [ih]
            _ = g * (x ^ k) ^ (n + 1) := by rw [mul_assoc, ← pow_succ]
      have hinvcomm : ∀ z : G, z * g = g * z → z⁻¹ * g = g * z⁻¹ := by
        intro z hz
        calc
          z⁻¹ * g = z⁻¹ * (g * z) * z⁻¹ := by group
          _ = z⁻¹ * (z * g) * z⁻¹ := by rw [hz]
          _ = g * z⁻¹ := by group
      have hall : ∀ y ∈ (P : Subgroup G), y * g = g * y := by
        intro y hy
        have hyz : y ∈ Subgroup.zpowers (x ^ k) := by simpa [heq] using hy
        obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hyz
        rw [← hn]
        cases n with
        | ofNat m => simpa [zpow_natCast] using hpowcomm m
        | negSucc m =>
          have hpos := hpowcomm (m + 1)
          simpa [zpow_negSucc] using hinvcomm _ hpos
      have hfix : ∀ y ∈ (P : Subgroup G), g * y * g⁻¹ = y := by
        intro y hy
        have hycomm : y * g = g * y := hall y hy
        calc
          g * y * g⁻¹ = (g * y) * g⁻¹ := by group
          _ = (y * g) * g⁻¹ := by rw [hycomm]
          _ = y := by group
      have hgN : g ∈ P.normalizer := by
        rw [mem_normalizer_iff]
        intro h
        constructor
        · intro hh
          simpa [hfix h hh] using hh
        · intro hh
          have hzmem : g * h * g⁻¹ ∈ (P : Subgroup G) := hh
          have hback : g * (g * h * g⁻¹) * g⁻¹ = h := by
            rw [hginv]
            calc
              g * (g * h * g) * g = (g * g) * h * (g * g) := by simp [mul_assoc]
              _ = 1 * h * 1 := by rw [hgg]
              _ = h := by simp
          have : h = g * (g * h * g⁻¹) * g⁻¹ := hback.symm
          rw [this, hfix _ hzmem]
          exact hzmem
      rw [hNP] at hgN
      have hdiv : orderOf g ∣ Nat.card (P : Subgroup G) := by
        rw [← Subgroup.orderOf_mk g hgN]
        exact orderOf_dvd_natCard (⟨g, hgN⟩ : (P : Subgroup G))
      rw [hPcard, hg] at hdiv
      have hmod : p % 2 = 0 := (Nat.dvd_iff_mod_eq_zero).mp hdiv
      have hodd : p % 2 = 1 := Nat.odd_iff.mp h_odd
      omega
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact kill a b hab hlt
    · exact kill b a hab.symm hgt
  have hsub : Set.range f ⊆ Set.univ \ U := by
    intro y hy
    obtain ⟨i, rfl⟩ := hy
    refine ⟨Set.mem_univ _, ?_⟩
    intro hyU
    rcases hyU with hord | h1
    · rw [Set.mem_setOf_eq] at hord
      exact hp2 (hordf i ▸ hord).symm
    · rw [Set.mem_singleton_iff] at h1
      have : orderOf (f i) = 1 := by rw [h1, orderOf_one]
      rw [hordf] at this
      exact absurd this (by decide)
  have heqset : Set.range f = Set.univ \ U := by
    apply Set.eq_of_subset_of_ncard_le hsub
    have hr : (Set.range f).ncard = p := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact le_of_eq (hS.trans hr.symm)
  rcases (p + 1).eq_two_pow_or_exists_odd_prime_and_dvd with ⟨n, hn⟩ | ⟨q, hq, hdvd, hodd⟩
  · exact ⟨n, hn⟩
  · exfalso
    haveI : Fact q.Prime := ⟨hq⟩
    have hdvdG : q ∣ Nat.card G := by
      rw [h_card]
      exact dvd_mul_of_dvd_right hdvd p
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' q hdvdG
    have hzmem : z ∈ Set.univ \ U := by
      refine ⟨Set.mem_univ _, ?_⟩
      intro hzU
      rcases hzU with hord | h1
      · rw [Set.mem_setOf_eq] at hord
        exact hnotdiv (by simpa [hz.symm.trans hord] using hdvd)
      · rw [Set.mem_singleton_iff] at h1
        have : orderOf z = 1 := by rw [h1, orderOf_one]
        exact hq.ne_one (hz.symm.trans this)
    have hzr : z ∈ Set.range f := by
      rw [heqset]
      exact hzmem
    obtain ⟨i, hi⟩ := hzr
    have hz2 : orderOf z = 2 := by rw [← hi, hordf]
    have hq2 : q = 2 := hz.symm.trans hz2
    exact absurd (hq2 ▸ hodd) (by decide : ¬ Odd 2)

end Problem4
