import Mathlib.Tactic.Group
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.NumberTheory.Divisors
import FATEX.SylowCount

open Equiv Equiv.Perm Subgroup SylowCount

namespace Problem89

/--
A group of order 336 is not simple. `n_7 ∈ {1, 8}`. The unique-Sylow case is a normal
subgroup. If `n_7 = 8`, conjugation embeds `G` into `A_8`, but the normalizer of a Sylow
7-subgroup has order 42, while every such normalizer in `A_8` has order 21.
-/
theorem not_isSimpleGroup_of_card_eq_336 (G : Type) [Group G] [Finite G]
    (h_card : Nat.card G = 336) : ¬ IsSimpleGroup G := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  haveI := finite_sylow (G := G) 7
  haveI : Fintype (Sylow 7 G) := Fintype.ofFinite _
  haveI : DecidableEq (Sylow 7 G) := Classical.decEq _
  have factorization_one (p : ℕ) (hp : p.Prime) (hdvd : p ∣ 336) (hnot : ¬ p ^ 2 ∣ 336) :
      (336).factorization p = 1 := by
    have hpos := Nat.Prime.factorization_pos_of_dvd hp (by decide : 336 ≠ 0) hdvd
    have hle : (336).factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (336).factorization p := by omega
      exact hnot ((hp.pow_dvd_iff_le_factorization (by decide)).2 h2)
    omega
  have hP (P : Sylow 7 G) : Nat.card (P : Subgroup G) = 7 := by
    rw [P.card_eq_multiplicity, h_card,
      factorization_one 7 (by decide) (by decide) (by decide), pow_one]
  have h7 : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 := by
    let P : Sylow 7 G := default
    have hidx : P.index = 48 := by
      have hmul := (P : Subgroup G).card_mul_index
      rw [hP P, h_card] at hmul
      omega
    have hdvd : Nat.card (Sylow 7 G) ∣ 48 := by
      have := P.card_dvd_index
      rwa [hidx] at this
    have hmod := card_sylow_modEq_one 7 G
    have hdivs : (48).divisors = {1, 2, 3, 4, 6, 8, 12, 16, 24, 48} := by decide
    have hn : Nat.card (Sylow 7 G) ∈ (48).divisors := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
    rw [hdivs] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with h | h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · exact Or.inr h
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
  have hnot : Nat.card G ≠ 7 ^ (Nat.card G).factorization 7 := by
    rw [h_card, factorization_one 7 (by decide) (by decide) (by decide), pow_one]
    decide
  rcases h7 with h7_1 | h7_8
  · exact not_isSimpleGroup_of_card_sylow_eq_one h7_1 (by rw [h_card]; decide) hnot
  · intro hS
    have hα : Fintype.card (Sylow 7 G) = 8 := by
      rw [← Nat.card_eq_fintype_card, h7_8]
    let φ : G →* Perm (Sylow 7 G) := MulAction.toPermHom G (Sylow 7 G)
    have hker : φ.ker = ⊥ ∨ φ.ker = ⊤ :=
      hS.eq_bot_or_eq_top_of_normal φ.ker inferInstance
    have hnotTop : φ.ker ≠ ⊤ := by
      intro htop
      have hfix : ∀ (x : G) (Q : Sylow 7 G), x • Q = Q := by
        intro x Q
        have hx : φ x = 1 := by
          have : x ∈ φ.ker := by simp [htop]
          simpa using this
        simpa [MulAction.toPermHom_apply] using congrFun (congrArg DFunLike.coe hx) Q
      haveI : Subsingleton (Sylow 7 G) :=
        ⟨fun Q R => by
          obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G Q R
          rw [← hx, hfix x Q]⟩
      have hone : Nat.card (Sylow 7 G) = 1 :=
        Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
      omega
    have hbot : φ.ker = ⊥ := by
      rcases hker with h | h
      · exact h
      · exact absurd h hnotTop
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hbot
    let ψ : G →* ℤˣ := MonoidHom.comp sign φ
    have hkerψ : ψ.ker = ⊥ ∨ ψ.ker = ⊤ :=
      hS.eq_bot_or_eq_top_of_normal ψ.ker inferInstance
    have hsign : ∀ g : G, sign (φ g) = 1 := by
      rcases hkerψ with hbotψ | htopψ
      · have hinjψ : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbotψ
        have hle := Nat.card_le_card_of_injective ψ hinjψ
        rw [h_card, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int] at hle
        omega
      · intro g
        have : g ∈ ψ.ker := by simp [htopψ]
        simpa [ψ, MonoidHom.mem_ker] using this
    let φA : G →* alternatingGroup (Sylow 7 G) :=
      φ.codRestrict (alternatingGroup (Sylow 7 G)) fun g => mem_alternatingGroup.mpr (hsign g)
    have hinjA : Function.Injective φA :=
      (MonoidHom.injective_codRestrict φ (alternatingGroup (Sylow 7 G)) _).mpr hinj
    let P : Sylow 7 G := default
    have hN : Nat.card P.normalizer = 42 := by
      have hidx : P.normalizer.index = 8 := by
        rw [← P.card_eq_index_normalizer, h7_8]
      have hmul := P.normalizer.card_mul_index
      rw [hidx, h_card] at hmul
      omega
    let Qsub : Subgroup (alternatingGroup (Sylow 7 G)) := (P : Subgroup G).map φA
    have hQcard : Nat.card Qsub = 7 := by
      have e := equivMapOfInjective (P : Subgroup G) φA hinjA
      rw [← Nat.card_congr e.toEquiv]
      exact hP P
    haveI : Nontrivial (Sylow 7 G) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [hα]; decide)
    have hA : Nat.card (alternatingGroup (Sylow 7 G)) = 20160 := by
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, hα]
      decide
    have hfac : (Nat.card (alternatingGroup (Sylow 7 G))).factorization 7 = 1 := by
      rw [hA]
      have hpos := Nat.Prime.factorization_pos_of_dvd (by decide : Nat.Prime 7)
        (by decide : (20160 : ℕ) ≠ 0) (by decide : 7 ∣ 20160)
      have hle : (20160).factorization 7 ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ (20160).factorization 7 := by omega
        exact (by decide : ¬ 7 ^ 2 ∣ 20160)
          (((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization (by decide)).2 h2)
      omega
    let Q : Sylow 7 (alternatingGroup (Sylow 7 G)) :=
      Sylow.ofCard Qsub (by rw [hQcard, hfac, pow_one])
    have hSyl (R : Sylow 7 (alternatingGroup (Sylow 7 G))) :
        Nat.card (R : Subgroup (alternatingGroup (Sylow 7 G))) = 7 := by
      rw [R.card_eq_multiplicity, hfac, pow_one]
    haveI := finite_sylow (G := alternatingGroup (Sylow 7 G)) 7
    have hcount := ncard_orderOf_eq_of_sylow_prime (G := alternatingGroup (Sylow 7 G)) (p := 7) hSyl
    have h5760 : ({g : alternatingGroup (Sylow 7 G) | orderOf g = 7} : Set _).ncard = 5760 := by
      have hct :
          Finset.card ({σ : Perm (Sylow 7 G) | σ.cycleType = ({7} : Multiset ℕ)} : Finset (Perm (Sylow 7 G))) =
            5760 := by
        rw [card_of_cycleType]
        have hcond :
            (({7} : Multiset ℕ)).sum ≤ Fintype.card (Sylow 7 G) ∧
              ∀ a ∈ ({7} : Multiset ℕ), 2 ≤ a := by
          constructor
          · simp [hα]
          · intro a ha
            simp only [Multiset.mem_singleton] at ha
            omega
        rw [if_pos hcond]
        simp [hα, Multiset.sum_singleton, Multiset.prod_singleton, Multiset.toFinset_singleton,
          Multiset.count_singleton, Nat.factorial]
      have hset : {σ : Perm (Sylow 7 G) | orderOf σ = 7} =
          {σ : Perm (Sylow 7 G) | σ.cycleType = ({7} : Multiset ℕ)} := by
        ext σ
        constructor
        · intro hσ
          have hlcm : σ.cycleType.lcm = 7 := by rw [lcm_cycleType, hσ]
          have hpart : ∀ n ∈ σ.cycleType, n = 7 := by
            intro n hn
            have hdvd : n ∣ 7 := by rw [← hlcm]; exact Multiset.dvd_lcm hn
            have h2 := two_le_of_mem_cycleType hn
            rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd with h1 | h7
            · omega
            · exact h7
          have hrep : σ.cycleType = Multiset.replicate σ.cycleType.card 7 :=
            (Multiset.eq_replicate_card).2 hpart
          have hsum : σ.cycleType.sum = 7 * σ.cycleType.card := by
            conv_lhs => rw [hrep]
            rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
          have hsumle : σ.cycleType.sum ≤ 8 := by
            rw [sum_cycleType]
            simpa [hα] using σ.support.card_le_univ
          have hcard1 : σ.cycleType.card = 1 := by
            have hpos : 0 < σ.cycleType.card := by
              by_contra h0
              have : σ.cycleType.card = 0 := by omega
              have hempty : σ.cycleType = 0 := Multiset.card_eq_zero.mp this
              rw [hempty, Multiset.lcm_zero] at hlcm
              omega
            have : σ.cycleType.card ≤ 1 := by
              have : 7 * σ.cycleType.card ≤ 8 := by simpa [hsum] using hsumle
              omega
            omega
          simp only [Set.mem_setOf_eq]
          rw [hrep, hcard1, Multiset.replicate_one]
        · intro hσ
          simp only [Set.mem_setOf_eq] at hσ ⊢
          rw [← lcm_cycleType, hσ, Multiset.lcm_singleton, normalize_eq]
      have hperm : ({σ : Perm (Sylow 7 G) | orderOf σ = 7} : Set (Perm (Sylow 7 G))).ncard = 5760 := by
        rw [hset, Set.ncard_eq_toFinset_card]
        rw [← hct]
        congr 1
        ext σ
        simp
      have hbij :
          ({g : alternatingGroup (Sylow 7 G) | orderOf g = 7} : Set _).ncard =
            ({σ : Perm (Sylow 7 G) | orderOf σ = 7} : Set _).ncard :=
        Set.ncard_congr (fun g _ => (g : Perm (Sylow 7 G)))
          (fun g hg => by
            simp only [Set.mem_setOf_eq] at hg ⊢
            rw [Subgroup.orderOf_coe]
            exact hg)
          (fun g₁ g₂ _ _ h => Subtype.ext h)
          (fun σ hσ => by
            have hcy : σ.cycleType = ({7} : Multiset ℕ) := by simpa [hset] using hσ
            have hcyc : σ.IsCycle := (card_cycleType_eq_one).1 (by simp [hcy])
            have hsup : σ.support.card = 7 := by
              rw [← sum_cycleType, hcy, Multiset.sum_singleton]
            have hmem : σ ∈ alternatingGroup (Sylow 7 G) := by
              rw [mem_alternatingGroup, IsCycle.sign hcyc, hsup]
              decide
            refine ⟨⟨σ, hmem⟩, ?_, rfl⟩
            simp only [Set.mem_setOf_eq] at hσ ⊢
            rw [orderOf_mk]
            exact hσ)
      rw [hbij]
      exact hperm
    rw [h5760] at hcount
    have hn7 : Nat.card (Sylow 7 (alternatingGroup (Sylow 7 G))) = 960 := by
      omega
    have hN21 : Nat.card Q.normalizer = 21 := by
      have hidx : Q.normalizer.index = 960 := by
        rw [← Q.card_eq_index_normalizer, hn7]
      have hmul := Q.normalizer.card_mul_index
      rw [hidx, hA] at hmul
      omega
    have hland : ∀ g : ↥P.normalizer, φA g.1 ∈ Q.normalizer := by
      intro g
      rw [mem_normalizer_iff]
      have hcoe : (Q : Subgroup (alternatingGroup (Sylow 7 G))) = Qsub := Sylow.coe_ofCard _ _
      rw [hcoe]
      intro n
      have hg := mem_normalizer_iff.mp g.property
      constructor
      · intro hn
        obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
        refine mem_map.mpr ⟨g.1 * p * g.1⁻¹, (hg p).mp hp, ?_⟩
        simp [map_mul, map_inv]
      · intro hn
        obtain ⟨p, hp, hpφ⟩ := mem_map.mp hn
        have hginv : g.1⁻¹ ∈ P.normalizer := inv_mem g.property
        have hback : g.1⁻¹ * p * g.1 ∈ (P : Subgroup G) := by
          have := (mem_normalizer_iff.mp hginv p).mp hp
          simpa using this
        have hn' : n = φA (g.1⁻¹ * p * g.1) := by
          calc
            n = (φA g.1)⁻¹ * (φA g.1 * n * (φA g.1)⁻¹) * φA g.1 := by group
            _ = (φA g.1)⁻¹ * φA p * φA g.1 := by rw [hpφ]
            _ = φA (g.1⁻¹ * p * g.1) := by rw [← map_inv, ← map_mul, ← map_mul]
        rw [hn']
        exact mem_map.mpr ⟨g.1⁻¹ * p * g.1, hback, rfl⟩
    let ρ : ↥P.normalizer →* ↥Q.normalizer :=
      (φA.comp P.normalizer.subtype).codRestrict Q.normalizer hland
    have hinjρ : Function.Injective ρ := by
      intro x y hxy
      apply Subtype.ext
      apply hinjA
      exact congrArg (fun z : ↥Q.normalizer => (z : alternatingGroup (Sylow 7 G))) hxy
    have hle := Nat.card_le_card_of_injective ρ hinjρ
    rw [hN, hN21] at hle
    omega

end Problem89
