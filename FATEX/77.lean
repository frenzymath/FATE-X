import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Spectrum.Prime.LTSeries

/-!
FATE-X 77. Between two primes in a Noetherian ring, if the quotient has height greater than 1,
there are infinitely many intermediate primes of height one larger than the lower prime and
quotient height one smaller.
-/

open Ideal IsLocalRing

namespace Problem77

open scoped nonZeroDivisors

private lemma ringKrullDim_quotient_eq (R : Type*) [CommRing R] (I : Ideal R) :
    ringKrullDim (R ⧸ I) = Order.krullDim (PrimeSpectrum.zeroLocus (R := R) I) := by
  rw [ringKrullDim, Order.krullDim_eq_of_orderIso I.primeSpectrumQuotientOrderIsoZeroLocus]

private lemma ringKrullDim_quotient_succ_le_of_nonZeroDivisor {R : Type*} [CommRing R]
    {r : R} (hr : r ∈ R⁰) :
    ringKrullDim (R ⧸ Ideal.span {r}) + 1 ≤ ringKrullDim R := by
  by_cases hr' : Ideal.span {r} = ⊤
  · rw [hr', ringKrullDim_eq_bot_of_subsingleton]
    simp
  have : Nonempty (PrimeSpectrum.zeroLocus (R := R) (Ideal.span {r})) := by
    rwa [Set.nonempty_coe_sort, Set.nonempty_iff_ne_empty, ne_eq,
      PrimeSpectrum.zeroLocus_empty_iff_eq_top]
  have := Ideal.Quotient.nontrivial_iff.mpr hr'
  have := (Ideal.Quotient.mk (Ideal.span {r})).domain_nontrivial
  rw [ringKrullDim_quotient_eq, Order.krullDim_eq_iSup_length, ringKrullDim,
    Order.krullDim_eq_iSup_length, ← WithBot.coe_one, ← WithBot.coe_add,
    ENat.iSup_add, WithBot.coe_le_coe, iSup_le_iff]
  intro l
  obtain ⟨p, hp, hp'⟩ := Ideal.exists_minimalPrimes_le (J := l.head.1.asIdeal) bot_le
  let p' : PrimeSpectrum R := ⟨p, hp.1.1⟩
  have hp' : p' < l.head := lt_of_le_of_ne hp' fun h ↦ Set.disjoint_iff.mp
    (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp)
    ⟨show r ∈ p by simpa [← h] using l.head.2, hr⟩
  refine le_trans ?_ (le_iSup _ ((l.map Subtype.val (fun _ _ ↦ id)).cons p' hp'))
  simp

lemma withBot_eq_sub_one_of_add_one {a : WithBot ℕ∞} {n : ℕ} (hn : 0 < n) (h : a + 1 = n) :
    a = (n - 1 : ℕ) := by
  cases a with
  | bot => simp at h
  | coe a =>
    have h' : a + 1 = n := WithBot.coe_inj.mp (by simpa [WithBot.coe_add] using h)
    cases a with
    | top => simp at h'
    | coe k =>
      have hk : k + 1 = n := ENat.coe_inj.mp (by simpa [ENat.coe_add] using h')
      have hk' : k = n - 1 := by omega
      subst hk'
      rfl

/-- Avoid a finite set of primes in a Noetherian local domain of dimension `d > 1` by a height-one
prime whose quotient still has dimension `d - 1`. -/
lemma exists_good_height_one_of_local_domain (R : Type) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] {d : ℕ} (hd : 1 < d) (hdim : ringKrullDim R = d)
    {T : Set (Ideal R)} (hT : T.Finite) (hTprime : ∀ p ∈ T, p.IsPrime)
    (havoid : ∀ p ∈ T, ¬ maximalIdeal R ≤ p) :
    ∃ p : Ideal R, p.IsPrime ∧ p.height = 1 ∧
      ((maximalIdeal R).map (Ideal.Quotient.mk p)).height = (d - 1 : ℕ) ∧
      (∃ y : R, y ∈ p ∧ y ∈ maximalIdeal R ∧ y ≠ 0 ∧ p ∈ (span {y}).minimalPrimes ∧
        ∀ q ∈ T, y ∉ q) := by
  classical
  let m := maximalIdeal R
  have hmheight : m.height = d := by
    have h := maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [hdim] at h
    exact WithBot.coe_inj.mp h
  have hm_ne_bot : m ≠ ⊥ := by
    intro hbot
    have : m.height = 0 := by simp [hbot, Ideal.height_bot]
    rw [hmheight] at this
    exact (by omega : d ≠ 0) (ENat.coe_inj.mp this)
  obtain ⟨x, hxm, hx0, hxT⟩ : ∃ x ∈ m, x ≠ 0 ∧ ∀ q ∈ T, x ∉ q := by
    by_cases hTe : T = ∅
    · have : ∃ y ∈ m, y ≠ 0 := by
        by_contra h
        push_neg at h
        apply hm_ne_bot
        exact le_antisymm (fun y hy => by simpa using h y hy) bot_le
      obtain ⟨y, hy, hy0⟩ := this
      exact ⟨y, hy, hy0, by simp [hTe]⟩
    · have hnot : ¬ (m : Set R) ⊆ ⋃ q ∈ T, (q : Set R) := by
        rw [subset_union_prime_finite hT ⊥ ⊥]
        · push_neg
          intro q hq hle
          exact havoid q hq hle
        · intro q hq _ _
          exact hTprime q hq
      obtain ⟨x, hxm, hxU⟩ := Set.not_subset.mp hnot
      refine ⟨x, hxm, ?_, ?_⟩
      · rintro rfl
        obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hTe
        exact hxU (Set.mem_iUnion₂.mpr ⟨q, hq, zero_mem q⟩)
      · intro q hq hxq
        exact hxU (Set.mem_iUnion₂.mpr ⟨q, hq, hxq⟩)
  have hxreg : x ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hx0
  have hle_dim : ringKrullDim R ≤ ringKrullDim (R ⧸ span {x}) + 1 := by
    have hsub : (({x} : Finset R) : Set R) ⊆ Ring.jacobson R := by
      simpa [ringJacobson_eq_maximalIdeal] using Set.singleton_subset_iff.mpr hxm
    have h := ringKrullDim_le_ringKrullDim_quotient_add_card ({x} : Finset R) hsub
    rwa [Finset.coe_singleton] at h
  have hge_dim : ringKrullDim (R ⧸ span {x}) + 1 ≤ ringKrullDim R :=
    ringKrullDim_quotient_succ_le_of_nonZeroDivisor hxreg
  have hdimx : ringKrullDim (R ⧸ span {x}) + 1 = ringKrullDim R :=
    le_antisymm hge_dim hle_dim
  rw [hdim] at hdimx
  have hdimA : ringKrullDim (R ⧸ span {x}) = (d - 1 : ℕ) :=
    withBot_eq_sub_one_of_add_one (by omega) hdimx
  let A := R ⧸ span {x}
  have hspan_ne : span {x} ≠ ⊤ := by
    intro htop
    rw [span_singleton_eq_top] at htop
    exact ((mem_maximalIdeal x).mp hxm) htop
  haveI : Nontrivial A := (Ideal.Quotient.nontrivial_iff).mpr hspan_ne
  haveI : IsLocalRing A :=
    of_surjective' (Ideal.Quotient.mk (span {x})) Ideal.Quotient.mk_surjective
  haveI : IsNoetherianRing A := Ideal.Quotient.isNoetherianRing (span {x})
  let mA : Ideal A := m.map (Ideal.Quotient.mk (span {x}))
  haveI : IsLocalHom (Ideal.Quotient.mk (span {x})) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hmA : mA = maximalIdeal A := le_antisymm
    (by
      rw [map_le_iff_le_comap]
      intro y hy
      rw [mem_comap]
      exact map_nonunit (Ideal.Quotient.mk (span {x})) y hy) (by
      intro y hy
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hy' : y ∈ m := by
        rw [mem_maximalIdeal] at hy ⊢
        intro hu
        exact hy (hu.map (Ideal.Quotient.mk (span {x})))
      exact mem_map_of_mem _ hy')
  have hmAheight : (maximalIdeal A).height = (d - 1 : ℕ) := by
    have h := maximalIdeal_height_eq_ringKrullDim (R := A)
    rw [hdimA] at h
    exact WithBot.coe_inj.mp h
  obtain ⟨l, hlast, hlen⟩ := (maximalIdeal A).exists_ltSeries_length_eq_height
  have hlen' : l.length = d - 1 := by
    apply ENat.coe_inj.mp
    rw [hlen, hmAheight]
  have hno_below : ∀ r : PrimeSpectrum A, ¬ r < l.head := by
    intro r hr
    have hlen_cons : (l.cons r hr).length = l.length + 1 := by simp
    have hlen_d : (l.cons r hr).length = d := by rw [hlen_cons, hlen']; omega
    have hht := Order.length_le_height_last (p := l.cons r hr)
    rw [hlen_d] at hht
    have hlast_ht : Order.height (l.cons r hr).last = (d - 1 : ℕ) := by
      rw [RelSeries.last_cons, hlast, ← Ideal.primeHeight, ← height_eq_primeHeight, hmAheight]
    rw [hlast_ht] at hht
    have : (d : ℕ) ≤ d - 1 := ENat.coe_le_coe.mp (by simpa using hht)
    omega
  haveI : l.head.asIdeal.IsPrime := l.head.isPrime
  have hminA : l.head.asIdeal ∈ minimalPrimes A := by
    rw [minimalPrimes_eq_minimals]
    refine ⟨l.head.isPrime, ?_⟩
    intro r hr hle
    by_contra hne
    exact hno_below ⟨r, hr⟩ (lt_of_le_not_ge hle hne)
  let q : Ideal R := l.head.asIdeal.comap (Ideal.Quotient.mk (span {x}))
  haveI : q.IsPrime := inferInstance
  have hqmin : q ∈ (span {x}).minimalPrimes := by
    have hker : (⊥ : Ideal A).comap (Ideal.Quotient.mk (span {x})) = span {x} := by
      rw [← RingHom.ker_eq_comap_bot, mk_ker]
    rw [← hker, comap_minimalPrimes_eq_of_surjective Ideal.Quotient.mk_surjective]
    exact ⟨l.head.asIdeal, by simpa [minimalPrimes] using hminA, rfl⟩
  have hqht : q.height ≤ 1 :=
    height_le_one_of_isPrincipal_of_mem_minimalPrimes (span {x}) q hqmin
  have hxq : x ∈ q := hqmin.1.2 (subset_span rfl)
  have hqne : q ≠ ⊥ := fun hbot => hx0 (by simpa [hbot] using hxq)
  have hqge : (1 : ℕ∞) ≤ q.height := by
    have hlt : (⊥ : Ideal R) < q := lt_of_le_of_ne bot_le hqne.symm
    have h := primeHeight_add_one_le_of_lt hlt
    rw [← Ideal.height_eq_primeHeight, height_bot] at h
    simpa [height_eq_primeHeight] using h
  have hq1 : q.height = 1 := le_antisymm hqht hqge
  have hmAcomap : mA.comap (Ideal.Quotient.mk (span {x})) = m := by
    rw [comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, mk_ker]
    exact sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hxm))
  let lR : LTSeries (PrimeSpectrum R) :=
    l.map (PrimeSpectrum.comap (Ideal.Quotient.mk (span {x})))
      (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
  have hlenR : lR.length = d - 1 := by simp [lR, hlen']
  have hlastR : lR.last.asIdeal = m := by
    simp [lR, hlast]
    rw [← hmA, hmAcomap]
  have hheadR : lR.head.asIdeal = q := by simp [lR, q]
  have hcontains : ∀ i, q ≤ (lR i).asIdeal := by
    intro i
    have hmono : lR.head.asIdeal ≤ (lR i).asIdeal := by
      simpa using (lR.monotone (Fin.zero_le i))
    simpa [hheadR] using hmono
  let toQ : Fin (lR.length + 1) → PrimeSpectrum (R ⧸ q) := fun i =>
    ⟨(lR i).asIdeal.map (Ideal.Quotient.mk q),
      map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (mk_ker.trans_le (hcontains i))⟩
  have htoQ : StrictMono toQ := by
    intro i j hij
    have hlt : (lR i).asIdeal < (lR j).asIdeal := lR.strictMono hij
    refine lt_of_le_of_ne (map_mono hlt.le) ?_
    intro hEq
    have hcomp : (lR i).asIdeal = (lR j).asIdeal := by
      have hEqI := congrArg PrimeSpectrum.asIdeal hEq
      have hcomp := congrArg (fun I : Ideal (R ⧸ q) => I.comap (Ideal.Quotient.mk q)) hEqI
      simpa [toQ, comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, mk_ker, sup_eq_left.mpr (hcontains i),
        sup_eq_left.mpr (hcontains j)] using hcomp
    exact hlt.ne hcomp
  let lq : LTSeries (PrimeSpectrum (R ⧸ q)) := LTSeries.mk lR.length toQ htoQ
  have hlenq : lq.length = d - 1 := by simp [lq, hlenR]
  have hlastq : lq.last.asIdeal = m.map (Ideal.Quotient.mk q) := by
    change (toQ (Fin.last lR.length)).asIdeal = _
    simp [toQ, show lR (Fin.last lR.length) = lR.last from rfl, hlastR]
  have hge : (d - 1 : ℕ) ≤ (m.map (Ideal.Quotient.mk q)).height := by
    have hlen_le : (lq.length : ℕ∞) ≤ (lq.last.asIdeal).height := by
      simpa [height_eq_primeHeight, primeHeight] using Order.length_le_height_last (p := lq)
    rw [hlenq, hlastq] at hlen_le
    exact hlen_le
  have hle : (m.map (Ideal.Quotient.mk q)).height ≤ (d - 1 : ℕ) := by
    have hfac : span {x} ≤ q := span_le.mpr (Set.singleton_subset_iff.mpr hxq)
    let f := Ideal.Quotient.factor hfac
    have hsurj : Function.Surjective f := by
      intro z
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Ideal.Quotient.mk _ z, Ideal.Quotient.factor_mk hfac z⟩
    have hdimle : ringKrullDim (R ⧸ q) ≤ (d - 1 : ℕ) := by
      simpa [hdimA] using ringKrullDim_le_of_surjective f hsurj
    haveI : Nontrivial (R ⧸ q) :=
      (Ideal.Quotient.nontrivial_iff).mpr (Ideal.IsPrime.ne_top ‹_›)
    haveI : IsLocalRing (R ⧸ q) :=
      of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
    have hmQ : m.map (Ideal.Quotient.mk q) = maximalIdeal (R ⧸ q) := le_antisymm
      (by
        haveI : IsLocalHom (Ideal.Quotient.mk q) :=
          IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
        rw [map_le_iff_le_comap]
        intro y hy
        rw [mem_comap]
        exact map_nonunit (Ideal.Quotient.mk q) y hy)
      (by
        intro y hy
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hy' : y ∈ m := by
          rw [mem_maximalIdeal] at hy ⊢
          intro hu
          exact hy (hu.map (Ideal.Quotient.mk q))
        exact mem_map_of_mem _ hy')
    have hheight : ((m.map (Ideal.Quotient.mk q)).height : WithBot ℕ∞) = ringKrullDim (R ⧸ q) := by
      rw [hmQ, maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.mp (hheight.trans_le hdimle)
  exact ⟨q, inferInstance, hq1, le_antisymm hle hge, x, hxq, hxm, hx0, hqmin, hxT⟩

lemma mem_minimalPrimes_insert_of_unique {R : Type} [CommRing R] {p q : Ideal R} [p.IsPrime]
    [q.IsPrime] (hpq : p ≤ q) {s : Finset R}
    (hs : p ∈ (span (s : Set R)).minimalPrimes) {x : R}
    (hx : q.map (Ideal.Quotient.mk p) ∈ (span {Ideal.Quotient.mk p x}).minimalPrimes)
    (hunique : ∀ m ∈ (span (s : Set R)).minimalPrimes, m ≤ q → m = p) :
    q ∈ (span (insert x (s : Set R))).minimalPrimes := by
  classical
  have hxq : x ∈ q := by
    have := hx.1.2 (subset_span rfl)
    simpa [mem_quotient_iff_mem hpq] using this
  have hspan : span (insert x (s : Set R)) = span (s : Set R) ⊔ span {x} := by
    simp [span_insert, sup_comm]
  rw [hspan]
  refine ⟨⟨inferInstance, sup_le (le_trans (span_le.mpr fun a ha => hs.1.2 (subset_span ha)) hpq)
    (span_le.mpr (Set.singleton_subset_iff.mpr hxq))⟩, ?_⟩
  intro r hr hrle
  haveI : r.IsPrime := hr.1
  have hsle : span (s : Set R) ≤ r := le_sup_left.trans hr.2
  obtain ⟨m, hm, hmr⟩ := exists_minimalPrimes_le hsle
  have hmEq : m = p := hunique m hm (hmr.trans hrle)
  have hpr : p ≤ r := hmEq ▸ hmr
  have hxrr : span {x} ≤ r := le_sup_right.trans hr.2
  haveI : (r.map (Ideal.Quotient.mk p)).IsPrime :=
    map_isPrime_of_surjective Ideal.Quotient.mk_surjective (mk_ker.trans_le hpr)
  have hrmap : span {Ideal.Quotient.mk p x} ≤ r.map (Ideal.Quotient.mk p) := by
    rw [span_le, Set.singleton_subset_iff]
    exact mem_map_of_mem _ (hxrr (subset_span rfl))
  have hge_map := hx.2 ⟨inferInstance, hrmap⟩ (map_mono hrle)
  have heq : r.map (Ideal.Quotient.mk p) = q.map (Ideal.Quotient.mk p) :=
    le_antisymm (map_mono hrle) hge_map
  have hcomp := congrArg (fun I : Ideal (R ⧸ p) => I.comap (Ideal.Quotient.mk p)) heq
  have hrq : r = q := by
    simpa [comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      mk_ker, sup_eq_left.mpr hpr, sup_eq_left.mpr hpq] using hcomp
  exact hrq.symm.le

lemma quotient_height_eq_of_ltSeries {R : Type} [CommRing R] {P Q : Ideal R} [P.IsPrime]
    [Q.IsPrime] (lePQ : P ≤ Q) :
    (Q.map (Ideal.Quotient.mk P)).height =
      Order.height (⟨⟨Q, inferInstance⟩, lePQ⟩ : PrimeSpectrum.zeroLocus (R := R) P) := by
  haveI : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    map_isPrime_of_surjective Ideal.Quotient.mk_surjective (mk_ker.trans_le lePQ)
  rw [Ideal.height_eq_primeHeight, Ideal.primeHeight]
  let e := P.primeSpectrumQuotientOrderIsoZeroLocus
  have he : e ⟨Q.map (Ideal.Quotient.mk P), inferInstance⟩ = ⟨⟨Q, inferInstance⟩, lePQ⟩ := by
    apply Subtype.ext
    apply PrimeSpectrum.ext
    change (Q.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = Q
    rw [comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      mk_ker, sup_eq_left.mpr lePQ]
  rw [← he]
  exact (Order.height_orderIso e _).symm

lemma zeroLocus_localization_orderIso {R : Type} [CommRing R] (P Q : Ideal R) [P.IsPrime]
    [Q.IsPrime] (lePQ : P ≤ Q) :
    let RQ := Localization.AtPrime Q
    let PQ : Ideal RQ := P.map (algebraMap R RQ)
    haveI : PQ.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime Q lePQ
    ((⟨⟨maximalIdeal RQ, inferInstance⟩,
        IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)⟩ :
          PrimeSpectrum.zeroLocus (R := RQ) PQ) |> Order.height) =
      Order.height (⟨⟨Q, inferInstance⟩, lePQ⟩ : PrimeSpectrum.zeroLocus (R := R) P) := by
  intro RQ PQ
  haveI : PQ.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime Q lePQ
  let f := IsLocalization.AtPrime.primeSpectrumOrderIso RQ Q
  let e : PrimeSpectrum.zeroLocus (R := RQ) PQ ≃o
      {x : PrimeSpectrum R // P ≤ x.asIdeal ∧ x.asIdeal ≤ Q} :=
    { toFun := fun x =>
        ⟨(f x.1).1, by
          refine ⟨?_, (f x.1).2⟩
          have hx : PQ ≤ x.1.asIdeal := x.2
          rw [Ideal.map_le_iff_le_comap] at hx
          exact hx⟩
      invFun := fun y =>
        ⟨f.symm ⟨y.1, y.2.2⟩, by
          change PQ ≤ (f.symm ⟨y.1, y.2.2⟩).asIdeal
          exact Ideal.map_mono y.2.1⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact f.left_inv x.1
      right_inv := fun y => by
        apply Subtype.ext
        exact congrArg (fun z : {p : PrimeSpectrum R // p.asIdeal ≤ Q} => z.1)
          (f.right_inv ⟨y.1, y.2.2⟩)
      map_rel_iff' := @fun a b => by
        change (f a.1).1 ≤ (f b.1).1 ↔ a ≤ b
        exact f.map_rel_iff }
  have h1 := Order.height_orderIso e ⟨⟨maximalIdeal RQ, inferInstance⟩,
    IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)⟩
  rw [← h1]
  have hm : (f ⟨maximalIdeal RQ, inferInstance⟩).1 = ⟨Q, inferInstance⟩ := by
    apply PrimeSpectrum.ext
    exact IsLocalization.AtPrime.comap_maximalIdeal RQ Q
  apply le_antisymm
  · rw [Order.height_eq_iSup_last_eq, iSup_le_iff]
    intro l
    rw [iSup_le_iff]
    intro hlast
    let toZ : Fin (l.length + 1) → PrimeSpectrum.zeroLocus (R := R) P :=
      fun i => ⟨(l i).1, (l i).2.1⟩
    have htoZ : StrictMono toZ := fun i j hij => l.strictMono hij
    let lZ : LTSeries (PrimeSpectrum.zeroLocus (R := R) P) := LTSeries.mk l.length toZ htoZ
    have hlastZ : lZ.last = ⟨⟨Q, inferInstance⟩, lePQ⟩ := by
      apply Subtype.ext
      have := congrArg Subtype.val hlast
      simpa [lZ, toZ, show l (Fin.last l.length) = l.last from rfl, e, hm] using this
    rw [← hlastZ]
    exact Order.length_le_height_last (p := lZ)
  · rw [Order.height_eq_iSup_last_eq, iSup_le_iff]
    intro l
    rw [iSup_le_iff]
    intro hlast
    have hleQ : ∀ i, (l i).1.asIdeal ≤ Q := by
      intro i
      have hmono : (l i).1.asIdeal ≤ l.last.1.asIdeal := (l.monotone (Fin.le_last i))
      have hlastQ : l.last.1.asIdeal = Q := congrArg (fun z => z.1.asIdeal) hlast
      exact hmono.trans hlastQ.le
    let toI : Fin (l.length + 1) → {x : PrimeSpectrum R // P ≤ x.asIdeal ∧ x.asIdeal ≤ Q} :=
      fun i => ⟨(l i).1, ⟨(l i).2, hleQ i⟩⟩
    have htoI : StrictMono toI := fun i j hij => l.strictMono hij
    let lI : LTSeries {x : PrimeSpectrum R // P ≤ x.asIdeal ∧ x.asIdeal ≤ Q} :=
      LTSeries.mk l.length toI htoI
    have hlastI : lI.last = e ⟨⟨maximalIdeal RQ, inferInstance⟩,
        IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)⟩ := by
      apply Subtype.ext
      have := congrArg Subtype.val hlast
      simpa [lI, toI, show l (Fin.last l.length) = l.last from rfl, e, hm] using this
    rw [← hlastI]
    exact Order.length_le_height_last (p := lI)

lemma infinite_intermediate_primes_local (R : Type) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (P : Ideal R) [P.IsPrime] (h d : ℕ) (hd : 1 < d) (ht1 : P.height = h)
    (ht2 : ((maximalIdeal R).map (Ideal.Quotient.mk P)).height = d) :
    {P' : Ideal R | P ≤ P' ∧ P'.IsPrime ∧ P'.height = h + 1 ∧
      ((maximalIdeal R).map (Ideal.Quotient.mk P')).height = d - 1}.Infinite := by
  classical
  let m := maximalIdeal R
  let S := R ⧸ P
  haveI : IsDomain S := Ideal.Quotient.isDomain P
  haveI : IsNoetherianRing S := Ideal.Quotient.isNoetherianRing P
  haveI : IsLocalRing S := of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  haveI : IsLocalHom (Ideal.Quotient.mk P) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hmS : m.map (Ideal.Quotient.mk P) = maximalIdeal S := le_antisymm
    (by
      rw [map_le_iff_le_comap]
      intro y hy
      rw [mem_comap]
      exact map_nonunit (Ideal.Quotient.mk P) y hy)
    (by
      intro y hy
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hy' : y ∈ m := by
        rw [mem_maximalIdeal] at hy ⊢
        intro hu
        exact hy (hu.map (Ideal.Quotient.mk P))
      exact mem_map_of_mem _ hy')
  have hdimS : ringKrullDim S = d := by
    rw [← maximalIdeal_height_eq_ringKrullDim, ← hmS, ht2]
    rfl
  obtain ⟨s, hPs, hscard⟩ := exists_finset_card_eq_height_of_isNoetherianRing P
  have hPm : P ≤ m := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
  let MinS := (span (s : Set R)).minimalPrimes
  have hMinS_fin : MinS.Finite := (span (s : Set R)).finite_minimalPrimes_of_isNoetherianRing R
  let Bad0 : Set (Ideal R) := {q ∈ MinS | q ≠ P}
  have hBad0_fin : Bad0.Finite := hMinS_fin.subset (fun _ hq => hq.1)
  have hBad_sub : ∀ q ∈ Bad0, ((q ⊔ P).minimalPrimes).Finite :=
    fun q _ => (q ⊔ P).finite_minimalPrimes_of_isNoetherianRing R
  let U0 : Set (Ideal R) := ⋃ q ∈ Bad0, {r ∈ (q ⊔ P).minimalPrimes | r ≠ m}
  have hU0_fin : U0.Finite := hBad0_fin.biUnion
    (fun q hq => (hBad_sub q hq).subset (fun _ hr => hr.1))
  let F : Set (Ideal R) := {P' : Ideal R | P ≤ P' ∧ P'.IsPrime ∧ P'.height = h + 1 ∧
      ((maximalIdeal R).map (Ideal.Quotient.mk P')).height = d - 1}
  change F.Infinite
  intro hF_fin
  let T0 : Set (Ideal S) := (fun r : Ideal R => r.map (Ideal.Quotient.mk P)) '' U0
  let T1 : Set (Ideal S) := (fun r : Ideal R => r.map (Ideal.Quotient.mk P)) '' F
  let T : Set (Ideal S) := T0 ∪ T1
  have hT_fin : T.Finite := (hU0_fin.image _).union (hF_fin.image _)
  have hT_prime : ∀ J ∈ T, J.IsPrime := by
    rintro J (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · rcases Set.mem_iUnion₂.mp hr with ⟨q, _, hrq, _⟩
      haveI : r.IsPrime := hrq.1.1
      have hPr : P ≤ r := le_sup_right.trans hrq.1.2
      exact map_isPrime_of_surjective Ideal.Quotient.mk_surjective (mk_ker.trans_le hPr)
    · haveI : r.IsPrime := hr.2.1
      exact map_isPrime_of_surjective Ideal.Quotient.mk_surjective (mk_ker.trans_le hr.1)
  have hT_avoid : ∀ J ∈ T, ¬ maximalIdeal S ≤ J := by
    rintro J (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) hle
    · rcases Set.mem_iUnion₂.mp hr with ⟨q, _, hrq, hne⟩
      haveI : r.IsPrime := hrq.1.1
      have hPr : P ≤ r := le_sup_right.trans hrq.1.2
      have hrm : r ≤ m := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
      have hmr : m ≤ r := by
        have hcomp := Ideal.comap_mono (f := Ideal.Quotient.mk P) (hmS ▸ hle)
        have h1 : (m.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = m := by
          rw [comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
            mk_ker, sup_eq_left.mpr hPm]
        have h2 : (r.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = r := by
          rw [comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
            mk_ker, sup_eq_left.mpr hPr]
        rwa [h1, h2] at hcomp
      exact hne (le_antisymm hrm hmr)
    · haveI : r.IsPrime := hr.2.1
      have hrm : r ≤ m := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
      have hmr : m ≤ r := by
        have hcomp := Ideal.comap_mono (f := Ideal.Quotient.mk P) (hmS ▸ hle)
        have h1 : (m.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = m := by
          rw [comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
            mk_ker, sup_eq_left.mpr hPm]
        have h2 : (r.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = r := by
          rw [comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
            mk_ker, sup_eq_left.mpr hr.1]
        rwa [h1, h2] at hcomp
      have hrm_eq : r = m := le_antisymm hrm hmr
      have hmap_bot : m.map (Ideal.Quotient.mk r) = ⊥ := by
        rw [hrm_eq, Ideal.map_quotient_self]
      haveI : Nontrivial (R ⧸ r) :=
        (Ideal.Quotient.nontrivial_iff).mpr (Ideal.IsPrime.ne_top ‹_›)
      have h0 : (m.map (Ideal.Quotient.mk r)).height = 0 := by
        rw [hmap_bot, Ideal.height_bot]
      rw [hr.2.2.2] at h0
      have hd_sub : (d : ℕ∞) - 1 = ((d - 1 : ℕ) : ℕ∞) := by norm_cast
      rw [hd_sub] at h0
      have h0_cast : ((d - 1 : ℕ) : ℕ∞) = ((0 : ℕ) : ℕ∞) := h0
      have h0' : d - 1 = 0 := ENat.coe_inj.mp h0_cast
      omega
  obtain ⟨p, hp_prime, hp_ht1, hp_quot, y, hyp, hym, hy0, hp_min, hyT⟩ :=
    exists_good_height_one_of_local_domain S hd hdimS hT_fin hT_prime hT_avoid
  haveI : p.IsPrime := hp_prime
  let P' : Ideal R := p.comap (Ideal.Quotient.mk P)
  haveI : P'.IsPrime := hp_prime.comap (Ideal.Quotient.mk P)
  have hPP' : P ≤ P' := by
    rw [← Ideal.mk_ker (I := P), RingHom.ker_eq_comap_bot]
    exact Ideal.comap_mono bot_le
  have hp_eq_map : P'.map (Ideal.Quotient.mk P) = p :=
    Ideal.map_comap_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective p
  have hPP'_lt : P < P' := by
    refine lt_of_le_of_ne hPP' ?_
    intro hEq
    have hp_bot : p = ⊥ := by
      rw [← hp_eq_map, ← hEq, Ideal.map_quotient_self]
    have h0 : p.height = 0 := by rw [hp_bot, Ideal.height_bot]
    rw [hp_ht1] at h0
    exact one_ne_zero h0
  have hP'_ne_m : P' ≠ m := by
    intro hEq
    have hp_eq_mS : p = maximalIdeal S := by rw [← hp_eq_map, hEq, hmS]
    have h0 : ((maximalIdeal S).map (Ideal.Quotient.mk p)).height = 0 := by
      haveI : Nontrivial (S ⧸ p) :=
        (Ideal.Quotient.nontrivial_iff).mpr (Ideal.IsPrime.ne_top ‹_›)
      rw [hp_eq_mS, Ideal.map_quotient_self, Ideal.height_bot]
    rw [hp_quot] at h0
    have h0_cast : ((d - 1 : ℕ) : ℕ∞) = ((0 : ℕ) : ℕ∞) := h0
    have h0' : d - 1 = 0 := ENat.coe_inj.mp h0_cast
    omega
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hunique : ∀ q ∈ MinS, q ≤ P' → q = P := by
    intro q hq hqP'
    by_contra hne
    have hqBad : q ∈ Bad0 := ⟨hq, hne⟩
    have hqp_le_P' : q ⊔ P ≤ P' := sup_le hqP' hPP'
    obtain ⟨r, hr_min, hr_le_P'⟩ := exists_minimalPrimes_le hqp_le_P'
    haveI : r.IsPrime := hr_min.1.1
    have hr_ne_m : r ≠ m := by
      intro hrm
      exact hP'_ne_m (le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›))
        (hrm ▸ hr_le_P'))
    have hr_in_U0 : r ∈ U0 := Set.mem_iUnion₂.mpr ⟨q, hqBad, hr_min, hr_ne_m⟩
    have hr_in_T : r.map (Ideal.Quotient.mk P) ∈ T :=
      Or.inl ⟨r, hr_in_U0, rfl⟩
    have hPr : P ≤ r := le_sup_right.trans hr_min.1.2
    haveI : (r.map (Ideal.Quotient.mk P)).IsPrime :=
      map_isPrime_of_surjective Ideal.Quotient.mk_surjective (mk_ker.trans_le hPr)
    have hrmap_lt_p : r.map (Ideal.Quotient.mk P) < p := by
      refine lt_of_le_of_ne (hp_eq_map ▸ Ideal.map_mono hr_le_P') ?_
      intro hEq
      exact hyT _ hr_in_T (hEq ▸ hyp)
    have hrmap_ht : (r.map (Ideal.Quotient.mk P)).height < (1 : ℕ) :=
      (Ideal.height_le_iff.mp (by simpa using hp_ht1.le)) _ inferInstance hrmap_lt_p
    have hrmap_min : r.map (Ideal.Quotient.mk P) ∈ minimalPrimes S := by
      rw [← Ideal.primeHeight_eq_zero_iff, ← Ideal.height_eq_primeHeight]
      exact nonpos_iff_eq_zero.mp (Order.lt_one_iff_nonpos.mp hrmap_ht)
    have hrmap_bot : r.map (Ideal.Quotient.mk P) = ⊥ := by
      have hbot_prime : (⊥ : Ideal S).IsPrime := Ideal.isPrime_bot
      exact le_antisymm (hrmap_min.2 ⟨hbot_prime, bot_le⟩ bot_le) bot_le
    have hr_le_P : r ≤ P := by
      rw [← Ideal.mk_ker (I := P), RingHom.ker_eq_comap_bot, ← hrmap_bot]
      exact Ideal.le_comap_map
    have hq_le_P : q ≤ P := (le_sup_left.trans hr_min.1.2).trans hr_le_P
    exact hne (le_antisymm hq_le_P (hPs.2 hq.1 hq_le_P))
  have hP'_min_insert : P' ∈ (span (insert x (s : Set R))).minimalPrimes := by
    refine mem_minimalPrimes_insert_of_unique hPP' hPs ?_ hunique
    simpa [hp_eq_map] using hp_min
  have hP'_le : P'.height ≤ (h : ℕ∞) + 1 := by
    have h1 : P'.height ≤ (insert x s).card := by
      refine Ideal.height_le_card_of_mem_minimalPrimes_span_finset ?_
      simpa [Finset.coe_insert] using hP'_min_insert
    have h2 : ((insert x s).card : ℕ∞) ≤ (s.card : ℕ∞) + 1 := by
      norm_cast
      exact Finset.card_insert_le x s
    rw [hscard, ht1] at h2
    exact h1.trans h2
  have hP'_ge : (h : ℕ∞) + 1 ≤ P'.height := by
    have h := primeHeight_add_one_le_of_lt hPP'_lt
    rw [← Ideal.height_eq_primeHeight P, ← Ideal.height_eq_primeHeight P', ht1] at h
    exact h
  have hP'_ht : P'.height = (h : ℕ∞) + 1 := le_antisymm hP'_le hP'_ge
  -- Now compute ((maximalIdeal R).map (Ideal.Quotient.mk P')).height = d - 1
  have hm_quot : (m.map (Ideal.Quotient.mk P')).height = (d : ℕ∞) - 1 := by
    have hP'm : P' ≤ m := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
    haveI : (m.map (Ideal.Quotient.mk P')).IsPrime :=
      map_isPrime_of_surjective Ideal.Quotient.mk_surjective (mk_ker.trans_le hP'm)
    let e := Ideal.primeSpectrumOrderIsoZeroLocusOfSurj (Ideal.Quotient.factor hPP')
      (fun z => by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨Ideal.Quotient.mk P z, Ideal.Quotient.factor_mk hPP' z⟩)
      (I := p)
      (by
        ext z
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Ideal.Quotient.factor hPP' (Ideal.Quotient.mk P z) = 0 ↔ Ideal.Quotient.mk P z ∈ p
        rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
        rfl)
    have hm_height : (m.map (Ideal.Quotient.mk P')).height =
        Order.height (⟨m.map (Ideal.Quotient.mk P'), inferInstance⟩ : PrimeSpectrum (R ⧸ P')) := by
      rw [Ideal.height_eq_primeHeight, Ideal.primeHeight]
    rw [hm_height, ← Order.height_orderIso e]
    have he_m : e ⟨m.map (Ideal.Quotient.mk P'), inferInstance⟩ =
        ⟨⟨maximalIdeal S, inferInstance⟩,
          IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)⟩ := by
      apply Subtype.ext
      apply PrimeSpectrum.ext
      change (m.map (Ideal.Quotient.mk P')).comap (Ideal.Quotient.factor hPP') = maximalIdeal S
      rw [← hmS]
      ext z
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.factor hPP' (Ideal.Quotient.mk P z) ∈ m.map (Ideal.Quotient.mk P') ↔
        Ideal.Quotient.mk P z ∈ m.map (Ideal.Quotient.mk P)
      rw [Ideal.Quotient.factor_mk, mem_quotient_iff_mem hP'm, mem_quotient_iff_mem hPm]
    have hd_sub : ((d - 1 : ℕ) : ℕ∞) = (d : ℕ∞) - 1 := by norm_cast
    rw [he_m, ← quotient_height_eq_of_ltSeries, hp_quot, hd_sub]
  have hP'_in_F : P' ∈ F := ⟨hPP', inferInstance, hP'_ht, hm_quot⟩
  have hp_in_T : p ∈ T := Or.inr ⟨P', hP'_in_F, hp_eq_map⟩
  exact hyT p hp_in_T hyp

theorem infinite_intermediate_primes (R : Type) [CommRing R] [IsNoetherianRing R] (P Q : Ideal R)
    (lePQ : P ≤ Q) [P.IsPrime] [Q.IsPrime] (h d : ℕ) (hd : 1 < d) (ht1 : P.height = h)
    (ht2 : (Q.map (Ideal.Quotient.mk P)).height = d) :
    {P' : Ideal R | P ≤ P' ∧ P' ≤ Q ∧ P'.IsPrime ∧ P'.height = h + 1 ∧
      (Q.map (Ideal.Quotient.mk P')).height = d - 1}.Infinite := by
  classical
  let RQ := Localization.AtPrime Q
  let PQ : Ideal RQ := P.map (algebraMap R RQ)
  haveI : PQ.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime Q lePQ
  have hPQ_ht : PQ.height = h := by
    have disj : Disjoint (Q.primeCompl : Set R) (P : Set R) := by
      simp [Ideal.primeCompl, ← le_compl_iff_disjoint_left, lePQ]
    rw [IsLocalization.height_map_of_disjoint Q.primeCompl P disj, ht1]
  have hPQ_le_m : PQ ≤ maximalIdeal RQ :=
    IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
  have hm_quot_ht : ((maximalIdeal RQ).map (Ideal.Quotient.mk PQ)).height = d := by
    rw [quotient_height_eq_of_ltSeries hPQ_le_m, zeroLocus_localization_orderIso P Q lePQ,
      ← quotient_height_eq_of_ltSeries lePQ, ht2]
  have hloc_inf :=
    infinite_intermediate_primes_local RQ PQ h d hd hPQ_ht hm_quot_ht
  let f : Ideal RQ → Ideal R := Ideal.comap (algebraMap R RQ)
  have hf_inj : Function.Injective f :=
    Function.LeftInverse.injective (IsLocalization.map_comap Q.primeCompl RQ)
  refine (hloc_inf.image (hf_inj.injOn)).mono ?_
  rintro P' ⟨q, ⟨hPQ_le_q, hqPrime, hq_ht, hq_quot⟩, rfl⟩
  haveI : q.IsPrime := hqPrime
  have hP'_le_Q : f q ≤ Q := by
    rw [← IsLocalization.AtPrime.comap_maximalIdeal RQ Q]
    exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›))
  have hP_le_P' : P ≤ f q := by
    have h1 := Ideal.comap_mono (f := algebraMap R RQ) hPQ_le_q
    have disj : Disjoint (Q.primeCompl : Set R) (P : Set R) := by
      simp [Ideal.primeCompl, ← le_compl_iff_disjoint_left, lePQ]
    rwa [IsLocalization.comap_map_of_isPrime_disjoint Q.primeCompl RQ ‹P.IsPrime› disj] at h1
  haveI : (f q).IsPrime := hqPrime.comap (algebraMap R RQ)
  have hP'_ht : (f q).height = h + 1 := by
    rw [IsLocalization.height_comap Q.primeCompl q, hq_ht]
  have hq_eq_map : (f q).map (algebraMap R RQ) = q :=
    IsLocalization.map_comap Q.primeCompl RQ q
  have hq_le_m : q ≤ maximalIdeal RQ :=
    IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
  have hP'_quot : (Q.map (Ideal.Quotient.mk (f q))).height = d - 1 := by
    haveI : ((f q).map (algebraMap R RQ)).IsPrime :=
      Ideal.isPrime_map_of_isLocalizationAtPrime Q hP'_le_Q
    have hmap_le_m : (f q).map (algebraMap R RQ) ≤ maximalIdeal RQ :=
      IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
    rw [quotient_height_eq_of_ltSeries hP'_le_Q, ← zeroLocus_localization_orderIso (f q) Q hP'_le_Q,
      ← quotient_height_eq_of_ltSeries hmap_le_m, hq_eq_map, hq_quot]
  exact ⟨hP_le_P', hP'_le_Q, inferInstance, hP'_ht, hP'_quot⟩

end Problem77
