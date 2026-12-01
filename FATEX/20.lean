import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

namespace Problem20

open IntermediateField Polynomial

lemma le_adjoin_frobenius_of_separable (p : ℕ) [Fact (Nat.Prime p)]
    (K L : Type) [Field K] [Field L] [CharP L p] [Algebra K L] :
    (separableClosure K L).restrictScalars K ≤
      IntermediateField.adjoin K ((frobenius L p).range : Set L) := by
  intro x hx
  have hp : p.Prime := Fact.out
  haveI : ExpChar L p := ExpChar.prime hp
  haveI : CharP K p := (algebraMap K L).charP (algebraMap K L).injective p
  haveI : ExpChar K p := ExpChar.prime hp
  have hsep : IsSeparable K x := hx
  have hadj := adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable K L hsep p
  have hx_in : x ∈ K⟮x⟯ := mem_adjoin_simple_self K x
  rw [hadj] at hx_in
  refine adjoin.mono K _ _ ?_ hx_in
  rintro _ ⟨rfl⟩
  exact ⟨x, rfl⟩

lemma span_frobenius_range_eq (p : ℕ) [Fact (Nat.Prime p)]
    (K L : Type) [Field K] [Field L] [CharP L p] [Algebra K L] [FiniteDimensional K L]
    {ι : Type*} (b : Module.Basis ι K L) :
    haveI : ExpChar L p := ExpChar.prime Fact.out
    (IntermediateField.adjoin K ((frobenius L p).range : Set L)).toSubalgebra.toSubmodule =
      Submodule.span K (Set.range (fun i => frobenius L p (b i))) := by
  have hp : p.Prime := Fact.out
  haveI : ExpChar L p := ExpChar.prime hp
  haveI : CharP K p := (algebraMap K L).charP (algebraMap K L).injective p
  haveI : ExpChar K p := ExpChar.prime hp
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  rw [adjoin_toSubalgebra_of_isAlgebraic fun x _ => Algebra.IsAlgebraic.isAlgebraic x,
    Algebra.adjoin_eq_span]
  have hclosure : Submonoid.closure ((frobenius L p).range : Set L) =
      (frobenius L p).range.toSubmonoid := by
    change Submonoid.closure ((frobenius L p).range.toSubmonoid : Set L) = _
    exact Submonoid.closure_eq _
  rw [hclosure]
  refine le_antisymm ?_ (Submodule.span_mono (Set.range_comp_subset_range _ _))
  rw [Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ (⊤ : Submodule K L) := Submodule.mem_top
  rw [← b.span_eq] at hx
  have himg := Submodule.image_span_subset_span (LinearMap.frobenius K L p) (Set.range b)
    ⟨x, hx, rfl⟩
  rwa [← Set.range_comp] at himg

/-- For any intermediate field `E` of `L/K` and any `y : L` with `y^p ∈ E`,
we have `adjoin K ((frobenius L p).range) ≤ adjoin E ((frobenius L p).range)` and in fact
`[L : E] = [E(L^p) : E]`? No, even simpler: let `E` be an `F0`-subspace of `L` containing `1` and `z`?
Wait: let's prove directly that for any `z : L` with `z ^ p ∈ S` (where `S = separableClosure K L`),
if `adjoin K ((frobenius L p).range) = ⊤`, then `z ∈ S`! -/
lemma mem_separableClosure_of_pow_mem_of_adjoin_frobenius_eq_top (p : ℕ) [Fact (Nat.Prime p)]
    (K L : Type) [Field K] [Field L] [CharP L p] [Algebra K L] [FiniteDimensional K L]
    (htop : IntermediateField.adjoin K ((frobenius L p).range : Set L) = ⊤) :
    Algebra.IsSeparable K L := by
  classical
  have hp : p.Prime := Fact.out
  haveI : ExpChar L p := ExpChar.prime hp
  haveI : CharP K p := (algebraMap K L).charP (algebraMap K L).injective p
  haveI : ExpChar K p := ExpChar.prime hp
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let S := separableClosure K L
  haveI : IsPurelyInseparable S L := separableClosure.isPurelyInseparable K L
  haveI : FiniteDimensional K S := FiniteDimensional.left K S L
  haveI : FiniteDimensional S L := FiniteDimensional.right K S L
  haveI : CharP S p := (algebraMap S L).charP (algebraMap S L).injective p
  haveI : ExpChar S p := ExpChar.prime hp
  have htop_S : IntermediateField.adjoin S ((frobenius L p).range : Set L) = ⊤ :=
    adjoin_eq_top_of_adjoin_eq_top K htop
  have hlin_pow_of_lin : ∀ {ι : Type} (v : ι → L),
      LinearIndependent S v → LinearIndependent S (fun i => frobenius L p (v i)) := by
    intro ι v hv
    have h' := hv.linearIndepOn_id
    let ι' := h'.extend (Set.range v).subset_univ
    let b : Module.Basis ι' S L := Module.Basis.extend h'
    letI : Fintype ι' := FiniteDimensional.fintypeBasisIndex b
    have hspan_S := span_frobenius_range_eq p S L b
    rw [htop_S] at hspan_S
    have htop_span : (⊤ : Submodule S L) ≤ Submodule.span S (Set.range (fun i => frobenius L p (b i))) := by
      have h1 : ((⊤ : IntermediateField S L).toSubalgebra.toSubmodule : Submodule S L) = ⊤ := rfl
      rw [← h1, hspan_S]
    have H := linearIndependent_of_top_le_span_of_card_eq_finrank
      htop_span (Module.finrank_eq_card_basis b).symm
    let f (i : ι) : ι' := ⟨v i, h'.subset_extend _ ⟨i, rfl⟩⟩
    convert H.comp f fun _ _ heq ↦ hv.injective (by simpa only [f, Subtype.mk.injEq] using heq)
    simp_rw [Function.comp_apply, b]
    rw [Module.Basis.extend_apply_self]
  obtain ⟨n, hn⟩ := IsPurelyInseparable.finrank_eq_pow L p (F := S)
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [pow_zero] at hn
    have hS_top : S = ⊤ := finrank_eq_one_iff_eq_top.mp hn
    rwa [separableClosure.eq_top_iff] at hS_top
  · exfalso
    have hS_ne_top : S ≠ ⊤ := by
      intro hEq
      rw [hEq, IntermediateField.finrank_top] at hn
      exact (Nat.one_lt_pow hpos.ne' hp.one_lt).ne hn
    have h_not_le : ¬ (⊤ : IntermediateField K L) ≤ S := fun hle => hS_ne_top (top_unique hle)
    obtain ⟨y, _, hyS⟩ := Set.not_subset.mp h_not_le
    obtain ⟨m, a, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C S p y
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
      have hdeg1 : (minpoly S y).natDegree = 1 := by
        rw [hmin, hm_eq, pow_zero, pow_one, natDegree_X_sub_C]
      have hfin1 : Module.finrank S S⟮y⟯ = 1 := by
        rw [adjoin.finrank (IsIntegral.of_finite S y), hdeg1]
      have hy_in_bot : y ∈ (⊥ : IntermediateField S L) :=
        finrank_adjoin_simple_eq_one_iff.mp hfin1
      rcases mem_bot.mp hy_in_bot with ⟨z, rfl⟩
      exact hyS z.2
    let z : L := y ^ p ^ (m - 1)
    have hzp_eq : z ^ p = a.1 := by
      have haeval := minpoly.aeval S y
      rw [hmin, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at haeval
      have hpow : y ^ p ^ m = z ^ p := by
        dsimp [z]
        rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hm_pos]
      exact (hpow ▸ haeval : z ^ p = a.1)
    have hz_not_S : z ∉ S := by
      intro hzS
      have hmin_dvd : minpoly S y ∣ X ^ p ^ (m - 1) - C (⟨z, hzS⟩ : S) := by
        apply minpoly.dvd S y
        simp [map_sub, map_pow, aeval_X, aeval_C, z]
      have hle_deg := Polynomial.natDegree_le_of_dvd hmin_dvd
        (X_pow_sub_C_ne_zero (pow_pos hp.pos _) _)
      rw [hmin, natDegree_X_pow_sub_C, natDegree_X_pow_sub_C] at hle_deg
      exact (Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hm_pos zero_lt_one)).not_ge hle_deg
    have hlin_z : LinearIndependent S ![1, z] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      by_cases ht : t = 0
      · subst ht
        have hs0 : (s : L) = 0 := by simpa [Algebra.smul_def] using hst
        exact ⟨Subtype.ext hs0, rfl⟩
      · exfalso
        have h1 : (t : L) * z = -(s : L) :=
          eq_neg_of_add_eq_zero_right (by simpa [Algebra.smul_def] using hst)
        have ht0 : (t : L) ≠ 0 := fun h0 => ht (Subtype.ext h0)
        have hz_eq : z = (t : L)⁻¹ * (-(s : L)) := by
          calc
            z = (t : L)⁻¹ * ((t : L) * z) := by rw [inv_mul_cancel_left₀ ht0]
            _ = (t : L)⁻¹ * (-(s : L)) := by rw [h1]
        have hz_mem : z ∈ S := by
          rw [hz_eq]
          exact S.mul_mem (S.inv_mem t.2) (S.neg_mem s.2)
        exact hz_not_S hz_mem
    have hlin_zp := hlin_pow_of_lin ![1, z] hlin_z
    have hfun : (fun i : Fin 2 => frobenius L p (![1, z] i)) = ![frobenius L p 1, frobenius L p z] := by
      ext i
      fin_cases i <;> rfl
    rw [hfun, LinearIndependent.pair_iff] at hlin_zp
    have hdep : (-a : S) • frobenius L p 1 + (1 : S) • frobenius L p z = 0 := by
      simp [frobenius_def, hzp_eq, Algebra.smul_def]
    have h10 : (1 : S) = 0 := (hlin_zp (-a) 1 hdep).2
    exact one_ne_zero h10

lemma exists_primitive_of_separable_second (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (β α : L) (hα : IsSeparable K α) :
    ∃ γ : L, K⟮β, α⟯ = K⟮γ⟯ := by
  classical
  rcases isEmpty_or_nonempty (Fintype K) with K_inf | ⟨⟨K_fin⟩⟩
  · haveI : Infinite K := isEmpty_fintype.mp K_inf
    have hβ_int : IsIntegral K β := IsIntegral.of_finite K β
    have hα_int : IsIntegral K α := hα.isIntegral
    let f := minpoly K β
    let g := minpoly K α
    let ιKL := algebraMap K L
    let ιLL' := algebraMap L (SplittingField (g.map ιKL))
    obtain ⟨c, hc⟩ := Field.primitive_element_inf_aux_exists_c (ιLL'.comp ιKL) (ιLL' β) (ιLL' α) f g
    let γ := β + c • α
    use γ
    suffices α_in_Kγ : α ∈ K⟮γ⟯ by
      apply le_antisymm
      · rw [adjoin_le_iff]
        have β_in_Kγ : β ∈ K⟮γ⟯ := by
          rw [← add_sub_cancel_right β (c • α)]
          exact K⟮γ⟯.sub_mem (mem_adjoin_simple_self K γ) (K⟮γ⟯.toSubalgebra.smul_mem α_in_Kγ c)
        rintro x (rfl | rfl) <;> assumption
      · rw [adjoin_simple_le_iff]
        have β_in : β ∈ K⟮β, α⟯ := subset_adjoin K {β, α} (Set.mem_insert β {α})
        have α_in : α ∈ K⟮β, α⟯ := subset_adjoin K {β, α} (Set.mem_insert_of_mem β rfl)
        exact K⟮β, α⟯.add_mem β_in (K⟮β, α⟯.smul_mem α_in)
    let p_poly := EuclideanDomain.gcd ((f.map (algebraMap K K⟮γ⟯)).comp
      (C (AdjoinSimple.gen K γ) - (C ↑c : K⟮γ⟯[X]) * X)) (g.map (algebraMap K K⟮γ⟯))
    let h := EuclideanDomain.gcd ((f.map ιKL).comp (C γ - C (ιKL c) * X)) (g.map ιKL)
    have map_g_ne_zero : g.map ιKL ≠ 0 := map_ne_zero (minpoly.ne_zero hα_int)
    have h_ne_zero : h ≠ 0 :=
      mt EuclideanDomain.gcd_eq_zero_iff.mp (not_and.mpr fun _ => map_g_ne_zero)
    suffices p_linear : p_poly.map (algebraMap K⟮γ⟯ L) = C h.leadingCoeff * (X - C α) by
      have finale : α = algebraMap K⟮γ⟯ L (-p_poly.coeff 0 / p_poly.coeff 1) := by
        simp [map_div₀, map_neg, ← coeff_map, ← coeff_map, p_linear,
          mul_sub, coeff_C, mul_div_cancel_left₀ α (mt leadingCoeff_eq_zero.mp h_ne_zero)]
      rw [finale]
      exact Subtype.mem (-p_poly.coeff 0 / p_poly.coeff 1)
    have h_sep : h.Separable := separable_gcd_right _ (.map hα)
    have h_root : h.eval α = 0 := by
      apply eval_gcd_eq_zero
      · rw [eval_comp, eval_sub, eval_mul, eval_C, eval_C, eval_X, eval_map_algebraMap, ←
          Algebra.smul_def, add_sub_cancel_right, minpoly.aeval]
      · rw [eval_map_algebraMap, minpoly.aeval]
    have h_splits : Splits (h.map ιLL') := by
      rw [← Polynomial.gcd_map]
      exact (SplittingField.splits _).of_dvd (map_ne_zero map_g_ne_zero)
        (EuclideanDomain.gcd_dvd_right _ _)
    have h_roots : ∀ x ∈ (h.map ιLL').roots, x = ιLL' α := by
      intro x hx
      rw [mem_roots_map h_ne_zero] at hx
      specialize hc (ιLL' γ - ιLL' (ιKL c) * x) (by
        have f_root := root_left_of_root_gcd hx
        rw [eval₂_comp, eval₂_sub, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, eval₂_map] at f_root
        exact (mem_roots_map (minpoly.ne_zero hβ_int)).mpr f_root)
      specialize hc x (by
        rw [mem_roots_map (minpoly.ne_zero hα_int), ← eval₂_map]
        exact root_right_of_root_gcd hx)
      by_contra a
      apply hc
      apply (div_eq_iff (sub_ne_zero.mpr a)).mpr
      simp only [γ, Algebra.smul_def, map_add, map_mul, RingHom.comp_apply]
      ring
    rw [← eq_X_sub_C_of_separable_of_root_eq h_sep h_root h_splits h_roots]
    trans EuclideanDomain.gcd (?_ : L[X]) (?_ : L[X])
    · dsimp only [γ]
      convert (gcd_map (algebraMap K⟮γ⟯ L)).symm
    · simp only [map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_sub,
        map_C, AdjoinSimple.algebraMap_gen, Polynomial.map_mul, map_X]
      congr
  · let E := K⟮β, α⟯
    haveI : Fintype K := K_fin
    obtain ⟨γ, hγ⟩ := Field.exists_primitive_element_of_finite_bot K E
    have hγ' : K⟮γ.1⟯ = E := by
      simpa only [lift_adjoin_simple, lift_top] using congrArg IntermediateField.lift hγ
    exact ⟨γ.1, hγ'.symm⟩

theorem generated_single_elem_of_degree_le_p (p : ℕ) [Fact (Nat.Prime p)]
    (K L : Type) [Field K] [Field L] [CharP L p] [Algebra K L] [FiniteDimensional K L]
    (h : Module.rank (IntermediateField.adjoin K ((frobenius L p).range : Set L)) L ≤ p) :
    ∃ (x : L), IntermediateField.adjoin K {x} = ⊤ := by
  classical
  have hp : p.Prime := Fact.out
  haveI : ExpChar L p := ExpChar.prime hp
  haveI : CharP K p := (algebraMap K L).charP (algebraMap K L).injective p
  haveI : ExpChar K p := ExpChar.prime hp
  let F0 : IntermediateField K L := IntermediateField.adjoin K ((frobenius L p).range : Set L)
  have hfin_le : Module.finrank F0 L ≤ p := by
    have h1 := Cardinal.toNat_le_toNat h (Cardinal.natCast_lt_aleph0)
    simpa [Module.finrank] using h1
  by_cases hle1 : Module.finrank F0 L ≤ 1
  · have h1 : Module.finrank F0 L = 1 :=
      le_antisymm hle1 (Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne')
    have hF0_top : F0 = ⊤ := finrank_eq_one_iff_eq_top.mp h1
    haveI : Algebra.IsSeparable K L :=
      mem_separableClosure_of_pow_mem_of_adjoin_frobenius_eq_top p K L hF0_top
    exact Field.exists_primitive_element K L
  · push_neg at hle1
    have hF0_ne_top : F0 ≠ ⊤ := by
      intro htop
      rw [htop, IntermediateField.finrank_top] at hle1
      omega
    have h_not_le : ¬ (⊤ : IntermediateField K L) ≤ F0 := fun hle => hF0_ne_top (top_unique hle)
    obtain ⟨β, _, hβF0⟩ := Set.not_subset.mp h_not_le
    let S := separableClosure K L
    have hS_le_F0 : S ≤ F0 := le_adjoin_frobenius_of_separable p K L
    haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    haveI : IsPurelyInseparable S L := separableClosure.isPurelyInseparable K L
    haveI : IsPurelyInseparable F0 L := by
      rw [isPurelyInseparable_iff_pow_mem F0 p]
      intro x
      exact ⟨1, ⟨x ^ p, subset_adjoin K _ ⟨x, rfl⟩⟩, by rw [pow_one]; rfl⟩
    obtain ⟨k, hk⟩ := IsPurelyInseparable.finrank_eq_pow L p (F := F0)
    have hfin_eq_p : Module.finrank F0 L = p := by
      rcases k with _ | _ | k
      · rw [pow_zero] at hk; omega
      · rw [pow_one] at hk; exact hk
      · have hgt : p < p ^ (k + 2) := by
          calc
            p = p ^ 1 := (pow_one p).symm
            _ < p ^ (k + 2) := Nat.pow_lt_pow_right hp.one_lt (by omega)
        rw [← hk] at hgt
        omega
    haveI : IsSimpleOrder (IntermediateField F0 L) :=
      isSimpleOrder_of_finrank_prime F0 L (hfin_eq_p ▸ hp)
    let M : IntermediateField F0 L :=
      IntermediateField.extendScalars (le_sup_left : F0 ≤ F0 ⊔ K⟮β⟯)
    have hM_ne_bot : M ≠ ⊥ := by
      intro hbot
      have hβ_in_M : β ∈ M :=
        (le_sup_right : K⟮β⟯ ≤ F0 ⊔ K⟮β⟯) (mem_adjoin_simple_self K β)
      rw [hbot] at hβ_in_M
      rcases mem_bot.mp hβ_in_M with ⟨z, rfl⟩
      exact hβF0 z.2
    have hM_top : M = ⊤ := (eq_bot_or_eq_top M).resolve_left hM_ne_bot
    have hF0β_top : F0 ⊔ K⟮β⟯ = ⊤ := by
      simpa [M] using congrArg (IntermediateField.restrictScalars K) hM_top
    let Fk : ℕ → IntermediateField K L :=
      fun n => IntermediateField.adjoin K ((iterateFrobenius L p n).range : Set L)
    have hF0_le_Fk : ∀ n : ℕ, F0 ≤ Fk n ⊔ K⟮β⟯ := by
      intro n
      induction n with
      | zero =>
        refine le_top.trans ?_
        rw [top_le_iff]
        refine eq_top_iff.mpr (le_trans ?_ le_sup_left)
        intro x _
        refine subset_adjoin K ((iterateFrobenius L p 0).range : Set L) ⟨x, ?_⟩
        simp
      | succ n ih =>
        have htop_n : Fk n ⊔ K⟮β⟯ = ⊤ :=
          top_unique (hF0β_top ▸ sup_le (ih.trans le_rfl) le_sup_right)
        let M : IntermediateField K L := Fk (n + 1) ⊔ K⟮β⟯
        let P : IntermediateField K L := M.toSubfield.comap (frobenius L p) |>.toIntermediateField
          (fun c => by
            change frobenius L p (algebraMap K L c) ∈ M
            rw [frobenius_def]
            exact M.toSubalgebra.pow_mem (M.algebraMap_mem c) p)
        have hFk_le_P : Fk n ≤ P := by
          rw [adjoin_le_iff]
          rintro _ ⟨y, rfl⟩
          change frobenius L p (iterateFrobenius L p n y) ∈ M
          have hiter : frobenius L p (iterateFrobenius L p n y) = iterateFrobenius L p (n + 1) y := by
            simp [frobenius_def, iterateFrobenius_def, pow_succ, pow_mul]
          rw [hiter]
          exact (le_sup_left : Fk (n + 1) ≤ M) (subset_adjoin K _ ⟨y, rfl⟩)
        have hβ_le_P : K⟮β⟯ ≤ P := by
          rw [adjoin_simple_le_iff]
          change frobenius L p β ∈ M
          rw [frobenius_def]
          exact (le_sup_right : K⟮β⟯ ≤ M) (K⟮β⟯.toSubalgebra.pow_mem (mem_adjoin_simple_self K β) p)
        have hP_top : P = ⊤ := top_unique (htop_n ▸ sup_le hFk_le_P hβ_le_P)
        rw [adjoin_le_iff]
        rintro _ ⟨x, rfl⟩
        have hxP : x ∈ P := hP_top.symm ▸ IntermediateField.mem_top
        exact hxP
    obtain ⟨nS, hnS⟩ := IsPurelyInseparable.finrank_eq_pow L p (F := S)
    have hFk_le_S : Fk nS ≤ S := by
      rw [adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      obtain ⟨m, a, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C S p x
      have hm_le : m ≤ nS := by
        have hdeg : (minpoly S x).natDegree = p ^ m := by
          rw [hmin, natDegree_X_pow_sub_C]
        have hdvd : (minpoly S x).natDegree ∣ Module.finrank S L :=
          minpoly.degree_dvd (IsIntegral.of_finite S x)
        have hle := Nat.le_of_dvd Module.finrank_pos hdvd
        rw [hdeg, hnS] at hle
        exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
      have haeval := minpoly.aeval S x
      rw [hmin, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at haeval
      have hxm : x ^ p ^ m ∈ S := by
        have : x ^ p ^ m = a.1 := haeval
        rw [this]
        exact a.2
      change iterateFrobenius L p nS x ∈ S
      rw [iterateFrobenius_def]
      have hpow : x ^ p ^ nS = (x ^ p ^ m) ^ p ^ (nS - m) := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hm_le]
      rw [hpow]
      exact S.toSubalgebra.pow_mem hxm _
    have hF0_le_Sβ : F0 ≤ S ⊔ K⟮β⟯ :=
      (hF0_le_Fk nS).trans (sup_le (hFk_le_S.trans le_sup_left) le_sup_right)
    have hSβ_top : S ⊔ K⟮β⟯ = ⊤ :=
      top_unique (hF0β_top ▸ sup_le hF0_le_Sβ le_sup_right)
    -- Now S / K is finite and separable, so S = K⟮α⟯ for some α ∈ S!
    haveI : Algebra.IsSeparable K S := separableClosure.isSeparable K L
    haveI : FiniteDimensional K S := FiniteDimensional.left K S L
    obtain ⟨α_S, hα_S⟩ := Field.exists_primitive_element K S
    let α : L := α_S.1
    have hKα_eq_S : K⟮α⟯ = S := by
      have h1 := congrArg IntermediateField.lift hα_S
      simpa only [lift_adjoin_simple, lift_top, α] using h1
    have hKβα_top : K⟮β, α⟯ = ⊤ := by
      rw [eq_top_iff, ← hSβ_top]
      refine sup_le ?_ ?_
      · rw [← hKα_eq_S, adjoin_simple_le_iff]
        exact subset_adjoin K {β, α} (Set.mem_insert_of_mem β rfl)
      · rw [adjoin_simple_le_iff]
        exact subset_adjoin K {β, α} (Set.mem_insert β {α})
    obtain ⟨γ, hγ⟩ := exists_primitive_of_separable_second K L β α α_S.2
    exact ⟨γ, hγ.symm.trans hKβα_top⟩

end Problem20
