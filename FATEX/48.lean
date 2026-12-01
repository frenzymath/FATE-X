import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

namespace Problem48

/--
A commutative ring \( A \) is \textit{absolutely flat} if every \( A \)-module is flat.
-/
class IsAbsolutelyFlat (R : Type) [CommRing R] : Prop where
  out ⦃P : Type⦄ [AddCommGroup P] [Module R P] : Module.Flat R P

lemma exists_idempotent_mul_self (R : Type) [CommRing R]
    (h : ∀ I : Ideal R, I.IsPrincipal → I ^ 2 = I) (a : R) :
    ∃ r : R, (a * r) * (a * r) = a * r ∧ (a * r) * a = a := by
  have hsq : (Ideal.span ({a} : Set R)) ^ 2 = Ideal.span ({a} : Set R) :=
    h (Ideal.span ({a} : Set R)) ⟨a, rfl⟩
  have hmem : a ∈ (Ideal.span ({a} : Set R)) ^ 2 := by
    rw [hsq]
    exact Ideal.subset_span (Set.mem_singleton a)
  rw [sq, Ideal.span_singleton_mul_span_singleton] at hmem
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨r, ?_, ?_⟩
  · calc
      (a * r) * (a * r) = (a * a * r) * r := by ring
      _ = a * r := by rw [← hr]
  · calc
      (a * r) * a = a * a * r := by ring
      _ = a := hr.symm

lemma exists_idempotent_comb (R : Type) [CommRing R]
    (h : ∀ I : Ideal R, I.IsPrincipal → I ^ 2 = I) :
    ∀ (l : ℕ) (f : Fin l → R),
      ∃ (e : R) (c : Fin l → R),
        e * e = e ∧ e = ∑ i : Fin l, f i * c i ∧ ∀ j : Fin l, e * f j = f j
  | 0, f => ⟨0, Fin.elim0, by ring, by simp, fun j => Fin.elim0 j⟩
  | l + 1, f => by
    obtain ⟨e₁, c₁, he₁, hc₁, hf₁⟩ :=
      exists_idempotent_comb R h l (fun i : Fin l => f i.castSucc)
    obtain ⟨r, he₂, hlast⟩ := exists_idempotent_mul_self R h (f (Fin.last l))
    let e₂ : R := f (Fin.last l) * r
    let e : R := e₁ + e₂ - e₁ * e₂
    let c : Fin (l + 1) → R := Fin.snoc (fun i : Fin l => c₁ i * (1 - e₂)) r
    refine ⟨e, c, ?_, ?_, ?_⟩
    · calc
        e * e = (e₁ * e₁) + (e₂ * e₂) + (e₁ * e₁) * (e₂ * e₂)
                + 2 * e₁ * e₂ - 2 * (e₁ * e₁) * e₂ - 2 * e₁ * (e₂ * e₂) := by ring
        _ = e₁ + e₂ - e₁ * e₂ := by rw [he₁, he₂]; ring
    · rw [Fin.sum_univ_castSucc]
      simp only [c, Fin.snoc_castSucc, Fin.snoc_last]
      have hsum : (∑ i : Fin l, f i.castSucc * (c₁ i * (1 - e₂))) = e₁ * (1 - e₂) := by
        calc
          (∑ i : Fin l, f i.castSucc * (c₁ i * (1 - e₂)))
              = (∑ i : Fin l, f i.castSucc * c₁ i) * (1 - e₂) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun i _ => by ring)
          _ = e₁ * (1 - e₂) := by rw [← hc₁]
      rw [hsum]
      change e = e₁ * (1 - e₂) + e₂
      dsimp [e]
      ring
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · calc
          e * f (Fin.last l) = (e₁ + e₂ - e₁ * e₂) * (e₂ * f (Fin.last l)) := by rw [hlast]
          _ = (e₁ * e₂ + (e₂ * e₂) - e₁ * (e₂ * e₂)) * f (Fin.last l) := by ring
          _ = (e₁ * e₂ + e₂ - e₁ * e₂) * f (Fin.last l) := by rw [he₂]
          _ = e₂ * f (Fin.last l) := by ring
          _ = f (Fin.last l) := hlast
      · intro i
        calc
          e * f i.castSucc = (e₁ + e₂ - e₁ * e₂) * (e₁ * f i.castSucc) := by rw [hf₁ i]
          _ = ((e₁ * e₁) + e₂ * e₁ - (e₁ * e₁) * e₂) * f i.castSucc := by ring
          _ = (e₁ + e₂ * e₁ - e₁ * e₂) * f i.castSucc := by rw [he₁]
          _ = e₁ * f i.castSucc := by ring
          _ = f i.castSucc := hf₁ i

/--
Prove that \( A \) is absolutely flat if and only if every principal ideal is idempotent.
-/
theorem isAbsolutelyFlat_iff_principal_ideal_idempotent (R : Type) [CommRing R] :
    IsAbsolutelyFlat R ↔ (∀ I : Ideal R, I.IsPrincipal → I ^ 2 = I) := by
  classical
  constructor
  · intro hFlat I hP
    obtain ⟨a, rfl⟩ := hP.1
    apply le_antisymm (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0))
    haveI : Module.Flat R (R ⧸ Ideal.span ({a} : Set R)) := @IsAbsolutelyFlat.out R _ hFlat _ _ _
    let f : Fin 1 → R := fun _ => a
    let x : Fin 1 → (R ⧸ Ideal.span ({a} : Set R)) :=
      fun _ => Ideal.Quotient.mk (Ideal.span ({a} : Set R)) 1
    have hrel : ∑ i : Fin 1, f i • x i = 0 := by
      simp only [Fin.sum_univ_one, f, x]
      change (Ideal.Quotient.mk (Ideal.span ({a} : Set R))) (a * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton a)
    obtain ⟨k, b, y, hx, hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
    choose z hz using fun j : Fin k => Ideal.Quotient.mk_surjective (y j)
    have hx0 : Ideal.Quotient.mk (Ideal.span ({a} : Set R)) 1 =
        Ideal.Quotient.mk (Ideal.span ({a} : Set R)) (∑ j : Fin k, b 0 j * z j) := by
      have h := hx 0
      simp only [x, ← hz] at h
      rw [h, map_sum]
      rfl
    have hdiff : 1 - ∑ j : Fin k, b 0 j * z j ∈ Ideal.span ({a} : Set R) :=
      Ideal.Quotient.eq.mp hx0
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hdiff
    have ha_sum : a * (∑ j : Fin k, b 0 j * z j) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hbj := hb j
      simp only [Fin.sum_univ_one, f] at hbj
      calc
        a * (b 0 j * z j) = (a * b 0 j) * z j := by ring
        _ = 0 * z j := by rw [hbj]
        _ = 0 := zero_mul (z j)
    have ha_eq : a = a * a * r := by
      calc
        a = a * (1 - ∑ j : Fin k, b 0 j * z j) + a * (∑ j : Fin k, b 0 j * z j) := by ring
        _ = a * (a * r) + 0 := by rw [hr, ha_sum]
        _ = a * a * r := by ring
    change Ideal.span ({a} : Set R) ≤ (Ideal.span ({a} : Set R)) ^ 2
    rw [sq, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_span_singleton]
    exact ⟨r, ha_eq⟩
  · intro hIdem
    refine ⟨fun P _ _ => ?_⟩
    apply Module.Flat.of_forall_isTrivialRelation
    intro l f x hfx
    obtain ⟨e, c, _, hc, hef⟩ := exists_idempotent_comb R hIdem l f
    refine ⟨l, fun i j => (if i = j then (1 : R) else 0) - c i * f j, x, ?_, ?_⟩
    · intro i
      have h1 : (∑ j : Fin l, ((if i = j then (1 : R) else 0) - c i * f j) • x j)
          = (∑ j : Fin l, (if i = j then (1 : R) else 0) • x j) -
            c i • (∑ j : Fin l, f j • x j) := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [sub_smul, mul_smul]
      rw [h1, hfx, smul_zero, sub_zero]
      simp
    · intro j
      have h2 : (∑ i : Fin l, f i * ((if i = j then (1 : R) else 0) - c i * f j))
          = (∑ i : Fin l, if i = j then f i else 0) -
            (∑ i : Fin l, f i * c i) * f j := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        split_ifs <;> ring
      rw [h2, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j), ← hc, hef j, sub_self]

end Problem48
