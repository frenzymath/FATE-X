import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Tactic.Ring

namespace Problem49

lemma exists_idempotent_of_principal_sq_eq (A : Type) [CommRing A]
    (h : ∀ I : Ideal A, I.IsPrincipal → I ^ 2 = I) (a : A) :
    ∃ e : A, e * e = e ∧ Ideal.span ({a} : Set A) = Ideal.span ({e} : Set A) := by
  have hsq : (Ideal.span ({a} : Set A)) ^ 2 = Ideal.span ({a} : Set A) :=
    h (Ideal.span ({a} : Set A)) ⟨a, rfl⟩
  have hmem : a ∈ (Ideal.span ({a} : Set A)) ^ 2 := by
    rw [hsq]
    exact Ideal.subset_span (Set.mem_singleton a)
  rw [sq, Ideal.span_singleton_mul_span_singleton] at hmem
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨a * r, ?_, ?_⟩
  · calc
      (a * r) * (a * r) = (a * a * r) * r := by ring
      _ = a * r := by rw [← hr]
  · apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨a, ?_⟩
      calc
        a = a * a * r := hr
        _ = a * r * a := by ring
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨r, rfl⟩

lemma sup_idempotent_span (A : Type) [CommRing A] {e₁ e₂ : A}
    (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂) :
    ∃ e : A, e * e = e ∧
      Ideal.span ({e₁} : Set A) ⊔ Ideal.span ({e₂} : Set A) = Ideal.span ({e} : Set A) := by
  refine ⟨e₁ + e₂ - e₁ * e₂, ?_, ?_⟩
  · calc
      (e₁ + e₂ - e₁ * e₂) * (e₁ + e₂ - e₁ * e₂)
          = (e₁ * e₁) + (e₂ * e₂) + (e₁ * e₁) * (e₂ * e₂)
            + 2 * e₁ * e₂ - 2 * (e₁ * e₁) * e₂ - 2 * e₁ * (e₂ * e₂) := by ring
      _ = e₁ + e₂ - e₁ * e₂ := by rw [he₁, he₂]; ring
  · apply le_antisymm
    · apply sup_le
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        refine ⟨e₁, ?_⟩
        calc
          e₁ = (e₁ * e₁) + e₂ * e₁ - (e₁ * e₁) * e₂ := by rw [he₁]; ring
          _ = (e₁ + e₂ - e₁ * e₂) * e₁ := by ring
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        refine ⟨e₂, ?_⟩
        calc
          e₂ = e₁ * e₂ + (e₂ * e₂) - e₁ * (e₂ * e₂) := by rw [he₂]; ring
          _ = (e₁ + e₂ - e₁ * e₂) * e₂ := by ring
    · rw [Ideal.span_singleton_le_iff_mem]
      have h1 : e₁ ∈ Ideal.span ({e₁} : Set A) := Ideal.subset_span (Set.mem_singleton e₁)
      have h2 : e₂ * (1 - e₁) ∈ Ideal.span ({e₂} : Set A) :=
        Ideal.mem_span_singleton.mpr ⟨1 - e₁, rfl⟩
      have hsum : e₁ + e₂ * (1 - e₁) ∈ Ideal.span ({e₁} : Set A) ⊔ Ideal.span ({e₂} : Set A) :=
        Submodule.add_mem_sup h1 h2
      have heq : e₁ + e₂ * (1 - e₁) = e₁ + e₂ - e₁ * e₂ := by ring
      rwa [heq] at hsum

lemma fg_span_idempotent (A : Type) [CommRing A] [DecidableEq A]
    (h : ∀ I : Ideal A, I.IsPrincipal → I ^ 2 = I) (s : Finset A) :
    ∃ e : A, e * e = e ∧ Ideal.span (s : Set A) = Ideal.span ({e} : Set A) := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨0, by ring, ?_⟩
    simp
  | @insert a s _ ih =>
    obtain ⟨e₁, he₁, hspan₁⟩ := exists_idempotent_of_principal_sq_eq A h a
    obtain ⟨e₂, he₂, hspan₂⟩ := ih
    obtain ⟨e, he, hsup⟩ := sup_idempotent_span A he₁ he₂
    refine ⟨e, he, ?_⟩
    rw [Finset.coe_insert, Ideal.span_insert, hspan₁, hspan₂, hsup]

/--
Let \( A \) be a commutative ring. Prove that every principal ideal of \( A \) is idempotent
if and only if every finitely generated ideal is a direct summand of \( A \).
-/
theorem principal_ideal_idempotent_iff_fg_ideal_is_direct_summand (A : Type) [CommRing A] :
    (∀ I : Ideal A, I.IsPrincipal → I ^ 2 = I) ↔
    (∀ I : Ideal A, I.FG → (∃ J : Ideal A, I ⊔ J = ⊤ ∧ I ⊓ J = ⊥ )) := by
  classical
  constructor
  · intro h I hfg
    obtain ⟨s, hs⟩ := hfg
    obtain ⟨e, he, hspan⟩ := fg_span_idempotent A h s
    have hI : I = Ideal.span ({e} : Set A) := by
      rw [← hs]
      exact hspan
    refine ⟨Ideal.span ({1 - e} : Set A), ?_, ?_⟩
    · rw [Ideal.eq_top_iff_one]
      have he_mem : e ∈ I := by
        rw [hI]
        exact Ideal.subset_span (Set.mem_singleton e)
      have h1e_mem : 1 - e ∈ Ideal.span ({1 - e} : Set A) :=
        Ideal.subset_span (Set.mem_singleton (1 - e))
      have hadd := Submodule.add_mem_sup he_mem h1e_mem
      simpa using hadd
    · rw [eq_bot_iff]
      intro x hx
      have hxI : x ∈ Ideal.span ({e} : Set A) := by
        rw [← hI]
        exact hx.1
      have hxJ : x ∈ Ideal.span ({1 - e} : Set A) := hx.2
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hxI
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hxJ
      rw [Submodule.mem_bot]
      calc
        e * u = (e * u) * e + (e * u) * (1 - e) := by ring
        _ = ((1 - e) * v) * e + (e * u) * (1 - e) := by rw [← hv]
        _ = (e - e * e) * v + (e - e * e) * u := by ring
        _ = 0 := by rw [he]; ring
  · intro h I hP
    obtain ⟨a, rfl⟩ := hP.1
    have hfg : (Ideal.span ({a} : Set A)).FG := ⟨{a}, by simp⟩
    obtain ⟨J, hsup, hinf⟩ := h (Ideal.span ({a} : Set A)) hfg
    apply le_antisymm (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0))
    intro x hx
    have h1 : (1 : A) ∈ Ideal.span ({a} : Set A) ⊔ J := by
      rw [hsup]
      trivial
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
    have hxv_mem : x * v ∈ Ideal.span ({a} : Set A) ⊓ J :=
      ⟨Ideal.mul_mem_right v _ hx, Ideal.mul_mem_left _ x hv⟩
    rw [hinf, Submodule.mem_bot] at hxv_mem
    have hxu : x = x * u := by
      calc
        x = x * 1 := (mul_one x).symm
        _ = x * (u + v) := by rw [← huv]
        _ = x * u + x * v := mul_add x u v
        _ = x * u + 0 := by rw [hxv_mem]
        _ = x * u := add_zero (x * u)
    rw [hxu, sq]
    exact Ideal.mul_mem_mul hx hu

end Problem49
