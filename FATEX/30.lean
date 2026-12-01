import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Inductions

/-!
FATE-X 30. If the complement of a subring is multiplicatively closed, the subring is
integrally closed. A minimal-degree monic relation `p(x) = 0` gives
`x * (aeval x p.divX) = -p.coeff 0`. The product lies in `A`, so the shifted value
does too; subtracting it produces a shorter monic relation.
-/

open Polynomial

namespace Problem30

theorem integrallyClosedIn_of_complement_multiplicatively_closed
    (B : Type) [CommRing B] (A : Subring B)
    (h : ∀ x y : B, x ∉ A → y ∉ A → x * y ∉ A) :
    IsIntegrallyClosedIn A B := by
  rw [Subring.isIntegrallyClosedIn_iff]
  intro x hx
  obtain ⟨p, hmonic, heval⟩ := hx
  by_contra hxin
  haveI : Nontrivial B := ⟨x, 0, by
    intro hx0
    exact hxin (hx0.symm ▸ A.zero_mem)⟩
  haveI : Nontrivial A := by
    refine ⟨0, 1, ?_⟩
    intro h01
    apply hxin
    have h01b : (0 : B) = 1 := congrArg Subtype.val h01
    have hx0 : x = 0 := by rw [← one_mul x, ← h01b, zero_mul]
    exact hx0 ▸ A.zero_mem
  have hex :
      ∃ n, ∃ q : A[X], q.Monic ∧ aeval x q = 0 ∧ q.natDegree = n ∧ 0 < n := by
    refine ⟨p.natDegree, p, hmonic, heval, rfl, ?_⟩
    by_contra h0
    have hdeg0 : p.natDegree = 0 := by omega
    have hp1 : p = 1 := (Monic.natDegree_eq_zero hmonic).1 hdeg0
    simp [hp1] at heval
  classical
  set n := Nat.find hex with hnfind
  obtain ⟨q, hqmonic, hqeval, hqdeg, hqpos⟩ := Nat.find_spec hex
  have hmin :
      ∀ m < n, ¬ ∃ r : A[X], r.Monic ∧ aeval x r = 0 ∧ r.natDegree = m ∧ 0 < m :=
    fun m hm => Nat.find_min hex hm
  let s := q.divX
  have hsdeg : s.natDegree = n - 1 := by
    rw [natDegree_divX_eq_natDegree_tsub_one, hqdeg]
  have hrel : aeval x s * x + algebraMap A B (q.coeff 0) = 0 := by
    have hpoly := divX_mul_X_add q
    have hmap := congrArg (aeval x) hpoly
    rw [hqeval] at hmap
    simpa [s, map_add, map_mul, aeval_X, aeval_C] using hmap
  have hxw : x * aeval x s = -algebraMap A B (q.coeff 0) := by
    have hmul : aeval x s * x = -algebraMap A B (q.coeff 0) :=
      (add_eq_zero_iff_eq_neg).1 hrel
    simpa [mul_comm] using hmul
  have hxwmem : x * aeval x s ∈ A := by
    rw [hxw]
    exact A.neg_mem (SetLike.coe_mem (q.coeff 0))
  have hsmem : aeval x s ∈ A := by
    by_contra hsout
    exact h x (aeval x s) hxin hsout hxwmem
  by_cases hn1 : n = 1
  · have hs0 : s.natDegree = 0 := by simp [hsdeg, hn1]
    have hsc : s.coeff 0 = 1 := by
      have hqc : q.coeff 1 = 1 := by
        have hlead : q.coeff q.natDegree = 1 := hqmonic.coeff_natDegree
        rw [hqdeg, ← hnfind, hn1] at hlead
        exact hlead
      simpa [s, coeff_divX] using hqc
    have hsmonic : s.Monic := by
      rw [Monic.def, leadingCoeff, hs0]
      exact hsc
    have hs1 : s = 1 := (Monic.natDegree_eq_zero hsmonic).1 hs0
    have hxmem : x ∈ A := by
      have : x * aeval x s ∈ A := hxwmem
      simpa [hs1] using this
    exact hxin hxmem
  · have hgt : 1 < n := by omega
    let wA : A := ⟨aeval x s, hsmem⟩
    let r := s - C wA
    have hrdeg : r.natDegree = n - 1 := by
      simp [r, hsdeg, natDegree_sub_C]
    have hrc : r.coeff (n - 1) = 1 := by
      have hne : n - 1 ≠ 0 := by omega
      have hsc : s.coeff (n - 1) = 1 := by
        have hshift : s.coeff (n - 1) = q.coeff q.natDegree := by
          simp only [s, coeff_divX]
          rw [Nat.sub_add_cancel (Nat.one_le_of_lt hqpos), ← hqdeg]
        exact hshift.trans hqmonic.coeff_natDegree
      rw [show r = s - C wA from rfl, coeff_sub, coeff_C, if_neg hne, sub_zero]
      exact hsc
    have hrmonic : r.Monic := by
      rw [Monic.def, leadingCoeff, hrdeg]
      exact hrc
    have hreval : aeval x r = 0 := by
      simp only [r, map_sub, aeval_C]
      exact sub_self _
    have hlt : n - 1 < n := by omega
    have hpos' : 0 < n - 1 := by omega
    exact hmin (n - 1) hlt ⟨r, hrmonic, hreval, hrdeg, hpos'⟩

end Problem30
