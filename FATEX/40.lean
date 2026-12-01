import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Finite

namespace Problem40

open TensorProduct

/--
Let $A$ be a reduced local ring with residue field $k$ and finite set $\Sigma$ of minimal primes.
For each $\mathfrak{p}\in\Sigma$, set $K(\mathfrak{p})=\mathrm{Frac}(A/\mathfrak{p})$.
Let $P$ be a finitely generated module. Show that $P$ is free of rank $r$ if and only if
$\dim_k(P\otimes_A k) = r$ and $\dim_{K(\mathfrak{p})}(P\otimes_A K(\mathfrak{p})) = r$
for each $\mathfrak{p}\in\Sigma$.
-/
theorem free_of_rank_iff (R : Type) [CommRing R] [IsLocalRing R] [IsReduced R]
    (h : (minimalPrimes R).Finite) (r : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Free R M ∧ Module.rank R M = r ↔
    (Module.rank (IsLocalRing.ResidueField R) ((IsLocalRing.ResidueField R) ⊗[R] M) = r ∧
    ∀ p ∈ minimalPrimes R,
    Module.rank (FractionRing (R ⧸ p)) ((FractionRing (R ⧸ p)) ⊗[R] M) = r) := by
  have _hFinite : (minimalPrimes R).Finite := h
  constructor
  · rintro ⟨hFree, hrank⟩
    haveI : Module.Free R M := hFree
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex R M) = r := by
      rw [← Module.finrank_eq_card_chooseBasisIndex]
      exact Module.finrank_eq_of_rank_eq hrank
    let b := Module.Free.chooseBasis R M
    refine ⟨?_, ?_⟩
    · exact (rank_eq_card_basis (b.baseChange (IsLocalRing.ResidueField R))).trans
        (congr_arg (fun n : ℕ => (n : Cardinal)) hcard)
    · intro p hp
      haveI : p.IsPrime := Ideal.minimalPrimes_isPrime hp
      exact (rank_eq_card_basis (b.baseChange (FractionRing (R ⧸ p)))).trans
        (congr_arg (fun n : ℕ => (n : Cardinal)) hcard)
  · rintro ⟨hk, hmin⟩
    let k := IsLocalRing.ResidueField R
    have hfin : Module.finrank k (k ⊗[R] M) = r := Module.finrank_eq_of_rank_eq hk
    let b := Module.finBasisOfFinrankEq k (k ⊗[R] M) hfin
    have hsurj : Function.Surjective (TensorProduct.mk R k M 1) :=
      TensorProduct.mk_surjective (R := R) (S := k) (M := M) IsLocalRing.residue_surjective
    let v : Fin r → M := fun i ↦ Function.surjInv hsurj (b i)
    have hv : ∀ i, (1 : k) ⊗ₜ[R] v i = b i := fun i ↦ by
      simpa [v, TensorProduct.mk_apply] using Function.surjInv_eq hsurj (b i)
    have hspan : Submodule.span R (Set.range v) = ⊤ :=
      IsLocalRing.span_eq_top_of_tmul_eq_basis v b hv
    let φ : (Fin r → R) →ₗ[R] M := (Pi.basisFun R (Fin r)).constr R v
    have hφ : Function.Surjective φ := by
      rw [← LinearMap.range_eq_top, (Pi.basisFun R (Fin r)).constr_range R]
      exact hspan
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot]
      refine (Submodule.eq_bot_iff _).mpr ?_
      intro x hx
      ext i
      have hcoord : ∀ q ∈ minimalPrimes R, x i ∈ q := by
        intro q hq
        haveI : q.IsPrime := Ideal.minimalPrimes_isPrime hq
        let K := FractionRing (R ⧸ q)
        have hsurjBC : Function.Surjective (φ.baseChange K) := by
          rw [LinearMap.baseChange_eq_ltensor]
          exact LinearMap.lTensor_surjective K hφ
        have Hdim :
            Module.finrank K (K ⊗[R] (Fin r → R)) = Module.finrank K (K ⊗[R] M) := by
          calc Module.finrank K (K ⊗[R] (Fin r → R))
              = Fintype.card (Fin r) :=
                Module.finrank_eq_card_basis ((Pi.basisFun R (Fin r)).baseChange K)
            _ = r := Fintype.card_fin r
            _ = Module.finrank K (K ⊗[R] M) :=
                (Module.finrank_eq_of_rank_eq (hmin q hq)).symm
        have hinjBC : Function.Injective (φ.baseChange K) :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Hdim).2 hsurjBC
        have htx : (1 : K) ⊗ₜ[R] x = 0 := by
          rw [← hinjBC.eq_iff, map_zero]
          simp [LinearMap.baseChange_tmul, LinearMap.mem_ker.mp hx, TensorProduct.tmul_zero]
        have hrepr :
            ((Pi.basisFun R (Fin r)).baseChange K).repr ((1 : K) ⊗ₜ[R] x) i =
              (Pi.basisFun R (Fin r)).repr x i • (1 : K) :=
          Module.Basis.baseChange_repr_tmul (S := K) (b := Pi.basisFun R (Fin r))
            (x := (1 : K)) (y := x) (i := i)
        have hsmul : x i • (1 : K) = 0 := by
          rw [htx, map_zero, Finsupp.zero_apply, Pi.basisFun_repr] at hrepr
          exact hrepr.symm
        have hzero : algebraMap R K (x i) = 0 := by
          rw [Algebra.algebraMap_eq_smul_one]
          exact hsmul
        rw [IsScalarTower.algebraMap_apply R (R ⧸ q) K,
          FaithfulSMul.algebraMap_eq_zero_iff, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem] at hzero
        exact hzero
      rw [Pi.zero_apply, ← Ideal.mem_bot, ← Submodule.zero_eq_bot, ← nilradical_eq_zero R]
      unfold nilradical
      rw [Submodule.zero_eq_bot, ← Ideal.sInf_minimalPrimes (I := ⊥)]
      exact Submodule.mem_sInf.mpr hcoord
    let e : (Fin r → R) ≃ₗ[R] M := LinearEquiv.ofBijective φ ⟨hinj, hφ⟩
    refine ⟨Module.Free.of_basis ((Pi.basisFun R (Fin r)).map e), ?_⟩
    calc Module.rank R M
        = Module.rank R (Fin r → R) := e.rank_eq.symm
      _ = Fintype.card (Fin r) := rank_eq_card_basis (Pi.basisFun R (Fin r))
      _ = r := congr_arg (fun n : ℕ => (n : Cardinal)) (Fintype.card_fin r)
