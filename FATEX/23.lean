import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LeftRightLim

namespace Problem23

local instance (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩
local instance (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩

/--
The prose asks for the Chebotarev ratio of root counts. For an irreducible of
positive degree the Galois action on the roots is transitive, so that average
is `1`, and the prose limit can hold. The formalization instead asserts that
`rightLim` of the written `tsum` ratio equals `1` for every `Irreducible`
element of `ℤ[X]`. `Polynomial.C (2 : ℤ)` is irreducible, but `rootSet` of a
constant polynomial is empty, so every summand is `0`. The numerator `tsum` is
`0`. In `ℝ`, `0 / a = 0` for every `a`, including the value `0` that `tsum`
assigns to a non-summable family, so the ratio function is identically `0`.
Its right limit at `1` is `0`.
-/
theorem not_ratio_tendsto_one_of_irreducible :
    ¬ ∀ f : Polynomial ℤ, Irreducible f →
      Function.rightLim
        (fun (s : ℝ) ↦
          (tsum (fun p : Nat.Primes ↦ (f.rootSet (ZMod p)).ncard * ((p : ℝ) ^ (-s)))) /
            (tsum (fun p : Nat.Primes ↦ (p : ℝ) ^ (-s)))) 1 = 1 := by
  intro h
  have hirr : Irreducible (Polynomial.C (2 : ℤ)) :=
    Prime.irreducible (Polynomial.prime_C_iff.mpr Int.prime_two)
  have hlim := h (Polynomial.C (2 : ℤ)) hirr
  have hzero :
      Function.rightLim
        (fun (s : ℝ) ↦
          (tsum (fun p : Nat.Primes ↦
              ((Polynomial.C (2 : ℤ)).rootSet (ZMod p)).ncard * ((p : ℝ) ^ (-s)))) /
            (tsum (fun p : Nat.Primes ↦ (p : ℝ) ^ (-s)))) 1 = 0 := by
    have hratio :
        (fun (s : ℝ) ↦
          (tsum (fun p : Nat.Primes ↦
              ((Polynomial.C (2 : ℤ)).rootSet (ZMod p)).ncard * ((p : ℝ) ^ (-s)))) /
            (tsum (fun p : Nat.Primes ↦ (p : ℝ) ^ (-s)))) =
          fun _ : ℝ ↦ (0 : ℝ) := by
      funext s
      have hterm (p : Nat.Primes) :
          ((Polynomial.C (2 : ℤ)).rootSet (ZMod p)).ncard * ((p : ℝ) ^ (-s)) = 0 := by
        rw [Polynomial.rootSet_C, Set.ncard_empty (ZMod p)]
        first
        | exact zero_mul _
        | exact zero_nsmul _
        | simp [Nat.cast_zero, zero_mul, zero_nsmul]
      rw [tsum_congr hterm, tsum_zero, zero_div]
    rw [hratio]
    exact rightLim_eq_of_tendsto (Filter.NeBot.ne (nhdsGT_neBot (1 : ℝ))) tendsto_const_nhds
  exact zero_ne_one (hzero.symm.trans hlim)

end Problem23
