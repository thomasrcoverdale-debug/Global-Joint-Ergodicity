import Dynamics.EightDotAlg
import Mathlib.Algebra.CharP.Two

/-! # Exact vanishing of the three-dot frequency sum

Remove the largest power of two from the exponent by Frobenius.
For the odd part the coefficient of X alone settles the converse. -/
open Polynomial
open scoped Classical
noncomputable section
namespace Dynamics.ThreeDot
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1800

theorem u_cast : (u : Ambient) = emb X := rfl
theorem v_cast : (v : Ambient) = emb (1+X) := by
  rw [map_add,map_one]
  rfl

theorem char2 : (1:K)+1 = 0 := by
  apply Subtype.ext
  change (1:Ambient)+1=0
  simpa only [map_add,map_one,map_zero] using
    congrArg emb (CharTwo.add_self_eq_zero (1:Poly))

theorem triple_poly (k : ℕ) : (1:Poly) + X^k + (1+X)^k = 0 ↔ ∃ j : ℕ, k = 2^j := by
  constructor
  · intro h
    have nonzero : k ≠ 0 := by
      rintro rfl
      rw [pow_zero,pow_zero,CharTwo.add_self_eq_zero,zero_add] at h
      exact one_ne_zero h
    obtain ⟨j,m,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd nonzero
    have small : (1:Poly) + X^m + (1+X)^m = 0 := by
      apply pow_eq_zero (n := 2^j)
      rw [add_pow_char_pow,add_pow_char_pow,one_pow,← pow_mul,← pow_mul,
        mul_comm m,← eq]
      exact h
    have one : m = 1 := by
      by_contra ne
      have cc := congrArg (fun p : Poly => p.coeff 1) small
      have cast : (m : ZMod 2) = 1 := by
        obtain ⟨n,rfl⟩ := odd
        rw [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero (ZMod 2) 2,zero_mul,zero_add,Nat.cast_one]
      simp only [coeff_add,coeff_one_add_X_pow,coeff_X_pow,Nat.choose_one_right,cast,
        if_neg (Ne.symm ne),coeff_one,if_neg one_ne_zero,zero_add,coeff_zero] at cc
      exact one_ne_zero cc
    exact ⟨j,by rw [eq,one,mul_one]⟩
  · rintro ⟨j,rfl⟩
    rw [add_pow_char_pow,one_pow,CharTwo.add_self_eq_zero]

theorem triple (k : ℕ) : 1 + (au^k) 1 + (av^k) 1 = 0 ↔ ∃ j : ℕ, k = 2^j := by
  rw [au,av,powers,powers,mul_one,mul_one]
  change (1:K)+u^k+v^k=0 ↔ _
  rw [← Subtype.val_injective.eq_iff]
  change (1:Ambient)+(u : Ambient)^k+(v : Ambient)^k=0 ↔ _
  rw [u_cast,v_cast,← map_pow,← map_pow,← map_one emb,← map_add,← map_add,
    ← map_zero emb,(RatFunc.algebraMap_injective (ZMod 2)).eq_iff]
  exact triple_poly k

end Dynamics.ThreeDot
