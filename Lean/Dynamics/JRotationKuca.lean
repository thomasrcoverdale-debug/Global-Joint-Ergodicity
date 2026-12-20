import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Dynamics.AdvanceBridge
import Dynamics.JAInvariant

-- Source module Dynamics.JKucaProfiles
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

variable {ι : Type*}

/-- Positive, distinct harmonics are linearly independent. The argument
    eliminates one frequency by applying a symmetric pair of translations. -/
theorem sine_independent (h : ι → ℕ) (hp : ∀ i, 0 < h i) (hi : Function.Injective h)
    (S : Finset ι) (t : ι → ℝ)
    (hz : ∀ u : ℝ, ∑ i ∈ S, t i * Real.sin (h i * u) = 0) :
    ∀ i ∈ S, t i = 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    intro i hiS
    have hi' : 0 < (h i : ℝ) := by exact_mod_cast hp i
    by_cases he : ∃ j ∈ S, j ≠ i
    · obtain ⟨j,hj,hji⟩ := he
      let a : ℝ := Real.pi / (↑(h i) + ↑(h j))
      have ha : 0 < a := by unfold a; positivity
      have hs : (↑(h i) + ↑(h j)) * a = Real.pi := mul_div_cancel₀ _ (by positivity)
      have hj' : 0 < (h j : ℝ) := by exact_mod_cast hp j
      rw [add_mul] at hs
      have hc : Real.cos (h i * a) ≠ Real.cos (h j * a) := by
        have e : (h i : ℝ) * a ∈ Set.Icc 0 Real.pi :=
          ⟨by positivity, by linarith [mul_pos hj' ha]⟩
        have f : (h j : ℝ) * a ∈ Set.Icc 0 Real.pi :=
          ⟨by positivity, by linarith [mul_pos hi' ha]⟩
        intro c
        have q := mul_right_cancel₀ ha.ne' (Real.injOn_cos e f c)
        exact hji (hi (by exact_mod_cast q.symm))
      let t' (k : ι) := t k * (Real.cos (h k * a) - Real.cos (h j * a))
      have ht' (u : ℝ) : ∑ k ∈ S.erase j, t' k * Real.sin (h k * u) = 0 := by
        have ht : ∑ k ∈ S, t' k * Real.sin (h k * u) = 0 := by
          calc
            _ = ((∑ k ∈ S, t k * Real.sin (h k * (u + a))) +
                 (∑ k ∈ S, t k * Real.sin (h k * (u - a)))) / 2 -
                 Real.cos (h j * a) * (∑ k ∈ S, t k * Real.sin (h k * u)) := by
              rw [div_eq_mul_inv, ← sum_add_distrib, sum_mul, mul_sum, ← sum_sub_distrib]
              apply sum_congr rfl
              intro k _
              unfold t'
              rw [mul_add, mul_sub (h k : ℝ) u a, Real.sin_add, Real.sin_sub]
              ring
            _ = 0 := by rw [hz,hz,hz]; ring
        rw [← sum_erase_add _ _ hj] at ht
        simpa [t'] using ht
      have q := ih _ (erase_ssubset hj) t' ht' i (mem_erase.mpr ⟨Ne.symm hji,hiS⟩)
      exact (mul_eq_zero.mp q).resolve_right (sub_ne_zero.mpr hc)
    · have e : S = {i} := by
        ext j
        rw [mem_singleton]
        exact ⟨fun hj => Classical.byContradiction fun ne => he ⟨j,hj,ne⟩, fun hji => hji.symm ▸ hiS⟩
      specialize hz ((Real.pi / 2) / ↑(h i))
      simpa [e, mul_div_cancel₀ _ hi'.ne', Real.sin_pi_div_two] using hz

variable [Fintype ι]

/-- Condition (J) in radians, phrased in terms of the highest surviving layer. -/
def JointProfiles (K : ℕ) (ψ : ι → ℕ → ℝ → ℝ) : Prop :=
  ∀ t : ι → ℝ, t ≠ 0 → ∃ k ∈ Icc 1 K,
    (∃ x y : ℝ, (∑ i, t i * ψ i k x) ≠ (∑ i, t i * ψ i k y)) ∧
    ∀ l, k < l → l ≤ K → ∀ x : ℝ, ∑ i, t i * ψ i l x = 0

/-- The nondegeneracy in Family III holds at arbitrary positive distinct harmonics. -/
theorem familyIII (K : ℕ) (hK : 1 ≤ K) (h : ι → ℕ) (hp : ∀ i, 0 < h i)
    (hi : Function.Injective h) :
    JointProfiles K (fun i k x => if k = K then Real.sin (h i * x) else 0) := by
  intro t ht
  refine ⟨K,mem_Icc.mpr ⟨hK,le_rfl⟩,?_, fun l hl hu => False.elim ((not_lt.mpr hu) hl)⟩
  simp only [if_true]
  by_contra! hn
  have hz (x : ℝ) : ∑ i, t i * Real.sin (h i * x) = 0 := by simpa using hn x 0
  exact ht (funext fun i => sine_independent h hp hi univ t hz i (mem_univ _))

/-- Linear independence over the rationals with the constant polynomial
    excludes cancellation of all positive layers even for real multipliers. -/
theorem positive_coefficient (p : ι → ℚ[X])
    (hp : LinearIndependent ℚ (fun i : Option ι => i.elim 1 p))
    (K : ℕ) (hK : ∀ i, (p i).natDegree ≤ K) (t : ι → ℝ) (ht : t ≠ 0) :
    ∃ k ∈ Icc 1 K, ∑ i, t i * ((p i).coeff k : ℝ) ≠ 0 := by
  classical
  by_contra! hz
  apply ht
  ext i
  apply (Module.forall_dual_apply_eq_zero_iff ℚ (t i)).mp
  intro f
  let g : Option ι → ℚ := fun i =>
    i.elim (-(∑ j, f (t j) * (p j).coeff 0)) (fun j => f (t j))
  suffices he : ∑ j : Option ι, g j • j.elim 1 p = 0 from
    Fintype.linearIndependent_iff.mp hp g he (some i)
  rw [Fintype.sum_option]
  ext k
  simp only [Option.elim, g, coeff_add, finset_sum_coeff, coeff_smul, coeff_one, coeff_zero, smul_eq_mul]
  by_cases hk : k = 0
  · simp [hk]
  simp only [if_neg hk, mul_zero, zero_add]
  by_cases h : k ≤ K
  · have h' := congrArg f (hz k (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk,h⟩))
    rw [map_sum, map_zero] at h'
    refine Eq.trans (sum_congr rfl (fun j _ => ?_)) h'
    rw [mul_comm (t j), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  · exact sum_eq_zero fun j _ => by rw [coeff_eq_zero_of_natDegree_lt ((hK j).trans_lt (lt_of_not_ge h)), mul_zero]

/-- Family II permits coincident leading terms. Select the highest positive
    coefficient that survives the given linear combination. -/
theorem familyII (p : ι → ℚ[X])
    (hp : LinearIndependent ℚ (fun i : Option ι => i.elim 1 p))
    (K : ℕ) (hK : ∀ i, (p i).natDegree ≤ K) :
    JointProfiles K (fun i k x => ((p i).coeff k : ℝ) * Real.sin x) := by
  classical
  intro t ht
  let c (k : ℕ) := ∑ i, t i * ((p i).coeff k : ℝ)
  let s := (Icc 1 K).filter (fun k => c k ≠ 0)
  obtain ⟨k,hk,hc⟩ := positive_coefficient p hp K hK t ht
  have hs : s.Nonempty := ⟨k,mem_filter.mpr ⟨hk,hc⟩⟩
  obtain ⟨hm,hn⟩ := mem_filter.mp (s.max'_mem hs)
  refine ⟨s.max' hs,hm,⟨Real.pi/2,0,?_⟩,?_⟩
  · simpa [Real.sin_pi_div_two,c] using hn
  · intro l hl h x
    have hh : c l = 0 := by
      by_contra hne
      have hl' := (mem_Icc.mp hm).1.trans hl.le
      exact not_le_of_gt hl (s.le_max' l (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl',h⟩,hne⟩))
    simp_rw [← mul_assoc, ← sum_mul]
    rw [show (∑ i, t i * ((p i).coeff l : ℝ)) = 0 from hh,zero_mul]

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaSine
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

open JointRotation

variable {ι : Type} [Fintype ι]

/-- Family II. Reduce the full simultaneous floor Fourier test to real
    scalar polynomial fits for one sine at a time. The positive degree
    of the real polynomial is proved, including after cancellations. -/
theorem sineII_cancels (p : ι → ℚ[X])
    (hp : LinearIndependent ℚ (fun i : Option ι => i.elim 1 p))
    (K : ℕ) (hK : ∀ i, (p i).natDegree ≤ K)
    (model : ∀ q : ℝ[X], 0 < q.natDegree →
      Nonempty (PolynomialModel (fun n => q.eval (n:ℝ) * Real.sin n))) :
    Cancels (empirical (times (fun i n =>
      ((p i).map (algebraMap ℚ ℝ)).eval (n:ℝ) * Real.sin n))) := by
  apply Models.cancels
  intro t ht
  let q := ∑ i, t i • (p i).map (algebraMap ℚ ℝ)
  have hq : 0 < q.natDegree := by
    obtain ⟨k,hk,h⟩ := positive_coefficient p hp K hK t ht
    apply (mem_Icc.mp hk).1.trans
    apply le_natDegree_of_ne_zero
    simpa [q,finset_sum_coeff,coeff_smul,coeff_map] using h
  have e : (fun n : ℕ => ∑ i, t i * (((p i).map (algebraMap ℚ ℝ)).eval (n:ℝ) * Real.sin n))
      = (fun n : ℕ => q.eval (n:ℝ) * Real.sin n) := by
    funext n
    simp only [q,eval_finset_sum,eval_smul,smul_eq_mul,sum_mul,mul_assoc]
  rw [e]
  exact model q hq

/-- Family III. Reduce a single power times several distinct sine harmonics
    to the scalar model hypothesis for each nonconstant harmonic sum. -/
theorem sineIII_cancels (K : ℕ) (hK : 1 ≤ K)
    (h : ι → ℕ) (hp : ∀ i, 0 < h i) (hi : Function.Injective h)
    (model : ∀ t : ι → ℝ, (∃ x y : ℝ, (∑ i, t i * Real.sin (h i * x)) ≠
      (∑ i, t i * Real.sin (h i * y))) →
      Nonempty (PolynomialModel (fun n => (n:ℝ)^K * ∑ i, t i * Real.sin ((h i:ℝ) * n)))) :
    Cancels (empirical (times (fun i n => (n:ℝ)^K * Real.sin ((h i:ℝ)*n)))) := by
  apply Models.cancels
  intro t ht
  obtain ⟨k,_,hn,_⟩ := familyIII K hK h hp hi t ht
  by_cases he : k = K
  · simp only [he,if_true] at hn
    have e : (fun n : ℕ => ∑ i, t i * ((n:ℝ)^K * Real.sin ((h i:ℝ) * n))) =
        fun n : ℕ => (n:ℝ)^K * ∑ i, t i * Real.sin ((h i:ℝ) * n) := by
      funext n
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [e]
    exact model t hn
  · simp [he] at hn

end Dynamics.Kuca
end
end

-- Source module Dynamics.JRotationKuca
section
open Filter Topology MeasureTheory MeasurableSpace Polynomial
noncomputable section
namespace Dynamics.Kuca
open JointRotation

variable {ι : Type} [Fintype ι]

/-- Pure-point portion of Corollary 1.1 for floor sequences. Uses actual
conditional expectations for each transformation. No ergodicity, commutation
or finite invariant-partition hypothesis occurs here. -/
def ProjectedLimit (F : ι → ℕ → ℝ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (U : ι → Equiv.Perm X) (f : ι → X → ℂ),
    (∀ i, Pres μ (U i)) → (∀ i, Approx μ (U i) (f i)) →
    Tendsto (fun N => ∫ x, ‖mean (N+1) (fun n => ∏ i, f i ((U i ^ ⌊F i n⌋) x)) -
      ∏ i, μ[f i|invariants (U i)] x‖ ^ 2 ∂μ) atTop (𝓝 0)

theorem projected_of_fourier {F : ι → ℕ → ℝ} (h : Cancels (empirical (times F))) :
    ProjectedLimit F := by
  intro X _ μ _ U f hu hf
  have q := JointRotation.invariant_limit (empirical_law (times F)) h hu hf
  have hm (N : ℕ) (x : X) : average (empirical (times F) N) U f x =
      mean (N+1) (fun n => ∏ i, f i ((U i ^ ⌊F i n⌋) x)) :=
    empirical_mean (times F) N (fun m => ∏ i, f i ((U i ^ m i) x))
  simpa only [hm] using q

theorem Models.projected {F : ι → ℕ → ℝ} (h : Models F) : ProjectedLimit F :=
  projected_of_fourier h.cancels

theorem sineII_projected (p : ι → ℚ[X])
    (hp : LinearIndependent ℚ (fun i : Option ι => i.elim 1 p))
    (K : ℕ) (hK : ∀ i, (p i).natDegree ≤ K)
    (model : ∀ q : ℝ[X], 0 < q.natDegree →
      Nonempty (PolynomialModel (fun n => q.eval (n:ℝ) * Real.sin n))) :
    ProjectedLimit (fun i n =>
      ((p i).map (algebraMap ℚ ℝ)).eval (n:ℝ) * Real.sin n) :=
  projected_of_fourier (sineII_cancels p hp K hK model)

theorem sineIII_projected (K : ℕ) (hK : 1 ≤ K)
    (h : ι → ℕ) (hp : ∀ i, 0 < h i) (hi : Function.Injective h)
    (model : ∀ t : ι → ℝ, (∃ x y : ℝ, (∑ i, t i * Real.sin (h i * x)) ≠
      (∑ i, t i * Real.sin (h i * y))) →
      Nonempty (PolynomialModel (fun n => (n:ℝ)^K * ∑ i, t i * Real.sin ((h i:ℝ) * n)))) :
    ProjectedLimit (fun i n => (n:ℝ)^K * Real.sin ((h i:ℝ)*n)) :=
  projected_of_fourier (sineIII_cancels K hK h hp hi model)

end Dynamics.Kuca
end
end
