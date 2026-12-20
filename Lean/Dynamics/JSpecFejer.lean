import Dynamics.JSpecHaar
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
local instance measJSpecFejer : MeasurableSpace Circle := borel Circle
local instance borelJSpecFejer : BorelSpace Circle := ⟨rfl⟩

private theorem fejer_mul (θ : Bi) (a b : ZZ) :
    plane θ a * plane θ b = plane θ (a+b) := by
  simp only [plane, Prod.fst_add, Prod.snd_add, zpow_add₀ (Circle.coe_ne_zero _)]
  ring

private theorem fejer_conj (θ : Bi) (a : ZZ) :
    conj (plane θ a) = plane θ (-a) := by
  simp only [plane, Prod.fst_neg, Prod.snd_neg, map_mul, ← coe_pow,
    ← Circle.coe_inv_eq_conj, zpow_neg, Circle.coe_inv]

private theorem fejer_cont (a : ZZ) : Continuous (fun θ => plane θ a) := by
  simp only [plane, ← coe_pow]
  have hc : Continuous (fun z : Circle => (z:ℂ)) := continuous_subtype_val
  have h1 : Continuous (fun x : Bi => x.1) := continuous_fst
  have h2 : Continuous (fun x : Bi => x.2) := continuous_snd
  exact (hc.comp (h1.zpow _)).mul (hc.comp (h2.zpow _))

private def fejerSum (k : ZZ → ℂ) (s : Finset ZZ) (θ : Bi) : ℂ :=
  ∑ a ∈ s, ∑ b ∈ s, plane θ (b-a) * k (a-b)

private theorem fejerSum_cont (k : ZZ → ℂ) (s : Finset ZZ) : Continuous (fejerSum k s) := by
  apply continuous_finset_sum
  intro a _
  apply continuous_finset_sum
  exact fun b _ => (fejer_cont (b-a)).mul continuous_const

private theorem fejerSum_real (k : ZZ → ℂ) (hs : ∀ m, conj (k m) = k (-m))
    (s : Finset ZZ) (θ : Bi) : ((fejerSum k s θ).re : ℂ) = fejerSum k s θ := by
  apply Complex.conj_eq_iff_re.mp
  simp only [fejerSum, map_sum, map_mul, hs, fejer_conj, neg_sub]
  exact Finset.sum_comm

private theorem fejerSum_nonneg (k : ZZ → ℂ) (hk : QPos k)
    (s : Finset ZZ) (θ : Bi) : 0 ≤ (fejerSum k s θ).re := by
  have h := hk s fun a => plane θ (-a)
  simpa only [fejerSum, fejer_conj, neg_neg, fejer_mul, neg_add_eq_sub] using h

private theorem fejerSum_coeff (k : ZZ → ℂ) (s : Finset ZZ)
    (μ : Measure Bi) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (m : ZZ) :
    (∫ θ, fejerSum k s θ * plane θ m ∂μ) =
      ∑ a ∈ s, ∑ b ∈ s, if m = a-b then k (a-b) else 0 := by
  have hi (a b : ZZ) : Integrable (fun θ => plane θ (m + (b-a)) * k (a-b)) μ :=
    ((fejer_cont _).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hr (θ : Bi) : fejerSum k s θ * plane θ m = plane θ m * fejerSum k s θ := mul_comm ..
  simp only [hr]
  simp only [fejerSum, Finset.mul_sum, ← mul_assoc, fejer_mul]
  rw [integral_finset_sum s]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finset_sum s (fun b _ => hi a b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [integral_mul_const, plane_haar, add_eq_zero_iff_eq_neg, neg_sub,
      ite_mul, one_mul, zero_mul]
  · exact fun a _ => integrable_finset_sum s (fun b _ => hi a b)

/-- The normalized Fejér kernel of a finite set is a nonnegative real density
for normalized Haar measure. Its Fourier coefficients count the pairs having
a prescribed difference. This also covers the empty set, giving zero measure. -/
theorem fejer (k : ZZ → ℂ) (hk : QPos k) (hs : ∀ m, conj (k m) = k (-m)) (s : Finset ZZ) :
    ∃ ν : Measure Bi, IsFiniteMeasure ν ∧ ∀ m, (∫ θ, plane θ m ∂ν) =
      ((s.card:ℂ)⁻¹) * (∑ a ∈ s, ∑ b ∈ s, if m = a-b then k (a-b) else 0) := by
  let C : TopologicalSpace.PositiveCompacts Bi :=
    ⟨⟨Set.univ, isCompact_univ⟩, by rw [interior_univ]; exact Set.univ_nonempty⟩
  let μ : Measure Bi := Measure.haarMeasure C
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := C)⟩
  let f := fun θ => (s.card:ℝ)⁻¹ * (fejerSum k s θ).re
  have hc : Continuous f :=
    continuous_const.mul (Complex.continuous_re.comp (fejerSum_cont k s))
  have hn (θ : Bi) : 0 ≤ f θ := mul_nonneg (by positivity) (fejerSum_nonneg k hk s θ)
  have hi : Integrable f μ := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ⟨μ.withDensity (fun θ => ENNReal.ofReal (f θ)), ?_, fun m => ?_⟩
  · apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact ENNReal.ofReal_ne_top
  · rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _), Complex.real_smul]
    simp only [f, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      fejerSum_real k hs, mul_assoc]
    rw [integral_const_mul, fejerSum_coeff]

end Dynamics.JointRotation

