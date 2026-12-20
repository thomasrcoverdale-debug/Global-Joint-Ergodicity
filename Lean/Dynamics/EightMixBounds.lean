import Dynamics.EightWeakMixing
import Dynamics.NextFactorDensity

/-! # Uniform L² control of the mixing error on the compact dual -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.ThreeDot.Mixing
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f g : X → ℂ} {T : X → X}

def size (μ : Measure X) (f : X → ℂ) := Real.sqrt (∫ x, ‖f x‖^2 ∂μ)

omit [IsProbabilityMeasure μ] in
theorem product (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * g x ∂μ‖ ≤ size μ f * size μ g := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := f) (g := g) (μ := μ) (by simpa using hf) (by simpa using hg)
  simpa only [size,norm_mul,Real.rpow_two,Real.sqrt_eq_rpow] using h

theorem mean_le (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ≤ size μ f := by
  have hs : size μ (fun _ => (1 : ℂ)) = 1 := by simp [size,integral_const]
  simpa only [hs,mul_one] using product hf (memLp_const (1:ℂ))

omit [IsProbabilityMeasure μ] in
theorem size_pull (mp : MeasurePreserving T μ μ) (hf : MemLp f 2 μ) :
    size μ (f ∘ T) = size μ f := by
  have h : AEStronglyMeasurable (fun x => ‖f x‖^2) (μ.map T) := by
    rw [mp.map_eq]
    exact hf.norm.integrable_sq.aestronglyMeasurable
  have e := integral_map mp.aemeasurable h
  rw [mp.map_eq] at e
  exact congrArg Real.sqrt e.symm

def error (μ : Measure X) (T : X → X) (f g : X → ℂ) :=
  (∫ x, f (T x) * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)

theorem bound (mp : MeasurePreserving T μ μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖error μ T f g‖ ≤ size μ f * (2 * size μ g) := by
  refine (norm_sub_le _ _).trans ?_
  have h := product (hf.comp_measurePreserving mp) hg
  rw [size_pull mp hf] at h
  rw [norm_mul]
  exact (add_le_add h (mul_le_mul (mean_le hf) (mean_le hg) (norm_nonneg _)
    (Real.sqrt_nonneg _))).trans_eq (by ring)

theorem sub_first (mp : MeasurePreserving T μ μ) {u : X → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hu : MemLp u 2 μ) :
    error μ T f g - error μ T u g = error μ T (f-u) g := by
  unfold error
  simp only [Pi.sub_apply,sub_mul]
  erw [integral_sub ((hf.comp_measurePreserving mp).integrable_mul hg)
      ((hu.comp_measurePreserving mp).integrable_mul hg),
    integral_sub (hf.integrable (by norm_num)) (hu.integrable (by norm_num))]
  simp only [Pi.mul_apply,Function.comp_apply]
  ring

theorem sub_second (mp : MeasurePreserving T μ μ) {u : X → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hu : MemLp u 2 μ) :
    error μ T f g - error μ T f u = error μ T f (g-u) := by
  unfold error
  simp only [Pi.sub_apply,mul_sub]
  erw [integral_sub ((hf.comp_measurePreserving mp).integrable_mul hg)
      ((hf.comp_measurePreserving mp).integrable_mul hu),
    integral_sub (hg.integrable (by norm_num)) (hu.integrable (by norm_num))]
  simp only [Pi.mul_apply,Function.comp_apply]
  ring

end Dynamics.ThreeDot.Mixing
