import Dynamics.JSpecBase

/-! Centering for pair correlations. The conjugation of the second
centered input cancels the conjugation in the correlation kernel. -/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def centerFn (f : X → ℂ) := fun x => f x - ∫ y, f y ∂μ

omit [IsProbabilityMeasure μ] in
theorem center_bm {f : X → ℂ} (hf : BM f) : BM (centerFn μ f) :=
  hf.sub (g:=fun _ => ∫ y, f y ∂μ)
    ⟨measurable_const, _, norm_nonneg _, fun _ => le_rfl⟩

theorem center_vanish {f : X → ℂ} (hf : BM f) : (∫ x, centerFn μ f x ∂μ) = 0 := by
  unfold centerFn
  rw [integral_sub hf.int (integrable_const _)]
  simp

theorem centered_conj {f : X → ℂ} (hf : BM f) :
    BM (fun x => conj (centerFn μ f x)) ∧ (∫ x, conj (centerFn μ f x) ∂μ) = 0 := by
  constructor
  · obtain ⟨h,C,hC,hb⟩ := center_bm μ hf
    exact ⟨Complex.continuous_conj.measurable.comp h,C,hC,fun x => by
      rw [RCLike.norm_conj]
      exact hb x⟩
  · rw [integral_conj,center_vanish μ hf,map_zero]

omit [IsProbabilityMeasure μ] in
theorem pres_integral_complex {U : Equiv.Perm X} (h : Pres μ U) (n : ℤ) (g : X → ℂ) :
    (∫ x, g ((U^n) x) ∂μ) = ∫ x, g x ∂μ := by
  let e : X ≃ᵐ X := ⟨U ^ n,(h n).measurable, by
    change Measurable ⇑(U ^ n)⁻¹
    rw [← zpow_neg]
    exact (h _).measurable⟩
  exact (h n).integral_comp e.measurableEmbedding g

private theorem shifted_int {U : Equiv.Perm X} (hu : Pres μ U)
    {f : X → ℂ} (hf : BM f) (n : ℤ) :
    Integrable (fun x => f ((U^n) x)) μ := by
  obtain ⟨hm,B,hB,hb⟩ := hf
  exact BM.int ⟨hm.comp (hu n).measurable,B,hB,fun _ => hb _⟩

private theorem shifted_pair_int {U V : Equiv.Perm X} (hu : Pres μ U) (hv : Pres μ V)
    {f g : X → ℂ} (hf : BM f) (hg : BM g) (n m : ℤ) :
    Integrable (fun x => f ((U^n) x) * g ((V^m) x)) μ := by
  obtain ⟨hm,B,hB,hb⟩ := hf
  obtain ⟨hn,C,_,hc⟩ := hg
  have meas : Measurable (fun x => f ((U^n) x) * g ((V^m) x)) :=
    (hm.comp (hu n).measurable).mul (hn.comp (hv m).measurable)
  refine (integrable_const (B*C)).mono' meas.aestronglyMeasurable (ae_of_all μ ?_)
  intro x
  rw [norm_mul]
  exact mul_le_mul (hb _) (hc _) (norm_nonneg _) hB

theorem corr_centered {U V : Equiv.Perm X} (hu : Pres μ U) (hv : Pres μ V)
    {f g : X → ℂ} (hf : BM f) (hg : BM g) (n m : ℤ) :
    corr2 μ U V (centerFn μ f) (fun x => conj (centerFn μ g x)) (n,m) =
      (∫ x, f ((U^n) x) * g ((V^m) x) ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have fi : Integrable (fun x => centerFn μ f ((U^n) x)) μ :=
    shifted_int μ hu (center_bm μ hf) n
  have gi : Integrable (fun x => g ((V^m) x)) μ :=
    shifted_int μ hv hg m
  have ht := shifted_pair_int μ hu hv (center_bm μ hf) hg n m
  simp only [corr2,starRingEnd_self_apply]
  change (∫ x, centerFn μ f ((U^n) x) * (g ((V^m) x) - ∫ y, g y ∂μ) ∂μ) = _
  simp_rw [mul_sub]
  rw [integral_sub ht (fi.mul_const _),integral_mul_const,pres_integral_complex μ hu n,
    center_vanish μ hf,zero_mul,sub_zero]
  simp only [centerFn,sub_mul]
  rw [integral_sub (shifted_pair_int μ hu hv hf hg n m) (gi.const_mul _),
    integral_const_mul,pres_integral_complex μ hv m]

end Dynamics.JointRotation
