import Dynamics.FifthKernelPoint
import Dynamics.JJoinSquare

/-! Complex square averages in exactly the form of the marked input. -/
open MeasureTheory Filter Topology Finset ProbabilityTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
variable {Ω : Type} {Q R : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem WeakOver.square_marked {T : Ω → Ω} (mix : WeakOver μ (fun n => T^[n]) R Q)
    (hQ : Q ≤ m) (hR : R ≤ m) (ht : MeasurePreserving T μ μ)
    (hs : MeasurePreserving (Prod.map T T) (square μ Q) (square μ Q))
    {f : Ω → ℂ} (hf : Measurable[R] f) (bf : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (cf : μ[f|Q] =ᵐ[μ] 0) :
    ∀ᵐ z ∂square μ Q, Tendsto (fun N : ℕ =>
      Dynamics.Joint.Strip.square (fun n x => f (T^[n] x)) N z) atTop (𝓝 0) := by
  let r x := (f x).re
  let i x := (f x).im
  have mr : StronglyMeasurable[R] r := (Complex.continuous_re.measurable.comp hf).stronglyMeasurable
  have mi : StronglyMeasurable[R] i := (Complex.continuous_im.measurable.comp hf).stronglyMeasurable
  obtain ⟨C,hb⟩ := bf
  have br : ∀ᵐ x ∂μ, ‖r x‖ ≤ C := hb.mono fun x hx => (Complex.abs_re_le_norm _).trans hx
  have bi : ∀ᵐ x ∂μ, ‖i x‖ ≤ C := hb.mono fun x hx => (Complex.abs_im_le_norm _).trans hx
  have int : Integrable f μ :=
    (integrable_const C).mono' (hf.mono hR le_rfl).aestronglyMeasurable hb
  have ir : Integrable r μ := (integrable_const C).mono' (mr.mono hR).aestronglyMeasurable br
  have ii : Integrable i μ := (integrable_const C).mono' (mi.mono hR).aestronglyMeasurable bi
  have cr : μ[r|Q] =ᵐ[μ] 0 := by
    filter_upwards [cf,condExp_ae_eq_integral_condExpKernel hQ int,
      condExp_ae_eq_integral_condExpKernel hQ ir, int.condExpKernel_ae (m := Q)] with x hx hy he hi
    exact he.trans ((show (∫ y, r y ∂condExpKernel μ Q x) =
      (∫ y, f y ∂condExpKernel μ Q x).re from integral_re hi).trans
      (congrArg Complex.re (hy.symm.trans hx)))
  have ci : μ[i|Q] =ᵐ[μ] 0 := by
    filter_upwards [cf,condExp_ae_eq_integral_condExpKernel hQ int,
      condExp_ae_eq_integral_condExpKernel hQ ii, int.condExpKernel_ae (m := Q)] with x hx hy he hi
    exact he.trans ((show (∫ y, i y ∂condExpKernel μ Q x) =
      (∫ y, f y ∂condExpKernel μ Q x).im from integral_im hi).trans
      (congrArg Complex.im (hy.symm.trans hx)))
  filter_upwards [mix.square_pointwise hQ hR ht hs mr (mr.mono hR) ⟨C,br⟩ ⟨C,br⟩ cr,
    mix.square_pointwise hQ hR ht hs mi (mi.mono hR) ⟨C,bi⟩ ⟨C,bi⟩ ci,
    mix.square_pointwise hQ hR ht hs mr (mi.mono hR) ⟨C,br⟩ ⟨C,bi⟩ cr,
    mix.square_pointwise hQ hR ht hs mi (mr.mono hR) ⟨C,bi⟩ ⟨C,br⟩ ci] with z rr ii' ir' ri
  let a (N : ℕ) := Dynamics.Joint.Strip.square (fun n x => f (T^[n] x)) N z
  have re : Tendsto (fun N => (a N).re) atTop (𝓝 0) := by
    simp only [a, Dynamics.Joint.Strip.square, Dynamics.Joint.Strip.cross,
      Complex.div_natCast_re, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      mul_neg, sub_neg_eq_add, sum_add_distrib]
    simpa only [div_eq_inv_mul,mul_add,r,i,add_zero] using rr.add ii'
  have im : Tendsto (fun N => (a N).im) atTop (𝓝 0) := by
    simp only [a, Dynamics.Joint.Strip.square, Dynamics.Joint.Strip.cross,
      Complex.div_natCast_im, Complex.im_sum, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      mul_neg, neg_add_eq_sub, sum_sub_distrib]
    simpa only [div_eq_inv_mul,mul_sub,r,i,sub_zero] using ir'.sub ri
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp re).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp im).mul_const Complex.I)
  simpa only [Function.comp_def,Complex.re_add_im,Complex.ofReal_zero,zero_mul,zero_add] using hc

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
