import Dynamics.SevenOpCommon
import Dynamics.SixthIsolateEnd
import Dynamics.AdvanceAdditional
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! # Transition operators from counted pair measures
All statements allow sigma-finite invariant measures. The arbitrary
value of the operator at a bad parameter has no subsequent use. -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap TopologicalSpace
open scoped Classical InnerProductSpace InnerProduct ENNReal ComplexConjugate
noncomputable section
namespace Dynamics.Joint.Support
open JointRotation.Plane.Shared
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1600

variable {Z : Type} [MeasurableSpace Z] {ξ : Measure Z} [SigmaFinite ξ]
  {R : Kernel Z Z} [IsMarkovKernel R]

def transition (ξ : Measure Z) [SigmaFinite ξ] (R : Kernel Z Z) [IsMarkovKernel R] :
    Lp ℂ 2 ξ →L[ℂ] Lp ℂ 2 ξ :=
  if h : R ∘ₘ ξ = ξ then
    coupling (μ := ξ ⊗ₘ R) (x := Prod.fst) (y := Prod.snd)
      ⟨measurable_fst,Measure.fst_compProd _ _⟩
      ⟨measurable_snd,(Measure.snd_compProd _ _).trans h⟩
  else 0

theorem edge_inner (stat : R ∘ₘ ξ = ξ) (v u : Lp ℂ 2 ξ) :
    ⟪transition ξ R v,u⟫_ℂ = ∫ z, ⟪v z.2,u z.1⟫_ℂ ∂ξ ⊗ₘ R := by
  rw [transition,dif_pos stat,coupling_inner]
  change (∫ z, ⟪v z.2,u z.1⟫_ℂ ∂(ξ ⊗ₘ R).map id) = _
  rw [Measure.map_id]

theorem edge_integrable (stat : R ∘ₘ ξ = ξ) (v u : Lp ℂ 2 ξ) :
    Integrable (fun z => ⟪v z.2,u z.1⟫_ℂ) (ξ ⊗ₘ R) := by
  have a : MeasurePreserving Prod.fst (ξ ⊗ₘ R) ξ := ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have b : MeasurePreserving Prod.snd (ξ ⊗ₘ R) ξ :=
    ⟨measurable_snd,(Measure.snd_compProd _ _).trans stat⟩
  refine (L2.integrable_inner (pull b v) (pull a u)).congr ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving v b,Lp.coeFn_compMeasurePreserving u a]
    with z hv hu
  exact congrArg₂ (fun s t : ℂ => ⟪s,t⟫_ℂ) hv hu

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

omit [SigmaFinite ξ] in
theorem rows_L2 (stat : R ∘ₘ ξ = ξ) (v : Lp ℂ 2 ξ) :
    MemLp (fun x => ∫ y, v y ∂R x) 2 ξ := by
  have mv := Lp.stronglyMeasurable v
  have hi : Integrable (fun y => ‖v y‖^2) (R ∘ₘ ξ) := by
    rw [stat]
    exact (memLp_two_iff_integrable_sq_norm mv.aestronglyMeasurable).mp (Lp.memLp v)
  have mq := (mv.integral_kernel (κ := R)).aestronglyMeasurable (μ := ξ)
  apply (memLp_two_iff_integrable_sq_norm mq).mpr
  refine (Measure.integrable_integral_norm_of_integrable_comp hi).mono
    (((mv.integral_kernel (κ := R)).measurable.norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [Measure.ae_integrable_of_integrable_comp hi] with x hx
  have m : MemLp v 2 (R x) :=
    (memLp_two_iff_integrable_sq_norm mv.aestronglyMeasurable).mpr hx
  have e := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
    (ae_of_all _ fun y => norm_nonneg (v y)) (m.integrable (by norm_num)).norm hx
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_ : ℝ))]
  exact (pow_le_pow_left₀ (norm_nonneg (∫ y, v y ∂R x)) (norm_integral_le_integral_norm _) 2).trans
    (e.trans (le_abs_self _))

theorem transition_apply (stat : R ∘ₘ ξ = ξ) (v : Lp ℂ 2 ξ) :
    ∀ᵐ x ∂ξ, transition ξ R v x = ∫ y, v y ∂R x := by
  have h := rows_L2 stat v
  let V := h.toLp _
  have e : transition ξ R v = V := by
    apply ext_inner_right ℂ
    intro u
    rw [edge_inner stat,Measure.integral_compProd (edge_integrable stat _ _),L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with x hx
    change (∫ y, ⟪v y,u x⟫_ℂ ∂R x) = ⟪h.toLp _ x,u x⟫_ℂ
    rw [hx]
    simp only [RCLike.inner_apply,integral_const_mul,integral_conj]
  rw [e]
  exact h.coeFn_toLp

end Dynamics.Joint.Support
