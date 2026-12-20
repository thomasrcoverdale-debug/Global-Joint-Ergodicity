import Dynamics.SixthIsolate
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Rigidity and transport of names
Equality of L² norms makes the transition deterministic on a tested
function. Applying this to a countable dense family of images proves
the adjoint transport identity on one conull set. -/

open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap TopologicalSpace
open scoped Classical InnerProductSpace InnerProduct
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Names

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    {ξ : Measure Z} {τ : Measure Ω} {x y : Ω → Z} {w : Z → Lp ℂ 2 ξ}
    {M P : Lp ℂ 2 ξ →L[ℂ] Lp ℂ 2 ξ}

theorem rigid (hx : MeasurePreserving x τ ξ) (hy : MeasurePreserving y τ ξ)
    (v b : Lp ℂ 2 ξ) (norm : ‖b‖ = ‖v‖)
    (pair : ⟪b,b⟫_ℂ = ∫ a, ⟪v (y a),b (x a)⟫_ℂ ∂τ) :
    ∀ᵐ a ∂τ, v (y a) = b (x a) := by
  let V := Lp.compMeasurePreserving y hy v
  let B := Lp.compMeasurePreserving x hx b
  have eq : ⟪V,B⟫_ℂ = ⟪b,b⟫_ℂ := by
    rw [L2.inner_def,pair]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving v hy,Lp.coeFn_compMeasurePreserving b hx]
      with a va ba
    exact congrArg₂ (fun s t : ℂ => ⟪s,t⟫_ℂ) va ba
  have he : V = B := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq (𝕜 := ℂ),eq,inner_self_eq_norm_sq,
      show ‖V‖ = ‖v‖ from Lp.norm_compMeasurePreserving _ _,
      show ‖B‖ = ‖b‖ from Lp.norm_compMeasurePreserving _ _,norm]
    ring
  exact (Lp.coeFn_compMeasurePreserving v hy).symm.trans
    (show V =ᵐ[τ] b ∘ x by rw [he]; exact Lp.coeFn_compMeasurePreserving b hx)

local instance : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩

set_option maxHeartbeats 1200000 in
theorem transport [SigmaFinite ξ] [MeasurableSpace.CountablyGenerated Z]
    (hx : MeasurePreserving x τ ξ) (hy : MeasurePreserving y τ ξ)
    (pair : ∀ v b : Lp ℂ 2 ξ, ⟪M v,b⟫_ℂ = ∫ a, ⟪v (y a),b (x a)⟫_ℂ ∂τ)
    (norm : ∀ v, ‖M (P v)‖ = ‖P v‖)
    (comm : ∀ v, M (P v) = P (M v))
    (row : ∀ v : Lp ℂ 2 ξ, ∀ᵐ z ∂ξ, P v z = ⟪w z,v⟫_ℂ) :
    ∀ᵐ a ∂τ, w (y a) = (M†) (w (x a)) := by
  have test (v : Lp ℂ 2 ξ) : ∀ᵐ a ∂τ, ⟪w (y a),v⟫_ℂ = ⟪(M†) (w (x a)),v⟫_ℂ := by
    filter_upwards [hx.quasiMeasurePreserving.ae (row (M v)),
      hy.quasiMeasurePreserving.ae (row v),rigid hx hy (P v) (M (P v)) (norm v) (pair _ _)]
      with a ha hb hc
    rw [adjoint_inner_left,← ha,← hb,hc,comm]
  filter_upwards [ae_all_iff.mpr fun n => test (denseSeq (Lp ℂ 2 ξ) n)] with a ha
  have he : (fun v => ⟪w (y a),v⟫_ℂ) = (fun v => ⟪(M†) (w (x a)),v⟫_ℂ) :=
    (denseRange_denseSeq _).equalizer (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id) (funext ha)
  exact ext_inner_right ℂ fun v => congrFun he v

theorem simultaneous {B : Type} [MeasurableSpace B] [MeasurableSingletonClass Ω]
    {κ : Kernel B Ω} {μ : Measure B} {I : B → Type} {label : ∀ b, I b → Ω}
    [SigmaFinite ξ] [MeasurableSpace.CountablyGenerated Z]
    (hx : MeasurePreserving x τ ξ) (hy : MeasurePreserving y τ ξ)
    (pair : ∀ v b : Lp ℂ 2 ξ, ⟪M v,b⟫_ℂ = ∫ a, ⟪v (y a),b (x a)⟫_ℂ ∂τ)
    (norm : ∀ v, ‖M (P v)‖ = ‖P v‖)
    (comm : ∀ v, M (P v) = P (M v))
    (row : ∀ v : Lp ℂ 2 ξ, ∀ᵐ z ∂ξ, P v z = ⟪w z,v⟫_ℂ)
    (law : κ ∘ₘ μ = τ) (rows : ∀ᵐ b ∂μ, κ b = Measure.sum (fun i => Measure.dirac (label b i))) :
    ∀ᵐ b ∂μ, ∀ i, w (y (label b i)) = (M†) (w (x (label b i))) := by
  have h := transport hx hy pair norm comm row
  rw [← law] at h
  filter_upwards [Measure.ae_ae_of_ae_comp h,rows] with b hb he i
  rw [he] at hb
  have hz := (ae_mono (Measure.le_sum (fun i => Measure.dirac (label b i)) i)) hb
  simpa using hz

end Dynamics.Joint.Strip.Labels.Names
