import Dynamics.SevenOpKernel
import Mathlib.Probability.Kernel.Composition.Prod

/-! # Deriving (12) by stationarity under two independent transitions
The counted law in one direction is preserved by pushing its two ends
independently with the same kernel in the transverse direction. -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap TopologicalSpace
open scoped Classical InnerProductSpace InnerProduct ENNReal ComplexConjugate
noncomputable section
namespace Dynamics.Joint.Support
open JointRotation.Plane.Shared
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1600

variable {Z : Type} [MeasurableSpace Z] {ξ : Measure Z} [SigmaFinite ξ]
  {R T : Kernel Z Z} [IsMarkovKernel R] [IsMarkovKernel T]

def both (T : Kernel Z Z) : Kernel (Z × Z) (Z × Z) :=
  T.comap Prod.fst measurable_fst ×ₖ T.comap Prod.snd measurable_snd

instance : IsMarkovKernel (both T) := by
  unfold both
  infer_instance

theorem both_apply (T : Kernel Z Z) [IsMarkovKernel T] (p : Z × Z) :
    both T p = (T p.1).prod (T p.2) := by
  rw [both,Kernel.prod_apply,Kernel.comap_apply,Kernel.comap_apply]

theorem integrate_both (T : Kernel Z Z) [IsMarkovKernel T] (v u : Z → ℂ) (p : Z × Z) :
    (∫ q, ⟪v q.2,u q.1⟫_ℂ ∂both T p) =
      ⟪∫ y, v y ∂T p.2,∫ y, u y ∂T p.1⟫_ℂ := by
  simp only [both_apply,RCLike.inner_apply]
  rw [integral_prod_mul u (fun y => conj (v y)),integral_conj]

theorem reverse_edge (sr : R ∘ₘ ξ = ξ) (st : T ∘ₘ ξ = ξ)
    (rev : (ξ ⊗ₘ R).map Prod.swap = ξ ⊗ₘ T)
    : (transition ξ R)† = transition ξ T := by
  rw [transition, transition, dif_pos sr, dif_pos st,coupling_reverse]
  apply coupling_eq
  change (ξ ⊗ₘ R).map Prod.swap = (ξ ⊗ₘ T).map id
  rw [rev,Measure.map_id]

theorem square_inner (sr : R ∘ₘ ξ = ξ) (st : T ∘ₘ ξ = ξ)
    (inv : both T ∘ₘ (ξ ⊗ₘ R) = ξ ⊗ₘ R) (v u : Lp ℂ 2 ξ) :
    ⟪transition ξ R (transition ξ T v),transition ξ T u⟫_ℂ =
      ⟪transition ξ R v,u⟫_ℂ := by
  have a : MeasurePreserving Prod.fst (ξ ⊗ₘ R) ξ := ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have b : MeasurePreserving Prod.snd (ξ ⊗ₘ R) ξ :=
    ⟨measurable_snd,(Measure.snd_compProd _ _).trans sr⟩
  have hi : Integrable (fun z => ⟪v z.2,u z.1⟫_ℂ) (both T ∘ₘ (ξ ⊗ₘ R)) := by
    rw [inv]
    exact edge_integrable sr _ _
  rw [Measure.comp_eq_comp_const_apply] at hi
  rw [edge_inner sr,edge_inner sr]
  conv_rhs => rw [← inv,Measure.comp_eq_comp_const_apply,Kernel.integral_comp hi]
  apply integral_congr_ae
  filter_upwards [a.quasiMeasurePreserving.ae (transition_apply st u),
    b.quasiMeasurePreserving.ae (transition_apply st v)] with p hp hq
  rw [integrate_both]
  exact congrArg₂ (fun s t : ℂ => ⟪s,t⟫_ℂ) hq hp

end Dynamics.Joint.Support
