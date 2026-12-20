import Dynamics.FifthSquareCanonical
import Dynamics.FifthJointCells
import Dynamics.FifthMeanSuffix
import Dynamics.FifthKernelCode
import Dynamics.FifthCoded

/-! # Disintegrated regression on the enlarged level
The regression for a single original input block descends to a joint
law of the enlarged slots on a single conull set of global values.
-/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation.Inverse Saturation.Inverse.Ordered
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1536

theorem descend_stable {Ω X Y Z K : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace K]
    [StandardBorelSpace X] [Nonempty X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → K} {x : K → X} {y : K → Y} {e : Y → Z}
    (hg : Measurable g) (hx : Measurable x) (hy : Measurable y) (he : Measurable e)
    (h : Stable μ (obs (x ∘ g)) (obs (y ∘ g)) (obs (e ∘ y ∘ g))) :
    Stable (μ.map g) (obs x) (obs y) (obs (e ∘ y)) := by
  haveI := isProbabilityMeasure_map (μ := μ) hg.aemeasurable
  have y' : Measurable[obs (y ∘ g)] (y ∘ g) := Measurable.of_comap_le le_rfl
  have H := h.given (hy.comp hg).comap_le (hx.comp hg) (he.comp y')
  have pair := H.pair_map (hy.comp hg).comap_le y' (hx.comp hg) he (ae_of_all _ fun _ => rfl)
  let L := (μ.map fun w => (e (y (g w)),x (g w))).condKernel
  have law : (μ.map g).map (fun z => (y z,x z)) = (μ.map g).map y ⊗ₘ L.comap e he := by
    rw [Measure.map_map (hy.prodMk hx) hg,Measure.map_map hy hg]
    exact pair
  exact (given_of_pair hy hx he law).stable hy.comap_le hx

theorem events_on_global {Ω I Y K : Type} [Fintype I] {H : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] [MeasurableSpace K] [StandardBorelSpace K]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → I → Y} {x : Y → K} (hm : H ≤ m) (hg : Measurable g) (hx : Measurable x)
    (reg : ∀ i, Stable μ (obs (fun w j => x (g w j)))
      (H ⊔ obs (fun w => g w i)) (H ⊔ obs (fun w => x (g w i)))) :
    ∀ᵐ w ∂μ, SlotEvents ⟨(condExpKernel μ H w).map g,isProbabilityMeasure_map hg.aemeasurable⟩ x := by
  haveI : Nonempty Ω := Measure.nonempty_of_neZero μ
  let v := fun (y : I → Y) (j : I) => x (y j)
  have mv : Measurable v := measurable_pi_lambda _ fun j => hx.comp (measurable_pi_apply j)
  haveI : Nonempty (I → K) := (Measure.nonempty_of_neZero μ).map (v ∘ g)
  apply ae_all_iff.mpr
  intro i
  have h : ∀ᵐ w ∂μ, Stable (condExpKernel μ H w) (obs (v ∘ g))
      (obs (fun w => g w i)) (obs (fun w => x (g w i))) := by
    apply Axis.condition_field (μ := μ) (P := fun ν => Stable ν (obs (v ∘ g))
      (obs (fun w => g w i)) (obs (fun w => x (g w i)))) hm
    intro Q mQ q hq eq
    apply Stable.on_cells hq (mv.comp hg) ((measurable_pi_apply i).comp hg) hx
    rw [eq]
    exact reg i
  filter_upwards [h] with w hw
  exact descend_stable hg mv (measurable_pi_apply i) hx hw

theorem separated_test {Ω : Type} {S H : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hs : S ≤ H) (hh : H ≤ m) {f : Ω → ℝ}
    (h : AEStronglyMeasurable[S] (μ[f|H]) μ) :
    μ[f|H] =ᵐ[μ] μ[f|S] :=
  (condExp_of_aestronglyMeasurable' (hs.trans hh) h integrable_condExp).symm.trans
    (condExp_condExp_of_le hs hh)

end Dynamics.JointRotation.Join
