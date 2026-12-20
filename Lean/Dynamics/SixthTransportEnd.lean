import Dynamics.SixthTransportOccurrence
import Dynamics.SixthSignalRich
import Dynamics.FifthEndpoint

/-! # The selected names now suffice on an arbitrary rich extension -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1536
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
namespace Obstruction
variable {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)
variable [Nonempty (B.val.base.L 0).X] {f : Slots ι → Model U o.R → ℂ}

theorem Marked.rich_return (extn : Nonempty (Map A.raw B.val))
    (h : o.Marked o.index f) (sat : Rich A.layout B)
    (gen : A.gen = modelTime U o.R o.index) :
    ∃ d, FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d ∧
      ((∀ᵐ z ∂(B.val.base.L 1).μ, OccursOver A B d z) → SelectedReturn A B d) := by
  obtain ⟨d,r,hd,hr,hdx⟩ := exists_readable A B extn gen
  exact ⟨d,hd,fun occ => h.projected_at_base A B extn hd hr hdx (rich_responses A B sat hd)
    (names_over_of_occurrence A B hd occ)⟩

theorem SaturatedStage.transport (stage : o.SaturatedStage) :
    ∃ (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout)
      (_ : Nonempty (B.val.base.L 0).X) (f : Slots ι → Model U o.R → ℂ)
      (d : (B.val.base.L 0).X → ℕ → Bool),
      A.ref = o.i ∧ A.chosen = o.index ∧ A.gen = modelTime U o.R o.index ∧
      Nonempty (Map A.raw B.val) ∧ Rich A.layout B ∧ o.Marked o.index f ∧
      CodedFamily A B f ∧ FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d ∧
      ((∀ᵐ z ∂(B.val.base.L 1).μ, OccursOver A B d z) → SelectedReturn A B d) := by
  obtain ⟨A,B,f,ref,chosen,gen,extn,sat,_,_,h,_,code,_⟩ := stage
  haveI : Nonempty (B.val.base.L 0).X :=
    ⟨(ae_of_all (B.val.base.L 0).μ fun _ => trivial).exists.choose⟩
  obtain ⟨d,hd,out⟩ := h.rich_return A B extn sat gen
  exact ⟨A,B,inferInstance,f,d,ref,chosen,gen,extn,sat,h,code,hd,out⟩

end Obstruction
end Dynamics.JointRotation.Join
