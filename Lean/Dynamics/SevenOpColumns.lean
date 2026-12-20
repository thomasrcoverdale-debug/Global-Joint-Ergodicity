import Dynamics.SevenOpBound

/-! # The pair of independent column draws at a fixed global -/

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Counted
open Dynamics.Joint.Support Dynamics.JointRotation.Join
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2200

variable {U Q R : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace R] [StandardBorelSpace Q] [Nonempty Q]
  {x y : Q → U} {C : Q → R} (η : Measure Q) [IsProbabilityMeasure η] (u : Q → U)
  (mx : Measurable x) (my : Measurable y) (mC : Measurable C)

def columns (mx : Measurable x) (my : Measurable y) (_mC : Measurable C) : Kernel Q (R × R) :=
  (((cells η u).map C).comap x mx) ×ₖ (((cells η u).map C).comap y my)

instance columns.markov : IsMarkovKernel (columns η u mx my mC) := by
  haveI := Kernel.IsMarkovKernel.map (cells η u) mC
  unfold columns
  infer_instance

theorem columns_apply (p : Q) : columns η u mx my mC p =
    ((cells η u (x p)).map C).prod ((cells η u (y p)).map C) := by
  rw [columns,Kernel.prod_apply,Kernel.comap_apply,Kernel.comap_apply,
    Kernel.map_apply _ mC,Kernel.map_apply _ mC]

end Dynamics.Joint.Strip.Labels.Counted
