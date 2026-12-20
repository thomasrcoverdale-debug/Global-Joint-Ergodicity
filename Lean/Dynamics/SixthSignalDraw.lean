import Dynamics.SixthDrawSystem
import Dynamics.SixthDichotomyMixed

/-! # The actual axis forms a system of conditional draws -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared LocalChart
set_option maxHeartbeats 1750000
set_option synthInstance.maxSize 1536
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D)
  [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]
  {u : (B.val.base.L 0).X → ℕ → Bool}

theorem draw_system (sat : Rich D B) (closed : a.ClosedTests)
    (ok : ∀ i : D.support, Legal D ∅ i) (card : 3 ≤ Fintype.card D.support)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u) :
    DrawSystem (B.val.base.L 1).μ ((B.val.base.L 0).μ.map u)
      (fun i => cells (B.val.base.L 1).μ (lower B i u))
      (cells (B.val.base.L 0).μ u) (joint B 0) (localCell B 0)
      (fun i => lower B i u) u := by
  have mu := hu.measurable.mono hu.le le_rfl
  have maps (i : D.support) : MeasurePreserving (lower B i u)
      (B.val.base.L 1).μ ((B.val.base.L 0).μ.map u) :=
    (show MeasurePreserving u (B.val.base.L 0).μ ((B.val.base.L 0).μ.map u) from
      ⟨mu,rfl⟩).comp (B.val.base.preserve (D.last 0 i))
  refine ⟨maps,mu,?_,cells.read mu,?_,?_,fun i j =>
    a.mixed_dichotomy B i j sat closed (ok i) (ok j) card hu⟩
  · intro i
    have h := cells.mixture (η := (B.val.base.L 1).μ) (maps i).measurable
    rwa [(maps i).map_eq] at h
  · intro i
    have h := cells.read (η := (B.val.base.L 1).μ) (maps i).measurable
    rwa [(maps i).map_eq] at h
  · intro i
    have hi := B.val.base.preserve (D.last 0 i)
    exact (hi.quasiMeasurePreserving.ae hu.cells_eq).mono fun _ h => h.symm

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
