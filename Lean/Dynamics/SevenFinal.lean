import Dynamics.SevenAssembly
import Dynamics.SevenGridActual

/-! # Theorems A, B and D for the original sampling laws

The conditional square is built on the saturated system. There is no
extra transport input in any of the three statements. For Theorem C
see Dynamics.Joint.Separation.theorem_C in LiftTheoremTest. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Join Diagonal Convergence Offset
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2200
namespace Join.Single
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric

theorem square_input (ι : Type) [Fintype ι] : SquareInput ι := by
  intro Y _ ν _ V r M o
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  intro A B _ _ sat d hd C mC _ i
  have card : 3 ≤ Fintype.card o.s := by simpa using o.minimal.2.1
  exact A.axis.grid_law B i sat A.closed (fun j => A.legal_empty j.property) card
    (fun _ _ => rfl) (fun _ _ => rfl) hd mC

theorem profile_transport (ι : Type) [Fintype ι] : ProfileTransport ι :=
  SquareInput.profile (square_input ι)

end Join.Single

theorem theorem_D (ι : Type) [Fintype ι] : TheoremD ι :=
  D_of_profiles (Single.profile_transport ι)

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

theorem theorem_A (hl : ∀ n, Law (ρ n)) : GlobalNorm ρ ↔ Cancels ρ :=
  A_of_D (theorem_D (Slots ι)) hl

theorem theorem_B (hl : ∀ n, Law (ρ n)) (ac : SubsequenceAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) : EssentialWeightedConclusion μ U ρ :=
  B_of_D (theorem_D (Slots ι)) hl ac he hi co

end Dynamics.JointRotation
