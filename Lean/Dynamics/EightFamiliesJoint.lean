import Dynamics.EightFamiliesPreserve
import Dynamics.EightFamiliesOuter
import Dynamics.EightCellsPowers

/-! # Families I–III on the joint components

The ordinary theorem uses finite individual invariant partitions on
almost all conditional laws given the invariant field of the joint
action. The weighted application below assumes that condition on the
Cartesian square. The latter is a separate hypothesis. -/
open MeasureTheory MeasurableSpace ProbabilityTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2200

variable {ι X : Type} [Fintype ι] {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X}
    {a : ι → ℕ → ℤ} {f : ι → X → ℂ}

/-- Include the ambient field to handle an empty index set as well. -/
def jointField (U : ι → Equiv.Perm X) : MeasurableSpace X :=
  m₀ ⊓ ⨅ i, invariants (U i)

/-- Partitions and their sizes may depend both on the point and on the slot.
Only generation and invariance modulo the conditional null sets are required. -/
def JointFinite (μ : Measure X) [IsProbabilityMeasure μ] (U : ι → Equiv.Perm X) : Prop :=
  ∀ᵐ x ∂μ, ∀ i, Cells.FiniteInvariant (condExpKernel μ (jointField U) x) (U i)

theorem finite_partitions_limit (h : Fourier a) (hu : ∀ i, Pres μ (U i))
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, BM (f i)) (hm : m ≤ m₀)
    (sub : ∀ i, m ≤ invariants (U i))
    (hp : ∀ᵐ x ∂μ, ∀ i, Cells.FiniteInvariant (condExpKernel μ m x) (U i)) :
    InvariantLimit a μ U f := by
  refine joint_components_limit h hu co hf hm ?_
  filter_upwards [law_pres hu hm sub,hp] with x hx hx'
  exact ⟨hx,Cells.return_powers_of_finite hx co hx'⟩

theorem finite_components (h : Fourier a) (hu : ∀ i, Pres μ (U i))
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, BM (f i)) (hp : JointFinite μ U) :
    InvariantLimit a μ U f :=
  finite_partitions_limit h hu co hf (m := jointField U) inf_le_left
    (fun i => inf_le_right.trans (iInf_le _ i)) hp

theorem finite_square (h : Fourier a) (hu : ∀ i, Pres μ (U i))
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, BM (f i))
    (hs : JointFinite (μ.prod μ) (Square.diag U)) :
    Weighted a μ U f (fun i => μ[f i|individualField μ (U i)]) ∧
    (∀ i, ZeroU2 μ (U i) (f i) → Vanishes a μ U f) := by
  have co' (i j) : Commute (Square.diag U i) (Square.diag U j) := by
    have e : U i * U j = U j * U i := co i j
    exact congrArg (fun T : Equiv.Perm X => (T.prodCongr T : Equiv.Perm _)) e
  have w := squareWeighted (a := a) hu (fun _ hF => finite_components h
    (fun i => Square.pres (hu i)) co' hF hs) f hf
  exact ⟨w,zeroU2_of_reduction hu hf w⟩

theorem three_families_joint {s : ℕ} {a : Fin s → ℕ → ℤ} {U : Fin s → Equiv.Perm X}
    {f : Fin s → X → ℂ} (h : FamilyRotationTests) (ha : Family a)
    (hu : ∀ i, Pres μ (U i)) (co : ∀ i j, Commute (U i) (U j))
    (hf : ∀ i, BM (f i)) (hp : JointFinite μ U) : InvariantLimit a μ U f :=
  finite_components (cyclic_necessary (h s a ha)) hu co hf hp

theorem three_families_square {s : ℕ} {a : Fin s → ℕ → ℤ} {U : Fin s → Equiv.Perm X}
    {f : Fin s → X → ℂ} (h : FamilyRotationTests) (ha : Family a)
    (hu : ∀ i, Pres μ (U i)) (co : ∀ i j, Commute (U i) (U j))
    (hf : ∀ i, BM (f i)) (hs : JointFinite (μ.prod μ) (Square.diag U)) :
    Weighted a μ U f (fun i => μ[f i|individualField μ (U i)]) ∧
    (∀ i, ZeroU2 μ (U i) (f i) → Vanishes a μ U f) :=
  finite_square (cyclic_necessary (h s a ha)) hu co hf hs

end Dynamics.JointRotation.Sequences
