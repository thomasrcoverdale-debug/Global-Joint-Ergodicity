import Dynamics.EightCellsKernel
import Dynamics.EightCellsReturn
import Dynamics.EightCellsJoin
import Dynamics.EightFamiliesPowerComponents

/-! # From finite invariant partitions to the conditional return powers

Each map has a positive return time on each positive joint cell. The
period can vary with the map and the cell. The input partitions and
the permutation identities are only required modulo null sets. -/
open MeasureTheory MeasurableSpace ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Cells
open Sequences
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1900

variable {X ι : Type} [MeasurableSpace X] [StandardBorelSpace X]
  {ν : Measure X} [IsProbabilityMeasure ν] {U : ι → Equiv.Perm X}

theorem return_powers {k : ℕ} (hu : ∀ i, Pres ν (U i))
    (c : X → Fin k) (σ : ι → Equiv.Perm (Fin k))
    (hc : Measurable c) (hp : ∀ a, 0 < ν (c ⁻¹' {a}))
    (perm : ∀ i, ∀ᵐ x ∂ν, c (U i x) = σ i (c x))
    (inv : ∀ i (s : Set X), MeasurableSet s → (U i ⁻¹' s =ᵐ[ν] s) →
      ∃ d : Set (Fin k), s =ᵐ[ν] c ⁻¹' d) :
    ∃ m, ReturnPowers m ν U := by
  refine ⟨MeasurableSpace.comap c ⊤, hc.comap_le, ?_⟩
  filter_upwards [cell_kernel hc hp] with x hx i
  rw [hx]
  exact return_ergodic hc hp (hu i) (σ i) (perm i)
    (fun s hs eq => inv i s hs (EventuallyEq.of_eq eq)) (c x)

theorem return_powers_of_finite [Fintype ι] (hu : ∀ i, Pres ν (U i))
    (co : ∀ i j, Commute (U i) (U j)) (h : ∀ i, FiniteInvariant ν (U i)) :
    ∃ m, ReturnPowers m ν U := by
  obtain ⟨k,c,σ,hc,hp,perm,inv⟩ := joint_cells hu co h
  exact return_powers hu c σ hc hp perm inv

end Dynamics.JointRotation.Cells
