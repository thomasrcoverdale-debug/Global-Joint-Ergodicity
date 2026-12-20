import Dynamics.SixthPacked

/-! # Pulling a fixed rounded relation back to doubled layouts -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Joint.Strip
variable {ι J : Type} [Fintype J] {ρ : ℕ → Times ι → ℝ}

theorem packed_relation (e : J ↪ Slots ι)
    (h : FixedRelation (fun t : Times (Slots ι) => fun j => t (e j)) (fun n => packed (ρ n))) :
    FixedRelation (readSlots e) (fun n => twice (ρ n)) := by
  obtain ⟨N,g,nonres,lifts,inf,null,lim⟩ := h
  refine ⟨N,g,nonres,lifts,inf,null,?_⟩
  simp_rw [packed_mass] at lim
  exact lim

end Dynamics.JointRotation.Join
