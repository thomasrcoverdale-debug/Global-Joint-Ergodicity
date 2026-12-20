import Dynamics.SixthLatticeIndependent

/-! # Pullback along layouts and removal of sampling truncations

Only convergence of the error for each fixed event is used.
The reindexing map may be any map tending to infinity. -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Strip
open Dynamics.JointRotation
variable {X Y J : Type} [Fintype J]

theorem FixedRelation.pullback {q : ℕ → X → ℝ} {ρ : ℕ → Y → ℝ}
    {time : X → J → ℤ} (h : FixedRelation time q) (law : ∀ n, prob (ρ n))
    (π : Y → X) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (trunc : ∀ E, Tendsto (fun n => mass (q n) E - mass (ρ (φ n)) (π ⁻¹' E)) atTop (𝓝 0)) :
    FixedRelation (time ∘ π) ρ := by
  obtain ⟨N,g,indep,lifts,inf,null,lim⟩ := h
  refine ⟨N,g,indep,lifts,inf,null,?_⟩
  let E := roundedEvent time N g
  let r := fun n => mass (ρ n) (π ⁻¹' E)
  change 0 < limsup r atTop
  have br (n) : r n ∈ Set.Icc (0:ℝ) 1 := (weighted (law n)
    (u := (π ⁻¹' E).indicator fun _ => (1:ℝ))
    (fun x => by by_cases hx : x ∈ π ⁻¹' E <;> simp [hx])).2
  have pos : Positive r := by
    apply Classical.byContradiction
    intro hn
    have conv : Tendsto (fun n => mass (q n) E) atTop (𝓝 0) := by
      have small := (not_positive hn fun n => (br n).1).comp hφ
      simpa [Function.comp_def,r] using (trunc E).add small
    exact lim.ne (conv.limsup_eq.symm)
  obtain ⟨δ,hδ,fr⟩ := pos
  exact hδ.trans_le (le_limsup_of_frequently_le fr
    ⟨1,eventually_map.mpr (Eventually.of_forall fun n => (br n).2)⟩)

end Dynamics.Joint.Strip
