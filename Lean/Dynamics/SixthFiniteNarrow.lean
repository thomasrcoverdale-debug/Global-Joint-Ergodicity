import Dynamics.SixthLattice

/-! # A fixed finite set of translations into the narrow strip
The strip image lies in a finite product of real coordinate spaces.
Open balls centred at actual lattice images cover the closed unit ball. -/
noncomputable section
open scoped Classical
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip

theorem finite_narrow {J : Type} [Fintype J] (c : Coordinates J) :
    ∃ F : Finset (Grid c), ∀ v : Grid c, (∀ j, ‖stripMap (c.θ j) (v.toAdd j)‖ ≤ 1) →
      ∃ u ∈ F, ∀ j, ‖stripMap (c.θ j) (v.toAdd j - u.toAdd j)‖ < 1/4 := by
  let φ : Grid c → ∀ j, c.I j → ℝ := fun v j => stripMap (c.θ j) (v.toAdd j)
  have hp : 0 < (1:ℝ)/4 := by norm_num
  let U := fun v => Metric.ball (φ v) (1/4)
  have cover : Metric.closedBall (0 : ∀ j, c.I j → ℝ) 1 ⊆ ⋃ v, U v := by
    intro x _
    choose u hu using fun j => Metric.denseRange_iff.mp (c.dense j) (x j) _ hp
    refine Set.mem_iUnion.mpr ⟨Multiplicative.ofAdd u,Metric.mem_ball.mpr ?_⟩
    rw [dist_eq_norm,pi_norm_lt_iff hp]
    intro j
    exact (dist_eq_norm _ _).symm.trans_lt (hu j)
  obtain ⟨F,hF⟩ := (isCompact_closedBall _ _).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) cover
  refine ⟨F,fun v hv => ?_⟩
  have h : φ v ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact hv
  obtain ⟨u,hu,he⟩ := Set.mem_iUnion₂.mp (hF h)
  refine ⟨u,hu,fun j => ?_⟩
  have eq := Metric.mem_ball.mp he
  rw [dist_eq_norm,pi_norm_lt_iff hp] at eq
  rw [map_sub]
  exact eq j

end Dynamics.JointRotation
