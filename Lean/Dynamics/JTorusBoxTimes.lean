import Dynamics.JTorusBoxCenters
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open Filter MeasureTheory Topology
open scoped BigOperators Classical Function
noncomputable section
namespace Dynamics.JointRotation

open Dynamics.Joint.Strip
variable {J ι G : Type} [Fintype J] [Fintype ι] [Group G] [Fintype G]

omit [Fintype J] [Fintype ι] in
/-- Every quotient label is witnessed by actual times, even when the
rounding tolerance is made arbitrarily small. -/
theorem small_strip_times (c : Coordinates J) (e : J ↪ ι ⊕ ι)
    (q : Grid c →* G) (sur : Function.Surjective q) (g : G) {δ : ℝ} (hd : 0 < δ) :
    ∃ n v, q v = g ∧ Narrow c e n v ∧
      ∀ j, ‖stripMap (c.θ j) (Multiplicative.toAdd v j)‖ < δ := by
  obtain ⟨u,rfl⟩ := sur g
  obtain ⟨v,hv,hδ⟩ := dense_quotient_error c q u 0
    (show 0 < min δ (1/4) from lt_min hd (by norm_num))
  simp only [Pi.zero_apply,sub_zero,lt_min_iff] at hδ
  let k j := c.d j + c.q j * (Multiplicative.toAdd v j).1
  let s := Function.extend e k (fun _ => 0)
  let n : PairTimes ι := (fun i => s (.inl i), fun i => s (.inr i))
  refine ⟨n,v,hv,⟨?_,fun j => (hδ j).2⟩,fun j => (hδ j).1⟩
  intro j
  calc
    _ = s (e j) := by unfold readSlots slot; cases e j <;> rfl
    _ = _ := e.injective.extend_apply _ _ _

