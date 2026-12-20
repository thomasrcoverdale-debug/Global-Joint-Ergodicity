import Dynamics.SevenGrid
import Dynamics.SixthUngroupSquare

/-! # Concrete conditional square law on the saturated extension

Use the upper proper-family law at level one to obtain independent
column states. The row marginals come from the saturated empty roll.
-/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Profiles
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 1600

variable {I : Type} {S : Scheme} {D : Layout S I}
    (a : Axis D) (B : Obj D)

def columnStates (x : (B.val.base.L 2).X) (j : D.support) := alongCol B 0 j x

theorem columnStates_meas : Measurable (columnStates B) :=
  measurable_pi_lambda _ fun j =>
    (slots_meas B 0).comp (B.val.base.preserve (D.last 1 j)).measurable

theorem proper_columns (w : (B.val.base.L 2).X)
    (good : AllProper (joint B 1) (localCell B 1) w)
    (t : Finset D.support) (ht : t ≠ univ) :
    (((B.val.base.L 2).posterior w).map (columnStates B)).map (fun y i => y (i : t).val) =
      Measure.pi (fun j : t => atCol B j.val w) := by
  have r : MeasurePreserving (fun y => fun i : t => y i.val)
      (joint B 1 w) (Measure.pi (fun j : t => localCell B 1 j.val w)) :=
    ⟨measurable_pi_lambda _ fun i => measurable_pi_apply _,good.2 t ht⟩
  have post (j : t) : MeasurePreserving (slots B 0)
      (localCell B 1 j.val w) (atCol B j.val w) := slots_kernel B 0 _
  have mp := measurePreserving_pi (fun j : t => localCell B 1 j.val w)
    (fun j : t => atCol B j.val w) (f := fun _ => slots B 0) post
  rw [Measure.map_map (measurable_pi_lambda _ (fun i => measurable_pi_apply _))
    (columnStates_meas B)]
  exact (mp.comp (r.comp (slots_kernel B 1 w))).map_eq

theorem exact_grid (sat : Saturated D B) (closed : a.ClosedTests)
    (ok : ∀ i : D.support, Legal D ∅ i) (card : 3 ≤ Fintype.card D.support) :
    ∀ᵐ w ∂(B.val.base.L 2).μ,
      ExactGrid (fun i => a.atRow B i w) (fun j => atCol B j w) := by
  filter_upwards [joint_all B 1 (le_trans (by decide : 2 ≤ 3) card),
    ae_all_iff.mpr fun i : D.support => a.row_joint B 0 i sat closed (ok i),
    ae_all_iff.mpr fun j : D.support => col_joint B 0 j (ok j)] with w proper rows cols
  let σ := ((B.val.base.L 2).posterior w).map (columnStates B)
  haveI : IsProbabilityMeasure σ := isProbabilityMeasure_map (columnStates_meas B).aemeasurable
  have cm (j : D.support) : MeasurePreserving (fun y => y j) σ (atCol B j w) := by
    refine ⟨measurable_pi_apply _,?_⟩
    unfold σ
    rw [Measure.map_map (measurable_pi_apply _) (columnStates_meas B)]
    exact (cols j).map_eq
  have rm (i : D.support) : MeasurePreserving (fun y j => y j i) σ (a.atRow B i w) := by
    have m : Measurable (fun y : D.support → D.support → (B.val.base.L 0).X =>
        fun j => y j i) := measurable_pi_lambda _ fun j =>
      (measurable_pi_apply _).comp (measurable_pi_apply _)
    refine ⟨m,?_⟩
    unfold σ
    rw [Measure.map_map m (columnStates_meas B)]
    apply Eq.trans _ (rows i).map_eq
    apply congrArg (Measure.map · _)
    funext x j
    exact (a.meet_col B i j x).symm.trans (a.meet_row B i j x)
  intro f hf s hs
  exact exact_rows card cm rm (proper_columns B w proper) hf hs

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
