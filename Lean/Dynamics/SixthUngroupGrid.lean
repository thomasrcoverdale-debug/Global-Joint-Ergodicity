import Dynamics.SixthUngroupBlocks

/-! # The nine observations of a singleton square
The five singleton and outer axes retain their underlying state and
tuple types. Only the doubly grouped bottom-right corner needs packed
coordinates. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1300000

variable {I : Type} {S : Scheme} {D : Layout S I}

section Coordinates
set_option linter.unusedVariables false

abbrev grid_i (a : Axis D) (B : Obj D) (i j : D.support) (t : Others i) (l : Others j) :=
  a.meet B 0 t.val j
abbrev grid_j (a : Axis D) (B : Obj D) (i j : D.support) (t : Others i) (l : Others j) :=
  others t ∘ others i ∘ alongCol B 0 j
abbrev grid_c (a : Axis D) (B : Obj D) (i j : D.support) (t : Others i) (l : Others j) :=
  a.meet B 0 i l.val
abbrev grid_d (a : Axis D) (B : Obj D) (i j : D.support) (t : Others i) (l : Others j) :=
  others l ∘ others j ∘ a.alongRow B 0 i
abbrev grid_x (a : Axis D) (B : Obj D) (i j : D.support) (t : Others i) (l : Others j) :=
  a.meet B 0 t.val l.val
abbrev grid_y (a : Axis D) (B : Obj D) (i j : D.support) (t : Others i) (l : Others j) :=
  others l ∘ others j ∘ a.alongRow B 0 t.val
abbrev grid_z (a : Axis D) (B : Obj D) (i j : D.support) (t : Others i) (l : Others j) :=
  others t ∘ others i ∘ alongCol B 0 l.val
abbrev grid_t (a : Axis D) (B : Obj D) (i j : D.support) (t : Others i) (l : Others j) :=
  a.packed B 0 (remainder t) (remainder l)
abbrev grid_corner (a : Axis D) (B : Obj D) (i j : D.support) (t : Others i) (l : Others j) :=
  a.meet B 0 i j

end Coordinates

variable (a : Axis D) (B : Obj D) (i j : D.support) (t : Others i) (l : Others j)

theorem grid_meet_meas : Measurable (a.meet B 0 i j) :=
  (B.val.base.preserve (a.first 0 i)).measurable.comp
    (B.val.base.preserve (D.last 1 j)).measurable

theorem grid_col_meas : Measurable (alongCol B 0 j) :=
  (slots_meas B 0).comp (B.val.base.preserve (D.last 1 j)).measurable

theorem grid_row_meas : Measurable (a.alongRow B 0 i) :=
  (slots_meas B 0).comp (B.val.base.preserve (a.first 1 i)).measurable

theorem grid :
    Measurable (a.grid_i B i j t l) ∧ Measurable (a.grid_j B i j t l) ∧
    Measurable (a.grid_c B i j t l) ∧ Measurable (a.grid_d B i j t l) ∧
    Measurable (a.grid_x B i j t l) ∧ Measurable (a.grid_y B i j t l) ∧
    Measurable (a.grid_z B i j t l) ∧ Measurable (a.grid_t B i j t l) ∧
    Measurable (a.grid_corner B i j t l) ∧
    obs (a.grid_i B i j t l) = a.entry B 0 {t.val.val} {j.val} ∧
    obs (a.grid_j B i j t l) = a.entry B 0 (remainder t) {j.val} ∧
    obs (a.grid_c B i j t l) = a.entry B 0 {i.val} {l.val.val} ∧
    obs (a.grid_d B i j t l) = a.entry B 0 {i.val} (remainder l) ∧
    obs (a.grid_x B i j t l) = a.entry B 0 {t.val.val} {l.val.val} ∧
    obs (a.grid_y B i j t l) = a.entry B 0 {t.val.val} (remainder l) ∧
    obs (a.grid_z B i j t l) = a.entry B 0 (remainder t) {l.val.val} ∧
    obs (a.grid_t B i j t l) = a.entry B 0 (remainder t) (remainder l) ∧
    obs (a.grid_corner B i j t l) = a.entry B 0 {i.val} {j.val} := by
  have mc (k : D.support) := (others_meas t).comp ((others_meas i).comp (grid_col_meas B k))
  have mr (k : D.support) := (others_meas l).comp ((others_meas j).comp (a.grid_row_meas B k))
  exact ⟨a.grid_meet_meas B t.val j,mc j,a.grid_meet_meas B i l.val,mr i,
    a.grid_meet_meas B t.val l.val,mr t.val,mc l.val,a.packed_meas B 0 _ _,
    a.grid_meet_meas B i j,a.meet_obs B t.val j,a.colBlock_obs B i j t,
    a.meet_obs B i l.val,a.rowBlock_obs B i j l,a.meet_obs B t.val l.val,
    a.rowBlock_obs B t.val j l,a.colBlock_obs B i l.val t,a.packed_obs B 0 _ _,
    a.meet_obs B i j⟩

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
