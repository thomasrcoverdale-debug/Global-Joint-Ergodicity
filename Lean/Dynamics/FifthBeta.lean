import Dynamics.FifthSaturationCell

/-! In (11), the common column label has its base-conditional law
even after the entire intersecting row is known. The row observation
may include its own global label. -/

open MeasureTheory Filter
open Dynamics.JointRotation.Plane.Shared
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
set_option maxHeartbeats 500000

variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (X : Obj D) (n : ℕ) (c j : I)

theorem beta_eq :
    (D.earlier (n+1)).read X.val =
      (X.val.label (n+1)).comap (X.val.base.face (D.last (n+1) j)) :=
  (X.property.common (n+1) j).symm

theorem base_le_beta :
    (X.val.label n).comap (a.meet X n c j) ≤ (D.earlier (n+1)).read X.val := by
  rw [beta_eq X n j, meet, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (X.property.restrictLabel (a.first n c))

/-- Pull the face law from the column to the whole square. -/
theorem cell_given_beta :
    Stable (X.val.base.L (n+2)).μ (a.meetFull X n c j)
      ((D.earlier (n+1)).read X.val) ((X.val.label n).comap (a.meet X n c j)) := by
  have hp := X.val.base.preserve (D.last (n+1) j)
  have hm := (X.val.base.preserve (a.first n c)).measurable.comap_le
  have hb := (MeasurableSpace.comap_mono (X.val.sub n)).trans hm
  have law := ProductLaw.pull (B := X.val.base.L (n+1)) hp
    (X.val.sub (n+1)) (fun _ : Unit => hm) (fun _ => hb)
    (X.property.face (a.first n c))
  have ht := plane_stable law (fun _ =>
    (MeasurableSpace.comap_mono hb).trans hp.measurable.comap_le) ()
  rw [beta_eq X n j, meetFull, meet, ← MeasurableSpace.comap_comp,
    ← MeasurableSpace.comap_comp]
  exact ht

/-- The common column label β is conditionally independent of the full
row over the base global. At n = 0 this gives the β marginal of (11). -/
theorem beta_given_row (h : Rich D X) (closed : a.ClosedTests) (ok : Legal D ∅ c) :
    Stable (X.val.base.L (n+2)).μ ((D.earlier (n+1)).read X.val)
      (a.slice X (n+1) c) ((X.val.label n).comap (a.meet X n c j)) := by
  have cm : colFull X n j ≤ (X.val.base.L (n+2)).m :=
    (X.val.base.preserve (D.last (n+1) j)).measurable.comap_le
  have rm : a.slice X (n+1) c ≤ (X.val.base.L (n+2)).m :=
    (X.val.base.preserve (a.first (n+1) c)).measurable.comap_le
  have vc : a.meetFull X n c j ≤ colFull X n j := by
    rw [meetFull,meet,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (X.val.base.preserve (a.first n c)).measurable.comap_le
  have vr : a.meetFull X n c j ≤ a.slice X (n+1) c := by
    rw [meetFull,a.meet_eq,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (X.val.base.preserve (D.last n j)).measurable.comap_le
  have uv : (X.val.label n).comap (a.meet X n c j) ≤ a.meetFull X n c j :=
    MeasurableSpace.comap_mono (X.val.sub n)
  have bc : (D.earlier (n+1)).read X.val ≤ colFull X n j := by
    rw [beta_eq X n j]
    exact MeasurableSpace.comap_mono (X.val.sub (n+1))
  have r₁ := (a.shared_cell X n c j h closed ok).reverse cm rm vc le_rfl
  have r₂ := (a.cell_given_beta X n c j).reverse (bc.trans cm) (vc.trans cm)
    (a.base_le_beta X n c j) le_rfl
  rw [sup_eq_right.mpr vr] at r₁
  rw [sup_eq_right.mpr uv] at r₂
  exact fun s hs => (r₁ s (bc s hs)).trans (r₂ s hs)

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
