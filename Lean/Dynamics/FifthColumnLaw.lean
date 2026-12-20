import Dynamics.FifthColumnKernel

/-! # The two conditional laws of (11)
The full column parameter is observed by any standard Borel code d.
The left conditioning field includes the common column label once.
The right kernels condition on the corresponding restriction of that
label and the parameter at the shared cell. -/
open MeasureTheory ProbabilityTheory Filter
open Dynamics.JointRotation.Plane.Shared
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 1536
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (X : Obj D) (n : ℕ) (c : I) (J : Finset I)

def detail (full : Bool) :=
  if full then a.slice X (n+1) c else a.rowP X n c

theorem detail_bounds (full : Bool) :
    a.rowP X n c ≤ a.detail X n c full ∧ a.detail X n c full ≤ a.slice X (n+1) c := by
  have h : a.rowP X n c ≤ a.slice X (n+1) c := MeasurableSpace.comap_mono (X.val.base.L _).sub
  cases full
  · exact ⟨le_rfl,h⟩
  · exact ⟨h,le_rfl⟩

def localInfo :=
  X.val.label (n+1) ⊔ (X.val.base.L n).H.comap (a.row X n c)

theorem localInfo_le :
    a.localInfo X n c ≤ (X.val.base.L (n+1)).m :=
  sup_le (X.val.sub _) ((MeasurableSpace.comap_mono (X.val.base.L n).sub).trans
    (X.val.base.preserve (a.first n c)).measurable.comap_le)

theorem restrict_local (j : I) :
    (a.localInfo X n c).comap (X.val.base.face (D.last (n+1) j)) =
      commonLabel X n ⊔ a.meetP X n c j := by
  unfold localInfo commonLabel meetP meet
  rw [MeasurableSpace.comap_sup,MeasurableSpace.comap_comp,beta_eq X n j]

/-- Disintegration first over the row, then over the single common
column label. The row may be reduced to its parameter. -/
theorem column_law (h : Rich D X) (closed : a.ClosedTests) (ok : Legal D ∅ c)
    (hj : J ⊂ D.support) (full : Bool) {W : Type} [MeasurableSpace W] [StandardBorelSpace W]
    (d : (X.val.base.L (n+1)).X → W) (hd : Measurable[(X.val.base.L (n+1)).H] d) :
    (∀ j, Stable (X.val.base.L (n+2)).μ (commonLabel X n) (a.detail X n c full)
        ((X.val.label n).comap (a.meet X n c j))) ∧
    ∀ᵐ x ∂(X.val.base.L (n+2)).μ,
      (condExpKernel (X.val.base.L (n+2)).μ
        (commonLabel X n ⊔ a.detail X n c full) x).map
          (fun z (j : J) => d (X.val.base.face (D.last (n+1) j) z)) =
      Measure.pi (fun j : J =>
        (condExpKernel (X.val.base.L (n+1)).μ (a.localInfo X n c)
          (X.val.base.face (D.last (n+1) j) x)).map d) := by
  have rm : a.slice X (n+1) c ≤ (X.val.base.L (n+2)).m :=
    (X.val.base.preserve (a.first (n+1) c)).measurable.comap_le
  have bm : commonLabel X n ≤ (X.val.base.L (n+2)).m :=
    (X.property.restrictLabel (D.last (n+1) D.reference)).trans
      ((X.property.included _).trans (X.val.base.L _).sub)
  obtain ⟨pr,rs⟩ := a.detail_bounds X n c full
  have le (j) := (a.meetP_row X n c j).trans pr
  constructor
  · intro j
    exact (a.beta_given_row X n c j h closed ok).trim rm rs
      ((MeasurableSpace.comap_mono (X.property.included n)).trans (le j)) le_rfl
  · let L : Level := {X.val.base.L (n+2) with
        H := commonLabel X n ⊔ a.detail X n c full, sub := sup_le bm (rs.trans rm)}
    let Y : Level := {X.val.base.L (n+1) with
        H := a.localInfo X n c, sub := a.localInfo_le X n c}
    letI : StandardBorelSpace L.X := (inferInstance : StandardBorelSpace (X.val.base.L (n+2)).X)
    letI : StandardBorelSpace Y.X := (inferInstance : StandardBorelSpace (X.val.base.L (n+1)).X)
    let p := fun j : J => X.val.base.face (D.last (n+1) j)
    have law := (a.selected_columns X n c J h closed ok hj).row_trim (sup_le bm rm)
      (sup_le_sup (le_refl (commonLabel X n)) rs) (fun j => sup_le_sup le_rfl (le j))
    apply Relative.ProductLaw.to_imageKernel L Y d
      (hd.mono (X.val.base.L (n+1)).sub le_rfl) p
      (fun j => X.val.base.preserve (D.last (n+1) j))
    have eq : (fun j => Y.H.comap (p j)) =
        (fun j : J => commonLabel X n ⊔ a.meetP X n c j) :=
      funext fun j => a.restrict_local X n c j
    rw [eq]
    intro F hm hb
    apply law F _ hb
    intro j
    apply (hm j).mono
    change MeasurableSpace.comap (d ∘ p j) inferInstance ≤ colP X n j
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hd.comap_le

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
