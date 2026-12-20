import Dynamics.SixthSignalReal
import Dynamics.SixthDiagonalBlocks

/-! # A pair of actual level-one samples conditioned on one cell -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1536
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i : D.support)
  [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]
  {u : (B.val.base.L 0).X → ℕ → Bool}

abbrev lower (u : (B.val.base.L 0).X → ℕ → Bool) : (B.val.base.L 1).X → ℕ → Bool :=
  u ∘ (fun z => slots B 0 z i)

theorem redraw (sat : Rich D B) (closed : a.ClosedTests) (ok : Legal D ∅ i)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (P : Measure (D.support → (B.val.base.L 0).X) →
      Measure (D.support → (B.val.base.L 0).X) → Measure (B.val.base.L 0).X → Prop)
    (hP : ∀ᵐ x ∂(B.val.base.L 2).μ, P (a.atRow B i x) (atCol B i x) (a.atCorner B i i x)) :
    ∀ᵐ t ∂(B.val.base.L 0).μ.map u,
      ∀ᵐ p ∂cells (B.val.base.L 1).μ (lower B i u) t,
      ∀ᵐ q ∂cells (B.val.base.L 1).μ (lower B i u) t,
        P (joint B 0 p) (joint B 0 q) (cells (B.val.base.L 0).μ u t) := by
  obtain ⟨d,hd⟩ := exists_factorCode (B.val.base.L 1).μ (B.val.base.L 1).sub
  have hm : ∀ᵐ w ∂(B.val.base.L 1).μ, (cells (B.val.base.L 1).μ d (d w)).map (slots B 0)
      = joint B 0 w := by
    filter_upwards [hd.cells_eq] with w hw
    rw [hw,joint_map]
  have hm' : ∀ᵐ w ∂(B.val.base.L 0).μ, cells (B.val.base.L 0).μ u (u w)
      = (B.val.base.L 0).posterior w := hu.cells_eq
  have hp : MeasurePreserving (a.row B 1 i) (B.val.base.L 2).μ (B.val.base.L 1).μ :=
    B.val.base.preserve _
  have hq : MeasurePreserving (diagColumn B i) (B.val.base.L 2).μ (B.val.base.L 1).μ :=
    B.val.base.preserve _
  have hi := B.val.base.preserve (D.last 0 i)
  have same := (a.diagonal_cell B i).trans (a.diagonal_face B i).symm
  have hs : Stable (B.val.base.L 2).μ (colP B 0 i) (a.rowP B 0 i)
      ((B.val.base.L 0).H.comap (B.val.base.face (D.last 0 i) ∘ diagColumn B i)) := by
    rw [a.diagonal_face]
    exact a.cell_independence B 0 i i sat closed ok
  have draws := realised_draws hp hq hi (B.property.restrictParam (D.last 0 i)) same hs hd hu
    ((hp.quasiMeasurePreserving.ae hm).and ((hq.quasiMeasurePreserving.ae hm).and
      (((hi.comp hq).quasiMeasurePreserving.ae hm').and hP)))
  have mu := hu.measurable.mono hu.le le_rfl
  have mix : (B.val.base.L 1).μ = cells (B.val.base.L 1).μ (lower B i u) ∘ₘ
      (B.val.base.L 0).μ.map u := by
    have h := cells.mixture (η := (B.val.base.L 1).μ) (mu.comp hi.measurable)
    rw [← Measure.map_map mu hi.measurable,hi.map_eq] at h
    exact h
  filter_upwards [draws,fibre_transfer mix hm] with t ht h
  filter_upwards [ht,h] with p hap ep
  filter_upwards [hap,h] with q haq eq
  obtain ⟨x,rfl,r,c,er,ec,ez,g⟩ := haq
  rw [← ep,← eq,← r,← c,er,ec]
  erw [ez]
  rw [a.diagonal_face]
  exact g

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
