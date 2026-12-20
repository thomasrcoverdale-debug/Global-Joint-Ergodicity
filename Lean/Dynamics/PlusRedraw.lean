import Dynamics.SixthDichotomyMixed

/-! # Mixed conditional draws retaining a test of the column parameter
An extended real test measurable on the upper parameter field is encoded
by the same countable code as its conditional joint law. The concluding
predicate still requires no measurability on spaces of laws. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared MeasurableSpace
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1536
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i j : D.support)
  [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]
  {u : (B.val.base.L 0).X → ℕ → Bool}

theorem mixed_redraw_test (sat : Rich D B) (closed : a.ClosedTests) (ok : Legal D ∅ j)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (g : (B.val.base.L 1).X → ENNReal) (mg : Measurable[(B.val.base.L 1).H] g)
    (P : Measure (D.support → (B.val.base.L 0).X) →
      Measure (D.support → (B.val.base.L 0).X) → Measure (B.val.base.L 0).X → ENNReal → Prop)
    (hP : ∀ᵐ x ∂(B.val.base.L 2).μ, P (a.atRow B j x) (atCol B i x) (a.atCorner B j i x)
      (g (diagColumn B i x))) :
    ∀ᵐ t ∂(B.val.base.L 0).μ.map u,
      ∀ᵐ p ∂cells (B.val.base.L 1).μ (lower B i u) t,
      ∀ᵐ q ∂cells (B.val.base.L 1).μ (lower B j u) t,
        P (joint B 0 p) (joint B 0 q) (cells (B.val.base.L 0).μ u t) (g q) := by
  obtain ⟨d,hd⟩ := exists_factorCode (B.val.base.L 1).μ (B.val.base.L 1).sub
  obtain ⟨e,_,read⟩ := hd.read_code ((measurable_mapNatBool ENNReal).comp mg)
  have test : ∀ᵐ x ∂(B.val.base.L 1).μ, mapNatBool ENNReal (g x) = e (d x) := read
  have hm : ∀ᵐ w ∂(B.val.base.L 1).μ, (cells (B.val.base.L 1).μ d (d w)).map (slots B 0)
      = joint B 0 w := by
    filter_upwards [hd.cells_eq] with w hw
    rw [hw,joint_map]
  have hm' : ∀ᵐ w ∂(B.val.base.L 0).μ, cells (B.val.base.L 0).μ u (u w)
      = (B.val.base.L 0).posterior w := hu.cells_eq
  have hp : MeasurePreserving (a.row B 1 j) (B.val.base.L 2).μ (B.val.base.L 1).μ :=
    B.val.base.preserve _
  have hq : MeasurePreserving (diagColumn B i) (B.val.base.L 2).μ (B.val.base.L 1).μ :=
    B.val.base.preserve _
  have hi := B.val.base.preserve (D.last 0 i)
  have hj := B.val.base.preserve (D.last 0 j)
  have face : B.val.base.face (D.last 0 j) ∘ diagColumn B i = a.meet B 0 j i := by
    unfold meet row diagColumn
    rw [a.firstZero]
  have same := (a.meet_eq B 0 j i).symm.trans face.symm
  have hs : Stable (B.val.base.L 2).μ (colP B 0 i) (a.rowP B 0 j)
      ((B.val.base.L 0).H.comap (B.val.base.face (D.last 0 j) ∘ diagColumn B i)) := by
    rw [face]
    exact a.cell_independence B 0 j i sat closed ok
  have draws := mixed_draws hp hq hi hj (B.property.restrictParam (D.last 0 i)) same hs hd hu
    ((hp.quasiMeasurePreserving.ae hm).and ((hq.quasiMeasurePreserving.ae (hm.and test)).and
      (((hj.comp hq).quasiMeasurePreserving.ae hm').and hP)))
  have mu := hu.measurable.mono hu.le le_rfl
  have mix : (B.val.base.L 1).μ = cells (B.val.base.L 1).μ (lower B i u) ∘ₘ
      (B.val.base.L 0).μ.map u := by
    have h := cells.mixture (η := (B.val.base.L 1).μ) (mu.comp hi.measurable)
    rw [← Measure.map_map mu hi.measurable,hi.map_eq] at h
    exact h
  have mix' : (B.val.base.L 1).μ = cells (B.val.base.L 1).μ (lower B j u) ∘ₘ
      (B.val.base.L 0).μ.map u := by
    have h := cells.mixture (η := (B.val.base.L 1).μ) (mu.comp hj.measurable)
    rw [← Measure.map_map mu hj.measurable,hj.map_eq] at h
    exact h
  filter_upwards [draws,fibre_transfer mix hm,fibre_transfer mix' (hm.and test)] with t ht h h'
  filter_upwards [ht,h] with p hap ep
  filter_upwards [hap,h'] with q haq ⟨eq,eg⟩
  obtain ⟨x,rfl,r,c,er,⟨ec,ex⟩,ez,h⟩ := haq
  have same_test : g q = g (diagColumn B i x) := by
    apply injective_mapNatBool ENNReal
    rw [eg,ex,c]
  rw [← ep,← eq,← r,← c,er,ec]
  erw [ez]
  rw [face,same_test]
  exact h

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
