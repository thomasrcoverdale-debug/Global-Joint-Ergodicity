import Dynamics.SixthDiagonalCodes

/-! # The diagonal crossing of the actual level-two square -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane.Shared
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1536
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i : D.support)
  {d : (B.val.base.L 1).X → ℕ → Bool} {u : (B.val.base.L 0).X → ℕ → Bool}

abbrev diagColumn := B.val.base.face (D.last 1 i)

theorem diagonal_face :
    B.val.base.face (D.last 0 i) ∘ diagColumn B i = a.meet B 0 i i := by
  unfold meet row diagColumn
  rw [a.firstZero]

theorem diagonal_cell :
    B.val.base.face (D.last 0 i) ∘ a.row B 1 i = a.meet B 0 i i :=
  (a.meet_eq B 0 i i).symm

theorem diagonal_preserves : MeasurePreserving (a.meet B 0 i i)
    (B.val.base.L 2).μ (B.val.base.L 0).μ :=
  (B.val.base.preserve (a.first 0 i)).comp (B.val.base.preserve (D.last 1 i))

/-- No pointwise standard Borel model of the subfields is needed.
Both codes are arbitrary presentations of the respective subfields. -/
theorem independent_diagonal
    (sat : Rich D B) (closed : a.ClosedTests) (ok : Legal D ∅ i)
    (hd : FactorCode (B.val.base.L 1).μ (B.val.base.L 1).H d)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u) :
    ∃ (k : Kernel (ℕ → Bool) (ℕ → Bool)) (_ : IsMarkovKernel k),
      (B.val.base.L 1).μ.map d = k ∘ₘ (B.val.base.L 0).μ.map u ∧
      ∀ good : (B.val.base.L 2).X → Prop, (∀ᵐ x ∂(B.val.base.L 2).μ, good x) →
        ∀ᵐ t ∂(B.val.base.L 0).μ.map u, ∀ᵐ p ∂k t, ∀ᵐ q ∂k t,
          ∃ x, u (a.meet B 0 i i x) = t ∧ d (a.row B 1 i x) = p ∧
            d (diagColumn B i x) = q ∧ good x := by
  have sq := a.cell_independence B 0 i i sat closed ok
  have hp : MeasurePreserving (a.row B 1 i) (B.val.base.L 2).μ (B.val.base.L 1).μ :=
    B.val.base.preserve _
  have hq : MeasurePreserving (diagColumn B i) (B.val.base.L 2).μ (B.val.base.L 1).μ :=
    B.val.base.preserve _
  have hi := B.val.base.preserve (D.last 0 i)
  have same := (a.diagonal_cell B i).trans (a.diagonal_face B i).symm
  have hr : (B.val.base.L 0).H.comap (B.val.base.face (D.last 0 i)) ≤ (B.val.base.L 1).H :=
    B.property.restrictParam (D.last 0 i)
  have hs : Stable (B.val.base.L 2).μ (colP B 0 i) (a.rowP B 0 i)
      ((B.val.base.L 0).H.comap (B.val.base.face (D.last 0 i) ∘ diagColumn B i)) := by
    rw [a.diagonal_face]
    exact sq
  obtain ⟨k,hk,mix,draw⟩ := paired_draws hp hq hi hr same hs hd hu
  refine ⟨k,hk,mix,fun good hg => ?_⟩
  specialize draw good hg
  simp only [← Function.comp_apply (f := B.val.base.face (D.last 0 i)) (g := diagColumn B i),
    a.diagonal_face] at draw
  exact draw

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
