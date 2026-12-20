import Dynamics.SixthLocalNames

/-! # The local labels cover exact tuples on the original row fibres -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared LocalChart Profiles
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2100
set_option synthInstance.maxHeartbeats 180000

variable {I : Type} {S : Scheme} {D : Layout S I} (B : Obj D)
  [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]
  {u : (B.val.base.L 0).X → ℕ → Bool}
  {L : Index D.support → (B.val.base.L 0).X → ℂ}
  {F : Index D.support → Set (ℕ → Bool)}
  {E : Index D.support → Set (B.val.base.L 1).X}
  {W : D.support → Index D.support → Set (B.val.base.L 1).X}

theorem cover_local (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (h : labels B u L F E W) :
    ∀ᵐ p ∂(B.val.base.L 1).μ, ∀ j : D.support, ∀ χ, ExactProduct (joint B 0 p) χ →
      ∃ m : Option (Index D.support), LineEq (localCell B 0 j p) (χ j)
        (Profiles.withOne D.support L j m) := by
  have eq (j : D.support) : ∀ᵐ p ∂(B.val.base.L 1).μ,
      localCell B 0 j p = cells (B.val.base.L 0).μ u (lower B j u p) := by
    have hj := B.val.base.preserve (D.last 0 j)
    exact (hj.quasiMeasurePreserving.ae hu.cells_eq).mono fun _ e => e.symm
  filter_upwards [h.1.cover,ae_all_iff.mpr eq] with p hp he j χ hχ
  rw [he j]
  rcases hp χ hχ j with one | ⟨n,_,hn⟩
  · exact ⟨none,one⟩
  · exact ⟨some n,hn⟩

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
