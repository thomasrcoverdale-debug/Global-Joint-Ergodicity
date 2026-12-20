import Dynamics.SixthDiagonalSample

/-! # Independent comparisons for arbitrary relations on the actual laws
No measurable coding of a relation on subspaces is required. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane.Shared
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1536
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i : D.support)
  {d : (B.val.base.L 1).X → ℕ → Bool}
  {ξ : Kernel (ℕ → Bool) (D.support → (B.val.base.L 0).X)}
  {η : D.support → Kernel (ℕ → Bool) (B.val.base.L 0).X}

theorem on_diagonal_draws
    (sat : Rich D B) (closed : a.ClosedTests) (ok : Legal D ∅ i)
    (hd : FactorCode (B.val.base.L 1).μ (B.val.base.L 1).H d)
    (hξ : ∀ᵐ w ∂(B.val.base.L 1).μ, ξ (d w) = joint B 0 w ∧
      ∀ j, η j (d w) = localCell B 0 j w)
    (P : Measure (D.support → (B.val.base.L 0).X) →
      Measure (D.support → (B.val.base.L 0).X) → Measure (B.val.base.L 0).X → Prop)
    (hP : ∀ᵐ x ∂(B.val.base.L 2).μ, P (joint B 0 (a.row B 1 i x))
      (joint B 0 (diagColumn B i x)) ((B.val.base.L 0).posterior (a.meet B 0 i i x))) :
    ∃ (ν : Measure (ℕ → Bool)) (k : Kernel (ℕ → Bool) (ℕ → Bool))
        (κ : Kernel (ℕ → Bool) (B.val.base.L 0).X)
        (_ : IsProbabilityMeasure ν) (_ : IsMarkovKernel k) (_ : IsMarkovKernel κ),
      (B.val.base.L 1).μ.map d = k ∘ₘ ν ∧
      (∀ᵐ t ∂ν, ∀ᵐ p ∂k t, η i p = κ t) ∧
      (∀ᵐ t ∂ν, ∀ᵐ p ∂k t, ∀ᵐ q ∂k t, P (ξ p) (ξ q) (κ t)) := by
  haveI : Nonempty (B.val.base.L 0).X :=
    ⟨(ae_of_all (B.val.base.L 0).μ fun _ => trivial).exists.choose⟩
  obtain ⟨u,hu⟩ := exists_factorCode (B.val.base.L 0).μ (B.val.base.L 0).sub
  haveI : IsProbabilityMeasure ((B.val.base.L 0).μ.map u) :=
    isProbabilityMeasure_map (hu.measurable.mono hu.le le_rfl).aemeasurable
  let κ := cells (B.val.base.L 0).μ u
  obtain ⟨k,hk,mix,sample⟩ := a.independent_diagonal B i sat closed ok hd hu
  have mr : MeasurePreserving (a.row B 1 i) (B.val.base.L 2).μ (B.val.base.L 1).μ :=
    B.val.base.preserve _
  have mc : MeasurePreserving (diagColumn B i) (B.val.base.L 2).μ (B.val.base.L 1).μ :=
    B.val.base.preserve _
  have me : ∀ᵐ w ∂(B.val.base.L 0).μ, κ (u w) = (B.val.base.L 0).posterior w :=
    hu.cells_eq
  have h := sample _ ((mr.quasiMeasurePreserving.ae hξ).and
    ((mc.quasiMeasurePreserving.ae hξ).and
      (((a.diagonal_preserves B i).quasiMeasurePreserving.ae me).and hP)))
  have e : ∀ᵐ t ∂(B.val.base.L 0).μ.map u, ∀ᵐ p ∂k t, ∀ᵐ q ∂k t,
      η i p = κ t ∧ P (ξ p) (ξ q) (κ t) := by
    filter_upwards [h] with t ht
    filter_upwards [ht] with p hp
    filter_upwards [hp] with q hq
    obtain ⟨x,rfl,rfl,rfl,⟨er,lr⟩,⟨ec,_⟩,ee,g⟩ := hq
    rw [er,ec,ee,lr i]
    refine ⟨?_,g⟩
    exact congrArg (B.val.base.L 0).posterior (congrFun (a.diagonal_cell B i) x)
  refine ⟨_,k,κ,inferInstance,hk,inferInstance,mix,?_,?_⟩
  · filter_upwards [e] with t ht
    filter_upwards [ht] with p hp
    exact hp.exists.choose_spec.1
  · exact e.mono fun _ ht => ht.mono fun _ hp => hp.mono fun _ hq => hq.2

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
