import Dynamics.SixthFixedPartnerVersion
import Dynamics.FifthCoded

/-! # Binary partner probabilities intrinsic to the saturated system -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 150000

variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D)
  (sat : Rich D B) (closed : a.ClosedTests)
  (ok : ∀ j : D.support, Legal D ∅ j) (card : 3 ≤ Fintype.card D.support)
  {N : Type} {L : N → (B.val.base.L 0).X → ℂ}

include sat closed ok card in
theorem binary_free (ml : ∀ n, Measurable (L n)) (ul : ∀ n x, ‖L n x‖ = 1) :
    ∃ g : D.support → N → (B.val.base.L 1).X → ENNReal,
      (∀ i : D.support, ∀ n, Measurable[a.localInfo B 0 i] (g i n)) ∧
      (∀ᵐ y ∂(B.val.base.L 1).μ, ∀ i n, g i n y = a.localOccurrence B i (L n) y) ∧
      ∀ᵐ w ∂(B.val.base.L 2).μ, ∀ i j k : D.support, j ≠ k →
        ∀ χ, ExactProduct (a.atRow B i w) χ → ∀ n m,
          LineEq (a.atCorner B i j w) (χ j) (L n) →
          LineEq (a.atCorner B i k w) (χ k) (L m) →
          let p (b : D.support) (t : N) := g i t (B.val.base.face (D.last 1 b) w)
          p j n = p k m ∧ (p j n = 0 ∨ p j n = 1) := by
  haveI : Nonempty (B.val.base.L 1).X :=
    ⟨(ae_of_all (B.val.base.L 1).μ fun _ => trivial).exists.choose⟩
  have jointGood := joint_all B 0 (le_trans (by decide : 2 ≤ 3) card)
  obtain ⟨d,hd⟩ := exists_factorCode (B.val.base.L 1).μ (B.val.base.L 1).sub
  let κ := cells (B.val.base.L 1).μ d
  let ξ : Kernel (ℕ → Bool) (D.support → (B.val.base.L 0).X) := κ.map (slots B 0)
  haveI : IsMarkovKernel ξ := Kernel.IsMarkovKernel.map _ (slots_meas B 0)
  let η := fun j : D.support => ξ.map (fun y => y j)
  haveI : ∀ j, IsMarkovKernel (η j) := fun j => Kernel.IsMarkovKernel.map _ (measurable_pi_apply j)
  have eq : ∀ᵐ x ∂(B.val.base.L 1).μ,
      ξ (d x) = joint B 0 x ∧ ∀ j, η j (d x) = localCell B 0 j x := by
    filter_upwards [hd.cells_eq,jointGood] with x hx hr
    have e : ξ (d x) = joint B 0 x := by
      refine (Kernel.map_apply κ (slots_meas B 0) (d x)).trans ?_
      exact (congrArg (fun ν => Measure.map (slots B 0) ν) hx).trans (joint_map B 0 x).symm
    refine ⟨e,fun j => ?_⟩
    rw [show η j = ξ.map (fun y => y j) from rfl,Kernel.map_apply ξ
      (f := fun y : D.support → (B.val.base.L 0).X => y j) (measurable_pi_apply j),e]
    exact (hr.1 j).map_eq
  have reg : ∀ᵐ q ∂(B.val.base.L 1).μ.map d, AllProper ξ η q := by
    apply lift_ae_on_code (hd.measurable.mono hd.le le_rfl)
    filter_upwards [eq,jointGood] with x e h
    refine ⟨fun j => ?_,fun t ht => ?_⟩
    · rw [e.1,e.2]
      exact h.1 j
    · simp_rw [e.1,e.2]
      exact h.2 t ht
  exact a.binary_versions B sat closed ok card hd eq reg ml ul

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
