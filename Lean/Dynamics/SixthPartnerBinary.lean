import Dynamics.SixthPartnerCoded

/-! # Binary occurrence for every exact row tuple on one conull square -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 150000

variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i : D.support)
  (sat : Rich D B) (closed : a.ClosedTests)
  (ok : ∀ j : D.support, Legal D ∅ j) (card : 3 ≤ Fintype.card D.support)
  {d : (B.val.base.L 1).X → ℕ → Bool}
  {ξ : Kernel (ℕ → Bool) (D.support → (B.val.base.L 0).X)}
  {η : D.support → Kernel (ℕ → Bool) (B.val.base.L 0).X}
  [∀ j, IsMarkovKernel (η j)]
  (hd : FactorCode (B.val.base.L 1).μ (B.val.base.L 1).H d)
  (hξ : ∀ᵐ w ∂(B.val.base.L 1).μ, ξ (d w) = joint B 0 w ∧
    ∀ j, η j (d w) = localCell B 0 j w)
  (E : D.support → Measure (B.val.base.L 0).X → ((B.val.base.L 0).X → ℂ) → Set (ℕ → Bool))
  (he : ∀ᵐ q ∂(B.val.base.L 1).μ.map d, ∀ j f, q ∈ E j (η j q) f ↔ Appears (ξ q) j (η j q) f)

  (me : ∀ j (m : Measure (B.val.base.L 0).X) [IsProbabilityMeasure m] f,
    Measurable f → (∀ x, ‖f x‖ = 1) → MeasurableSet (E j m f))

include sat closed ok card hd hξ he me in
theorem binary_partners (J : Finset I) (sub : J ⊂ D.support) :
    ∀ᵐ w ∂(B.val.base.L 2).μ, ∀ χ, ExactProduct (ξ (d (a.row B 1 i w))) χ →
      ∀ j k : J, j ≠ k →
      let r := d (a.row B 1 i w)
      let p (b : J) := a.draws B 0 i J d w b
        (E i (η ⟨b.val,sub.1 b.property⟩ r) (χ ⟨b.val,sub.1 b.property⟩))
      p j = p k ∧ (p j = 0 ∨ p j = 1) := by
  let lift := fun b : J => (⟨b.val,sub.1 b.property⟩ : D.support)
  let F (χ : D.support → (B.val.base.L 0).X → ℂ) (r : ℕ → Bool) (b : J) :=
    if ExactProduct (ξ r) χ then E i (η (lift b) r) (χ (lift b)) else ∅
  have mf : ∀ χ r b, MeasurableSet (F χ r b) := by
    intro χ r b
    unfold F
    split
    · rename_i h
      exact me _ _ _ (h.1 _) (h.2.1 _)
    · exact MeasurableSet.empty
  have matched : ∀ᵐ w ∂(B.val.base.L 2).μ, ∀ χ j k,
      observedCols B 0 J d w j ∈ F χ (d (a.row B 1 i w)) j ↔
      observedCols B 0 J d w k ∈ F χ (d (a.row B 1 i w)) k := by
    filter_upwards [a.coded_partner_match B i sat closed ok card hd hξ E he] with w hw
    intro χ j k
    by_cases h : ExactProduct (ξ (d (a.row B 1 i w))) χ
    · simp only [F,if_pos h]
      exact hw χ h (lift j) (lift k)
    · simp [F,h]
  filter_upwards [a.binary_occurrence B 0 i J d sat closed (ok i) sub hd.measurable F mf matched]
    with w hw
  intro χ hχ j k ne
  have eq := hw χ j k ne
  simp only [F,if_pos hχ] at eq
  exact eq

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
