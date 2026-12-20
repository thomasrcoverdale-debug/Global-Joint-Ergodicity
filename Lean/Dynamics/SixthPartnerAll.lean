import Dynamics.SixthPartnerBinary

/-! # One list of occurrence tests valid for every row and every pair of columns -/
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
  {d : (B.val.base.L 1).X → ℕ → Bool}
  {ξ : Kernel (ℕ → Bool) (D.support → (B.val.base.L 0).X)}
  {η : D.support → Kernel (ℕ → Bool) (B.val.base.L 0).X}
  [IsMarkovKernel ξ] [∀ j, IsMarkovKernel (η j)]
  (hd : FactorCode (B.val.base.L 1).μ (B.val.base.L 1).H d)
  (hξ : ∀ᵐ w ∂(B.val.base.L 1).μ, ξ (d w) = joint B 0 w ∧
    ∀ j, η j (d w) = localCell B 0 j w)

include sat closed ok card hd hξ in
theorem all_binary_partners
    (reg : ∀ᵐ q ∂(B.val.base.L 1).μ.map d, AllProper ξ η q) :
    ∃ E : D.support → Measure (B.val.base.L 0).X → ((B.val.base.L 0).X → ℂ) → Set (ℕ → Bool),
      (∀ j (m : Measure (B.val.base.L 0).X) [IsProbabilityMeasure m] f,
        Measurable f → (∀ x, ‖f x‖ = 1) → MeasurableSet (E j m f)) ∧
      (∀ᵐ q ∂(B.val.base.L 1).μ.map d, ∀ j f, q ∈ E j (η j q) f ↔ Appears (ξ q) j (η j q) f) ∧
      ∀ᵐ w ∂(B.val.base.L 2).μ, ∀ i j k : D.support, j ≠ k →
        let r := d (a.row B 1 i w)
        ∀ χ, ExactProduct (ξ r) χ →
        let p (b : D.support) := a.draws B 0 i D.support d w b (E i (η b r) (χ b))
        p j = p k ∧ (p j = 0 ∨ p j = 1) := by
  obtain ⟨E,me,he⟩ := exists_partner_event card reg
  refine ⟨E,me,he,ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_⟩
  let J : Finset I := {j.val,k.val}
  have sub : J ⊂ D.support := by
    refine ⟨insert_subset j.property (singleton_subset_iff.mpr k.property),?_⟩
    intro bad
    have le := card_le_card bad
    have bound : J.card ≤ 2 := by
      exact (card_insert_le _ _).trans (by simp)
    rw [Fintype.card_coe] at card
    omega
  let l : J := ⟨j.val,by simp [J]⟩
  let m : J := ⟨k.val,by simp [J]⟩
  filter_upwards [a.binary_partners B i sat closed ok card hd hξ E he me J sub] with w hw
  intro ne r χ hχ
  exact hw χ hχ l m (fun eq => ne (Subtype.ext (congrArg (fun z : J => z.val) eq)))

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
