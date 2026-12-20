import Dynamics.FifthTransport

/-! # Nonconstant exact lines have nonconstant partners at every slot -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join
variable {I K : Type} [Fintype I] [MeasurableSpace K]
  {ρ : Measure (I → K)} {η : I → Measure K}
  [IsProbabilityMeasure ρ] [∀ i, IsProbabilityMeasure (η i)]

theorem ExactProduct.all_nonconstant {a : I → K → ℂ}
    (ha : ExactProduct ρ a) (hk : 3 ≤ Fintype.card I)
    (marg : ∀ i, MeasurePreserving (fun y : I → K => y i) ρ (η i))
    (proper : ∀ t : Finset I, t ≠ univ →
      ρ.map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => η i.val))
    {j : I} (hj : ¬ LineEq (η j) (a j) (fun _ => 1)) :
    ∀ k, ¬ LineEq (η k) (a k) (fun _ => 1) := by
  have hc : ExactProduct ρ (fun _ _ => 1) :=
    ⟨fun _ => measurable_const, fun _ _ => norm_one, 1, norm_one, by simp⟩
  rcases ha.partners hc hk marg proper with orth | phases
  · intro k eq
    exact eq.overlap (ha.2.1 k) (orth k)
  · exact (hj (LineEq.symm (phases j))).elim

end Dynamics.JointRotation.Join
