import Dynamics.SixthPartnerMatch
import Dynamics.SixthPartnerEvent
import Dynamics.FifthMatching

/-! # Agreement on all observed columns of the parameter square -/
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
  (hd : FactorCode (B.val.base.L 1).μ (B.val.base.L 1).H d)
  (hξ : ∀ᵐ w ∂(B.val.base.L 1).μ, ξ (d w) = joint B 0 w ∧
    ∀ j, η j (d w) = localCell B 0 j w)
  (E : D.support → Measure (B.val.base.L 0).X → ((B.val.base.L 0).X → ℂ) → Set (ℕ → Bool))
  (he : ∀ᵐ q ∂(B.val.base.L 1).μ.map d, ∀ j f, q ∈ E j (η j q) f ↔ Appears (ξ q) j (η j q) f)

include sat closed ok card hd hξ he in
theorem coded_partner_match :
    ∀ᵐ w ∂(B.val.base.L 2).μ,
      let r := d (a.row B 1 i w)
      let q := observedCols B 0 D.support d w
      ∀ χ, ExactProduct (ξ r) χ → ∀ j k,
        q j ∈ E i (η j r) (χ j) ↔ q k ∈ E i (η k r) (χ k) := by
  have good := ae_of_ae_map (hd.measurable.mono hd.le le_rfl).aemeasurable he
  have rgood := (B.val.base.preserve (a.first 1 i)).quasiMeasurePreserving.ae hξ
  have cgood (j : D.support) := (B.val.base.preserve (D.last 1 j)).quasiMeasurePreserving.ae
    (hξ.and good)
  filter_upwards [a.partner_match B i sat.sat closed ok card,rgood,ae_all_iff.mpr cgood]
    with w hm hr hc
  intro r q χ hχ j k
  have row : ξ r = a.atRow B i w := hr.1
  rw [row] at hχ
  have e (l : D.support) :
      q l ∈ E i (η l r) (χ l) ↔ Appears (atCol B l w) i (a.atCorner B i l w) (χ l) := by
    have er : η l r = a.atCorner B i l w := by
      unfold atCorner
      rw [a.meet_row B i l w]
      exact hr.2 l
    have ec : η i (q l) = a.atCorner B i l w := by
      unfold atCorner
      rw [a.meet_col B i l w]
      exact (hc l).1.2 i
    have eq : ξ (q l) = atCol B l w := (hc l).1.1
    have ee : q l ∈ E i (η i (q l)) (χ l) ↔ Appears (ξ (q l)) i (η i (q l)) (χ l) :=
      (hc l).2 i (χ l)
    rw [ec,eq] at ee
    rwa [er]
  exact (e j).trans ((hm χ hχ j k).trans (e k).symm)

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
