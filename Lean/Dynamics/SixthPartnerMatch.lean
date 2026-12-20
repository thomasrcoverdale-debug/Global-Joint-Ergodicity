import Dynamics.SixthPartnerGrid
import Dynamics.SixthDichotomySquare

/-! # All partners of an exact row tuple occur simultaneously in the columns -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2000

variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i : D.support)
  (sat : Saturated D B) (closed : a.ClosedTests)
  (ok : ∀ j : D.support, Legal D ∅ j) (card : 3 ≤ Fintype.card D.support)

include sat closed ok card in
theorem partner_imp (j k : D.support) :
    ∀ᵐ w ∂(B.val.base.L 2).μ, ∀ χ, ExactProduct (a.atRow B i w) χ →
      Appears (atCol B j w) i (a.atCorner B i j w) (χ j) →
      Appears (atCol B k w) i (a.atCorner B i k w) (χ k) := by
  by_cases e : k = j
  · subst k
    exact ae_of_all _ fun _ _ _ h => h
  let l : Others j := ⟨k,e⟩
  filter_upwards [a.no_mixed B i j l sat closed (ok i) (ok j) (ok k) card,
    a.appears_dichotomy B i j sat closed (ok i) (ok j) card,
    a.appears_dichotomy B i k sat closed (ok i) (ok k) card] with w h dj dk
  rintro χ hχ ⟨b,hb,eb⟩
  obtain ⟨u,eu,pu⟩ := dj (fun x => conj (χ j x)) ⟨_,hχ.star,LineEq.refl⟩
  obtain ⟨v,ev,qv⟩ := dk (χ k) ⟨_,hχ,LineEq.refl⟩
  rcases pu with ⟨_,pu⟩|⟨no,_⟩
  · exact (qv.resolve_right fun bad => h χ hχ u v eu ev pu bad.2).1
  · exact (no ⟨_,hb.star,eb.star⟩).elim

include sat closed ok card in
theorem partner_match :
    ∀ᵐ w ∂(B.val.base.L 2).μ, ∀ χ, ExactProduct (a.atRow B i w) χ → ∀ j k,
      Appears (atCol B j w) i (a.atCorner B i j w) (χ j) ↔
      Appears (atCol B k w) i (a.atCorner B i k w) (χ k) := by
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (a.partner_imp B i sat closed ok card j)]
    with w hw
  exact fun χ hχ j k => ⟨hw j k χ hχ,hw k j χ hχ⟩

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
