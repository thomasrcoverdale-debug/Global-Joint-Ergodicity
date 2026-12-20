import Dynamics.SixthPartner
import Dynamics.SixthPartnerWeight

/-! # A cyclic ordering transfers an exact partner to the next column -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2200
set_option synthInstance.maxHeartbeats 170000

variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i j : D.support) (l : Others j)

theorem no_mixed (sat : Saturated D B) (closed : a.ClosedTests)
    (ok : Legal D ∅ i) (oj : Legal D ∅ j) (ol : Legal D ∅ l.val)
    (card : 3 ≤ Fintype.card D.support) :
    ∀ᵐ w ∂(B.val.base.L 2).μ, ∀ χ, ExactProduct (a.atRow B i w) χ →
      ∀ (u : Lp ℂ 2 (a.atCorner B i j w)) (v : Lp ℂ 2 (a.atCorner B i l.val w)),
      (⇑u =ᵐ[a.atCorner B i j w] fun x => conj (χ j x)) →
      (⇑v =ᵐ[a.atCorner B i l.val w] χ l.val) →
      slotActive (atCol B j w) (a.atCorner B i j w) i u = u →
      slotActive (atCol B l.val w) (a.atCorner B i l.val w) i v ≠ 0 := by
  haveI := nontrivial_others card i
  let t : Others i := Classical.arbitrary _
  let b : Others l.val := ⟨j,Ne.symm l.property⟩
  obtain ⟨hi,hj,hc,hd,hx,hy,hz,ht,hr,ei,ej,ec,ed,ex,ey,ez,et,er⟩ := a.grid B i j t l
  have rotated := a.grid_order B 0 sat closed (remainder_groups' card t).cycle
    (remainder_groups' card l).cycle hd hy hj hz hr hc hi hx ht ed ey ej ez er ec ei ex et
  filter_upwards [rotated,a.grid_two_orders B i j t l sat closed card,
    a.row_joint B 0 i sat closed ok,col_joint B 0 j oj,col_joint B 0 l.val ol,
    a.grid_marginal B i j sat closed ok card,a.grid_marginal B i l.val sat closed ok card]
    with w h order hp hq hq' em en
  rw [← em,← en]
  intro χ hχ u v eu ev pu qv
  let ν := (B.val.base.L 2).posterior w
  obtain ⟨f,mf,uf,nz⟩ := hχ.partner_weight (j := j) (l := l) hp
    (a.meet_row B i j) (a.meet_row B i l.val) eu ev
  exact nz (h.partner_test hd hy hj hz hr hc ht order.1.2.ij
    (slotActive (atCol B j w) (ν.map (a.meet B 0 i j)) i)
    (slotActive (atCol B l.val w) (ν.map (a.meet B 0 i l.val)) i)
    (a.grid_col_active B i j t l ν hq) (a.grid_col_active B i l.val t b ν hq')
    pu qv f mf uf)

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
