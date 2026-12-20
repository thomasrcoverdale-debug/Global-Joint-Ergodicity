import Dynamics.SixthPair
import Dynamics.SixthUngroupOrders
import Dynamics.SixthDiagonalBlocks

/-! # Full product partners and detection at the actual marked cell -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Ordered Saturation.Inverse.Ordered
namespace Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2000000

variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i j : D.support) (t : Others i) (l : Others j)

theorem block_pair (sat : Saturated D B) (closed : a.ClosedTests)
    (ok : Legal D ∅ i) (ok' : Legal D ∅ j) (card : 3 ≤ Fintype.card D.support) :
    ∀ᵐ w ∂(B.val.base.L 2).μ, a.BlockPair B i j l t w := by
  obtain ⟨hi,hj,hc,hd,hx,hy,hz,ht,hr,_⟩ := a.grid B i j t l
  filter_upwards [a.grid_two_orders B i j t l sat closed card,
    a.row_joint B 0 i sat closed ok,col_joint B 0 j ok',
    a.grid_marginal B i j sat closed ok card] with w h hp hq em
  unfold BlockPair
  rw [← em]
  let ν := (B.val.base.L 2).posterior w
  let m := ν.map (a.grid_corner B i j t l)
  exact h.block_pair hi hj hc hd hx hy hz ht hr
    (slotActive (a.atRow B i w) m j) (slotActive (atCol B j w) m i)
    (a.grid_row_active B i j t l ν hp) (a.grid_col_active B i j t l ν hq)
    (a.grid_support B i j t l ν hp hq)

theorem full_common (sat : Saturated D B) (closed : a.ClosedTests)
    (ok : Legal D ∅ i) (ok' : Legal D ∅ j) (card : 3 ≤ Fintype.card D.support) :
    ∀ᵐ w ∂(B.val.base.L 2).μ, a.FullCommon B i j w := by
  have spans : ∀ᵐ w ∂(B.val.base.L 2).μ, a.BlockSpans B i j w :=
    ae_all_iff.mpr fun l => ae_all_iff.mpr fun t => a.block_pair B i j t l sat closed ok ok' card
  filter_upwards [a.corner_grouped B i j sat closed ok ok' card,spans] with w h hw
  exact h (a.block_to_split B i j w hw)

end Saturation.Inverse.Ordered.Axis

namespace Obstruction
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1536
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout)
  {f : Slots ι → Model U o.R → ℂ}

theorem CodedFamily.detected (h : CodedFamily A B f)
    (sat : Rich A.layout B) (mark : o.Marked o.index f) : DetectedFamily A B f := by
  have card : 3 ≤ Fintype.card o.s := by simpa using o.minimal.2.1
  have ok := A.legal_empty o.active
  apply h.detect_of_block_pairs A B sat mark
  intro l t
  filter_upwards [A.axis.block_pair B o.markedSlot o.markedSlot t l sat.sat A.closed ok ok card]
    with w hw
  exact fun _ _ => hw

theorem Marked.detected_family (h : o.Marked o.index f)
    (gen : A.gen = modelTime U o.R o.index) (sat : Rich A.layout B) : DetectedFamily A B f :=
  (h.coded_family A B gen sat).detected A B sat h

end Obstruction
end Dynamics.JointRotation.Join
