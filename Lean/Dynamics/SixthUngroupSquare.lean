import Dynamics.SixthUngroupFaces

/-! # The common active space at a real level-two cell

The only geometric input still needed for ungrouping is the family
of spanning statements for individual singleton splits of the row
and column. All comparisons below use the actual conditional law.
At level zero the first and last face maps coincide. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1500000

variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i j : D.support)

theorem meet_row (w : (B.val.base.L 2).X) :
    a.meet B 0 i j w = a.alongRow B 0 i w j := by
  rw [a.meet_eq]
  rfl

theorem meet_col (w : (B.val.base.L 2).X) :
    a.meet B 0 i j w = alongCol B 0 j w i := by
  unfold meet row
  rw [a.firstZero]
  rfl

abbrev atRow (w : (B.val.base.L 2).X) := joint B 0 (a.row B 1 i w)
abbrev atCol (w : (B.val.base.L 2).X) := joint B 0 (B.val.base.face (D.last 1 j) w)
abbrev atCorner (w : (B.val.base.L 2).X) := (B.val.base.L 0).posterior (a.meet B 0 i j w)

def SplitSpans (w : (B.val.base.L 2).X) : Prop :=
  let ρ := a.atRow B i w
  let σ := atCol B j w
  let m := a.atCorner B i j w
  let ν := (B.val.base.L 2).posterior w
  ∀ l : Others j, ∀ t : Others i, ∀ v,
    slotActive ρ m j (slotActive σ m i v) ∈ lineSpan
      (splitLines ν (a.meet B 0 i j) (others j ∘ a.alongRow B 0 i) cellValue l ∩
        splitLines ν (a.meet B 0 i j) (others i ∘ alongCol B 0 j) cellValue t)

def FullCommon (w : (B.val.base.L 2).X) : Prop :=
  let ρ := a.atRow B i w
  let σ := atCol B j w
  let m := a.atCorner B i j w
  GroupedCommon (Set.range fun v => slotActive ρ m j (slotActive σ m i v))
    (slotExact ρ m j) (slotExact σ m i)

/-- On a single conull set, the same row and column laws have the
proper products, the shared marginal and the required lift. -/
theorem corner_grouped (sat : Saturated D B) (closed : a.ClosedTests)
    (ok : Legal D ∅ i) (ok' : Legal D ∅ j) (card : 3 ≤ Fintype.card D.support) :
    ∀ᵐ w ∂(B.val.base.L 2).μ, a.SplitSpans B i j w → a.FullCommon B i j w := by
  have good := joint_all B 0 (le_trans (by decide : 2 ≤ 3) card)
  have rowgood := (B.val.base.preserve (a.first 1 i)).quasiMeasurePreserving.ae good
  have colgood := (B.val.base.preserve (D.last 1 j)).quasiMeasurePreserving.ae good
  filter_upwards [a.row_joint B 0 i sat closed ok,col_joint B 0 j ok',rowgood,colgood]
    with w hwrow hwcol gr gc
  have mr : MeasurePreserving (fun y => y j) (a.atRow B i w) (a.atCorner B i j w) := by
    have eq : a.atCorner B i j w = localCell B 0 j (a.row B 1 i w) := by
      unfold atCorner
      rw [a.meet_row B i j w]
      rfl
    rw [eq]
    exact gr.1 j
  have mc : MeasurePreserving (fun y => y i) (atCol B j w) (a.atCorner B i j w) := by
    have eq : a.atCorner B i j w = localCell B 0 i (B.val.base.face (D.last 1 j) w) := by
      unfold atCorner
      rw [a.meet_col B i j w]
      rfl
    rw [eq]
    exact gc.1 i
  have mz : MeasurePreserving (a.meet B 0 i j) ((B.val.base.L 2).posterior w)
      (a.atCorner B i j w) := by
    have eq : a.meet B 0 i j = (fun y => y j) ∘ a.alongRow B 0 i := funext (a.meet_row B i j)
    rw [eq]
    exact mr.comp hwrow
  intro sp
  exact grouped_active_on_tuples (η := fun t => localCell B 0 t (a.row B 1 i w))
    (θ := fun t => localCell B 0 t (B.val.base.face (D.last 1 j) w))
    card card hwrow hwcol mz (ae_of_all _ (a.meet_row B i j)) (ae_of_all _ (a.meet_col B i j))
    mr mc gr.2 gc.2 sp

theorem diagonal_grouped (sat : Saturated D B) (closed : a.ClosedTests)
    (ok : Legal D ∅ i) (card : 3 ≤ Fintype.card D.support)
    (sp : ∀ᵐ w ∂(B.val.base.L 2).μ, a.SplitSpans B i i w) :
    ∀ᵐ w ∂(B.val.base.L 2).μ,
      let ρ := joint B 0 (a.row B 1 i w)
      let σ := joint B 0 (B.val.base.face (D.last 1 i) w)
      let m := (B.val.base.L 0).posterior (a.meet B 0 i i w)
      GroupedCommon (Set.range fun v => slotActive ρ m i (slotActive σ m i v))
        (slotExact ρ m i) (slotExact σ m i) := by
  filter_upwards [a.corner_grouped B i i sat closed ok ok card,sp] with w hw h
  exact hw h

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
