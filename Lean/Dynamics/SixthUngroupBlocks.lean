import Dynamics.SixthUngroupGeometry

/-! # Block factorizations in unwrapped coordinates -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane Plane.Shared
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1100000

variable {K Ω E F : Type} [MeasurableSpace K] [MeasurableSpace Ω]
  [MeasurableSpace E] [MeasurableSpace F] {ν : Measure Ω} {τ : Measure K}
  {z : Ω → K}

/-- Product of two independent functions of the two indicated
blocks. The equality itself is required almost everywhere on the
joint law. -/
def blockSplit (ν : Measure Ω) (z : Ω → K) (x : Ω → E) (y : Ω → F)
    {τ : Measure K} : Set (Lp ℂ 2 τ) :=
  {v | (∀ k, ‖cellValue v k‖ = 1) ∧
    ∃ (f : E → ℂ) (g : F → ℂ), Measurable f ∧ (∀ e, ‖f e‖ = 1) ∧
      Measurable g ∧ (∀ r, ‖g r‖ = 1) ∧
      ∀ᵐ w ∂ν, cellValue v (z w) = f (x w) * g (y w)}

theorem blockSplit_eq [Nonempty E] {L : Type}
    (r : Ω → L → E) (l : L) :
    blockSplit ν z (fun w => r w l) (others l ∘ r) (τ := τ) =
    splitLines ν z r cellValue l := by
  ext v
  constructor
  · rintro ⟨uv,f,g,mf,uf,mg,ug,e⟩
    refine ⟨cellValue_measurable v,uv,f,g ∘ others l,mf,uf,mg.comp (others_meas l),fun _ => ug _,
      ?_,e⟩
    intro a b hab
    exact congrArg g (funext fun j => hab j.val j.property)
  · rintro ⟨_,uv,f,g,mf,uf,mg,ug,ig,e⟩
    let fill := fun (x : Others l → E) (j : L) =>
      if h : j ≠ l then x ⟨j,h⟩ else Classical.arbitrary E
    have m : Measurable fill := by
      refine measurable_pi_lambda _ fun j => ?_
      by_cases h : j ≠ l
      · simp only [fill,dif_pos h]
        exact measurable_pi_apply _
      · simp only [fill,dif_neg h]
        exact measurable_const
    refine ⟨uv,f,g ∘ fill,mf,uf,mg.comp m,fun _ => ug _,?_⟩
    filter_upwards [e] with w hw
    have eg : g (r w) = g (fill (others l (r w))) := by
      apply ig
      intro j hj
      simp only [fill,dif_pos hj,others]
    exact hw.trans (congrArg (f (r w l) * ·) eg)

namespace Saturation.Inverse.Ordered.Axis
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i j : D.support)

def BlockPair (l : Others j) (t : Others i) (w : (B.val.base.L 2).X) : Prop :=
  let m := a.atCorner B i j w
  let ν := (B.val.base.L 2).posterior w
  ∀ v, slotActive (a.atRow B i w) m j (slotActive (atCol B j w) m i v) ∈ lineSpan
    (blockSplit ν (a.meet B 0 i j) (a.meet B 0 i l.val) (others l ∘ others j ∘ a.alongRow B 0 i) ∩
      blockSplit ν (a.meet B 0 i j) (a.meet B 0 t.val j) (others t ∘ others i ∘ alongCol B 0 j))

def BlockSpans (w : (B.val.base.L 2).X) : Prop :=
  ∀ l : Others j, ∀ t : Others i, a.BlockPair B i j l t w

theorem row_split_eq (l : Others j) (w : (B.val.base.L 2).X) :
    let m := a.atCorner B i j w
    let ν := (B.val.base.L 2).posterior w
    blockSplit ν (a.meet B 0 i j) (a.meet B 0 i l.val) (others l ∘ others j ∘ a.alongRow B 0 i)
      (τ := m) = splitLines ν (a.meet B 0 i j) (others j ∘ a.alongRow B 0 i) cellValue l := by
  haveI : Nonempty (B.val.base.L 0).X := ⟨a.meet B 0 i j w⟩
  have e : a.meet B 0 i l.val = fun y => (others j ∘ a.alongRow B 0 i) y l :=
    funext (a.meet_row B i l.val)
  intro m ν
  rw [e]
  exact blockSplit_eq _ _

theorem col_split_eq (t : Others i) (w : (B.val.base.L 2).X) :
    let m := a.atCorner B i j w
    let ν := (B.val.base.L 2).posterior w
    blockSplit ν (a.meet B 0 i j) (a.meet B 0 t.val j) (others t ∘ others i ∘ alongCol B 0 j)
      (τ := m) = splitLines ν (a.meet B 0 i j) (others i ∘ alongCol B 0 j) cellValue t := by
  haveI : Nonempty (B.val.base.L 0).X := ⟨a.meet B 0 i j w⟩
  have e : a.meet B 0 t.val j = fun y => (others i ∘ alongCol B 0 j) y t :=
    funext (a.meet_col B t.val j)
  intro m ν
  rw [e]
  exact blockSplit_eq _ _

theorem blockPair_to_split (l : Others j) (t : Others i) (w : (B.val.base.L 2).X)
    (h : a.BlockPair B i j l t w) :
    let m := a.atCorner B i j w
    let ν := (B.val.base.L 2).posterior w
    ∀ v, slotActive (a.atRow B i w) m j (slotActive (atCol B j w) m i v) ∈ lineSpan
      (splitLines ν (a.meet B 0 i j) (others j ∘ a.alongRow B 0 i) cellValue l ∩
        splitLines ν (a.meet B 0 i j) (others i ∘ alongCol B 0 j) cellValue t) := by
  intro m ν v
  specialize h v
  rw [a.row_split_eq B i j l w,a.col_split_eq B i j t w] at h
  exact h

theorem block_to_split (w : (B.val.base.L 2).X) (h : a.BlockSpans B i j w) :
    a.SplitSpans B i j w :=
  fun l t => a.blockPair_to_split B i j l t w (h l t)

end Saturation.Inverse.Ordered.Axis
end Dynamics.JointRotation.Join
