import Dynamics.SixthDiagonalCross
import Dynamics.SixthUngroupSquare

/-! # An invisible signal forces failure at one fixed singleton split
Both conditional tuple laws in the bad square have nonzero signal.
All assertions are on the very same enlarged level-two space. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1536
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i : D.support)
  {d : (B.val.base.L 1).X → ℕ → Bool}
  {ξ : Kernel (ℕ → Bool) (D.support → (B.val.base.L 0).X)} [IsMarkovKernel ξ]
  {η : D.support → Kernel (ℕ → Bool) (B.val.base.L 0).X} [∀ j, IsMarkovKernel (η j)]
  {f : D.support → (B.val.base.L 0).X → ℂ}

def SplitPair (l t : Others i) (x : (B.val.base.L 2).X) : Prop :=
  let m := a.atCorner B i i x
  let ν := (B.val.base.L 2).posterior x
  ∀ v, slotActive (a.atRow B i x) m i (slotActive (atCol B i x) m i v) ∈ lineSpan
    (splitLines ν (a.meet B 0 i i) (others i ∘ a.alongRow B 0 i) cellValue l ∩
      splitLines ν (a.meet B 0 i i) (others i ∘ alongCol B 0 i) cellValue t)

def BadSplit (f : D.support → (B.val.base.L 0).X → ℂ) : Prop :=
  ∃ l t : Others i, ∃ᶠ x in ae (B.val.base.L 2).μ,
    Signal f (a.atRow B i x) ∧ Signal f (atCol B i x) ∧ ¬ a.SplitPair B i l t x

theorem cross_of_no_bad (sat : Rich D B) (closed : a.ClosedTests) (ok : Legal D ∅ i)
    (card : 3 ≤ Fintype.card D.support) (good : ¬ a.BadSplit B i f) :
    ∀ᵐ x ∂(B.val.base.L 2).μ,
      RelevantCross i f (a.atRow B i x) (atCol B i x) (a.atCorner B i i x) := by
  have all (l t : Others i) : ∀ᵐ x ∂(B.val.base.L 2).μ,
      ¬ (Signal f (a.atRow B i x) ∧ Signal f (atCol B i x) ∧ ¬ a.SplitPair B i l t x) :=
    not_frequently.mp fun h => good ⟨l,t,h⟩
  filter_upwards [ae_all_iff.mpr fun l => ae_all_iff.mpr (all l),
    a.corner_grouped B i i sat.sat closed ok ok card] with x hx corner
  intro s₁ s₂
  apply CrossSpan.of_grouped
  apply corner
  intro l t
  exact not_not.mp fun h => hx l t ⟨s₁,s₂,h⟩

theorem invisible_fails_split
    (sat : Rich D B) (closed : a.ClosedTests) (ok : Legal D ∅ i)
    (card : 3 ≤ Fintype.card D.support)
    (hd : FactorCode (B.val.base.L 1).μ (B.val.base.L 1).H d)
    (hξ : ∀ᵐ w ∂(B.val.base.L 1).μ, ξ (d w) = joint B 0 w ∧
      ∀ j, η j (d w) = localCell B 0 j w)
    (reg : ∀ᵐ q ∂(B.val.base.L 1).μ.map d, AllProper ξ η q)
    (hf : ∀ j, BM (f j)) (sig : ∃ᶠ q in ae ((B.val.base.L 1).μ.map d), Signal f (ξ q))
    (inv : Invisible ((B.val.base.L 1).μ.map d) ξ η f i) :
    a.BadSplit B i f := by
  by_contra h
  exact a.exclusion B i sat closed ok hd hξ reg hf sig
    (a.cross_of_no_bad B i sat closed ok card h) inv

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
