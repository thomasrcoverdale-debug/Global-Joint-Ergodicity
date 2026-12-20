import Dynamics.PlusSquare
import Dynamics.PlusCommonBeta

/-! # Equality of partner profiles under the common conditional global law
A single choice of the row and global label handles all slots, named
lines and exact tuples. No measurability of the set of exact tuples
is required when redrawing the global label. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared LocalChart Profiles
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 2300
set_option synthInstance.maxHeartbeats 180000
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D)
  [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]
  {u : (B.val.base.L 0).X → ℕ → Bool}
  {L : Index D.support → (B.val.base.L 0).X → ℂ}
  {F : Index D.support → Set (ℕ → Bool)}
  {E : Index D.support → Set (B.val.base.L 1).X}
  {W : D.support → Index D.support → Set (B.val.base.L 1).X}

variable {b : (B.val.base.L 1).X → ℕ → Bool}

variable {c : (B.val.base.L 0).X → ℕ → Bool}

def Matched (r : D.support) (u c : (B.val.base.L 0).X → ℕ → Bool)
    (b : (B.val.base.L 1).X → ℕ → Bool)
    (L : Index D.support → (B.val.base.L 0).X → ℂ)
    (F : Index D.support → Set (ℕ → Bool))
    (W : D.support → Index D.support → Set (B.val.base.L 1).X) : Prop :=
  ∃ C : D.support → Index D.support → Set ((ℕ → Bool) × (ℕ → Bool)),
    (∀ i n, MeasurableSet (C i n)) ∧
    (∀ᵐ y ∂(B.val.base.L 1).μ, ∀ i n, y ∈ W i n ↔ lower B i u y ∈ F n ∧
      (b y, lower B i u y) ∈ C i n) ∧
    ∀ᵐ p ∂(B.val.base.L 1).μ,
      ∀ᵐ β ∂((B.val.base.L 1).μ.map (fun z => (c (slots B 0 z r), b z))).condKernel
        (c (slots B 0 p r)), ∀ i j k : D.support, j ≠ k →
        ∀ χ, ExactProduct (joint B 0 p) χ → ∀ n m,
          LineEq (localCell B 0 j p) (χ j) (L n) →
          LineEq (localCell B 0 k p) (χ k) (L m) →
          ((β,lower B j u p) ∈ C i n ↔ (β,lower B k u p) ∈ C i m)

theorem matched_profiles (r : D.support) (sat : Rich D B) (closed : a.ClosedTests)
    (ok : ∀ j : D.support, Legal D ∅ j) (card : 3 ≤ Fintype.card D.support)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (hc : FactorCode (B.val.base.L 0).μ (B.val.label 0) c)
    (hb : FactorCode (B.val.base.L 1).μ (B.val.label 1) b)
    (h : labels B u L F E W)
    (same0 : ∀ j k : D.support, D.sameLabel (D.last 0 j) (D.last 0 k))
    (same1 : ∀ j k : D.support, D.sameLabel (D.last 1 j) (D.last 1 k)) :
    Matched B r u c b L F W := by
  obtain ⟨C,mc,read,sq⟩ := a.profile_square B sat closed ok card hu hb h
  refine ⟨C,mc,read,?_⟩
  filter_upwards [a.beta_redraw_common B r sat closed ok hc hb sq same0] with p hp
  filter_upwards [hp] with β hβ i j k ne χ hχ n m hn hm
  obtain ⟨w,rfl,rfl,hw⟩ := hβ i j
  have eq (l : D.support) : a.atCorner B i l w = localCell B 0 l (a.row B 1 i w) := by
    unfold atCorner
    rw [a.meet_row B i l w]
    rfl
  have agr := hw i j k ne χ hχ n m (by rw [eq]; exact hn) (by rw [eq]; exact hm)
  have hβk : b (diagColumn B k w) = b (diagColumn B j w) := uniform_last B hb same1 w k j
  rw [hβk] at agr
  exact agr

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
