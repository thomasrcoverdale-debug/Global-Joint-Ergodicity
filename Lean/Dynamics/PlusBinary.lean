import Dynamics.PlusPartner
import Dynamics.PlusRedraw
import Dynamics.PlusExtend
import Dynamics.PlusPositive

/-! # Binary occurrence for each listed line on its entire active local domain

To pass from a typical partner to every active domain we condition on
the shared lower code. The two independent draws can be at different
positions. The first has positive chance of exhibiting the chosen line
by construction of the dictionary. The second retains the actual
conditional probability, including the global parameter. -/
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

theorem active_binary (sat : Rich D B) (closed : a.ClosedTests)
    (ok : ∀ j : D.support, Legal D ∅ j) (card : 3 ≤ Fintype.card D.support)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (h : labels B u L F E W) :
    ∃ g : D.support → Index D.support → (B.val.base.L 1).X → ENNReal,
      (∀ i : D.support, ∀ n, Measurable[a.localInfo B 0 i] (g i n)) ∧
      (∀ᵐ y ∂(B.val.base.L 1).μ, ∀ i n, g i n y = a.localOccurrence B i (L n) y) ∧
      (∀ᵐ y ∂(B.val.base.L 1).μ, ∀ i n, lower B i u y ∈ F n →
        g i n y = 0 ∨ g i n y = 1) ∧
      ∀ᵐ w ∂(B.val.base.L 2).μ, ∀ i j k : D.support, j ≠ k →
        ∀ χ, ExactProduct (a.atRow B i w) χ → ∀ n m,
          LineEq (a.atCorner B i j w) (χ j) (L n) →
          LineEq (a.atCorner B i k w) (χ k) (L m) →
          g i n (diagColumn B j w) = g i m (diagColumn B k w) := by
  haveI : Nontrivial D.support := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let r : D.support := Classical.arbitrary _
  let M := withOne D.support L r
  have mm : ∀ n, Measurable (M n) := by
    rintro (_|n)
    · exact measurable_const
    · exact h.1.meas n
  have um : ∀ n x, ‖M n x‖ = 1 := by
    rintro (_|n) x
    · exact norm_one
    · exact h.1.unit n x
  obtain ⟨g,mg,eq,bi⟩ := a.binary_free B sat closed ok card mm um
  refine ⟨fun i n => g i (some n),fun i n => mg i (some n),
    eq.mono (fun _ hy i n => hy i (some n)),?_,?_⟩
  · refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => ?_
    have ml : Measurable[(B.val.base.L 1).H] (g i (some n)) :=
      (mg i (some n)).mono (sup_le (B.property.included _)
        (B.property.restrictParam (a.first 0 i))) le_rfl
    apply positive_propagation B hu h i n _ (ml.mono (B.val.base.L 1).sub le_rfl)
    apply a.mixed_redraw_test B n.1 i sat closed (ok i) hu _ ml
      (fun ρ _ κ z => Appears ρ n.1 κ (L n) → z = 0 ∨ z = 1)
    obtain ⟨k,hk⟩ := exists_ne n.1
    filter_upwards [bi,(B.val.base.preserve (a.first 1 i)).quasiMeasurePreserving.ae
      (cover_local B hu h)] with w hw hc
    rintro ⟨χ,hχ,hline⟩
    obtain ⟨m,hm⟩ := hc k χ hχ
    have em : LineEq (a.atCorner B i k w) (χ k) (M m) := by
      unfold atCorner
      rw [a.meet_row B i k w]
      cases m <;> exact hm
    exact (hw i n.1 k hk.symm χ hχ (some n) m hline.symm em).2
  · filter_upwards [bi] with w hw
    intro i j k ne χ hχ n m hn hm
    exact (hw i j k ne χ hχ (some n) (some m) hn hm).1

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
