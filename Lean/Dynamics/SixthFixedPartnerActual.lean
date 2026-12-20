import Dynamics.SixthFixedPartnerBinary

/-! # Conditional occurrence probabilities on the actual column state space -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 150000

variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D)
  (sat : Rich D B) (closed : a.ClosedTests)
  (ok : ∀ j : D.support, Legal D ∅ j) (card : 3 ≤ Fintype.card D.support)
  {d : (B.val.base.L 1).X → ℕ → Bool}
  {ξ : Kernel (ℕ → Bool) (D.support → (B.val.base.L 0).X)}
  {η : D.support → Kernel (ℕ → Bool) (B.val.base.L 0).X}
  [IsMarkovKernel ξ] [∀ j, IsMarkovKernel (η j)]
  (hd : FactorCode (B.val.base.L 1).μ (B.val.base.L 1).H d)
  (hξ : ∀ᵐ w ∂(B.val.base.L 1).μ, ξ (d w) = joint B 0 w ∧
    ∀ j, η j (d w) = localCell B 0 j w)

  (reg : ∀ᵐ q ∂(B.val.base.L 1).μ.map d, AllProper ξ η q)
  {N : Type} {L : N → (B.val.base.L 0).X → ℂ}


/-- Probability of appearance under the original local information field. -/
def localOccurrence (i : D.support) (f : (B.val.base.L 0).X → ℂ) (y : (B.val.base.L 1).X) :=
  condExpKernel (B.val.base.L 1).μ (a.localInfo B 0 i) y
    {z | Appears (joint B 0 z) i (localCell B 0 i z) f}

include hd hξ in
omit [IsMarkovKernel ξ] [∀ j, IsMarkovKernel (η j)] in
theorem localOccurrence_code (W : D.support → N → Set (ℕ → Bool))
    (mW : ∀ i n, MeasurableSet (W i n))
    (hW : ∀ᵐ q ∂(B.val.base.L 1).μ.map d, ∀ i n,
      q ∈ W i n ↔ Appears (ξ q) i (η i q) (L n)) :
    ∀ᵐ y ∂(B.val.base.L 1).μ, ∀ i : D.support, ∀ n,
      ((condExpKernel (B.val.base.L 1).μ (a.localInfo B 0 i) y).map d) (W i n) =
      a.localOccurrence B i (L n) y := by
  have md := hd.measurable.mono hd.le le_rfl
  have hw := ae_of_ae_map md.aemeasurable hW
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [keep_code (a.localInfo_le B 0 i)
    (measurable_const (a := true)) (hξ.and hw)] with y hy
  intro n
  rw [Measure.map_apply md (mW i n)]
  apply measure_congr
  filter_upwards [hy] with z hz
  have e : d z ∈ W i n ↔ Appears (ξ (d z)) i (η i (d z)) (L n) := hz.2.2 i n
  rw [hz.2.1.1,hz.2.1.2 i] at e
  exact propext e

include sat closed ok card hd hξ reg in
theorem actual_binary_partners (ml : ∀ n, Measurable (L n)) (ul : ∀ n x, ‖L n x‖ = 1) :
    ∀ᵐ w ∂(B.val.base.L 2).μ, ∀ i j k : D.support, j ≠ k →
      ∀ χ, ExactProduct (a.atRow B i w) χ → ∀ n m,
        LineEq (a.atCorner B i j w) (χ j) (L n) →
        LineEq (a.atCorner B i k w) (χ k) (L m) →
        let p (b : D.support) (t : N) := a.localOccurrence B i (L t)
          (B.val.base.face (D.last 1 b) w)
        p j n = p k m ∧ (p j n = 0 ∨ p j n = 1) := by
  obtain ⟨W,mw,hw,bin⟩ := a.exists_fixed_binary_partners B sat closed ok card hd hξ reg ml ul
  have eq := a.localOccurrence_code B hd hξ W mw hw
  have cg (b : D.support) := (B.val.base.preserve (D.last 1 b)).quasiMeasurePreserving.ae eq
  have rg (b : D.support) := (B.val.base.preserve (a.first 1 b)).quasiMeasurePreserving.ae hξ
  filter_upwards [bin,ae_all_iff.mpr cg,ae_all_iff.mpr rg] with w hb hc hr
  intro i j k ne χ hχ n m hn hm
  let r := d (a.row B 1 i w)
  have row : ξ r = a.atRow B i w := (hr i).1
  have corner (b : D.support) : η b r = a.atCorner B i b w := by
    unfold atCorner
    rw [a.meet_row B i b w]
    exact (hr i).2 b
  rw [← row] at hχ
  rw [← corner j] at hn
  rw [← corner k] at hm
  have h := hb i j k ne χ hχ n m hn hm
  dsimp only [draws] at h ⊢
  rw [hc j i n,hc k i m] at h
  exact h

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
