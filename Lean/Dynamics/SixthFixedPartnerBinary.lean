import Dynamics.SixthFixedPartner

/-! # Binary conditional probabilities for fixed named local lines -/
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

def FixedBinary (d : (B.val.base.L 1).X → ℕ → Bool)
    (ξ : Kernel (ℕ → Bool) (D.support → (B.val.base.L 0).X))
    (η : D.support → Kernel (ℕ → Bool) (B.val.base.L 0).X)
    (L : N → (B.val.base.L 0).X → ℂ) (W : D.support → N → Set (ℕ → Bool)) : Prop :=
  ∀ᵐ w ∂(B.val.base.L 2).μ, ∀ i j k : D.support, j ≠ k →
    let r := d (a.row B 1 i w)
    ∀ χ, ExactProduct (ξ r) χ → ∀ n m,
      LineEq (η j r) (χ j) (L n) → LineEq (η k r) (χ k) (L m) →
      let p (b : D.support) (t : N) := a.draws B 0 i D.support d w b (W i t)
      p j n = p k m ∧ (p j n = 0 ∨ p j n = 1)

include sat closed ok card hd hξ reg in
theorem fixed_binary_partners (W : D.support → N → Set (ℕ → Bool))
    (hW : ∀ᵐ q ∂(B.val.base.L 1).μ.map d, ∀ i n,
      q ∈ W i n ↔ Appears (ξ q) i (η i q) (L n)) : a.FixedBinary B d ξ η L W := by
  obtain ⟨E,_,he,bin⟩ := a.all_binary_partners B sat closed ok card hd hξ reg
  filter_upwards [bin,a.draw_cell B sat closed ok hd hξ (he.and hW)] with w hw hc
  intro i j k ne r χ hχ n m hn hm
  have eq (b : D.support) (t : N) (line : LineEq (η b r) (χ b) (L t)) :
      a.draws B 0 i D.support d w b (E i (η b r) (χ b)) =
      a.draws B 0 i D.support d w b (W i t) := by
    apply measure_congr
    filter_upwards [hc i b] with q hq
    have e : η i q = η b r := hq.1
    have fe := hq.2.1 i (χ b)
    have fw := hq.2.2 i t
    rw [e] at fe fw
    exact propext (fe.trans ((Iff.intro (fun h => h.congr line)
      (fun h => h.congr line.symm)).trans fw.symm))
  have h := hw i j k ne χ hχ
  dsimp only at h ⊢
  rw [← eq j n hn,← eq k m hm]
  exact h

include sat closed ok card hd hξ reg in
theorem exists_fixed_binary_partners (ml : ∀ n, Measurable (L n)) (ul : ∀ n x, ‖L n x‖ = 1) :
    ∃ W : D.support → N → Set (ℕ → Bool),
      (∀ i n, MeasurableSet (W i n)) ∧
      (∀ᵐ q ∂(B.val.base.L 1).μ.map d, ∀ i n, q ∈ W i n ↔ Appears (ξ q) i (η i q) (L n)) ∧
      a.FixedBinary B d ξ η L W := by
  obtain ⟨W,mw,hw⟩ := exists_local_events card reg ml ul
  exact ⟨W,mw,hw,a.fixed_binary_partners B sat closed ok card hd hξ reg W hw⟩

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
