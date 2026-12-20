import Dynamics.SixthFixedPartnerActual

/-! # Measurable representatives of all conditional partner probabilities -/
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


include sat closed ok card hd hξ reg in
theorem binary_versions (ml : ∀ n, Measurable (L n)) (ul : ∀ n x, ‖L n x‖ = 1) :
    ∃ g : D.support → N → (B.val.base.L 1).X → ENNReal,
      (∀ i : D.support, ∀ n, Measurable[a.localInfo B 0 i] (g i n)) ∧
      (∀ᵐ y ∂(B.val.base.L 1).μ, ∀ i n, g i n y = a.localOccurrence B i (L n) y) ∧
      ∀ᵐ w ∂(B.val.base.L 2).μ, ∀ i j k : D.support, j ≠ k →
        ∀ χ, ExactProduct (a.atRow B i w) χ → ∀ n m,
          LineEq (a.atCorner B i j w) (χ j) (L n) →
          LineEq (a.atCorner B i k w) (χ k) (L m) →
          let p (b : D.support) (t : N) := g i t (B.val.base.face (D.last 1 b) w)
          p j n = p k m ∧ (p j n = 0 ∨ p j n = 1) := by
  obtain ⟨W,mw,hw⟩ := exists_local_events card reg ml ul
  let g (i : D.support) (n : N) (y : (B.val.base.L 1).X) :=
    condExpKernel (B.val.base.L 1).μ (a.localInfo B 0 i) y (d ⁻¹' W i n)
  have md := hd.measurable.mono hd.le le_rfl
  have eq : ∀ᵐ y ∂(B.val.base.L 1).μ, ∀ i n, g i n y = a.localOccurrence B i (L n) y := by
    filter_upwards [a.localOccurrence_code B hd hξ W mw hw] with y hy
    intro i n
    exact (Measure.map_apply md (mw i n)).symm.trans (hy i n)
  refine ⟨g,fun i n => (condExpKernel (B.val.base.L 1).μ
    (a.localInfo B 0 i)).measurable_coe (md (mw i n)),eq,?_⟩
  have cg (b : D.support) := (B.val.base.preserve (D.last 1 b)).quasiMeasurePreserving.ae eq
  filter_upwards [a.actual_binary_partners B sat closed ok card hd hξ reg ml ul,
    ae_all_iff.mpr cg] with w hb hc
  intro i j k ne χ hχ n m hn hm
  dsimp only
  rw [hc j i n,hc k i m]
  exact hb i j k ne χ hχ n m hn hm

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
