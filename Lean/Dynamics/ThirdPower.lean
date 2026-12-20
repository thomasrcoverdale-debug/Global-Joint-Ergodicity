import Dynamics.ThirdBalance
import Dynamics.NextFactorMixed
import Dynamics.AdvanceFullWeights

/-! The exceptional marginal must have the same qualitative weak limits of
powers in all its cyclic spaces. A test of one input at a time does not
provide this restriction. -/
open Filter Topology Finset MeasureTheory
open scoped ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Diagonal
set_option maxHeartbeats 600000
variable {ι X : Type} {s : Finset (Slots ι)} {c : Slots ι → ℂ}

theorem scalar_dichotomy (big : 3 ≤ s.card)
    (eq : ∀ j ∈ s, c j = ∏ l ∈ s.erase j, conj (c l)) :
    (∀ j ∈ s, c j = 0) ∨ (∀ j ∈ s, ‖c j‖ = 1) := by
  have sq (j) (hj : j ∈ s) : ‖c j‖ ^ 2 = ∏ l ∈ s, ‖c l‖ := by
    have z := congrArg norm (eq j hj)
    simp only [norm_prod,Complex.norm_conj] at z
    rw [pow_two,← mul_prod_erase s (fun l => ‖c l‖) hj,← z]
  by_cases h : ∀ j ∈ s, c j = 0
  · exact .inl h
  right
  push_neg at h
  obtain ⟨k,hk,ne⟩ := h
  have same (j) (hj : j ∈ s) : ‖c j‖ = ‖c k‖ := by
    have e := (sq j hj).trans (sq k hk).symm
    nlinarith [norm_nonneg (c j), norm_nonneg (c k)]
  have rel := congrArg norm (eq k hk)
  simp only [norm_prod,Complex.norm_conj] at rel
  have powers : ‖c k‖ = ‖c k‖ ^ (s.card-1) := by
    refine rel.trans ?_
    rw [← card_erase_of_mem hk,← prod_const]
    exact prod_congr rfl fun j hj => same j (mem_of_mem_erase hj)
  have pos := norm_pos_iff.mpr ne
  have hi : 1 < s.card - 1 := by omega
  have one : ‖c k‖ = 1 := by
    rcases lt_trichotomy ‖c k‖ 1 with l|e|g
    · exact ((pow_lt_self_of_lt_one₀ pos l hi).ne powers.symm).elim
    · exact e
    · have z := pow_lt_pow_right₀ g hi
      rw [pow_one] at z
      exact (z.ne powers).elim
  exact fun j hj => (same j hj).trans one

variable [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}

/-- The condition concerns only the source dynamics. The integers and the
direction may depend on the finite list. The same powers must work throughout. -/
def PowerSeparation (μ : Measure X) (U : ι → Equiv.Perm X) : Prop :=
  ∀ (s : Finset (Slots ι)), 3 ≤ s.card → ∀ v : Tests ι X,
    (∀ j, Measurable (v j)) → (∀ j x, ‖v j x‖ ≤ 1) →
    (∀ j ∈ s, ∀ i, Dispersed μ (U i) (v j)) →
    ∃ (i : ι) (n : ℕ → ℤ) (c : Slots ι → ℂ),
      (∀ j ∈ s, Scales μ (U i) (v j) n (c j)) ∧
      (∃ j ∈ s, c j ≠ 0) ∧ (∃ j ∈ s, ‖c j‖ ≠ 1)

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem PowerSeparation.of_scalar {i : ι} {n : ℕ → ℤ} {c : ℂ}
    (low : 0 < ‖c‖) (high : ‖c‖ < 1)
    (h : ∀ f : X → ℂ, Measurable f → (∀ x, ‖f x‖ ≤ 1) → Dispersed μ (U i) f →
      Scales μ (U i) f n c) : PowerSeparation μ U := by
  intro s big v hv bv hd
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < s.card by omega)
  exact ⟨i,n,fun _ => c,fun l hl => h _ (hv l) (bv l) (hd l hl i),
    ⟨j,hj,norm_pos_iff.mp low⟩,j,hj,high.ne⟩

theorem Minimal.power_failure (hs : Minimal μ U ρ u s)
    (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j))
    (pure : PureTests μ U ρ) : ¬ PowerSeparation μ U := by
  intro h
  obtain ⟨v,hv,bv,off,nz⟩ := hs.off_witness hl he hi co pure
  have hu i := Pres.of_ergodic (he i) (hi i)
  obtain ⟨i,n,c,lim,⟨j,hj,ne⟩,k,hk,lt⟩ := h s hs.2.1 v hv bv (fun l hl a =>
    ((off l hl a).spectrum (hu a) ⟨hv l,1,zero_le_one,bv l⟩).dispersed)
  rcases scalar_dichotomy hs.2.1 (c := c) (fun _ h' => hs.balance hl hu co hv bv nz lim h')
    with z|one
  · exact ne (z j hj)
  · exact lt (one k hk)

theorem PowerSeparation.ordinary (h : PowerSeparation μ U)
    (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j))
    (pair : PairTests μ U ρ) (pure : PureTests μ U ρ) : Ordinary μ U ρ := by
  intro f mf bf
  have bm (i) : BM (f i) := ⟨mf i,1,zero_le_one,bf i⟩
  refine first_of_doubled hl he hi bm bf ?_
  by_contra bad
  obtain ⟨u,s,hs⟩ := minimal hl (fun i => Pres.of_ergodic (he i) (hi i)) pair bm bad
  exact hs.power_failure hl he hi co pure h

end Dynamics.JointRotation.Join
