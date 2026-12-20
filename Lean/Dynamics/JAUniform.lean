import Dynamics.JLabels
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

variable {G M : Type} [CommGroup G] [AddCommGroup M] [DistribMulAction G M] [FaithfulSMul G M]
  [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ρ : ℕ → Times ι → ℝ}

/-- Weighted cancellation from a genuine moving-label criterion.
There is no common-lift, profinite-test, or rotation-box input. -/
theorem weighted_of_labels (h : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    {F : Times ι → X → ℂ} (hf : ∀ m, Measurable (F m)) (hb : ∀ m x, ‖F m x‖ ≤ 1)
    (a : ι → G) (u : ι → M) (i : ι) (inf : (Set.range fun n : ℤ => (a i ^ n) • u i).Infinite)
    (orth : ∀ p : PairTimes ι, (∑ j, (a j ^ p.1 j) • u j) ≠
      (∑ j, (a j ^ p.2 j) • u j) → covariance μ F 0 p = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : Times ι → ℂ, (∀ m, ‖w m‖ ≤ 1) → wError μ (ρ n) F w < ε := by
  apply weighted_of_small_sets h hc hf hb _ ε hε
  intro δ hδ
  refine labeled_small (Function.Embedding.refl _) (Sum.elim a a)
    (Sum.elim u (fun j => -u j)) (Sum.inl i) inf ?_
  intro p hp
  have eq : (∑ j, (a j ^ p.1 j) • u j) = ∑ j, (a j ^ p.2 j) • u j := by
    apply Classical.byContradiction
    intro hne
    change δ ≤ ‖covariance μ F 0 p‖ ^ 2 at hp
    simp only [orth p hne, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hp
    exact (not_le.mpr hδ) hp
  simp only [Fintype.sum_sum_type, Function.Embedding.refl_apply, slot, Sum.elim_inl,
    Sum.elim_inr,smul_neg,Finset.sum_neg_distrib,eq,add_neg_cancel]

end Dynamics.JointRotation

