import Dynamics.JoinLaw

/-! Section 4.1 in a compact shift factor of the original source.
The witness is a countably additive probability measure. Every discarded
coordinate can be ignored, so the nonproduct marginal on the retained set
has product proper marginals. -/

open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

theorem minimal_law (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (co : ∀ i j, Commute (U i) (U j)) (hp : PairTests μ U ρ)
    {f : ι → X → ℂ} (hf : ∀ i, BM (f i)) (bad : ¬ Doubled μ U ρ f) :
    ∃ (u : Ultrafilter ℕ) (s : Finset (Slots ι)) (v : Tests ι X)
      (R : ℝ) (hb : ∀ j x, ‖v j x‖ ≤ R) (ν : Measure (Slots ι → Model U R)),
      Minimal μ U ρ u s ∧ (∀ j, BM (v j)) ∧ (∀ j ∈ s, (∫ x, v j x ∂μ) = 0) ∧
      IsProbabilityMeasure ν ∧ GraphLimit μ U ρ u (encode U hb) ν ∧
      (∀ j, ν.map (fun y => y j) = μ.map (encode U hb)) ∧
      (∀ i m, MeasurePreserving (fun y : Slots ι → Model U R =>
        fun j => shift (generator U i ^ (m : ℤ)) (y j)) ν ν) ∧
      (∀ t, t ⊂ s → ∀ F : Slots ι → Model U R → ℂ, (∀ j, Continuous (F j)) →
        (∫ y, ∏ j ∈ t, F j (y j) ∂ν) = ∏ j ∈ t, ∫ x, F j (encode U hb x) ∂μ) ∧
      (∫ y, ∏ j ∈ s, sensor j (y j) ∂ν) ≠ 0 := by
  obtain ⟨u,s,hs⟩ := minimal hl hu hp hf bad
  obtain ⟨v,hv,hz,ne⟩ := hs.centered hl hu
  obtain ⟨R,hb⟩ := uniform_bound hv
  letI : CompactSpace (Metric.closedBall (0:ℂ) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc := enc_meas hu hv hb
  obtain ⟨ν,hν,hg⟩ := graph_limit hl hu hc u
  refine ⟨u,s,v,R,hb,ν,hs,hv,hz,hν,hg,hg.marginal hc hl hu hs.1,
    ?_,fun t ht => hg.product hc hs.1 (hs.2.2.1 t ht),?_⟩
  · intro i m
    apply hg.invariant hu co i m _ (shift_cont _)
    intro x
    rw [← enc_shift]
    rw [Subgroup.coe_zpow]
    rfl
  · rw [hg.tensors s sensor sensor_cont]
    exact ne

end Dynamics.JointRotation.Join
