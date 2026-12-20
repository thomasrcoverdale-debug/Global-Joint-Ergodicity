import Dynamics.JRotationPure

open Filter MeasureTheory Topology Function
noncomputable section
namespace Dynamics.JointRotation

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {U : ι → Equiv.Perm X} {f : ι → X → ℂ} {ρ : ℕ → (ι → ℤ) → ℝ}

/-- Replace eigenfunctions by their bounded L¹ closure in any selected
coordinates. The other coordinates remain arbitrary bounded measurable inputs. -/
theorem good_on_slots (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (P : ι → Prop) (hf : ∀ i, BM (f i)) (ha : ∀ i, P i → Approx μ (U i) (f i))
    (step : ∀ g : ι → X → ℂ, (∀ j, BM (g j)) →
      (∀ j, P j → Eigen μ (U j) (g j)) → Good μ ρ U g) : Good μ ρ U f := by
  classical
  suffices hh : ∀ S : Finset ι, ∀ y : ι → X → ℂ, (∀ i, BM (y i)) →
      (∀ i, P i → Approx μ (U i) (y i)) →
      (∀ i ∉ S, P i → Eigen μ (U i) (y i)) → Good μ ρ U y by
    exact hh Finset.univ f hf ha (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y hy _ he
    exact step y hy (fun i => he i (by simp))
  | @insert i S _ ih =>
    intro y hy hp he
    by_cases hi : P i
    · apply good_slot hl hu hy i (hp i hi)
      intro g hg
      apply ih
      · intro j
        by_cases h : j = i
        · rw [h, update_self]
          exact hg.1
        · rw [update_of_ne h]
          exact hy j
      · intro j hj
        by_cases h : j = i
        · rw [h, update_self]
          exact (Poly.atom hg).approx
        · rw [update_of_ne h]
          exact hp j hj
      · intro j hj hP
        by_cases h : j = i
        · rw [h, update_self]
          exact hg
        · rw [update_of_ne h]
          exact he j (by simp [hj,h]) hP
    · apply ih y hy hp
      intro j hj hP
      have h : j ≠ i := fun e => hi (e ▸ hP)
      exact he j (by simp [hj,h]) hP

/-- One exceptional coordinate needs no spectral approximation. -/
theorem good_except (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (a : ι) (hf : ∀ i, BM (f i)) (ha : ∀ i, i ≠ a → Approx μ (U i) (f i))
    (step : ∀ g : ι → X → ℂ, (∀ j, BM (g j)) →
      (∀ j, j ≠ a → Eigen μ (U j) (g j)) → Good μ ρ U g) : Good μ ρ U f :=
  good_on_slots hl hu (fun i => i ≠ a) hf ha step

end Dynamics.JointRotation
