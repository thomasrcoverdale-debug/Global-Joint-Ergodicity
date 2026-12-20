import Dynamics.JOneGood
import Dynamics.JOneBase
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {V : Equiv.Perm X}

open Function
theorem extend_centered (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (i : ι) {f : ι → X → ℂ} (hf : ∀ j, BM (f j))
    (ha : ∀ j, j ≠ i → Approx μ (U j) (f j))
    (step : ∀ g : ι → X → ℂ, (∀ j, BM (g j)) →
      (∀ j, j ≠ i → Eigen μ (U j) (g j)) → (∫ x, g i x ∂μ) = 0 → Good μ ρ U g) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  classical
  have hu j := Pres.of_ergodic (he j) (hi j)
  apply Good.sq _ hl hu hf
  apply good_except hl hu i hf ha
  intro g hg eg
  let a := centerFn μ (g i)
  let b := fun _ : X => ∫ y, g i y ∂μ
  have hga : BM a := center_bm μ (hg i)
  have hgb : Eigen μ (U i) b := Eigen.const _ _ _
  have t : Good μ ρ U (update g i a) := by
    refine step _ (bm_update hg i hga) ?_ ?_
    · intro j hj
      rw [update_of_ne hj]
      exact eg j hj
    · rw [update_self]
      exact center_vanish μ (hg i)
  have s : Good μ ρ U (update g i b) := by
    apply good_eigen hl hc hu he
    intro j
    by_cases e : j = i
    · subst j; rwa [update_self]
    · rw [update_of_ne e]; exact eg j e
  have eq : update g i (a+b) = g := by
    have h : a+b = g i := by ext x; simp [a,b,centerFn]
    rw [h,update_eq_self]
  unfold Good at *
  refine squeeze_zero (fun n => err_ge μ _ U g) ?_ (show Tendsto
    (fun n => err μ (ρ n) U (update g i a) + err μ (ρ n) U (update g i b)) atTop (𝓝 0)
      from by simpa using t.add s)
  intro n
  simpa only [eq] using (hl n).err_add hu hg i hga hgb.1
end Dynamics.JointRotation
