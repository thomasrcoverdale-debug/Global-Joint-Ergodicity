import Dynamics.EightCartesianNecessary
import Dynamics.NextFactor
import Dynamics.NextFixed

/-! # The individual test frequencies are exactly the L² eigenvalues

A bounded representative in the definition of the test set places no
restriction on the possible frequencies. Compress a nonzero eigenvector
radially, using the same map on each ergodic component. -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Cartesian
open Convergence Diagonal Diagonal.Coding

variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

theorem test_frequency {T : Equiv.Perm X} (ht : Pres μ T) {z : Circle} :
    z ∈ eigenSet μ T ↔ hasFreq μ T z := by
  refine ⟨actual_of_mem ht,?_⟩
  rintro ⟨v,ne,hv⟩
  let f (x : X) := compress (v x)
  have mf : Measurable f := compress_meas.comp (Lp.stronglyMeasurable v).measurable
  have bound (x : X) : ‖(f x : ℂ)‖ ≤ 1 := by
    simpa only [dist_zero_right] using Metric.mem_closedBall.mp (f x).property
  refine Or.inr ⟨fun x => (f x : ℂ),⟨measurable_subtype_coe.comp mf,1,zero_le_one,bound⟩,?_,?_⟩
  · intro h
    apply ne
    apply Lp.ext
    filter_upwards [h,Lp.coeFn_zero ℂ 2 μ] with x hx hz
    have rec : (f x : ℂ) / Complex.ofReal (1 - ‖(f x : ℂ)‖) = v x := recover_compress (v x)
    rw [← rec,hx,hz,zero_div]
    rfl
  · apply eigen_iterate (g := fun x => (f x : ℂ)) (z := z) ht
    filter_upwards [hv] with x hx
    simp only [f,hx,compress_mul]

theorem cancellation_l2_iff [Fintype ι] (hu : ∀ i, Pres μ (U i)) :
    CancelsOn (eigenProduct μ U) ρ ↔
      ∀ z : ι → Circle, (∀ i, hasFreq μ (U i) (z i)) → z ≠ 1 →
        Tendsto (fun n => fourier (ρ n) z) atTop (𝓝 0) := by
  constructor
  · exact fun h z hz => h z (fun i => (test_frequency (hu i)).mpr (hz i))
  · exact fun h z hz => h z (fun i => (test_frequency (hu i)).mp (hz i))

theorem weak_l2_frequencies [Fintype ι] (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (hw : Weak μ U ρ) (z : ι → Circle) (hz : ∀ i, hasFreq μ (U i) (z i)) (ne : z ≠ 1) :
    Tendsto (fun n => fourier (ρ n) z) atTop (𝓝 0) :=
  (cancellation_l2_iff hu).mp (necessary hl hu hw) z hz ne

end Dynamics.JointRotation.Cartesian
