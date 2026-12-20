import Dynamics.JEquidist
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

/-! # Fourier cancellation rules out concentration on small compact targets
The construction uses two independent samples of the same law, without finite-support
or absolute continuity assumptions on that law. -/
variable {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {ρ : ℕ → Times ι → ℝ}

theorem double_haar (h : ∀ n, Law (ρ n)) (hc : Cancels ρ) {a b : ι → K}
    (hd : DenseRange (walk a b)) (sep : separates K) (f : C(K,ℂ)) :
    Tendsto (fun n => expect (twice (ρ n)) (fun m => f (walk a b m)))
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg,he⟩ := poly_dense sep f (ε/3) (by positivity)
  have ht := Metric.tendsto_nhds.mp (test_poly (μ := μ) h hc hd hg) (ε/3) (by positivity)
  filter_upwards [ht] with n hn
  have hb (x : K) : ‖f x - g x‖ ≤ ε / 3 := ((f-g).norm_coe_le_norm x).trans he.le
  have hi : dist (∫ x, g x ∂μ) (∫ x, f x ∂μ) ≤ ε/3 := by
    rw [dist_comm,dist_eq_norm,←integral_sub (compact_int f) (compact_int g)]
    simpa using (norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x - g x)
      (ae_of_all _ hb))
  have hs : dist (expect (twice (ρ n)) fun m => f (walk a b m))
      (expect (twice (ρ n)) fun m => g (walk a b m)) ≤ ε/3 := by
    rw [dist_eq_norm,expect,expect,←(eval_sum h a b n f).tsum_sub (eval_sum h a b n g)]
    simp only [←mul_sub]
    exact (bounded_sum (double_prob (q := ρ n) (h n))
      (f := fun m => f (walk a b m) - g (walk a b m)) (fun m => hb _)).2
  exact (dist_triangle4 _ _ _ _).trans_lt
    (show dist (expect (twice (ρ n)) fun m => f (walk a b m))
      (expect (twice (ρ n)) fun m => g (walk a b m)) +
      dist (expect (twice (ρ n)) fun m => g (walk a b m)) (∫ x, g x ∂μ) +
      dist (∫ x, g x ∂μ) (∫ x, f x ∂μ) < ε from by linarith)

