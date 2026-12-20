import Mixed.ExtendLp

/-! Square-integrability of the averages and their target, and conversion from
a vanishing mean square error to convergence in the L² seminorm. -/

open MeasureTheory MeasurableSpace Filter Topology Finset
open scoped Classical ENNReal
noncomputable section
namespace Mixed

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T S : X → X} {d : ℕ → ℕ}

/-- Explicit membership in L² together with convergence in its extended norm. -/
def L2Limit (μ : Measure X) (T S : X → X) (d : ℕ → ℕ) (f g : Lp ℂ ∞ μ) : Prop :=
  let F := fun (N : ℕ) (x : X) => (∑ n ∈ range N,
    f (T^[n+1] x) * g (S^[d (n+1)] x)) / (N:ℂ)
  let P := fun x => μ[(⇑f)|invariants T] x * μ[(⇑g)|invariants S] x
  (∀ N, MemLp (F N) 2 μ) ∧ MemLp P 2 μ ∧
    Tendsto (fun N => eLpNorm (fun x => F N x - P x) 2 μ) atTop (𝓝 0)

theorem normLimit (ht : MeasurePreserving T μ μ) (hs : MeasurePreserving S μ μ)
    (f g : Lp ℂ ∞ μ)
    (lim : Tendsto (fun N : ℕ => ∫ x, ‖(∑ n ∈ range N, f (T^[n+1] x) *
      g (S^[d (n+1)] x)) / (N:ℂ) -
      μ[(⇑f)|invariants T] x * μ[(⇑g)|invariants S] x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    L2Limit μ T S d f g := by
  let F := fun (N : ℕ) (x : X) => (∑ n ∈ range N,
    f (T^[n+1] x) * g (S^[d (n+1)] x)) / (N:ℂ)
  let P := fun x => μ[(⇑f)|invariants T] x * μ[(⇑g)|invariants S] x
  have hP : MemLp P 2 μ := Extend.target_mem T S f g
  have hF (N : ℕ) : MemLp (F N) 2 μ := Extend.avg_mem ht hs d f g N
  refine ⟨hF,hP,?_⟩
  have e (N : ℕ) : eLpNorm (fun x => F N x - P x) 2 μ =
      ENNReal.ofReal ((∫ x, ‖F N x - P x‖ ^ 2 ∂μ) ^ (2:ℝ)⁻¹) := by
    simpa only [Pi.sub_apply, ENNReal.toReal_ofNat, Real.rpow_two]
      using ((hF N).sub hP).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  change Tendsto (fun N => eLpNorm (fun x => F N x - P x) 2 μ) atTop (𝓝 0)
  simp_rw [e]
  simpa only [Real.zero_rpow (by norm_num : (2:ℝ)⁻¹ ≠ 0), ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (lim.rpow_const (Or.inr (by positivity : 0 ≤ (2:ℝ)⁻¹)))

end Mixed
