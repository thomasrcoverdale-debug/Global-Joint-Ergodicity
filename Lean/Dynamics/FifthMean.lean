import Dynamics.NextDistalStep
import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-!
# Relative weak mixing from the invariant kernels on the relative square

The real Hilbert-space mean ergodic theorem computes Cesàro averages on
the square. The hypothesis below only tests the self-tensor of each
centered function, and only against invariant square-integrable kernels.
-/

open MeasureTheory Filter Topology Finset
open scoped InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative

/-- An observable orthogonal to every invariant function has vanishing
Cesàro correlations with every square-integrable test. -/
theorem mean_of_invariant_orthogonal {Z : Type} [MeasurableSpace Z] {ν : Measure Z}
    {S : Z → Z} (hs : MeasurePreserving S ν ν) {F G : Z → ℝ}
    (hf : MemLp F 2 ν) (hg : MemLp G 2 ν)
    (ortho : ∀ h : Lp ℝ 2 ν, (∀ᵐ z ∂ν, h (S z) = h z) →
      (∫ z, h z * F z ∂ν) = 0) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, ∫ z, F (S^[n] z) * G z ∂ν)
      atTop (𝓝 0) := by
  let U := Lp.compMeasurePreservingₗᵢ ℝ S hs (p := 2) (E := ℝ)
  let A := U.toContinuousLinearMap
  have hn : ‖A‖ ≤ 1 := by
    apply A.opNorm_le_bound zero_le_one
    intro v
    change ‖U v‖ ≤ 1 * ‖v‖
    rw [U.norm_map, one_mul]
  let f := hf.toLp F
  let g := hg.toLp G
  have happ (v : Lp ℝ 2 ν) : ∀ᵐ z ∂ν, A v z = v (S z) :=
    Lp.coeFn_compMeasurePreserving v hs
  have hp : ((LinearMap.eqLocus A 1).orthogonalProjection f : Lp ℝ 2 ν) = 0 := by
    apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
    intro v hv
    have eq : A v = v := hv
    have he := happ v
    rw [eq] at he
    rw [sub_zero, L2.inner_def, ← ortho v (he.mono fun _ h => h.symm)]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with z hz
    change ⟪hf.toLp F z, v z⟫_ℝ = _
    simp [RCLike.inner_apply, hz]
  have hiter (n : ℕ) : ∀ᵐ z ∂ν, A^[n] f z = F (S^[n] z) := by
    induction n with
    | zero => exact hf.coeFn_toLp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      filter_upwards [happ (A^[n] f), hs.quasiMeasurePreserving.tendsto_ae.eventually ih]
        with z hz he
      exact hz.trans he
  have hav := A.tendsto_birkhoffAverage_orthogonalProjection hn f
  rw [hp] at hav
  have h := (tendsto_const_nhds (x := g)).inner (𝕜 := ℝ) hav
  rw [inner_zero_right] at h
  refine h.congr fun N => ?_
  simp only [birkhoffAverage, birkhoffSum, id_eq, inner_smul_right, inner_sum]
  apply congrArg ((N : ℝ)⁻¹ * ·)
  refine sum_congr rfl fun n _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hiter n, hg.coeFn_toLp] with z hz he
  change ⟪hg.toLp G z, A^[n] f z⟫_ℝ = _
  simp [RCLike.inner_apply, hz, he]

variable {Ω : Type} {Q : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Measure (Ω × Ω)} [IsProbabilityMeasure ν] {T : Ω → Ω}

omit [IsProbabilityMeasure μ] in
/-- Self-tensors of bounded observables belong to L² for any joining. -/
theorem self_tensor_memLp (h₁ : MeasurePreserving Prod.fst ν μ)
    (h₂ : MeasurePreserving Prod.snd ν μ) {f : Ω → ℝ}
    (hf : StronglyMeasurable f) (bf : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    MemLp (fun p : Ω × Ω => f p.1 * f p.2) 2 ν := by
  obtain ⟨C, hb⟩ := bf
  refine MemLp.of_bound ((hf.comp_measurable measurable_fst).mul
    (hf.comp_measurable measurable_snd)).aestronglyMeasurable (C * C) ?_
  filter_upwards [h₁.quasiMeasurePreserving.tendsto_ae.eventually hb,
    h₂.quasiMeasurePreserving.tendsto_ae.eventually hb] with p hl hr
  rw [norm_mul]
  exact mul_le_mul hl hr (norm_nonneg _) ((norm_nonneg _).trans hl)

/-- The invariant-kernel criterion on any realization of the relative square. -/
theorem WeakOver.of_invariant_kernels (hq : Q ≤ m) (ht : MeasurePreserving T μ μ)
    (h₁ : MeasurePreserving Prod.fst ν μ) (h₂ : MeasurePreserving Prod.snd ν μ)
    (hs : MeasurePreserving (Prod.map T T) ν ν)
    (law : ∀ {f : Ω → ℝ}, Integrable f μ →
      Integrable (fun p : Ω × Ω => f p.1 * f p.2) ν →
      (∫ p, f p.1 * f p.2 ∂ν) = ∫ x, (μ[f|Q] x)^2 ∂μ)
    (ortho : ∀ f : Ω → ℝ, StronglyMeasurable f → (∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) →
      μ[f|Q] =ᵐ[μ] 0 → ∀ h : Lp ℝ 2 ν, (∀ᵐ p ∂ν, h (T p.1, T p.2) = h p) →
      (∫ p, h p * (f p.1 * f p.2) ∂ν) = 0) :
    WeakOver μ (fun n => T^[n]) m Q := by
  apply WeakOver.of_squares
  intro f g hf hg bf bg cf
  have hav := mean_of_invariant_orthogonal hs
    (self_tensor_memLp h₁ h₂ hf bf) (self_tensor_memLp h₁ h₂ hg bg) (ortho f hf bf cf)
  obtain ⟨C, hb⟩ := bf
  obtain ⟨D, hd⟩ := bg
  let w (n : ℕ) := (f ∘ T^[n]) * g
  have hw (n) : StronglyMeasurable (w n) := (hf.comp_measurable (ht.iterate n).measurable).mul hg
  have bw (n) : ∀ᵐ x ∂μ, ‖w n x‖ ≤ C * D := by
    filter_upwards [(ht.iterate n).quasiMeasurePreserving.tendsto_ae.eventually hb, hd]
      with x hx hy
    simp only [w, Pi.mul_apply, Function.comp_apply, norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have iw (n) : Integrable (w n) μ :=
    (integrable_const _).mono' (hw n).aestronglyMeasurable (bw n)
  refine ⟨fun n => MemLp.of_bound (stronglyMeasurable_condExp.mono hq).aestronglyMeasurable _
    (ce_bound hq (iw n) (bw n)), ?_⟩
  have step (n : ℕ) (p : Ω × Ω) :
      (Prod.map T T)^[n] p = (T^[n] p.1, T^[n] p.2) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, Prod.map_apply]
  refine hav.congr fun N => ?_
  apply congrArg ((N : ℝ)⁻¹ * ·)
  refine sum_congr rfl fun n _ => ?_
  have pw := self_tensor_memLp h₁ h₂ (hw n) ⟨_, bw n⟩
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← law (iw n) (pw.integrable (by norm_num))]
  refine integral_congr_ae ?_
  filter_upwards with p
  simp only [w, step, Pi.mul_apply, Function.comp_apply]
  ring

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
