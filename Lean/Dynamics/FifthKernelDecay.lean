import Dynamics.FifthKernel
import Dynamics.FifthMean

/-! A converse to the invariant-square test. Conditional weak mixing
gives actual L¹ convergence of square averages, with only one of the
two inputs required to be centered. -/
open MeasureTheory Filter Topology Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative

theorem Decays.average {d : ℕ → ℝ} (h : Decays d) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ i ∈ range n, d i) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity), eventually_gt_atTop 0] with n hn hp
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  exact (inv_mul_lt_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    (lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans hn)
      (mul_lt_mul_of_pos_left (half_lt_self hε) (by positivity)))

theorem average_L1_of_auto {Z : Type} [MeasurableSpace Z] {ν : Measure Z}
    [IsProbabilityMeasure ν] {S : Z → Z} (hs : MeasurePreserving S ν ν)
    {F : Z → ℝ} (hf : MemLp F 2 ν)
    (ha : Decays (fun n => ∫ z, F (S^[n] z) * F z ∂ν)) :
    Tendsto (fun N : ℕ => ∫ z, ‖(N:ℝ)⁻¹ * ∑ n ∈ range N, F (S^[n] z)‖ ∂ν)
      atTop (𝓝 0) := by
  let U := Lp.compMeasurePreservingₗᵢ ℝ S hs (p := 2) (E := ℝ)
  let A := U.toContinuousLinearMap
  have hn : ‖A‖ ≤ 1 := by
    apply A.opNorm_le_bound zero_le_one
    intro v
    change ‖U v‖ ≤ 1 * ‖v‖
    rw [U.norm_map, one_mul]
  let f := hf.toLp F
  have hiter (n : ℕ) : ∀ᵐ z ∂ν, A^[n] f z = F (S^[n] z) := by
    induction n with
    | zero => exact hf.coeFn_toLp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      filter_upwards [Lp.coeFn_compMeasurePreserving (A^[n] f) hs,
        hs.quasiMeasurePreserving.tendsto_ae.eventually ih] with z hz he
      exact hz.trans he
  let K := LinearMap.eqLocus A 1
  let p := K.orthogonalProjection f
  have hav := A.tendsto_birkhoffAverage_orthogonalProjection hn f
  have hzero : ⟪f,(p : Lp ℝ 2 ν)⟫_ℝ = 0 := by
    refine tendsto_nhds_unique ((tendsto_const_nhds (x := f)).inner (𝕜 := ℝ) hav) ?_
    refine ha.average.congr fun N => ?_
    simp only [birkhoffAverage, birkhoffSum, id_eq, inner_smul_right, inner_sum]
    apply congrArg ((N:ℝ)⁻¹ * ·)
    refine sum_congr rfl fun n _ => ?_
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hiter n, hf.coeFn_toLp] with z hz he
    change _ = ⟪hf.toLp F z, A^[n] f z⟫_ℝ
    simp [RCLike.inner_apply, hz, he]
  have hp : p = 0 := inner_self_eq_zero.mp
    ((K.inner_orthogonalProjection_eq_of_mem_right p f).trans hzero)
  change Tendsto _ atTop (𝓝 (p : Lp ℝ 2 ν)) at hav
  rw [hp, Submodule.coe_zero] at hav
  have lim := hav.norm
  rw [norm_zero] at lim
  refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun N => ?_) lim
  let u := birkhoffAverage ℝ A id N f
  have hsums (k : ℕ) : ∀ᵐ z ∂ν, (∑ n ∈ range k, A^[n] f) z =
      ∑ n ∈ range k, F (S^[n] z) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ n ∈ range k, A^[n] f) (A^[k] f), ih, hiter k]
        with z hz hz' hk
      simp only [hz, Pi.add_apply, hz', hk]
  have hu : ∀ᵐ z ∂ν, u z = (N:ℝ)⁻¹ * ∑ n ∈ range N, F (S^[n] z) := by
    filter_upwards [Lp.coeFn_smul (N:ℝ)⁻¹ (∑ n ∈ range N, A^[n] f), hsums N] with z hz hs'
    exact hz.trans (congrArg ((N:ℝ)⁻¹ * ·) hs')
  calc
    _ = ∫ z, ‖u z‖ ∂ν := integral_congr_ae (hu.mono fun _ hz => congrArg norm hz.symm)
    _ ≤ ‖u‖ := by
      rw [integral_norm_eq_lintegral_enorm (Lp.memLp u).1, ← eLpNorm_one_eq_lintegral_enorm,
        Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp u).2.ne
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.memLp u).1)

variable {Ω : Type} {Q R : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Only the second observable needs to be centered. The first can be
arbitrary, since it multiplies the conditional correlation in the square formula. -/
theorem WeakOver.square_cross {T : Ω → Ω} (mix : WeakOver μ (fun n => T^[n]) R Q)
    (hQ : Q ≤ m) (hR : R ≤ m) (ht : MeasurePreserving T μ μ)
    {f g : Ω → ℝ} (hf : StronglyMeasurable[R] f) (hg : StronglyMeasurable g)
    (bf : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (bg : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖g x‖ ≤ C)
    (cf : μ[f|Q] =ᵐ[μ] 0) :
    Decays (fun n => ∫ z : Ω × Ω,
      (g ((Prod.map T T)^[n] z).1 * f ((Prod.map T T)^[n] z).2) *
      (g z.1 * f z.2) ∂square μ Q) := by
  have mixf := mix f f hf hf bf bf cf
  obtain ⟨C,bc⟩ := bf
  obtain ⟨D,bd⟩ := bg
  have p₁ := square_fst (μ := μ) hQ
  have p₂ := square_snd (μ := μ) hQ
  refine (mixf.mul (D * D)).mono fun n => ?_
  let w := (f ∘ T^[n]) * f
  let v := (g ∘ T^[n]) * g
  have pw : StronglyMeasurable w :=
    ((hf.mono hR).comp_measurable (ht.iterate n).measurable).mul (hf.mono hR)
  have pv : StronglyMeasurable v := (hg.comp_measurable (ht.iterate n).measurable).mul hg
  have bw : ∀ᵐ x ∂μ, ‖w x‖ ≤ C * C := by
    filter_upwards [(ht.iterate n).quasiMeasurePreserving.tendsto_ae.eventually bc,bc] with x hx hx'
    rw [show w x = f (T^[n] x) * f x from rfl,norm_mul]
    exact mul_le_mul hx hx' (norm_nonneg _) ((norm_nonneg _).trans hx)
  have bv : ∀ᵐ x ∂μ, ‖v x‖ ≤ D * D := by
    filter_upwards [(ht.iterate n).quasiMeasurePreserving.tendsto_ae.eventually bd,bd] with x hx hx'
    rw [show v x = g (T^[n] x) * g x from rfl,norm_mul]
    exact mul_le_mul hx hx' (norm_nonneg _) ((norm_nonneg _).trans hx)
  have iw : Integrable w μ := (integrable_const _).mono' pw.aestronglyMeasurable bw
  have ip : Integrable (fun z : Ω × Ω => v z.1 * w z.2) (square μ Q) :=
    ((p₂.integrable_comp iw.1).mpr iw).bdd_mul'
      (pv.comp_measurable measurable_fst).aestronglyMeasurable
      (p₁.quasiMeasurePreserving.tendsto_ae.eventually bv)
  have step (k : ℕ) (z : Ω × Ω) :
      (Prod.map T T)^[k] z = (T^[k] z.1, T^[k] z.2) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, Prod.map_apply]
  have eq : (fun z : Ω × Ω =>
      (g ((Prod.map T T)^[n] z).1 * f ((Prod.map T T)^[n] z).2) * (g z.1 * f z.2)) =
      fun z => v z.1 * w z.2 := by
    ext z
    simp only [step, v,w, Pi.mul_apply, Function.comp_apply]
    exact mul_mul_mul_comm _ _ _ _
  rw [eq, square_mixed hQ iw ip, ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le
    ((integrable_condExp (f := w) (μ := μ) (m := Q)).norm.const_mul (D * D)) ?_) ?_
  · filter_upwards [bv] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  · rw [integral_const_mul]
    exact le_abs_self _

theorem WeakOver.square_L1 {T : Ω → Ω} (mix : WeakOver μ (fun n => T^[n]) R Q)
    (hQ : Q ≤ m) (hR : R ≤ m) (ht : MeasurePreserving T μ μ)
    (hs : MeasurePreserving (Prod.map T T) (square μ Q) (square μ Q))
    {f g : Ω → ℝ} (hf : StronglyMeasurable[R] f) (hg : StronglyMeasurable g)
    (bf : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (bg : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖g x‖ ≤ C)
    (cf : μ[f|Q] =ᵐ[μ] 0) :
    Tendsto (fun N : ℕ => ∫ z : Ω × Ω,
      ‖(N:ℝ)⁻¹ * ∑ n ∈ range N, g (T^[n] z.1) * f (T^[n] z.2)‖ ∂square μ Q)
      atTop (𝓝 0) := by
  have ha := mix.square_cross hQ hR ht hf hg bf bg cf
  obtain ⟨C,bc⟩ := bf
  obtain ⟨D,bd⟩ := bg
  have hm : MemLp (fun z : Ω × Ω => g z.1 * f z.2) 2 (square μ Q) := by
    refine MemLp.of_bound ((hg.comp_measurable measurable_fst).mul
      ((hf.mono hR).comp_measurable measurable_snd)).aestronglyMeasurable (D * C) ?_
    filter_upwards [(square_fst hQ).quasiMeasurePreserving.tendsto_ae.eventually bd,
      (square_snd hQ).quasiMeasurePreserving.tendsto_ae.eventually bc] with p hl hr
    rw [norm_mul]
    exact mul_le_mul hl hr (norm_nonneg _) ((norm_nonneg _).trans hl)
  have step (n : ℕ) (z : Ω × Ω) :
      (Prod.map T T)^[n] z = (T^[n] z.1, T^[n] z.2) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, Prod.map_apply]
  simpa only [step] using average_L1_of_auto hs hm ha

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
