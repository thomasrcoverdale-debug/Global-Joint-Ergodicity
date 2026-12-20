import Dynamics.FifthKernelDecay

/-! A maximal inequality upgrades convergence in L¹ of ergodic
averages to almost sure convergence. The proof works on the relative
square without any ergodicity assumption on the individual fibres. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative

variable {Z : Type} [MeasurableSpace Z] {ν : Measure Z} {S : Z → Z} {F : Z → ℝ}

private theorem comp_integral (hs : MeasurePreserving S ν ν) (hf : Measurable F) :
    (∫ z, F (S z) ∂ν) = ∫ z, F z ∂ν := by
  have h := integral_map (μ := ν) hs.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hs.map_eq] at h
  exact h.symm

/-- If almost every trajectory has a strictly positive partial sum,
the observable has nonnegative integral. -/
theorem maximal_positive (hs : MeasurePreserving S ν ν) (hf : Measurable F)
    (hi : Integrable F ν) (hit : ∀ᵐ z ∂ν, ∃ n : ℕ, 0 < birkhoffSum S F n z) :
    0 ≤ ∫ z, F z ∂ν := by
  let p : ℕ → Z → ℝ := Nat.rec (motive := fun _ => Z → ℝ) (fun _ => 0)
    (fun _ prev z => max (F z + prev (S z)) 0)
  have step (n : ℕ) (z : Z) : p (n+1) z = max (F z + p n (S z)) 0 := rfl
  have pn (n : ℕ) (z : Z) : 0 ≤ p n z := by
    cases n
    · exact le_rfl
    · exact le_max_right _ _
  have pm (n : ℕ) : Measurable (p n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact (hf.add (ih.comp hs.measurable)).max measurable_const
  have pi' (n : ℕ) : Integrable (p n) ν := by
    induction n with
    | zero => exact integrable_zero _ _ _
    | succ n ih => exact (hi.add ((hs.integrable_comp ih.1).mpr ih)).pos_part
  have inc (z : Z) : Monotone fun n => p n z := by
    apply monotone_nat_of_le_succ
    intro n
    induction n generalizing z with
    | zero => exact pn 1 z
    | succ n ih =>
      rw [step (n+1),step n]
      exact max_le_max (add_le_add_left (ih (S z)) (F z)) le_rfl
  have lower (n : ℕ) (z : Z) : birkhoffSum S F n z ≤ p n z := by
    induction n generalizing z with
    | zero => simp only [birkhoffSum_zero]; exact pn 0 z
    | succ n ih =>
      rw [birkhoffSum_succ',step]
      exact le_max_of_le_left (add_le_add_left (ih (S z)) (F z))
  let e (n : ℕ) := {z | 0 < p (n+1) z}
  have me (n) : MeasurableSet (e n) := measurableSet_lt measurable_const (pm (n+1))
  have pos (n : ℕ) : 0 ≤ ∫ z, (e n).indicator F z ∂ν := by
    have ip := (hs.integrable_comp (pi' n).1).mpr (pi' n)
    have bound : (fun z => p (n+1) z - p n (S z)) ≤ (e n).indicator F := by
      intro z
      by_cases h : z ∈ e n
      · rw [Set.indicator_of_mem h]
        change 0 < p (n+1) z at h
        have hp : 0 ≤ F z + p n (S z) := by
          by_contra! he
          rw [step,max_eq_right he.le] at h
          exact (lt_irrefl _) h
        change p (n+1) z - p n (S z) ≤ F z
        rw [step n z, max_eq_left hp]
        exact (add_sub_cancel_right _ _).le
      · rw [Set.indicator_of_not_mem h]
        have h0 : p (n+1) z ≤ 0 := le_of_not_gt h
        exact sub_nonpos.mpr (h0.trans (pn n (S z)))
    refine le_trans ?_ (integral_mono ((pi' (n+1)).sub ip) (hi.indicator (me n)) bound)
    simp only [Pi.sub_apply]
    rw [integral_sub (pi' (n+1)) ip]
    apply sub_nonneg.mpr
    change (∫ z, p n (S z) ∂ν) ≤ _
    rw [comp_integral hs (pm n)]
    exact integral_mono (pi' n) (pi' (n+1)) (fun z => inc z (Nat.le_succ _))
  refine ge_of_tendsto (tendsto_integral_of_dominated_convergence
    (F := fun n => (e n).indicator F) (fun z => ‖F z‖)
    (fun n => (hf.indicator (me n)).aestronglyMeasurable) hi.norm
    (fun n => ae_of_all _ fun z => norm_indicator_le_norm_self _ _) ?_)
    (Eventually.of_forall pos)
  filter_upwards [hit] with z hz
  obtain ⟨k,hk⟩ := hz
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (Set.indicator_of_mem (s := e n)
    (show 0 < p (n+1) z from (hk.trans_le (lower k z)).trans_le
      (inc z (hn.trans (Nat.le_succ _)))) F).symm

variable [IsFiniteMeasure ν]

private theorem no_bad_tail (hs : MeasurePreserving S ν ν) (hf : Measurable F)
    (hi : Integrable F ν)
    (hz : Tendsto (fun N : ℕ => ∫ z, ‖(N:ℝ)⁻¹ * birkhoffSum S F N z‖ ∂ν) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᵐ z ∂ν, ∀ᶠ n : ℕ in atTop, (n:ℝ)⁻¹ * birkhoffSum S F n z < 2 * δ := by
  let G := fun z => F z - δ
  have mg : Measurable G := hf.sub measurable_const
  let B := {z | ∀ j : ℕ, ∃ n : ℕ, 0 < birkhoffSum S G n (S^[j] z)}
  have mb : MeasurableSet B := by
    simp only [B,Set.setOf_forall,Set.setOf_exists]
    refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const ?_
    exact Finset.measurable_sum _ fun k _ =>
      (mg.comp ((hs.iterate k).measurable.comp (hs.iterate j).measurable))
  have inv : B ⊆ S ⁻¹' B := by
    intro z hb j
    exact hb (j+1)
  have pre := hs.restrict_preimage mb
  have e := ae_eq_of_subset_of_measure_ge inv (hs.measure_preimage mb.nullMeasurableSet).le
    mb.nullMeasurableSet (measure_ne_top _ _)
  rw [← Measure.restrict_congr_set e] at pre
  have pos : 0 ≤ ∫ z in B, G z ∂ν := by
    refine maximal_positive pre mg (hi.sub (integrable_const δ)).integrableOn ?_
    filter_upwards [ae_restrict_mem mb] with z hb
    exact hb 0
  have hneg : (∫ z in B, F z ∂ν) ≤ 0 := by
    refine ge_of_tendsto hz ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    let A := fun z => (n:ℝ)⁻¹ * birkhoffSum S F n z
    have hfi (k : ℕ) : Integrable (fun z => F (S^[k] z)) ν :=
      ((hs.iterate k).integrable_comp hi.1).mpr hi
    have ha : Integrable A ν :=
      (integrable_finset_sum (range n) (fun k _ => hfi k)).const_mul _
    have eq : (∫ z in B, A z ∂ν) = ∫ z in B, F z ∂ν := by
      unfold A birkhoffSum
      rw [integral_const_mul,integral_finset_sum _ (fun k _ => (hfi k).integrableOn)]
      simp_rw [fun k => comp_integral (pre.iterate k) hf]
      rw [sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]
    rw [← eq]
    exact (integral_mono ha.integrableOn ha.norm.integrableOn (fun z => le_abs_self _)).trans
      (setIntegral_le_integral ha.norm (ae_of_all _ fun _ => norm_nonneg _))
  have null : ν B = 0 := by
    change 0 ≤ ∫ z in B, F z - δ ∂ν at pos
    rw [integral_sub hi.integrableOn (integrable_const δ),setIntegral_const,smul_eq_mul] at pos
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    refine le_antisymm ?_ measureReal_nonneg
    exact nonpos_of_mul_nonpos_left (le_trans (sub_nonneg.mp pos) hneg) hd
  have off : ∀ᵐ z ∂ν, z ∉ B := by simpa only [ae_iff,not_not,Set.setOf_mem_eq] using null
  filter_upwards [off] with z h
  change ¬ ∀ j : ℕ, ∃ n : ℕ, 0 < birkhoffSum S G n (S^[j] z) at h
  push_neg at h
  obtain ⟨j,hj⟩ := h
  have lim : Tendsto (fun n : ℕ => birkhoffSum S G j z / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop j,eventually_gt_atTop 0,lim.eventually (gt_mem_nhds hd)]
    with n hn hn' hr
  have hp : 0 < (n:ℝ) := by positivity
  have bound : birkhoffSum S G n z ≤ birkhoffSum S G j z := by
    rw [← Nat.add_sub_of_le hn, birkhoffSum_add]
    exact add_le_of_nonpos_right (hj _)
  have he : birkhoffSum S G n z = birkhoffSum S F n z - (n:ℝ) * δ := by
    simp [birkhoffSum, G, sum_sub_distrib]
  rw [he] at bound
  rw [inv_mul_lt_iff₀ hp]
  linarith [(div_lt_iff₀ hp).mp hr]

/-- For averages of iterates, convergence to zero in L¹ implies almost sure convergence. -/
theorem pointwise_of_L1 (hs : MeasurePreserving S ν ν) (hf : Measurable F)
    (hi : Integrable F ν)
    (hz : Tendsto (fun N : ℕ => ∫ z, ‖(N:ℝ)⁻¹ * birkhoffSum S F N z‖ ∂ν) atTop (𝓝 0)) :
    ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * birkhoffSum S F n z) atTop (𝓝 0) := by
  have neg (n : ℕ) (z : Z) : birkhoffSum S (-F) n z = -birkhoffSum S F n z := by
    simp [birkhoffSum]
  have hn : Tendsto (fun N : ℕ => ∫ z, ‖(N:ℝ)⁻¹ * birkhoffSum S (-F) N z‖ ∂ν) atTop (𝓝 0) := by
    simpa only [neg,mul_neg,norm_neg] using hz
  let d (k : ℕ) := 1 / ((k:ℝ) + 1)
  have hd (k : ℕ) : 0 < d k := by unfold d; positivity
  filter_upwards [ae_all_iff.mpr (fun k => no_bad_tail hs hf hi hz (hd k)),
    ae_all_iff.mpr (fun k => no_bad_tail hs hf.neg hi.neg hn (hd k))] with z hup hlo
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (half_pos hε))).exists
  have bound : 2 * d k < ε := by change d k < ε / 2 at hk; linarith
  filter_upwards [hup k,hlo k] with n h1 h2
  rw [dist_zero_right,Real.norm_eq_abs,abs_lt]
  change (n:ℝ)⁻¹ * birkhoffSum S (-F) n z < 2*d k at h2
  rw [neg,mul_neg] at h2
  exact ⟨neg_lt.mp (h2.trans bound),h1.trans bound⟩

variable {Ω : Type} {Q R : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The real cross products needed to assemble the complex marked square. -/
theorem WeakOver.square_pointwise {T : Ω → Ω} (mix : WeakOver μ (fun n => T^[n]) R Q)
    (hQ : Q ≤ m) (hR : R ≤ m) (ht : MeasurePreserving T μ μ)
    (hs : MeasurePreserving (Prod.map T T) (square μ Q) (square μ Q))
    {f g : Ω → ℝ} (hf : StronglyMeasurable[R] f) (hg : StronglyMeasurable g)
    (bf : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (bg : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖g x‖ ≤ C)
    (cf : μ[f|Q] =ᵐ[μ] 0) :
    ∀ᵐ z ∂square μ Q, Tendsto (fun N : ℕ =>
      (N:ℝ)⁻¹ * ∑ n ∈ range N, g (T^[n] z.1) * f (T^[n] z.2)) atTop (𝓝 0) := by
  have lim := mix.square_L1 hQ hR ht hs hf hg bf bg cf
  let H (z : Ω × Ω) := g z.1 * f z.2
  have mh : Measurable H := (hg.measurable.comp measurable_fst).mul
    ((hf.mono hR).measurable.comp measurable_snd)
  have ih : Integrable H (square μ Q) := by
    obtain ⟨C,bc⟩ := bf
    obtain ⟨D,bd⟩ := bg
    refine (integrable_const (D*C)).mono' mh.aestronglyMeasurable ?_
    filter_upwards [(square_fst hQ).quasiMeasurePreserving.tendsto_ae.eventually bd,
      (square_snd hQ).quasiMeasurePreserving.tendsto_ae.eventually bc] with p hl hr
    simp only [H,norm_mul]
    exact mul_le_mul hl hr (norm_nonneg _) ((norm_nonneg _).trans hl)
  have step (n : ℕ) (z : Ω × Ω) :
      (Prod.map T T)^[n] z = (T^[n] z.1, T^[n] z.2) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, Prod.map_apply]
  have hh := pointwise_of_L1 hs mh ih (by simpa only [birkhoffSum,H,step] using lim)
  simpa only [birkhoffSum,H,step] using hh

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
