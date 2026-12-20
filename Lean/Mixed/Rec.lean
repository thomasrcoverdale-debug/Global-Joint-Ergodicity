import Mixed.Defs
import Mixed.RecBound

/-! Recurrence from mixed convergence, with no commuting or invertibility hypothesis. -/
open MeasureTheory MeasurableSpace Filter Topology Finset
open scoped Classical
noncomputable section
namespace Mixed

theorem recurrence {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T S : X → X} {d : ℕ → ℕ} (ht : MeasurePreserving T μ μ)
    (hs : MeasurePreserving S μ μ) (h : IndLimit μ T S d)
    (A : Set X) (ma : MeasurableSet A) :
    ∃ L : ℝ, μ.real A ^ 3 ≤ L ∧
      Tendsto (fun N : ℕ => (∑ n ∈ range N, μ.real (A ∩ (T^[n+1] ⁻¹' A) ∩
        (S^[d (n+1)] ⁻¹' A))) / (N:ℝ)) atTop (𝓝 L) := by
  let f := A.indicator (fun _ => (1:ℝ))
  let p := fun x => μ[f|invariants T] x * μ[f|invariants S] x
  have ip : Integrable p μ := Recurrence.proj_integrable ma (invariants_le T) (invariants_le S)
  refine ⟨∫ x in A, p x ∂μ, Recurrence.cond_product_lower ma
    (invariants_le T) (invariants_le S), ?_⟩
  let F (n : ℕ) (x : X) := f (T^[n+1] x) * f (S^[d (n+1)] x)
  let G (N : ℕ) (x : X) := (∑ n ∈ range N, F n x) / (N:ℝ)
  let E n := A ∩ (T^[n+1] ⁻¹' A) ∩ (S^[d (n+1)] ⁻¹' A)
  have em n : MeasurableSet (E n) :=
    (ma.inter (ma.preimage (ht.iterate _).measurable)).inter
      (ma.preimage (hs.iterate _).measurable)
  have im n : ∫ x in A, F n x ∂μ = μ.real (E n) := by
    rw [← integral_indicator ma, ← integral_indicator_one (em n)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ A <;> by_cases hx' : T^[n+1] x ∈ A <;>
      by_cases hx'' : S^[d (n+1)] x ∈ A <;> simp [E,F,f,hx,hx',hx'', Set.indicator, -Function.iterate_succ]
  have fm : Measurable f := measurable_const.indicator ma
  have fb x : |f x| ≤ 1 := by by_cases hx : x ∈ A <;> simp [f,hx]
  have iF n : Integrable (F n) μ := by
    have m : Measurable (F n) :=
      (fm.comp (ht.iterate _).measurable).mul (fm.comp (hs.iterate _).measurable)
    refine (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable ?_
    filter_upwards with x
    simp only [F, Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (fb _) (abs_nonneg _) (fb _)
  have iG N : Integrable (G N) μ :=
    (integrable_finset_sum _ (fun n _ => iF n)).div_const _
  have lim : Tendsto (fun N => ∫ x, |G N x - p x| ∂μ) atTop (𝓝 0) := h A ma f fm ⟨1,fb⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => norm_nonneg _) ?_
  intro N
  have e : (∫ x in A, G N x ∂μ) = (∑ n ∈ range N, μ.real (E n))/(N:ℝ) := by
    unfold G
    rw [integral_div, integral_finset_sum _ (fun n _ => (iF n).integrableOn)]
    simp_rw [im]
  change ‖(∑ n ∈ range N, μ.real (E n))/(N:ℝ) - ∫ x in A, p x ∂μ‖ ≤ ∫ x, |G N x - p x| ∂μ
  rw [← e, ← integral_sub (iG N).integrableOn ip.integrableOn, Real.norm_eq_abs]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_le_integral ((iG N).sub ip).abs (ae_of_all _ fun x => abs_nonneg _))

end Mixed
