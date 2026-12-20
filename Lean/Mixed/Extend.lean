import Mixed.Defs
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # From indicator tests to bounded complex inputs

Apply simple function density separately to the two slots of the average.
The uniform estimate uses only preservation of the measure at each time.
This lets us interchange the slots without reversing the dynamics. -/

open MeasureTheory MeasurableSpace Filter Topology Finset
open scoped Classical ENNReal
noncomputable section
namespace Mixed
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T S : X → X} {d : ℕ → ℕ}

namespace Extend
variable {A B : ℕ → X → X} {f u g : X → ℂ} {C D : ℝ}

def avg (A B : ℕ → X → X) (f g : X → ℂ) (N : ℕ) (x : X) :=
  (∑ n ∈ range N, f (A n x) * g (B n x)) / (N:ℂ)

def target (μ : Measure X) (T S : X → X) (f g : X → ℂ) (x : X) :=
  μ[f|invariants T] x * μ[g|invariants S] x

def err (μ : Measure X) (T S : X → X) (A B : ℕ → X → X) (f g : X → ℂ) (N : ℕ) (x : X) :=
  avg A B f g N x - target μ T S f g x

def cost (μ : Measure X) (T S : X → X) (A B : ℕ → X → X) (f g : X → ℂ) (N : ℕ) :=
  ∫ x, ‖err μ T S A B f g N x‖ ∂μ

def Good (μ : Measure X) (T S : X → X) (A B : ℕ → X → X) (f g : X → ℂ) : Prop :=
  Tendsto (cost μ T S A B f g) atTop (𝓝 0)

structure Test (μ : Measure X) (g : X → ℂ) (D : ℝ) : Prop where
  int : Integrable g μ
  pos : 0 ≤ D
  bound : ∀ᵐ x ∂μ, ‖g x‖ ≤ D

private theorem ceCoord (T : X → X) (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖)
    (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, |L (μ[f|invariants T] x)| ≤ μ[fun x => ‖f x‖|invariants T] x := by
  let y := fun x => L (f x)
  have hi : Integrable y μ := L.integrable_comp hf
  have he : (fun x => L (μ[f|invariants T] x)) =ᵐ[μ] μ[y|invariants T] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (invariants_le T) hi
      (fun _ _ _ => (L.integrable_comp integrable_condExp).integrableOn) ?_ ?_
    · intro s hs _
      unfold y
      rw [L.integral_comp_comm integrable_condExp.integrableOn,
        L.integral_comp_comm hf.integrableOn, setIntegral_condExp (invariants_le T) hf hs]
    · exact (L.continuous.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable
  have up := condExp_mono (m := invariants T) hi hf.norm
    (ae_of_all μ (fun x => (le_abs_self _).trans (hL (f x))))
  have lo := condExp_mono (m := invariants T) hi.neg hf.norm
    (ae_of_all μ (fun x => (neg_le_abs _).trans (hL (f x))))
  filter_upwards [he,up,lo,condExp_neg (μ := μ) y (invariants T)] with x hx h₁ h₂ h₃
  rw [hx]
  rw [h₃,Pi.neg_apply] at h₂
  exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩

private theorem ceNorm (T : X → X) (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, ‖μ[f|invariants T] x‖ ≤ 2 * μ[fun x => ‖f x‖|invariants T] x := by
  filter_upwards [ceCoord T Complex.reCLM Complex.abs_re_le_norm hf,
    ceCoord T Complex.imCLM Complex.abs_im_le_norm hf] with x hx hy
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hx hy)

theorem Test.ceBound (hg : Test μ g D) (S : X → X) :
    ∀ᵐ x ∂μ, ‖μ[g|invariants S] x‖ ≤ 2 * D := by
  have h := condExp_mono (m := invariants S) hg.int.norm (integrable_const D) hg.bound
  rw [condExp_const (invariants_le S)] at h
  filter_upwards [ceNorm S hg.int,h] with x hx hy
  exact hx.trans (mul_le_mul_of_nonneg_left hy (by norm_num))

omit [IsProbabilityMeasure μ] in
theorem avgInt (hA : ∀ n, MeasurePreserving (A n) μ μ) (hB : ∀ n, MeasurePreserving (B n) μ μ)
    (hf : Integrable f μ) (hg : Test μ g D) (N : ℕ) : Integrable (avg A B f g N) μ := by
  refine Integrable.div_const (integrable_finset_sum (range N) (fun n _ => ?_)) _
  have h := memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving (hA n))
  simpa only [Function.comp_apply,mul_comm] using h.bdd_mul'
    (hg.int.aestronglyMeasurable.comp_measurePreserving (hB n)) ((hB n).quasiMeasurePreserving.ae hg.bound)

theorem targetInt (T S : X → X) (f : X → ℂ) (hg : Test μ g D) :
    Integrable (target μ T S f g) μ := by
  simpa only [target,mul_comm] using (integrable_condExp (m := invariants T) (f := f)).bdd_mul'
    integrable_condExp.aestronglyMeasurable (hg.ceBound S)

theorem errInt (T S : X → X) (hA : ∀ n, MeasurePreserving (A n) μ μ)
    (hB : ∀ n, MeasurePreserving (B n) μ μ) (hf : Integrable f μ) (hg : Test μ g D) (N : ℕ) :
    Integrable (err μ T S A B f g N) μ :=
  (avgInt hA hB hf hg N).sub (targetInt T S f hg)

omit [IsProbabilityMeasure μ] in
private theorem mean_bound {N : ℕ} {r : ℝ} (hr : 0 ≤ r) : ((N:ℝ) * r) / N ≤ r := by
  by_cases hn : N = 0
  · simpa [hn] using hr
  · exact (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr (mul_comm _ _).le

theorem cost_le (T S : X → X) (hA : ∀ n, MeasurePreserving (A n) μ μ)
    (hB : ∀ n, MeasurePreserving (B n) μ μ) (hf : Integrable f μ) (hg : Test μ g D) (N : ℕ) :
    cost μ T S A B f g N ≤ 5 * D * ∫ x, ‖f x‖ ∂μ := by
  have hi (n : ℕ) : Integrable (fun x => ‖f (A n x)‖ * D) μ :=
    (memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving
      (hA n))).norm.mul_const D
  have eq (n : ℕ) : (∫ x, ‖f (A n x)‖ * D ∂μ) = (∫ x, ‖f x‖ ∂μ) * D := by
    rw [integral_mul_const, ← integral_map (hA n).measurable.aemeasurable
      (f := fun x => ‖f x‖) (by rw [(hA n).map_eq]; exact hf.norm.aestronglyMeasurable), (hA n).map_eq]
  have hl := (integrable_finset_sum (range N) (fun n _ => hi n)).div_const (N:ℝ)
  have hr := (integrable_condExp (μ := μ) (m := invariants T)
    (f := fun x => ‖f x‖)).mul_const (4 * D)
  refine (integral_mono_of_nonneg (ae_of_all μ (fun _ => norm_nonneg _)) (hl.add hr) ?_).trans ?_
  · filter_upwards [ae_all_iff.mpr fun n => (hB n).quasiMeasurePreserving.ae hg.bound,
      ceNorm T hf,hg.ceBound S] with x hx hf' hg'
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [avg,norm_div,Complex.norm_natCast]
      refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
      refine sum_le_sum (fun n _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hx n) (norm_nonneg _)
    · rw [target,norm_mul]
      refine (mul_le_mul hf' hg' (norm_nonneg _) ((norm_nonneg _).trans hf')).trans ?_
      exact le_of_eq (by ring)
  · simp only [Pi.add_apply]
    rw [integral_add hl hr,integral_div,integral_finset_sum _ (fun n _ => hi n),
      integral_mul_const, integral_condExp (invariants_le T)]
    simp only [eq, sum_const, card_range, nsmul_eq_mul]
    have nn := mul_nonneg (integral_nonneg (μ := μ) (fun x => norm_nonneg (f x))) hg.pos
    exact (add_le_add (mean_bound (N := N) nn) le_rfl).trans (by apply le_of_eq; ring)

theorem cost_add (T S : X → X) (hA : ∀ n, MeasurePreserving (A n) μ μ)
    (hB : ∀ n, MeasurePreserving (B n) μ μ) (hf : Integrable f μ) (hu : Integrable u μ)
    (hg : Test μ g D) (N : ℕ) :
    cost μ T S A B (f + u) g N ≤ cost μ T S A B f g N + cost μ T S A B u g N := by
  unfold cost
  rw [← integral_add (errInt T S hA hB hf hg N).norm (errInt T S hA hB hu hg N).norm]
  refine integral_mono_of_nonneg (ae_of_all μ (fun _ => norm_nonneg _))
    ((errInt T S hA hB hf hg N).norm.add (errInt T S hA hB hu hg N).norm) ?_
  filter_upwards [condExp_add hf hu (invariants T)] with x hx
  have eq : err μ T S A B (f + u) g N x =
      err μ T S A B f g N x + err μ T S A B u g N x := by
    simp only [err,avg,target,hx,Pi.add_apply,add_mul,sum_add_distrib,add_div]
    ring
  rw [eq]
  exact norm_add_le _ _

omit [IsProbabilityMeasure μ] in
theorem Good.smul (h : Good μ T S A B f g) (c : ℂ) : Good μ T S A B (c • f) g := by
  have e (N : ℕ) : cost μ T S A B (c • f) g N = ‖c‖ * cost μ T S A B f g N := by
    unfold cost
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [condExp_smul (μ := μ) c f (invariants T)] with x hx
    have eq : err μ T S A B (c • f) g N x = c * err μ T S A B f g N x := by
      simp only [err,avg,target,hx,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
      ring
    rw [eq,norm_mul]
  unfold Good at h ⊢
  rw [funext e]
  simpa using (tendsto_const_nhds (x := ‖c‖)).mul h

omit [IsProbabilityMeasure μ] in
theorem Good.swap (h : Good μ T S A B f g) : Good μ S T B A g f := by
  have e : cost μ S T B A g f = cost μ T S A B f g := by
    funext N
    simp only [cost,err,avg,target,mul_comm]
  rwa [Good,e]

theorem Good.add (h : Good μ T S A B f g) (k : Good μ T S A B u g)
    (hA : ∀ n, MeasurePreserving (A n) μ μ) (hB : ∀ n, MeasurePreserving (B n) μ μ)
    (hf : Integrable f μ) (hu : Integrable u μ) (hg : Test μ g D) :
    Good μ T S A B (f + u) g := by
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (cost_add T S hA hB hf hu hg) ?_
  unfold Good at h k
  simpa using h.add k

def ind (s : Set X) (x : X) := Complex.ofReal (s.indicator (fun _ => (1:ℝ)) x)

theorem simple_limit (hA : ∀ n, MeasurePreserving (A n) μ μ)
    (hB : ∀ n, MeasurePreserving (B n) μ μ) (hg : Test μ g D)
    (h : ∀ s : Set X, MeasurableSet s → Good μ T S A B (ind s) g) (v : SimpleFunc X ℂ) :
    Good μ T S A B v g := by
  induction v using SimpleFunc.induction with
  | const c hs =>
    rename_i s
    convert (h s hs).smul c using 1
    funext x
    by_cases hx : x ∈ s <;> simp [SimpleFunc.coe_piecewise,Set.piecewise,ind,hx]
  | @add v w _ hv hw =>
    exact hv.add hw hA hB v.integrable_of_isFiniteMeasure w.integrable_of_isFiniteMeasure hg

omit [IsProbabilityMeasure μ] in
private theorem approx (hf : Integrable f μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : SimpleFunc X ℂ, (∫ x, ‖(f - ⇑v) x‖ ∂μ) < δ := by
  obtain ⟨v,hv,hi⟩ := (memLp_one_iff_integrable.mpr hf).exists_simpleFunc_eLpNorm_sub_lt
    (by simp) (ε := ENNReal.ofReal δ) (by positivity)
  refine ⟨v,?_⟩
  rw [integral_norm_eq_lintegral_enorm (hf.sub (memLp_one_iff_integrable.mp hi)).aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm]
  have lt := (ENNReal.toReal_lt_toReal (ne_of_lt (hv.trans_le le_top))
    ENNReal.ofReal_ne_top).mpr hv
  rwa [ENNReal.toReal_ofReal hδ.le] at lt

theorem dense_limit (hA : ∀ n, MeasurePreserving (A n) μ μ)
    (hB : ∀ n, MeasurePreserving (B n) μ μ) (hf : Integrable f μ) (hg : Test μ g D)
    (h : ∀ s : Set X, MeasurableSet s → Good μ T S A B (ind s) g) : Good μ T S A B f g := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hD := hg.pos
  have hd : 0 < 5 * D + 1 := by positivity
  obtain ⟨v,hv⟩ := approx hf (by positivity : 0 < ε / 2 / (5 * D + 1))
  have vi : Integrable (⇑v) μ := v.integrable_of_isFiniteMeasure
  have limv := simple_limit hA hB hg h v
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp limv (ε / 2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have hsmall := hN n hn
  have cost_nn (u : X → ℂ) : 0 ≤ cost μ T S A B u g n := integral_nonneg (fun _ => norm_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (cost_nn _)] at hsmall ⊢
  have ha := cost_add T S hA hB (hf.sub vi) vi hg n
  rw [sub_add_cancel] at ha
  have hb := cost_le T S hA hB (hf.sub vi) hg n
  have hc := (lt_div_iff₀ hd).mp hv
  have hi : 0 ≤ ∫ x, ‖(f - ⇑v) x‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
  linarith

private theorem ceCast (T : X → X) {r : X → ℝ} (hr : Integrable r μ) :
    (fun x => (μ[r|invariants T] x : ℂ)) =ᵐ[μ] μ[(fun x => (r x : ℂ))|invariants T] := by
  have ic : Integrable (fun x => (μ[r|invariants T] x : ℂ)) μ := integrable_condExp.ofReal
  refine ae_eq_condExp_of_forall_setIntegral_eq (invariants_le T) hr.ofReal
    (fun _ _ _ => ic.integrableOn) (fun s hs _ => ?_)
    (Complex.continuous_ofReal.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable
  rw [integral_complex_ofReal,integral_complex_ofReal,setIntegral_condExp (invariants_le T) hr hs]

private theorem indTest {s : Set X} (hs : MeasurableSet s) : Test μ (ind s) 1 := by
  refine ⟨((integrable_const (1:ℝ)).indicator hs).ofReal,zero_le_one,ae_of_all μ (fun x => ?_)⟩
  by_cases hx : x ∈ s <;> simp [ind,hx]

theorem ind_limit (h : IndLimit μ T S d) {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet t) :
    Good μ T S (fun n => T^[n+1]) (fun n => S^[d (n+1)]) (ind s) (ind t) := by
  have real_limit := h s hs (t.indicator (fun _ => (1:ℝ))) (measurable_const.indicator ht)
    ⟨1,fun x => by by_cases hx : x ∈ t <;> simp [hx]⟩
  refine real_limit.congr' (Eventually.of_forall (fun N => integral_congr_ae ?_))
  filter_upwards [ceCast T ((integrable_const (1:ℝ)).indicator hs),
    ceCast S ((integrable_const (1:ℝ)).indicator ht)] with x hx hy
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  unfold err avg target ind
  simp only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_natCast,hx,hy]

theorem complex_limit (ht : MeasurePreserving T μ μ) (hs : MeasurePreserving S μ μ)
    (h : IndLimit μ T S d) (hf : Test μ f C) (hg : Test μ g D) :
    Good μ T S (fun n => T^[n+1]) (fun n => S^[d (n+1)]) f g := by
  have ha := fun n : ℕ => ht.iterate (n+1)
  have hb := fun n : ℕ => hs.iterate (d (n+1))
  refine dense_limit ha hb hf.int hg (fun s ms => Good.swap ?_)
  exact dense_limit hb ha hg.int (indTest ms) (fun _ mt => (ind_limit h ms mt).swap)

end Extend
end Mixed
