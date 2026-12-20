import Mixed.Extend

/-! # Mean-square convergence on bounded complex inputs

Uniform essential boundedness upgrades the integrated absolute error to
the integrated squared error. We also record square integrability of the
average and the proposed limit separately. -/

open MeasureTheory MeasurableSpace Filter Topology Finset
open scoped Classical ENNReal
noncomputable section
namespace Mixed
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T S : X → X} {d : ℕ → ℕ}

namespace Extend
variable {A B : ℕ → X → X} {f g : X → ℂ} {C D : ℝ}

theorem of_class (f : Lp ℂ ∞ μ) : ∃ C, Test μ f C := by
  have b : eLpNormEssSup f μ ≠ ∞ := by
    simpa only [eLpNorm_exponent_top] using (Lp.memLp f).2.ne
  refine ⟨(eLpNormEssSup f μ).toReal,(Lp.memLp f).integrable le_top,ENNReal.toReal_nonneg,?_⟩
  filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with x hx
  simpa only [toReal_enorm] using ENNReal.toReal_mono b hx

omit [IsProbabilityMeasure μ] in
theorem avg_bound (hA : ∀ n, MeasurePreserving (A n) μ μ) (hB : ∀ n, MeasurePreserving (B n) μ μ)
    (hf : Test μ f C) (hg : Test μ g D) (N : ℕ) :
    ∀ᵐ x ∂μ, ‖avg A B f g N x‖ ≤ C * D := by
  filter_upwards [ae_all_iff.mpr fun n => (hA n).quasiMeasurePreserving.ae hf.bound,
    ae_all_iff.mpr fun n => (hB n).quasiMeasurePreserving.ae hg.bound] with x hx hy
  rw [avg,norm_div,Complex.norm_natCast]
  have hb : ∀ n : ℕ, ‖f (A n x) * g (B n x)‖ ≤ C * D := fun n => by
    rw [norm_mul]
    exact mul_le_mul (hx n) (hy n) (norm_nonneg _) hf.pos
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    (sum_le_sum fun n _ => hb n)) (by positivity : (0:ℝ) ≤ N)).trans ?_
  simp only [sum_const,card_range,nsmul_eq_mul]
  by_cases hn : N = 0
  · simpa [hn] using mul_nonneg hf.pos hg.pos
  · exact (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr (mul_comm _ _).le

theorem target_bound (T S : X → X) (hf : Test μ f C) (hg : Test μ g D) :
    ∀ᵐ x ∂μ, ‖target μ T S f g x‖ ≤ (2 * C) * (2 * D) := by
  filter_upwards [hf.ceBound T,hg.ceBound S] with x hx hy
  rw [target,norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) (mul_nonneg (by norm_num) hf.pos)

theorem avg_mem (ht : MeasurePreserving T μ μ) (hs : MeasurePreserving S μ μ)
    (d : ℕ → ℕ) (f g : Lp ℂ ∞ μ) (N : ℕ) :
    MemLp (fun x => (∑ n ∈ range N, f (T^[n+1] x) * g (S^[d (n+1)] x)) / (N:ℂ)) 2 μ := by
  obtain ⟨_,hf⟩ := of_class f
  obtain ⟨_,hg⟩ := of_class g
  have ha := fun n : ℕ => ht.iterate (n+1)
  have hb := fun n : ℕ => hs.iterate (d (n+1))
  exact MemLp.of_bound (avgInt ha hb hf.int hg N).aestronglyMeasurable _ (avg_bound ha hb hf hg N)

theorem target_mem (T S : X → X) (f g : Lp ℂ ∞ μ) :
    MemLp (fun x => μ[⇑f|invariants T] x * μ[⇑g|invariants S] x) 2 μ := by
  obtain ⟨_,hf⟩ := of_class f
  obtain ⟨_,hg⟩ := of_class g
  exact MemLp.of_bound (targetInt T S f hg).aestronglyMeasurable _ (target_bound T S hf hg)

theorem Good.mean_square (h : Good μ T S A B f g)
    (hA : ∀ n, MeasurePreserving (A n) μ μ) (hB : ∀ n, MeasurePreserving (B n) μ μ)
    (hf : Test μ f C) (hg : Test μ g D) :
    Tendsto (fun N => ∫ x, ‖err μ T S A B f g N x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  let K := C * D + (2 * C) * (2 * D)
  have lim : Tendsto (fun N => K * cost μ T S A B f g N) atTop (𝓝 0) := by
    unfold Good at h
    simpa using (tendsto_const_nhds (x := K)).mul h
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun N => ?_) lim
  rw [cost,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all μ fun _ => sq_nonneg _)
    ((errInt T S hA hB hf.int hg N).norm.const_mul K) ?_
  filter_upwards [avg_bound hA hB hf hg N,target_bound T S hf hg] with x hx hy
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hx hy)) (norm_nonneg _)

end Extend

/-- The mixed mean-square limit for arbitrary complex L∞ classes. -/
theorem extend (ht : MeasurePreserving T μ μ) (hs : MeasurePreserving S μ μ)
    (h : IndLimit μ T S d) (f g : Lp ℂ ∞ μ) :
    Tendsto (fun N : ℕ => ∫ x, ‖(∑ n ∈ range N,
      f (T^[n+1] x) * g (S^[d (n+1)] x)) / (N:ℂ) -
      μ[⇑f|invariants T] x * μ[⇑g|invariants S] x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨_,hf⟩ := Extend.of_class f
  obtain ⟨_,hg⟩ := Extend.of_class g
  exact (Extend.complex_limit ht hs h hf hg).mean_square
    (fun n => ht.iterate (n+1)) (fun n => hs.iterate (d (n+1))) hf hg

end Mixed
