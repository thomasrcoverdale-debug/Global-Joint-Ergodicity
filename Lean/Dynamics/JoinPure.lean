import Dynamics.JoinMinimal
import Dynamics.JALimit
import Dynamics.JRotationTorus

/-! The product on the Kronecker part of the minimal joining follows
from the original single-layout pure-point tests, by independent doubling.
There is no appeal to the global Fourier criterion in this argument. -/

open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

theorem first_of_doubled (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) {f : ι → X → ℂ} (hf : ∀ j, BM (f j))
    (hb : ∀ j x, ‖f j x‖ ≤ 1) (test : Doubled μ U ρ f) : Good μ ρ U f := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  have second := (doubled_iff hl he hi (fun i => (hf i).1) hb).mp test
  rw [Good,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [second.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (err_ge ..)]
  have hm : BM (fun _ : X => target μ f) :=
    ⟨measurable_const,_,norm_nonneg _,fun _ => le_rfl⟩
  have hd : err μ (ρ n) U f ^ 2 < ε ^ 2 :=
    (first_second (μ := μ) _ (((hl n).bm hu hf).sub hm)).trans_lt hn
  nlinarith

theorem sample_split (hu : ∀ i, Pres μ (U i)) {r : Times ι → ℝ} (hl : Law r)
    {f g : ι → X → ℂ} (hf : ∀ i, BM (f i)) (hg : ∀ i, BM (g i))
    (bf : ∀ i x, ‖f i x‖ ≤ 1) (bg : ∀ i x, ‖g i x‖ ≤ 1) :
    expect (twice r) (values μ U univ (Sum.elim f g)) =
    ∫ x, average r U f x * average r U g x ∂μ := by
  have hb : ∀ j, BM (Sum.elim f g j) := by rintro (i|i); exact hf _; exact hg _
  have hx (p : PairTimes ι) (x : X) :
      row U univ (Sum.elim f g) p x = tensor U f p.1 x * tensor U g p.2 x := by
    simp only [row,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,graph,useMap,slot,tensor]
  have bd (p : PairTimes ι) (x : X) : ‖row U univ (Sum.elim f g) p x‖ ≤ 1 := by
    rw [hx,norm_mul]
    exact mul_le_one₀ (tensor_bound bf _ _) (norm_nonneg _) (tensor_bound bg _ _)
  refine (exchange (μ := μ) (double_prob (q := r) hl) (row U univ (Sum.elim f g))
    (fun p => (row_bm hu _ hb p).1) bd).trans ?_
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  simp only [hx]
  exact product_expect (q := r) hl (f := fun m => tensor U f m x)
    (g := fun m => tensor U g m x) (fun m => tensor_bound bf m x) (fun m => tensor_bound bg m x)

private theorem integral_product_error {F G : X → ℂ} (hF : BM F) (hG : BM G)
    (bF : ∀ x, ‖F x‖ ≤ 1) {c d : ℂ} (bd : ‖d‖ ≤ 1) :
    ‖(∫ x, F x * G x ∂μ) - c * d‖ ≤ (∫ x, ‖F x - c‖ ∂μ) + ∫ x, ‖G x - d‖ ∂μ := by
  have mi : Integrable (fun x => F x * G x) μ := by
    obtain ⟨hm,C,_,hb⟩ := hG
    refine (integrable_const C).mono' (hF.1.mul hm).aestronglyMeasurable (ae_of_all μ fun x => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bF x)).trans (hb x)
  have mf : Integrable (fun x => ‖F x - c‖) μ := (hF.int.sub (integrable_const c)).norm
  have mg : Integrable (fun x => ‖G x - d‖) μ := (hG.int.sub (integrable_const d)).norm
  have eq : (∫ _x : X, c*d ∂μ) = c*d := by simp
  rw [← eq,← integral_sub mi (integrable_const _),← integral_add mf mg]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all μ fun x => norm_nonneg _) (mf.add mg)
    (ae_of_all μ fun x => ?_)
  dsimp only [Pi.add_apply]
  rw [show F x * G x - c*d = (F x - c)*d + F x*(G x - d) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) bd
  · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (bF x)

theorem pair_limit (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    {f g : ι → X → ℂ} (hf : ∀ i, BM (f i)) (hg : ∀ i, BM (g i))
    (bf : ∀ i x, ‖f i x‖ ≤ 1) (bg : ∀ i x, ‖g i x‖ ≤ 1)
    (lf : Good μ ρ U f) (lg : Good μ ρ U g) :
    Tendsto (sample μ U ρ univ (Sum.elim f g)) atTop
      (𝓝 (product μ univ (Sum.elim f g))) := by
  have bt : ‖target μ g‖ ≤ 1 := by
    rw [target,norm_prod]
    refine prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => ?_)
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ (bg i))
  have ba (n : ℕ) (x : X) : ‖average (ρ n) U f x‖ ≤ 1 := by
    simpa using ((hl n).sum_bound (B := fun _ => 1) bf U x).2
  apply tendsto_iff_dist_tendsto_zero.mpr
  unfold Good at lf lg
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    (show Tendsto (fun k => err μ (ρ k) U f + err μ (ρ k) U g) atTop (𝓝 0)
      from by simpa only [add_zero] using lf.add lg)
  rw [dist_eq_norm,sample,sample_split hu (hl n) hf hg bf bg]
  simp only [product,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]
  exact integral_product_error ((hl n).bm hu hf) ((hl n).bm hu hg) (ba n) bt

end Dynamics.JointRotation.Join
