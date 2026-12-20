import Dynamics.NextMean

/-! Uniform L² bounds for changing a single input. The constant depends
only on the other coordinates and the variation bound. -/
open MeasureTheory Filter Topology Finset Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Convergence
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {f : ι → X → ℂ}
  {l : Times ι → ℂ} {q : Times ι → ℝ} {C : ℝ}

omit [Fintype ι] in
private theorem weighted_square (h : Law q) {u : Times ι → ℝ}
    (hs : Summable (fun m => q m * u m)) (ht : Summable (fun m => q m * u m ^ 2)) :
    (∑' m, q m * u m)^2 ≤ ∑' m, q m * u m ^ 2 := by
  let c := ∑' m, q m * u m
  have s := h.2.mul_right (c^2)
  have le : (∑' m, q m * u m * (2*c)) ≤ ∑' m, (q m * u m ^ 2 + q m * c^2) := by
    apply (hs.mul_right _).tsum_le_tsum _ (ht.add s.summable)
    intro m
    nlinarith only [mul_nonneg (h.1 m) (sq_nonneg (u m - c))]
  rw [tsum_mul_right,ht.tsum_add s.summable,s.tsum_eq] at le
  change c ^ 2 ≤ _
  change c * (2*c) ≤ _ + 1 * c ^ 2 at le
  linarith

theorem Dom.slot_bound (d : Dom q C l) (hu : ∀ j, Pres μ (U j)) (hf : ∀ j, BM (f j))
    {B : ι → ℝ} (hb : ∀ j, 0 ≤ B j) (hB : ∀ j x, ‖f j x‖ ≤ B j)
    (i : ι) {g : X → ℂ} (hg : BM g) :
    ‖avg μ U (update f i g) l‖^2 ≤
      (C * ∏ j ∈ univ.erase i, B j)^2 * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  let D := ∏ j ∈ univ.erase i, B j
  have hd : 0 ≤ D := prod_nonneg fun j _ => hb j
  obtain ⟨A,_,ha⟩ := hg.2
  let v := fun (x : X) (m : Times ι) => ‖g ((U i ^ m i) x)‖
  have point (x) : ‖raw l U (update f i g) x‖ ^ 2 ≤
      (C * D)^2 * ∑' m, q m * v x m ^ 2 := by
    have hs : Summable (fun m => q m * v x m) :=
      Summable.of_nonneg_of_le (fun m => mul_nonneg (d.law.1 m) (norm_nonneg _))
        (fun m => mul_le_mul_of_nonneg_left (ha _) (d.law.1 m)) (d.law.2.summable.mul_right A)
    have ht : Summable (fun m => q m * v x m ^ 2) :=
      Summable.of_nonneg_of_le (fun m => mul_nonneg (d.law.1 m) (sq_nonneg _))
        (fun m => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha _) 2)
          (d.law.1 m)) (d.law.2.summable.mul_right (A^2))
    have h (m : Times ι) : ‖l m * tensor U (update f i g) m x‖ ≤ C * D * (q m * v x m) := by
      rw [tensor, factor_update f i g (fun j t => t ((U j ^ m j) x)),norm_mul,norm_mul,
        norm_prod,mul_mul_mul_comm C D]
      exact mul_le_mul (d.le m)
        (mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => norm_nonneg _)
          (fun j _ => hB j _)) (norm_nonneg _))
        (mul_nonneg (prod_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg _))
        (mul_nonneg d.nonneg (d.law.1 m))
    have sm := (Summable.of_norm_bounded _ (hs.mul_left (C*D)) h).norm
    have le := (norm_tsum_le_tsum_norm sm).trans (sm.tsum_le_tsum h (hs.mul_left (C*D)))
    rw [tsum_mul_left] at le
    refine (pow_le_pow_left₀ (norm_nonneg _) le 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (weighted_square d.law hs ht) (sq_nonneg _)
  have hm : BM (fun x => ((‖g x‖ ^ 2 : ℝ) : ℂ)) := by
    refine ⟨Complex.continuous_ofReal.measurable.comp (hg.1.norm.pow_const 2),
      A^2,sq_nonneg _,fun x => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (ha _) 2
  obtain ⟨hI,hJ⟩ := d.law.single_int i (hu i) hm
  simp only [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hI hJ
  rw [square_norm (d.rep hu (bm_update hf i hg)),← hJ,← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hI.const_mul ((C*D)^2)) (ae_of_all _ point)

theorem Dom.slot_dist (d : Dom q C l) (hu : ∀ j, Pres μ (U j)) (hf : ∀ j, BM (f j))
    {B : ι → ℝ} (hb : ∀ j, 0 ≤ B j) (hB : ∀ j x, ‖f j x‖ ≤ B j)
    (i : ι) {g : X → ℂ} (hg : BM g) :
    dist (avg μ U f l) (avg μ U (update f i g) l) ^ 2 ≤
      (C * ∏ j ∈ univ.erase i, B j)^2 * (∫ x, ‖f i x - g x‖ ^ 2 ∂μ) := by
  have e := d.add_slot hu hf i ((hf i).sub hg) hg
  rw [sub_add_cancel,update_eq_self] at e
  rw [dist_eq_norm,← eq_sub_iff_add_eq.mpr e.symm]
  exact d.slot_bound hu hf hb hB i ((hf i).sub hg)

end Dynamics.JointRotation.Convergence
