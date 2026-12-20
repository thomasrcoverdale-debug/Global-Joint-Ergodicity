import Dynamics.JRotationBM
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
open Filter MeasureTheory Topology
noncomputable section
namespace Dynamics.JointRotation
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

variable {r : (ι → ℤ) → ℝ} {U : ι → Equiv.Perm X} {f : ι → X → ℂ}

theorem Law.single_int (h : Law r) (i : ι) {V : Equiv.Perm X} (hv : Pres μ V)
    {g : X → ℂ} (hg : BM g) :
    Integrable (fun x => ∑' m : ι → ℤ, r m * ‖g ((V ^ m i) x)‖) μ ∧
    (∫ x, ∑' m : ι → ℤ, r m * ‖g ((V ^ m i) x)‖ ∂μ) = ∫ x, ‖g x‖ ∂μ := by
  let F := fun (m : ι → ℤ) (x : X) => r m * ‖g ((V ^ m i) x)‖
  obtain ⟨hm,C,_,hb⟩ := hg
  have hmeas (m) : Measurable (F m) :=
    measurable_const.mul (hm.comp (hv (m i)).measurable).norm
  have hpos (m x) : 0 ≤ F m x := mul_nonneg (h.1 m) (norm_nonneg _)
  have hbd (m x) : F m x ≤ r m * C := mul_le_mul_of_nonneg_left (hb _) (h.1 _)
  have hint (m) : Integrable (F m) μ :=
    (integrable_const _).mono' (hmeas m).aestronglyMeasurable
      (ae_of_all μ fun x => by rw [Real.norm_of_nonneg (hpos m x)]; exact hbd _ _)
  have hs (x) : Summable (fun m => F m x) :=
    Summable.of_nonneg_of_le (fun m => hpos m x) (fun m => hbd m x) (h.2.summable.mul_right _)
  have heq (m) : (∫ x, F m x ∂μ) = r m * ∫ x, ‖g x‖ ∂μ := by
    unfold F
    rw [integral_const_mul, hv.integral _ (fun x => ‖g x‖)]
  constructor
  · have hm' : Measurable (fun x => ∑' m, F m x) :=
      measurable_of_tendsto_metrizable' (atTop : Filter (Finset (ι → ℤ)))
        (fun s => s.measurable_sum (fun m _ => hmeas m))
        (tendsto_pi_nhds.mpr fun x => (hs x).hasSum)
    refine (integrable_const C).mono' hm'.aestronglyMeasurable (ae_of_all μ fun x => ?_)
    rw [Real.norm_of_nonneg (tsum_nonneg (fun m => hpos m x))]
    have ht := (hs x).tsum_le_tsum (fun m => hbd m x) (h.2.summable.mul_right _)
    rwa [tsum_mul_right,h.2.tsum_eq,one_mul] at ht
  · have hsum : Summable (fun m => ∫ x, ‖F m x‖ ∂μ) := by
      simp_rw [Real.norm_of_nonneg (hpos _ _),heq]
      exact h.2.summable.mul_right _
    rw [← integral_tsum_of_summable_integral_norm hint hsum]
    simp_rw [heq]
    rw [tsum_mul_right,h.2.tsum_eq,one_mul]

open Function
variable [DecidableEq ι]

omit [Fintype ι] in
theorem bm_update (hf : ∀ i, BM (f i)) (i : ι) {g : X → ℂ} (hg : BM g) :
    ∀ j, BM (update f i g j) := by
  intro j
  by_cases hj : j = i
  · rw [hj,update_self]; exact hg
  · rw [update_of_ne hj]; exact hf j

omit [MeasurableSpace X] in
theorem factor_update (f : ι → X → ℂ) (i : ι) (g : X → ℂ) (L : ι → (X → ℂ) → ℂ) :
    (∏ j, L j (update f i g j)) = (∏ j ∈ Finset.univ.erase i, L j (f j)) * L i g := by
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i),update_self]
  have hh : (∏ j ∈ Finset.univ.erase i, L j (update f i g j)) =
      ∏ j ∈ Finset.univ.erase i, L j (f j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hh]

/-- A uniform L¹ estimate in the changed observable. The bound depends only on the
other slots, so approximation does not require uniform bounds on the approximants. -/
theorem Law.err_bound (h : Law r) (hu : ∀ j, Pres μ (U j)) (B : ι → ℝ)
    (hb : ∀ j, 0 ≤ B j) (hB : ∀ j x, ‖f j x‖ ≤ B j) (i : ι)
    {g : X → ℂ} (hg : BM g) :
    err μ r U (update f i g) ≤ (∏ j ∈ Finset.univ.erase i, B j) * 2 * ∫ x, ‖g x‖ ∂μ := by
  let C := ∏ j ∈ Finset.univ.erase i, B j
  have hc : 0 ≤ C := Finset.prod_nonneg (fun j _ => hb j)
  let A := ∫ x, ‖g x‖ ∂μ
  let H := fun x => ∑' m : ι → ℤ, r m * ‖g ((U i ^ m i) x)‖
  have hT : ‖target μ (update f i g)‖ ≤ C * A := by
    unfold target
    rw [factor_update f i g (fun _ v => ∫ x, v x ∂μ), norm_mul,norm_prod]
    refine mul_le_mul (Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_)
      (norm_integral_le_integral_norm _) (norm_nonneg _) hc
    intro j _
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ (hB j))
  have hA (x : X) : ‖average r U (update f i g) x‖ ≤ C * H x := by
    obtain ⟨D,_,hD⟩ := hg.2
    have hsum : Summable (fun m : ι → ℤ => r m * ‖g ((U i ^ m i) x)‖) :=
      Summable.of_nonneg_of_le (fun m => mul_nonneg (h.1 m) (norm_nonneg _))
        (fun m => mul_le_mul_of_nonneg_left (hD _) (h.1 m)) (h.2.summable.mul_right D)
    let W := fun m : ι → ℤ => (r m : ℂ) * ∏ j, update f i g j ((U j ^ m j) x)
    have hw (m) : ‖W m‖ ≤ C * (r m * ‖g ((U i ^ m i) x)‖) := by
      unfold W
      rw [factor_update f i g (fun j v => v ((U j ^ m j) x)), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (h.1 m), norm_mul, norm_prod, mul_left_comm C]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun j _ => hB j _)) (norm_nonneg _)) (h.1 _)
    have ht : Summable (fun m => ‖W m‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hw (hsum.mul_left C)
    refine (norm_tsum_le_tsum_norm ht).trans ?_
    unfold H
    rw [← tsum_mul_left]
    exact ht.tsum_le_tsum hw (hsum.mul_left C)
  obtain ⟨hI,hJ⟩ := h.single_int i (hu i) hg
  have hmc : Integrable (fun x => C * H x + C * A) μ :=
    (hI.const_mul C).add (integrable_const _)
  refine (integral_mono_of_nonneg (ae_of_all μ (fun _ => norm_nonneg _)) hmc
    (ae_of_all μ fun x => (norm_sub_le _ _).trans (add_le_add (hA x) hT))).trans ?_
  rw [integral_add (hI.const_mul C) (integrable_const _), integral_const_mul,hJ]
  simp [A,C]
  exact le_of_eq (by ring)

theorem Law.err_add (h : Law r) (hu : ∀ i, Pres μ (U i)) (hf : ∀ j, BM (f j))
    (i : ι) {g w : X → ℂ} (hg : BM g) (hw : BM w) :
    err μ r U (update f i (g + w)) ≤
    err μ r U (update f i g) + err μ r U (update f i w) := by
  have hg' := bm_update hf i hg
  have hw' := bm_update hf i hw
  have ht : target μ (update f i (g + w)) =
      target μ (update f i g) + target μ (update f i w) := by
    unfold target
    simp only [factor_update f i _ (fun _ v => ∫ x, v x ∂μ),Pi.add_apply,
      integral_add (hg.int (μ := μ)) (hw.int (μ := μ)),mul_add]
  have ha (x) : average r U (update f i (g + w)) x =
      average r U (update f i g) x + average r U (update f i w) x := by
    unfold average
    rw [← (h.summable hg' U x).tsum_add (h.summable hw' U x)]
    refine tsum_congr fun m => ?_
    simp only [factor_update f i _ (fun j v => v ((U j ^ m j) x)),Pi.add_apply,mul_add]
  unfold err
  rw [← integral_add (h.int hu hg') (h.int hu hw')]
  refine integral_mono (h.int hu (bm_update hf i (hg.add hw)))
    ((h.int hu hg').add (h.int hu hw')) (fun x => ?_)
  dsimp only [Pi.add_apply]
  rw [ha,ht,add_sub_add_comm]
  exact norm_add_le _ _

