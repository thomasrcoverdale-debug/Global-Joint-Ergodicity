import Dynamics.EightSeqReduction

/-! # Product convergence of averaged graph laws and their Kronecker projections

The flag selects the graph with a test at the original point, or the graph
of the moving slots alone. Restriction to a given factor is imposed on every
coordinate, including the anchor. The proof uses the uniform reduction via
the absolute correlation estimate, with no pair-convergence hypothesis. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Graph
open Diagonal Convergence Join.Single Recurrence
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2000

variable {ι X : Type} [Fintype ι] [mX : MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

/-- Product convergence on tensor tests from the field `m`. With no anchor
the test in slot zero is fixed to the constant one. -/
def ProductLimit (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ)
    (anchor : Bool) (m : MeasurableSpace X) : Prop :=
  letI : MeasurableSpace X := mX
  ∀ (g : X → ℂ) (f : ι → X → ℂ), EssentialTest μ g → (∀ i, EssentialTest μ (f i)) →
    (anchor = false → g =ᵐ[μ] fun _ => 1) →
    AEStronglyMeasurable[m] g μ → (∀ i, AEStronglyMeasurable[m] (f i) μ) →
      Tendsto (fun n => expect (ρ n) (corr μ U g f)) atTop
        (𝓝 ((∫ x, g x ∂μ) * ∏ i, ∫ x, f i x ∂μ))

omit [Fintype ι] in
private theorem projection (U : ι → Equiv.Perm X) {f : X → ℂ} (hf : EssentialTest μ f) :
    ∃ p : X → ℂ, BM p ∧ AEStronglyMeasurable[eigenField μ U] p μ ∧
      μ[f|eigenField μ U] =ᵐ[μ] p ∧
      ∀ h : X → ℂ, BM h → AEStronglyMeasurable[eigenField μ U] h μ →
        (∫ x, p x * h x ∂μ) = ∫ x, f x * h x ∂μ := by
  obtain ⟨w,hw,ew⟩ := hf.represent
  obtain ⟨c,v,_,mv,bv,ev⟩ := normalize_bm hw
  let p := c • project μ U v
  have ep : μ[f|eigenField μ U] =ᵐ[μ] p := by
    refine (condExp_congr_ae ew).trans ?_
    rw [ev]
    refine (condExp_smul (μ := μ) c v (eigenField μ U)).trans ?_
    filter_upwards [project_ae (μ := μ) U mv bv] with x hx
    simp only [p,Pi.smul_apply,hx]
  have bp : BM p := by
    refine ⟨measurable_const.mul (project_meas μ U v),‖c‖,norm_nonneg _,fun x => ?_⟩
    simp only [p,Pi.smul_apply,smul_eq_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (project_bound _ _ _ _)
  refine ⟨p,bp,stronglyMeasurable_condExp.aestronglyMeasurable.congr ep,ep,?_⟩
  intro h bh mh
  refine Eq.trans ?_ (integral_congr_ae (ew.mono fun x hx => congrArg (· * h x) hx)).symm
  rw [ev]
  simp only [p,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,
    project_pair mv bv bh mh]

private theorem translated (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) {p : ι → X → ℂ} (hp : ∀ i, BM (p i))
    (mp : ∀ i, AEStronglyMeasurable[eigenField μ U] (p i) μ) (t : Times ι) :
    BM (tensor U p t) ∧ AEStronglyMeasurable[eigenField μ U] (tensor U p t) μ := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  let v := fun i x => p i ((U i ^ t i) x)
  have b (i) : BM (v i) := by
    obtain ⟨m,C,hC,h⟩ := hp i
    exact ⟨m.comp (hu i (t i)).measurable,C,hC,fun _ => h _⟩
  have m (i) : AEStronglyMeasurable[eigenField μ U] (v i) μ :=
    pure_translated (U := U) (hu i) ((common_iff he hi co i (hp i)).mp (mp i)) (t i)
  have aux (S : Finset ι) :
      AEStronglyMeasurable[eigenField μ U] (fun x => ∏ i ∈ S, v i x) μ := by
    induction S using Finset.induction_on with
    | empty => simp only [prod_empty]; exact aestronglyMeasurable_const
    | @insert i s h ih => simp_rw [prod_insert h]; exact (m i).mul ih
  exact ⟨prod_bm b,aux univ⟩

private theorem summable_corr {q : Times ι → ℝ} (hq : Law q) (hu : ∀ i, Pres μ (U i))
    {g : X → ℂ} {f : ι → X → ℂ} (hg : EssentialTest μ g) (hf : ∀ i, EssentialTest μ (f i)) :
    Summable (fun t => (q t : ℂ) * corr μ U g f t) := by
  obtain ⟨v,bv,ev⟩ := hg.represent
  choose w bw ew using fun i => (hf i).represent
  rw [corr_congr hu ev ew]
  simpa only [weighted,mul_one] using
    (Recurrence.paired hq hu bv bw (w := fun _ => 1) (fun _ => by simp)).1

private theorem discrepancy (hl : ∀ n, Law (ρ n)) (ac : SubsequenceAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) {g : X → ℂ} {f p : ι → X → ℂ}
    (hg : EssentialTest μ g) (hf : ∀ i, EssentialTest μ (f i)) (hp : ∀ i, BM (p i))
    (ep : ∀ i, μ[f i|eigenField μ U] =ᵐ[μ] p i) :
    Tendsto (fun n => expect (ρ n) (corr μ U g f) - expect (ρ n) (corr μ U g p))
      atTop (𝓝 0) := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  have h := equation16 hl ac he hi co hg hf
  rw [corr_congr hu (Filter.EventuallyEq.rfl (f := g)) ep] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  have a := summable_corr (hl n) hu hg hf
  have b := summable_corr (hl n) hu hg (f := p) (fun i => (hp i).essential)
  unfold expect
  rw [← a.tsum_sub b]
  refine (norm_tsum_le_tsum_norm (a.sub b).norm).trans_eq ?_
  exact tsum_congr fun t => by
    simp only [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg ((hl n).1 t)]

/-- Both graph formulations under the absolute-continuity hypothesis. -/
theorem product_iff (hl : ∀ n, Law (ρ n)) (ac : SubsequenceAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (anchor : Bool) :
    ProductLimit μ U ρ anchor mX ↔ ProductLimit μ U ρ anchor (eigenField μ U) := by
  constructor
  · exact fun h g f hg hf a _ _ => h g f hg hf a hg.1.aestronglyMeasurable
      (fun i => (hf i).1.aestronglyMeasurable)
  intro test g f hg hf a _ _
  choose p bp mp ep _ using fun i => projection (μ := μ) U (hf i)
  have means : (∏ i, ∫ x, p i x ∂μ) = ∏ i, ∫ x, f i x ∂μ :=
    prod_congr rfl fun i _ => (integral_congr_ae (ep i).symm).trans
      (integral_condExp (eigenField_le μ U))
  have lim : Tendsto (fun n => expect (ρ n) (corr μ U g p)) atTop
      (𝓝 ((∫ x, g x ∂μ) * ∏ i, ∫ x, p i x ∂μ)) := by
    by_cases h : anchor = false
    · exact test g p hg (fun i => (bp i).essential) a
        (aestronglyMeasurable_const.congr (a h).symm) mp
    obtain ⟨b,bb,mb,_,pair⟩ := projection (μ := μ) U hg
    have mean : (∫ x, b x ∂μ) = ∫ x, g x ∂μ := by
      simpa using pair (fun _ => 1) ⟨measurable_const,1,zero_le_one,fun _ => by simp⟩
        aestronglyMeasurable_const
    have e : corr μ U b p = corr μ U g p := by
      funext t
      obtain ⟨bt,mt⟩ := translated he hi co bp mp t
      exact pair _ bt mt
    have t := test b p bb.essential (fun i => (bp i).essential)
      (fun u => (h u).elim) mb mp
    rwa [e,mean] at t
  rw [means] at lim
  simpa only [zero_add,sub_add_cancel] using
    (discrepancy hl ac he hi co hg hf bp ep).add lim

end Dynamics.JointRotation.Graph
