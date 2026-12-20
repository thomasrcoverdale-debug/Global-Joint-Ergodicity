import Dynamics.FourthBase

/-! A single tuple with nonzero conditional moment on a positive set of
fibres suffices. Cancellation in the total moment can be avoided by
restricting just one designated coordinate to a rotation event. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000

variable {I K ι : Type} [Fintype I] [MeasurableSpace K]
  {k : ProbabilityMeasure (I → K)} {m : Measure K} {d : K → ℕ → Bool}
  {f χ : I → K → ℂ} {κ : Kernel (ℕ → Bool) K} {ξ : Kernel (I → ℕ → Bool) (I → K)}

def rotationCut (d : K → ℕ → Bool) (χ : I → K → ℂ) (i : I) (A : Set (ℕ → Bool)) :=
  Function.update χ i ((d ⁻¹' A).indicator (χ i))

omit [Fintype I] in
theorem rotationCut.bm (md : Measurable d) (hχ : ∀ j, BM (χ j)) (i : I)
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A) : ∀ j, BM (rotationCut d χ i A j) := by
  apply bm_update hχ
  obtain ⟨h,C,hC,b⟩ := hχ i
  refine ⟨h.indicator (md hA),C,hC,fun x => ?_⟩
  by_cases e : x ∈ d ⁻¹' A
  · rw [Set.indicator_of_mem e]
    exact b x
  rw [Set.indicator_of_not_mem e,norm_zero]
  exact hC

private theorem bm_tensor (hχ : ∀ j, BM (χ j)) : BM (fun y : I → K => ∏ j, χ j (y j)) := by
  choose C hC b using fun i => (hχ i).2
  refine ⟨univ.measurable_prod (fun i _ => (hχ i).1.comp (measurable_pi_apply _)),
    ∏ j, C j,prod_nonneg (fun j _ => hC j),fun y => ?_⟩
  rw [norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => b _ _

/-- The detecting coordinate may be fixed in advance. No sign restriction
on conditional moments and no independence on the whole tuple are needed. -/
theorem RotationData.detect (R : RotationData k m d f κ ξ) (i : I)
    (hχ : ∀ j, BM (χ j))
    (signal : ∃ᶠ q in ae (k.toMeasure.map (rotationTuple d)),
      (∫ y, ∏ j, χ j (y j) ∂ξ q) ≠ 0) :
    ∃ A : Set (ℕ → Bool), MeasurableSet A ∧ tensorValue (rotationCut d χ i A) k ≠ 0 := by
  obtain ⟨p,mp,link⟩ := R.links i
  let F (y : I → K) := ∏ j, χ j (y j)
  have hF : Integrable F k.toMeasure := (bm_tensor hχ).int
  by_contra! empty
  apply signal
  suffices h : ∀ᵐ q ∂k.toMeasure.map (rotationTuple d), (∫ y, F y ∂ξ q) = 0 from
    h.mono fun _ hv => not_not.mpr hv
  apply (fibre_integrable R.fullLaw hF).ae_eq_zero_of_forall_setIntegral_eq_zero
  intro S hS _
  let A := p ⁻¹' S
  let D := rotationTuple (I := I) d ⁻¹' S
  have hD : MeasurableSet D := rotationTuple.meas R.measurable hS
  have cut : D.indicator F =ᵐ[k.toMeasure]
      fun y => ∏ j, rotationCut d χ i A j (y j) := by
    filter_upwards [link] with y hy
    have e : y ∈ D ↔ y i ∈ d ⁻¹' A := by
      change rotationTuple d y ∈ S ↔ p (d (y i)) ∈ S
      rw [hy]
    unfold rotationCut
    rw [factor_update χ i ((d ⁻¹' A).indicator (χ i)) (fun j g => g (y j))]
    by_cases h : y ∈ D
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (e.mp h),prod_erase_mul _ _ (mem_univ i)]
    rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem (mt e.mpr h),mul_zero]
  have total : (∫ y, D.indicator F y ∂k.toMeasure) = 0 :=
    (integral_congr_ae cut).trans (empty A (mp hS))
  rw [← integral_indicator hS,← total,fibre_integral R.fullLaw (hF.indicator hD)]
  apply integral_congr_ae
  filter_upwards [R.regular] with q hq
  by_cases h : q ∈ S
  · rw [Set.indicator_of_mem h]
    apply integral_congr_ae
    filter_upwards [hq.1] with y hy
    exact (Set.indicator_of_mem (show y ∈ D by simpa only [D,Set.mem_preimage,hy] using h) F).symm
  rw [Set.indicator_of_not_mem h]
  symm
  apply integral_eq_zero_of_ae
  filter_upwards [hq.1] with y hy
  exact Set.indicator_of_not_mem (show y ∉ D by simpa only [D,Set.mem_preimage,hy] using h) F

variable [Fintype ι] [TopologicalSpace K] [BorelSpace K] [TopologicalSpace.MetrizableSpace K]
  [SecondCountableTopology K] [CompactSpace K] [IsProbabilityMeasure m]
  {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {g : PairTimes ι → ProbabilityMeasure (I → K)}

omit [Fintype ι] in
theorem RotationData.detect_return (R : RotationData k m d f κ ξ) (i : I)
    (hχ : ∀ j, BM (χ j))
    (signal : ∃ᶠ q in ae (k.toMeasure.map (rotationTuple d)),
      (∫ y, ∏ j, χ j (y j) ∂ξ q) ≠ 0)
    (hl : ∀ n, Law (ρ n)) (hu : (u : Filter ℕ) ≤ atTop)
    (occ : Occurs (fun n => twice (ρ n)) u g k) (hs : Sides m k) (hg : ∀ a, Sides m (g a)) :
    ∃ A : Set (ℕ → Bool), MeasurableSet A ∧ tensorValue (rotationCut d χ i A) k ≠ 0 ∧
      Joint.Strip.Positive (fun n => Joint.Strip.mean (twice (ρ n))
        (fun a => ‖tensorValue (rotationCut d χ i A) (g a)‖)) := by
  obtain ⟨A,hA,hn⟩ := R.detect i hχ signal
  refine ⟨A,hA,hn,?_⟩
  have hq n := double_prob (q := ρ n) (hl n)
  have bm := rotationCut.bm R.measurable hχ i hA
  obtain ⟨c,hc,he⟩ := occ.tensor_return hq hs hg bm hn
  obtain ⟨_,C,_,b⟩ := bm_tensor bm
  have bd a : ‖tensorValue (rotationCut d χ i A) (g a)‖ ≤ C := by
    simpa [tensorValue] using norm_integral_le_of_norm_le_const (ae_of_all (g a).toMeasure b)
  refine positive_mean_norm hq bd (div_pos (norm_pos_iff.mpr hn) (by norm_num))
    ⟨c,hc,(he.frequently.filter_mono hu).mono fun n en => en _ ?_⟩
  intro a
  rw [sub_self,norm_zero]
  positivity

/-- A score cover is only needed after a cut passes both nonvanishing tests. -/
theorem RotationData.detect_witness (R : RotationData k m d f κ ξ) (i : I)
    (hχ : ∀ j, BM (χ j))
    (signal : ∃ᶠ q in ae (k.toMeasure.map (rotationTuple d)),
      (∫ y, ∏ j, χ j (y j) ∂ξ q) ≠ 0)
    (hl : ∀ n, Law (ρ n)) (hu : (u : Filter ℕ) ≤ atTop)
    (occ : Occurs (fun n => twice (ρ n)) u g k) (hs : Sides m k) (hg : ∀ a, Sides m (g a))
    (cover : ∀ A : Set (ℕ → Bool), MeasurableSet A → tensorValue (rotationCut d χ i A) k ≠ 0 →
      let H := fun a => tensorValue (rotationCut d χ i A) (g a)
      Joint.Strip.Positive (fun n => Joint.Strip.mean (twice (ρ n)) (fun a => ‖H a‖)) →
        ∀ ε > 0, ScoreCover H ε) : LocalWitness ρ := by
  obtain ⟨A,hA,hn,h⟩ := R.detect_return i hχ signal hl hu occ hs hg
  exact (rotation_of_score_cover hl h (cover A hA hn h)).toLocalWitness hl

end Dynamics.JointRotation.Join
