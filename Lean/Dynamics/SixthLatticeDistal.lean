import Dynamics.SixthLatticePure

/-! # Distal product for the direct graph
Only the pure tensor tests of the first copy enter this argument. -/
open Filter MeasureTheory Topology Finset Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Diagonal
open Saturation.Inverse.Relative (pureReal pureReal_meas pureReal_bound pureReal_ae project_indicator_real)

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024

variable {ι X K : Type} [MeasurableSpace K] {m : Measure K}

variable [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {s : Finset (Slots ι)} {code : X → K}
  {ν : Measure (Slots ι → K)} [IsProbabilityMeasure ν]
  [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K] [BorelSpace K]
  [CompactSpace K] [SecondCountableTopology K]

variable {moving : Set ι}

theorem GraphLimit.first_pure (hg : GraphLimit μ U ρ u code ν)
    (hs : Minimal μ U ρ u s) (hl : ∀ n, Law (ρ n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i l, Commute (U i) (U l)) (sub : s ⊆ Single.first ι)
    (pure : Single.Projected μ U ρ moving) (hc : Measurable code)
    (i : ι) (T : Equiv.Perm K)
    (eq : ∀ (n : ℤ) x, (T ^ n) (code x) = code ((U i ^ n) x))
    {k : Slots ι} (hk : k ∈ s)
    {f : Slots ι → K → ℝ} (mf : ∀ l, Measurable (f l)) (bf : ∀ l x, ‖f l x‖ ≤ 1)
    (a : Approx (μ.map code) T (fun x => (f k x : ℂ))) :
    (∫ y, ∏ l ∈ s, f l (y l) ∂ν) = ∏ l ∈ s, ∫ x, f l x ∂μ.map code := by
  let F (l : Slots ι) (x : K) := (f l x : ℂ)
  have mF (l) : Measurable (F l) := (mf l).complex_ofReal
  have bF l x : ‖F l x‖ ≤ 1 := by rw [show F l x = _ from rfl,Complex.norm_real]; exact bf l x
  have bm (l) : BM (F l) := ⟨mF l,1,zero_le_one,bF l⟩
  have e := hg.bm_tensors hl (fun i => Pres.of_ergodic (he i) (hi i)) hs.1 hc s F bm
  have mfac := hs.one_pure_single hl he hi co sub pure i hk (f := fun l x => F l (code x))
    (fun l => (mF l).comp hc) (fun l x => bF l _) (approx_code hc eq a)
  have means (l) : (∫ x, F l (code x) ∂μ) = ∫ x, F l x ∂μ.map code :=
    (integral_map hc.aemeasurable (mF l).aestronglyMeasurable).symm
  rw [mfac,Join.product] at e
  simp_rw [means] at e
  simp only [F,← Complex.ofReal_prod,integral_complex_ofReal] at e
  exact Complex.ofReal_injective e

theorem GraphLimit.first_real (hg : GraphLimit μ U ρ u code ν)
    (hs : Minimal μ U ρ u s) (hl : ∀ n, Law (ρ n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i l, Commute (U i) (U l)) (sub : s ⊆ Single.first ι)
    (pure : Single.Projected μ U ρ moving) (hc : Measurable code)
    (i : ι) (T : Equiv.Perm K) (et : Ergodic T (μ.map code)) (it : Measurable ⇑T⁻¹)
    (eq : ∀ (n : ℤ) x, (T ^ n) (code x) = code ((U i ^ n) x))
    {j : Slots ι} (hj : j ∈ s) (A : Set K) (hA : MeasurableSet A)
    (B : ↥(s.erase j) → Set K) (hB : ∀ i, MeasurableSet (B i)) :
    (∫ y in (fun y => y j) ⁻¹' A, ∏ l : ↥(s.erase j),
      pureReal (μ.map code) T (B l) (y l.val) ∂ν) =
      (μ.map code).real A * ∏ l, (μ.map code).real (B l) := by
  letI := isProbabilityMeasure_map (μ := μ) hc.aemeasurable
  let m := μ.map code
  let f (l : Slots ι) : K → ℝ := if h : l ∈ s.erase j
    then pureReal m T (B ⟨l,h⟩) else A.indicator (fun _ => 1)
  have mf (l) : Measurable (f l) := by
    unfold f
    split
    · exact pureReal_meas _ _ _
    · exact measurable_const.indicator hA
  have bf l x : ‖f l x‖ ≤ 1 := by
    unfold f
    split
    · exact pureReal_bound _ _ _ _
    · by_cases hx : x ∈ A <;> simp [hx]
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (s.erase j).card by
    rw [card_erase_of_mem hj]
    have := hs.2.1
    omega)
  have a : Approx m T (fun x => (f k x : ℂ)) := by
    simp only [f,dif_pos hk]
    exact pure_real_approx et it (hB _)
  have e := hg.first_pure hs hl he hi co sub pure hc i T eq (mem_erase.mp hk).2 mf bf a
  have fj : f j = A.indicator (fun _ => 1) := dif_neg (show j ∉ s.erase j by simp)
  have left (y : Slots ι → K) : (∏ l ∈ s, f l (y l)) =
      ((fun y : Slots ι → K => y j) ⁻¹' A).indicator
        (fun y => ∏ l : ↥(s.erase j), pureReal m T (B l) (y l.val)) y := by
    rw [← mul_prod_erase s _ hj,fj,← prod_coe_sort (s.erase j)]
    by_cases hy : y j ∈ A
    · simp only [Set.indicator_of_mem hy,one_mul, Set.indicator_of_mem (show y ∈ ((fun y : Slots ι → K => y j) ⁻¹' A) from hy)]
      refine prod_congr rfl fun l _ => ?_
      simp only [f,dif_pos l.property]
    · simp [hy]
  have mean (l : ↥(s.erase j)) : (∫ x, f l.val x ∂m) = m.real (B l) := by
    simp only [f,dif_pos l.property]
    rw [integral_congr_ae (pureReal_ae m T (hB l)),integral_condExp (eigenField_le m _)]
    exact integral_indicator_one (hB l)
  simp_rw [left] at e
  rw [integral_indicator (measurable_pi_apply j hA),
    ← mul_prod_erase s _ hj,fj,← prod_coe_sort (s.erase j)] at e
  simp_rw [show (μ.map code) = m from rfl,mean] at e
  exact e.trans (congrArg (· * _) (integral_indicator_one hA))

open Saturation.Inverse.Relative Ordered

theorem GraphLimit.first_distal (hg : GraphLimit μ U ρ u code ν)
    (hs : Minimal μ U ρ u s) (hl : ∀ n, Law (ρ n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (sub : s ⊆ Single.first ι)
    (pure : Single.Projected μ U ρ moving) (hc : Measurable code)
    (i : ι) (S : Equiv.Perm K) (ct : ∀ z : ℤ, Continuous ⇑(S ^ z))
    (eq : ∀ (n : ℤ) x, code ((U i ^ n) x) = (S ^ n) (code x))
    {j : Slots ι} (hj : j ∈ s)
    (f : (Slots ι → K) → ℝ)
    (hf : StronglyMeasurable[MeasurableSpace.pi.comap
      (fun y : Slots ι → K => fun l : ↥(s.erase j) => y l.val)] f) :
    ν[f|(distalField (μ.map code) S).comap (fun y => y j)] =ᵐ[ν]
      fun _ => ∫ y, f y ∂ν := by
  let q := fun y : Slots ι → K => y j
  let p := fun y : Slots ι → K => fun l : ↥(s.erase j) => y l.val
  haveI : IsProbabilityMeasure (μ.map code) := isProbabilityMeasure_map hc.aemeasurable
  have hu l := Pres.of_ergodic (he l) (hi l)
  have mS : Measurable S := by simpa using (ct 1).measurable
  have iS : Measurable ⇑S⁻¹ := by simpa using (ct (-1)).measurable
  have sem : Function.Semiconj code (U i) S := fun x => by simpa using eq 1 x
  have hcode : MeasurePreserving code μ (μ.map code) := ⟨hc,rfl⟩
  have eS : Ergodic S (μ.map code) := by
    refine ⟨⟨mS,?_⟩,hcode.preErgodic_of_preErgodic_conjugate (he i).toPreErgodic sem⟩
    rw [Measure.map_map mS hc,← sem.comp_eq,← Measure.map_map hc
      (he i).toMeasurePreserving.measurable,(he i).toMeasurePreserving.map_eq]
  have hq : MeasurePreserving q ν (μ.map code) :=
    ⟨measurable_pi_apply _,hg.marginal hc hl hu hs.1 j⟩
  have hp : MeasurePreserving p ν (Measure.pi (fun _ => μ.map code)) :=
    ⟨measurable_pi_lambda _ (fun _ => measurable_pi_apply _),
      hg.proper_law hc hs.1 (hs.2.2.1 _ (erase_ssubset hj))⟩
  have a : PureRectangles ν (μ.map code) S q p :=
    hg.first_real hs hl he hi co sub pure hc i S eS iS (fun n x => (eq n x).symm) hj
  let T := fun (n : ℕ) (y : Slots ι → K) l => S^[n] (y l)
  have ht (n) : MeasurePreserving (T n) ν ν := by
    simpa only [T,zpow_natCast,Equiv.Perm.coe_pow] using
      hg.invariant hu co i n ⇑(S ^ (n:ℤ)) (ct n) (eq n)
  letI : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  haveI : StandardBorelSpace K := inferInstance
  exact a.disjoint hp hq (Pres.of_ergodic eS iS) ht
    (fun _ _ _ => rfl) (fun _ _ => rfl) f hf


namespace Single.Failure
variable (o : Failure μ U ρ moving)

theorem marked_product (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j))
    (pure : Projected μ U ρ moving) (f : (Slots ι → Model U o.R) → ℝ)
    (hf : StronglyMeasurable[MeasurableSpace.pi.comap
      (fun y : Slots ι → Model U o.R => fun l : ↥(o.s.erase (.inl o.i)) => y l.val)] f) :
    o.ν[f|(centerField o).comap (fun y => y (.inl o.i))]
      =ᵐ[o.ν] fun _ => ∫ y, f y ∂o.ν := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  haveI := o.probability
  exact o.graph.first_distal o.minimal hl he hi co o.sub pure o.hc o.i _
    (modelTime_cont U o.R o.i) (modelTime_eq o.hb U o.i) o.active f hf

end Single.Failure
end Dynamics.JointRotation.Join
