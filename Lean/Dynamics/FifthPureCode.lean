import Dynamics.FifthPure
import Dynamics.FifthMaximalSpectrum

/-! # A marked event and pure real tests on the coded averaged law -/
open Filter MeasureTheory Topology Finset Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Diagonal
open Saturation.Inverse.Relative (pureReal pureReal_meas pureReal_bound pureReal_ae project_indicator_real)

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1024

variable {ι X K : Type} [MeasurableSpace K] {m : Measure K}

theorem pure_real_approx [IsProbabilityMeasure m] {T : Equiv.Perm K}
    (et : Ergodic T m) (it : Measurable ⇑T⁻¹) {B : Set K} (hB : MeasurableSet B) :
    Approx m T (fun x => (pureReal m T B x : ℂ)) := by
  let V := fun _ : Unit => T
  let f := B.indicator (fun _ => (1 : ℂ))
  have e : project m V f =ᵐ[m] fun x => (pureReal m T B x : ℂ) := by
    filter_upwards [project_indicator_real m T hB,pureReal_ae m T hB] with x hx hy
    rw [hy]
    exact hx
  have a := project_approx (U := V) (fun _ => et) (fun _ => it)
    (fun _ _ => Commute.refl T) () f
  refine ⟨⟨(pureReal_meas m T B).complex_ofReal,1,zero_le_one,fun x => ?_⟩,?_⟩
  · rw [Complex.norm_real]
    exact pureReal_bound _ _ _ _
  · intro ε hε
    obtain ⟨w,hw,d⟩ := a.2 _ hε
    refine ⟨w,hw,lt_of_eq_of_lt (integral_congr_ae ?_) d⟩
    filter_upwards [e] with x hx
    rw [hx]

variable [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {s : Finset (Slots ι)} {code : X → K}
  {ν : Measure (Slots ι → K)} [IsProbabilityMeasure ν]
  [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K] [BorelSpace K]
  [CompactSpace K] [SecondCountableTopology K]

theorem GraphLimit.single_pure (hg : GraphLimit μ U ρ u code ν)
    (hs : Minimal μ U ρ u s) (hl : ∀ n, Law (ρ n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i l, Commute (U i) (U l)) (pure : PureTests μ U ρ) (hc : Measurable code)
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
  have mfac := hs.one_pure hl he hi co pure i hk (f := fun l x => F l (code x))
    (fun l => (mF l).comp hc) (fun l x => bF l _) (approx_code hc eq a)
  have means (l) : (∫ x, F l (code x) ∂μ) = ∫ x, F l x ∂μ.map code :=
    (integral_map hc.aemeasurable (mF l).aestronglyMeasurable).symm
  rw [mfac,Join.product] at e
  simp_rw [means] at e
  simp only [F,← Complex.ofReal_prod,integral_complex_ofReal] at e
  exact Complex.ofReal_injective e

theorem GraphLimit.pure_real (hg : GraphLimit μ U ρ u code ν)
    (hs : Minimal μ U ρ u s) (hl : ∀ n, Law (ρ n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i l, Commute (U i) (U l)) (pure : PureTests μ U ρ) (hc : Measurable code)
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
  have e := hg.single_pure hs hl he hi co pure hc i T eq (mem_erase.mp hk).2 mf bf a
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

end Dynamics.JointRotation.Join
