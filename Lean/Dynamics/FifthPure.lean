import Dynamics.NextFactorMixed
import Dynamics.AdvanceMarkedReturn

/-! # One pure coordinate in a minimal averaged joining

A pure coordinate annihilates every other coordinate's dispersed residual.
After projecting the other coordinates, use one of them to project the
original one as well. Thus the initial pure coordinate can use *any*
one of the commuting generators.
-/
open Filter MeasureTheory Topology Finset Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Diagonal

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {s : Finset (Slots ι)} {f : Tests ι X} {j k : Slots ι}

theorem Minimal.project_other (hs : Minimal μ U ρ u s) (hl : ∀ n, Law (ρ n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i l, Commute (U i) (U l)) (i : ι)
    (hj : j ∈ s) (hk : k ∈ s.erase j)
    (hf : ∀ l, Measurable (f l)) (hb : ∀ l x, ‖f l x‖ ≤ 1)
    (ha : Approx μ (U i) (f j)) :
    moment μ U ρ u s f = moment μ U ρ u s (update f k (project μ U (f k))) ∧
    product μ s f = product μ s (update f k (project μ U (f k))) := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  have bm (l) : BM (f l) := ⟨hf l,1,zero_le_one,hb l⟩
  let p := project μ U (f k)
  let g := fun x => (f k x - p x)/2
  have mp := project_meas μ U (f k)
  have bp := project_bound μ U (f k)
  have mg : Measurable g := ((hf k).sub mp).div_const _
  have bg (x) : ‖g x‖ ≤ 1 := by
    unfold g
    rw [norm_div]
    have h := (norm_sub_le (f k x) (p x)).trans (add_le_add (hb k x) (bp x))
    norm_num
    linarith
  have off : OffKronecker μ (U i) g := residual i (hf k) (hb k)
  have mg' (l) : Measurable (update f k g l) := (bm_update bm k ⟨mg,1,zero_le_one,bg⟩ l).1
  have bg' l x : ‖update f k g l x‖ ≤ 1 := by
    by_cases e : l = k
    · simpa [e] using bg x
    simpa [e] using hb l x
  have d : Dispersed μ (U i) (update f k g k) := by
    rw [update_self]
    exact (off.spectrum (hu i) ⟨mg,1,zero_le_one,bg⟩).dispersed
  have aj : Approx μ (U i) (update f k g j) := by
    rw [update_of_ne (mem_erase.mp hk).1.symm]
    exact ha
  have z := hs.mixed_moment hl he hi co i hj hk mg' bg' d aj
  rw [update_eq_self] at z
  have ks := (mem_erase.mp hk).2
  constructor
  · have h := moment_sub hl hu ks u bm (show BM p from ⟨mp,1,zero_le_one,bp⟩)
    have eq : f k - p = fun x => (2:ℂ) * g x := by
      funext x
      simp only [Pi.sub_apply,g]
      ring
    rw [eq,moment_slot_mul hl ks bm ⟨mg,1,zero_le_one,bg⟩,z,mul_zero] at h
    exact sub_eq_zero.mp h.symm
  · have e : (∫ x, project μ U (f k) x ∂μ) = ∫ x, f k x ∂μ :=
      (integral_congr_ae (project_ae U (hf k) (hb k))).trans
        (integral_condExp (eigenField_le μ U))
    rw [update_product ks,e]
    exact (mul_prod_erase s (fun l => ∫ x, f l x ∂μ) ks).symm

variable [Fintype ι]

theorem Minimal.one_pure (hs : Minimal μ U ρ u s) (hl : ∀ n, Law (ρ n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i l, Commute (U i) (U l)) (pure : PureTests μ U ρ)
    (i : ι) (hj : j ∈ s)
    (hf : ∀ l, Measurable (f l)) (hb : ∀ l x, ‖f l x‖ ≤ 1)
    (ha : Approx μ (U i) (f j)) :
    moment μ U ρ u s f = product μ s f := by
  have aux (t : Finset (Slots ι)) (ht : t ⊆ s.erase j) :
      ∃ v : Tests ι X, (∀ l, Measurable (v l)) ∧ (∀ l x, ‖v l x‖ ≤ 1) ∧
      Approx μ (U i) (v j) ∧ (∀ l ∈ t, ∀ d, Approx μ (U d) (v l)) ∧
      moment μ U ρ u s f = moment μ U ρ u s v ∧ product μ s f = product μ s v := by
    induction t using Finset.induction_on with
    | empty => exact ⟨f,hf,hb,ha,by simp,rfl,rfl⟩
    | @insert k t hk ih =>
      obtain ⟨ks,ts⟩ := insert_subset_iff.mp ht
      obtain ⟨v,mv,bv,aj,at',ev,pv⟩ := ih ts
      obtain ⟨e,p⟩ := hs.project_other hl he hi co i hj ks mv bv aj
      let g := project μ U (v k)
      refine ⟨update v k g,?_,?_,?_,?_,ev.trans e,pv.trans p⟩
      · intro l
        by_cases h : l = k
        · rw [h,update_self]; exact project_meas _ _ _
        rw [update_of_ne h]; exact mv l
      · intro l x
        by_cases h : l = k
        · rw [h,update_self]; exact project_bound _ _ _ _
        rw [update_of_ne h]; exact bv l x
      · rw [update_of_ne (mem_erase.mp ks).1.symm]; exact aj
      · intro l hl' d
        rcases mem_insert.mp hl' with rfl|hm
        · rw [update_self]; exact project_approx he hi co d _
        rw [update_of_ne (show l ≠ k by rintro rfl; exact hk hm)]
        exact at' _ hm _
  obtain ⟨v,mv,bv,_,at',ev,pv⟩ := aux (s.erase j) Subset.rfl
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (s.erase j).card by
    rw [card_erase_of_mem hj]
    have := hs.2.1
    omega)
  obtain ⟨kj,ks⟩ := mem_erase.mp hk
  obtain ⟨e,p⟩ := hs.project_other hl he hi co i ks (mem_erase.mpr ⟨kj.symm,hj⟩)
    mv bv (at' k hk i)
  rw [ev,pv,e,p]
  let w := update v j (project μ U (v j))
  have aw (l) (h : l ∈ s) : Approx μ (useMap U l) (w l) := by
    obtain ⟨d,ed⟩ : ∃ d, useMap U l = U d := by cases l <;> exact ⟨_,rfl⟩
    rw [ed]
    unfold w
    by_cases q : l = j
    · rw [q,update_self]; exact project_approx he hi co d _
    rw [update_of_ne q]
    exact at' l (mem_erase.mpr ⟨q,h⟩) d
  have bw l (_ : l ∈ s) x : ‖w l x‖ ≤ 1 := by
    unfold w
    by_cases q : l = j
    · rw [q,update_self]; exact project_bound _ _ _ _
    rw [update_of_ne q]; exact bv l x
  exact ((pure_unit hl he hi pure s aw bw).mono_left hs.1).limUnder_eq

variable {K : Type} [MeasurableSpace K] {code : X → K}
  {ν : Measure (Slots ι → K)} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
theorem bm_code (hc : Measurable code) {v : K → ℂ} (hv : BM v) :
    BM (fun x => v (code x)) := by
  obtain ⟨m,c,hc',bc⟩ := hv
  exact ⟨m.comp hc,c,hc',fun _ => bc _⟩

omit [IsProbabilityMeasure μ] in
theorem approx_code (hc : Measurable code) {T : Equiv.Perm K} {V : Equiv.Perm X}
    (eq : ∀ (n : ℤ) x, (T ^ n) (code x) = code ((V ^ n) x))
    {v : K → ℂ} (hv : Approx (μ.map code) T v) :
    Approx μ V (fun x => v (code x)) := by
  refine ⟨bm_code hc hv.1,fun ε hε => ?_⟩
  obtain ⟨w,hw,e⟩ := hv.2 ε hε
  have bm := hw.bm
  rw [integral_map hc.aemeasurable (hv.1.1.sub bm.1).norm.aestronglyMeasurable] at e
  refine ⟨fun x => w (code x),?_,e⟩
  clear bm e
  induction hw with
  | add _ _ h k => exact h.add k
  | @atom g hg =>
    obtain ⟨mg,z,eg⟩ := hg
    refine .atom ⟨bm_code hc mg,z,fun n => ?_⟩
    have hp : MeasurePreserving code μ (μ.map code) := ⟨hc,rfl⟩
    filter_upwards [hp.quasiMeasurePreserving.ae (eg n)] with x hx
    rw [eq] at hx
    exact hx

variable [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K] [BorelSpace K]
  [CompactSpace K] [SecondCountableTopology K]

private theorem GraphLimit.bm_all (hg : GraphLimit μ U ρ u code ν)
    (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (hfree : (u : Filter ℕ) ≤ atTop) (hc : Measurable code)
    (v : Tests ι K) (hv : ∀ j, BM (v j)) :
    (∫ y, ∏ j, v j (y j) ∂ν) = moment μ U ρ u univ (fun j x => v j (code x)) := by
  letI := isProbabilityMeasure_map (μ := μ) hc.aemeasurable
  let L : ProbabilityMeasure (Slots ι → K) := ⟨ν,inferInstance⟩
  have side : Sides (μ.map code) L := hg.marginal hc hl hu hfree
  have hd (j) : SlotApprox (μ.map code) Continuous (v j) := by
    intro δ hδ
    obtain ⟨g,hg,_⟩ := ((hv j).int (μ := μ.map code)).exists_boundedContinuous_integral_sub_le hδ
    exact ⟨g,⟨g.continuous.measurable,‖g‖,norm_nonneg _,g.norm_coe_le_norm⟩,g.continuous,hg⟩
  by_contra ne
  let V := fun j x => v j (code x)
  let δ := ‖tensorValue v L - moment μ U ρ u univ V‖ / 3
  have pos : 0 < δ := div_pos (norm_sub_pos_iff.mpr ne) (by norm_num)
  obtain ⟨w,bw,cw,e⟩ := telescope (μ.map code) (fun _ => Continuous) v hv hd pos
  let W := fun j x => w j (code x)
  have bv j : BM (V j) := bm_code hc (hv j)
  have bw' j : BM (W j) := bm_code hc (bw j)
  have aux (n) : ‖sample μ U ρ univ V n - sample μ U ρ univ W n‖ ≤ δ := by
    have q := double_prob (q := ρ n) (hl n)
    choose B _ b using fun j => (bv j).2
    choose C _ c using fun j => (bw' j).2
    unfold sample
    rw [← expect_sub q (val_bound μ univ b) (val_bound μ univ c)]
    apply (bounded_sum q _).2
    intro p
    have h := e (pointLaw hu hc p) (pointLaw.sides p)
    rw [tensor_point hv,tensor_point bw] at h
    exact h
  have b := le_of_tendsto (((sampled_limit (U := U) hl u univ bv).sub
    (sampled_limit (U := U) hl u univ bw')).norm) (Eventually.of_forall aux)
  have eq : tensorValue w L = moment μ U ρ u univ W := hg.tensors univ w cw
  rw [← eq,norm_sub_rev] at b
  have a := (norm_sub_le_norm_sub_add_norm_sub (tensorValue v L) (tensorValue w L)
    (moment μ U ρ u univ V)).trans (add_le_add (e _ side) b)
  unfold δ at a pos
  linarith

theorem GraphLimit.bm_tensors (hg : GraphLimit μ U ρ u code ν)
    (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (hfree : (u : Filter ℕ) ≤ atTop) (hc : Measurable code)
    (s : Finset (Slots ι)) (v : Tests ι K) (hv : ∀ j, BM (v j)) :
    (∫ y, ∏ j ∈ s, v j (y j) ∂ν) = moment μ U ρ u s (fun j x => v j (code x)) := by
  have hp j : BM (padded s v j) := by
    unfold padded
    by_cases h : j ∈ s
    · simpa [padded,h] using hv j
    · simp only [padded,h,if_false]
      exact ⟨measurable_const,1,zero_le_one,fun _ => norm_one.le⟩
  have eq := hg.bm_all hl hu hfree hc (padded s v) hp
  change _ = moment μ U ρ u univ (padded s (fun j x => v j (code x))) at eq
  unfold moment sample values at eq ⊢
  simp_rw [pad_row] at eq
  refine Eq.trans (integral_congr_ae ?_) eq
  filter_upwards with y
  unfold padded
  rw [← prod_filter]
  simp

end Dynamics.JointRotation.Join
