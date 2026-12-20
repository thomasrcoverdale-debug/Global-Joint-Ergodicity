import Dynamics.NextFactor
import Dynamics.JoinCenter
import Dynamics.JoinKron
import Dynamics.AdvanceMarked

/-! In a minimal joining, a mixed moment containing both a pure and
a continuous spectral coordinate vanishes. Average diagonal translates
before taking a square. The eigenfunction disappears from the difference,
leaving exactly a proper marginal to which independence applies. -/
open Filter MeasureTheory Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Join
set_option maxHeartbeats 600000
open Dynamics.Joint.Strip Diagonal
variable {A B X ι : Type}

private theorem sq_expect {q : A → ℝ} (hq : prob q) {f : A → ℂ}
    (hb : ∀ a, ‖f a‖ ≤ 1) :
    ‖expect q f‖ ^ 2 ≤ mean q (fun a => ‖f a‖ ^ 2) := by
  have le : ‖expect q f‖ ≤ mean q (fun a => ‖f a‖) := by
    refine (norm_tsum_le_tsum_norm (bounded_sum hq hb).1).trans_eq ?_
    refine tsum_congr fun a => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hq.1 a)]
  exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans
    (rms hq (u := fun a => ‖f a‖) (fun a => ⟨norm_nonneg _,hb a⟩))

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem sample_bound_of_shift [Countable B] [Nonempty B] {q : A → ℝ} (hq : prob q)
    {r : B → ℝ} (hr : prob r) {F : A → ℂ} {G : A → B → X → ℂ}
    (hg : ∀ p b, Measurable (G p b)) (bg : ∀ p b x, ‖G p b x‖ ≤ 1)
    (hc : ∀ p b, (∫ x, G p b x ∂μ) = F p) :
    ‖expect q F‖ ^ 2 ≤ (expect (twice r) (fun b =>
      expect q (fun p => covariance μ (G p) 0 b))).re := by
  have hr' := double_prob hr
  have bd p b := (corr_norm (μ := μ) (bg p) b).2
  rw [← Diagonal.swap hq hr' (f := fun p => covariance μ (G p) 0) bd]
  have s := (bounded_sum hq (f := fun p => expect (twice r) (covariance μ (G p) 0))
    (fun p => (bounded_sum hr' (bd p)).2)).1.of_norm
  have bF (p) : ‖F p‖ ≤ 1 := by
    rw [← hc p (Classical.arbitrary B)]
    simpa using norm_integral_le_of_norm_le_const (μ := μ)
      (ae_of_all μ (bg p (Classical.arbitrary B)))
  have t := (weighted hq (u := fun p => ‖F p‖^2)
    (fun p => ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (bF p)⟩)).1
  apply (sq_expect hq bF).trans
  rw [expect,Complex.re_tsum s]
  refine t.tsum_le_tsum ?_ (Complex.hasSum_re s.hasSum).summable
  intro p
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (scalar_shift hr (hg p) (bg p) (hc p)) (hq.1 _)

variable {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {s : Finset (Slots ι)} {f : Tests ι X} {j k : Slots ι}

private def transRow (U : ι → Equiv.Perm X) (s : Finset (Slots ι)) (f : Tests ι X)
    (i : ι) (p : PairTimes ι) (b : ℤ) :=
  row U s (fun j x => f j ((U i ^ b) x)) p

omit [IsProbabilityMeasure μ] in
private theorem transRow_cov (hu : ∀ i, Pres μ (U i)) (i : ι) (hj : j ∈ s)
    (b : ℤ × ℤ) {c : ℂ} (hc : ∀ᵐ x ∂μ, diff (U i) f b j x = c) (p : PairTimes ι) :
    covariance μ (transRow U s f i p) 0 b =
      c * values μ U (s.erase j) (diff (U i) f b) p := by
  rw [values,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [((preserve hu j) (slot p j)).quasiMeasurePreserving.tendsto_ae.eventually hc]
    with x hx
  have eq := update_row (U := U) hj (diff (U i) f b) (diff (U i) f b j) p x
  rw [Function.update_eq_self,show diff (U i) f b j (graph U p x j) = c from hx] at eq
  rw [← eq]
  simp only [transRow,row,diff,sub_zero,map_prod,prod_mul_distrib]

theorem Minimal.dispersed_sample (hs : Minimal μ U ρ u s)
    (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i)) (i : ι)
    (co : ∀ i l, Commute (U i) (U l)) (hj : j ∈ s) (hk : k ∈ s.erase j)
    (hf : ∀ j, Measurable (f j)) (hb : ∀ j x, ‖f j x‖ ≤ 1)
    (hc : ∀ b, ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ᵐ x ∂μ, diff (U i) f b j x = c)
    (hd : Dispersed μ (U i) (f k)) :
    Tendsto (sample μ U ρ s f) atTop (𝓝 0) := by
  let G := transRow U s f i
  have mg (p b) : Measurable (G p b) := by
    exact (row_bm hu s (f := fun j x => f j ((U i ^ b) x)) (fun l =>
      ⟨(hf l).comp (hu i b).measurable,1,zero_le_one,fun x => hb l _⟩) p).1
  have bg (p b x) : ‖G p b x‖ ≤ 1 := by
    unfold G transRow row
    rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun l _ => hb l _)
  have inv (p b) : (∫ x, G p b x ∂μ) = values μ U s f p := row_invariant hu co s f p i b
  choose c cb eq using hc
  let L (n : ℕ) (b : ℤ × ℤ) := expect (twice (ρ n)) (fun p => covariance μ (G p) 0 b)
  let D (b : ℤ × ℤ) := c b * product μ (s.erase j) (diff (U i) f b)
  have lb (n b) : ‖L n b‖ ≤ 1 :=
    (bounded_sum (double_prob (q := ρ n) (hl n)) (f := fun p => covariance μ (G p) 0 b)
      (fun p => (corr_norm (bg p) b).2)).2
  have lim (b) : Tendsto (fun n => L n b) atTop (𝓝 (D b)) := by
    apply ((hs.2.2.1 _ (erase_ssubset hj) _ (diff_bm (hu i) hf hb b)).const_mul (c b)).congr
    intro n
    simp only [L,G,sample,transRow_cov hu i hj b (eq b),expect_mul]
  let a (b : ℤ × ℤ) (l : Slots ι) := ‖∫ x, diff (U i) f b l x ∂μ‖
  have ab (b l) : a b l ≤ 1 := by
    simpa [a] using norm_integral_le_of_norm_le_const (μ := μ)
      (ae_of_all μ (diff_bound (U i) hb b l))
  have le (b) : ‖D b‖ ≤ a b k := by
    unfold D product
    rw [norm_mul,norm_prod]
    apply (mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _) (cb b)).trans
    change ∏ l ∈ s.erase j, a b l ≤ a b k
    rw [← mul_prod_erase _ _ hk]
    exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
      (fun _ _ => ab _ _))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨q,hq,hsmall⟩ := hd ((ε ^ 2) ^ 2) (by positivity)
  have dq := double_prob hq
  have db (b) := (le b).trans (ab b k)
  have ne : ‖expect (twice q) D‖ < ε ^ 2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (sq_nonneg _)
    apply (sq_expect dq db).trans_lt
    have dd := weighted (u := fun b => ‖D b‖ ^ 2) dq
      (fun b => ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (db b)⟩)
    have da := weighted (u := fun b => a b k ^ 2) dq
      (fun b => ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (ab b k)⟩)
    exact lt_of_le_of_lt (dd.1.tsum_le_tsum (fun b => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (le b) 2) (dq.1 b)) da.1) hsmall
  have re := (Complex.continuous_re.tendsto _).comp (Diagonal.limit dq (f := L) (g := D) lb lim)
  filter_upwards [re.eventually (gt_mem_nhds ((Complex.re_le_norm _).trans_lt ne))] with n hn
  rw [dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le
    ((sample_bound_of_shift (double_prob (q := ρ n) (hl n)) hq mg bg inv).trans_lt hn)

end Dynamics.JointRotation.Join

end

/-! Residual coordinates force vanishing for any mixed pure test.
The approximation of the pure slot only needs L¹ control. -/
open Filter MeasureTheory Topology Finset Function
open scoped ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Join
set_option maxHeartbeats 600000
open Diagonal
variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {s : Finset (Slots ι)} {f : Tests ι X} {j k : Slots ι} {g : X → ℂ}

theorem moment_slot_mul (hl : ∀ n, Law (ρ n)) (hj : j ∈ s)
    (hf : ∀ j, BM (f j)) (hg : BM g) (c : ℂ) :
    moment μ U ρ u s (update f j (fun x => c * g x)) =
      c * moment μ U ρ u s (update f j g) := by
  apply Tendsto.limUnder_eq
  apply ((sampled_limit hl u s (U := U) (μ := μ) (bm_update hf j hg)).const_mul c).congr
  intro n
  rw [sample,← expect_mul]
  apply congrArg (expect (twice (ρ n)))
  funext p
  simp only [values,update_row hj,mul_assoc,integral_const_mul]

private theorem moment_bound (hl : ∀ n, Law (ρ n)) (hu : ∀ l, Pres μ (U l))
    (hj : j ∈ s) (hf : ∀ j, Measurable (f j)) (hb : ∀ j x, ‖f j x‖ ≤ 1)
    (hg : BM g) : ‖moment μ U ρ u s (update f j g)‖ ≤ ∫ x, ‖g x‖ ∂μ := by
  have hm : ∀ j, BM (f j) := fun l => ⟨hf l,1,zero_le_one,hb l⟩
  have hv (p) : ‖values μ U s (update f j g) p‖ ≤ ∫ x, ‖g x‖ ∂μ := by
    have hp := preserve hu j
    rw [← hp.integral (slot p j) (fun x => ‖g x‖)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi := ((hp (slot p j)).integrable_comp hg.1.norm.aestronglyMeasurable).mpr
      (hg.int (μ := μ)).norm
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi
    filter_upwards with x
    rw [update_row hj,norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [row,norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun l _ => hb l _)
  exact le_of_tendsto' (sampled_limit hl u s (bm_update hm j hg)).norm
    (fun n => (bounded_sum (double_prob (q := ρ n) (hl n)) hv).2)

private theorem constant_diff (i : ι) (ht : Ergodic (U i) μ)
    (hb : ∀ x, ‖f j x‖ ≤ 1) (he : Eigen μ (U i) (f j))
    (b : ℤ × ℤ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ᵐ x ∂μ, diff (U i) f b j x = c := by
  obtain ⟨⟨m,_⟩,z,hz⟩ := he
  have h1 : ∀ᵐ x ∂μ, f j (U i x) = (z:ℂ) * f j x := by simpa using hz 1
  obtain ⟨r,hr⟩ := eigen_modulus ht m h1
  let c := (z:ℂ)^b.1 * conj ((z:ℂ)^b.2) * (r^2 : ℝ)
  have eq : ∀ᵐ x ∂μ, diff (U i) f b j x = c := by
    filter_upwards [hz b.1,hz b.2,hr] with x ha hb' hx
    unfold diff c
    rw [ha,hb',map_mul,← hx,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    ring
  refine ⟨c,?_,eq⟩
  obtain ⟨x,hx⟩ := eq.exists
  rw [← hx,diff,norm_mul,RCLike.norm_conj]
  exact mul_le_one₀ (hb _) (norm_nonneg _) (hb _)

theorem Minimal.mixed_atom (hs : Minimal μ U ρ u s)
    (hl : ∀ n, Law (ρ n)) (he : ∀ l, Ergodic (U l) μ) (hi : ∀ l, Measurable ⇑(U l)⁻¹)
    (co : ∀ l d, Commute (U l) (U d)) (i : ι) (hj : j ∈ s) (hk : k ∈ s.erase j)
    (hf : ∀ l, Measurable (f l)) (hb : ∀ l x, ‖f l x‖ ≤ 1)
    (hd : Dispersed μ (U i) (f k)) (hg : Eigen μ (U i) g) :
    moment μ U ρ u s (update f j g) = 0 := by
  have hu l := Pres.of_ergodic (he l) (hi l)
  obtain ⟨B,hB,bg⟩ := hg.1.2
  let C := Complex.ofReal (B+1)
  have hp : 0 < B+1 := by linarith
  have ne : C ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  let w := fun x => C⁻¹ * g x
  have mw : Measurable w := measurable_const.mul hg.1.1
  have bw (x) : ‖w x‖ ≤ 1 := by
    rw [show w x = C⁻¹ * g x from rfl,norm_mul,norm_inv]
    unfold C
    rw [Complex.norm_real,Real.norm_of_nonneg hp.le,inv_mul_le_one₀ hp]
    exact (bg x).trans (le_add_of_nonneg_right zero_le_one)
  let v := update f j w
  have mv (l) : Measurable (v l) := by
    by_cases h : l = j
    · simpa [v,h] using mw
    simpa [v,h] using hf l
  have bv (l x) : ‖v l x‖ ≤ 1 := by
    by_cases h : l = j
    · simpa [v,h] using bw x
    simpa [v,h] using hb l x
  have ev : Eigen μ (U i) (v j) := by
    obtain ⟨z,hz⟩ := hg.2
    refine ⟨⟨mv j,1,zero_le_one,bv j⟩,z,fun n => ?_⟩
    filter_upwards [hz n] with x hx
    simp only [v,update_self,w,hx,mul_left_comm C⁻¹]
  have dv : Dispersed μ (U i) (v k) := by simpa [v,(mem_erase.mp hk).1] using hd
  have h := hs.dispersed_sample hl hu i co hj hk mv bv
    (constant_diff i (he i) (bv j) ev) dv
  have hm : ∀ l, BM (f l) := fun l => ⟨hf l,1,zero_le_one,hb l⟩
  have ha : moment μ U ρ u s (update f j w) = 0 := (h.mono_left hs.1).limUnder_eq
  rw [show g = fun x => C * w x from funext fun x => (mul_inv_cancel_left₀ ne (g x)).symm,
    moment_slot_mul hl hj hm ⟨mw,1,zero_le_one,bw⟩,ha,mul_zero]

theorem Minimal.mixed_moment (hs : Minimal μ U ρ u s)
    (hl : ∀ n, Law (ρ n)) (he : ∀ l, Ergodic (U l) μ) (hi : ∀ l, Measurable ⇑(U l)⁻¹)
    (co : ∀ l d, Commute (U l) (U d)) (i : ι) (hj : j ∈ s) (hk : k ∈ s.erase j)
    (hf : ∀ l, Measurable (f l)) (hb : ∀ l x, ‖f l x‖ ≤ 1)
    (hd : Dispersed μ (U i) (f k)) (hg : Approx μ (U i) g) :
    moment μ U ρ u s (update f j g) = 0 := by
  have hu l := Pres.of_ergodic (he l) (hi l)
  have hm : ∀ l, BM (f l) := fun l => ⟨hf l,1,zero_le_one,hb l⟩
  have sub {v w : X → ℂ} (hv : BM v) (hw : BM w) :
      moment μ U ρ u s (update f j (v - w)) =
        moment μ U ρ u s (update f j v) - moment μ U ρ u s (update f j w) := by
    simpa only [update_self,update_idem] using moment_sub (U := U) hl hu hj u (bm_update hm j hv) hw
  have poly {w} (hw : Poly μ (U i) w) : moment μ U ρ u s (update f j w) = 0 := by
    induction hw with
    | atom h => exact hs.mixed_atom hl he hi co i hj hk hf hb hd h
    | add h t ih it =>
      have e := sub (h.bm.add t.bm) t.bm
      rw [add_sub_cancel_right,ih,it,sub_zero] at e
      exact e.symm
  by_contra ne
  obtain ⟨w,hw,h⟩ := hg.2 _ (norm_pos_iff.mpr ne)
  have lt := (moment_bound (u := u) hl hu hj hf hb (hg.1.sub hw.bm)).trans_lt h
  rw [sub hg.1 hw.bm,poly hw,sub_zero] at lt
  exact lt_irrefl _ lt

end Dynamics.JointRotation.Join

end

/-! A minimal obstruction has a unit-bounded witness orthogonal to the
common Kronecker factor at every retained coordinate. -/
open Filter MeasureTheory Topology Finset Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
set_option maxHeartbeats 600000
open Diagonal
variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {s : Finset (Slots ι)} {f : Tests ι X} {j k : Slots ι}

private def DiskTest (f : Tests ι X) : Prop :=
  (∀ j, Measurable (f j)) ∧ ∀ j x, ‖f j x‖ ≤ 1

private theorem DiskTest.bm (h : DiskTest f) (j) : BM (f j) :=
  ⟨h.1 j,1,zero_le_one,h.2 j⟩

private theorem DiskTest.replace (h : DiskTest f) (j : Slots ι)
    {g : X → ℂ} (hg : Measurable g) (bg : ∀ x, ‖g x‖ ≤ 1) :
    DiskTest (update f j g) := by
  constructor
  · intro i
    by_cases e : i = j
    · rw [e,update_self]
      exact hg
    rw [update_of_ne e]
    exact h.1 i
  · intro i x
    by_cases e : i = j
    · simpa [e] using bg x
    simpa [e] using h.2 i x

private theorem one_more (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (hj : j ∈ s) (hf : DiskTest f)
    (hn : moment μ U ρ u s f ≠ moment μ U ρ u s (update f j (project μ U (f j)))) :
    ∃ g : X → ℂ, DiskTest (update f j g) ∧
      (∀ i, OffKronecker μ (U i) g) ∧ moment μ U ρ u s (update f j g) ≠ 0 := by
  let p := project μ U (f j)
  let g (x : X) := (f j x - p x)/2
  have mp := project_meas μ U (f j)
  have bp := project_bound μ U (f j)
  have mg : Measurable g := ((hf.1 j).sub mp).div_const _
  have bg (x) : ‖g x‖ ≤ 1 := by
    unfold g
    rw [norm_div]
    have h := (norm_sub_le (f j x) (p x)).trans (add_le_add (hf.2 j x) (bp x))
    norm_num
    linarith
  refine ⟨g,hf.replace j mg bg,fun i => residual i (hf.1 j) (hf.2 j),?_⟩
  intro e
  have h := moment_sub hl hu hj u hf.bm (show BM p from ⟨mp,1,zero_le_one,bp⟩)
  have eq : f j - p = fun x => (2:ℂ) * g x := by
    funext x
    simp only [Pi.sub_apply,g]
    ring
  rw [eq,moment_slot_mul hl hj hf.bm ⟨mg,1,zero_le_one,bg⟩,e,mul_zero] at h
  exact hn (sub_eq_zero.mp h.symm)

private theorem slot_approx (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i l, Commute (U i) (U l)) (j : Slots ι) (g : X → ℂ) :
    Approx μ (useMap U j) (project μ U g) := by
  cases j <;> exact project_approx he hi co _ g

variable [Fintype ι]

private theorem first_off (hs : Minimal μ U ρ u s)
    (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i l, Commute (U i) (U l)) (pure : PureTests μ U ρ)
    (hf : DiskTest f) (hn : moment μ U ρ u s f ≠ product μ s f) :
    ∃ k ∈ s, ∃ v : Tests ι X, DiskTest v ∧
      (∀ i, OffKronecker μ (U i) (v k)) ∧ moment μ U ρ u s v ≠ 0 := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  by_contra! h
  have aux (t : Finset (Slots ι)) (ht : t ⊆ s) : ∃ v : Tests ι X, DiskTest v ∧
      (∀ j ∈ t, Approx μ (useMap U j) (v j)) ∧ moment μ U ρ u s v ≠ product μ s v := by
    induction t using Finset.induction_on with
    | empty => exact ⟨f,hf,by simp,hn⟩
    | @insert j t hj ih =>
      obtain ⟨hjs,hts⟩ := insert_subset_iff.mp ht
      obtain ⟨v,hv,a,b⟩ := ih hts
      let p := project μ U (v j)
      refine ⟨update v j p,hv.replace j (project_meas μ U _) (project_bound μ U _),?_,?_⟩
      · intro l hl'
        rcases mem_insert.mp hl' with e|hm
        · subst l
          rw [update_self]
          exact slot_approx he hi co _ _
        rw [update_of_ne (show l ≠ j by rintro rfl; exact hj hm)]
        exact a l hm
      intro e
      have eq : (∫ x, p x ∂μ) = ∫ x, v j x ∂μ :=
        (integral_congr_ae (project_ae U (hv.1 j) (hv.2 j))).trans
          (integral_condExp (eigenField_le μ U))
      rw [update_product hjs,eq] at e
      have ep : product μ s v = (∫ x, v j x ∂μ) * product μ (s.erase j) v :=
        (mul_prod_erase s (fun l => ∫ x, v l x ∂μ) hjs).symm
      rw [← ep] at e
      obtain ⟨g,d,o,ne⟩ := one_more hl hu hjs hv (b.trans_eq e.symm)
      exact ne (h j hjs (update v j g) d (by rw [update_self]; exact o))
  obtain ⟨v,d,a,b⟩ := aux s Subset.rfl
  exact b ((pure_unit hl he hi pure s a (fun j _ => d.2 j)).mono_left hs.1).limUnder_eq

theorem Minimal.all_off (hs : Minimal μ U ρ u s)
    (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i l, Commute (U i) (U l)) (pure : PureTests μ U ρ)
    (hf : ∀ l, Measurable (f l)) (hb : ∀ l x, ‖f l x‖ ≤ 1)
    (hn : moment μ U ρ u s f ≠ product μ s f) :
    ∃ v : Tests ι X, (∀ l, Measurable (v l)) ∧ (∀ l x, ‖v l x‖ ≤ 1) ∧
      (∀ j ∈ s, ∀ i, OffKronecker μ (U i) (v j)) ∧ moment μ U ρ u s v ≠ 0 := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  obtain ⟨k,hk,v,d,a,b⟩ := first_off hs hl he hi co pure ⟨hf,hb⟩ hn
  obtain ⟨i,_⟩ : ∃ i, useMap U k = U i := by cases k <;> exact ⟨_,rfl⟩
  have aux (t : Finset (Slots ι)) (ht : t ⊆ s.erase k) : ∃ w : Tests ι X, DiskTest w ∧
      (∀ j ∈ insert k t, ∀ i, OffKronecker μ (U i) (w j)) ∧ moment μ U ρ u s w ≠ 0 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨v,d,by simpa using a,b⟩
    | @insert j t hj ih =>
      obtain ⟨hjs,hts⟩ := insert_subset_iff.mp ht
      obtain ⟨w,hw,off,ne⟩ := ih hts
      obtain ⟨hjk,hj'⟩ := mem_erase.mp hjs
      have dk := ((off k (mem_insert_self _ _) i).spectrum (hu i) (hw.bm k)).dispersed
      have z := hs.mixed_moment hl he hi co i hj' (mem_erase.mpr ⟨hjk.symm,hk⟩)
        hw.1 hw.2 dk (project_approx he hi co i (w j))
      obtain ⟨g,dg,og,ng⟩ := one_more hl hu hj' hw (ne.trans_eq z.symm)
      refine ⟨update w j g,dg,?_,ng⟩
      intro l h
      by_cases e : l = j
      · rw [e,update_self]
        exact og
      rw [update_of_ne e]
      exact off l (by simpa [e] using h)
  obtain ⟨w,dw,ow,nw⟩ := aux (s.erase k) Subset.rfl
  rw [insert_erase hk] at ow
  exact ⟨w,dw.1,dw.2,ow,nw⟩

end Dynamics.JointRotation.Join

end

open Filter MeasureTheory Topology Finset Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Diagonal
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {s : Finset (Slots ι)}

/-- A minimal failure can be witnessed entirely by continuous-spectrum
observables. The conclusion applies to the auxiliary laws used in the
reduction and does not require cancellation on the full dual group. -/
theorem Minimal.off_witness (hs : Minimal μ U ρ u s)
    (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i l, Commute (U i) (U l)) (pure : PureTests μ U ρ) :
    ∃ v : Tests ι X, (∀ l, Measurable (v l)) ∧ (∀ l x, ‖v l x‖ ≤ 1) ∧
      (∀ j ∈ s, ∀ i, OffKronecker μ (U i) (v j)) ∧ moment μ U ρ u s v ≠ 0 := by
  obtain ⟨f,hf,ne⟩ := hs.2.2.2
  choose B hB hb using fun j => (hf j).2
  let c (j : Slots ι) : ℂ := ↑(B j + 1)
  let w (j : Slots ι) (x : X) := (c j)⁻¹ * f j x
  have hp (j) : 0 < B j + 1 := add_pos_of_nonneg_of_pos (hB _) one_pos
  have hz (j) : c j ≠ 0 := Complex.ofReal_ne_zero.mpr (hp j).ne'
  have mw (j) : Measurable (w j) := measurable_const.mul (hf j).1
  have bw (j x) : ‖w j x‖ ≤ 1 := by
    unfold w c
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (hp j).le,inv_mul_le_one₀ (hp j)]
    exact (hb _ _).trans (le_add_of_nonneg_right zero_le_one)
  have eq (j : Slots ι) (x : X) : c j * w j x = f j x := mul_inv_cancel_left₀ (hz j) _
  apply hs.all_off hl he hi co pure mw bw
  intro h
  have t := ((sampled_limit (μ := μ) (U := U) hl u s (f := w)
    (fun j => ⟨mw j,1,zero_le_one,bw j⟩)).const_mul (∏ j ∈ s, c j))
  rw [h] at t
  have e : (∏ j ∈ s, c j) * product μ s w = product μ s f := by
    unfold product
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    simp_rw [eq]
  rw [e] at t
  apply ne
  apply Tendsto.limUnder_eq
  refine t.congr fun n => ?_
  rw [sample,← expect_mul]
  apply congrArg (expect (twice (ρ n)))
  funext p
  simp only [values,row,← integral_const_mul,← prod_mul_distrib,eq]

end Dynamics.JointRotation.Join
end

/-! The same supporting graph law and all proper product marginals can
be chosen for the continuous-spectrum witness. -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Diagonal
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 500000

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

theorem Initial.off_law (h : Initial μ U ρ) (hl : ∀ n, Law (ρ n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i l, Commute (U i) (U l)) (pure : PureTests μ U ρ) :
    ∃ (u : Ultrafilter ℕ) (s : Finset (Slots ι)) (v : Tests ι X)
      (hb : ∀ j x, ‖v j x‖ ≤ 1) (hu : ∀ j, Pres μ (U j)) (hc : Measurable (encode U hb))
      (ν : Measure (Slots ι → Model U 1)) (θ : ProbabilityMeasure (Slots ι → Model U 1)),
      Minimal μ U ρ u s ∧ (∀ j, BM (v j)) ∧
      (∀ j ∈ s, ∀ i, OffKronecker μ (U i) (v j)) ∧
      (∀ j ∈ s, (∫ x, v j x ∂μ) = 0) ∧ (∀ j ∈ s, ¬ Approx μ (useMap U j) (v j)) ∧
      moment μ U ρ u s v ≠ 0 ∧ IsProbabilityMeasure ν ∧
      GraphLimit μ U ρ u (encode U hb) ν ∧
      (∀ t, t ⊂ s → ν.map (fun y (j : t) => y j.val) = Measure.pi (fun _ : t => μ.map (encode U hb))) ∧
      NestedLimit (fun n => twice (ρ n)) u (pointLaw hu hc) ν ∧
      Occurs (fun n => twice (ρ n)) u (pointLaw hu hc) θ ∧
      (∫ y, ∏ j ∈ s, sensor j (y j) ∂(θ : Measure (Slots ι → Model U 1))) ≠ 0 := by
  obtain ⟨u,s,_,_,_,_,hs,_⟩ := h
  obtain ⟨v,hv,hb,off,hn⟩ := hs.off_witness hl he hi co pure
  have bv j : BM (v j) := ⟨hv j,1,zero_le_one,hb j⟩
  have hu j := Pres.of_ergodic (he j) (hi j)
  have hz (j) (hj : j ∈ s) : (∫ x, v j x ∂μ) = 0 := by
    cases j with
    | inl i => exact (off _ hj i).mean_zero (hu i)
    | inr i => exact (off _ hj i).mean_zero (hu i)
  have ha (j) (hj : j ∈ s) : ¬ Approx μ (useMap U j) (v j) := by
    obtain ⟨i,ei⟩ : ∃ i, useMap U j = U i := by cases j <;> exact ⟨_,rfl⟩
    rw [ei]
    intro a
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (s.erase j).card by
      rw [card_erase_of_mem hj]
      have := hs.2.1
      omega)
    have d := ((off k (mem_erase.mp hk).2 i).spectrum (hu i) (bv k)).dispersed
    have z := hs.mixed_moment hl he hi co i hj hk hv hb d a
    rw [Function.update_eq_self] at z
    exact hn z
  letI : CompactSpace (Metric.closedBall (0:ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc := enc_meas hu bv hb
  obtain ⟨ν,hν,hg⟩ := graph_limit hl hu hc u
  have hd := hg.distribution hl hu hc
  let F (y : Slots ι → Model U 1) := ∏ j ∈ s, sensor j (y j)
  have hF : Continuous F := continuous_finset_prod _ fun j _ => (sensor_cont j).comp (continuous_apply j)
  have hne : (∫ y, F y ∂ν) ≠ 0 := by
    unfold F
    rw [hg.tensors s sensor sensor_cont]
    exact hn
  obtain ⟨θ,ht,hθ⟩ := hd.select hF hne
  exact ⟨u,s,v,hb,hu,hc,ν,θ,hs,bv,off,hz,ha,hn,hν,hg,
    fun t h' => hg.proper_law hc hs.1 (hs.2.2.1 t h'),hd,ht,hθ⟩

/-- Ordinary convergence restricted to single-layout tuples whose active
entries have continuous spectrum in every direction. The other entries
are identically one, so the test covers every subfamily. -/
def OffTests (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ f : ι → X → ℂ, (∀ i, Measurable (f i)) → (∀ i x, ‖f i x‖ ≤ 1) →
    (∀ j, f j = 1 ∨ ∀ i, OffKronecker μ (U i) (f j)) → Good μ ρ U f

/-- Under pair and pure tests, the single-layout continuous-spectrum
tests give ordinary convergence on all unit tuples. The same laws are
used throughout. -/
theorem ordinary_of_off_tests (hl : ∀ n, Law (ρ n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (pair : PairTests μ U ρ)
    (pure : PureTests μ U ρ) (tests : OffTests μ U ρ) :
    ∀ f : ι → X → ℂ, (∀ i, Measurable (f i)) → (∀ i x, ‖f i x‖ ≤ 1) → Good μ ρ U f := by
  intro f hf hb
  have hu i := Pres.of_ergodic (he i) (hi i)
  have bm (i) : BM (f i) := ⟨hf i,1,zero_le_one,hb i⟩
  refine first_of_doubled hl he hi bm hb ?_
  by_contra bad
  obtain ⟨u,s,hs⟩ := minimal hl hu pair bm bad
  obtain ⟨v,mv,bv,off,ne⟩ := hs.off_witness hl he hi co pure
  let w := padded s v
  have hw (j) : Measurable (w j) ∧ (∀ x, ‖w j x‖ ≤ 1) ∧
      (w j = 1 ∨ ∀ i, OffKronecker μ (U i) (w j)) := by
    by_cases hj : j ∈ s
    · rw [show w j = v j by funext x; simp [w,padded,hj]]
      exact ⟨mv j,bv j,.inr (off j hj)⟩
    rw [show w j = 1 by funext x; simp [w,padded,hj]]
    exact ⟨measurable_const,fun x => by simp,.inl rfl⟩
  have bmw j : BM (w j) := ⟨(hw j).1,1,zero_le_one,(hw j).2.1⟩
  have side (e : ι → Slots ι) : Good μ ρ U (w ∘ e) :=
    tests _ (fun i => (hw (e i)).1) (fun i => (hw (e i)).2.1) (fun i => (hw (e i)).2.2)
  have lim := pair_limit hl hu (f := w ∘ Sum.inl) (g := w ∘ Sum.inr)
    (fun i => bmw (.inl i)) (fun i => bmw (.inr i))
    (fun i => (hw (.inl i)).2.1) (fun i => (hw (.inr i)).2.1) (side Sum.inl) (side Sum.inr)
  have eq : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = padded s v := by
    funext j
    cases j <;> rfl
  rw [eq,pad_product] at lim
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hs.2.1)
  have hz : (∫ x, v j x ∂μ) = 0 := by
    cases j with
    | inl i => exact (off _ hj i).mean_zero (hu i)
    | inr i => exact (off _ hj i).mean_zero (hu i)
  rw [show product μ s v = 0 from prod_eq_zero hj hz] at lim
  apply ne
  apply Tendsto.limUnder_eq
  refine (lim.mono_left hs.1).congr fun n => ?_
  apply congrArg (expect (twice (ρ n)))
  funext p
  simp only [values,pad_row]

end Dynamics.JointRotation.Join
