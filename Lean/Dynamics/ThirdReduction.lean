import Dynamics.AdvanceMarkedLift
import Dynamics.AdvanceProjection
import Dynamics.NextFactorCommon

/-!
# Proper marginals of individual graph laws

If the averaged graphs are independent on a set of slots, a tensor
there with one continuous-spectrum entry tends to zero in mean absolute
value. Apply the diagonal shift bound separately on each layout before
averaging. In particular every supporting graph law has the corresponding
zero moments, simultaneously for all bounded measurable tests. The only
dependence left on a proper marginal comes from Kronecker coordinates.
-/

open Filter MeasureTheory Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Dynamics.Joint.Strip Diagonal
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 768

variable {A B X ι : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem mean_abs_shift [Countable B] {q : A → ℝ} (hq : prob q)
    {r : B → ℝ} (hr : prob r) {F : A → ℂ} (hb : ∀ p, ‖F p‖ ≤ 1)
    {G : A → B → X → ℂ} (hg : ∀ p b, Measurable (G p b))
    (bg : ∀ p b x, ‖G p b x‖ ≤ 1) (hc : ∀ p b, (∫ x, G p b x ∂μ) = F p) :
    mean q (fun p => ‖F p‖) ^ 2 ≤ (expect (twice r) (fun b =>
      expect q (fun p => covariance μ (G p) 0 b))).re := by
  have hr' := double_prob hr
  have bd p b := (corr_norm (μ := μ) (bg p) b).2
  rw [← Diagonal.swap hq hr' (f := fun p => covariance μ (G p) 0) bd]
  have sm := (bounded_sum hq (f := fun p => expect (twice r) (covariance μ (G p) 0))
    (fun p => (bounded_sum hr' (bd p)).2)).1.of_norm
  have sq := (weighted hq (u := fun p => ‖F p‖^2)
    (fun p => ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (hb p)⟩)).1
  apply (rms hq (u := fun p => ‖F p‖) (fun p => ⟨norm_nonneg _,hb p⟩)).trans
  rw [expect,Complex.re_tsum sm]
  refine sq.tsum_le_tsum ?_ (Complex.hasSum_re sm.hasSum).summable
  intro p
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (scalar_shift hr (hg p) (bg p) (hc p)) (hq.1 _)

variable {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {s t : Finset (Slots ι)} {k : Slots ι}

/-- The absolute value is inside the layout average. The hypothesis of
independence is only for unweighted averages of products on the same slots. -/
theorem Independent.mean_abs_zero (h : Independent μ U ρ atTop t)
    (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (co : ∀ i l, Commute (U i) (U l)) (i : ι) (hk : k ∈ t)
    {f : Tests ι X} (hf : ∀ j, Measurable (f j)) (hb : ∀ j x, ‖f j x‖ ≤ 1)
    (hd : Dispersed μ (U i) (f k)) :
    Tendsto (fun n => mean (twice (ρ n)) (fun p => ‖values μ U t f p‖)) atTop (𝓝 0) := by
  let G (p : PairTimes ι) (b : ℤ) := row U t (fun j x => f j ((U i ^ b) x)) p
  have mg (p b) : Measurable (G p b) :=
    (row_bm hu t (f := fun j x => f j ((U i ^ b) x)) (fun l =>
      ⟨(hf l).comp (hu i b).measurable,1,zero_le_one,fun x => hb l _⟩) p).1
  have bg (p b x) : ‖G p b x‖ ≤ 1 := by
    unfold G row
    rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun l _ => hb l _)
  have inv (p b) : (∫ x, G p b x ∂μ) = values μ U t f p := row_invariant hu co t f p i b
  have bv (p) : ‖values μ U t f p‖ ≤ 1 := by
    simpa using val_bound μ (U := U) t (B := fun _ => 1) hb p
  have eq (p : PairTimes ι) (b : ℤ × ℤ) :
      covariance μ (G p) 0 b = values μ U t (diff (U i) f b) p := by
    simp only [covariance,G,values,row,diff,sub_zero,map_prod,prod_mul_distrib]
  let L (n : ℕ) (b : ℤ × ℤ) := expect (twice (ρ n)) (fun p => covariance μ (G p) 0 b)
  let D (b : ℤ × ℤ) := product μ t (diff (U i) f b)
  have lb (n b) : ‖L n b‖ ≤ 1 :=
    (bounded_sum (double_prob (q := ρ n) (hl n)) (f := fun p => covariance μ (G p) 0 b)
      (fun p => (corr_norm (bg p) b).2)).2
  have lim (b) : Tendsto (fun n => L n b) atTop (𝓝 (D b)) := by
    simpa only [L,eq,sample,D] using h _ (diff_bm (hu i) hf hb b)
  let a (b : ℤ × ℤ) (l : Slots ι) := ‖∫ x, diff (U i) f b l x ∂μ‖
  have ab (b l) : a b l ≤ 1 := by
    simpa [a] using norm_integral_le_of_norm_le_const (μ := μ)
      (ae_of_all μ (diff_bound (U i) hb b l))
  have le (b) : ‖D b‖ ≤ a b k := by
    unfold D product
    rw [norm_prod]
    change ∏ l ∈ t, a b l ≤ a b k
    rw [← mul_prod_erase _ _ hk]
    exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
      (fun _ _ => ab _ _))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨q,hq,hsmall⟩ := hd ((ε ^ 2) ^ 2) (by positivity)
  have dq := double_prob hq
  have sa := weighted (u := fun b => a b k) dq (fun b => ⟨norm_nonneg _,ab b k⟩)
  have lt : mean (twice q) (fun b => a b k) < ε ^ 2 :=
    lt_of_pow_lt_pow_left₀ 2 (sq_nonneg _) ((rms dq (u := fun b => a b k)
      (fun b => ⟨norm_nonneg _,ab b k⟩)).trans_lt hsmall)
  have ne : ‖expect (twice q) D‖ < ε ^ 2 := by
    have sd := (bounded_sum dq (f := D) (fun b => (le b).trans (ab b k))).1
    refine lt_of_le_of_lt ((norm_tsum_le_tsum_norm sd).trans (sd.tsum_le_tsum ?_ sa.1)) lt
    intro b
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (dq.1 _)]
    exact mul_le_mul_of_nonneg_left (le b) (dq.1 b)
  have re := (Complex.continuous_re.tendsto _).comp (Diagonal.limit dq lb lim)
  filter_upwards [re.eventually (gt_mem_nhds ((Complex.re_le_norm _).trans_lt ne))] with n hn
  have dn := double_prob (q := ρ n) (hl n)
  rw [dist_zero_right,Real.norm_of_nonneg
    (weighted dn (u := fun p => ‖values μ U t f p‖) (fun p => ⟨norm_nonneg _,bv p⟩)).2.1]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((mean_abs_shift dn hq bv mg bg inv).trans_lt hn)

variable [Fintype ι] {K : Type} [MeasurableSpace K] [TopologicalSpace K]
  [TopologicalSpace.MetrizableSpace K] [BorelSpace K] [SecondCountableTopology K] [CompactSpace K]
  {code : X → K} {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
  {θ : ProbabilityMeasure (Slots ι → K)}


/-- Passing from a mean absolute estimate to every individual occurrence. -/
theorem Occurs.zero_of_mean_abs
    (occ : Occurs (fun n => twice (ρ n)) u (pointLaw hu hc) θ)
    (hu' : (u : Filter ℕ) ≤ atTop) (hl : ∀ n, Law (ρ n))
    {f : Tests ι K} (hf : ∀ j, Measurable (f j)) (hb : ∀ j x, ‖f j x‖ ≤ 1)
    (lim : Tendsto (fun n => mean (twice (ρ n))
      (fun p => ‖values μ U t (fun j => f j ∘ code) p‖)) atTop (𝓝 0)) :
    (∫ y, ∏ j ∈ t, f j (y j) ∂(θ : Measure (Slots ι → K))) = 0 := by
  let v (j : Slots ι) := f j ∘ code
  have bv (j x) : ‖v j x‖ ≤ 1 := hb _ _
  have bf (j) : BM (padded t f j) := by
    change BM (fun x => padded t f j x)
    by_cases hj : j ∈ t
    · simpa [padded,hj] using (show BM (f j) from ⟨hf j,1,zero_le_one,hb j⟩)
    simpa [padded,hj] using
      (show BM (fun _ : K => (1:ℂ)) from ⟨measurable_const,1,zero_le_one,fun _ => by simp⟩)
  have e : tensorValue (padded t f) θ = ∫ y, ∏ j ∈ t, f j (y j)
      ∂(θ : Measure (Slots ι → K)) := by
    apply integral_congr_ae
    filter_upwards with y
    unfold padded
    rw [← prod_filter]
    simp
  rw [← e]
  by_contra hn
  have pos := occ.actual_layouts hl hu' bf hn
  have eq : (fun j x => padded t f j (code x)) = padded t v := by
    funext j x
    rfl
  rw [eq] at pos
  simp only [values,pad_row] at pos
  have bound (p) : ‖values μ U t v p‖ ≤ 1 := by
    simpa using val_bound μ (U := U) t (B := fun _ => 1) bv p
  exact (positive_mean_norm (fun n => double_prob (q := ρ n) (hl n)) bound
    (div_pos (norm_pos_iff.mpr hn) (by norm_num)) pos).not_zero lim

/-- Any one supporting law, with no exceptional set depending on the tests.
The factor code can be an arbitrary measurable map. -/
theorem Occurs.proper_dispersed_zero
    (occ : Occurs (fun n => twice (ρ n)) u (pointLaw hu hc) θ)
    (hs : Minimal μ U ρ u s) (ht : t ⊂ s) (hl : ∀ n, Law (ρ n))
    (co : ∀ i l, Commute (U i) (U l)) (i : ι) (hk : k ∈ t)
    {f : Tests ι K} (hf : ∀ j, Measurable (f j)) (hb : ∀ j x, ‖f j x‖ ≤ 1)
    (dv : Dispersed μ (U i) (f k ∘ code)) :
    (∫ y, ∏ j ∈ t, f j (y j) ∂(θ : Measure (Slots ι → K))) = 0 := by
  let v (j : Slots ι) := f j ∘ code
  have mv (j) : Measurable (v j) := (hf j).comp hc
  have bv (j x) : ‖v j x‖ ≤ 1 := hb _ _
  have lim := (hs.2.2.1 t ht).mean_abs_zero hl hu co i hk mv bv dv
  exact occ.zero_of_mean_abs hs.1 hl hf hb lim

theorem Occurs.proper_off_zero
    (occ : Occurs (fun n => twice (ρ n)) u (pointLaw hu hc) θ)
    (hs : Minimal μ U ρ u s) (ht : t ⊂ s) (hl : ∀ n, Law (ρ n))
    (co : ∀ i l, Commute (U i) (U l)) (i : ι) (hk : k ∈ t)
    {f : Tests ι K} (hf : ∀ j, Measurable (f j)) (hb : ∀ j x, ‖f j x‖ ≤ 1)
    (ho : OffKronecker μ (U i) (f k ∘ code)) :
    (∫ y, ∏ j ∈ t, f j (y j) ∂(θ : Measure (Slots ι → K))) = 0 :=
  occ.proper_dispersed_zero hs ht hl co i hk hf hb
    (ho.spectrum (hu i) ⟨(hf k).comp hc,1,zero_le_one,fun _ => hb k _⟩).dispersed

end Dynamics.JointRotation.Join

end

/-! The factor need only retain the action of the one generator used in
the shift estimate. Its remaining generators can be restricted arbitrarily. -/

open Filter MeasureTheory Topology Finset Function
open scoped ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Diagonal
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 768
variable {X ι τ K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {s t : Finset (Slots ι)} [MeasurableSpace K]
  {code : X → K} {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}

omit [IsProbabilityMeasure μ] in
private theorem pull_dispersion (hc : Measurable code) {T : Equiv.Perm K}
    {S : Equiv.Perm X} (hp : Pres (μ.map code) T)
    (eq : ∀ (n : ℤ) x, (T ^ n) (code x) = code ((S ^ n) x))
    {g : K → ℂ} (hm : Measurable g) (hd : Dispersed (μ.map code) T g) :
    Dispersed μ S (g ∘ code) := by
  have e (b : ℤ × ℤ) :
      (∫ y, g ((T ^ b.1) y) * conj (g ((T ^ b.2) y)) ∂μ.map code) =
        ∫ x, (g ∘ code) ((S ^ b.1) x) * conj ((g ∘ code) ((S ^ b.2) x)) ∂μ := by
    have hm' : Measurable (fun y => g ((T ^ b.1) y) * conj (g ((T ^ b.2) y))) :=
      (hm.comp (hp b.1).measurable).mul
        (Complex.continuous_conj.measurable.comp (hm.comp (hp b.2).measurable))
    rw [integral_map hc.aemeasurable hm'.aestronglyMeasurable]
    simp only [eq,Function.comp_apply]
  intro ε hε
  obtain ⟨q,hq,h⟩ := hd ε hε
  refine ⟨q,hq,?_⟩
  simpa only [e] using h

variable {θ : ProbabilityMeasure (Slots ι → K)}

omit [Fintype ι] in
private theorem replace_projections
    {f g : Tests ι K} (hf : ∀ j, Measurable (f j)) (hb : ∀ j x, ‖f j x‖ ≤ 1)
    (hg : ∀ j, Measurable (g j)) (bg : ∀ j x, ‖g j x‖ ≤ 1)
    (hz : ∀ k ∈ t, ∀ w : Tests ι K, (∀ j, Measurable (w j)) → (∀ j x, ‖w j x‖ ≤ 1) →
      w k = (fun x => (f k x - g k x)/2) →
      (∫ y, ∏ j ∈ t, w j (y j) ∂(θ : Measure (Slots ι → K))) = 0) :
    (∫ y, ∏ j ∈ t, f j (y j) ∂(θ : Measure (Slots ι → K))) =
      ∫ y, ∏ j ∈ t, g j (y j) ∂(θ : Measure (Slots ι → K)) := by
  let v (E : Finset (Slots ι)) (j : Slots ι) := if j ∈ E then g j else f j
  have m (E j) : Measurable (v E j) := by unfold v; split; exact hg j; exact hf j
  have b (E j x) : ‖v E j x‖ ≤ 1 := by unfold v; split; exact bg j x; exact hb j x
  let F (E : Finset (Slots ι)) (y : Slots ι → K) := ∏ j ∈ t, v E j (y j)
  have fi E : Integrable (F E) (θ : Measure (Slots ι → K)) := by
    apply BM.int
    refine ⟨t.measurable_prod fun j _ => (m E j).comp (measurable_pi_apply j),
      1,zero_le_one,fun y => ?_⟩
    unfold F
    rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => b E j _)
  let J (E) := ∫ y, F E y ∂(θ : Measure (Slots ι → K))
  have aux (E) (hE : E ⊆ t) : J ∅ = J E := by
    induction E using Finset.induction_on with
    | empty => rfl
    | @insert k E hne ih =>
      obtain ⟨hk,hEt⟩ := insert_subset_iff.mp hE
      let d (x : K) := (f k x - g k x)/2
      have md : Measurable d := ((hf k).sub (hg k)).div_const _
      have bd (x) : ‖d x‖ ≤ 1 := by
        unfold d
        rw [norm_div]
        have h := (norm_sub_le (f k x) (g k x)).trans (add_le_add (hb k x) (bg k x))
        norm_num
        linarith
      let w := update (v E) k d
      have mw j : Measurable (w j) := by
        by_cases e : j = k
        · rw [e]; simpa [w] using md
        simp only [w,update_of_ne e]; exact m E j
      have bw (j x) : ‖w j x‖ ≤ 1 := by
        by_cases e : j = k
        · rw [e]; simpa [w] using bd x
        simp only [w,update_of_ne e]; exact b E j x
      have z := hz k hk w mw bw (update_self k d (v E))
      refine (ih hEt).trans (sub_eq_zero.mp ?_)
      unfold J
      rw [← integral_sub (fi E) (fi (insert k E)),← mul_zero (2:ℂ),← z,← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have a : (∏ j ∈ t.erase k, v (insert k E) j (y j)) =
          ∏ j ∈ t.erase k, v E j (y j) :=
        prod_congr rfl fun j hj => by simp [v,(mem_erase.mp hj).1]
      have c : (∏ j ∈ t.erase k, w j (y j)) =
          ∏ j ∈ t.erase k, v E j (y j) :=
        prod_congr rfl fun j hj => by rw [show w j = v E j from update_of_ne (mem_erase.mp hj).1 _ _]
      dsimp only [F]
      rw [← mul_prod_erase t (fun j => v E j (y j)) hk,
        ← mul_prod_erase t (fun j => v (insert k E) j (y j)) hk,
        ← mul_prod_erase t (fun j => w j (y j)) hk,a,c]
      simp only [w,update_self,v,if_neg hne,if_pos (mem_insert_self _ _),d]
      ring
  have last : (∫ y, ∏ j ∈ t, g j (y j) ∂(θ : Measure (Slots ι → K))) = J t := by
    refine integral_congr_ae (ae_of_all _ fun y => prod_congr rfl fun j hj => ?_)
    simp [v,hj]
  rw [last]
  simpa [J,F,v] using aux t Subset.rfl

variable [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [CompactSpace K]

/-- Projection on the coded space, even when its family of maps retains
only one source generator. No extra intertwining is needed. -/
theorem Occurs.proper_factor_project
    (occ : Occurs (fun n => twice (ρ n)) u (pointLaw hu hc) θ)
    (hs : Minimal μ U ρ u s) (ht : t ⊂ s) (hl : ∀ n, Law (ρ n))
    (co : ∀ i l, Commute (U i) (U l)) (i : ι)
    {V : τ → Equiv.Perm K} (r : τ) (hp : Pres (μ.map code) (V r))
    (eq : ∀ (n : ℤ) x, (V r ^ n) (code x) = code ((U i ^ n) x))
    {f : Tests ι K} (hf : ∀ j, Measurable (f j)) (hb : ∀ j x, ‖f j x‖ ≤ 1) :
    (∫ y, ∏ j ∈ t, f j (y j) ∂(θ : Measure (Slots ι → K))) =
      ∫ y, ∏ j ∈ t, project (μ.map code) V (f j) (y j) ∂(θ : Measure (Slots ι → K)) := by
  haveI : IsProbabilityMeasure (μ.map code) := isProbabilityMeasure_map hc.aemeasurable
  apply replace_projections hf hb (fun j => project_meas _ V (f j))
    (fun j => project_bound _ V (f j))
  intro k hk w mw bw e
  apply occ.proper_dispersed_zero hs ht hl co i hk mw bw
  apply pull_dispersion hc hp eq (mw k)
  have ho : OffKronecker (μ.map code) (V r) (w k) := by
    rw [e]
    exact residual r (hf k) (hb k)
  exact (ho.spectrum hp ⟨mw k,1,zero_le_one,bw k⟩).dispersed

variable [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompactSpace X]

/-- Proper marginals are relatively independent over the Kronecker factor
at each individual support point, even if the rotation offsets are fixed. -/
theorem Occurs.proper_project {κ : ProbabilityMeasure (Slots ι → X)}
    (occ : Occurs (fun n => twice (ρ n)) u (pointLaw hu (measurable_id : Measurable (@id X))) κ)
    (hs : Minimal μ U ρ u s) (ht : t ⊂ s) (hl : ∀ n, Law (ρ n))
    (co : ∀ i l, Commute (U i) (U l)) (i : ι)
    {f : Tests ι X} (hf : ∀ j, Measurable (f j)) (hb : ∀ j x, ‖f j x‖ ≤ 1) :
    (∫ y, ∏ j ∈ t, f j (y j) ∂(κ : Measure (Slots ι → X))) =
      ∫ y, ∏ j ∈ t, project μ U (f j) (y j) ∂(κ : Measure (Slots ι → X)) := by
  have hp : Pres (μ.map id) (U i) := by rw [Measure.map_id]; exact hu i
  simpa only [Measure.map_id] using
    occ.proper_factor_project hs ht hl co i (V := U) i hp (fun _ _ => rfl) hf hb

end Dynamics.JointRotation.Join

end

/-! At the full minimal set a pure slot can be moved onto another
slot at a cost of one layout-dependent phase. Since the absolute value
is inside the average, the phase disappears. -/
open Filter MeasureTheory Topology Finset Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Dynamics.Joint.Strip Diagonal
set_option maxHeartbeats 650000

variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {s : Finset (Slots ι)} {j k : Slots ι} {f : Tests ι X} {g : X → ℂ}

omit [IsProbabilityMeasure μ] in
/-- Transfer an eigenfunction from slot j to slot l before taking the norm.
The normalizing scalar makes this applicable to unbounded families of
bounded eigenfunctions. -/
private theorem transfer_norm (hj : j ∈ s) {l : Slots ι} (hl : l ∈ s.erase j)
    (ej : Eigen μ (useMap U j) g) (el : Eigen μ (useMap U l) g)
    {C : ℂ} (hc : C ≠ 0) (p : PairTimes ι) :
    ‖values μ U s (update f j g) p‖ =
      ‖C‖ * ‖values μ U (s.erase j) (update f l (fun x => C⁻¹ * g x * f l x)) p‖ := by
  obtain ⟨z,hz⟩ := ej.2
  obtain ⟨w,hw⟩ := el.2
  have eq : (w:ℂ) ^ slot p l * values μ U s (update f j g) p =
      (z:ℂ) ^ slot p j * C *
        values μ U (s.erase j) (update f l (fun x => C⁻¹ * g x * f l x)) p := by
    unfold values
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hz (slot p j),hw (slot p l)] with x hx hy
    change g (graph U p x j) = _ at hx
    change g (graph U p x l) = _ at hy
    have e := update_row (U := U) hl f (f l) p x
    rw [update_eq_self] at e
    rw [update_row hj,update_row hl,e,hx,hy]
    field_simp
    ring
  simpa only [norm_mul,norm_zpow,Circle.norm_coe,one_zpow,one_mul] using congrArg norm eq

theorem Minimal.mean_abs_atom (hs : Minimal μ U ρ u s)
    (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i l, Commute (U i) (U l)) (i : ι) (hj : j ∈ s) (hk : k ∈ s.erase j)
    (hf : ∀ l, Measurable (f l)) (hb : ∀ l x, ‖f l x‖ ≤ 1)
    (hd : Dispersed μ (U i) (f k)) (hg : Eigen μ (U i) g) :
    Tendsto (fun n => mean (twice (ρ n)) (fun p => ‖values μ U s (update f j g) p‖))
      atTop (𝓝 0) := by
  have hu a := Pres.of_ergodic (he a) (hi a)
  have hcard : 0 < ((s.erase j).erase k).card := by
    rw [card_erase_of_mem hk,card_erase_of_mem hj]
    have := hs.2.1
    omega
  obtain ⟨l,hl'⟩ := card_pos.mp hcard
  obtain ⟨lk,lj⟩ := mem_erase.mp hl'
  have eig (a : Slots ι) : Eigen μ (useMap U a) g := by
    obtain ⟨z,hz⟩ := hg.2
    have h1 : ∀ᵐ x ∂μ, g (U i x) = (z:ℂ) * g x := by simpa using hz 1
    have c : Commute (useMap U a) (U i) := by cases a <;> exact co _ i
    exact ⟨hg.1,common_eigen (he i) (preserve hu a) c hg.1.1 h1⟩
  obtain ⟨B,hB,bg⟩ := hg.1.2
  let C := Complex.ofReal (B + 1)
  have hp : 0 < B + 1 := by linarith
  have ne : C ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  let w := fun x => C⁻¹ * g x * f l x
  have mw : Measurable w := (measurable_const.mul hg.1.1).mul (hf l)
  have bw (x) : ‖w x‖ ≤ 1 := by
    unfold w
    rw [norm_mul]
    refine mul_le_one₀ ?_ (norm_nonneg _) (hb l x)
    rw [norm_mul,norm_inv]
    unfold C
    rw [Complex.norm_real,Real.norm_of_nonneg hp.le,inv_mul_le_one₀ hp]
    exact (bg x).trans (le_add_of_nonneg_right zero_le_one)
  let v := update f l w
  have mv (a) : Measurable (v a) := by
    by_cases h : a = l
    · simpa [v,h] using mw
    simpa [v,h] using hf a
  have bv (a x) : ‖v a x‖ ≤ 1 := by
    by_cases h : a = l
    · simpa [v,h] using bw x
    simpa [v,h] using hb a x
  have dv : Dispersed μ (U i) (v k) := by simpa [v,lk.symm] using hd
  have h := ((hs.2.2.1 _ (erase_ssubset hj)).mean_abs_zero hl hu co i hk mv bv dv).const_mul ‖C‖
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  unfold mean
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  dsimp only
  rw [transfer_norm hj lj (eig j) (eig l) ne p]
  exact mul_left_comm _ _ _

/-- A full minimal tensor with one pure-point input and one dispersed
input has zero limiting mean absolute correlation. The other slots need
no spectral assumptions. -/
theorem Minimal.mean_abs_mixed (hs : Minimal μ U ρ u s)
    (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i l, Commute (U i) (U l)) (i : ι) (hj : j ∈ s) (hk : k ∈ s.erase j)
    (hf : ∀ l, Measurable (f l)) (hb : ∀ l x, ‖f l x‖ ≤ 1)
    (hd : Dispersed μ (U i) (f k)) (hg : Approx μ (U i) g) :
    Tendsto (fun n => mean (twice (ρ n)) (fun p => ‖values μ U s (update f j g) p‖))
      atTop (𝓝 0) := by
  have hu a := Pres.of_ergodic (he a) (hi a)
  have hm (a) : BM (f a) := ⟨hf a,1,zero_le_one,hb a⟩
  let V (v : X → ℂ) := values μ U s (update f j v)
  let A (v : X → ℂ) (n : ℕ) := mean (twice (ρ n)) (fun p => ‖V v p‖)
  have law n := double_prob (q := ρ n) (hl n)
  have pos (v n) : 0 ≤ A v n := tsum_nonneg fun p =>
    mul_nonneg ((law n).1 p) (norm_nonneg _)
  have sm {v} (hv : BM v) (n) :
      HasSum (fun p => twice (ρ n) p * ‖V v p‖) (A v n) := by
    choose B _ bB using fun a => (bm_update hm j hv a).2
    apply Summable.hasSum
    simpa only [V,norm_mul,Complex.norm_real,Real.norm_of_nonneg ((law n).1 _)] using
      (bounded_sum (law n) (val_bound μ (U := U) s bB)).1
  have plus {v w} (hv : BM v) (hw : BM w) (n) : A (v + w) n ≤ A v n + A w n := by
    refine hasSum_mono (sm (hv.add hw) n) ((sm hv n).add (sm hw n)) (fun p => ?_)
    change twice (ρ n) p * ‖V (v + w) p‖ ≤
      twice (ρ n) p * ‖V v p‖ + twice (ρ n) p * ‖V w p‖
    have eq : V (v+w) p = V v p + V w p := by
      unfold V values
      rw [← integral_add (row_bm hu s (bm_update hm j hv) p).int
        (row_bm hu s (bm_update hm j hw) p).int]
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp only [update_row hj,Pi.add_apply,add_mul])
    rw [eq,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) ((law n).1 p)
  have upper {v} (hv : BM v) (n) : A v n ≤ ∫ x, ‖v x‖ ∂μ := by
    have h := (law n).2.mul_right (∫ x, ‖v x‖ ∂μ)
    rw [one_mul] at h
    refine hasSum_mono (sm hv n) h (fun p => mul_le_mul_of_nonneg_left ?_ ((law n).1 p))
    have hp := preserve hu j
    rw [← hp.integral (slot p j) (fun x => ‖v x‖)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have it := ((hp (slot p j)).integrable_comp hv.1.norm.aestronglyMeasurable).mpr
      (hv.int (μ := μ)).norm
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) it
    filter_upwards with x
    rw [update_row hj,norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [row,norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun l _ => hb l _)
  have poly {v} (hv : Poly μ (U i) v) : Tendsto (A v) atTop (𝓝 0) := by
    induction hv with
    | atom h => exact hs.mean_abs_atom hl he hi co i hj hk hf hb hd h
    | add h t ih it =>
      have sum := ih.add it
      rw [zero_add] at sum
      exact squeeze_zero (pos _) (plus h.bm t.bm) sum
  change Tendsto (A g) atTop (𝓝 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨v,hv,h⟩ := hg.2 _ (half_pos hε)
  filter_upwards [(poly hv).eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [dist_zero_right,Real.norm_of_nonneg (pos g n)]
  have b := plus (hg.1.sub hv.bm) hv.bm n
  rw [sub_add_cancel] at b
  have c : A (g-v) n < ε/2 := (upper (hg.1.sub hv.bm) n).trans_lt h
  exact b.trans_lt ((add_lt_add c hn).trans_eq (add_halves ε))


variable [Fintype ι] {K : Type} [MeasurableSpace K] [TopologicalSpace K]
  [TopologicalSpace.MetrizableSpace K] [BorelSpace K] [SecondCountableTopology K] [CompactSpace K]
  {code : X → K} {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
  {θ : ProbabilityMeasure (Slots ι → K)}

/-- The full mixed moments vanish at every supporting law, with the
tests allowed to depend on that individual law. -/
theorem Occurs.mixed_zero
    (occ : Occurs (fun n => twice (ρ n)) u (pointLaw hu hc) θ)
    (hs : Minimal μ U ρ u s) (hl : ∀ n, Law (ρ n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i l, Commute (U i) (U l)) (i : ι) (hj : j ∈ s) (hk : k ∈ s.erase j)
    {w : Tests ι K} (hw : ∀ l, Measurable (w l)) (bw : ∀ l x, ‖w l x‖ ≤ 1)
    (ho : OffKronecker μ (U i) (w k ∘ code)) (ha : Approx μ (U i) (w j ∘ code)) :
    (∫ y, ∏ l ∈ s, w l (y l) ∂(θ : Measure (Slots ι → K))) = 0 := by
  let v (l : Slots ι) := w l ∘ code
  have mv (l) : Measurable (v l) := (hw l).comp hc
  have bv (l x) : ‖v l x‖ ≤ 1 := bw _ _
  have dv := (ho.spectrum (hu i) ⟨mv k,1,zero_le_one,bv k⟩).dispersed
  have av : Approx μ (U i) (v j) := ha
  have lim := hs.mean_abs_mixed hl he hi co i hj hk mv bv dv av
  rw [update_eq_self] at lim
  exact occ.zero_of_mean_abs hs.1 hl hw bw lim

end Dynamics.JointRotation.Join

