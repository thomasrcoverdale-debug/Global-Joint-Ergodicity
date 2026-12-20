import Dynamics.EightAffineBound
import Dynamics.EightDualSums
import Dynamics.EightAffinePoints

/-! # From weighted character tests to arbitrary bounded inputs

Independent L² approximation in each slot permits the bounds of the
approximating polynomials to depend on the earlier choices. -/
open MeasureTheory Filter Topology Finset Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Affine
open Diagonal Convergence Dynamics.ThreeDot
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 2600

variable {K ι : Type} [Fintype ι] [m₀ : MeasurableSpace K]
  {μ : Measure K} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm K} {q : ι → MeasurableSpace K}
  {ρ : ℕ → Times ι → ℝ} {y : ι → K → ℂ}

def Vanishes (μ : Measure K) (U : ι → Equiv.Perm K) (q : ι → MeasurableSpace K)
    (ρ : ℕ → Times ι → ℝ) (y : ι → K → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ l : Times ι → ℂ, Dom (ρ n) 1 l →
    ‖discrepancy μ U q y l‖ < ε

theorem near_slot (hu : ∀ i, Pres μ (U i)) (hq : ∀ j, q j ≤ m₀)
    (hy : ∀ j, BM (y j)) (i : ι) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : K → ℂ, BM w → (∫ x, ‖y i x - w x‖ ^ 2 ∂μ) < δ →
    ∀ {p : Times ι → ℝ} {l : Times ι → ℂ}, Dom p 1 l →
      ‖discrepancy μ U q (update y i w) l‖ < ε/3 → ‖discrepancy μ U q y l‖ < ε := by
  have hc := cuts_bm μ hq hy
  choose B hb hB using fun j => (hy j).2
  choose D hd hD using fun j => (hc j).2
  let A := (1 * ∏ j ∈ univ.erase i, B j)^2
  let E := (1 * ∏ j ∈ univ.erase i, D j)^2
  have ha : 0 ≤ A := sq_nonneg _
  have hE : 0 ≤ E := sq_nonneg _
  have hn : 0 < A + E + 1 := by positivity
  refine ⟨(ε/3)^2 / (A+E+1), by positivity, ?_⟩
  intro w hw close p l d h
  have bound := (lt_div_iff₀' hn).mp close
  have nn : 0 ≤ (∫ x, ‖y i x - w x‖ ^ 2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
  have a : dist (avg μ U y l) (avg μ U (update y i w) l) < ε/3 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    exact ((d.slot_dist hu hy hb hB i hw).trans (mul_le_mul_of_nonneg_right
      (show A ≤ A+E+1 by linarith) nn)).trans_lt bound
  have b : dist (avg μ U (cuts μ q (update y i w)) l) (avg μ U (cuts μ q y) l) < ε/3 := by
    rw [dist_comm,cuts_update]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    refine (d.slot_dist hu hc hd hD i (cut_ok (hq i) hw).1).trans_lt ?_
    exact (mul_le_mul_of_nonneg_left (cut_dist (hq i) (hy i) hw) hE).trans_lt
      ((mul_le_mul_of_nonneg_right (show E ≤ A+E+1 by linarith) nn).trans_lt bound)
  rw [discrepancy,← dist_eq_norm] at h ⊢
  exact (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add a h) b).trans_eq (by ring))

variable [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [BorelSpace K]
  [CompactSpace K] [T2Space K] [SecondCountableTopology K] [μ.IsAddHaarMeasure]

def freq (v : D K) (x : K) : ℂ := eval v x

omit [CompactSpace K] [T2Space K] [IsTopologicalAddGroup K] [SecondCountableTopology K] in
theorem freq_bm (v : D K) : BM (freq v) :=
  ⟨(cont v).measurable,1,zero_le_one,fun _ => (Circle.norm_coe _).le⟩

include μ in
theorem freq_system : Waves.System (freq (K := K)) := by
  refine ⟨cont, fun _ => Circle.coe_one, fun a b x => ?_, fun a x => ?_, ?_⟩
  · exact Circle.coe_mul _ _
  · exact Circle.coe_inv_eq_conj _
  · intro x y ne
    obtain ⟨m,hm,h⟩ := points μ x y ne
    exact ⟨Additive.ofMul ⟨m,hm⟩,Circle.coe_injective.ne h⟩

omit [CompactSpace K] [T2Space K] [IsTopologicalAddGroup K] [SecondCountableTopology K] in
theorem waves_bm {f : K → ℂ} (h : Waves freq f) : BM f := by
  induction h with
  | atom c a =>
    exact ⟨measurable_const.mul (freq_bm a).1,‖c‖,norm_nonneg _,
      fun x => by simp [norm_mul,freq]⟩
  | add _ _ ha hb => exact ha.add hb

theorem dense_slot (hu : ∀ i, Pres μ (U i)) (hq : ∀ j, q j ≤ m₀)
    (hy : ∀ j, BM (y j)) (i : ι)
    (step : ∀ (c : ℂ) (v : D K), Vanishes μ U q ρ (update y i (fun x => c * freq v x))) :
    Vanishes μ U q ρ y := by
  have poly (f : K → ℂ) (h : Waves freq f) : Vanishes μ U q ρ (update y i f) := by
    induction h with
    | atom c a => exact step c a
    | add h k ih ik =>
      intro ε he
      filter_upwards [ih _ (half_pos he),ik _ (half_pos he)] with n hn hm l d
      rw [discrepancy_add d hu hq hy i (waves_bm h) (waves_bm k)]
      exact (norm_add_le _ _).trans_lt ((add_lt_add (hn l d) (hm l d)).trans_eq (add_halves ε))
  intro ε he
  obtain ⟨δ,hd,near⟩ := near_slot hu hq hy i he
  have lp : MemLp (y i) 2 μ := by
    obtain ⟨hm,C,_,hC⟩ := hy i
    exact MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)
  obtain ⟨w,hw,close⟩ := Coding.algebra_dense _ (Waves.separates (freq_system (μ := μ))) lp δ hd
  filter_upwards [poly w hw _ (show 0 < ε/3 by positivity)] with n hn l d
  exact near w (waves_bm hw) close d (hn l d)

theorem dense_tuple (hu : ∀ i, Pres μ (U i)) (hq : ∀ j, q j ≤ m₀)
    (hy : ∀ j, BM (y j))
    (step : ∀ (c : ι → ℂ) (v : ι → D K), Vanishes μ U q ρ (fun i x => c i * freq (v i) x)) :
    Vanishes μ U q ρ y := by
  suffices hh : ∀ S : Finset ι, ∀ f : ι → K → ℂ, (∀ i, BM (f i)) →
      (∀ i ∉ S, ∃ c : ℂ, ∃ v : D K, f i = fun x => c * freq v x) → Vanishes μ U q ρ f by
    exact hh univ y hy (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro f _ h
    choose c v eq using fun i => h i (by simp)
    rw [funext eq]
    exact step c v
  | @insert i S _ ih =>
    intro f hf h
    apply dense_slot hu hq hf i
    intro c v
    apply ih
    · exact bm_update hf i (waves_bm (.atom c v))
    · intro j hj
      by_cases e : j = i
      · rw [e,update_self]
        exact ⟨c,v,rfl⟩
      rw [update_of_ne e]
      exact h j (by simp [hj,e])

end Dynamics.JointRotation.Affine
end

/-! # The weighted reduction with arbitrary individual conditional expectations

The statement uses the original conditional expectations in the averages.
The character input is a dichotomy for each tuple of labels. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Affine
open Diagonal Convergence
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2400

variable {K ι : Type} [Fintype ι] [AddCommGroup K] [TopologicalSpace K]
  [m₀ : MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm K} {q : ι → MeasurableSpace K}
  {ρ : ℕ → Times ι → ℝ}

def Alternatives (μ : Measure K) (U : ι → Equiv.Perm K) (q : ι → MeasurableSpace K)
    (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ u : ι → D K,
    (∀ i, μ[freq (u i)|q i] =ᵐ[μ] freq (u i)) ∨
    ((∃ i, μ[freq (u i)|q i] =ᵐ[μ] fun _ => (0 : ℂ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ l : Times ι → ℂ, (∀ x, ‖l x‖ ≤ ρ n x) →
        Real.sqrt (∫ x, ‖complexAverage l U (fun i => freq (u i)) x‖ ^ 2 ∂μ) < ε)

theorem atom_step (hu : ∀ i, Pres μ (U i)) (hq : ∀ j, q j ≤ m₀)
    (step : Alternatives μ U q ρ) (c : ι → ℂ) (u : ι → D K) :
    Vanishes μ U q ρ (fun i x => c i * freq (u i) x) := by
  let f := fun i x => c i * freq (u i) x
  have hf (i) : BM (f i) := waves_bm (.atom (c i) (u i))
  have hc := cuts_bm μ hq hf
  have eq (i) : cuts μ q f i =ᵐ[μ] c i • μ[freq (u i)|q i] :=
    (cut_ok (hq i) (hf i)).2.trans (condExp_smul (μ := μ) (c i) (freq (u i)) (q i))
  intro ε he
  rcases step u with keep | ⟨⟨i,zero⟩,move⟩
  · refine Eventually.of_forall fun n l d => ?_
    have same : avg μ U (cuts μ q f) l = avg μ U f l := by
      apply avg_congr d hu hc hf
      intro j
      filter_upwards [eq j,keep j] with x hx hx'
      rw [hx,Pi.smul_apply,hx']
      rfl
    change ‖avg μ U f l - avg μ U (cuts μ q f) l‖ < ε
    rwa [same,sub_self,norm_zero]
  let C := ‖∏ j, c j‖
  have pos : 0 < C+1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hz : cuts μ q f i =ᵐ[μ] fun _ => (0:ℂ) := by
    filter_upwards [eq i,zero] with x h h'
    rw [h,Pi.smul_apply,h',smul_zero]
  filter_upwards [move _ (div_pos he pos)] with n hn l d
  have vanished : avg μ U (cuts μ q f) l = 0 := by
    apply Lp.ext
    have h0 (m : Times ι) : ∀ᵐ x ∂μ, cuts μ q f i ((U i ^ m i) x) = 0 :=
      (hu i (m i)).quasiMeasurePreserving.ae hz
    filter_upwards [d.rep hu hc,ae_all_iff.mpr h0,Lp.coeFn_zero ℂ 2 μ] with x hx hx' hx0
    rw [hx,hx0]
    have z (m : Times ι) : tensor U (cuts μ q f) m x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hx' m)
    simp [raw,z]
  let g := fun j => freq (u j)
  have hg (j) : BM (g j) := freq_bm _
  have scale : avg μ U f l = (∏ j, c j) • avg μ U g l :=
    avg_scale d hu hf hg (fun _ => EventuallyEq.rfl)
  have small : ‖avg μ U g l‖ < ε / (C+1) := by
    have h := hn l (fun t => by simpa using d.le t)
    change Real.sqrt (∫ x, ‖raw l U g x‖ ^ 2 ∂μ) < ε / (C+1) at h
    rw [← square_norm (d.rep hu hg),Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  change ‖avg μ U f l - avg μ U (cuts μ q f) l‖ < ε
  rw [vanished,sub_zero,scale,norm_smul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
    ((lt_div_iff₀' pos).mp small)

variable [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    [μ.IsAddHaarMeasure]

theorem weighted_dense (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i)) (hq : ∀ j, q j ≤ m₀)
    (step : Alternatives μ U q ρ) (f : ι → K → ℂ) (hf : ∀ i, BM (f i)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ l : Times ι → ℂ, (∀ x, ‖l x‖ ≤ ρ n x) →
      Real.sqrt (∫ x, ‖complexAverage l U f x -
        complexAverage l U (fun i => μ[f i|q i]) x‖ ^ 2 ∂μ) < ε := by
  have h := dense_tuple hu hq hf (atom_step hu hq step)
  filter_upwards [h ε he] with n hn l bound
  have d : Dom (ρ n) 1 l := ⟨hl n,zero_le_one,fun x => by simpa using bound x⟩
  have hrep : ⇑(avg μ U (cuts μ q f) l) =ᵐ[μ] complexAverage l U (fun i => μ[f i|q i]) := by
    refine (d.rep hu (cuts_bm μ hq hf)).trans ?_
    exact (average_congr_all_weights hu (f := cuts μ q f)
      (fun i => (cut_ok (hq i) (hf i)).2)).mono fun _ hx => hx l
  have b := hn l d
  rw [discrepancy,← dist_eq_norm,dist_integral (d.rep hu hf) hrep] at b
  exact b

end Dynamics.JointRotation.Affine
