import Dynamics.EightSeqBohr
import Dynamics.JEvents

/-! # Positive lower mass for simultaneous restricted returns -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Recurrence
set_option maxHeartbeats 1200000

variable {ι J : Type} [Fintype ι] [Fintype J] {ρ : ℕ → Times ι → ℝ}
    {B : ℕ → Set (Times ι)}

/-- Positive lower mass, written as an eventual uniform positive lower bound. -/
def Positive (ρ : ℕ → Times ι → ℝ) (B : ℕ → Set (Times ι)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ mass (ρ n) (B n)

/-- Condition (i), using the chord distance on the circle. -/
def Restricted (ρ : ℕ → Times ι → ℝ) (B : ℕ → Set (Times ι)) : Prop :=
  ∀ (F : Finset (ι → Circle)) (δ : ℝ), 0 < δ →
    Positive ρ (fun n => B n ∩ {m | ∀ θ ∈ F, ‖phase θ m - 1‖ < δ})

omit [Fintype ι] in
theorem event_sum {q : Times ι → ℝ} (hq : Law q) (S : Set (Times ι)) :
    Summable (fun m => q m * S.indicator (fun _ => (1:ℝ)) m) := by
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (hq.1 m) ?_) ?_ hq.2.summable
  · by_cases h : m ∈ S <;> simp [h]
  · intro m
    apply mul_le_of_le_one_right (hq.1 m)
    by_cases h : m ∈ S <;> simp [h]

omit [Fintype ι] in
theorem Positive.mono {S : ℕ → Set (Times ι)} (h : Positive ρ B) (hl : ∀ n, Law (ρ n))
    (sub : ∀ n, B n ⊆ S n) : Positive ρ S := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  refine hn.trans ((event_sum (hl n) (B n)).tsum_le_tsum (fun m => ?_) (event_sum (hl n) (S n)))
  apply mul_le_mul_of_nonneg_left _ ((hl n).1 m)
  by_cases hm : m ∈ B n
  · simp [hm,sub n hm]
  · by_cases hs : m ∈ S n <;> simp [hm,hs]

omit [Fintype ι] in
theorem Positive.remove (h : Positive ρ B) (hl : ∀ n, Law (ρ n)) (E : Times ι → ℝ)
    (nn : ∀ m, 0 ≤ E m) (hs : ∀ n, Summable (fun m => ρ n m * E m))
    (lim : Tendsto (fun n => ∑' m, ρ n m * E m) atTop (𝓝 0)) {δ : ℝ} (hd : 0 < δ) :
    Positive ρ (fun n => B n ∩ {m | E m < δ}) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [h,lim.eventually (gt_mem_nhds (by positivity : 0 < c/2 * δ))] with n hn he
  let S := B n ∩ {m | E m < δ}
  change c/2 ≤ mass (ρ n) S
  have H : mass (ρ n) (B n) * δ ≤ mass (ρ n) S * δ + ∑' m, ρ n m * E m := by
    unfold mass
    rw [← tsum_mul_right,← tsum_mul_right,← ((event_sum (hl n) S).mul_right δ).tsum_add (hs n)]
    apply ((event_sum (hl n) (B n)).mul_right δ).tsum_le_tsum _
      (((event_sum (hl n) S).mul_right δ).add (hs n))
    intro m
    have hn' := (hl n).1 m
    have hnn := mul_nonneg hn' (nn m)
    by_cases hb : m ∈ B n
    · by_cases hm : E m < δ
      · simpa [S,hb,hm] using le_add_of_nonneg_right (a := ρ n m * δ) hnn
      · simpa [S,hb,hm] using mul_le_mul_of_nonneg_left (le_of_not_gt hm) hn'
    · simpa [S,hb] using hnn
  change (∑' m, ρ n m * E m) < c/2 * δ at he
  exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_right hn hd.le]) hd

theorem simultaneous (hl : ∀ n, Law (ρ n)) (h : Restricted ρ B)
    {C K : J → Times ι → ℂ} {T : J → ℝ}
    (b : ∀ j m, ‖C j m - K j m‖ ≤ 2) (lo : ∀ j, T j ≤ (K j 0).re)
    (near : ∀ j, Tendsto (K j) (bohr ι) (𝓝 (K j 0)))
    (err : ∀ j, Tendsto (fun n => ∑' m, ρ n m * ‖C j m - K j m‖) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Positive ρ (fun n => B n ∩ {m | ∀ j, T j - ε < (C j m).re}) := by
  have hh : ∀ᶠ m in bohr ι, ∀ j ∈ (univ : Finset J), dist (K j m) (K j 0) < ε/2 :=
    (eventually_all_finset _).mpr fun j _ => Metric.tendsto_nhds.mp (near j) _ (by positivity)
  obtain ⟨F,δ,hd,sub⟩ := hh
  let E := fun m => ∑ j, ‖C j m - K j m‖
  have nn (m) : 0 ≤ E m := sum_nonneg fun _ _ => norm_nonneg _
  have sm (n) (j) (_ : j ∈ (univ : Finset J)) :
      Summable (fun m => ρ n m * ‖C j m - K j m‖) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg ((hl n).1 m) (norm_nonneg _))
      (fun m => mul_le_mul_of_nonneg_left (b j m) ((hl n).1 m)) ((hl n).2.summable.mul_right 2)
  have hs (n) : Summable (fun m => ρ n m * E m) := by
    simp only [E,mul_sum]
    exact summable_sum (sm n)
  have lim : Tendsto (fun n => ∑' m, ρ n m * E m) atTop (𝓝 0) := by
    have hv := tendsto_finset_sum univ (fun j _ => err j)
    rw [sum_const_zero] at hv
    refine hv.congr fun n => ?_
    simp only [E,mul_sum]
    exact (Summable.tsum_finsetSum (sm n)).symm
  refine ((h F δ hd).remove hl E nn hs lim (by positivity : 0 < ε/2)).mono hl ?_
  intro n m hm
  refine ⟨hm.1.1,fun j => ?_⟩
  have hy := sub m hm.1.2 j (mem_univ j)
  rw [dist_eq_norm] at hy
  have hx : ‖C j m - K j m‖ < ε/2 :=
    lt_of_le_of_lt (single_le_sum (f := fun i => ‖C i m - K i m‖)
      (fun _ _ => norm_nonneg _) (mem_univ j)) hm.2
  have h1 := (Complex.abs_re_le_norm _).trans_lt hx
  have h2 := (Complex.abs_re_le_norm _).trans_lt hy
  rw [Complex.sub_re,abs_lt] at h1 h2
  linarith [lo j]

end Dynamics.JointRotation.Recurrence
