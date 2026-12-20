import Dynamics.JJoinChoice
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounded gaps and the infinitude of marked names (Lemma 8.3) -/

noncomputable section
namespace Dynamics.Joint.Strip
open MeasureTheory Filter Topology Finset
open scoped Classical

variable {K : Type} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K]

/-- Every block of a fixed length contains a nonnegative return time. -/
theorem gaps (a : K) {V : Set K} (hV : V ∈ 𝓝 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, ∃ k : ℕ, k < M ∧ (n+k) • a ∈ V := by
  obtain ⟨U,Usub,Uopen,h0⟩ := mem_nhds_iff.mp hV
  let O : ℕ → Set K := fun i => {x | x - i • a ∈ U}
  let T := Set.range fun i : ℕ => i • a
  have cv : closure T ⊆ ⋃ i, O i := by
    intro x hx
    have b : {y | x-y ∈ U} ∈ 𝓝 x :=
      (Uopen.preimage (continuous_const.sub continuous_id)).mem_nhds (by simp [h0])
    obtain ⟨_,hy,i,rfl⟩ := mem_closure_iff_nhds.mp hx _ b
    exact Set.mem_iUnion.mpr ⟨i,hy⟩
  obtain ⟨s,cover⟩ := (isClosed_closure (s:=T)).isCompact.elim_finite_subcover O
    (fun i => Uopen.preimage (continuous_id.sub continuous_const)) cv
  let M := s.sup id
  refine ⟨M+1, Nat.succ_pos _,fun n => ?_⟩
  obtain ⟨i,hi,hit⟩ := Set.mem_iUnion₂.mp (cover (subset_closure
    (show (n+M) • a ∈ T from ⟨n+M,rfl⟩)))
  have le : i ≤ M := le_sup (f := id) hi
  refine ⟨M-i,by omega,Usub ?_⟩
  change (n+M) • a - i • a ∈ U at hit
  rw [show n+M = (n+(M-i))+i by omega, add_smul,add_sub_cancel_right] at hit
  exact hit

theorem visit_sequence (a : K) {V : Set K} (hV : V ∈ 𝓝 0)
    {q : ℕ} (hq : 0 < q) :
    ∃ C : ℕ, 0 < C ∧ ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ i, r i < (i+1)*C ∧ q ∣ r i ∧ r i • a ∈ V := by
  obtain ⟨M,hM,cov⟩ := gaps (q • a) hV
  choose k hk hit using cov
  let r : ℕ → ℕ := fun i => (i*M + k (i*M))*q
  have below (i : ℕ) : r i < (i+1) * (M*q) := by
    unfold r
    rw [← Nat.mul_assoc, Nat.succ_mul]
    exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left (hk _) _) hq
  refine ⟨M*q,Nat.mul_pos hM hq,r,strictMono_nat_of_lt_succ ?_,?_⟩
  · intro i
    apply (below i).trans_le
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right q (Nat.le_add_right _ _)
  · intro i
    refine ⟨below i,dvd_mul_left _ _,?_⟩
    unfold r
    rw [mul_smul]
    exact hit _

def Cesaro (u : ℕ → ℝ) (N : ℕ) := (∑ n ∈ range N, u n) / N

/-- Returns with a positive lower bound contradict vanishing Cesàro means.
The factor q accounts for restriction to any prescribed subprogression. -/
theorem no_returns (a : K) {V : Set K} (hV : V ∈ 𝓝 0)
    {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 < c)
    {u : ℕ → ℝ} (pos : ∀ n, 0 ≤ u n)
    (hits : ∀ n, q ∣ n → n • a ∈ V → c ≤ u n) :
    ¬ Tendsto (Cesaro u) atTop (𝓝 0) := by
  obtain ⟨C,hC,r,inc,H⟩ := visit_sequence a hV hq
  have lo (N : ℕ) : (N:ℝ)*c ≤ ∑ n ∈ range (N*C), u n := by
    calc
      _ = ∑ _n ∈ range N, c := by simp
      _ ≤ ∑ n ∈ range N, u (r n) :=
        sum_le_sum fun n _ => hits _ (H n).2.1 (H n).2.2
      _ = ∑ n ∈ (range N).image r, u n :=
        (sum_image (f := u) (g := r) (s := range N) inc.injective.injOn).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => pos n)
        intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        exact mem_range.mpr ((H i).1.trans_le (Nat.mul_le_mul_right C (mem_range.mp hi)))
  intro h
  have cpos : (0:ℝ) < C := by exact_mod_cast hC
  have mov : Tendsto (fun i => i*C) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right i hC) tendsto_id
  have ev := (h.comp mov).eventually (gt_mem_nhds (div_pos hc cpos))
  obtain ⟨N,hn,hl⟩ := (ev.and (eventually_gt_atTop (0:ℕ))).exists
  change Cesaro u (N*C) < c / C at hn
  unfold Cesaro at hn
  rw [div_lt_iff₀ (by positivity), Nat.cast_mul,mul_comm (N:ℝ),← mul_assoc,
    div_mul_cancel₀ _ cpos.ne',mul_comm c] at hn
  exact not_lt_of_ge (lo N) hn


theorem cesaro_finite {ι : Type} {u : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (s : Finset ι) (v : ι → ℕ → ℝ)
    (hv : ∀ j ∈ s, Tendsto (Cesaro (v j)) atTop (𝓝 0))
    (le : ∀ n, u n ≤ ∑ j ∈ s, v j n) :
    Tendsto (Cesaro u) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∑ j ∈ s, Cesaro (v j) n) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum s hv
  refine squeeze_zero (fun n => div_nonneg (sum_nonneg (fun i _ => hu i)) (Nat.cast_nonneg n)) ?_ h
  intro n
  unfold Cesaro
  rw [← sum_div,sum_comm (s := s)]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => le i)) (Nat.cast_nonneg n)

variable {U Z ι T : Type} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]

/-- From vanishing Cesàro coefficients on each fibre to vanishing
averaged maxima, allowing arbitrarily long finite lists. -/
theorem cesaro_integral {f : ℕ → U → ℝ} (hint : ∀ n, Integrable (f n) μ)
    (nonneg : ∀ n u, 0 ≤ f n u)
    (M : ℝ) (b : ∀ n u, f n u ≤ M)
    (decay : ∀ᵐ u ∂μ, Tendsto (Cesaro (fun n => f n u)) atTop (𝓝 0)) :
    Tendsto (Cesaro (fun n => ∫ u, f n u ∂μ)) atTop (𝓝 0) := by
  let F (n : ℕ) (u : U) := Cesaro (fun k => f k u) n

  have hb (n : ℕ) : ∀ᵐ u ∂μ, ‖F n u‖ ≤ M := by
    filter_upwards with u
    have hM := (nonneg 0 u).trans (b 0 u)
    have pos : 0 ≤ F n u :=
      div_nonneg (sum_nonneg (fun i _ => nonneg i u)) (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs,abs_of_nonneg pos]
    unfold F Cesaro
    rcases eq_or_ne n 0 with rfl|h
    · simpa using hM
    · rw [div_le_iff₀ (by positivity),mul_comm]
      simpa using sum_le_sum (s := range n) (fun i _ => b i u)
  have hf n : AEStronglyMeasurable (F n) μ := by
    exact (integrable_finset_sum (range n) (fun i _ => hint i)).div_const (n:ℝ)
      |>.aestronglyMeasurable
  have h := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => (0:ℝ))
    (fun _ => M) hf (integrable_const M) hb decay
  simp only [integral_zero] at h
  convert h using 1
  funext n
  unfold F Cesaro
  rw [integral_div, integral_finset_sum _ (fun i _ => hint i)]

/-- Typical marked return sets must be infinite. Inputs are fibrewise
coefficient decay, finite name multiplicity, and the overlap inequality
for the set of points with finite names, if that set has positive measure.
Neither uniform multiplicity nor a positive lower density is assumed. -/
theorem marked_returns (a : K) {q : ℕ} (hq : 0 < q)
    [MeasurableSpace Z] {ν : Measure Z}
    (names : Z → Set T) (z : U → Z) (labels : U → T → Finset ι)
    (coeff : U → ι → ℕ → ℝ) (f : ℕ → U → ℝ)
    (hint : ∀ n, Integrable (f n) μ) (nonneg : ∀ n u, 0 ≤ f n u)
    (M : ℝ) (b : ∀ n u, f n u ≤ M)
    (decay : ∀ᵐ u ∂μ, ∀ i, Tendsto (Cesaro (coeff u i)) atTop (𝓝 0))
    (dom : ∀ᵐ u ∂μ, ∀ s : Finset T, (names (z u)).Finite → names (z u) = ↑s →
       ∀ n, f n u ≤ ∑ i ∈ s.biUnion (labels u), coeff u i n)
    (zero : ∀ᵐ u ∂μ, (names (z u)).Infinite → ∀ n, f n u = 0)
    (hit : 0 < ν {w | (names w).Finite} →
      ∃ V ∈ 𝓝 (0:K), ∃ c > (0:ℝ), ∀ n : ℕ, q ∣ n → n • a ∈ V → c ≤ ∫ u, f n u ∂μ) :
    ∀ᵐ w ∂ν, (names w).Infinite := by
  have lim : ∀ᵐ u ∂μ, Tendsto (Cesaro (fun n => f n u)) atTop (𝓝 0) := by
    filter_upwards [decay,dom,zero] with u du d h
    by_cases hfin : (names (z u)).Finite
    · exact cesaro_finite (fun n => nonneg n u) (hfin.toFinset.biUnion (labels u)) (coeff u) (fun j _ => du j)
        (d hfin.toFinset hfin hfin.coe_toFinset.symm)
    · have he : Cesaro (fun n => f n u) = fun _ => 0 := by funext n; simp [Cesaro,h hfin]
      rw [he]; exact tendsto_const_nhds
  rw [ae_iff]
  simp only [Set.Infinite,not_not]
  rcases eq_or_ne (ν {w | (names w).Finite}) 0 with he|bad
  · exact he
  obtain ⟨V,hV,c,hc,hits⟩ := hit (pos_of_ne_zero bad)
  exact (no_returns a hV hq hc (fun n => integral_nonneg (nonneg n)) hits
    (cesaro_integral hint nonneg M b lim)).elim

end Dynamics.Joint.Strip
