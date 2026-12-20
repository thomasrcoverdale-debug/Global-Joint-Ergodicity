import Dynamics.JJoinReturn
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-! # Infinitely many marked names at returns

A direct recurrence argument on the parameter space avoids disintegrating
the coefficient over the rotation and avoids an overlap lower bound.
The conull set is chosen before the return neighbourhood, the modulus or
the set of candidate names. No measurability of a set of finite orbits
is needed.
-/
noncomputable section
open MeasureTheory Filter Topology TopologicalSpace Finset
open scoped Classical
namespace Dynamics.Joint.Strip.Labels

private theorem decay_before {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (k : ℕ)
    (h : Tendsto (Cesaro (fun n => a (k+n))) atTop (𝓝 0)) :
    Tendsto (Cesaro a) atTop (𝓝 0) := by
  have hc : Tendsto (fun n : ℕ => (∑ i ∈ range k, a i) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := hc.add h
  rw [zero_add] at hu
  refine squeeze_zero (fun n => div_nonneg (sum_nonneg (fun i _ => ha i))
    (Nat.cast_nonneg n)) ?_ hu
  intro n
  change _ ≤ (∑ i ∈ range k, a i) / (n : ℝ) + Cesaro (fun i => a (k+i)) n
  unfold Cesaro
  rw [← add_div, ← sum_range_add]
  exact div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _)) (fun i _ _ => ha i))
    (Nat.cast_nonneg _)

private theorem decay_multiples {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {q : ℕ} (hq : 0 < q)
    (h : Tendsto (Cesaro a) atTop (𝓝 0)) :
    Tendsto (Cesaro (fun n => a (q*n))) atTop (𝓝 0) := by
  have mov : Tendsto (fun n => q*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hq) tendsto_id
  have hu := (h.comp mov).const_mul (q : ℝ)
  rw [mul_zero] at hu
  refine squeeze_zero (fun n => div_nonneg (sum_nonneg (fun i _ => ha _))
    (Nat.cast_nonneg n)) ?_ hu
  intro n
  change _ ≤ (q:ℝ) * Cesaro a (q*n)
  unfold Cesaro
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Nat.cast_mul,← div_div,← mul_div_assoc,mul_div_cancel₀ _ hq']
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← sum_image (f := a) (g := fun i => q*i) (s := range n)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => ha i)
  rintro _ hi
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi') hq)

variable {U : Type} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]

/-- A positive observable cannot have vanishing average along almost
any orbit starting in its support. No ergodicity hypothesis. -/
theorem positive_visits (T : ℕ → U → U) (mp : ∀ n, MeasurePreserving (T n) μ μ)
    (add : ∀ k n u, T (k+n) u = T n (T k u))
    (f : U → ℝ) (mf : Measurable f) (nf : ∀ u, 0 ≤ f u) (M : ℝ) (bf : ∀ u, f u ≤ M) :
    ∀ᵐ u ∂μ, 0 < f u → ¬ Tendsto (Cesaro (fun n => f (T n u))) atTop (𝓝 0) := by
  let B := {u | Tendsto (Cesaro (fun n => f (T n u))) atTop (𝓝 0)}
  have mb : MeasurableSet B := by
    refine measurableSet_tendsto (l := atTop) (𝓝 (0:ℝ))
      (f := fun n u => Cesaro (fun k => f (T k u)) n) ?_
    intro n
    exact (Finset.measurable_sum _ (fun k _ => mf.comp (mp k).measurable)).div_const _
  let g := B.indicator f
  have mg : Measurable g := mf.indicator mb
  have ng : ∀ u, 0 ≤ g u := Set.indicator_nonneg (fun u _ => nf u)
  have le : ∀ u, g u ≤ f u := Set.indicator_le_self' (fun u _ => nf u)
  have bg (u) := (le u).trans (bf u)
  have hg : Integrable g μ :=
    (integrable_const M).mono' mg.aestronglyMeasurable (Eventually.of_forall
      (fun u => by rw [Real.norm_of_nonneg (ng u)]; exact bg u))
  have decay (u) : Tendsto (Cesaro (fun n => g (T n u))) atTop (𝓝 0) := by
    by_cases h : u ∈ B
    · refine squeeze_zero (fun n => div_nonneg (sum_nonneg (fun i _ => ng _))
        (Nat.cast_nonneg n)) ?_ h
      exact fun n => div_le_div_of_nonneg_right (sum_le_sum (fun i _ => le _)) (Nat.cast_nonneg n)
    · have hz (k : ℕ) : g (T k u) = 0 := by
        apply Set.indicator_of_not_mem
        intro hk
        apply h
        apply decay_before (a := fun n => f (T n u)) (fun n => nf _) k
        simpa only [add] using (show Tendsto (Cesaro (fun n => f (T n (T k u))))
          atTop (𝓝 0) from hk)
      simp_rw [hz]
      unfold Cesaro
      simp [tendsto_const_nhds]
  have lim := cesaro_integral (μ := μ) (f := fun n u => g (T n u))
    (fun n => ((mp n).integrable_comp hg.aestronglyMeasurable).mpr hg) (fun _ u => ng _) M
    (fun _ u => bg _) (Eventually.of_forall decay)
  have eq (n : ℕ) : (∫ u, g (T n u) ∂μ) = ∫ u, g u ∂μ := by
    have h := integral_map (mp n).measurable.aemeasurable
      (mg.aestronglyMeasurable (μ := μ.map (T n)))
    rw [(mp n).map_eq] at h
    exact h.symm
  simp_rw [eq] at lim
  have hg0 : (∫ u, g u ∂μ) = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) lim
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [Cesaro,hn.ne',mul_div_cancel_left₀]
  filter_upwards [(integral_eq_zero_iff_of_nonneg ng hg).mp hg0] with u hu hpos hlim
  have he : g u = 0 := hu
  rw [show g u = f u from Set.indicator_of_mem (show u ∈ B from hlim) _] at he
  exact hpos.ne' he


variable {K H : Type} [TopologicalSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [OpensMeasurableSpace K]

/-- Infinitude for every neighbourhood and modulus at once. Label
groups may vary arbitrarily with the point. A label only has to be
specified when both ends of a return have positive coefficient.
The set of proposed return names may depend on the point and need
not be measurable as a set-valued map. -/
theorem infinite_return_names
    (T : ℕ → U → U) (mp : ∀ n, MeasurePreserving (T n) μ μ)
    (add : ∀ k n u, T (k+n) u = T n (T k u))
    (z : U → K) (mz : Measurable z)
    (f : U → ℝ) (mf : Measurable f) (nf : ∀ u, 0 ≤ f u) (M : ℝ) (bf : ∀ u, f u ≤ M)
    {I : U → Type} (name : ∀ u, I u → H)
    (fin : ∀ᵐ u ∂μ, ∀ h, {i | name u i = h}.Finite)
    (coeff : ∀ u, I u → ℕ → ℝ)
    (decay : ∀ᵐ u ∂μ, ∀ i, (∀ n, 0 ≤ coeff u i n) ∧
      Tendsto (Cesaro (coeff u i)) atTop (𝓝 0)) :
    ∀ᵐ u ∂μ, 0 < f u → ∀ q : ℕ, 0 < q → ∀ V ∈ 𝓝 (z u), ∀ A : Set H,
      (∀ n : ℕ, q ∣ n → z (T n u) ∈ V → 0 < f (T n u) →
        ∃ i, name u i ∈ A ∧ f (T n u) ≤ coeff u i n) → A.Infinite := by
  obtain ⟨B,hB,_,base⟩ := exists_countable_basis K
  letI : Countable B := hB.to_subtype
  let g : B → U → ℝ := fun W => (z ⁻¹' W.val).indicator f
  have ng (W : B) (u : U) : 0 ≤ g W u := Set.indicator_nonneg (fun x _ => nf x) u
  have le (W : B) (u : U) : g W u ≤ f u := Set.indicator_le_self' (fun x _ => nf x) u
  have recur : ∀ᵐ u ∂μ, ∀ (q : ℕ) (W : B), 0 < g W u →
      ¬ Tendsto (Cesaro (fun n => g W (T (q*n) u))) atTop (𝓝 0) := by
    refine ae_all_iff.mpr fun q => ae_all_iff.mpr fun W => ?_
    exact positive_visits (fun n => T (q*n)) (fun _ => mp _)
      (fun k n u => by dsimp only; rw [mul_add,add]) (g W)
      (mf.indicator (mz (base.isOpen W.property).measurableSet)) (ng W) M
      (fun u => (le W u).trans (bf u))
  filter_upwards [recur,fin,decay] with u hu hfin hd pos q hq V hV A hit
  obtain ⟨O,hO,mem,sub⟩ := base.mem_nhds_iff.mp hV
  let W : B := ⟨O,hO⟩
  have gp : 0 < g W u := by
    unfold g
    rw [Set.indicator_of_mem (show u ∈ z ⁻¹' W.val from mem)]
    exact pos
  intro small
  have hL : (⋃ h ∈ A, {i | name u i = h}).Finite :=
    small.biUnion (fun h _ => hfin h)
  apply hu q W gp
  refine cesaro_finite (fun _ => ng W _) hL.toFinset (fun i n => coeff u i (q*n))
    (fun i _ => decay_multiples (hd i).1 hq (hd i).2) ?_
  intro n
  have nn (i : I u) (_ : i ∈ hL.toFinset) := (hd i).1 (q*n)
  by_cases hp : 0 < g W (T (q*n) u)
  · have mem' : z (T (q*n) u) ∈ W.val := by
      refine Classical.byContradiction (fun hn => ?_)
      exact hp.ne' (Set.indicator_of_not_mem (show T (q*n) u ∉ z ⁻¹' W.val from hn) f)
    obtain ⟨i,hi,hh⟩ := hit (q*n) (dvd_mul_right q n) (sub mem') (hp.trans_le (le W _))
    have ins : i ∈ hL.toFinset :=
      hL.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨_,hi,rfl⟩)
    exact ((le W _).trans hh).trans (single_le_sum nn ins)
  exact (le_of_not_gt hp).trans (sum_nonneg nn)

end Dynamics.Joint.Strip.Labels
