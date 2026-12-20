import Dynamics.JoinCore

/-! Returning to the actual layouts. A fixed centered test exhibits a
non-pure-point marked observable. A fixed positive threshold for this
same test has positive upper mass in the original doubled laws. -/

open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

theorem mass_bound {A : Type} {q : A → ℝ} (hq : prob q) {f : A → ℂ}
    {C : ℝ} (hb : ∀ a, ‖f a‖ ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ‖expect q f‖ ≤ δ + C * mass q {a | δ ≤ ‖f a‖} := by
  let S := {a | δ ≤ ‖f a‖}
  let b := S.indicator (fun _ => (1:ℝ))
  have sb : Summable (fun a => q a * b a) :=
    (Joint.Strip.weighted hq (u := b) fun a => by
      by_cases h : a ∈ S <;> simp [b,h]).1
  have sd := hq.2.mul_right δ
  have hm := (bounded_sum hq hb).1
  have le : ‖expect q f‖ ≤ ∑' a, (q a * δ + C * (q a * b a)) := by
    refine (norm_tsum_le_tsum_norm hm).trans (hm.tsum_le_tsum ?_ (sd.summable.add (sb.mul_left C)))
    intro a
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hq.1 _),mul_left_comm C,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hq.1 a)
    by_cases h : a ∈ S
    · simpa [b,h] using (hb a).trans (le_add_of_nonneg_left hδ.le)
    simpa [b,h] using (lt_of_not_ge (show ¬ δ ≤ ‖f a‖ from h)).le
  rw [sd.summable.tsum_add (sb.mul_left C),sd.tsum_eq,one_mul,tsum_mul_left] at le
  exact le

variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {s : Finset (Slots ι)} {v : Tests ι X}

theorem positive_threshold (hl : ∀ n, Law (ρ n)) (hu : (u : Filter ℕ) ≤ atTop)
    (hv : ∀ j, BM (v j)) (ne : moment μ U ρ u s v ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ Joint.Strip.Positive (fun n =>
      mass (twice (ρ n)) {p | δ ≤ ‖values μ U s v p‖}) := by
  choose B hB hb using fun j => (hv j).2
  let C := (∏ j ∈ s, B j) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (prod_nonneg (fun j _ => hB j)) one_pos
  let δ := ‖moment μ U ρ u s v‖ / 4
  have hn := norm_pos_iff.mpr ne
  have hd : 0 < δ := by unfold δ; positivity
  have he : 2*δ < ‖moment μ U ρ u s v‖ := by unfold δ; linarith
  have h := (sampled_limit (μ := μ) (U := U) hl u s hv).norm.eventually (lt_mem_nhds he)
  refine ⟨δ,hd,δ/C,div_pos hd hC,?_⟩
  refine (h.frequently.filter_mono hu).mono (fun n hN => ?_)
  have bd (p : PairTimes ι) : ‖values μ U s v p‖ ≤ C :=
    (val_bound μ s hb p).trans (le_add_of_nonneg_right zero_le_one)
  have hw := mass_bound (double_prob (q := ρ n) (hl n)) bd hd
  change 2*δ < ‖expect (twice (ρ n)) (values μ U s v)‖ at hN
  rw [div_le_iff₀ hC,mul_comm _ C]
  linarith

variable [Fintype ι]

theorem Initial.marked (h : Initial μ U ρ) (hl : ∀ n, Law (ρ n)) :
    ∃ (u : Ultrafilter ℕ) (s : Finset (Slots ι)) (v : Tests ι X) (i : Slots ι),
      Minimal μ U ρ u s ∧ i ∈ s ∧ (∀ j, BM (v j)) ∧
      (∀ j ∈ s, (∫ x, v j x ∂μ) = 0) ∧ ¬ Approx μ (useMap U i) (v i) ∧
      moment μ U ρ u s v ≠ 0 ∧
      ∃ δ : ℝ, 0 < δ ∧ Joint.Strip.Positive (fun n =>
        mass (twice (ρ n)) {p | δ ≤ ‖values μ U s v p‖}) := by
  obtain ⟨u,s,v,R,hb,ν,hs,hv,hz,_,hg,_,_,_,ne,pure,_⟩ := h
  have hn : moment μ U ρ u s v ≠ 0 := by
    rw [hg.tensors s sensor sensor_cont] at ne
    exact ne
  have exists_bad : ∃ i ∈ s, ¬ Approx μ (useMap U i) (v i) := by
    by_contra! ha
    have hw (j) : Approx μ (useMap U j) (padded s v j) := by
      change Approx _ _ (fun x => padded s v j x)
      by_cases hj : j ∈ s
      · simpa [padded,hj] using ha j hj
      simpa [padded,hj] using (Poly.atom (Eigen.const μ (useMap U j) 1)).approx
    have e : sample μ U ρ univ (padded s v) = sample μ U ρ s v := by
      funext n
      apply congrArg (expect (twice (ρ n)))
      funext p
      simp only [values,pad_row]
    obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hs.2.1)
    have hz' : product μ s v = 0 := prod_eq_zero hj (hz _ hj)
    have ht := pure univ _ hw
    rw [e,pad_product,hz'] at ht
    exact hn (ht.mono_left hs.1).limUnder_eq
  obtain ⟨i,hi,ha⟩ := exists_bad
  exact ⟨u,s,v,i,hs,hi,hv,hz,ha,hn,positive_threshold hl hs.1 hv hn⟩

end Dynamics.JointRotation.Join
