import Dynamics.AdvanceDescent
import Dynamics.JoinMarked

/-! Minimal doubled failures. Each nonempty side by itself must evade all
the differencing tests. In particular each such side contains at least
two distinct observables outside the pure-point closure. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Diagonal
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ρ : ℕ → Times ι → ℝ} {U : ι → Equiv.Perm X} {s : Finset (Slots ι)}
  {u : Ultrafilter ℕ} {v : Tests ι X}

omit [IsProbabilityMeasure μ] in
private theorem bounded_factor {F G : ℕ → X → ℂ} (hi : ∀ n, Integrable (F n) μ)
    (hg : ∀ n x, ‖G n x‖ ≤ 1)
    (hf : Tendsto (fun n => ∫ x, ‖F n x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x * G n x ∂μ) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hf
  intro n
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (ae_of_all μ fun _ => norm_nonneg _) (hi n).norm
  exact ae_of_all _ fun x => by
    simp only [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hg n x)

private theorem side_obstruction (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (he : ∀ j, Ergodic (U j) μ) (hi : ∀ j, Measurable ⇑(U j)⁻¹)
    (co : ∀ j k, Commute (U j) (U k)) (hu : (u : Filter ℕ) ≤ atTop)
    {f g : ι → X → ℂ} (hf : ∀ j, BM (f j)) (bf : ∀ j x, ‖f j x‖ ≤ 1)
    (bg : ∀ j x, ‖g j x‖ ≤ 1) (hz : target μ f = 0)
    (hne : ¬ Tendsto (fun n => ∫ x, average (ρ n) U f x * average (ρ n) U g x ∂μ)
      (u : Filter ℕ) (𝓝 0)) : ¬ Descent μ U f := by
  intro d
  have hp j := Pres.of_ergodic (he j) (hi j)
  have lim := d.good hl hc he hi co (fun j => (hf j).1) bf
  simp only [Good,err,hz,sub_zero] at lim
  apply hne
  apply Tendsto.mono_left _ hu
  refine bounded_factor (fun n => ((hl n).bm hp hf).int) (fun n x => ?_) lim
  simpa using ((hl n).sum_bound (B := fun _ => 1) bg U x).2

def scaled (s : Finset (Slots ι)) (v : Tests ι X) (R : ℝ) (j : Slots ι) (x : X) : ℂ :=
  (R:ℂ)⁻¹ * padded s v j x

def HardSide (μ : Measure X) (U : ι → Equiv.Perm X) (s : Finset (Slots ι))
    (v : Tests ι X) (R : ℝ) (e : ι → Slots ι) : Prop :=
  (∃ i, e i ∈ s) →
    ¬ Descent μ U (fun j => scaled s v R (e j)) ∧
    ∃ i j, i ≠ j ∧ e i ∈ s ∧ e j ∈ s ∧
      ¬ Approx μ (U i) (v (e i)) ∧ ¬ Approx μ (U j) (v (e j))

omit [Fintype ι] [IsProbabilityMeasure μ] in
private theorem two_bad (R : ℝ) (e : ι → Slots ι)
    (h : ¬ Descent μ U (fun j => scaled s v R (e j))) (i : ι) :
    ∃ j, j ≠ i ∧ e j ∈ s ∧ ¬ Approx μ (U j) (v (e j)) := by
  by_contra! hgood
  refine h (.last i (fun j hj => ?_))
  change Approx μ (U j) (fun x => scaled s v R (e j) x)
  by_cases he : e j ∈ s
  · simpa [scaled,padded,he] using app_mul (hgood j hj he) (R:ℂ)⁻¹
  simpa [scaled,padded,he] using (Poly.atom (Eigen.const μ (U j) (R:ℂ)⁻¹)).approx

omit [Fintype ι] [IsProbabilityMeasure μ] in
private theorem hard_of_failure (R : ℝ) (e : ι → Slots ι)
    (h : (∃ i, e i ∈ s) → ¬ Descent μ U (fun j => scaled s v R (e j))) :
    HardSide μ U s v R e := by
  intro ex
  have hf := h ex
  obtain ⟨a,_⟩ := ex
  obtain ⟨i,_,hi,ni⟩ := two_bad R e hf a
  obtain ⟨j,ne,hj,nj⟩ := two_bad R e hf i
  exact ⟨hf,i,j,ne.symm,hi,hj,ni,nj⟩

theorem hard_sides (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (he : ∀ j, Ergodic (U j) μ) (hi : ∀ j, Measurable ⇑(U j)⁻¹)
    (co : ∀ j k, Commute (U j) (U k)) (hu : (u : Filter ℕ) ≤ atTop)
    (hv : ∀ j, BM (v j)) (hz : ∀ j ∈ s, (∫ x, v j x ∂μ) = 0)
    (ne : moment μ U ρ u s v ≠ 0) (R : ℝ) (hR : 1 ≤ R) (hb : ∀ j x, ‖v j x‖ ≤ R) :
    HardSide μ U s v R Sum.inl ∧ HardSide μ U s v R Sum.inr := by
  let w := scaled s v R
  let f (i : ι) := w (.inl i)
  let g (i : ι) := w (.inr i)
  have hp j := Pres.of_ergodic (he j) (hi j)
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have br : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have bw (j : Slots ι) (x) : ‖w j x‖ ≤ 1 := by
    unfold w scaled
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hr.le,inv_mul_le_one₀ hr]
    by_cases hj : j ∈ s
    · simpa [padded,hj] using hb j x
    simpa [padded,hj] using hR
  have hw (j) : BM (w j) := by
    refine ⟨measurable_const.mul ?_,1,zero_le_one,bw j⟩
    change Measurable (fun x => padded s v j x)
    by_cases hj : j ∈ s
    · simpa [padded,hj] using (hv j).1
    simp only [padded,if_neg hj]
    exact measurable_const
  have eq (j : Slots ι) (x : X) : (R:ℂ) * w j x = padded s v j x :=
    mul_inv_cancel_left₀ br _
  have hne : ¬ Tendsto (fun n => ∫ x, average (ρ n) U f x * average (ρ n) U g x ∂μ)
      (u : Filter ℕ) (𝓝 0) := by
    intro h
    have l := h.const_mul (∏ _j : Slots ι, (R:ℂ))
    rw [mul_zero] at l
    apply ne
    apply Tendsto.limUnder_eq
    refine l.congr fun n => ?_
    have e : Sum.elim f g = w := by funext j; cases j <;> rfl
    rw [← sample_split hp (hl n) (fun j => hw (.inl j)) (fun j => hw (.inr j))
      (fun j => bw (.inl j)) (fun j => bw (.inr j)),e,← expect_mul]
    apply congrArg (expect (twice (ρ n)))
    funext p
    simp only [values,← integral_const_mul]
    refine integral_congr_ae (ae_of_all μ fun x => ?_)
    rw [← pad_row s v p x]
    simp only [row,← prod_mul_distrib,eq]
  have zero (e : ι → Slots ι) (h : ∃ i, e i ∈ s) : target μ (fun j => w (e j)) = 0 := by
    obtain ⟨i,h⟩ := h
    refine prod_eq_zero (mem_univ i) ?_
    simp [w,scaled,padded,h,integral_const_mul,hz _ h]
  constructor
  · apply hard_of_failure
    intro a
    exact side_obstruction (f := f) (g := g) hl hc he hi co hu
      (fun j => hw (.inl j)) (fun j => bw (.inl j)) (fun j => bw (.inr j)) (zero _ a) hne
  · apply hard_of_failure
    intro a
    apply side_obstruction (f := g) (g := f) hl hc he hi co hu
      (fun j => hw (.inr j)) (fun j => bw (.inr j)) (fun j => bw (.inl j)) (zero _ a)
    exact fun h => hne (h.congr fun _ => integral_congr_ae (ae_of_all μ fun _ => mul_comm _ _))

end Dynamics.JointRotation.Join
