import Dynamics.JoinPure

/-! Full product of the pure-point tests on every retained marginal. -/

open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

def padded (s : Finset (Slots ι)) (v : Tests ι X) (j : Slots ι) (x : X) :=
  if j ∈ s then v j x else 1

omit [MeasurableSpace X] in
theorem pad_row (s : Finset (Slots ι)) (v : Tests ι X) (p : PairTimes ι) (x : X) :
    row U univ (padded s v) p x = row U s v p x := by
  unfold row padded
  rw [← prod_filter]
  simp

theorem pad_product (s : Finset (Slots ι)) (v : Tests ι X) :
    product μ univ (padded s v) = product μ s v := by
  have e (j : Slots ι) : (∫ x, padded s v j x ∂μ) = if j ∈ s then (∫ x, v j x ∂μ) else 1 := by
    by_cases h : j ∈ s <;> simp [padded,h]
  unfold product
  simp_rw [e,← prod_filter]
  simp

theorem pure_unit (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (pure : PureTests μ U ρ)
    (s : Finset (Slots ι)) {v : Tests ι X}
    (ha : ∀ j ∈ s, Approx μ (useMap U j) (v j)) (hb : ∀ j ∈ s, ∀ x, ‖v j x‖ ≤ 1) :
    Tendsto (sample μ U ρ s v) atTop (𝓝 (product μ s v)) := by
  let w := padded s v
  have hw (j : Slots ι) : Approx μ (useMap U j) (w j) := by
    change Approx _ _ (fun x => padded s v j x)
    by_cases h : j ∈ s
    · simpa [w,padded,h] using ha j h
    simpa [w,padded,h] using (Poly.atom (Eigen.const μ (useMap U j) 1)).approx
  have bw (j : Slots ι) (x : X) : ‖w j x‖ ≤ 1 := by
    by_cases h : j ∈ s
    · simpa [w,padded,h] using hb j h x
    simp [w,padded,h]
  have hu i := Pres.of_ergodic (he i) (hi i)
  let f (i : ι) := w (.inl i)
  let g (i : ι) := w (.inr i)
  have hf (i) : Approx μ (U i) (f i) := hw (.inl i)
  have hg (i) : Approx μ (U i) (g i) := hw (.inr i)
  have bf (i) (x) : ‖f i x‖ ≤ 1 := bw (.inl i) x
  have bg (i) (x) : ‖g i x‖ ≤ 1 := bw (.inr i) x
  have lf := first_of_doubled hl he hi (fun i => (hf i).1) bf (pure f hf bf)
  have lg := first_of_doubled hl he hi (fun i => (hg i).1) bg (pure g hg bg)
  have lim := pair_limit hl hu (fun i => (hf i).1) (fun i => (hg i).1) bf bg lf lg
  have eq : Sum.elim f g = padded s v := by funext j; cases j <;> rfl
  rw [eq,pad_product] at lim
  refine lim.congr fun n => ?_
  apply congrArg (expect (twice (ρ n)))
  funext p
  simp only [values,pad_row]

omit [IsProbabilityMeasure μ] in
theorem app_mul {V : Equiv.Perm X} {f : X → ℂ} (hf : Approx μ V f) (c : ℂ) :
    Approx μ V (fun x => c * f x) := by
  obtain ⟨hm,B,hB,hb⟩ := hf.1
  refine ⟨⟨measurable_const.mul hm,‖c‖ * B,mul_nonneg (norm_nonneg _) hB,
    norm_small hb c le_rfl⟩,fun ε hε => ?_⟩
  have hn : 0 < ‖c‖ + 1 := by positivity
  obtain ⟨g,hg,hclose⟩ := hf.2 (ε / (‖c‖ + 1)) (by positivity)
  refine ⟨fun x => c * g x,(Poly.atom (Eigen.const μ V c)).mul hg,?_⟩
  simp only [← mul_sub,norm_mul,integral_const_mul]
  have hz : 0 ≤ ∫ x, ‖f x - g x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have h := (lt_div_iff₀ hn).mp hclose
  linarith

theorem pure_marginal (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (pure : PureTests μ U ρ)
    (s : Finset (Slots ι)) {v : Tests ι X}
    (ha : ∀ j, Approx μ (useMap U j) (v j)) :
    Tendsto (sample μ U ρ s v) atTop (𝓝 (product μ s v)) := by
  choose B hB hb using fun j => (ha j).1.2
  let c (j : Slots ι) : ℂ := ↑(B j + 1)
  let w (j : Slots ι) (x : X) := (c j)⁻¹ * v j x
  have hz (j) : c j ≠ 0 := by
    unfold c
    exact_mod_cast (show 0 < B j + 1 by have := hB j; positivity).ne'
  have hw (j) (_ : j ∈ s) (x : X) : ‖w j x‖ ≤ 1 := by
    have h : 0 < B j + 1 := by have := hB j; positivity
    unfold w c
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg h.le,inv_mul_le_one₀ h]
    exact (hb _ _).trans (le_add_of_nonneg_right zero_le_one)
  have h := (pure_unit hl he hi pure s (v := w) (fun j _ => app_mul (ha j) _) hw).const_mul
    (∏ j ∈ s, c j)
  have eq (j : Slots ι) (x : X) : c j * w j x = v j x := mul_inv_cancel_left₀ (hz j) _
  have ev : (∏ j ∈ s, c j) * product μ s w = product μ s v := by
    unfold product
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    simp_rw [eq]
  rw [ev] at h
  refine h.congr fun n => ?_
  rw [sample,← expect_mul]
  apply congrArg (expect (twice (ρ n)))
  funext p
  simp only [values,row,← integral_const_mul,← prod_mul_distrib,eq]

end Dynamics.JointRotation.Join
