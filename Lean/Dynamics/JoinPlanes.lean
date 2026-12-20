import Dynamics.JoinWitness
import Mathlib.Analysis.Normed.Group.Tannery

/-! Section 4.2, equation (8) at the level of actual layouts.
The last layout is sent to its limit first. All earlier layouts may
retain their full labels. A summable majorant removes the finite-support
restriction on the laws of those earlier layouts. -/

open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
variable {ι X A Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {s : Finset (Slots ι)}

/-- Earlier configurations may be arbitrary measurable functions of
the source point. In the array application, they are the full faces. -/
theorem Minimal.proper_planes (hs : Minimal μ U ρ u s) (hl : ∀ n, Law (ρ n))
    {t : Finset (Slots ι)} (ht : t ⊂ s) {q : A → ℝ} (hq : prob q)
    (Y₀ : A → X → Y) (hy : ∀ a, Measurable (Y₀ a))
    (φ : A → ℂ) {D : ℝ} (hφ : ∀ a, ‖φ a‖ ≤ D)
    (F : Slots ι → Y → ℂ) (hf : ∀ j, BM (F j)) :
    Tendsto (fun n => expect q (fun a => φ a * expect (twice (ρ n)) (fun p =>
      ∫ x, ∏ j ∈ t, F j (Y₀ a (graph U p x j)) ∂μ)))
      atTop (𝓝 (expect q (fun a => φ a * ∏ j ∈ t, ∫ x, F j (Y₀ a x) ∂μ))) := by
  let v (a : A) (j : Slots ι) (x : X) := F j (Y₀ a x)
  choose B hB hb using fun j => (hf j).2
  have hv (a : A) (j : Slots ι) : BM (v a j) :=
    ⟨(hf j).1.comp (hy a),B j,hB j,fun _ => hb _ _⟩
  have hr (a : A) : Tendsto (sample μ U ρ t (v a)) atTop (𝓝 (product μ t (v a))) :=
    hs.2.2.1 _ ht _ (hv a)
  let C := ∏ j ∈ t, B j
  have hc : 0 ≤ C := prod_nonneg (fun j _ => hB j)
  have b (a : A) (n : ℕ) : ‖sample μ U ρ t (v a) n‖ ≤ C :=
    (bounded_sum (double_prob (q := ρ n) (hl n))
      (val_bound μ (U := U) t (f := v a) (B := B) (fun j x => hb _ _))).2
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n a => (q a : ℂ) * (φ a * sample μ U ρ t (v a) n))
    (g := fun a => (q a : ℂ) * (φ a * product μ t (v a)))
    (hq.2.summable.mul_right (D*C)) (fun a => ((hr a).const_mul (φ a)).const_mul (q a : ℂ))
    (Eventually.of_forall fun n a => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hq.1 _),norm_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hφ _) (b a n) (norm_nonneg _) ((norm_nonneg _).trans (hφ a))) (hq.1 _)

/-- The actual permutation at each doubled slot. -/
def move (U : ι → Equiv.Perm X) (p : PairTimes ι) (j : Slots ι) : group U :=
  (Sum.elim (generator U) (generator U) j) ^ slot p j

omit [MeasurableSpace X] in
theorem move_apply (p : PairTimes ι) (j : Slots ι) (x : X) :
    (move U p j).val x = graph U p x j := by
  unfold move
  rw [Subgroup.coe_zpow]
  cases j <;> rfl

/-- An ordered array indexed by all words on the slots. No symmetry
between earlier and later axes is used. -/
def face {d : ℕ} (U : ι → Equiv.Perm X) (a : Fin d → PairTimes ι) (x : X)
    (w : Fin d → Slots ι) :=
  ((List.ofFn (fun r => move U (a r) (w r))).prod).val x

omit [IsProbabilityMeasure μ] in
theorem face_meas (hu : ∀ i, Pres μ (U i)) {d : ℕ} (a : Fin d → PairTimes ι) :
    Measurable (face U a) :=
  measurable_pi_lambda _ fun w =>
    (group_pres hu (List.ofFn (fun r => move U (a r) (w r))).prod).measurable

theorem Minimal.array (hs : Minimal μ U ρ u s) (hl : ∀ n, Law (ρ n))
    (hu : ∀ i, Pres μ (U i)) {t : Finset (Slots ι)} (ht : t ⊂ s)
    {d : ℕ} {q : (Fin d → PairTimes ι) → ℝ} (hq : prob q)
    (φ : (Fin d → PairTimes ι) → ℂ) {D : ℝ} (hφ : ∀ a, ‖φ a‖ ≤ D)
    (F : Slots ι → ((Fin d → Slots ι) → X) → ℂ) (hf : ∀ j, BM (F j)) :
    Tendsto (fun n => expect q (fun a => φ a * expect (twice (ρ n)) (fun p =>
      ∫ x, ∏ j ∈ t, F j (face U a (graph U p x j)) ∂μ)))
      atTop (𝓝 (expect q (fun a => φ a * ∏ j ∈ t, ∫ x, F j (face U a x) ∂μ))) :=
  hs.proper_planes hl ht hq (face U) (face_meas hu) φ hφ F hf

end Dynamics.JointRotation.Join
