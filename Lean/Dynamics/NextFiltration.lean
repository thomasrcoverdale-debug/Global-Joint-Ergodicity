import Dynamics.AdvanceDescent
import Dynamics.JRotationPure

/-! A criterion based only on the functions in a fixed system. Work with
a dense family of bounded functions in each slot. At a positive level,
differences in one fixed ergodic direction belong to the closed additive
span of the preceding level. Neither pointwise closure under differences
nor a common bound on finite sums is required. -/

open Filter MeasureTheory Topology Finset Function
open scoped Classical ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Diagonal
open Join

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ρ : ℕ → Times ι → ℝ} {U : ι → Equiv.Perm X} {f : ι → X → ℂ}
  {A : (X → ℂ) → Prop} {g : X → ℂ}

/-- Scalar multiples can be included among the generators. -/
inductive Sums (A : (X → ℂ) → Prop) : (X → ℂ) → Prop
  | atom {g} (hg : A g) : Sums A g
  | add {g h} (hg : Sums A g) (hh : Sums A h) : Sums A (g+h)

omit [IsProbabilityMeasure μ] [Fintype ι] in
theorem Sums.bm (hs : Sums A g) (hb : ∀ v, A v → BM v) : BM g := by
  induction hs with
  | atom h => exact hb _ h
  | add _ _ ih ik => exact ih.add ik

def Generated (μ : Measure X) (A : (X → ℂ) → Prop) (g : X → ℂ) : Prop :=
  BM g ∧ ∀ ε : ℝ, 0 < ε → ∃ w, Sums A w ∧ (∫ x, ‖g x - w x‖ ∂μ) < ε

omit [IsProbabilityMeasure μ] [Fintype ι] in
theorem generator (hb : BM g) (hg : A g) : Generated μ A g :=
  ⟨hb,fun _ he => ⟨g,.atom hg,by simpa⟩⟩

theorem generated_slot (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j))
    (hf : ∀ j, BM (f j)) (i : ι) (hi : Generated μ A (f i)) (hb : ∀ g, A g → BM g)
    (step : ∀ g, A g → Good μ ρ U (update f i g)) : Good μ ρ U f := by
  have poly : ∀ w, Sums A w → Good μ ρ U (update f i w) := by
    intro w p
    induction p with
    | atom h => exact step _ h
    | add h k ih ik =>
      unfold Good at ih ik ⊢
      refine squeeze_zero (fun n => err_ge _ _ _ _)
        (fun n => (hl n).err_add hu hf i (h.bm hb) (k.bm hb)) ?_
      simpa only [add_zero] using ih.add ik
  choose B hB bB using fun j => (hf j).2
  let D := (∏ j ∈ univ.erase i, B j) * 2
  have hd : 0 ≤ D := mul_nonneg (prod_nonneg (fun j _ => hB j)) (by norm_num)
  have hp : 0 < D + 1 := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨w,hw,hclose⟩ := hi.2 (ε / 2 / (D + 1)) (by positivity)
  have hsmall : D * (∫ x, ‖f i x - w x‖ ∂μ) < ε / 2 := by
    have hn : 0 ≤ (∫ x, ‖f i x - w x‖ ∂μ) := integral_nonneg fun _ => norm_nonneg _
    have hq := (lt_div_iff₀ hp).mp hclose
    linarith
  filter_upwards [Metric.tendsto_nhds.mp (poly w hw) (ε / 2) (by positivity)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (err_ge _ _ _ _)] at hn ⊢
  have htri := (hl n).err_add hu hf i (hw.bm hb) ((hf i).sub (hw.bm hb))
  rw [add_sub_cancel,update_eq_self] at htri
  have hbound := (hl n).err_bound hu B hB bB i ((hf i).sub (hw.bm hb))
  exact htri.trans_lt ((add_lt_add hn (hbound.trans_lt hsmall)).trans_eq (add_halves ε))

theorem generated_tuple {B : ι → (X → ℂ) → Prop}
    (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j))
    (hb : ∀ i g, B i g → BM g)
    (step : ∀ y, (∀ i, B i (y i)) → Good μ ρ U y)
    (hf : ∀ i, Generated μ (B i) (f i)) : Good μ ρ U f := by
  suffices hh : ∀ S : Finset ι, ∀ y : ι → X → ℂ,
      (∀ i, Generated μ (B i) (y i)) → (∀ i ∉ S, B i (y i)) → Good μ ρ U y by
    exact hh univ f hf (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun y _ hy => step y (fun i => hy i (by simp))
  | @insert i S _ ih =>
    intro y hy ha
    apply generated_slot hl hu (fun j => (hy j).1) i (hy i) (hb i)
    intro v hv
    apply ih
    · intro j
      by_cases h : j = i
      · rw [h,update_self]
        exact generator (hb i _ hv) hv
      · rw [update_of_ne h]
        exact hy j
    · intro j hj
      by_cases h : j = i
      · rw [h,update_self]
        exact hv
      · rw [update_of_ne h]
        exact ha j (by simp [hj,h])

/-- All inputs are translated in a single direction k. Each nonterminal
generator is either pure for its own map or orthogonal to all eigenvectors
for the fixed direction. The family is independent of all sampling laws. -/
structure DifferenceFamily (μ : Measure X) (U : ι → Equiv.Perm X) (k : ι)
    (G : ℕ → ι → (X → ℂ) → Prop) : Prop where
  meas : ∀ r i v, G r i v → Measurable v
  bound : ∀ r i v, G r i v → ∀ x, ‖v x‖ ≤ 1
  bottom : ∀ i v, G 0 i v → Approx μ (U i) v
  split : ∀ r i v, G (r+1) i v → Approx μ (U i) v ∨ OffKronecker μ (U k) v
  lower : ∀ r i v, G (r+1) i v → ∀ a b : ℤ,
    Generated μ (G r i) (fun x => v ((U k ^ a) x) * conj (v ((U k ^ b) x)))

namespace DifferenceFamily

variable {k : ι} {G : ℕ → ι → (X → ℂ) → Prop}

omit [IsProbabilityMeasure μ] [Fintype ι] in
theorem bm (h : DifferenceFamily μ U k G) (r i v) (hv : G r i v) : BM v :=
  ⟨h.meas r i v hv,1,zero_le_one,h.bound r i v hv⟩

theorem good (h : DifferenceFamily μ U k G) (hl : ∀ n, Law (ρ n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (pure : PureTests μ U ρ)
    (r : ℕ) (hf : ∀ i, G r i (f i)) : Good μ ρ U f := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  have finish (s : ℕ) {v : ι → X → ℂ} (hv : ∀ i, G s i (v i))
      (ha : ∀ i, Approx μ (U i) (v i)) : Good μ ρ U v := by
    have hb := fun i => h.bound s i _ (hv i)
    exact first_of_doubled hl he hi (fun i => h.bm s i _ (hv i)) hb (pure v ha hb)
  induction r generalizing f with
  | zero => exact finish 0 hf (fun i => h.bottom i _ (hf i))
  | succ r ih =>
    by_cases ha : ∀ i, Approx μ (U i) (f i)
    · exact finish _ hf ha
    push_neg at ha
    obtain ⟨i,hi'⟩ := ha
    have ho := (h.split r i _ (hf i)).resolve_left hi'
    have hm := fun j => h.meas (r+1) j _ (hf j)
    have hb := fun j => h.bound (r+1) j _ (hf j)
    have hd (b : ℤ × ℤ) : Good μ ρ U (diff (U k) f b) :=
      generated_tuple (B := G r) hl hu (h.bm r) (fun _ hg => ih hg)
        (fun j => h.lower r j _ (hf j) b.1 b.2)
    have ht : target μ f = 0 := prod_eq_zero (mem_univ i) (ho.mean_zero (hu k))
    refine good_of_square hl hu (fun i => h.bm _ i _ (hf i)) ht fun ε hε => ?_
    filter_upwards [weighted_of_differences hl hu (hu k) (co k) hm hb hd i ho ε hε] with n hn
    exact hn _ (fun _ => norm_one.le)

def DenseLevels (μ : Measure X) (G : ℕ → ι → (X → ℂ) → Prop) : Prop :=
  ∀ i v, BM v → Generated μ (fun g => ∃ r, G r i g) v

theorem all_good (h : DifferenceFamily μ U k G) (hl : ∀ n, Law (ρ n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (pure : PureTests μ U ρ)
    (mono : ∀ r s, r ≤ s → ∀ i g, G r i g → G s i g)
    (dense : DenseLevels μ G) (hf : ∀ i, BM (f i)) : Good μ ρ U f := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  apply generated_tuple (B := fun i g => ∃ r, G r i g) hl hu _ _ (fun i => dense i _ (hf i))
  · rintro j v ⟨r,hr⟩
    exact h.bm r j v hr
  · intro y hy
    choose R hR using hy
    exact h.good hl he hi co pure (univ.sup R)
      (fun i => mono (R i) _ (le_sup (mem_univ i)) i _ (hR i))

end DifferenceFamily
end Dynamics.JointRotation.Diagonal
