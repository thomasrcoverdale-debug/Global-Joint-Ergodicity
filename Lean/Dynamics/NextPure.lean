import Dynamics.NextMeanBound
import Dynamics.NextTests

/-! Approximate one coordinate at a time. Each approximation may change
the bounds for subsequent coordinates. No uniform bound on the
approximating eigenfunction polynomials is imposed. -/
open MeasureTheory Filter Topology Finset Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Convergence

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {f : ι → X → ℂ} {ls : ℕ → Times ι → ℂ}
  {ρ : ℕ → Times ι → ℝ} {C : ℝ}

def Pure (μ : Measure X) (T : Equiv.Perm X) (g : X → ℂ) : Prop :=
  BM g ∧ ∀ ε : ℝ, 0 < ε → ∃ w, Poly μ T w ∧ (∫ x, ‖g x - w x‖ ^ 2 ∂μ) < ε

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem pure_atom {g : X → ℂ} {T : Equiv.Perm X} (hg : Eigen μ T g) : Pure μ T g :=
  ⟨hg.1,fun _ he => ⟨g,.atom hg,by simpa⟩⟩

theorem norm_slot (d : ∀ n, Dom (ρ n) C (ls n)) (hu : ∀ j, Pres μ (U j))
    (hf : ∀ j, BM (f j)) (i : ι) (hi : Pure μ (U i) (f i))
    (step : ∀ g, Eigen μ (U i) g → NormLimit μ U ls (update f i g)) :
    NormLimit μ U ls f := by
  have poly (g) (hg : Poly μ (U i) g) : NormLimit μ U ls (update f i g) := by
    induction hg with
    | atom h => exact step _ h
    | add h k ih ik =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := ik
      refine ⟨a+b,?_⟩
      simp_rw [fun n => (d n).add_slot hu hf i h.bm k.bm]
      exact ha.add hb
  choose B hb hB using fun j => (hf j).2
  let D := (C * ∏ j ∈ univ.erase i, B j)^2
  have hd : 0 ≤ D := sq_nonneg _
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr ?_)
  intro ε hε
  obtain ⟨w,hw,hclose⟩ := hi.2 ((ε/3)^2 / (D+1)) (by positivity)
  have near (n) : dist (avg μ U f (ls n)) (avg μ U (update f i w) (ls n)) < ε/3 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    refine ((d n).slot_dist hu hf hb hB i hw.bm).trans_lt ?_
    have hn : 0 ≤ (∫ x, ‖f i x - w x‖ ^ 2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hn).trans_lt
      ((lt_div_iff₀' (by positivity : 0 < D+1)).mp hclose)
  obtain ⟨v,hv⟩ := poly w hw
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq (ε/3) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add (near m) (hN m hm n hn)) (by rw [dist_comm]; exact near n :
      dist (avg μ U (update f i w) (ls n)) (avg μ U f (ls n)) < ε/3)).trans_eq (by ring))

theorem FourierTest.pure (test : FourierTest μ U ls) (d : ∀ n, Dom (ρ n) C (ls n))
    (hu : ∀ i, Pres μ (U i)) (hf : ∀ i, Pure μ (U i) (f i)) : NormLimit μ U ls f := by
  suffices hh : ∀ S : Finset ι, ∀ y : ι → X → ℂ,
      (∀ i, Pure μ (U i) (y i)) → (∀ i ∉ S, Eigen μ (U i) (y i)) → NormLimit μ U ls y by
    exact hh univ f hf (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y _ hy
    exact test.eigen d hu (fun i => hy i (by simp))
  | @insert i S _ ih =>
    intro y hy ha
    apply norm_slot d hu (fun j => (hy j).1) i (hy i)
    intro g hg
    apply ih
    · intro j
      by_cases h : j = i
      · rw [h,update_self]
        exact pure_atom hg
      · rw [update_of_ne h]
        exact hy j
    · intro j hj
      by_cases h : j = i
      · rw [h,update_self]
        exact hg
      · rw [update_of_ne h]
        exact ha j (by simp [hj,h])

end Dynamics.JointRotation.Convergence
