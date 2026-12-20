import Dynamics.AdvanceSquareRegression
import Mathlib.MeasureTheory.SetAlgebra

/-!
# Simultaneous conditional product laws

Each bounded test may initially have its own exceptional parameters.
Apply the tensor identities only on a countable algebra, intersect the
corresponding conull sets, and identify the measures on all rectangles.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {I K Q : Type} [M : MeasurableSpace K] [MeasurableSpace Q]
  {ξ : Kernel Q (I → K)} [IsMarkovKernel ξ]
  {η : I → Kernel Q K} [∀ i, IsMarkovKernel (η i)] {π : Measure Q}

private theorem conditional_rectangle (t : Finset I)
    (h : ∀ f : I → K → ℂ, (∀ i, Measurable (f i)) → (∀ i x, ‖f i x‖ ≤ 1) →
      ∀ᵐ q ∂π, (∫ y, ∏ i ∈ t, f i (y i) ∂ξ q) = ∏ i ∈ t, ∫ x, f i x ∂η i q)
    (s : t → Set K) (hs : ∀ j, MeasurableSet (s j)) :
    ∀ᵐ q ∂π, (ξ q).map (fun y => fun i : t => y i.val) (Set.univ.pi s) =
      ∏ i : t, η i.val q (s i) := by
  let A : I → Set K := fun i => if hi : i ∈ t then s ⟨i,hi⟩ else Set.univ
  have hA (i) : MeasurableSet (A i) := by
    unfold A
    split
    · exact hs _
    · exact MeasurableSet.univ
  let f (i : I) := (A i).indicator (fun _ => (1:ℝ))
  have hf (i) : Measurable (f i) := measurable_const.indicator (hA i)
  have bf (i) (x) : ‖(f i x : ℂ)‖ ≤ 1 := by
    by_cases hx : x ∈ A i <;> simp [f,hx]
  have hm : Measurable (fun y : I → K => fun i : t => y i.val) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let B := (fun y : I → K => fun i : t => y i.val) ⁻¹' Set.univ.pi s
  have e (i : t) : A i.val = s i := by simp [A,i.property]
  have ind (y : I → K) : ∏ i ∈ t, f i (y i) = B.indicator (fun _ => (1:ℝ)) y := by
    rw [← prod_coe_sort t]
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      refine prod_eq_one fun i _ => Set.indicator_of_mem ?_ _
      rw [e]
      exact hy i (Set.mem_univ i)
    · rw [Set.indicator_of_not_mem hy]
      have bad : ¬ ∀ i : t, y i.val ∈ s i := fun H => hy (fun i _ => H i)
      obtain ⟨i,hi⟩ := not_forall.mp bad
      refine prod_eq_zero (mem_univ i) (Set.indicator_of_not_mem ?_ _)
      rw [e]
      exact hi
  filter_upwards [h (fun i x => (f i x : ℂ)) (fun i =>
    Complex.continuous_ofReal.measurable.comp (hf i)) bf] with q hq
  simp only [← Complex.ofReal_prod,integral_complex_ofReal] at hq
  have eq := Complex.ofReal_injective hq
  have rect := MeasurableSet.univ_pi hs
  rw [Measure.map_apply hm rect,← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_lt_top (fun _ _ => measure_lt_top _ _)).ne,ENNReal.toReal_prod]
  have each (i : I) : (∫ x, f i x ∂η i q) = (η i q (A i)).toReal :=
    integral_indicator_one (hA i)
  simp only [ind,each] at eq
  rw [integral_indicator_const _ (hm rect),smul_eq_mul,mul_one,← prod_coe_sort t] at eq
  simp only [e,measureReal_def] at eq
  exact eq

/-- A single conull set of parameters suffices for equality of every
proper face with the product of its conditional marginals. -/
theorem simultaneous_products [Fintype I] [MeasurableSpace.CountablyGenerated K]
    (h : ∀ t : Finset I, t ≠ univ → ∀ f : I → K → ℂ, (∀ i, Measurable (f i)) →
      (∀ i x, ‖f i x‖ ≤ 1) → ∀ᵐ q ∂π,
        (∫ y, ∏ i ∈ t, f i (y i) ∂ξ q) = ∏ i ∈ t, ∫ x, f i x ∂η i q) :
    ∀ᵐ q ∂π, ∀ t : Finset I, t ≠ univ →
      (ξ q).map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => η i.val q) := by
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet K)
  have alg : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have gen : MeasurableSpace.generateFrom C = M :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have hc : C.Countable := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  haveI : Countable C := hc.to_subtype
  have measurable (a : C) : MeasurableSet a.val := by
    rw [← gen]
    exact MeasurableSpace.measurableSet_generateFrom a.property
  have piC : IsPiSystem C := fun _ hs _ ht _ => alg.inter_mem hs ht
  apply ae_all_iff.mpr
  intro t
  by_cases ht : t = univ
  · exact ae_of_all _ fun _ bad => (bad ht).elim
  have box (s : t → C) := conditional_rectangle t (h t ht) (fun j => (s j).val)
    (fun j => measurable (s j))
  filter_upwards [ae_all_iff.mpr box] with q hq
  intro _
  symm
  refine Measure.pi_eq_generateFrom (C := fun _ : t => C) (fun _ => gen) (fun _ => piC)
    (fun _ => ⟨fun _ => Set.univ,fun _ => alg.univ_mem,fun _ => measure_lt_top _ _,
      Set.iUnion_const _⟩) ?_
  intro s hs
  exact hq (fun i => ⟨s i, hs i⟩)

end Dynamics.JointRotation.Join
