import Dynamics.AdvanceExtensionTransfer
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Probability.Kernel.Condexp

/-! # Conditional product measures at a level

Pull the coordinate regressions back to the common probability space.
Evaluate them on a countable family of boxes so that a single conull set
gives equality of measures, including for arbitrary measurable tests.
-/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1024
variable {I : Type} [Fintype I]

theorem ProductLaw.to_condKernel (L Y : Level)
    [StandardBorelSpace L.X] [StandardBorelSpace Y.X]
    (p : I → L.X → Y.X) (hp : ∀ i, MeasurePreserving (p i) L.μ Y.μ)
    (law : ProductLaw L.μ L.H (fun i => Y.m.comap (p i)) (fun i => Y.H.comap (p i))) :
    ∀ᵐ x ∂L.μ, (condExpKernel L.μ L.H x).map (fun z i => p i z) =
      Measure.pi (fun i => condExpKernel Y.μ Y.H (p i x)) := by
  let P : L.X → I → Y.X := fun z i => p i z
  have mp : Measurable P := measurable_pi_lambda _ fun i => (hp i).measurable
  have box (s : I → Set Y.X) (hs : ∀ i, MeasurableSet (s i)) :
      ∀ᵐ x ∂L.μ, (condExpKernel L.μ L.H x).map P (Set.univ.pi s) =
        ∏ i, condExpKernel Y.μ Y.H (p i x) (s i) := by
    let a (i : I) := (s i).indicator (1 : Y.X → ℝ)
    let F (i : I) := a i ∘ p i
    have ma (i) : StronglyMeasurable (a i) := stronglyMeasurable_const.indicator (hs i)
    have mf (i) : StronglyMeasurable[Y.m.comap (p i)] (F i) :=
      (ma i).comp_measurable (comap_measurable _)
    have bf (i) : ∃ B : ℝ, ∀ᵐ x ∂L.μ, ‖F i x‖ ≤ B :=
      ⟨1,ae_of_all _ fun x => by
        by_cases h : p i x ∈ s i <;> simp [F,a,h]⟩
    let A := P ⁻¹' Set.univ.pi s
    have e : (∏ i, F i) = A.indicator (1 : L.X → ℝ) := by
      funext x
      rw [Finset.prod_apply]
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx,Pi.one_apply]
        exact prod_eq_one fun i _ => Set.indicator_of_mem (hx i (Set.mem_univ i)) _
      · rw [Set.indicator_of_not_mem hx]
        obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, p i x ∈ s i from
          fun h => hx (fun i _ => h i))
        exact prod_eq_zero (mem_univ i) (Set.indicator_of_not_mem hi _)
    have code (i) : ∀ᵐ x ∂L.μ, L.μ[F i|Y.H.comap (p i)] x =
        (condExpKernel Y.μ Y.H (p i x)).real (s i) := by
      have t := transfer_ce (B := Y) (hp i) Y.sub (g := a i)
        ((integrable_const (1:ℝ)).indicator (hs i))
      filter_upwards [t,(hp i).quasiMeasurePreserving.ae
        (condExpKernel_ae_eq_condExp (μ := Y.μ) Y.sub (hs i))] with x h k
      exact h.trans k.symm
    have rect := MeasurableSet.univ_pi hs
    have factor := law F mf bf
    rw [e] at factor
    filter_upwards [condExpKernel_ae_eq_condExp (μ := L.μ) L.sub (mp rect),
      factor,ae_all_iff.mpr code] with x h f g
    rw [Measure.map_apply mp rect,← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.prod_lt_top (fun _ _ => measure_lt_top _ _)).ne,ENNReal.toReal_prod]
    rw [Finset.prod_apply] at f
    exact h.trans (f.trans (prod_congr rfl fun i _ => g i))
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Y.X)
  have alg : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have gen : MeasurableSpace.generateFrom C = Y.m :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have hc : C.Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  haveI : Countable C := hc.to_subtype
  have measurable (a : C) : MeasurableSet a.val := by
    rw [← gen]
    exact MeasurableSpace.measurableSet_generateFrom a.property
  have piC : IsPiSystem C := fun _ hs _ ht _ => alg.inter_mem hs ht
  have all (s : I → C) := box (fun i => (s i).val) (fun i => measurable (s i))
  filter_upwards [ae_all_iff.mpr all] with x hx
  symm
  refine Measure.pi_eq_generateFrom (C := fun _ : I => C) (fun _ => gen) (fun _ => piC)
    (fun _ => ⟨fun _ => Set.univ,fun _ => alg.univ_mem,fun _ => measure_lt_top _ _,
      Set.iUnion_const _⟩) ?_
  intro s hs
  exact hx (fun i => ⟨s i, hs i⟩)

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
