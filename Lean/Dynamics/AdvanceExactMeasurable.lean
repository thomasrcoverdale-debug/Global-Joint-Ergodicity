import Dynamics.PlaneRect
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Strong measurability of relative unitaries

Only point evaluations on a fixed dense range are needed. The selection
varies with the individual edge parameter, even if the original almost
sure existence proof involved the entire square.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {U V X Ω : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace X] [MeasurableSpace Ω]
  {B : V → U} {F : X → V → U} {μ : Measure X} {ρ : Measure Ω}

/-- Take a measurable version on a conull set, then extend the action
pointwise by continuity from a fixed dense image. -/
theorem measurable_relative (hd : DenseRange B)
    (hm : ∀ v, Measurable fun x => F x v)
    (hex : ∀ᵐ x ∂μ, ∃ T : U ≃ₗᵢ[ℂ] U, ∀ v, T (B v) = F x v) :
    ∃ A : X → U ≃ₗᵢ[ℂ] U, (∀ w, Measurable fun x => A x w) ∧
      ∀ᵐ x ∂μ, ∀ v, A x (B v) = F x v := by
  classical
  obtain ⟨bad,sub,mb,nb⟩ := exists_measurable_superset_of_null (ae_iff.mp hex)
  have e (x : X) : ∃ T : U ≃ₗᵢ[ℂ] U, ∀ v,
      T (B v) = if x ∈ bad then B v else F x v := by
    by_cases h : x ∈ bad
    · exact ⟨LinearIsometryEquiv.refl ℂ U,fun v => by simp [h]⟩
    · have g : ∃ T : U ≃ₗᵢ[ℂ] U, ∀ v, T (B v) = F x v :=
        Classical.byContradiction fun h' => h (sub h')
      obtain ⟨T,hT⟩ := g
      exact ⟨T,fun v => by simp [h,hT]⟩
  choose A hA using e
  refine ⟨A,?_,?_⟩
  · intro w
    obtain ⟨t,ht,lim⟩ := mem_closure_iff_seq_limit.mp (hd w)
    have m (n : ℕ) : Measurable fun x => A x (t n) := by
      obtain ⟨v,hv⟩ := ht n
      simp only [← hv,hA]
      exact Measurable.ite mb measurable_const (hm v)
    exact measurable_of_tendsto_metrizable m (tendsto_pi_nhds.mpr fun x =>
      ((A x).continuous.tendsto w).comp lim)
  · have hg : ∀ᵐ x ∂μ, x ∉ bad := by simpa [ae_iff] using nb
    filter_upwards [hg] with x hx v
    rw [hA,if_neg hx]

/-- A conull event in the full square implies existence at almost every
value of one edge parameter, even if the fiber statement is not Borel. -/
theorem measurable_edge [StandardBorelSpace X] [StandardBorelSpace Ω] [IsProbabilityMeasure ρ]
    {x : Ω → X} (hx : Measurable x) (hd : DenseRange B)
    (hm : ∀ v, Measurable fun a => F a v)
    (hex : ∀ᵐ ω ∂ρ, ∃ T : U ≃ₗᵢ[ℂ] U, ∀ v, T (B v) = F (x ω) v) :
    ∃ A : X → U ≃ₗᵢ[ℂ] U, (∀ w, Measurable fun a => A a w) ∧
      ∀ᵐ ω ∂ρ, ∀ v, A (x ω) (B v) = F (x ω) v := by
  have h : ∀ᵐ a ∂ρ.map x, ∃ T : U ≃ₗᵢ[ℂ] U, ∀ v, T (B v) = F a v := by
    filter_upwards [ae_sections hx hex] with a ha
    obtain ⟨ω,rfl,hω⟩ := ha
    exact hω
  obtain ⟨A,mA,good⟩ := measurable_relative hd hm h
  exact ⟨A,mA,ae_of_ae_map hx.aemeasurable good⟩

end Dynamics.JointRotation.Plane
