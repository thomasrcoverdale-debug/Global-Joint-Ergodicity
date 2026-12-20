import Dynamics.SixthUngroup
import Dynamics.FourthCondition

/-! # Ungrouping from the individual tuple laws without a chosen square
Two tuples with the same marked marginal have a common realization.
The splitting tests need only be established on the marginal laws.
No disintegration or geometric witness varies with the split. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1100000

section Glue
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    {ρ : Measure X} {σ : Measure Y} {τ : Measure Z}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]

theorem glued_laws {f : X → Z} {g : Y → Z}
    (hf : MeasurePreserving f ρ τ) (hg : MeasurePreserving g σ τ) :
    ∃ ν : Measure (X × Y), IsProbabilityMeasure ν ∧ MeasurePreserving Prod.fst ν ρ ∧
      MeasurePreserving Prod.snd ν σ ∧ ∀ᵐ w ∂ν, f w.1 = g w.2 := by
  letI : Nonempty X := ⟨(ae_of_all ρ fun _ => trivial).exists.choose⟩
  letI : Nonempty Y := ⟨(ae_of_all σ fun _ => trivial).exists.choose⟩
  let k := cells ρ f
  let l := cells σ g
  have mk : ρ = k ∘ₘ τ := by
    have h := cells.mixture (η := ρ) hf.measurable
    rwa [hf.map_eq] at h
  have ml : σ = l ∘ₘ τ := by
    have h := cells.mixture (η := σ) hg.measurable
    rwa [hg.map_eq] at h
  refine ⟨(k ×ₖ l) ∘ₘ τ,inferInstance,⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · ext s hs
    refine Eq.trans ?_ (congrArg (fun m => m s) mk.symm)
    change _ = (k ∘ₘ τ) s
    rw [Measure.map_apply measurable_fst hs,Measure.bind_apply (measurable_fst hs)
      (Kernel.aemeasurable _),Measure.bind_apply hs (Kernel.aemeasurable _)]
    apply lintegral_congr
    intro z
    rw [Kernel.prod_apply,← Measure.map_apply measurable_fst hs]
    simp
  · ext s hs
    refine Eq.trans ?_ (congrArg (fun m => m s) ml.symm)
    change _ = (l ∘ₘ τ) s
    rw [Measure.map_apply measurable_snd hs,Measure.bind_apply (measurable_snd hs)
      (Kernel.aemeasurable _),Measure.bind_apply hs (Kernel.aemeasurable _)]
    apply lintegral_congr
    intro z
    rw [Kernel.prod_apply,← Measure.map_apply measurable_snd hs]
    simp
  · have rk := cells.read (η := ρ) hf.measurable
    have rl := cells.read (η := σ) hg.measurable
    rw [hf.map_eq] at rk
    rw [hg.map_eq] at rl
    letI := upgradeStandardBorel Z
    have me : MeasurableSet {w : X × Y | f w.1 = g w.2} :=
      (hf.measurable.comp measurable_fst).stronglyMeasurable.measurableSet_eq_fun
        (hg.measurable.comp measurable_snd).stronglyMeasurable
    rw [Measure.comp_eq_comp_const_apply]
    apply Kernel.ae_comp_of_ae_ae me
    change ∀ᵐ z ∂τ, ∀ᵐ w ∂(k ×ₖ l) z, f w.1 = g w.2
    filter_upwards [rk,rl] with z hx hy
    rw [Kernel.prod_apply]
    apply (Measure.ae_prod_iff_ae_ae me).mpr
    filter_upwards [hx] with x ex
    filter_upwards [hy] with y ey
    exact ex.trans ey.symm
end Glue

variable {I J K Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace K] [MeasurableSpace Ω]
  {ρ : Measure (I → K)} {σ : Measure (J → K)} {η : I → Measure K} {θ : J → Measure K}
  {ν : Measure Ω} {τ : Measure K} {p : Ω → I → K}
  {z : Ω → K} {i : I} {j : J}

/-- A line on the marked cell that splits off the partner l. -/
def slotSplit (ρ : Measure (I → K)) (τ : Measure K) (i : I) (l : Others i) : Set (Lp ℂ 2 τ) :=
  splitLines ρ (fun y => y i) (others i) cellValue l

omit [Fintype I] in
theorem lift_slotSplit (hp : MeasurePreserving p ν ρ) (hz : ∀ᵐ ω ∂ν, z ω = p ω i)
    (l : Others i) :
    slotSplit ρ τ i l ⊆ splitLines ν z (others i ∘ p) cellValue l := by
  rintro v ⟨mv,uv,a,b,ma,ua,mb,ub,ib,e⟩
  refine ⟨mv,uv,a,b,ma,ua,mb,ub,ib,?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae e,hz] with ω hω eω
  simp only [Function.comp_apply,eω] at hω ⊢
  exact hω

variable [StandardBorelSpace K]
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
  [∀ i, IsProbabilityMeasure (η i)] [∀ j, IsProbabilityMeasure (θ j)]

theorem grouped_on_laws (ki : 3 ≤ Fintype.card I) (kj : 3 ≤ Fintype.card J)
    (hm : MeasurePreserving (fun y => y i) ρ τ) (hn : MeasurePreserving (fun y => y j) σ τ)
    (pr : ∀ t : Finset I, t ≠ univ →
      ρ.map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => η i.val))
    (ps : ∀ t : Finset J, t ≠ univ →
      σ.map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => θ i.val))
    (sp : ∀ l : Others i, ∀ t : Others j, ∀ v,
      slotActive ρ τ i (slotActive σ τ j v) ∈ lineSpan
        (slotSplit ρ τ i l ∩ slotSplit σ τ j t)) :
    GroupedCommon (Set.range fun v => slotActive ρ τ i (slotActive σ τ j v))
      (slotExact ρ τ i) (slotExact σ τ j) := by
  obtain ⟨μ,hμ,hp,hq,eq⟩ := glued_laws hm hn
  apply grouped_active_on_tuples ki kj hp hq (hm.comp hp) (ae_of_all _ fun _ => rfl) eq hm hn pr ps
  intro l t v
  exact Submodule.orthogonal_orthogonal_monotone
    (Submodule.span_mono (Set.inter_subset_inter
      (lift_slotSplit hp (ae_of_all _ fun _ => rfl) l) (lift_slotSplit hq eq t))) (sp l t v)

end Dynamics.JointRotation.Join
