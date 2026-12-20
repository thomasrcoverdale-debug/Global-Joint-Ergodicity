import Dynamics.PlusRead
import Dynamics.SixthTransportLocal
import Dynamics.FifthCoded

/-! # Conditioning a local slot after the common global label

The conditioning fields are only coded modulo null sets. On almost every
global fibre, the subsequent conditional distributions agree with the
ordinary cell kernel for the original slot code. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Saturation Saturation.Inverse.Ordered
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1450

namespace Grid
variable {Y : Type} {H G : MeasurableSpace Y} [r : MeasurableSpace Y]
  [StandardBorelSpace Y] [Nonempty Y] {η : Measure Y} [IsProbabilityMeasure η]
  {b u : Y → ℕ → Bool}

theorem pair_cells_eq (hb : FactorCode η G b) (hu : FactorCode η H u) :
    ∀ᵐ y ∂η, cells η (fun x => (b x,u x)) (b y,u y) = condExpKernel η (G ⊔ H) y := by
  let d := fun x => (b x,u x)
  have sub := sup_le hb.le hu.le
  have small : Measurable[G ⊔ H] d :=
    (hb.measurable.mono le_sup_left le_rfl).prodMk (hu.measurable.mono le_sup_right le_rfl)
  have hd : Measurable d := small.mono sub le_rfl
  have test (s : Set Y) (hs : MeasurableSet s) :
      ∀ᵐ y ∂η, cells η d (d y) s = condExpKernel η (G ⊔ H) y s := by
    let f := s.indicator (fun _ => (1:ℝ))
    have hf : Integrable f η := (integrable_const _).indicator hs
    have e : η[f | MeasurableSpace.comap d inferInstance] =ᵐ[η] η[f|G ⊔ H] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq (μ := η) sub hf
        (fun _ _ _ => integrable_condExp.integrableOn) ?_
        ((stronglyMeasurable_condExp.mono small.comap_le).aestronglyMeasurable)
      intro t ht _
      obtain ⟨C,hC,he⟩ := hb.pair_event hu ht
      have eq : t =ᵐ[η] d ⁻¹' C := he.mono fun _ h => propext h
      have h' : MeasurableSet[MeasurableSpace.comap d inferInstance] (d ⁻¹' C) :=
        ⟨_,hC,rfl⟩
      rw [setIntegral_congr_set eq, setIntegral_condExp hd.comap_le hf h',
        setIntegral_congr_set eq]
    filter_upwards [condDistrib_ae_eq_condExp (μ := η) hd measurable_id hs,e,
      condExpKernel_ae_eq_condExp (μ := η) sub hs] with y h k h'
    rw [condDistrib] at h
    exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (h.trans (k.trans h'.symm))
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Y)
  have alg : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have gen : MeasurableSpace.generateFrom C = r :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have hc : C.Countable := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  haveI : Countable C := hc.to_subtype
  have measurable (s : C) : MeasurableSet s.val := by
    rw [← gen]
    exact MeasurableSpace.measurableSet_generateFrom s.property
  have piC : IsPiSystem C := fun _ hs _ ht _ => alg.inter_mem hs ht
  filter_upwards [ae_all_iff.mpr (fun s : C => test _ (measurable s))] with y hy
  exact Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ)
    gen.symm piC (Set.iUnion_const _) (fun _ => alg.univ_mem) (fun _ => measure_ne_top _ _)
    (fun s hs => hy ⟨s,hs⟩)

theorem unique_cells (mu : Measurable u) (K : Kernel (ℕ → Bool) Y) [IsMarkovKernel K]
    (mix : η = K ∘ₘ η.map u) (read : ∀ᵐ t ∂η.map u, ∀ᵐ y ∂K t, u y = t) :
    ∀ᵐ y ∂η, K (u y) = cells η u (u y) := by
  haveI := isProbabilityMeasure_map (μ := η) mu.aemeasurable
  have graph : η.map u ⊗ₘ K = η.map (fun y => (u y,y)) := by
    have h : ∀ᵐ z ∂η.map u ⊗ₘ K, u z.2 = z.1 := by
      letI := upgradeStandardBorel (ℕ → Bool)
      apply (Measure.ae_compProd_iff _).mpr read
      exact (mu.comp measurable_snd).stronglyMeasurable.measurableSet_eq_fun
        measurable_fst.stronglyMeasurable
    have eq : η = (η.map u ⊗ₘ K).map Prod.snd := mix.trans (Measure.snd_compProd _ _).symm
    have m : Measurable (fun y => (u y,y)) := mu.prodMk measurable_id
    conv_rhs => rw [eq,Measure.map_map m measurable_snd]
    apply Eq.trans Measure.map_id.symm
    exact Measure.map_congr (h.mono fun _ he => Prod.ext he.symm rfl)
  have eq := Kernel.ae_eq_of_compProd_eq (graph.trans (cells.graph mu))
  exact ae_of_ae_map mu.aemeasurable eq

theorem inside_cells (hb : FactorCode η G b) (hu : FactorCode η H u) :
    ∀ᵐ z ∂η, ∀ᵐ y ∂condExpKernel η G z, condExpKernel η (G ⊔ H) y =
      cells (condExpKernel η G z) u (u y) := by
  have sub := sup_le hb.le hu.le
  have mu := hu.measurable.mono hu.le le_rfl
  have read := Axis.keep_code sub (hu.measurable.mono le_sup_right le_rfl)
    (ae_of_all η fun _ => trivial)
  filter_upwards [disintegrate_below η le_sup_left sub,
    Axis.keep_code hb.le hb.measurable ((pair_cells_eq hb hu).and read)] with z hz inside
  let K := (cells η (fun x => (b x,u x))).comap (Prod.mk (b z)) measurable_prodMk_left
  haveI : IsMarkovKernel K := by unfold K; infer_instance
  have eq : ∀ᵐ y ∂condExpKernel η G z, K (u y) = condExpKernel η (G ⊔ H) y := by
    filter_upwards [inside] with y hy
    unfold K
    rw [Kernel.comap_apply,← hy.1]
    exact hy.2.1
  have mix := mixture_code (κ := K) mu hz eq
  have rr : ∀ᵐ t ∂(condExpKernel η G z).map u, ∀ᵐ y ∂K t, u y = t := by
    apply lift_ae_on_code mu
    filter_upwards [inside,eq] with y hy he
    rw [he]
    exact hy.2.2.mono fun _ h => h.1
  filter_upwards [eq,unique_cells mu K mix rr] with y h h'
  exact h.symm.trans h' 

end Grid
end Dynamics.JointRotation.Join
