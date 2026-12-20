import Dynamics.SevenLiftCountMove
import Dynamics.SevenOpAverage
import Mathlib.Probability.Kernel.Disintegration.Unique

/-! # A measurable family of transitions for all globals
Conditional disintegration of a kernel supplies simultaneous measurability.
At each global with the given source marginal, this agrees with the
individual construction almost everywhere on the counted source law. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Counted
open Dynamics.JointRotation.Join Dynamics.Joint.Support
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2000

variable {U N Ω B : Type} [MeasurableSpace U] [MeasurableSpace N] [MeasurableSpace Ω]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace U] [MeasurableSpace B]
  {ν : Measure U} (π : Kernel B Ω) [IsMarkovKernel π] {x y : Ω → U}
  {Y X : Ω × N → U × N}

def givenAt (_mx : Measurable x) : Kernel (B × U) Ω :=
  (π.map (fun w => (x w,w))).condKernel

instance givenAt.markov {mx : Measurable x} : IsMarkovKernel (givenAt π mx) := by
  unfold givenAt
  infer_instance

theorem givenAt_cells (b : B) (mx : Measurable x) :
    ∀ᵐ u ∂(π b).map x, givenAt π mx (b,u) = cells (π b) x u := by
  let f : Ω → U × Ω := fun w => (x w,w)
  have mf : Measurable f := mx.prodMk measurable_id
  have h := Kernel.condKernel_apply_eq_condKernel (π.map f) b
  haveI : IsProbabilityMeasure ((π b).map f) := isProbabilityMeasure_map mf.aemeasurable
  have eq : Kernel.fst (π.map f) b = (π b).map x := by
    rw [Kernel.fst_apply,Kernel.map_apply _ mf,Measure.map_map measurable_fst mf]
    rfl
  have same {m n : Measure (U × Ω)} [IsFiniteMeasure m] [IsFiniteMeasure n]
      (e : m = n) : m.condKernel = n.condKernel := by subst n; rfl
  rw [eq,same (Kernel.map_apply π mf b)] at h
  exact h

def globalDraw (mx : Measurable x) (N : Type) [MeasurableSpace N] :
    Kernel (B × U × N) (Ω × N) :=
  Kernel.prod ((givenAt π mx).comap (fun z : B × U × N => (z.1,z.2.1))
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (Kernel.deterministic (fun z : B × U × N => z.2.2) (measurable_snd.comp measurable_snd))

instance globalDraw.markov {mx : Measurable x} : IsMarkovKernel (globalDraw π mx N) := by
  unfold globalDraw
  infer_instance

def globalMove (mx : Measurable x) (_mY : Measurable Y) : Kernel (B × U × N) (U × N) :=
  (globalDraw π mx N).map Y

instance globalMove.markov {mx : Measurable x} {mY : Measurable Y} :
    IsMarkovKernel (globalMove π mx mY) := Kernel.IsMarkovKernel.map _ mY

theorem globalMove_apply (mx : Measurable x) (mY : Measurable Y) (b : B) (z : U × N) :
    globalMove π mx mY (b,z) = (givenAt π mx (b,z.1)).map (fun w => Y (w,z.2)) := by
  rw [globalMove,Kernel.map_apply _ mY,globalDraw,Kernel.prod_apply,Kernel.comap_apply,
    Kernel.deterministic_apply,Measure.prod_dirac,Measure.map_map mY measurable_prodMk_right]
  rfl

theorem globalMove_eq (D : N → Set U) (mx : Measurable x) (mY : Measurable Y)
    (b : B) (hx : MeasurePreserving x (π b) ν) :
    atGlobal (globalMove π mx mY) b =ᵐ[law ν D] move (π b) x mY := by
  have eq := givenAt_cells π b mx
  rw [hx.map_eq] at eq
  apply ae_restrict_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae eq] with z hz
  rw [atGlobal,Kernel.comap_apply,globalMove_apply,move_apply,hz]

variable [Countable N] [MeasurableSingletonClass N] {D : N → Set U}

theorem global_reverse (md : ∀ n, MeasurableSet (D n))
    (mx : Measurable x) (my : Measurable y) (mY : Measurable Y) (mX : Measurable X)
    (b : B) (hx : MeasurePreserving x (π b) ν) (hy : MeasurePreserving y (π b) ν)
    (eq : ∀ᵐ w ∂π b, ∃ e : Fibre D (x w) ≃ Fibre D (y w),
      ∀ i, Y (w,i.val) = lab D (y w) (e i) ∧ X (w,(e i).val) = lab D (x w) i) :
    (law ν D ⊗ₘ atGlobal (globalMove π mx mY) b).map Prod.swap =
      law ν D ⊗ₘ atGlobal (globalMove π my mX) b := by
  rw [Measure.compProd_congr (globalMove_eq π D mx mY b hx),
    Measure.compProd_congr (globalMove_eq π D my mX b hy)]
  exact reverse md hx hy mY mX eq

end Dynamics.Joint.Strip.Labels.Counted
