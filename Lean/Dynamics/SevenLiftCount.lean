import Dynamics.SixthIsolateEnd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Measure.Count

/-! # Counting measurable families of local labels
The ambient product lets a transition be extended arbitrarily away
from active indices. The measure of those extra states vanishes.
The row formula uses the actual dependent list of active indices. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Counted

variable {U N : Type} [MeasurableSpace U] [MeasurableSpace N]
  [Countable N] [MeasurableSingletonClass N] {D : N → Set U}

def active (D : N → Set U) : Set (U × N) := {z | z.1 ∈ D z.2}

def law (ν : Measure U) (D : N → Set U) : Measure (U × N) :=
  (ν.prod Measure.count).restrict (active D)

instance law.sigmaFinite (ν : Measure U) [SigmaFinite ν] (D : N → Set U) :
    SigmaFinite (law ν D) := by unfold law; infer_instance

theorem measurable_active (md : ∀ n, MeasurableSet (D n)) :
    MeasurableSet (active D) := by
  have eq : active D = ⋃ n, D n ×ˢ ({n} : Set N) := by
    ext ⟨u,n⟩
    simp [active]
  rw [eq]
  exact MeasurableSet.iUnion fun n => (md n).prod (measurableSet_singleton _)

theorem supported (ν : Measure U) (md : ∀ n, MeasurableSet (D n)) :
    ∀ᵐ z ∂law ν D, z.1 ∈ D z.2 :=
  ae_restrict_mem (measurable_active md)

def kernel (md : ∀ n, MeasurableSet (D n)) : Kernel U (U × N) :=
  (Kernel.prod Kernel.id (Kernel.const U Measure.count)).restrict (measurable_active md)

theorem kernel_apply (md : ∀ n, MeasurableSet (D n)) (u : U)
    {s : Set (U × N)} (hs : MeasurableSet s) :
    kernel md u s = Measure.count (Prod.mk u ⁻¹' (s ∩ active D)) := by
  rw [kernel,Kernel.restrict_apply' _ _ _ hs,
    Kernel.id_prod_apply' _ _ (hs.inter (measurable_active md)),Kernel.const_apply]

theorem mixture (ν : Measure U) (md : ∀ n, MeasurableSet (D n)) :
    kernel md ∘ₘ ν = law ν D := by
  ext s hs
  rw [Measure.bind_apply hs (kernel md).aemeasurable,law,Measure.restrict_apply hs,
    Measure.prod_apply (hs.inter (measurable_active md))]
  exact lintegral_congr fun u => kernel_apply md u hs

abbrev Fibre (D : N → Set U) (u : U) := {n : N // u ∈ D n}
abbrev lab (D : N → Set U) (u : U) (n : Fibre D u) : U × N := (u,n.val)

theorem row (md : ∀ n, MeasurableSet (D n)) (u : U) :
    kernel md u = Measure.sum (fun i => Measure.dirac (lab D u i)) := by
  ext s hs
  have hm := measurable_prodMk_left (x := u) (hs.inter (measurable_active md))
  rw [kernel_apply md u hs,Measure.count,Measure.sum_apply _ hm,Measure.sum_apply _ hs]
  let F := fun n : N => Measure.dirac (u,n) s
  change _ = ∑' n : {n : N | u ∈ D n}, F n
  rw [tsum_subtype {n : N | u ∈ D n} F]
  apply tsum_congr
  intro n
  by_cases h : u ∈ D n <;> by_cases hn : (u,n) ∈ s <;> simp [F,Measure.dirac_apply' _ hm,Measure.dirac_apply' _ hs,active,h,hn,Set.indicator]

end Dynamics.Joint.Strip.Labels.Counted
