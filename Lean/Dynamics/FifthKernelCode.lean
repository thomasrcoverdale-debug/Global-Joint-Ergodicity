import Dynamics.FifthKernelExtension
import Dynamics.FourthCoding
import Dynamics.FourthCondition

/-! # The marked square over a countable code for the actual parameter
A countable code only recovers the parameter field up to null events.
Identify its fibre measures by testing on a countable generating algebra. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Ordered Saturation.Inverse.Ordered
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

namespace FactorCode
variable {Y : Type} {H : MeasurableSpace Y} [r : MeasurableSpace Y]
  [StandardBorelSpace Y] [Nonempty Y] {η : Measure Y} [IsProbabilityMeasure η]
  {d : Y → ℕ → Bool}

theorem cells_eq (a : FactorCode η H d) :
    ∀ᵐ y ∂η, cells η d (d y) = condExpKernel η H y := by
  have hd : Measurable d := a.measurable.mono a.le le_rfl
  have test (s : Set Y) (hs : MeasurableSet s) :
      ∀ᵐ y ∂η, cells η d (d y) s = condExpKernel η H y s := by
    have e := a.condExp (f := s.indicator (1 : Y → ℝ))
      ((integrable_const (1:ℝ)).indicator hs)
    filter_upwards [condDistrib_ae_eq_condExp (μ := η) hd measurable_id hs,e,
      condExpKernel_ae_eq_condExp (μ := η) a.le hs] with y h k h'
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

/-- Transfer a conull property of conditional laws without assuming
a measurability theorem about the property itself. -/
theorem on_cells (a : FactorCode η H d) {P : Measure Y → Prop}
    (h : ∀ᵐ y ∂η, P (condExpKernel η H y)) :
    ∀ᵐ u ∂η.map d, P (cells η d u) := by
  have hd : Measurable d := a.measurable.mono a.le le_rfl
  have g : ∀ᵐ y ∂η, P (cells η d (d y)) := by
    filter_upwards [a.cells_eq,h] with y e k
    rw [e]
    exact k
  have g' : ∀ᵐ y ∂cells η d ∘ₘ η.map d, P (cells η d (d y)) :=
    by rw [← cells.mixture (η := η) hd]; exact g
  filter_upwards [Measure.ae_ae_of_ae_comp g',cells.read (η := η) hd] with u hu r
  obtain ⟨y,hy,he⟩ := (hu.and r).exists
  rw [← he]
  exact hy
end FactorCode

namespace Obstruction
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  {f : Slots ι → Model U o.R → ℂ}
  (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout)

theorem Marked.coded_square [Nonempty (B.val.base.L 0).X] (h : o.Marked o.index f)
    (gen : A.gen = modelTime U o.R o.index)
    {d : (B.val.base.L 0).X → ℕ → Bool}
    (a : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d) :
    ∀ᵐ u ∂(B.val.base.L 0).μ.map d,
      let κ := cells (B.val.base.L 0).μ d u
      ∀ᵐ z ∂κ.prod κ, Tendsto (fun N : ℕ => Dynamics.Joint.Strip.square
        (fun n w => f o.i (A.originalZero B (A.timeZero B n w))) N z) atTop (𝓝 0) := by
  let P := fun κ : Measure (B.val.base.L 0).X => ∀ᵐ z ∂κ.prod κ,
    Tendsto (fun N : ℕ => Dynamics.Joint.Strip.square
      (fun n w => f o.i (A.originalZero B (A.timeZero B n w))) N z) atTop (𝓝 0)
  exact a.on_cells (P := P) (h.extension_square A B gen)
end Obstruction
end Dynamics.JointRotation.Join
