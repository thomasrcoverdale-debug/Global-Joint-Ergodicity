import Dynamics.FourthLimit
import Dynamics.FourthLift

/-!
# Conditional laws on the selected path

A single selection supplies the original rotation data and the lifted
laws on the countable inverse limit. On each regular fibre the projections
of the lifted entries have product law on every proper subfamily.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section

namespace Dynamics.JointRotation.Join

open Plane.Stationary
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

section Conditional

variable {I K Y : Type} [Fintype I] [MeasurableSpace K] [MeasurableSpace Y]

/-- A regular conditional fibre on the lifted system. The proper product
assertion applies to the original coordinates read from the path. -/
structure ProjectedFibre (d : K → ℕ → Bool) (f : I → K → ℂ) (x : Y → K)
    (κ : Kernel (ℕ → Bool) K) [IsMarkovKernel κ]
    (ξ : Kernel (I → ℕ → Bool) (I → K))
    (L : Kernel (ℕ → Bool) Y)
    (J : Kernel (I → ℕ → Bool) (I → Y)) [IsMarkovKernel J] (q : I → ℕ → Bool) : Prop where
  project : MeasurePreserving (fun y i => x (y i)) (J q) (ξ q)
  events : SlotEvents ⟨J q,inferInstance⟩ x
  marginal : ∀ i, MeasurePreserving (fun y => y i) (J q) (L (q i))
  cell : ∀ i, MeasurePreserving x (L (q i)) (κ (q i))
  read : ∀ᵐ y ∂J q, rotationTuple (d ∘ x) y = q
  centred : ∀ i, (∫ y, f i (x y) ∂L (q i)) = 0
  proper : ∀ t : Finset I, t ≠ univ →
    (J q).map (fun y => fun i : t => x (y i.val)) = Measure.pi (fun i : t => κ (q i.val))
  tensor : (∫ y, ∏ i, f i (x (y i)) ∂J q) = ∫ z, ∏ i, f i (z i) ∂ξ q

/-- Compatible disintegrations with exactly the same local and joint
parameter measures before and after lifting. -/
structure RotationLift (k : ProbabilityMeasure (I → K)) (m : Measure K)
    (d : K → ℕ → Bool) (f : I → K → ℂ)
    (κ : Kernel (ℕ → Bool) K) [IsMarkovKernel κ]
    (ξ : Kernel (I → ℕ → Bool) (I → K))
    (γ : ProbabilityMeasure (I → Y)) (η : Measure Y) (x : Y → K)
    (L : Kernel (ℕ → Bool) Y) (J : Kernel (I → ℕ → Bool) (I → Y))
    [IsMarkovKernel J] : Prop where
  joint : γ.toMeasure.map (rotationTuple (d ∘ x)) = k.toMeasure.map (rotationTuple d)
  base : η.map (d ∘ x) = m.map d
  localGraph : GraphLaw η (d ∘ x) L
  fullGraph : GraphLaw γ.toMeasure (rotationTuple (d ∘ x)) J
  localLaw : η = L ∘ₘ m.map d
  fullLaw : γ.toMeasure = J ∘ₘ k.toMeasure.map (rotationTuple d)
  read : ∀ᵐ t ∂m.map d, ∀ᵐ y ∂L t, d (x y) = t
  regular : ∀ᵐ q ∂k.toMeasure.map (rotationTuple d), ProjectedFibre d f x κ ξ L J q
  signal : ∃ᶠ q in ae (k.toMeasure.map (rotationTuple d)),
    (∫ y, ∏ i, f i (x (y i)) ∂J q) ≠ 0

variable [StandardBorelSpace K] [Nonempty K] [StandardBorelSpace Y] [Nonempty Y]
  {m : Measure K} [IsProbabilityMeasure m] {η : Measure Y} [IsProbabilityMeasure η]
  {γ : ProbabilityMeasure (I → Y)} {k : ProbabilityMeasure (I → K)}
  {d : K → ℕ → Bool} {x : Y → K} {f : I → K → ℂ}
  {κ : Kernel (ℕ → Bool) K} [IsMarkovKernel κ]
  {ξ : Kernel (I → ℕ → Bool) (I → K)} [IsMarkovKernel ξ]

/-- Disintegrate an extension satisfying (T). The projected proper products,
centering and the tensor value all transfer at the same typical parameter. -/
theorem RotationData.disintegrated (R : RotationData k m d f κ ξ)
    (hf : ∀ i, Measurable (f i)) (hx : MeasurePreserving x η m) (hs : Sides η γ)
    (hy : MeasurePreserving (fun y i => x (y i)) γ.toMeasure k.toMeasure)
    (ht : SlotEvents γ x) :
    RotationLift k m d f κ ξ γ η x (cells η (d ∘ x))
      (cells γ.toMeasure (rotationTuple (d ∘ x))) := by
  let L := cells η (d ∘ x)
  let J := cells γ.toMeasure (rotationTuple (d ∘ x))
  obtain ⟨joint,base,fibres⟩ := R.lift hx hs hy ht
  have hd := R.measurable.comp hx.measurable
  have hp := rotationTuple.meas (I := I) hd
  have regular : ∀ᵐ q ∂k.toMeasure.map (rotationTuple d), ProjectedFibre d f x κ ξ L J q := by
    filter_upwards [fibres,R.regular] with q h h'
    obtain ⟨proj,events,slot⟩ := h
    obtain ⟨read,_,cent,prod⟩ := h'
    refine ⟨proj,events,fun i => (slot i).1,fun i => (slot i).2,
      proj.quasiMeasurePreserving.ae read,?_,?_,?_⟩
    · intro i
      have hi := (slot i).2
      have e := integral_map (μ := L (q i)) hi.measurable.aemeasurable (hf i).aestronglyMeasurable
      rw [hi.map_eq] at e
      exact e.symm.trans (cent i)
    · intro t ht'
      have mr : Measurable (fun z : I → K => fun i : t => z i.val) :=
        measurable_pi_lambda _ fun _ => measurable_pi_apply _
      have e := Measure.map_map (μ := J q) mr proj.measurable
      exact e.symm.trans ((congrArg (Measure.map (fun z : I → K => fun i : t => z i.val))
        proj.map_eq).trans (prod t ht'))
    · have hm : Measurable (fun z : I → K => ∏ i, f i (z i)) :=
        univ.measurable_prod fun i _ => (hf i).comp (measurable_pi_apply i)
      have e := integral_map (μ := J q) proj.measurable.aemeasurable hm.aestronglyMeasurable
      rw [proj.map_eq] at e
      exact e.symm
  refine ⟨joint,base,cells.graph hd,cells.graph hp,?_,?_,?_,regular,?_⟩
  · rw [← base]
    exact cells.mixture hd
  · rw [← joint]
    exact cells.mixture hp
  · rw [← base]
    exact cells.read hd
  · intro bad
    apply R.signal
    filter_upwards [regular,bad] with q hq hn
    exact fun h => hn (hq.tensor ▸ h)

end Conditional

namespace Obstruction
open Ordered Ordered.Regression
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
set_option maxHeartbeats 1350000

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  {o : Obstruction μ U ρ}

/-- One supporting law and one compatible tower, with conditional kernels
on the lifted path and the original system for the very same law. -/
theorem Reduced.path (h : o.Reduced) (hl : ∀ n, Law (ρ n))
    (he : ∀ j, Ergodic (U j) μ) (co : ∀ i j, Commute (U i) (U j)) :
    ∃ (θ : ProbabilityMeasure (Slots ι → Model U o.R))
      (ω : Tower.Path (Model U o.R) o.i)
      (η : ProbabilityMeasure (Tower.StatePath (Model U o.R) o.i))
      (γ : ProbabilityMeasure (o.s → Tower.StatePath (Model U o.R) o.i))
      (d : Model U o.R → ℕ → Bool) (κ : Kernel (ℕ → Bool) (Model U o.R))
      (ξ : Kernel (o.s → ℕ → Bool) (o.s → Model U o.R))
      (L : Kernel (ℕ → Bool) (Tower.StatePath (Model U o.R) o.i))
      (J : Kernel (o.s → ℕ → Bool) (o.s → Tower.StatePath (Model U o.R) o.i))
      (_ : IsMarkovKernel κ) (_ : IsMarkovKernel ξ) (_ : IsMarkovKernel L) (_ : IsMarkovKernel J),
      Occurs (fun n => twice (ρ n)) o.u o.graphs θ ∧
      tensorValue (fun j : o.s => sensor j.val) (keep o.s θ) ≠ 0 ∧
      Tower.LimitLift o.hu o.hc (shiftAction o.hb U) o.s θ ω η γ ∧
      RotationData (keep o.s θ) (μ.map (encode U o.hb)) d (fun j : o.s => sensor j.val) κ ξ ∧
      RotationLift (keep o.s θ) (μ.map (encode U o.hb)) d (fun j : o.s => sensor j.val)
        κ ξ γ η.toMeasure Tower.read L J := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
  haveI : Nonempty (Model U o.R) := Measure.nonempty_of_neZero (μ.map (encode U o.hb))
  haveI := Tower.state_standard (Model U o.R) o.i
  obtain ⟨d,κ,hκ,hp⟩ := h.prepare hl he co
  obtain ⟨θ,ω,η,γ,occ,nz,H⟩ := o.selection_limit hl co
  haveI := η.nonempty
  obtain ⟨ξ,hξ,R⟩ := hp θ occ nz
  have T := R.disintegrated (fun j => (sensor_cont j.val).measurable) H.read H.sides H.lift H.events
  exact ⟨θ,ω,η,γ,d,κ,ξ,_,_,hκ,hξ,cells.markov,cells.markov,occ,nz,H,R,T⟩

end Obstruction
end Dynamics.JointRotation.Join
