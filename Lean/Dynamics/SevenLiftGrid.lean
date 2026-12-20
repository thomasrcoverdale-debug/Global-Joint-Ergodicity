import Dynamics.SevenGridTarget

/-! # Counted reindexing of a measured grid
Only the individual horizontal row laws and the almost sure
bijection intertwining the two paths are used in this identity.
The two vertical draws can be analysed separately. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles.FixedBase
open Dynamics.Joint.Strip.Labels Dynamics.Joint.Support
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 2400

variable {U Q Y I N Ω : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [MeasurableSpace Ω] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q} [IsMarkovKernel ξ]
  [Countable N] [MeasurableSpace (Option N)] [MeasurableSingletonClass (Option N)]
  [StandardBorelSpace U] [StandardBorelSpace Q] [Nonempty Q]
  [IsProbabilityMeasure ρ] [IsMarkovKernel π]
  (h : FixedBase ν ρ κ ξ e K π L D W E) (ha : MeasurableSet A)

theorem step_grid {γ : Measure Ω} {b : Q} (p q : I → Ω → Q)
    (hb : ∀ i, MeasurePreserving (e i) (π b) ν)
    (hp : ∀ i, MeasurePreserving (p i) γ (π b)) (mq : ∀ i, Measurable (q i))
    (grid : ∀ᵐ ω ∂γ, ReindexGrid ρ ξ e L D E A (fun i => p i ω) (fun i => q i ω))
    (a s d j : I) :
    Counted.law ν (domains ρ D E A) ⊗ₘ atGlobal (h.step ha s j) b =
      (Counted.law γ (Counted.pull (domains ρ D E A) (e s ∘ p a))).map
        (fun w => (target ρ ξ e L D E A a d (q s w.1,w.2),
          target ρ ξ e L D E A a d (q j w.1,(target ρ ξ e L D E A s j (p a w.1,w.2)).2))) := by
  have md : ∀ n, MeasurableSet (domains ρ D E A n) := eligible_measurable h.sets h.dom ha
  have base := (Counted.source_pres (D := Counted.pull (domains ρ D E A) (e s))
    (fun n => h.meas s (md n)) (hp d)).map_eq
  have mp : Measurable (fun z : Q × Option N =>
      (Counted.source (e s) z,target ρ ξ e L D E A s j z)) :=
    (Counted.source_meas (h.meas s)).prodMk (h.target_meas ha s j)
  rw [h.step_pair ha s j (hb s),← base,
    Measure.map_map mp (Counted.source_meas (hp d).measurable)]
  symm
  refine Counted.reindex (D := domains ρ D E A) (x := e s ∘ p a) (y := e s ∘ p d)
    md ((h.meas s).comp (hp a).measurable) ((h.meas s).comp (hp d).measurable)
    ?_ (mp.comp (Counted.source_meas (hp d).measurable)) ?_
  · have mh := (h.target_meas ha s j).comp (Counted.source_meas (hp a).measurable)
    exact ((h.target_meas ha a d).comp (Counted.source_meas (mq s))).prodMk
      ((h.target_meas ha a d).comp (((mq j).comp measurable_fst).prodMk mh.snd))
  · filter_upwards [grid] with ω hω
    obtain ⟨f,hf⟩ := hω a s d j
    exact ⟨f,fun n => Prod.ext (hf n).1 (hf n).2⟩

end Dynamics.JointRotation.Join.Profiles.FixedBase
