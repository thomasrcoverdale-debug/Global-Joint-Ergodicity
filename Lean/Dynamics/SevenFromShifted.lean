import Dynamics.SevenCondition
import Dynamics.SevenRealized
import Dynamics.SevenUnitary

/-! # From counted unitary transports to one simultaneous additive action

It suffices to use one oriented pair to compare representatives.
The local labels themselves still carry all the time generators. -/
open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Dynamics.Joint.Strip.Labels Dynamics.Joint.Support
open scoped Dynamics.JointRotation.Plane.Strong
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 220000

variable {U Q Y I N Γ : Type} [MeasurableSpace U] [MeasurableSpace Q] [MeasurableSpace Y]
    [Fintype I] [AddCommGroup Γ] {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
    {ξ : Kernel Q (I → Y)} {e : I → Q → U} {π : Kernel Q Q} {L : N → Y → ℂ}
    {D : N → Set U} {E : N → I → U → Set Q} {A : Set Q}
    {P : Γ → U → U} {T : Γ → Y ≃ᵐ Y}
    [Countable N] [MeasurableSpace (Option N)] [MeasurableSingletonClass (Option N)]
    [StandardBorelSpace U] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] [IsMarkovKernel π]

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

theorem realize [MeasurableSpace (Counted.Space ν (domains ρ D E A))]
    [BorelSpace (Counted.Space ν (domains ρ D E A))]
    (ha : MeasurableSet A) (k : {ij : I × I // ij.1 ≠ ij.2})
    (hs : Counted.Shifted ν (domains ρ D E A) (ProbabilityTheory.cond ρ A) π
      (fun i : {ij : I × I // ij.1 ≠ ij.2} => e i.val.1)
      (fun i => target ρ ξ e L D E A i.val.1 i.val.2)
      (fun g => timeLabel ρ κ L D E A (P g) (T g))) :
    Realized ν ρ κ ξ e π L D E A P T := by
  obtain ⟨w,Uop,V,mw,mu,cu,cv,v0,va,⟨f,hf,hc⟩,edge,act⟩ := hs
  obtain ⟨Z,instZ,actZ,isoZ,shift,p,sh,pp⟩ := commuting_action Uop V cu cv v0 va
  refine Realized.mk (fun t n => w (t,n))
    (fun n => mw.comp (measurable_id.prodMk measurable_const)) shift ?_
    ⟨f,hf,?_⟩ k.val.1 k.val.2 k.property (p k) ?_ ?_
  · filter_upwards [act] with t ht n hn g
    rw [sh]
    exact ht n hn g
  · exact hc.mono fun _ ht => ⟨ht.1,ht.2.1⟩
  · intro c j
    simp_rw [pp]
    exact (Plane.Strong.apply_continuous.measurable.comp
      ((mu k).prodMk (measurable_const (a := c)))).dist measurable_const
  · filter_upwards [on_event ha edge] with z hz hz' n hn
    rw [pp]
    exact hz hz' k n hn

end Dynamics.JointRotation.Join.Profiles
