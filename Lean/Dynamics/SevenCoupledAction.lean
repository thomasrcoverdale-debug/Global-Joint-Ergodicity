import Dynamics.SevenCommonEnumeration
import Dynamics.SevenPinAction
import Dynamics.SevenCouple
import Dynamics.SevenLiftEdge
import Dynamics.SevenSyncJoint

/-! # The two independent pairs and the translation on a positive event

Both product laws are proved before restriction. Transfer the matched
action on the normalized event to an implication under the original law. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles.GroupField
open Dynamics.Joint.Strip Dynamics.Joint.Strip.Labels
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2200

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q] [MeasurableSpace Y]
    [Fintype I] {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ]
    {L : N → Y → ℂ} {D : N → Set U} {E : N → I → U → Set Q}
    {A : Set Q} {pos : 0 < ρ A} (b : GroupField ν ρ κ L D E A pos)
    {J H Z : Type} [MetricSpace H] [AddCommGroup Z] [AddAction Z H] [Nonempty H]
    [IsIsometricVAdd Z H] {S : Set (Set (N × U))} [Countable S] {P : S → Set Q}
    [Nonempty I] (part : ProfilePartition ν ρ D E S P)
    (name : U → Option N → H)
    {ξ : Kernel Q (I → Y)} [IsMarkovKernel ξ] {e : I → Q → U} {K : I → Kernel U Q}
    {π : Kernel Q Q} {W : I → N → Set Q} [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [Countable N] [StandardBorelSpace U] [StandardBorelSpace Q]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsMarkovKernel π]
    (h : FixedBase ν ρ κ ξ e K π L D W E)

include h part in
omit [MetricSpace H] [MeasurableSpace H] [Nonempty I] [Nonempty H] [IsIsometricVAdd Z H] [BorelSpace H] [SecondCountableTopology H] in
theorem along (i j : I) (p : Q → Z)
    (hits : ∀ᵐ z ∂ρ ⊗ₘ π, z.1 ∈ A → ∀ n, eligible ρ D E A (e i z.2) n →
      Function.uncurry name (target ρ ξ e L D E A i j (z.2,n)) = p z.1 +ᵥ name (e i z.2) n) :
    ∀ᵐ z ∂ρ ⊗ₘ π, z.1 ∈ A →
      Carries (b.names name (e i z.2)) (b.names name (e j z.2)) (p z.1) := by
  have full (k : I) : ∀ᵐ z ∂ρ ⊗ₘ π, e k z.2 ∈ b.core := by
    have eq : MeasurePreserving (fun z : Q × Q => (e k z.2,z.1)) (ρ ⊗ₘ π) (ν.prod ρ) :=
      ⟨((h.meas k).comp measurable_snd).prodMk measurable_fst,h.local_global_law k⟩
    have fst : MeasurePreserving Prod.fst (ν.prod ρ) ν := ⟨measurable_fst,Measure.fst_prod⟩
    exact (fst.comp eq).quasiMeasurePreserving.ae b.full
  filter_upwards [full i,full j,h.matching_joint part A,hits] with z hi hj hr he hz
  let r := hr hz
  refine b.carries name hi hj (r.system i) (r.system j) (r.matching pos i j) ?_
  intro l
  have hc := he hz l.val l.property
  rw [r.target_eq i j l] at hc
  exact hc

variable [Fintype J] (i : J) (T : J → ℤ → U → U) (shift : J → ℤ →+ Z)
    (v : J → Option (N × S)) (inc : ∀ j, A ≤ᵐ[ρ] commonDomain N P (v j))

include h in
theorem independent (ha : MeasurableSet A) (hm : ∀ n, Measurable (fun t => name t n))
    (carr : ∀ᵐ u ∂ν, ∀ j n, Carries (b.names name u) (b.names name (T j n u)) (shift j n))
    (R : J → Equiv.Perm U) (pres : ∀ j, JointRotation.Pres ν (R j))
    (ident : ∀ j n, T j n = ⇑((R j)^n)) (co : ∀ j k, Commute (R j) (R k))
    (coord : ∃ f : H → ℝ, Continuous f ∧ ∀ᵐ u ∂ν,
      (∀ l : Fibre ρ D E A u, 0 < f (name u l.val)) ∧
        Summable (fun l : Fibre ρ D E A u => (f (name u l.val)) ^ 2))
    (r s : I) (ne : r ≠ s) (p : Q → Z)
    (mp : ∀ (c : H) (k : Z), Measurable (fun q => dist (p q +ᵥ c) (k +ᵥ c)))
    (hits : ∀ᵐ z ∂ρ ⊗ₘ π, z.1 ∈ A → ∀ n, eligible ρ D E A (e r z.2) n →
      Function.uncurry name (target ρ ξ e L D E A r s (z.2,n)) = p z.1 +ᵥ name (e r z.2) n) :
    Single.Independent ν (b.setting part name i T shift v inc) := by
  let d := b.setting part name i T shift v inc
  haveI : SecondCountableTopology d.H := inferInstanceAs (SecondCountableTopology H)
  obtain ⟨a,sur,near,meas⟩ := b.enumeration part name i T shift v inc h ha hm
  obtain ⟨xy,xb⟩ := h.coupling r s ne
  refine Single.Independent.of_shift d carr R pres ident co ?_
    (fun z : Q × Q => e r z.2) (fun z => e s z.2) ((h.meas r).comp measurable_snd)
    ((h.meas s).comp measurable_snd) xy Prod.fst measurable_fst xb (b.names name)
    (fun z => p z.1) (fun c k => (mp c k).comp measurable_fst) ha pos
    (b.along part name h r s p hits) a sur near meas
  obtain ⟨f,hf,hc⟩ := coord
  exact hc.mono fun u hu => ⟨f,hf,b.summability name f hu.1 hu.2⟩

end Dynamics.JointRotation.Join.Profiles.GroupField
