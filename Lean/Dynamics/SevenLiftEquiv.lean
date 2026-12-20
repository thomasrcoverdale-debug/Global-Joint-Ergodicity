import Dynamics.SevenLiftEdge

/-! # Equivariance of counted pair laws
A measure-preserving motion of the row law can carry different
permutations on the labels of each fibre. Intertwining the matched
targets implies equivariance of the full counted pair law. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Counted
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2400

variable {U Q N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace N] [MeasurableSingletonClass N] [Countable N]
  {D : N → Set U} {ρ ρ' : Measure Q} {x : Q → U}
  {Y : Q × N → U × N} {R : Q → Q} {σ : U × N → U × N}

theorem map_pair (md : ∀ n, MeasurableSet (D n)) (mx : Measurable x)
    (my : Measurable Y) (mr : MeasurePreserving R ρ ρ') (ms : Measurable σ)
    (hf : ∀ᵐ q ∂ρ, ∃ f : Fibre D (x q) ≃ Fibre D (x (R q)),
      ∀ n, σ (x q,n.val) = (x (R q),(f n).val))
    (hq : ∀ᵐ q ∂ρ, ∀ n, x q ∈ D n →
      Y (R q,(σ (x q,n)).2) = σ (Y (q,n))) :
    ((law ρ (pull D x)).map (fun z => (source x z,Y z))).map (Prod.map σ σ) =
      (law ρ' (pull D x)).map (fun z => (source x z,Y z)) := by
  have mp : Measurable (fun z => (source x z,Y z)) := (source_meas mx).prodMk my
  have ms' : Measurable (Prod.map σ σ) := (ms.comp measurable_fst).prodMk (ms.comp measurable_snd)
  have base := (source_pres (D := pull D x) (fun n => mx (md n)) mr).map_eq
  rw [Measure.map_map ms' mp,← base,Measure.map_map mp (source_meas mr.measurable)]
  refine reindex (D := D) (x := x) (y := x ∘ R) md mx (mx.comp mr.measurable)
    (ms'.comp mp) (mp.comp (source_meas mr.measurable)) ?_
  filter_upwards [hf,hq] with q he ht
  obtain ⟨f,hf⟩ := he
  refine ⟨f,fun n => Prod.ext (hf n) ?_⟩
  have e := ht n.val n.property
  rw [hf n] at e
  exact e.symm
end Dynamics.Joint.Strip.Labels.Counted

namespace Dynamics.JointRotation.Join.Profiles.FixedBase
open Dynamics.Joint.Strip.Labels Dynamics.Joint.Support
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2200

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q} [IsMarkovKernel ξ]
  [Countable N] [MeasurableSpace (Option N)] [MeasurableSingletonClass (Option N)]
  [StandardBorelSpace U] [StandardBorelSpace Q] [Nonempty Q]
  [IsProbabilityMeasure ρ] [IsMarkovKernel π]
  (h : FixedBase ν ρ κ ξ e K π L D W E) (ha : MeasurableSet A)

theorem step_equiv {b b' : Q} {R : Q → Q} {σ : U × Option N → U × Option N}
    (hb : ∀ i, MeasurePreserving (e i) (π b) ν)
    (hb' : ∀ i, MeasurePreserving (e i) (π b') ν)
    (mr : MeasurePreserving R (π b) (π b')) (ms : Measurable σ)
    (comm : ∀ᵐ q ∂π b,
      (∀ i, ∃ f : Fibre ρ D E A (e i q) ≃ Fibre ρ D E A (e i (R q)),
        ∀ n, σ (e i q,n.val) = (e i (R q),(f n).val)) ∧
      ∀ i j n, eligible ρ D E A (e i q) n →
        target ρ ξ e L D E A i j (R q,(σ (e i q,n)).2) = σ (target ρ ξ e L D E A i j (q,n)))
    (i j : I) :
    (Counted.law ν (domains ρ D E A) ⊗ₘ atGlobal (h.step ha i j) b).map (Prod.map σ σ) =
      Counted.law ν (domains ρ D E A) ⊗ₘ atGlobal (h.step ha i j) b' := by
  rw [h.step_pair ha i j (hb i),h.step_pair ha i j (hb' i)]
  exact Counted.map_pair (D := domains ρ D E A) (eligible_measurable h.sets h.dom ha)
    (h.meas i) (h.target_meas ha i j) mr ms (comm.mono fun _ hq => hq.1 i)
    (comm.mono fun _ hq => hq.2 i j)

end Dynamics.JointRotation.Join.Profiles.FixedBase
