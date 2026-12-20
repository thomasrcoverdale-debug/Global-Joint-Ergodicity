import Dynamics.AdvanceSquareSelection
import Dynamics.FifthTransportOccurrence

/-! # Countably many realized classes of positive local support

Use the set of all local label pairs giving the same vector of
occurrence events modulo null sets. Only its level sets are measured.
The parameter law may charge some of these levels in just one label.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Plane.Shared
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1600

variable {I N U B Q : Type} [MeasurableSpace U] [MeasurableSpace B] [MeasurableSpace Q]
  {ν : Measure U} {ρ : Measure B} {D : N → Set U} {E : N → I → U → Set B}
  {e : I → Q → U} {π : B → Measure Q}

def classDomain (ρ : Measure B) (D : N → Set U) (E : N → I → U → Set B)
    (n : N) (h : Set (N × U)) : Set U :=
  D n ∩ {t | signature ρ E n t = h}

structure ProfilePartition (ν : Measure U) (ρ : Measure B) (D : N → Set U)
    (E : N → I → U → Set B) (S : Set (Set (N × U))) [Countable S] (P : S → Set B) : Prop where
  measurable : ∀ h, MeasurableSet (P h)
  positive : ∀ h, 0 < ρ (P h)
  domains : ∀ n (h : S), MeasurableSet (classDomain ρ D E n h.val)
  realized : ∀ h : S, 0 < ν (states D (signature ρ E) h.val)
  cover : ∀ᵐ t ∂ν, ∀ n, t ∈ D n → signature ρ E n t ∈ S
  common : ∀ h : S, ∀ n t, signature ρ E n t = h.val → ∀ i, E n i t =ᵐ[ρ] P h
  typical : ∀ᵐ b ∂ρ, RobustProfiles ρ P b ∧
    ∀ᵐ t ∂ν, ∀ n (h : S), t ∈ classDomain ρ D E n h.val → ∀ i, b ∈ E n i t ↔ b ∈ P h

def Synced (ν : Measure U) (ρ : Measure B) (D : N → Set U) (E : N → I → U → Set B) : Prop :=
  ∃ (S : Set (Set (N × U))) (_ : Countable S) (P : S → Set B), ProfilePartition ν ρ D E S P

variable [Countable N] [Countable I] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

omit [Countable N] [IsProbabilityMeasure ν] in
theorem classDomain_measurable
    (he : ∀ n i, MeasurableSet {z : U × B | z.2 ∈ E n i z.1})
    (hd : ∀ n, MeasurableSet (D n)) (n : N) (h : Set (N × U)) :
    MeasurableSet (classDomain ρ D E n h) :=
  (hd n).inter (signature_level he n h)

omit [IsProbabilityMeasure ν] in
theorem classStates_measurable
    (he : ∀ n i, MeasurableSet {z : U × B | z.2 ∈ E n i z.1})
    (hd : ∀ n, MeasurableSet (D n)) (h : Set (N × U)) :
    MeasurableSet (states D (signature ρ E) h) := by
  unfold states
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun n => classDomain_measurable he hd n h

theorem realized_signatures
    (K : I → Kernel U Q) (other : I → Q → U) (hm : ∀ i, Measurable (other i))
    (pair : ∀ i, ∀ᵐ t ∂ν, (K i t).map (other i) = ν)
    (he : ∀ n i, MeasurableSet {z : U × B | z.2 ∈ E n i z.1})
    (event : I → N → U → Set Q)
    (positive : ∀ᵐ t ∂ν, ∀ n, t ∈ D n → ∃ i, 0 < K i t (event i n t))
    (matching : ∀ i, ∀ᵐ t ∂ν, ∀ᵐ q ∂K i t, ∀ n, t ∈ D n → q ∈ event i n t →
      ∃ k, ∀ j, E k j (other i q) =ᵐ[ρ] E n j t) :
    ∃ S : Set (Set (N × U)), S.Countable ∧
      (∀ h ∈ S, 0 < ν (states D (signature ρ E) h)) ∧
      ∀ᵐ t ∂ν, ∀ n, t ∈ D n → signature ρ E n t ∈ S := by
  obtain ⟨C,hC,hits⟩ := countable_profiles K other hm pair (signature ρ E) D
    (signature_level he) event positive (by simpa only [signature_eq] using matching)
  let S := {h ∈ C | 0 < ν (states D (signature ρ E) h)}
  refine ⟨S,hC.mono (fun _ h => h.1),fun _ h => h.2,?_⟩
  have live : ∀ᵐ t ∂ν, ∀ h ∈ C, t ∈ states D (signature ρ E) h →
      0 < ν (states D (signature ρ E) h) := by
    refine (ae_ball_iff hC).mpr fun h _ => ?_
    by_cases pos : 0 < ν (states D (signature ρ E) h)
    · exact ae_of_all _ fun _ _ => pos
    have out : ∀ᵐ t ∂ν, t ∉ states D (signature ρ E) h := by
      simpa [ae_iff] using nonpos_iff_eq_zero.mp (not_lt.mp pos)
    exact out.mono fun _ hx hit => (hx hit).elim
  filter_upwards [hits,live] with t ht hs n dn
  exact ⟨ht n dn,hs _ (ht n dn) ⟨n,dn,rfl⟩⟩

end Dynamics.JointRotation.Join.Profiles
