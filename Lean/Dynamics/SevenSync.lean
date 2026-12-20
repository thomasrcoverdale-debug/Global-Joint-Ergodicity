import Dynamics.SevenSyncCompare
import Dynamics.SevenSyncPartner

/-! # Global profiles with simultaneous evaluation in every slot

A fixed conditional law of globals suffices. We assign a single event
of positive measure to each realized vector of occurrences. Every
listed local line receives the event of its own vector, including its
evaluation on almost every sampled global and local parameter.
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

theorem synchronized [Countable N] [Countable I]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (i₀ : I) (side : ∀ᵐ b ∂ρ, ∀ i, MeasurePreserving (e i) (π b) ν)
    (K : I → Kernel U Q) (other : I → Q → U) (hm : ∀ i, Measurable (other i))
    (pair : ∀ i, ∀ᵐ t ∂ν, (K i t).map (other i) = ν)
    (he : ∀ n i, MeasurableSet {z : U × B | z.2 ∈ E n i z.1})
    (hd : ∀ n, MeasurableSet (D n)) (event : I → N → U → Set Q)
    (positive : ∀ᵐ t ∂ν, ∀ n, t ∈ D n → ∃ i, 0 < K i t (event i n t))
    (matching : ∀ i, ∀ᵐ t ∂ν, ∀ᵐ q ∂K i t, ∀ n, t ∈ D n → q ∈ event i n t →
      ∃ k, ∀ j, E k j (other i q) =ᵐ[ρ] E n j t)
    (positiveE : ∀ᵐ t ∂ν, ∀ n, t ∈ D n → ∃ i, 0 < ρ (E n i t))
    (partner : ∀ᵐ b ∂ρ, ∀ᵐ q ∂π b, ∀ i j n, e i q ∈ D n → b ∈ E n i (e i q) →
      ∃ m, e j q ∈ D m ∧ b ∈ E m j (e j q) ∧ ∀ a, E m a (e j q) =ᵐ[ρ] E n a (e i q)) :
    Synced ν ρ D E := by
  obtain ⟨S,cs,sup,cover⟩ := realized_signatures K other hm pair he event positive matching
  haveI : Countable S := cs.to_subtype
  choose P mp pos eq read using fun h : S =>
    synchronized_at i₀ side he hd positiveE partner h.val (sup h.val h.property)
  refine ⟨S,inferInstance,P,mp,pos,fun n h => classDomain_measurable he hd n _,
    fun h => sup h.val h.property,cover,eq,?_⟩
  filter_upwards [ae_robust_profiles ρ P,ae_all_iff.mpr read] with b hb hr
  refine ⟨hb,?_⟩
  filter_upwards [ae_all_iff.mpr hr] with t ht n h
  exact ht h n

namespace ProfilePartition
variable {S : Set (Set (N × U))} [Countable S] {P : S → Set B}
    (H : ProfilePartition ν ρ D E S P)
include H

theorem unique_type :
    ∀ᵐ t ∂ν, ∀ n, t ∈ D n → ∃! h : S, t ∈ classDomain ρ D E n h.val := by
  filter_upwards [H.cover] with t ht n dn
  refine ⟨⟨_,ht n dn⟩,⟨dn,rfl⟩,?_⟩
  exact fun h hh => Subtype.ext hh.2.symm

theorem separates {h k : S} (eq : P h =ᵐ[ρ] P k) : h = k := by
  obtain ⟨t,n,_,en⟩ := nonempty_of_measure_ne_zero (H.realized h).ne'
  obtain ⟨u,m,_,em⟩ := nonempty_of_measure_ne_zero (H.realized k).ne'
  apply Subtype.ext
  rw [← en,← em,signature_eq]
  exact fun i => ((H.common h n t en i).trans eq).trans (H.common k m u em i).symm

theorem activation (side : ∀ᵐ b ∂ρ, ∀ i, MeasurePreserving (e i) (π b) ν)
    [Countable I] :
    ∀ᵐ b ∂ρ, ∀ᵐ q ∂π b, ∀ i n, e i q ∈ D n → (b ∈ E n i (e i q) ↔
      ∃ h : S, e i q ∈ classDomain ρ D E n h.val ∧ b ∈ P h) := by
  filter_upwards [side,H.typical] with b hb hr
  filter_upwards [ae_all_iff.mpr fun i => (hb i).quasiMeasurePreserving.ae
    (H.cover.and hr.2)] with q hq i n dn
  constructor
  · intro hit
    let h : S := ⟨_,(hq i).1 n dn⟩
    exact ⟨h,⟨dn,rfl⟩,((hq i).2 n h ⟨dn,rfl⟩ i).mp hit⟩
  · rintro ⟨h,hh,hp⟩
    exact ((hq i).2 n h hh i).mpr hp

end ProfilePartition
end Dynamics.JointRotation.Join.Profiles
