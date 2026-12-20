import Dynamics.SevenBase
import Dynamics.SevenProfileMass
import Dynamics.SevenSyncPartner

/-! # Matching the same active events in both disintegrations -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Plane.Shared
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2000

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]

namespace FixedBase
variable {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
    {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
    {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
    {W : I → N → Set Q} {E : N → I → U → Set Q}
    (h : FixedBase ν ρ κ ξ e K π L D W E)

variable [IsMarkovKernel κ] [IsMarkovKernel ξ] [IsProbabilityMeasure ρ]

include h in
theorem partners :
    ∀ᵐ q ∂ρ, ∀ i j n, q ∈ W i n →
      ∃ m, q ∈ W j m ∧ ∀ a, E m a (e j q) =ᵐ[ρ] E n a (e i q) := by
  have ht (i : I) : ∀ᵐ q ∂ρ, ∀ a n m,
      e i q ∈ domain D n → e i q ∈ domain D m →
      (∫ y, ⟪withOne I L a n y,withOne I L a m y⟫_ℂ ∂κ (e i q)) =
        if n = m then 1 else 0 := by
    have hp := h.orth.laws
    have hm : MeasurePreserving (e i) ρ ν := by
      refine ⟨h.meas i,?_⟩
      rw [h.glob]
      ext s hs
      rw [Measure.map_apply (h.meas i) hs,Measure.bind_apply (h.meas i hs) π.aemeasurable]
      refine Eq.trans (lintegral_congr_ae (g := fun _ => ν s) ?_) ?_
      · filter_upwards [h.side] with b hb
        exact (hb i).measure_preimage hs.nullMeasurableSet
      · simp
    exact hm.quasiMeasurePreserving.ae hp
  filter_upwards [h.cover,h.proper,h.appear,h.matched,
    ae_all_iff.mpr ht]
    with q cov reg ap agree laws i j n hn
  obtain ⟨dn,occ⟩ := (ap i n).mp hn
  have eq : (∫ y, ⟪(1:ℂ),L n y⟫_ℂ ∂κ (e i q)) = 0 := by
    simpa only [withOne,reduceCtorEq,if_false] using
      laws i i none (some n) (Set.mem_univ _) dn
  obtain ⟨m,dm,hit,t⟩ := named_partner (κ := κ) (E := E) (ρ := ρ) (D := D) (L := L)
    (fun a => e a q) h.card reg.1 reg.2 cov agree i j n dn eq occ
  exact ⟨m,(ap j m).mpr ⟨dm,hit⟩,t⟩

section
variable [IsProbabilityMeasure ν] [IsMarkovKernel π] [∀ i, IsMarkovKernel (K i)]

include h in
omit [IsMarkovKernel κ] [IsMarkovKernel ξ] in
theorem positive_events [Countable N] :
    ∀ᵐ t ∂ν, ∀ n, t ∈ D n → ∃ i, 0 < ρ (E n i t) := by
  have step (i n) := profile_mass (H := E n i) (h.meas i) (h.sets n i) (h.event i n)
    (h.mix i) (h.point i) h.glob (h.side.mono fun _ hb => hb i)
    (h.binary.mono fun _ hb => hb.mono fun _ hq hit => ((hq i n).mp hit).2)
  filter_upwards [h.pos,ae_all_iff.mpr fun i => ae_all_iff.mpr (step i)] with t hp hs n hn
  obtain ⟨i,hi⟩ := hp n hn
  exact ⟨i,hs i n hi⟩
end

include h in
theorem matching (other : I → I) :
    ∀ i, ∀ᵐ t ∂ν, ∀ᵐ q ∂K i t, ∀ n, t ∈ D n → q ∈ W i n →
      ∃ m, ∀ a, E m a (e (other i) q) =ᵐ[ρ] E n a t := by
  intro i
  filter_upwards [h.point i,fibre_transfer (h.mix i) h.partners] with t ht hp
  filter_upwards [ht,hp] with q hq hq' n _ hn
  obtain ⟨m,_,hm⟩ := hq' i (other i) n hn
  rw [← hq]
  exact ⟨m,hm⟩

include h in
theorem global_partners :
    ∀ᵐ b ∂ρ, ∀ᵐ q ∂π b, ∀ i j n, e i q ∈ D n → b ∈ E n i (e i q) →
      ∃ m, e j q ∈ D m ∧ b ∈ E m j (e j q) ∧ ∀ a, E m a (e j q) =ᵐ[ρ] E n a (e i q) := by
  filter_upwards [h.binary,fibre_transfer h.glob h.partners] with b hb hp
  filter_upwards [hb,hp] with q he hv i j n dn hit
  obtain ⟨m,hm,eq⟩ := hv i j n ((he i n).mpr ⟨dn,hit⟩)
  exact ⟨m,((he j m).mp hm).1,((he j m).mp hm).2,eq⟩

end FixedBase
end Dynamics.JointRotation.Join.Profiles
