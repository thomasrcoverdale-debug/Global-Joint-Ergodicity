import Dynamics.SevenSyncDomain

/-! # Equality of all slot coordinates of a realized signature

For fixed global b, the occurrence of one label of the given class in
a slot is equivalent to the global event and membership of the local
code in the class support. Matching transfers this to every other slot.
Only positive local support and the one-slot marginals are used when
removing membership of the local code. -/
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
  [Countable N] [Countable I] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

private theorem read_coordinate
    (he : ∀ n i, MeasurableSet {z : U × B | z.2 ∈ E n i z.1})
    (hd : ∀ n, MeasurableSet (D n)) (h : Set (N × U)) (F : I → Set B)
    (mf : ∀ i, MeasurableSet (F i))
    (congr : ∀ n t, signature ρ E n t = h → ∀ i, E n i t =ᵐ[ρ] F i) :
    ∀ᵐ b ∂ρ, ∀ᵐ t ∂ν, ∀ n, t ∈ classDomain ρ D E n h → ∀ i, b ∈ E n i t ↔ b ∈ F i := by
  have one (n : N) (i : I) : ∀ᵐ b ∂ρ, ∀ᵐ t ∂ν, t ∈ classDomain ρ D E n h →
      (b ∈ E n i t ↔ b ∈ F i) := by
    let pred := fun t b => t ∈ classDomain ρ D E n h → (b ∈ E n i t ↔ b ∈ F i)
    have hm : MeasurableSet {p : U × B | pred p.1 p.2} := by
      have eq : {p : U × B | pred p.1 p.2} =
          (Prod.fst ⁻¹' classDomain ρ D E n h)ᶜ ∪
          (({p : U × B | p.2 ∈ E n i p.1} ∩ Prod.snd ⁻¹' F i) ∪
            ({p : U × B | p.2 ∈ E n i p.1}ᶜ ∩ (Prod.snd ⁻¹' F i)ᶜ)) := by
        ext p
        simp only [pred,mem_setOf_eq,mem_union,mem_compl_iff,mem_preimage,mem_inter_iff]
        tauto
      rw [eq]
      exact (measurable_fst (classDomain_measurable he hd n h)).compl.union
        (((he n i).inter (measurable_snd (mf i))).union
          ((he n i).compl.inter (measurable_snd (mf i)).compl))
    apply (Measure.ae_ae_comm (p := pred) hm).mp
    filter_upwards with t
    by_cases ht : t ∈ classDomain ρ D E n h
    · filter_upwards [congr n t ht.2 i] with b hb
      exact fun _ => iff_of_eq hb
    exact ae_of_all _ fun _ ht' => (ht ht').elim
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (one n)] with b hb
  refine ae_all_iff.mpr fun n => ?_
  filter_upwards [ae_all_iff.mpr (hb n)] with t ht hn i
  exact ht i hn

theorem coordinates_agree
    (side : ∀ᵐ b ∂ρ, ∀ i, MeasurePreserving (e i) (π b) ν)
    (he : ∀ n i, MeasurableSet {z : U × B | z.2 ∈ E n i z.1})
    (hd : ∀ n, MeasurableSet (D n))
    (partner : ∀ᵐ b ∂ρ, ∀ᵐ q ∂π b, ∀ i j n, e i q ∈ D n → b ∈ E n i (e i q) →
      ∃ m, e j q ∈ D m ∧ b ∈ E m j (e j q) ∧ ∀ a, E m a (e j q) =ᵐ[ρ] E n a (e i q))
    (h : Set (N × U)) (pos : 0 < ν (states D (signature ρ E) h))
    (F : I → Set B) (mf : ∀ i, MeasurableSet (F i))
    (congr : ∀ n t, signature ρ E n t = h → ∀ i, E n i t =ᵐ[ρ] F i) :
    ∀ᵐ b ∂ρ, ∀ i j, b ∈ F i ↔ b ∈ F j := by
  apply agree (classStates_measurable he hd h) pos side
  filter_upwards [side,partner,read_coordinate (ν := ν) he hd h F mf congr] with b hs hp hr
  filter_upwards [hp,ae_all_iff.mpr fun i => (hs i).quasiMeasurePreserving.ae hr] with q hq ev
  have step (i j : I) : b ∈ F i ∧ e i q ∈ states D (signature ρ E) h →
      b ∈ F j ∧ e j q ∈ states D (signature ρ E) h := by
    rintro ⟨hi,n,dn,en⟩
    have hit := (ev i n ⟨dn,en⟩ i).mpr hi
    obtain ⟨m,dm,hm,eq⟩ := hq i j n dn hit
    have em := (signature_eq.mpr eq).trans en
    exact ⟨(ev j m ⟨dm,em⟩ j).mp hm,m,dm,em⟩
  exact fun i j => ⟨step i j,step j i⟩

theorem synchronized_at
    (i₀ : I)
    (side : ∀ᵐ b ∂ρ, ∀ i, MeasurePreserving (e i) (π b) ν)
    (he : ∀ n i, MeasurableSet {z : U × B | z.2 ∈ E n i z.1})
    (hd : ∀ n, MeasurableSet (D n))
    (positiveE : ∀ᵐ t ∂ν, ∀ n, t ∈ D n → ∃ i, 0 < ρ (E n i t))
    (partner : ∀ᵐ b ∂ρ, ∀ᵐ q ∂π b, ∀ i j n, e i q ∈ D n → b ∈ E n i (e i q) →
      ∃ m, e j q ∈ D m ∧ b ∈ E m j (e j q) ∧ ∀ a, E m a (e j q) =ᵐ[ρ] E n a (e i q))
    (h : Set (N × U)) (pos : 0 < ν (states D (signature ρ E) h)) :
    ∃ P : Set B, MeasurableSet P ∧ 0 < ρ P ∧
      (∀ n t, signature ρ E n t = h → ∀ i, E n i t =ᵐ[ρ] P) ∧
      ∀ᵐ b ∂ρ, ∀ᵐ t ∂ν, ∀ n, t ∈ classDomain ρ D E n h → ∀ i, b ∈ E n i t ↔ b ∈ P := by
  obtain ⟨t,⟨n,dn,en⟩,ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne'
    (ae_restrict_of_ae positiveE)
  obtain ⟨j,hj⟩ := ht n dn
  let F := fun a => E n a t
  have mf (i) : MeasurableSet (F i) := measurable_prodMk_left (he n i)
  have congr (m u) (e' : signature ρ E m u = h) : ∀ i, E m i u =ᵐ[ρ] F i :=
    signature_eq.mp (e'.trans en.symm)
  have eq := coordinates_agree side he hd partner h pos F mf congr
  have each (i) : F i =ᵐ[ρ] F i₀ := eq.mono fun _ hb => propext (hb i i₀)
  have one (m u) (e' : signature ρ E m u = h) (i) : E m i u =ᵐ[ρ] F i₀ :=
    (congr m u e' i).trans (each i)
  refine ⟨F i₀,mf i₀,?_,one,read_coordinate he hd h (fun _ => F i₀) (fun _ => mf i₀) one⟩
  rwa [← measure_congr (each j)]

end Dynamics.JointRotation.Join.Profiles
