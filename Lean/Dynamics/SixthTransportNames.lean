import Dynamics.SixthTransportMask
/-! # Naming all exact vectors by a fixed measurable family of local tests -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Plane.Shared
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1536
variable {I N U B Q J Y : Type} [MeasurableSpace U] [MeasurableSpace B]
  [MeasurableSpace Q] [MeasurableSpace Y] {ν : Measure U}
  {ρ : Measure B}
  {κ : Kernel U Y} {u : Y → U}
  {φ : I → Option N → Y → ℂ} {D : N → Set U}

variable [Fintype I] [Countable N] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

def NamedAt (κ : Kernel U Y) (ξ : Q → Measure (I → Y)) (e : I → Q → U)
    (π : B → Measure Q) (P : J → Set B) (χ : I → J → Y → ℂ) (b : B) : Prop :=
  ∀ i, ∀ᵐ q ∂π b, ∀ v ∈ slotExact (ξ q) (κ (e i q)) i,
    ∃ j, b ∈ P j ∧ ∃ c : ℂ, ⇑v =ᵐ[κ (e i q)] fun y => c * χ i j y

structure NamedFamily (ν : Measure U) (ρ : Measure B) (κ : Kernel U Y)
    (ξ : Q → Measure (I → Y)) (e : I → Q → U) (π : B → Measure Q)
    (P : J → Set B) (χ : I → J → Y → ℂ) : Prop where
  profiles : ∀ j, MeasurableSet (P j)
  bm : ∀ i j, BM (χ i j)
  identity : ∀ i, ∃ j, P j = Set.univ ∧ χ i j = fun _ => 1
  orth : ∀ i j l, j ≠ l → ∀ᵐ t ∂ν, (∫ y, ⟪χ i j y,χ i l y⟫_ℂ ∂κ t) = 0
  normal : ∀ i j, ∀ᵐ t ∂ν, (∀ᵐ y ∂κ t, χ i j y = 0) ∨
    (∫ y, ⟪χ i j y,χ i j y⟫_ℂ ∂κ t) = 1
  typical : ∀ᵐ b ∂ρ, RobustProfiles ρ P b ∧ NamedAt κ ξ e π P χ b

theorem named_selection {ξ : Q → Measure (I → Y)} {e : I → Q → U} {π : B → Measure Q}
    (hu : Measurable u) (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t)
    (side : ∀ᵐ b ∂ρ, ∀ i, MeasurePreserving (e i) (π b) ν)
    (hφ : OrthList ν κ D φ)
    (K : I → Kernel U Q) (other : I → Q → U) (hm : ∀ i, Measurable (other i))
    (pair : ∀ i, ∀ᵐ t ∂ν, (K i t).map (other i) = ν)
    {E : N → I → U → Set B} (he : ∀ n i, MeasurableSet {z : U × B | z.2 ∈ E n i z.1})
    (hd : ∀ n, MeasurableSet (D n)) (event : I → N → U → Set Q)
    (positive : ∀ᵐ t ∂ν, ∀ n, t ∈ D n → ∃ i, 0 < K i t (event i n t))
    (matching : ∀ i, ∀ᵐ t ∂ν, ∀ᵐ q ∂K i t, ∀ n, t ∈ D n → q ∈ event i n t →
      ∃ k, ∀ j, E k j (other i q) =ᵐ[ρ] E n j t)
    (exact_list : ∀ᵐ b ∂ρ, ∀ i, ∀ᵐ q ∂π b, ∀ v ∈ slotExact (ξ q) (κ (e i q)) i,
      (∃ c : ℂ, ⇑v =ᵐ[κ (e i q)] fun _ => c) ∨
      ∃ n, e i q ∈ D n ∧ b ∈ E n i (e i q) ∧ ∃ c : ℂ,
        ⇑v =ᵐ[κ (e i q)] fun y => c * φ i (some n) y) :
    ∃ (J : Type) (_ : Countable J) (P : J → Set B) (χ : I → J → Y → ℂ),
      NamedFamily ν ρ κ ξ e π P χ := by
  obtain ⟨J,hJ,P,A,idx,slot,ha,pick,eval⟩ := robust_selection K other hm pair he D hd event positive matching
  let χ := cut u φ A idx slot
  have laws := cut_properties hφ read (fun j => (ha j).2.2) pick
  have hp (j : Option J) : MeasurableSet (domain P j) := by
    cases j with
    | none => exact MeasurableSet.univ
    | some j => exact (ha j).1
  refine ⟨Option J,inferInstance,domain P,χ,hp,cut_bm hu hφ.bm (fun j => (ha j).2.1),
    fun i => ⟨none,rfl,hφ.one i⟩,fun i j l ne => laws.mono fun _ h => h.1 i j l ne,
    fun i j => laws.mono fun _ h => h.2 i j,?_⟩
  filter_upwards [side,eval,exact_list,ae_robust_profiles ρ (domain P)] with b hb hgate hn hr
  refine ⟨hr,fun i => ?_⟩
  filter_upwards [hn i,(hb i).quasiMeasurePreserving.ae (pick.and (read.and hgate.2))]
    with q hq hf
  intro v hv
  rcases hq v hv with ⟨c,hc⟩ | ⟨n,dn,hit,c,hc⟩
  · refine ⟨none,Set.mem_univ _,c,?_⟩
    simpa only [χ,cut,hφ.one,mul_one] using hc
  obtain ⟨j,⟨hj,hji,hA⟩,_⟩ := hf.1 n dn i
  have good : b ∈ P j := (hf.2.2 j hA).mp (by rw [hj,hji]; exact hit)
  refine ⟨some j,good,c,hc.trans ?_⟩
  have eq := cut_section (A := A) (idx := idx) (slot := slot) (φ := φ) hf.2.1 i (some j)
  rw [if_pos (show live A slot i (e i q) (some j) from ⟨hji,hA⟩),show (some j).map idx = some (idx j) from rfl,hj] at eq
  exact eq.symm.mono fun y hy => congrArg (c * ·) hy
end Dynamics.JointRotation.Join.Profiles
