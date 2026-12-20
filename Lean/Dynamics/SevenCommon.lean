import Dynamics.SevenBase
import Dynamics.SevenSyncDomain

/-! # One labelled family for all slots

A line n is restricted to the local states giving its profile s. The
resulting section has no slot parameter. The global event for the same
index is P s. The identity is present on every state and every global. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Plane.Shared
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1800

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
    [MeasurableSpace Y] [Fintype I]
    {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
    {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
    {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
    {W : I → N → Set Q} {E : N → I → U → Set Q}
    {u : Y → U} {S : Set (Set (N × U))} {P : S → Set Q}

def commonDomain (N : Type) {T : Type} (P : T → Set Q) : Option (N × T) → Set Q :=
  domain (fun j => P j.2)

def commonSection (u : Y → U) (L : N → Y → ℂ)
    (ρ : Measure Q) (D : N → Set U) (E : N → I → U → Set Q)
    (S : Set (Set (N × U))) : Option (N × S) → Y → ℂ :=
  cut u (withOne Unit L) (fun j : N × S => classDomain ρ D E j.1 j.2.val)
    Prod.fst (fun _ => ()) ()

omit [MeasurableSpace U] [MeasurableSpace Y] [Fintype I] in
theorem commonSection_some (n : N) (s : S) :
    commonSection u L ρ D E S (some (n,s)) =
      (u ⁻¹' classDomain ρ D E n s.val).indicator (L n) := by
  simp [commonSection,cut,withOne]

omit [Fintype I] in
theorem commonSection_at {t : U} (read : ∀ᵐ y ∂κ t, u y = t)
    (n : N) (s : S) (mem : t ∈ classDomain ρ D E n s.val) :
    commonSection u L ρ D E S (some (n,s)) =ᵐ[κ t] L n := by
  rw [commonSection_some]
  filter_upwards [read] with y hy
  exact Set.indicator_of_mem (show y ∈ u ⁻¹' classDomain ρ D E n s.val by
    rw [Set.mem_preimage,hy]; exact mem) _

namespace FixedBase
variable (h : FixedBase ν ρ κ ξ e K π L D W E)

include h in
private theorem unit_orth : OrthList ν κ D (withOne Unit L) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 3) h.card)
  refine ⟨fun _ n => ?_,fun _ => rfl,?_⟩
  · cases n with
    | none => exact h.orth.bm i none
    | some m => exact h.orth.bm i (some m)
  filter_upwards [h.orth.laws] with t ht j n m hn hm
  have eq (v) : withOne Unit L j v = withOne I L i v := by cases v <;> rfl
  rw [eq n,eq m]
  exact ht i n m hn hm

include h in
theorem common_family_of_partition [Countable N] [Countable S]
    (hu : Measurable u) (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t)
    (part : ProfilePartition ν ρ D E S P) :
    NamedFamily ν ρ κ ξ e π (commonDomain N P) (fun _ => commonSection u L ρ D E S) := by
  let A := fun j : N × S => classDomain ρ D E j.1 j.2.val
  have sub (j : N × S) : A j ⊆ D j.1 := fun _ ht => ht.1
  have pick : ∀ᵐ t ∂ν, ∀ n, t ∈ D n → ∀ i : Unit, ∃! j : N × S,
      j.1 = n ∧ () = i ∧ t ∈ A j := by
    filter_upwards [part.cover] with t ht n dn i
    let s : S := ⟨signature ρ E n t,ht n dn⟩
    refine ⟨(n,s),⟨rfl,rfl,dn,rfl⟩,?_⟩
    rintro ⟨m,l⟩ ⟨rfl,_,_,hl⟩
    exact Prod.ext rfl (Subtype.ext hl.symm)
  have laws := cut_properties (A := A) (idx := Prod.fst) (slot := fun _ => ())
    h.unit_orth read sub pick
  have bm := cut_bm (A := A) (idx := Prod.fst) (slot := fun _ => ())
    hu h.unit_orth.bm (fun j => part.domains j.1 j.2)
  have hp (j : Option (N × S)) : MeasurableSet (commonDomain N P j) := by
    cases j with
    | none => exact MeasurableSet.univ
    | some j => exact part.measurable _
  refine ⟨hp,fun _ j => bm () j,fun _ => ⟨none,rfl,rfl⟩,
    fun _ j l ne => laws.mono fun _ H => H.1 () j l ne,
    fun _ j => laws.mono fun _ H => H.2 () j,?_⟩
  filter_upwards [h.side,part.typical,h.listed,ae_robust_profiles ρ (commonDomain N P)]
    with b hb he hn hr
  refine ⟨hr,fun i => ?_⟩
  filter_upwards [hn i,(hb i).quasiMeasurePreserving.ae (part.cover.and (read.and he.2))]
    with q hq hf v hv
  rcases hq v hv with ⟨c,hc⟩ | ⟨n,dn,hit,c,hc⟩
  · refine ⟨none,Set.mem_univ _,c,hc.trans ?_⟩
    exact ae_of_all _ fun _ => (mul_one c).symm
  let s : S := ⟨signature ρ E n (e i q),hf.1 n dn⟩
  have hs : e i q ∈ classDomain ρ D E n s.val := ⟨dn,rfl⟩
  refine ⟨some (n,s),(hf.2.2 n s hs i).mp hit,c,hc.trans ?_⟩
  exact (commonSection_at (L := L) hf.2.1 n s hs).symm.mono fun y hy => congrArg (c * ·) hy

end FixedBase
end Dynamics.JointRotation.Join.Profiles
