import Dynamics.SevenCommonActive
import Dynamics.SevenSyncEligible

/-! # Correspondence between the split sections and eligible local labels

Only one restriction of each original label can be active at a given
local state. On that domain its global event is the common profile of
the label at every slot. -/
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

variable [Countable S]

namespace ProfilePartition
variable (part : ProfilePartition ν ρ D E S P)

include part in
omit [Fintype I] in
theorem eligible_iff [Nonempty I] (A : Set Q) {t : U} {j : Option (N × S)}
    (mem : t ∈ commonLocal ρ D E S j) :
    eligible ρ D E A t (j.map Prod.fst) ↔ A ≤ᵐ[ρ] commonDomain N P j := by
  rcases j with _|⟨n,s⟩
  · exact iff_of_true trivial (ae_of_all _ fun x _ => Set.mem_univ x)
  have hs : t ∈ classDomain ρ D E n s.val := mem
  have eq := part.common s n t hs.2
  constructor
  · rintro ⟨_,all⟩
    let i : I := Classical.arbitrary _
    filter_upwards [all i,(eq i).mem_iff] with b hb he hA
    exact he.mp (hb hA)
  · intro h
    refine ⟨hs.1,fun i => ?_⟩
    filter_upwards [h,(eq i).mem_iff] with b hb he hA
    exact he.mpr (hb hA)

include part in
omit [Fintype I] in
theorem eligible_index [Nonempty I] (A : Set Q) :
    ∀ᵐ t ∂ν, ∀ n, eligible ρ D E A t n → ∃! j : Option (N × S),
      j.map Prod.fst = n ∧ t ∈ commonLocal ρ D E S j ∧ A ≤ᵐ[ρ] commonDomain N P j := by
  filter_upwards [part.cover] with t ht
  rintro (_|n) hn
  · refine ⟨none,⟨rfl,Set.mem_univ _,(part.eligible_iff A (Set.mem_univ _)).mp hn⟩,?_⟩
    rintro (_|j) hj
    · rfl
    · cases hj.1
  · let s : S := ⟨_,ht n hn.1⟩
    have hs : t ∈ commonLocal ρ D E S (some (n,s)) := ⟨hn.1,rfl⟩
    refine ⟨some (n,s),⟨rfl,hs,(part.eligible_iff A hs).mp hn⟩,?_⟩
    rintro (_|⟨m,l⟩) hj
    · cases hj.1
    have eq : m = n := Option.some.inj hj.1
    subst m
    have hl : t ∈ classDomain ρ D E n l.val := hj.2.1
    exact congrArg some (Prod.ext rfl (Subtype.ext hl.2.symm))

end ProfilePartition

omit [Fintype I] [Countable S] in
theorem commonSection_symbol {t : U} (read : ∀ᵐ y ∂κ t, u y = t)
    {j : Option (N × S)} (mem : t ∈ commonLocal ρ D E S j) :
    commonSection u L ρ D E S j =ᵐ[κ t] symbol L (j.map Prod.fst) := by
  rcases j with _|⟨n,s⟩
  · exact EventuallyEq.rfl
  · exact commonSection_at read n s mem

namespace FixedBase
variable (h : FixedBase ν ρ κ ξ e K π L D W E)

include h in
theorem eligible_appearance
    (part : ProfilePartition ν ρ D E S P) (A : Set Q) :
    ∀ᵐ b ∂ρ, b ∈ A → ∀ᵐ q ∂π b, ∀ i n, eligible ρ D E A (e i q) n →
      Appears (ξ q) i (κ (e i q)) (symbol L n) := by
  have good (s : S) : ∀ᵐ b ∂ρ, A ≤ᵐ[ρ] P s → b ∈ A → b ∈ P s := by
    by_cases hA : A ≤ᵐ[ρ] P s
    · filter_upwards [hA] with b hb _
      exact hb
    · exact ae_of_all _ fun _ h' => (hA h').elim
  filter_upwards [h.side,part.typical,h.binary,fibre_transfer h.glob h.appear,ae_all_iff.mpr good]
    with b hb hp hm ha hs hA
  filter_upwards [hm,ha,ae_all_iff.mpr fun i => (hb i).quasiMeasurePreserving.ae
    (part.cover.and hp.2)] with q hq ht hr i
  rintro (_|n) hn
  · exact ⟨fun _ _ => 1,⟨fun _ => measurable_const,fun _ _ => norm_one,1,norm_one,by simp⟩,LineEq.refl⟩
  let s : S := ⟨_,(hr i).1 n hn.1⟩
  have ds : e i q ∈ classDomain ρ D E n s.val := ⟨hn.1,rfl⟩
  have he : A ≤ᵐ[ρ] P s := (hn.2 i).trans_eq (part.common s n (e i q) ds.2 i)
  have hit := ((hr i).2 n s ds i).mpr (hs s he hA)
  exact ((ht i n).mp ((hq i n).mpr ⟨hn.1,hit⟩)).2

end FixedBase
end Dynamics.JointRotation.Join.Profiles
