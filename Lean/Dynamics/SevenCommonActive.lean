import Dynamics.SevenCommon
import Dynamics.SixthDichotomy

/-! # Exact occurrence for common sections on the full parameter law -/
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

def commonLocal (ρ : Measure Q) (D : N → Set U) (E : N → I → U → Set Q)
    (S : Set (Set (N × U))) : Option (N × S) → Set U :=
  domain (fun j : N × S => classDomain ρ D E j.1 j.2.val)

omit [Fintype I] in
theorem commonSection_off {t : U} (read : ∀ᵐ y ∂κ t, u y = t)
    {j : Option (N × S)} (out : t ∉ commonLocal ρ D E S j) :
    ∀ᵐ y ∂κ t, commonSection u L ρ D E S j y = 0 := by
  rcases j with _|⟨n,s⟩
  · exact (out (Set.mem_univ _)).elim
  rw [commonSection_some]
  filter_upwards [read] with y hy
  exact Set.indicator_of_not_mem (show y ∉ u ⁻¹' classDomain ρ D E n s.val by
    rw [Set.mem_preimage,hy]; exact out) _

namespace FixedBase
variable (h : FixedBase ν ρ κ ξ e K π L D W E)
    [Countable S] [IsMarkovKernel κ]

include h in
theorem common_appearance (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t)
    (part : ProfilePartition ν ρ D E S P) :
    ∀ᵐ b ∂ρ, ∀ᵐ q ∂π b, ∀ i j,
      Appears (ξ q) i (κ (e i q)) (commonSection u L ρ D E S j) ↔
        e i q ∈ commonLocal ρ D E S j ∧ b ∈ commonDomain N P j := by
  filter_upwards [h.side,part.typical,h.binary,fibre_transfer h.glob h.appear]
    with b hb hp hm ha
  filter_upwards [hm,ha,ae_all_iff.mpr fun i => (hb i).quasiMeasurePreserving.ae (read.and hp.2)]
    with q hq ht hr i j
  by_cases d : e i q ∈ commonLocal ρ D E S j
  · rcases j with _|⟨n,s⟩
    · have one : ExactProduct (ξ q) (fun _ _ => 1) :=
        ⟨fun _ => measurable_const,fun _ _ => norm_one,1,norm_one,by simp⟩
      exact iff_of_true ⟨_,one,LineEq.refl⟩ ⟨d,Set.mem_univ _⟩
    have ds : e i q ∈ classDomain ρ D E n s.val := d
    have eq := LineEq.of_ae (commonSection_at (L := L) (hr i).1 n s ds)
    have a := (hr i).2 n s ds i
    constructor
    · intro appears
      have present := (ht i n).mpr ⟨ds.1,appears.congr eq⟩
      exact ⟨d,a.mp ((hq i n).mp present).2⟩
    · rintro ⟨_,active⟩
      have present := (hq i n).mpr ⟨ds.1,a.mpr active⟩
      exact ((ht i n).mp present).2.congr eq.symm
  · refine iff_of_false ?_ (fun h => d h.1)
    rintro ⟨χ,hχ,c,hc,eq⟩
    obtain ⟨y,hy,hz⟩ := (eq.and (commonSection_off (L := L) (hr i).1 d)).exists
    rw [hz] at hy
    have hk := congrArg norm hy
    simp [norm_mul,hc,hχ.2.1] at hk

include h in
theorem common_on [Countable N] (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t)
    (part : ProfilePartition ν ρ D E S P) (F : Set Q) :
    ∀ᵐ b ∂ρ, b ∈ F → ∀ᵐ q ∂π b, ∀ i j, F ≤ᵐ[ρ] commonDomain N P j →
      e i q ∈ commonLocal ρ D E S j →
        Appears (ξ q) i (κ (e i q)) (commonSection u L ρ D E S j) := by
  have good (j : Option (N × S)) :
      ∀ᵐ b ∂ρ, F ≤ᵐ[ρ] commonDomain N P j → b ∈ F → b ∈ commonDomain N P j := by
    by_cases hF : F ≤ᵐ[ρ] commonDomain N P j
    · filter_upwards [hF] with b hb _
      exact hb
    · exact ae_of_all _ fun _ h' => (hF h').elim
  filter_upwards [h.common_appearance read part,ae_all_iff.mpr good] with b hb he hF
  filter_upwards [hb] with q hq i j hj hd
  exact (hq i j).mpr ⟨hd,he j hj hF⟩

end FixedBase
end Dynamics.JointRotation.Join.Profiles
