import Dynamics.SixthUngroupSquare
import Dynamics.FifthSquareCanonical

/-! # Singleton partitions and the actual information of each block

Unpack singleton observations into the original state space and code
each residual group on the twice-deleted index set. -/
open MeasureTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1100000

variable {I : Type}

def remainder {s : Finset I} {i : s} (t : Others i) : Finset I :=
  (s.erase i.val).erase t.val.val

theorem remainder_member {s : Finset I} {i : s} (t : Others i) (u : Others t) :
    u.val.val.val ∈ remainder t :=
  mem_erase.mpr ⟨fun e => u.property (Subtype.ext (Subtype.ext e)),
    mem_erase.mpr ⟨fun e => u.val.property (Subtype.ext e),u.val.val.property⟩⟩

theorem remainder_surj {s : Finset I} {i : s} (t : Others i) (u : ↥(remainder t)) :
    ∃ k : Others t, k.val.val.val = u.val := by
  obtain ⟨ne,hm⟩ := mem_erase.mp u.property
  obtain ⟨ne',hs⟩ := mem_erase.mp hm
  exact ⟨⟨⟨⟨u.val,hs⟩,fun h => ne' (congrArg Subtype.val h)⟩,
    fun h => ne (congrArg Subtype.val (congrArg Subtype.val h))⟩,rfl⟩

theorem remainder_groups {s : Finset I} {i : s}
    (card : 3 ≤ Fintype.card (↥s)) (t : Others i) :
    Groups s (remainder t) {i.val} {t.val.val} := by
  have ne : t.val.val ≠ i.val := fun h => t.property (Subtype.ext h)
  have ni : i.val ∉ remainder t := by simp [remainder]
  have nt : t.val.val ∉ remainder t := by simp [remainder]
  have sub : remainder t ⊆ s := fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
  have si := singleton_subset_iff.mpr i.property
  have st := singleton_subset_iff.mpr t.val.property
  refine ⟨disjoint_singleton_right.mpr ni,disjoint_singleton_right.mpr nt,
    disjoint_singleton_right.mpr (by simpa using ne),
    ⟨union_subset sub si,?_⟩,⟨union_subset sub st,?_⟩,⟨union_subset si st,?_⟩⟩
  · intro h
    simpa only [mem_union,nt,mem_singleton,ne,or_self] using h t.val.property
  · intro h
    simpa only [mem_union,ni,mem_singleton,ne.symm,or_self] using h i.property
  · intro h
    haveI := nontrivial_others card i
    obtain ⟨u,hu⟩ := exists_ne t
    rcases mem_union.mp (h u.val.property) with h'|h'
    · exact u.property (Subtype.ext (mem_singleton.mp h'))
    · exact hu (Subtype.ext (Subtype.ext (mem_singleton.mp h')))

private theorem block_obs {Ω X A : Type} [MeasurableSpace X] (f : Ω → A → X) :
    obs f = ⨆ k : A, obs (fun w => f w k) := by
  have a : Measurable[obs f] f := Measurable.of_comap_le le_rfl
  have b : Measurable[⨆ k : A, obs (fun w => f w k)] f := by
    letI : MeasurableSpace Ω := ⨆ k : A, obs (fun w => f w k)
    apply measurable_pi_lambda
    exact fun k => Measurable.of_comap_le (le_iSup (fun j => obs (fun w => f w j)) k)
  exact le_antisymm b.comap_le (iSup_le fun k => ((measurable_pi_apply k).comp a).comap_le)

variable {S : Scheme} {D : Layout S I} (a : Axis D) (B : Obj D) (i j : D.support)

theorem meet_obs :
    obs (a.meet B 0 i j) = a.entry B 0 {i.val} {j.val} := by
  rw [a.meet_eq]
  unfold entry obs
  rw [← MeasurableSpace.comap_comp]
  apply le_antisymm
  · apply le_iSup_of_le (⟨i.val,mem_singleton_self _⟩ : ↥({i.val} : Finset I))
    exact le_iSup_of_le (⟨j.val,mem_singleton_self _⟩ : ↥({j.val} : Finset I)) le_rfl
  · apply iSup_le
    rintro ⟨x,hx⟩
    apply iSup_le
    rintro ⟨y,hy⟩
    obtain rfl := mem_singleton.mp hx
    obtain rfl := mem_singleton.mp hy
    exact le_rfl

theorem rowBlock_obs (l : Others j) :
    obs (others l ∘ others j ∘ a.alongRow B 0 i) =
      a.entry B 0 {i.val} (remainder l) := by
  rw [block_obs]
  unfold entry
  apply le_antisymm
  · apply iSup_le
    intro u
    apply le_iSup_of_le (⟨i.val,mem_singleton_self _⟩ : ↥({i.val} : Finset I))
    apply le_iSup_of_le (⟨u.val.val.val,remainder_member l u⟩ : ↥(remainder l))
    rw [MeasurableSpace.comap_comp]
    exact le_rfl
  · apply iSup_le
    rintro ⟨x,hx⟩
    obtain rfl := mem_singleton.mp hx
    apply iSup_le
    intro u
    obtain ⟨k,e⟩ := remainder_surj l u
    apply le_iSup_of_le k
    rw [MeasurableSpace.comap_comp,← e]
    exact le_rfl

theorem colBlock_obs (t : Others i) :
    obs (others t ∘ others i ∘ alongCol B 0 j) =
      a.entry B 0 (remainder t) {j.val} := by
  have eq (u : Others t) :
      (fun w => (others t ∘ others i ∘ alongCol B 0 j) w u) =
        B.val.base.face (D.last 0 j) ∘ a.row B 1 u.val.val :=
    (funext (a.meet_col B u.val.val j)).symm.trans (a.meet_eq B 0 u.val.val j)
  rw [block_obs]
  unfold entry
  apply le_antisymm
  · apply iSup_le
    intro u
    apply le_iSup_of_le (⟨u.val.val.val,remainder_member t u⟩ : ↥(remainder t))
    apply le_iSup_of_le (⟨j.val,mem_singleton_self _⟩ : ↥({j.val} : Finset I))
    rw [MeasurableSpace.comap_comp,eq u]
  · apply iSup_le
    intro u
    apply iSup_le
    rintro ⟨y,hy⟩
    obtain rfl := mem_singleton.mp hy
    obtain ⟨k,e⟩ := remainder_surj t u
    apply le_iSup_of_le k
    rw [MeasurableSpace.comap_comp,← e,eq k]

theorem remainder_groups' {s : Finset I} {u : s}
    (card : 3 ≤ Fintype.card (↥s)) (t : Others u) :
    Groups s {u.val} {t.val.val} (remainder t) := by
  have h := remainder_groups card t
  exact ⟨h.ab,h.pa.symm,h.pb.symm,h.uab,by rw [union_comm]; exact h.upa,
    by rw [union_comm]; exact h.upb⟩

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
