import Dynamics.SevenSyncBijection

/-! # Matching at almost every point of the joint law

The conditional statement alone would require measurability of the
matching property. Instead, lift only the measurable countable tests
for membership in the representatives of realized profiles.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles.FixedBase
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1800

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  [Countable N] [StandardBorelSpace U] [StandardBorelSpace Q]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsMarkovKernel π]
  {S : Set (Set (N × U))} [Countable S] {P : S → Set Q}
  (h : FixedBase ν ρ κ ξ e K π L D W E) (part : ProfilePartition ν ρ D E S P)

include h part

omit [StandardBorelSpace U] [StandardBorelSpace Q] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] [IsMarkovKernel π] in
theorem sampled_profiles :
    ∀ᵐ z ∂ρ ⊗ₘ π, ∀ i n (s : S), e i z.2 ∈ classDomain ρ D E n s.val →
      z.1 ∈ P s → z.1 ∈ E n i (e i z.2) := by
  apply Measure.ae_compProd_of_ae_ae
  · simp only [setOf_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun s => ?_
    simp only [imp_iff_not_or]
    have m : Measurable (fun z : Q × Q => e i z.2) := (h.meas i).comp measurable_snd
    exact (m (part.domains n s)).compl.union
      ((measurable_fst (part.measurable s)).compl.union ((m.prodMk measurable_fst) (h.sets n i)))
  filter_upwards [h.side,part.typical] with b hb hp
  filter_upwards [ae_all_iff.mpr fun i =>
    (hb i).quasiMeasurePreserving.ae hp.2] with q hq i n s ds pb
  exact (hq i n s ds i).mpr pb

theorem matching_joint (A : Set Q) :
    ∀ᵐ z ∂ρ ⊗ₘ π, z.1 ∈ A →
      MatchingRow ρ κ L D E A (fun j => e j z.2) (ξ z.2) := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 3) h.card)
  have ms (l) : Measurable (symbol L l) := by
    cases l with
    | none => exact measurable_const
    | some n => exact (h.orth.bm r (some n)).1
  have snd : MeasurePreserving Prod.snd (ρ ⊗ₘ π) ρ :=
    ⟨measurable_snd,(Measure.snd_compProd ρ π).trans h.glob.symm⟩
  have fst : MeasurePreserving Prod.fst (ρ ⊗ₘ π) ρ :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have paired (i : I) : MeasurePreserving (fun z : Q × Q => (e i z.2,z.1)) (ρ ⊗ₘ π) (ν.prod ρ) :=
    ⟨((h.meas i).comp measurable_snd).prodMk measurable_fst,h.local_global_law i⟩
  have local_fst : MeasurePreserving Prod.fst (ν.prod ρ) ν :=
    ⟨measurable_fst,Measure.fst_prod⟩
  have good (s : S) : ∀ᵐ b ∂ρ, A ≤ᵐ[ρ] P s → b ∈ A → b ∈ P s := by
    by_cases hA : A ≤ᵐ[ρ] P s
    · filter_upwards [hA] with b hb _
      exact hb
    · exact ae_of_all _ fun _ h' => (hA h').elim
  filter_upwards [h.sampled_binary,h.sampled_profiles part,
    snd.quasiMeasurePreserving.ae (h.proper.and (h.cover.and (h.matched.and h.appear))),
    fst.quasiMeasurePreserving.ae (ae_all_iff.mpr good),
    ae_all_iff.mpr fun i => (local_fst.comp (paired i)).quasiMeasurePreserving.ae
      (h.local_system.and part.cover)] with z hb hp hq hg ht ha
  refine ⟨fun i => (ht i).1,h.card,ms,hq.1.1,hq.1.2,hq.2.1,hq.2.2.1,?_⟩
  rintro i (_|n) hn
  · exact ⟨fun _ _ => 1,⟨fun _ => measurable_const,fun _ _ => norm_one,1,norm_one,by simp⟩,
      LineEq.refl⟩
  let s : S := ⟨_,(ht i).2 n hn.1⟩
  have ds : e i z.2 ∈ classDomain ρ D E n s.val := ⟨hn.1,rfl⟩
  have he : A ≤ᵐ[ρ] P s := (hn.2 i).trans_eq (part.common s n (e i z.2) ds.2 i)
  have hit := hp i n s ds (hg s he ha)
  exact ((hq.2.2.2 i n).mp ((hb i n).mpr ⟨hn.1,hit⟩)).2

end Dynamics.JointRotation.Join.Profiles.FixedBase
