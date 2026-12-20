import Dynamics.FifthMaximal

/-! # Invariant towers and factor maps -/
noncomputable section
open MeasureTheory MeasurableSpace
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
set_option maxHeartbeats 800000
variable {Ω Y : Type} {Q H : MeasurableSpace Y} {m : MeasurableSpace Ω} {r : MeasurableSpace Y}
  {μ : Measure Ω} {ν : Measure Y} {π : Ω → Y}
  {U : ℕ → Ω → Ω} {V : ℕ → Y → Y}

theorem CompactOver.pull (hc : CompactOver ν V Q H) (hq : Q ≤ r) (hh : H ≤ r)
    (hp : MeasurePreserving π μ ν) (hv : ∀ n, Measurable (V n))
    (eq : ∀ n x, π (U n x) = V n (π x)) :
    CompactOver μ U (Q.comap π) (H.comap π) := by
  rintro _ ⟨s,hs,rfl⟩ ε he
  obtain ⟨d,w,a,iw,ma,ba,err⟩ := hc s hs ε he
  refine ⟨d,fun j => w j ∘ π,fun n j => a n j ∘ π,
    fun j => (iw j).comp_measurePreserving hp,
    fun n j => (ma n j).comp_measurable (comap_measurable π),
    fun n j => hp.quasiMeasurePreserving.tendsto_ae.eventually (ba n j),fun n => ?_⟩
  let g (y : Y) := ‖s.indicator (fun _ => (1:ℝ)) (V n y) - ∑ j, a n j y * w j y‖
  have mg : AEStronglyMeasurable g ν :=
    ((((measurable_const (a := (1:ℝ))).indicator (hh _ hs)).comp (hv n)).aestronglyMeasurable.sub
      (Finset.aestronglyMeasurable_sum Finset.univ (fun j _ =>
        ((ma n j).mono hq).aestronglyMeasurable.mul (iw j).aestronglyMeasurable))).norm
  have h := integral_map (μ := μ) hp.measurable.aemeasurable
    (show AEStronglyMeasurable g (μ.map π) by rw [hp.map_eq]; exact mg)
  rw [hp.map_eq] at h
  refine le_trans (le_of_eq ?_) (le_trans h.symm.le (err n))
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [g,Set.indicator,Set.mem_preimage,Function.comp_apply,eq]

theorem Tower.pull (t : Tower ν V ⊥ H) (hp : MeasurePreserving π μ ν)
    (hv : ∀ n, Measurable (V n)) (eq : ∀ n x, π (U n x) = V n (π x)) :
    Tower μ U ⊥ (H.comap π) := by
  have mp : Measurable[m,r] π := hp.measurable
  have le {J : MeasurableSpace Y} (hj : J ≤ r) : J.comap π ≤ m :=
    (comap_mono hj).trans (measurable_iff_comap_le.mp mp)
  induction t with
  | base => rw [comap_bot]; exact Tower.base
  | step _ sub hi hc ih =>
    exact ih.step (comap_mono sub) (le hi) (hc.pull (sub.trans hi) hi hp hv eq)
  | limit L _ ih =>
    rw [comap_iSup]
    exact Tower.limit ⟨fun n => (L n).comap π,fun _ _ h => comap_mono (L.mono h),
      fun n => le (L.le n)⟩ ih

def InvariantTop (T : Equiv.Perm Ω) (H : MeasurableSpace Ω) : Prop :=
  ∀ z : ℤ, Measurable[H,H] ⇑(T ^ z)

def distalField (μ : @Measure Ω m) (T : Equiv.Perm Ω) : MeasurableSpace Ω :=
  ⨆ (H : MeasurableSpace Ω) (_ : Tower μ (fun n => T^[n]) ⊥ H) (_ : InvariantTop T H), H

theorem InvariantTop.iSup {α : Sort*} {T : Equiv.Perm Ω} {H : α → MeasurableSpace Ω}
    (h : ∀ i, InvariantTop T (H i)) : InvariantTop T (⨆ i, H i) := by
  intro z
  rw [measurable_iff_comap_le,comap_iSup]
  exact iSup_mono fun i => measurable_iff_comap_le.mp (h i z)

theorem InvariantTop.sup {T : Equiv.Perm Ω} {H K : MeasurableSpace Ω}
    (h : InvariantTop T H) (k : InvariantTop T K) : InvariantTop T (H ⊔ K) := by
  intro z
  rw [measurable_iff_comap_le,comap_sup]
  exact sup_le_sup (measurable_iff_comap_le.mp (h z)) (measurable_iff_comap_le.mp (k z))

theorem InvariantTop.nat {T : Equiv.Perm Ω} {H : MeasurableSpace Ω}
    (h : InvariantTop T H) (n : ℕ) : Measurable[H,H] (T^[n]) := by
  simpa only [zpow_natCast,Equiv.Perm.coe_pow] using h (n:ℤ)

theorem distalField_le (μ : @Measure Ω m) (T : Equiv.Perm Ω) : distalField μ T ≤ m :=
  iSup_le fun _ => iSup_le fun t => iSup_le fun _ => (t.bounds bot_le).2

theorem invariant_distalField (μ : @Measure Ω m) (T : Equiv.Perm Ω) :
    InvariantTop T (distalField μ T) :=
  InvariantTop.iSup fun _ => InvariantTop.iSup fun _ => InvariantTop.iSup fun h => h

variable {T : Equiv.Perm Ω} {S : Equiv.Perm Y}

theorem Tower.le_distalField {J : MeasurableSpace Ω}
    (t : Tower μ (fun n => T^[n]) ⊥ J) (h : InvariantTop T J) :
    J ≤ distalField μ T :=
  le_iSup_of_le J <| le_iSup_of_le t <| le_iSup_of_le h le_rfl

theorem InvariantTop.pull (h : InvariantTop S H) (eq : ∀ x, π (T x) = S (π x)) :
    InvariantTop T (H.comap π) := by
  have e (z : ℤ) : π ∘ ⇑(T^z) = ⇑(S^z) ∘ π := by
    have ep : Function.Semiconj π T S := eq
    have en : Function.Semiconj π ⇑T⁻¹ ⇑S⁻¹ := by
      intro x
      apply S.injective
      simpa using (eq (T⁻¹ x)).symm
    obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg z
    · simpa only [zpow_natCast,Equiv.Perm.coe_pow] using (ep.iterate_right n).comp_eq
    · simpa only [zpow_neg,zpow_natCast,← inv_pow,Equiv.Perm.coe_pow] using
        (en.iterate_right n).comp_eq
  intro z
  rw [measurable_iff_comap_le,comap_comp,e,← comap_comp]
  exact comap_mono (measurable_iff_comap_le.mp (h z))

theorem distalField_comap_le (hp : MeasurePreserving π μ ν) (hs : Pres ν S)
    (eq : ∀ x, π (T x) = S (π x)) :
    (distalField ν S).comap π ≤ distalField μ T := by
  have hv (n : ℕ) : Measurable (S^[n]) := by
    simpa only [zpow_natCast,Equiv.Perm.coe_pow] using (hs (n:ℤ)).measurable
  have e (n : ℕ) : ∀ x, π (T^[n] x) = S^[n] (π x) :=
    Function.Semiconj.iterate_right (show Function.Semiconj π T S from eq) n
  unfold distalField
  simp only [comap_iSup]
  exact iSup_le fun _ => iSup_le fun t => iSup_le fun h =>
    (t.pull hp hv e).le_distalField (h.pull eq)

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
