import Dynamics.FifthMaximalMenu
import Dynamics.FifthMaximalPull

/-! # A canonical maximal invariant tower

Only the fixed left summand needs invariant top for the join induction.
The right tower can pass through arbitrary intermediate fields. To show
the supremum itself is a tower, first maximize the L² subspace. Every
invariant tower then lies in one further compact extension of this
maximizer, because the translates of its events have representatives
measurable in the maximizer.
-/
noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
set_option maxHeartbeats 900000
variable {Ω : Type} {H K : MeasurableSpace Ω} {m : MeasurableSpace Ω}
  {μ : Measure Ω} [IsFiniteMeasure μ] {T : Equiv.Perm Ω} {U : ℕ → Ω → Ω}

theorem Tower.join (tH : Tower μ U ⊥ H) (tK : Tower μ U ⊥ K)
    (hu : ∀ n, MeasurePreserving (U n) μ μ) (inv : ∀ n, Measurable[H,H] (U n)) :
    Tower μ U ⊥ (H ⊔ K) := by
  have hm := (tH.bounds bot_le).2
  induction tK with
  | base => rw [sup_bot_eq]; exact tH
  | step _ sub hi hc ih =>
    exact ih.step (sup_le_sup_left sub H) (sup_le hm hi)
      (hc.join (sub.trans hi) hi hm hu inv)
  | limit L _ ih =>
    rw [sup_iSup]
    exact Tower.limit ⟨fun n => H ⊔ L n,fun _ _ h => sup_le_sup_left (L.mono h) H,
      fun n => sup_le hm (L.le n)⟩ ih

/-- Representatives of the translated indicators alone suffice for a
rank-one relative cover. -/
theorem compactOver_of_L2 (km : K ≤ m) (inv : ∀ n, Measurable[K,K] (U n))
    (inc : ∀ f : Lp ℝ 2 μ, AEStronglyMeasurable[K] f μ → AEStronglyMeasurable[H] f μ) :
    CompactOver μ U H K := by
  intro s hs ε he
  let v (n : ℕ) := (U n ⁻¹' s).indicator (fun _ => (1:ℝ))
  have hv (n) : ∃ g, StronglyMeasurable[H] g ∧ v n =ᵐ[μ] g := by
    let f := indicatorConstLp 2 (km _ (inv n hs)) (measure_ne_top μ _) (1:ℝ)
    have mf : AEStronglyMeasurable[K] f μ :=
      ⟨v n,(@stronglyMeasurable_const _ _ K _ _).indicator (inv n hs),
        indicatorConstLp_coeFn⟩
    obtain ⟨g,mg,eg⟩ := inc f mf
    have ef : ⇑f =ᵐ[μ] v n := indicatorConstLp_coeFn
    exact ⟨g,mg,ef.symm.trans eg⟩
  choose g mg eg using hv
  refine ⟨1,fun _ _ => 1,fun n _ => g n,fun _ => memLp_const _,fun n _ => mg n,?_,?_⟩
  · intro n j
    filter_upwards [eg n] with x hx
    rw [← hx]
    by_cases he : U n x ∈ s <;> simp [v,Set.indicator,he]
  · intro n
    refine le_trans (le_of_eq ?_) (show (0:ℝ) ≤ ε from he.le)
    rw [← integral_zero (μ := μ) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [eg n] with x hx
    simp [← hx,v,Set.indicator]

omit [IsFiniteMeasure μ] in
theorem invariant_bot (T : Equiv.Perm Ω) : InvariantTop T ⊥ := by
  intro z
  rw [measurable_iff_comap_le,MeasurableSpace.comap_bot]

theorem tower_distalField [SeparableSpace (Lp ℝ 2 μ)] (ht : Pres μ T) :
    Tower μ (fun n => T^[n]) ⊥ (distalField μ T) := by
  let A (n : ℕ) := T^[n]
  have ha (n : ℕ) : MeasurePreserving (A n) μ μ := by
    simpa only [A,zpow_natCast,Equiv.Perm.coe_pow] using ht (n:ℤ)
  obtain ⟨J,tJ,hJ,jm,maximal⟩ := Tower.exists_maximal_L2_with μ A (B := ⊥) bot_le
    (InvariantTop T) (invariant_bot T) (fun _ h => InvariantTop.iSup h)
  have le : distalField μ T ≤ compactField jm ha := by
    refine iSup_le fun K => iSup_le fun tK => iSup_le fun hK => ?_
    have km := (tK.bounds bot_le).2
    have both := tJ.join tK ha hJ.nat
    have cover : CompactOver μ A J K := by
      apply compactOver_of_L2 km hK.nat
      rintro f ⟨g,mg,eg⟩
      apply maximal _ le_sup_left both (hJ.sup hK) f
      exact ⟨g,mg.mono le_sup_right,eg⟩
    exact cover.le_compactField jm km ha
  exact tJ.step (tJ.le_distalField hJ) (distalField_le μ T)
    (fun s hs => compact_compactField jm ha s (le s hs))

/-- Every invariant compact extension of the canonical tower is already
contained in the canonical tower, with literal inclusion of fields. -/
theorem le_distalField_of_compact [SeparableSpace (Lp ℝ 2 μ)] (ht : Pres μ T)
    (hk : InvariantTop T K) (km : K ≤ m) (dk : distalField μ T ≤ K)
    (hc : CompactOver μ (fun n => T^[n]) (distalField μ T) K) : K ≤ distalField μ T :=
  ((tower_distalField ht).step dk km hc).le_distalField hk

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
