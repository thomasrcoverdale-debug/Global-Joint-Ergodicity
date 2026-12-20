import Dynamics.FifthMaximalJoin

/-!
# Distal disjointness inside a stationary joining

Represent each event of a generating π-system by a finite sum of tests
with scalar correlation decay and a remainder already independent of the
opposite field. At a compact step, independence one level down makes
every conditional pair correlation constant, so that scalar decay is
enough to use the relative orthogonality lemma.
-/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
set_option maxHeartbeats 900000
variable {Ω : Type} {H K J R : MeasurableSpace Ω} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {T : ℕ → Ω → Ω} {C : Set (Set Ω)}

def GeneratorSplit (μ : @Measure Ω m) (T : ℕ → Ω → Ω) (J R : MeasurableSpace Ω)
    (s : Set Ω) : Prop :=
  ∃ d : ℕ, ∃ g : Fin d → Ω → ℝ, (∀ j, StronglyMeasurable[J] (g j)) ∧
    (∀ j, ∃ B : ℝ, ∀ᵐ x ∂μ, ‖g j x‖ ≤ B) ∧
    (∀ j k, Decays (fun n => ‖∫ x, g j (T n x) * g j (T k x) ∂μ‖)) ∧
    μ[s.indicator (fun _ => (1:ℝ)) - ∑ j, g j|R] =ᵐ[μ] fun _ => μ.real s

variable [IsProbabilityMeasure μ]

theorem condition_generators (hm : H ≤ m) (jm : J ≤ m)
    (hgen : J = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    (ind : ∀ s ∈ C, μ[s.indicator (fun _ => (1:ℝ))|H] =ᵐ[μ] fun _ => μ.real s)
    (f : Ω → ℝ) (hf : StronglyMeasurable[J] f) :
    μ[f|H] =ᵐ[μ] fun _ => ∫ x, f x ∂μ := by
  by_cases hi : Integrable f μ
  swap
  · rw [condExp_of_not_integrable hi,integral_undef hi]
    exact EventuallyEq.rfl
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hi
    (fun _ _ _ => integrable_const _) ?_ stronglyMeasurable_const.aestronglyMeasurable).symm
  intro t ht _
  have law : (μ.restrict t).trim jm = μ t • μ.trim jm := by
    refine ext_of_generate_finite C hgen hpi ?_ ?_
    · intro s hs
      have js : MeasurableSet[J] s := hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hs
      have ms := jm _ js
      have int := setIntegral_condExp (μ := μ) hm ((integrable_const (1:ℝ)).indicator ms) ht
      have eq := (integral_congr_ae (ae_restrict_of_ae (ind s hs))).symm.trans int
      rw [setIntegral_const,setIntegral_indicator ms,setIntegral_const,smul_eq_mul,
        smul_eq_mul,mul_one] at eq
      rw [trim_measurableSet_eq jm js,Measure.restrict_apply ms,Measure.smul_apply,
        trim_measurableSet_eq jm js,smul_eq_mul]
      apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
      rw [ENNReal.toReal_mul,Set.inter_comm]
      exact eq.symm
    · rw [trim_measurableSet_eq jm MeasurableSet.univ,Measure.restrict_apply_univ,
        Measure.smul_apply,trim_measurableSet_eq jm MeasurableSet.univ,smul_eq_mul,
        measure_univ,mul_one]
  rw [setIntegral_const,integral_trim (μ := μ.restrict t) jm hf,law,integral_smul_measure,
    ← integral_trim jm hf]
  rfl

theorem GeneratorSplit.compact_step {s : Set Ω} (hs : GeneratorSplit μ T J R s)
    (ms : MeasurableSet[m] s) (hr : H ≤ R) (rm : R ≤ m) (km : K ≤ m) (jm : J ≤ m)
    (ht : ∀ n, MeasurePreserving (T n) μ μ) (hJ : ∀ n, Measurable[J,J] (T n))
    (hc : CompactOver μ T K H)
    (ind : ∀ f : Ω → ℝ, StronglyMeasurable[J] f → μ[f|K] =ᵐ[μ] fun _ => ∫ x, f x ∂μ) :
    μ[s.indicator (fun _ => (1:ℝ))|H] =ᵐ[μ] fun _ => μ.real s := by
  obtain ⟨d,g,mg,bg,dec,pure⟩ := hs
  have hm := hr.trans rm
  have ig (j) : Integrable (g j) μ := by
    obtain ⟨B,b⟩ := bg j
    exact (integrable_const B).mono' ((mg j).mono jm).aestronglyMeasurable b
  have z (j) : μ[g j|H] =ᵐ[μ] 0 := by
    have row : RowMix μ T K (g j) := by
      intro k
      have e (n : ℕ) : (∫ x, ‖μ[(g j ∘ T n) * (g j ∘ T k)|K] x‖ ∂μ) =
          ‖∫ x, g j (T n x) * g j (T k x) ∂μ‖ := by
        have a := ind _ (((mg j).comp_measurable (hJ n)).mul ((mg j).comp_measurable (hJ k)))
        refine (integral_congr_ae (a.fun_comp norm)).trans ?_
        simp [Function.comp_apply,measureReal_def]
      simp only [e]
      exact dec j k
    exact row.orthogonal km hm ht hc ((mg j).mono jm) (bg j)
  have low := (condExp_condExp_of_le hr rm).symm.trans
    (condExp_congr_ae (m := H) pure)
  rw [condExp_const hm] at low
  have all : ∀ᵐ x ∂μ, ∀ j, μ[g j|H] x = 0 := ae_all_iff.mpr z
  have sub := condExp_sub ((integrable_const (1:ℝ)).indicator ms)
    (integrable_finset_sum' univ (fun j _ => ig j)) H
  filter_upwards [all,low,sub,condExp_finset_sum (s := univ) (fun j _ => ig j) H]
    with x hx hl hs hsum
  simp only [hs,Pi.sub_apply,hsum,Finset.sum_apply,hx,sum_const_zero,sub_zero] at hl
  exact hl

theorem Tower.disjoint (t : Tower μ T ⊥ H) (hr : H ≤ R) (rm : R ≤ m) (jm : J ≤ m)
    (ht : ∀ n, MeasurePreserving (T n) μ μ) (hJ : ∀ n, Measurable[J,J] (T n))
    (hgen : J = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    (split : ∀ s ∈ C, GeneratorSplit μ T J R s) (f : Ω → ℝ) (hf : StronglyMeasurable[J] f) :
    μ[f|H] =ᵐ[μ] fun _ => ∫ x, f x ∂μ := by
  induction t generalizing f with
  | base => rw [condExp_bot]
  | step t sub _ hc ih =>
    refine condition_generators (hr.trans rm) jm hgen hpi ?_ f hf
    intro s hs
    have js : MeasurableSet[J] s := hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hs
    exact (split s hs).compact_step (jm _ js) hr rm (t.bounds bot_le).2 jm ht hJ hc
      (ih (sub.trans hr))
  | limit L _ ih =>
    have all : ∀ᵐ x ∂μ, ∀ n, μ[f|L n] x = ∫ y, f y ∂μ :=
      ae_all_iff.mpr fun n => ih n ((le_iSup L n).trans hr) f hf
    filter_upwards [all,tendsto_ae_condExp (ℱ := L) (μ := μ) f] with x hx lim
    exact tendsto_nhds_unique (lim.congr hx) tendsto_const_nhds

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
