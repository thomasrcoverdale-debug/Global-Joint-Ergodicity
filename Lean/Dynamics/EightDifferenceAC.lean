import Dynamics.EightAffineWeak
import Dynamics.EightDifferenceLaw
import Dynamics.SixthDiagonalNorm
import Mathlib.MeasureTheory.Group.Prod

/-! # Absolute continuity of rotation limits for differences of two independent draws -/
open MeasureTheory Topology Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Difference
open Offset
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2000

variable {ι : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ}

private theorem rotation_ac (hl : ∀ n, Law (ρ n)) {T : Test (Times ι)}
    (rot : IsRotation T) (ho : AC T.observe ρ T.law) :
    AC T.observe (fun n => delta (ρ n)) T.law := by
  obtain ⟨grp, top, inv, _, _, a, ha⟩ := rot
  intro s hs ν _ hf
  obtain ⟨t, μ, ht, hμ, hm⟩ :=
    weak_extract T.observe (ρ := fun n => ρ (s n)) (fun _ => hl _)
  have hab := ho _ (hs.comp ht) μ hm
  have hd := Affine.double_flat (fun j => hl (s (t j))) hm
  let D : T.space × T.space → T.space := fun p => p.1 / p.2
  have hc : Continuous D := continuous_fst.div' continuous_snd
  have cmp : MeasurePreserving D (T.law.prod T.law) T.law := by
    have hpr : MeasurePreserving Prod.snd (T.law.prod T.law) T.law :=
      ⟨measurable_snd, by simp⟩
    simpa only [D, div_eq_mul_inv, mul_comm, Function.comp_def] using
      hpr.comp (measurePreserving_prod_inv_mul_swap T.law T.law)
  have ident (p : PairTimes ι) :
      T.observe (p.1 - p.2) = D (Prod.map T.observe T.observe p) := by
    change T.observe _ = T.observe p.1 / T.observe p.2
    simp only [ha, Pi.sub_apply, zpow_sub, div_eq_mul_inv, prod_mul_distrib, prod_inv_distrib]
  have e : ν = (μ.prod μ).map D := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    let f : C(T.space, ℝ) := ⟨g, g.continuous⟩
    let F : C(T.space × T.space, ℝ) := ⟨fun p => f (D p), f.continuous.comp hc⟩
    rw [integral_map hc.measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable]
    refine tendsto_nhds_unique ((hf f).comp ht) ((hd F).congr' ?_)
    refine Eventually.of_forall fun j => ?_
    change sample (Prod.map T.observe T.observe) (twice (ρ (s (t j)))) F =
      sample T.observe (delta (ρ (s (t j)))) f
    rw [sample_delta (hl _)]
    simp_rw [ident]
    rfl
  rw [e]
  have habmap := (hab.prod hab).map hc.measurable
  rwa [cmp.map_eq] at habmap

/-- The difference law preserves the original subsequence hypothesis without
    adding an extra assumption on doubled rotation tests. -/
theorem ac (hl : ∀ n, Law (ρ n)) (hac : SubsequenceAC ρ) :
    SubsequenceAC (fun n => delta (ρ n)) := by
  apply countableAC_iff_subsequence.mp
  intro ψ
  exact rotation_ac hl (torusRotation ψ) (countableAC_iff_subsequence.mpr hac ψ)

end Dynamics.JointRotation.Difference
