import Dynamics.SevenOpCounted

/-! # Averaged row domination from two-point independence
Before conditioning on a part, the average transition forgets the
first coordinate. A bounded change of measure on the globals gives
the needed uniform bound after conditioning. -/

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Counted
open Dynamics.Joint.Support Dynamics.JointRotation.Join
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2400

variable {X N Q B : Type} [MeasurableSpace X] [MeasurableSpace N] [MeasurableSpace Q]
  [MeasurableSpace B] {ν : Measure X} [IsProbabilityMeasure ν]
  {x y : Q → X}

theorem product_from_pair (mx : Measurable x) (my : Measurable y)
    {η : Measure Q} {K : Kernel X Q}
    (mix : η = K ∘ₘ ν)
    (point : ∀ᵐ u ∂ν, ∀ᵐ q ∂K u, x q = u)
    (pair : ∀ᵐ u ∂ν, (K u).map y = ν) :
    η.map (fun q => (x q,y q)) = ν.prod ν := by
  ext s hs
  rw [mix,Measure.map_apply (mx.prodMk my) hs,Measure.bind_apply ((mx.prodMk my) hs)
    K.aemeasurable,Measure.prod_apply hs]
  apply lintegral_congr_ae
  filter_upwards [point,pair] with u hp he
  rw [← he,Measure.map_apply my (measurable_prodMk_left hs)]
  apply measure_congr
  filter_upwards [hp] with q hq
  change ((x q,y q) ∈ s) = ((u,y q) ∈ s)
  rw [hq]

variable [StandardBorelSpace X] [StandardBorelSpace Q] [Nonempty Q]
  {π : Kernel B Q} [IsMarkovKernel π]
  {ρ μ : Measure B} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]

theorem mean_independent (mx : Measurable x) (my : Measurable y)
    (hx : ∀ᵐ b ∂ρ, MeasurePreserving x (π b) ν)
    (pair : (π ∘ₘ ρ).map (fun q => (x q,y q)) = ν.prod ν) :
    ∀ᵐ u ∂ν, meanKernel ρ ((givenAt π mx).map y) u = ν := by
  let T := (givenAt π mx).map y
  haveI : IsMarkovKernel T := Kernel.IsMarkovKernel.map _ my
  have m : Measurable (Prod.map (id : X → X) y) := measurable_id.prodMap my
  have h : ν ⊗ₘ meanKernel ρ T = ν ⊗ₘ Kernel.const X ν := by
    rw [Measure.compProd_const,← counted_mixture,← pair]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),Measure.map_apply (mx.prodMk my) hs,
        Measure.bind_apply ((mx.prodMk my) hs) π.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hx] with b hb
    have graph : (π b).map (fun q => (x q,q)) = (π b).map x ⊗ₘ cells (π b) x := cells.graph mx
    have eq := givenAt_cells π b mx
    rw [hb.map_eq] at graph eq
    have eq' := congrArg (fun M : Measure (X × Q) => M (Prod.map (id : X → X) y ⁻¹' s)) graph
    dsimp only at eq'
    rw [Measure.map_apply (show Measurable (fun q => (x q,q)) from mx.prodMk measurable_id) (m hs), Measure.compProd_apply (m hs)] at eq'
    refine Eq.trans ?_ eq'.symm
    rw [Kernel.compProd_apply hs,Kernel.const_apply]
    apply lintegral_congr_ae
    filter_upwards [eq] with u hu
    unfold T
    rw [Kernel.map_apply' _ my _ (measurable_prodMk_left hs),hu]
    rfl
  exact Kernel.ae_eq_of_compProd_eq h

theorem first_bound {Y : Q × N → X × N} {D : N → Set X}
    (mx : Measurable x) (my : Measurable y) (mY : Measurable Y)
    (fst : ∀ q n, (Y (q,n)).1 = y q)
    (hx : ∀ᵐ b ∂ρ, MeasurePreserving x (π b) ν)
    (pair : (π ∘ₘ ρ).map (fun q => (x q,y q)) = ν.prod ν)
    {c : ℝ≥0∞} (change : μ ≤ c • ρ) :
    ∀ᵐ z ∂law ν D, (meanKernel μ (globalMove π mx mY) z).map Prod.fst ≤ c • ν := by
  apply ae_restrict_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (mean_independent mx my hx pair)] with z hz
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply measurable_fst hs,meanKernel_apply μ _ _ (measurable_fst hs),
      Measure.smul_apply,← hz,meanKernel_apply ρ _ _ hs]
  refine le_trans (lintegral_mono' change (le_refl _)) ?_
  rw [lintegral_smul_measure]
  apply mul_le_mul_left'
  apply lintegral_mono
  intro b
  dsimp only
  rw [globalMove_apply,Measure.map_apply (show Measurable (fun q => Y (q,z.2)) from mY.comp measurable_prodMk_right) (measurable_fst hs),
    Kernel.map_apply' _ my _ hs]
  have eq : (fun q => Y (q,z.2)) ⁻¹' (Prod.fst ⁻¹' s) = y ⁻¹' s := by
    ext q
    simp [fst]
  rw [eq]

end Dynamics.Joint.Strip.Labels.Counted
