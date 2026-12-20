import Dynamics.SixthDiagonalCodes
/-! # Removing invisible signal via the first exact span

For this step only, the product of projections only has to land in
the exact span of the first slot. The exact products in the second
tuple need not be named or compared. Even the square condition may
be restricted to pairs where both tensor signals are nonzero. -/
open MeasureTheory ProbabilityTheory Filter Finset ContinuousLinearMap
open scoped Classical InnerProduct InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane Plane.Shared
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1536

variable {I Y Q T : Type} [Fintype I] [MeasurableSpace Y] [MeasurableSpace Q]
   {ξ : Kernel Q (I → Y)} [IsMarkovKernel ξ] {η : I → Kernel Q Y} [∀ i, IsMarkovKernel (η i)]
   {π : Measure Q} {f : I → Y → ℂ} {i : I}

def CrossSpan (i : I) (ρ σ : Measure (I → Y)) (m : Measure Y) : Prop :=
  ∀ v, slotActive ρ m i (slotActive σ m i v) ∈ lineSpan (slotExact ρ m i)

theorem CrossSpan.of_grouped {ρ σ : Measure (I → Y)} {m : Measure Y}
    (h : GroupedCommon (Set.range fun v => slotActive ρ m i (slotActive σ m i v))
      (slotExact ρ m i) (slotExact σ m i)) : CrossSpan i ρ σ m :=
  fun v => Submodule.orthogonal_orthogonal_monotone
    (Submodule.span_mono Set.inter_subset_left) (h.span _ ⟨v,rfl⟩)

omit [IsMarkovKernel ξ] in
theorem exact_span_on_draws {m : Measure Y} [SecondCountableTopology (Lp ℂ 2 m)]
    (marg : ∀ᵐ q ∂π, MeasurePreserving (fun y : I → Y => y i) (ξ q) m)
    (cross : ∀ᵐ p ∂π, ∀ᵐ q ∂π, CrossSpan i (ξ p) (ξ q) m) :
    ∀ᵐ p ∂π, ∀ v, slotActive (ξ p) m i v = v ↔ v ∈ lineSpan (slotExact (ξ p) m i) := by
  let P := fun q => slotActive (ξ q) m i
  let S := fun q => slotExact (ξ q) m i
  have hp : ∀ᵐ q ∂π, (P q)† = P q ∧ P q ∘L P q = P q :=
    marg.mono fun _ h => slotActive_projection h
  have hq : ∀ᵐ q ∂π, (lineProj (S q))† = lineProj (S q) ∧
      P q ∘L lineProj (S q) = lineProj (S q) := by
    filter_upwards [marg] with q h
    constructor
    · simp only [lineProj,adjoint_comp,Submodule.adjoint_orthogonalProjection,
        Submodule.adjoint_subtypeL]
    · exact ContinuousLinearMap.ext fun v =>
        lineSpan_fix (slotActive_exact h) _ (lineProj_range _ v)
  have hs : ∀ᵐ p ∂π, ∀ᵐ q ∂π, lineProj (S p) ∘L (P p ∘L P q) = P p ∘L P q := by
    filter_upwards [cross] with p h
    filter_upwards [h] with q e
    exact ContinuousLinearMap.ext fun v => lineProj_fixes _ (e v)
  filter_upwards [Plane.local_lists hp hq hs] with p e
  intro v
  change P p v = v ↔ v ∈ lineSpan (S p)
  rw [e]
  exact ⟨fun a => a ▸ lineProj_range (S p) v,lineProj_fixes _⟩

def Signal (f : I → Y → ℂ) (ρ : Measure (I → Y)) : Prop :=
  (∫ y, ∏ j, f j (y j) ∂ρ) ≠ 0

def RelevantCross (i : I) (f : I → Y → ℂ)
    (ρ σ : Measure (I → Y)) (m : Measure Y) : Prop :=
  Signal f ρ → Signal f σ → CrossSpan i ρ σ m

variable [StandardBorelSpace Y] [MeasurableSpace T] {ν : Measure T}
   {k : Kernel T Q} {κ : Kernel T Y} [IsMarkovKernel κ]

theorem not_invisible_of_draws (hf : ∀ j, BM (f j))
    (mix : π = k ∘ₘ ν)
    (marg : ∀ᵐ t ∂ν, ∀ᵐ q ∂k t, η i q = κ t ∧
      MeasurePreserving (fun y : I → Y => y i) (ξ q) (κ t))
    (square : ∀ᵐ t ∂ν, ∀ᵐ p ∂k t, ∀ᵐ q ∂k t,
      RelevantCross i f (ξ p) (ξ q) (κ t))
    (sig : ∃ᶠ q in ae π, Signal f (ξ q)) :
    ¬Invisible π ξ η f i := by
  intro inv
  have hm : Measurable (fun y : I → Y => ∏ j, f j (y j)) :=
    univ.measurable_prod fun j _ => (hf j).1.comp (measurable_pi_apply j)
  have hz := measurableSet_eq_fun (hm.stronglyMeasurable.integral_kernel (κ := ξ)).measurable
    (measurable_const (a := (0:ℂ)))
  let A := {q | Signal f (ξ q)}
  have hA : MeasurableSet A := hz.compl
  apply sig
  suffices h : ∀ᵐ q ∂π, (∫ y, ∏ j, f j (y j) ∂ξ q) = 0 from
    h.mono fun _ hq hs => hs hq
  rw [mix,Measure.comp_eq_comp_const_apply]
  apply Kernel.ae_comp_of_ae_ae hz
  change ∀ᵐ t ∂ν, ∀ᵐ q ∂k t, (∫ y, ∏ j, f j (y j) ∂ξ q) = 0
  filter_upwards [marg,square,fibre_transfer mix inv] with t h ht hv
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hc : ∀ᵐ p ∂(k t).restrict A, ∀ᵐ q ∂(k t).restrict A,
      CrossSpan i (ξ p) (ξ q) (κ t) := by
    apply (ae_restrict_iff' hA).mpr
    filter_upwards [ht] with p hp sp
    apply (ae_restrict_iff' hA).mpr
    filter_upwards [hp] with q hq sq
    exact hq sp sq
  have full := exact_span_on_draws (ae_restrict_of_ae (h.mono fun _ hp => hp.2)) hc
  filter_upwards [h,hv,(ae_restrict_iff' hA).mp full] with p hp hn hfull
  by_contra ne
  have bad := (hn ne).2
  rw [hp.1] at bad
  obtain ⟨v,fix,miss⟩ := bad
  exact miss ((hfull ne v).mp fix)

end Dynamics.JointRotation.Join
