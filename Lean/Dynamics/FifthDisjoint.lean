import Dynamics.FifthTensorSplit
import Dynamics.FifthMaximalDecay

/-! # Disjointness of the marked distal factor from the remaining product -/
noncomputable section
open MeasureTheory Filter Finset MeasurableSpace
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
variable {I Ω K : Type} [Fintype I] [mΩ : MeasurableSpace Ω] [mK : MeasurableSpace K]
  [StandardBorelSpace K] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : Measure K} [IsProbabilityMeasure m]
  {p : Ω → I → K} {q : Ω → K} {T : ℕ → Ω → Ω} {S : Equiv.Perm K}

theorem PureRectangles.disjoint (pure : PureRectangles μ m S q p)
    (hp : MeasurePreserving p μ (Measure.pi (fun _ => m)))
    (hq : MeasurePreserving q μ m) (hs : Pres m S)
    (ht : ∀ n, MeasurePreserving (T n) μ μ)
    (eq : ∀ n x i, p (T n x) i = S^[n] (p x i))
    (eq' : ∀ n x, q (T n x) = S^[n] (q x))
    (f : Ω → ℝ) (hf : StronglyMeasurable[MeasurableSpace.pi.comap p] f) :
    μ[f|(distalField m S).comap q] =ᵐ[μ] fun _ => ∫ x, f x ∂μ := by
  let J := MeasurableSpace.pi.comap p
  have ms (n : ℕ) := (natural_pres hs n).measurable
  have mJ (n) : Measurable[J,J] (T n) := by
    rw [measurable_iff_comap_le]
    change (MeasurableSpace.pi.comap p).comap (T n) ≤ J
    rw [comap_comp,← measurable_iff_comap_le]
    have mp : Measurable[J] p := Measurable.of_comap_le le_rfl
    refine measurable_pi_lambda _ fun i => ?_
    simp only [Function.comp_apply,eq]
    exact (ms n).comp ((measurable_pi_apply i).comp mp)
  have tower := (canonical_tower hs).pull hq ms eq'
  let C := (Set.pi Set.univ) '' (Set.pi Set.univ (fun _ : I => {s : Set K | MeasurableSet s}))
  have gen : J = MeasurableSpace.generateFrom (Set.preimage p '' C) := by
    rw [← comap_generateFrom]
    exact congrArg (MeasurableSpace.comap p) generateFrom_pi.symm
  letI : MeasurableSpace Ω := mΩ
  refine tower.disjoint (comap_mono (distalField_le m S)) hq.measurable.comap_le
    hp.measurable.comap_le ht mJ gen (isPiSystem_pi.comap p) ?_ f hf
  rintro _ ⟨_,⟨B,hB,rfl⟩,rfl⟩
  exact product_split hp hq hs eq pure
    (fun _ hA _ mf bf => pureReal_decays hs hA mf ⟨1,ae_of_all _ bf⟩)
    B (fun i => hB i (Set.mem_univ _))

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative

