import Dynamics.SevenOpLaw
import Dynamics.NextStationaryStrong

/-! # Measurable commuting unitaries on the whole label Hilbert space
The exceptional parameter set is chosen once for all pairs and all
the external symmetries. On that set every transport is the identity. -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap TopologicalSpace
open scoped Classical InnerProductSpace InnerProduct ENNReal
noncomputable section
namespace Dynamics.Joint.Support
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [SecondCountableTopology H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  {Z B I Γ : Type} [MeasurableSpace Z] [MeasurableSpace B] {ξ : Measure Z} [SigmaFinite ξ]
  {μ : Measure B} [IsProbabilityMeasure μ]
  {T : I → Kernel (B × Z) Z} [∀ i, IsMarkovKernel (T i)] {rev : I → I}

private theorem measurable_inner_tests {f : B → H}
    (tests : ∀ v, Measurable fun b => ⟪f b,v⟫_ℂ) : Measurable f := by
  let d := denseSeq H
  let e := fun x : H => fun n => ⟪x,d n⟫_ℂ
  have ce : Continuous e := continuous_pi fun n => continuous_id.inner continuous_const
  have inj : Function.Injective e := by
    intro x y he
    have eq : (fun v => ⟪x,v⟫_ℂ) = (fun v => ⟪y,v⟫_ℂ) :=
      (denseRange_denseSeq _).equalizer (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id) he
    exact ext_inner_right ℂ (congrFun eq)
  exact (ce.measurableEmbedding inj).measurable_comp_iff.mp
    (measurable_pi_lambda _ fun n => tests (d n))

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

open scoped Dynamics.JointRotation.Plane.Strong
variable [MeasurableSpace.CountablyGenerated Z]
    [MeasurableSpace (Lp ℂ 2 ξ)] [BorelSpace (Lp ℂ 2 ξ)]

theorem Edges.unitaries [Countable Γ] (e : Edges ξ μ T rev)
    {S : Set (Lp ℂ 2 ξ →L[ℂ] Lp ℂ 2 ξ)} {Q : Lp ℂ 2 ξ →L[ℂ] Lp ℂ 2 ξ}
    (i₀ : I) (ae : ∀ᵐ t ∂μ, ∀ i, family ξ T i t ∈ S) (laws : Laws S adjoint)
    (symm : Q† = Q) (idp : Q * Q = Q) (sh : ∀ M ∈ S, Shared Q M)
    (V : Γ → Lp ℂ 2 ξ →L[ℂ] Lp ℂ 2 ξ)
    (equiv : ∀ g, ∀ᵐ t ∂μ, ∀ i, V g * family ξ T i t = family ξ T i t * V g) :
    ∃ U : I → B → Lp ℂ 2 ξ ≃ₗᵢ[ℂ] Lp ℂ 2 ξ,
      (∀ i, Measurable (U i)) ∧
      (∀ i j t s, Function.Commute (U i t) (U j s)) ∧
      (∀ g i t, Function.Commute (V g) (U i t)) ∧
      ∀ᵐ t ∂μ, ∀ i v, Q v = v → U i t v = ((family ξ T i t)†) v := by
  have all := ae.and (e.stat.and (e.adj.and (ae_all_iff.mpr equiv)))
  obtain ⟨N,sub,mN,hN⟩ := exists_measurable_superset_of_null (ae_iff.mp all)
  have good (t : B) (ht : t ∉ N) := not_not.mp (mt (fun h => sub (a := t) h) ht)
  have fixed (g : Γ) : V g * Q = Q * V g := by
    obtain ⟨t,ht,_,ad,co⟩ := all.exists
    rw [← (sh _ (ht i₀)).initial,ad,← mul_assoc,co g,mul_assoc,co g,← mul_assoc]
  have make (i : I) (t : B) : ∃ W : Lp ℂ 2 ξ ≃ₗᵢ[ℂ] Lp ℂ 2 ξ,
      ∀ v, W v = if t ∈ N then v else complete Q (family ξ T (rev i) t) v := by
    by_cases ht : t ∈ N
    · exact ⟨LinearIsometryEquiv.refl ℂ _,fun _ => (if_pos ht).symm⟩
    · obtain ⟨U,hu⟩ := complete_unitary (sh _ ((good t ht).1 (rev i))) symm idp
      exact ⟨U,fun v => (hu v).trans (if_neg ht).symm⟩
  choose U hu using make
  refine ⟨U,?_,?_,?_,?_⟩
  · intro i
    apply JointRotation.Plane.Strong.measurable
    intro v
    apply measurable_inner_tests
    intro w
    let f := fun z : Z × Z => ⟪v z.2,w z.1⟫_ℂ
    let K := Kernel.const B ξ ⊗ₖ T (rev i)
    have mf : Measurable f := ((Lp.stronglyMeasurable v).measurable.comp measurable_snd).inner
      ((Lp.stronglyMeasurable w).measurable.comp measurable_fst)
    have mg := (mf.stronglyMeasurable.integral_kernel (κ := K)).measurable
    have eq : (fun t => ⟪U i t v,w⟫_ℂ) = (fun t => if t ∈ N then ⟪v,w⟫_ℂ else
        (∫ z, f z ∂K t) + ⟪v - Q v,w⟫_ℂ) := by
      funext t
      rw [hu]
      by_cases ht : t ∈ N
      · rw [if_pos ht,if_pos ht]
      · rw [if_neg ht,if_neg ht]
        change ⟪family ξ T (rev i) t v + (v - Q v),w⟫_ℂ =
          (∫ z, f z ∂(Kernel.const B ξ ⊗ₖ T (rev i)) t) + _
        rw [inner_add_left,counted_rows,edge_inner ((good t ht).2.1 (rev i))]
    rw [eq]
    exact Measurable.ite mN measurable_const (mg.add measurable_const)
  · intro i j t s v
    simp only [hu]
    by_cases ht : t ∈ N
    · simp [ht]
    by_cases hs : s ∈ N
    · simp [hs]
    simp only [if_neg ht,if_neg hs]
    have a := (good t ht).1 (rev i)
    have b := (good s hs).1 (rev j)
    exact DFunLike.congr_fun (complete_comm (sh _ a) (sh _ b) idp (laws.commutes b a)) v
  · intro g i t v
    simp only [hu]
    by_cases ht : t ∈ N
    · simp [ht]
    simp only [if_neg ht]
    exact DFunLike.congr_fun (complete_external _ ((good t ht).2.2.2 g (rev i)) (fixed g)) v
  · have out : ∀ᵐ t ∂μ, t ∉ N := by simpa [ae_iff] using hN
    filter_upwards [out] with t ht i v hv
    rw [hu,if_neg ht,complete_fixed _ v hv,(good t ht).2.2.1 i]

end Dynamics.Joint.Support
