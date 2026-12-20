import Dynamics.SevenOpLaw

/-! # Equivariance under a measure preserving label action
A simultaneous change of coordinates preserving each edge law
gives commutation on the entire Hilbert space. Inverse identities
only have to hold almost everywhere on the label measure. -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ENNReal
noncomputable section
namespace Dynamics.Joint.Support
open JointRotation.Plane.Shared
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1600

variable {Z : Type} [MeasurableSpace Z] {ξ : Measure Z}
  {f g : Z → Z} (hf : MeasurePreserving f ξ ξ) (hg : MeasurePreserving g ξ ξ)

theorem inverse_pull (inv : ∀ᵐ z ∂ξ, g (f z) = z) (u : Lp ℂ 2 ξ) :
    pull hf (pull hg u) = u := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hf).trans ?_
  filter_upwards [hf.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u hg),
    inv] with z hz iz
  exact hz.trans (congrArg (fun x => u x) iz)

theorem inverse_adjoint (inv : ∀ᵐ z ∂ξ, f (g z) = z) :
    (pull hf)† = pull hg := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [adjoint_inner_left]
  have hi : ⟪pull hg u,pull hg (pull hf v)⟫_ℂ = ⟪u,pull hf v⟫_ℂ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ hg).inner_map_map u (pull hf v)
  rw [inverse_pull hg hf inv] at hi
  exact hi.symm

theorem pull_pair (u v : Lp ℂ 2 ξ) :
    ⟪pull hf u,v⟫_ℂ = ∫ z, ⟪u (f z),v z⟫_ℂ ∂ξ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving u hf] with z hz
  exact congrArg (fun s : ℂ => ⟪s,v z⟫_ℂ) hz

variable [SigmaFinite ξ] {R : Kernel Z Z} [IsMarkovKernel R]

include hg in
theorem edge_equivariant (stat : R ∘ₘ ξ = ξ)
    (inv : ∀ᵐ z ∂ξ, f (g z) = z)
    (pres : (ξ ⊗ₘ R).map (Prod.map f f) = ξ ⊗ₘ R) :
    pull hf * transition ξ R = transition ξ R * pull hf := by
  have a : MeasurePreserving Prod.fst (ξ ⊗ₘ R) ξ := ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have b : MeasurePreserving Prod.snd (ξ ⊗ₘ R) ξ :=
    ⟨measurable_snd,(Measure.snd_compProd _ _).trans stat⟩
  have m : Measurable (Prod.map f f) := hf.measurable.prodMap hf.measurable
  have eq (u v : Lp ℂ 2 ξ) :
      ⟪transition ξ R (pull hf u),pull hf v⟫_ℂ = ⟪transition ξ R u,v⟫_ℂ := by
    have mt : Measurable (fun p : Z × Z => ⟪u p.2,v p.1⟫_ℂ) :=
      ((Lp.stronglyMeasurable u).measurable.comp measurable_snd).inner
        ((Lp.stronglyMeasurable v).measurable.comp measurable_fst)
    rw [edge_inner stat,edge_inner stat]
    conv_rhs => rw [← pres,integral_map m.aemeasurable mt.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [a.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving v hf),
      b.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u hf)] with p hp hq
    exact congrArg₂ (fun s t : ℂ => ⟪s,t⟫_ℂ) hq hp
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  have eq' := eq u (pull hg v)
  have hi : ⟪pull hf (transition ξ R u),pull hf (pull hg v)⟫_ℂ =
      ⟪transition ξ R u,pull hg v⟫_ℂ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ hf).inner_map_map (transition ξ R u) (pull hg v)
  have inj : Function.Injective (pull hg) := (Lp.compMeasurePreservingₗᵢ ℂ _ hg (p := 2)
    (E := ℂ)).injective
  have back : pull hf (pull hg v) = v := inj (inverse_pull hg hf inv _)
  rw [back] at hi eq'
  exact hi.trans eq'.symm


variable {Γ : Type} [AddCommGroup Γ] {σ : Γ → Z → Z}

omit [SigmaFinite ξ] in
theorem action_pull (pres : ∀ j, MeasurePreserving (σ j) ξ ξ)
    (zero : ∀ᵐ z ∂ξ, σ 0 z = z)
    (add : ∀ i j, ∀ᵐ z ∂ξ, σ (i+j) z = σ i (σ j z)) :
    ∃ V : Γ → Lp ℂ 2 ξ ≃ₗᵢ[ℂ] Lp ℂ 2 ξ, (∀ i v, V i v = pull (pres (-i)) v) ∧
      (∀ v, V 0 v = v) ∧ ∀ i j v, V (i+j) v = V i (V j v) := by
  have inv (i : Γ) : ∀ᵐ z ∂ξ, σ i (σ (-i) z) = z := by
    filter_upwards [add i (-i),zero] with z hz ez
    rw [← hz,add_neg_cancel,ez]
  let W (i : Γ) := Lp.compMeasurePreservingₗᵢ ℂ _ (pres (-i)) (p := 2) (E := ℂ)
  have sur (i : Γ) : Function.Surjective (W i) :=
    fun v => ⟨pull (pres i) v,inverse_pull (pres (-i)) (pres i) (inv i) v⟩
  refine ⟨fun i => LinearIsometryEquiv.ofSurjective (W i) (sur i),fun _ _ => rfl,?_,?_⟩
  · intro v
    change pull (pres (-0)) v = v
    simp only [neg_zero]
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
    exact zero.mono fun _ he => congrArg (fun z => v z) he
  · intro i j v
    change pull (pres (-(i+j))) v = pull (pres (-i)) (pull (pres (-j)) v)
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ _).trans
      (EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ _).symm)
    filter_upwards [(pres (-i)).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving v (pres (-j))),add (-j) (-i)] with z hz he
    rw [← neg_add_rev] at he
    exact (congrArg (fun x => v x) he).trans hz.symm

end Dynamics.Joint.Support
