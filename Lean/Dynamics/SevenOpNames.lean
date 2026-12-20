import Dynamics.SevenOpAction
import Dynamics.SevenOpFamily

/-! # Isolated names from the two counted edge laws
The hypotheses at this stage concern only measures and their kernels.
The assertion includes the action and the measurable transports, both
of which act by globally commuting unitaries on the name space. -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap TopologicalSpace
open scoped Classical InnerProductSpace InnerProduct ENNReal
noncomputable section
namespace Dynamics.Joint.Support
open JointRotation.Plane.Shared Strip.Labels
open scoped Dynamics.JointRotation.Plane.Strong
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 2200
set_option synthInstance.maxHeartbeats 230000

variable {Z B I Γ X : Type} [MeasurableSpace Z] [MeasurableSpace B] [MeasurableSpace X]
    {ξ : Measure Z} [SigmaFinite ξ] [MeasurableSpace.CountablyGenerated Z]
    [MeasurableSpace (Lp ℂ 2 ξ)] [BorelSpace (Lp ℂ 2 ξ)] [MeasurableSingletonClass Z]
    {μ : Measure B} [IsProbabilityMeasure μ] {ν : Measure X}
    {K : Kernel X Z} {J : X → Type} {lab : ∀ x, J x → Z}
    {T : I → Kernel (B × Z) Z} [∀ i, IsMarkovKernel (T i)] {rev : I → I}
    [Countable I] [AddCommGroup Γ] [Countable Γ] {σ : Γ → Z → Z}

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

/-- Geometric conclusion used by the lattice argument. -/
def Named (ξ : Measure Z) [SigmaFinite ξ] [MeasurableSpace.CountablyGenerated Z]
    [MeasurableSpace (Lp ℂ 2 ξ)] (μ : Measure B) (ν : Measure X)
    (T : I → Kernel (B × Z) Z) (lab : ∀ x, J x → Z) (σ : Γ → Z → Z) : Prop :=
  ∃ (w : Z → Lp ℂ 2 ξ) (U : I → B → Lp ℂ 2 ξ ≃ₗᵢ[ℂ] Lp ℂ 2 ξ)
    (V : Γ → Lp ℂ 2 ξ ≃ₗᵢ[ℂ] Lp ℂ 2 ξ), Measurable w ∧
    (∀ i, Measurable (U i)) ∧
    (∀ i j t s, Function.Commute (U i t) (U j s)) ∧
    (∀ g i t, Function.Commute (V g) (U i t)) ∧
    (∀ v, V 0 v = v) ∧ (∀ g k v, V (g+k) v = V g (V k v)) ∧
    (∃ h : Lp ℂ 2 ξ → ℝ, Continuous h ∧ ∀ᵐ u ∂ν,
      (∀ a, 0 < h (w (lab u a))) ∧ Summable (fun a => (h (w (lab u a))) ^ 2) ∧
      ∀ j, {i | w (lab u i) = w (lab u j)}.Finite ∧
        ∃ r > (0:ℝ), ∀ i, dist (w (lab u i)) (w (lab u j)) < r →
          w (lab u i) = w (lab u j)) ∧
    (∀ᵐ t ∂μ, ∀ i, ∀ᵐ z ∂ξ ⊗ₘ atGlobal (T i) t, w z.2 = U i t (w z.1)) ∧
    ∀ᵐ z ∂ξ, ∀ g, w (σ g z) = V g (w z)

theorem Edges.names (e : Edges ξ μ T rev) (i₀ : I)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (bound : ∀ᵐ z ∂ξ, meanKernel μ (T i₀) z ≤ c • ξ)
    (law : K ∘ₘ ν = ξ) (rows : ∀ᵐ u ∂ν, K u = Measure.sum (fun i => Measure.dirac (lab u i)))
    (pres : ∀ g, MeasurePreserving (σ g) ξ ξ)
    (zero : ∀ᵐ z ∂ξ, σ 0 z = z)
    (add : ∀ i j, ∀ᵐ z ∂ξ, σ (i+j) z = σ i (σ j z))
    (equiv : ∀ g, ∀ᵐ t ∂μ, ∀ i, (ξ ⊗ₘ atGlobal (T i) t).map (Prod.map (σ g) (σ g))
      = ξ ⊗ₘ atGlobal (T i) t) : Named ξ μ ν T lab σ := by
  have inv (g : Γ) : ∀ᵐ z ∂ξ, σ g (σ (-g) z) = z := by
    filter_upwards [add g (-g),zero] with z h k
    rw [← h,add_neg_cancel,k]
  obtain ⟨V,ev,vzero,vadd⟩ := action_pull pres zero add
  obtain ⟨S,Q,ae,laws,symm,idp,sh,left,right,comm⟩ := e.common i₀
  have ec (g : Γ) : ∀ᵐ t ∂μ, ∀ i,
      pull (pres g) * family ξ T i t = family ξ T i t * pull (pres g) := by
    filter_upwards [e.stat,equiv g] with t ht he i
    exact edge_equivariant (pres g) (pres (-g)) (ht i) (inv g) (he i)
  obtain ⟨U,mu,cu,cv,eu⟩ := e.unitaries i₀ ae laws symm idp sh (fun g => pull (pres g)) ec
  have st := mean_stat (e.stat.mono fun _ ht => ht i₀)
  obtain ⟨w,mw,row,qw,coord,tr⟩ := Names.transport_isolation (Ω := Z × Z)
    hc bound st law rows (transition_apply st) left right symm
  refine ⟨w,U,V,mw,mu,cu,?_,vzero,vadd,coord,?_,?_⟩
  · intro g i t x
    simp only [ev]
    exact cv (-g) i t x
  · filter_upwards [ae,eu,e.stat] with t ht he hs i
    have a : MeasurePreserving Prod.fst (ξ ⊗ₘ atGlobal (T i) t) ξ :=
      ⟨measurable_fst,Measure.fst_compProd _ _⟩
    have b : MeasurePreserving Prod.snd (ξ ⊗ₘ atGlobal (T i) t) ξ :=
      ⟨measurable_snd,(Measure.snd_compProd _ _).trans (hs i)⟩
    have step := tr _ _ _ _ a b (edge_inner (hs i)) (sh _ (ht i)).norm (comm _ (ht i))
    filter_upwards [step,a.quasiMeasurePreserving.ae qw] with z hz eq
    exact hz.trans (he i _ eq).symm
  · apply ae_all_iff.mpr
    intro g
    have cm := (e.average i₀).comm ((ec g).mono fun _ he => he i₀)
    have step := Names.transport (MeasurePreserving.id ξ) (pres g) (pull_pair (pres g))
      (fun _ => Lp.norm_compMeasurePreserving _ _) cm row
    filter_upwards [step] with z hz
    rw [ev,← inverse_adjoint (pres g) (pres (-g)) (inv g)]
    exact hz

end Dynamics.Joint.Support
