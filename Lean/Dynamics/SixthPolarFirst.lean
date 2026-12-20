import Dynamics.SixthPolarEnd
import Dynamics.SixthPolarControl
import Dynamics.SixthAuditTransfer

/-! # Corner completeness with one actual compressed edge
The stationary diagonal family supplies the sole edge identification.
The remaining inputs are three-coordinate laws and projection
transfers on their original marginal Hilbert spaces. -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped Classical InnerProduct
noncomputable section
namespace Dynamics.JointRotation.Plane.Cut
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1200
open scoped ComplexConjugate Dynamics.JointRotation.Plane.Strong
open Shared
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 180000

variable {Ω X Y V W Z T R D : Type} [MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T] [MeasurableSpace R]
  [MeasurableSpace D] [StandardBorelSpace X] [StandardBorelSpace Y]
  {ν : Measure Ω} [IsProbabilityMeasure ν]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  {α β : Type} {L : α → Type} {N : β → Type}
  [∀ i, MeasurableSpace (L i)] [∀ j, MeasurableSpace (N j)]
  {r : Ω → (∀ i, L i)} {s : Ω → (∀ j, N j)} {i : α} {j : β}
  {p : Z → R → ℂ} {t : (∀ k, L k) → T} {e : (∀ k, N k) → D}
  {z : Ω → R} {μ : Measure (L i)} [IsProbabilityMeasure μ]
  {η : Measure X} {γ : Measure Y} [IsProbabilityMeasure η] [IsProbabilityMeasure γ]
  {x : Ω → X} {y : Ω → Y}
  {F : Edge (L i) η γ}
  {G : T → W →L[ℂ] V} {K : N j → V →L[ℂ] Lp ℂ 2 η}
  {E : D → W →L[ℂ] Lp ℂ 2 γ}
  {C : Submodule ℂ V} {B : Submodule ℂ W} [CompleteSpace C] [CompleteSpace B]
  {Q : Lp ℂ 2 η →L[ℂ] Lp ℂ 2 η} {S : Lp ℂ 2 γ →L[ℂ] Lp ℂ 2 γ}

local instance : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

omit [CompleteSpace V] [CompleteSpace W] [CompleteSpace B] in
theorem Diagonal.first_edge {Y₀ : Type} [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀]
    {g : Y₀ → T → ℂ}
    (h : Diagonal (meet (active μ F.op) Q) (meet (active μ (fun a => (F.op a)†)) S)
      C B ν (fun ω => r ω i) (t ∘ r) (fun ω => s ω j) (e ∘ s) z F.op G K E)
    (hz : Measurable z) (hr : Measurable r) (mt : Measurable t) (me : Measurable e)
    (it : ∀ l l', (∀ k, k ≠ i → l k = l' k) → t l = t l')
    (ie : ∀ l l', (∀ k, k ≠ j → l k = l' k) → e l = e l')
    (ind : ν.map (fun ω => (z ω,t (r ω))) = (ν.map z).prod (ν.map (t ∘ r)))
    (hi : MeasurePreserving (fun ω => r ω i) ν μ)
    (hx : MeasurePreserving x ν η) (hy : MeasurePreserving y ν γ)
    (law : ν.map (fun w => (r w i,x w,y w)) = ν.map (fun w => r w i) ⊗ₘ F.law)
    (pair : ν.map (fun w => (r w i,y w)) = μ.prod γ)
    (hq : Q† = Q) (hs : S† = S) (ss : S ∘L S = S)
    (inter : ∀ᵐ a ∂μ, Q ∘L F.op a = F.op a ∘L S)
    (yg : ∀ y, Measurable (g y)) (zp : CellModel ν z p)
    (M : Lp ℂ 2 η →L[ℂ] Lp ℂ 2 γ →L[ℂ] Lp ℂ 2 μ)
    (P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (test : ∀ f g w, ⟪w,M f g⟫ =
      ∫ ω, conj (cellValue w (r ω i)) * (cellValue f (x ω) * cellValue g (y ω)) ∂ν)
    (trans : ∀ f g, P (M f g) = M f (active μ (fun a => (F.op a)†) (S g)))
    (pi : P ∘L P = P)
    (pr : ∀ w, P w ∈ lineSpan (Set.range fun q : Lp ℂ 2 η × Lp ℂ 2 γ => M q.1 q.2))
    (M₀ : Lp ℂ 2 μ →L[ℂ] Y₀ →L[ℂ] Z) (R₀ : Z →L[ℂ] Z)
    (test₀ : ∀ a b w, ⟪w,M₀ a b⟫ =
      ∫ ω, conj (p w (z ω)) * (cellValue a (r ω i) * g b (t (r ω))) ∂ν)
    (idem : R₀ ∘L R₀ = R₀)
    (left : ∀ a b, R₀ (M₀ a b) = M₀ (P a) b)
    (ran : ∀ w, R₀ w ∈ lineSpan (Set.range fun q : Lp ℂ 2 μ × Y₀ => M₀ q.1 q.2))
    (active₀ : ∀ w, w ∈ splitLines ν z r p i → w ∈ splitLines ν z s p j →
      w ∈ Set.range R₀) :
    ∀ v ∈ Set.range R₀, v ∈ lineSpan
      (Set.range R₀ ∩ splitLines ν z r p i ∩ splitLines ν z s p j) := by
  let A := meet (active μ F.op) Q
  let A' := meet (active μ (fun a => (F.op a)†)) S
  letI : MeasurableSpace A := borel _
  letI : BorelSpace A := ⟨rfl⟩
  letI : SecondCountableTopology A :=
    TopologicalSpace.Subtype.secondCountableTopology (A : Set (Lp ℂ 2 η))
  obtain ⟨lands,proj⟩ := meet_control (spans_active μ F.op)
    (spans_active μ (fun a => (F.op a)†)) hq hs ss inter
  have row : ∀ f g, P (M f g) = M f (A'.orthogonalProjection g) := by
    intro f g
    exact (trans f g).trans (congrArg (M f) (proj g).symm)
  have coeff := F.compressed hx hi hy law pair A A' M test P row
    (hi.quasiMeasurePreserving.ae lands)
  obtain ⟨J,_,_,w,a,_,_,_,eq⟩ := h
  exact J.first_edge hz hr mt me it ie ind hi yg zp
    (F := fun k => cut A A' (F.op k)) (fun v => a (cut A A' (F.op (r w i)) v))
    (eq.mono fun _ h => h.1) M₀ P R₀ _ pi pr coeff test₀ idem left ran active₀

end Dynamics.JointRotation.Plane.Cut
