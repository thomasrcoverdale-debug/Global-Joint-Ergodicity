import Dynamics.SixthAuditSlices

/-! # From a stationary family to corner completeness
This uses exactly the first identification in Stationary.from_rectangle. -/
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Plane.Stationary.Family
open scoped Dynamics.JointRotation.Plane.Strong
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1536

variable {Ω H V Y Z T R D : Type} [MeasurableSpace Ω]
  [MeasurableSpace T] [MeasurableSpace R] [MeasurableSpace D]
  {ν : Measure Ω} [IsProbabilityMeasure ν]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  {α β : Type} {L : α → Type} {N : β → Type}
  [∀ i, MeasurableSpace (L i)] [∀ j, MeasurableSpace (N j)]
  {r : Ω → (∀ i, L i)} {s : Ω → (∀ j, N j)} {i : α} {j : β}
  {p : Z → R → ℂ} {g : Y → T → ℂ}
  {t : (∀ k, L k) → T} {e : (∀ k, N k) → D}
  {z : Ω → R} {μ : Measure (L i)} [IsProbabilityMeasure μ]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

theorem first_edge
    (J : Family ν (fun ω => r ω i) (t ∘ r) (fun ω => s ω j) (e ∘ s) z (Strong.U H))
    (hz : Measurable z) (hr : Measurable r) (mt : Measurable t) (me : Measurable e)
    (it : ∀ l l', (∀ k, k ≠ i → l k = l' k) → t l = t l')
    (ie : ∀ l l', (∀ k, k ≠ j → l k = l' k) → e l = e l')
    (ind : ν.map (fun ω => (z ω,t (r ω))) = (ν.map z).prod (ν.map (t ∘ r)))
    (hx : MeasurePreserving (fun ω => r ω i) ν μ)
    (yg : ∀ y, Measurable (g y)) (zp : CellModel ν z p)
    {F : L i → V →L[ℂ] H} (B : V → H)
    (first : ∀ᵐ ω ∂ν, ∀ v, J.op (J.a (r ω i)) (B v) = F (r ω i) v)
    (M : Lp ℂ 2 μ →L[ℂ] Y →L[ℂ] Z)
    (P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (R₀ : Z →L[ℂ] Z)
    (T₀ : Set (Lp ℂ 2 μ)) (pi : P ∘L P = P) (pr : ∀ w, P w ∈ lineSpan T₀)
    (proj : ∀ w ∈ T₀, ∃ (a : H) (v : V), ∀ᵐ ω ∂ν,
      cellValue (P w) (r ω i) = ⟪a,F (r ω i) v⟫)
    (test : ∀ x y w, ⟪w,M x y⟫ =
      ∫ ω, conj (p w (z ω)) * (cellValue x (r ω i) * g y (t (r ω))) ∂ν)
    (idem : R₀ ∘L R₀ = R₀)
    (left : ∀ x y, R₀ (M x y) = M (P x) y)
    (ran : ∀ w, R₀ w ∈ lineSpan (Set.range fun q : Lp ℂ 2 μ × Y => M q.1 q.2))
    (active : ∀ w, w ∈ splitLines ν z r p i → w ∈ splitLines ν z s p j →
      w ∈ Set.range R₀) :
    ∀ v ∈ Set.range R₀, v ∈ lineSpan
      (Set.range R₀ ∩ splitLines ν z r p i ∩ splitLines ν z s p j) := by
  have row : PhaseSquare ν J.op (fun ω => r ω i) (t ∘ r) z J.a J.b J.f := by
    refine ⟨J.ma,J.mb,J.mf,?_⟩
    filter_upwards [J.row] with ω h
    exact fun v => congrArg (fun A : Strong.U H => A v) h
  have col : PhaseSquare ν J.op (fun ω => s ω j) (id ∘ s) z J.c (J.e ∘ e) J.f := by
    refine ⟨J.mc,J.me.comp me,J.mf,?_⟩
    filter_upwards [J.col] with ω h
    exact fun v => congrArg (fun A : Strong.U H => A v) h
  have xp := first_edge_span hx (fun u => J.op (J.a u))
    (fun v => (J.measurable_op v).comp J.ma) (fun u v => (J.a u).val.norm_map v)
    B first P T₀ pi pr proj
  refine grouped_one_input J.measurable_op J.inner_op J.commute_op J.V J.measurable_V
    J.stationary_op hz hr mt it ?_ row col ind (lp_cell_model hx) yg zp M P R₀ test
    idem left xp ran active
  intro l l' h
  exact congrArg J.e (ie l l' h)

end Dynamics.JointRotation.Plane.Stationary.Family
