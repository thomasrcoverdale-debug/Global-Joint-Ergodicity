import Dynamics.SixthPolarTwo

/-! # From grouped diagonal coordinates to a span of simultaneous exact products.
The remaining transfer inputs involve the original cell contractions. -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped Classical InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared
open Cut Join
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 180000
variable {Ω B I J C D X Y Z T R : Type} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace C] [MeasurableSpace D]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T]
    [MeasurableSpace R] [StandardBorelSpace X] [StandardBorelSpace Y]
    [StandardBorelSpace Z] [StandardBorelSpace T]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Ω → B} {i : B → I} {j : B → J}
    {c : B → C} {d : B → D} {x : Ω → X} {y : Ω → Y} {z : Ω → Z} {t : Ω → T}
    {corner : Ω → R}

local instance : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
variable [StandardBorelSpace Ω] [StandardBorelSpace I] [StandardBorelSpace J]
  [StandardBorelSpace C] [StandardBorelSpace D] {τ : Measure R} [IsProbabilityMeasure τ]
local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

theorem DiagonalSquare.first_edge (h : DiagonalSquare μ p i j c d x y z t corner)
    (hp : Measurable p) (hi : Measurable i) (hj : Measurable j) (hc : Measurable c)
    (hd : Measurable d) (hx : Measurable x) (hy : Measurable y)
    (hcorner : MeasurePreserving corner μ τ)
    (outside : OutsideLaw μ (i ∘ p) (j ∘ p) (c ∘ p) (d ∘ p) corner)
    (pair : μ.map (fun w => (i (p w),y w)) = (μ.map (i ∘ p)).prod (μ.map y))
    (M : Lp ℂ 2 (μ.map x) →L[ℂ] Lp ℂ 2 (μ.map y) →L[ℂ] Lp ℂ 2 (μ.map (i ∘ p)))
    (P : Lp ℂ 2 (μ.map (i ∘ p)) →L[ℂ] Lp ℂ 2 (μ.map (i ∘ p)))
    (test : ∀ f g w, ⟪w,M f g⟫ =
      ∫ ω, conj (cellValue w (i (p ω))) * (cellValue f (x ω) * cellValue g (y ω)) ∂μ)
    (trans : ∀ N : Edge D (μ.map y) (μ.map t),
      μ.map (fun w => (d (p w),y w,t w)) = μ.map (d ∘ p) ⊗ₘ N.law →
      ∀ f g, P (M f g) = M f (active (μ.map (d ∘ p)) N.op g))
    (pi : P ∘L P = P)
    (pr : ∀ w, P w ∈ lineSpan (Set.range fun q : Lp ℂ 2 (μ.map x) × Lp ℂ 2 (μ.map y) => M q.1 q.2))
    (M₀ : Lp ℂ 2 (μ.map (i ∘ p)) →L[ℂ] Lp ℂ 2 (μ.map (j ∘ p)) →L[ℂ] Lp ℂ 2 τ)
    (R₀ : Lp ℂ 2 τ →L[ℂ] Lp ℂ 2 τ)
    (test₀ : ∀ a b w, ⟪w,M₀ a b⟫ =
      ∫ ω, conj (cellValue w (corner ω)) * (cellValue a (i (p ω)) * cellValue b (j (p ω))) ∂μ)
    (idem : R₀ ∘L R₀ = R₀)
    (left : ∀ a b, R₀ (M₀ a b) = M₀ (P a) b)
    (ran : ∀ w, R₀ w ∈ lineSpan (Set.range fun q :
      Lp ℂ 2 (μ.map (i ∘ p)) × Lp ℂ 2 (μ.map (j ∘ p)) => M₀ q.1 q.2))
    (active₀ : ∀ w, w ∈ blockSplit μ corner (i ∘ p) (j ∘ p) → w ∈ blockSplit μ corner (c ∘ p) (d ∘ p) →
      w ∈ Set.range R₀) :
    ∀ v ∈ Set.range R₀, v ∈ lineSpan
      (Set.range R₀ ∩ blockSplit μ corner (i ∘ p) (j ∘ p) ∩ blockSplit μ corner (c ∘ p) (d ∘ p)) := by
  haveI : Nonempty Ω := ⟨(ae_of_all μ fun _ => trivial).exists.choose⟩
  haveI : Nonempty I := Nonempty.map (i ∘ p) inferInstance
  haveI : Nonempty C := Nonempty.map (c ∘ p) inferInstance
  haveI := isProbabilityMeasure_map (μ := μ) hx.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) hy.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) (hi.comp hp).aemeasurable
  obtain ⟨F,G,K,N,hF,_,_,hN,rect,diag⟩ := h
  have inter := (outside.cross (F := F.op) (G := G.op) (K := K.op) (N := N.op)
    (hi.comp hp) (hj.comp hp) (hc.comp hp) (hd.comp hp) hcorner.measurable
    (ae_of_ae_map hp.aemeasurable rect)).1
  have hq := spans_active (μ.map (c ∘ p)) K.op
  have hs := spans_active (μ.map (d ∘ p)) N.op
  have mi : MeasurePreserving (i ∘ p) μ (μ.map (i ∘ p)) := ⟨hi.comp hp,rfl⟩
  have mx : MeasurePreserving x μ (μ.map x) := ⟨hx,rfl⟩
  have my : MeasurePreserving y μ (μ.map y) := ⟨hy,rfl⟩
  have tr := fun f g => (trans N hN f g).trans
    (F.drop mx mi my hF pair M test f (active (μ.map (d ∘ p)) N.op g)).symm
  rw [← pack_split,← pack_split (x := c ∘ p)] at active₀ ⊢
  apply Cut.Diagonal.first_edge (i := false) (j := false) (L := Two I J) (N := Two C D)
    (r := pack (i ∘ p) (j ∘ p)) (s := pack (c ∘ p) (d ∘ p))
    (t := Cut.last) (e := Cut.last) (F := F) (G := G.op) (K := K.op) (E := N.op)
    (g := cellValue) diag hcorner.measurable (pack_meas (hi.comp hp) (hj.comp hp))
    last_meas last_meas last_other last_other outside.zy mi mx my hF pair
    hq.symm hs.symm hs.idem inter cellValue_measurable (lp_cell_model hcorner)
    M P test tr pi pr M₀ R₀ test₀ idem left ran active₀

end Dynamics.JointRotation.Plane.Shared
