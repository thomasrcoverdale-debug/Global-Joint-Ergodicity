import Dynamics.SixthPolarBlock
import Dynamics.SixthReorder
import Dynamics.SixthAuditFirst
import Dynamics.SixthGrid

/-! # Two orientations give both corner transfers on the actual nine cells.
Use a second ordering to carry the horizontal and vertical projections.
These need not be chosen as measurable functions of the conditioning point. -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped Classical InnerProduct
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared
open Join
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 220000
local instance : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩

private theorem product_idem {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {P Q : U →L[ℂ] U} (hp : P ∘L P = P) (hq : Q ∘L Q = Q) (c : Q ∘L P = P ∘L Q) :
    (P ∘L Q) ∘L (P ∘L Q) = P ∘L Q := by
  rw [comp_assoc,← comp_assoc Q P Q,c,comp_assoc,hq,← comp_assoc,hp]

variable {Ω I J C D X Y Z T R : Type} [MeasurableSpace Ω]
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace C] [MeasurableSpace D]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T]
    [MeasurableSpace R] [StandardBorelSpace X] [StandardBorelSpace Y]
    [StandardBorelSpace Z] [StandardBorelSpace T] [StandardBorelSpace R]
    [StandardBorelSpace Ω] [StandardBorelSpace I] [StandardBorelSpace J]
    [StandardBorelSpace C] [StandardBorelSpace D]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {i : Ω → I} {j : Ω → J}
    {c : Ω → C} {d : Ω → D} {x : Ω → X} {y : Ω → Y} {z : Ω → Z} {t : Ω → T}
    {r : Ω → R}

theorem TwoOrders.block_pair (h : TwoOrders μ i j c d x y z t r)
    (hi : Measurable i) (hj : Measurable j) (hc : Measurable c) (hd : Measurable d)
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) (ht : Measurable t)
    (hr : Measurable r)
    (A B : Lp ℂ 2 (μ.map r) →L[ℂ] Lp ℂ 2 (μ.map r))
    (row : ∀ F : Edge C (μ.map r) (μ.map d),
      μ.map (fun w => (c w,r w,d w)) = μ.map c ⊗ₘ F.law → A = active (μ.map c) F.op)
    (col : ∀ K : Edge J (μ.map r) (μ.map i),
      μ.map (fun w => (j w,r w,i w)) = μ.map j ⊗ₘ K.law → B = active (μ.map j) K.op)
    (support : ∀ v : Lp ℂ 2 (μ.map r), v ∈ blockSplit μ r i j → v ∈ blockSplit μ r c d →
      v ∈ Set.range (fun u => A (B u))) :
    ∀ v, A (B v) ∈ lineSpan (blockSplit μ r c d ∩ blockSplit μ r i j) := by

  haveI := isProbabilityMeasure_map (μ := μ) hi.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) hj.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) hd.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) hx.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) hy.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) ht.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) hr.aemeasurable
  have mi : MeasurePreserving i μ (μ.map i) := ⟨hi,rfl⟩
  have mj : MeasurePreserving j μ (μ.map j) := ⟨hj,rfl⟩
  have mx : MeasurePreserving x μ (μ.map x) := ⟨hx,rfl⟩
  have my : MeasurePreserving y μ (μ.map y) := ⟨hy,rfl⟩
  have mr : MeasurePreserving r μ (μ.map r) := ⟨hr,rfl⟩
  obtain ⟨normal,⟨op,out⟩,xy,iy,dt⟩ := h
  obtain ⟨F,G,K,N,hF,hG,hK,hN,rect,_⟩ := op
  rw [row F hF,col K hK] at support ⊢
  obtain ⟨_,gc,kc,_⟩ := out.cross (F := F.op) (G := G.op) (K := K.op) (N := N.op)
    hc hx hj ht hz (ae_of_ae_map (frame_meas hc hx hj ht).aemeasurable rect)
  let P := active (μ.map x) G.op
  let Q := active (μ.map j) (fun b => (K.op b)†)
  let H := active (μ.map c) F.op
  let V := active (μ.map j) K.op
  let S := active (μ.map t) (fun b => (N.op b)†)
  have spP := spans_active (μ.map x) G.op
  have spQ := spans_active (μ.map j) (fun b => (K.op b)†)
  have spH := spans_active (μ.map c) F.op
  have spV := spans_active (μ.map j) K.op
  have ci : P ∘L Q = Q ∘L P := spP.commute spQ.symm gc
  have cr : V ∘L H = H ∘L V := spV.commute spH.symm kc
  obtain ⟨M,_,test⟩ := cell_contraction mx my mi xy
  obtain ⟨M₀,_,test₀⟩ := cell_contraction mi mj mr normal.2.xy
  have ji : μ.map (fun w => (j w,i w)) = (μ.map j).prod (μ.map i) := by
    have ij : μ.map (fun w => (i w,j w)) = (μ.map i).prod (μ.map j) := normal.2.xy
    rw [← Measure.prod_swap,← ij,Measure.map_map measurable_swap (hi.prodMk hj)]
    rfl
  have hP := G.active_eq mi mx my hG xy M test
  have hV := K.active_eq_first mr mj mi hK normal.2.xy M₀ test₀
  have fixP : ∀ a b, P (M a b) = M a b := by
    intro a b
    unfold P
    rw [hP]
    exact lineProj_fixes _ ((Submodule.span ℂ _).le_orthogonal_orthogonal
      (Submodule.subset_span ⟨(a,b),rfl⟩))
  have fixV : ∀ a b, V (M₀ a b) = M₀ a b := by
    intro a b
    unfold V
    rw [hV]
    exact lineProj_fixes _ ((Submodule.span ℂ _).le_orthogonal_orthogonal
      (Submodule.subset_span ⟨(a,b),rfl⟩))
  have trans : ∀ E : Edge D (μ.map y) (μ.map t),
      μ.map (fun w => (d w,y w,t w)) = μ.map d ⊗ₘ E.law →
      ∀ f g, (Q ∘L P) (M f g) = M f (active (μ.map d) E.op g) := by
    intro E law f g
    rw [comp_apply,fixP,← active_reorder N E hd hy ht hN law dt]
    exact G.transfer mi mx my hG xy M test Q S spQ.symm gc f g
  have left : ∀ a b, (H ∘L V) (M₀ a b) = M₀ ((Q ∘L P) a) b := by
    intro a b
    rw [comp_apply,fixV,comp_apply,K.transfer_first mr mj mi hK ji M₀ test₀ H P spH.symm kc]
    exact (K.drop_first mr mj mi hK ji M₀ test₀ (P a) b).symm
  have pr : ∀ w, (Q ∘L P) w ∈ lineSpan
      (Set.range fun q : Lp ℂ 2 (μ.map x) × Lp ℂ 2 (μ.map y) => M q.1 q.2) := by
    intro w
    rw [← ci,comp_apply]
    unfold P
    rw [hP]
    exact lineProj_range _ _
  have ran : ∀ w, (H ∘L V) w ∈ lineSpan
      (Set.range fun q : Lp ℂ 2 (μ.map i) × Lp ℂ 2 (μ.map j) => M₀ q.1 q.2) := by
    intro w
    rw [← cr,comp_apply]
    unfold V
    rw [hV]
    exact lineProj_range _ _
  have diag := normal.1.diagonal (frame_meas hi hj hc hd) measurable_fst.fst
    measurable_fst.snd measurable_snd.fst measurable_snd.snd hx hy hz ht hr normal.2
  have span := diag.first_edge (frame_meas hi hj hc hd) measurable_fst.fst
    measurable_fst.snd measurable_snd.fst measurable_snd.snd hx hy mr normal.2 iy
    M (Q ∘L P) test trans (product_idem spQ.idem spP.idem ci) pr
    M₀ (H ∘L V) test₀ (product_idem spH.idem spV.idem cr) left ran support
  intro v
  have sub : Set.range (H ∘L V) ∩ blockSplit μ r i j ∩ blockSplit μ r c d ⊆
      blockSplit μ r c d ∩ blockSplit μ r i j := fun _ h => ⟨h.2,h.1.2⟩
  exact Submodule.orthogonal_orthogonal_monotone (Submodule.span_mono sub)
    (span _ ⟨v,rfl⟩)

end Dynamics.JointRotation.Plane.Shared
