import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Dynamics.FifthSquareLaw

/-!
# Edge kernels from pairwise independence

Disintegration of a three-cell row gives a two-cell law conditional on
the third entry. Its two marginals are fixed only almost everywhere.
We remove the exceptional parameters on a measurable null set by using
the independent product there. This yields an actual Edge.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared
set_option maxHeartbeats 300000

variable {Ω I X Y : Type} [MeasurableSpace Ω] [MeasurableSpace I]
  [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {i : Ω → I} {x : Ω → X} {y : Ω → Y}
  {α : Measure X} {β : Measure Y} [IsProbabilityMeasure α]

private theorem conditional_side {k : Kernel I Y} [IsMarkovKernel k] {f : Y → X}
    (hi : Measurable i) (hy : Measurable y) (hf : Measurable f)
    (law : μ.map (fun w => (i w,y w)) = μ.map i ⊗ₘ k)
    (pair : μ.map (fun w => (i w,f (y w))) = (μ.map i).prod α) :
    ∀ᵐ t ∂μ.map i, MeasurePreserving f (k t) α := by
  haveI := isProbabilityMeasure_map (μ := μ) hi.aemeasurable
  haveI := Kernel.IsMarkovKernel.map k hf
  have hm : Measurable (Prod.map (id : I → I) f) := measurable_id.prodMap hf
  have eq : μ.map i ⊗ₘ k.map f = (μ.map i ⊗ₘ k).map (Prod.map id f) := by
    ext s hs
    rw [Measure.compProd_apply hs,Measure.map_apply hm hs,Measure.compProd_apply (hm hs)]
    apply lintegral_congr
    intro t
    rw [Kernel.map_apply' k hf t (measurable_prodMk_left hs)]
    rfl
  have E : μ.map i ⊗ₘ k.map f = μ.map i ⊗ₘ Kernel.const I α := by
    rw [eq,← law,Measure.map_map hm (hi.prodMk hy),Measure.compProd_const]
    exact pair
  filter_upwards [Kernel.ae_eq_of_compProd_eq E] with t ht
  rw [Kernel.map_apply _ hf] at ht
  exact ⟨hf,ht⟩

/-- Two product marginals suffice for the existence of a conditional
edge with the prescribed marginal spaces at *every* parameter. -/
theorem edge_exists [StandardBorelSpace Y] [Nonempty X] [Nonempty Y] [IsProbabilityMeasure β]
    (hi : Measurable i) (hx : Measurable x) (hy : Measurable y)
    (left : μ.map (fun w => (i w,x w)) = (μ.map i).prod α)
    (right : μ.map (fun w => (i w,y w)) = (μ.map i).prod β) :
    ∃ F : Edge I α β, μ.map (fun w => (i w,x w,y w)) = μ.map i ⊗ₘ F.law := by
  let ν := μ.map (fun w => (i w,x w,y w))
  let k := ν.condKernel
  have hf : ν.fst = μ.map i := Measure.map_map measurable_fst (hi.prodMk (hx.prodMk hy))
  have law : ν = μ.map i ⊗ₘ k := by rw [← hf]; exact (Measure.disintegrate ν k).symm
  have l := conditional_side hi (hx.prodMk hy) measurable_fst law left
  have r := conditional_side hi (hx.prodMk hy) measurable_snd law right
  let good := fun t => MeasurePreserving Prod.fst (k t) α ∧ MeasurePreserving Prod.snd (k t) β
  have hg : ∀ᵐ t ∂μ.map i, good t := l.and r
  let bad := toMeasurable (μ.map i) {t | ¬ good t}
  have mb : MeasurableSet bad := measurableSet_toMeasurable _ _
  have nb : μ.map i bad = 0 := (measure_toMeasurable _).trans (ae_iff.mp hg)
  let k' := Kernel.piecewise mb (Kernel.const I (α.prod β)) k
  have same : k =ᵐ[μ.map i] k' := by
    filter_upwards [show ∀ᵐ t ∂μ.map i, t ∉ bad from ae_iff.mpr (by simpa using nb)] with t ht
    simp [k',ht,Kernel.piecewise_apply]
  have marg (t : I) : MeasurePreserving Prod.fst (k' t) α ∧ MeasurePreserving Prod.snd (k' t) β := by
    unfold k'
    rw [Kernel.piecewise_apply]
    split
    · exact ⟨⟨measurable_fst,by simp⟩,⟨measurable_snd,by simp⟩⟩
    · rename_i ht
      exact of_not_not (fun hg' => ht (subset_toMeasurable (μ.map i) {s | ¬ good s} hg'))
  exact ⟨⟨k',fun t => (marg t).1,fun t => (marg t).2⟩,
    law.trans (Measure.compProd_congr same)⟩


section Grid
open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

variable {B J C D Z T U V : Type} [MeasurableSpace B] [MeasurableSpace J]
    [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace Z] [MeasurableSpace T]
    [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure Ω) (p : Ω → B) (i : B → I) (j : B → J) (c : B → C) (d : B → D)
    (x : Ω → X) (y : Ω → Y) (z : Ω → Z) (t : Ω → T) (row : Ω → U) (r : U → V)

/-- The ten two-entry marginals needed at one fixed full parameter.
No conditional edge distributions are part of this assertion. -/
structure TenPairs : Prop where
  ix : μ.map (fun w => (i (p w),x w)) = (μ.map (i ∘ p)).prod (μ.map x)
  iy : μ.map (fun w => (i (p w),y w)) = (μ.map (i ∘ p)).prod (μ.map y)
  jz : μ.map (fun w => (j (p w),z w)) = (μ.map (j ∘ p)).prod (μ.map z)
  jt : μ.map (fun w => (j (p w),t w)) = (μ.map (j ∘ p)).prod (μ.map t)
  cx : μ.map (fun w => (c (p w),x w)) = (μ.map (c ∘ p)).prod (μ.map x)
  cz : μ.map (fun w => (c (p w),z w)) = (μ.map (c ∘ p)).prod (μ.map z)
  dy : μ.map (fun w => (d (p w),y w)) = (μ.map (d ∘ p)).prod (μ.map y)
  dt : μ.map (fun w => (d (p w),t w)) = (μ.map (d ∘ p)).prod (μ.map t)
  ri : μ.map (fun w => (r (row w),i (p w))) = (μ.map (r ∘ row)).prod (μ.map (i ∘ p))
  cd : μ.map (fun w => (c (p w),d (p w))) = (μ.map (c ∘ p)).prod (μ.map (d ∘ p))

/-- An actual realization of all four Markov edges, the two conditional
operator identities, and the fixed-square conclusions. The same edges
are used in the triple laws, the rectangle and the active projections. -/
def OperatorSquare : Prop :=
  ∃ (F : Edge I (μ.map x) (μ.map y)) (G : Edge J (μ.map z) (μ.map t))
    (K : Edge C (μ.map x) (μ.map z)) (N : Edge D (μ.map y) (μ.map t)),
    μ.map (fun w => (i (p w),x w,y w)) = μ.map (i ∘ p) ⊗ₘ F.law ∧
    μ.map (fun w => (j (p w),z w,t w)) = μ.map (j ∘ p) ⊗ₘ G.law ∧
    μ.map (fun w => (c (p w),x w,z w)) = μ.map (c ∘ p) ⊗ₘ K.law ∧
    μ.map (fun w => (d (p w),y w,t w)) = μ.map (d ∘ p) ⊗ₘ N.law ∧
    (∀ᵐ b ∂μ.map p, Rect (F.op (i b)) (G.op (j b)) (K.op (c b)) (N.op (d b))) ∧
    let ν := μ.map (i ∘ p)
    let κ := μ.map (c ∘ p)
    let τ := μ.map (d ∘ p)
    let P := active ν F.op
    let Q := active κ K.op
    let R := active τ N.op
    P ∘L Q = Q ∘L P ∧ Spans ν (fun a => Q ∘L F.op a) (P ∘L Q) ∧
    (∀ᵐ a ∂ν, Q ∘L F.op a = F.op a ∘L R) ∧
    ∃ M : Lp ℂ 2 (μ.map x) →L[ℂ] Lp ℂ 2 (μ.map x),
      (∀ᵐ a ∂κ, (K.op a ∘L (K.op a)†) ∘L P = M) ∧
      (∀ᵐ a ∂κ, ∀ u, P u = u → (((K.op a)†) u = 0 ↔ Q u = 0))

variable {μ p i j c d x y z t row r} [IsProbabilityMeasure μ]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace B]
    [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace T] [Nonempty T]
    [StandardBorelSpace I] [StandardBorelSpace C] [StandardBorelSpace D]

theorem TenPairs.operators (pairs : TenPairs μ p i j c d x y z t row r)
    (hp : Measurable p) (hi : Measurable i) (hj : Measurable j) (hc : Measurable c)
    (hd : Measurable d) (hx : Measurable x) (hy : Measurable y) (hz : Measurable z)
    (ht : Measurable t) (hm : Measurable row) (hr : Measurable r)
    (hcd : Measurable[obs row] (fun w => (c (p w),d (p w))))
    (first : Stable μ (obs (i ∘ p)) (obs row) (obs (r ∘ row)))
    (left : Stable μ (obs (fun w => (x w,z w))) (obs p) (obs (c ∘ p)))
    (right : Stable μ (obs (fun w => (y w,t w))) (obs p) (obs (d ∘ p)))
    (av : Stable μ (obs y) (obs p ⊔ obs (fun w => (x w,z w))) (obs (i ∘ p) ⊔ obs x))
    (al : Stable μ (obs t) (obs p ⊔ obs (fun w => (x w,z w))) (obs (j ∘ p) ⊔ obs z))
    (bu : Stable μ (obs x) (obs p ⊔ obs (fun w => (y w,t w))) (obs (i ∘ p) ⊔ obs y))
    (bw : Stable μ (obs z) (obs p ⊔ obs (fun w => (y w,t w))) (obs (j ∘ p) ⊔ obs t)) :
    OperatorSquare μ p i j c d x y z t := by
  haveI : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI := isProbabilityMeasure_map (μ := μ) hp.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) hx.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) hy.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) hz.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) ht.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) (hi.comp hp).aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) (hc.comp hp).aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) (hd.comp hp).aemeasurable
  obtain ⟨F,hF⟩ := edge_exists (hi.comp hp) hx hy pairs.ix pairs.iy
  obtain ⟨G,hG⟩ := edge_exists (hj.comp hp) hz ht pairs.jz pairs.jt
  obtain ⟨K,hK⟩ := edge_exists (hc.comp hp) hx hz pairs.cx pairs.cz
  obtain ⟨N,hN⟩ := edge_exists (hd.comp hp) hy ht pairs.dy pairs.dt
  let L : GroupedLaw (B := B) μ F G K N :=
    ⟨p,i,j,c,d,x,y,z,t,hp,hi,hj,hc,hd,hx,hy,hz,ht,hF,hG,hK,hN⟩
  have rect : ∀ᵐ b ∂μ.map p, Rect (F.op (i b)) (G.op (j b)) (K.op (c b)) (N.op (d b)) :=
    (L.fibres left right av al bu bw).mono fun _ q => q.some.rect
  have law := first.triple (hi.comp hp) hcd (hr.comp (Measurable.of_comap_le le_rfl))
    hm.comap_le pairs.ri pairs.cd
  have ind : (μ.map p).map (fun b => (i b,c b,d b)) =
      (μ.map (i ∘ p)).prod ((μ.map (c ∘ p)).prod (μ.map (d ∘ p))) := by
    rw [Measure.map_map (hi.prodMk (hc.prodMk hd)) hp]
    exact law
  exact ⟨F,G,K,N,hF,hG,hK,hN,rect,fixed_square hi hc hd ind rect⟩

end Grid
end Dynamics.JointRotation.Plane.Shared
