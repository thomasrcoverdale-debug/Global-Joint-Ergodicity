import Dynamics.FifthSquare

/-!
# From the grouped laws to a fixed square

The observations are ordinary random variables on a single probability
space. The outside label p comprises the first row and first column.
The displayed arrays use i,j as row parameters and c,d as column
parameters. No fibre laws or operator identities are assumed.
-/
open MeasureTheory ProbabilityTheory Filter Set ContinuousLinearMap
open scoped Classical InnerProduct InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared
open Join Join.Saturation.Inverse

set_option maxHeartbeats 180000
set_option synthInstance.maxSize 1024

section Regression
variable {Ω B X Y Z I : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace I] [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    [Nonempty Y] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Ω → B} {i : B → I}
    {x : Ω → X} {y : Ω → Y} {z : Ω → Z}

/-- The second conditional law in the grouped square can be disintegrated
over the outside tuple. The outside row label i is a function of p. -/
theorem on_column (hp : Measurable p) (hi : Measurable i) (hx : Measurable x)
    (hy : Measurable y) (hz : Measurable z)
    (h : Stable μ (obs y) (obs p ⊔ obs (fun w => (x w,z w))) (obs (i ∘ p) ⊔ obs x)) :
    ∀ᵐ b ∂μ.map p, Stable (cells μ p b) (obs y) (obs (fun w => (x w,z w))) (obs x) := by
  have small : obs (i ∘ p) ≤ obs p := (hi.comp (Measurable.of_comap_le le_rfl)).comap_le
  have hh : obs p ⊔ obs x ≤ obs p ⊔ obs (fun w => (x w,z w)) := by
    rw [obs_pair]
    exact sup_le_sup le_rfl le_sup_left
  have st := h.trim (sup_le hp.comap_le (hx.prodMk hz).comap_le) le_rfl hh
    (sup_le_sup small le_rfl)
  have res := Stable.on_cells (x := y) (y := fun w => (x w,z w)) (e := Prod.fst) hp hy (hx.prodMk hz) measurable_fst st
  exact res

theorem on_column_snd (hp : Measurable p) (hi : Measurable i) (hx : Measurable x)
    (hy : Measurable y) (hz : Measurable z)
    (h : Stable μ (obs y) (obs p ⊔ obs (fun w => (x w,z w))) (obs (i ∘ p) ⊔ obs z)) :
    ∀ᵐ b ∂μ.map p, Stable (cells μ p b) (obs y) (obs (fun w => (x w,z w))) (obs z) := by
  have small : obs (i ∘ p) ≤ obs p := (hi.comp (Measurable.of_comap_le le_rfl)).comap_le
  have hh : obs p ⊔ obs z ≤ obs p ⊔ obs (fun w => (x w,z w)) := by
    rw [obs_pair]
    exact sup_le_sup le_rfl le_sup_right
  have st := h.trim (sup_le hp.comap_le (hx.prodMk hz).comap_le) le_rfl hh
    (sup_le_sup small le_rfl)
  have res := Stable.on_cells (x := y) (y := fun w => (x w,z w)) (e := Prod.snd) hp hy (hx.prodMk hz) measurable_snd st
  exact res

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [StandardBorelSpace Y]
  [StandardBorelSpace Z] [Nonempty Y] in
theorem pair_from_column (hp : Measurable p) (hi : Measurable i) (hx : Measurable x)
    (hy : Measurable y) (hz : Measurable z)
    (first : Stable μ (obs x) (obs p) (obs (i ∘ p)))
    (h : Stable μ (obs y) (obs p ⊔ obs (fun w => (x w,z w))) (obs (i ∘ p) ⊔ obs x)) :
    Stable μ (obs (fun w => (x w,y w))) (obs p) (obs (i ∘ p)) := by
  rw [obs_pair,← sup_assoc] at h
  exact first.pair hx hy hp.comap_le (hi.comp (Measurable.of_comap_le le_rfl)).comap_le hz h

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [StandardBorelSpace Y]
  [StandardBorelSpace Z] [Nonempty Y] in
theorem pair_from_column_snd (hp : Measurable p) (hi : Measurable i) (hx : Measurable x)
    (hy : Measurable y) (hz : Measurable z)
    (first : Stable μ (obs z) (obs p) (obs (i ∘ p)))
    (h : Stable μ (obs y) (obs p ⊔ obs (fun w => (x w,z w))) (obs (i ∘ p) ⊔ obs z)) :
    Stable μ (obs (fun w => (z w,y w))) (obs p) (obs (i ∘ p)) := by
  rw [obs_pair,sup_comm (obs x) (obs z),← sup_assoc] at h
  exact first.pair hz hy hp.comap_le (hi.comp (Measurable.of_comap_le le_rfl)).comap_le hx h
end Regression

variable {Ω B X Y Z T I J C D : Type} [m : MeasurableSpace Ω]
    [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace T] [MeasurableSpace I]
    [MeasurableSpace J] [MeasurableSpace C] [MeasurableSpace D]
    {α : Measure X} {β : Measure Y} {γ : Measure Z} {δ : Measure T}
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A square at one fixed full parameter. Entries need not be singletons.
Each law is stated on the integrated square, before conditioning on p. -/
structure GroupedLaw (μ : @Measure Ω m) (F : Edge I α β) (G : Edge J γ δ)
    (K : Edge C α γ) (N : Edge D β δ) where
  p : Ω → B
  i : B → I
  j : B → J
  c : B → C
  d : B → D
  x : Ω → X
  y : Ω → Y
  z : Ω → Z
  t : Ω → T
  mp : Measurable p
  mi : Measurable i
  mj : Measurable j
  mc : Measurable c
  md : Measurable d
  mx : Measurable x
  my : Measurable y
  mz : Measurable z
  mt : Measurable t
  top : μ.map (fun w => (i (p w),x w,y w)) = μ.map (i ∘ p) ⊗ₘ F.law
  bottom : μ.map (fun w => (j (p w),z w,t w)) = μ.map (j ∘ p) ⊗ₘ G.law
  left : μ.map (fun w => (c (p w),x w,z w)) = μ.map (c ∘ p) ⊗ₘ K.law
  right : μ.map (fun w => (d (p w),y w,t w)) = μ.map (d ∘ p) ⊗ₘ N.law

variable {F : Edge I α β} {G : Edge J γ δ} {K : Edge C α γ} {N : Edge D β δ}
    (L : GroupedLaw (B := B) μ F G K N)

/-- All four last-column exposures, in the two relevant orderings. -/
def GroupedLaw.Exposures {S : Scheme} (A : S.Model) : Prop :=
  Exposure A μ (obs L.y) (obs L.p ⊔ obs (fun w => (L.x w,L.z w))) (obs (L.i ∘ L.p) ⊔ obs L.x) ∧
  Exposure A μ (obs L.t) (obs L.p ⊔ obs (fun w => (L.x w,L.z w))) (obs (L.j ∘ L.p) ⊔ obs L.z) ∧
  Exposure A μ (obs L.x) (obs L.p ⊔ obs (fun w => (L.y w,L.t w))) (obs (L.i ∘ L.p) ⊔ obs L.y) ∧
  Exposure A μ (obs L.z) (obs L.p ⊔ obs (fun w => (L.y w,L.t w))) (obs (L.j ∘ L.p) ⊔ obs L.t)

variable [StandardBorelSpace Ω] [Nonempty Ω]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace T] [Nonempty T]
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure γ]

/-- The four conditional edge laws and four event regressions hold on
one conull family of conditional squares. -/
theorem GroupedLaw.fibres
    (left : Stable μ (obs (fun w => (L.x w,L.z w))) (obs L.p) (obs (L.c ∘ L.p)))
    (right : Stable μ (obs (fun w => (L.y w,L.t w))) (obs L.p) (obs (L.d ∘ L.p)))
    (av : Stable μ (obs L.y) (obs L.p ⊔ obs (fun w => (L.x w,L.z w))) (obs (L.i ∘ L.p) ⊔ obs L.x))
    (al : Stable μ (obs L.t) (obs L.p ⊔ obs (fun w => (L.x w,L.z w))) (obs (L.j ∘ L.p) ⊔ obs L.z))
    (bu : Stable μ (obs L.x) (obs L.p ⊔ obs (fun w => (L.y w,L.t w))) (obs (L.i ∘ L.p) ⊔ obs L.y))
    (bw : Stable μ (obs L.z) (obs L.p ⊔ obs (fun w => (L.y w,L.t w))) (obs (L.j ∘ L.p) ⊔ obs L.t)) :
    ∀ᵐ b ∂μ.map L.p, Nonempty (Fiber (cells μ L.p b) F G K N (L.i b) (L.j b) (L.c b) (L.d b)) := by
  letI := F.markov
  letI := G.markov
  letI := K.markov
  letI := N.markov
  have hxz := L.mx.prodMk L.mz
  have hyt := L.my.prodMk L.mt
  have mp : Measurable[obs L.p] L.p := Measurable.of_comap_le le_rfl
  have given := left.with_kernel L.mp.comap_le hxz (L.mc.comp mp) L.left
  have first := given.fixed_component L.mp.comap_le hxz (L.mi.comp mp) K.left measurable_fst
  have second := given.fixed_component L.mp.comap_le hxz (L.mj.comp mp) K.right measurable_snd
  have top := pair_from_column L.mp L.mi L.mx L.my L.mz first av
  have bot := pair_from_column_snd L.mp L.mj L.mx L.mt L.mz second al
  filter_upwards [top.edge L.mp (L.mx.prodMk L.my) L.mi L.top,
    bot.edge L.mp (L.mz.prodMk L.mt) L.mj L.bottom,
    left.edge L.mp hxz L.mc L.left, right.edge L.mp hyt L.md L.right,
    on_column L.mp L.mi L.mx L.my L.mz av,
    on_column_snd L.mp L.mj L.mx L.mt L.mz al,
    on_column L.mp L.mi L.my L.mx L.mt bu,
    on_column_snd L.mp L.mj L.my L.mz L.mt bw] with b ht hb hl hr h₁ h₂ h₃ h₄
  exact ⟨⟨L.x,L.y,L.z,L.t,ht,hb,hl.map_eq,hr.map_eq,h₁,h₂,h₃,h₄⟩⟩


/-- Direct extraction of the operator rectangle at almost every outside
tuple. The larger last-column fields never occur in the conclusion. -/
theorem GroupedLaw.rect {S : Scheme} {A : S.Model}
    (sat : S.family.Saturated A) (h : L.Exposures A)
    (leftCol : ColumnObservation μ (obs (fun w => (L.x w,L.z w))) (obs L.p) (obs (L.c ∘ L.p)))
    (rightCol : ColumnObservation μ (obs (fun w => (L.y w,L.t w))) (obs L.p) (obs (L.d ∘ L.p))) :
    ∀ᵐ b ∂μ.map L.p, Rect (F.op (L.i b)) (G.op (L.j b)) (K.op (L.c b)) (N.op (L.d b)) := by
  exact (L.fibres leftCol.stable rightCol.stable (h.1.stable sat) (h.2.1.stable sat)
    (h.2.2.1.stable sat) (h.2.2.2.stable sat)).mono fun _ q => q.some.rect

variable [StandardBorelSpace B] [StandardBorelSpace I] [StandardBorelSpace C]
  [StandardBorelSpace D] [SecondCountableTopology (Lp ℂ 2 α)] [SecondCountableTopology (Lp ℂ 2 β)]
  {ν : Measure I} {κ : Measure C} {τ : Measure D}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] [IsProbabilityMeasure τ]

/-- From saturation, the proper marginal laws and the rolled product laws
to commutation, the common projected span, intertwining and the restricted
Gram identities. In particular the triple law is proved from the upper
row and the leftmost column. -/
theorem GroupedLaw.fixed {S : Scheme} {A : S.Model}
    (sat : S.family.Saturated A) (h : L.Exposures A)
    (leftCol : ColumnObservation μ (obs (fun w => (L.x w,L.z w))) (obs L.p) (obs (L.c ∘ L.p)))
    (rightCol : ColumnObservation μ (obs (fun w => (L.y w,L.t w))) (obs L.p) (obs (L.d ∘ L.p)))
    {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {r : Ω → U} {row : Ω → V}
    (hm : Measurable row) (hr : Measurable[obs row] r)
    (hcd : Measurable[obs row] (fun w => (L.c (L.p w),L.d (L.p w))))
    (first : ColumnObservation μ (obs (L.i ∘ L.p)) (obs row) (obs r))
    (pair : μ.map (fun w => (r w,L.i (L.p w))) = (μ.map r).prod ν)
    (rest : μ.map (fun w => (L.c (L.p w),L.d (L.p w))) = κ.prod τ) :
    let P := active ν F.op
    let Q := active κ K.op
    let R := active τ N.op
    P ∘L Q = Q ∘L P ∧ Spans ν (fun a => Q ∘L F.op a) (P ∘L Q) ∧
    (∀ᵐ a ∂ν, Q ∘L F.op a = F.op a ∘L R) ∧
    ∃ M : Lp ℂ 2 α →L[ℂ] Lp ℂ 2 α, (∀ᵐ a ∂κ, (K.op a ∘L (K.op a)†) ∘L P = M) ∧
      (∀ᵐ a ∂κ, ∀ u, P u = u → (((K.op a)†) u = 0 ↔ Q u = 0)) := by
  haveI := isProbabilityMeasure_map (μ := μ) L.mp.aemeasurable
  have ht := first.stable.triple (L.mi.comp L.mp) hcd hr hm.comap_le pair rest
  have ind : (μ.map L.p).map (fun b => (L.i b,L.c b,L.d b)) = ν.prod (κ.prod τ) := by
    rw [Measure.map_map (L.mi.prodMk (L.mc.prodMk L.md)) L.mp]
    exact ht
  exact fixed_square L.mi L.mc L.md ind (L.rect sat h leftCol rightCol)

end Dynamics.JointRotation.Plane.Shared
