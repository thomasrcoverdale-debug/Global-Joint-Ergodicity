import Dynamics.NextProjectionKernel
import Dynamics.AdvanceSquareRegression
import Dynamics.AdvanceMarkedProjected
import Dynamics.AdvanceBridge
import Dynamics.JJoinChoice

/-!
# A positive marked tuple from the conditional laws

The projection argument can bypass the construction of the active
σ-field. First represent every response by a bounded original observable.
Then, one input at a time, replace it by that response (with the
centering component removed when needed). The new tensor integral is a
nonzero square. The explicit fibre projections yield the required
positive tuple of terms under the existing occurrence hypotheses.
-/

/-! Explicit bounded fibre projections for sections which vanish outside
their domain and have unit L² norm on the domain. -/
open Filter MeasureTheory ProbabilityTheory
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {Y U : Type} [MeasurableSpace Y] [MeasurableSpace U]
  {η : Measure Y} [IsProbabilityMeasure η] {ν : Measure U} {κ : Kernel U Y} [IsMarkovKernel κ]
  {u : Y → U} {χ f : Y → ℂ}

def lineCoefficient (κ : Kernel U Y) (χ f : Y → ℂ) (t : U) : ℂ :=
  ∫ y, ⟪χ y,f y⟫_ℂ ∂κ t

def lineProjection (κ : Kernel U Y) (u : Y → U) (χ f : Y → ℂ) (y : Y) : ℂ :=
  lineCoefficient κ χ f (u y) * χ y

theorem bounded_scalar_pair (hχ : BM χ) (hf : BM f) : BM (fun y => ⟪χ y,f y⟫_ℂ) := by
  obtain ⟨h,C,hC,hb⟩ := hχ
  obtain ⟨h',D,hD,hb'⟩ := hf
  refine ⟨?_,C*D,mul_nonneg hC hD,fun y => ?_⟩
  · simp only [RCLike.inner_apply]
    exact h'.mul (Complex.conjCLE.continuous.measurable.comp h)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (hb _) (hb' _) (norm_nonneg _) hC)

theorem bounded_lineCoefficient (hχ : BM χ) (hf : BM f) : BM (lineCoefficient κ χ f) := by
  obtain ⟨h,C,hC,hb⟩ := bounded_scalar_pair hχ hf
  refine ⟨(h.stronglyMeasurable.integral_kernel (κ := κ)).measurable,C,hC,fun t => ?_⟩
  simpa [lineCoefficient] using norm_integral_le_of_norm_le_const (μ := κ t) (ae_of_all _ hb)

theorem bounded_lineProjection (hu : Measurable u) (hχ : BM χ) (hf : BM f) :
    BM (lineProjection κ u χ f) :=
  bm_coefficient_product hu hχ (bounded_lineCoefficient hχ hf)

omit [IsMarkovKernel κ] in
/-- Bounded coefficients on distinct fibre-orthogonal lines give
orthogonal submodules. -/
theorem lineSpace_orthogonal (decomp : η = κ ∘ₘ ν) (hu : Measurable u)
    (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t) (hχ : BM χ)
    (orth : ∀ᵐ t ∂ν, (∫ y, ⟪χ y,f y⟫_ℂ ∂κ t) = 0) :
    ∀ p ∈ lineSpace η u χ, ∀ q ∈ lineSpace η u f, ⟪p,q⟫_ℂ = 0 := by
  intro p hp q hq
  obtain ⟨c,_,eq⟩ := hq
  refine (Submodule.mem_orthogonal _ _).mp
    ((orthogonal_line_iff decomp hu read hχ eq).mpr ?_) p hp
  filter_upwards [read,orth] with t ht ho
  trans c t * (∫ y, ⟪χ y,f y⟫_ℂ ∂κ t)
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ht] with y hy
    rw [hy,RCLike.inner_apply,RCLike.inner_apply,mul_assoc]
  rw [ho,mul_zero]

/-- The explicit coefficient formula realizes the orthogonal projection
even though only bounded multiples were used to define the line space. -/
theorem lineProjection_spec (decomp : η = κ ∘ₘ ν) (hu : Measurable u)
    (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t) (hχ : BM χ) (hf : BM f)
    (normal : ∀ᵐ t ∂ν, (∀ᵐ y ∂κ t, χ y = 0) ∨ (∫ y, ⟪χ y,χ y⟫_ℂ ∂κ t) = 1)
    {v : Lp ℂ 2 η} (ev : ⇑v =ᵐ[η] f) :
    ∃ p ∈ lineSpace η u χ, v - p ∈ (lineSpace η u χ)ᗮ ∧
      ⇑p =ᵐ[η] lineProjection κ u χ f := by
  let c := lineCoefficient κ χ f
  let g := lineProjection κ u χ f
  have hg : BM g := bounded_lineProjection hu hχ hf
  have hm : MemLp g 2 η := by
    obtain ⟨h,C,_,hb⟩ := hg
    exact MemLp.of_bound h.aestronglyMeasurable C (ae_of_all η hb)
  let p := hm.toLp g
  have ep : ⇑p =ᵐ[η] g := hm.coeFn_toLp
  refine ⟨p,⟨c,bounded_lineCoefficient hχ hf,ep⟩,?_,ep⟩
  have eh : ⇑(v-p) =ᵐ[η] fun y => f y - g y := by
    filter_upwards [Lp.coeFn_sub v p,ev,ep] with y h h₁ h₂
    rw [h,Pi.sub_apply,h₁,h₂]
  apply (orthogonal_line_iff decomp hu read hχ eh).mpr
  filter_upwards [read,normal] with t ht hn
  rcases hn with zero | one
  · apply integral_eq_zero_of_ae
    filter_upwards [zero] with y hy
    rw [hy,inner_zero_left,Pi.zero_apply]
  have eq : (∫ y, ⟪χ y,g y⟫_ℂ ∂κ t) = c t * (∫ y, ⟪χ y,χ y⟫_ℂ ∂κ t) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ht] with y hy
    change ⟪χ y,c (u y) * χ y⟫_ℂ = _
    rw [hy,RCLike.inner_apply,RCLike.inner_apply,mul_assoc]
  simp_rw [inner_sub_right]
  rw [integral_sub (bounded_scalar_pair hχ hf).int (bounded_scalar_pair hχ hg).int,
    eq,one,mul_one]
  exact sub_self _

end Dynamics.JointRotation.Join
end

/-!
# Deriving the single-slot identity from event tests

Only the indicators of original events are tested for stability. Complex
regression and a bounded representative on the original space then give
the Riesz vector of every lifted response. The bound is useful when
replacing one input at a time.
-/

open Filter MeasureTheory Finset Function
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join

open Plane.Shared

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 700000

section Aux

variable {Ω X Z : Type} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ] {ν : Measure X} {μ : Measure Z}
  {p : Ω → X} {z : Ω → Z}

theorem bounded_memLp_two {H : Ω → ℂ} (hH : BM H) : MemLp H 2 ρ := by
  obtain ⟨h,C,_,hb⟩ := hH
  exact MemLp.of_bound h.aestronglyMeasurable C (ae_of_all ρ hb)

/-- A bounded version can be chosen *on* the observed space even when
the chosen measurable factor of a conditional expectation is unbounded
off the image of the observation. -/
theorem bounded_conditional_factor (hz : Measurable z) {H : Ω → ℂ} (hH : BM H) :
    ∃ G : Z → ℂ, BM G ∧
      ρ[H|MeasurableSpace.comap z inferInstance] =ᵐ[ρ] G ∘ z := by
  have hm : StronglyMeasurable[MeasurableSpace.comap z inferInstance]
      ρ[H|MeasurableSpace.comap z inferInstance] := stronglyMeasurable_condExp
  obtain ⟨g,hg,eg⟩ := hm.exists_eq_measurable_comp
  obtain ⟨q,⟨_,C,hC,hb⟩,hq⟩ := bounded_condExp (μ := ρ) hz.comap_le hH
  refine ⟨fun t => if ‖g t‖ ≤ C then g t else 0,
    ⟨Measurable.ite (measurableSet_le hg.measurable.norm measurable_const) hg.measurable measurable_const,
     C,hC,fun t => ?_⟩,?_⟩
  · change ‖if ‖g t‖ ≤ C then g t else 0‖ ≤ C
    split
    · assumption
    simpa using hC
  rw [eg] at hq ⊢
  filter_upwards [hq] with t ht
  change q t = g (z t) at ht
  change g (z t) = if ‖g (z t)‖ ≤ C then g (z t) else 0
  have bound := hb t
  rw [ht] at bound
  rw [if_pos bound]

/-- Event regression suffices for the bounded complex conditional response. -/
theorem bounded_regression (hp : MeasurePreserving p ρ ν) (hz : MeasurePreserving z ρ μ)
    (ha : A ≤ m) (stable : Stable ρ (MeasurableSpace.comap p inferInstance) A
      (MeasurableSpace.comap z inferInstance))
    {H : X → ℂ} (hH : BM H) (h₂ : MemLp H 2 ν) :
    ∃ G : Z → ℂ, BM G ∧
      ⇑(project ρ ha (pull hp (h₂.toLp H))) =ᵐ[ρ] G ∘ z := by
  have reg := regression hz hp ha stable
  rw [coupling,← ContinuousLinearMap.comp_assoc,← project_coordinate hz] at reg
  have eq : project ρ ha (pull hp (h₂.toLp H)) =
      project ρ hz.measurable.comap_le (pull hp (h₂.toLp H)) := DFunLike.congr_fun reg _
  obtain ⟨h,C,hC,hb⟩ := hH
  have hHp : BM (H ∘ p) := ⟨h.comp hp.measurable,C,hC,fun w => hb (p w)⟩
  obtain ⟨G,hG,eG⟩ := bounded_conditional_factor (ρ := ρ) hz.measurable hHp
  rw [eq]
  exact ⟨G,hG,((h₂.comp_measurePreserving hp).condExpL2_ae_eq_condExp
    (𝕜 := ℂ) hz.measurable.comap_le).trans eG⟩

end Aux

variable {I K Y : Type} [Fintype I] [MeasurableSpace K] [MeasurableSpace Y]
  {η : Measure Y} {μ : Measure K} [IsProbabilityMeasure μ] {x : Y → K}
  {γ : ProbabilityMeasure (I → Y)} {k : ProbabilityMeasure (I → K)}

/-- Stability of the original events on conditioning by a lifted slot. -/
def SlotEvents (γ : ProbabilityMeasure (I → Y)) (x : Y → K) : Prop :=
  ∀ i : I, Stable γ.toMeasure
    (MeasurableSpace.comap (fun y : I → Y => fun j => x (y j)) inferInstance)
    (MeasurableSpace.comap (fun y : I → Y => y i) inferInstance)
    (MeasurableSpace.comap (fun y : I → Y => x (y i)) inferInstance)

/-- The conjugated conditional response has a bounded representative on
the original space and tests *all* lifted L² inputs. -/
theorem SlotEvents.bounded_response (ht : SlotEvents γ x) (hs : Sides η γ)
    (hx : MeasurePreserving x η μ)
    (lift : MeasurePreserving (fun y i => x (y i)) γ.toMeasure k.toMeasure)
    (i : I) (F : I → K → ℂ) (hF : ∀ j, BM (F j)) :
    ∃ (r : Lp ℂ 2 η) (G : K → ℂ), BM G ∧ ⇑r =ᵐ[η] G ∘ x ∧
      ∀ v, response γ x i F v = ⟪r,v⟫_ℂ := by
  let H (w : I → K) := conj (∏ j ∈ univ.erase i, F j (w j))
  have hH : BM H := by
    choose C hc hb using fun j => (hF j).2
    refine ⟨Complex.conjCLE.continuous.measurable.comp ((univ.erase i).measurable_prod
      fun j _ => (hF j).1.comp (measurable_pi_apply j)), ∏ j ∈ univ.erase i, C j,
      prod_nonneg (fun j _ => hc j),fun w => ?_⟩
    unfold H
    rw [RCLike.norm_conj,norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb j _)
  have hy : MeasurePreserving (fun y : I → Y => y i) γ.toMeasure η :=
    ⟨measurable_pi_apply i,hs i⟩
  have h₂ := bounded_memLp_two (ρ := k.toMeasure) hH
  let L := pull lift (h₂.toLp H)
  obtain ⟨G,hG,eG⟩ := bounded_regression lift (hx.comp hy) hy.measurable.comap_le
    (ht i) hH h₂
  have hG₂ := bounded_memLp_two (ρ := μ) hG
  let r := pull hx (hG₂.toLp G)
  have er : ⇑r =ᵐ[η] G ∘ x := (Lp.coeFn_compMeasurePreserving _ hx).trans
    (hx.quasiMeasurePreserving.ae_eq_comp hG₂.coeFn_toLp)
  have eq : pull hy r = project γ.toMeasure hy.measurable.comap_le L := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving r hy).trans
      ((hy.quasiMeasurePreserving.ae_eq_comp er).trans eG.symm)
  refine ⟨r,G,hG,er,fun v => ?_⟩
  have ip : ⟪pull hy r,pull hy v⟫_ℂ = ⟪r,v⟫_ℂ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ hy).inner_map_map r v
  have pr : ⟪project γ.toMeasure hy.measurable.comap_le L,pull hy v⟫_ℂ =
      ⟪L,pull hy v⟫_ℂ := inner_condExpL2_eq_inner_fun hy.measurable.comap_le L _
    (pull_meas hy (Measurable.of_comap_le le_rfl) v)
  rw [← ip,eq,pr,L2.inner_def]
  apply integral_congr_ae
  have hL : ⇑L =ᵐ[γ.toMeasure] H ∘ (fun y i => x (y i)) :=
    (h₂.comp_measurePreserving lift).coeFn_toLp
  have hv : ⇑(pull hy v) =ᵐ[γ.toMeasure] (fun y : I → Y => v (y i)) :=
    Lp.coeFn_compMeasurePreserving v hy
  filter_upwards [hL,hv] with y h₁ h₂'
  simp only [RCLike.inner_apply,h₁,h₂',Function.comp_apply,H,starRingEnd_self_apply,mul_comm]

theorem SlotEvents.identity (ht : SlotEvents γ x) (hs : Sides η γ)
    (hx : MeasurePreserving x η μ)
    (lift : MeasurePreserving (fun y i => x (y i)) γ.toMeasure k.toMeasure) :
    SlotIdentity γ η x := by
  intro i F hF
  obtain ⟨r,G,hG,er,hr⟩ := ht.bounded_response hs hx lift i F hF
  exact ⟨r,⟨G,hG.1,er⟩,hr⟩

end Dynamics.JointRotation.Join
end

/-!
# Selecting bounded active inputs without an active σ-field

At each step use the conjugate conditional response of the other inputs.
Pairing that response against itself gives a nonzero square. At a marked
slot first remove its conditional expectation on the centering field.
Only inclusion of the latter field in the active space is needed.
-/
open Filter MeasureTheory Finset Function
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join

open Plane.Shared

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 700000

variable {I K Y : Type} [Fintype I] {D : MeasurableSpace K} [m₀ : MeasurableSpace K] [MeasurableSpace Y]
  {η : Measure Y} {μ : Measure K} [IsProbabilityMeasure μ] {x : Y → K}
  {γ : ProbabilityMeasure (I → Y)} {k : ProbabilityMeasure (I → K)}
  {W : I → Submodule ℂ (Lp ℂ 2 η)}

/-- A tensor with one changed input is exactly a test of the response. -/
theorem response_updated (hs : Sides η γ)
    (lift : MeasurePreserving (fun y i => x (y i)) γ.toMeasure k.toMeasure)
    (i : I) (F : I → K → ℂ) (hF : ∀ j, BM (F j)) {G : K → ℂ} (hG : BM G)
    {v : Lp ℂ 2 η} (hv : ⇑v =ᵐ[η] G ∘ x) :
    tensorValue (update F i G) k = response γ x i F v := by
  have hy : MeasurePreserving (fun y : I → Y => y i) γ.toMeasure η :=
    ⟨measurable_pi_apply i,hs i⟩
  have hm : Measurable (fun w : I → K => ∏ j, update F i G j (w j)) :=
    univ.measurable_prod fun j _ => (bm_update hF i hG j).1.comp (measurable_pi_apply j)
  unfold tensorValue
  rw [← lift.map_eq, integral_map lift.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hy.quasiMeasurePreserving.ae hv] with y e
  change v (y i) = G (x (y i)) at e
  change (∏ j, update F i G j (x (y j))) = (∏ j ∈ univ.erase i, F j (x (y j))) * v (y i)
  rw [factor_update F i G (fun j h => h (x (y j))),e]

/-- It suffices that the centering field lift into the active space.
This is only one inclusion, and only for the already given field. -/
def IncludesCenter (hx : MeasurePreserving x η μ) (D : MeasurableSpace K)
    (V : Submodule ℂ (Lp ℂ 2 η)) : Prop :=
  letI : MeasurableSpace K := m₀
  ∀ v : Lp ℂ 2 μ, AEStronglyMeasurable[D] v μ → pull hx v ∈ V.topologicalClosure

/-- Orthogonal subtraction on the base in the presence of a nonzero
pairing. The new input is bounded, centered, and still pairs nontrivially. -/
theorem IncludesCenter.select {hx : MeasurePreserving x η μ}
    {V : Submodule ℂ (Lp ℂ 2 η)}
    (inc : IncludesCenter hx D V) (hd : D ≤ m₀)
    {r : Lp ℂ 2 η} (hr : r ∈ V.topologicalClosure)
    {G : K → ℂ} (hG : BM G) (er : ⇑r =ᵐ[η] G ∘ x)
    {f : K → ℂ} (hf : MemLp f 2 μ) (hc : μ[f|D] =ᵐ[μ] 0)
    (hn : ⟪r,pull hx (hf.toLp f)⟫_ℂ ≠ 0) :
    ∃ (d : Lp ℂ 2 η) (g : K → ℂ), BM g ∧ ⇑d =ᵐ[η] g ∘ x ∧
      d ∈ V.topologicalClosure ∧ ⟪r,d⟫_ℂ ≠ 0 ∧ μ[g|D] =ᵐ[μ] 0 := by
  have h₂ := bounded_memLp_two (ρ := μ) hG
  let u := h₂.toLp G
  let p : Lp ℂ 2 μ := condExpL2 ℂ ℂ hd u
  have ep : ⇑p =ᵐ[μ] μ[G|D] := h₂.condExpL2_ae_eq_condExp (𝕜 := ℂ) hd
  have mp : AEStronglyMeasurable[D] p μ := aestronglyMeasurable_condExpL2 (𝕜 := ℂ) hd u
  have eu : pull hx u = r := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving u hx).trans
      ((hx.quasiMeasurePreserving.ae_eq_comp h₂.coeFn_toLp).trans er.symm)
  have z : (condExpL2 ℂ ℂ hd (hf.toLp f) : Lp ℂ 2 μ) = 0 := by
    apply Lp.ext
    exact (hf.condExpL2_ae_eq_condExp (𝕜 := ℂ) hd).trans (hc.trans (Lp.coeFn_zero ℂ 2 μ).symm)
  have ip (a b : Lp ℂ 2 μ) : ⟪pull hx a,pull hx b⟫_ℂ = ⟪a,b⟫_ℂ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ hx).inner_map_map a b
  have hpf : ⟪pull hx p,pull hx (hf.toLp f)⟫_ℂ = 0 := by
    rw [ip]
    exact (inner_condExpL2_left_eq_right hd (𝕜 := ℂ) (f := u) (g := hf.toLp f)).trans
      (by rw [z,inner_zero_right])
  obtain ⟨q,hq,eq⟩ := bounded_condExp (μ := μ) hd hG
  refine ⟨r - pull hx p,G - q,hG.sub hq,?_,V.topologicalClosure.sub_mem hr (inc p mp),?_,?_⟩
  · have eq' : ⇑(pull hx p) =ᵐ[η] q ∘ x := (Lp.coeFn_compMeasurePreserving p hx).trans
      (hx.quasiMeasurePreserving.ae_eq_comp (ep.trans eq.symm))
    filter_upwards [Lp.coeFn_sub r (pull hx p),er,eq'] with y h e e'
    rw [h,Pi.sub_apply,e,e']
    rfl
  · have orth : ⟪pull hx p,r - pull hx p⟫_ℂ = 0 := by
      rw [inner_eq_zero_symm,inner_sub_left,← eu,ip,ip]
      exact sub_eq_zero.mpr (inner_condExpL2_eq_inner_fun (𝕜 := ℂ) hd u p mp).symm
    intro h
    have hzero : r - pull hx p = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [inner_sub_left,h,orth,sub_zero]
    exact hn (by rw [sub_eq_zero.mp hzero,hpf])
  · have cq : μ[q|D] =ᵐ[μ] μ[G|D] :=
      (condExp_congr_ae eq).trans (condExp_condExp_of_le le_rfl hd)
    filter_upwards [condExp_sub (μ := μ) hG.int hq.int D,cq] with t h he
    rw [h,Pi.sub_apply,he,sub_self,Pi.zero_apply]

/-- The active vector chosen in one slot can replace its current input.
Only marked slots need a centering condition. -/
theorem SlotEvents.choose_one (ht : SlotEvents γ x) (ha : ActiveResponse γ x W)
    (hs : Sides η γ) (hx : MeasurePreserving x η μ)
    (lift : MeasurePreserving (fun y i => x (y i)) γ.toMeasure k.toMeasure)
    (hd : D ≤ m₀) (mark : I → Prop) (i : I)
    (inc : mark i → IncludesCenter hx D (W i))
    (F : I → K → ℂ) (hF : ∀ j, BM (F j)) (hn : tensorValue F k ≠ 0)
    (hc : mark i → μ[F i|D] =ᵐ[μ] 0) :
    ∃ g : K → ℂ, BM g ∧ tensorValue (update F i g) k ≠ 0 ∧
      (∃ d ∈ (W i).topologicalClosure, ⇑d =ᵐ[η] g ∘ x) ∧ (mark i → μ[g|D] =ᵐ[μ] 0) := by
  obtain ⟨r,G,hG,er,hr⟩ := ht.bounded_response hs hx lift i F hF
  have mem : r ∈ (W i).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact (Submodule.mem_orthogonal _ _).mpr fun v hv =>
      inner_eq_zero_symm.mp ((hr v).symm.trans (ha i F hF v hv))
  have hf := bounded_memLp_two (ρ := μ) (hF i)
  let v := pull hx (hf.toLp (F i))
  have ev : ⇑v =ᵐ[η] F i ∘ x := (Lp.coeFn_compMeasurePreserving _ hx).trans
    (hx.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  have nz : ⟪r,v⟫_ℂ ≠ 0 := by
    have eq := (response_updated hs lift i F hF (hF i) ev).trans (hr v)
    rw [update_eq_self] at eq
    exact eq.symm.trans_ne hn
  by_cases h : mark i
  · obtain ⟨d,g,hg,ed,hd',ne,cen⟩ := (inc h).select hd mem hG er hf (hc h) nz
    exact ⟨g,hg,((response_updated hs lift i F hF hg ed).trans (hr d)).trans_ne ne,
      ⟨d,hd',ed⟩,fun _ => cen⟩
  have ne : ⟪r,r⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr fun e => nz (by rw [e,inner_zero_left])
  exact ⟨G,hG,((response_updated hs lift i F hF hG er).trans (hr r)).trans_ne ne,
    ⟨r,mem,er⟩,fun h' => (h h').elim⟩

/-- Simultaneous bounded active inputs with nonzero integral and all
specified centerings. The nonzero integral may change at each step. -/
theorem SlotEvents.choose_active (ht : SlotEvents γ x) (ha : ActiveResponse γ x W)
    (hs : Sides η γ) (hx : MeasurePreserving x η μ)
    (lift : MeasurePreserving (fun y i => x (y i)) γ.toMeasure k.toMeasure)
    (hd : D ≤ m₀) (mark : I → Prop)
    (inc : ∀ i, mark i → IncludesCenter hx D (W i))
    {f : I → K → ℂ} (hf : ∀ j, BM (f j)) (hn : tensorValue f k ≠ 0)
    (hc : ∀ i, mark i → μ[f i|D] =ᵐ[μ] 0) :
    ∃ g : I → K → ℂ, (∀ j, BM (g j)) ∧ tensorValue g k ≠ 0 ∧
      (∀ i, ∃ d ∈ (W i).topologicalClosure, ⇑d =ᵐ[η] g i ∘ x) ∧
      (∀ i, mark i → μ[g i|D] =ᵐ[μ] 0) := by
  have aux (s : Finset I) :
      ∃ g : I → K → ℂ, (∀ j, BM (g j)) ∧ tensorValue g k ≠ 0 ∧
        (∀ i ∈ s, ∃ d ∈ (W i).topologicalClosure, ⇑d =ᵐ[η] g i ∘ x) ∧
        (∀ i, mark i → μ[g i|D] =ᵐ[μ] 0) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f,hf,hn,by simp,hc⟩
    | @insert i s _ ih =>
      obtain ⟨F,hF,nz,act,cen⟩ := ih
      obtain ⟨g,hg,ng,ag,cg⟩ := ht.choose_one ha hs hx lift hd mark i (inc i) F hF nz (cen i)
      refine ⟨update F i g,bm_update hF i hg,ng,?_,?_⟩
      · intro j hj
        by_cases e : j = i
        · subst j
          rw [update_self]
          exact ag
        rw [update_of_ne e]
        exact act j ((mem_insert.mp hj).resolve_left e)
      · intro j
        by_cases e : j = i
        · subst j
          rw [update_self]
          exact cg
        rw [update_of_ne e]
        exact cen j
  obtain ⟨g,hg,ng,ag,cg⟩ := aux univ
  exact ⟨g,hg,ng,fun i => ag i (mem_univ i),cg⟩

end Dynamics.JointRotation.Join
end

/-!
# From local active lines to global active responses

The one-axis law is a mixture over the full parameter. The parameter
seen by a slot has the local parameter law. Vanishing of local coefficients
then forces vanishing of the response after integrating over the mixture.
-/
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 700000

variable {I J B K Y U Q : Type} [Fintype I] [MeasurableSpace K]
  [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Q]
  {η : Measure Y} [IsProbabilityMeasure η] {ν : Measure U} {κ : Kernel U Y} {u : Y → U}
  {x : Y → K} {γ : ProbabilityMeasure (I → Y)}
  {π : Measure Q} {ξ : Kernel Q (I → Y)} {e : I → Q → U}
  {χ : I → J → Y → ℂ} {P : J → Set B} {b : B}

omit [IsProbabilityMeasure η] in
theorem fibre_memLp (decomp : η = κ ∘ₘ ν) (v : Lp ℂ 2 η) :
    ∀ᵐ t ∂ν, MemLp (⇑v) 2 (κ t) := by
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.stronglyMeasurable v).aestronglyMeasurable).mp (Lp.memLp v)
  have h : Integrable (fun y => ‖v y‖ ^ 2) (κ ∘ₘ ν) := by rw [← decomp]; exact hi
  filter_upwards [Measure.ae_integrable_of_integrable_comp h] with t ht
  exact (memLp_two_iff_integrable_sq_norm (Lp.stronglyMeasurable v).aestronglyMeasurable).mpr ht

/-- Local activity only involves the law at one full parameter and
the lines at the corresponding cell parameter. -/
def FibreResponse (π : Measure Q) (ξ : Kernel Q (I → Y)) (e : I → Q → U)
    (κ : Kernel U Y) (x : Y → K) (χ : I → J → Y → ℂ) (P : J → Set B) (b : B) : Prop :=
  ∀ (i : I) (F : I → K → ℂ), (∀ j, BM (F j)) →
    ∀ᵐ q ∂π, ∀ v : Y → ℂ, MemLp v 2 (κ (e i q)) →
      (∀ j, b ∈ P j → lineCoefficient κ (χ i j) v (e i q) = 0) →
      (∫ y, (∏ l ∈ univ.erase i, F l (x (y l))) * v (y i) ∂ξ q) = 0

theorem FibreResponse.active [Countable J] (h : FibreResponse π ξ e κ x χ P b)
    (decomp : η = κ ∘ₘ ν) (mixture : γ.toMeasure = ξ ∘ₘ π)
    (hu : Measurable u) (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t)
    (he : ∀ i, MeasurePreserving (e i) π ν) (hχ : ∀ i j, BM (χ i j))
    (hx : Measurable x) (hs : Sides η γ) :
    ActiveResponse γ x (fun i => activeSpan (fun j => lineSpace η u (χ i j)) P b) := by
  intro i F hF v hv
  have coef : ∀ᵐ t ∂ν, ∀ j, b ∈ P j → lineCoefficient κ (χ i j) v t = 0 := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : b ∈ P j
    · have hj' : v ∈ (lineSpace η u (χ i j))ᗮ := by
        apply (Submodule.mem_orthogonal _ _).mpr
        intro p hp
        exact (Submodule.mem_orthogonal _ _).mp hv p (Submodule.subset_span ⟨j,hj,hp⟩)
      have eq := (orthogonal_line_iff decomp hu read (hχ i j) (EventuallyEq.refl _ ⇑v)).mp hj'
      exact eq.mono fun _ ht _ => ht
    exact ae_of_all _ fun _ hj' => (hj hj').elim
  have mm : MeasurePreserving (fun y : I → Y => y i) γ.toMeasure η :=
    ⟨measurable_pi_apply i,hs i⟩
  have hi : Integrable (fun y : I → Y => v (y i)) γ.toMeasure :=
    ((Lp.memLp v).comp_measurePreserving mm).integrable (by norm_num)
  let G (y : I → Y) := ∏ j ∈ univ.erase i, F j (x (y j))
  have hg : BM G := by
    choose C hc hb using fun j => (hF j).2
    refine ⟨(univ.erase i).measurable_prod (fun j _ => (hF j).1.comp
      (hx.comp (measurable_pi_apply j))), ∏ j ∈ univ.erase i, C j,
      prod_nonneg (fun j _ => hc j),fun y => ?_⟩
    unfold G
    rw [norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb j _)
  have hi' : Integrable (fun y : I → Y => G y * v (y i)) γ.toMeasure := by
    obtain ⟨m,C,_,hb⟩ := hg
    exact hi.bdd_mul m.aestronglyMeasurable ⟨C,hb⟩
  refine (fibre_integral mixture hi').trans (integral_eq_zero_of_ae ?_)
  filter_upwards [h i F hF,(he i).quasiMeasurePreserving.ae (fibre_memLp decomp v),
    (he i).quasiMeasurePreserving.ae coef] with q hq hm hc
  exact hq v hm hc

end Dynamics.JointRotation.Join
end

/-!
# Using the fixed-space description of the active list

The listed fibre vectors may have arbitrary phases. The active operator
need only fix regressions of tests of the other coordinates. The fixed
space supplied by the square argument then yields the local hypothesis
of the profile construction.
-/
open Filter MeasureTheory ProbabilityTheory Finset ContinuousLinearMap
open scoped Classical InnerProduct InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane Plane.Shared

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {I J B K Y U Q : Type} [Fintype I] [MeasurableSpace K]
  [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Q]
  {κ : Kernel U Y} {x : Y → K} {π : Measure Q}
  {ξ : Kernel Q (I → Y)} [IsMarkovKernel ξ] {e : I → Q → U}
  {χ : I → J → Y → ℂ} {P : J → Set B} {b : B}

/-- The active projection fixes all regressions from the complementary
coordinates. The last clause only identifies the names of the lines up
to a scalar. -/
def ListedFibre (ρ : Measure (I → Y)) (η : Measure Y) (i : I)
    (χ : J → Y → ℂ) (P : J → Set B) (b : B) : Prop :=
  ∃ (h : MeasurePreserving (fun y : I → Y => y i) ρ η)
    (A : Lp ℂ 2 η →L[ℂ] Lp ℂ 2 η) (L : Set (Lp ℂ 2 η)),
    (∀ w : Lp ℂ 2 ρ, (∃ H : (I → Y) → ℂ, ⇑w =ᵐ[ρ] H ∧
      ∀ y z, (∀ j, j ≠ i → y j = z j) → H y = H z) →
        A (((pull h)†) w) = ((pull h)†) w) ∧
    (∀ r, A r = r ↔ r ∈ (Submodule.span ℂ L)ᗮᗮ) ∧
    (∀ l ∈ L, ∃ j, b ∈ P j ∧ ∃ c : ℂ, ⇑l =ᵐ[η] fun y => c * χ j y)

theorem fibreResponse_of_lists (hx : Measurable x)
    (hl : ∀ i, ∀ᵐ q ∂π, ListedFibre (ξ q) (κ (e i q)) i (χ i) P b) :
    FibreResponse π ξ e κ x χ P b := by
  intro i F hF
  let H (y : I → Y) := conj (∏ j ∈ univ.erase i, F j (x (y j)))
  have hH : BM H := by
    choose C hc hb using fun j => (hF j).2
    refine ⟨Complex.conjCLE.continuous.measurable.comp ((univ.erase i).measurable_prod
      fun j _ => (hF j).1.comp (hx.comp (measurable_pi_apply j))), ∏ j ∈ univ.erase i, C j,
      prod_nonneg (fun j _ => hc j),fun y => ?_⟩
    unfold H
    rw [RCLike.norm_conj,norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb j _)
  filter_upwards [hl i] with q hq
  intro v hv zero
  obtain ⟨h,A,L,fix,full,names⟩ := hq
  have h₂ := bounded_memLp_two (ρ := ξ q) hH
  let w := h₂.toLp H
  let r := ((pull h)†) w
  have hr : r ∈ (Submodule.span ℂ L)ᗮᗮ := by
    refine (full r).mp (fix w ⟨H,h₂.coeFn_toLp,?_⟩)
    intro y z eq
    apply congrArg (conj : ℂ → ℂ)
    exact prod_congr rfl fun j hj => by rw [eq j (mem_erase.mp hj).1]
  let d := hv.toLp v
  have hd : d ∈ (Submodule.span ℂ L)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro l hl'
    induction hl' using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨j,hj,c,ec⟩ := names l hl
      rw [L2.inner_def]
      trans conj c * lineCoefficient κ (χ i j) v (e i q)
      · unfold lineCoefficient
        rw [← integral_const_mul]
        apply integral_congr_ae
        have ed : ⇑d =ᵐ[κ (e i q)] v := hv.coeFn_toLp
        filter_upwards [ec,ed] with y h₁ h₂'
        rw [h₁,h₂',RCLike.inner_apply,RCLike.inner_apply,map_mul]
        ring
      rw [zero j hj,mul_zero]
    | zero => exact inner_zero_left _
    | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,zero_add]
    | smul _ _ _ he => rw [inner_smul_left,he,mul_zero]
  have e0 : ⟪r,d⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hr d hd)
  refine Eq.trans ?_ e0
  unfold r
  rw [adjoint_inner_left,L2.inner_def]
  apply integral_congr_ae
  have ed : ⇑(pull h d) =ᵐ[ξ q] fun y : I → Y => v (y i) :=
    (hv.comp_measurePreserving h).coeFn_toLp
  have ew : ⇑w =ᵐ[ξ q] H := h₂.coeFn_toLp
  filter_upwards [ew,ed] with y e₁ e₂
  simp only [e₁,e₂,H,RCLike.inner_apply,starRingEnd_self_apply,mul_comm]

end Dynamics.JointRotation.Join
end

/-! Vanishing of the identity coefficient at a centered marked slot.
The conditional law of the original observable given the local parameter
is used only through its event regression. -/

open Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped Classical InnerProduct InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {Y U K Z : Type} [MeasurableSpace Y] [MeasurableSpace U]
  [MeasurableSpace K] [MeasurableSpace Z] {η : Measure Y} [IsProbabilityMeasure η]
  {μ : Measure K} [IsProbabilityMeasure μ] {δ : Measure Z} {ν : Measure U}
  {u : Y → U} {x : Y → K} {d : K → Z} {κ : Kernel U Y}

/-- Centering over d kills the entire identity-line coefficient, not
only its mean over the parameter. -/
theorem centered_identity_coefficient (hx : MeasurePreserving x η μ)
    (hd : MeasurePreserving d μ δ) (hu : Measurable u)
    (decomp : η = κ ∘ₘ ν) (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t)
    (stable : Stable η (MeasurableSpace.comap x inferInstance)
      (MeasurableSpace.comap u inferInstance) (MeasurableSpace.comap (d ∘ x) inferInstance))
    {f : K → ℂ} (hf : MemLp f 2 μ) (hc : μ[f|MeasurableSpace.comap d inferInstance] =ᵐ[μ] 0) :
    ∀ᵐ t ∂ν, lineCoefficient κ (fun _ => 1) (f ∘ x) t = 0 := by
  let F := hf.toLp f
  let r := pull hx F
  have er : ⇑r =ᵐ[η] f ∘ x := (Lp.coeFn_compMeasurePreserving F hx).trans
    (hx.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  have z : (condExpL2 ℂ ℂ hd.measurable.comap_le F : Lp ℂ 2 μ) = 0 := by
    apply Lp.ext
    exact (hf.condExpL2_ae_eq_condExp (𝕜 := ℂ) hd.measurable.comap_le).trans
      (hc.trans (Lp.coeFn_zero ℂ 2 μ).symm)
  have eq (v : Lp ℂ 2 δ) : pull (hd.comp hx) v = pull hx (pull hd v) := by
    apply Lp.ext
    have e : ⇑(pull hd v) =ᵐ[μ] ⇑v ∘ d := Lp.coeFn_compMeasurePreserving _ _
    exact (Lp.coeFn_compMeasurePreserving v (hd.comp hx)).trans
      (((Lp.coeFn_compMeasurePreserving (pull hd v) hx).trans
        (hx.quasiMeasurePreserving.ae_eq_comp e)).symm)
  have tilde : coupling (hd.comp hx) hx F = 0 := by
    apply ext_inner_right ℂ
    intro v
    have ip : ⟪pull hx F,pull hx (pull hd v)⟫_ℂ = ⟪F,pull hd v⟫_ℂ :=
      (Lp.compMeasurePreservingₗᵢ ℂ _ hx).inner_map_map F (pull hd v)
    rw [coupling,ContinuousLinearMap.comp_apply,adjoint_inner_left,eq,ip,← inner_condExpL2_eq_inner_fun
      hd.measurable.comap_le F _ (pull_meas hd (Measurable.of_comap_le le_rfl) v),z,
      inner_zero_left,inner_zero_left]
  have proj : project η hu.comap_le r = 0 := by
    have reg := regression (hd.comp hx) hx hu.comap_le stable
    exact (DFunLike.congr_fun reg F).trans (by rw [ContinuousLinearMap.comp_apply,tilde,map_zero])
  have one : BM (fun _ : Y => (1 : ℂ)) := ⟨measurable_const,1,zero_le_one,fun _ => by simp⟩
  apply (orthogonal_line_iff decomp hu read one er).mp
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  obtain ⟨c,hc,ec⟩ := hv
  have mv : AEStronglyMeasurable[MeasurableSpace.comap u inferInstance] v η := by
    have mc : Measurable[MeasurableSpace.comap u inferInstance] (c ∘ u) :=
      hc.1.comp (Measurable.of_comap_le le_rfl)
    simp only [mul_one] at ec
    exact mc.stronglyMeasurable.aestronglyMeasurable.congr ec.symm
  have ip : ⟪project η hu.comap_le r,v⟫_ℂ = ⟪r,v⟫_ℂ :=
    inner_condExpL2_eq_inner_fun hu.comap_le r _ mv
  rw [inner_eq_zero_symm,← ip,proj,inner_zero_left]

end Dynamics.JointRotation.Join
end

/-! A positive tuple must actually use a nonconstant marked fibre line,
with a nonzero coefficient of the centered observable. -/
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 700000

variable {I Y U A : Type} [Fintype I] [MeasurableSpace Y] [MeasurableSpace U]
  {η : Measure Y} {ν : Measure U} {κ : Kernel U Y} [IsMarkovKernel κ] {u : Y → U}
  {q : ℕ → A → ℝ} {T : A → I → Y → Y} {χ f : I → Y → ℂ}

/-- On a positive set of parameters the selected marked coefficient
does not vanish, and its line cannot be constant on the fibre. -/
theorem positive_marked_term (decomp : η = κ ∘ₘ ν) (hu : Measurable u)
    (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t)
    (hT : ∀ a i, MeasurePreserving (T a i) η η)
    (pos : Joint.Strip.Positive (fun n => Joint.Strip.mean (q n)
      (fun a => ‖∫ y, ∏ i, lineProjection κ u (χ i) (f i) (T a i y) ∂η‖)))
    (i : I) (hχ : BM (χ i)) (hf : BM (f i))
    (hc : ∀ᵐ t ∂ν, lineCoefficient κ (fun _ => 1) (f i) t = 0) :
    ∃ᶠ t in ae ν, lineCoefficient κ (χ i) (f i) t ≠ 0 ∧
      ¬ ∃ c : ℂ, ∀ᵐ y ∂κ t, χ i y = c := by
  intro bad
  have z : ∀ᵐ t ∂ν, lineCoefficient κ (χ i) (f i) t = 0 := by
    filter_upwards [bad,hc] with t ht hz
    by_contra ne
    obtain ⟨c,ec⟩ := not_not.mp (fun e => ht ⟨ne,e⟩)
    have eq : lineCoefficient κ (χ i) (f i) t =
        conj c * lineCoefficient κ (fun _ => 1) (f i) t := by
      unfold lineCoefficient
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ec] with y hy
      simp only [hy,RCLike.inner_apply,map_one,mul_one,mul_comm]
    exact ne (by rw [eq,hz,mul_zero])
  have vanish : ∀ᵐ y ∂η, lineProjection κ u (χ i) (f i) y = 0 := by
    rw [decomp,Measure.comp_eq_comp_const_apply]
    apply Kernel.ae_comp_of_ae_ae (measurableSet_eq_fun
      (bounded_lineProjection hu hχ hf).1 measurable_const)
    change ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, lineProjection κ u (χ i) (f i) y = 0
    filter_upwards [read,z] with t ht hz
    filter_upwards [ht] with y hy
    rw [lineProjection,hy,hz,zero_mul]
  have eq (a : A) :
      (∫ y, ∏ j, lineProjection κ u (χ j) (f j) (T a j y) ∂η) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [(hT a i).quasiMeasurePreserving.ae vanish] with y hy
    exact prod_eq_zero (mem_univ i) hy
  apply pos.not_zero
  simpa only [eq,Joint.Strip.mean,norm_zero,mul_zero,tsum_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))

end Dynamics.JointRotation.Join
end

/-!
# A profile model directly from the fibre data

The input selection uses only an active identity line and readability
of the centering field. The active list need not generate an algebra.
The term estimate is requested just for tuples of actual coefficients.
-/
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join

open Plane.Shared

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 950000

variable {I J B K Y U Q : Type} [Fintype I] {D : MeasurableSpace K} [m₀ : MeasurableSpace K]
  [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Q]
  {η : Measure Y} [IsProbabilityMeasure η] {ν : Measure U} {κ : Kernel U Y} {u : Y → U}
  {μ : Measure K} [IsProbabilityMeasure μ] {x : Y → K}
  {π : Measure Q} {P : J → Set B} {b : B}

omit [IsProbabilityMeasure μ] in
/-- The identity line suffices for the entire centering field, even for
unbounded L² functions on that field. -/
theorem includesCenter_of_identity (hx : MeasurePreserving x η μ)
    (decomp : η = κ ∘ₘ ν) (hu : Measurable u)
    (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t)
    (hd : Measurable[MeasurableSpace.comap u inferInstance,D] x)
    {χ : J → Y → ℂ} (ident : ∃ j, b ∈ P j ∧ χ j = fun _ => 1) :
    IncludesCenter hx D (activeSpan (fun j => lineSpace η u (χ j)) P b) := by
  obtain ⟨j,hj,ej⟩ := ident
  intro v hv
  obtain ⟨c,_,eq⟩ := (hv.stronglyMeasurable_mk.comp_measurable hd).exists_eq_measurable_comp
  have ep : ⇑(pull hx v) =ᵐ[η] fun y => c (u y) * χ j y := by
    refine (Lp.coeFn_compMeasurePreserving v hx).trans
      ((hx.quasiMeasurePreserving.ae_eq_comp hv.ae_eq_mk).trans ?_)
    simp only [ej,mul_one]
    exact EventuallyEq.of_eq eq
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro w hw
  have hw' : w ∈ (lineSpace η u (χ j))ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro p hp
    exact (Submodule.mem_orthogonal _ _).mp hw p (Submodule.subset_span ⟨j,hj,hp⟩)
  have hχ : BM (χ j) := ej.symm ▸
    (show BM (fun _ : Y => (1 : ℂ)) from ⟨measurable_const,1,zero_le_one,fun _ => by simp⟩)
  have coef := (orthogonal_line_iff decomp hu read hχ (EventuallyEq.refl _ ⇑w)).mp hw'
  rw [inner_eq_zero_symm,line_pairing decomp read ep (EventuallyEq.refl _ ⇑w)]
  exact integral_eq_zero_of_ae (coef.mono fun _ h => by simp only [h,mul_zero,Pi.zero_apply])

variable [Countable J] [IsMarkovKernel κ] {k : ProbabilityMeasure (I → K)}
  {γ : ProbabilityMeasure (I → Y)} {ξ : Kernel Q (I → Y)} {e : I → Q → U}
  {χ : I → J → Y → ℂ} {f : I → K → ℂ}

/-- Selection of a bounded centered signal and its actual fibre expansions. -/
theorem FibreResponse.profiles (localTest : FibreResponse π ξ e κ x χ P b)
    (hx : MeasurePreserving x η μ)
    (hs : Sides η γ)
    (lift : MeasurePreserving (fun y i => x (y i)) γ.toMeasure k.toMeasure)
    (ht : SlotEvents γ x) (decomp : η = κ ∘ₘ ν) (mixture : γ.toMeasure = ξ ∘ₘ π)
    (hu : Measurable u) (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t)
    (he : ∀ i, MeasurePreserving (e i) π ν) (hχ : ∀ i j, BM (χ i j))
    (orth : ∀ i j l, j ≠ l → ∀ᵐ t ∂ν, (∫ y, ⟪χ i j y,χ i l y⟫_ℂ ∂κ t) = 0)
    (normal : ∀ i j, b ∈ P j → ∀ᵐ t ∂ν, (∀ᵐ y ∂κ t, χ i j y = 0) ∨
      (∫ y, ⟪χ i j y,χ i j y⟫_ℂ ∂κ t) = 1)
    (hd : D ≤ m₀) (hdx : Measurable[MeasurableSpace.comap u inferInstance,D] x)
    (mark : I → Prop) (ident : ∀ i, mark i → ∃ j, b ∈ P j ∧ χ i j = fun _ => 1)
    (hf : ∀ i, BM (f i)) (hn : tensorValue f k ≠ 0) (hc : ∀ i, mark i → μ[f i|D] =ᵐ[μ] 0) :
    ∃ a : I → K → ℂ, (∀ i, BM (a i)) ∧ tensorValue a k ≠ 0 ∧
      (∀ i, mark i → μ[a i|D] =ᵐ[μ] 0) ∧
      (∀ i j, BM (lineProjection κ u (χ i j) (a i ∘ x))) ∧
      (∀ i, ProfileSpan η P b (a i ∘ x) (fun j => lineProjection κ u (χ i j) (a i ∘ x))) := by
  have ha := localTest.active decomp mixture hu read he hχ hx.measurable hs
  obtain ⟨a,ba,na,mem,ca⟩ := ht.choose_active ha hs hx lift hd mark
    (fun i hi => includesCenter_of_identity hx decomp hu read hdx (ident i hi)) hf hn hc
  have ax (i) : BM (a i ∘ x) := by
    obtain ⟨ma,C,hC,hb⟩ := ba i
    exact ⟨ma.comp hx.measurable,C,hC,fun y => hb (x y)⟩
  refine ⟨a,ba,na,ca,fun i j => bounded_lineProjection hu (hχ i j) (ax i),?_⟩
  intro i
  obtain ⟨v,hv,ev⟩ := mem i
  exact ⟨v,fun j => lineSpace η u (χ i j),ev,
    fun j l ne => lineSpace_orthogonal decomp hu read (hχ i j) (orth i j l ne),hv,
    fun j hj => lineProjection_spec decomp hu read (hχ i j) (ax i) (normal i j hj) ev⟩

variable {A : Type} [MeasurableSpace B] [TopologicalSpace K]
  [TopologicalSpace.MetrizableSpace K] [BorelSpace K] [CompactSpace K]
  [SecondCountableTopology K] {q : ℕ → A → ℝ} {l : Ultrafilter ℕ}
  {g : A → ProbabilityMeasure (I → K)} {τ : Measure B} {T : A → I → Y → Y}

/-- A common positive profile and a fixed tuple of actual fibre
coefficients with positive mean norm on the original layouts. -/
theorem FibreResponse.common_terms (localTest : FibreResponse π ξ e κ x χ P b)
    (hx : MeasurePreserving x η μ)
    (hs : Sides η γ)
    (lift : MeasurePreserving (fun y i => x (y i)) γ.toMeasure k.toMeasure)
    (ht : SlotEvents γ x) (decomp : η = κ ∘ₘ ν) (mixture : γ.toMeasure = ξ ∘ₘ π)
    (hu : Measurable u) (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t)
    (he : ∀ i, MeasurePreserving (e i) π ν) (hχ : ∀ i j, BM (χ i j))
    (orth : ∀ i j l, j ≠ l → ∀ᵐ t ∂ν, (∫ y, ⟪χ i j y,χ i l y⟫_ℂ ∂κ t) = 0)
    (normal : ∀ i j, b ∈ P j → ∀ᵐ t ∂ν, (∀ᵐ y ∂κ t, χ i j y = 0) ∨
      (∫ y, ⟪χ i j y,χ i j y⟫_ℂ ∂κ t) = 1)
    (hd : D ≤ m₀) (hdx : Measurable[MeasurableSpace.comap u inferInstance,D] x)
    (mark : I → Prop) (ident : ∀ i, mark i → ∃ j, b ∈ P j ∧ χ i j = fun _ => 1)
    (hf : ∀ i, BM (f i)) (hn : tensorValue f k ≠ 0) (hc : ∀ i, mark i → μ[f i|D] =ᵐ[μ] 0)
    (occ : Occurs q l g k) (hq : ∀ n, prob (q n)) (hl : (l : Filter ℕ) ≤ atTop)
    (hS : Sides μ k) (hg : ∀ a, Sides μ (g a))
    (hT : ∀ a i, MeasurePreserving (T a i) η η)
    (layouts : ∀ a, MeasurePreserving (fun y i => x (T a i y)) η (g a).toMeasure)
    (hb : RobustProfiles τ P b) :
    ∃ a : I → K → ℂ, (∀ i, BM (a i)) ∧ tensorValue a k ≠ 0 ∧
      (∀ i, mark i → μ[a i|D] =ᵐ[μ] 0) ∧
      ∃ (E : Finset J) (w : I → J), (∀ j ∈ E, b ∈ P j) ∧ 0 < τ {z | ∀ j ∈ E, z ∈ P j} ∧
        (∀ i, w i ∈ E) ∧ Joint.Strip.Positive (fun n => Joint.Strip.mean (q n)
          (fun s => ‖∫ y, ∏ i, lineProjection κ u (χ i (w i)) (a i ∘ x) (T s i y) ∂η‖)) := by
  obtain ⟨a,ba,na,ca,hψ,span⟩ := localTest.profiles hx hs lift ht decomp mixture
    hu read he hχ orth normal hd hdx mark ident hf hn hc
  exact ⟨a,ba,na,ca,occ.common_terms hq hl hS hg ba na hx.measurable hT layouts hb
    (fun i j => lineProjection κ u (χ i j) (a i ∘ x)) hψ
    (fun i => (span i).slotApprox (hψ i))⟩

end Dynamics.JointRotation.Join
end

/-! A sufficient condition for a profile model in terms of actual fibre data. -/
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join

open Plane.Shared

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 950000

variable {I J B K Y U Q : Type} [Fintype I] {D : MeasurableSpace K} [m₀ : MeasurableSpace K]
  [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Q]
  {η : Measure Y} [IsProbabilityMeasure η] {ν : Measure U} {κ : Kernel U Y} {u : Y → U}
  {μ : Measure K} [IsProbabilityMeasure μ] {x : Y → K}
  {π : Measure Q} {P : J → Set B} {b : B}

variable [MeasurableSpace B] [Countable J] [IsMarkovKernel κ]
  {g : PairTimes I → ProbabilityMeasure (Slots I → K)} {k : ProbabilityMeasure (Slots I → K)}
  {T : PairTimes I → Slots I → Y → Y} {γ : ProbabilityMeasure (Slots I → Y)}
  {ξ : Kernel Q (Slots I → Y)} {e : Slots I → Q → U} {χ : Slots I → J → Y → ℂ}
  {τ : Measure B} {f : Tests I K}

/-- A direct sufficient condition for the existing profile construction.
In particular it asks for neither projection vectors nor a field whose
L² space is the intersection with the active space. -/
theorem FibreResponse.model (localTest : FibreResponse π ξ e κ x χ P b)
    (hx : MeasurePreserving x η μ) (hT : ∀ a i, MeasurePreserving (T a i) η η)
    (layouts : ∀ a, MeasurePreserving (fun y i => x (T a i y)) η (g a).toMeasure)
    (hs : Sides η γ)
    (lift : MeasurePreserving (fun y i => x (y i)) γ.toMeasure k.toMeasure)
    (ht : SlotEvents γ x) (decomp : η = κ ∘ₘ ν) (mixture : γ.toMeasure = ξ ∘ₘ π)
    (hu : Measurable u) (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t)
    (he : ∀ i, MeasurePreserving (e i) π ν) (hχ : ∀ i j, BM (χ i j))
    (orth : ∀ i j l, j ≠ l → ∀ᵐ t ∂ν, (∫ y, ⟪χ i j y,χ i l y⟫_ℂ ∂κ t) = 0)
    (normal : ∀ i j, b ∈ P j → ∀ᵐ t ∂ν, (∀ᵐ y ∂κ t, χ i j y = 0) ∨
      (∫ y, ⟪χ i j y,χ i j y⟫_ℂ ∂κ t) = 1)
    (hd : D ≤ m₀) (hdx : Measurable[MeasurableSpace.comap u inferInstance,D] x)
    (mark : Slots I → Prop) (ident : ∀ i, mark i → ∃ j, b ∈ P j ∧ χ i j = fun _ => 1)
    (hf : ∀ i, BM (f i)) (hn : tensorValue f k ≠ 0) (hc : ∀ i, mark i → μ[f i|D] =ᵐ[μ] 0)
    (cover : ∀ a : Tests I K, (∀ i, BM (a i)) → tensorValue a k ≠ 0 →
      (∀ i, mark i → μ[a i|D] =ᵐ[μ] 0) →
      ∀ (E : Finset J) (w : Slots I → J), (∀ j ∈ E, b ∈ P j) →
        0 < τ {z | ∀ j ∈ E, z ∈ P j} → (∀ i, w i ∈ E) →
        let H := fun s => ∫ y, ∏ i, lineProjection κ u (χ i (w i)) (a i ∘ x) (T s i y) ∂η
        CountablePieces H ∨ ∀ ε > 0, StateCover H ε) :
    ProfileModel g k τ P b := by
  obtain ⟨a,ba,na,ca,hψ,span⟩ := localTest.profiles hx hs lift ht decomp mixture
    hu read he hχ orth normal hd hdx mark ident hf hn hc
  exact ⟨a,Y,inferInstance,η,inferInstance,x,T,
    fun i j => lineProjection κ u (χ i j) (a i ∘ x),ba,na,hx.measurable,hT,layouts,
    hψ,span,cover a ba na ca⟩

end Dynamics.JointRotation.Join
end
