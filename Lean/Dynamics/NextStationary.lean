import Dynamics.JJoinLift
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Dynamics.PlaneUnitary
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Dynamics.NextStationaryStrong
import Dynamics.AdvanceExactSquare

/-! Support and stationarity facts for the operator rectangle.
All support arguments use Borel laws. In particular the product argument
allows two different marginals. -/
open Topology TopologicalSpace Filter MeasureTheory Dynamics.Joint.Support
noncomputable section
namespace Dynamics.JointRotation.Plane.Stationary

variable {M N Ω : Type} [MeasurableSpace M] [MeasurableSpace N]
  [TopologicalSpace M] [TopologicalSpace N] [MeasurableSpace Ω]

theorem carrier_closed (μ : Measure M) : IsClosed (carrier μ) := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  change ¬∀ U ∈ 𝓝 x, μ U ≠ 0 at hx
  push_neg at hx
  obtain ⟨U,hU,hu⟩ := hx
  exact Filter.mem_of_superset (eventually_eventually_nhds.mpr hU) fun y hy h => h U hy hu

theorem carrier_subset {μ : Measure M} {P : Set M} (hc : IsClosed P)
    (ha : ∀ᵐ x ∂μ, x ∈ P) : carrier μ ⊆ P :=
  fun _ hx => by_contra fun hn => hx _ (hc.isOpen_compl.mem_nhds hn) (ae_iff.mp ha)

theorem carrier_map {μ : Measure M} {f : M → N}
    (hf : Continuous f) (hm : Measurable f) {x} (hx : x ∈ carrier μ) :
    f x ∈ carrier (μ.map f) :=
  fun U hU hu => hx _ (hf.continuousAt hU)
    (le_antisymm ((Measure.le_map_apply hm.aemeasurable U).trans_eq hu) (zero_le _))

theorem carrier_prod {μ : Measure M} {ν : Measure N} [SFinite ν]
    {x y} (hx : x ∈ carrier μ) (hy : y ∈ carrier ν) : (x,y) ∈ carrier (μ.prod ν) := by
  intro W hW hw
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp hW
  have zero := measure_mono_null sub hw
  rw [Measure.prod_prod] at zero
  exact mul_ne_zero (hx U hU) (hy V hV) zero

theorem supported [SecondCountableTopology M] (ν : Measure Ω) {f : Ω → M}
    (hf : Measurable f) : ∀ᵐ w ∂ν, f w ∈ carrier (ν.map f) :=
  ae_of_ae_map hf.aemeasurable (conull _)

omit [TopologicalSpace M] [TopologicalSpace N] in
theorem translate_product {ν : Measure Ω} [IsProbabilityMeasure ν]
    {u : Ω → M} {v : Ω → N} (hu : Measurable u) (hv : Measurable v)
    (hp : ν.map (fun w => (u w,v w)) = (ν.map u).prod (ν.map v))
    {M' N' : Type} [MeasurableSpace M'] [MeasurableSpace N']
    {f : M → M'} {g : N → N'} (hf : Measurable f) (hg : Measurable g) :
    ν.map (fun w => (f (u w),g (v w))) = (ν.map (f ∘ u)).prod (ν.map (g ∘ v)) := by
  letI := isProbabilityMeasure_map (μ := ν) hu.aemeasurable
  letI := isProbabilityMeasure_map (μ := ν) hv.aemeasurable
  rw [← Measure.map_map hf hu, ← Measure.map_map hg hv, Measure.map_prod_map _ _ hf hg,
    ← hp, Measure.map_map (hf.prodMap hg) (hu.prodMk hv)]
  rfl

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [MetrizableSpace G]

/-- Preservation of a fixed law extends from almost every translation to
every translation in the support. Test against bounded continuous functions. -/
theorem stable_on_carrier (μ : Measure G) [IsProbabilityMeasure μ] {ν : Measure Ω}
    {q : Ω → G} (hq : Measurable q)
    (hs : ∀ᵐ w ∂ν, μ.map (fun b => q w * b) = μ) :
    ∀ a ∈ carrier (ν.map q), μ.map (fun b => a * b) = μ := by
  intro a ha
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hc : Continuous fun t : G => ∫ b, f (t * b) ∂μ := by
    refine continuous_of_dominated (bound := fun _ => ‖f‖) (fun t => ?_)
      (fun t => Eventually.of_forall fun b => f.norm_coe_le_norm _) (integrable_const _) ?_
    · exact (f.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun b => f.continuous.comp (continuous_id.mul continuous_const)
  have hm (t : G) : Measurable (fun b => t * b) := measurable_const.mul measurable_id
  rw [integral_map (hm a).aemeasurable f.continuous.aestronglyMeasurable]
  have cl : IsClosed {t : G | (∫ b, f (t * b) ∂μ) = ∫ b, f b ∂μ} :=
    isClosed_eq hc continuous_const
  refine carrier_subset cl ?_ ha
  apply (ae_map_iff hq.aemeasurable cl.measurableSet).mpr
  filter_upwards [hs] with w hw
  rw [← integral_map (hm (q w)).aemeasurable f.continuous.aestronglyMeasurable, hw]

end Dynamics.JointRotation.Plane.Stationary
end


/-! Normalizing a rectangle at one conditional law. No independence of
the four edges together is required. The reference points may have
measure zero and are chosen in the supports of the two conditional pairs. -/
open Topology TopologicalSpace Filter MeasureTheory Dynamics.Joint.Support
noncomputable section
namespace Dynamics.JointRotation.Plane.Stationary

variable {Ω M N : Type} [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace N]
    {ρ ν : Measure Ω}

/-- Product independence stated as a joint pushforward identity. -/
def ProductLaw (ρ : Measure Ω) (u : Ω → M) (v : Ω → N) : Prop :=
  ρ.map (fun w => (u w, v w)) = (ρ.map u).prod (ρ.map v)

/-- Fixed conditional marginals and independence of the two pairs,
conditional on the shared variable. -/
structure Fibre {X Y P D : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace P] [MeasurableSpace D] (ν ρ : Measure Ω)
    (u : Ω → X) (v : Ω → Y) (c : Ω → P) (e : Ω → D) : Prop where
  fst : ρ.map u = ν.map u
  snd : ρ.map v = ν.map v
  third : ρ.map c = ν.map c
  fourth : ρ.map e = ν.map e
  pairs : ProductLaw ρ (fun w => (u w,v w)) (fun w => (c w,e w))

theorem fixed_map {u : Ω → M} {f : M → N} (hu : Measurable u) (hf : Measurable f)
    (h : ρ.map u = ν.map u) : ρ.map (f ∘ u) = ν.map (f ∘ u) := by
  rw [← Measure.map_map hf hu, h, Measure.map_map hf hu]

theorem Fibre.map {X Y P D X' Y' P' D' : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace P] [MeasurableSpace D] [MeasurableSpace X'] [MeasurableSpace Y']
    [MeasurableSpace P'] [MeasurableSpace D'] [IsProbabilityMeasure ρ]
    {u : Ω → X} {v : Ω → Y} {c : Ω → P} {e : Ω → D}
    {a : X → X'} {b : Y → Y'} {s : P → P'} {t : D → D'}
    (h : Fibre ν ρ u v c e)
    (hu : Measurable u) (hv : Measurable v) (hc : Measurable c) (he : Measurable e)
    (ha : Measurable a) (hb : Measurable b) (hs : Measurable s) (ht : Measurable t) :
    Fibre ν ρ (a ∘ u) (b ∘ v) (s ∘ c) (t ∘ e) := by
  refine ⟨fixed_map hu ha h.fst, fixed_map hv hb h.snd, fixed_map hc hs h.third,
    fixed_map he ht h.fourth, ?_⟩
  exact translate_product (hu.prodMk hv) (hc.prodMk he) h.pairs (ha.prodMap hb) (hs.prodMap ht)

theorem product_support [TopologicalSpace M] [TopologicalSpace N] [BorelSpace M]
    [BorelSpace N] [SecondCountableTopology M] [SecondCountableTopology N]
    [IsProbabilityMeasure ρ] {u : Ω → M} {v : Ω → N}
    (hu : Measurable u) (hv : Measurable v) (hp : ProductLaw ρ u v)
    {S : Set (M × N)} (cl : IsClosed S) (ae : ∀ᵐ w ∂ρ, (u w,v w) ∈ S) :
    ∀ x ∈ carrier (ρ.map u), ∀ y ∈ carrier (ρ.map v), (x,y) ∈ S := by
  intro x hx y hy
  letI := isProbabilityMeasure_map (μ := ρ) hv.aemeasurable
  have h := carrier_prod hx hy
  rw [← show ρ.map (fun w => (u w,v w)) = _ from hp] at h
  exact carrier_subset cl ((ae_map_iff (hu.prodMk hv).aemeasurable cl.measurableSet).mpr ae) h

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
  {u v c e : Ω → G}

abbrev pair (u v : Ω → G) (w : Ω) := (u w, v w)
def quotient (u v : Ω → G) (w : Ω) := u w * (v w)⁻¹

/-- The two laws coincide, and their common support contains the identity. -/
structure Axis (ν : Measure Ω) (u v : Ω → G) : Prop where
  same : ν.map v = ν.map u
  unit : (1 : G) ∈ carrier (ν.map u)

omit [T2Space G] [IsTopologicalGroup G] in
private theorem ref_axis {f g : G → G} (hu : Measurable u) (hv : Measurable v)
    (hf : Continuous f) (hg : Continuous g)
    (fix₁ : ρ.map u = ν.map u) (fix₂ : ρ.map v = ν.map v)
    {r : G × G} (hr : r ∈ carrier (ρ.map (pair u v))) (hid : f r.1 = 1)
    (diag : ∀ x ∈ carrier (ρ.map (pair u v)), f x.1 = g x.2) :
    Axis ν (f ∘ u) (g ∘ v) ∧
    carrier (ν.map (f ∘ u)) ⊆ closure (Prod.fst '' (Prod.map f g '' carrier (ρ.map (pair u v)))) := by
  have hs : ∀ᵐ w ∂ρ, pair u v w ∈ carrier (ρ.map (pair u v)) := supported ρ (hu.prodMk hv)
  have eq := fixed_map hu hf.measurable fix₁
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← eq, ← fixed_map hv hg.measurable fix₂]
    exact Measure.map_congr (hs.mono fun w hw => (diag _ hw).symm)
  · rw [← eq]
    have hc : Continuous (fun p : G × G => f p.1) := hf.comp continuous_fst
    have hm : Measurable (pair u v) := hu.prodMk hv
    have h := carrier_map hc hc.measurable hr
    rw [hid, Measure.map_map hc.measurable hm] at h
    exact h
  · rw [← eq]
    refine carrier_subset isClosed_closure ?_
    apply (ae_map_iff (hf.measurable.comp hu).aemeasurable isClosed_closure.measurableSet).mpr
    filter_upwards [hs] with w hw
    exact subset_closure ⟨_,⟨_,hw,rfl⟩,rfl⟩

def first (r : G × G) (a : G) := a * r.1⁻¹
def second (r s : G × G) (a : G) := s.1 * a * (s.1 * r.2)⁻¹

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem first_cont (r : G × G) : Continuous (first r) := continuous_id.mul continuous_const

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem second_cont (r s : G × G) : Continuous (second r s) :=
  (continuous_const.mul continuous_id).mul continuous_const

structure Normal (ν : Measure Ω) (u v c e : Ω → G) : Prop where
  left : Axis ν u v
  right : Axis ν c e
  cross : ∀ a ∈ carrier (ν.map u), ∀ b ∈ carrier (ν.map c), Commute a b
  law : ∀ᵐ w ∂ν, u w * e w = c w * v w

set_option maxHeartbeats 600000 in
theorem normalize [IsProbabilityMeasure ρ] (hu : Measurable u) (hv : Measurable v)
    (hc : Measurable c) (he : Measurable e)
    (h : Fibre ν ρ u v c e) (eq : ∀ᵐ w ∂ρ, u w * e w = c w * v w)
    (law : ∀ᵐ w ∂ν, u w * e w = c w * v w) :
    ∃ r s : G × G, r.1 * s.2 = s.1 * r.2 ∧
      Normal ν (first r ∘ u) (second r s ∘ v) (first s ∘ c) (second s r ∘ e) := by
  let R := carrier (ρ.map (pair u v))
  let S := carrier (ρ.map (pair c e))
  have cross : ∀ a ∈ R, ∀ b ∈ S, a.1 * b.2 = b.1 * a.2 := by
    have cl : IsClosed {x : (G × G) × G × G | x.1.1 * x.2.2 = x.2.1 * x.1.2} :=
      isClosed_eq (continuous_fst.fst.mul continuous_snd.snd)
        (continuous_snd.fst.mul continuous_fst.snd)
    exact product_support (hu.prodMk hv) (hc.prodMk he) h.pairs cl eq
  letI := isProbabilityMeasure_map (μ := ρ) (hu.prodMk hv).aemeasurable
  letI := isProbabilityMeasure_map (μ := ρ) (hc.prodMk he).aemeasurable
  obtain ⟨r,hr⟩ : ∃ r, r ∈ R := (conull (ρ.map (pair u v))).exists
  obtain ⟨s,hs⟩ : ∃ s, s ∈ S := (conull (ρ.map (pair c e))).exists
  have eq₀ := cross r hr s hs
  let F := Prod.map (first r) (second r s)
  let K := Prod.map (first s) (second s r)
  have hr' : (1,1) ∈ F '' R := ⟨r,hr,Prod.ext (mul_inv_cancel _) (mul_inv_cancel _)⟩
  have hs' : (1,1) ∈ K '' S := ⟨s,hs,Prod.ext (mul_inv_cancel _) (mul_inv_cancel _)⟩
  have hnorm : ∀ a ∈ F '' R, ∀ b ∈ K '' S, a.1 * b.2 = b.1 * a.2 := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact normalize_rect (cross _ hp _ hq) eq₀
  obtain ⟨d₁,d₂,comm⟩ := reference hr' hs' hnorm
  obtain ⟨l,hl⟩ := ref_axis hu hv (first_cont r) (second_cont r s) h.fst h.snd hr
    (mul_inv_cancel _) (fun x hx => d₁ _ ⟨x,hx,rfl⟩)
  obtain ⟨k,hk⟩ := ref_axis hc he (first_cont s) (second_cont s r) h.third h.fourth hs
    (mul_inv_cancel _) (fun x hx => d₂ _ ⟨x,hx,rfl⟩)
  exact ⟨r,s,eq₀,l,k,fun a ha b hb => comm a (hl ha) b (hk hb),
    law.mono fun _ hw => normalize_rect hw eq₀⟩

end Dynamics.JointRotation.Plane.Stationary
end


/-! The support of the common quotient is a single commuting family.
The two product laws embed the four individual supports into it. -/
open Topology TopologicalSpace Filter MeasureTheory Dynamics.Joint.Support
noncomputable section
namespace Dynamics.JointRotation.Plane.Stationary

variable {Ω G : Type} [MeasurableSpace Ω] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [T2Space G] {ν ρ : Measure Ω} {u v c e : Ω → G}

omit [T2Space G] in
theorem quotient_meas (hu : Measurable u) (hv : Measurable v) :
    Measurable (quotient u v) := hu.mul hv.inv

omit [T2Space G] in
theorem Axis.subset [IsProbabilityMeasure ν] (ax : Axis ν u v)
    (hu : Measurable u) (hv : Measurable v) (hp : ProductLaw ν u v) :
    carrier (ν.map u) ⊆ carrier (ν.map (quotient u v)) := by
  intro x hx
  letI := isProbabilityMeasure_map (μ := ν) hv.aemeasurable
  have hy : (1 : G) ∈ carrier (ν.map v) := by rw [ax.same]; exact ax.unit
  have h := carrier_prod hx hy
  rw [← show ν.map (fun w => (u w,v w)) = _ from hp] at h
  have hc : Continuous fun z : G × G => z.1 * z.2⁻¹ := continuous_fst.mul continuous_snd.inv
  have he := carrier_map hc hc.measurable h
  rw [Measure.map_map hc.measurable (hu.prodMk hv), inv_one, mul_one] at he
  exact he

omit [T2Space G] [IsTopologicalGroup G] [BorelSpace G] in
theorem Normal.equal (h : Normal ν u v c e) (hv : Measurable v) (he : Measurable e) :
    quotient u v =ᵐ[ν] quotient c e := by
  filter_upwards [h.law, supported ν hv, supported ν he] with w hw hv' he'
  rw [h.left.same] at hv'
  rw [h.right.same] at he'
  have hv'' := (h.cross _ hv' _ he').inv_left
  calc
    _ = (u w * e w) * (v w)⁻¹ * (e w)⁻¹ := by
      unfold quotient
      rw [mul_assoc (u w),← hv''.eq]
      group
    _ = _ := by unfold quotient; rw [hw]; group

theorem Normal.commute (h : Normal ν u v c e) (hu : Measurable u) (hv : Measurable v)
    (hc : Measurable c) (he : Measurable e) :
    ∀ a ∈ carrier (ν.map (quotient u v)), ∀ b ∈ carrier (ν.map (quotient u v)), Commute a b := by
  intro a ha b hb
  rw [Measure.map_congr (h.equal hv he)] at hb
  have cl : IsClosed {x : G | x * b = b * x} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  refine carrier_subset cl ?_ ha
  apply (ae_map_iff (quotient_meas hu hv).aemeasurable cl.measurableSet).mpr
  filter_upwards [supported ν hu, supported ν hv] with w hu' hv'
  rw [h.left.same] at hv'
  have cl' : IsClosed {y : G | quotient u v w * y = y * quotient u v w} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  refine carrier_subset cl' ?_ hb
  apply (ae_map_iff (quotient_meas hc he).aemeasurable cl'.measurableSet).mpr
  filter_upwards [supported ν hc, supported ν he] with t hc' he'
  rw [h.right.same] at he'
  have step := fun y hy => (h.cross _ hu' y hy).mul_left (h.cross _ hv' y hy).inv_left
  exact ((step _ hc').mul_right (step _ he').inv_right).eq

/-- A pair of equal, independent quotients is conditionally constant.
The value translates the second marginal to the first. -/
theorem fibre_constant [IsProbabilityMeasure ρ] (hu : Measurable u) (hv : Measurable v)
    (hc : Measurable c) (he : Measurable e) (ax : Axis ν u v)
    (h : Fibre ν ρ u v c e) (eq : quotient u v =ᵐ[ρ] quotient c e) :
    ∃ a, (∀ᵐ w ∂ρ, quotient u v w = a) ∧ (ν.map u).map (fun b => a * b) = ν.map u := by
  have cl : IsClosed {z : (G × G) × G × G | z.1.1 * z.1.2⁻¹ = z.2.1 * z.2.2⁻¹} :=
    isClosed_eq (continuous_fst.fst.mul continuous_fst.snd.inv)
      (continuous_snd.fst.mul continuous_snd.snd.inv)
  have hall := product_support (hu.prodMk hv) (hc.prodMk he) h.pairs cl eq
  obtain ⟨w,hw⟩ := (supported ρ (hc.prodMk he)).exists
  let a := quotient c e w
  have constant : ∀ᵐ t ∂ρ, quotient u v t = a :=
    (supported ρ (hu.prodMk hv)).mono fun t ht => hall _ ht _ hw
  refine ⟨a,constant,?_⟩
  have hm : Measurable fun b => a * b := measurable_const.mul measurable_id
  calc
    _ = (ρ.map v).map (fun b => a * b) := by rw [h.snd,ax.same]
    _ = ρ.map u := by
      rw [Measure.map_map hm hv]
      apply Measure.map_congr
      filter_upwards [constant] with t ht
      exact (congrArg (· * v t) ht.symm).trans (inv_mul_cancel_right _ _)
    _ = _ := h.fst

end Dynamics.JointRotation.Plane.Stationary
end


/-! Factoring the common quotient through the shared variable.
The conditional probability of every measurable set determines the
factor on a single conull set, with no measurable choice assumption. -/
open Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory Dynamics.Joint.Support
noncomputable section
namespace Dynamics.JointRotation.Plane.Stationary

variable {Ω R G : Type} [MeasurableSpace Ω] [MeasurableSpace R]
    {ν : Measure Ω} {z : Ω → R} {κ : Kernel R Ω} [IsMarkovKernel κ]

/-- Disintegration of the graph of the shared cell variable. -/
def GraphLaw (ν : Measure Ω) (z : Ω → R) (κ : Kernel R Ω) : Prop :=
  ν.map (fun w => (z w,w)) = (ν.map z) ⊗ₘ κ

theorem GraphLaw.section_ae [IsProbabilityMeasure ν] (g : GraphLaw ν z κ)
    (hz : Measurable z) {p : Ω → Prop} (ha : ∀ᵐ w ∂ν, p w) :
    ∀ᵐ r ∂ν.map z, ∀ᵐ w ∂κ r, p w := by
  have hm : Measurable (fun w => (z w,w)) := hz.prodMk measurable_id
  letI := isProbabilityMeasure_map (μ := ν) hz.aemeasurable
  have hs : ∀ᵐ t ∂ν.map (fun w => (z w,w)), p t.2 := by
    have he := Measure.map_map measurable_snd (μ := ν) hm
    have hb : ∀ᵐ w ∂(ν.map (fun w => (z w,w))).map Prod.snd, p w := by
      rw [he]
      change ∀ᵐ w ∂ν.map id, p w
      rw [Measure.map_id]
      exact ha
    exact ae_of_ae_map measurable_snd.aemeasurable hb
  rw [show ν.map (fun w => (z w,w)) = _ from g] at hs
  exact Measure.ae_ae_of_ae_compProd hs

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [MetrizableSpace G]

omit [IsTopologicalGroup G] [TopologicalSpace G] [BorelSpace G]
    [SecondCountableTopology G] [MetrizableSpace G] in
theorem select_constant {μ : Measure R} {q : Ω → G} (hq : Measurable q)
    {P : G → Prop}
    (hex : ∀ᵐ r ∂μ, ∃ a, (∀ᵐ w ∂κ r, q w = a) ∧ P a) :
    ∃ f : R → G, Measurable f ∧ ∀ᵐ r ∂μ, (∀ᵐ w ∂κ r, q w = f r) ∧ P (f r) := by
  classical
  obtain ⟨bad,sub,mb,nb⟩ := exists_measurable_superset_of_null (ae_iff.mp hex)
  have sel (r : R) : ∃ a, (r ∈ bad → a = (1 : G)) ∧
      (r ∉ bad → (∀ᵐ w ∂κ r, q w = a) ∧ P a) := by
    by_cases hr : r ∈ bad
    · exact ⟨1,fun _ => rfl,fun hn => (hn hr).elim⟩
    · have ex : ∃ a, (∀ᵐ w ∂κ r, q w = a) ∧ P a :=
        Classical.byContradiction fun hn => hr (sub hn)
      obtain ⟨a,ha⟩ := ex
      exact ⟨a,fun hh => (hr hh).elim,fun _ => ha⟩
  choose f hf using sel
  refine ⟨f,?_,?_⟩
  · intro s hs
    have hzero : MeasurableSet {r | κ r (q ⁻¹' s) = 0} :=
      (κ.measurable_coe (hq hs)) (measurableSet_singleton 0)
    have hbase : MeasurableSet ((fun _ : R => (1 : G)) ⁻¹' s) := measurable_const hs
    have hset : f ⁻¹' s = (bad ∩ ((fun _ : R => (1 : G)) ⁻¹' s)) ∪
        (badᶜ ∩ {r | κ r (q ⁻¹' s) = 0}ᶜ) := by
      ext r
      by_cases hr : r ∈ bad
      · simp [hr,(hf r).1 hr]
      · have heq := ((hf r).2 hr).1
        have hh : f r ∈ s ↔ κ r (q ⁻¹' s) ≠ 0 := by
          constructor
          · intro hm hn
            have ha : ∀ᵐ w ∂κ r, q w ∉ s := by simpa [ae_iff] using hn
            obtain ⟨w,hw,hnw⟩ := (heq.and ha).exists
            exact hnw (hw.symm ▸ hm)
          · intro hn
            by_contra hh
            have ha : ∀ᵐ w ∂κ r, q w ∉ s := heq.mono fun w hw => hw.symm ▸ hh
            exact hn (by simpa [ae_iff] using ha)
        simp [hr,hh]
    rw [hset]
    exact (mb.inter hbase).union (mb.compl.inter hzero.compl)
  · have good : ∀ᵐ r ∂μ, r ∉ bad := by simpa [ae_iff] using nb
    exact good.mono fun r hr => (hf r).2 hr

variable {u v c e : Ω → G}

theorem factor [IsProbabilityMeasure ν] (g : GraphLaw ν z κ) (hz : Measurable z)
    (hu : Measurable u) (hv : Measurable v) (hc : Measurable c) (he : Measurable e)
    (h : Normal ν u v c e) (fib : ∀ᵐ r ∂ν.map z, Fibre ν (κ r) u v c e) :
    ∃ f : R → G, Measurable f ∧
      (∀ᵐ w ∂ν, u w = f (z w) * v w ∧ c w = f (z w) * e w) ∧
      ∀ a ∈ carrier (ν.map (quotient u v)), (ν.map u).map (fun b => a * b) = ν.map u := by
  have eq := h.equal hv he
  have hq := quotient_meas hu hv
  have ex : ∀ᵐ r ∂ν.map z, ∃ a, (∀ᵐ w ∂κ r, quotient u v w = a) ∧
      (ν.map u).map (fun b => a * b) = ν.map u := by
    filter_upwards [fib, g.section_ae hz eq] with r hr hr'
    exact fibre_constant hu hv hc he h.left hr hr'
  obtain ⟨f,hf,hf'⟩ := select_constant hq ex
  have ae : ∀ᵐ w ∂ν, quotient u v w = f (z w) := by
    have hm : MeasurableSet {t : R × Ω | quotient u v t.2 = f t.1} :=
      ((hq.comp measurable_snd).prodMk (hf.comp measurable_fst))
        (isClosed_eq continuous_fst continuous_snd).measurableSet
    have ha : ∀ᵐ t ∂(ν.map z) ⊗ₘ κ, quotient u v t.2 = f t.1 :=
      Measure.ae_compProd_of_ae_ae hm (hf'.mono fun _ hr => hr.1)
    rw [← show ν.map (fun w => (z w,w)) = _ from g] at ha
    exact ae_of_ae_map (hz.prodMk measurable_id).aemeasurable ha
  refine ⟨f,hf,?_,?_⟩
  · filter_upwards [ae,eq] with w hw heq
    exact ⟨((congrArg (· * v w) hw.symm).trans (inv_mul_cancel_right _ _)).symm,
      ((congrArg (· * e w) (hw.symm.trans heq)).trans (inv_mul_cancel_right _ _)).symm⟩
  · letI := isProbabilityMeasure_map (μ := ν) hu.aemeasurable
    apply stable_on_carrier _ hq
    filter_upwards [ae,ae_of_ae_map hz.aemeasurable hf'] with w hw heq
    rw [hw]
    exact heq.2

end Dynamics.JointRotation.Plane.Stationary
end


/-! The conditional data for normalization follow from ordinary pair
independence and independence of the two pairs given the shared cell. -/
open Filter MeasureTheory ProbabilityTheory
noncomputable section
namespace Dynamics.JointRotation.Plane.Stationary

variable {Ω X Y P D R : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace P] [MeasurableSpace D] [MeasurableSpace R]
  {ν : Measure Ω} [IsProbabilityMeasure ν]
  {x : Ω → X} {y : Ω → Y} {p : Ω → P} {d : Ω → D} {z : Ω → R}
  [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace P] [StandardBorelSpace D]
  {κ : Kernel R Ω} [IsMarkovKernel κ]

theorem GraphLaw.canonical [StandardBorelSpace Ω] [Nonempty Ω] (hz : Measurable z) :
    GraphLaw ν z (ν.map (fun w => (z w,w))).condKernel := by
  let μ := ν.map (fun w => (z w,w))
  have hm : Measurable (fun w => (z w,w)) := hz.prodMk measurable_id
  have h : μ.fst = ν.map z := Measure.map_map measurable_fst hm
  exact (μ.disintegrate μ.condKernel).symm.trans
    (congrArg (fun ρ => ρ ⊗ₘ μ.condKernel) h)

theorem GraphLaw.fixed (g : GraphLaw ν z κ) (hz : Measurable z)
    (hx : Measurable x) (ind : ProductLaw ν z x) :
    ∀ᵐ r ∂ν.map z, (κ r).map x = ν.map x := by
  letI := isProbabilityMeasure_map (μ := ν) hz.aemeasurable
  letI := isProbabilityMeasure_map (μ := ν) hx.aemeasurable
  letI := Kernel.IsMarkovKernel.map κ hx
  have hm : Measurable (Prod.map (id : R → R) x) := measurable_id.prodMap hx
  have hmap : (ν.map z) ⊗ₘ κ.map x = ((ν.map z) ⊗ₘ κ).map (Prod.map id x) := by
    ext s hs
    rw [Measure.compProd_apply hs,Measure.map_apply hm hs,Measure.compProd_apply (hm hs)]
    apply lintegral_congr
    intro r
    rw [Kernel.map_apply' κ hx r (measurable_prodMk_left hs)]
    rfl
  have eq : (ν.map z) ⊗ₘ κ.map x = (ν.map z) ⊗ₘ Kernel.const R (ν.map x) := by
    have hg : Measurable (fun w => (z w,w)) := hz.prodMk measurable_id
    rw [hmap,← show ν.map (fun w => (z w,w)) = _ from g,Measure.compProd_const,
      Measure.map_map hm hg]
    exact ind
  filter_upwards [Kernel.ae_eq_of_compProd_eq eq] with r hr
  rw [Kernel.map_apply κ hx,Kernel.const_apply] at hr
  exact hr

theorem GraphLaw.fibres (g : GraphLaw ν z κ) (hz : Measurable z)
    (hx : Measurable x) (hy : Measurable y) (hp : Measurable p) (hd : Measurable d)
    (zx : ProductLaw ν z x) (zy : ProductLaw ν z y)
    (zp : ProductLaw ν z p) (zd : ProductLaw ν z d)
    (pairs : ∀ᵐ r ∂ν.map z, ProductLaw (κ r) (fun w => (x w,y w)) (fun w => (p w,d w))) :
    ∀ᵐ r ∂ν.map z, Fibre ν (κ r) x y p d := by
  filter_upwards [g.fixed hz hx zx,g.fixed hz hy zy,g.fixed hz hp zp,g.fixed hz hd zd,pairs]
    with r h1 h2 h3 h4 h5
  exact ⟨h1,h2,h3,h4,h5⟩

end Dynamics.JointRotation.Plane.Stationary
end


/-! All five edge coordinates land in a single measurable family.
The family is the support of the common quotient. Each edge is a
measurable function of its own argument, everywhere. -/
open Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory Dynamics.Joint.Support
noncomputable section
namespace Dynamics.JointRotation.Plane.Stationary

variable {Ω R X Y P D G : Type} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace P] [MeasurableSpace D]
  [Group G] [MeasurableSpace G] {ν : Measure Ω} {z : Ω → R}
  {x : Ω → X} {y : Ω → Y} {p : Ω → P} {d : Ω → D}
  {A : X → G} {B : Y → G} {C : P → G} {E : D → G}

structure Family (ν : Measure Ω) (x : Ω → X) (y : Ω → Y) (p : Ω → P)
    (d : Ω → D) (z : Ω → R) (G : Type) [Group G] [MeasurableSpace G] where
  S : Set G
  a : X → S
  b : Y → S
  c : P → S
  e : D → S
  f : R → S
  ma : Measurable a
  mb : Measurable b
  mc : Measurable c
  me : Measurable e
  mf : Measurable f
  row : ∀ᵐ w ∂ν, (a (x w)).val = (f (z w)).val * (b (y w)).val
  col : ∀ᵐ w ∂ν, (c (p w)).val = (f (z w)).val * (e (d w)).val
  comm : ∀ i j : S, Commute i.val j.val
  V : Ω → G
  mV : Measurable V
  inv : ∀ i : S, (ν.map V).map (fun t => i.val * t) = ν.map V

variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [SecondCountableTopology G] [MetrizableSpace G]
    {κ : Kernel R Ω} [IsMarkovKernel κ] [IsProbabilityMeasure ν]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MetrizableSpace G] in
private theorem retract {S : Set G} (cl : IsClosed S) (one : (1 : G) ∈ S) :
    ∃ j : G → S, Measurable j ∧ ∀ t ∈ S, (j t).val = t := by
  classical
  let r : G → G := fun t => if t ∈ S then t else 1
  have hr : Measurable r := Measurable.ite cl.measurableSet measurable_id measurable_const
  have hs : ∀ t, r t ∈ S := fun t => by unfold r; split <;> assumption
  exact ⟨fun t => ⟨r t,hs t⟩, hr.subtype_mk, fun t ht => if_pos ht⟩

set_option maxHeartbeats 750000 in
theorem assemble (g : GraphLaw ν z κ) (hz : Measurable z)
    (hx : Measurable x) (hy : Measurable y) (hp : Measurable p) (hd : Measurable d)
    (ha : Measurable A) (hb : Measurable B) (hc : Measurable C) (he : Measurable E)
    (ind₁ : ProductLaw ν x y) (ind₂ : ProductLaw ν p d)
    (fib : ∀ᵐ r ∂ν.map z, Fibre ν (κ r) x y p d)
    (h : Normal ν (A ∘ x) (B ∘ y) (C ∘ p) (E ∘ d)) :
    ∃ F : Family ν x y p d z G, ∀ᵐ w ∂ν,
      (F.a (x w)).val = A (x w) ∧ (F.b (y w)).val = B (y w) ∧
      (F.c (p w)).val = C (p w) ∧ (F.e (d w)).val = E (d w) := by
  have hu := ha.comp hx
  have hv := hb.comp hy
  have hk := hc.comp hp
  have ht := he.comp hd
  have fib' := fib.mono fun _ hr => hr.map hx hy hp hd ha hb hc he
  obtain ⟨f,hf,hf',hi⟩ := factor g hz hu hv hk ht h fib'
  let S := carrier (ν.map (quotient (A ∘ x) (B ∘ y)))
  have left : carrier (ν.map (A ∘ x)) ⊆ S :=
    h.left.subset hu hv (translate_product hx hy ind₁ ha hb)
  have right : carrier (ν.map (C ∘ p)) ⊆ S := by
    unfold S
    rw [Measure.map_congr (h.equal hv ht)]
    exact h.right.subset hk ht (translate_product hp hd ind₂ hc he)
  obtain ⟨j,mj,hj⟩ := retract (carrier_closed _) (left h.left.unit)
  have info : ∀ᵐ w ∂ν, (j (A (x w))).val = A (x w) ∧
      (j (B (y w))).val = B (y w) ∧ (j (C (p w))).val = C (p w) ∧
      (j (E (d w))).val = E (d w) ∧ (j (f (z w))).val = f (z w) := by
    filter_upwards [supported ν hu, supported ν hv, supported ν hk, supported ν ht,
      supported ν (quotient_meas hu hv),hf'] with w hu' hv' hk' ht' hq hw
    rw [h.left.same] at hv'
    rw [h.right.same] at ht'
    have em : quotient (A ∘ x) (B ∘ y) w = f (z w) := by
      unfold quotient
      rw [hw.1,mul_inv_cancel_right]
    exact ⟨hj _ (left hu'),hj _ (left hv'),hj _ (right hk'),hj _ (right ht'),hj _ (em ▸ hq)⟩
  have row : ∀ᵐ w ∂ν, (j (A (x w))).val = (j (f (z w))).val * (j (B (y w))).val := by
    filter_upwards [hf',info] with w hw hinfo
    rw [hinfo.1,hinfo.2.1,hinfo.2.2.2.2]
    exact hw.1
  have col : ∀ᵐ w ∂ν, (j (C (p w))).val = (j (f (z w))).val * (j (E (d w))).val := by
    filter_upwards [hf',info] with w hw hinfo
    rw [hinfo.2.2.1,hinfo.2.2.2.1,hinfo.2.2.2.2]
    exact hw.2
  refine ⟨⟨S,j ∘ A,j ∘ B,j ∘ C,j ∘ E,j ∘ f,mj.comp ha,mj.comp hb,mj.comp hc,mj.comp he,
    mj.comp hf,row,col,fun i k => h.commute hu hv hk ht _ i.property _ k.property,
    A ∘ x,hu,fun i => hi _ i.property⟩, ?_⟩
  exact info.mono fun _ hw => ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1⟩

set_option maxHeartbeats 750000 in
/-- From the raw rectangle to one stationary, commuting family. The
translations are explicit, so matrix coefficients can be recovered. -/
theorem from_square (g : GraphLaw ν z κ) (hz : Measurable z)
    (hx : Measurable x) (hy : Measurable y) (hp : Measurable p) (hd : Measurable d)
    (ha : Measurable A) (hb : Measurable B) (hc : Measurable C) (he : Measurable E)
    (ind₁ : ProductLaw ν x y) (ind₂ : ProductLaw ν p d)
    (fib : ∀ᵐ r ∂ν.map z, Fibre ν (κ r) x y p d)
    (law : ∀ᵐ w ∂ν, A (x w) * E (d w) = C (p w) * B (y w)) :
    ∃ (F : Family ν x y p d z G) (r s : G × G), r.1 * s.2 = s.1 * r.2 ∧
      ∀ᵐ w ∂ν, (F.a (x w)).val = first r (A (x w)) ∧
        (F.b (y w)).val = second r s (B (y w)) ∧
        (F.c (p w)).val = first s (C (p w)) ∧
        (F.e (d w)).val = second s r (E (d w)) := by
  letI := isProbabilityMeasure_map (μ := ν) hz.aemeasurable
  obtain ⟨t,ht,ht'⟩ := (fib.and (g.section_ae hz law)).exists
  obtain ⟨r,s,hrs,h⟩ := normalize (ha.comp hx) (hb.comp hy) (hc.comp hp) (he.comp hd)
    (ht.map hx hy hp hd ha hb hc he) ht' law
  obtain ⟨F,hF⟩ := assemble g hz hx hy hp hd ((first_cont r).measurable.comp ha)
    ((second_cont r s).measurable.comp hb) ((first_cont s).measurable.comp hc)
    ((second_cont s r).measurable.comp he) ind₁ ind₂ fib h
  exact ⟨F,r,s,hrs,hF⟩

end Dynamics.JointRotation.Plane.Stationary
end


/-! A stationary commuting family constructed from the actual operator
rectangle, with its four translated edge identities. This keeps the
two fixed identifications on the left as well as on the right. -/
open Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped InnerProduct
noncomputable section
namespace Dynamics.JointRotation.Plane.Stationary
open scoped Dynamics.JointRotation.Plane.Strong

variable {Ω X Y P D R H : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace P] [MeasurableSpace D] [MeasurableSpace R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]
  {ν : Measure Ω} {x : Ω → X} {y : Ω → Y} {p : Ω → P} {d : Ω → D} {z : Ω → R}

namespace Family
variable (J : Family ν x y p d z (Strong.U H))

def op (i : J.S) : H →L[ℂ] H := i.val.toLinearIsometry.toContinuousLinearMap

theorem measurable_op (v : H) : Measurable fun i => J.op i v :=
  (Strong.eval v).measurable.comp measurable_subtype_coe

omit [MeasurableSpace H] [BorelSpace H] in
theorem inner_op (i : J.S) (v w : H) :
    @inner ℂ _ _ (J.op i v) (J.op i w) = @inner ℂ _ _ v w :=
  i.val.inner_map_map v w

omit [MeasurableSpace H] [BorelSpace H] in
theorem commute_op (i j : J.S) (v : H) : J.op i (J.op j v) = J.op j (J.op i v) :=
  congrArg (fun a : Strong.U H => a v) (J.comm i j).eq

theorem measurable_V (v : H) : Measurable fun w => J.V w v :=
  (Strong.eval v).measurable.comp J.mV

theorem stationary_op (i : J.S) (v : H) :
    ν.map (fun w => J.op i (J.V w v)) = ν.map (fun w => J.V w v) := by
  have hm : Measurable fun t : Strong.U H => i.val * t := measurable_const.mul measurable_id
  have h := congrArg (Measure.map (fun t : Strong.U H => t v)) (J.inv i)
  rw [Measure.map_map (Strong.eval v).measurable hm,
      Measure.map_map ((Strong.eval v).measurable.comp hm) J.mV,
      Measure.map_map (Strong.eval v).measurable J.mV] at h
  exact h

end Family

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem first_apply (r : Strong.U H × Strong.U H) (a : Strong.U H) (v : H) :
    first r a (r.1 v) = a v :=
  congrArg a (r.1.symm_apply_apply v)

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem second_apply (r s : Strong.U H × Strong.U H) (a : Strong.U H) (v : H) :
    second r s a ((s.1 * r.2) v) = s.1 (a v) :=
  congrArg (s.1 * a) ((s.1 * r.2).symm_apply_apply v)

variable {V W L : Type} [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
  [StandardBorelSpace Ω] [StandardBorelSpace X] [StandardBorelSpace Y]
  [StandardBorelSpace D] [StandardBorelSpace P] [IsProbabilityMeasure ν]
  {κ : Kernel R Ω} [IsMarkovKernel κ]
  {F : X → V →L[ℂ] H} {G : Y → L →L[ℂ] W}
  {K : P → W →L[ℂ] H} {N : D → L →L[ℂ] V}

set_option maxHeartbeats 1300000 in
/-- Appendix A.3, starting with a constant-Gram square on the active
spaces. The family contains the measurable common quotient. Its basis
can therefore be chosen by the stationary diagonalization theorem. -/
theorem from_rectangle
    (g : GraphLaw ν z κ) (hz : Measurable z)
    (hx : Measurable x) (hy : Measurable y) (hp : Measurable p) (hd : Measurable d)
    (ind₁ : ProductLaw ν x y) (ind₂ : ProductLaw ν p d)
    (fib : ∀ᵐ r ∂ν.map z, Fibre ν (κ r) x y p d)
    (mf : ∀ v, Measurable fun a => F a v) (mg : ∀ l, Measurable fun a => G a l)
    (mk : ∀ w, Measurable fun a => K a w) (mn : ∀ l, Measurable fun a => N a l)
    {B : V →L[ℂ] V} {S : L →L[ℂ] L} {T : W →L[ℂ] W} {Z : L →L[ℂ] L}
    (law : ∀ᵐ ω ∂ν, Rect (F (x ω)) (G (y ω)) (K (p ω)) (N (d ω)) ∧
      DenseRange (F (x ω)) ∧ DenseRange (G (y ω)) ∧
      DenseRange (K (p ω)) ∧ DenseRange (N (d ω)) ∧
      Function.Injective (F (x ω)) ∧ Function.Injective (K (p ω)) ∧
      Function.Injective (N (d ω)) ∧
      (F (x ω))† ∘L F (x ω) = B ∧ (G (y ω))† ∘L G (y ω) = S ∧
      (K (p ω))† ∘L K (p ω) = T ∧ (N (d ω))† ∘L N (d ω) = Z) :
    ∃ (J : Family ν x y p d z (Strong.U H)) (ω₀ : Ω) (a c b : Strong.U H), ∀ᵐ ω ∂ν,
      (∀ v, J.op (J.a (x ω)) (a (F (x ω₀) v)) = F (x ω) v) ∧
      (∀ l, J.op (J.b (y ω)) (b (K (p ω₀) (G (y ω₀) l))) = c (K (p ω₀) (G (y ω) l))) ∧
      (∀ w, J.op (J.c (p ω)) (c (K (p ω₀) w)) = K (p ω) w) ∧
      (∀ l, J.op (J.e (d ω)) (b (F (x ω₀) (N (d ω₀) l))) = a (F (x ω₀) (N (d ω) l))) := by
  obtain ⟨ω₀,A,U,C,E,mA,mU,mC,mE,eq⟩ := measurable_unitary_square hx hy hp hd mf mg mk mn law
  have rect : ∀ᵐ w ∂ν, A (x w) * E (d w) = C (p w) * U (y w) :=
    eq.mono fun _ hw => DFunLike.ext _ _ hw.2.2.2.2
  obtain ⟨J,r,s,hrs,hJ⟩ := from_square g hz hx hy hp hd (Strong.measurable mA)
    (Strong.measurable mU) (Strong.measurable mC) (Strong.measurable mE) ind₁ ind₂ fib rect
  refine ⟨J,ω₀,r.1,s.1,s.1 * r.2,?_⟩
  filter_upwards [eq,hJ] with w hw hj
  obtain ⟨ha,hb,hc,he,-⟩ := hw
  obtain ⟨ja,jb,jc,je⟩ := hj
  change (∀ v, (J.a (x w)).val (r.1 (F (x ω₀) v)) = F (x w) v) ∧
      (∀ l, (J.b (y w)).val ((s.1 * r.2) (K (p ω₀) (G (y ω₀) l))) =
        s.1 (K (p ω₀) (G (y w) l))) ∧
      (∀ v, (J.c (p w)).val (s.1 (K (p ω₀) v)) = K (p w) v) ∧
      (∀ l, (J.e (d w)).val ((s.1 * r.2) (F (x ω₀) (N (d ω₀) l))) =
        r.1 (F (x ω₀) (N (d w) l)))
  rw [ja,jb,jc,je]
  exact ⟨fun v => (first_apply _ _ _).trans (ha v),
    fun l => (second_apply _ _ _ _).trans (congrArg s.1 (hb l)),
    fun v => (first_apply _ _ _).trans (hc v),
    fun l => by rw [← hrs,second_apply,he]⟩

end Dynamics.JointRotation.Plane.Stationary
end
