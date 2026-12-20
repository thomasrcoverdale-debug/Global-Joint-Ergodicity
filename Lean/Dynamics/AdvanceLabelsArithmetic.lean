import Dynamics.AdvanceLabelsBohr

-- Source module Dynamics.AdvanceLabelsRepresentative
section
/-! # Obtaining all small corrections from one representative

No prescribed rotation factor or small transports are inputs. Measurability
is only required for the existence tests on finite tuples of centres.
-/
noncomputable section
open MeasureTheory Filter Topology TopologicalSpace
open scoped Classical
namespace Dynamics.Joint.Strip.Labels.Setting

variable {J U : Type} [Fintype J] [MeasurableSpace U] (D : Setting J U)
    [SecondCountableTopology D.H] {μ : Measure U}
    {L : Type} [AddCommGroup L] (w : L → D.H)

def closeTo (q : D.Q) : Set U :=
  {u | ∃ p : D.Q, Carries (D.name u) w p ∧
    ∀ k, dist (p +ᵥ D.c k) (q +ᵥ D.c k) < D.ε k / 80}

/-- A positive-mass equivalence class contains a positive patch
whose transports are small after translating the representative. -/
theorem normalize_target
    (pos : 0 < μ {u | ∃ p : D.Q, Carries (D.name u) w p})
    (test : ∀ q, NullMeasurableSet (D.closeTo w q) μ) :
    ∃ (E : Set U) (v : L → D.H), MeasurableSet E ∧ 0 < μ E ∧
      ∀ u ∈ E, ∃ p : D.Q, Carries (D.name u) v p ∧
        ∀ k, dist (p +ᵥ D.c k) (D.c k) < D.ε k / 80 := by
  let O (q : D.Q) := ⋂ k : J, {x : J → D.H | dist (x k) (q +ᵥ D.c k) < D.ε k / 80}
  have op (q : D.Q) : IsOpen (O q) := isOpen_iInter_of_finite fun k =>
    isOpen_lt ((continuous_apply k).dist continuous_const) continuous_const
  obtain ⟨s,sc,cov⟩ := isOpen_iUnion_countable O op
  have sub : {u | ∃ p : D.Q, Carries (D.name u) w p} ⊆ ⋃ q ∈ s, D.closeTo w q := by
    rintro u ⟨p,hp⟩
    have h : (fun k => p +ᵥ D.c k) ∈ ⋃ q ∈ s, O q := by
      rw [cov]
      refine Set.mem_iUnion.mpr ⟨p,Set.mem_iInter.mpr fun k => ?_⟩
      simp [D.ep k]
    obtain ⟨q,hq,h⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨q,hq,p,hp,Set.mem_iInter.mp h⟩
  have hex : ∃ q, μ (D.closeTo w q) ≠ 0 := by
    by_contra! hn
    exact pos.ne' (measure_mono_null sub ((measure_biUnion_null_iff sc).mpr fun q _ => hn q))
  obtain ⟨q,hq⟩ := hex
  obtain ⟨E,hs,me,ae⟩ := (test q).exists_measurable_subset_ae_eq
  refine ⟨E,fun a => -q +ᵥ w a,me,by rw [measure_congr ae]; exact pos_iff_ne_zero.mpr hq,?_⟩
  intro u hu
  obtain ⟨p,⟨e,he⟩,small⟩ := hs hu
  refine ⟨-q+p,⟨e,fun a => ?_⟩,fun k => ?_⟩
  · change -q +ᵥ w (e a) = _
    rw [he,add_vadd]
  rw [← dist_vadd q,← add_vadd,add_neg_cancel_left]
  exact small k

variable {Γ : Type} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ] [AddAction Γ U]
    [MeasurableVAdd Γ U] [ErgodicVAdd Γ U μ] [IsProbabilityMeasure μ]

/-- All coordinates whose small strips lie in the resulting Bohr
neighbourhoods work for the same representative. -/
theorem geometry_of_representative
    (B : Γ → D.Q)
    (acts : ∀ g, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g +ᵥ u)) (B g))
    (T : J → Equiv.Perm U) (pres : ∀ j, JointRotation.Pres μ (T j))
    (ident : ∀ j n, D.T j n = ⇑((T j)^n))
    (commute : ∀ j t (g : Γ) u, D.T j t (g +ᵥ u) = g +ᵥ D.T j t u)
    (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
      Summable (fun a => (h (D.name u a)) ^ 2))
    (shift : ∀ᵐ u ∂μ, ∀ j n, Carries (D.name u) (D.name (D.T j n u)) (D.S j n))
    (pos : 0 < μ {u | ∃ p : D.Q, Carries (D.name u) w p})
    (test : ∀ q, NullMeasurableSet (D.closeTo w q) μ) :
    ∃ (S : J → Set Circle) (z : ∀ j, S j → Additive Circle)
      (V : ∀ j, Set (S j → Additive Circle)), (∀ j, V j ∈ 𝓝 0) ∧
      ∀ (C : Coordinates J) (r : J → ℝ) (hr : ∀ j, 0 < r j) (hs : ∀ j, r j < 1/4),
        (∀ j v, ‖stripMap (C.θ j) v‖ < r j → (C.q j * v.1) • z j ∈ V j) →
        (D.adjust C r hr hs D.R).LocalGeometry μ := by
  obtain ⟨E,v,me,pe,hv⟩ := D.normalize_target w pos test
  choose S z V hv' hit using fun j => bohr_returns μ (T j) (pres j) me pe
  refine ⟨S,z,V,hv',fun C r hr hs inside => ?_⟩
  have mp (j n) : MeasurePreserving (D.T j n) μ μ := by rw [ident]; exact pres j n
  have add (j k n u) : D.T j (k+n) u = D.T j n (D.T j k u) := by
    rw [ident,ident,ident,add_comm,zpow_add,Equiv.Perm.mul_apply]
  refine (D.adjust C r hr hs D.R).geometry_of_target B acts mp add commute coord shift v me
    (ae_of_all μ hv) ?_
  intro j x hx
  obtain ⟨a,b,ha,hb,e⟩ := hit j _ (inside j x hx)
  refine ⟨a,b,?_,?_,e⟩
  · change 0 < μ (E ∩ D.T j a ⁻¹' E)
    rw [ident]
    exact ha
  · change 0 < μ (E ∩ D.T j b ⁻¹' E)
    rw [ident]
    exact hb

end Dynamics.Joint.Strip.Labels.Setting
end
end

-- Source module Dynamics.AdvanceLabelsArithmetic
section
/-! # Reducing strip choice to a finite arithmetic problem

For each slot, product topology reduces the neighbourhood to finitely
many frequencies. A parametrization for these frequencies works on a
sufficiently small strip by continuity at zero.
-/
noncomputable section
open MeasureTheory Filter Topology TopologicalSpace
open scoped Classical
namespace Dynamics.Joint.Strip.Labels

/-- The remaining Diophantine input. Only finite lists of frequencies
are needed. This statement is independent of any action or joining. -/
def FiniteParametrization : Prop :=
  ∀ {A : Type} [Fintype A] (x : A → Additive Circle),
    ∃ (I : Type) (_ : Fintype I) (θ : I → ℝ) (q : ℤ)
      (φ : (I → ℝ) →+ (A → Additive Circle)), 0 < q ∧ DenseRange (stripMap θ) ∧
      Continuous φ ∧ ∀ v, φ (stripMap θ v) = (q * v.1) • x

theorem choose_strip (param : FiniteParametrization) {S : Type}
    (z : S → Additive Circle) {V : Set (S → Additive Circle)} (hv : V ∈ 𝓝 0) :
    ∃ (I : Type) (_ : Fintype I) (θ : I → ℝ) (q : ℤ) (r : ℝ),
      0 < q ∧ DenseRange (stripMap θ) ∧ 0 < r ∧ r < 1 / 4 ∧
      ∀ v, ‖stripMap θ v‖ < r → (q * v.1) • z ∈ V := by
  rw [nhds_pi,Filter.mem_pi'] at hv
  obtain ⟨s,U,hU,hsub⟩ := hv
  obtain ⟨I,fin,θ,q,φ,hq,dense,cφ,he⟩ := param (fun a : s => z a.val)
  let W := ⋂ a : s, (fun x : s → Additive Circle => x a) ⁻¹' U a.val
  have hw : W ∈ 𝓝 (φ 0) := by
    rw [map_zero]
    exact Filter.iInter_mem.mpr fun a =>
      ((continuous_apply a).continuousAt.preimage_mem_nhds (hU a.val))
  obtain ⟨δ,hd,sub⟩ := Metric.mem_nhds_iff.mp (cφ.continuousAt.preimage_mem_nhds hw)
  refine ⟨I,fin,θ,q,min δ (1/8),hq,dense,lt_min hd (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro v h
  have hm : φ (stripMap θ v) ∈ W := sub (by
    rw [Metric.mem_ball,dist_zero_right]
    exact h.trans_le (min_le_left _ _))
  rw [he] at hm
  exact hsub fun a ha => Set.mem_iInter.mp hm ⟨a,ha⟩

namespace Setting
variable {J U : Type} [Fintype J] [MeasurableSpace U] (D : Setting J U)
    [SecondCountableTopology D.H] {μ : Measure U}
    {L : Type} [AddCommGroup L] (w : L → D.H)
    {Γ : Type} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ] [AddAction Γ U]
    [MeasurableVAdd Γ U] [ErgodicVAdd Γ U μ] [IsProbabilityMeasure μ]

theorem choose_geometry (param : FiniteParametrization)
    (B : Γ → D.Q)
    (acts : ∀ g, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g +ᵥ u)) (B g))
    (T : J → Equiv.Perm U) (pres : ∀ j, JointRotation.Pres μ (T j))
    (ident : ∀ j n, D.T j n = ⇑((T j)^n))
    (commute : ∀ j t (g : Γ) u, D.T j t (g +ᵥ u) = g +ᵥ D.T j t u)
    (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
      Summable (fun a => (h (D.name u a)) ^ 2))
    (shift : ∀ᵐ u ∂μ, ∀ j n, Carries (D.name u) (D.name (D.T j n u)) (D.S j n))
    (pos : 0 < μ {u | ∃ p : D.Q, Carries (D.name u) w p})
    (test : ∀ q, NullMeasurableSet (D.closeTo w q) μ) :
    ∃ (C : Coordinates J) (r : J → ℝ) (hr : ∀ j, 0 < r j) (hs : ∀ j, r j < 1/4),
      (D.adjust C r hr hs D.R).LocalGeometry μ := by
  obtain ⟨S,z,V,hv,good⟩ := D.geometry_of_representative w B acts T pres ident commute
    coord shift pos test
  choose I fin θ q r hq dense hr hs inside using fun j => choose_strip param (z j) (hv j)
  let C : Coordinates J := @Coordinates.mk J I fin θ dense D.C.d q hq
  exact ⟨C,r,hr,hs,good C r hr hs inside⟩

end Setting
end Dynamics.Joint.Strip.Labels
end
end
