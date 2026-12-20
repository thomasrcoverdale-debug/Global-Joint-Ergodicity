import Dynamics.PlaneLaw
import Mathlib.Data.Nat.Pairing
import Dynamics.NextParam
import Dynamics.AdvanceLabelsCover

/-! # Positive sections of a standard Borel coupling

Retain the event indicator as an additional coordinate before passing
to the law of the two states. This gives a positive measurable subset
of the projection even when the projection itself is not known Borel. -/
noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace Dynamics.Joint.Strip.Labels.Param

variable {Ω U V : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [StandardBorelSpace Ω] [StandardBorelSpace U] [StandardBorelSpace V]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {μ : Measure U} {ν : Measure V}

omit [MeasurableSpace V] [StandardBorelSpace V] in
theorem positive_projection (z : Ω → U) (mz : Measurable z)
    (ac : ρ.map z ≪ μ) {s : Set Ω} (ms : MeasurableSet s) (ps : 0 < ρ s)
    {P : Ω → Prop} (hp : ∀ᵐ ω ∂ρ, P ω) :
    ∃ E : Set U, MeasurableSet E ∧ 0 < μ E ∧
      ∀ u ∈ E, ∃ ω ∈ s, z ω = u ∧ P ω := by
  let b := s.piecewise (fun _ => true) (fun _ => false)
  let f := fun ω => (z ω,b ω)
  have mf : Measurable f := mz.prodMk (measurable_const.piecewise ms measurable_const)
  obtain ⟨N,sub,mN,hN⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (JointRotation.Plane.ae_sections mf hp))
  let E := (fun u : U => (u,true)) ⁻¹' Nᶜ
  have mE : MeasurableSet E := (measurable_id.prodMk measurable_const) mN.compl
  refine ⟨E,mE,?_,fun u hu => ?_⟩
  · by_contra! h
    have hz := ac (nonpos_iff_eq_zero.mp h)
    rw [Measure.map_apply mz mE] at hz
    rw [Measure.map_apply mf mN] at hN
    apply ps.ne'
    refine measure_mono_null ?_ (measure_union_null hz hN)
    intro ω hω
    by_cases hw : f ω ∈ N
    · exact Or.inr hw
    · left
      change (z ω,true) ∉ N
      simpa [f,b,hω] using hw
  · have h : ∃ ω, f ω = (u,true) ∧ P ω := by
      by_contra hn
      exact hu (sub hn)
    obtain ⟨ω,he,hw⟩ := h
    change (z ω,b ω) = (u,true) at he
    obtain ⟨eq,flag⟩ := Prod.mk.inj he
    refine ⟨ω,?_,eq,hw⟩
    by_contra hn
    simp [b,hn] at flag

theorem positive_section [SFinite μ] (x : Ω → U) (y : Ω → V)
    (mx : Measurable x) (my : Measurable y)
    (ac : ρ.map (fun ω => (y ω,x ω)) ≪ ν.prod μ)
    {s : Set Ω} (ms : MeasurableSet s) (ps : 0 < ρ s)
    {P : Ω → Prop} (hp : ∀ᵐ ω ∂ρ, P ω) :
    ∃ (v : V) (E : Set U), MeasurableSet E ∧ 0 < μ E ∧
      ∀ u ∈ E, ∃ ω ∈ s, x ω = u ∧ y ω = v ∧ P ω := by
  obtain ⟨F,mF,pF,hF⟩ := positive_projection _ (my.prodMk mx) ac ms ps hp
  obtain ⟨v,hv⟩ : ∃ v, 0 < μ (Prod.mk v ⁻¹' F) := by
    by_contra! hn
    have hz (v) := nonpos_iff_eq_zero.mp (hn v)
    rw [Measure.prod_apply mF] at pF
    simp [hz] at pF
  refine ⟨v,_,measurable_prodMk_left mF,hv,fun u hu => ?_⟩
  obtain ⟨ω,hs,he,hw⟩ := hF (v,u) hu
  exact ⟨ω,hs,(Prod.mk.inj he).2,(Prod.mk.inj he).1,hw⟩

end Dynamics.Joint.Strip.Labels.Param
end

/-! # Countably many isolating patches from measurable enumerations

One list of centres and radii works at every slot. The enumeration
may repeat labels. Only scalar distances and summability of the
positive coordinates are used. -/
noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped Classical
namespace Dynamics.Joint.Strip.Labels.Setting

variable {J U : Type} [MeasurableSpace U] (D : Setting J U) {μ : Measure U}

theorem section_measurable
    (a : ∀ u, ℕ → D.I u) (sur : ∀ u, Function.Surjective (a u))
    (j : J) (c : D.H) (r : ℝ)
    (near : Measurable (fun u => dist (D.b j u) c))
    (meas : ∀ n, Measurable (fun u => dist (D.name u (a u n)) (D.b j u))) :
    MeasurableSet {u | SectionAt (D.name u) (D.b j u) c r} := by
  let d := fun n u => dist (D.name u (a u n)) (D.b j u)
  have eq : {u | SectionAt (D.name u) (D.b j u) c r} =
      (⋃ n, {u | d n u = 0}) ∩ {u | dist (D.b j u) c < r/20} ∩
       ⋂ n, ({u | d n u = 0} ∪ {u | r ≤ d n u}) := by
    ext u
    constructor
    · intro h
      obtain ⟨l,hl⟩ := h.mem
      obtain ⟨n,hn⟩ := sur u l
      refine ⟨⟨Set.mem_iUnion.mpr ⟨n,dist_eq_zero.mpr (by rw [hn,hl])⟩,h.near⟩,
        Set.mem_iInter.mpr fun m => ?_⟩
      rcases lt_or_ge (d m u) r with hd|hd
      · exact Or.inl (dist_eq_zero.mpr (h.sep _ ⟨a u m,rfl⟩ hd))
      · exact Or.inr hd
    · rintro ⟨⟨h,hc⟩,hd⟩
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
      refine ⟨⟨a u n,dist_eq_zero.mp hn⟩,hc,?_⟩
      rintro _ ⟨l,rfl⟩ hl
      obtain ⟨m,rfl⟩ := sur u l
      rcases Set.mem_iInter.mp hd m with hm|hm
      · exact dist_eq_zero.mp hm
      · exact (not_lt.mpr hm hl).elim
  rw [eq]
  have mz n : MeasurableSet {u | d n u = 0} := measurableSet_eq_fun (meas n) measurable_const
  exact ((MeasurableSet.iUnion mz).inter (measurableSet_lt near measurable_const)).inter
    (MeasurableSet.iInter fun n => (mz n).union (measurableSet_le measurable_const (meas n)))

theorem patches [SecondCountableTopology D.H]
    (a : ∀ u, ℕ → D.I u) (sur : ∀ u, Function.Surjective (a u))
    (near : ∀ j c, Measurable (fun u => dist (D.b j u) c))
    (meas : ∀ j n, Measurable (fun u => dist (D.name u (a u n)) (D.b j u)))
    (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ l, 0 < h (D.name u l)) ∧
      Summable (fun l => (h (D.name u l)) ^ 2)) :
    ∃ (c : ℕ → D.H) (r : ℕ → ℝ) (P : J → ℕ → Set U), (∀ n, 0 < r n) ∧
      (∀ j n, MeasurableSet (P j n)) ∧
      (∀ j n u, u ∈ P j n → SectionAt (D.name u) (D.b j u) (c n) (r n)) ∧
      ∀ᵐ u ∂μ, ∀ j, D.b j u ∈ Set.range (D.name u) → u ∈ ⋃ n, P j n := by
  letI : Nonempty D.H := ⟨D.c D.i⟩
  let c := fun n : ℕ => denseSeq D.H n.unpair.1
  let r := fun n : ℕ => 1 / ((n.unpair.2 : ℝ) + 1)
  let P := fun j n => {u | SectionAt (D.name u) (D.b j u) (c n) (r n)}
  refine ⟨c,r,P,fun n => by unfold r; positivity,fun j n =>
    D.section_measurable a sur _ _ _ (near j (c n)) (meas j),fun _ _ _ h => h,?_⟩
  filter_upwards [coord] with u hu j hj
  obtain ⟨h,m,p,s⟩ := hu
  obtain ⟨l,hl⟩ := hj
  obtain ⟨η,hη,sep⟩ := (isolate _ h m p s l).2
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hη
  obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq D.H)
    (D.b j u) ((1 / ((n:ℝ)+1)) / 20) (by positivity)
  refine Set.mem_iUnion.mpr ⟨Nat.pair k n,⟨⟨l,hl⟩,?_,?_⟩⟩
  · simpa only [c,r,Nat.unpair_pair] using hk
  · rintro _ ⟨i,rfl⟩ hi
    rw [← hl] at hi ⊢
    apply sep i
    exact lt_trans hi (by simpa only [r,Nat.unpair_pair] using hn)

end Dynamics.Joint.Strip.Labels.Setting
end

/-! # A common target directly from the coupled states

A positive part of the coupling moves the finitely many given centres
into one small patch. Taking a section with the second state fixed
gives a positive patch in the first marginal and a common target.
The two states need only have a joint law absolutely continuous
with respect to the product. -/
noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped Classical
namespace Dynamics.Joint.Strip.Labels.Setting

variable {J U : Type} [Fintype J] [MeasurableSpace U] (D : Setting J U)
    [SecondCountableTopology D.H] {μ : Measure U} [IsProbabilityMeasure μ]
    {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace Ω]
    [StandardBorelSpace U] [StandardBorelSpace V]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {ν : Measure V}

theorem target_of_coupling (x : Ω → U) (y : Ω → V) (mx : Measurable x) (my : Measurable y)
    (ac : ρ.map (fun ω => (y ω,x ω)) ≪ ν.prod μ)
    {L : V → Type} [∀ v, AddCommGroup (L v)] (w : ∀ v, L v → D.H) (p : Ω → D.Q)
    (mp : ∀ k (q : D.Q), Measurable (fun ω => dist (p ω +ᵥ D.c k) (q +ᵥ D.c k)))
    {A : Set Ω} (mA : MeasurableSet A) (pA : 0 < ρ A)
    (carr : ∀ᵐ ω ∂ρ, ω ∈ A → Carries (D.name (x ω)) (w (y ω)) (p ω)) :
    ∃ (v : V) (t : L v → D.H) (E : Set U), MeasurableSet E ∧ 0 < μ E ∧
      ∀ u ∈ E, ∃ d : D.Q, Carries (D.name u) t d ∧
        ∀ k, dist (d +ᵥ D.c k) (D.c k) < D.ε k / 80 := by
  let O (q : D.Q) := ⋂ k : J, {z : J → D.H | dist (z k) (q +ᵥ D.c k) < D.ε k / 80}
  have op (q : D.Q) : IsOpen (O q) := isOpen_iInter_of_finite fun k =>
    isOpen_lt ((continuous_apply k).dist continuous_const) continuous_const
  obtain ⟨s,sc,cov⟩ := isOpen_iUnion_countable O op
  let F (q : D.Q) := A ∩ ⋂ k : J, {ω | dist (p ω +ᵥ D.c k) (q +ᵥ D.c k) < D.ε k / 80}
  have sub : A ⊆ ⋃ q ∈ s, F q := by
    intro ω hω
    have h : (fun k => p ω +ᵥ D.c k) ∈ ⋃ q ∈ s, O q := by
      rw [cov]
      refine Set.mem_iUnion.mpr ⟨p ω,Set.mem_iInter.mpr fun k => ?_⟩
      simp [D.ep k]
    obtain ⟨q,hq,h⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨q,hq,hω,Set.mem_iInter.mpr fun k => Set.mem_iInter.mp h k⟩
  obtain ⟨q,hq⟩ : ∃ q, ρ (F q) ≠ 0 := by
    by_contra! hn
    exact pA.ne' (measure_mono_null sub ((measure_biUnion_null_iff sc).mpr fun q _ => hn q))
  have mF : MeasurableSet (F q) := mA.inter (MeasurableSet.iInter fun k =>
    measurableSet_lt (mp k q) measurable_const)
  obtain ⟨v,E,mE,pE,hE⟩ := Param.positive_section x y mx my ac mF (pos_iff_ne_zero.mpr hq) carr
  refine ⟨v,fun a => -q +ᵥ w v a,E,mE,pE,fun u hu => ?_⟩
  obtain ⟨ω,⟨hω,small⟩,hx,hy,h⟩ := hE u hu
  have hc := h hω
  rw [hx,hy] at hc
  obtain ⟨e,he⟩ := hc
  refine ⟨-q + p ω,⟨e,fun a => ?_⟩,fun k => ?_⟩
  · change -q +ᵥ w v (e a) = _
    rw [he,add_vadd]
  rw [← dist_vadd q,← add_vadd,add_neg_cancel_left]
  exact Set.mem_iInter.mp small k

end Dynamics.Joint.Strip.Labels.Setting
end

/-! # Strip geometry from a positive transportation event

Use the positive patch given by the coupling directly in the return
difference lemma. No model of a rotation factor or measurable choice
of isomorphisms on the projected set is needed. -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace Dynamics.Joint.Strip.Labels.Setting

variable {J U : Type} [Fintype J] [MeasurableSpace U] (D : Setting J U)
    [SecondCountableTopology D.H] {μ : Measure U} [IsProbabilityMeasure μ]
    {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace Ω]
    [StandardBorelSpace U] [StandardBorelSpace V]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {ν : Measure V}
    {Γ : Type} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ] [AddAction Γ U]
    [MeasurableVAdd Γ U] [ErgodicVAdd Γ U μ]

theorem geometry_of_coupling
    (B : Γ → D.Q)
    (acts : ∀ g, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g +ᵥ u)) (B g))
    (T : J → Equiv.Perm U) (pres : ∀ j, JointRotation.Pres μ (T j))
    (ident : ∀ j n, D.T j n = ⇑((T j)^n))
    (commute : ∀ j t (g : Γ) u, D.T j t (g +ᵥ u) = g +ᵥ D.T j t u)
    (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
      Summable (fun a => (h (D.name u a)) ^ 2))
    (shift : ∀ᵐ u ∂μ, ∀ j n, Carries (D.name u) (D.name (D.T j n u)) (D.S j n))
    (x : Ω → U) (y : Ω → V) (mx : Measurable x) (my : Measurable y)
    (ac : ρ.map (fun ω => (y ω,x ω)) ≪ ν.prod μ)
    {L : V → Type} [∀ v, AddCommGroup (L v)] (w : ∀ v, L v → D.H) (p : Ω → D.Q)
    (mp : ∀ k (q : D.Q), Measurable (fun ω => dist (p ω +ᵥ D.c k) (q +ᵥ D.c k)))
    {A : Set Ω} (mA : MeasurableSet A) (pA : 0 < ρ A)
    (carr : ∀ᵐ ω ∂ρ, ω ∈ A → Carries (D.name (x ω)) (w (y ω)) (p ω)) :
    ∃ (C : Coordinates J) (r : J → ℝ) (hr : ∀ j, 0 < r j) (hs : ∀ j, r j < 1/4),
      (D.adjust C r hr hs D.R).LocalGeometry μ := by
  obtain ⟨v,t,E,mE,pE,ht⟩ := D.target_of_coupling x y mx my ac w p mp mA pA carr
  choose S z V hv hit using fun j => bohr_returns μ (T j) (pres j) mE pE
  choose I fin θ q r hq dense hr hs inside using fun j =>
    choose_strip finite_parametrization (z j) (hv j)
  let C : Coordinates J := @Coordinates.mk J I fin θ dense D.C.d q hq
  have presT (j n) : MeasurePreserving (D.T j n) μ μ := by rw [ident]; exact pres j n
  have add (j k n u) : D.T j (k+n) u = D.T j n (D.T j k u) := by
    rw [ident,ident,ident,add_comm,zpow_add,Equiv.Perm.mul_apply]
  refine ⟨C,r,hr,hs,(D.adjust C r hr hs D.R).geometry_of_target B acts presT add commute
    coord shift t mE (ae_of_all μ ht) ?_⟩
  intro j a ha
  obtain ⟨m,n,hm,hn,e⟩ := hit j _ (inside j a ha)
  refine ⟨m,n,?_,?_,e⟩
  · change 0 < μ (E ∩ D.T j m ⁻¹' E)
    rw [ident]
    exact hm
  · change 0 < μ (E ∩ D.T j n ⁻¹' E)
    rw [ident]
    exact hn

end Dynamics.Joint.Strip.Labels.Setting
end

/-! # Local pieces from a coupling, enumerated names and a marked coefficient

The events below are tested at the actual observation times. The proof
chooses centres, separates names, restricts the marked coefficient to
a patch and constructs all strip coordinates separately for each piece. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace Dynamics.JointRotation.Join
open Dynamics.Joint.Strip
open Dynamics.Joint.Strip.Labels

variable {ι : Type} [Fintype ι] {J U : Type} [Fintype J] [MeasurableSpace U] (D : Setting J U)
    [SecondCountableTopology D.H] {μ : Measure U} [IsProbabilityMeasure μ]
    {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace Ω]
    [StandardBorelSpace U] [StandardBorelSpace V]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {ν : Measure V}
    {Γ : Type} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ] [AddAction Γ U]
    [MeasurableVAdd Γ U] [ErgodicVAdd Γ U μ]


set_option maxHeartbeats 800000 in
omit [Fintype ι] in
theorem pieces_of_coupling (e : J ↪ ι ⊕ ι) (H : PairTimes ι → ℂ)
    (E : PairTimes ι → Set U) (mE : ∀ t, MeasurableSet (E t))
    (C : ℝ) (hC : 0 < C) (bound : ∀ t, ‖H t‖ ≤ C * μ.real (E t))
    (B : Γ → D.Q)
    (acts : ∀ g, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g +ᵥ u)) (B g))
    (T : J → Equiv.Perm U) (pres : ∀ j, JointRotation.Pres μ (T j))
    (ident : ∀ j n, D.T j n = ⇑((T j)^n))
    (commute : ∀ j t (g : Γ) u, D.T j t (g +ᵥ u) = g +ᵥ D.T j t u)
    (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
      Summable (fun a => (h (D.name u a)) ^ 2))
    (shift : ∀ᵐ u ∂μ, ∀ j n, Carries (D.name u) (D.name (D.T j n u)) (D.S j n))
    (x : Ω → U) (y : Ω → V) (mx : Measurable x) (my : Measurable y)
    (ac : ρ.map (fun ω => (y ω,x ω)) ≪ ν.prod μ)
    {L : V → Type} [∀ v, AddCommGroup (L v)] (w : ∀ v, L v → D.H) (p : Ω → D.Q)
    (mp : ∀ (c : D.H) (q : D.Q), Measurable (fun ω => dist (p ω +ᵥ c) (q +ᵥ c)))
    {A : Set Ω} (mA : MeasurableSet A) (pA : 0 < ρ A)
    (carr : ∀ᵐ ω ∂ρ, ω ∈ A → Carries (D.name (x ω)) (w (y ω)) (p ω))

    (a : ∀ u, ℕ → D.I u) (sur : ∀ u, Function.Surjective (a u))
    (near : ∀ j c, Measurable (fun u => dist (D.b j u) c))
    (meas : ∀ j n, Measurable (fun u => dist (D.name u (a u n)) (D.b j u)))
    {Y : Type} [MeasurableSpace Y]
    (mf : Measurable D.f) (nf : ∀ u, 0 ≤ D.f u) (M : ℝ) (bf : ∀ u, D.f u ≤ M)
    (mark : ∀ u, D.I u)
    (marked : ∀ᵐ u ∂μ, 0 < D.f u → D.b D.i u = D.name u (mark u))
    (η : U → Measure Y) [∀ u, IsProbabilityMeasure (η u)]
    (F : U → ℕ → Y → ℂ) (g : ∀ u, D.I u → Y → ℂ)
    (hM : 0 ≤ M) (mF : ∀ u n, Measurable (F u n)) (bF : ∀ u n y, ‖F u n y‖ ≤ M)
    (mg : ∀ u i, Measurable (g u i)) (bg : ∀ u i y, ‖g u i y‖ ≤ 1)
    (sq : ∀ᵐ u ∂μ, ∀ᵐ z ∂(η u).prod (η u), Tendsto (fun n => square (F u) n z) atTop (𝓝 0))
    (coeff : ∀ᵐ u ∂μ, D.f u ≤ ‖∫ y, F u 0 y * g u (mark u) y ∂η u‖)
    (move : ∀ᵐ u ∂μ, ∀ n : ℕ, ∃ (l : D.I u ≃+ D.I (D.T D.i n u)) (d : Y ≃ᵐ Y),
      MeasurePreserving d (η u) (η (D.T D.i n u)) ∧
      (∀ y, F (D.T D.i n u) 0 (d y) = F u n y) ∧
      ∀ i, D.name (D.T D.i n u) (l i) = D.S D.i n +ᵥ D.name u i ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ y, g (D.T D.i n u) (l i) (d y) = z * g u i y)
    (event : ∀ t, ∀ᵐ u ∂μ, u ∈ E t →
      0 < D.f (D.T D.i (readSlots e t D.i) u) ∧
      ∃ b : D.I u, ∃ l : J → D.I u, D.name u b = D.anchor u ∧
        (∀ j, D.S j (readSlots e t j) +ᵥ D.name u (l j) =
          D.b j (D.T j (readSlots e t j) u)) ∧ b + ∑ j, l j = 0) :
    CountablePieces H := by
  obtain ⟨c,r,P,hr,mP,patch,cover⟩ := D.patches a sur near meas coord
  let W : (J → ℕ) → Setting J U := fun k =>
    { D with
      c := fun j => c (k j)
      ε := fun j => r (k j)
      ep := fun j => hr (k j)
      f := (P D.i (k D.i)).indicator D.f }
  choose B' s hs ss geo using fun k => (W k).geometry_of_coupling B acts T pres ident commute
    coord shift x y mx my ac w p (fun j => mp (c (k j))) mA pA carr
  let D' := fun k => (W k).adjust (B' k) (s k) (hs k) (ss k) D.R
  let τ := fun t j => D.T j (readSlots e t j)
  have mτ (t j) : MeasurePreserving (τ t j) μ μ := by
    unfold τ
    rw [ident]
    exact pres j _
  refine ⟨J,inferInstance,e,U,inferInstance,μ,inferInstance,E,P,τ,D',C,hC,bound,mE,mP,mτ,
    ?_,geo,?_,?_⟩
  · intro t
    filter_upwards [event t,shift,ae_all_iff.mpr fun j =>
      (mτ t j).quasiMeasurePreserving.ae cover] with u he sh cov hu j
    obtain ⟨_,b,l,_,hl,_⟩ := he hu
    apply cov j j
    rw [← hl]
    exact (sh j _).maps ⟨l j,rfl⟩
  · intro k
    let Q := P D.i (k D.i)
    have low (u) : 0 ≤ Q.indicator D.f u := Set.indicator_nonneg (fun v _ => nf v) u
    have high (u) : Q.indicator D.f u ≤ D.f u := by
      by_cases h : u ∈ Q
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_not_mem h]
        exact nf u
    refine .mk (mf.indicator (mP _ _)) low M (fun u => (high u).trans (bf u)) mark ?_
      η F g hM mF bF mg bg sq (coeff.mono (fun u hu => (high u).trans hu)) move
    filter_upwards [marked] with u hu pos
    change 0 < Q.indicator D.f u at pos
    refine ⟨hu (pos.trans_le (high u)),patch _ _ u ?_⟩
    by_contra hn
    change u ∉ Q at hn
    rw [Set.indicator_of_not_mem hn] at pos
    exact lt_irrefl _ pos
  · intro k t
    filter_upwards [event t] with u he hu hp
    refine ⟨fun j => patch _ _ _ (hp j),?_,(he hu).2⟩
    change 0 < (P D.i (k D.i)).indicator D.f (τ t D.i u)
    have hh : τ t D.i u ∈ P D.i (k D.i) := hp D.i
    rw [Set.indicator_of_mem hh]
    exact (he hu).1

end Dynamics.JointRotation.Join
end
