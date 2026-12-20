import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.InnerProductSpace.Basic
import Dynamics.JAInvariant
import Dynamics.JJoinFinal
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Data.Int.Interval
import Dynamics.JSepCenterless
import Mathlib.Probability.Martingale.Convergence
import Dynamics.AdvanceSquareRegression
import Dynamics.AdvanceExactGrouped
import Dynamics.PlaneUnitary

-- Source module Dynamics.CoreLists
section
/-! Conditional local lists. A draw is a canonically normalized representative
of a line. Keeping the representative in the original Hilbert space avoids a
choice of coordinates on the space of projections. -/
noncomputable section
open MeasureTheory Filter TopologicalSpace Metric Set
open scoped Classical
namespace Dynamics.JointRotation.Lists

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} {R : X → X → Prop} {δ : ℝ}

def Draws (μ : Measure X) (R : X → X → Prop) : Prop :=
  ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, x = y ∨ R x y

def cell (δ : ℝ) [SeparableSpace X] [Nonempty X] (n : ℕ) : Set X :=
  ball (denseSeq X n) (δ / 2)

omit [MetricSpace X] in
theorem at_atom {x : X} (hx : μ {x} ≠ 0) {p : X → Prop} (hp : ∀ᵐ y ∂μ, p y) : p x := by
  obtain ⟨y, hy, h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hx (ae_restrict_of_ae hp)
  rwa [show y = x from hy] at h

omit [MetricSpace X] in
theorem compare (h : Draws μ R) {x y : X} (hx : μ {x} ≠ 0) (hy : μ {y} ≠ 0) :
    x = y ∨ R x y := at_atom hy (at_atom hx h)

variable [SeparableSpace X] [Nonempty X]

omit [MeasurableSpace X] in
theorem covers (hδ : 0 < δ) (x : X) : ∃ n, x ∈ cell δ n := by
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq X) x (δ/2) (by positivity)
  exact ⟨n,by simpa [cell,dist_comm] using hn⟩

theorem concentrated (sep : ∀ x y, R x y → δ ≤ dist x y)
    (h : Draws μ R) {n : ℕ} (hn : μ (cell δ n) ≠ 0) :
    ∃ x, x ∈ cell δ n ∧ cell δ n =ᵐ[μ] ({x} : Set X) := by
  obtain ⟨x,hx,hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn (ae_restrict_of_ae h)
  refine ⟨x, hx, ?_⟩
  filter_upwards [hgood] with y hy
  change (y ∈ cell δ n) = (y ∈ ({x} : Set X))
  apply propext
  refine ⟨fun hmem => ?_, fun he => (show y = x from he).symm ▸ hx⟩
  rcases hy with rfl|hr
  · rfl
  · have hs := sep x y hr
    have ht := dist_triangle_right x y (denseSeq X n)
    rw [cell,mem_ball] at hx hmem
    linarith

end Dynamics.JointRotation.Lists
end
end

-- Source module Dynamics.CoreEnum
section
noncomputable section
open MeasureTheory Filter TopologicalSpace Metric Set
open scoped Classical
namespace Dynamics.JointRotation.Lists

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} {R : X → X → Prop} {δ : ℝ}

variable [SeparableSpace X] [Nonempty X] [BorelSpace X]
  {U : Type*} [MeasurableSpace U] (m : U → Measure X)

def active (δ : ℝ) (n : ℕ) : Set U := {u | m u (cell δ n) ≠ 0}

theorem meas_active (hm : ∀ s, MeasurableSet s → Measurable (fun u => m u s)) (n : ℕ) :
    MeasurableSet (active m δ n) :=
  (hm (cell δ n) isOpen_ball.measurableSet (measurableSet_singleton 0)).compl

theorem enumerate (hm : ∀ s, MeasurableSet s → Measurable (fun u => m u s))
    (sep : ∀ x y, R x y → δ ≤ dist x y) (h : ∀ u, Draws (m u) R) :
    ∃ f : ℕ → U → X, (∀ n, Measurable (f n)) ∧
      ∀ n u, u ∈ active m δ n →
        f n u ∈ cell δ n ∧ cell δ n =ᵐ[m u] ({f n u} : Set X) := by
  let b := Classical.arbitrary X
  have ex (n : ℕ) (u : U) : ∃ x : X,
      (u ∈ active m δ n → x ∈ cell δ n ∧ cell δ n =ᵐ[m u] ({x} : Set X)) ∧
      (u ∉ active m δ n → x = b) := by
    by_cases hu : u ∈ active m δ n
    · obtain ⟨x,hx⟩ := concentrated sep (h u) (n := n) hu
      exact ⟨x, fun _ => hx, fun hn => (hn hu).elim⟩
    · exact ⟨b,fun ha => (hu ha).elim,fun _ => rfl⟩
  choose f hf using ex
  refine ⟨f, ?_, fun n u => (hf n u).1⟩
  intro n s hs
  have eq : f n ⁻¹' s = {u | m u (cell δ n ∩ s) ≠ 0} ∪
      ((active m δ n)ᶜ ∩ (fun _ : U => b) ⁻¹' s) := by
    ext u
    by_cases hu : u ∈ active m δ n
    · have he := ((hf n u).1 hu).2
      have ha : m u {f n u} ≠ 0 := (measure_congr he) ▸ (show m u (cell δ n) ≠ 0 from hu)
      have ht : m u (cell δ n ∩ s) = m u ({f n u} ∩ s) := by
        apply measure_congr
        filter_upwards [he] with x hx
        exact congrArg (fun a : Prop => a ∧ x ∈ s) hx
      by_cases hv : f n u ∈ s
      · simp [ht,hu,hv,Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hv),ha]
      · simp [ht,hu,hv,Set.singleton_inter_eq_empty.mpr hv]
    · have hz : m u (cell δ n) = 0 := not_ne_iff.mp hu
      have hh := measure_mono_null (inter_subset_left (s := cell δ n) (t := s)) hz
      simp [hu,(hf n u).2 hu,hh]
  rw [eq]
  exact (hm (cell δ n ∩ s) (isOpen_ball.measurableSet.inter hs)
    (measurableSet_singleton 0)).compl.union ((meas_active m hm n).compl.inter (measurable_const hs))

end Dynamics.JointRotation.Lists
end
end

-- Source module Dynamics.CoreAtoms
section
noncomputable section
open MeasureTheory Filter TopologicalSpace Metric Set
open scoped Classical
namespace Dynamics.JointRotation.Lists

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} {R : X → X → Prop} {δ : ℝ}

variable [SeparableSpace X] [Nonempty X] [BorelSpace X]
  {U : Type*} [MeasurableSpace U] (m : U → Measure X)


/-- Each active entry is an atom. Every atom occurs. -/
theorem atoms (hm : ∀ s, MeasurableSet s → Measurable (fun u => m u s))
    (hδ : 0 < δ) (sep : ∀ x y, R x y → δ ≤ dist x y) (h : ∀ u, Draws (m u) R) :
    ∃ (D : ℕ → Set U) (f : ℕ → U → X),
      (∀ n, MeasurableSet (D n)) ∧ (∀ n, Measurable (f n)) ∧
      (∀ u x, m u {x} ≠ 0 ↔ ∃ n, u ∈ D n ∧ f n u = x) ∧
      (∀ u, ∀ᵐ x ∂m u, m u {x} ≠ 0) ∧
      (∀ u i j, u ∈ D i → u ∈ D j → f i u ≠ f j u → R (f i u) (f j u)) := by
  obtain ⟨f,hf,hval⟩ := enumerate m hm sep h
  have nonzero n u (ha : u ∈ active m δ n) : m u {f n u} ≠ 0 := by
    rw [← measure_congr (hval n u ha).2]
    exact ha
  refine ⟨active m δ, f, meas_active m hm, hf, ?_, ?_, ?_⟩
  · intro u x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := covers hδ x
      have ha : u ∈ active m δ n :=
        fun hz => hx (measure_mono_null (singleton_subset_iff.mpr hn) hz)
      have he : x ∈ ({f n u} : Set X) :=
        Eq.mp (at_atom hx (hval n u ha).2) hn
      exact ⟨n,ha,(show x = f n u from he).symm⟩
    · rintro ⟨n,hn,rfl⟩
      exact nonzero n u hn
  · intro u
    have all (n : ℕ) : ∀ᵐ x ∂m u, x ∈ cell δ n → m u {x} ≠ 0 := by
      by_cases ha : u ∈ active m δ n
      · filter_upwards [(hval n u ha).2] with x hx he
        have ht : x ∈ ({f n u} : Set X) := Eq.mp hx he
        rw [show x = f n u from ht]
        exact nonzero n u ha
      · have hn : ∀ᵐ x ∂m u, x ∉ cell δ n := ae_iff.mpr (by
          simpa using (show m u (cell δ n) = 0 from not_ne_iff.mp ha))
        exact hn.mono (fun _ hn he => (hn he).elim)
    filter_upwards [ae_all_iff.mpr all] with x hx
    obtain ⟨n,hn⟩ := covers hδ x
    exact hx n hn
  · intro u i j hi hj hne
    exact (compare (h u) (nonzero i u hi) (nonzero j u hj)).resolve_left hne

end Dynamics.JointRotation.Lists
end
end

-- Source module Dynamics.CoreOrtho
section
noncomputable section
open MeasureTheory Filter TopologicalSpace Metric Set
open scoped Classical InnerProductSpace
namespace Dynamics.JointRotation.Lists
variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [MeasurableSpace U]

theorem local_lists (m : U → Measure H)
    (hm : ∀ s, MeasurableSet s → Measurable (fun u => m u s))
    (unit : ∀ u, ∀ᵐ x ∂m u, ‖x‖ = 1)
    (draw : ∀ u, ∀ᵐ x ∂m u, ∀ᵐ y ∂m u, x = y ∨ inner (𝕜 := ℂ) x y = 0) :
    ∃ (D : ℕ → Set U) (f : ℕ → U → H),
      (∀ n, MeasurableSet (D n)) ∧ (∀ n, Measurable (f n)) ∧
      (∀ u x, m u {x} ≠ 0 ↔ ∃ n, u ∈ D n ∧ f n u = x) ∧
      (∀ u, ∀ᵐ x ∂m u, ∃ n, u ∈ D n ∧ f n u = x) ∧
      (∀ u i, u ∈ D i → ‖f i u‖ = 1) ∧
      (∀ u i j, u ∈ D i → u ∈ D j → f i u ≠ f j u → inner (𝕜 := ℂ) (f i u) (f j u) = 0) := by
  let R : H → H → Prop := fun x y => ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ inner (𝕜 := ℂ) x y = 0
  have sep (x y : H) (h : R x y) : 1 ≤ dist x y := by
    obtain ⟨hx,hy,hi⟩ := h
    rw [dist_eq_norm]
    have hn := norm_sub_sq (𝕜 := ℂ) x y
    rw [hx,hy,hi,map_zero] at hn
    nlinarith [norm_nonneg (x-y)]
  have rel (u : U) : Draws (m u) R := by
    filter_upwards [unit u,draw u] with x hx hp
    filter_upwards [unit u,hp] with y hy h
    exact h.imp_right (fun hxy => ⟨hx,hy,hxy⟩)
  obtain ⟨D,f,hD,hf,mem,full,orth⟩ := atoms m hm zero_lt_one sep rel
  exact ⟨D,f,hD,hf,mem,fun u => (full u).mono fun x hx => (mem u x).mp hx,
    fun u i hi => at_atom ((mem u _).mpr ⟨i,hi,rfl⟩) (unit u),
    fun u i j hi hj ne => (orth u i j hi hj ne).2.2⟩
end Dynamics.JointRotation.Lists
end
end

-- Source module Dynamics.CoreMixture
section
noncomputable section
open MeasureTheory Filter TopologicalSpace Metric Set
open scoped Classical InnerProductSpace
namespace Dynamics.JointRotation.Lists
variable {H U I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [MeasurableSpace U] [Countable I]

theorem common_list (m : I → U → Measure H)
    (hm : ∀ i s, MeasurableSet s → Measurable (fun u => m i u s))
    (unit : ∀ i u, ∀ᵐ x ∂m i u, ‖x‖ = 1)
    (draw : ∀ i j u, ∀ᵐ x ∂m i u, ∀ᵐ y ∂m j u, x = y ∨ inner (𝕜 := ℂ) x y = 0) :
    ∃ (D : ℕ → Set U) (f : ℕ → U → H),
      (∀ n, MeasurableSet (D n)) ∧ (∀ n, Measurable (f n)) ∧
      (∀ u x, (∃ i, 0 < m i u {x}) ↔ ∃ n, u ∈ D n ∧ f n u = x) ∧
      (∀ i u, ∀ᵐ x ∂m i u, ∃ n, u ∈ D n ∧ f n u = x) ∧
      (∀ u i, u ∈ D i → ‖f i u‖ = 1) ∧
      (∀ u i j, u ∈ D i → u ∈ D j → f i u ≠ f j u → inner (𝕜 := ℂ) (f i u) (f j u) = 0) := by
  let M := fun u => Measure.sum fun i => m i u
  have meas : ∀ s, MeasurableSet s → Measurable fun u => M u s := by
    intro s hs
    simp only [M,Measure.sum_apply _ hs]
    exact Measurable.ennreal_tsum fun i => hm i _ hs
  have one (u : U) : ∀ᵐ x ∂M u, ‖x‖ = 1 := Measure.ae_sum_iff.mpr (fun i => unit i u)
  have dich (u : U) : ∀ᵐ x ∂M u, ∀ᵐ y ∂M u, x = y ∨ inner (𝕜 := ℂ) x y = 0 := by
    refine Measure.ae_sum_iff.mpr (fun i => ?_)
    filter_upwards [ae_all_iff.mpr (fun j => draw i j u)] with x hx
    exact Measure.ae_sum_iff.mpr hx
  obtain ⟨D,f,hD,hf,mem,full,un,ort⟩ := local_lists M meas one dich
  refine ⟨D,f,hD,hf,?_,fun i u => Measure.ae_sum_iff.mp (full u) i,un,ort⟩
  intro u x
  rw [← mem]
  simp only [M,Measure.sum_apply _ (measurableSet_singleton _)]
  simp [ENNReal.tsum_eq_zero, pos_iff_ne_zero]

end Dynamics.JointRotation.Lists
end
end

-- Source module Dynamics.JAErgodic
section
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

variable {K G M : Type} [AddCommGroup K] [MeasurableSpace K] [MeasurableAdd K]
    [CommGroup G] [AddCommGroup M] [DistribMulAction G M] [FaithfulSMul G M]
    {ρ : ℕ → Times ι → ℝ}

variable [TopologicalSpace K] [CompactSpace K] [T2Space K] [BorelSpace K]
open MeasurableSpace
/-- Theorem A for all bounded observables on a compact abelian affine system
with a separating dual pairing and a commuting group acting on the labels.
The affine translations themselves need not commute with one another. -/
theorem affine_limit (h : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (μ : Measure K) [μ.WeaklyRegular] [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {χ : M → K → Circle}
    (value : ∀ m x y, χ m (x+y) = χ m x * χ m y)
    (label : ∀ m n x, χ (m+n) x = χ m x * χ n x)
    (sep : ∀ m, m ≠ 0 → ∃ x, χ m x ≠ 1)
    {U : ι → Equiv.Perm K} {L : ι → K ≃+ K} {b : ι → K} {a : ι → G}
    (aff : ∀ i x, U i x = b i + L i x)
    (dual : ∀ i v y, χ v (L i y) = χ ((a i) • v) y)
    (cont : ∀ v, Continuous (fun x => (χ v x : ℂ)))
    (points : ∀ x y, x ≠ y → ∃ m, χ m x ≠ χ m y)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (f : ι → K → ℂ) (hf : ∀ i, BM (f i)) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  have hm v := (cont v).measurable
  apply Good.sq _ h hu hf
  apply good_lin h hu hm (fun i => approx_lin μ label cont points (hf i))
  intro u c
  apply Good.scale_slots
  by_cases fin : ∀ i, (Set.range fun n : ℤ => (a i ^ n) • u i).Finite
  · apply good_approx h hc hu he
    intro i
    have pol := finite_affine_poly μ value (aff i) (dual i)
      (he i).toMeasurePreserving.measurable hm (u i) (fin i)
    exact ⟨pol.bm,fun ε hε => ⟨_,pol,by simpa⟩⟩
  · obtain ⟨i,inf⟩ := not_forall.mp fin
    exact (moving_good h hc μ value label sep aff dual hu hm u i inf).1

end Dynamics.JointRotation
end
end

-- Source module Dynamics.JJoinShift
section
/-! # Finite shift selection, Section 8.6
A finite list of shifts works for the entire time lattice, including
negative times. Their choice uses only the rotation and its neighbourhood,
not the sequence of sampling measures. -/

noncomputable section
namespace Dynamics.Joint.Strip
open MeasureTheory Filter Topology
open scoped Classical

variable {K : Type} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K]

theorem finite_shifts (α : ℤ →+ K) {V : Set K} (hV : V ∈ 𝓝 0)
    {q : ℤ} (hq : 0 < q) :
    ∃ s : Finset ℤ, ∀ n : ℤ, ∃ d ∈ s, ∃ m : ℤ, n = d + q*m ∧ α (n-d) ∈ V := by
  obtain ⟨U,Usub,Uopen,h0⟩ := mem_nhds_iff.mp hV
  let O : ℤ → Set K := fun i => {x | x - α (q*i) ∈ U}
  let T := Set.range fun i : ℤ => α (q*i)
  have cv : closure T ⊆ ⋃ i, O i := by
    intro x hx
    have b : {y | x-y ∈ U} ∈ 𝓝 x :=
      (Uopen.preimage (continuous_const.sub continuous_id)).mem_nhds (by simp [h0])
    obtain ⟨_,hy,i,rfl⟩ := mem_closure_iff_nhds.mp hx _ b
    exact Set.mem_iUnion.mpr ⟨i,hy⟩
  obtain ⟨s,cover⟩ := (isClosed_closure (s:=T)).isCompact.elim_finite_subcover O
    (fun i => Uopen.preimage (continuous_id.sub continuous_const)) cv
  refine ⟨((Finset.Ico (0:ℤ) q).product s).image (fun p => p.1 + q * p.2),fun n => ?_⟩
  obtain ⟨i,hi,hit⟩ := Set.mem_iUnion₂.mp (cover (subset_closure
    (show α (q*(n/q)) ∈ T from ⟨n/q,rfl⟩)))
  have hr := Finset.mem_Ico.mpr ⟨Int.emod_nonneg n hq.ne',Int.emod_lt_of_pos n hq⟩
  refine ⟨n%q + q*i,Finset.mem_image.mpr ⟨(n%q,i),Finset.mem_product.mpr ⟨hr,hi⟩,rfl⟩,
    n/q-i,?_,?_⟩
  · rw [mul_sub]
    have h := Int.emod_add_ediv n q
    omega
  · have h := Int.emod_add_ediv n q
    rw [show n-(n%q+q*i) = q*(n/q)-q*i by omega, map_sub]
    exact Usub hit

theorem finite_strips {I : Type} [Fintype I] (α : ℤ →+ K) {V : Set K}
    (hV : V ∈ 𝓝 0) {q : ℤ} (hq : 0 < q) (θ : I → ℝ) {r : ℝ}
    (inside : ∀ m : ℤ, α (q*m) ∈ V → ∃ u, ‖stripMap θ (m,u)‖ < r) :
    ∃ s : Finset ℤ, ∀ n : ℤ, ∃ d ∈ s, ∃ v : Lattice I,
      n = d + q*v.1 ∧ α (n-d) ∈ V ∧ ‖stripMap θ v‖ < r := by
  obtain ⟨s,cover⟩ := finite_shifts α hV hq
  refine ⟨s,fun n => ?_⟩
  obtain ⟨d,hd,m,he,h⟩ := cover n
  obtain ⟨u,hu⟩ := inside m (by rwa [show q*m = n-d by omega])
  exact ⟨d,hd,(m,u),he,h,hu⟩

end Dynamics.Joint.Strip
end
end

-- Source module Dynamics.JSepApply
section
/-! Theorem C for possibly noncommuting lifts whose kernel is the
additive dual of a finitely generated module, with generator conjugation
given by the specified scalars. A change of notation moves the marked
coordinate to the last slot of the product. -/

namespace Dynamics.Joint
open Lifting
open scoped Classical
noncomputable section

variable {M W I Γ E : Type} [AddCommGroup M] [CommGroup W] [Fintype I]
  {U : I → Type} [∀ i, CommGroup (U i)]
  [CommGroup Γ] [Group.FG Γ] [Group E]
  (B : W → Set M) (C : ∀ i, U i → Set M) (F : Set M)
  [Group.FG W] [Group.FG ((∀ i, U i) × W)] [IsMulTorsionFree ((∀ i, U i) × W)]

variable {K R N J : Type} [Field K] [CommRing R] [IsDomain R]
    (p : ℕ) [Fact p.Prime] [CharP R p] [AddCommGroup N] [Module K N] [Module R N]
    [Algebra K R] [IsScalarTower K R N] [IsNoetherianRing R] [Module.Finite R N] [Fintype J]

include p in
theorem elementary_kernel_null
    (hb : BlockOrbit B) (bfin : ∀ w, (B w).Finite) (cfin : ∀ i u, (C i u).Finite) (ff : F.Finite)
    (π : E →* Γ) (coord : Chart J Γ) (w : KernelMap K N E)
    (ker : ∀ e, π e = 1 ↔ ∃ a, w.incl a = e)
    (x : J → R) (g : J → E) (hg : ∀ i, π (g i) = coord.axis i)
    (act : ∀ i, Acts w (g i) (x i + 1))
    (A : Representation ℤ E M) (ρ : W →* Γ) (σ : ∀ i, U i →* Γ)
    (bact : ∀ u v e, π e = ρ v → B (u * v) = (A e) '' B u)
    (cact : ∀ i u v e, π e = σ i v → C i (u * v) = (A e) '' C i u) :
    hatHaar _ (closure (intoHat _ '' blockRelation B C F)) = 0 := by
  obtain ⟨r,_,s,hs⟩ := elementary_section p π coord w ker x g hg act
  have hp : p.Prime := Fact.out
  apply block_null B C F hb bfin cfin ff (pow_pos hp.pos r) (A.comp s) ρ σ
  · intro u v
    exact bact u (v^(p^r)) (s (ρ v)) (by rw [hs,map_pow])
  · intro i u v
    exact cact i u (v^(p^r)) (s (σ i v)) (by rw [hs,map_pow])

end
end Dynamics.Joint
end

-- Source module Dynamics.JoinMartingale
section
/-! Preservation of the conditional identities in countable towers.
All fields and tests are pulled back to the putative limit probability
space. Equalities need hold only from the stage of each cylinder test. -/

open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation

variable {Ω : Type} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The right side of the original-coordinate identity (S) is fixed
throughout the tower. -/
theorem suffix_limit (P : Filtration ℕ m) (F K : Ω → ℝ)
    (stage : ∀ᶠ n in atTop, μ[F | P n] =ᵐ[μ] K) :
    μ[F | ⨆ n, P n] =ᵐ[μ] K := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp stage
  have he : ∀ᵐ x ∂μ, ∀ n, N ≤ n → (μ[F | P n]) x = K x := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : N ≤ n
    · exact (hN n hn).mono fun _ h _ => h
    exact ae_of_all _ fun _ h => (hn h).elim
  filter_upwards [he,tendsto_ae_condExp (ℱ := P) (μ := μ) F] with x hx ht
  exact tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => (hx n hn).symm))

/-- A face identity compares expectations in two increasing fields.
Both sides may change from stage to stage. -/
theorem face_limit (P Q : Filtration ℕ m) (F G : Ω → ℝ)
    (stage : ∀ᶠ n in atTop, μ[F | P n] =ᵐ[μ] μ[G | Q n]) :
    μ[F | ⨆ n, P n] =ᵐ[μ] μ[G | ⨆ n, Q n] := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp stage
  have he : ∀ᵐ x ∂μ, ∀ n, N ≤ n → (μ[F | P n]) x = (μ[G | Q n]) x := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : N ≤ n
    · exact (hN n hn).mono fun _ h _ => h
    exact ae_of_all _ fun _ h => (hn h).elim
  filter_upwards [he,tendsto_ae_condExp (ℱ := P) (μ := μ) F,
    tendsto_ae_condExp (ℱ := Q) (μ := μ) G] with x hx ht hu
  exact tendsto_nhds_unique (ht.congr' ((eventually_ge_atTop N).mono fun n hn => hx n hn)) hu

/-- Both lines of (9) pass to the limit for every finite product
of retained cylinder tests. The lower fields may differ by slot. -/
theorem planes_limit {I : Type} [Fintype I] (P : Filtration ℕ m)
    (Q : I → Filtration ℕ m) (F : I → Ω → ℝ)
    (stage : ∀ᶠ n in atTop, μ[(∏ i, F i) | P n] =ᵐ[μ] ∏ i, μ[F i | Q i n]) :
    μ[(∏ i, F i) | ⨆ n, P n] =ᵐ[μ] ∏ i, μ[F i | ⨆ n, Q i n] := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp stage
  have he : ∀ᵐ x ∂μ, ∀ n, N ≤ n →
      (μ[(∏ i, F i) | P n]) x = ∏ i, (μ[F i | Q i n]) x := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : N ≤ n
    · filter_upwards [hN n hn] with x hx
      intro _
      simpa only [Finset.prod_apply] using hx
    exact ae_of_all _ fun _ h => (hn h).elim
  have lim : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n => (μ[F i | Q i n]) x) atTop
      (𝓝 ((μ[F i | ⨆ n, Q i n]) x)) :=
    ae_all_iff.mpr fun i => tendsto_ae_condExp (ℱ := Q i) (F i)
  filter_upwards [he,lim,tendsto_ae_condExp (ℱ := P) (μ := μ) (∏ i, F i)] with x hx ht hu
  rw [Finset.prod_apply]
  exact tendsto_nhds_unique (hu.congr' ((eventually_ge_atTop N).mono fun n hn => hx n hn))
    (tendsto_finset_prod univ (fun i _ => ht i))

end Dynamics.JointRotation.Join.Saturation
end
end

-- Source module Dynamics.PlaneOccurrence
section
/-! From column projection intertwining to matched occurrence events.
Apply the probability statement at each fixed value of the shared
parameter, before integrating that parameter out. -/
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane
variable {U V W L H : Type} 
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


omit [CompleteSpace U] [CompleteSpace V] in
private theorem transfer_fixed {T : V →L[ℂ] U} {Q : U →L[ℂ] U} {R : V →L[ℂ] V}
    (h : Q ∘L T = T ∘L R) {u : U} {v : V}
    {c : ℂ} (hc : c ≠ 0) (e : T v = c • u) (hv : R v = v) : Q u = u := by
  have eq := DFunLike.congr_fun h v
  rw [comp_apply,comp_apply,hv,e,map_smul] at eq
  exact (smul_right_injective _ hc) eq

/-- A forward conditional edge and its reverse recover the two exact
partners up to phases. Membership in the transverse active spaces
therefore agrees. -/
theorem matched {T : V →L[ℂ] U} {Q : U →L[ℂ] U} {R : V →L[ℂ] V}
    (h : Q ∘L T = T ∘L R) (hq : Q† = Q) (hr : R† = R)
    {u : U} {v : V} {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    (e : T v = c • u) (f : (T†) u = d • v) :
    Q u = u ↔ R v = v := by
  have ht := congrArg adjoint h
  rw [adjoint_comp,adjoint_comp,hq,hr] at ht
  exact ⟨transfer_fixed ht.symm hd f,transfer_fixed h hc e⟩

theorem binary_events {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {s t : Set Ω} (same : ∀ᵐ ω ∂μ, ω ∈ s ↔ ω ∈ t)
    (ind : μ.real (s ∩ t) = μ.real s * μ.real t) :
    μ.real s = μ.real t ∧ (μ.real s = 0 ∨ μ.real s = 1) := by
  have e : μ.real s = μ.real t := by
    unfold Measure.real
    rw [measure_congr (show s =ᵐ[μ] t from same.mono fun _ h => propext h)]
  have f : μ.real (s ∩ t) = μ.real s := by
    unfold Measure.real
    have ee : (s ∩ t : Set Ω) =ᵐ[μ] s := by
      filter_upwards [same] with ω h
      exact propext ((and_iff_left_of_imp h.mp) : (ω ∈ s ∧ ω ∈ t) ↔ ω ∈ s)
    rw [measure_congr ee]
  rw [f,← e] at ind
  refine ⟨e,?_⟩
  by_cases z : μ.real s = 0
  · exact .inl z
  · exact .inr (mul_left_cancel₀ z (ind.symm.trans (mul_one _).symm))

theorem occurrence {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (Q : Ω → U →L[ℂ] U) (R : Ω → V →L[ℂ] V) (T : Ω → V →L[ℂ] U)
    {u : U} {v : V}
    (ho : ∀ᵐ ω ∂μ, Q ω ∘L T ω = T ω ∘L R ω ∧ (Q ω)† = Q ω ∧ (R ω)† = R ω)
    (he : ∀ᵐ ω ∂μ, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ T ω v = c • u ∧ ((T ω)†) u = d • v)
    (ind : μ.real ({ω | Q ω u = u} ∩ {ω | R ω v = v}) =
      μ.real {ω | Q ω u = u} * μ.real {ω | R ω v = v}) :
    μ.real {ω | Q ω u = u} = μ.real {ω | R ω v = v} ∧
    (μ.real {ω | Q ω u = u} = 0 ∨ μ.real {ω | Q ω u = u} = 1) := by
  refine binary_events ?_ ind
  filter_upwards [ho,he] with ω h hh
  obtain ⟨c,d,hc,hd,e,f⟩ := hh
  exact matched h.1 h.2.1 h.2.2 hc hd e f

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.PlaneConditional
section
/-! Conditional independence of the two outside pairs and the constant
marginal at the shared cell give the triple law used by grouped_square. -/
open MeasureTheory Filter
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {X A B Z : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace Z]

/-- For the first pair only its first marginal is retained. The second
pair may have an arbitrary dependent law at fixed z, provided its
integrated marginal is product. -/
theorem triple_from_conditioning (ρ : Measure (X × A × B)) (ξ : Measure Z)
    (μ : Measure X) (α : Measure A) (β : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (f : Z → Measure X) (g : Z → Measure (A × B))
    (fixed : ∀ᵐ z ∂ξ, f z = μ)
    (cond : ∀ s t, MeasurableSet s → MeasurableSet t →
      ρ (s ×ˢ t) = ∫⁻ z, f z s * g z t ∂ξ)
    (pair : ∀ t, MeasurableSet t → (∫⁻ z, g z t ∂ξ) = (α.prod β) t) :
    ρ = μ.prod (α.prod β) := by
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [cond s t hs ht, ← pair t ht]
  have eq : (∫⁻ z, f z s * g z t ∂ξ) = ∫⁻ z, μ s * g z t ∂ξ := by
    apply lintegral_congr_ae
    filter_upwards [fixed] with z hz
    rw [hz]
  rw [eq, lintegral_const_mul' _ _ (measure_ne_top μ s)]

end Dynamics.JointRotation.Plane
end
end
