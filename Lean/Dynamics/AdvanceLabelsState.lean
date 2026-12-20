import Dynamics.AdvanceLabelsMarked

/-! # Fixed pieces on the original parameter space

Use the same actual state for every retained layout. At this stage
the rotation need only detect a neighbourhood of returns in the
marked coordinate. The marked section need only have positive
coefficient at the sampled translate, not at the reference shift.
-/

noncomputable section
open MeasureTheory Filter Topology TopologicalSpace
open scoped Classical
namespace Dynamics.Joint.Strip.Labels

/-- Geometry and names for one fixed tuple of pieces and shifts. -/
structure Setting (J U : Type) where
  C : Coordinates J
  r : J → ℝ
  hr : ∀ j, 0 < r j
  hs : ∀ j, r j < 1/4
  i : J
  H : Type
  Q : Type
  I : U → Type
  [metric : MetricSpace H]
  [comm : AddCommGroup Q]
  [label : ∀ u, AddCommGroup (I u)]
  [act : AddAction Q H]
  [iso : IsIsometricVAdd Q H]
  name : ∀ u, I u → H
  T : J → ℤ → U → U
  S : J → ℤ →+ Q
  R : J → ℤ → Q
  b : J → U → H
  c : J → H
  ε : J → ℝ
  ep : ∀ j, 0 < ε j
  f : U → ℝ
  anchor : U → H

attribute [instance] Setting.metric Setting.comm Setting.label Setting.act Setting.iso

namespace Setting
variable {J U : Type} (D : Setting J U)

def patch (j : J) (u : U) :=
  SectionAt (D.name u) (D.b j u) (D.c j) (D.ε j)

def strip (j : J) (v : Lattice (D.C.I j)) :=
  ‖stripMap (D.C.θ j) v‖ < D.r j

def onReturns (u : U) :=
  ((fun m : ℤ => (D.R D.i (D.C.q D.i * m) - D.S D.i (D.C.q D.i * m)) +ᵥ D.b D.i u)
    '' {m | ∃ a, D.strip D.i (m,a)})

/-- A condition on the two types of maps separately. No action on
blocks, returning orbits or corrected transformations is specified. -/
structure GoodAt (u : U) : Prop where
  coord : ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
    Summable (fun a => (h (D.name u a)) ^ 2)
  shift : ∀ j n, Carries (D.name u) (D.name (D.T j n u)) (D.S j n)
  correct : ∀ j v, D.strip j v →
    let t := D.C.q j * v.1
    Carries (D.name u) (D.name (D.T j t u)) (D.R j t) ∧
    ∀ k, dist (D.R j t +ᵥ D.c k) (D.c k) < D.ε k / 20

variable [MeasurableSpace U] (μ : Measure U)

/-- Facts used almost surely, before choosing a layout. -/
structure Geometry : Prop where
  mp : ∀ j n, MeasurePreserving (D.T j n) μ μ
  add : ∀ j k n u, D.T j (k+n) u = D.T j n (D.T j k u)
  good : ∀ᵐ u ∂μ, D.GoodAt u

/-- The input from the relative square and the marked piece. The
target space of the rotation coordinate need only be second countable.
The only topological requirement is that a sufficiently close return
in the chosen progression belongs to the strip. -/
inductive MarkedInput : Prop where
  | mk {K Y : Type} [TopologicalSpace K] [SecondCountableTopology K] [MeasurableSpace K]
    [OpensMeasurableSpace K] [MeasurableSpace Y]
    (z : U → K) (mz : Measurable z)
    (inside : ∀ᵐ u ∂μ, ∃ V ∈ 𝓝 (z u), ∀ n : ℕ, (D.C.q D.i).toNat ∣ n →
      z (D.T D.i n u) ∈ V → ∃ m : ℤ, ∃ a, (n : ℤ) = D.C.q D.i*m ∧ D.strip D.i (m,a))
    (mf : Measurable D.f) (nf : ∀ u, 0 ≤ D.f u) (M : ℝ) (bf : ∀ u, D.f u ≤ M)
    (mark : ∀ u, D.I u)
    (piece : ∀ᵐ u ∂μ, 0 < D.f u → D.b D.i u = D.name u (mark u) ∧ D.patch D.i u)
    (ν : U → Measure Y) [∀ u, IsProbabilityMeasure (ν u)]
    (F : U → ℕ → Y → ℂ) (g : ∀ u, D.I u → Y → ℂ)
    (hM : 0 ≤ M) (mF : ∀ u n, Measurable (F u n)) (bF : ∀ u n y, ‖F u n y‖ ≤ M)
    (mg : ∀ u i, Measurable (g u i)) (bg : ∀ u i y, ‖g u i y‖ ≤ 1)
    (sq : ∀ᵐ u ∂μ, ∀ᵐ p ∂(ν u).prod (ν u), Tendsto (fun n => square (F u) n p) atTop (𝓝 0))
    (bound : ∀ᵐ u ∂μ, D.f u ≤ ‖∫ y, F u 0 y * g u (mark u) y ∂ν u‖)
    (move : ∀ᵐ u ∂μ, ∀ n : ℕ, ∃ (a : D.I u ≃+ D.I (D.T D.i n u)) (e : Y ≃ᵐ Y),
      MeasurePreserving e (ν u) (ν (D.T D.i n u)) ∧
      (∀ y, F (D.T D.i n u) 0 (e y) = F u n y) ∧
      ∀ i, D.name (D.T D.i n u) (a i) = D.S D.i n +ᵥ D.name u i ∧
        ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ y, g (D.T D.i n u) (a i) (e y) = d * g u i y)

variable [IsProbabilityMeasure μ]

theorem marked_at_active (geo : D.Geometry μ) (mark : D.MarkedInput μ) :
    ∀ᵐ u ∂μ, 0 < D.f u → (D.onReturns u).Infinite := by
  cases mark with
  | mk z mz inside mf nf M bf a piece ν F g hM mF bF mg bg sq bound move =>
    have fin : ∀ᵐ u ∂μ, ∀ h, {i | D.name u i = h}.Finite := by
      filter_upwards [geo.good] with u hu
      obtain ⟨h,m,p,s⟩ := hu.coord
      exact finite_fibers _ h m p s
    have ret := marked_strip (μ := μ) (fun n : ℕ => D.T D.i n)
      (fun n => geo.mp _ _) (fun k n u => by simp only [Nat.cast_add,geo.add])
      z mz D.f mf nf M bf D.name a fin (D.b D.i) (D.c D.i) (D.ε D.i) piece ν F g
      hM mF bF mg bg sq bound (D.S D.i) move
    filter_upwards [ret,inside,piece,geo.good] with u hu hit hp hg pos
    obtain ⟨V,hV,h⟩ := hit
    refine hu pos (D.C.I D.i) (D.C.finite D.i) (D.C.θ D.i) (D.r D.i) (D.C.q D.i)
      (D.C.pos D.i) (D.R D.i) V hV ?_
    intro n hn hv _
    obtain ⟨m,t,eq,valid⟩ := h n hn hv
    refine ⟨⟨m,t,eq,valid⟩,?_⟩
    rw [eq]
    have corr := hg.correct D.i (m,t) valid
    exact ⟨corr.1.maps (hp pos).2.mem,corr.2 _⟩


variable [Fintype J]

/-- A retained layout at an actual state. The final sum is in the
label group of that very state. The reference translate is required
to be in the geometric patch. Positivity of the coefficient is only
tested at the sampled translate. -/
def Retained (u : U) (n : J → ℤ) : Prop :=
  ∃ v : ∀ j, Lattice (D.C.I j),
    (∀ j, n j = D.C.d j + D.C.q j * (v j).1) ∧
    (∀ j, D.strip j (v j)) ∧
    (∀ j, D.patch j (D.T j (D.C.d j) u)) ∧
    (∀ j, D.patch j (D.T j (n j) u)) ∧
    0 < D.f (D.T D.i (n D.i) u) ∧
    ∃ a : D.I u, ∃ l : J → D.I u, D.name u a = D.anchor u ∧
      (∀ j, D.S j (n j) +ᵥ D.name u (l j) = D.b j (D.T j (n j) u)) ∧
      a + ∑ j, l j = 0

omit [MeasurableSpace U] [IsProbabilityMeasure μ] [Fintype J] in
private theorem shift_back {p : D.Q} {x y : U} (he : p +ᵥ D.b D.i x = D.b D.i y)
    (inf : (D.onReturns y).Infinite) : (D.onReturns x).Infinite := by
  intro fin
  apply inf
  apply (fin.image (fun h => p +ᵥ h)).subset
  rintro _ ⟨m,hm,rfl⟩
  refine ⟨_,⟨m,hm,rfl⟩,?_⟩
  dsimp only
  rw [← add_vadd,add_comm,add_vadd,he]

/-- Simultaneous transport on all layouts of one actual state. In
particular we may take a layout with positive marked coefficient and
bring its infinite set of names back to the fixed reference shift. -/
theorem ae_rotation_data {X : Type} (time : X → J → ℤ)
    (geo : D.Geometry μ) (mark : D.MarkedInput μ) :
    ∀ᵐ u ∂μ, ∀ support : Set X, support.Nonempty →
      (∀ x ∈ support, D.Retained u (time x)) → RotationData time support := by
  have good := ae_all_iff.mpr (fun j =>
    (geo.mp j (D.C.d j)).quasiMeasurePreserving.ae geo.good)
  have inf := ae_all_iff.mpr (fun n =>
    (geo.mp D.i n).quasiMeasurePreserving.ae (D.marked_at_active μ geo mark))
  filter_upwards [geo.good,good,inf] with u hu hd hi support hs point
  obtain ⟨x,hx⟩ := hs
  obtain ⟨v,eq,hv,base,sample,pos,_⟩ := point x hx
  obtain ⟨h,hc,hp,hsm⟩ := hu.coord
  have corr (j : J) (a : Lattice (D.C.I j)) (ha : D.strip j a) :
      Carries (D.name (D.T j (D.C.d j) u))
        (D.name (D.T j (D.C.d j + D.C.q j * a.1) u)) (D.R j (D.C.q j * a.1)) := by
    rw [geo.add]
    exact ((hd j).correct j a ha).1
  refine RotationData.mk D.C D.r D.hr D.hs (D.name u) h hc hp hsm
    (fun j n => D.I (D.T j n u)) (fun j n => D.name (D.T j n u))
    D.S D.R hu.shift (fun j n => D.b j (D.T j n u)) D.c D.ε D.ep base
    (fun j a ha => ⟨(hu.correct j a ha).1,corr j a ha,(hu.correct j a ha).2⟩)
    D.i ?_ (D.anchor u) ?_
  · have hit := (corr D.i (v D.i) (hv D.i)).maps (base D.i).mem
    rw [← eq D.i] at hit
    have hov := overlap (D.R D.i (D.C.q D.i * (v D.i).1)) (base D.i).near
      (sample D.i).near ((hu.correct D.i (v D.i) (hv D.i)).2 D.i) hit (sample D.i).sep
    exact D.shift_back hov (hi _ pos)
  · intro y hy
    obtain ⟨a,he,valid,_,piece,_,z,l,hz,hl,zero⟩ := point y hy
    refine ⟨a,he,valid,piece,D.I u,inferInstance,D.name u,AddEquiv.refl _,
      fun _ => rfl,z,l,hz,?_,zero⟩
    intro j
    dsimp only
    rw [← hl,← add_vadd,neg_add_cancel,zero_vadd]

end Setting
end Dynamics.Joint.Strip.Labels
