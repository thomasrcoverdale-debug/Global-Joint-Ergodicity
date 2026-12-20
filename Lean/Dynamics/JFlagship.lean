import Dynamics.JEvents
import Dynamics.JSpectrum
import Dynamics.JRotationPure
import Dynamics.JJoinFinal

/-! # Theorem A, reduction to explicit outstanding inputs

No commutative lifting, pair spectral representation, or inverse theorem is
postulated globally. The three inputs below are quantified parameters of the
sufficiency proof. In particular, Reconstruct is a substantive joining problem. -/
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

open Dynamics.Joint.Strip
open scoped Classical

def slot (p : PairTimes ι) (j : ι ⊕ ι) := Sum.elim p.1 p.2 j
def useMap (U : ι → Equiv.Perm X) (j : ι ⊕ ι) := Sum.elim U U j
def readSlots {J : Type} (e : J ↪ ι ⊕ ι) (p : PairTimes ι) (j : J) := slot p (e j)

/-- The remaining lattice-to-rotation assertion in §2 and Lemma 3.1.
There is no dependence on the sampling law. -/
def RoundedCover (ι : Type) [Fintype ι] : Prop :=
  ∀ {J : Type} [Fintype J] (e : J ↪ ι ⊕ ι) (N : Names J)
    (g : ∀ j, Joint.Strip.Lattice (N.coords.I j) →+ N.P),
    (∀ v, Lifts N.blocks (combine g v)) →
    (Set.range fun v => combine g (Pi.single N.i v) +ᵥ N.init N.i).Infinite →
    SmallEvent (Event (readSlots e) N.coords.d N.coords.q N.coords.θ
      N.blocks N.anchor N.init g)

/-- Measurable local data before the choice of a fixed parameter or
extension of local strips to the full lattice. -/
def LocalWitness (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (e : J ↪ ι ⊕ ι)
    (Z A : Type) (_ : Fintype A) (_ : MeasurableSpace Z)
    (ν : Measure Z) (_ : IsFiniteMeasure ν) (p : A → Z → PairTimes ι → ℝ),
    (∀ a z x, p a z x ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ a n, AEStronglyMeasurable (fun z => mean (twice (ρ n)) (p a z)) ν) ∧
    (∀ a, ∀ᵐ z ∂ν, Transported (readSlots e) {x | 0 < p a z x}) ∧
    Positive (fun n => ∑ a, ∫ z, mean (twice (ρ n)) (p a z) ∂ν)

theorem excludes_witness {ρ : ℕ → Times ι → ℝ} (hl : ∀ n, Law (ρ n))
    (hc : Cancels ρ) (cover : RoundedCover ι) : ¬ LocalWitness ρ := by
  rintro ⟨J,jt,e,Z,B,bt,mz,ν,nf,p,hb,hm,hg,hp⟩
  obtain ⟨N,g,lifts,marked,δ,hd,hfre⟩ :=
    fixed_obstruction (μ := ν) (time := readSlots e) (ρ := fun n => twice (ρ n))
      (fun n => double_prob (q := ρ n) (hl n)) p hb hm hg hp
  exact hfre ((small_event_limit hl hc (cover e N g lifts marked) δ hd).mono
    fun _ h => not_le.mpr h)


variable [MeasurableSpace X] (μ : Measure X) (U : ι → Equiv.Perm X)
def centeredPair (i j : ι ⊕ ι) (f g : X → ℂ) (p : PairTimes ι) : ℂ :=
  (∫ x, f ((useMap U i ^ slot p i) x) * g ((useMap U j ^ slot p j) x) ∂μ) -
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ)

def PairSpectra : Prop :=
  ∀ i j : ι ⊕ ι, i ≠ j → ∀ f g, BM f → BM g → Spectral (centeredPair μ U i j f g)

def PairTests (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ i j : ι ⊕ ι, i ≠ j → ∀ f g, BM f → BM g →
    Tendsto (fun n => expect (twice (ρ n)) (centeredPair μ U i j f g)) atTop (𝓝 0)

def Doubled (ρ : ℕ → Times ι → ℝ) (f : ι → X → ℂ) : Prop :=
  Tendsto (fun n => expect (twice (ρ n)) (covariance μ (tensor U f) (tensorMean μ f)))
    atTop (𝓝 0)

def PureTests (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ f : ι → X → ℂ, (∀ i, Approx μ (U i) (f i)) → (∀ i x, ‖f i x‖ ≤ 1) →
    Doubled μ U ρ f

/-- A specific inverse-problem formulation. Only tested on independent pairs of
layouts. It has no Fourier or compact-target premise and must hold for all laws. -/
def Reconstruct : Prop :=
  ∀ ρ : ℕ → Times ι → ℝ, (∀ n, Law (ρ n)) → PairTests μ U ρ → PureTests μ U ρ →
    ∀ f : ι → X → ℂ, (∀ i, Measurable (f i)) → (∀ i x, ‖f i x‖ ≤ 1) →
      ¬ Doubled μ U ρ f → LocalWitness ρ

variable {μ U} [IsProbabilityMeasure μ] {ρ : ℕ → Times ι → ℝ}
theorem doubled_iff (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) {f : ι → X → ℂ} (hf : ∀ i, Measurable (f i))
    (hb : ∀ i x, ‖f i x‖ ≤ 1) : Doubled μ U ρ f ↔
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have e (n) : expect (twice (ρ n)) (covariance μ (tensor U f) (tensorMean μ f)) =
      ((∫ x, ‖average (ρ n) U f x - ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    square_identity (μ := μ) (q := ρ n) (hl n)
      (tensor_measurable (fun i => (he i).toMeasurePreserving.measurable) hi hf)
      (tensor_bound hb) _
  unfold Doubled
  simp_rw [e]
  constructor
  · intro hh
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp hh
  · intro hh
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hh

theorem sufficient (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (ps : PairSpectra μ U) (inv : Reconstruct μ U) (cover : RoundedCover ι)
    (f : ι → X → ℂ) (hf : ∀ i, Measurable (f i)) (hb : ∀ i x, ‖f i x‖ ≤ 1) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have hp : PairTests μ U ρ :=
    fun i j ne x y hx hy => ((ps i j ne x y hx hy).limit hl hc).2
  have pk : PureTests μ U ρ := fun g hg bg =>
    (doubled_iff hl he hi (fun i => (hg i).1.1) bg).mpr (pure_point hl hc he hi hg)
  apply (doubled_iff hl he hi hf hb).mp
  exact Classical.byContradiction fun bad =>
    excludes_witness hl hc cover (inv ρ hl hp pk f hf hb bad)

theorem global_iff_of_inputs (hl : ∀ n, Law (ρ n)) (cover : RoundedCover ι)
    (sys : ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (V : ι → Equiv.Perm Y), (∀ i, Ergodic (V i) ν) →
      (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) →
      PairSpectra ν V ∧ Reconstruct ν V) : Global ρ ↔ Cancels ρ := by
  refine ⟨necessity,?_⟩
  intro hc Y _ ν _ V he hi co
  obtain ⟨ps,inv⟩ := sys ν V he hi co
  exact sufficient hl hc he hi ps inv cover

end Dynamics.JointRotation


