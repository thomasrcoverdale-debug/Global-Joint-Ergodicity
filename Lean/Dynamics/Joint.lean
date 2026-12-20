import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Basic
import Mathlib.Tactic.Choose

/-!
# Finite tests for joint ergodicity

This file formalizes the counting and total variation argument of Theorem C of
*Joint ergodicity*, starting from a separating system of equivariant reductions. The marked coordinate
is a finite group acting on labels. The parameter `Y` collects all residue
choices and all unmarked coordinates. In particular its cardinality drops out
of the probability bound. We also deduce null closure in any completion with
uniform, closed residue fibers. The construction of the commuting lifts
and the commutative-algebra proof of residual finiteness are outside this file.
-/

noncomputable section

namespace Dynamics.Joint

open Finset
open scoped Classical

section Counting

variable (G : Type*) [Group G] [Fintype G] {L : Type*} [MulAction G L]

/-- The distinct values taken by a marked label. -/
def markedOrbit (x : L) : Finset L :=
  univ.image (fun g : G => g • x)

/-- All marked coordinates sending one fixed label to another. -/
def fiber (x y : L) : Finset G :=
  univ.filter fun g : G => g • x = y

@[simp] theorem mem_markedOrbit {x y : L} :
    y ∈ markedOrbit G x ↔ ∃ g : G, g • x = y := by
  simp [markedOrbit]

@[simp] theorem mem_fiber {x y : L} (g : G) :
    g ∈ fiber G x y ↔ g • x = y := by
  simp [fiber]

/-- Left multiplication by a representative gives the bijection of fibers. -/
theorem fiber_card_eq (x : L) (r : G) :
    (fiber G x (r • x)).card = (fiber G x x).card := by
  refine card_bij' (fun g _ => r⁻¹ * g) (fun g _ => r * g) ?_ ?_ ?_ ?_
  · intro g hg
    rw [mem_fiber, mul_smul, (mem_fiber G g).mp hg, inv_smul_smul]
  · intro g hg
    rw [mem_fiber, mul_smul, (mem_fiber G g).mp hg]
  · intro g _
    exact mul_inv_cancel_left r g
  · intro g _
    exact inv_mul_cancel_left r g

/-- The marked value is exactly uniform on its orbit. -/
theorem orbit_card_mul_fiber_card (x : L) :
    (markedOrbit G x).card * (fiber G x x).card = Fintype.card G := by
  calc
    _ = ∑ _z ∈ markedOrbit G x, (fiber G x x).card := by simp
    _ = ∑ z ∈ markedOrbit G x, (fiber G x z).card := by
      apply sum_congr rfl
      intro z hz
      obtain ⟨r, rfl⟩ := (mem_markedOrbit G).mp hz
      exact (fiber_card_eq G x r).symm
    _ = _ := (card_eq_sum_card_image (fun g : G => g • x) univ).symm

/-- A target outside the orbit contributes zero, so the same bound is valid
for arbitrary targets. -/
theorem fiber_card_bound {H : ℕ} (x y : L) (h : H ≤ (markedOrbit G x).card) :
    H * (fiber G x y).card ≤ Fintype.card G := by
  by_cases hy : y ∈ markedOrbit G x
  · obtain ⟨r, rfl⟩ := (mem_markedOrbit G).mp hy
    rw [fiber_card_eq, ← orbit_card_mul_fiber_card G x]
    exact Nat.mul_le_mul_right _ h
  · have hempty : fiber G x y = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro g hg
      exact hy ((mem_markedOrbit G).mpr ⟨g, (mem_fiber G g).mp hg⟩)
    simp [hempty]

variable {J Y : Type*} [Fintype J] [Fintype Y]

/-- Union over the possible witnesses at a fixed unmarked coordinate. -/
def slice (seed target : J → L) : Finset G :=
  univ.biUnion (fun j => fiber G (seed j) (target j))

@[simp] theorem mem_slice (seed target : J → L) (g : G) :
    g ∈ slice G seed target ↔ ∃ j, g • seed j = target j := by
  simp [slice]

theorem slice_card_bound {H : ℕ} (seed target : J → L)
    (h : ∀ j, H ≤ (markedOrbit G (seed j)).card) :
    H * (slice G seed target).card ≤ Fintype.card J * Fintype.card G := by
  calc
    _ ≤ H * ∑ j, (fiber G (seed j) (target j)).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ j, H * (fiber G (seed j) (target j)).card := mul_sum _ _ _
    _ ≤ ∑ _j : J, Fintype.card G :=
      sum_le_sum fun j _ => fiber_card_bound G _ _ (h j)
    _ = _ := by simp

/-- Event on the full finite quotient. The witness, label, and required target
can all depend on the unmarked coordinate. -/
def test (seed target : Y → J → L) : Finset (Y × G) :=
  univ.biUnion fun y => ({y} : Finset Y) ×ˢ slice G (seed y) (target y)

@[simp] theorem mem_test (seed target : Y → J → L) (p : Y × G) :
    p ∈ test G seed target ↔ ∃ j, p.2 • seed p.1 j = target p.1 j := by
  obtain ⟨y, g⟩ := p
  simp [test]

theorem test_card_bound {H : ℕ} (seed target : Y → J → L)
    (h : ∀ y j, H ≤ (markedOrbit G (seed y j)).card) :
    H * (test G seed target).card ≤ Fintype.card J * Fintype.card (Y × G) := by
  calc
    _ ≤ H * ∑ y, (({y} : Finset Y) ×ˢ slice G (seed y) (target y)).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ y, H * (slice G (seed y) (target y)).card := by
      simp only [card_product, card_singleton, one_mul, mul_sum]
    _ ≤ ∑ _y : Y, Fintype.card J * Fintype.card G :=
      sum_le_sum fun y _ => slice_card_bound G _ _ (h y)
    _ = _ := by simp [Nat.mul_left_comm]

end Counting

section Probability

variable {Ω : Type*} [Fintype Ω]

/-- Mass of an event under a weight function. -/
def mass (p : Ω → ℝ) (s : Finset Ω) : ℝ := ∑ x ∈ s, p x

/-- Finite total variation. The equality with the largest event discrepancy
for normalized laws is proved in `totalVariation_isGreatest`. -/
def totalVariation (p q : Ω → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

theorem mass_sub_le_totalVariation (p q : Ω → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) (s : Finset Ω) :
    mass p s - mass q s ≤ totalVariation p q := by
  have hpos : ∑ x ∈ s, (p x - q x) ≤ ∑ x ∈ s, |p x - q x| :=
    sum_le_sum fun _ _ => le_abs_self _
  have hneg : ∑ x ∈ sᶜ, -(p x - q x) ≤ ∑ x ∈ sᶜ, |p x - q x| :=
    sum_le_sum fun _ _ => neg_le_abs _
  have hdiff := sum_add_sum_compl s fun x => p x - q x
  have habs := sum_add_sum_compl s fun x => |p x - q x|
  simp only [sum_neg_distrib, sum_sub_distrib, hp, hq] at hpos hneg hdiff
  unfold mass totalVariation
  linarith only [hpos, hneg, hdiff, habs]

/-- For equal total mass one, the positive part of the signed difference
attains the largest absolute event discrepancy. -/
theorem totalVariation_isGreatest (p q : Ω → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    IsGreatest (Set.range fun s : Finset Ω => |mass p s - mass q s|) (totalVariation p q) := by
  constructor
  · let s := univ.filter fun x => q x ≤ p x
    refine ⟨s, ?_⟩
    have hpos : ∑ x ∈ s, |p x - q x| = ∑ x ∈ s, (p x - q x) := by
      apply sum_congr rfl
      intro x hx
      exact abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hx).2)
    have hneg : ∑ x ∈ sᶜ, |p x - q x| = ∑ x ∈ sᶜ, -(p x - q x) := by
      apply sum_congr rfl
      intro x hx
      have hlt : p x < q x := by simpa [s] using hx
      exact abs_of_nonpos (sub_nonpos.mpr hlt.le)
    have hdiff := sum_add_sum_compl s fun x => p x - q x
    have habs := sum_add_sum_compl s fun x => |p x - q x|
    rw [hpos, hneg] at habs
    simp only [sum_neg_distrib, sum_sub_distrib, hp, hq] at hdiff habs
    have hge : 0 ≤ mass p s - mass q s := by
      unfold mass
      rw [← sum_sub_distrib]
      exact sum_nonneg fun _ hx => sub_nonneg.mpr (mem_filter.mp hx).2
    change |mass p s - mass q s| = _
    rw [abs_of_nonneg hge]
    unfold mass totalVariation
    linarith only [hdiff, habs]
  · rintro _ ⟨s, rfl⟩
    apply abs_sub_le_iff.mpr
    refine ⟨mass_sub_le_totalVariation p q hp hq s, ?_⟩
    simpa only [totalVariation, abs_sub_comm] using mass_sub_le_totalVariation q p hq hp s

def uniform (Ω : Type*) [Fintype Ω] : Ω → ℝ :=
  fun _ => 1 / (Fintype.card Ω : ℝ)

theorem mass_uniform (s : Finset Ω) :
    mass (uniform Ω) s = (s.card : ℝ) / Fintype.card Ω := by
  simp [mass, uniform, nsmul_eq_mul, div_eq_mul_inv]

theorem sum_uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    ∑ x, uniform Ω x = 1 := by
  have h : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  change mass (uniform Ω) univ = _
  rw [mass_uniform, card_univ, div_self h.ne']

/-- Convert a cardinality inequality to a bound under any probability law
with a single total variation error. -/
theorem mass_le_of_card_bound [Nonempty Ω] (p : Ω → ℝ) (hp : ∑ x, p x = 1)
    (s : Finset Ω) {H K : ℕ} (hH : 0 < H)
    (h : H * s.card ≤ K * Fintype.card Ω) :
    mass p s ≤ (K : ℝ) / H + totalVariation p (uniform Ω) := by
  have hd := mass_sub_le_totalVariation p _ hp (sum_uniform Ω) s
  have hu : mass (uniform Ω) s ≤ (K : ℝ) / H := by
    rw [mass_uniform, div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)
      (Nat.cast_pos.mpr hH), mul_comm]
    exact_mod_cast h
  linarith only [hd, hu]

end Probability

section Projection

variable {X Ω : Type*} [Fintype X]

/-- Push a finitely supported law through the reduction map. -/
def push (π : X → Ω) (p : X → ℝ) (z : Ω) : ℝ :=
  ∑ x ∈ univ.filter (fun x => π x = z), p x

theorem sum_push [Fintype Ω] (π : X → Ω) (p : X → ℝ) :
    ∑ z, push π p z = ∑ x, p x := sum_fiberwise univ π p

/-- Reduction may create spurious solutions. Only forward preservation of
the relation is required. -/
theorem mass_le_push (π : X → Ω) (p : X → ℝ) (hn : ∀ x, 0 ≤ p x)
    (s : Finset X) (t : Finset Ω) (h : ∀ x ∈ s, π x ∈ t) :
    mass p s ≤ mass (push π p) t := by
  unfold mass push
  rw [sum_fiberwise_eq_sum_filter univ t π p]
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun x hx => mem_filter.mpr ⟨mem_univ x, h x hx⟩
  · exact fun x _ _ => hn x

end Projection

section BlockTest

variable {Y G L : Type*} [Fintype Y]
  [Group G] [Fintype G] [AddCommGroup L] [MulAction G L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {F : Type*} [Fintype F] {B : ι → Type*} [∀ i, Fintype (B i)]

/-- Equation (5), with the marked term separated. The finite types `F` and
`B i` index the choices in the original blocks, so reduction may identify
some of their images without invalidating the count. -/
def blockEvent (G : Type*) [Group G] [Fintype G] [MulAction G L]
    (m : ι) (fixed : Y → F → L) (marked : Y → B m → L)
    (other : Y → (i : ι) → B i → L) : Finset (Y × G) :=
  test G (fun y (j : F × ((i : ι) → B i)) => marked y (j.2 m))
    (fun y j => -(fixed y j.1 + ∑ i ∈ univ.erase m, other y i (j.2 i)))

theorem mem_blockEvent (m : ι) (fixed : Y → F → L) (marked : Y → B m → L)
    (other : Y → (i : ι) → B i → L) (p : Y × G) :
    p ∈ blockEvent G m fixed marked other ↔
    ∃ (a : F) (b : (i : ι) → B i),
      p.2 • marked p.1 (b m) +
        (fixed p.1 a + ∑ i ∈ univ.erase m, other p.1 i (b i)) = 0 := by
  simp only [blockEvent, mem_test, Prod.exists, eq_neg_iff_add_eq_zero]

theorem blockEvent_card_bound {H : ℕ} (m : ι) (fixed : Y → F → L)
    (marked : Y → B m → L) (other : Y → (i : ι) → B i → L)
    (horb : ∀ y b, H ≤ (markedOrbit G (marked y b)).card) :
    H * (blockEvent G m fixed marked other).card ≤
      (Fintype.card F * ∏ i, Fintype.card (B i)) * Fintype.card (Y × G) := by
  unfold blockEvent
  rw [← Fintype.card_pi, ← Fintype.card_prod]
  exact test_card_bound G _ _ fun y j => horb y (j.2 m)

/-- The finite-test bound of Theorem C for a law on an arbitrary finite
support. Residue cylinders are included in `Y`, with no loss in the constant.
The projection need not be injective, surjective, or probability preserving. -/
theorem block_test_bound [Nonempty Y] {X : Type*} [Fintype X] {H : ℕ} (hH : 0 < H)
    (m : ι) (fixed : Y → F → L) (marked : Y → B m → L)
    (other : Y → (i : ι) → B i → L)
    (horb : ∀ y b, H ≤ (markedOrbit G (marked y b)).card)
    (π : X → Y × G) (p : X → ℝ) (hn : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (s : Finset X) (hsol : ∀ x ∈ s, ∃ (a : F) (b : (i : ι) → B i),
      (π x).2 • marked (π x).1 (b m) +
        (fixed (π x).1 a + ∑ i ∈ univ.erase m, other (π x).1 i (b i)) = 0) :
    mass p s ≤ (Fintype.card F : ℝ) * (∏ i, (Fintype.card (B i) : ℝ)) / H +
      totalVariation (push π p) (uniform (Y × G)) := by
  have h := mass_le_push π p hn s (blockEvent G m fixed marked other)
    fun x hx => (mem_blockEvent m fixed marked other _).mpr (hsol x hx)
  have hp' := (sum_push π p).trans hp
  refine h.trans ?_
  simpa only [Nat.cast_mul, Nat.cast_prod] using
    mass_le_of_card_bound (push π p) hp' _ hH
      (blockEvent_card_bound m fixed marked other horb)

end BlockTest

/-- After restriction to a finite-index image, every element of a translated
marked block still has infinite orbit. Disjointness suffices, so no choice
of a distinguished element in each block is needed. -/
theorem infinite_marked_orbit {Γ W B L : Type*} [Group Γ] [Group W]
    [MulAction Γ B] [MulAction W L] (τ : W →* Γ) [τ.range.FiniteIndex]
    (block : B → Set L)
    (disjoint : ∀ b c x, x ∈ block b → x ∈ block c → b = c)
    (b : B) (inf : (Set.range fun g : Γ => g • b).Infinite)
    (a : Γ) (z : L) (moves : ∀ w : W, w • z ∈ block (τ w • (a • b))) :
    (Set.range fun w : W => w • z).Infinite := by
  classical
  let label : L → B := fun x =>
    if h : ∃ c, x ∈ block c then Classical.choose h else b
  have hlabel (w : W) : label (w • z) = τ w • (a • b) := by
    have h : ∃ c, w • z ∈ block c := ⟨_, moves w⟩
    unfold label
    rw [dif_pos h]
    exact disjoint _ _ _ (Classical.choose_spec h) (moves w)
  intro hfin
  have hpair := (Set.finite_univ (α := Γ ⧸ τ.range)).prod hfin
  apply inf
  apply (hpair.image fun p => Quotient.out p.1 • label p.2).subset
  rintro _ ⟨g, rfl⟩
  let c : Γ ⧸ τ.range := ↑(g * a⁻¹)
  have hc : (Quotient.out c)⁻¹ * (g * a⁻¹) ∈ τ.range :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' c)
  obtain ⟨w, hw⟩ := MonoidHom.mem_range.mp hc
  refine ⟨(c, w • z), ⟨Set.mem_univ _, ⟨w, rfl⟩⟩, ?_⟩
  change Quotient.out c • label (w • z) = g • b
  rw [hlabel, ← mul_smul, hw, mul_inv_cancel_left, ← mul_smul, inv_mul_cancel_right]

section Separation

variable {L A W : Type*} [Nonempty A] {Q : A → Type*}

/-- A family of reductions separates points and admits common refinements.
For module quotients the refinement is the image in a product. -/
structure Separating (pr : (a : A) → L → Q a) : Prop where
  separates : ∀ x y, x ≠ y → ∃ a, pr a x ≠ pr a y
  refines : ∀ a b, ∃ c, ∀ x y, pr c x = pr c y → pr a x = pr a y ∧ pr b x = pr b y

/-- A common reduction can be chosen injective on any prescribed finite set. -/
theorem Separating.injectiveOn {pr : (a : A) → L → Q a} (h : Separating pr)
    (s : Finset L) : ∃ a, Set.InjOn (pr a) (s : Set L) := by
  have aux (t : Finset (L × L)) :
      ∃ a, ∀ p ∈ t, pr a p.1 = pr a p.2 → p.1 = p.2 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary A, by simp⟩
    | insert p t _ ih =>
      obtain ⟨a, ha⟩ := ih
      by_cases heq : p.1 = p.2
      · refine ⟨a, ?_⟩
        intro q hq hpr
        rcases mem_insert.mp hq with rfl | hq
        · exact heq
        · exact ha q hq hpr
      · obtain ⟨b, hb⟩ := h.separates _ _ heq
        obtain ⟨c, hc⟩ := h.refines a b
        refine ⟨c, ?_⟩
        intro q hq hpr
        rcases mem_insert.mp hq with rfl | hq
        · exact (hb (hc _ _ hpr).2).elim
        · exact ha q hq (hc _ _ hpr).1
  obtain ⟨a, ha⟩ := aux (s ×ˢ s)
  exact ⟨a, fun x hx y hy => ha (x,y) (mem_product.mpr ⟨hx, hy⟩)⟩

variable [Group W] [MulAction W L]
  {G : A → Type*} [∀ a, Group (G a)] [∀ a, Fintype (G a)]
  [∀ a, MulAction (G a) (Q a)]

/-- Arbitrarily many distinct translates survive simultaneously for every
marked seed in a finite list. Only equivariance and point separation are
used, so one need not assume any growth rate for a modulus. -/
theorem large_marked_orbits {Z : Type*} [Fintype Z]
    (pr : (a : A) → L → Q a) (sep : Separating pr)
    (act : (a : A) → W → G a)
    (equiv : ∀ a w x, pr a (w • x) = act a w • pr a x)
    (seed : Z → L) (inf : ∀ z, (Set.range fun w : W => w • seed z).Infinite)
    (H : ℕ) :
    ∃ a, ∀ z, H ≤ (markedOrbit (G a) (pr a (seed z))).card := by
  choose s hs hcard using fun z => (inf z).exists_subset_card_eq H
  obtain ⟨a, ha⟩ := sep.injectiveOn (univ.biUnion s)
  refine ⟨a, fun z => ?_⟩
  have hsub : (s z : Set L) ⊆ (univ.biUnion s : Finset L) :=
    fun _ hx => mem_biUnion.mpr ⟨z, mem_univ z, hx⟩
  calc
    H = (s z).card := (hcard z).symm
    _ = ((s z).image (pr a)).card := (card_image_of_injOn (ha.mono hsub)).symm
    _ ≤ _ := by
      apply card_le_card
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨w, rfl⟩ := hs z hx
      exact (mem_markedOrbit _).mpr ⟨act a w, (equiv _ _ _).symm⟩

end Separation

open MeasureTheory

section Residues

variable {X Ω : Type*} [MeasurableSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- Distribution of a finite quotient of an arbitrary probability space. -/
def residueLaw (π : X → Ω) (z : Ω) : ℝ := μ.real (π ⁻¹' {z})

theorem sum_residueLaw [Fintype Ω] (π : X → Ω) (hm : ∀ z, MeasurableSet (π ⁻¹' {z})) :
    ∑ z, residueLaw μ π z = 1 := by
  have h : (⋃ z ∈ (univ : Finset Ω), π ⁻¹' {z}) = Set.univ := by
    ext x
    simp
  unfold residueLaw
  rw [← measureReal_biUnion_finset (Set.pairwiseDisjoint_fiber π (univ : Finset Ω))
      (fun z _ => hm z), h, measureReal_univ_eq_one]

/-- A surjective additive reduction sends a translation-invariant probability
to the uniform law. This supplies the uniformity used for Haar residues. -/
theorem residueLaw_uniform [Fintype Ω] [AddGroup X] [MeasurableAdd X] [μ.IsAddLeftInvariant]
    [AddGroup Ω] (π : X →+ Ω) (hs : Function.Surjective π)
    (hm : ∀ z, MeasurableSet (π ⁻¹' {z})) :
    residueLaw μ π = uniform Ω := by
  funext z
  have heq (y : Ω) : residueLaw μ π y = residueLaw μ π z := by
    obtain ⟨g, hg⟩ := hs (z - y)
    have hy : π g + y = z := by rw [hg, sub_add_cancel]
    have hpre : π ⁻¹' {y} = (fun x => g + x) ⁻¹' (π ⁻¹' {z}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, map_add]
      rw [← hy, add_right_inj]
    unfold residueLaw Measure.real
    rw [hpre, measure_preimage_add]
  have hsum := sum_residueLaw μ π hm
  rw [sum_congr rfl (fun y _ => heq y), sum_const, card_univ, nsmul_eq_mul] at hsum
  exact (eq_div_iff (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card Ω : ℝ)).ne').mpr
    ((mul_comm _ _).trans hsum)

/-- The probability of any event is bounded by the mass of a finite cover. -/
theorem measure_le_residue_mass (π : X → Ω) (s : Set X) (t : Finset Ω)
    (h : ∀ x ∈ s, π x ∈ t) : μ.real s ≤ mass (residueLaw μ π) t := by
  have hs : s ⊆ ⋃ z ∈ t, π ⁻¹' {z} := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨π x, h x hx, rfl⟩
  exact (measureReal_mono hs).trans (measureReal_biUnion_finset_le t fun z => π ⁻¹' {z})

/-- Every closed-fiber finite test covering a set also covers its closure. -/
theorem closure_le_residue_mass [TopologicalSpace X] (π : X → Ω)
    (hc : ∀ z, IsClosed (π ⁻¹' {z})) (s : Set X) (t : Finset Ω)
    (h : ∀ x ∈ s, π x ∈ t) : μ.real (closure s) ≤ mass (residueLaw μ π) t := by
  have hs : s ⊆ ⋃ z ∈ t, π ⁻¹' {z} := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨π x, h x hx, rfl⟩
  have ht := closure_minimal hs (isClosed_biUnion_finset fun z _ => hc z)
  exact (measureReal_mono ht).trans (measureReal_biUnion_finset_le t fun z => π ⁻¹' {z})

end Residues

/-- The finite block estimate for an arbitrary probability law, without
a finite support assumption on the original parameter space. -/
theorem block_test_measure_bound {X : Type*} [MeasurableSpace X]
    {Y G L : Type*} [Fintype Y] [Nonempty Y]
    [Group G] [Fintype G] [AddCommGroup L] [MulAction G L]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [Fintype F] {B : ι → Type*} [∀ i, Fintype (B i)]
    {H : ℕ} (hH : 0 < H)
    (m : ι) (fixed : Y → F → L) (marked : Y → B m → L)
    (other : Y → (i : ι) → B i → L)
    (horb : ∀ y b, H ≤ (markedOrbit G (marked y b)).card)
    (π : X → Y × G) (hm : ∀ z, MeasurableSet (π ⁻¹' {z}))
    (μ : Measure X) [IsProbabilityMeasure μ]
    (s : Set X) (hsol : ∀ x ∈ s, ∃ (a : F) (b : (i : ι) → B i),
      (π x).2 • marked (π x).1 (b m) +
        (fixed (π x).1 a + ∑ i ∈ univ.erase m, other (π x).1 i (b i)) = 0) :
    μ.real s ≤ (Fintype.card F : ℝ) * (∏ i, (Fintype.card (B i) : ℝ)) / H +
      totalVariation (residueLaw μ π) (uniform (Y × G)) := by
  have h := measure_le_residue_mass μ π s (blockEvent G m fixed marked other)
    fun x hx => (mem_blockEvent m fixed marked other _).mpr (hsol x hx)
  refine h.trans ?_
  simpa only [Nat.cast_mul, Nat.cast_prod] using
    mass_le_of_card_bound (residueLaw μ π) (sum_residueLaw μ π hm) _ hH
      (blockEvent_card_bound m fixed marked other horb)

section Closure

variable {S X L W J Z A : Type*} [Group W] [MulAction W L]
  [Fintype J] [Fintype Z] [Nonempty A]
  {Q G Y : A → Type*}
  [∀ a, Group (G a)] [∀ a, Fintype (G a)] [∀ a, MulAction (G a) (Q a)]
  [∀ a, Fintype (Y a)]

/-- A marked relation on the original parameter space. The witness type
`J` can be the product of all block choices. The index `Z` also remembers
the finitely many possible starting residues for a marked seed. -/
def relation (mark : S → W) (idx : S → J → Z) (seed : Z → L) (target : S → J → L) :
    Set S := {s | ∃ j, mark s • seed (idx s j) = target s j}

/-- One common quotient works for all witnesses and all starting residues. -/
theorem relation_test_exists (embed : S → X)
    (mark : S → W) (idx : S → J → Z) (seed : Z → L) (target : S → J → L)
    (inf : ∀ z, (Set.range fun w : W => w • seed z).Infinite)
    (pr : (a : A) → L → Q a) (sep : Separating pr)
    (act : (a : A) → W → G a) (equiv : ∀ a w x, pr a (w • x) = act a w • pr a x)
    (π : (a : A) → X → Y a × G a)
    (idx' : (a : A) → Y a → J → Z) (target' : (a : A) → Y a → J → Q a)
    (hm : ∀ a s, (π a (embed s)).2 = act a (mark s))
    (hi : ∀ a s j, idx' a (π a (embed s)).1 j = idx s j)
    (ht : ∀ a s j, target' a (π a (embed s)).1 j = pr a (target s j))
    (H : ℕ) :
    ∃ a, ∃ t : Finset (Y a × G a),
      (∀ x ∈ embed '' relation mark idx seed target, π a x ∈ t) ∧
      H * t.card ≤ Fintype.card J * Fintype.card (Y a × G a) := by
  obtain ⟨a, ha⟩ := large_marked_orbits pr sep act equiv seed inf H
  let start : Y a → J → Q a := fun y j => pr a (seed (idx' a y j))
  refine ⟨a, test (G a) start (target' a), ?_, ?_⟩
  · rintro _ ⟨s, ⟨j, hj⟩, rfl⟩
    apply (mem_test (G a) start (target' a) _).mpr
    refine ⟨j, ?_⟩
    unfold start
    rw [hm, hi, ht, ← equiv, hj]
  · exact test_card_bound _ start _ fun y j => ha (idx' a y j)

variable [∀ a, Nonempty (Y a)]

/-- Choose the level before the probability law. This is the quantifier
order of the finite test following Theorem C. -/
theorem relation_finite_test [MeasurableSpace S]
    (mark : S → W) (idx : S → J → Z) (seed : Z → L) (target : S → J → L)
    (inf : ∀ z, (Set.range fun w : W => w • seed z).Infinite)
    (pr : (a : A) → L → Q a) (sep : Separating pr)
    (act : (a : A) → W → G a) (equiv : ∀ a w x, pr a (w • x) = act a w • pr a x)
    (π : (a : A) → S → Y a × G a)
    (meas : ∀ a z, MeasurableSet (π a ⁻¹' {z}))
    (idx' : (a : A) → Y a → J → Z) (target' : (a : A) → Y a → J → Q a)
    (hm : ∀ a s, (π a s).2 = act a (mark s))
    (hi : ∀ a s j, idx' a (π a s).1 j = idx s j)
    (ht : ∀ a s j, target' a (π a s).1 j = pr a (target s j))
    {H : ℕ} (hH : 0 < H) :
    ∃ a, ∀ μ : Measure S, IsProbabilityMeasure μ →
      μ.real (relation mark idx seed target) ≤
        (Fintype.card J : ℝ) / H + totalVariation (residueLaw μ (π a)) (uniform (Y a × G a)) := by
  obtain ⟨a, t, hcover, hcard⟩ := relation_test_exists id mark idx seed target inf
    pr sep act equiv π idx' target' hm hi ht H
  rw [Set.image_id] at hcover
  refine ⟨a, fun μ hμ => ?_⟩
  exact (measure_le_residue_mass μ _ _ t hcover).trans
    (mass_le_of_card_bound _ (sum_residueLaw μ _ (meas a)) _ hH hcard)

variable [TopologicalSpace X] [MeasurableSpace X]

/-- Null closure for a marked relation in a separating system of reductions.

The maps `π a` read the finite coordinates on the completion `X`. Their
fibers are closed and uniform. The three compatibility equations say that
these coordinates record the marked action, the seed index and the reduced
unmarked target. These hypotheses concern the reductions on all parameters,
independently of whether a solution exists. -/
theorem relation_closure_null
    (μ : Measure X) [IsProbabilityMeasure μ] (embed : S → X)
    (mark : S → W) (idx : S → J → Z) (seed : Z → L) (target : S → J → L)
    (inf : ∀ z, (Set.range fun w : W => w • seed z).Infinite)
    (pr : (a : A) → L → Q a) (sep : Separating pr)
    (act : (a : A) → W → G a) (equiv : ∀ a w x, pr a (w • x) = act a w • pr a x)
    (π : (a : A) → X → Y a × G a)
    (closed : ∀ a z, IsClosed (π a ⁻¹' {z}))
    (hu : ∀ a, residueLaw μ (π a) = uniform (Y a × G a))
    (idx' : (a : A) → Y a → J → Z) (target' : (a : A) → Y a → J → Q a)
    (hm : ∀ a s, (π a (embed s)).2 = act a (mark s))
    (hi : ∀ a s j, idx' a (π a (embed s)).1 j = idx s j)
    (ht : ∀ a s j, target' a (π a (embed s)).1 j = pr a (target s j)) :
    μ (closure (embed '' relation mark idx seed target)) = 0 := by
  let R := embed '' relation mark idx seed target
  have hb (H : ℕ) (hH : 0 < H) : μ.real (closure R) ≤ (Fintype.card J : ℝ) / H := by
    obtain ⟨a, t, hcover, hcard⟩ := relation_test_exists embed mark idx seed target inf
      pr sep act equiv π idx' target' hm hi ht H
    have hbound := closure_le_residue_mass μ (π a) (closed a) R t hcover
    rw [hu, mass_uniform] at hbound
    refine hbound.trans ?_
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hH), mul_comm]
    exact_mod_cast hcard
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  refine le_antisymm ?_ measureReal_nonneg
  by_contra! hpos
  obtain ⟨H, hH⟩ := exists_nat_gt ((Fintype.card J : ℝ) / μ.real (closure R))
  have hp : (0 : ℝ) < H := (div_nonneg (Nat.cast_nonneg _) hpos.le).trans_lt hH
  have hlt := (div_lt_iff₀ hpos).mp hH
  rw [mul_comm] at hlt
  exact (not_lt_of_ge (hb H (Nat.cast_pos.mp hp))) ((div_lt_iff₀ hp).mpr hlt)

end Closure

end Dynamics.Joint
