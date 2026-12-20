import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

/-! # Local additivity on strips (Joint ergodicity, Lemma 8.4)
A quantitative radius increase replaces the triangulated homotopy. A
dense homomorphism need not be injective, so this includes strips of width
in zero coordinates. The target does not carry any topology. -/

noncomputable section
namespace Dynamics.Joint.Strip
variable {A E P : Type*} [AddCommGroup A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup P] (t : A →+ E)

def Local (r : ℝ) (f : A → P) : Prop :=
  ∀ x y, ‖t x‖ < r → ‖t y‖ < r → ‖t (x+y)‖ < r → f (x+y) = f x + f y

def Near (r : ℝ) (x u : A) : Prop :=
  ‖t u - (1/2 : ℝ) • t x‖ < r/10

variable {t} {r : ℝ} {x u v : A}

private theorem halves (ht : DenseRange t) (hr : 0 < r) (x : A) :
    ∃ u, Near t r x u := by
  obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp ht ((1/2 : ℝ) • t x) (r/10) (by linarith)
  rw [dist_comm, dist_eq_norm] at hu
  exact ⟨u, hu⟩

private theorem norm_half (x : E) : ‖(1/2 : ℝ) • x‖ = ‖x‖ / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith

private theorem split_bounds (hx : ‖t x‖ < r + r/2) (hu : Near t r x u) :
    ‖t u‖ < r ∧ ‖t (x-u)‖ < r := by
  have h := norm_half (t x)
  have b := norm_add_le (t u - (1/2 : ℝ) • t x) ((1/2 : ℝ) • t x)
  rw [sub_add_cancel] at b
  change ‖t u - (1/2 : ℝ) • t x‖ < r/10 at hu
  have c := norm_add_le ((1/2 : ℝ) • t x) (-(t u - (1/2 : ℝ) • t x))
  rw [norm_neg, show (1/2 : ℝ) • t x + -(t u - (1/2 : ℝ) • t x) = t x - t u by module] at c
  rw [map_sub]
  constructor <;> linarith [norm_nonneg (t x)]

private theorem split_same {f : A → P} (hf : Local t r f)
    (hx : ‖t x‖ < r + r/2) (hu : Near t r x u) (hv : Near t r x v) :
    f u + f (x-u) = f v + f (x-v) := by
  obtain ⟨a,b⟩ := split_bounds hx hu
  obtain ⟨c,d⟩ := split_bounds hx hv
  have sub : ‖t (u-v)‖ < r := by
    unfold Near at hu hv
    rw [map_sub]
    have eq1 := norm_sub_le (t u - (1/2:ℝ) • t x) (t v - (1/2:ℝ) • t x)
    rw [sub_sub_sub_cancel_right] at eq1
    linarith [norm_nonneg (t x)]
  have ei := hf v (u-v) c sub (by rwa [show v + (u-v) = u by abel])
  have ej := hf (u-v) (x-u) sub b (by rwa [show (u-v)+(x-u) = x-v by abel])
  rw [show v + (u-v) = u by abel] at ei
  rw [show (u-v)+(x-u) = x-v by abel] at ej
  rw [ei,ej,add_assoc]

private theorem inflate (ht : DenseRange t) (hr : 0 < r) {f : A → P}
    (hf : Local t r f) :
    ∃ g, Local t (r + r/2) g ∧ (∀ x, ‖t x‖ < r → g x = f x) ∧
      (∀ x, ‖t x‖ < r+r/2 → ∃ u, ‖t u‖ < r ∧ ‖t (x-u)‖ < r ∧ g x = f u + f (x-u)) := by
  choose a ha using halves ht (show 0 < r/2 by linarith)
  have ok (x : A) : Near t r x (a x) := by
    have k := ha x
    unfold Near at k ⊢
    linarith
  refine ⟨fun x => f (a x) + f (x - a x), ?_, ?_, ?_⟩
  · intro x y hx hy hxy
    have hsum : Near t r (x+y) (a x + a y) := by
      have h1 := ha x
      have h2 := ha y
      unfold Near at *
      rw [map_add, map_add, smul_add, add_sub_add_comm]
      linarith [norm_add_le (t (a x) - (1/2:ℝ) • t x) (t (a y) - (1/2:ℝ) • t y)]
    obtain ⟨a1,a2⟩ := split_bounds hx (ok x)
    obtain ⟨b1,b2⟩ := split_bounds hy (ok y)
    obtain ⟨c1,c2⟩ := split_bounds hxy hsum
    dsimp only
    rw [split_same hf hxy (ok (x+y)) hsum, hf _ _ a1 b1 c1, add_sub_add_comm] 
    rw [add_sub_add_comm] at c2
    rw [hf _ _ a2 b2 c2, add_add_add_comm]
  · intro x hx
    obtain ⟨a1,a2⟩ := split_bounds (show ‖t x‖ < r + r/2 by linarith) (ok x)
    have h := hf _ _ a1 a2 (by rwa [add_sub_cancel])
    rwa [add_sub_cancel, eq_comm] at h
  · intro x hx
    have h := split_bounds hx (ok x)
    exact ⟨a x, h.1,h.2,rfl⟩

private def radius (r : ℝ) (n : ℕ) := r + n * (r/2)

private theorem rpos (hr : 0 < r) (n : ℕ) : 0 < radius r n :=
  add_pos_of_pos_of_nonneg hr (mul_nonneg (Nat.cast_nonneg _) (by linarith))

private theorem rstep (hr : 0 < r) (n : ℕ) :
    radius r n ≤ radius r (n+1) ∧ radius r (n+1) ≤ radius r n + radius r n / 2 := by
  unfold radius
  push_cast
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    (show (0:ℝ) ≤ r/2 by linarith)]

private def tower (ht : DenseRange t) (hr : 0 < r) {f : A → P} (hf : Local t r f) :
    (n : ℕ) → { g : A → P // Local t (radius r n) g }
  | 0 => ⟨f, by simpa [radius] using hf⟩
  | n+1 =>
    let g := tower ht hr hf n
    let h := inflate ht (rpos hr n) g.2
    ⟨h.choose, fun a b ha hb hc => h.choose_spec.1 a b
      (ha.trans_le (rstep hr n).2) (hb.trans_le (rstep hr n).2)
      (hc.trans_le (rstep hr n).2)⟩


omit [NormedSpace ℝ E] in
private theorem beyond (hr : 0 < r) (x : A) : ∃ n : ℕ, ‖t x‖ < radius r n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (‖t x‖ / (r/2))
  refine ⟨n, ?_⟩
  unfold radius
  linarith [(div_lt_iff₀ (show 0 < r/2 by linarith)).mp hn]

private theorem rmono (hr : 0 < r) : Monotone (radius r) :=
  monotone_nat_of_le_succ (fun n => (rstep hr n).1)

private theorem stable (ht : DenseRange t) (hr : 0 < r) {f : A → P}
    (hf : Local t r f) {n m : ℕ} (h : n ≤ m) (hx : ‖t x‖ < radius r n) :
    (tower ht hr hf m).val x = (tower ht hr hf n).val x := by
  induction m,h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [tower]
    exact ((inflate ht (rpos hr m) (tower ht hr hf m).2).choose_spec.2.1 x
      (hx.trans_le (rmono hr hm))).trans ih

/-- Local additivity on the inverse image of a norm ball determines an
additive homomorphism. No continuity of the prescribed function is needed. -/
theorem extend (ht : DenseRange t) (hr : 0 < r) {f : A → P} (hf : Local t r f) :
    ∃ g : A →+ P, ∀ x, ‖t x‖ < r → g x = f x := by
  choose n hn using (fun x => beyond (t := t) hr x)
  let g : A → P := fun x => (tower ht hr hf (n x)).val x
  have agree (x : A) (m : ℕ) (hx : ‖t x‖ < radius r m) :
      g x = (tower ht hr hf m).val x := by
    rcases le_total m (n x) with h|h
    · exact stable ht hr hf h hx
    · exact (stable ht hr hf h (hn x)).symm
  have add (x y : A) : g (x + y) = g x + g y := by
    let m := max (n (x+y)) (max (n x) (n y))
    have hxy := (hn (x+y)).trans_le (rmono hr (show n (x+y) ≤ m from le_max_left _ _))
    have hx := (hn x).trans_le (rmono hr (show n x ≤ m from le_max_of_le_right (le_max_left _ _)))
    have hy := (hn y).trans_le (rmono hr (show n y ≤ m from le_max_of_le_right (le_max_right _ _)))
    rw [agree _ m hxy, agree _ m hx, agree _ m hy]
    exact (tower ht hr hf m).property x y hx hy hxy
  have gz := add (0:A) 0
  rw [zero_add] at gz
  refine ⟨⟨⟨g, by simpa using (add_left_cancel (show g 0 + g 0 = g 0 + 0 by
    rw [add_zero]; exact gz.symm))⟩, add⟩, ?_⟩
  intro x hx
  exact agree x 0 (by simpa [radius] using hx)

/-- A property closed under addition propagates to the whole extension.
Use this for the existence of lifts, independently at each lattice point. -/
theorem propagate (ht : DenseRange t) (hr : 0 < r) (C : A → Prop)
    (hC : ∀ a b, C a → C b → C (a+b)) (hball : ∀ x, ‖t x‖ < r → C x) :
    ∀ x, C x := by
  have go (n : ℕ) (x : A) (hx : ‖t x‖ < radius r n) : C x := by
    induction n generalizing x with
    | zero => exact hball x (by simpa [radius] using hx)
    | succ n ih =>
      obtain ⟨u, hu⟩ := halves ht (rpos hr n) x
      obtain ⟨a,b⟩ := split_bounds (hx.trans_le (rstep hr n).2) hu
      simpa using hC u (x-u) (ih u a) (ih (x-u) b)
  intro x
  obtain ⟨n,h⟩ := beyond (t := t) hr x
  exact go n x h

theorem extension_unique (ht : DenseRange t) (hr : 0 < r)
    {g g' : A →+ P} (h : ∀ x, ‖t x‖ < r → g x = g' x) : g = g' := by
  ext x
  exact propagate ht hr (fun x => g x = g' x)
    (fun a b ha hb => by dsimp only at *; rw [map_add,map_add,ha,hb]) h x

end Dynamics.Joint.Strip

