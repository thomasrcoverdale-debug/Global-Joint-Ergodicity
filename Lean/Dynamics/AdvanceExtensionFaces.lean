import Dynamics.AdvanceExtensionProduct

/-! Arbitrary ordered faces of graph-labelled arrays. A mask keeps or
discards each axis without permuting it. Discarded coordinates may be
frozen at any word, including distinct slots on distinct axes. -/

open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Ordered

/-- A mask with m retained axes out of n. -/
inductive Mask : ℕ → ℕ → Type
  | nil : Mask 0 0
  | keep {m n : ℕ} : Mask m n → Mask (m+1) (n+1)
  | skip {m n : ℕ} : Mask m n → Mask m (n+1)

namespace Mask
variable {m n : ℕ} {P X K ι : Type}

def select : {m n : ℕ} → Mask m n → (Fin n → P) → (Fin m → P)
  | _,_,nil,_ => Fin.elim0
  | _,_,keep e,a => Fin.snoc (select e (Fin.init a)) (a (Fin.last _))
  | _,_,skip e,a => select e (Fin.init a)

def insert : {m n : ℕ} → Mask m n → (Fin n → P) → (Fin m → P) → (Fin n → P)
  | _,_,nil,_,_ => Fin.elim0
  | _,_,keep e,z,w => Fin.snoc (insert e (Fin.init z) (Fin.init w)) (w (Fin.last _))
  | _,_,skip e,z,w => Fin.snoc (insert e (Fin.init z) w) (z (Fin.last _))

/-- Retaining any ordered subset gives the corresponding shorter
iterated average. In particular all gaps between axes are harmless. -/
theorem avg_select (e : Mask m n) (q : ℕ → P → ℝ) (hq : ∀ k, prob (q k))
    (u : Ultrafilter ℕ) (F : (Fin m → P) → ℂ) :
    avg q u n (fun a => F (e.select a)) = avg q u m F := by
  induction e with
  | nil => rfl
  | keep e ih =>
    simp only [avg,select,Fin.init_snoc,Fin.snoc_last]
    exact ih (fun a => limUnder (u : Filter ℕ) fun k => expect (q k) fun p => F (Fin.snoc a p))
  | skip e ih =>
    rw [avg,← ih F]
    apply congrArg (avg q u _)
    funext a
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr fun k => ?_
    simp only [select,Fin.init_snoc,expect_const (hq k)]

def restrict (e : Mask m n) (z : Fin n → Slots ι) (y : Cube ι K n) : Cube ι K m :=
  fun w => y (e.insert z w)

theorem restrict_cont [TopologicalSpace K] (e : Mask m n) (z : Fin n → Slots ι) :
    Continuous (e.restrict (K := K) z) := continuous_pi fun _ => continuous_apply _

def removed (U : ι → Equiv.Perm X) :
    {m n : ℕ} → Mask m n → (Fin n → PairTimes ι) → (Fin n → Slots ι) → group U
  | _,_,nil,_,_ => 1
  | _,_,keep e,a,z => removed U e (Fin.init a) (Fin.init z)
  | _,_,skip e,a,z => removed U e (Fin.init a) (Fin.init z) *
      move U (a (Fin.last _)) (z (Fin.last _))

variable {U : ι → Equiv.Perm X} {code : X → K}

theorem commute_move (co : ∀ i j, Commute (U i) (U j)) (p r : PairTimes ι) (j k : Slots ι) :
    Commute (move U p j).val (move U r k).val := by
  have he (a : PairTimes ι) (i : Slots ι) : (move U a i).val = useMap U i ^ slot a i :=
    Equiv.ext (fun x => move_apply a i x)
  rw [he,he]
  apply Commute.zpow_zpow
  cases j <;> cases k <;> exact co _ _

theorem commute_removed (co : ∀ i j, Commute (U i) (U j))
    (e : Mask m n) (a : Fin n → PairTimes ι) (z : Fin n → Slots ι)
    (p : PairTimes ι) (j : Slots ι) :
    Commute (e.removed U a z).val (move U p j).val := by
  induction e with
  | nil => exact Commute.one_left _
  | keep e ih => exact ih _ _
  | skip e ih => exact (ih _ _).mul_left (commute_move co _ _ _ _)

theorem restrict_cube (co : ∀ i j, Commute (U i) (U j)) (e : Mask m n)
    (a : Fin n → PairTimes ι) (z : Fin n → Slots ι) (x : X) :
    e.restrict z (cube U code a x) =
    cube U code (e.select a) ((e.removed U a z).val x) := by
  induction e generalizing x with
  | nil =>
    have h : a = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [h]
    funext w
    have hw : w = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hw]
    rfl
  | @keep m n e ih =>
    let a' := Fin.init a
    let p := a (Fin.last _)
    have ha : a = Fin.snoc a' p := (Fin.snoc_init_self a).symm
    rw [ha]
    simp only [select,Fin.init_snoc,Fin.snoc_last,removed]
    funext w
    let w' := Fin.init w
    let i := w (Fin.last _)
    have hw : w = Fin.snoc w' i := (Fin.snoc_init_self w).symm
    rw [hw]
    simp only [restrict,insert,Fin.init_snoc,Fin.snoc_last]
    change read i (cube U code (Fin.snoc a' p) x) (e.insert (Fin.init z) w') =
      read i (cube U code (Fin.snoc (e.select a') p) _) w'
    rw [read_cube,read_cube]
    have h := congrFun (ih a' (Fin.init z) (graph U p x i)) w'
    refine h.trans ?_
    rw [← move_apply,← move_apply,← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,
        (commute_removed co e a' (Fin.init z) p i).eq]
  | @skip m n e ih =>
    let a' := Fin.init a
    let p := a (Fin.last _)
    have ha : a = Fin.snoc a' p := (Fin.snoc_init_self a).symm
    rw [ha]
    simp only [select,Fin.init_snoc,Fin.snoc_last,removed]
    change e.restrict (Fin.init z) (read (z (Fin.last n)) (cube U code (Fin.snoc a' p) x)) = _
    rw [read_cube,ih,Subgroup.coe_mul,Equiv.Perm.mul_apply,move_apply]

end Mask

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {m n : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

def Mask.project (e : Mask m n) (z : Fin n → Slots ι) (θ : Label ι K n) : Label ι K m :=
  θ.map (e.restrict_cont z).measurable.aemeasurable

omit [CompactSpace K] [MetrizableSpace K] in
theorem Mask.project_cont (e : Mask m n) (z : Fin n → Slots ι) :
    Continuous (e.project (K := K) z) :=
  ProbabilityMeasure.continuous_map (e.restrict_cont z)

variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K n)} {τ : Measure (Label ι K m)}

omit [CompactSpace K] [MetrizableSpace K] in
theorem Mask.project_atom (co : ∀ i j, Commute (U i) (U j)) (e : Mask m n)
    (hu : ∀ i, Pres μ (U i)) (hc : Measurable code)
    (a : Fin n → PairTimes ι) (z : Fin n → Slots ι) :
    e.project z (atom hu hc a) = atom hu hc (e.select a) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.map (cube U code a)).map (e.restrict z) = μ.map (cube U code (e.select a))
  rw [Measure.map_map (e.restrict_cont z).measurable (cube_meas hu hc _)]
  have he : e.restrict z ∘ cube U code a =
      cube U code (e.select a) ∘ (e.removed U a z).val := funext (e.restrict_cube co a z)
  rw [he,← Measure.map_map (cube_meas hu hc _) (group_pres hu _).measurable,
    (group_pres hu _).map_eq]

omit [CompactSpace K] in
theorem Dist.face_label (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hl : ∀ k, Law (ρ k)) (co : ∀ i j, Commute (U i) (U j))
    (e : Mask m n) (z : Fin n → Slots ι) :
    MeasurePreserving (e.project z) σ τ := by
  haveI := hσ.1
  haveI := hτ.1
  refine ⟨(e.project_cont z).measurable,measure_ext fun F hF => ?_⟩
  erw [integral_map (e.project_cont z).measurable.aemeasurable hF.aestronglyMeasurable,
    hσ.2 _ (hF.comp (e.project_cont z)),hτ.2 F hF]
  simp only [Function.comp_apply,e.project_atom co]
  exact e.avg_select (fun k => twice (ρ k)) (fun k => double_prob (q := ρ k) (hl k))
    u (fun a => F (atom hu hc a))

/-- Any measure-preserving label map satisfying the conditional face rule
also preserves the joint law on labels and states. -/
theorem transport (hσ : IsProbabilityMeasure σ) (hτ : IsProbabilityMeasure τ)
    {b : Label ι K n → Label ι K m} (hb : MeasurePreserving b σ τ)
    {f : Cube ι K n → Cube ι K m} (hf : Measurable f)
    (he : ∀ᵐ θ : Label ι K n ∂σ, (θ : Measure _).map f = (b θ : Measure _)) :
    MeasurePreserving (Prod.map b f) (initial σ) (initial τ) := by
  have h : Measurable (Prod.map b f) := hb.measurable.prodMap hf
  refine ⟨h,?_⟩
  ext s hs
  unfold initial
  rw [Measure.map_apply h hs,Measure.compProd_apply (h hs),Measure.compProd_apply hs,
    ← hb.map_eq,lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hb.measurable]
  refine lintegral_congr_ae (he.mono fun θ ht => ?_)
  change (θ : Measure _) (Prod.mk θ ⁻¹' (Prod.map b f ⁻¹' s)) = (b θ : Measure _) (Prod.mk (b θ) ⁻¹' s)
  rw [← ht,Measure.map_apply hf (measurable_prodMk_left hs)]
  rfl

/-- The complete joint law of every ordered face of an initial array. -/
theorem Dist.face (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hl : ∀ k, Law (ρ k)) (co : ∀ i j, Commute (U i) (U j))
    (e : Mask m n) (z : Fin n → Slots ι) :
    MeasurePreserving (Prod.map (e.project z) (e.restrict z)) (initial σ) (initial τ) :=
  transport hσ.1 hτ.1 (hσ.face_label hτ hl co e z)
    (e.restrict_cont z).measurable (ae_of_all _ fun _ => rfl)

end Dynamics.JointRotation.Join.Ordered

