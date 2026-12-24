module

public import HigherToposTheory.Chapter1.RealizedStandardProducts
public import HigherToposTheory.Chapter1.FinitePosetAttachment
public import Mathlib.Order.Preorder.Chain

/-!
# Order-complex realization geometry and marked cone–disk pairs

For every finite partial order `P`, the geometric realization `|nerve P|` is
homeomorphic (naturally in arbitrary monotone maps) to the subspace `Coords P`
of `StdSimplex ℝ P` consisting of barycentric distributions whose support is a
chain in `P`. Moreover, for any nonempty finite poset `P` equipped with a
homeomorphism `e : |nerve P| ≃ₜ Metric.sphere (0 : E → ℝ) 1`, the realized cone
`|nerve (WithTop P)|` is homeomorphic to `Metric.closedBall (0 : E → ℝ) 1`
extending `e` strictly on the base inclusion and mapping the cone apex to `0`.

This supplies the geometric coordinate interface for the converse direction of
[HTT Example 1.2.14.2, p. 49](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=67).
-/

@[expose] public section

open CategoryTheory SSet Simplicial Convexity Opposite Metric
open scoped Classical unitInterval

universe u v

namespace HigherToposTheory
namespace PosetRealizationGeometry

noncomputable section

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- Barycentric distributions on `P` whose support is a strict chain. -/
abbrev Coords (P : Type u) [PartialOrder P] :=
  {z : StdSimplex ℝ P // IsChain (· < ·) (z.weights.support : Set P)}

theorem supported {A B : Type*} (x : StdSimplex ℝ A) {g : A → B} (w : B)
    (hw : w ∈ (x.map g).weights.support) :
    ∃ p ∈ x.weights.support, g p = w := by
  classical
  exact Finset.mem_image.mp (Finsupp.mapDomain_support (f := g) (s := x.weights) hw)

theorem image_chain {T : Type*} [PartialOrder T] (x : StdSimplex ℝ T)
    (hc : IsChain (· < ·) (x.weights.support : Set T)) (f : T →o P) :
    IsChain (· < ·) ((x.map f).weights.support : Set P) := by
  rintro a ha b hb hn
  obtain ⟨i, hi, rfl⟩ := supported x a ha
  obtain ⟨j, hj, rfl⟩ := supported x b hb
  have hij : i ≠ j := fun h => hn (congrArg f h)
  rcases hc hi hj hij with h | h
  · exact .inl ((f.monotone h.le).lt_of_ne hn)
  · exact .inr ((f.monotone h.le).lt_of_ne hn.symm)

def chart {n : SimplexCategory} (s : (nerve P).obj (op n)) :
    C(StdSimplex ℝ (Fin (n.len + 1)), Coords P) where
  toFun w := ⟨w.map s.obj,
    image_chain w (by intro i _ j _ hn; exact lt_or_gt_of_ne hn) (⟨s.obj, s.monotone⟩ : _ →o P)⟩
  continuous_toFun := Continuous.subtype_mk (StdSimplex.continuous_map ℝ _) _

def singularChart : nerve P ⟶ TopCat.toSSet.obj (TopCat.of (Coords P)) where
  app n := ↾fun s => ((TopCat.of (Coords P)).toSSetObjEquiv n).symm (chart s)
  naturality a b θ := by
    ext s
    apply ((TopCat.of (Coords P)).toSSetObjEquiv b).injective
    apply ContinuousMap.ext
    intro w
    apply Subtype.ext
    change (w.map (((nerve P).map θ s).obj)) = (w.map θ.unop.toOrderHom).map s.obj
    rw [StdSimplex.map_map]
    rfl

/-- Canonical continuous coordinate map `|nerve P| ⟶ Coords P`. -/
def coordinates : |nerve P| ⟶ TopCat.of (Coords P) :=
  (sSetTopAdj.homEquiv _ _).symm singularChart

theorem coordinates_point {n : ℕ} (s : nerve P _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    coordinates (realizationPoint s w) = chart s w := by
  rw [realizationPoint_homEquiv_apply, coordinates, Equiv.apply_symm_apply]
  exact ContinuousMap.congr_fun
    (((TopCat.of (Coords P)).toSSetObjEquiv (op ⦋n⦌)).apply_symm_apply (chart s)) w

theorem present (z : Coords P) :
    ∃ (r : ℕ) (c : nerve P _⦋r⦌) (w : StdSimplex ℝ (Fin (r + 1))),
      w.map c.obj = z.val ∧ ∀ i, c.obj i ∈ z.val.weights.support := by
  classical
  let A := (z.val.weights.support : Set P)
  let _ : LinearOrder A := z.property.linearOrder
  let _ : Fintype A := Fintype.ofFinite _
  have : Nonempty A := z.val.support_weights_nonempty.to_subtype
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := A))
  let e := Fintype.orderIsoFinOfCardEq A hr
  let a : Fin (r + 1) →o P := ⟨fun i => (e i).val, fun _ _ h => e.monotone h⟩
  have hz : z.val ∈ Set.range (StdSimplex.map a) := by
    refine (StdSimplex.mem_range_map_iff a z.val).2 fun x hx => ?_
    by_contra h
    exact hx ⟨e.symm ⟨x, Finsupp.mem_support_iff.mpr h⟩,
      congrArg Subtype.val (e.apply_symm_apply _)⟩
  obtain ⟨w, hw⟩ := hz
  exact ⟨r, a.monotone.functor, w, hw, fun i => (e i).property⟩

theorem present_eq {r : ℕ} (c : nerve P _⦋r⦌) (v : StdSimplex ℝ (Fin (r + 1)))
    (s : (nerve P).N) (w : StdSimplex ℝ (Fin (s.dim + 1)))
    (h : v.map c.obj = w.map s.simplex.obj)
    (hc : ∀ i, c.obj i ∈ (w.map s.simplex.obj).weights.support) :
    realizationPoint c v = realizationPoint s.simplex w := by
  classical
  let f := s.simplex.obj
  have hf : StrictMono f :=
    (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp s.nonDegenerate
  have hlift : ∀ i, ∃ j, f j = c.obj i := by
    intro i
    obtain ⟨j, _, hj⟩ := supported w (c.obj i) (hc i)
    exact ⟨j, hj⟩
  choose k hk using hlift
  let θ : ⦋r⦌ ⟶ ⦋s.dim⦌ := SimplexCategory.Hom.mk ⟨k, fun i j hij => by
    apply hf.le_iff_le.mp; rw [hk, hk]; exact c.monotone hij⟩
  have he : c = (nerve P).map θ.op s.simplex := by ext i; exact (hk i).symm
  have hw : v.map θ.toOrderHom = w := by
    have hmap : (v.map θ.toOrderHom).map f = w.map f := by
      rw [StdSimplex.map_map, show (fun i => f (θ.toOrderHom i)) = c.obj from funext hk]
      exact h
    exact StdSimplex.ext (Finsupp.mapDomain_injective hf.injective (congrArg StdSimplex.weights hmap))
  rw [he, realizationPoint_map, hw]

theorem unique_coords (z : Coords P) : ∃! y, coordinates y = z := by
  obtain ⟨r, c, v, he, hc⟩ := present z
  refine ⟨realizationPoint c v, ?_, ?_⟩
  · change coordinates (realizationPoint c v) = z
    rw [coordinates_point]; exact Subtype.ext he
  · intro y hy
    obtain ⟨s, w, rfl⟩ := exists_nonDegenerate_realizationPoint y
    change coordinates (realizationPoint s.simplex w) = z at hy
    rw [coordinates_point] at hy
    have h : w.map s.simplex.obj = z.val := congrArg Subtype.val hy
    exact (present_eq c v s w (he.trans h.symm) (h.symm ▸ hc)).symm

def onCoords (f : P →o Q) (x : Coords P) : Coords Q :=
  ⟨x.val.map f, image_chain _ x.property f⟩

theorem natural_coordinates (f : P →o Q) (x : |nerve P|) :
    coordinates (toTop.map (nerveMap f.monotone.functor) x) = onCoords f (coordinates x) := by
  obtain ⟨n, s, w, rfl⟩ := exists_realizationPoint x
  rw [realizationPoint_naturality, coordinates_point, coordinates_point]
  apply Subtype.ext
  change w.map (fun i => f (s.obj i)) = (w.map s.obj).map f
  rw [StdSimplex.map_map]

theorem chain_carrier (x : StdSimplex ℝ P) :
    IsChain (· < ·) (x.weights.support : Set P) ↔
      ∃ c : Finset P, IsChain (· < ·) (c : Set P) ∧ x.weights.support ⊆ c := by
  constructor
  · intro h; exact ⟨_, h, Finset.Subset.rfl⟩
  · rintro ⟨_, h, hsub⟩; exact h.mono hsub

/-- Natural homeomorphism identifying `|nerve P|` with chain-supported barycentric distributions. -/
def nerveHomeo [Finite P] : |nerve P| ≃ₜ Coords P := by
  let _ : (nerve P).Finite := FinitePosetAttachment.nerveFin
  let _ : CompactSpace |nerve P| := compactSpace_realization _
  let _ : T2Space (StdSimplex ℝ P) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ P).t2Space
  let b : Function.Bijective (coordinates (P := P)) :=
    ⟨fun x y h => (unique_coords _).unique rfl h.symm, fun y => (unique_coords y).exists⟩
  exact (Equiv.ofBijective (coordinates (P := P)) b).toHomeomorphOfContinuousClosed
    coordinates.hom.continuous coordinates.hom.continuous.isClosedMap

theorem nerveHomeo_apply [Finite P] (x : |nerve P|) : nerveHomeo x = coordinates x := rfl

theorem nerveHomeo_natural [Finite P] [Finite Q] (f : P →o Q) (x : |nerve P|) :
    nerveHomeo (toTop.map (nerveMap f.monotone.functor) x) = onCoords f (nerveHomeo x) :=
  natural_coordinates f x

end

namespace ConePair

noncomputable section

variable {P : Type u} [PartialOrder P] [Fintype P]

local instance : Fintype (WithTop P) := inferInstanceAs (Fintype (Option P))

def asTop (i : Option P) : WithTop P := i

omit [PartialOrder P] in
theorem sumTop (f : WithTop P → ℝ) :
    ∑ i, f i = f ⊤ + ∑ i : P, f (i : WithTop P) :=
  Fintype.sum_option (fun i => f (asTop i))

abbrev S (P : Type u) [PartialOrder P] := Coords P

def incl : P →o WithTop P where
  toFun := (↑)
  monotone' := fun _ _ h => WithTop.coe_le_coe.mpr h

def base (x : S P) : S (WithTop P) := onCoords incl x
def apex : S (WithTop P) := ⟨StdSimplex.single ⊤, by simp⟩

def mass (r : unitInterval) (x : S P) : WithTop P → ℝ :=
  fun i => i.elim (1 - (r : ℝ)) (fun j => (r : ℝ) * x.val.weights j)

omit [Fintype P] in
@[simp] theorem mass_top (r : unitInterval) (x : S P) : mass r x ⊤ = 1 - (r : ℝ) := rfl

omit [Fintype P] in
@[simp] theorem mass_coe (r : unitInterval) (x : S P) (p : P) :
    mass r x p = (r : ℝ) * x.val.weights p := rfl

def ray (r : unitInterval) (x : S P) : S (WithTop P) := by
  let w : StdSimplex ℝ (WithTop P) :=
    { weights := Finsupp.equivFunOnFinite.symm (mass r x)
      nonneg := by
        intro p; cases p with
        | top => exact sub_nonneg.mpr r.2.2
        | coe i => exact mul_nonneg r.2.1 (x.val.nonneg _)
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        change (∑ i : WithTop P, mass r x i) = 1
        rw [sumTop]; change 1 - (r : ℝ) + (∑ i, (r : ℝ) * x.val.weights i) = 1
        rw [← Finset.mul_sum, StdSimplex.total_of_fintype]; ring }
  refine ⟨w, ?_⟩
  rintro a ha b hb hn
  cases a with
  | top =>
    cases b with
    | top => exact (hn rfl).elim
    | coe i => exact .inr (WithTop.coe_lt_top _)
  | coe i =>
    cases b with
    | top => exact .inl (WithTop.coe_lt_top _)
    | coe j =>
      have old (k : P) (hk : (k : WithTop P) ∈ w.weights.support) :
          k ∈ x.val.weights.support := by
        apply Finsupp.mem_support_iff.mpr
        intro hz
        apply Finsupp.mem_support_iff.mp hk
        change (r : ℝ) * x.val.weights k = 0
        rw [hz, mul_zero]
      rcases x.property (old i ha) (old j hb)
        (fun he => hn (congrArg ((↑) : P → WithTop P) he)) with h | h
      · exact .inl (WithTop.coe_lt_coe.mpr h)
      · exact .inr (WithTop.coe_lt_coe.mpr h)

@[simp] theorem ray_top (r : unitInterval) (x : S P) :
    (ray r x).val.weights ⊤ = 1 - (r : ℝ) := rfl

@[simp] theorem ray_coe (r : unitInterval) (x : S P) (p : P) :
    (ray r x).val.weights p = (r : ℝ) * x.val.weights p := rfl

theorem ray_zero (x : S P) : ray 0 x = apex := by
  apply Subtype.ext; apply StdSimplex.ext; ext i
  cases i with
  | top => change 1 - (0 : ℝ) = (Finsupp.single (⊤ : WithTop P) 1) ⊤; simp
  | coe p => change (0 : ℝ) * x.val.weights p = (Finsupp.single (⊤ : WithTop P) 1) (p : WithTop P); simp

theorem ray_one (x : S P) : ray 1 x = base x := by
  apply Subtype.ext; apply StdSimplex.ext; ext i
  cases i with
  | top =>
    change 1 - (1 : ℝ) = (Finsupp.mapDomain ((↑) : P → WithTop P) x.val.weights) ⊤
    rw [sub_self]; symm
    apply Finsupp.notMem_support_iff.mp
    intro h
    obtain ⟨p, _, he⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f := ((↑) : P → WithTop P)) (s := x.val.weights) h)
    exact WithTop.coe_ne_top he
  | coe i =>
    change (1 : ℝ) * x.val.weights i =
      (Finsupp.mapDomain ((↑) : P → WithTop P) x.val.weights) (i : WithTop P)
    rw [one_mul, Finsupp.mapDomain_apply_of_injective WithTop.coe_injective]

theorem ray_cont : Continuous (fun z : unitInterval × S P => ray z.1 z.2) := by
  apply Continuous.subtype_mk
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (WithTop P)).continuous_iff]
  apply continuous_pi; intro i
  cases i with
  | top => exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  | coe p =>
    exact (continuous_subtype_val.comp continuous_fst).mul
      ((StdSimplex.continuous_weights_apply ℝ p).comp (continuous_subtype_val.comp continuous_snd))

theorem kernel (r s : unitInterval) (x y : S P) :
    ray r x = ray s y ↔ r = s ∧ (r = 0 ∨ x = y) := by
  constructor
  · intro he
    have ht := congrArg (fun z : S (WithTop P) => z.val.weights ⊤) he
    have h : r = s := Subtype.ext (by simpa using ht)
    subst s
    refine ⟨rfl, or_iff_not_imp_left.mpr (fun hne => ?_)⟩
    apply Subtype.ext; apply StdSimplex.ext; ext i
    have hi := congrArg (fun z : S (WithTop P) => z.val.weights (i : WithTop P)) he
    exact mul_left_cancel₀ (fun hz => hne (Subtype.ext hz)) (by simpa only [ray_coe] using hi)
  · rintro ⟨rfl, h | rfl⟩
    · subst r; simp [ray_zero]
    · rfl

def onepoint (p : P) : S P := ⟨StdSimplex.single p, by simp⟩

theorem old_total (z : S (WithTop P)) :
    ∑ i : P, z.val.weights (i : WithTop P) = 1 - z.val.weights ⊤ := by
  have h := z.val.total_of_fintype
  rw [sumTop] at h
  change z.val.weights ⊤ + (∑ i : P, z.val.weights (i : WithTop P)) = 1 at h
  linarith

def height (z : S (WithTop P)) : unitInterval :=
  ⟨1 - z.val.weights ⊤, sub_nonneg.mpr (z.val.weights_apply_le_one _),
    sub_le_self _ (z.val.nonneg ⊤)⟩

def direction (z : S (WithTop P)) (hr : 0 < (height z : ℝ)) : S P := by
  let w : StdSimplex ℝ P :=
    { weights := Finsupp.equivFunOnFinite.symm
        (fun i : P => z.val.weights (i : WithTop P) / (height z : ℝ))
      nonneg i := div_nonneg (z.val.nonneg _) hr.le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        change (∑ i : P, z.val.weights (i : WithTop P) / (height z : ℝ)) = 1
        simp only [div_eq_mul_inv, ← Finset.sum_mul, old_total]
        change (height z : ℝ) * (height z : ℝ)⁻¹ = 1
        exact mul_inv_cancel₀ hr.ne' }
  refine ⟨w, ?_⟩
  intro a ha b hb hn
  have sm (i : P) (hi : i ∈ w.weights.support) : (i : WithTop P) ∈ z.val.weights.support := by
    apply Finsupp.mem_support_iff.mpr
    intro hz
    apply Finsupp.mem_support_iff.mp hi
    change z.val.weights (i : WithTop P) / (height z : ℝ) = 0
    rw [hz, zero_div]
  rcases z.property (sm _ ha) (sm _ hb) (fun he => hn (WithTop.coe_injective he)) with h | h
  · exact .inl (WithTop.coe_lt_coe.mp h)
  · exact .inr (WithTop.coe_lt_coe.mp h)

theorem ray_surj [Nonempty P] : Function.Surjective (fun z : unitInterval × S P => ray z.1 z.2) := by
  intro z
  by_cases h : (height z : ℝ) = 0
  · refine ⟨⟨0, onepoint (Classical.arbitrary P)⟩, ?_⟩
    apply Subtype.ext; apply StdSimplex.ext; ext i
    cases i with
    | top => change 1 - (0 : ℝ) = z.val.weights ⊤; change 1 - z.val.weights ⊤ = 0 at h; linarith
    | coe i =>
      have he : z.val.weights (i : WithTop P) ≤ ∑ j : P, z.val.weights (j : WithTop P) :=
        Finset.single_le_sum (f := fun j : P => z.val.weights (j : WithTop P))
          (fun j _ => z.val.nonneg (j : WithTop P)) (Finset.mem_univ i)
      rw [old_total] at he
      change 1 - z.val.weights ⊤ = 0 at h
      change (0 : ℝ) * _ = z.val.weights (i : WithTop P)
      rw [zero_mul]
      exact le_antisymm (z.val.nonneg _) (by linarith)
  · have hh := lt_of_le_of_ne (height z).2.1 (Ne.symm h)
    refine ⟨⟨height z, direction z hh⟩, ?_⟩
    apply Subtype.ext; apply StdSimplex.ext; ext i
    cases i with
    | top => change 1 - (1 - z.val.weights ⊤) = z.val.weights ⊤; ring
    | coe i =>
      change (height z : ℝ) * (z.val.weights (i : WithTop P) / (height z : ℝ)) =
        z.val.weights (i : WithTop P)
      field_simp

variable {E : Type v} [Fintype E]

/-- Closed unit ball in `E → ℝ` for the maximum norm. -/
abbrev Disk (E : Type v) [Fintype E] := closedBall (0 : E → ℝ) 1

/-- Unit sphere in `E → ℝ` for the maximum norm. -/
abbrev Sphere (E : Type v) [Fintype E] := sphere (0 : E → ℝ) 1

def scale (t : ℝ) (x : E → ℝ) : E → ℝ := fun i => t * x i

omit [Fintype E] in
@[simp] theorem scale_zero_left (x : E → ℝ) : scale 0 x = 0 := by funext i; simp [scale]

omit [Fintype E] in
@[simp] theorem scale_zero_right (t : ℝ) : scale t (0 : E → ℝ) = 0 := by funext i; simp [scale]

theorem scale_dist (t : ℝ) (ht : 0 ≤ t) (x : E → ℝ) :
    dist (scale t x) 0 = t * dist x 0 := by
  by_cases hh : t * dist x 0 = 0
  · rcases mul_eq_zero.mp hh with h | h
    · subst t; simp
    · have he := dist_eq_zero.mp h; subst x; simp
  · have hp := (mul_nonneg ht (dist_nonneg (x := x) (y := 0))).lt_of_ne' hh
    obtain ⟨h₁, h₂⟩ := (dist_pi_eq_iff
      (lt_of_le_of_ne dist_nonneg (fun hz => hh (by rw [← hz, mul_zero])))).mp
      (rfl : dist x 0 = _)
    apply (dist_pi_eq_iff hp).mpr
    obtain ⟨i, hi⟩ := h₁
    constructor
    · refine ⟨i, ?_⟩
      change dist (t * x i) (0 : ℝ) = t * dist x 0
      simpa [Real.dist_eq, abs_mul, abs_of_nonneg ht] using congrArg (t * ·) hi
    · intro i; change dist (t * x i) (0 : ℝ) ≤ t * dist x 0
      simpa [Real.dist_eq, abs_mul, abs_of_nonneg ht] using mul_le_mul_of_nonneg_left (h₂ i) ht

def polar (z : unitInterval × Sphere E) : Disk E :=
  ⟨scale z.1 z.2.val, by
    rw [mem_closedBall, scale_dist _ z.1.2.1, show dist z.2.val 0 = 1 from z.2.property, mul_one]
    exact z.1.2.2⟩

theorem polar_cont : Continuous (polar (E := E)) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => (continuous_subtype_val.comp continuous_fst).mul
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

theorem polar_norm (r : unitInterval) (y : Sphere E) : dist (polar (r, y)).val 0 = (r : ℝ) :=
  (scale_dist _ r.2.1 _).trans (by rw [show dist y.val 0 = 1 from y.property, mul_one])

theorem polar_kernel (r s : unitInterval) (x y : Sphere E) :
    polar (r, x) = polar (s, y) ↔ r = s ∧ (r = 0 ∨ x = y) := by
  constructor
  · intro h
    have hr : r = s := Subtype.ext
      (by simpa only [polar_norm] using congrArg (fun a : Disk E => dist a.val 0) h)
    subst s
    refine ⟨rfl, or_iff_not_imp_left.mpr (fun hn => ?_)⟩
    have hn' : (r : ℝ) ≠ 0 := fun h => hn (Subtype.ext h)
    apply Subtype.ext; funext i
    exact mul_left_cancel₀ hn' (congrArg (fun z : Disk E => z.val i) h)
  · rintro ⟨rfl, rfl | rfl⟩
    · apply Subtype.ext; funext i; simp [polar]
    · rfl

theorem polar_surj [Nonempty (Sphere E)] : Function.Surjective (polar (E := E)) := by
  intro z
  by_cases hz : z.val = 0
  · refine ⟨(0, Classical.arbitrary _), Subtype.ext ?_⟩
    funext i; simp [polar, hz]
  · have hh : 0 < dist z.val 0 := dist_pos.mpr hz
    let r : unitInterval := ⟨dist z.val 0, hh.le, z.property⟩
    let a : Sphere E := ⟨scale (dist z.val 0)⁻¹ z.val, by
      rw [mem_sphere, scale_dist _ (inv_nonneg.mpr hh.le), inv_mul_cancel₀ hh.ne']⟩
    refine ⟨(r, a), Subtype.ext ?_⟩
    funext i; change dist z.val 0 * ((dist z.val 0)⁻¹ * z.val i) = z.val i
    field_simp

section Compare

variable [Nonempty P] (e : S P ≃ₜ Sphere E)

def pol (z : unitInterval × S P) : Disk E := polar (z.1, e z.2)

omit [Fintype P] [Nonempty P] in
theorem pol_cont : Continuous (pol e) :=
  polar_cont.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))

omit [Nonempty P] in
theorem pol_kernel (x y : unitInterval × S P) :
    ray x.1 x.2 = ray y.1 y.2 ↔ pol e x = pol e y := by
  rw [kernel, pol, pol, polar_kernel, e.injective.eq_iff]

omit [Fintype P] in
theorem pol_surj : Function.Surjective (pol e) := by
  let _ : Nonempty (Sphere E) := ⟨e (onepoint (Classical.arbitrary P))⟩
  intro y
  obtain ⟨⟨r, p⟩, h⟩ := polar_surj y
  exact ⟨(r, e.symm p), by simpa [pol] using h⟩

def descend (y : S (WithTop P)) : Disk E := pol e ((ray_surj y).choose)

theorem descend_ray (r : unitInterval) (x : S P) : descend e (ray r x) = pol e (r, x) :=
  (pol_kernel e _ _).mp (ray_surj (ray r x)).choose_spec

theorem descend_bij : Function.Bijective (descend e) := by
  constructor
  · intro x y h
    obtain ⟨⟨r, a⟩, rfl⟩ := ray_surj x
    obtain ⟨⟨s, b⟩, rfl⟩ := ray_surj y
    rw [descend_ray, descend_ray] at h
    exact (pol_kernel e (r, a) (s, b)).mpr h
  · intro y
    obtain ⟨⟨r, a⟩, h⟩ := pol_surj e y
    exact ⟨ray r a, (descend_ray e _ _).trans h⟩

/-- Cone homeomorphism extending a boundary sphere marking `e` to the closed unit ball. -/
def diskHomeo : S (WithTop P) ≃ₜ Disk E := by
  let _ : (CategoryTheory.nerve P).Finite := FinitePosetAttachment.nerveFin
  let _ : CompactSpace (SSet.toTop.obj (CategoryTheory.nerve P)) := compactSpace_realization _
  let _ : CompactSpace (S P) := nerveHomeo.surjective.compactSpace nerveHomeo.continuous
  let _ : T2Space (StdSimplex ℝ (WithTop P)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let _ : CompactSpace (S (WithTop P)) := ray_surj.compactSpace ray_cont
  have q := (ray_cont (P := P)).isClosedMap.isQuotientMap ray_cont ray_surj
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (descend_bij e)) ?_
  apply q.continuous_iff.mpr
  exact (pol_cont e).congr (fun x => (descend_ray e x.1 x.2).symm)

theorem diskHomeo_ray (r : unitInterval) (x : S P) :
    (diskHomeo e (ray r x)).val = scale (r : ℝ) (e x).val :=
  congrArg Subtype.val (descend_ray e r x)

theorem diskHomeo_base (x : S P) : (diskHomeo e (base x)).val = (e x).val := by
  rw [← ray_one x, diskHomeo_ray]; funext i; simp [scale]

theorem diskHomeo_apex : (diskHomeo e apex).val = 0 := by
  rw [← ray_zero (onepoint (Classical.arbitrary P)), diskHomeo_ray]; simp

end Compare

section Realize

variable [Nonempty P] (e : toTop.obj (nerve P) ≃ₜ Sphere E)

/-- Homeomorphism `|nerve (WithTop P)| ≃ₜ Disk E` extending the boundary marking `e`. -/
def nerveDisk : toTop.obj (nerve (WithTop P)) ≃ₜ Disk E :=
  nerveHomeo.trans (diskHomeo (nerveHomeo.symm.trans e))

theorem nerveDisk_base (x : toTop.obj (nerve P)) :
    (nerveDisk e (toTop.map (nerveMap (incl (P := P)).monotone.functor) x)).val = (e x).val := by
  change (diskHomeo (nerveHomeo.symm.trans e)
    (nerveHomeo (toTop.map (nerveMap (incl (P := P)).monotone.functor) x))).val = _
  rw [nerveHomeo_natural]
  exact (diskHomeo_base (nerveHomeo.symm.trans e) (nerveHomeo x)).trans (by simp)

theorem nerveDisk_apex :
    (nerveDisk e (nerveHomeo.symm (apex : S (WithTop P)))).val = 0 := by
  change (diskHomeo _ (nerveHomeo (nerveHomeo.symm _))).val = _
  rw [Homeomorph.apply_symm_apply, diskHomeo_apex]

theorem nerveDisk_sphere_preimage (y : toTop.obj (nerve (WithTop P))) :
    (nerveDisk e y).val ∈ Sphere E ↔
      ∃ x : toTop.obj (nerve P), toTop.map (nerveMap (incl (P := P)).monotone.functor) x = y := by
  constructor
  · intro h
    let b : Sphere E := ⟨(nerveDisk e y).val, h⟩
    refine ⟨e.symm b, (nerveDisk e).injective (Subtype.ext ?_)⟩
    rw [nerveDisk_base, e.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    rw [nerveDisk_base]
    exact (e x).property

end Realize

section Zero

variable [IsEmpty P]

omit [Fintype P] in
theorem empty_boundary : IsEmpty (S P) :=
  ⟨fun x => x.val.nonempty.elim (fun p => isEmptyElim p)⟩

theorem empty_cone (x : S (WithTop P)) : x = apex := by
  apply Subtype.ext; apply StdSimplex.ext; apply Finsupp.ext; intro i
  cases i with
  | top =>
    have h := old_total x
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
    change x.val.weights ⊤ = (Finsupp.single (⊤ : WithTop P) 1) ⊤
    rw [Finsupp.single_eq_same]
    linarith
  | coe i => exact isEmptyElim i

def zeroDisk : Disk (Fin 0) := ⟨0, by simp [mem_closedBall]⟩

theorem empty_sphere : IsEmpty (Sphere (Fin 0)) := by
  refine ⟨fun x => ?_⟩
  have hx : x.val = 0 := Subsingleton.elim _ _
  have h := x.property
  simp [mem_sphere, hx] at h

def zeroHomeo : S (WithTop P) ≃ₜ Disk (Fin 0) where
  toFun _ := zeroDisk
  invFun _ := apex
  left_inv x := (empty_cone x).symm
  right_inv _ := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

def zeroNerveDisk : SSet.toTop.obj (CategoryTheory.nerve (WithTop P)) ≃ₜ Disk (Fin 0) :=
  nerveHomeo.trans zeroHomeo

theorem zeroNerveBoundary : IsEmpty (SSet.toTop.obj (CategoryTheory.nerve P)) :=
  ⟨fun x => (empty_boundary (P := P)).false (nerveHomeo x)⟩

end Zero

end
end ConePair

end PosetRealizationGeometry
end HigherToposTheory
