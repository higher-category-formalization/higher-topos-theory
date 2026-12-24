module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The dyadic groupoid tower and stagewise homotopy classes

[HTT Example 7.1.6.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733) lists three
differences between the shape `Sh(X) ∈ Pro(S)` of an étale ∞-topos and the Artin–Mazur étale
homotopy type. Clause (1) notes that Artin–Mazur work with pro-objects in the ordinary homotopy
category `H` rather than with actual pro-objects in `S`.

This module gives an explicit, self-contained witness that passing to the ordinary homotopy
category stage by stage loses information when forming inverse towers of spaces, using the tower
of one-object groupoids on `ℤ` under multiplication by `2` (compare Barnea–Harpaz–Horel, §5.1).

## Native verification

* `Stage 0` has a single object (`original_one_object`) with endomorphisms `ℤ`, and `double` acts
  on morphisms by multiplication by `2`.
* For each `n : ℕ`, `Stage n` is the groupoid whose objects are `n`-tuples `Fin n → ℤ` and whose
  morphisms between any two objects are `ℤ`. It is equivalent to `Stage 0` (`stageEquivalence`),
  and the bonding functor `bond n : Stage (n + 1) ⥤ Stage n` forgets the last coordinate on objects
  and sends `f` to `2 * f + y.twist (Fin.last n) - x.twist (Fin.last n)`.
* The equivalences commute strictly with the bonding maps (`base_square`), and every morphism out
  of or into the image of `bond n` lifts with the prescribed endpoint fixed (`lift_bond`,
  `lift_bond_target`). Thus `bond n` is an isofibration.
* `Lim` is the strict inverse limit groupoid of `(Stage n, bond n)`, verified by its universal
  property against every test category (`existsUnique_lift`) and, on taking nerves, in every
  simplicial degree (`simplex_existsUnique`).
* Two coherent points `trivialPoint` and `alternatingPoint` in `Lim` are isomorphic at every stage
  (`iso_every_stage`) and admit compatible morphism families on every finite prefix
  (`exists_finitePrefix_hom`, `finitePrefixCoord_bond`), yet admit no compatible morphism in `Lim`
  (`not_hom`, `not_iso`).
* On actual nerves and Mathlib's `SSet.π₀`, every stage nerve is connected (`stage_connected`),
  the ordinary limit `ComponentsLimit` of stage components is a singleton
  (`components_limit_singleton`), and the canonical projection map
  `compare : SSet.π₀ (nerve Lim) → ComponentsLimit` is not injective (`comparison_not_injective`).

## Mathematical interpretation and scope

Nerves of groupoids are Kan complexes; `lift_bond` and `lift_bond_target` give the outer `1`-horn
lifts on nerves, while higher horn fillers in a groupoid nerve are unique. Hence the nerve tower is
fibrant and its strict limit computes the homotopy limit. Applied to maps from a point, the
non-injectivity of `compare` separates morphisms in `h Pro(S)` from morphisms in `Pro(h S)`.

This interpretation is external to the formalization here: we do not compile the general Kan/Reedy
comparison or a functor between Book models of `Pro(S)` and `Pro(h S)`, we do not assert that this
tower is the shape of any scheme, and we do not cover clauses (2) or (3) of Example 7.1.6.9.
-/

public section

open CategoryTheory

namespace HigherToposTheory.DyadicTower

/-- Stage `n` of the fibrant replacement of the dyadic groupoid tower, with objects `Fin n → ℤ`. -/
@[ext] structure Stage (n : ℕ) where
  /-- The `n` integer twists recorded at stage `n`. -/
  twist : Fin n → ℤ

/-- Every pair of objects in `Stage n` has hom-set `ℤ`, composed by addition. -/
instance (n : ℕ) : Groupoid (Stage n) where
  Hom _ _ := ℤ
  id _ := 0
  comp f g := f + g
  inv f := -f
  id_comp := fun _ ↦ zero_add _
  comp_id := fun _ ↦ add_zero _
  assoc := fun _ _ _ ↦ add_assoc _ _ _
  inv_comp := fun _ ↦ neg_add_cancel _
  comp_inv := fun _ ↦ add_neg_cancel _

/-- View a morphism in `Stage n` as its underlying integer. -/
@[expose] def val {n : ℕ} {x y : Stage n} (f : x ⟶ y) : ℤ := f

/-- View an integer as a morphism between two objects of `Stage n`. -/
@[expose] def arr {n : ℕ} {x y : Stage n} (a : ℤ) : x ⟶ y := a

/-- The all-zero object of `Stage n`. -/
@[expose] def zeroStage (n : ℕ) : Stage n := ⟨fun _ ↦ 0⟩

/-- Truncate an `(n + 1)`-tuple of twists to its first `n` coordinates. -/
@[expose] def pref (n : ℕ) (x : Stage (n + 1)) : Stage n := ⟨fun i ↦ x.twist i.castSucc⟩

/-- The bonding functor `Stage (n + 1) ⥤ Stage n` multiplying arrows by `2` up to the last twist
difference. -/
@[expose] def bond (n : ℕ) : Stage (n + 1) ⥤ Stage n where
  obj := pref n
  map {x y} f := (2 : ℤ) * f + y.twist (Fin.last n) - x.twist (Fin.last n)
  map_id x := by
    change (2 : ℤ) * 0 + x.twist (Fin.last n) - x.twist (Fin.last n) = 0
    simp
  map_comp {x y z} f g := by
    change (2 : ℤ) * (val f + val g) + z.twist (Fin.last n) - x.twist (Fin.last n) =
      (2 * val f + y.twist (Fin.last n) - x.twist (Fin.last n)) +
        (2 * val g + z.twist (Fin.last n) - y.twist (Fin.last n))
    omega

/-- The multiplication-by-`2` endofunctor on the one-object groupoid `Stage 0`. -/
@[expose] def double : Stage 0 ⥤ Stage 0 where
  obj _ := zeroStage 0
  map f := (2 : ℤ) * f
  map_id _ := by
    change (2 : ℤ) * 0 = 0
    simp
  map_comp f g := by
    change (2 : ℤ) * (val f + val g) = 2 * val f + 2 * val g
    omega

/-- The inclusion of `Stage 0` at `zeroStage n`. -/
@[expose] def base (n : ℕ) : Stage 0 ⥤ Stage n where
  obj _ := zeroStage n
  map f := f

/-- The collapse functor `Stage n ⥤ Stage 0` forgetting object twists. -/
@[expose] def eval (n : ℕ) : Stage n ⥤ Stage 0 where
  obj _ := zeroStage 0
  map f := f

/-- Each `Stage n` is equivalent to the one-object groupoid `Stage 0`. -/
@[expose] def stageEquivalence (n : ℕ) : Stage 0 ≌ Stage n where
  functor := base n
  inverse := eval n
  unitIso := NatIso.ofComponents (fun _ ↦
    { hom := (0 : ℤ), inv := (0 : ℤ), hom_inv_id := rfl, inv_hom_id := rfl }) (by
      intro x y f
      change val f + (0 : ℤ) = 0 + val f
      omega)
  counitIso := NatIso.ofComponents (fun _ ↦
    { hom := (0 : ℤ), inv := (0 : ℤ), hom_inv_id := rfl, inv_hom_id := rfl }) (by
      intro x y f
      change val f + (0 : ℤ) = 0 + val f
      omega)
  functor_unitIso_comp _ := rfl

/-- `Stage 0` has a single object. -/
theorem original_one_object (x : Stage 0) : x = zeroStage 0 := by
  ext i
  exact Fin.elim0 i

/-- On morphisms, `base (n + 1) ⋙ bond n` agrees with `double ⋙ base n`. -/
theorem base_bond_map (n : ℕ) {x y : Stage 0} (f : x ⟶ y) :
    ((base (n + 1)) ⋙ bond n).map f = (double ⋙ base n).map f := by
  change (2 : ℤ) * f + 0 - 0 = 2 * f
  simp

/-- Append a last twist coordinate `b` to an object of `Stage n`. -/
@[expose] def extend {n : ℕ} (y : Stage n) (b : ℤ) : Stage (n + 1) :=
  ⟨Fin.snoc y.twist b⟩

/-- Truncating `extend y b` recovers `y`. -/
theorem pref_extend {n : ℕ} (y : Stage n) (b : ℤ) : pref n (extend y b) = y := by
  ext i
  simp [pref, extend]

/-- Every `eqToHom` in `Stage n` has integer value `0`. -/
theorem val_eqToHom {n : ℕ} {u v : Stage n} (e : u = v) : val (eqToHom e) = 0 := by
  cases e
  rfl

/-- Every morphism out of `(bond n).obj x` lifts along `bond n` with source `x` fixed. Since every
morphism in a groupoid is an isomorphism, `bond n` is an isofibration. -/
theorem lift_bond {n : ℕ} (x : Stage (n + 1)) (y : Stage n) (a : (bond n).obj x ⟶ y) :
    ∃ (z : Stage (n + 1)) (h : (bond n).obj z = y) (f : x ⟶ z),
      (bond n).map f ≫ eqToHom h = a := by
  let z := extend y (x.twist (Fin.last n) + a)
  let h : (bond n).obj z = y := pref_extend y _
  refine ⟨z, h, arr 0, ?_⟩
  change (2 : ℤ) * 0 + z.twist (Fin.last n) - x.twist (Fin.last n) + val (eqToHom h) = val a
  rw [val_eqToHom]
  simp [z, extend, Fin.snoc_last, val]

/-- Every morphism into `(bond n).obj x` lifts along `bond n` with target `x` fixed. -/
theorem lift_bond_target {n : ℕ} (x : Stage (n + 1)) (y : Stage n) (a : y ⟶ (bond n).obj x) :
    ∃ (z : Stage (n + 1)) (h : y = (bond n).obj z) (f : z ⟶ x),
      eqToHom h ≫ (bond n).map f = a := by
  let z := extend y (x.twist (Fin.last n) - a)
  let h : y = (bond n).obj z := (pref_extend y _).symm
  refine ⟨z, h, arr 0, ?_⟩
  change val (eqToHom h) + ((2 : ℤ) * 0 + x.twist (Fin.last n) - z.twist (Fin.last n)) = val a
  rw [val_eqToHom]
  simp [z, extend, Fin.snoc_last, val]

/-- An object of the strict inverse limit of the tower `(Stage n, bond n)`. -/
@[ext] structure Lim where
  /-- The component object in `Stage n`. -/
  obj : ∀ n, Stage n
  /-- Strict compatibility with the bonding map on objects. -/
  coh : ∀ n, pref n (obj (n + 1)) = obj n

/-- A morphism in the strict inverse limit `Lim`, given by compatible integer coordinates in each
stage. Transport along a component equality has integer value `0`. -/
@[ext] structure LHom (x y : Lim) where
  /-- The integer coordinate of the arrow in `Stage n`. -/
  a : ℕ → ℤ
  /-- Compatibility with `bond n` at every stage `n`. -/
  fac : ∀ n, a n = 2 * a (n + 1) + (y.obj (n + 1)).twist (Fin.last n) -
    (x.obj (n + 1)).twist (Fin.last n)

/-- The strict inverse limit `Lim` is a groupoid under coordinatewise addition. -/
instance : Groupoid Lim where
  Hom := LHom
  id x := ⟨fun _ ↦ 0, by intro; simp⟩
  comp f g := ⟨fun n ↦ f.a n + g.a n, by intro n; have := f.fac n; have := g.fac n; omega⟩
  inv f := ⟨fun n ↦ -f.a n, by intro n; have := f.fac n; omega⟩
  id_comp f := by apply LHom.ext; funext n; exact zero_add _
  comp_id f := by apply LHom.ext; funext n; exact add_zero _
  assoc f g h := by apply LHom.ext; funext n; exact add_assoc _ _ _
  inv_comp f := by apply LHom.ext; funext n; exact neg_add_cancel _
  comp_inv f := by apply LHom.ext; funext n; exact add_neg_cancel _

/-- The projection functor from `Lim` to `Stage n`. -/
@[expose] def atStage (n : ℕ) : Lim ⥤ Stage n where
  obj x := x.obj n
  map f := arr (f.a n)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the stage projections with respect to `bond n`. -/
theorem atStage_naturality {x y : Lim} (f : x ⟶ y) (n : ℕ) :
    (bond n).map ((atStage (n + 1)).map f) ≫ eqToHom (y.coh n) =
      eqToHom (x.coh n) ≫ (atStage n).map f := by
  change (2 : ℤ) * f.a (n + 1) + (y.obj (n + 1)).twist (Fin.last n) -
      (x.obj (n + 1)).twist (Fin.last n) + val (eqToHom _) =
    val (eqToHom _) + f.a n
  simp only [val_eqToHom, add_zero, zero_add]
  exact (f.fac n).symm

/-- Build an object of `Lim` from any infinite sequence of integer twists. -/
@[expose] def coherentPoint (t : ℕ → ℤ) : Lim where
  obj _ := ⟨fun i ↦ t i.val⟩
  coh _ := rfl

/-- The coherent point with all twists equal to `0`. -/
@[expose] def trivialPoint : Lim := coherentPoint (fun _ ↦ 0)

/-- The coherent point with alternating twists `0, 1, 0, 1, …`. -/
@[expose] def alternatingPoint : Lim := coherentPoint (fun n ↦ ((n % 2 : ℕ) : ℤ))

/-- The stage-`k` integer coordinate obtained by starting with `0` at stage `k + d` and applying the
bonding relation `d` times between `trivialPoint` and `alternatingPoint`. -/
@[expose] def finitePrefixCoord : ℕ → ℕ → ℤ
  | _, 0 => 0
  | k, d + 1 => 2 * finitePrefixCoord (k + 1) d + ((k % 2 : ℕ) : ℤ)

/-- For every cutoff `N`, the finite family `k ↦ finitePrefixCoord k (N - k)` is compatible with
the bonding functors `bond k` for all `k < N`. -/
theorem finitePrefixCoord_bond (N k : ℕ) (hk : k < N) :
    (bond k).map
        (arr (finitePrefixCoord (k + 1) (N - (k + 1))) :
          (atStage (k + 1)).obj trivialPoint ⟶ (atStage (k + 1)).obj alternatingPoint) =
      arr (finitePrefixCoord k (N - k)) := by
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  change (2 : ℤ) * finitePrefixCoord (k + 1) (N - (k + 1)) + ((k % 2 : ℕ) : ℤ) - 0 =
    finitePrefixCoord k (N - k)
  rw [hsub, finitePrefixCoord, sub_zero]

/-- Every finite prefix `0, …, N` of the morphism equations between `trivialPoint` and
`alternatingPoint` admits an integer solution. -/
theorem exists_finitePrefix_hom (N : ℕ) :
    ∃ a : Fin (N + 1) → ℤ,
      ∀ (k : ℕ) (hk : k < N),
        a ⟨k, by omega⟩ =
          2 * a ⟨k + 1, by omega⟩ +
            ((alternatingPoint.obj (k + 1)).twist (Fin.last k)) -
            ((trivialPoint.obj (k + 1)).twist (Fin.last k)) := by
  refine ⟨fun i ↦ finitePrefixCoord i.val (N - i.val), fun k hk ↦ ?_⟩
  have h := finitePrefixCoord_bond N k hk
  change (2 : ℤ) * finitePrefixCoord (k + 1) (N - (k + 1)) +
      ((alternatingPoint.obj (k + 1)).twist (Fin.last k)) -
      ((trivialPoint.obj (k + 1)).twist (Fin.last k)) =
    finitePrefixCoord k (N - k) at h
  exact h.symm

/-- `trivialPoint` and `alternatingPoint` are isomorphic at every finite stage. -/
theorem iso_every_stage (n : ℕ) :
    Nonempty ((atStage n).obj trivialPoint ≅ (atStage n).obj alternatingPoint) :=
  ⟨{ hom := arr 0, inv := arr 0, hom_inv_id := rfl, inv_hom_id := rfl }⟩

/-- No compatible morphism connects `trivialPoint` to `alternatingPoint` in `Lim`. -/
theorem not_hom : IsEmpty (trivialPoint ⟶ alternatingPoint) := by
  constructor
  intro f
  have he (m : ℕ) : f.a (2 * m) = 2 * f.a (2 * m + 1) := by
    have h := f.fac (2 * m)
    change _ = 2 * _ + (((2 * m) % 2 : ℕ) : ℤ) - 0 at h
    simp at h
    exact h
  have ho (m : ℕ) : f.a (2 * m + 1) = 2 * f.a (2 * (m + 1)) + 1 := by
    have h := f.fac (2 * m + 1)
    change _ = 2 * _ + (((2 * m + 1) % 2 : ℕ) : ℤ) - 0 at h
    have hidx : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    simpa [hidx] using h
  let b (m : ℕ) := 3 * f.a (2 * m) + 2
  have hb (m : ℕ) : b m = 4 * b (m + 1) := by
    dsimp [b]
    have := he m
    have := ho m
    omega
  have hh (m : ℕ) : (b (m + 1)).natAbs < (b m).natAbs := by
    rw [hb m, Int.natAbs_mul]
    have h0 : b (m + 1) ≠ 0 := by dsimp [b]; omega
    have hn : (b (m + 1)).natAbs ≠ 0 := by simpa using h0
    change _ < 4 * _
    omega
  have descent (m : ℕ) : m + (b m).natAbs ≤ (b 0).natAbs := by
    induction m with
    | zero => simp
    | succ m ih => have := hh m; omega
  have := descent ((b 0).natAbs + 1)
  omega

/-- `trivialPoint` and `alternatingPoint` are not isomorphic in `Lim`. -/
theorem not_iso : ¬ Nonempty (trivialPoint ≅ alternatingPoint) :=
  fun ⟨e⟩ ↦ not_hom.false e.hom

set_option backward.isDefEq.respectTransparency false in
/-- The equivalences `base n` strictly intertwine `double` with `bond n`. -/
theorem base_square (n : ℕ) : base (n + 1) ⋙ bond n = double ⋙ base n := by
  refine CategoryTheory.Functor.ext (F := base (n + 1) ⋙ bond n) (G := double ⋙ base n)
    (fun _ ↦ rfl) ?_
  intro x y f
  change 2 * val f + 0 - 0 = val (eqToHom _) + (2 * val f + val (eqToHom _))
  simp only [val_eqToHom, add_zero, zero_add, sub_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The stage projections `atStage n` commute strictly with `bond n`. -/
theorem tower_square (n : ℕ) : atStage (n + 1) ⋙ bond n = atStage n := by
  refine CategoryTheory.Functor.ext (F := atStage (n + 1) ⋙ bond n) (G := atStage n)
    (fun x ↦ x.coh n) ?_
  intro x y f
  change 2 * f.a (n + 1) + (y.obj (n + 1)).twist (Fin.last n) -
      (x.obj (n + 1)).twist (Fin.last n) =
    val (eqToHom _) + (f.a n + val (eqToHom _))
  simp only [val_eqToHom, add_zero, zero_add]
  exact (f.fac n).symm

section UniversalProperty

universe v u
variable {K : Type u} [Category.{v} K]

/-- Lift a strictly compatible family of functors `K ⥤ Stage n` into `Lim`. -/
@[expose] def liftTower (F : ∀ n, K ⥤ Stage n) (hF : ∀ n, F (n + 1) ⋙ bond n = F n) :
    K ⥤ Lim where
  obj k := ⟨fun n ↦ (F n).obj k, fun n ↦ Functor.congr_obj (hF n) k⟩
  map {k l} g := ⟨fun n ↦ val ((F n).map g), by
    intro n
    exact (congrArg (fun E : K ⥤ Stage n ↦ val (E.map g)) (hF n)).symm⟩
  map_id k := by apply LHom.ext; funext n; simp; rfl
  map_comp f g := by apply LHom.ext; funext n; simp; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Composing `liftTower F hF` with `atStage n` recovers `F n`. -/
theorem liftTower_eval (F : ∀ n, K ⥤ Stage n) (hF : ∀ n, F (n + 1) ⋙ bond n = F n) (n : ℕ) :
    liftTower F hF ⋙ atStage n = F n := by
  refine CategoryTheory.Functor.ext (F := liftTower F hF ⋙ atStage n) (G := F n)
    (fun _ ↦ rfl) ?_
  intro x y f
  change val ((F n).map f) = val (eqToHom _) + (val ((F n).map f) + val (eqToHom _))
  simp only [val_eqToHom, add_zero, zero_add]

/-- Every `eqToHom` in `Lim` has coordinate `0` at every stage. -/
theorem coord_eqToHom {x y : Lim} (h : x = y) (n : ℕ) : (eqToHom h : x ⟶ y).a n = 0 := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The projections `atStage n` are jointly monic on functors `K ⥤ Lim`. -/
theorem joint (F G : K ⥤ Lim) (h : ∀ n, F ⋙ atStage n = G ⋙ atStage n) : F = G := by
  have ho (k : K) : F.obj k = G.obj k := by
    apply Lim.ext
    funext n
    exact Functor.congr_obj (h n) k
  refine CategoryTheory.Functor.ext ho ?_
  intro x y f
  apply LHom.ext
  funext n
  change (F.map f).a n =
    (eqToHom (ho x)).a n + ((G.map f).a n + (eqToHom (ho y).symm).a n)
  simp only [coord_eqToHom, add_zero, zero_add]
  exact congrArg (fun E : K ⥤ Stage n ↦ val (E.map f)) (h n)

/-- The ordinary categorical universal property of the strict limit `Lim` against every test
category `K`. -/
theorem existsUnique_lift (F : ∀ n, K ⥤ Stage n) (hF : ∀ n, F (n + 1) ⋙ bond n = F n) :
    ∃! G : K ⥤ Lim, ∀ n, G ⋙ atStage n = F n :=
  ⟨liftTower F hF, liftTower_eval F hF, fun G hG ↦
    joint G _ (fun n ↦ (hG n).trans (liftTower_eval F hF n).symm)⟩

end UniversalProperty

/-- In the nerve of a groupoid, two vertices lie in the same connected component of `SSet.π₀` if
and only if there is a morphism between them. -/
theorem nerve_component_iff {G : Type} [Groupoid.{0} G] (x y : G) :
    SSet.π₀.mk (X := nerve G) (nerveEquiv.symm x) = SSet.π₀.mk (nerveEquiv.symm y) ↔
      Nonempty (x ⟶ y) := by
  constructor
  · intro he
    let det : SSet.π₀ (nerve G) → Prop := SSet.π₀.lift
      (fun v ↦ Nonempty (x ⟶ nerveEquiv v)) fun {v w} e ↦ by
        apply propext
        constructor
        · rintro ⟨f⟩; exact ⟨f ≫ nerve.homEquiv e⟩
        · rintro ⟨f⟩; exact ⟨f ≫ Groupoid.inv (nerve.homEquiv e)⟩
    have hx : det (.mk (nerveEquiv.symm x)) := ⟨𝟙 x⟩
    rw [he] at hx
    exact hx
  · rintro ⟨f⟩
    exact SSet.π₀.sound (nerve.edgeMk f)

/-- Every stage nerve `nerve (Stage n)` is connected. -/
theorem stage_connected (n : ℕ) : Subsingleton (SSet.π₀ (nerve (Stage n))) := by
  constructor
  intro x y
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective y
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective w
  exact (nerve_component_iff a b).mpr ⟨arr 0⟩

/-- The ordinary inverse limit of the sets of connected components `SSet.π₀ (nerve (Stage n))`. -/
abbrev ComponentsLimit :=
  {t : ∀ n, SSet.π₀ (nerve (Stage n)) //
    ∀ n, SSet.mapπ₀ (nerveMap (bond n)) (t (n + 1)) = t n}

/-- The canonical comparison map from `SSet.π₀ (nerve Lim)` to the ordinary limit of stage
components `ComponentsLimit`. -/
@[expose] def compare (u : SSet.π₀ (nerve Lim)) : ComponentsLimit :=
  ⟨fun n ↦ SSet.mapπ₀ (nerveMap (atStage n)) u,
    fun n ↦ (stage_connected n).elim _ _⟩

/-- The comparison map `SSet.π₀ (nerve Lim) → ComponentsLimit` is not injective. -/
theorem comparison_not_injective : ¬ Function.Injective compare := by
  intro h
  let x := SSet.π₀.mk (X := nerve Lim) (nerveEquiv.symm trivialPoint)
  let y := SSet.π₀.mk (X := nerve Lim) (nerveEquiv.symm alternatingPoint)
  have he : compare x = compare y :=
    Subtype.ext (funext fun n ↦ (stage_connected n).elim _ _)
  obtain ⟨a⟩ := (nerve_component_iff trivialPoint alternatingPoint).mp (h he)
  exact not_hom.false a

open scoped Simplicial in
/-- Taking nerves preserves the strict inverse limit of the tower in every simplicial degree `m`. -/
theorem simplex_existsUnique (m : ℕ) (p : ∀ n, (nerve (Stage n)) _⦋m⦌)
    (hp : ∀ n, (nerveMap (bond n)).app _ (p (n + 1)) = p n) :
    ∃! q : (nerve Lim) _⦋m⦌, ∀ n, (nerveMap (atStage n)).app _ q = p n :=
  existsUnique_lift p hp

/-- The ordinary limit of the stage component sets `ComponentsLimit` is a singleton. -/
theorem components_limit_singleton : ∃! _t : ComponentsLimit, True := by
  refine ⟨compare (SSet.π₀.mk (X := nerve Lim) (nerveEquiv.symm trivialPoint)), trivial, ?_⟩
  intro t _
  exact Subtype.ext (funext fun n ↦ (stage_connected n).elim _ _)

end HigherToposTheory.DyadicTower
