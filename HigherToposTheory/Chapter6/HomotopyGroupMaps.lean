module

public import HigherToposTheory.Chapter7.ArrowsOverEdgeFibres
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import all HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter2.OvercategoryChange
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal

/-!
# The maps induced on homotopy groups by a morphism

Let `f : x ⟶ y` be a morphism of an ∞-category `C`, let `S` be a simplicial set with a vertex `k`,
and let `x ^ S` and `y ^ S` be cotensors, given by limit cones on the constant diagrams. The
morphism `f` induces a morphism `x ^ S ⟶ y ^ S` over `f`: in the arrow ∞-category `Fun(Δ¹, C)`
there is a cone on the constant diagram at `f` whose endpoint evaluations are the two given limit
cones (`exists_arrowCone_of_endpointCones`). Its leg at `k` is a square
```
  x ^ S ⟶ y ^ S
    |        |
    x   ⟶   y
```
whose bottom side is `f`, that is, a morphism over `f` in the arrows over `f` (`ArrowsOver f`,
`arrowConeSquare`). Its class in the homotopy category of the arrows over `f` does not depend on
the choice of the cone over `f` (`homMk_arrowConeSquare_eq`): two such cones are joined by a
morphism of cones, whose evaluations at the endpoints are self-maps of final objects of slices.

Let `σ : x ^ S ⟶ t` be a `0`-truncation in the slice over `x` and let `σ' : y ^ S ⟶ t'` be a
morphism to a discrete object of the slice over `y`. If the pullbacks along `f` exist, there is
exactly one morphism `ψ : t ⟶ t'` over `f` which is compatible with the square
(`existsUnique_truncationMap`). This defines `cotensorComponentsMap`, which depends only on the
limit cones and on `σ`, `σ'` (`eq_cotensorComponentsMap`), and which preserves the base points given
by constant maps (`cotensorComponentsMap_basePoint`). For `S = Sⁿ` and `0`-truncations `σ` and
`σ'`, this is the map `πₙ(x) ⟶ f^* πₙ(y)` used in
[HTT Lemma 6.5.1.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678) (printed p. 660),
seen as a morphism over `f` (`IsInfinityTopos.exists_sphereHomotopyGroupMap`).

## Main definitions

- `arrowVertexOfEdge f`: the morphism `f` as an object of `Fun(Δ¹, C)`.
- `arrowSliceSquares f`: the family of squares over `f` given by the objects of `Fun(Δ¹, C)_{/f}`,
  natural in the morphisms of that slice (`homMk_arrowSliceSquare_naturality`).
- `arrowConeSquare`: the leg at `k` of a cone over the constant diagram at `f`, as a morphism
  `x ^ S ⟶ y ^ S` over `f`; `arrowConeSquareClass` is its class.
- `truncationMap`, `cotensorComponentsMap`: the morphism `ψ : t ⟶ t'` over `f` determined by the
  square and by `σ`, `σ'`.

## Main results

- `exists_arrowCone_of_endpointCones`: every cone over `x` and every limit cone over `y` are the
  endpoint evaluations of a cone over `f` in `Fun(Δ¹, C)`.
- `homMk_arrowConeSquare_eq`: the class of the square is independent of the cone over `f`.
- `existsUnique_truncationMap`, `eq_cotensorComponentsMap`: the morphism `ψ` exists and is unique,
  in the homotopy category of the arrows over `f`.
- `constantPoint_comp_arrowConeSquare`, `cotensorComponentsMap_basePoint`: compatibility with the
  base points.
- `IsInfinityTopos.exists_sphereHomotopyGroupMap`: the induced map on homotopy groups in an
  ∞-topos, carrying base point to base point.

We do not prove here the identity and composition laws for the induced maps, nor the comparison
of these maps with connectivity of `f` (the remaining part of HTT Lemma 6.5.1.9).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint curry_arrowEndpoint IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Cones over an arrow with given endpoint evaluations -/

section ArrowCones

open Chapter5.ArrowLimits

variable {K C : SSet.{u}} [C.Quasicategory]

/-- **Morphisms of cones over an arrow.** Let `p : K ⟶ Fun(Δ¹, C)` be a diagram of arrows, let `c₀`
be a cone on its source diagram and `c₁` a limit cone on its target diagram. There is a cone `q`
on `p` in `Fun(Δ¹, C)` whose source and target evaluations are exactly `c₀` and `c₁`. Its cone
point is a morphism from the cone point of `c₀` to that of `c₁`, compatible with the legs. -/
theorem exists_arrowCone_of_endpointCones (p : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (h₀ : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c₀ = p ≫ arrowEndpoint C 0)
    (h₁ : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c₁ = p ≫ arrowEndpoint C 1)
    (hc₁ : IsLimitDiagram c₁) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = p ∧ q ≫ arrowEndpoint C 0 = c₀ ∧
        q ≫ arrowEndpoint C 1 = c₁ := by
  change sJoinInr (Δ[0] : SSet.{u}) K ≫ c₀ = _ at h₀
  change sJoinInr (Δ[0] : SSet.{u}) K ≫ c₁ = _ at h₁
  change ∃ q : sJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
    sJoinInr (Δ[0] : SSet.{u}) K ≫ q = p ∧ q ≫ arrowEndpoint C 0 = c₀ ∧
      q ≫ arrowEndpoint C 1 = c₁
  let d : coneCylBase K ⟶ C :=
    pushout.desc (MonoidalClosed.uncurry p) c₁ (by
      rw [← curry_arrowEndpoint, MonoidalClosed.curry_uncurry, h₁])
  have hd_inr : pushout.inr (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ d = c₁ :=
    pushout.inr_desc _ _ _
  have hd_inl : pushout.inl (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ d =
      MonoidalClosed.uncurry p :=
    pushout.inl_desc _ _ _
  have hd_zero : (leftCylinderEndpoint 0 K ≫ pushout.inl (leftCylinderEndpoint 1 K)
      (sJoinInr (Δ[0] : SSet.{u}) K)) ≫ d = p ≫ arrowEndpoint C 0 := by
    rw [Category.assoc, hd_inl, ← curry_arrowEndpoint, MonoidalClosed.curry_uncurry]
  have hπ := trivialKanFibrations_coneCylBase_restrict_zero d
    (isLimitDiagram_of_eq hd_inr.symm hc₁)
  let π : simplicialOvercategory d ⟶ simplicialOvercategory (p ≫ arrowEndpoint C 0) :=
    simplicialOvercategoryRestrict (p := d) (r := p ≫ arrowEndpoint C 0)
      (leftCylinderEndpoint 0 K ≫ pushout.inl (leftCylinderEndpoint 1 K)
        (sJoinInr (Δ[0] : SSet.{u}) K)) hd_zero
  have hπ_triv : trivialKanFibrations π :=
    trivialKanFibrations_simplicialOvercategoryRestrict_of_eq _ hd_zero hπ
  let v₀ : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (p ≫ arrowEndpoint C 0) :=
    (sOverEquiv (p ≫ arrowEndpoint C 0) (Δ[0] : SSet.{u})).symm ⟨c₀, h₀⟩
  have hsq : CommSq (initial.to (simplicialOvercategory d)) (initial.to (Δ[0] : SSet.{u})) π v₀ :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have hLift : HasLiftingProperty (initial.to (Δ[0] : SSet.{u})) π := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hπ_triv
    exact hπ_triv _ inferInstance
  obtain ⟨⟨l⟩⟩ := hLift.sq_hasLift hsq
  let H' := sOverEquiv d (Δ[0] : SSet.{u}) l.l
  let q : sJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    MonoidalClosed.curry ((intervalProdConeIso K).inv ≫ H'.val)
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [← MonoidalClosed.curry_uncurry (sJoinInr (Δ[0] : SSet.{u}) K ≫ q),
      ← MonoidalClosed.curry_uncurry p]
    congr 1
    dsimp only [q]
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    have h2 := congrArg (pushout.inl (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ ·)
      (intervalProdConeIso_hom_inr_comp K)
    rw [pushout.inl_desc] at h2
    rw [← h2, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, H'.property, hd_inl]
  · dsimp only [q]
    rw [curry_arrowEndpoint, ← intervalProdConeIso_hom_leftEndpoint_zero, Category.assoc,
      Iso.hom_inv_id_assoc]
    have hf := congrArg (fun f ↦ (sOverEquiv (p ≫ arrowEndpoint C 0) (Δ[0] : SSet.{u}) f).val)
      l.fac_right
    rwa [sOverEquiv_restrict, Equiv.apply_symm_apply] at hf
  · dsimp only [q]
    rw [curry_arrowEndpoint]
    have h2 := congrArg (pushout.inr (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ ·)
      (intervalProdConeIso_hom_inr_comp K)
    rw [pushout.inr_desc] at h2
    rw [← h2, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, H'.property, hd_inr]

end ArrowCones

/-! ### Arrows over an edge from the slice of the arrow ∞-category -/

section Squares

variable {C : SSet.{u}}

/-- The edge `f : x ⟶ y`, as a vertex of the arrow simplicial set `Fun(Δ¹, C)`. -/
def arrowVertexOfEdge {x y : C _⦋0⦌} (f : Edge x y) : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.yonedaEquiv.symm f.edge))

variable {x y : C _⦋0⦌} (f : Edge x y)

/-- The constant map at the vertex `f` of `Fun(Δ¹, C)`, uncurried, is `f` on the interval. -/
theorem uncurry_const_arrowVertexOfEdge (T : SSet.{u}) :
    uncurry (SSet.const (arrowVertexOfEdge f) : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) =
      fst (Δ[1] : SSet.{u}) T ≫ SSet.yonedaEquiv.symm f.edge := by
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from T), ← SSet.yonedaEquiv_symm_zero,
    arrowVertexOfEdge, Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry,
    whiskerLeft_fst_assoc]

private theorem edge_app_obj₀ {a b : C _⦋0⦌} (e : Edge a b) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a ∧
      (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := by
  constructor
  · have h := e.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  · have h := e.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'

/-- The source of the arrow `f` is `x`. -/
theorem arrowEndpoint_zero_app_arrowVertexOfEdge :
    (arrowEndpoint C 0).app (op ⦋0⦌) (arrowVertexOfEdge f) = x := by
  have h : SSet.const (arrowVertexOfEdge f) ≫ arrowEndpoint C 0 =
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) := by
    rw [← curry_uncurry (SSet.const (arrowVertexOfEdge f)), curry_arrowEndpoint,
      uncurry_const_arrowVertexOfEdge, leftCylinderEndpoint, lift_fst_assoc, SSet.const_comp,
      (edge_app_obj₀ f).1]
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'

/-- The target of the arrow `f` is `y`. -/
theorem arrowEndpoint_one_app_arrowVertexOfEdge :
    (arrowEndpoint C 1).app (op ⦋0⦌) (arrowVertexOfEdge f) = y := by
  have h : SSet.const (arrowVertexOfEdge f) ≫ arrowEndpoint C 1 =
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) := by
    rw [← curry_uncurry (SSet.const (arrowVertexOfEdge f)), curry_arrowEndpoint,
      uncurry_const_arrowVertexOfEdge, leftCylinderEndpoint, lift_fst_assoc, SSet.const_comp,
      (edge_app_obj₀ f).2]
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'

end Squares

/-! ### Naturality of the arrow underlying an object of a slice -/

section OvercategoryArrow

variable {C E T : SSet.{u}}

/-- The arrow underlying a family of objects of the slice over `z`, uncurried, through the
comparison of the fat join with the join. -/
theorem uncurry_overcategoryArrow (p : (Δ[0] : SSet.{u}) ⟶ C)
    (g : T ⟶ simplicialOvercategory p) :
    uncurry (g ≫ overcategoryArrow p) =
      lift (lift (snd (Δ[1] : SSet.{u}) T) (stdSimplex.isTerminalObj₀.from _))
        (fst (Δ[1] : SSet.{u}) T) ≫ fatJoinCylinderComparison T Δ[0] ≫
          (simplicialOvercategoryHomEquiv p T g).val := by
  have h := fatOvercategoryFixedTargetIso_hom_fst p (g ≫ fatOvercategoryComparison p)
  rw [fatOvercategoryHomEquiv_comparison, fatJoinCylinder_comparison_assoc] at h
  refine Eq.trans ?_ h
  simp only [overcategoryArrow, overcategoryToFixedTargetArrowFiber, Category.assoc]

/-- **Naturality of the underlying arrow.** A map `G : C ⟶ E` carries the arrow underlying an object
of the slice over `v` to the arrow underlying its image in the slice over `G v`. -/
theorem overcategoryArrow_comp_ihom_map (G : C ⟶ E) (v : C _⦋0⦌) {w : E _⦋0⦌}
    (hv : G.app (op ⦋0⦌) v = w) :
    overcategoryArrow (SSet.const v) ≫ (ihom (Δ[1] : SSet.{u})).map G =
      sliceMapOfEq G v hv ≫ overcategoryArrow (SSet.const w) := by
  apply uncurry_injective
  have h₁ := uncurry_overcategoryArrow (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C) (𝟙 _)
  rw [Category.id_comp] at h₁
  rw [uncurry_natural_right, h₁, uncurry_overcategoryArrow, sliceMapOfEq,
    ← Category.id_comp (simplicialOvercategoryChange _ _ _ _),
    simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  simp only [Category.assoc]

end OvercategoryArrow

/-! ### Objects over an arrow give morphisms over the arrow -/

section ArrowSliceSquares

variable {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y)

/-- The slice of the arrow ∞-category `Fun(Δ¹, C)` over the vertex `f`. An object is a square
whose bottom side is `f`, seen as a morphism of arrows to `f`. -/
abbrev ArrowSlice : SSet.{u} :=
  simplicialOvercategory (SSet.const (arrowVertexOfEdge f) :
    (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)

/-- The evaluation of the slice over `f` at the source: a square over `f` goes to its left side. -/
abbrev arrowSliceSource :
    ArrowSlice f ⟶ simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
  sliceMapOfEq (arrowEndpoint C 0) _ (arrowEndpoint_zero_app_arrowVertexOfEdge f)

/-- The evaluation of the slice over `f` at the target: a square over `f` goes to its right side. -/
abbrev arrowSliceTarget :
    ArrowSlice f ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) :=
  sliceMapOfEq (arrowEndpoint C 1) _ (arrowEndpoint_one_app_arrowVertexOfEdge f)

private theorem overcategoryArrow_arrowEndpoint_one {D : SSet.{u}} (z : D _⦋0⦌) :
    overcategoryArrow (SSet.const z : (Δ[0] : SSet.{u}) ⟶ D) ≫ arrowEndpoint D 1 =
      SSet.const z := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]

/-- The squares of the objects of the slice over `f`, uncurried and rearranged: the first factor is
the direction of the left and right sides, the last factor the direction of `f`. -/
def arrowSliceSquaresMap : (Δ[1] : SSet.{u}) ⊗ (ArrowSlice f ⊗ Δ[1]) ⟶ C :=
  lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) ≫
    uncurry (uncurry (overcategoryArrow (SSet.const (arrowVertexOfEdge f))))

private theorem curry_arrowSliceSquaresMap_arrowEndpoint_one :
    curry (arrowSliceSquaresMap f) ≫ arrowEndpoint C 1 =
      snd (ArrowSlice f) (Δ[1] : SSet.{u}) ≫ SSet.yonedaEquiv.symm f.edge := by
  have h : leftCylinderEndpoint 1 (ArrowSlice f ⊗ Δ[1]) ≫
      lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) =
        (β_ (ArrowSlice f) (Δ[1] : SSet.{u})).hom ≫
          ((Δ[1] : SSet.{u}) ◁ leftCylinderEndpoint 1 (ArrowSlice f)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  rw [curry_arrowEndpoint, arrowSliceSquaresMap, reassoc_of% h, ← uncurry_natural_left,
    ← curry_arrowEndpoint, curry_uncurry, overcategoryArrow_arrowEndpoint_one,
    uncurry_const_arrowVertexOfEdge, braiding_hom_fst_assoc]

/-- **The squares over `f`.** Every object of the slice of `Fun(Δ¹, C)` over `f` is a square whose
bottom side is `f`, that is, a morphism over `f` from its left side to its right side. This is the
corresponding map `Fun(Δ¹, C)_{/f} × Δ¹ ⟶ ArrowsOver f`. -/
def arrowSliceSquares : ArrowSlice f ⊗ Δ[1] ⟶ ArrowsOver f :=
  pullback.lift (curry (arrowSliceSquaresMap f)) (snd _ _)
    (curry_arrowSliceSquaresMap_arrowEndpoint_one f)

/-- At the source, the squares over `f` restrict to the left sides. -/
theorem lift_zero_arrowSliceSquares :
    lift (𝟙 (ArrowSlice f)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ arrowSliceSquares f =
      arrowSliceSource f ≫ ArrowsOver.ofSource f := by
  apply pullback.hom_ext
  · rw [Category.assoc, arrowSliceSquares, pullback.lift_fst, Category.assoc,
      ArrowsOver.ofSource_toArrow, ← overcategoryArrow_comp_ihom_map, ← curry_natural_left,
      curry_eq_iff, uncurry_natural_right, arrowSliceSquaresMap]
    have h : ((Δ[1] : SSet.{u}) ◁ lift (𝟙 (ArrowSlice f))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
          lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) =
        leftCylinderEndpoint 0 ((Δ[1] : SSet.{u}) ⊗ ArrowSlice f) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
    rw [reassoc_of% h, ← curry_arrowEndpoint, curry_uncurry]
  · rw [Category.assoc, arrowSliceSquares, pullback.lift_snd, lift_snd, Category.assoc,
      ArrowsOver.ofSource_toInterval, SSet.comp_const]

/-- At the target, the squares over `f` restrict to the right sides. -/
theorem lift_one_arrowSliceSquares :
    lift (𝟙 (ArrowSlice f)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ arrowSliceSquares f =
      arrowSliceTarget f ≫ ArrowsOver.ofTarget f := by
  apply pullback.hom_ext
  · rw [Category.assoc, arrowSliceSquares, pullback.lift_fst, Category.assoc,
      ArrowsOver.ofTarget_toArrow, ← overcategoryArrow_comp_ihom_map, ← curry_natural_left,
      curry_eq_iff, uncurry_natural_right, arrowSliceSquaresMap]
    have h : ((Δ[1] : SSet.{u}) ◁ lift (𝟙 (ArrowSlice f))
        (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫
          lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) =
        leftCylinderEndpoint 1 ((Δ[1] : SSet.{u}) ⊗ ArrowSlice f) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
    rw [reassoc_of% h, ← curry_arrowEndpoint, curry_uncurry]
  · rw [Category.assoc, arrowSliceSquares, pullback.lift_snd, lift_snd, Category.assoc,
      ArrowsOver.ofTarget_toInterval, SSet.comp_const]

end ArrowSliceSquares

section ArrowSliceSquare

variable {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y)

private theorem lift_const_eq_zero {T : SSet.{u}} (v : T _⦋0⦌) :
    stdSimplex.δ 1 ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) =
      (SSet.const v : (Δ[0] : SSet.{u}) ⟶ T) ≫
        lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const]

private theorem lift_const_eq_one {T : SSet.{u}} (v : T _⦋0⦌) :
    stdSimplex.δ 0 ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) =
      (SSet.const v : (Δ[0] : SSet.{u}) ⟶ T) ≫
        lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const]

/-- **The square of an object over `f`.** An object `v` of the slice of `Fun(Δ¹, C)` over `f` is a
square with bottom side `f`. This is the square as a morphism over `f`, from its left side to its
right side. -/
def arrowSliceSquare (v : (ArrowSlice f) _⦋0⦌) :
    Edge ((ArrowsOver.ofSource f).app (op ⦋0⦌) ((arrowSliceSource f).app (op ⦋0⦌) v))
      ((ArrowsOver.ofTarget f).app (op ⦋0⦌) ((arrowSliceTarget f).app (op ⦋0⦌) v)) :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ arrowSliceSquares f))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, lift_const_eq_zero,
        Category.assoc, lift_zero_arrowSliceSquares, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, lift_const_eq_one,
        Category.assoc, lift_one_arrowSliceSquares, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl)

theorem yonedaEquiv_symm_arrowSliceSquare (v : (ArrowSlice f) _⦋0⦌) :
    SSet.yonedaEquiv.symm (arrowSliceSquare f v).edge =
      lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ arrowSliceSquares f :=
  Equiv.symm_apply_apply _ _

/-- **Naturality of the squares over `f`.** A morphism `e : v ⟶ w` of the slice over `f` gives a
commutative square in the homotopy category of the arrows over `f`: its left side composed with the
square of `w` is the square of `v` composed with its right side. -/
theorem homMk_arrowSliceSquare_naturality [C.Quasicategory] {v w : (ArrowSlice f) _⦋0⦌}
    (e : Edge v w) :
    homMk ((e.map (arrowSliceSource f)).map (ArrowsOver.ofSource f)) ≫
        homMk (arrowSliceSquare f w) =
      homMk (arrowSliceSquare f v) ≫
        homMk ((e.map (arrowSliceTarget f)).map (ArrowsOver.ofTarget f)) := by
  let E : (Δ[1] : SSet.{u}) ⟶ ArrowSlice f := SSet.yonedaEquiv.symm e.edge
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ArrowsOver f := lift (snd _ _ ≫ E) (fst _ _) ≫
    arrowSliceSquares f
  have hE := edge_app_obj₀ e
  have hmap {D : SSet.{u}} {A : ArrowSlice f ⟶ D} {B : D ⟶ ArrowsOver f}
      {a b : ArrowSlice f _⦋0⦌} (e : Edge a b) :
      SSet.yonedaEquiv.symm ((e.map A).map B).edge = SSet.yonedaEquiv.symm e.edge ≫ A ≫ B := by
    rw [← Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    rfl
  refine (homMk_comp_eq_of_square (s := s) ?_ ?_ ?_ ?_).symm
  · rw [yonedaEquiv_symm_arrowSliceSquare, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, Category.assoc, lift_snd_assoc, E]
      rw [SSet.const_comp, hE.1]
    · simp
  · rw [hmap, ← lift_zero_arrowSliceSquares, ← Category.assoc, ← Category.assoc]
    congr 1
  · rw [hmap, ← lift_one_arrowSliceSquares, ← Category.assoc, ← Category.assoc]
    congr 1
  · rw [yonedaEquiv_symm_arrowSliceSquare, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, Category.assoc, lift_snd_assoc, E]
      rw [SSet.const_comp, hE.2]
    · simp

end ArrowSliceSquare

/-! ### The square of a cone over an arrow -/

section ConeSquare

variable {C E S : SSet.{u}}

/-- A map of simplicial sets carries the evaluation of a cone at a vertex to the evaluation of the
image cone. -/
theorem sliceMapOfEq_cotensorEvaluation (G : C ⟶ E) {v : C _⦋0⦌} {w : E _⦋0⦌}
    (hv : G.app (op ⦋0⦌) v = w) (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const v)
    (hq' : simplicialJoinInr _ _ ≫ q ≫ G = SSet.const w) (k : S _⦋0⦌) :
    (sliceMapOfEq G v hv).app (op ⦋0⦌) (cotensorEvaluation q hq k) =
      cotensorEvaluation (q ≫ G) hq' k := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp, sliceMapOfEq,
    simplicialOvercategoryHomEquiv_change, ← simplicialOvercategoryVertexEquiv_apply_val,
    cotensorEvaluation, cotensorEvaluation, coneSliceVertex, coneSliceVertex,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.assoc]

variable {x y : C _⦋0⦌} (f : Edge x y) {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶
  (ihom (Δ[1] : SSet.{u})).obj C}

theorem inr_comp_arrowEndpoint_zero
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (arrowVertexOfEdge f)) :
    simplicialJoinInr _ _ ≫ q ≫ arrowEndpoint C 0 = SSet.const x := by
  rw [← Category.assoc, hq, SSet.const_comp, arrowEndpoint_zero_app_arrowVertexOfEdge]

theorem inr_comp_arrowEndpoint_one
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (arrowVertexOfEdge f)) :
    simplicialJoinInr _ _ ≫ q ≫ arrowEndpoint C 1 = SSet.const y := by
  rw [← Category.assoc, hq, SSet.const_comp, arrowEndpoint_one_app_arrowVertexOfEdge]

/-- **The square of a cone over `f`.** Let `q` be a cone in `Fun(Δ¹, C)` on the constant diagram at
`f : x ⟶ y` of shape `S`, for example the cotensor `f ^ S`, with source and target evaluations `c₀`
and `c₁`, and let `k` be a vertex of `S`. The leg of `q` at `k` is a square
```
  x ^ S ⟶ y ^ S
    |        |
    x   ⟶   y
```
with bottom side `f`. This is the square as a morphism over `f`, from the evaluation of `c₀` at `k`
to the evaluation of `c₁` at `k`. -/
def arrowConeSquare (hq : simplicialJoinInr _ _ ≫ q = SSet.const (arrowVertexOfEdge f))
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (h₀ : q ≫ arrowEndpoint C 0 = c₀) (h₁ : q ≫ arrowEndpoint C 1 = c₁) (k : S _⦋0⦌) :
    Edge ((ArrowsOver.ofSource f).app (op ⦋0⦌) (cotensorEvaluation c₀ hc₀ k))
      ((ArrowsOver.ofTarget f).app (op ⦋0⦌) (cotensorEvaluation c₁ hc₁ k)) :=
  (arrowSliceSquare f (cotensorEvaluation q hq k)).ofEq
    (by subst h₀; exact congrArg _ (sliceMapOfEq_cotensorEvaluation _ _ q hq _ k))
    (by subst h₁; exact congrArg _ (sliceMapOfEq_cotensorEvaluation _ _ q hq _ k))

theorem arrowConeSquare_edge (hq : simplicialJoinInr _ _ ≫ q = SSet.const (arrowVertexOfEdge f))
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (h₀ : q ≫ arrowEndpoint C 0 = c₀) (h₁ : q ≫ arrowEndpoint C 1 = c₁) (k : S _⦋0⦌) :
    (arrowConeSquare f hq hc₀ hc₁ h₀ h₁ k).edge =
      (arrowSliceSquare f (cotensorEvaluation q hq k)).edge := by
  rw [arrowConeSquare]
  rfl

end ConeSquare

/-! ### The induced morphism of truncations -/

section TruncationMap

variable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} {f : Edge x y}

/-- Truncated objects of the slices are stable under pullback along `f`. -/
theorem isTruncatedObject_slicePullback_functor
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge)) {n : ℤ}
    {t : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (ht : IsTruncatedObject n t) : IsTruncatedObject n (P.functor.app (op ⦋0⦌) t) := by
  rw [← overcategoryVertex_overVertexEdgeStruct y t,
    ← isTruncatedMorphism_iff_isTruncatedObject_overcategory] at ht
  rw [← overcategoryVertex_overVertexEdgeStruct x (P.functor.app (op ⦋0⦌) t),
    ← isTruncatedMorphism_iff_isTruncatedObject_overcategory]
  exact isTruncatedMorphism_left_of_isPullbackSquare (P.isPullbackSquare_objectSquare t)
    ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor t, (P.objectSquare_zero t).symm,
      (P.objectSquare_one t).symm, P.yonedaEquiv_symm_overVertexEdgeStruct t⟩ ht

/-- **The morphism of truncations over `f`.** Suppose that the pullbacks along `f` exist. Let
`σ : u ⟶ t` be a `0`-truncation in the slice over `x`, let `σ' : v ⟶ t'` be a morphism to a
discrete object of the slice over `y`, and let `Q : u ⟶ v` be a morphism over `f`. There is exactly
one morphism `ψ : t ⟶ t'` over `f` with `ψ ∘ σ = σ' ∘ Q`, in the homotopy category of the arrows
over `f`. -/
theorem existsUnique_truncationMap (hC : IsCartesianFibration (arrowEndpoint C 1))
    {u t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ : Edge u t} {σ' : Edge v t'}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (ht' : IsTruncatedObject 0 t')
    (Q : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) v)) :
    ∃! ψ : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) t) ⟶
        HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) t'),
      homotopyCategoryMap (ArrowsOver.ofSource f) (homMk σ) ≫ ψ =
        Q ≫ homotopyCategoryMap (ArrowsOver.ofTarget f) (homMk σ') := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨P⟩ := nonempty_slicePullback hC f
  have hB (w : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
      Function.Bijective fun χ : HomotopyCategory.mk w ⟶
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) t') ↦
          homotopyCategoryMap (ArrowsOver.ofSource f) χ ≫ homMk (P.overEdge t') :=
    (ArrowsOver.bijective_comp (P.overEdge t') (P.isCartesianEdge_overEdge t')
      (ArrowsOver.ofSource_app_toInterval _ _ _)).comp (ArrowsOver.bijective_map_ofSource w _)
  obtain ⟨χ, hχ⟩ := (hB _).2 (Q ≫ homotopyCategoryMap (ArrowsOver.ofTarget f) (homMk σ'))
  have hbij := ((isLocalizationMorphism_zero_iff_bijective _).1 hσ).2 _
    (isTruncatedObject_slicePullback_functor P ht')
  obtain ⟨χ', rfl⟩ := hbij.2 χ
  refine ⟨homotopyCategoryMap (ArrowsOver.ofSource f) χ' ≫ homMk (P.overEdge t'), ?_,
    fun ψ hψ ↦ ?_⟩
  · refine Eq.trans ?_ hχ
    dsimp only
    rw [homotopyCategoryMap_comp, Category.assoc]
  · obtain ⟨χ'', rfl⟩ := (hB _).2 ψ
    refine congrArg (fun χ ↦ homotopyCategoryMap _ χ ≫ _) (hbij.1 ((hB _).1 (Eq.trans ?_ hχ.symm)))
    refine Eq.trans ?_ hψ
    dsimp only
    rw [homotopyCategoryMap_comp, Category.assoc]

/-- The morphism `ψ : t ⟶ t'` over `f` of `existsUnique_truncationMap`. -/
def truncationMap (hC : IsCartesianFibration (arrowEndpoint C 1))
    {u t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ : Edge u t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (σ' : Edge v t') (ht' : IsTruncatedObject 0 t')
    (Q : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) v)) :
    HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) t) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) t') :=
  (existsUnique_truncationMap (σ' := σ') hC hσ ht' Q).choose

/-- The defining property of `truncationMap`. -/
theorem truncationMap_comp (hC : IsCartesianFibration (arrowEndpoint C 1))
    {u t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ : Edge u t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (σ' : Edge v t') (ht' : IsTruncatedObject 0 t')
    (Q : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) v)) :
    homotopyCategoryMap (ArrowsOver.ofSource f) (homMk σ) ≫ truncationMap hC hσ σ' ht' Q =
      Q ≫ homotopyCategoryMap (ArrowsOver.ofTarget f) (homMk σ') :=
  (existsUnique_truncationMap (σ' := σ') hC hσ ht' Q).choose_spec.1

/-- `truncationMap` is the only morphism with its defining property. -/
theorem eq_truncationMap (hC : IsCartesianFibration (arrowEndpoint C 1))
    {u t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ : Edge u t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (σ' : Edge v t') (ht' : IsTruncatedObject 0 t')
    (Q : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) v))
    {ψ : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) t) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) t')}
    (hψ : homotopyCategoryMap (ArrowsOver.ofSource f) (homMk σ) ≫ ψ =
      Q ≫ homotopyCategoryMap (ArrowsOver.ofTarget f) (homMk σ')) :
    ψ = truncationMap hC hσ σ' ht' Q :=
  (existsUnique_truncationMap (σ' := σ') hC hσ ht' Q).choose_spec.2 ψ hψ

end TruncationMap

/-! ### Independence of the cone over the arrow -/

section Independence

private theorem homMk_ofEq {X : SSet.{u}} {a b a' b' : X _⦋0⦌} (e : Edge a b) (ha : a = a')
    (hb : b = b') : homMk (e.ofEq ha hb) =
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk hb) := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem comp_eqToHom_eq {𝒞 : Type*} [Category 𝒞] {A₁ A₂ A B₁ B₂ B : 𝒞} (L : A₁ ⟶ A₂)
    (R : B₁ ⟶ B₂) (s₁ : A₁ ⟶ B₁) (s₂ : A₂ ⟶ B₂) (h : L ≫ s₂ = s₁ ≫ R) (a₁ : A₁ = A)
    (a₂ : A₂ = A) (b₁ : B₁ = B) (b₂ : B₂ = B)
    (hL : eqToHom a₁.symm ≫ L ≫ eqToHom a₂ = 𝟙 A) (hR : eqToHom b₁.symm ≫ R ≫ eqToHom b₂ = 𝟙 B) :
    eqToHom a₁.symm ≫ s₁ ≫ eqToHom b₁ = eqToHom a₂.symm ≫ s₂ ≫ eqToHom b₂ := by
  subst a₁ a₂ b₁ b₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hL hR ⊢
  subst hL hR
  simpa using h.symm

private theorem homMk_ofEq_self {X : SSet.{u}} {a a' : X _⦋0⦌} {e : Edge a a}
    (he : homMk e = 𝟙 _) (h : a = a') : homMk (e.ofEq h h) = 𝟙 _ := by
  subst h
  exact he

private theorem homMk_ofEq_eq_id_of_isFinal {X : SSet.{u}} [X.Quasicategory] {a b o : X _⦋0⦌}
    (ho : IsFinal X o) (e : Edge a b) (ha : a = o) (hb : b = o) : homMk (e.ofEq ha hb) = 𝟙 _ := by
  obtain ⟨T⟩ := nonempty_isTerminal_of_isFinal ho
  exact T.hom_ext _ _

variable {C S : SSet.{u}}

/-- Change of the ambient simplicial set carries a cone to its image. -/
private theorem simplicialOvercategoryChange_coneSliceVertex {E : SSet.{u}} (G : C ⟶ E)
    {p : S ⟶ C} {r : S ⟶ E} (h : 𝟙 S ≫ p ≫ G = r)
    (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C) (hq : simplicialJoinInr _ _ ≫ q = p)
    (hq' : simplicialJoinInr _ _ ≫ q ≫ G = r) :
    (simplicialOvercategoryChange p (𝟙 S) G h).app (op ⦋0⦌) (coneSliceVertex q hq) =
      coneSliceVertex (q ≫ G) hq' := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_change, ← simplicialOvercategoryVertexEquiv_apply_val,
    coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Change of the ambient simplicial set commutes with restriction along a vertex. -/
private theorem simplicialOvercategoryChange_comp_constantSliceRestrict {E : SSet.{u}}
    (G : C ⟶ E) (v : C _⦋0⦌) {w : E _⦋0⦌} (hv : G.app (op ⦋0⦌) v = w) (k : S _⦋0⦌) :
    simplicialOvercategoryChange (SSet.const v : S ⟶ C) (𝟙 S) G
        (by rw [Category.id_comp, SSet.const_comp, hv]) ≫
      constantSliceRestrict w (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S) =
    constantSliceRestrict v (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S) ≫ sliceMapOfEq G v hv := by
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  have e₁ := simplicialOvercategoryHomEquiv_change (SSet.const v : S ⟶ C) (𝟙 S) G
    (by rw [Category.id_comp, SSet.const_comp, hv]) (𝟙 _)
  have e₂ := simplicialOvercategoryHomEquiv_restrict (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S)
    (SSet.comp_const (SSet.const k) v)
    (𝟙 (simplicialOvercategory (SSet.const v : S ⟶ C)))
  rw [Category.id_comp] at e₁ e₂
  rw [constantSliceRestrict, constantSliceRestrict, sliceMapOfEq,
    simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_change, e₁, e₂]
  simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
    Category.comp_id]

variable [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)

/-- **The square does not depend on the cone over `f`.** Let `c₀` and `c₁` be limit cones for the
cotensors `x ^ S` and `y ^ S`. Any two cones `q₁` and `q₂` over `f` in `Fun(Δ¹, C)` with source
evaluation `c₀` and target evaluation `c₁` give the same square `x ^ S ⟶ y ^ S` over `f`, in the
homotopy category of the arrows over `f`. -/
theorem homMk_arrowConeSquare_eq
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const (arrowVertexOfEdge f))
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const (arrowVertexOfEdge f))
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (h₁₀ : q₁ ≫ arrowEndpoint C 0 = c₀) (h₁₁ : q₁ ≫ arrowEndpoint C 1 = c₁)
    (h₂₀ : q₂ ≫ arrowEndpoint C 0 = c₀) (h₂₁ : q₂ ≫ arrowEndpoint C 1 = c₁)
    (hlim₀ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁) (k : S _⦋0⦌) :
    homMk (arrowConeSquare f hq₁ hc₀ hc₁ h₁₀ h₁₁ k) =
      homMk (arrowConeSquare f hq₂ hc₀ hc₁ h₂₀ h₂₁ k) := by
  let D := (ihom (Δ[1] : SSet.{u})).obj C
  let vf := arrowVertexOfEdge f
  let : (simplicialOvercategory (SSet.const vf : S ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : S ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : S ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hlim₂ : IsLimitDiagram q₂ := Chapter5.ArrowLimits.isLimitDiagram_arrow_of_eval q₂
    (h₂₀ ▸ hlim₀) (h₂₁ ▸ hlim₁)
  obtain ⟨T⟩ := nonempty_isTerminal_of_isFinal (isFinal_coneSliceVertex hlim₂ hq₂)
  obtain ⟨E, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (T.from (HomotopyCategory.mk (coneSliceVertex q₁ hq₁)))
  let r := constantSliceRestrict vf (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S)
  let Ek : Edge (cotensorEvaluation q₁ hq₁ k) (cotensorEvaluation q₂ hq₂ k) :=
    (E.map r).ofEq (constantSliceRestrict_coneSliceVertex _ hq₁)
      (constantSliceRestrict_coneSliceVertex _ hq₂)
  have hnat := homMk_arrowSliceSquare_naturality f Ek
  -- The squares are the transported squares of the objects `Ek` connects.
  have hs (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ D)
      (hq : simplicialJoinInr _ _ ≫ q = SSet.const vf) (h₀ : q ≫ arrowEndpoint C 0 = c₀)
      (h₁ : q ≫ arrowEndpoint C 1 = c₁) :
      ∃ (a : (ArrowsOver.ofSource f).app (op ⦋0⦌)
          ((arrowSliceSource f).app (op ⦋0⦌) (cotensorEvaluation q hq k)) =
            (ArrowsOver.ofSource f).app (op ⦋0⦌) (cotensorEvaluation c₀ hc₀ k))
        (b : (ArrowsOver.ofTarget f).app (op ⦋0⦌)
          ((arrowSliceTarget f).app (op ⦋0⦌) (cotensorEvaluation q hq k)) =
            (ArrowsOver.ofTarget f).app (op ⦋0⦌) (cotensorEvaluation c₁ hc₁ k)),
        homMk (arrowConeSquare f hq hc₀ hc₁ h₀ h₁ k) =
          eqToHom (congrArg HomotopyCategory.mk a.symm) ≫
            homMk (arrowSliceSquare f (cotensorEvaluation q hq k)) ≫
              eqToHom (congrArg HomotopyCategory.mk b) :=
    by
      have a : (ArrowsOver.ofSource f).app (op ⦋0⦌)
          ((arrowSliceSource f).app (op ⦋0⦌) (cotensorEvaluation q hq k)) =
            (ArrowsOver.ofSource f).app (op ⦋0⦌) (cotensorEvaluation c₀ hc₀ k) := by
        subst h₀; exact congrArg _ (sliceMapOfEq_cotensorEvaluation _ _ q hq _ k)
      have b : (ArrowsOver.ofTarget f).app (op ⦋0⦌)
          ((arrowSliceTarget f).app (op ⦋0⦌) (cotensorEvaluation q hq k)) =
            (ArrowsOver.ofTarget f).app (op ⦋0⦌) (cotensorEvaluation c₁ hc₁ k) := by
        subst h₁; exact congrArg _ (sliceMapOfEq_cotensorEvaluation _ _ q hq _ k)
      exact ⟨a, b, homMk_ofEq (arrowSliceSquare f _) a b⟩
  obtain ⟨a₁, b₁, e₁⟩ := hs q₁ hq₁ h₁₀ h₁₁
  obtain ⟨a₂, b₂, e₂⟩ := hs q₂ hq₂ h₂₀ h₂₁
  rw [e₁, e₂]
  refine comp_eqToHom_eq _ _ _ _ hnat (congrArg HomotopyCategory.mk a₁)
    (congrArg HomotopyCategory.mk a₂) (congrArg HomotopyCategory.mk b₁)
    (congrArg HomotopyCategory.mk b₂) ?_ ?_
  · -- The left side comes from a self-map of the final object `c₀` of the slice.
    let G := simplicialOvercategoryChange (SSet.const vf : S ⟶ D) (𝟙 S) (arrowEndpoint C 0)
      (by rw [Category.id_comp, SSet.const_comp, arrowEndpoint_zero_app_arrowVertexOfEdge])
    have hG (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ D)
        (hq : simplicialJoinInr _ _ ≫ q = SSet.const vf) (h₀ : q ≫ arrowEndpoint C 0 = c₀) :
        G.app (op ⦋0⦌) (coneSliceVertex q hq) = coneSliceVertex c₀ hc₀ := by
      subst h₀
      exact simplicialOvercategoryChange_coneSliceVertex _ _ _ _ _
    have h₁ := homMk_ofEq_eq_id_of_isFinal (isFinal_coneSliceVertex hlim₀ hc₀) (E.map G)
      (hG q₁ hq₁ h₁₀) (hG q₂ hq₂ h₂₀)
    have hc := simplicialOvercategoryChange_comp_constantSliceRestrict (S := S)
      (arrowEndpoint C 0) vf (arrowEndpoint_zero_app_arrowVertexOfEdge f) k
    have hR := constantSliceRestrict_coneSliceVertex (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S) hc₀
    have key : ((Ek.map (arrowSliceSource f)).map (ArrowsOver.ofSource f)).ofEq a₁ a₂ =
        ((((E.map G).ofEq (hG q₁ hq₁ h₁₀) (hG q₂ hq₂ h₂₀)).map
          (constantSliceRestrict x (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S))).map
            (ArrowsOver.ofSource f)).ofEq (congrArg _ hR) (congrArg _ hR) := by
      apply Edge.ext
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋1⦌)) E.edge
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact congrArg (fun z ↦ (ArrowsOver.ofSource f).app (op ⦋1⦌) z) h.symm
    rw [← homMk_ofEq _ a₁ a₂, key]
    refine homMk_ofEq_self ?_ _
    rw [← homotopyCategoryMap_homMk, ← homotopyCategoryMap_homMk, h₁, homotopyCategoryMap,
      homotopyCategoryMap, CategoryTheory.Functor.map_id]
    exact CategoryTheory.Functor.map_id _ _
  · -- The right side comes from a self-map of the final object `c₁` of the slice.
    let G := simplicialOvercategoryChange (SSet.const vf : S ⟶ D) (𝟙 S) (arrowEndpoint C 1)
      (by rw [Category.id_comp, SSet.const_comp, arrowEndpoint_one_app_arrowVertexOfEdge])
    have hG (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ D)
        (hq : simplicialJoinInr _ _ ≫ q = SSet.const vf) (h₁ : q ≫ arrowEndpoint C 1 = c₁) :
        G.app (op ⦋0⦌) (coneSliceVertex q hq) = coneSliceVertex c₁ hc₁ := by
      subst h₁
      exact simplicialOvercategoryChange_coneSliceVertex _ _ _ _ _
    have h₁ := homMk_ofEq_eq_id_of_isFinal (isFinal_coneSliceVertex hlim₁ hc₁) (E.map G)
      (hG q₁ hq₁ h₁₁) (hG q₂ hq₂ h₂₁)
    have hc := simplicialOvercategoryChange_comp_constantSliceRestrict (S := S)
      (arrowEndpoint C 1) vf (arrowEndpoint_one_app_arrowVertexOfEdge f) k
    have hR := constantSliceRestrict_coneSliceVertex (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S) hc₁
    have key : ((Ek.map (arrowSliceTarget f)).map (ArrowsOver.ofTarget f)).ofEq b₁ b₂ =
        ((((E.map G).ofEq (hG q₁ hq₁ h₁₁) (hG q₂ hq₂ h₂₁)).map
          (constantSliceRestrict y (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S))).map
            (ArrowsOver.ofTarget f)).ofEq (congrArg _ hR) (congrArg _ hR) := by
      apply Edge.ext
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋1⦌)) E.edge
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact congrArg (fun z ↦ (ArrowsOver.ofTarget f).app (op ⦋1⦌) z) h.symm
    rw [← homMk_ofEq _ b₁ b₂, key]
    refine homMk_ofEq_self ?_ _
    rw [← homotopyCategoryMap_homMk, ← homotopyCategoryMap_homMk, h₁, homotopyCategoryMap,
      homotopyCategoryMap, CategoryTheory.Functor.map_id]
    exact CategoryTheory.Functor.map_id _ _

end Independence

/-! ### Base points -/

section BasePoints

variable {C S : SSet.{u}}

/-- `constantPoint` is compatible with the map of slices induced by a map `G`. -/
theorem IsConstantConeMorphism.constantPoint_edge_sliceMapOfEq {E : SSet.{u}} (G : C ⟶ E)
    {v : C _⦋0⦌} {w : E _⦋0⦌} (hv : G.app (op ⦋0⦌) v = w)
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism v q κ) (h' : IsConstantConeMorphism w (q ≫ G) (κ ≫ G))
    (k : S _⦋0⦌) :
    (h'.constantPoint k).edge = ((h.constantPoint k).map (sliceMapOfEq G v hv)).edge := by
  subst hv
  exact h.comp_constantPoint_edge G k

private theorem comp_eqToHom_comm {𝒞 : Type*} [Category 𝒞] {A₁ A₂ A A' B₁ B₂ B B' : 𝒞}
    (L : A₁ ⟶ A₂) (R : B₁ ⟶ B₂) (s₁ : A₁ ⟶ B₁) (s₂ : A₂ ⟶ B₂) (h : L ≫ s₂ = s₁ ≫ R)
    (a₁ : A₁ = A) (a₂ : A₂ = A') (b₁ : B₁ = B) (b₂ : B₂ = B') :
    (eqToHom a₁.symm ≫ L ≫ eqToHom a₂) ≫ (eqToHom a₂.symm ≫ s₂ ≫ eqToHom b₂) =
      (eqToHom a₁.symm ≫ s₁ ≫ eqToHom b₁) ≫ (eqToHom b₁.symm ≫ R ≫ eqToHom b₂) := by
  subst a₁ a₂ b₁ b₂
  simpa using h

variable {x y : C _⦋0⦌} (f : Edge x y)

/-- The square of the identity of `f` in the slice over `f`, that is, the degenerate square with
bottom side `f` and left and right sides identities, as a morphism over `f` from the identity of `x`
to the identity of `y`. -/
def identityArrowSquare :
    Edge ((ArrowsOver.ofSource f).app (op ⦋0⦌) (overcategoryVertex (Edge.id x)))
      ((ArrowsOver.ofTarget f).app (op ⦋0⦌) (overcategoryVertex (Edge.id y))) :=
  (arrowSliceSquare f (overcategoryVertex (Edge.id (arrowVertexOfEdge f)))).ofEq
    (congrArg _ (sliceMapOfEq_id _ _ _)) (congrArg _ (sliceMapOfEq_id _ _ _))

/-- **Compatibility with the base points.** Let `κ` be a morphism of cones over `f` from the
constant cone to `q`, that is, a coherent family of constant maps `f ⟶ f ^ S`, with source and
target evaluations `κ₀` and `κ₁`. The square of `q` at `k` is compatible with the constant maps
`x ⟶ x ^ S` and `y ⟶ y ^ S`: in the homotopy category of the arrows over `f`, the constant map at `x`
followed by the square is the square of the identities followed by the constant map at `y`. -/
theorem constantPoint_comp_arrowConeSquare [C.Quasicategory]
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (arrowVertexOfEdge f))
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (h₀ : q ≫ arrowEndpoint C 0 = c₀) (h₁ : q ≫ arrowEndpoint C 1 = c₁)
    {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (h : IsConstantConeMorphism (arrowVertexOfEdge f) q κ)
    {κ₀ κ₁ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (hκ₀ : κ ≫ arrowEndpoint C 0 = κ₀) (hκ₁ : κ ≫ arrowEndpoint C 1 = κ₁)
    (h'₀ : IsConstantConeMorphism x c₀ κ₀) (h'₁ : IsConstantConeMorphism y c₁ κ₁) (k : S _⦋0⦌) :
    homotopyCategoryMap (ArrowsOver.ofSource f) (homMk (h'₀.constantPoint k)) ≫
        homMk (arrowConeSquare f hq hc₀ hc₁ h₀ h₁ k) =
      homMk (identityArrowSquare f) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget f) (homMk (h'₁.constantPoint k)) := by
  subst h₀ h₁ hκ₀ hκ₁
  have hnat := homMk_arrowSliceSquare_naturality f (h.constantPoint k)
  have a₁ : (ArrowsOver.ofSource f).app (op ⦋0⦌) ((arrowSliceSource f).app (op ⦋0⦌)
      (overcategoryVertex (Edge.id (arrowVertexOfEdge f)))) =
        (ArrowsOver.ofSource f).app (op ⦋0⦌) (overcategoryVertex (Edge.id x)) :=
    congrArg _ (sliceMapOfEq_id _ _ _)
  have b₁ : (ArrowsOver.ofTarget f).app (op ⦋0⦌) ((arrowSliceTarget f).app (op ⦋0⦌)
      (overcategoryVertex (Edge.id (arrowVertexOfEdge f)))) =
        (ArrowsOver.ofTarget f).app (op ⦋0⦌) (overcategoryVertex (Edge.id y)) :=
    congrArg _ (sliceMapOfEq_id _ _ _)
  have a₂ : (ArrowsOver.ofSource f).app (op ⦋0⦌) ((arrowSliceSource f).app (op ⦋0⦌)
      (cotensorEvaluation q h.inr_comp_target k)) =
        (ArrowsOver.ofSource f).app (op ⦋0⦌) (cotensorEvaluation (q ≫ arrowEndpoint C 0) hc₀ k) :=
    congrArg _ (sliceMapOfEq_cotensorEvaluation _ _ q _ _ k)
  have b₂ : (ArrowsOver.ofTarget f).app (op ⦋0⦌) ((arrowSliceTarget f).app (op ⦋0⦌)
      (cotensorEvaluation q h.inr_comp_target k)) =
        (ArrowsOver.ofTarget f).app (op ⦋0⦌) (cotensorEvaluation (q ≫ arrowEndpoint C 1) hc₁ k) :=
    congrArg _ (sliceMapOfEq_cotensorEvaluation _ _ q _ _ k)
  have hL : homotopyCategoryMap (ArrowsOver.ofSource f) (homMk (h'₀.constantPoint k)) =
      eqToHom (congrArg HomotopyCategory.mk a₁.symm) ≫
        homMk (((h.constantPoint k).map (arrowSliceSource f)).map (ArrowsOver.ofSource f)) ≫
          eqToHom (congrArg HomotopyCategory.mk a₂) := by
    rw [← homMk_ofEq _ a₁ a₂, homotopyCategoryMap_homMk]
    congr 1
    apply Edge.ext
    exact congrArg (fun z ↦ (ArrowsOver.ofSource f).app (op ⦋1⦌) z)
      (h.constantPoint_edge_sliceMapOfEq _ _ h'₀ k)
  have hR : homotopyCategoryMap (ArrowsOver.ofTarget f) (homMk (h'₁.constantPoint k)) =
      eqToHom (congrArg HomotopyCategory.mk b₁.symm) ≫
        homMk (((h.constantPoint k).map (arrowSliceTarget f)).map (ArrowsOver.ofTarget f)) ≫
          eqToHom (congrArg HomotopyCategory.mk b₂) := by
    rw [← homMk_ofEq _ b₁ b₂, homotopyCategoryMap_homMk]
    congr 1
    apply Edge.ext
    exact congrArg (fun z ↦ (ArrowsOver.ofTarget f).app (op ⦋1⦌) z)
      (h.constantPoint_edge_sliceMapOfEq _ _ h'₁ k)
  have hs₁ : homMk (identityArrowSquare f) = eqToHom (congrArg HomotopyCategory.mk a₁.symm) ≫
      homMk (arrowSliceSquare f (overcategoryVertex (Edge.id (arrowVertexOfEdge f)))) ≫
        eqToHom (congrArg HomotopyCategory.mk b₁) :=
    homMk_ofEq _ _ _
  have hs₂ : homMk (arrowConeSquare f hq hc₀ hc₁ rfl rfl k) =
      eqToHom (congrArg HomotopyCategory.mk a₂.symm) ≫
        homMk (arrowSliceSquare f (cotensorEvaluation q h.inr_comp_target k)) ≫
          eqToHom (congrArg HomotopyCategory.mk b₂) :=
    homMk_ofEq _ _ _
  rw [hL, hR, hs₁, hs₂]
  exact comp_eqToHom_comm _ _ _ _ hnat (congrArg HomotopyCategory.mk a₁)
    (congrArg HomotopyCategory.mk a₂) (congrArg HomotopyCategory.mk b₁)
    (congrArg HomotopyCategory.mk b₂)

end BasePoints

/-! ### The induced map on the components of cotensors -/

section ComponentsMap

variable {C S : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)

/-- Every cone over `x` and every limit cone over `y` are the endpoint evaluations of a cone over
`f` in `Fun(Δ¹, C)`. -/
theorem exists_arrowCone (c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C)
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y) (hlim₁ : IsLimitDiagram c₁) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      simplicialJoinInr _ _ ≫ q = SSet.const (arrowVertexOfEdge f) ∧
        q ≫ arrowEndpoint C 0 = c₀ ∧ q ≫ arrowEndpoint C 1 = c₁ :=
  exists_arrowCone_of_endpointCones (SSet.const (arrowVertexOfEdge f)) c₀ c₁
    (by rw [SSet.const_comp, arrowEndpoint_zero_app_arrowVertexOfEdge, hc₀])
    (by rw [SSet.const_comp, arrowEndpoint_one_app_arrowVertexOfEdge, hc₁]) hlim₁

/-- **The square `x ^ S ⟶ y ^ S` over `f`**, in the homotopy category of the arrows over `f`, for
limit cones `c₀` and `c₁`. It is the class of `arrowConeSquare` for any cone over `f` with source
evaluation `c₀` and target evaluation `c₁` (`arrowConeSquareClass_eq`). -/
def arrowConeSquareClass {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y) (hlim₁ : IsLimitDiagram c₁) (k : S _⦋0⦌) :
    HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) (cotensorEvaluation c₀ hc₀ k)) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) (cotensorEvaluation c₁ hc₁ k)) :=
  homMk (arrowConeSquare f (exists_arrowCone f c₀ c₁ hc₀ hc₁ hlim₁).choose_spec.1 hc₀ hc₁
    (exists_arrowCone f c₀ c₁ hc₀ hc₁ hlim₁).choose_spec.2.1
    (exists_arrowCone f c₀ c₁ hc₀ hc₁ hlim₁).choose_spec.2.2 k)

/-- The class of the square of every cone over `f` with the given limit cones as endpoint
evaluations is `arrowConeSquareClass`. -/
theorem arrowConeSquareClass_eq {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y) (hlim₀ : IsLimitDiagram c₀)
    (hlim₁ : IsLimitDiagram c₁) (k : S _⦋0⦌)
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (arrowVertexOfEdge f))
    (h₀ : q ≫ arrowEndpoint C 0 = c₀) (h₁ : q ≫ arrowEndpoint C 1 = c₁) :
    arrowConeSquareClass f hc₀ hc₁ hlim₁ k = homMk (arrowConeSquare f hq hc₀ hc₁ h₀ h₁ k) :=
  homMk_arrowConeSquare_eq f _ hq hc₀ hc₁ _ _ h₀ h₁ hlim₀ hlim₁ k

variable (hC : IsCartesianFibration (arrowEndpoint C 1))

/-- **The map induced by `f` on the components of cotensors**, for example on homotopy groups. Let
`c₀` and `c₁` be limit cones for the cotensors `x ^ S` and `y ^ S`, let `σ` be a `0`-truncation of
the evaluation `x ^ S ⟶ x` at `k` in the slice over `x`, and let `σ'` be a morphism from the
evaluation `y ^ S ⟶ y` to a discrete object `t'` of the slice over `y`. This is the morphism
`ψ : t ⟶ t'` over `f` with `ψ ∘ σ = σ' ∘ Q`, where `Q : x ^ S ⟶ y ^ S` is the square over `f`
(`cotensorComponentsMap_comp`). It is the only one, for every choice of the cone over `f`
(`eq_cotensorComponentsMap`). Through the Cartesian morphism `x ×_y t' ⟶ t'` it is a morphism
`t ⟶ f^* t'` in the slice over `x`. For `S = Sⁿ` and `0`-truncations `σ` and `σ'` this is the map
`πₙ(x) ⟶ f^* πₙ(y)` of HTT Lemma 6.5.1.9. -/
def cotensorComponentsMap {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y) (hlim₁ : IsLimitDiagram c₁) (k : S _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ : Edge (cotensorEvaluation c₀ hc₀ k) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (σ' : Edge (cotensorEvaluation c₁ hc₁ k) t') (ht' : IsTruncatedObject 0 t') :
    HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) t) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) t') :=
  truncationMap hC hσ σ' ht' (arrowConeSquareClass f hc₀ hc₁ hlim₁ k)

/-- The defining property of `cotensorComponentsMap`. -/
theorem cotensorComponentsMap_comp {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y) (hlim₁ : IsLimitDiagram c₁) (k : S _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ : Edge (cotensorEvaluation c₀ hc₀ k) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (σ' : Edge (cotensorEvaluation c₁ hc₁ k) t') (ht' : IsTruncatedObject 0 t') :
    homotopyCategoryMap (ArrowsOver.ofSource f) (homMk σ) ≫
        cotensorComponentsMap f hC hc₀ hc₁ hlim₁ k hσ σ' ht' =
      arrowConeSquareClass f hc₀ hc₁ hlim₁ k ≫
        homotopyCategoryMap (ArrowsOver.ofTarget f) (homMk σ') :=
  truncationMap_comp hC hσ σ' ht' _

/-- **The induced map is well defined.** For every cone `q` over `f` in `Fun(Δ¹, C)` with the given
limit cones as endpoint evaluations, `cotensorComponentsMap` is the only morphism `ψ` over `f` with
`ψ ∘ σ = σ' ∘ Q`, where `Q` is the square of `q`. -/
theorem eq_cotensorComponentsMap {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y) (hlim₀ : IsLimitDiagram c₀)
    (hlim₁ : IsLimitDiagram c₁) (k : S _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ : Edge (cotensorEvaluation c₀ hc₀ k) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (σ' : Edge (cotensorEvaluation c₁ hc₁ k) t') (ht' : IsTruncatedObject 0 t')
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (arrowVertexOfEdge f))
    (h₀ : q ≫ arrowEndpoint C 0 = c₀) (h₁ : q ≫ arrowEndpoint C 1 = c₁)
    {ψ : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) t) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) t')}
    (hψ : homotopyCategoryMap (ArrowsOver.ofSource f) (homMk σ) ≫ ψ =
      homMk (arrowConeSquare f hq hc₀ hc₁ h₀ h₁ k) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget f) (homMk σ')) :
    ψ = cotensorComponentsMap f hC hc₀ hc₁ hlim₁ k hσ σ' ht' :=
  eq_truncationMap hC hσ σ' ht' _
    (hψ.trans (by rw [arrowConeSquareClass_eq f hc₀ hc₁ hlim₀ hlim₁ k hq h₀ h₁]))

/-- Two coherent families of constant maps into a limit cone give homotopic constant points. -/
theorem IsConstantConeMorphism.homMk_constantPoint_eq {v : C _⦋0⦌}
    {c : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} (hlim : IsLimitDiagram c)
    {κ κ' : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C} (h : IsConstantConeMorphism v c κ)
    (h' : IsConstantConeMorphism v c κ') (k : S _⦋0⦌) :
    homMk (h.constantPoint k) = homMk (h'.constantPoint k) := by
  let : (simplicialOvercategory (SSet.const v : S ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨T⟩ := nonempty_isTerminal_of_isFinal (isFinal_coneSliceVertex hlim h.inr_comp_target)
  have he : homMk h.coneEdge = homMk h'.coneEdge := T.hom_ext _ _
  let r := constantSliceRestrict v (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S)
  have key {κ'' : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C} (h'' : IsConstantConeMorphism v c κ'') :
      homMk (h''.constantPoint k) = homMk ((h''.coneEdge.map r).ofEq
        ((constantSliceRestrict_coneSliceVertex _ _).trans (coneSliceVertex_const v))
        (constantSliceRestrict_coneSliceVertex _ _)) := by
    congr 1
    apply Edge.ext
    exact (h''.map_coneEdge_edge _).symm
  rw [key h, key h', homMk_ofEq, homMk_ofEq, ← homotopyCategoryMap_homMk,
    ← homotopyCategoryMap_homMk, he]

/-- **The induced map preserves the base points.** Let `b` and `b'` be the base points of the
truncations, given by coherent families of constant maps `x ⟶ x ^ S` and `y ⟶ y ^ S`. Then the
induced map `ψ` carries `b` to `b'` over the square of the identities of `f`. -/
theorem cotensorComponentsMap_basePoint {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y) (hlim₀ : IsLimitDiagram c₀)
    (hlim₁ : IsLimitDiagram c₁) (k : S _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ : Edge (cotensorEvaluation c₀ hc₀ k) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (σ' : Edge (cotensorEvaluation c₁ hc₁ k) t') (ht' : IsTruncatedObject 0 t')
    {κ₀ κ₁ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h'₀ : IsConstantConeMorphism x c₀ κ₀) (h'₁ : IsConstantConeMorphism y c₁ κ₁)
    {b : Edge (overcategoryVertex (Edge.id x)) t} {b' : Edge (overcategoryVertex (Edge.id y)) t'}
    (hb : homMk (h'₀.constantPoint k) ≫ homMk σ = homMk b)
    (hb' : homMk (h'₁.constantPoint k) ≫ homMk σ' = homMk b') :
    homotopyCategoryMap (ArrowsOver.ofSource f) (homMk b) ≫
        cotensorComponentsMap f hC hc₀ hc₁ hlim₁ k hσ σ' ht' =
      homMk (identityArrowSquare f) ≫ homotopyCategoryMap (ArrowsOver.ofTarget f) (homMk b') := by
  obtain ⟨q, hq, h₀, h₁⟩ := exists_arrowCone f c₀ c₁ hc₀ hc₁ hlim₁
  have hlimq : IsLimitDiagram q := Chapter5.ArrowLimits.isLimitDiagram_arrow_of_eval q
    (h₀ ▸ hlim₀) (h₁ ▸ hlim₁)
  obtain ⟨κ, h⟩ := hlimq.exists_isConstantConeMorphism hq
  have hx₀ : IsConstantConeMorphism x c₀ (κ ≫ arrowEndpoint C 0) :=
    ⟨by rw [← Category.assoc, h.source, SSet.const_comp, arrowEndpoint_zero_app_arrowVertexOfEdge],
      by rw [← Category.assoc, h.target, h₀]⟩
  have hx₁ : IsConstantConeMorphism y c₁ (κ ≫ arrowEndpoint C 1) :=
    ⟨by rw [← Category.assoc, h.source, SSet.const_comp, arrowEndpoint_one_app_arrowVertexOfEdge],
      by rw [← Category.assoc, h.target, h₁]⟩
  have hbase := constantPoint_comp_arrowConeSquare f hq hc₀ hc₁ h₀ h₁ h rfl rfl hx₀ hx₁ k
  rw [IsConstantConeMorphism.homMk_constantPoint_eq hlim₀ hx₀ h'₀,
    IsConstantConeMorphism.homMk_constantPoint_eq hlim₁ hx₁ h'₁] at hbase
  rw [← hb, ← hb', homotopyCategoryMap_comp, homotopyCategoryMap_comp, Category.assoc,
    cotensorComponentsMap_comp, arrowConeSquareClass_eq f hc₀ hc₁ hlim₀ hlim₁ k hq h₀ h₁,
    ← Category.assoc, hbase, Category.assoc]

end ComponentsMap

/-! ### Homotopy groups in an ∞-topos -/

namespace IsInfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)

include hX

/-- **The map induced on homotopy groups in an ∞-topos.** Let `f : x ⟶ y` be a morphism of an
∞-topos, and let `(t, b)` and `(t', b')` be the homotopy groups `πₙ(x)` and `πₙ(y)` of HTT
Definition 6.5.1.1. They are presented by limit cones `c₀` and `c₁` for `x ^ Sⁿ` and `y ^ Sⁿ` and by
`0`-truncations `σ` and `σ'` of the evaluations, compatibly with the base points. For such a
presentation the induced map `ψ : πₙ(x) ⟶ πₙ(y)` over `f` (`cotensorComponentsMap`, independent of
the cone over `f` by `eq_cotensorComponentsMap`) carries `b` to `b'`. Through the Cartesian morphism
`x ×_y t' ⟶ t'`, `ψ` is the map `πₙ(x) ⟶ f^* πₙ(y)` of HTT Lemma 6.5.1.9. -/
theorem exists_sphereHomotopyGroupMap {x y : X _⦋0⦌} (f : Edge x y) {n : ℕ}
    {k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsSphereHomotopyGroup n k b)
    {t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {b' : Edge (overcategoryVertex (Edge.id y)) t'} (hb' : IsSphereHomotopyGroup n k b') :
    ∃ (c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X)
      (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
      (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y) (hlim₁ : IsLimitDiagram c₁)
      (σ : Edge (cotensorEvaluation c₀ hc₀ k) t)
      (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
      (σ' : Edge (cotensorEvaluation c₁ hc₁ k) t')
      (_ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ'.edge)),
      IsLimitDiagram c₀ ∧
        homotopyCategoryMap (ArrowsOver.ofSource f) (homMk b) ≫
          cotensorComponentsMap f hX.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁ k hσ σ'
            hb'.isTruncatedObject =
        homMk (identityArrowSquare f) ≫ homotopyCategoryMap (ArrowsOver.ofTarget f) (homMk b') := by
  obtain ⟨c₀, κ₀, h₀, hlim₀, σ, hσ, hb₀⟩ := hb
  obtain ⟨c₁, κ₁, h₁, hlim₁, σ', hσ', hb₁⟩ := hb'
  exact ⟨c₀, c₁, h₀.inr_comp_target, h₁.inr_comp_target, hlim₁, σ, hσ, σ', hσ', hlim₀,
    cotensorComponentsMap_basePoint f _ _ _ hlim₀ hlim₁ k hσ σ' _ h₀ h₁ hb₀ hb₁⟩

end IsInfinityTopos

end

end HigherToposTheory
