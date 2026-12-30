module

public import HigherToposTheory.Chapter7.ArrowsOverEdge
public import HigherToposTheory.Chapter7.SpacesSphereHomotopyGroups
import all HigherToposTheory.Chapter7.SpacesSphereHomotopyGroups

/-!
# The determined comparison of homotopy groups of a space

HTT Remark 6.5.1.6, printed p. 660. Let `X` be a Kan complex with a vertex `x`, regarded as an
object of the ∞-topos `spaces`. The homotopy group `πₙ(X)` of HTT Definition 6.5.1.1 is a
`0`-truncation `σ : X ^ Sⁿ ⟶ t` in the slice over `X`. We compare the fibre `x^* t` with the
simplicial homotopy group `πₙ(X, x)` by a bijection which is determined by `σ`.

The pointed spheres at `x` are the strict fibre of the evaluation `X ^ Sⁿ ⟶ X`. The morphism `σ`
induces a map `κ` from them to `x^* t`. In the homotopy category of spaces, `κ` is determined by its
composite with `x^* t ⟶ t` only up to the action of loops of `X` at `x`. So we work in the homotopy
category of the arrows over the edge `x : * ⟶ X` (`ArrowsOver`), where homotopies do not move `x`.

## Main results

- `existsUnique_sphereFibreMap`: there is exactly one `κ` over `x : * ⟶ X` whose composite with
  `x^* t ⟶ t` is the inclusion of the pointed spheres followed by `σ`.
- `existsUnique_equiv_simplicialHomotopyGroup`: there is exactly one bijection `E` from
  `SimplicialHomotopyGroup X n x` to the set of path components of `x^* t` which sends the class of
  a pointed simplex to the component of the image of its pointed sphere under `κ`. We call it
  `simplicialHomotopyGroupEquiv`.
- `simplicialHomotopyGroupEquiv_naturality`: the bijection is natural in the truncation `σ`.
- `existsUnique_comp_eq_of_isLocalizationMorphism`: two truncations of the same object differ by a
  unique isomorphism of their targets.
- `simplicialHomotopyGroupEquiv_one` and `IsSphereHomotopyGroup.exists_truncationEdge_equiv`: every
  homotopy group `(t, b)` in the sense of HTT Definition 6.5.1.1 has a truncation `σ` for which `E`
  sends `1` to the point given by `b`, for all `x`.

The pair `(t, b)` alone does not determine `E`. If `X` is discrete and `n = 0`, then `t` is
`X × X ⟶ X`, and every family of permutations of `X` which fix the respective base point is an
automorphism of `(t, b)`. So `σ` is part of the data.

The compatibility of `σ` with `b` is stated in the slice over `X` for some section of `X ^ Sⁿ ⟶ X`,
and pointwise for the constant spheres. We do not prove that the section is the strict section by
constant spheres. For `n ≥ 1` the bijection is an isomorphism of groups, see
`HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupIsomorphism`. It is natural in `(X, x)`, see
`HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupNaturality`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Sources of morphisms over an edge -/

section SourceHom

variable {C : SSet.{u}} {z₀ z₁ : C _⦋0⦌} {e : Edge z₀ z₁}

/-- The morphism of sources `a ⟶ b` in the homotopy category of `C` under a morphism from
`a ⟶ z` to `b ⟶ z'` over `e`. -/
def ArrowsOver.sourceHom {v w : (ArrowsOver e) _⦋0⦌} {a b : C _⦋0⦌}
    (ha : (ArrowsOver.source e).app (op ⦋0⦌) v = a) (hb : (ArrowsOver.source e).app (op ⦋0⦌) w = b)
    (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) :
    HomotopyCategory.mk a ⟶ HomotopyCategory.mk b :=
  eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫
    (mapHomotopyCategory (ArrowsOver.source e)).map φ ≫ eqToHom (congrArg HomotopyCategory.mk hb)

private theorem ArrowsOver.sourceHom_rfl {v w : (ArrowsOver e) _⦋0⦌}
    (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) :
    ArrowsOver.sourceHom rfl rfl φ = (mapHomotopyCategory (ArrowsOver.source e)).map φ :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- `sourceHom` of the class of an edge `Q` is the class of the image of `Q`. -/
theorem ArrowsOver.sourceHom_homMk {v w : (ArrowsOver e) _⦋0⦌} {a b : C _⦋0⦌}
    (ha : (ArrowsOver.source e).app (op ⦋0⦌) v = a) (hb : (ArrowsOver.source e).app (op ⦋0⦌) w = b)
    (Q : Edge v w) {f : Edge a b} (hf : (Q.map (ArrowsOver.source e)).edge = f.edge) :
    ArrowsOver.sourceHom ha hb (homMk Q) = homMk f := by
  subst ha hb
  obtain rfl := Edge.ext hf
  exact sourceHom_rfl _

theorem ArrowsOver.sourceHom_comp {v w y : (ArrowsOver e) _⦋0⦌} {a b c : C _⦋0⦌}
    (ha : (ArrowsOver.source e).app (op ⦋0⦌) v = a) (hb : (ArrowsOver.source e).app (op ⦋0⦌) w = b)
    (hc : (ArrowsOver.source e).app (op ⦋0⦌) y = c)
    (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w)
    (ψ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk y) :
    ArrowsOver.sourceHom ha hc (φ ≫ ψ) =
      ArrowsOver.sourceHom ha hb φ ≫ ArrowsOver.sourceHom hb hc ψ := by
  subst ha hb hc
  rw [sourceHom_rfl, sourceHom_rfl, sourceHom_rfl, Functor.map_comp]
  rfl

theorem ArrowsOver.isIso_sourceHom {v w : (ArrowsOver e) _⦋0⦌} {a b : C _⦋0⦌}
    (ha : (ArrowsOver.source e).app (op ⦋0⦌) v = a) (hb : (ArrowsOver.source e).app (op ⦋0⦌) w = b)
    (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) [IsIso φ] :
    IsIso (ArrowsOver.sourceHom ha hb φ) := by
  subst ha hb
  rw [sourceHom_rfl]
  exact Functor.map_isIso _ _

/-- The source of the arrow over `e` given by `f : a ⟶ z₀` is `a`. -/
theorem ArrowsOver.source_ofSource {a : C _⦋0⦌} (f : Edge a z₀) :
    (ArrowsOver.source e).app (op ⦋0⦌) ((ArrowsOver.ofSource e).app (op ⦋0⦌)
      (overcategoryVertex f)) = a :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source e) (op ⦋0⦌)) _).trans
    (simplicialOvercategoryProjection_overcategoryVertex f)

/-- The source of the arrow over `e` given by an object `v` of the slice over `z₀` is the image of
`v` in `C`. -/
theorem ArrowsOver.source_ofSource_vertex
    (v : (simplicialOvercategory (SSet.const z₀ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (ArrowsOver.source e).app (op ⦋0⦌) ((ArrowsOver.ofSource e).app (op ⦋0⦌) v) =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source e) (op ⦋0⦌)) _

end SourceHom

/-! ### The fibre of the evaluation, relative to the point -/

variable (X : KanCat.{u}) (n : ℕ) (x : X.obj _⦋0⦌)

/-- The space of pointed spheres at `x`, as an object of the slice of spaces over the point. -/
abbrev pointedSphereVertex :
    (simplicialOvercategory (SSet.const (spaces.ofKan onePointSpace.{u}) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌ :=
  overcategoryVertex (spacesEdgeOfHom (ObjectProperty.homMk (SSet.const PUnit.unit) :
    pointedSphereMapSpace X n x ⟶ onePointSpace.{u}))

/-- The space of all maps `∂Δ[n + 1] ⟶ X`, as an object of the slice of spaces over `X` by
evaluation at the last vertex. -/
abbrev sphereVertex :
    (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌ :=
  overcategoryVertex (spacesEdgeOfHom (sphereMapEvaluation X n))

/-- The strict pullback square of the space of pointed spheres
```
  Map((∂Δ[n + 1], v), (X, x)) ⟶ Map(∂Δ[n + 1], X)
              |                          |
              *           ⟶             X
```
as a morphism over the point `x : * ⟶ X`. -/
def pointedSphereSquare :
    Edge ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌)
        (pointedSphereVertex X n x))
      ((ArrowsOver.ofTarget (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌) (sphereVertex X n)) :=
  (isSquareWithSides_strictKanSquareNerve _ (pointedSphereMapInclusion X n x) (pointHom x)
    (sphereMapEvaluation X n) (isPullback_pointedSphereMapSpace X n x).w).overEdge

/-- The top side of the square of pointed spheres is the inclusion of the pointed spheres. -/
theorem pointedSphereSquare_map_source :
    ((pointedSphereSquare X n x).map (ArrowsOver.source _)).edge =
      (spacesEdgeOfHom (pointedSphereMapInclusion X n x)).edge :=
  IsSquareWithSides.overEdge_map_source _

/-- The square of pointed spheres is Cartesian. -/
theorem isCartesianEdge_pointedSphereSquare :
    IsCartesianEdge (ArrowsOver.toInterval _)
      (SSet.yonedaEquiv.symm (pointedSphereSquare X n x).edge) := by
  let := X.property
  let := (sphereMapSpace X n).property
  let := (pointedSphereMapSpace X n x).property
  let := onePointSpace.{u}.property
  have hfib : HomotopicalAlgebra.Fibration (sphereMapEvaluation X n).hom :=
    fibration_evalAtVertex (boundaryLastVertex n)
  exact IsSquareWithSides.isCartesianEdge_overEdge _
    (isPullbackSquare_strictKanSquareNerve_of_fibration_bottom _ _ _ _
      (isPullback_pointedSphereMapSpace X n x))

variable {X n x}
variable {t : (simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
  (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const (spaces.ofKan X))
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge))

/-- **The induced map on fibres.** Let `σ` be a morphism from `X ^ Sⁿ` to `t` in the slice over `X`.
There is a unique morphism `κ` from the space of pointed spheres at `x` to `x^* t` whose composite
with the projection `x^* t ⟶ t` is the inclusion of the pointed spheres followed by `σ`, as
morphisms over `x : * ⟶ X`. -/
theorem existsUnique_sphereFibreMap (σ : Edge (sphereVertex X n) t) :
    ∃! κ : HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌)
          (pointedSphereVertex X n x)) ⟶
        HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌)
          (P.functor.app (op ⦋0⦌) t)),
      κ ≫ homMk (P.overEdge t) =
        homMk (pointedSphereSquare X n x) ≫ homMk (σ.map (ArrowsOver.ofTarget _)) :=
  P.existsUnique_comp_overEdge _

/-- The map `κ` from the space of pointed spheres at `x` to `x^* t` induced by a morphism `σ` from
`X ^ Sⁿ` to `t` over `X`, see `existsUnique_sphereFibreMap`. -/
def sphereFibreMap (σ : Edge (sphereVertex X n) t) :
    HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌)
        (pointedSphereVertex X n x)) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌)
        (P.functor.app (op ⦋0⦌) t)) :=
  (existsUnique_sphereFibreMap P σ).choose

/-- The defining property of `sphereFibreMap`. -/
theorem sphereFibreMap_comp (σ : Edge (sphereVertex X n) t) :
    sphereFibreMap P σ ≫ homMk (P.overEdge t) =
      homMk (pointedSphereSquare X n x) ≫ homMk (σ.map (ArrowsOver.ofTarget _)) :=
  (existsUnique_sphereFibreMap P σ).choose_spec.1

/-- `sphereFibreMap` is the only morphism with its defining property. -/
theorem eq_sphereFibreMap (σ : Edge (sphereVertex X n) t)
    {κ : HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌)
          (pointedSphereVertex X n x)) ⟶
        HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌)
          (P.functor.app (op ⦋0⦌) t))}
    (hκ : κ ≫ homMk (P.overEdge t) =
      homMk (pointedSphereSquare X n x) ≫ homMk (σ.map (ArrowsOver.ofTarget _))) :
    κ = sphereFibreMap P σ :=
  (existsUnique_sphereFibreMap P σ).choose_spec.2 κ hκ

/-- The map induced on path components by a morphism `κ` from the space of pointed spheres at `x` to
an object `w` of the slice over the point. -/
def pointedSphereComponents
    {w : (simplicialOvercategory (SSet.const (spaces.ofKan onePointSpace.{u}) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (κ : HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌)
        (pointedSphereVertex X n x)) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌) w)) :
    SSet.π₀ (pointedSphereMapSpace X n x).obj →
      spacesπ₀.obj (HomotopyCategory.mk (sliceTotalSpace w)) :=
  spacesπ₀.map (ArrowsOver.sourceHom (ArrowsOver.source_ofSource _)
    (ArrowsOver.source_ofSource_vertex w) κ)

/-- `pointedSphereComponents κ` is `π₀` of the map of total spaces given by `κ`. -/
theorem pointedSphereComponents_eq
    {w : (simplicialOvercategory (SSet.const (spaces.ofKan onePointSpace.{u}) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (κ : HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌)
        (pointedSphereVertex X n x)) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌) w)) :
    pointedSphereComponents κ = spacesπ₀.map (ArrowsOver.sourceHom (ArrowsOver.source_ofSource _)
      (ArrowsOver.source_ofSource_vertex w) κ) := by rfl

/-- The map `κ` factors as an equivalence from the pointed spheres to `x^* (X ^ Sⁿ)`, followed by
the pullback of `σ`. -/
private theorem exists_sphereFibreMap_factorization :
    ∃ ε : HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌)
          (pointedSphereVertex X n x)) ⟶
        HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌)
          (P.functor.app (op ⦋0⦌) (sphereVertex X n))),
      IsIso ε ∧ ε ≫ homMk (P.overEdge _) = homMk (pointedSphereSquare X n x) ∧
      ∀ {t} (σ : Edge (sphereVertex X n) t),
        sphereFibreMap P σ = ε ≫ homMk ((σ.map P.functor).map (ArrowsOver.ofSource _)) := by
  obtain ⟨ε, hε, -⟩ := P.existsUnique_comp_overEdge (homMk (pointedSphereSquare X n x))
  have hb (u) := ArrowsOver.bijective_comp (u := u) (pointedSphereSquare X n x)
    (isCartesianEdge_pointedSphereSquare X n x)
  have hP (u) := ArrowsOver.bijective_comp (u := u) (P.overEdge (sphereVertex X n))
    (P.isCartesianEdge_overEdge _)
  obtain ⟨δ, hδ⟩ := (hb _ (ArrowsOver.ofSource_app_toInterval _
    (P.functor.app (op ⦋0⦌) (sphereVertex X n)) _)).2 (homMk (P.overEdge (sphereVertex X n)))
  have hδ' : δ ≫ homMk (pointedSphereSquare X n x) = homMk (P.overEdge (sphereVertex X n)) := hδ
  refine ⟨ε, ⟨δ, (hb _ rfl).1 ?_, (hP _ rfl).1 ?_⟩, hε, fun σ ↦ (eq_sphereFibreMap P σ ?_).symm⟩
  · change (ε ≫ δ) ≫ _ = 𝟙 _ ≫ _
    rw [Category.assoc, hδ', hε, Category.id_comp]
  · change (δ ≫ ε) ≫ _ = 𝟙 _ ≫ _
    rw [Category.assoc, hε, hδ', Category.id_comp]
  · rw [Category.assoc, ← P.homMk_overEdge_naturality, ← Category.assoc, hε]

/-- If `σ` is a `0`-truncation, then `κ` is bijective on path components. -/
theorem bijective_pointedSphereComponents_sphereFibreMap {σ : Edge (sphereVertex X n) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge)) :
    Function.Bijective (pointedSphereComponents (sphereFibreMap P σ)) := by
  obtain ⟨ε, hi, -, hε⟩ := exists_sphereFibreMap_factorization (n := n) P
  rw [pointedSphereComponents, hε,
    ArrowsOver.sourceHom_comp _ (ArrowsOver.source_ofSource_vertex _),
    ArrowsOver.sourceHom_homMk (f := (σ.map P.functor).map (simplicialOvercategoryProjection _)),
    Functor.map_comp]
  · have := ArrowsOver.isIso_sourceHom (ArrowsOver.source_ofSource _)
      (ArrowsOver.source_ofSource_vertex _) ε
    exact (bijective_spacesπ₀_functor_map P σ hσ).2.2.comp
      ((isIso_iff_bijective _).1 (Functor.map_isIso spacesπ₀ _))
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (ArrowsOver.ofSource_source _) (op ⦋1⦌)) _

/-! ### The comparison with the simplicial homotopy group -/

/-- **HTT Remark 6.5.1.6** (printed p. 660), determined form. Let `σ : X ^ Sⁿ ⟶ t` be a
`0`-truncation in the slice over the space `X`, so that `t` is the homotopy group `πₙ(X)` of HTT
Definition 6.5.1.1. There is a unique bijection `E` from the simplicial homotopy group `πₙ(X, x)` to
the set of path components of `x^* t` with the following property. If `κ` is a morphism from the
space of pointed spheres to `x^* t` over the point such that the square
```
  pointed spheres ⟶ X ^ Sⁿ
        | κ             | σ
      x^* t      ⟶     t
```
commutes over `x : * ⟶ X`, then `E` sends the class of a pointed simplex to the component of the
image of its pointed sphere under `κ`. By `existsUnique_sphereFibreMap` there is exactly one such
`κ`, so `E` is determined by `σ`. -/
theorem existsUnique_equiv_simplicialHomotopyGroup {σ : Edge (sphereVertex X n) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge)) :
    ∃! E : SimplicialHomotopyGroup X.obj n x ≃
        spacesπ₀.obj (HomotopyCategory.mk (sliceTotalSpace (P.functor.app (op ⦋0⦌) t))),
      ∀ κ : HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌)
            (pointedSphereVertex X n x)) ⟶
          HomotopyCategory.mk ((ArrowsOver.ofSource (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌)
            (P.functor.app (op ⦋0⦌) t)),
        κ ≫ homMk (P.overEdge t) =
          homMk (pointedSphereSquare X n x) ≫ homMk (σ.map (ArrowsOver.ofTarget _)) →
        ∀ g, E g = pointedSphereComponents κ (equivPointedSphereMapSpace X x n g) := by
  refine ⟨(equivPointedSphereMapSpace X x n).trans (Equiv.ofBijective _
    (bijective_pointedSphereComponents_sphereFibreMap P hσ)), fun κ hκ g ↦ ?_, fun E hE ↦ ?_⟩
  · rw [eq_sphereFibreMap P σ hκ]
    rfl
  · exact Equiv.ext fun g ↦ hE _ (sphereFibreMap_comp P σ) g

/-- The bijection from the simplicial homotopy group `πₙ(X, x)` to the set of path components of
`x^* t` given by a `0`-truncation `σ : X ^ Sⁿ ⟶ t` in the slice over `X`. It is characterized by
`existsUnique_equiv_simplicialHomotopyGroup`. -/
def simplicialHomotopyGroupEquiv {σ : Edge (sphereVertex X n) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge)) :
    SimplicialHomotopyGroup X.obj n x ≃
      spacesπ₀.obj (HomotopyCategory.mk (sliceTotalSpace (P.functor.app (op ⦋0⦌) t))) :=
  (existsUnique_equiv_simplicialHomotopyGroup P hσ).choose

theorem simplicialHomotopyGroupEquiv_apply {σ : Edge (sphereVertex X n) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (g : SimplicialHomotopyGroup X.obj n x) :
    simplicialHomotopyGroupEquiv P hσ g =
      pointedSphereComponents (sphereFibreMap P σ) (equivPointedSphereMapSpace X x n g) :=
  (existsUnique_equiv_simplicialHomotopyGroup P hσ).choose_spec.1 _ (sphereFibreMap_comp P σ) g

/-- **Naturality in the truncation.** Let `σ` and `σ'` be `0`-truncations of `X ^ Sⁿ` over `X` and
let `i : t ⟶ t'` be a morphism with `σ' = i ∘ σ` in the homotopy category of the slice. The
bijections given by `σ` and `σ'` differ by the map induced by `x^* i` on path components. -/
theorem simplicialHomotopyGroupEquiv_naturality
    {t' : (simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    {σ : Edge (sphereVertex X n) t} {σ' : Edge (sphereVertex X n) t'} (i : Edge t t')
    (hi : homMk σ ≫ homMk i = homMk σ')
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (hσ' : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ'.edge))
    (g : SimplicialHomotopyGroup X.obj n x) :
    simplicialHomotopyGroupEquiv P hσ' g =
      spacesπ₀.map (homMk ((i.map P.functor).map (simplicialOvercategoryProjection _)))
        (simplicialHomotopyGroupEquiv P hσ g) := by
  have h : sphereFibreMap P σ' = sphereFibreMap P σ ≫
      homMk ((i.map P.functor).map (ArrowsOver.ofSource _)) := by
    refine (eq_sphereFibreMap P σ' ?_).symm
    rw [Category.assoc, ← P.homMk_overEdge_naturality, ← Category.assoc, sphereFibreMap_comp,
      Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    exact ((mapHomotopyCategory (ArrowsOver.ofTarget _)).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (ArrowsOver.ofTarget _)).map hi)
  rw [simplicialHomotopyGroupEquiv_apply, simplicialHomotopyGroupEquiv_apply, h,
    pointedSphereComponents, ArrowsOver.sourceHom_comp _ (ArrowsOver.source_ofSource_vertex _),
    ArrowsOver.sourceHom_homMk (f := (i.map P.functor).map (simplicialOvercategoryProjection _))]
  · exact Functor.map_comp_apply spacesπ₀ _ _ _
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (ArrowsOver.ofSource_source _) (op ⦋1⦌)) _

/-- **Uniqueness of the truncation edge.** Two `0`-truncations `σ : v ⟶ t` and `σ' : v ⟶ t'` differ
by a unique isomorphism `t ⟶ t'` of the homotopy category. -/
theorem existsUnique_comp_eq_of_isLocalizationMorphism {D : SSet.{u}} [D.Quasicategory]
    {v t t' : D _⦋0⦌} {σ : Edge v t} {σ' : Edge v t'}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (hσ' : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ'.edge)) :
    ∃! i : HomotopyCategory.mk t ⟶ HomotopyCategory.mk t', homMk σ ≫ i = homMk σ' ∧ IsIso i := by
  obtain ⟨ht, h⟩ := (isLocalizationMorphism_zero_iff_bijective σ).1 hσ
  obtain ⟨ht', h'⟩ := (isLocalizationMorphism_zero_iff_bijective σ').1 hσ'
  obtain ⟨i, hi⟩ := (h t' ht').2 (homMk σ')
  obtain ⟨j, hj⟩ := (h' t ht).2 (homMk σ)
  replace hi : homMk σ ≫ i = homMk σ' := hi
  replace hj : homMk σ' ≫ j = homMk σ := hj
  refine ⟨i, ⟨hi, j, (h t ht).1 ?_, (h' t' ht').1 ?_⟩, fun k hk ↦ (h t' ht').1 (hk.1.trans hi.symm)⟩
  · change homMk σ ≫ i ≫ j = homMk σ ≫ 𝟙 _
    rw [← Category.assoc, hi, hj, Category.comp_id]
  · change homMk σ' ≫ j ≫ i = homMk σ' ≫ 𝟙 _
    rw [← Category.assoc, hj, hi, Category.comp_id]

/-- **Base points.** Let `B` be a section of the evaluation `X ^ Sⁿ ⟶ X` over `X`, which sends every
point of `X` to a sphere homotopic to a constant map, and let `b` be the composite of `B` and `σ`.
The bijection given by `σ` sends `1` to the point of `x^* t` given by `b`. -/
theorem simplicialHomotopyGroupEquiv_one {σ : Edge (sphereVertex X n) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    {B : Edge (overcategoryVertex (Edge.id (spaces.ofKan X))) (sphereVertex X n)}
    (hB : ∀ y : X.obj _⦋0⦌, mapπ₀ (spacesHom ((B.map (simplicialOvercategoryProjection _)).ofEq
      (simplicialOvercategoryProjection_overcategoryVertex (Edge.id (spaces.ofKan X)))
      (simplicialOvercategoryProjection_overcategoryVertex
        (spacesEdgeOfHom (sphereMapEvaluation X n))))).hom (π₀.mk y) =
          simplicialMapClass (SSet.const y))
    {b : Edge (overcategoryVertex (Edge.id (spaces.ofKan X))) t}
    (hb : homMk B ≫ homMk σ = homMk b)
    (c : spacesπ₀.obj (HomotopyCategory.mk (sliceTotalSpace (P.functor.app (op ⦋0⦌)
      (overcategoryVertex (Edge.id (spaces.ofKan X))))))) :
    simplicialHomotopyGroupEquiv P hσ 1 =
      spacesπ₀.map (homMk ((b.map P.functor).map (simplicialOvercategoryProjection _))) c := by
  let := X.property
  obtain ⟨ε, hi, hcomp, hε⟩ := exists_sphereFibreMap_factorization (n := n) P
  let Φ := mapHomotopyCategory P.functor ⋙ mapHomotopyCategory (simplicialOvercategoryProjection _)
  let e := ArrowsOver.sourceHom (ArrowsOver.source_ofSource _)
    (ArrowsOver.source_ofSource_vertex _) ε
  have he : IsIso e := ArrowsOver.isIso_sourceHom _ _ _
  have hid := simplicialOvercategoryProjection_overcategoryVertex (Edge.id (spaces.ofKan X))
  have hv := simplicialOvercategoryProjection_overcategoryVertex
    (spacesEdgeOfHom (sphereMapEvaluation X n))
  have hinc : e ≫ homMk ((P.edge (sphereVertex X n)).ofEq rfl hv) =
      homMk (spacesEdgeOfHom (pointedSphereMapInclusion X n x)) := by
    have hc : (ArrowsOver.source (spacesEdgeOfHom (pointHom x))).app (op ⦋0⦌)
        ((ArrowsOver.ofTarget _).app (op ⦋0⦌) (sphereVertex X n)) =
          spaces.ofKan (sphereMapSpace X n) :=
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOver.ofTarget_source _) (op ⦋0⦌)) _).trans hv
    rw [← ArrowsOver.sourceHom_homMk (ArrowsOver.source_ofSource_vertex _) hc (P.overEdge _)
        (P.overEdge_map_source _),
      ← ArrowsOver.sourceHom_comp, hcomp]
    exact ArrowsOver.sourceHom_homMk _ _ _ (pointedSphereSquare_map_source X n x)
  let β : Edge (spaces.ofKan X) (spaces.ofKan (sphereMapSpace X n)) :=
    (B.map (simplicialOvercategoryProjection _)).ofEq hid hv
  let B' := homMk ((B.map P.functor).map (simplicialOvercategoryProjection _))
  let γ : Edge _ (spaces.ofKan X) :=
    (P.edge (overcategoryVertex (Edge.id (spaces.ofKan X)))).ofEq rfl hid
  obtain ⟨d, hd⟩ := ((isIso_iff_bijective _).1 (Functor.map_isIso spacesπ₀ e)).2
    (spacesπ₀.map B' c)
  obtain ⟨y, hy⟩ : ∃ y : X.obj _⦋0⦌, π₀.mk y = spacesπ₀.map (homMk γ) c := π₀.mk_surjective _
  have h₁ : mapπ₀ (pointedSphereMapInclusion X n x).hom d = simplicialMapClass (SSet.const y) := by
    refine Eq.trans ?_ (hB y)
    refine (spacesπ₀_map_homMk (spacesEdgeOfHom (pointedSphereMapInclusion X n x)) d).symm.trans
      (Eq.trans ?_ (spacesπ₀_map_homMk β (π₀.mk y)))
    refine (spacesπ₀_map_map hinc d).symm.trans ((congrArg _ hd).trans ?_)
    refine (spacesπ₀_map_map
      (ofEq_naturality hid hv (P.homMk_edge_naturality B)).symm c).trans ?_
    exact (spacesπ₀_map_map rfl c).symm.trans (congrArg _ hy.symm)
  have h₂ : equivPointedSphereMapSpace X x n 1 = d :=
    (SimplicialHomotopyGroup.eq_equivPointedSpheres_one h₁).symm
  rw [simplicialHomotopyGroupEquiv_apply, h₂, hε, pointedSphereComponents,
    ArrowsOver.sourceHom_comp _ (ArrowsOver.source_ofSource_vertex _),
    ArrowsOver.sourceHom_homMk (f := (σ.map P.functor).map (simplicialOvercategoryProjection _))]
  · refine (spacesπ₀_map_map rfl d).symm.trans ((congrArg _ hd).trans (spacesπ₀_map_map ?_ c))
    exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map hb)
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (ArrowsOver.ofSource_source _) (op ⦋1⦌)) _

/-- **HTT Remark 6.5.1.6** (printed p. 660), for a given homotopy group. Let `(t, b)` be the
homotopy group `πₙ(X)` of a space `X` in the sense of HTT Definition 6.5.1.1. There is a
`0`-truncation `σ : X ^ Sⁿ ⟶ t` in the slice over `X` such that `b` is the composite of a section
of `X ^ Sⁿ ⟶ X` with `σ`, in the homotopy category of the slice, and such that for every point `x`
of `X` the bijection from `πₙ(X, x)` to the path components of `x^* t` given by `σ` sends `1` to the
point given by `b`. The truncation `σ` is not determined by `(t, b)`, because `(t, b)` can have
automorphisms. Two truncations `X ^ Sⁿ ⟶ t` differ by a unique automorphism of `t`, see
`existsUnique_comp_eq_of_isLocalizationMorphism`. -/
theorem IsSphereHomotopyGroup.exists_truncationEdge_equiv {k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id (spaces.ofKan X))) t}
    (hb : IsSphereHomotopyGroup n k b) :
    ∃ (σ : Edge (sphereVertex X n) t)
      (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge)),
      (∃ B : Edge (overcategoryVertex (Edge.id (spaces.ofKan X))) (sphereVertex X n),
        homMk B ≫ homMk σ = homMk b) ∧
      ∀ (x : X.obj _⦋0⦌) (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u}))
          (SSet.const (spaces.ofKan X)) (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge))
        (c : spacesπ₀.obj (HomotopyCategory.mk (sliceTotalSpace (P.functor.app (op ⦋0⦌)
          (overcategoryVertex (Edge.id (spaces.ofKan X))))))),
        simplicialHomotopyGroupEquiv P hσ 1 =
          spacesπ₀.map (homMk ((b.map P.functor).map (simplicialOvercategoryProjection _))) c := by
  obtain ⟨σ, B, hσ, hBσ, hB⟩ := hb.exists_truncationEdge
  exact ⟨σ, hσ, ⟨B, hBσ⟩, fun x P c ↦ simplicialHomotopyGroupEquiv_one P hσ hB hBσ c⟩

end

end HigherToposTheory
