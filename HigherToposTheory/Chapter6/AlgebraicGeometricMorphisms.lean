module

public import HigherToposTheory.Chapter6.EtaleGeometricMorphisms
public import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension

/-!
# The image of a geometric morphism, and algebraic geometric morphisms

Let `π : X ⟶ Y` be a geometric morphism of ∞-topoi, with inverse image `π^* : Y ⟶ X`.
[HTT Definition 6.3.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=653) defines the
*image* of `π` as the smallest full subcategory of `X` which contains the objects `π^* y` and is
stable under small colimits and finite limits, and calls `π` *algebraic* if its image is `X`.

Here a full subcategory is a property of the objects of the homotopy category of `X`, and stability
means that *every* limit or colimit cone over a diagram in the subcategory has its cone point in the
subcategory. So a stable full subcategory is closed under equivalence
(`IsStableUnderSmallColimits.mem_of_iso`): an equivalence `x ⟶ y` is a colimit cone over the diagram
`x` of shape `Δ⁰`. In particular, the image is closed under equivalence, although the source does
not say it, and it only depends on `π^*` up to homotopy.

## Main results

* `GeometricMorphism.imageObjects`, `GeometricMorphism.image`: the image, with the characterization
  as the smallest stable full subcategory (`isLeast_imageObjects`).
* `GeometricMorphism.IsAlgebraic`: the definition. By `isAlgebraic_iff_forall`, a morphism is
  algebraic if every stable full subcategory which contains the inverse image contains everything.
* `GeometricMorphism.isAlgebraic_of_essSurj`, `isAlgebraic_of_isFullyFaithful_pushforward`: `π` is
  algebraic if `π^*` is essentially surjective, for example if `π` is the inclusion of a subtopos.
* `GeometricMorphism.IsAlgebraic.comp`, `GeometricMorphism.IsAlgebraic.of_comp`: composites.
* `GeometricMorphism.IsEtale.isAlgebraic`: [HTT Proposition
  6.3.6.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=654)(1), étale geometric morphisms
  are algebraic.

## Étale morphisms

Let `π_!` be the left adjoint of `π^*` and let `1` be a final object of `X`. The source shows that
for every object `x` the naturality square of the unit at `x ⟶ 1`, with the corners `x`, `1`,
`π^* π_! x` and `π^* π_! 1`, is a pullback square. Here we may take `1` to be `π^* 1`, so three
corners belong to the inverse image and `x` is a finite limit of them. No colimits are needed
(`IsEtaleInverseImage.prop_of_isStableUnderFiniteLimits`). The square is a pullback square, because
`π_!` reflects pullback squares and the counit squares of `π_!` are pullback squares by [HTT
Proposition 6.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=640).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowEndpoint_postcomp)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### The image of a geometric morphism -/

namespace GeometricMorphism

section Definition

variable {X Y Z : SSet.{max (u + 1) v}}

set_option linter.checkUnivs false in
/-- The objects of the image of a geometric morphism `π : X ⟶ Y`: those which belong to every full
subcategory of `X` which contains the objects `π^* y` and is stable under small colimits and finite
limits. -/
@[expose] def imageObjects (π : GeometricMorphism.{u, v} X Y) :
    ObjectProperty X.HomotopyCategory := fun x ↦
  ∀ P : ObjectProperty X.HomotopyCategory,
    (∀ y : Y _⦋0⦌, P (HomotopyCategory.mk (π.inverseImage.app (op ⦋0⦌) y))) →
      IsStableUnderSmallColimits.{u} P → IsStableUnderFiniteLimits P → P x

set_option linter.checkUnivs false in
/-- **[HTT Definition 6.3.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=653).** The
*image* of a geometric morphism `π : X ⟶ Y` is the smallest full subcategory of `X` which contains
the objects `π^* y` and is stable under small colimits and finite limits. -/
abbrev image (π : GeometricMorphism.{u, v} X Y) : X.Subcomplex :=
  fullSubcategory X π.imageObjects

set_option linter.checkUnivs false in
/-- **[HTT Definition 6.3.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=653).** A
geometric morphism `π : X ⟶ Y` is *algebraic* if its image is all of `X`. -/
@[expose] def IsAlgebraic (π : GeometricMorphism.{u, v} X Y) : Prop :=
  π.image = ⊤

variable (π : GeometricMorphism.{u, v} X Y)

/-- The image contains the inverse images of all objects. -/
theorem imageObjects_inverseImage (y : Y _⦋0⦌) :
    π.imageObjects (HomotopyCategory.mk (π.inverseImage.app (op ⦋0⦌) y)) :=
  fun _ h _ _ ↦ h y

/-- The image is stable under small colimits. -/
theorem isStableUnderSmallColimits_imageObjects : IsStableUnderSmallColimits.{u} π.imageObjects :=
  isStableUnderSmallColimits_iff.2 fun _ _ c hc hb P h hP hl ↦
    isStableUnderSmallColimits_iff.1 hP c hc fun k ↦ (hb k : π.imageObjects _) P h hP hl

/-- The image is stable under finite limits. -/
theorem isStableUnderFiniteLimits_imageObjects : IsStableUnderFiniteLimits π.imageObjects :=
  fun _ _ q hq hb P h hc hl ↦ hl q hq fun k ↦ (hb k : π.imageObjects _) P h hc hl

variable {π} in
/-- The image is contained in every full subcategory which contains the inverse images of all
objects and is stable under small colimits and finite limits. -/
theorem imageObjects_le {P : ObjectProperty X.HomotopyCategory}
    (h : ∀ y : Y _⦋0⦌, P (HomotopyCategory.mk (π.inverseImage.app (op ⦋0⦌) y)))
    (hc : IsStableUnderSmallColimits.{u} P) (hl : IsStableUnderFiniteLimits P) :
    π.imageObjects ≤ P :=
  fun _ hx ↦ hx P h hc hl

/-- The image is the smallest full subcategory which contains the inverse images of all objects and
is stable under small colimits and finite limits. -/
theorem isLeast_imageObjects : IsLeast
    (Set.ofPred fun P : ObjectProperty X.HomotopyCategory ↦
      (∀ y : Y _⦋0⦌, P (HomotopyCategory.mk (π.inverseImage.app (op ⦋0⦌) y))) ∧
        IsStableUnderSmallColimits.{u} P ∧ IsStableUnderFiniteLimits P) π.imageObjects :=
  ⟨⟨π.imageObjects_inverseImage, π.isStableUnderSmallColimits_imageObjects,
    π.isStableUnderFiniteLimits_imageObjects⟩, fun _ h ↦ imageObjects_le h.1 h.2.1 h.2.2⟩

/-- A morphism is algebraic if and only if every object belongs to the image. -/
theorem isAlgebraic_iff :
    π.IsAlgebraic ↔ ∀ x : X _⦋0⦌, π.imageObjects (HomotopyCategory.mk x) := by
  constructor
  · intro h x
    refine (mem_fullSubcategory_obj_zero _ _).1 ?_
    rw [show fullSubcategory X π.imageObjects = ⊤ from h]
    trivial
  · intro h
    refine eq_top_iff.2 fun d x _ ↦ (mem_fullSubcategory_obj _ _).2 fun a ↦ h _

/-- A morphism `π : X ⟶ Y` is algebraic if and only if every full subcategory of `X` which contains
the inverse images of all objects and is stable under small colimits and finite limits contains all
objects. -/
theorem isAlgebraic_iff_forall :
    π.IsAlgebraic ↔ ∀ P : ObjectProperty X.HomotopyCategory,
      (∀ y : Y _⦋0⦌, P (HomotopyCategory.mk (π.inverseImage.app (op ⦋0⦌) y))) →
        IsStableUnderSmallColimits.{u} P → IsStableUnderFiniteLimits P →
          ∀ x : X _⦋0⦌, P (HomotopyCategory.mk x) :=
  π.isAlgebraic_iff.trans ⟨fun h P h₁ h₂ h₃ x ↦ h x P h₁ h₂ h₃,
    fun h x P h₁ h₂ h₃ ↦ h P h₁ h₂ h₃ x⟩

/-- The image is closed under equivalence. This is not part of the definition of the source, but it
follows from the stability under colimits. -/
instance isClosedUnderIsomorphisms_imageObjects :
    π.imageObjects.IsClosedUnderIsomorphisms where
  of_iso {x y} i hx := by
    have := π.sourceTopos.quasicategory_ambient
    induction x using HomotopyCategory.rec with | mk x => ?_
    induction y using HomotopyCategory.rec with | mk y => ?_
    exact IsStableUnderSmallColimits.mem_of_iso.{u} π.isStableUnderSmallColimits_imageObjects i hx

/-- The image contains the essential image of the inverse image functor. -/
theorem essentialImageProperty_le_imageObjects :
    essentialImageProperty π.inverseImage ≤ π.imageObjects := by
  rintro x ⟨y, ⟨i⟩⟩
  induction y using HomotopyCategory.rec with | mk y => ?_
  exact π.imageObjects.prop_of_iso i (π.imageObjects_inverseImage y)

/-- An inverse image functor preserves small colimits. -/
theorem preservesSmallColimits_inverseImage : PreservesSmallColimits.{u} π.inverseImage :=
  fun {_} _ q hq ↦ π.adjunction.isColimitDiagram_comp q hq

/-! ### Examples of algebraic morphisms -/

variable {π} in
/-- A geometric morphism is algebraic if its inverse image is essentially surjective. -/
theorem isAlgebraic_of_essSurj (h : (mapHomotopyCategory π.inverseImage).EssSurj) :
    π.IsAlgebraic :=
  π.isAlgebraic_iff.2 fun _ ↦ π.essentialImageProperty_le_imageObjects _ (h.mem_essImage _)

variable {π} in
/-- A geometric morphism is algebraic if its inverse image is an equivalence. -/
theorem isAlgebraic_of_categoricalEquivalences (h : categoricalEquivalences π.inverseImage) :
    π.IsAlgebraic := by
  have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    h).isEquivalence_mapHomotopyCategory
  exact isAlgebraic_of_essSurj inferInstance

variable {π} in
/-- A geometric morphism is algebraic if its direct image is fully faithful. Then its inverse image
is a left exact localization, and the morphism is the inclusion of a subtopos. -/
theorem isAlgebraic_of_isFullyFaithful_pushforward
    (h : SimplicialMap.IsFullyFaithful π.pushforward) : π.IsAlgebraic := by
  have := π.sourceTopos.quasicategory_ambient
  have := π.targetTopos.quasicategory_ambient
  obtain ⟨adj⟩ := π.adjunction.nonempty_adjunction
  obtain ⟨ff⟩ := h.ordinary
  have := ff.full
  have := ff.faithful
  exact isAlgebraic_of_essSurj ⟨fun x ↦ ⟨_, ⟨asIso (adj.counit.app x)⟩⟩⟩

/-! ### Composites -/

/-- **Composites of algebraic morphisms are algebraic.** -/
theorem IsAlgebraic.comp {f : GeometricMorphism.{u, v} X Y} {g : GeometricMorphism.{u, v} Y Z}
    (hf : f.IsAlgebraic) (hg : g.IsAlgebraic) : (f.comp g).IsAlgebraic :=
  (isAlgebraic_iff_forall _).2 fun P h hc hl ↦ f.isAlgebraic_iff_forall.1 hf P
    (g.isAlgebraic_iff_forall.1 hg (P.inverseImage (mapHomotopyCategory f.inverseImage)) h
      (hc.comap f.preservesSmallColimits_inverseImage) (hl.comap f.leftExact)) hc hl

/-- The image of a composite `X ⟶ Y ⟶ Z` is contained in the image of the first morphism. -/
theorem imageObjects_comp_le (f : GeometricMorphism.{u, v} X Y) (g : GeometricMorphism.{u, v} Y Z) :
    (f.comp g).imageObjects ≤ f.imageObjects :=
  imageObjects_le (fun z ↦ f.imageObjects_inverseImage (g.inverseImage.app (op ⦋0⦌) z))
    f.isStableUnderSmallColimits_imageObjects f.isStableUnderFiniteLimits_imageObjects

/-- If a composite `X ⟶ Y ⟶ Z` is algebraic, then so is the first morphism `X ⟶ Y`. -/
theorem IsAlgebraic.of_comp {f : GeometricMorphism.{u, v} X Y} {g : GeometricMorphism.{u, v} Y Z}
    (h : (f.comp g).IsAlgebraic) : f.IsAlgebraic :=
  f.isAlgebraic_iff.2 fun x ↦ imageObjects_comp_le f g _ ((isAlgebraic_iff _).1 h x)

/-- The image only depends on the inverse image functor up to homotopy. -/
theorem imageObjects_eq_of_areHomotopic {f f' : GeometricMorphism.{u, v} X Y}
    (h : AreHomotopic f.inverseImage f'.inverseImage) : f.imageObjects = f'.imageObjects := by
  have := f.sourceTopos.quasicategory_ambient
  have key {f f' : GeometricMorphism.{u, v} X Y}
      (h : AreHomotopic f.inverseImage f'.inverseImage) : f.imageObjects ≤ f'.imageObjects :=
    imageObjects_le (fun y ↦
      f'.imageObjects.prop_of_iso (h.symm.nonempty_iso_app y).some (f'.imageObjects_inverseImage y))
      f'.isStableUnderSmallColimits_imageObjects f'.isStableUnderFiniteLimits_imageObjects
  exact le_antisymm (key h) (key h.symm)

end Definition

end GeometricMorphism

/-! ### Étale morphisms -/

section Etale

variable {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}

private theorem isPullbackSquare_uncurry_iff' [C.Quasicategory]
    {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (e : Edge v w) :
    IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm e.edge)) ↔
      cartesianMorphisms (arrowEndpoint C 1) (homMk e) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  rw [cartesianMorphisms_homMk_iff, isCartesianEdge_arrowTarget_iff_isPullbackSquare]

private theorem yonedaEquiv_symm_edge_vertices {X : SSet.{u}} {v w : X _⦋0⦌} (e : Edge v w) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v ∧
      (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = w := by
  have h₀ : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v := by
    have h := congrArg SSet.yonedaEquiv
      (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero v))
    simpa only [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h
  have h₁ : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = w := by
    have h := congrArg SSet.yonedaEquiv
      (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero w))
    simpa only [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h
  exact ⟨h₀, h₁⟩

/-- The corners of the square given by a morphism `e : v ⟶ w` of arrows. -/
private theorem uncurry_corner {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (e : Edge v w)
    (i : Fin 2) :
    (uncurry (SSet.yonedaEquiv.symm e.edge)).app (op ⦋0⦌) (squareShapeVertex i 0) =
        (arrowEndpoint C i).app (op ⦋0⦌) v ∧
      (uncurry (SSet.yonedaEquiv.symm e.edge)).app (op ⦋0⦌) (squareShapeVertex i 1) =
        (arrowEndpoint C i).app (op ⦋0⦌) w := by
  obtain ⟨h₀, h₁⟩ := yonedaEquiv_symm_edge_vertices e
  have h (j : Fin 2) :
      (uncurry (SSet.yonedaEquiv.symm e.edge)).app (op ⦋0⦌) (squareShapeVertex i j) =
        (arrowEndpoint C i).app (op ⦋0⦌)
          ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) := by
    rfl
  exact ⟨(h 0).trans (congrArg _ h₀), (h 1).trans (congrArg _ h₁)⟩

/-- **The unit squares of an étale inverse image are pullback squares.** Let `e : C ⟶ D_{/U}` be an
equivalence, let `f` be the composite of `e` with the projection to `D`, and let `η` be the unit of
an adjunction `f ⊣ g`. For every arrow `x ⟶ y` in `C`, the naturality square with the corners
`x`, `y`, `g f x` and `g f y` is a pullback square. -/
private theorem isPullbackSquare_unit [C.Quasicategory] [D.Quasicategory]
    (hD : IsCartesianFibration (arrowEndpoint D 1)) {U : Δ[0] ⟶ D}
    {e : C ⟶ simplicialOvercategory U} (he : categoricalEquivalences e)
    (η : AdjunctionUnitTransformation (e ≫ simplicialOvercategoryProjection U) g) (hη : η.IsUnit)
    (hg : IsEtaleInverseImage g) (w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm ((η.postcompose Δ[1]).component w).edge)) := by
  have : (simplicialOvercategory U).Quasicategory := quasicategory_simplicialOvercategory U
  have : InnerFibration (arrowEndpoint D 1) := arrowTarget_innerFibration
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let F := (ihom (Δ[1] : SSet.{u})).map (e ≫ simplicialOvercategoryProjection U)
  let G := (ihom (Δ[1] : SSet.{u})).map g
  let d := F.app (op ⦋0⦌) w
  obtain ⟨adj, hadj⟩ := η.exists_adjunction_postcompose hη Δ[1]
  -- The adjunct of the identity of `g f w` is a pullback square.
  obtain ⟨τ, ⟨t⟩⟩ := hη.exists_isAdjunctSquare (d := d) (Edge.id (G.app (op ⦋0⦌) d))
  have hτ : cartesianMorphisms (arrowEndpoint D 1) (homMk τ) := by
    refine (isPullbackSquare_uncurry_iff' τ).1 (hg.adjunctSquaresPreservePullbacks hD η hη _ τ ⟨t⟩
      ((isPullbackSquare_uncurry_iff' _).2 ?_))
    rw [HomotopyCategory.homMk_id]
    exact cartesianMorphisms_of_isIso _
  -- The triangle identity: the image of the unit under `f` is a section of this adjunct.
  have hτ' : homMk τ = adj.counit.app (HomotopyCategory.mk d) := by
    apply (adj.homEquiv (HomotopyCategory.mk (G.app (op ⦋0⦌) d)) (HomotopyCategory.mk d)).injective
    have h₁ := adj.right_triangle_components (HomotopyCategory.mk d)
    refine (adj.homEquiv_unit ..).trans (Eq.trans ?_ (h₁.symm.trans (adj.homEquiv_unit ..).symm))
    refine (congrArg (· ≫ homMk (τ.map G)) (hadj _)).trans ((homMk_comp_homMk t).trans ?_)
    exact HomotopyCategory.homMk_id _
  have h : homMk (((η.postcompose Δ[1]).component w).map F) ≫ homMk τ = 𝟙 _ := by
    rw [hτ']
    refine Eq.trans ?_ (adj.left_triangle_components (HomotopyCategory.mk w))
    exact congrArg (fun φ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (G.app (op ⦋0⦌) d) ↦
      (mapHomotopyCategory F).map φ ≫ adj.counit.app (HomotopyCategory.mk d)) (hadj w).symm
  have hF := (isPullbackSquare_uncurry_iff' _).2 ((cartesianMorphisms_comp_iff hτ).1
    (h ▸ cartesianMorphisms_of_isIso (𝟙 _)))
  -- The functor `f` reflects pullback squares.
  have hs : uncurry (SSet.yonedaEquiv.symm (((η.postcompose Δ[1]).component w).map F).edge) =
      (uncurry (SSet.yonedaEquiv.symm ((η.postcompose Δ[1]).component w).edge) ≫ e) ≫
        simplicialOvercategoryProjection U := by
    rw [Category.assoc, ← uncurry_natural_right, SSet.yonedaEquiv_symm_comp]
    rfl
  rw [hs, (isRightFibration_simplicialOvercategoryProjection U).isPullbackSquare_comp_iff hD] at hF
  refine (isLimitDiagram_comp_iff_of_categoricalEquivalences he _).1 ?_
  rw [Category.assoc]
  exact hF

/-- **[HTT Proposition 6.3.6.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=654)(1)** for
functors. Let `g : D ⟶ C` be an étale inverse image, where `D` has pullbacks and a final object.
Then every object of `C` is a pullback of objects in the image of `g`. So a full subcategory of `C`
which contains the objects `g d` and is stable under finite limits contains all objects. -/
theorem IsEtaleInverseImage.prop_of_isStableUnderFiniteLimits [C.Quasicategory]
    [D.Quasicategory] (hg : IsEtaleInverseImage g) (hD : IsCartesianFibration (arrowEndpoint D 1))
    {t : D _⦋0⦌} (ht : IsFinal D t) {P : ObjectProperty C.HomotopyCategory}
    (h : ∀ d : D _⦋0⦌, P (HomotopyCategory.mk (g.app (op ⦋0⦌) d)))
    (hP : IsStableUnderFiniteLimits P) (x : C _⦋0⦌) : P (HomotopyCategory.mk x) := by
  have hg' := hg
  obtain ⟨U, e, he, hU⟩ := hg'
  have : (simplicialOvercategory U).Quasicategory := quasicategory_simplicialOvercategory U
  obtain ⟨e', h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have h₁ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁
  have h₂ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂
  have hadj : IsQuasicategoryLeftAdjoint (e ≫ simplicialOvercategoryProjection U) g := by
    refine (isQuasicategoryLeftAdjoint_comp e _ e' _
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂) hU).of_areHomotopic_right ?_
    have := h₁.comp_left g
    rwa [Category.comp_id, ← Category.assoc] at this
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hadj
  -- An arrow from `x` to the final object `g t`.
  obtain ⟨a, ha₁, ha₀⟩ := (hadj.isFinal_map ht).exists_hom x
  let w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ :=
    functionSpaceVertexEquiv Δ[1] C (SSet.yonedaEquiv.symm (Edge.mk a ha₁ ha₀).edge)
  have hw₀ : (arrowEndpoint C 0).app (op ⦋0⦌) w = x :=
    (evalAtVertex_app_functionSpaceVertexEquiv _ (stdSimplex.obj₀Equiv.symm 0)).trans
      (yonedaEquiv_symm_edge_vertices _).1
  have hw₁ : (arrowEndpoint C 1).app (op ⦋0⦌) w = g.app (op ⦋0⦌) t :=
    (evalAtVertex_app_functionSpaceVertexEquiv _ (stdSimplex.obj₀Equiv.symm 1)).trans
      (yonedaEquiv_symm_edge_vertices _).2
  have hG (i : Fin 2) (d : ((ihom (Δ[1] : SSet.{u})).obj D) _⦋0⦌) :
      P (HomotopyCategory.mk ((arrowEndpoint C i).app (op ⦋0⦌)
        (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌) d))) :=
    h ((arrowEndpoint D i).app (op ⦋0⦌) d)
  let c := (η.postcompose Δ[1]).component w
  have key := hP.prop_of_isPullbackSquare (isPullbackSquare_unit hD he η hη hg w)
    ((uncurry_corner c 1).1.trans hw₁ ▸ h t) ((uncurry_corner c 0).2 ▸ hG 0 _)
    ((uncurry_corner c 1).2 ▸ hG 1 _)
  rwa [(uncurry_corner c 0).1, hw₀] at key

/-- **[HTT Proposition 6.3.6.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=654)(1).** Every
étale geometric morphism is algebraic. -/
theorem GeometricMorphism.IsEtale.isAlgebraic {X Y : SSet.{u + 1}}
    {π : GeometricMorphism.{u, u + 1} X Y} (hπ : π.IsEtale) : π.IsAlgebraic := by
  have := π.sourceTopos.quasicategory_ambient
  have := π.targetTopos.quasicategory_ambient
  have hY := π.targetTopos.connectivityAmbient
  obtain ⟨t, ht⟩ := hY.exists_isFinal
  exact π.isAlgebraic_iff_forall.2 fun P h _ hP x ↦
    IsEtaleInverseImage.prop_of_isStableUnderFiniteLimits hπ hY.isCartesianFibration ht h hP x

end Etale

end

end HigherToposTheory
