module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import LeanFormalizations.Quasicategories.ArrowHomotopyComparison

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import HigherToposTheory.Chapter1.SimplicialMappingPathComparison
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter6.SpacesPullbacks
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams

/-!
# Points of spaces in the homotopy category

In the quasicategory `spaces` of Kan complexes, a morphism from the one-point space to a space `Y`
is determined, in the homotopy category, by the path component of the point of `Y` that it picks.
This is the part of the Yoneda lemma for the point that is needed to construct points of pullbacks
of spaces from compatible points.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalClosed
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse arrowEndpoint
  curry_arrowEndpoint exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The edges of `spaces` given by maps of Kan complexes compose in the homotopy category. -/
theorem homMk_spacesEdgeOfHom_comp {X Y Z : KanCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homMk (spacesEdgeOfHom (f ≫ g)) = homMk (spacesEdgeOfHom f) ≫ homMk (spacesEdgeOfHom g) := by
  let N := ordinaryToSimplicialNerve KanCat.{u}
  let σ := N.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)
  refine (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk σ ?_ ?_ ?_)).symm
  · exact (SSet.δ_naturality_apply N 2 _).symm.trans (congrArg (N.app _) (nerve.δ₂_mk₂_eq f g))
  · exact (SSet.δ_naturality_apply N 0 _).symm.trans (congrArg (N.app _) (nerve.δ₀_mk₂_eq f g))
  · exact (SSet.δ_naturality_apply N 1 _).symm.trans (congrArg (N.app _) (nerve.δ₁_mk₂_eq f g))

/-- The edge of the identity map is the identity in the homotopy category. -/
theorem homMk_spacesEdgeOfHom_id (X : KanCat.{u}) :
    homMk (spacesEdgeOfHom (𝟙 X)) = 𝟙 _ := by
  have h : Edge.id (spaces.ofKan X) = spacesEdgeOfHom (𝟙 X) := by
    apply Edge.ext
    change spaces.{u}.σ 0 (spaces.ofKan X) = (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _
    have h₀ : (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋0⦌) (ComposableArrows.mk₀ X) =
        spaces.ofKan X := spaces.vertexEquiv.injective rfl
    rw [← nerve.σ₀_mk₀_eq, ← h₀]
    exact (SSet.σ_naturality_apply (ordinaryToSimplicialNerve KanCat.{u}) 0 _).symm
  rw [← h, HomotopyCategory.homMk_id]

/-- A homotopy equivalence of Kan complexes is an equivalence in `spaces`. -/
theorem isIso_homMk_spacesEdgeOfHom {X Y : KanCat.{u}} (f : X ⟶ Y)
    (hf : HasSimplicialHomotopyInverse f.hom) : IsIso (homMk (spacesEdgeOfHom f)) := by
  let : X.obj.KanComplex := X.property
  let : Y.obj.KanComplex := Y.property
  have h := spacesEdge_eq_spacesEdgeOfHom f.hom
  have h' : IsIso (homMk (spacesEdge f.hom)) := by
    rw [← isTruncatedMorphism_neg_two_iff_isIso, isTruncatedMorphism_spacesEdge_iff,
      isTruncatedKanMap_neg_two_iff]
    exact hf
  rw [h] at h'
  exact h'

/-- The map from the one-point space at a point. -/
abbrev pointHom {Y : KanCat.{u}} (y : Y.obj _⦋0⦌) : onePointSpace.{u} ⟶ Y :=
  ObjectProperty.homMk (SSet.const y)

/-- The two endpoint evaluations of the path space of a Kan complex agree in the homotopy category
of spaces, since both are inverse to the constant paths. -/
private theorem homMk_spacesEdgeOfHom_arrowEndpoint (Y : KanCat.{u}) :
    letI : Y.obj.KanComplex := Y.property
    homMk (spacesEdgeOfHom (Y := Y) (X := KanCat.of ((ihom (Δ[1] : SSet.{u})).obj Y.obj))
      (ObjectProperty.homMk (arrowEndpoint Y.obj 0))) =
    homMk (spacesEdgeOfHom (Y := Y) (X := KanCat.of ((ihom (Δ[1] : SSet.{u})).obj Y.obj))
      (ObjectProperty.homMk (arrowEndpoint Y.obj 1))) := by
  let : Y.obj.KanComplex := Y.property
  let P : KanCat.{u} := KanCat.of ((ihom (Δ[1] : SSet.{u})).obj Y.obj)
  let ev (i : Fin 2) : P ⟶ Y := ObjectProperty.homMk (arrowEndpoint Y.obj i)
  let c : Y ⟶ P := ObjectProperty.homMk (SimplicialMappingPath.constantPath Y.obj)
  have hc (i : Fin 2) : c ≫ ev i = 𝟙 Y :=
    ObjectProperty.hom_ext _ (SimplicialMappingPath.constantPath_endpoint Y.obj i)
  have h₀ := homMk_spacesEdgeOfHom_comp c (ev 0)
  have h₁ := homMk_spacesEdgeOfHom_comp c (ev 1)
  rw [hc, homMk_spacesEdgeOfHom_id] at h₀ h₁
  have := isIso_homMk_spacesEdgeOfHom (ev 0)
    (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (LeanFormalizations.Quasicategories.rlp_monomorphisms_sourceEndpoint Y.obj))
  have hc' : homMk (spacesEdgeOfHom c) = inv (homMk (spacesEdgeOfHom (ev 0))) :=
    (cancel_mono (homMk (spacesEdgeOfHom (ev 0)))).1 (h₀.symm.trans (IsIso.inv_hom_id _).symm)
  change homMk (spacesEdgeOfHom (ev 0)) = homMk (spacesEdgeOfHom (ev 1))
  rw [← Category.comp_id (homMk (spacesEdgeOfHom (ev 0))), h₁, hc', IsIso.hom_inv_id_assoc]

private theorem homMk_pointHom_eq_of_edge {Y : KanCat.{u}} {y y' : Y.obj _⦋0⦌} (e : Edge y y') :
    homMk (spacesEdgeOfHom (pointHom y)) = homMk (spacesEdgeOfHom (pointHom y')) := by
  let : Y.obj.KanComplex := Y.property
  let P : KanCat.{u} := KanCat.of ((ihom (Δ[1] : SSet.{u})).obj Y.obj)
  let ev (i : Fin 2) : P ⟶ Y := ObjectProperty.homMk (arrowEndpoint Y.obj i)
  let γ : onePointSpace.{u} ⟶ P := ObjectProperty.homMk
    (curry (CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm e.edge))
  have hγ (i : Fin 2) (z : Y.obj _⦋0⦌)
      (hz : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = z) :
      γ ≫ ev i = pointHom z := by
    refine ObjectProperty.hom_ext _ ?_
    change curry _ ≫ arrowEndpoint Y.obj i = SSet.const z
    rw [curry_arrowEndpoint, LeanFormalizations.Quasicategories.leftCylinderEndpoint,
      ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp, hz]
  have h₀ : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = y := by
    have h := congrArg SSet.yonedaEquiv
      (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y))
    simpa only [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h
  have h₁ : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y' := by
    have h := congrArg SSet.yonedaEquiv
      (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y'))
    simpa only [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h
  rw [← hγ 0 y h₀, ← hγ 1 y' h₁, homMk_spacesEdgeOfHom_comp, homMk_spacesEdgeOfHom_comp]
  exact congrArg (homMk (spacesEdgeOfHom γ) ≫ ·) (homMk_spacesEdgeOfHom_arrowEndpoint Y)

/-- **Maps from the point.** Two points of a Kan complex in the same path component give the same
morphism from the one-point space in the homotopy category of spaces. -/
theorem homMk_spacesEdgeOfHom_pointHom_eq {Y : KanCat.{u}} {y y' : Y.obj _⦋0⦌}
    (h : π₀.mk y = π₀.mk y') :
    homMk (spacesEdgeOfHom (pointHom y)) = homMk (spacesEdgeOfHom (pointHom y')) := by
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    exact homMk_pointHom_eq_of_edge e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A map from the one-point space is constant at its value. -/
theorem eq_pointHom {Y : KanCat.{u}} (f : onePointSpace.{u} ⟶ Y) :
    f = pointHom (f.hom.app (op ⦋0⦌) PUnit.unit) := by
  refine ObjectProperty.hom_ext _ ?_
  ext ⟨n⟩ x
  change f.hom.app _ x = Y.obj.map (SimplexCategory.const n ⦋0⦌ 0).op _
  exact ConcreteCategory.congr_hom (f.hom.naturality (SimplexCategory.const n ⦋0⦌ 0).op)
    PUnit.unit

/-- **Points of spaces in the homotopy category.** Two morphisms from the one-point space to a
space `y` are equal in the homotopy category as soon as the points they pick lie in the same path
component. -/
theorem homMk_eq_of_π₀_mk_eq {y : spaces.{u} _⦋0⦌} (e e' : Edge (spaces.ofKan onePointSpace) y)
    (h : π₀.mk ((spacesHom e).hom.app (op ⦋0⦌) PUnit.unit) =
      π₀.mk ((spacesHom e').hom.app (op ⦋0⦌) PUnit.unit)) :
    homMk e = homMk e' := by
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  change Edge (spaces.ofKan onePointSpace) (spaces.ofKan Y) at e e'
  rw [← spacesEdgeOfHom_spacesHom e, ← spacesEdgeOfHom_spacesHom e', eq_pointHom (spacesHom e),
    eq_pointHom (spacesHom e')]
  exact homMk_spacesEdgeOfHom_pointHom_eq h

/-- Every point of a space is picked by an edge from the one-point space. -/
theorem exists_edge_onePointSpace (y : spaces.{u} _⦋0⦌) (b : (spaces.vertexEquiv y).obj _⦋0⦌) :
    ∃ e : Edge (spaces.ofKan onePointSpace) y, (spacesHom e).hom.app (op ⦋0⦌) PUnit.unit = b := by
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  change Y.obj _⦋0⦌ at b
  refine ⟨spacesEdgeOfHom (pointHom b), ?_⟩
  change (spacesHom (spacesEdgeOfHom (pointHom b))).hom.app _ PUnit.unit = b
  rw [spacesHom_spacesEdgeOfHom]
  change Y.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
  rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
  rfl

private theorem π₀_mk_comp {x y z : spaces.{u} _⦋0⦌} {e₁ : Edge x y} {e₂ : Edge y z}
    {e₃ : Edge x z} (h : homMk e₃ = homMk e₁ ≫ homMk e₂) (c : (spaces.vertexEquiv x).obj _⦋0⦌) :
    π₀.mk ((spacesHom e₃).hom.app (op ⦋0⦌) c) =
      π₀.mk ((spacesHom e₂).hom.app (op ⦋0⦌) ((spacesHom e₁).hom.app (op ⦋0⦌) c)) := by
  have h' : spacesπ₀.map (homMk e₃) (π₀.mk c) =
      spacesπ₀.map (homMk e₂) (spacesπ₀.map (homMk e₁) (π₀.mk c)) := by
    rw [h, Functor.map_comp]
    rfl
  refine ((mapπ₀_mk _ c).symm.trans (spacesπ₀_map_homMk e₃ _).symm).trans (h'.trans ?_)
  refine (congrArg (spacesπ₀.map (homMk e₂)) ((spacesπ₀_map_homMk e₁ _).trans
    (mapπ₀_mk _ c))).trans ((spacesπ₀_map_homMk e₂ _).trans (mapπ₀_mk _ _))

/-- **Points of a pullback of spaces.** Let `F` be a Cartesian edge of `Fun(Δ¹, spaces)` for the
target projection, that is, a pullback square of spaces. A point of the apex exists as soon as there
are points of the two other corners with images in the same path component of the base. -/
theorem nonempty_vertex_of_isCartesianEdge
    {s v : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) _⦋0⦌}
    (F : Edge s v)
    (hF : IsCartesianEdge (arrowEndpoint spaces.{u} 1) (SSet.yonedaEquiv.symm F.edge))
    (a : (spaces.vertexEquiv ((arrowEndpoint spaces.{u} 1).app (op ⦋0⦌) s)).obj _⦋0⦌)
    (b : (spaces.vertexEquiv ((arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) v)).obj _⦋0⦌)
    (h : π₀.mk ((spacesHom (F.map (arrowEndpoint spaces.{u} 1))).hom.app (op ⦋0⦌) a) =
      π₀.mk ((spacesHom (evaluatedEdge v)).hom.app (op ⦋0⦌) b)) :
    Nonempty ((spaces.vertexEquiv ((arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) s)).obj _⦋0⦌) := by
  obtain ⟨ea, ha⟩ := exists_edge_onePointSpace _ a
  obtain ⟨eb, hb⟩ := exists_edge_onePointSpace _ b
  obtain ⟨e₁, he₁⟩ : ∃ e : Edge (spaces.ofKan onePointSpace)
      ((arrowEndpoint spaces.{u} 1).app (op ⦋0⦌) v), homMk e = homMk eb ≫ arr v :=
    exists_edge_of_homotopyCategory_hom (homMk eb ≫ arr v)
  obtain ⟨e₂, he₂⟩ : ∃ e : Edge (spaces.ofKan onePointSpace)
      ((arrowEndpoint spaces.{u} 1).app (op ⦋0⦌) v),
        homMk e = homMk ea ≫ homMk (F.map (arrowEndpoint spaces.{u} 1)) :=
    exists_edge_of_homotopyCategory_hom (homMk ea ≫ homMk (F.map (arrowEndpoint spaces.{u} 1)))
  obtain ⟨χ, -, -⟩ := exists_hom_to_pullback F hF (homMk ea) (homMk eb) (by
    rw [← he₁, ← he₂]
    refine homMk_eq_of_π₀_mk_eq e₁ e₂ ?_
    refine (π₀_mk_comp he₁ PUnit.unit).trans (Eq.trans ?_ (π₀_mk_comp he₂ PUnit.unit).symm)
    rw [hb, ha]
    exact h.symm)
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom χ
  exact (nonempty_edge_onePointSpace_iff _).1 ⟨e⟩

/-- `nonempty_vertex_of_isCartesianEdge` with the corners and edges of the square given up to
equations. -/
theorem nonempty_vertex_of_isCartesianEdge_ofEq
    {s v : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) _⦋0⦌}
    (F : Edge s v)
    (hF : IsCartesianEdge (arrowEndpoint spaces.{u} 1) (SSet.yonedaEquiv.symm F.edge))
    {y₀ y₁ y₂ y₃ : spaces.{u} _⦋0⦌} (h₀ : (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) s = y₀)
    (h₁ : (arrowEndpoint spaces.{u} 1).app (op ⦋0⦌) s = y₁)
    (h₂ : (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) v = y₂)
    (h₃ : (arrowEndpoint spaces.{u} 1).app (op ⦋0⦌) v = y₃)
    {e₁ : Edge y₁ y₃} {e₂ : Edge y₂ y₃} (he₁ : e₁.edge = (F.map (arrowEndpoint spaces.{u} 1)).edge)
    (he₂ : e₂.edge = (arrowVertexEdge v).edge)
    (a : (spaces.vertexEquiv y₁).obj _⦋0⦌) (b : (spaces.vertexEquiv y₂).obj _⦋0⦌)
    (h : π₀.mk ((spacesHom e₁).hom.app (op ⦋0⦌) a) = π₀.mk ((spacesHom e₂).hom.app (op ⦋0⦌) b)) :
    Nonempty ((spaces.vertexEquiv y₀).obj _⦋0⦌) := by
  subst h₀ h₁ h₂ h₃
  rw [Edge.ext he₁, Edge.ext he₂, arrowVertexEdge_eq_evaluatedEdge] at h
  exact nonempty_vertex_of_isCartesianEdge F hF a b h

/-- The square of a Cartesian edge commutes on points, up to path components. -/
theorem π₀_mk_square {s v : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) _⦋0⦌} (F : Edge s v)
    (c : (spaces.vertexEquiv ((arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) s)).obj _⦋0⦌) :
    π₀.mk ((spacesHom (F.map (arrowEndpoint spaces.{u} 1))).hom.app (op ⦋0⦌)
      ((spacesHom (evaluatedEdge s)).hom.app (op ⦋0⦌) c)) =
    π₀.mk ((spacesHom (evaluatedEdge v)).hom.app (op ⦋0⦌)
      ((spacesHom (F.map (arrowEndpoint spaces.{u} 0))).hom.app (op ⦋0⦌) c)) := by
  have h : spacesπ₀.map (homMk (F.map (arrowEndpoint spaces.{u} 1)))
      (spacesπ₀.map (arr s) (π₀.mk c)) =
      spacesπ₀.map (arr v)
        (spacesπ₀.map (homMk (F.map (arrowEndpoint spaces.{u} 0))) (π₀.mk c)) := by
    have := congrArg (fun k ↦ spacesπ₀.map k (π₀.mk c)) (arr_square F)
    simp only [Functor.map_comp] at this
    exact this.symm
  refine Eq.trans ?_ (h.trans ?_)
  · exact ((mapπ₀_mk _ _).symm.trans (congrArg _ (mapπ₀_mk _ c).symm)).trans
      ((congrArg _ (spacesπ₀_map_homMk _ _).symm).trans (spacesπ₀_map_homMk _ _).symm)
  · exact ((congrArg _ (spacesπ₀_map_homMk _ _)).trans (spacesπ₀_map_homMk _ _)).trans
      ((congrArg _ (mapπ₀_mk _ c)).trans (mapπ₀_mk _ _))

/-! ### Components of zero-truncated spaces -/

/-- A `0`-truncated space is equivalent to the discrete space of its path components. -/
private theorem zeroTruncatedSpace_iso_discreteKan {y : spaces.{u} _⦋0⦌}
    (hy : IsTruncatedObject 0 y) :
    ∃ A : Type u, Nonempty (HomotopyCategory.mk y ≅ .mk (spaces.ofKan (discreteKan A))) := by
  obtain ⟨Y, rfl⟩ : ∃ Y, spaces.ofKan Y = y := ⟨_, spaces.ofKan_vertexEquiv y⟩
  have : Y.obj.KanComplex := Y.property
  have h := isHomotopyTruncated_zero_iff_componentLabel.1
    ((isTruncatedObject_spaces_iff 0 Y.obj).1 hy)
  let f : Y ⟶ discreteKan (π₀ Y.obj) := ObjectProperty.homMk (componentLabel Y.obj)
  have := isIso_homMk_spacesEdgeOfHom f h
  exact ⟨_, ⟨asIso (homMk (spacesEdgeOfHom f))⟩⟩

/-- Morphisms to a `0`-truncated space are the maps on path components. -/
private theorem zeroTruncatedSpace_components_map_bijective {x y : spaces.{u} _⦋0⦌}
    (hy : IsTruncatedObject 0 y) :
    Function.Bijective fun f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y ↦ spacesπ₀.map f := by
  obtain ⟨A, ⟨e⟩⟩ := zeroTruncatedSpace_iso_discreteKan hy
  have h₁ : Function.Bijective fun f : HomotopyCategory.mk x ⟶
      HomotopyCategory.mk (spaces.ofKan (discreteKan A)) ↦ spacesπ₀.map f := by
    constructor
    · intro f g h
      exact (bijective_spacesπ₀_map rfl).1 (funext fun c ↦ ConcreteCategory.congr_hom h c)
    · intro φ
      obtain ⟨f, hf⟩ := (bijective_spacesπ₀_map (x := x) (A := A) rfl).2 fun c ↦ φ c
      exact ⟨f, by ext c; exact congrFun hf c⟩
  have h₂ := h₁.comp ((Iso.refl _).homCongr e).bijective
  refine (Function.Bijective.of_comp_iff'
    ((Iso.refl _).homCongr (spacesπ₀.mapIso e)).bijective _).1 ?_
  convert h₂ using 1
  funext f
  simp [Iso.homCongr_apply]

/-- The component functor on the homotopy category of zero-truncated spaces
is an equivalence with the category of types. -/
theorem isEquivalence_truncatedObjects_zero_spaces_components :
    (mapHomotopyCategory (truncatedObjects 0 spaces.{u}).ι ⋙ spacesπ₀).IsEquivalence := by
  obtain ⟨hι⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 spaces.{u})).ordinary
  have hff : (mapHomotopyCategory (truncatedObjects 0 spaces.{u}).ι ⋙ spacesπ₀).FullyFaithful :=
    ((Functor.FullyFaithful.nonempty_iff_map_bijective
      (mapHomotopyCategory (truncatedObjects 0 spaces.{u}).ι ⋙ spacesπ₀)).2 fun X Y ↦
      (zeroTruncatedSpace_components_map_bijective
        ((mem_fullSubcategory_obj_zero (truncatedObjectProperty 0 spaces.{u}) _).1
          (HomotopyCategory.objEquiv Y).property)).comp
        (hι.map_bijective X Y)).some
  refine ⟨hff.faithful, hff.full, ⟨fun A ↦ ?_⟩⟩
  exact ⟨.mk ⟨spaces.ofKan (discreteKan A), (mem_fullSubcategory_obj_zero _ _).2
    ((isTruncatedObject_spaces_iff 0 (discreteKan A).obj).2
      (isHomotopyTruncated_zero_const A))⟩, ⟨(π₀DiscreteKanEquiv A).toIso⟩⟩

end

end HigherToposTheory
