module

public import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Presentable.Basic

import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import all HigherToposTheory.Chapter4.LimitSectionCriterion

/-!
# Functors between nerves of ordinary categories

Every functor of ∞-categories between nerves is the nerve of an ordinary functor `F`. We show that
the ∞-categorical properties of `N(F)` which enter the definition of a topos are the ordinary
properties of `F`. The results are used for
[HTT §6.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=657).

## Main results

- `isQuasicategoryLeftAdjoint_nerveMap_iff`: `N(F)` is left adjoint to `N(G)` if and only if `F` is
  left adjoint to `G`.
- `isFullyFaithful_nerveMap_iff`: `N(F)` is fully faithful if and only if `F` is.
- `categoricalEquivalences_nerveMap`: `N(F)` is an equivalence if `F` is.
- `isLeftExact_nerveMap_iff_representablyFlat`: `N(F)` is left exact if and only if `F` is
  representably flat. If the source has finite limits, this means that `F` preserves them
  (`isLeftExact_nerveMap_iff_preservesFiniteLimits`).
- `isColimitDiagram_comp_nerveMap_of_isCardinalAccessible`: if `F` preserves small `κ`-filtered
  colimits, then `N(F)` preserves colimits indexed by small `κ`-filtered simplicial sets.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

variable {A B : Type w} [SmallCategory A] [SmallCategory B]

/-! ### Adjunctions -/

/-- The functor of ordinary categories underlying a map of nerves. -/
def nerveFunctorPreimage (f : nerve A ⟶ nerve B) : A ⥤ B :=
  (nerveFunctor.preimage (X := Cat.of A) (Y := Cat.of B) f).toFunctor

/-- A map of nerves is the nerve of its underlying functor. -/
@[simp]
theorem nerveMap_nerveFunctorPreimage (f : nerve A ⟶ nerve B) :
    nerveMap (nerveFunctorPreimage f) = f :=
  nerveFunctor.map_preimage (X := Cat.of A) (Y := Cat.of B) f

/-- The homotopy category of the nerve of a category is the category. -/
def homotopyCategoryNerveEquivalence (A : Type w) [SmallCategory A] :
    (nerve A).HomotopyCategory ≌ A :=
  Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of A))

/-- The equivalence of the homotopy category of `N(A)` with `A` sends a vertex to its object. -/
@[simp]
theorem homotopyCategoryNerveEquivalence_functor_obj (x : (nerve A) _⦋0⦌) :
    (homotopyCategoryNerveEquivalence A).functor.obj (HomotopyCategory.mk x) = nerveEquiv x :=
  (congrArg (homotopyCategoryNerveEquivalence A).functor.obj
    (nerveAdjunction_unit_vertex x)).symm.trans <|
      congrArg (fun k : nerve A ⟶ nerve A ↦ nerveEquiv (k.app (op ⦋0⦌) x))
        (nerveAdjunction.right_triangle_components (Cat.of A))

private theorem mapHomotopyCategory_nerveMap (F : A ⥤ B) :
    mapHomotopyCategory (nerveMap F) ⋙ (homotopyCategoryNerveEquivalence B).functor =
      (homotopyCategoryNerveEquivalence A).functor ⋙ F :=
  congrArg (·.toFunctor) (nerveFunctorCompHoFunctorIso.hom.naturality F.toCatHom)

private def nerveMapConjIso (F : A ⥤ B) :
    (homotopyCategoryNerveEquivalence A).inverse ⋙ mapHomotopyCategory (nerveMap F) ⋙
      (homotopyCategoryNerveEquivalence B).functor ≅ F :=
  Functor.isoWhiskerLeft _ (eqToIso (mapHomotopyCategory_nerveMap F)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (homotopyCategoryNerveEquivalence A).counitIso F ≪≫
    Functor.leftUnitor F

/-- **Adjunctions of nerves** (HTT Definition 5.2.2.1). The nerves of two functors are adjoint
functors of ∞-categories if and only if the functors are adjoint. -/
theorem isQuasicategoryLeftAdjoint_nerveMap_iff {F : A ⥤ B} {G : B ⥤ A} :
    IsQuasicategoryLeftAdjoint (nerveMap F) (nerveMap G) ↔ Nonempty (F ⊣ G) := by
  refine ⟨fun h ↦ ?_, fun ⟨h⟩ ↦ isQuasicategoryLeftAdjoint_nerveMap h⟩
  obtain ⟨adj⟩ := h.nonempty_adjunction
  let eA := homotopyCategoryNerveEquivalence A
  let eB := homotopyCategoryNerveEquivalence B
  exact ⟨((eA.symm.toAdjunction.comp (adj.comp eB.toAdjunction)).ofNatIsoLeft
    (nerveMapConjIso F)).ofNatIsoRight
      (Functor.associator _ _ _ ≪≫ nerveMapConjIso G)⟩

/-- The nerve of a functor is fully faithful if and only if the functor is. -/
theorem isFullyFaithful_nerveMap_iff {F : A ⥤ B} :
    SimplicialMap.IsFullyFaithful (nerveMap F) ↔ F.Full ∧ F.Faithful := by
  constructor
  · intro h
    obtain ⟨h⟩ := h.ordinary
    have := h.full
    have := h.faithful
    have hF := Functor.FullyFaithful.ofFullyFaithful
      ((homotopyCategoryNerveEquivalence A).inverse ⋙ mapHomotopyCategory (nerveMap F) ⋙
        (homotopyCategoryNerveEquivalence B).functor) |>.ofIso (nerveMapConjIso F)
    exact ⟨hF.full, hF.faithful⟩
  · rintro ⟨_, _⟩
    exact isFullyFaithful_nerveMap (.ofFullyFaithful F)

/-- The nerve of an equivalence of categories is an equivalence of ∞-categories. -/
theorem categoricalEquivalences_nerveMap (F : A ⥤ B) [F.IsEquivalence] :
    categoricalEquivalences (nerveMap F) := by
  have h : ((homotopyCategoryNerveEquivalence A).functor ⋙ F ⋙
      (homotopyCategoryNerveEquivalence B).inverse).IsEquivalence := inferInstance
  have h' : (mapHomotopyCategory (nerveMap F)).IsEquivalence :=
    Functor.isEquivalence_of_iso ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso (mapHomotopyCategory_nerveMap F).symm) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (homotopyCategoryNerveEquivalence B).unitIso.symm ≪≫
      Functor.rightUnitor _)
  exact categoricalEquivalences_of_isFullyFaithful
    (isFullyFaithful_nerveMap (.ofFullyFaithful F)) h'.essSurj

/-! ### Left exact functors -/

private abbrev underProj {C : SSet.{w}} (y : C _⦋0⦌) :
    simplicialUndercategory (SSet.const y : (Δ[0] : SSet.{w}) ⟶ C) ⟶ C :=
  simplicialUndercategoryProjection _

/-- Left exactness is tested on the fibre products with the undercategories of objects. -/
theorem isLeftExact_iff_isKappaCofiltered_pullback {X Y : SSet.{w}} [X.Quasicategory]
    [Y.Quasicategory] (G : X ⟶ Y) :
    IsLeftExact G ↔ ∀ y : Y _⦋0⦌, IsKappaCofiltered (pullback G (simplicialUndercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{w}) ⟶ Y))) Cardinal.aleph0.{w} := by
  have : X.op.Quasicategory := quasicategory_op
  have : Y.op.Quasicategory := quasicategory_op
  have : SSet.opFunctor.{w}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have key (y : Y _⦋0⦌) : IsKappaCofiltered (pullback G (underProj y)) Cardinal.aleph0.{w} ↔
      IsKappaFiltered (pullback (SSet.opFunctor.map G) (simplicialOvercategoryProjection
        (SSet.const (opObjEquiv.symm y) : (Δ[0] : SSet.{w}) ⟶ Y.op))) Cardinal.aleph0.{w} := by
    have hp := (IsPullback.of_hasPullback G (underProj y)).map SSet.opFunctor
    have hq : IsPullback (SSet.opFunctor.map (pullback.fst G (underProj y)))
        (SSet.opFunctor.map (pullback.snd G (underProj y)) ≫ (oppositePointOvercategoryIso y).hom)
        (SSet.opFunctor.map G) (simplicialOvercategoryProjection _) :=
      hp.of_iso (Iso.refl _) (Iso.refl _) (oppositePointOvercategoryIso y) (Iso.refl _)
        (by simp) (by simp) (by simp)
        (by rw [Iso.refl_hom, Category.comp_id, oppositePointOvercategoryIso_projection])
    exact isKappaFiltered_iff_of_iso hq.isoPullback _
  rw [show IsLeftExact G ↔ IsRightExact (SSet.opFunctor.map G) from isKappaLeftExact_iff_op G _]
  constructor
  · intro h y
    exact (key y).2 (h.isKappaFiltered_pullback_simplicialOvercategoryProjection _)
  · intro h
    refine isKappaRightExact_of_isKappaFiltered_pullback_simplicialOvercategoryProjection
      Cardinal.isRegular_aleph0 _ fun y ↦ ?_
    obtain ⟨y, rfl⟩ := opObjEquiv.symm.surjective y
    exact (key y).1 (h y)

/-- **Left exact functors between nerves** (HTT Definition 5.3.2.1 and Remark 5.3.2.2). The nerve of
a functor `F` is left exact if and only if `F` is representably flat: for every object `d` the
category of arrows `d ⟶ F c` is cofiltered. No finite limits are assumed. -/
theorem isLeftExact_nerveMap_iff_representablyFlat {F : A ⥤ B} :
    IsLeftExact (nerveMap F) ↔ RepresentablyFlat F := by
  have key (d : B) : IsKappaCofiltered (pullback (nerveMap F) (simplicialUndercategoryProjection
      (SSet.const (nerveVertex d) : (Δ[0] : SSet.{w}) ⟶ nerve B))) Cardinal.aleph0.{w} ↔
        CategoryTheory.IsCofiltered (StructuredArrow d F) := by
    refine (isKappaFiltered_iff_of_iso (SSet.opFunctor.mapIso (nerveStructuredArrowIso F d).symm ≪≫
      (nerveOpIso _).symm) _).trans ?_
    refine isFiltered_nerve_iff_ordinary.trans ?_
    exact ⟨fun h ↦ isCofiltered_of_isFiltered_op _, fun h ↦ inferInstance⟩
  rw [isLeftExact_iff_isKappaCofiltered_pullback]
  constructor
  · exact fun h ↦ ⟨fun d ↦ (key d).1 (h _)⟩
  · intro h y
    obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective y
    exact (key d).2 (h.cofiltered d)

/-- If `A` has finite limits, then the nerve of a functor `F : A ⥤ B` is left exact if and only if
`F` preserves finite limits. -/
theorem isLeftExact_nerveMap_iff_preservesFiniteLimits [HasFiniteLimits A] {F : A ⥤ B} :
    IsLeftExact (nerveMap F) ↔ PreservesFiniteLimits F := by
  rw [isLeftExact_nerveMap_iff_representablyFlat]
  exact ⟨fun h ↦ preservesFiniteLimits_of_flat F, fun h ↦ flat_of_preservesFiniteLimits F⟩

/-! ### Filtered colimits -/

/-- Every cocone of a diagram `N(I) ⟶ N(C)` of ∞-categories comes from an ordinary cocone. -/
private theorem exists_cocone_nerveCoconeDiagram_eq {I : Type w} [SmallCategory I] (F : I ⥤ A)
    (q : simplicialJoin (nerve I) (Δ[0] : SSet.{w}) ⟶ nerve A)
    (hq : simplicialJoinInl _ _ ≫ q = nerveMap F) : ∃ c : Cocone F, nerveCoconeDiagram c = q := by
  let x := (simplicialUndercategoryVertexEquiv (nerveMap F)).symm ⟨q, hq⟩
  obtain ⟨c, hc⟩ := (nerveEquiv.symm.trans
    (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
      ((nerveCoconeIso F).hom.app (op ⦋0⦌))))).surjective x
  refine ⟨c, ?_⟩
  rw [nerveCoconeDiagram_eq_vertexEquiv]
  have hc' : ((nerveCoconeIso F).hom.app (op ⦋0⦌)) (nerveEquiv.symm c) = x := hc
  rw [hc', Equiv.apply_symm_apply]

/-- The nerve of a cocone is compatible with functors. -/
private theorem nerveCoconeDiagram_nerveMap {I : Type w} [SmallCategory I] {D : I ⥤ A}
    (c : Cocone D) (F : A ⥤ B) :
    nerveCoconeDiagram c ≫ nerveMap F = nerveCoconeDiagram (F.mapCocone c) := by
  have h : simplicialJoinInl _ _ ≫ nerveCoconeDiagram c ≫ nerveMap F = nerveMap (D ⋙ F) := by
    rw [nerveCoconeDiagram_inl_assoc]
    rfl
  obtain ⟨d, hd⟩ := exists_cocone_nerveCoconeDiagram_eq (D ⋙ F) _ h
  have hpt : d.pt = F.obj c.pt := by
    have h₁ := nerveCoconeDiagram_inr d
    rw [hd, nerveCoconeDiagram_inr_assoc] at h₁
    have h₂ := h₁.symm.trans (SSet.yonedaEquiv_symm_comp (X := nerve A) (n := ⦋0⦌)
      (nerveEquiv.symm c.pt) (nerveMap F))
    exact nerveEquiv.symm.injective
      ((SSet.yonedaEquiv.symm.injective h₂).trans (nerveMap_app_mk₀ F c.pt))
  have hleg (i : I) : ComposableArrows.mk₁ (d.ι.app i) =
      ComposableArrows.mk₁ ((F.mapCocone c).ι.app i) := by
    rw [← nerveCoconeDiagram_leg, hd, ← Category.assoc, SSet.yonedaEquiv_comp,
      nerveCoconeDiagram_leg]
    exact nerveMap_app_mk₁ _ _
  rw [← hd]
  congr 1
  obtain ⟨x, η⟩ := d
  change x = F.obj c.pt at hpt
  subst hpt
  refine congrArg (Cocone.mk (F.obj c.pt)) ?_
  ext i
  exact (Arrow.mk_inj _ _).1 (ComposableArrows.arrowEquiv.symm.injective (hleg i))

/-- The nerve of a functor which preserves colimits of shape `I` preserves colimit diagrams of
every shape `K` which receives a cofinal map from `N(I)`. -/
theorem IsCofinal.isColimitDiagram_comp_nerveMap {I : Type w} [SmallCategory I] {K : SSet.{w}}
    {i : nerve I ⟶ K} (hi : IsCofinal i) (F : A ⥤ B) [PreservesColimitsOfShape I F]
    {c : simplicialRightCone K ⟶ nerve A} (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ nerveMap F) := by
  let D : I ⥤ A := nerveFunctorPreimage (i ≫ simplicialJoinInl _ _ ≫ c)
  obtain ⟨t, ht⟩ := exists_cocone_nerveCoconeDiagram_eq D (simplicialRightConeFunctor.map i ≫ c)
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (simplicialJoinInl_naturality _ _))).trans
      ((Category.assoc _ _ _).trans (nerveMap_nerveFunctorPreimage _).symm))
  obtain ⟨h₁⟩ := (isColimitDiagram_nerveCoconeDiagram_iff t).1
    (ht ▸ (hi.isColimitDiagram_reindex_iff c).2 hc)
  have h₂ : simplicialRightConeFunctor.map i ≫ c ≫ nerveMap F =
      nerveCoconeDiagram (F.mapCocone t) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ nerveMap F) ht.symm).trans (nerveCoconeDiagram_nerveMap t F))
  exact (hi.isColimitDiagram_reindex_iff _).1
    (h₂ ▸ (isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨isColimitOfPreserves F h₁⟩)

end

noncomputable section

/-- **Accessible functors of ordinary categories.** The nerve of a `κ`-accessible functor preserves
the colimits of all small `κ`-filtered diagrams of ∞-categories. -/
theorem isColimitDiagram_comp_nerveMap_of_isCardinalAccessible {A B : Type (max u v)}
    [SmallCategory A] [SmallCategory B] {κ : Cardinal.{u}} [Fact κ.IsRegular] (F : A ⥤ B)
    [F.IsCardinalAccessible κ] {K : SSet.{max u v}} [FunctorToTypes.Small.{u} K]
    (hK : IsKappaFiltered K κ) {c : simplicialRightCone K ⟶ nerve A} (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ nerveMap F) := by
  let eK := IndAmbient.shrinkLiftIso.{u, v} K
  have hK' : IsKappaFiltered (FunctorToTypes.shrink.{u} K) κ := by
    rw [isKappaFiltered_iff_shared, ← LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff,
      ← isKappaFiltered_iff_shared]
    exact (isKappaFiltered_iff_of_iso eK κ).2 hK
  obtain ⟨P, _, j, hP, hj⟩ := exists_cofinal_filteredPoset hK'
  have : IsCardinalFiltered P κ := isCardinalFiltered_preorder _ _ fun ι f hι ↦ by
    obtain ⟨b, hb⟩ := hP (Set.range f)
      ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 (Cardinal.mk_range_le.trans_lt hι))
    exact ⟨b, fun i ↦ hb _ ⟨i, rfl⟩⟩
  have := F.preservesColimitsOfShape_of_isCardinalAccessible κ P
  have : PreservesColimitsOfShape (AsSmall.{v} P) F := preservesColimitsOfShape_of_equiv
    AsSmall.equiv F
  have hj' : IsCofinal ((nerveAsSmallIso.{u, u, v} P).inv ≫ (SSet.uliftFunctor.{v, u}).map j ≫
      eK.hom) :=
    IsCofinal.comp (isCofinal_of_isIso _)
      (IsCofinal.comp ((isCofinal_cofinalLift_iff j).2 hj) (isCofinal_of_isIso _))
  exact hj'.isColimitDiagram_comp_nerveMap F hc

end

end HigherToposTheory
