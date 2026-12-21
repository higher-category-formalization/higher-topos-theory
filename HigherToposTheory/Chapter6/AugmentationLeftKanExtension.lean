module

public import HigherToposTheory.Chapter4.LeftKanExtensionAtObject
public import HigherToposTheory.Chapter6.AugmentedSimplicialObjects
public import HigherToposTheory.Chapter1.AugmentedOrdinalCuts
import all HigherToposTheory.Chapter1.AugmentedOrdinalCuts
import all HigherToposTheory.Chapter2.OrdinaryNerveRightMapping
import HigherToposTheory.Chapter2.RightMappingComparison
import all HigherToposTheory.Chapter4.CategoricalIntervals
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# The augmentation of the left Kan extension of a parallel pair

[HTT Lemma 6.1.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=577),
April 9, 2017, printed p. 559. The inclusion is the opposite nerve of the
category of injective maps in degrees `-1`, `0` and `1` defined on p. 558.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The three augmented ordinals in the indexing category `I` of HTT §6.1.4. -/
inductive AugmentedParallelPair
  | minusOne | degreeZero | degreeOne

namespace AugmentedParallelPair

/-- Interpret the three objects as the original augmented ordinals. -/
@[expose] def ordinal (a : AugmentedParallelPair) : AugmentedSimplexCategory :=
  match a with
  | .minusOne => WithInitial.star
  | .degreeZero => WithInitial.of ⦋0⦌
  | .degreeOne => WithInitial.of ⦋1⦌

private theorem vertexMap_comp {a b c : AugmentedSimplexCategory}
    (f : a ⟶ b) (g : b ⟶ c) (i : Fin (augmentedOrdinalSize a)) :
    augmentedOrdinalMapEquiv a c (f ≫ g) i =
      augmentedOrdinalMapEquiv b c g (augmentedOrdinalMapEquiv a b f i) := by
  cases a with
  | star => exact i.elim0
  | of a =>
    cases b with
    | star => exact (WithInitial.false_of_to_star f).elim
    | of b =>
      cases c with
      | star => exact (WithInitial.false_of_to_star g).elim
      | of c => rfl

/-- The arrows of `I` are precisely the injective maps of the augmented ordinals. -/
instance : SmallCategory AugmentedParallelPair where
  Hom a b := {f : a.ordinal ⟶ b.ordinal // Function.Injective (augmentedOrdinalMapEquiv _ _ f)}
  id a := ⟨𝟙 _, by
    cases a with
    | minusOne => exact fun i => i.elim0
    | degreeZero => exact fun _ _ h => h
    | degreeOne => exact fun _ _ h => h⟩
  comp f g := ⟨f.val ≫ g.val, fun i j h => f.property (g.property (by
    simpa only [vertexMap_comp] using h))⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- The inclusion into the augmented simplex category. -/
@[expose] def inclusion : AugmentedParallelPair ⥤ AugmentedSimplexCategory where
  obj := ordinal
  map f := f.val

/-- The opposite-nerve source of the left Kan extension in HTT Lemma 6.1.4.8. -/
@[expose] def index : SSet.{u} :=
  nerve (AsSmall.{u} AugmentedParallelPair)ᵒᵖ

/-- The ordinary functor underlying the inclusion of opposite nerves. -/
@[expose] def oppositeInclusion :
    (AsSmall.{u} AugmentedParallelPair)ᵒᵖ ⥤ (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  (AsSmall.down ⋙ inclusion ⋙ AsSmall.up).op

/-- The literal inclusion of opposite nerves used for the left Kan extension. -/
@[expose] def indexInclusion : index.{u} ⟶ augmentedSimplicialObjectIndex.{u} :=
  nerveMap oppositeInclusion

/-- The two degrees at the ends of the augmentation arrow, ordered from source to target. -/
@[expose] def augmentationObject (i : Fin 2) : AugmentedParallelPair :=
  if i = 0 then .degreeZero else .minusOne

/-- From the empty or singleton ordinal every vertex map is injective. -/
@[expose] def augmentationHomEquiv (i : Fin 2) (a : AugmentedParallelPair) :
    (augmentationObject i ⟶ a) ≃ ((augmentationObject i).ordinal ⟶ a.ordinal) where
  toFun := inclusion.map
  invFun f := ⟨f, by
    fin_cases i
    · intro j k _
      change Fin 1 at j k
      exact Subsingleton.elim j k
    · exact fun j => j.elim0⟩
  left_inv f := Subtype.ext rfl
  right_inv _ := rfl

/-- The incoming hom comparison at an endpoint in the opposite category. -/
@[expose] def incomingHomEquiv (i : Fin 2) (a : (AsSmall.{u} AugmentedParallelPair)ᵒᵖ) :
    (a ⟶ op ⟨augmentationObject i⟩) ≃
      (oppositeInclusion.obj a ⟶ oppositeInclusion.obj (op ⟨augmentationObject i⟩)) where
  toFun := oppositeInclusion.map
  invFun f := (AsSmall.up.map ((augmentationHomEquiv i (AsSmall.down.obj a.unop)).symm f.unop.down)).op
  left_inv f := by
    apply Quiver.Hom.unop_inj
    exact congrArg AsSmall.up.map ((augmentationHomEquiv i (AsSmall.down.obj a.unop)).left_inv f.unop.down)
  right_inv f := by
    apply Quiver.Hom.unop_inj
    exact congrArg AsSmall.up.map ((augmentationHomEquiv i (AsSmall.down.obj a.unop)).right_inv f.unop.down)

/-- The comparison of comma categories at either endpoint of the augmentation. -/
@[expose] def augmentationComma (i : Fin 2) :
    Over (op ⟨augmentationObject i⟩ : (AsSmall.{u} AugmentedParallelPair)ᵒᵖ) ⥤
      CostructuredArrow oppositeInclusion (oppositeInclusion.obj (op ⟨augmentationObject i⟩)) :=
  CostructuredArrow.post (𝟭 _) oppositeInclusion _

set_option backward.isDefEq.respectTransparency false in
instance (i : Fin 2) : (augmentationComma.{u} i).IsEquivalence where
  faithful := ⟨by
    intro a b f g h
    apply CostructuredArrow.ext
    exact congrArg (fun k : (augmentationComma i).obj a ⟶ (augmentationComma i).obj b => k.left) h⟩
  full := ⟨fun f => ⟨CostructuredArrow.homMk f.left
    (by
      rw [CategoryTheory.Functor.id_map]
      apply (incomingHomEquiv i _).injective
      change oppositeInclusion.map (_ ≫ _) = _
      rw [CategoryTheory.Functor.map_comp]
      exact f.w), by
      ext
      rfl⟩⟩
  essSurj := ⟨fun a => ⟨Over.mk ((incomingHomEquiv i a.left).symm a.hom),
    ⟨CostructuredArrow.isoMk (Iso.refl _) (by
      change oppositeInclusion.map (𝟙 a.left) ≫ a.hom =
        oppositeInclusion.map ((incomingHomEquiv i a.left).symm a.hom)
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact ((incomingHomEquiv i a.left).apply_symm_apply a.hom).symm)⟩⟩⟩

/-- The original arrow `[0] → [-1]` in the opposite nerve of `I`. -/
@[expose] def augmentationIndex : (Δ[1] : SSet.{u}) ⟶ index.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁
    ((AsSmall.up.map ((augmentationHomEquiv 1 .degreeZero).symm (WithInitial.homTo ⦋0⦌))).op))

/-- The degree-zero augmentation arrow in the opposite augmented simplex nerve. -/
@[expose] def _root_.HigherToposTheory.augmentedSimplicialObjectAugmentation :
    (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectIndex.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ((AsSmall.up.map (WithInitial.homTo ⦋0⦌)).op))

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion carries the original augmentation arrow to the ambient augmentation arrow. -/
@[reassoc] theorem augmentationIndex_inclusion :
    augmentationIndex.{u} ≫ indexInclusion = augmentedSimplicialObjectAugmentation := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, augmentationIndex, augmentedSimplicialObjectAugmentation,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact nerveMap_app_mk₁ oppositeInclusion _

private theorem isIso_ordinaryNerveRightMappingMap_of_bijective
    {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B) (a b : A)
    (h : Function.Bijective (F.map : (a ⟶ b) → (F.obj a ⟶ F.obj b))) :
    IsIso (ordinaryNerveRightMappingMap F a b) := by
  have hConst : IsIso (ordinaryNerveHomConstantMap F a b) := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro d
    apply (isIso_iff_bijective _).2
    let liftHom : ULift.{u} (a ⟶ b) ≃ (a ⟶ b) := Equiv.ulift
    let liftImage : ULift.{u} (F.obj a ⟶ F.obj b) ≃ (F.obj a ⟶ F.obj b) := Equiv.ulift
    have heq : (fun z => (ordinaryNerveHomConstantMap F a b).app d z) =
        liftImage.symm ∘ F.map ∘ liftHom := by
      funext z
      cases z
      rw [ordinaryNerveHomConstantMap_app]
      rfl
    change Function.Bijective (fun z => (ordinaryNerveHomConstantMap F a b).app d z)
    rw [heq]
    exact liftImage.symm.bijective.comp (h.comp liftHom.bijective)
  have hEq : ordinaryNerveRightMappingMap F a b =
      (ordinaryNerveRightMappingIso a b).hom ≫ ordinaryNerveHomConstantMap F a b ≫
        (ordinaryNerveRightMappingIso (F.obj a) (F.obj b)).inv := by
    rw [← Category.assoc, ← ordinaryNerveRightMappingIso_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [hEq]
  infer_instance

private theorem isIso_nerveRightMappingSpaceMap_of_bijective
    {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B) (a b : A)
    (h : Function.Bijective (F.map : (a ⟶ b) → (F.obj a ⟶ F.obj b))) :
    IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap (nerveMap F)
      (nerveEquiv.symm a) (nerveEquiv.symm b)) := by
  let x : (nerve A) _⦋0⦌ := nerveEquiv.symm a
  let y : (nerve A) _⦋0⦌ := nerveEquiv.symm b
  have hMap : IsIso (rightMappingSpaceMap (nerveMap F) x y) := by
    have hOrd := isIso_ordinaryNerveRightMappingMap_of_bijective F a b h
    let eq : rightMappingSpace ((nerveMap F).app (op ⦋0⦌) x)
        ((nerveMap F).app (op ⦋0⦌) y) =
        ordinaryNerveRightMappingSpace (F.obj a) (F.obj b) :=
      congrArg₂ rightMappingSpace (nerveMap_app_mk₀ F a) (nerveMap_app_mk₀ F b)
    change IsIso (rightMappingSpaceMap (nerveMap F) x y ≫ eqToHom eq) at hOrd
    exact IsIso.of_isIso_comp_right _ (eqToHom eq)
  have hEq : LeanFormalizations.Quasicategories.rightMappingSpaceMap (nerveMap F) x y =
      (rightMappingSpaceIso x y).inv ≫ rightMappingSpaceMap (nerveMap F) x y ≫
        (rightMappingSpaceIso _ _).hom := by
    rw [rightMappingSpaceIso_naturality, Iso.inv_hom_id_assoc]
  change IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap (nerveMap F) x y)
  rw [hEq]
  infer_instance

/-- The source vertex at the indicated end of the augmentation. -/
@[expose] def augmentationEndpoint (i : Fin 2) : index.{u} _⦋0⦌ :=
  nerveEquiv.symm (op (⟨augmentationObject i⟩ : AsSmall.{u} AugmentedParallelPair))

/-- At both augmentation endpoints the actual right mapping-space map of the
inclusion is an isomorphism of simplicial sets. -/
theorem isIso_rightMappingSpaceMap_augmentation (i : Fin 2) (a : index.{u} _⦋0⦌) :
    IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap indexInclusion a
      (augmentationEndpoint i)) := by
  change (nerve (AsSmall.{u} AugmentedParallelPair)ᵒᵖ) _⦋0⦌ at a
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  exact isIso_nerveRightMappingSpaceMap_of_bijective oppositeInclusion a _
    (incomingHomEquiv i a).bijective

/-- The vertex of each end of the augmentation interval is the corresponding
original ordinal in the source index. -/
theorem augmentationIndex_vertex (i : Fin 2) :
    augmentationIndex.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      augmentationEndpoint i := by
  fin_cases i <;> rfl

/-- Restrict the actual extension unit to the arrow from degree zero to degree
minus one. Its endpoints are the original two augmentation arrows. -/
@[expose] def augmentationUnit {X : SSet.{u}} {U : index.{u} ⟶ X}
    (e : LeftExtension indexInclusion U) :
    ((ihom (Δ[1] : SSet.{u})).obj X).Edge
      (functionSpaceVertexEquiv _ _ (augmentationIndex ≫ U))
      (functionSpaceVertexEquiv _ _ (augmentedSimplicialObjectAugmentation ≫ e.target)) :=
  Edge.mk (e.edge.map ((pre augmentationIndex).app X)).edge
    (by rw [Edge.src_eq, functionSpaceVertexEquiv_pre])
    (by rw [Edge.tgt_eq, functionSpaceVertexEquiv_pre, augmentationIndex_inclusion_assoc])

/-- The square underlying the restricted unit is its original prism
restricted along the augmentation interval. -/
theorem augmentationUnit_square {X : SSet.{u}} {U : index.{u} ⟶ X}
    (e : LeftExtension indexInclusion U) :
    uncurry (SSet.yonedaEquiv.symm (augmentationUnit e).edge) =
      augmentationIndex ▷ (Δ[1] : SSet.{u}) ≫ uncurry (SSet.yonedaEquiv.symm e.edge.edge) := by
  change uncurry (SSet.yonedaEquiv.symm
    (((pre augmentationIndex).app X).app (op ⦋1⦌) e.edge.edge)) = _
  rw [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]

/-- The two vertical sides of the square are the supplied unit's components. -/
theorem augmentationUnit_component {X : SSet.{u}} {U : index.{u} ⟶ X}
    (e : LeftExtension indexInclusion U) (i : Fin 2) :
    SSet.yonedaEquiv.symm ((augmentationUnit e).map
      (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation _ _
        (stdSimplex.obj₀Equiv.symm i))).edge =
      e.componentMap (augmentationEndpoint i) := by
  let a := stdSimplex.obj₀Equiv.symm i
  let f := SSet.yonedaEquiv.symm (augmentationUnit e).edge
  have h : IntervalCorrespondence.intervalEdge a ≫ uncurry f =
      f ≫ LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation _ _ a := by
    simp [uncurry_eq, LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation,
      ← Category.assoc, lift_whiskerLeft, comp_lift, SSet.comp_const]
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  change f ≫ _ = _
  rw [← h, show uncurry f = _ from augmentationUnit_square e,
    LeftExtension.componentMap_eq, ← Category.assoc]
  congr 1
  rw [IntervalCorrespondence.intervalEdge, lift_whiskerRight, SSet.const_comp,
    augmentationIndex_vertex i]

private theorem isIso_homMk_of_edge_eq {X : SSet.{u}} [X.Quasicategory]
    {a b a' b' : X _⦋0⦌} (e : X.Edge a b) (e' : X.Edge a' b')
    (h : e.edge = e'.edge) (he : IsIso (SSet.HomotopyCategory.homMk e)) :
    IsIso (SSet.HomotopyCategory.homMk e') := by
  have ha : a = a' := by rw [← e.src_eq, h, e'.src_eq]
  have hb : b = b' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  subst a'
  subst b'
  exact Edge.ext h ▸ he

/-- **HTT Lemma 6.1.4.8.** The given left Kan unit identifies the two original
augmentation arrows by an equivalence in the arrow quasicategory. A supplied
left Kan extension suffices for a target in any universe. -/
theorem isIso_augmentationUnit_of_isLeftKan {X : SSet.{u}} [X.Quasicategory]
    {U : index.{u} ⟶ X} (e : LeftExtension indexInclusion U) (he : e.IsLeftKan) :
    IsIso (SSet.HomotopyCategory.homMk (augmentationUnit e)) := by
  apply (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2
  intro a
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  let : index.{u}.Quasicategory := by unfold index; infer_instance
  let : augmentedSimplicialObjectIndex.{u}.Quasicategory := by
    unfold augmentedSimplicialObjectIndex
    infer_instance
  have h := e.isIso_component_of_isLeftKan he (augmentationEndpoint i) (fun b => by
    have := isIso_rightMappingSpaceMap_augmentation i b
    infer_instance)
  rw [← augmentationUnit_component e i, Equiv.apply_symm_apply] at h
  exact isIso_homMk_of_edge_eq (Edge.mk' _) _ rfl h

end AugmentedParallelPair
end
end HigherToposTheory
