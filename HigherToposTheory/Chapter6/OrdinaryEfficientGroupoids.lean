module

public import HigherToposTheory.Chapter6.EfficientGroupoidRelations
public import HigherToposTheory.Chapter6.OrdinaryEffectiveEpimorphisms
public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

import all HigherToposTheory.Chapter6.EfficientGroupoidRelations
import all HigherToposTheory.Chapter6.SimplicialObjectFaceSquare
import all HigherToposTheory.Chapter6.SimplexFaceDiagrams
import all HigherToposTheory.Chapter6.GroupoidObjectCriteria
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import all HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LowKanTruncation
import LeanFormalizations.Quasicategories.NerveJoin

/-!
# 1-efficient groupoid objects in ordinary categories as equivalence relations

Formalization of [HTT Example 6.4.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=663)
(April 9, 2017 edition, printed p. 645, PDF p. 663):

> *If `D` is (the nerve of) an ordinary category, then giving a 1-efficient groupoid object `U_•` of
> `D` is equivalent to giving an object `U_0` of `D` and an equivalence relation `U_1` on `U_0`.*

Main results:
* **Limits and low truncation in `nerve D`**:
  - `nerveConeIso` & `isLimitDiagram_nerveConeDiagram_iff`: dual of `nerveCoconeIso` and
    `isColimitDiagram_nerveCoconeDiagram_iff`, identifying `simplicialOvercategory (nerveMap F)`
    with `nerve (Cone F)` and `IsLimitDiagram` in `nerve D` with ordinary limits in `D`.
  - `isTruncatedObject_neg_one_nerve_iff`: an object `e` of `nerve E` is `(-1)`-truncated iff every
    hom-set `w ⟶ e` is a subsingleton.
  - `isTruncatedObject_zero_nerve`: every object of `nerve E` is `0`-truncated; consequently every
    groupoid object in `nerve D` is automatically `2`-efficient (`isNEfficientGroupoid_two_nerve_iff`).
  - `isTruncatedObject_groupoidPairVertex_nerve_iff`: `groupoidPairVertex` of an ordinary simplicial
    object `X` is `(-1)`-truncated iff `(X.δ 1, X.δ 0)` is jointly monic (`JointlyMono₂`).
* **HTT Example 6.4.3.3 (forward direction & full faithfulness with ZERO limit assumptions on `D`)**:
  - `equivalenceRelationOfOneEfficientGroupoid` & `isHomEquivalenceRelation_of_isNEfficientGroupoid_one`:
    every 1-efficient groupoid object `X` in `nerve D` yields both a Mathlib
    `EquivalenceRelation (X.δ 1) (X.δ 0)` and an HTT `IsHomEquivalenceRelation (X.δ 1) (X.δ 0)`.
  - `oneEfficientGroupoidToRelation`: the functor from the full subcategory of 1-efficient groupoid
    objects of `D` to `InternalEquivalenceRelation D`, proved unconditionally `FullyFaithful`
    (`oneEfficientGroupoidToRelation_fullyFaithful`).
* **HTT Example 6.4.3.3 (essential surjectivity, categorical equivalence, and nerve equivalence under
  `[HasPullbacks D]`)**:
  - Constructing the higher simplicial degrees `U_n = R ×_X ⋯ ×_X R` from an equivalence relation
    `(X, R, p₁, p₂)` genuinely requires iterated fiber products (e.g., in the full subcategory of
    `Set` on sets of cardinality `{2, 4, 8}`, `R = 2 × 2` is an equivalence relation on `X = 2`
    with `R ×_X R = 8`, yet `U₃ = 16` does not exist).
  - Under `[HasPullbacks D]`, `groupoidSimplicialObjectOfRelation` constructs the 1-efficient
    groupoid object of any `E : InternalEquivalenceRelation D`, establishing both an equivalence of
    ordinary categories (`oneEfficientGroupoidEquivalence`) and a categorical equivalence on nerves
    (`isCategoricalEquivalence_oneEfficientGroupoidNerveComparison`) with the full subcomplex of
    `simplicialObjectCategory (nerve D)` spanned by 1-efficient groupoid objects.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Join CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Ordinary simplicial objects, ordinary cones, and face squares in `nerve D` -/

/-- Convert an ordinary simplicial object `X : SimplicialObject D` into a simplicial object
`SimplicialObjectIn (nerve D)` in the quasicategory `nerve D`. -/
@[expose] def ordinarySimplicialObjectToNerve {D : Type u} [SmallCategory D]
    (X : SimplicialObject D) : SimplicialObjectIn (nerve D) :=
  (nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫
    nerveMap ((AsSmall.down (C := SimplexCategory)).op ⋙ X)

set_option backward.isDefEq.respectTransparency false in
/-- Equivalence between Mathlib's `SimplicialObject D` and `SimplicialObjectIn (nerve D)`. -/
def ordinarySimplicialObjectEquiv (D : Type u) [SmallCategory D] :
    SimplicialObject D ≃ SimplicialObjectIn (nerve D) where
  toFun := ordinarySimplicialObjectToNerve
  invFun U :=
    (AsSmall.up (C := SimplexCategory)).op ⋙
      (nerveFunctor.preimage
        (X := Cat.of (AsSmall.{u} SimplexCategory)ᵒᵖ) (Y := Cat.of D)
        ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ U)).toFunctor
  left_inv X := by
    let F : Cat.of (AsSmall.{u} SimplexCategory)ᵒᵖ ⟶ Cat.of D :=
      ((AsSmall.down (C := SimplexCategory)).op ⋙ X).toCatHom
    have hEq : (nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ ordinarySimplicialObjectToNerve X =
        nerveFunctor.map F := by
      dsimp only [ordinarySimplicialObjectToNerve]
      rw [Iso.hom_inv_id_assoc]
      rfl
    have hpre : nerveFunctor.preimage (X := Cat.of (AsSmall.{u} SimplexCategory)ᵒᵖ) (Y := Cat.of D)
        ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ ordinarySimplicialObjectToNerve X) = F := by
      rw [hEq, nerveFunctor.preimage_map]
    change (AsSmall.up (C := SimplexCategory)).op ⋙
      (nerveFunctor.preimage (X := Cat.of (AsSmall.{u} SimplexCategory)ᵒᵖ) (Y := Cat.of D)
        ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ ordinarySimplicialObjectToNerve X)).toFunctor = X
    rw [hpre]
    rfl
  right_inv U := by
    dsimp only [ordinarySimplicialObjectToNerve]
    have hcomp : (AsSmall.down (C := SimplexCategory)).op ⋙ (AsSmall.up (C := SimplexCategory)).op ⋙
        (nerveFunctor.preimage
          (X := Cat.of (AsSmall.{u} SimplexCategory)ᵒᵖ) (Y := Cat.of D)
          ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ U)).toFunctor =
        (nerveFunctor.preimage
          (X := Cat.of (AsSmall.{u} SimplexCategory)ᵒᵖ) (Y := Cat.of D)
          ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ U)).toFunctor := rfl
    rw [hcomp]
    change (nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫
      nerveFunctor.map (nerveFunctor.preimage
        (X := Cat.of (AsSmall.{u} SimplexCategory)ᵒᵖ) (Y := Cat.of D)
        ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ U)) = U
    rw [nerveFunctor.map_preimage, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Under `ordinarySimplicialObjectNerveIso D`, a vertex `X` of `nerve (SimplicialObject D)`
corresponds to `ordinarySimplicialObjectToNerve X`. -/
theorem simplicialObjectVertexEquiv_ordinarySimplicialObjectNerveIso
    (D : Type u) [SmallCategory D] (X : SimplicialObject D) :
    simplicialObjectVertexEquiv (nerve D)
      ((ordinarySimplicialObjectNerveIso D).hom.app (op ⦋0⦌) (nerveVertex X)) =
      ordinarySimplicialObjectToNerve X := by
  dsimp only [simplicialObjectVertexEquiv, Equiv.coe_fn_mk]
  have hy : SSet.yonedaEquiv.symm
      ((ordinarySimplicialObjectNerveIso D).hom.app (op ⦋0⦌) (nerveVertex X)) =
      SSet.const (nerveVertex X) ≫ (ordinarySimplicialObjectNerveIso D).hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [hy, MonoidalClosed.uncurry_natural_left, uncurry_ordinarySimplicialObjectNerveIso]
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro s
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {i j} hij ↦ ?_)
  dsimp only [ordinarySimplicialObjectEvaluation, ordinarySimplicialObjectToNerve]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change X.map _ ≫ 𝟙 _ = X.map _
  exact Category.comp_id _

private abbrev ConePointCat : Type u := ULift.{u} (Fin 1)

/-- The categorical join functor evaluating every ordinary cone on its apex and legs. -/
private def coneJoinEvaluation {I D : Type u} [SmallCategory I] [SmallCategory D]
    (F : I ⥤ D) : Cone F ⋆ I ⥤ D :=
  Join.mkFunctor (Cone.forget F) F
    { app := fun (c, i) ↦ c.π.app i
      naturality := by
        rintro ⟨c, i⟩ ⟨d, j⟩ ⟨g, f⟩
        change g.hom ≫ d.π.app j = c.π.app i ≫ F.map f
        rw [← d.w f, ← Category.assoc, g.w i] }

private def coneJoinExtension {I B D : Type u} [SmallCategory I] [SmallCategory B]
    [SmallCategory D] {F : I ⥤ D} (H : B ⥤ Cone F) : B ⋆ I ⥤ D :=
  Join.mapPair H (𝟭 I) ⋙ coneJoinEvaluation F

private def coneFamilyOfJoin {I B D : Type u} [SmallCategory I] [SmallCategory B]
    [SmallCategory D] (G : B ⋆ I ⥤ D) : B ⥤ Cone (Join.inclRight B I ⋙ G) where
  obj b :=
    { pt := G.obj (Join.left b)
      π :=
        { app := fun i ↦ G.map (Join.edge b i)
          naturality := by
            intro i j f
            change 𝟙 _ ≫ G.map (Join.edge b j) = G.map (Join.edge b i) ≫ G.map ((Join.inclRight B I).map f)
            rw [Category.id_comp]
            exact G.map_comp (Join.edge b i) ((Join.inclRight B I).map f) } }
  map {a b} f :=
    { hom := G.map ((Join.inclLeft B I).map f)
      w := by
        intro i
        change G.map ((Join.inclLeft B I).map f) ≫ G.map (Join.edge b i) = G.map (Join.edge a i)
        exact (G.map_comp ((Join.inclLeft B I).map f) (Join.edge b i)).symm }
  map_id b := by
    apply ConeMorphism.ext
    exact (Join.inclLeft B I ⋙ G).map_id b
  map_comp f g := by
    apply ConeMorphism.ext
    exact (Join.inclLeft B I ⋙ G).map_comp f g

private theorem coneJoinExtension_family {I B D : Type u} [SmallCategory I] [SmallCategory B]
    [SmallCategory D] (G : B ⋆ I ⥤ D) :
    coneJoinExtension (coneFamilyOfJoin G) = G := by
  refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) ?_
  intro x y f
  cases f using Join.homInduction with
  | left a b f =>
    change _ = 𝟙 _ ≫ G.map ((Join.inclLeft B I).map f) ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]; rfl
  | right a b f =>
    change _ = 𝟙 _ ≫ G.map ((Join.inclRight B I).map f) ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]; rfl
  | edge a b =>
    change _ = 𝟙 _ ≫ G.map (Join.edge a b) ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]; rfl

private theorem cone_eq_of_components {I D : Type u} [SmallCategory I] [SmallCategory D]
    {F : I ⥤ D} {c d : Cone F} (h : c.pt = d.pt)
    (w : ∀ i, eqToHom h.symm ≫ c.π.app i = d.π.app i) : c = d := by
  obtain ⟨x, f⟩ := c
  obtain ⟨y, g⟩ := d
  change x = y at h
  subst y
  congr 1
  apply NatTrans.ext
  funext i
  simpa only [eqToHom_refl, Category.id_comp] using w i

private theorem cone_hom_eqToHom {I D : Type u} [SmallCategory I] [SmallCategory D]
    {F : I ⥤ D} {c d : Cone F} (h : c = d) :
    (eqToHom h).hom = eqToHom (congrArg Cone.pt h) := by
  subst d; rfl

private theorem coneFamilyOfJoin_extension {I B D : Type u} [SmallCategory I] [SmallCategory B]
    [SmallCategory D] {F : I ⥤ D} (H : B ⥤ Cone F) :
    coneFamilyOfJoin (coneJoinExtension H) = H := by
  have hObj (b : B) : (coneFamilyOfJoin (coneJoinExtension H)).obj b = H.obj b := by
    refine cone_eq_of_components rfl fun i ↦ ?_
    change 𝟙 _ ≫ (H.obj b).π.app i = _
    exact Category.id_comp _
  refine CategoryTheory.Functor.ext hObj ?_
  intro a b f
  apply ConeMorphism.ext
  rw [Cone.category_comp_hom, Cone.category_comp_hom, cone_hom_eqToHom, cone_hom_eqToHom]
  change (H.map f).hom = 𝟙 _ ≫ (H.map f).hom ≫ 𝟙 _
  rw [Category.comp_id, Category.id_comp]

private def coneJoinExtensionEquiv {I D : Type u} [SmallCategory I] [SmallCategory D]
    (F : I ⥤ D) (B : Type u) [SmallCategory B] :
    (B ⥤ Cone F) ≃ { G : B ⋆ I ⥤ D // Join.inclRight B I ⋙ G = F } :=
  Equiv.ofBijective (fun H ↦ ⟨coneJoinExtension H, rfl⟩)
    ⟨fun H K h ↦ by
      have hh := congrArg Subtype.val h
      rw [← coneFamilyOfJoin_extension H, ← coneFamilyOfJoin_extension K]
      have h' := congrArg
        (fun (G : B ⋆ I ⥤ D) ↦ (⟨Join.inclRight B I ⋙ G, coneFamilyOfJoin G⟩ :
          Σ F' : I ⥤ D, B ⥤ Cone F')) hh
      exact eq_of_heq (Sigma.mk.inj_iff.mp h').2,
     fun ⟨G, hG⟩ ↦ by
      subst F
      exact ⟨coneFamilyOfJoin G, Subtype.ext (coneJoinExtension_family G)⟩⟩

private def ordNerveMapEquiv (A D : Type u) [SmallCategory A] [SmallCategory D] :
    (A ⥤ D) ≃ (nerve A ⟶ nerve D) :=
  (Functor.equivCatHom A D).trans nerveFunctor.fullyfaithful.homEquiv

private def ordNerveJoinMapEquiv (B I D : Type u) [SmallCategory B] [SmallCategory I]
    [SmallCategory D] :
    (B ⋆ I ⥤ D) ≃ (simplicialJoin (nerve B) (nerve I) ⟶ nerve D) :=
  (ordNerveMapEquiv (B ⋆ I) D).trans
    ((LeanFormalizations.Quasicategories.nerveJoinIso B I).homCongr (Iso.refl _))

private theorem ordNerveJoinMapEquiv_apply {B I D : Type u} [SmallCategory B] [SmallCategory I]
    [SmallCategory D] (G : B ⋆ I ⥤ D) :
    ordNerveJoinMapEquiv B I D G =
      (LeanFormalizations.Quasicategories.nerveJoinIso B I).inv ≫ nerveMap G := by
  change (LeanFormalizations.Quasicategories.nerveJoinIso B I).inv ≫ nerveMap G ≫ 𝟙 _ = _
  rw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem ordNerveJoinMapEquiv_inr {B I D : Type u} [SmallCategory B] [SmallCategory I]
    [SmallCategory D] (G : B ⋆ I ⥤ D) :
    simplicialJoinInr _ _ ≫ ordNerveJoinMapEquiv B I D G =
      nerveMap (Join.inclRight B I ⋙ G) := by
  rw [ordNerveJoinMapEquiv_apply, ← Category.assoc]
  exact (congrArg (· ≫ nerveMap G) (LeanFormalizations.Quasicategories.nerveJoinIso_inr B I)).trans
    (nerveFunctor.map_comp (Join.inclRight B I).toCatHom G.toCatHom).symm

private def ordNerveJoinRestrictedEquiv {I D : Type u} [SmallCategory I] [SmallCategory D]
    (F : I ⥤ D) (B : Type u) [SmallCategory B] :
    { G : B ⋆ I ⥤ D // Join.inclRight B I ⋙ G = F } ≃
    { q : simplicialJoin (nerve B) (nerve I) ⟶ nerve D //
      simplicialJoinInr _ _ ≫ q = nerveMap F } :=
  (ordNerveJoinMapEquiv B I D).subtypeEquiv fun G ↦ by
    rw [ordNerveJoinMapEquiv_inr]
    exact (ordNerveMapEquiv I D).injective.eq_iff.symm

private def nerveConeJoin {I D : Type u} [SmallCategory I] [SmallCategory D] (F : I ⥤ D) :
    simplicialJoin (nerve (Cone F)) (nerve I) ⟶ nerve D :=
  (LeanFormalizations.Quasicategories.nerveJoinIso (Cone F) I).inv ≫ nerveMap (coneJoinEvaluation F)

set_option backward.isDefEq.respectTransparency false in
private theorem inr_nerveConeJoin {I D : Type u} [SmallCategory I] [SmallCategory D] (F : I ⥤ D) :
    simplicialJoinInr _ _ ≫ nerveConeJoin F = nerveMap F := by
  rw [nerveConeJoin, ← Category.assoc]
  exact (congrArg (· ≫ nerveMap (coneJoinEvaluation F))
    (LeanFormalizations.Quasicategories.nerveJoinIso_inr (Cone F) I)).trans
    (nerveFunctor.map_comp (Join.inclRight (Cone F) I).toCatHom (coneJoinEvaluation F).toCatHom).symm

/-- Canonical comparison map from `nerve (Cone F)` to `simplicialOvercategory (nerveMap F)`. -/
def nerveConeComparison {I D : Type u} [SmallCategory I] [SmallCategory D] (F : I ⥤ D) :
    nerve (Cone F) ⟶ simplicialOvercategory (nerveMap F) :=
  (simplicialOvercategoryHomEquiv _ _).symm ⟨nerveConeJoin F, inr_nerveConeJoin F⟩

private def nerveConeProbeEquiv {I D : Type u} [SmallCategory I] [SmallCategory D]
    (F : I ⥤ D) (B : Type u) [SmallCategory B] :
    (nerve B ⟶ nerve (Cone F)) ≃ (nerve B ⟶ simplicialOvercategory (nerveMap F)) :=
  (ordNerveMapEquiv B (Cone F)).symm.trans
    ((coneJoinExtensionEquiv F B).trans ((ordNerveJoinRestrictedEquiv F B).trans
      (simplicialOvercategoryHomEquiv _ _).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem nerveConeProbeEquiv_apply {I B D : Type u} [SmallCategory I] [SmallCategory B]
    [SmallCategory D] (F : I ⥤ D) (H : B ⥤ Cone F) :
    nerveConeProbeEquiv F B (nerveMap H) = nerveMap H ≫ nerveConeComparison F := by
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  change (simplicialOvercategoryHomEquiv _ _
    ((simplicialOvercategoryHomEquiv _ _).symm
      ((ordNerveJoinRestrictedEquiv F B)
        ((coneJoinExtensionEquiv F B) ((ordNerveMapEquiv B (Cone F)).symm
          ((ordNerveMapEquiv B (Cone F)) H)))))).val = _
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    simplicialOvercategoryHomEquiv_naturality, nerveConeComparison, Equiv.apply_symm_apply]
  change ordNerveJoinMapEquiv B I D (coneJoinExtension H) =
    simplicialJoinBifunctor.map (nerveMap H ×ₘ 𝟙 (nerve I)) ≫ nerveConeJoin F
  rw [ordNerveJoinMapEquiv_apply, nerveConeJoin]
  have h := LeanFormalizations.Quasicategories.nerveJoinIso_naturality H (𝟭 I)
  have h' : (LeanFormalizations.Quasicategories.nerveJoinIso B I).inv ≫ nerveMap (Join.mapPair H (𝟭 I)) =
      simplicialJoinBifunctor.map (nerveMap H ×ₘ 𝟙 (nerve I)) ≫
        (LeanFormalizations.Quasicategories.nerveJoinIso (Cone F) I).inv := by
    apply (cancel_epi (LeanFormalizations.Quasicategories.nerveJoinIso B I).hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc]
    have h1 : (LeanFormalizations.Quasicategories.nerveJoinIso B I).hom ≫
        simplicialJoinBifunctor.map (nerveMap H ×ₘ 𝟙 (nerve I)) =
        nerveMap (Join.mapPair H (𝟭 I)) ≫
          (LeanFormalizations.Quasicategories.nerveJoinIso (Cone F) I).hom := h.symm
    rw [h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hcomp : nerveMap (Join.mapPair H (𝟭 I) ⋙ coneJoinEvaluation F) =
      nerveMap (Join.mapPair H (𝟭 I)) ≫ nerveMap (coneJoinEvaluation F) :=
    nerveFunctor.map_comp (Join.mapPair H (𝟭 I)).toCatHom (coneJoinEvaluation F).toCatHom
  change (LeanFormalizations.Quasicategories.nerveJoinIso B I).inv ≫
    nerveMap (Join.mapPair H (𝟭 I) ⋙ coneJoinEvaluation F) = _
  rw [hcomp, ← Category.assoc, h', Category.assoc]

instance {I D : Type u} [SmallCategory I] [SmallCategory D] (F : I ⥤ D) :
    IsIso (nerveConeComparison F) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  rintro ⟨⟨n⟩⟩
  apply (CategoryTheory.isIso_iff_bijective _).2
  let e := SSet.stdSimplex.isoNerve.{u} n
  have h : Function.Bijective (fun f : nerve (ULift.{u} (Fin (n + 1))) ⟶ nerve (Cone F) ↦
      f ≫ nerveConeComparison F) := by
    have he (f : nerve (ULift.{u} (Fin (n + 1))) ⟶ nerve (Cone F)) :
        nerveConeProbeEquiv F (ULift.{u} (Fin (n + 1))) f = f ≫ nerveConeComparison F := by
      obtain ⟨H, rfl⟩ := (ordNerveMapEquiv (ULift.{u} (Fin (n + 1))) (Cone F)).surjective f
      exact nerveConeProbeEquiv_apply F H
    simp only [← he]
    exact (nerveConeProbeEquiv F (ULift.{u} (Fin (n + 1)))).bijective
  have h' : Function.Bijective (fun f : (Δ[n] : SSet.{u}) ⟶ nerve (Cone F) ↦
      f ≫ nerveConeComparison F) := by
    constructor
    · intro f g hfg
      apply (cancel_epi e.inv).mp
      apply h.injective
      simpa only [Category.assoc] using congrArg (e.inv ≫ ·) hfg
    · intro f
      obtain ⟨g, hg⟩ := h.surjective (e.inv ≫ f)
      dsimp only at hg
      refine ⟨e.hom ≫ g, ?_⟩
      change (e.hom ≫ g) ≫ nerveConeComparison F = f
      rw [Category.assoc, hg, Iso.hom_inv_id_assoc]
  let E := (SSet.yonedaEquiv (X := nerve (Cone F)) (n := ⦋n⦌)).symm
  let D' := SSet.yonedaEquiv (X := simplicialOvercategory (nerveMap F)) (n := ⦋n⦌)
  have hcomp : ((nerveConeComparison F).app (op ⦋n⦌)) =
      D' ∘ (fun f ↦ f ≫ nerveConeComparison F) ∘ E := by
    ext x
    change _ = D' (E x ≫ nerveConeComparison F)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hcomp]
  exact D'.bijective.comp (h'.comp E.bijective)

/-- The nerve of the category of ordinary cones `Cone F` is isomorphic to the Book overcategory
`simplicialOvercategory (nerveMap F)` (dual of `nerveCoconeIso`). -/
def nerveConeIso {I D : Type u} [SmallCategory I] [SmallCategory D] (F : I ⥤ D) :
    nerve (Cone F) ≅ simplicialOvercategory (nerveMap F) :=
  asIso (nerveConeComparison F)

/-- The left-cone diagram `Δ⁰ ⋆ N(I) ⟶ N(D)` corresponding to an ordinary cone `c : Cone F`. -/
def nerveConeDiagram {I D : Type u} [SmallCategory I] [SmallCategory D]
    {F : I ⥤ D} (c : Cone F) : simplicialJoin (Δ[0] : SSet.{u}) (nerve I) ⟶ nerve D :=
  (simplicialOvercategoryVertexEquiv (nerveMap F)
    ((nerveConeComparison F).app (op ⦋0⦌) (nerveVertex c))).val

set_option backward.isDefEq.respectTransparency false in
/-- Explicit join formula for `nerveConeDiagram c`. -/
private theorem nerveConeDiagram_eq_join {I D : Type u} [SmallCategory I] [SmallCategory D]
    {F : I ⥤ D} (c : Cone F) :
    nerveConeDiagram c =
      simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve I)) ≫
        (LeanFormalizations.Quasicategories.nerveJoinIso ConePointCat.{u} I).inv ≫
        nerveMap (coneJoinExtension ((Functor.const ConePointCat.{u}).obj c)) := by
  let e := stdSimplex.isoNerve.{u} 0
  have hinv : e.inv ≫ SSet.yonedaEquiv.symm (nerveVertex c) =
      nerveMap ((Functor.const ConePointCat.{u}).obj c) := by
    apply (cancel_epi e.hom).1
    rw [Iso.hom_inv_id_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply ComposableArrows.ext₀
    rfl
  have h1 : simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 (nerve I)) ≫ nerveConeDiagram c =
      (LeanFormalizations.Quasicategories.nerveJoinIso ConePointCat.{u} I).inv ≫
        nerveMap (coneJoinExtension ((Functor.const ConePointCat.{u}).obj c)) := by
    dsimp only [nerveConeDiagram]
    rw [simplicialOvercategoryVertexEquiv_apply_val]
    have hcomp : SSet.yonedaEquiv.symm ((nerveConeComparison F).app (op ⦋0⦌) (nerveVertex c)) =
        SSet.yonedaEquiv.symm (nerveVertex c) ≫ nerveConeComparison F :=
      (SSet.yonedaEquiv_symm_comp _ _).symm
    rw [hcomp, ← simplicialOvercategoryHomEquiv_naturality, ← Category.assoc, hinv,
      ← nerveConeProbeEquiv_apply]
    change (simplicialOvercategoryHomEquiv _ _
      ((simplicialOvercategoryHomEquiv _ _).symm
        ((ordNerveJoinRestrictedEquiv F ConePointCat.{u})
          ((coneJoinExtensionEquiv F ConePointCat.{u})
            ((ordNerveMapEquiv ConePointCat.{u} (Cone F)).symm
              ((ordNerveMapEquiv ConePointCat.{u} (Cone F)) _)))))).val = _
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact ordNerveJoinMapEquiv_apply _
  calc
    nerveConeDiagram c =
        simplicialJoinBifunctor.map ((e.hom ×ₘ 𝟙 (nerve I)) ≫ (e.inv ×ₘ 𝟙 (nerve I))) ≫
          nerveConeDiagram c := by
      rw [CategoryTheory.prod_comp, Iso.hom_inv_id, Category.comp_id]
      change _ = simplicialJoinBifunctor.map (𝟙 (Δ[0], nerve I)) ≫ _
      rw [simplicialJoinBifunctor.map_id, Category.id_comp]
    _ = simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (nerve I)) ≫
          simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 (nerve I)) ≫ nerveConeDiagram c := by
      rw [Functor.map_comp, Category.assoc]
    _ = _ := by rw [h1]

/-- Dual of `isColimitDiagram_nerveCoconeDiagram_iff`: an ordinary cone `c : Cone F` is limiting
in `D` if and only if `nerveConeDiagram c` is a limit diagram in `nerve D`. -/
theorem isLimitDiagram_nerveConeDiagram_iff {I D : Type u} [SmallCategory I] [SmallCategory D]
    {F : I ⥤ D} (c : Cone F) :
    IsLimitDiagram (nerveConeDiagram c) ↔ Nonempty (IsLimit c) := by
  let e := nerveConeIso F
  have hFinal : IsFinal (nerve (Cone F)) (nerveVertex c) ↔
      IsInfinityLimit (nerveMap F) ((nerveConeComparison F).app (op ⦋0⦌) (nerveVertex c)) := by
    change _ ↔ IsFinal _ (e.hom.app (op ⦋0⦌) (nerveVertex c))
    constructor
    · intro h
      exact IsFinal.map_iso h e
    · intro h
      have h' := IsFinal.map_iso h e.symm
      change IsFinal (nerve (Cone F)) ((e.hom ≫ e.inv).app (op ⦋0⦌) (nerveVertex c)) at h'
      rwa [Iso.hom_inv_id] at h'
  have hLim : IsLimitDiagram (nerveConeDiagram c) ↔
      IsInfinityLimit (nerveMap F) ((nerveConeComparison F).app (op ⦋0⦌) (nerveVertex c)) :=
    (isInfinityLimit_iff_isLimitDiagram (nerveMap F) _).symm
  exact hLim.trans (hFinal.symm.trans ((isFinal_nerve_iff_nonempty_isTerminal c).trans
    ⟨Nonempty.map c.isLimitEquivIsTerminal.symm, Nonempty.map c.isLimitEquivIsTerminal⟩))

/-! ### Face-square limit characterization for ordinary simplicial objects -/

/-- The canonical monotone inclusion `⦋A.card - 1⦌ ⟶ ⦋n⦌` with image `A`, extracted directly from
`SimplicialObjectRestriction.faceLift`. -/
def faceHom {n : ℕ} (A : Finset (Fin (n + 1))) (hA : A.Nonempty) :
    ⦋A.card - 1⦌ ⟶ ⦋n⦌ :=
  SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
    (SimplicialObjectRestriction.faceLift (𝟙 (Δ[n] : SSet.{u})) A hA
      ((le_top : _ ≤ ⊤).trans (Subfunctor.range_eq_top _).ge)))

private theorem stdSimplex_map_faceHom {n : ℕ} (A : Finset (Fin (n + 1))) (hA : A.Nonempty) :
    stdSimplex.map (faceHom.{u} A hA) =
      SimplicialObjectRestriction.faceLift (𝟙 (Δ[n] : SSet.{u})) A hA
        ((le_top : _ ≤ ⊤).trans (Subfunctor.range_eq_top _).ge) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  dsimp only [faceHom]
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl

theorem range_faceHom {n : ℕ} (A : Finset (Fin (n + 1))) (hA : A.Nonempty) :
    Set.range (faceHom.{u} A hA).toOrderHom = (A : Set (Fin (n + 1))) := by
  have hr := SimplicialObjectRestriction.range_faceLift_comp (𝟙 (Δ[n] : SSet.{u})) A hA
    ((le_top : _ ≤ ⊤).trans (Subfunctor.range_eq_top _).ge)
  rw [Category.comp_id, ← stdSimplex_map_faceHom] at hr
  ext x
  have hmem := Set.ext_iff.1 (congrArg (fun S : Subcomplex (Δ[n] : SSet.{u}) ↦ S.obj (op ⦋0⦌)) hr)
    (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ x))
  simp only [Subfunctor.range_obj, Set.mem_range, stdSimplex.face_obj, Set.mem_ofPred_eq,
    Equiv.apply_symm_apply, Finset.image_subset_iff] at hmem
  constructor
  · rintro ⟨i, rfl⟩
    have hL : ∃ y, (stdSimplex.map (faceHom.{u} A hA)).app (op ⦋0⦌) y =
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ ((faceHom.{u} A hA).toOrderHom i)) :=
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋A.card - 1⦌ i), by
        apply stdSimplex.objEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; rfl⟩
    have hR := hmem.1 hL 0 (Finset.mem_univ 0)
    simpa [SimplexCategory.const] using hR
  · intro hx
    have hR : ∀ j ∈ (⊤ : Finset (Fin 1)), (SimplexCategory.const ⦋0⦌ ⦋n⦌ x).toOrderHom j ∈ A := by
      intro _ _; simpa [SimplexCategory.const] using hx
    obtain ⟨y, hy⟩ := hmem.2 hR
    refine ⟨(stdSimplex.objEquiv y).toOrderHom 0, ?_⟩
    have h0 := congrArg (fun z ↦ (stdSimplex.objEquiv z).toOrderHom 0) hy
    have h1 : (stdSimplex.objEquiv ((stdSimplex.map (faceHom.{u} A hA)).app (op ⦋0⦌) y)).toOrderHom 0 =
        (faceHom.{u} A hA).toOrderHom ((stdSimplex.objEquiv y).toOrderHom 0) := rfl
    have h2 : (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ x))).toOrderHom 0 = x := by
      rw [Equiv.apply_symm_apply]; rfl
    exact h1.symm.trans (h0.trans h2)

theorem strictMono_faceHom {n : ℕ} (A : Finset (Fin (n + 1))) (hA : A.Nonempty) :
    StrictMono (faceHom.{u} A hA).toOrderHom := by
  have hcard : Fintype.card (Fin ((A.card - 1) + 1)) = Fintype.card A := by
    rw [Fintype.card_fin, Fintype.card_coe]
    have := Finset.card_pos.2 hA; omega
  let g : Fin ((A.card - 1) + 1) → A := fun i ↦
    ⟨(faceHom.{u} A hA).toOrderHom i, (range_faceHom.{u} A hA).subset ⟨i, rfl⟩⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨a, ha⟩
    obtain ⟨i, hi⟩ := (range_faceHom.{u} A hA).symm.subset ha
    exact ⟨i, Subtype.ext hi⟩
  have hinj : Function.Injective g := (Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq hcard)).2 hsurj
  have hinj' : Function.Injective (faceHom.{u} A hA).toOrderHom := fun i j hij ↦
    hinj (Subtype.ext hij)
  exact (faceHom.{u} A hA).toOrderHom.monotone.strictMono_of_injective hinj'

private theorem strictMono_fin_eq_id {m : ℕ} (f : Fin m → Fin m) (hf : StrictMono f) :
    ∀ i : Fin m, f i = i := by
  have hge : ∀ k (hk : k < m), k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.lt_of_succ_lt hk)
      have h2 : (f ⟨k, Nat.lt_of_succ_lt hk⟩).val < (f ⟨k + 1, hk⟩).val :=
        hf (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m) < ⟨k + 1, hk⟩ by simp [Fin.lt_def])
      omega
  have hle : ∀ d k (hk : k < m), m - 1 - k = d → (f ⟨k, hk⟩).val ≤ k := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have : (f ⟨k, hk⟩).val < m := (f ⟨k, hk⟩).isLt
      omega
    | succ d ih =>
      intro k hk hd
      have hk1 : k + 1 < m := by omega
      have h1 := ih (k + 1) hk1 (by omega)
      have h2 : (f ⟨k, hk⟩).val < (f ⟨k + 1, hk1⟩).val :=
        hf (show (⟨k, hk⟩ : Fin m) < ⟨k + 1, hk1⟩ by simp [Fin.lt_def])
      omega
  intro ⟨k, hk⟩
  exact Fin.ext (le_antisymm (hle (m - 1 - k) k hk rfl) (hge k hk))

private theorem eqToHom_simplex_toOrderHom_val {a b : ℕ} (h : a = b) (i : Fin (a + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom i).val = i.val := by
  subst h; rfl

theorem faceHom_univ {n : ℕ} :
    faceHom.{u} (Finset.univ : Finset (Fin (n + 1))) ⟨0, Finset.mem_univ 0⟩ =
      eqToHom (congrArg SimplexCategory.mk (by simp)) := by
  have hcard : (Finset.univ : Finset (Fin (n + 1))).card - 1 = n := by simp
  let f : Fin (n + 1) → Fin (n + 1) := fun i ↦
    (faceHom.{u} Finset.univ ⟨0, Finset.mem_univ 0⟩).toOrderHom (Fin.cast (by rw [hcard]) i)
  have hf : StrictMono f := fun i j hij ↦
    strictMono_faceHom.{u} Finset.univ ⟨0, Finset.mem_univ 0⟩ (Fin.lt_def.2 hij)
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  have h := strictMono_fin_eq_id f hf (Fin.cast (by rw [hcard]) i)
  have hval : ((faceHom.{u} Finset.univ ⟨0, Finset.mem_univ 0⟩).toOrderHom i).val = i.val := by
    have h1 : ((faceHom.{u} Finset.univ ⟨0, Finset.mem_univ 0⟩).toOrderHom
        (Fin.cast (by rw [hcard]) (Fin.cast (by rw [hcard]) i))).val = i.val := congrArg Fin.val h
    have h2 : Fin.cast (by rw [hcard]) (Fin.cast (by rw [hcard]) i) = i := Fin.ext rfl
    rw [h2] at h1
    exact h1
  apply Fin.ext
  exact hval.trans (eqToHom_simplex_toOrderHom_val hcard i).symm

theorem faceHom_singleton {n : ℕ} (s : Fin (n + 1)) :
    faceHom.{u} ({s} : Finset (Fin (n + 1))) (Finset.singleton_nonempty s) =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ s := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  have hmem : (faceHom.{u} ({s} : Finset (Fin (n + 1))) (Finset.singleton_nonempty s)).toOrderHom 0 ∈
      (({s} : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
    rw [← range_faceHom.{u} ({s} : Finset (Fin (n + 1))) (Finset.singleton_nonempty s)]
    exact ⟨0, rfl⟩
  exact Finset.mem_singleton.1 hmem

/-- Unique monotone map `⦋A.card - 1⦌ ⟶ ⦋B.card - 1⦌` induced by `A ⊆ B`. -/
def faceSubHom {n : ℕ} {A B : Finset (Fin (n + 1))} (hAB : A ⊆ B)
    (hA : A.Nonempty) (hB : B.Nonempty) : ⦋A.card - 1⦌ ⟶ ⦋B.card - 1⦌ :=
  SimplexCategory.mkHom
    ⟨fun i ↦ Classical.choose ((range_faceHom.{u} B hB).symm.subset
      (hAB ((range_faceHom.{u} A hA).subset ⟨i, rfl⟩))),
     fun i j hij ↦ by
      have hi := Classical.choose_spec ((range_faceHom.{u} B hB).symm.subset
        (hAB ((range_faceHom.{u} A hA).subset ⟨i, rfl⟩)))
      have hj := Classical.choose_spec ((range_faceHom.{u} B hB).symm.subset
        (hAB ((range_faceHom.{u} A hA).subset ⟨j, rfl⟩)))
      exact (strictMono_faceHom.{u} B hB).le_iff_le.1 (by rw [hi, hj]; exact (faceHom.{u} A hA).toOrderHom.monotone hij)⟩

theorem faceSubHom_comp_faceHom {n : ℕ} {A B : Finset (Fin (n + 1))} (hAB : A ⊆ B)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    faceSubHom.{u} hAB hA hB ≫ faceHom.{u} B hB = faceHom.{u} A hA := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  exact Classical.choose_spec ((range_faceHom.{u} B hB).symm.subset
    (hAB ((range_faceHom.{u} A hA).subset ⟨i, rfl⟩)))

theorem faceHom_cancel_right {n : ℕ} {A : Finset (Fin (n + 1))} (hA : A.Nonempty)
    {m : ℕ} {f g : ⦋m⦌ ⟶ ⦋A.card - 1⦌}
    (h : f ≫ faceHom.{u} A hA = g ≫ faceHom.{u} A hA) : f = g := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  exact (strictMono_faceHom.{u} A hA).injective
    (congrArg (fun k : ⦋m⦌ ⟶ ⦋n⦌ ↦ k.toOrderHom i) h)

theorem faceSubHom_comp {n : ℕ} {A B C : Finset (Fin (n + 1))}
    (hAB : A ⊆ B) (hBC : B ⊆ C) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    faceSubHom.{u} hAB hA hB ≫ faceSubHom.{u} hBC hB hC = faceSubHom.{u} (hAB.trans hBC) hA hC := by
  apply faceHom_cancel_right.{u} hC
  rw [Category.assoc, faceSubHom_comp_faceHom, faceSubHom_comp_faceHom, faceSubHom_comp_faceHom]

set_option backward.isDefEq.respectTransparency false in
/-- For an ordinary simplicial object `X : SimplicialObject D`, `faceSquareDiagram` of `(S, T, s)`
is a limit diagram in `nerve D` if and only if the corresponding face square in `D` is a pullback! -/
theorem isLimitDiagram_faceSquareDiagram_nerve_iff {D : Type u} [SmallCategory D]
    (X : SimplicialObject D) {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (h : S ∩ T = {s}) :
    IsLimitDiagram (SimplicialObjectRestriction.faceSquareDiagram
      (ordinarySimplicialObjectToNerve X) S T s h) ↔
      IsPullback
        (X.map (faceSubHom.{u} (Finset.subset_univ S)
          ⟨s, (Finset.mem_inter.1 (h.symm ▸ Finset.mem_singleton_self s)).1⟩
          ⟨s, Finset.mem_univ s⟩).op)
        (X.map (faceSubHom.{u} (Finset.subset_univ T)
          ⟨s, (Finset.mem_inter.1 (h.symm ▸ Finset.mem_singleton_self s)).2⟩
          ⟨s, Finset.mem_univ s⟩).op)
        (X.map (faceSubHom.{u}
          (Finset.singleton_subset_iff.2 (Finset.mem_inter.1 (h.symm ▸ Finset.mem_singleton_self s)).1)
          (Finset.singleton_nonempty s)
          ⟨s, (Finset.mem_inter.1 (h.symm ▸ Finset.mem_singleton_self s)).1⟩).op)
        (X.map (faceSubHom.{u}
          (Finset.singleton_subset_iff.2 (Finset.mem_inter.1 (h.symm ▸ Finset.mem_singleton_self s)).2)
          (Finset.singleton_nonempty s)
          ⟨s, (Finset.mem_inter.1 (h.symm ▸ Finset.mem_singleton_self s)).2⟩).op) := by
  have hs : s ∈ S := (Finset.mem_inter.1 (h.symm ▸ Finset.mem_singleton_self s)).1
  have ht : s ∈ T := (Finset.mem_inter.1 (h.symm ▸ Finset.mem_singleton_self s)).2
  have hS : S.Nonempty := ⟨s, hs⟩
  have hT : T.Nonempty := ⟨s, ht⟩
  have hs0 : ({s} : Finset (Fin (n + 1))).Nonempty := Finset.singleton_nonempty s
  have hU : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨s, Finset.mem_univ s⟩
  let sqD := SimplicialObjectRestriction.squareData.{u} S T s hs ht
  let ordP := SimplicialObjectRestriction.ordinalProjection.{u} (Δ[n] : SSet.{u})
  let G : SimplicialObjectRestriction.FaceSquare.{u} ⥤ D :=
    (opOpEquivalence _).inverse ⋙ (sqD ⋙ ordP ⋙ AsSmall.down).op ⋙ X
  let F : SimplicialObjectRestriction.FaceCospan.{u} ⥤ D :=
    Join.inclRight ConePointCat.{u} SimplicialObjectRestriction.FaceCospan.{u} ⋙ G
  let c : Cone F :=
    { pt := G.obj (Join.left (ULift.up (0 : Fin 1)))
      π :=
        { app := fun x ↦ G.map (Join.edge (ULift.up (0 : Fin 1)) x)
          naturality := by
            intro x y f
            change 𝟙 _ ≫ G.map (Join.edge (ULift.up (0 : Fin 1)) y) =
              G.map (Join.edge (ULift.up (0 : Fin 1)) x) ≫ G.map ((Join.inclRight _ _).map f)
            rw [Category.id_comp]
            exact G.map_comp (Join.edge (ULift.up (0 : Fin 1)) x) ((Join.inclRight _ _).map f) } }
  have hConeEq : SimplicialObjectRestriction.faceSquareDiagram
      (ordinarySimplicialObjectToNerve X) S T s h = nerveConeDiagram c := by
    rw [nerveConeDiagram_eq_join]
    dsimp only [SimplicialObjectRestriction.faceSquareDiagram,
      SimplicialObjectRestriction.squareIndexMap, SimplicialObjectRestriction.diagram,
      SimplicialObjectRestriction.projection, ordinarySimplicialObjectToNerve,
      SimplicialObjectRestriction.squareShapeIso, SimplicialObjectRestriction.nerveOppositeIso]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom, Iso.symm_hom,
      Category.assoc]
    congr 2
    have hOp1 : (nerveOpIso SimplicialObjectRestriction.FaceSquare.{u}ᵒᵖ).hom ≫
        SSet.opFunctor.map (nerveMap sqD) ≫
        SSet.opFunctor.map (nerveMap ordP) ≫
        (nerveOpIso (AsSmall.{u} SimplexCategory)).inv =
        nerveMap (sqD ⋙ ordP).op := by
      have hcomp1 : nerveMap sqD ≫ nerveMap ordP = nerveMap (sqD ⋙ ordP) :=
        (nerveFunctor.map_comp sqD.toCatHom ordP.toCatHom).symm
      rw [← Category.assoc (SSet.opFunctor.map _), ← Functor.map_comp, hcomp1]
      have hn := nerveMap_op_comp_nerveOpIso_hom (sqD ⋙ ordP)
      rw [← Category.assoc, Iso.comp_inv_eq, hn]
    calc
      nerveMap (opOpEquivalence _).inverse ≫
          (nerveOpIso SimplicialObjectRestriction.FaceSquare.{u}ᵒᵖ).hom ≫
          SSet.opFunctor.map (nerveMap sqD) ≫
          SSet.opFunctor.map (nerveMap ordP) ≫
          (nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫
          nerveMap ((AsSmall.down (C := SimplexCategory)).op ⋙ X) =
          nerveMap (opOpEquivalence _).inverse ≫
            ((nerveOpIso SimplicialObjectRestriction.FaceSquare.{u}ᵒᵖ).hom ≫
              SSet.opFunctor.map (nerveMap sqD) ≫
              SSet.opFunctor.map (nerveMap ordP) ≫
              (nerveOpIso (AsSmall.{u} SimplexCategory)).inv) ≫
            nerveMap ((AsSmall.down (C := SimplexCategory)).op ⋙ X) := by
        simp only [Category.assoc]
      _ = nerveMap (opOpEquivalence _).inverse ≫ nerveMap (sqD ⋙ ordP).op ≫
            nerveMap ((AsSmall.down (C := SimplexCategory)).op ⋙ X) := by rw [hOp1]
      _ = nerveMap G := by
        have hcomp2 : nerveMap (sqD ⋙ ordP).op ≫
            nerveMap ((AsSmall.down (C := SimplexCategory)).op ⋙ X) =
            nerveMap ((sqD ⋙ ordP).op ⋙ (AsSmall.down (C := SimplexCategory)).op ⋙ X) :=
          (nerveFunctor.map_comp (sqD ⋙ ordP).op.toCatHom
            ((AsSmall.down (C := SimplexCategory)).op ⋙ X).toCatHom).symm
        have hcomp3 : nerveMap (opOpEquivalence SimplicialObjectRestriction.FaceSquare.{u}).inverse ≫
            nerveMap ((sqD ⋙ ordP).op ⋙ (AsSmall.down (C := SimplexCategory)).op ⋙ X) =
            nerveMap G :=
          (nerveFunctor.map_comp
            (opOpEquivalence SimplicialObjectRestriction.FaceSquare.{u}).inverse.toCatHom
            ((sqD ⋙ ordP).op ⋙ (AsSmall.down (C := SimplexCategory)).op ⋙ X).toCatHom).symm
        rw [hcomp2, hcomp3]
      _ = nerveMap (coneJoinExtension ((Functor.const ConePointCat.{u}).obj c)) := by
        congr 1
        refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun {x y} f ↦ ?_)
        · cases x with
          | left p =>
            have hp : p = ULift.up 0 := ULift.ext (Subsingleton.elim _ _)
            subst hp; rfl
          | right _ => rfl
        · cases x with
          | left px =>
            have hpx : px = ULift.up 0 := ULift.ext (Subsingleton.elim _ _)
            subst hpx
            cases y with
            | left py =>
              have hpy : py = ULift.up 0 := ULift.ext (Subsingleton.elim _ _)
              subst hpy
              have : Subsingleton ((Join.left (ULift.up 0) : SimplicialObjectRestriction.FaceSquare.{u}) ⟶
                  Join.left (ULift.up 0)) := inferInstanceAs (Subsingleton (ULift ((ULift.up 0 : ConePointCat.{u}) ⟶ _)))
              have hf : f = 𝟙 _ := Subsingleton.elim _ _
              subst hf; simp
            | right y =>
              have hf : f = Join.edge (ULift.up 0) y := Subsingleton.elim _ _
              subst hf
              simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
          | right x =>
            cases y with
            | left _ => exact (f : PEmpty).elim
            | right y =>
              simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  rw [hConeEq, isLimitDiagram_nerveConeDiagram_iff]
  -- Now compare `c : Cone F` (over `FaceCospan = AsSmall WalkingCospan`) with the `PullbackCone`
  -- on `WalkingCospan` whose arrows are `X.map (faceSubHom ...).op`!
  let Fw : WalkingCospan ⥤ D := AsSmall.up ⋙ F
  have hMapEq (A B : Finset (Fin (n + 1))) (hAB : A ⊆ B) (hA : A.Nonempty) (hB : B.Nonempty)
      (x y : SimplicialObjectRestriction.FaceSquare.{u}) (f : x ⟶ y)
      (hx : SimplicialObjectRestriction.squareLabel S T s (op x) = B)
      (hy : SimplicialObjectRestriction.squareLabel S T s (op y) = A) :
      ((sqD ⋙ ordP ⋙ AsSmall.down).map f.op) =
        eqToHom (by
          change ⦋(SimplicialObjectRestriction.squareLabel S T s (op y)).card - 1⦌ = _
          rw [hy]) ≫
        faceSubHom.{u} hAB hA hB ≫
        eqToHom (by
          change _ = ⦋(SimplicialObjectRestriction.squareLabel S T s (op x)).card - 1⦌
          rw [hx]) := by
    have hcomp : stdSimplex.map ((sqD ⋙ ordP ⋙ AsSmall.down).map f.op) ≫
        (sqD.obj (op x)).simplex = (sqD.obj (op y)).simplex :=
      ((CategoryOfSimplices.toComma (Δ[n] : SSet.{u})).map (sqD.map f.op)).w
    apply faceHom_cancel_right.{u} (SimplicialObjectRestriction.squareLabel_nonempty S T s hs ht (op x))
    have hY := congrArg (fun g ↦ stdSimplex.objEquiv (SSet.yonedaEquiv g)) hcomp
    have hSimp (z : SimplicialObjectRestriction.FaceSquare.{u}) :
        stdSimplex.objEquiv (SSet.yonedaEquiv (sqD.obj (op z)).simplex) =
          faceHom.{u} (SimplicialObjectRestriction.squareLabel S T s (op z))
            (SimplicialObjectRestriction.squareLabel_nonempty S T s hs ht (op z)) := rfl
    have hY' : ((sqD ⋙ ordP ⋙ AsSmall.down).map f.op) ≫
        faceHom.{u} (SimplicialObjectRestriction.squareLabel S T s (op x))
          (SimplicialObjectRestriction.squareLabel_nonempty S T s hs ht (op x)) =
        faceHom.{u} (SimplicialObjectRestriction.squareLabel S T s (op y))
          (SimplicialObjectRestriction.squareLabel_nonempty S T s hs ht (op y)) := by
      have hLHS : stdSimplex.objEquiv (SSet.yonedaEquiv
          (stdSimplex.map ((sqD ⋙ ordP ⋙ AsSmall.down).map f.op) ≫ (sqD.obj (op x)).simplex)) =
          ((sqD ⋙ ordP ⋙ AsSmall.down).map f.op) ≫
            stdSimplex.objEquiv (SSet.yonedaEquiv (sqD.obj (op x)).simplex) := by
        rw [yonedaEquiv_stdSimplex_map_comp]
        rfl
      have hY1 := hLHS.symm.trans hY
      exact (congrArg (((sqD ⋙ ordP ⋙ AsSmall.down).map f.op) ≫ ·) (hSimp x).symm).trans
        (hY1.trans (hSimp y))
    rw [hY']
    subst hx; subst hy
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, faceSubHom_comp_faceHom]
  have hFst : G.map (Join.edge (ULift.up 0) (AsSmall.up.obj WalkingCospan.left)) =
      X.map (faceSubHom.{u} (Finset.subset_univ S) hS hU).op := by
    change X.map ((sqD ⋙ ordP ⋙ AsSmall.down).map (Join.edge (ULift.up 0) _).op).op = _
    rw [hMapEq S Finset.univ (Finset.subset_univ S) hS hU _ _ _ rfl rfl]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hSnd : G.map (Join.edge (ULift.up 0) (AsSmall.up.obj WalkingCospan.right)) =
      X.map (faceSubHom.{u} (Finset.subset_univ T) hT hU).op := by
    change X.map ((sqD ⋙ ordP ⋙ AsSmall.down).map (Join.edge (ULift.up 0) _).op).op = _
    rw [hMapEq T Finset.univ (Finset.subset_univ T) hT hU _ _ _ rfl rfl]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hInl : F.map (AsSmall.up.map WalkingCospan.Hom.inl) =
      X.map (faceSubHom.{u} (Finset.singleton_subset_iff.2 hs) hs0 hS).op := by
    change X.map ((sqD ⋙ ordP ⋙ AsSmall.down).map ((Join.inclRight _ _).map _).op).op = _
    rw [hMapEq {s} S (Finset.singleton_subset_iff.2 hs) hs0 hS _ _ _ rfl rfl]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hInr : F.map (AsSmall.up.map WalkingCospan.Hom.inr) =
      X.map (faceSubHom.{u} (Finset.singleton_subset_iff.2 ht) hs0 hT).op := by
    change X.map ((sqD ⋙ ordP ⋙ AsSmall.down).map ((Join.inclRight _ _).map _).op).op = _
    rw [hMapEq {s} T (Finset.singleton_subset_iff.2 ht) hs0 hT _ _ _ rfl rfl]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hComm : X.map (faceSubHom.{u} (Finset.subset_univ S) hS hU).op ≫
      X.map (faceSubHom.{u} (Finset.singleton_subset_iff.2 hs) hs0 hS).op =
      X.map (faceSubHom.{u} (Finset.subset_univ T) hT hU).op ≫
      X.map (faceSubHom.{u} (Finset.singleton_subset_iff.2 ht) hs0 hT).op := by
    rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, faceSubHom_comp, faceSubHom_comp]
  let pc : PullbackCone (X.map (faceSubHom.{u} (Finset.singleton_subset_iff.2 hs) hs0 hS).op)
      (X.map (faceSubHom.{u} (Finset.singleton_subset_iff.2 ht) hs0 hT).op) :=
    PullbackCone.mk _ _ hComm
  let hIsoD : Fw ≅ Limits.cospan (X.map (faceSubHom.{u} (Finset.singleton_subset_iff.2 hs) hs0 hS).op)
      (X.map (faceSubHom.{u} (Finset.singleton_subset_iff.2 ht) hs0 hT).op) :=
    NatIso.ofComponents (fun j ↦ match j with
      | .none => Iso.refl _
      | .some .left => Iso.refl _
      | .some .right => Iso.refl _)
      (by
        intro x y f
        change WalkingCospan.Hom x y at f
        cases f with
        | id _ => simp
        | term p =>
          cases p
          · simp [Fw, hInl]
          · simp [Fw, hInr])
  have hEquivLim : Nonempty (IsLimit c) ↔ Nonempty (IsLimit pc) := by
    have hWhisk : Nonempty (IsLimit c) ↔ Nonempty (IsLimit (c.whisker AsSmall.up)) :=
      ⟨fun ⟨hl⟩ ↦ ⟨(IsLimit.whiskerEquivalenceEquiv (AsSmall.equiv (C := WalkingCospan))) hl⟩,
       fun ⟨hl⟩ ↦ ⟨(IsLimit.whiskerEquivalenceEquiv (AsSmall.equiv (C := WalkingCospan))).symm hl⟩⟩
    rw [hWhisk]
    let cIso : (Cone.postcompose hIsoD.hom).obj (c.whisker AsSmall.up) ≅ pc :=
      Cone.ext (Iso.refl _) (by
        intro j
        rcases j with _ | (_ | _)
        · change c.π.app (AsSmall.up.obj WalkingCospan.one) ≫ 𝟙 _ =
            𝟙 _ ≫ X.map (faceSubHom.{u} (Finset.subset_univ S) hS hU).op ≫
              X.map (faceSubHom.{u} (Finset.singleton_subset_iff.2 hs) hs0 hS).op
          rw [Category.comp_id, Category.id_comp, ← hFst, ← hInl]
          exact (c.w (AsSmall.up.map WalkingCospan.Hom.inl)).symm
        · change c.π.app (AsSmall.up.obj WalkingCospan.left) ≫ 𝟙 _ =
            𝟙 _ ≫ X.map (faceSubHom.{u} (Finset.subset_univ S) hS hU).op
          rw [Category.comp_id, Category.id_comp]
          exact hFst
        · change c.π.app (AsSmall.up.obj WalkingCospan.right) ≫ 𝟙 _ =
            𝟙 _ ≫ X.map (faceSubHom.{u} (Finset.subset_univ T) hT hU).op
          rw [Category.comp_id, Category.id_comp]
          exact hSnd)
    constructor
    · rintro ⟨hl⟩
      exact ⟨((IsLimit.postcomposeHomEquiv hIsoD _).symm hl).ofIsoLimit cIso⟩
    · rintro ⟨hl⟩
      exact ⟨(IsLimit.postcomposeHomEquiv hIsoD _) (hl.ofIsoLimit cIso.symm)⟩
  rw [hEquivLim]
  exact ⟨fun ⟨hl⟩ ↦ IsPullback.of_isLimit hl, fun hpb ↦ ⟨hpb.isLimit⟩⟩

/-! ### Section 2: `(-1)`- and `0`-truncation in `nerve E` and `groupoidPairVertex` in `nerve D` -/

set_option backward.isDefEq.respectTransparency false in
private theorem nerveRightMappingArrow_natural {E : Type u} [SmallCategory E]
    (x y : (nerve E) _⦋0⦌) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (φ : nerveEquiv x ⟶ nerveEquiv y) :
    (nerve E).map (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).op
      (nerveRightMappingArrow x y n φ) = nerveRightMappingArrow x y m φ := by
  have hJoinEval (i : Fin (m + 2)) :
      (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom i =
        if h : i.val < m + 1 then ((f.toOrderHom ⟨i.val, h⟩).castSucc : Fin (n + 2))
        else Fin.last (n + 1) := by
    by_cases hi : i.val < m + 1
    · rw [dite_eq_left hi]
      calc
        (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom i =
            (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom (⟨i.val, hi⟩ : Fin (m + 1)).castSucc := by
          congr 1
        _ = (f.toOrderHom ⟨i.val, hi⟩).castSucc := joinPointMap_castSucc f ⟨i.val, hi⟩
    · rw [dite_eq_right hi]
      calc
        (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom i =
            (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom (Fin.last (m + 1)) := by
          congr 1; exact Fin.ext (by have := i.isLt; simp; omega)
        _ = Fin.last (n + 1) := joinPointMap_last f
  have hlast : (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom (Fin.last (m + 1)) =
      Fin.last (n + 1) := joinPointMap_last f
  have hcast (k : Fin (m + 2)) (hk : k.val < m + 1) :
      (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom k ≠ Fin.last (n + 1) := by
    rw [hJoinEval k, dite_eq_left hk]
    exact Fin.castSucc_ne_last _
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun {i j} hij ↦ ?_)
  · by_cases hi : i = Fin.last (m + 1)
    · subst hi
      rw [nerve_map_apply_obj]
      change (nerveRightMappingArrow x y n φ).obj
          ((AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom (Fin.last (m + 1))) =
        (nerveRightMappingArrow x y m φ).obj (Fin.last (m + 1))
      rw [hlast]
      simp [nerveRightMappingArrow]
    · have hiLt : i.val < m + 2 := i.isLt
      have hlt : i.val < m + 1 := by
        have : i.val ≠ m + 1 := fun h ↦ hi (Fin.ext h); omega
      have hci : (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom i ≠ Fin.last (n + 1) :=
        hcast i hlt
      rw [nerve_map_apply_obj]
      dsimp only [nerveRightMappingArrow]
      split_ifs <;> simp_all
  · by_cases hj : j = Fin.last (m + 1)
    · by_cases hi : i = Fin.last (m + 1)
      · subst hi; subst hj
        have : hij = 𝟙 _ := Subsingleton.elim _ _
        subst this; simp
      · subst hj
        have hiLt : i.val < m + 2 := i.isLt
        have hlt : i.val < m + 1 := by
          have : i.val ≠ m + 1 := fun h ↦ hi (Fin.ext h); omega
        have hci : (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom i ≠ Fin.last (n + 1) :=
          hcast i hlt
        rw [nerve_map_apply_map]
        dsimp only [nerveRightMappingArrow]
        split_ifs <;> (try exact absurd hlast ‹_›) <;> simp_all
    · have hi : i ≠ Fin.last (m + 1) := fun h ↦
        hj (le_antisymm (Fin.le_last _) (h ▸ leOfHom hij))
      have hiLt : i.val < m + 2 := i.isLt
      have hjLt : j.val < m + 2 := j.isLt
      have hlt_j : j.val < m + 1 := by
        have : j.val ≠ m + 1 := fun h ↦ hj (Fin.ext h); omega
      have hcj : (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom j ≠ Fin.last (n + 1) :=
        hcast j hlt_j
      rw [nerve_map_apply_map]
      dsimp only [nerveRightMappingArrow]
      split_ifs <;> simp_all

private theorem localRightMappingSpaceStdSimplexEquiv_val {E : Type u} [SmallCategory E]
    (x y : (nerve E) _⦋0⦌) (n : ℕ)
    (g : (Δ[n] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace x y) :
    (localRightMappingSpaceStdSimplexEquiv x y n g).val =
      (simplicialJoinStdIso.{u} n 0).inv ≫
        (rightMappingSpaceHomEquiv (Δ[n] : SSet.{u}) x y g).val := by
  simp [localRightMappingSpaceStdSimplexEquiv, Iso.homCongr]

private theorem rightMappingSpaceHomEquiv_localSymm_val {E : Type u} [SmallCategory E]
    (x y : (nerve E) _⦋0⦌) (n : ℕ)
    (u : { g : (Δ[n + 1] : SSet.{u}) ⟶ nerve E //
      stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫ g = SSet.const x ∧
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫ g = SSet.const y }) :
    (rightMappingSpaceHomEquiv (Δ[n] : SSet.{u}) x y
      ((localRightMappingSpaceStdSimplexEquiv x y n).symm u)).val =
      (simplicialJoinStdIso.{u} n 0).hom ≫ u.val := by
  simp [localRightMappingSpaceStdSimplexEquiv, Iso.homCongr]

set_option backward.isDefEq.respectTransparency false in
/-- In the nerve of a small category `E`, `rightMappingSpace (nerveVertex x) (nerveVertex y)` is
isomorphic to the constant simplicial set on the hom-set `x ⟶ y`. -/
def nerveRightMappingSpaceIsoConst {E : Type u} [SmallCategory E] (x y : E) :
    HigherToposTheory.rightMappingSpace (C := nerve E) (nerveVertex x) (nerveVertex y) ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (x ⟶ y) := by
  let x' : (nerve E) _⦋0⦌ := nerveVertex x
  let y' : (nerve E) _⦋0⦌ := nerveVertex y
  let homMap : (Functor.const SimplexCategoryᵒᵖ).obj (x ⟶ y) ⟶
      HigherToposTheory.rightMappingSpace (C := nerve E) x' y' :=
    { app := fun d ↦ ↾fun φ ↦ (nerveRightMappingSpaceEquiv x' y' d.unop.len).symm φ
      naturality := by
        rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ ⟨f⟩
        apply ConcreteCategory.hom_ext
        intro φ
        let φ' : nerveEquiv x' ⟶ nerveEquiv y' := φ
        apply (nerveRightMappingSpaceEquiv x' y' n).injective
        change (nerveRightMappingSpaceEquiv x' y' n) ((nerveRightMappingSpaceEquiv x' y' n).symm φ') = _
        rw [Equiv.apply_symm_apply]
        dsimp only [nerveRightMappingSpaceEquiv, Equiv.trans_apply, Equiv.symm_trans_apply,
          Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.symm_symm]
        have hnat : localRightMappingSpaceStdSimplexEquiv x' y' n
            (SSet.yonedaEquiv.symm (((HigherToposTheory.rightMappingSpace x' y').map f.op)
              (SSet.yonedaEquiv ((localRightMappingSpaceStdSimplexEquiv x' y' m).symm
                (nerveRightMappingOfHom x' y' m φ'))))) =
            nerveRightMappingOfHom x' y' n φ' := by
          apply Subtype.ext
          have hPre : SSet.yonedaEquiv.symm (((HigherToposTheory.rightMappingSpace x' y').map f.op)
              (SSet.yonedaEquiv ((localRightMappingSpaceStdSimplexEquiv x' y' m).symm
                (nerveRightMappingOfHom x' y' m φ')))) =
              stdSimplex.map f ≫ (localRightMappingSpaceStdSimplexEquiv x' y' m).symm
                (nerveRightMappingOfHom x' y' m φ') := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, yonedaEquiv_stdSimplex_map_comp]
          rw [hPre, localRightMappingSpaceStdSimplexEquiv_val,
            rightMappingSpaceHomEquiv_naturality, rightMappingSpaceHomEquiv_localSymm_val]
          have hjoin := simplicialJoinStdIso_naturality.{u} f (𝟙 ⦋0⦌)
          rw [CategoryTheory.Functor.map_id] at hjoin
          have hjoin' : (simplicialJoinStdIso.{u} n 0).inv ≫
              simplicialJoinBifunctor.map (stdSimplex.map f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              (simplicialJoinStdIso.{u} m 0).hom =
              stdSimplex.map (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)) := by
            rw [Iso.inv_comp_eq]
            exact hjoin
          calc
            _ = ((simplicialJoinStdIso.{u} n 0).inv ≫
                  simplicialJoinBifunctor.map (stdSimplex.map f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
                  (simplicialJoinStdIso.{u} m 0).hom) ≫
                  (nerveRightMappingOfHom x' y' m φ').val := by simp only [Category.assoc]
            _ = stdSimplex.map (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)) ≫
                  SSet.yonedaEquiv.symm (nerveRightMappingArrow x' y' m φ') := by rw [hjoin']; rfl
            _ = SSet.yonedaEquiv.symm (nerveRightMappingArrow x' y' n φ') := by
              apply SSet.yonedaEquiv.injective
              rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              exact nerveRightMappingArrow_natural x' y' f φ'
        change φ' = nerveRightMappingToHom x' y' n
          (localRightMappingSpaceStdSimplexEquiv x' y' n
            (SSet.yonedaEquiv.symm (((HigherToposTheory.rightMappingSpace x' y').map f.op)
              (SSet.yonedaEquiv ((localRightMappingSpaceStdSimplexEquiv x' y' m).symm
                (nerveRightMappingOfHom x' y' m φ'))))))
        rw [hnat]
        have hArrow : SSet.yonedaEquiv (X := nerve E) (n := ⦋n + 1⦌)
            (SSet.yonedaEquiv.symm (nerveRightMappingArrow x' y' n φ')) =
            nerveRightMappingArrow x' y' n φ' :=
          Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve E) (n := ⦋n + 1⦌))
            (nerveRightMappingArrow x' y' n φ')
        have hMap := CategoryTheory.Functor.congr_hom hArrow (homOfLE (Fin.le_last (Fin.last n).castSucc))
        dsimp only [nerveRightMappingToHom, nerveRightMappingOfHom]
        rw [hMap]
        simp [nerveRightMappingArrow] }
  have : IsIso homMap := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d ↦ ?_
    exact (CategoryTheory.isIso_iff_bijective _).2
      (nerveRightMappingSpaceEquiv x' y' d.unop.len).symm.bijective
  exact (asIso homMap).symm

/-- A constant simplicial set `const A` is `(-1)`-truncated if and only if `A` is a subsingleton. -/
theorem isHomotopyTruncated_neg_one_const_iff (A : Type u) :
    IsHomotopyTruncated (-1) ((Functor.const SimplexCategoryᵒᵖ).obj A : SSet.{u}) ↔ Subsingleton A := by
  let X : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj A
  let : X.KanComplex := kanComplex_const A
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  rw [isHomotopyTruncated_neg_one_iff]
  constructor
  · rintro (hInit | hContr)
    · have hEmpty : IsEmpty A := nonempty_isInitial_iff_isEmpty.1 hInit
      exact inferInstance
    · have hIso : IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from X)) :=
        (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hContr
      have hW : simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from X) :=
        (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 hIso
      have hSubPt : Subsingleton (ZerothHomotopy |(Δ[0] : SSet.{u})|) :=
        ⟨fun a b ↦ by
          obtain ⟨x, rfl⟩ := (realizationComponentEquiv (Δ[0] : SSet.{u})).surjective a
          obtain ⟨y, rfl⟩ := (realizationComponentEquiv (Δ[0] : SSet.{u})).surjective b
          obtain ⟨u, rfl⟩ := π₀.mk_surjective x
          obtain ⟨v, rfl⟩ := π₀.mk_surjective y
          have huv : u = v := by
            apply stdSimplex.objEquiv.injective
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
            exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
          rw [huv]⟩
      have hSubZ : Subsingleton (ZerothHomotopy |X|) := hW.1.1.subsingleton
      have hSubPi0 : Subsingleton (π₀ X) := (realizationComponentEquiv X).injective.subsingleton
      refine ⟨fun a b ↦ ?_⟩
      have hab : (π₀.mk a : π₀ X) = π₀.mk b := Subsingleton.elim _ _
      let eval : π₀ X → A := π₀.lift id (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)
      exact congrArg eval hab
  · intro hSub
    by_cases hEmpty : IsEmpty A
    · exact Or.inl (nonempty_isInitial_iff_isEmpty.2 hEmpty)
    · right
      obtain ⟨a₀⟩ := not_isEmpty_iff.1 hEmpty
      have : IsIso (stdSimplex.isTerminalObj₀.from X) := by
        refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d ↦ ?_
        apply (CategoryTheory.isIso_iff_bijective _).2
        have hSubD : Subsingleton ((Δ[0] : SSet.{u}).obj d) :=
          ⟨fun x y ↦ by
            apply stdSimplex.objEquiv.injective
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
            exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm⟩
        refine ⟨fun _ _ _ ↦ hSub.elim _ _, fun y ↦ ⟨a₀, hSubD.elim _ _⟩⟩
      exact hasSimplicialHomotopyInverse_of_isIso _

/-- In the nerve of a small category `E`, an object `e` is `(-1)`-truncated if and only if every
object `w : E` admits at most one morphism `w ⟶ e`. -/
theorem isTruncatedObject_neg_one_nerve_iff {E : Type u} [SmallCategory E] (e : E) :
    IsTruncatedObject (-1) (nerveVertex e) ↔ ∀ w : E, Subsingleton (w ⟶ e) := by
  constructor
  · intro h w
    have hw := h (nerveVertex w)
    exact (isHomotopyTruncated_neg_one_const_iff (w ⟶ e)).1
      ((isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso (nerveRightMappingSpaceIsoConst w e).hom) (-1)).1 hw)
  · intro h w
    have hw : w = nerveVertex (nerveEquiv w) := (nerveEquiv.symm_apply_apply w).symm
    rw [hw]
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso
        (nerveRightMappingSpaceIsoConst (nerveEquiv w) e).hom) (-1)).2
      ((isHomotopyTruncated_neg_one_const_iff (nerveEquiv w ⟶ e)).2 (h (nerveEquiv w)))

/-- Every object of the nerve of a small category `E` is `0`-truncated. -/
theorem isTruncatedObject_zero_nerve {E : Type u} [SmallCategory E] (e : E) :
    IsTruncatedObject 0 (nerveVertex e) := by
  intro w
  have hw : w = nerveVertex (nerveEquiv w) := (nerveEquiv.symm_apply_apply w).symm
  rw [hw]
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso
      (nerveRightMappingSpaceIsoConst (nerveEquiv w) e).hom) 0).2
    (isHomotopyTruncated_zero_const (nerveEquiv w ⟶ e))

set_option backward.isDefEq.respectTransparency false in
private def pairConeEquivOver {D : Type u} [SmallCategory D] (X : SimplicialObject D) :
    let F : PairBaseCat.{u} ⥤ D := Discrete.functor fun _ ↦ X _⦋0⦌
    nerve (Cone F) ≅
      simplicialOvercategory (SSet.const (SSet.yonedaEquiv
        ((ordinarySimplicialObjectToNerve X).degree 0)) : endpointPair.{u} ⟶ nerve D) := by
  let U := ordinarySimplicialObjectToNerve X
  let F : PairBaseCat.{u} ⥤ D := Discrete.functor fun _ ↦ X _⦋0⦌
  have hBaseEq : SSet.const (SSet.yonedaEquiv (U.degree 0)) =
      endpointPairIsoDiscreteNerve.{u}.hom ≫ nerveMap F := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨b⟩
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {_ _} _ ↦ ?_)
    change X.map (𝟙 (op ⦋0⦌)) = eqToHom rfl ≫ 𝟙 (X _⦋0⦌) ≫ eqToHom rfl
    rw [X.map_id, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hInvEq : endpointPairIsoDiscreteNerve.{u}.inv ≫
      (SSet.const (SSet.yonedaEquiv (U.degree 0)) : endpointPair.{u} ⟶ nerve D) = nerveMap F := by
    rw [hBaseEq, Iso.inv_hom_id_assoc]
  let eBase : simplicialOvercategory (nerveMap F) ≅
      simplicialOvercategory (SSet.const (SSet.yonedaEquiv (U.degree 0)) : endpointPair.{u} ⟶ nerve D) :=
    { hom := simplicialOvercategoryRestrict endpointPairIsoDiscreteNerve.{u}.hom hBaseEq.symm
      inv := simplicialOvercategoryRestrict endpointPairIsoDiscreteNerve.{u}.inv hInvEq
      hom_inv_id := by
        apply (simplicialOvercategoryHomEquiv _ _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_restrict]
        have hleg : (simplicialOvercategoryHomEquiv _ _
            (simplicialOvercategoryRestrict endpointPairIsoDiscreteNerve.{u}.hom hBaseEq.symm)).val =
            simplicialJoinBifunctor.map (𝟙 _ ×ₘ endpointPairIsoDiscreteNerve.{u}.hom) ≫
              (simplicialOvercategoryHomEquiv _ _ (𝟙 _)).val := by
          simpa only [Category.id_comp] using
            simplicialOvercategoryHomEquiv_restrict endpointPairIsoDiscreteNerve.{u}.hom hBaseEq.symm (𝟙 _)
        rw [hleg, ← Category.assoc, ← Functor.map_comp, CategoryTheory.prod_comp,
          Category.id_comp, Iso.inv_hom_id]
        simp
      inv_hom_id := by
        apply (simplicialOvercategoryHomEquiv _ _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_restrict]
        have hleg : (simplicialOvercategoryHomEquiv _ _
            (simplicialOvercategoryRestrict endpointPairIsoDiscreteNerve.{u}.inv hInvEq)).val =
            simplicialJoinBifunctor.map (𝟙 _ ×ₘ endpointPairIsoDiscreteNerve.{u}.inv) ≫
              (simplicialOvercategoryHomEquiv _ _ (𝟙 _)).val := by
          simpa only [Category.id_comp] using
            simplicialOvercategoryHomEquiv_restrict endpointPairIsoDiscreteNerve.{u}.inv hInvEq (𝟙 _)
        rw [hleg, ← Category.assoc, ← Functor.map_comp, CategoryTheory.prod_comp,
          Category.id_comp, Iso.hom_inv_id]
        simp }
  exact nerveConeIso F ≪≫ eBase

set_option backward.isDefEq.respectTransparency false in
private theorem pairConeEquivOver_vertex {D : Type u} [SmallCategory D] (X : SimplicialObject D) :
    let F : PairBaseCat.{u} ⥤ D := Discrete.functor fun _ ↦ X _⦋0⦌
    let cX : Cone F :=
      { pt := X _⦋1⦌
        π := Discrete.natTrans fun b ↦
          if b.as.down then X.δ (0 : Fin 2) else X.δ (1 : Fin 2) }
    (pairConeEquivOver X).hom.app (op ⦋0⦌) (nerveVertex cX) =
      groupoidPairVertex (ordinarySimplicialObjectToNerve X) := by
  intro F cX
  let U := ordinarySimplicialObjectToNerve X
  have hCone : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ endpointPairIsoDiscreteNerve.{u}.hom) ≫
      nerveConeDiagram cX = groupoidPairCone U := by
    rw [nerveConeDiagram_eq_join]
    dsimp only [groupoidPairCone, groupoidPairConeIndex, U, ordinarySimplicialObjectToNerve]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
      CategoryTheory.prod_comp, Category.id_comp, Category.comp_id]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    congr 2
    have hcompN : nerveMap pairConeToSimplexOp.{u} ≫
        nerveMap ((AsSmall.down (C := SimplexCategory)).op ⋙ X) =
        nerveMap (pairConeToSimplexOp.{u} ⋙ (AsSmall.down (C := SimplexCategory)).op ⋙ X) :=
      (nerveFunctor.map_comp pairConeToSimplexOp.{u}.toCatHom
        ((AsSmall.down (C := SimplexCategory)).op ⋙ X).toCatHom).symm
    rw [hcompN]
    congr 1
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun {x y} f ↦ ?_)
    · cases x <;> rfl
    · cases x with
      | left px =>
        cases y with
        | left py =>
          have h : px = py := ULift.ext (Subsingleton.elim _ _)
          subst h
          have : Subsingleton ((Join.left px : PairConeCat.{u}) ⟶ Join.left px) :=
            inferInstanceAs (Subsingleton (ULift (px ⟶ px)))
          have hf : f = 𝟙 _ := Subsingleton.elim _ _
          subst hf
          change 𝟙 (X _⦋1⦌) = eqToHom rfl ≫ X.map (𝟙 (op ⦋1⦌)) ≫ eqToHom rfl
          rw [X.map_id, eqToHom_refl, Category.id_comp, Category.comp_id]
        | right b =>
          rcases b with ⟨⟨b⟩⟩
          have hf : f = Join.edge (C := PairPointCat.{u}) (D := PairBaseCat.{u}) px (Discrete.mk ⟨b⟩) :=
            Subsingleton.elim _ _
          subst hf
          cases b <;> (simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
      | right bx =>
        cases y with
        | left _ => exact (f : PEmpty).elim
        | right by' =>
          have h : bx = by' := Discrete.ext (ULift.down f).eq
          subst h
          have hf : f = 𝟙 _ := by rcases f with ⟨⟨_⟩⟩; rfl
          subst hf
          change 𝟙 (X _⦋0⦌) = eqToHom rfl ≫ X.map (𝟙 (op ⦋0⦌)) ≫ eqToHom rfl
          rw [X.map_id, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [groupoidPairVertex, Equiv.apply_symm_apply]
  dsimp only [pairConeEquivOver, Iso.trans_hom, nerveConeIso]
  rw [simplicialOvercategoryVertexEquiv_apply_val]
  have hsplit {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : A _⦋0⦌) :
      (f ≫ g).app (op ⦋0⦌) x = g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) := rfl
  rw [hsplit, ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_restrict]
  have hDiag : (simplicialOvercategoryHomEquiv (nerveMap F) Δ[0]
      (SSet.yonedaEquiv.symm ((asIso (nerveConeComparison F)).hom.app (op ⦋0⦌)
        (nerveVertex cX)))).val = nerveConeDiagram cX :=
    (simplicialOvercategoryVertexEquiv_apply_val _ _).symm
  rw [hDiag]
  exact hCone

/-- **HTT Definition 6.4.3.1 for 1-efficiency in an ordinary category.** For an ordinary simplicial
object `X : SimplicialObject D`, `groupoidPairVertex` is `(-1)`-truncated in `nerve D_{/(X₀, X₀)}`
if and only if the two face maps `d₁, d₀ : X₁ ⟶ X₀` are jointly monic. -/
theorem isTruncatedObject_groupoidPairVertex_nerve_iff {D : Type u} [SmallCategory D]
    (X : SimplicialObject D) :
    IsTruncatedObject (-1) (groupoidPairVertex (ordinarySimplicialObjectToNerve X)) ↔
      JointlyMono₂ (X.δ (1 : Fin 2)) (X.δ (0 : Fin 2)) := by
  let F : PairBaseCat.{u} ⥤ D := Discrete.functor fun _ ↦ X _⦋0⦌
  let cX : Cone F :=
    { pt := X _⦋1⦌
      π := Discrete.natTrans fun b ↦
        if b.as.down then X.δ (0 : Fin 2) else X.δ (1 : Fin 2) }
  let : (simplicialOvercategory (SSet.const (SSet.yonedaEquiv
      ((ordinarySimplicialObjectToNerve X).degree 0)) : endpointPair.{u} ⟶ nerve D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hTr : IsTruncatedObject (-1) (groupoidPairVertex (ordinarySimplicialObjectToNerve X)) ↔
      IsTruncatedObject (-1) (nerveVertex cX) := by
    rw [← pairConeEquivOver_vertex X]
    exact isTruncatedObject_iff_of_categoricalEquivalence (k := -1)
      (SSet.categoricalEquivalences.of_isIso (pairConeEquivOver X).hom) (nerveVertex cX)
  rw [hTr, isTruncatedObject_neg_one_nerve_iff]
  constructor
  · intro h
    refine ⟨fun W f g h₁ h₂ ↦ ?_⟩
    let cW : Cone F :=
      { pt := W
        π := Discrete.natTrans fun b ↦
          if b.as.down then f ≫ X.δ (0 : Fin 2) else f ≫ X.δ (1 : Fin 2) }
    let mf : cW ⟶ cX :=
      { hom := f
        w := fun ⟨⟨b⟩⟩ ↦ by cases b <;> rfl }
    let mg : cW ⟶ cX :=
      { hom := g
        w := fun ⟨⟨b⟩⟩ ↦ by cases b; exact h₁.symm; exact h₂.symm }
    exact congrArg ConeMorphism.hom ((h cW).elim mf mg)
  · intro h cW
    refine ⟨fun f g ↦ ?_⟩
    apply ConeMorphism.ext
    have h1 : f.hom ≫ X.δ (1 : Fin 2) = g.hom ≫ X.δ (1 : Fin 2) :=
      (f.w (Discrete.mk (ULift.up false))).trans (g.w (Discrete.mk (ULift.up false))).symm
    have h0 : f.hom ≫ X.δ (0 : Fin 2) = g.hom ≫ X.δ (0 : Fin 2) :=
      (f.w (Discrete.mk (ULift.up true))).trans (g.w (Discrete.mk (ULift.up true))).symm
    exact h.right_cancellation f.hom g.hom h1 h0

/-- Every groupoid object in the nerve of an ordinary small category `D` is automatically
`2`-efficient (and hence `n`-efficient for all `n ≥ 2`). -/
theorem isNEfficientGroupoid_two_nerve_iff {D : Type u} [SmallCategory D]
    (X : SimplicialObject D) :
    IsNEfficientGroupoid 2 (ordinarySimplicialObjectToNerve X) ↔
      IsGroupoidObject (ordinarySimplicialObjectToNerve X) := by
  let F : PairBaseCat.{u} ⥤ D := Discrete.functor fun _ ↦ X _⦋0⦌
  let cX : Cone F :=
    { pt := X _⦋1⦌
      π := Discrete.natTrans fun b ↦
        if b.as.down then X.δ (0 : Fin 2) else X.δ (1 : Fin 2) }
  let : (simplicialOvercategory (SSet.const (SSet.yonedaEquiv
      ((ordinarySimplicialObjectToNerve X).degree 0)) : endpointPair.{u} ⟶ nerve D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have h0 : IsTruncatedObject 0 (groupoidPairVertex (ordinarySimplicialObjectToNerve X)) := by
    rw [← pairConeEquivOver_vertex X]
    exact (isTruncatedObject_iff_of_categoricalEquivalence (k := 0)
      (SSet.categoricalEquivalences.of_isIso (pairConeEquivOver X).hom) (nerveVertex cX)).2
      (isTruncatedObject_zero_nerve cX)
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa using h0⟩⟩

/-! ### Section 3: Internal equivalence relations and HTT Example 6.4.3.3 -/

/-- Every Mathlib `EquivalenceRelation p₁ p₂` is an HTT `IsHomEquivalenceRelation p₁ p₂`. -/
theorem isHomEquivalenceRelation_of_equivalenceRelation {D : Type u} [Category.{v} D]
    {R X : D} {p₁ p₂ : R ⟶ X} (e : EquivalenceRelation p₁ p₂) :
    IsHomEquivalenceRelation p₁ p₂ := by
  refine ⟨e.toJointlyMono₂, fun T ↦ ⟨?_, ?_, ?_⟩⟩
  · intro a
    exact ⟨a ≫ e.r, by rw [Category.assoc, e.reflexivity₁, Category.comp_id],
      by rw [Category.assoc, e.reflexivity₂, Category.comp_id]⟩
  · rintro a b ⟨u, h₁, h₂⟩
    exact ⟨u ≫ e.s, by rw [Category.assoc, e.symmetry₁, h₂],
      by rw [Category.assoc, e.symmetry₂, h₁]⟩
  · rintro a b c ⟨u, h₁, h₂⟩ ⟨v, k₁, k₂⟩
    refine ⟨PullbackCone.IsLimit.lift e.isLimit u v (h₂.trans k₁.symm) ≫ e.t, ?_, ?_⟩
    · rw [Category.assoc, e.transitivity₁, PullbackCone.IsLimit.lift_fst_assoc, h₁]
    · rw [Category.assoc, e.transitivity₂, PullbackCone.IsLimit.lift_snd_assoc, k₂]

/-- Whenever the pullback `R ×_X R` exists, HTT's `IsHomEquivalenceRelation p₁ p₂` is equivalent
to Mathlib's `IsEquivalenceRelation p₁ p₂`. -/
theorem isHomEquivalenceRelation_iff_isEquivalenceRelation {D : Type u} [Category.{v} D]
    {R X : D} {p₁ p₂ : R ⟶ X} [HasPullback p₂ p₁] :
    IsHomEquivalenceRelation p₁ p₂ ↔ IsEquivalenceRelation p₁ p₂ := by
  constructor
  · intro h
    obtain ⟨r, hr₁, hr₂⟩ := (h.2 X).refl (𝟙 X)
    obtain ⟨s, hs₁, hs₂⟩ := (h.2 R).symm ⟨𝟙 R, Category.id_comp _, Category.id_comp _⟩
    obtain ⟨t, ht₁, ht₂⟩ := (h.2 (pullback p₂ p₁)).trans
      ⟨pullback.fst p₂ p₁, rfl, rfl⟩ ⟨pullback.snd p₂ p₁, pullback.condition.symm, rfl⟩
    exact ⟨⟨{
      right_cancellation := h.1.right_cancellation
      r := r
      reflexivity₁ := hr₁
      reflexivity₂ := hr₂
      s := s
      symmetry₁ := hs₁
      symmetry₂ := hs₂
      c := pullback.cone p₂ p₁
      isLimit := pullback.isLimit p₂ p₁
      t := t
      transitivity₁ := ht₁
      transitivity₂ := ht₂ }⟩⟩
  · rintro ⟨⟨e⟩⟩
    exact isHomEquivalenceRelation_of_equivalenceRelation e

/-- An object of an ordinary category `D` equipped with an internal equivalence relation in HTT's
sense (HTT p. 530 / Example 6.4.3.3). -/
structure InternalEquivalenceRelation (D : Type u) [Category.{v} D] where
  obj : D
  rel : D
  fst : rel ⟶ obj
  snd : rel ⟶ obj
  isHomEquivalenceRelation : IsHomEquivalenceRelation fst snd

namespace InternalEquivalenceRelation

/-- A morphism of internal equivalence relations in `D`. -/
structure Hom {D : Type u} [Category.{v} D] (A B : InternalEquivalenceRelation D) where
  objHom : A.obj ⟶ B.obj
  relHom : A.rel ⟶ B.rel
  w_fst : relHom ≫ B.fst = A.fst ≫ objHom
  w_snd : relHom ≫ B.snd = A.snd ≫ objHom

@[ext]
theorem Hom.ext {D : Type u} [Category.{v} D] {A B : InternalEquivalenceRelation D}
    {f g : Hom A B} (h : f.objHom = g.objHom) : f = g := by
  have hrel : f.relHom = g.relHom :=
    B.isHomEquivalenceRelation.1.right_cancellation f.relHom g.relHom
      (f.w_fst.trans ((congrArg (A.fst ≫ ·) h).trans g.w_fst.symm))
      (f.w_snd.trans ((congrArg (A.snd ≫ ·) h).trans g.w_snd.symm))
  cases f; cases g; cases h; cases hrel; rfl

instance {D : Type u} [Category.{v} D] : Category.{v} (InternalEquivalenceRelation D) where
  Hom := Hom
  id A :=
    { objHom := 𝟙 A.obj
      relHom := 𝟙 A.rel
      w_fst := by simp
      w_snd := by simp }
  comp f g :=
    { objHom := f.objHom ≫ g.objHom
      relHom := f.relHom ≫ g.relHom
      w_fst := by rw [Category.assoc, g.w_fst, ← Category.assoc, f.w_fst, Category.assoc]
      w_snd := by rw [Category.assoc, g.w_snd, ← Category.assoc, f.w_snd, Category.assoc] }
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

end InternalEquivalenceRelation

/-! #### Forward direction and unconditional full faithfulness (ZERO limit assumptions on `D`) -/

private theorem faceHom_pair_eq {a b : Fin 3} (hab : a < b) (g : ⦋1⦌ ⟶ ⦋2⦌)
    (hg0 : g.toOrderHom 0 = a) (hg1 : g.toOrderHom 1 = b) :
    faceHom.{u} ({a, b} : Finset (Fin 3)) ⟨a, Finset.mem_insert_self a {b}⟩ =
      eqToHom (congrArg SimplexCategory.mk (by
        have hne : a ≠ b := ne_of_lt hab
        rw [Finset.card_pair hne])) ≫ g := by
  have hne : a ≠ b := ne_of_lt hab
  have hcard : ({a, b} : Finset (Fin 3)).card - 1 = 1 := by rw [Finset.card_pair hne]
  let i0 : Fin (({a, b} : Finset (Fin 3)).card - 1 + 1) := ⟨0, by omega⟩
  let i1 : Fin (({a, b} : Finset (Fin 3)).card - 1 + 1) := ⟨1, by omega⟩
  have hstrict := strictMono_faceHom.{u} ({a, b} : Finset (Fin 3)) ⟨a, Finset.mem_insert_self a {b}⟩
  have hrange := range_faceHom.{u} ({a, b} : Finset (Fin 3)) ⟨a, Finset.mem_insert_self a {b}⟩
  have h01 : (faceHom.{u} ({a, b} : Finset (Fin 3)) ⟨a, Finset.mem_insert_self a {b}⟩).toOrderHom i0 <
      (faceHom.{u} ({a, b} : Finset (Fin 3)) ⟨a, Finset.mem_insert_self a {b}⟩).toOrderHom i1 :=
    hstrict (show i0 < i1 by simp [i0, i1, Fin.lt_def])
  have hm0 : (faceHom.{u} ({a, b} : Finset (Fin 3)) ⟨a, Finset.mem_insert_self a {b}⟩).toOrderHom i0 = a ∨
      (faceHom.{u} ({a, b} : Finset (Fin 3)) ⟨a, Finset.mem_insert_self a {b}⟩).toOrderHom i0 = b := by
    have := hrange.subset ⟨i0, rfl⟩; simpa using this
  have hm1 : (faceHom.{u} ({a, b} : Finset (Fin 3)) ⟨a, Finset.mem_insert_self a {b}⟩).toOrderHom i1 = a ∨
      (faceHom.{u} ({a, b} : Finset (Fin 3)) ⟨a, Finset.mem_insert_self a {b}⟩).toOrderHom i1 = b := by
    have := hrange.subset ⟨i1, rfl⟩; simpa using this
  have hv0 : (faceHom.{u} ({a, b} : Finset (Fin 3)) ⟨a, Finset.mem_insert_self a {b}⟩).toOrderHom i0 = a := by
    rcases hm0 with h0 | h0
    · exact h0
    · rcases hm1 with h1 | h1
      · rw [h0, h1] at h01; exact (not_lt.2 (le_of_lt hab) h01).elim
      · rw [h0, h1] at h01; exact (lt_irrefl _ h01).elim
  have hv1 : (faceHom.{u} ({a, b} : Finset (Fin 3)) ⟨a, Finset.mem_insert_self a {b}⟩).toOrderHom i1 = b := by
    rcases hm1 with h1 | h1
    · rw [hv0, h1] at h01; exact (lt_irrefl _ h01).elim
    · exact h1
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  have hi : i = i0 ∨ i = i1 := by
    have hiLt : i.val < ({a, b} : Finset (Fin 3)).card - 1 + 1 := i.isLt
    have : i.val = 0 ∨ i.val = 1 := by omega
    rcases this with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have heq0 : (eqToHom (congrArg SimplexCategory.mk hcard)).toOrderHom i0 = (0 : Fin 2) :=
    Fin.ext (eqToHom_simplex_toOrderHom_val hcard i0)
  have heq1 : (eqToHom (congrArg SimplexCategory.mk hcard)).toOrderHom i1 = (1 : Fin 2) :=
    Fin.ext (eqToHom_simplex_toOrderHom_val hcard i1)
  rcases hi with rfl | rfl
  · change (faceHom.{u} ({a, b} : Finset (Fin 3)) _).toOrderHom i0 =
      g.toOrderHom ((eqToHom (congrArg SimplexCategory.mk hcard)).toOrderHom i0)
    rw [heq0, hg0]; exact hv0
  · change (faceHom.{u} ({a, b} : Finset (Fin 3)) _).toOrderHom i1 =
      g.toOrderHom ((eqToHom (congrArg SimplexCategory.mk hcard)).toOrderHom i1)
    rw [heq1, hg1]; exact hv1

private theorem faceHom_pair_01 :
    faceHom.{u} ({0, 1} : Finset (Fin 3)) ⟨0, by decide⟩ =
      eqToHom (congrArg SimplexCategory.mk (by decide)) ≫ SimplexCategory.δ (2 : Fin 3) :=
  faceHom_pair_eq (by decide) (SimplexCategory.δ (2 : Fin 3)) (by decide) (by decide)

private theorem faceHom_pair_12 :
    faceHom.{u} ({1, 2} : Finset (Fin 3)) ⟨1, by decide⟩ =
      eqToHom (congrArg SimplexCategory.mk (by decide)) ≫ SimplexCategory.δ (0 : Fin 3) :=
  faceHom_pair_eq (by decide) (SimplexCategory.δ (0 : Fin 3)) (by decide) (by decide)

private theorem faceHom_pair_02 :
    faceHom.{u} ({0, 2} : Finset (Fin 3)) ⟨0, by decide⟩ =
      eqToHom (congrArg SimplexCategory.mk (by decide)) ≫ SimplexCategory.δ (1 : Fin 3) :=
  faceHom_pair_eq (by decide) (SimplexCategory.δ (1 : Fin 3)) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Example 6.4.3.3 (forward direction, Mathlib `EquivalenceRelation`, ZERO limit
assumptions on `D`).** Every 1-efficient groupoid object `X` in `nerve D` equips `X₀` with an
internal `EquivalenceRelation (X.δ 1) (X.δ 0)`. -/
def equivalenceRelationOfOneEfficientGroupoid {D : Type u} [SmallCategory D]
    (X : SimplicialObject D)
    (h : IsNEfficientGroupoid 1 (ordinarySimplicialObjectToNerve X)) :
    EquivalenceRelation (X.δ (1 : Fin 2)) (X.δ (0 : Fin 2)) := by
  have hMono : JointlyMono₂ (X.δ (1 : Fin 2)) (X.δ (0 : Fin 2)) :=
    (isTruncatedObject_groupoidPairVertex_nerve_iff X).1 (by simpa using h.2)
  -- Face square `n = 2, S = {0, 1}, T = {1, 2}, s = 1` gives the transitivity pullback `X₂ ≅ X₁ ×_{X₀} X₁`.
  have hPB_trans : IsPullback (X.δ (2 : Fin 3)) (X.δ (0 : Fin 3))
      (X.δ (0 : Fin 2)) (X.δ (1 : Fin 2)) := by
    let S : Finset (Fin 3) := {0, 1}
    let T : Finset (Fin 3) := {1, 2}
    have hUnion : S ∪ T = Finset.univ := by decide
    have hInter : S ∩ T = {(1 : Fin 3)} := by decide
    have hLim := h.1 2 S T (1 : Fin 3) hUnion hInter
    have hpb := (isLimitDiagram_faceSquareDiagram_nerve_iff X S T (1 : Fin 3) hInter).1 hLim
    have hs1 : (1 : Fin 3) ∈ S := by decide
    have ht1 : (1 : Fin 3) ∈ T := by decide
    have hS : S.Nonempty := ⟨1, hs1⟩
    have hT : T.Nonempty := ⟨1, ht1⟩
    have hs0 : ({(1 : Fin 3)} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty (1 : Fin 3)
    have hU : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨1, Finset.mem_univ _⟩
    have hcardS : S.card - 1 = 1 := by decide
    have hcardT : T.card - 1 = 1 := by decide
    have hcardU : (Finset.univ : Finset (Fin 3)).card - 1 = 2 := by decide
    have hcard1 : ({(1 : Fin 3)} : Finset (Fin 3)).card - 1 = 0 := by decide
    have hfS : faceSubHom.{u} (Finset.subset_univ S) hS hU =
        eqToHom (congrArg SimplexCategory.mk hcardS) ≫ SimplexCategory.δ (2 : Fin 3) ≫
        eqToHom (congrArg SimplexCategory.mk hcardU.symm) := by
      apply faceHom_cancel_right.{u} hU
      rw [faceSubHom_comp_faceHom, faceHom_univ]
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using faceHom_pair_01.{u}
    have hfT : faceSubHom.{u} (Finset.subset_univ T) hT hU =
        eqToHom (congrArg SimplexCategory.mk hcardT) ≫ SimplexCategory.δ (0 : Fin 3) ≫
        eqToHom (congrArg SimplexCategory.mk hcardU.symm) := by
      apply faceHom_cancel_right.{u} hU
      rw [faceSubHom_comp_faceHom, faceHom_univ]
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using faceHom_pair_12.{u}
    have h1S : faceSubHom.{u} (Finset.singleton_subset_iff.2 hs1) hs0 hS =
        eqToHom (congrArg SimplexCategory.mk hcard1) ≫ SimplexCategory.δ (0 : Fin 2) ≫
        eqToHom (congrArg SimplexCategory.mk hcardS.symm) := by
      apply faceHom_cancel_right.{u} hS
      have h1 : faceSubHom.{u} (Finset.singleton_subset_iff.2 hs1) hs0 hS ≫ faceHom.{u} S hS =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 := by
        rw [faceSubHom_comp_faceHom, faceHom_singleton]
      have h2 : (eqToHom (congrArg SimplexCategory.mk hcard1) ≫ SimplexCategory.δ (0 : Fin 2) ≫
          eqToHom (congrArg SimplexCategory.mk hcardS.symm)) ≫ faceHom.{u} S hS =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 := by
        rw [Category.assoc, Category.assoc, faceHom_pair_01.{u}]
        simp only [← Category.assoc, eqToHom_refl, Category.id_comp]
        decide
      exact h1.trans h2.symm
    have h1T : faceSubHom.{u} (Finset.singleton_subset_iff.2 ht1) hs0 hT =
        eqToHom (congrArg SimplexCategory.mk hcard1) ≫ SimplexCategory.δ (1 : Fin 2) ≫
        eqToHom (congrArg SimplexCategory.mk hcardT.symm) := by
      apply faceHom_cancel_right.{u} hT
      have h1 : faceSubHom.{u} (Finset.singleton_subset_iff.2 ht1) hs0 hT ≫ faceHom.{u} T hT =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 := by
        rw [faceSubHom_comp_faceHom, faceHom_singleton]
      have h2 : (eqToHom (congrArg SimplexCategory.mk hcard1) ≫ SimplexCategory.δ (1 : Fin 2) ≫
          eqToHom (congrArg SimplexCategory.mk hcardT.symm)) ≫ faceHom.{u} T hT =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 := by
        rw [Category.assoc, Category.assoc, faceHom_pair_12.{u}]
        simp only [← Category.assoc, eqToHom_refl, Category.id_comp]
        decide
      exact h1.trans h2.symm
    exact hpb.of_iso
      (X.mapIso (eqToIso (congrArg (fun k ↦ op ⦋k⦌) hcardU)))
      (X.mapIso (eqToIso (congrArg (fun k ↦ op ⦋k⦌) hcardS)))
      (X.mapIso (eqToIso (congrArg (fun k ↦ op ⦋k⦌) hcardT)))
      (X.mapIso (eqToIso (congrArg (fun k ↦ op ⦋k⦌) hcard1)))
      (by rw [hfS]; simp [SimplicialObject.δ])
      (by rw [hfT]; simp [SimplicialObject.δ])
      (by rw [h1S]; simp [SimplicialObject.δ])
      (by rw [h1T]; simp [SimplicialObject.δ])
  -- Face square `n = 2, S = {0, 1}, T = {0, 2}, s = 0` gives the symmetry pullback `X₂ ≅ X₁ ×_{d₁, X₀, d₁} X₁`.
  have hPB_symm : IsPullback (X.δ (2 : Fin 3)) (X.δ (1 : Fin 3))
      (X.δ (1 : Fin 2)) (X.δ (1 : Fin 2)) := by
    let S : Finset (Fin 3) := {0, 1}
    let T : Finset (Fin 3) := {0, 2}
    have hUnion : S ∪ T = Finset.univ := by decide
    have hInter : S ∩ T = {(0 : Fin 3)} := by decide
    have hLim := h.1 2 S T (0 : Fin 3) hUnion hInter
    have hpb := (isLimitDiagram_faceSquareDiagram_nerve_iff X S T (0 : Fin 3) hInter).1 hLim
    have hs0' : (0 : Fin 3) ∈ S := by decide
    have ht0' : (0 : Fin 3) ∈ T := by decide
    have hS : S.Nonempty := ⟨0, hs0'⟩
    have hT : T.Nonempty := ⟨0, ht0'⟩
    have hs0 : ({(0 : Fin 3)} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty (0 : Fin 3)
    have hU : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ _⟩
    have hcardS : S.card - 1 = 1 := by decide
    have hcardT : T.card - 1 = 1 := by decide
    have hcardU : (Finset.univ : Finset (Fin 3)).card - 1 = 2 := by decide
    have hcard0 : ({(0 : Fin 3)} : Finset (Fin 3)).card - 1 = 0 := by decide
    have hfS : faceSubHom.{u} (Finset.subset_univ S) hS hU =
        eqToHom (congrArg SimplexCategory.mk hcardS) ≫ SimplexCategory.δ (2 : Fin 3) ≫
        eqToHom (congrArg SimplexCategory.mk hcardU.symm) := by
      apply faceHom_cancel_right.{u} hU
      rw [faceSubHom_comp_faceHom, faceHom_univ]
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using faceHom_pair_01.{u}
    have hfT : faceSubHom.{u} (Finset.subset_univ T) hT hU =
        eqToHom (congrArg SimplexCategory.mk hcardT) ≫ SimplexCategory.δ (1 : Fin 3) ≫
        eqToHom (congrArg SimplexCategory.mk hcardU.symm) := by
      apply faceHom_cancel_right.{u} hU
      rw [faceSubHom_comp_faceHom, faceHom_univ]
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using faceHom_pair_02.{u}
    have h0S : faceSubHom.{u} (Finset.singleton_subset_iff.2 hs0') hs0 hS =
        eqToHom (congrArg SimplexCategory.mk hcard0) ≫ SimplexCategory.δ (1 : Fin 2) ≫
        eqToHom (congrArg SimplexCategory.mk hcardS.symm) := by
      apply faceHom_cancel_right.{u} hS
      have h1 : faceSubHom.{u} (Finset.singleton_subset_iff.2 hs0') hs0 hS ≫ faceHom.{u} S hS =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 := by
        rw [faceSubHom_comp_faceHom, faceHom_singleton]
      have h2 : (eqToHom (congrArg SimplexCategory.mk hcard0) ≫ SimplexCategory.δ (1 : Fin 2) ≫
          eqToHom (congrArg SimplexCategory.mk hcardS.symm)) ≫ faceHom.{u} S hS =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 := by
        rw [Category.assoc, Category.assoc, faceHom_pair_01.{u}]
        simp only [← Category.assoc, eqToHom_refl, Category.id_comp]
        decide
      exact h1.trans h2.symm
    have h0T : faceSubHom.{u} (Finset.singleton_subset_iff.2 ht0') hs0 hT =
        eqToHom (congrArg SimplexCategory.mk hcard0) ≫ SimplexCategory.δ (1 : Fin 2) ≫
        eqToHom (congrArg SimplexCategory.mk hcardT.symm) := by
      apply faceHom_cancel_right.{u} hT
      have h1 : faceSubHom.{u} (Finset.singleton_subset_iff.2 ht0') hs0 hT ≫ faceHom.{u} T hT =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 := by
        rw [faceSubHom_comp_faceHom, faceHom_singleton]
      have h2 : (eqToHom (congrArg SimplexCategory.mk hcard0) ≫ SimplexCategory.δ (1 : Fin 2) ≫
          eqToHom (congrArg SimplexCategory.mk hcardT.symm)) ≫ faceHom.{u} T hT =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 := by
        rw [Category.assoc, Category.assoc, faceHom_pair_02.{u}]
        simp only [← Category.assoc, eqToHom_refl, Category.id_comp]
        decide
      exact h1.trans h2.symm
    exact hpb.of_iso
      (X.mapIso (eqToIso (congrArg (fun k ↦ op ⦋k⦌) hcardU)))
      (X.mapIso (eqToIso (congrArg (fun k ↦ op ⦋k⦌) hcardS)))
      (X.mapIso (eqToIso (congrArg (fun k ↦ op ⦋k⦌) hcardT)))
      (X.mapIso (eqToIso (congrArg (fun k ↦ op ⦋k⦌) hcard0)))
      (by rw [hfS]; simp [SimplicialObject.δ])
      (by rw [hfT]; simp [SimplicialObject.δ])
      (by rw [h0S]; simp [SimplicialObject.δ])
      (by rw [h0T]; simp [SimplicialObject.δ])
  have hRefl1 : X.σ (0 : Fin 1) ≫ X.δ (1 : Fin 2) = 𝟙 (X _⦋0⦌) := X.δ_comp_σ_succ (i := 0)
  have hRefl0 : X.σ (0 : Fin 1) ≫ X.δ (0 : Fin 2) = 𝟙 (X _⦋0⦌) := X.δ_comp_σ_self (i := 0)
  let uSymm : X _⦋1⦌ ⟶ X _⦋2⦌ :=
    hPB_symm.lift (𝟙 (X _⦋1⦌)) (X.δ (1 : Fin 2) ≫ X.σ (0 : Fin 1)) (by simp [hRefl1])
  let sMap : X _⦋1⦌ ⟶ X _⦋1⦌ := uSymm ≫ X.δ (0 : Fin 3)
  have hSymm1 : sMap ≫ X.δ (1 : Fin 2) = X.δ (0 : Fin 2) := by
    calc
      sMap ≫ X.δ (1 : Fin 2) = uSymm ≫ X.δ (0 : Fin 3) ≫ X.δ (1 : Fin 2) := Category.assoc _ _ _
      _ = uSymm ≫ X.δ (2 : Fin 3) ≫ X.δ (0 : Fin 2) := by
        congr 1; exact (X.δ_comp_δ (by decide : (0 : Fin 2) ≤ 1)).symm
      _ = (uSymm ≫ X.δ (2 : Fin 3)) ≫ X.δ (0 : Fin 2) := (Category.assoc _ _ _).symm
      _ = X.δ (0 : Fin 2) := by rw [hPB_symm.lift_fst, Category.id_comp]
  have hSymm0 : sMap ≫ X.δ (0 : Fin 2) = X.δ (1 : Fin 2) := by
    calc
      sMap ≫ X.δ (0 : Fin 2) = uSymm ≫ X.δ (0 : Fin 3) ≫ X.δ (0 : Fin 2) := Category.assoc _ _ _
      _ = uSymm ≫ X.δ (1 : Fin 3) ≫ X.δ (0 : Fin 2) := by
        congr 1; exact (X.δ_comp_δ (by decide : (0 : Fin 2) ≤ 0)).symm
      _ = (uSymm ≫ X.δ (1 : Fin 3)) ≫ X.δ (0 : Fin 2) := (Category.assoc _ _ _).symm
      _ = (X.δ (1 : Fin 2) ≫ X.σ (0 : Fin 1)) ≫ X.δ (0 : Fin 2) := by rw [hPB_symm.lift_snd]
      _ = X.δ (1 : Fin 2) := by rw [Category.assoc, hRefl0, Category.comp_id]
  exact
    { right_cancellation := hMono.right_cancellation
      r := X.σ (0 : Fin 1)
      reflexivity₁ := hRefl1
      reflexivity₂ := hRefl0
      s := sMap
      symmetry₁ := hSymm1
      symmetry₂ := hSymm0
      c := PullbackCone.mk (X.δ (2 : Fin 3)) (X.δ (0 : Fin 3)) hPB_trans.w
      isLimit := hPB_trans.isLimit
      t := X.δ (1 : Fin 3)
      transitivity₁ := (X.δ_comp_δ (by decide : (1 : Fin 2) ≤ 1)).symm
      transitivity₂ := X.δ_comp_δ (by decide : (0 : Fin 2) ≤ 0) }

/-- **HTT Example 6.4.3.3 (forward direction, HTT sense, ZERO limit assumptions on `D`).** -/
theorem isHomEquivalenceRelation_of_isNEfficientGroupoid_one {D : Type u} [SmallCategory D]
    (X : SimplicialObject D)
    (h : IsNEfficientGroupoid 1 (ordinarySimplicialObjectToNerve X)) :
    IsHomEquivalenceRelation (X.δ (1 : Fin 2)) (X.δ (0 : Fin 2)) :=
  isHomEquivalenceRelation_of_equivalenceRelation (equivalenceRelationOfOneEfficientGroupoid X h)

/-- The property of being a 1-efficient groupoid object on `SimplicialObject D`. -/
@[expose] def oneEfficientGroupoidObjectProperty (D : Type u) [SmallCategory D] :
    ObjectProperty (SimplicialObject D) :=
  fun X ↦ IsNEfficientGroupoid 1 (ordinarySimplicialObjectToNerve X)

/-- **HTT Example 6.4.3.3 (functor).** Sends a 1-efficient groupoid object `X` of `D` to the
internal equivalence relation `(X₀, X₁, d₁, d₀)`. -/
def oneEfficientGroupoidToRelation (D : Type u) [SmallCategory D] :
    (oneEfficientGroupoidObjectProperty D).FullSubcategory ⥤ InternalEquivalenceRelation D where
  obj X :=
    { obj := X.obj _⦋0⦌
      rel := X.obj _⦋1⦌
      fst := X.obj.δ (1 : Fin 2)
      snd := X.obj.δ (0 : Fin 2)
      isHomEquivalenceRelation := isHomEquivalenceRelation_of_isNEfficientGroupoid_one X.obj X.property }
  map f :=
    { objHom := f.hom.app (op ⦋0⦌)
      relHom := f.hom.app (op ⦋1⦌)
      w_fst := (f.hom.naturality (SimplexCategory.δ (1 : Fin 2)).op).symm
      w_snd := (f.hom.naturality (SimplexCategory.δ (0 : Fin 2)).op).symm }
  map_id _ := InternalEquivalenceRelation.Hom.ext rfl
  map_comp _ _ := InternalEquivalenceRelation.Hom.ext rfl

/-- Vertex projection `X_n ⟶ X_0` at vertex `i : Fin (n + 1)`. -/
private def vertexProj {D : Type u} [Category.{v} D] (X : SimplicialObject D)
    (n : ℕ) (i : Fin (n + 1)) : X _⦋n⦌ ⟶ X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op

private theorem map_comp_vertexProj {D : Type u} [Category.{v} D] (X : SimplicialObject D)
    {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    X.map θ.op ≫ vertexProj X m i = vertexProj X n (θ.toOrderHom i) := by
  dsimp only [vertexProj]
  rw [← X.map_comp, ← op_comp]
  congr 2

set_option backward.isDefEq.respectTransparency false in
/-- Spine pullback property of a 1-efficient groupoid object `X` in `D`: for every `n`, the vertex
projections `vertexProj X n i : X_n ⟶ X_0` are jointly monic, and a tuple `a : Fin (n + 1) → (W ⟶ X_0)`
lifts to `W ⟶ X_n` if and only if every pair `(a i, a j)` is related in `(X_1, d_1, d_0)`. -/
private theorem oneEfficientGroupoid_vertexProj_universal {D : Type u} [SmallCategory D]
    (X : SimplicialObject D)
    (h : IsNEfficientGroupoid 1 (ordinarySimplicialObjectToNerve X)) (n : ℕ) :
    (∀ {W : D} (f g : W ⟶ X _⦋n⦌),
      (∀ i : Fin (n + 1), f ≫ vertexProj X n i = g ≫ vertexProj X n i) → f = g) ∧
    (∀ {W : D} (a : Fin (n + 1) → (W ⟶ X _⦋0⦌)),
      (∀ i j : Fin (n + 1), ∃ r : W ⟶ X _⦋1⦌, r ≫ X.δ (1 : Fin 2) = a i ∧ r ≫ X.δ (0 : Fin 2) = a j) →
      ∃ f : W ⟶ X _⦋n⦌, ∀ i : Fin (n + 1), f ≫ vertexProj X n i = a i) := by
  have hMono : JointlyMono₂ (X.δ (1 : Fin 2)) (X.δ (0 : Fin 2)) :=
    (isTruncatedObject_groupoidPairVertex_nerve_iff X).1 (by simpa using h.2)
  induction n with
  | zero =>
    have h0 : vertexProj X 0 0 = 𝟙 (X _⦋0⦌) := by
      dsimp only [vertexProj]
      have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      rw [this, op_id, X.map_id]
    refine ⟨fun f g hfg ↦ by simpa [h0] using hfg 0, fun a _ ↦ ⟨a 0, fun i ↦ ?_⟩⟩
    have hi : i = 0 := Fin.eq_zero i; subst hi; simp [h0]
  | succ m ih =>
    cases m with
    | zero =>
      have hv0 : vertexProj X 1 0 = X.δ (1 : Fin 2) := by
        dsimp only [vertexProj, SimplicialObject.δ]; congr 2; decide
      have hv1 : vertexProj X 1 1 = X.δ (0 : Fin 2) := by
        dsimp only [vertexProj, SimplicialObject.δ]; congr 2; decide
      refine ⟨fun f g hfg ↦ hMono.right_cancellation f g
          (by simpa [hv0] using hfg 0) (by simpa [hv1] using hfg 1),
        fun a ha ↦ ?_⟩
      obtain ⟨r, hr0, hr1⟩ := ha 0 1
      refine ⟨r, fun i ↦ ?_⟩
      fin_cases i
      · simpa [hv0] using hr0
      · simpa [hv1] using hr1
    | succ k =>
      -- Use face square `n = k + 2, S = {0, ..., k+1}, T = {k+1, k+2}, s = k+1`!
      let S : Finset (Fin (k + 3)) := Finset.univ.erase (Fin.last (k + 2))
      let T : Finset (Fin (k + 3)) := {(Fin.last (k + 1)).castSucc, Fin.last (k + 2)}
      let s : Fin (k + 3) := (Fin.last (k + 1)).castSucc
      have hUnion : S ∪ T = Finset.univ := by
        ext i; simp only [S, T, Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_insert, Finset.mem_singleton, iff_true]
        by_cases hi : i = Fin.last (k + 2)
        · exact Or.inr (Or.inr hi)
        · exact Or.inl hi
      have hInter : S ∩ T = {s} := by
        ext i; simp only [S, T, s, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl⟩
          · rfl
          · exact (hne rfl).elim
        · rintro rfl
          exact ⟨Fin.castSucc_ne_last _, Or.inl rfl⟩
      have hpb := (isLimitDiagram_faceSquareDiagram_nerve_iff X S T s hInter).1
        (h.1 (k + 2) S T s hUnion hInter)
      have hsS : s ∈ S := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1
      have hsT : s ∈ T := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2
      have hcardS : S.card - 1 = k + 1 := by
        have : S.card = k + 2 := by
          dsimp only [S]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
        omega
      have hcardT : T.card - 1 = 1 := by
        have hne : (Fin.last (k + 1)).castSucc ≠ Fin.last (k + 2) := Fin.castSucc_ne_last _
        have : T.card = 2 := by dsimp only [T]; rw [Finset.card_pair hne]
        omega
      have hcardU : (Finset.univ : Finset (Fin (k + 3))).card - 1 = k + 2 := by simp
      have hcardS0 : ({s} : Finset (Fin (k + 3))).card - 1 = 0 := by simp
      have hS : S.Nonempty := ⟨s, hsS⟩
      have hT : T.Nonempty := ⟨s, hsT⟩
      have hs0 : ({s} : Finset (Fin (k + 3))).Nonempty := Finset.singleton_nonempty s
      have hU : (Finset.univ : Finset (Fin (k + 3))).Nonempty := ⟨s, Finset.mem_univ _⟩
      -- Identify the two embeddings `faceHom S` (is `δ (last)`) and `faceHom T` (`0 ↦ s, 1 ↦ last`)!
      have hFS : faceHom.{u} S hS =
          eqToHom (congrArg SimplexCategory.mk hcardS) ≫ SimplexCategory.δ (Fin.last (k + 2)) := by
        have hstrict := strictMono_faceHom.{u} S hS
        have hrange := range_faceHom.{u} S hS
        let g : Fin (k + 2) → Fin (k + 2) := fun i ↦
          ⟨((faceHom.{u} S hS).toOrderHom (Fin.cast (by rw [hcardS]) i)).val, by
            have hmem : (faceHom.{u} S hS).toOrderHom (Fin.cast (by rw [hcardS]) i) ∈ S :=
              hrange.subset ⟨Fin.cast (by rw [hcardS]) i, rfl⟩
            have hne : (faceHom.{u} S hS).toOrderHom (Fin.cast (by rw [hcardS]) i) ≠ Fin.last (k + 2) :=
              (Finset.mem_erase.1 hmem).1
            have hlt : ((faceHom.{u} S hS).toOrderHom (Fin.cast (by rw [hcardS]) i)).val < k + 3 :=
              ((faceHom.{u} S hS).toOrderHom (Fin.cast (by rw [hcardS]) i)).isLt
            have hne' : ((faceHom.{u} S hS).toOrderHom (Fin.cast (by rw [hcardS]) i)).val ≠ k + 2 :=
              fun h ↦ hne (Fin.ext h)
            omega⟩
        have hgStrict : StrictMono g := fun i j hij ↦
          hstrict (Fin.lt_def.2 hij)
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        have hi := strictMono_fin_eq_id g hgStrict (Fin.cast (by rw [hcardS]) i)
        have hval : ((faceHom.{u} S hS).toOrderHom i).val = i.val := by
          simpa [g] using congrArg Fin.val hi
        apply Fin.ext
        refine hval.trans ?_
        change i.val = ((SimplexCategory.δ (Fin.last (k + 2))).toOrderHom
          ((eqToHom (congrArg SimplexCategory.mk hcardS)).toOrderHom i)).val
        simp [SimplexCategory.δ, Fin.succAbove]
      let θT : ⦋1⦌ ⟶ ⦋k + 2⦌ :=
        SimplexCategory.mkHom ⟨fun i : Fin 2 ↦ if i = 0 then s else Fin.last (k + 2), by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [s, Fin.le_last]⟩
      have hFT : faceHom.{u} T hT =
          eqToHom (congrArg SimplexCategory.mk hcardT) ≫ θT := by
        have hstrict := strictMono_faceHom.{u} T hT
        have hrange := range_faceHom.{u} T hT
        have hlt_s : s < Fin.last (k + 2) := Fin.castSucc_lt_last _
        let i0 : Fin (T.card - 1 + 1) := ⟨0, by omega⟩
        let i1 : Fin (T.card - 1 + 1) := ⟨1, by omega⟩
        have h01 : (faceHom.{u} T hT).toOrderHom i0 < (faceHom.{u} T hT).toOrderHom i1 :=
          hstrict (show i0 < i1 by simp [i0, i1, Fin.lt_def])
        have hm0 : (faceHom.{u} T hT).toOrderHom i0 = s ∨
            (faceHom.{u} T hT).toOrderHom i0 = Fin.last (k + 2) := by
          have := hrange.subset ⟨i0, rfl⟩; simpa [T] using this
        have hm1 : (faceHom.{u} T hT).toOrderHom i1 = s ∨
            (faceHom.{u} T hT).toOrderHom i1 = Fin.last (k + 2) := by
          have := hrange.subset ⟨i1, rfl⟩; simpa [T] using this
        have hv0 : (faceHom.{u} T hT).toOrderHom i0 = s := by
          rcases hm0 with h0 | h0
          · exact h0
          · rcases hm1 with h1 | h1
            · rw [h0, h1] at h01; exact (not_lt.2 (le_of_lt hlt_s) h01).elim
            · rw [h0, h1] at h01; exact (lt_irrefl _ h01).elim
        have hv1 : (faceHom.{u} T hT).toOrderHom i1 = Fin.last (k + 2) := by
          rcases hm1 with h1 | h1
          · rw [hv0, h1] at h01; exact (lt_irrefl _ h01).elim
          · exact h1
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        have hi : i = i0 ∨ i = i1 := by
          have hiLt : i.val < T.card - 1 + 1 := i.isLt
          have : i.val = 0 ∨ i.val = 1 := by omega
          rcases this with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)
        have heq0 : (eqToHom (congrArg SimplexCategory.mk hcardT)).toOrderHom i0 = (0 : Fin 2) :=
          Fin.ext (eqToHom_simplex_toOrderHom_val hcardT i0)
        have heq1 : (eqToHom (congrArg SimplexCategory.mk hcardT)).toOrderHom i1 = (1 : Fin 2) :=
          Fin.ext (eqToHom_simplex_toOrderHom_val hcardT i1)
        rcases hi with rfl | rfl
        · change (faceHom.{u} T hT).toOrderHom i0 =
            θT.toOrderHom ((eqToHom (congrArg SimplexCategory.mk hcardT)).toOrderHom i0)
          rw [heq0]; exact hv0
        · change (faceHom.{u} T hT).toOrderHom i1 =
            θT.toOrderHom ((eqToHom (congrArg SimplexCategory.mk hcardT)).toOrderHom i1)
          rw [heq1]; exact hv1
      have hPB' : IsPullback (X.map (SimplexCategory.δ (Fin.last (k + 2))).op) (X.map θT.op)
          (vertexProj X (k + 1) (Fin.last (k + 1))) (X.δ (1 : Fin 2)) := by
        have hSubS : faceSubHom.{u} (Finset.subset_univ S) hS hU =
            eqToHom (congrArg SimplexCategory.mk hcardS) ≫ SimplexCategory.δ (Fin.last (k + 2)) ≫
            eqToHom (congrArg SimplexCategory.mk hcardU.symm) := by
          apply faceHom_cancel_right.{u} hU
          rw [faceSubHom_comp_faceHom, faceHom_univ]
          simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hFS
        have hSubT : faceSubHom.{u} (Finset.subset_univ T) hT hU =
            eqToHom (congrArg SimplexCategory.mk hcardT) ≫ θT ≫
            eqToHom (congrArg SimplexCategory.mk hcardU.symm) := by
          apply faceHom_cancel_right.{u} hU
          rw [faceSubHom_comp_faceHom, faceHom_univ]
          simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hFT
        have hSub0S : faceSubHom.{u} (Finset.singleton_subset_iff.2 hsS) hs0 hS =
            eqToHom (congrArg SimplexCategory.mk hcardS0) ≫
            SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1)) ≫
            eqToHom (congrArg SimplexCategory.mk hcardS.symm) := by
          apply faceHom_cancel_right.{u} hS
          rw [faceSubHom_comp_faceHom, faceHom_singleton, Category.assoc, Category.assoc, hFS]
          simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          simp [SimplexCategory.const, SimplexCategory.δ, s]
        have hSub0T : faceSubHom.{u} (Finset.singleton_subset_iff.2 hsT) hs0 hT =
            eqToHom (congrArg SimplexCategory.mk hcardS0) ≫ SimplexCategory.δ (1 : Fin 2) ≫
            eqToHom (congrArg SimplexCategory.mk hcardT.symm) := by
          apply faceHom_cancel_right.{u} hT
          rw [faceSubHom_comp_faceHom, faceHom_singleton, Category.assoc, Category.assoc, hFT]
          simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          have hi : i = 0 := Fin.eq_zero i; subst hi
          simp [SimplexCategory.const, SimplexCategory.δ, θT]
        exact hpb.of_iso
          (X.mapIso (eqToIso (congrArg (fun j ↦ op ⦋j⦌) hcardU)))
          (X.mapIso (eqToIso (congrArg (fun j ↦ op ⦋j⦌) hcardS)))
          (X.mapIso (eqToIso (congrArg (fun j ↦ op ⦋j⦌) hcardT)))
          (X.mapIso (eqToIso (congrArg (fun j ↦ op ⦋j⦌) hcardS0)))
          (by rw [hSubS]; simp [eqToIso])
          (by rw [hSubT]; simp [eqToIso])
          (by
            rw [hSub0S]
            simp only [op_comp, Functor.map_comp, Functor.mapIso_hom, eqToIso.hom,
              Category.assoc, vertexProj]
            rw [← X.map_comp, eqToHom_op, eqToHom_op, eqToHom_trans, eqToHom_refl, X.map_id,
              Category.comp_id])
          (by rw [hSub0T]; simp [eqToIso, SimplicialObject.δ])
      constructor
      · intro W f g hfg
        apply hPB'.hom_ext
        · apply ih.1
          intro i
          rw [Category.assoc, Category.assoc, map_comp_vertexProj]
          exact hfg _
        · apply hMono.right_cancellation
          · have h0 : X.map θT.op ≫ X.δ (1 : Fin 2) = vertexProj X (k + 2) s := by
              rw [show X.δ (1 : Fin 2) = vertexProj X 1 0 by
                dsimp only [vertexProj, SimplicialObject.δ]; congr 2; decide,
                map_comp_vertexProj]
              rfl
            rw [Category.assoc, Category.assoc, h0]; exact hfg s
          · have h1 : X.map θT.op ≫ X.δ (0 : Fin 2) = vertexProj X (k + 2) (Fin.last (k + 2)) := by
              rw [show X.δ (0 : Fin 2) = vertexProj X 1 1 by
                dsimp only [vertexProj, SimplicialObject.δ]; congr 2; decide,
                map_comp_vertexProj]
              rfl
            rw [Category.assoc, Category.assoc, h1]; exact hfg (Fin.last (k + 2))
      · intro W a ha
        obtain ⟨fS, hfS⟩ := ih.2 (fun i : Fin (k + 2) ↦ a i.castSucc) (fun i j ↦ ha i.castSucc j.castSucc)
        obtain ⟨fT, hfT0, hfT1⟩ := ha s (Fin.last (k + 2))
        have hcomp : fS ≫ vertexProj X (k + 1) (Fin.last (k + 1)) = fT ≫ X.δ (1 : Fin 2) :=
          (hfS (Fin.last (k + 1))).trans hfT0.symm
        refine ⟨hPB'.lift fS fT hcomp, fun i ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have h1 : X.map θT.op ≫ X.δ (0 : Fin 2) = vertexProj X (k + 2) (Fin.last (k + 2)) := by
            rw [show X.δ (0 : Fin 2) = vertexProj X 1 1 by
              dsimp only [vertexProj, SimplicialObject.δ]; congr 2; decide,
              map_comp_vertexProj]
            rfl
          rw [← h1, ← Category.assoc, hPB'.lift_snd, hfT1]
        · have h2 : X.map (SimplexCategory.δ (Fin.last (k + 2))).op ≫ vertexProj X (k + 1) j =
              vertexProj X (k + 2) j.castSucc := by
            rw [map_comp_vertexProj]
            congr 1
            simp [SimplexCategory.δ, Fin.succAbove]
          rw [← h2, ← Category.assoc, hPB'.lift_fst, hfS j]

private theorem oneEfficientGroupoid_liftExists {D : Type u} [SmallCategory D]
    {X Y : (oneEfficientGroupoidObjectProperty D).FullSubcategory}
    (φ : (oneEfficientGroupoidToRelation D).obj X ⟶ (oneEfficientGroupoidToRelation D).obj Y)
    (n : ℕ) :
    ∃ α : X.obj _⦋n⦌ ⟶ Y.obj _⦋n⦌,
      ∀ i : Fin (n + 1), α ≫ vertexProj Y.obj n i =
        vertexProj X.obj n i ≫ (φ.objHom : X.obj _⦋0⦌ ⟶ Y.obj _⦋0⦌) := by
  let φ0 : X.obj _⦋0⦌ ⟶ Y.obj _⦋0⦌ := φ.objHom
  let φ1 : X.obj _⦋1⦌ ⟶ Y.obj _⦋1⦌ := φ.relHom
  have hwf : φ1 ≫ Y.obj.δ (1 : Fin 2) = X.obj.δ (1 : Fin 2) ≫ φ0 := φ.w_fst
  have hws : φ1 ≫ Y.obj.δ (0 : Fin 2) = X.obj.δ (0 : Fin 2) ≫ φ0 := φ.w_snd
  refine (oneEfficientGroupoid_vertexProj_universal Y.obj Y.property n).2
    (fun i ↦ vertexProj X.obj n i ≫ φ0) fun i j ↦ ?_
  have hRelX := (isHomEquivalenceRelation_of_isNEfficientGroupoid_one X.obj X.property).2 (X.obj _⦋n⦌)
  have hXij : ∃ r : X.obj _⦋n⦌ ⟶ X.obj _⦋1⦌,
      r ≫ X.obj.δ (1 : Fin 2) = vertexProj X.obj n i ∧
      r ≫ X.obj.δ (0 : Fin 2) = vertexProj X.obj n j := by
    rcases le_total i j with hij | hji
    · let e : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨fun t : Fin 2 ↦ if t = 0 then i else j, by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
      refine ⟨X.obj.map e.op, ?_, ?_⟩
      · rw [show X.obj.δ (1 : Fin 2) = vertexProj X.obj 1 0 by
          dsimp only [vertexProj, SimplicialObject.δ]; congr 2; decide,
          map_comp_vertexProj]; rfl
      · rw [show X.obj.δ (0 : Fin 2) = vertexProj X.obj 1 1 by
          dsimp only [vertexProj, SimplicialObject.δ]; congr 2; decide,
          map_comp_vertexProj]; rfl
    · let e : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨fun t : Fin 2 ↦ if t = 0 then j else i, by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
      exact hRelX.symm ⟨X.obj.map e.op,
        by rw [show X.obj.δ (1 : Fin 2) = vertexProj X.obj 1 0 by
            dsimp only [vertexProj, SimplicialObject.δ]; congr 2; decide,
            map_comp_vertexProj]; rfl,
        by rw [show X.obj.δ (0 : Fin 2) = vertexProj X.obj 1 1 by
            dsimp only [vertexProj, SimplicialObject.δ]; congr 2; decide,
            map_comp_vertexProj]; rfl⟩
  obtain ⟨r, hr1, hr0⟩ := hXij
  exact ⟨r ≫ φ1, by rw [Category.assoc, hwf, ← Category.assoc, hr1],
    by rw [Category.assoc, hws, ← Category.assoc, hr0]⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Example 6.4.3.3 (full faithfulness, ZERO limit assumptions on `D`).** The functor sending
a 1-efficient groupoid object `X` to `(X₀, X₁, d₁, d₀)` is fully faithful for *every* small
category `D`. -/
def oneEfficientGroupoidToRelation_fullyFaithful (D : Type u) [SmallCategory D] :
    (oneEfficientGroupoidToRelation D).FullyFaithful where
  preimage {X Y} φ :=
    ObjectProperty.homMk
      { app := fun d ↦ Classical.choose (oneEfficientGroupoid_liftExists φ d.unop.len)
        naturality := by
          rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ ⟨θ⟩
          apply (oneEfficientGroupoid_vertexProj_universal Y.obj Y.property m).1
          intro i
          let φ0 : X.obj _⦋0⦌ ⟶ Y.obj _⦋0⦌ := φ.objHom
          have hαm : Classical.choose (oneEfficientGroupoid_liftExists φ m) ≫ vertexProj Y.obj m i =
              vertexProj X.obj m i ≫ φ0 :=
            Classical.choose_spec (oneEfficientGroupoid_liftExists φ m) i
          have hαn : Classical.choose (oneEfficientGroupoid_liftExists φ n) ≫
              vertexProj Y.obj n (θ.toOrderHom i) =
              vertexProj X.obj n (θ.toOrderHom i) ≫ φ0 :=
            Classical.choose_spec (oneEfficientGroupoid_liftExists φ n) (θ.toOrderHom i)
          dsimp only [Opposite.unop_op]
          calc
            (X.obj.map θ.op ≫ Classical.choose (oneEfficientGroupoid_liftExists φ m)) ≫
                vertexProj Y.obj m i =
                X.obj.map θ.op ≫ (Classical.choose (oneEfficientGroupoid_liftExists φ m) ≫
                  vertexProj Y.obj m i) := Category.assoc _ _ _
            _ = X.obj.map θ.op ≫ (vertexProj X.obj m i ≫ φ0) :=
                congrArg (X.obj.map θ.op ≫ ·) hαm
            _ = (X.obj.map θ.op ≫ vertexProj X.obj m i) ≫ φ0 := (Category.assoc _ _ _).symm
            _ = vertexProj X.obj n (θ.toOrderHom i) ≫ φ0 :=
                congrArg (· ≫ φ0) (map_comp_vertexProj X.obj θ i)
            _ = Classical.choose (oneEfficientGroupoid_liftExists φ n) ≫
                vertexProj Y.obj n (θ.toOrderHom i) := hαn.symm
            _ = Classical.choose (oneEfficientGroupoid_liftExists φ n) ≫
                (Y.obj.map θ.op ≫ vertexProj Y.obj m i) :=
                congrArg (Classical.choose (oneEfficientGroupoid_liftExists φ n) ≫ ·)
                  (map_comp_vertexProj Y.obj θ i).symm
            _ = (Classical.choose (oneEfficientGroupoid_liftExists φ n) ≫ Y.obj.map θ.op) ≫
                vertexProj Y.obj m i := (Category.assoc _ _ _).symm }
  map_preimage {X Y} φ := by
    apply InternalEquivalenceRelation.Hom.ext
    have h0 := Classical.choose_spec (oneEfficientGroupoid_liftExists φ 0) 0
    have hv0 (Z : SimplicialObject D) : vertexProj Z 0 0 = 𝟙 (Z _⦋0⦌) := by
      dsimp only [vertexProj]
      have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      rw [this, op_id, Z.map_id]
    rw [hv0, hv0, Category.comp_id, Category.id_comp] at h0
    exact h0
  preimage_map {X Y} f := by
    apply InducedCategory.hom_ext
    apply NatTrans.ext
    funext ⟨⟨n⟩⟩
    apply (oneEfficientGroupoid_vertexProj_universal Y.obj Y.property n).1
    intro i
    have hα := Classical.choose_spec
      (oneEfficientGroupoid_liftExists ((oneEfficientGroupoidToRelation D).map f) n) i
    refine hα.trans ?_
    exact f.hom.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op

/-! #### Reverse construction and full equivalence under `[HasPullbacks D]` -/

/-- Iterated fiber-product object `R ×_X ⋯ ×_X R` (`n` factors of `R` over `X`) together with its
`n + 1` vertex projections into `E.obj`. -/
@[expose] def iteratedRelData {D : Type u} [Category.{v} D] [HasPullbacks D]
    (E : InternalEquivalenceRelation D) (n : ℕ) :
    Σ P : D, Fin (n + 1) → (P ⟶ E.obj) :=
  match n with
  | 0 => ⟨E.obj, fun _ ↦ 𝟙 E.obj⟩
  | 1 => ⟨E.rel, fun i ↦ if i = 0 then E.fst else E.snd⟩
  | n + 2 =>
    let prev := iteratedRelData E (n + 1)
    let P := pullback (prev.2 (Fin.last (n + 1))) E.fst
    ⟨P, fun i ↦ Fin.lastCases (pullback.snd _ _ ≫ E.snd)
      (fun j ↦ pullback.fst _ _ ≫ prev.2 j) i⟩

abbrev iteratedRelObj {D : Type u} [Category.{v} D] [HasPullbacks D]
    (E : InternalEquivalenceRelation D) (n : ℕ) : D :=
  (iteratedRelData E n).1

abbrev iteratedRelProj {D : Type u} [Category.{v} D] [HasPullbacks D]
    (E : InternalEquivalenceRelation D) (n : ℕ) : Fin (n + 1) → (iteratedRelObj E n ⟶ E.obj) :=
  (iteratedRelData E n).2

set_option backward.isDefEq.respectTransparency false in
/-- Representable universal property of `iteratedRelObj E n`:
1. The vertex projections `iteratedRelProj E n` are pairwise related in `E`.
2. They are jointly monic.
3. A tuple `a : Fin (n + 1) → (W ⟶ E.obj)` lifts to `W ⟶ iteratedRelObj E n` iff every pair
   `(a i, a j)` is related in `E`. -/
theorem iteratedRel_universal {D : Type u} [Category.{v} D] [HasPullbacks D]
    (E : InternalEquivalenceRelation D) (n : ℕ) :
    (∀ i j : Fin (n + 1), ∃ r : iteratedRelObj E n ⟶ E.rel,
      r ≫ E.fst = iteratedRelProj E n i ∧ r ≫ E.snd = iteratedRelProj E n j) ∧
    (∀ {W : D} (f g : W ⟶ iteratedRelObj E n),
      (∀ i : Fin (n + 1), f ≫ iteratedRelProj E n i = g ≫ iteratedRelProj E n i) → f = g) ∧
    (∀ {W : D} (a : Fin (n + 1) → (W ⟶ E.obj)),
      (∀ i j : Fin (n + 1), ∃ r : W ⟶ E.rel, r ≫ E.fst = a i ∧ r ≫ E.snd = a j) →
      ∃ f : W ⟶ iteratedRelObj E n, ∀ i : Fin (n + 1), f ≫ iteratedRelProj E n i = a i) := by
  induction n with
  | zero =>
    refine ⟨fun i j ↦ (E.isHomEquivalenceRelation.2 E.obj).refl (𝟙 E.obj),
      fun f g hfg ↦ by simpa [iteratedRelObj, iteratedRelProj, iteratedRelData, Category.comp_id] using hfg 0,
      fun a _ ↦ ⟨a 0, fun i ↦ by
        have hi : i = 0 := Fin.eq_zero i; subst hi
        simp [iteratedRelObj, iteratedRelProj, iteratedRelData]⟩⟩
  | succ m ih =>
    cases m with
    | zero =>
      have hp0 : iteratedRelProj E 1 0 = E.fst := rfl
      have hp1 : iteratedRelProj E 1 1 = E.snd := rfl
      refine ⟨fun i j ↦ ?_, fun f g hfg ↦ E.isHomEquivalenceRelation.1.right_cancellation f g
          (by simpa [hp0] using hfg 0) (by simpa [hp1] using hfg 1),
        fun a ha ↦ ?_⟩
      · fin_cases i <;> fin_cases j
        · exact (E.isHomEquivalenceRelation.2 E.rel).refl E.fst
        · exact ⟨𝟙 E.rel, Category.id_comp _, Category.id_comp _⟩
        · exact (E.isHomEquivalenceRelation.2 E.rel).symm
            ⟨𝟙 E.rel, Category.id_comp _, Category.id_comp _⟩
        · exact (E.isHomEquivalenceRelation.2 E.rel).refl E.snd
      · obtain ⟨r, hr0, hr1⟩ := ha 0 1
        refine ⟨r, fun i ↦ ?_⟩
        fin_cases i
        · exact hr0
        · exact hr1
    | succ k =>
      obtain ⟨ihRel, ihMono, ihLift⟩ := ih
      have hRel : ∀ i j : Fin (k + 3), ∃ r : iteratedRelObj E (k + 2) ⟶ E.rel,
          r ≫ E.fst = iteratedRelProj E (k + 2) i ∧ r ≫ E.snd = iteratedRelProj E (k + 2) j := by
        have hToMid (i : Fin (k + 3)) :
            ∃ r : iteratedRelObj E (k + 2) ⟶ E.rel,
              r ≫ E.fst = iteratedRelProj E (k + 2) i ∧
              r ≫ E.snd = iteratedRelProj E (k + 2) (Fin.last (k + 1)).castSucc := by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · refine (E.isHomEquivalenceRelation.2 (iteratedRelObj E (k + 2))).symm
              ⟨pullback.snd (iteratedRelProj E (k + 1) (Fin.last (k + 1))) E.fst, ?_, ?_⟩
            · simp only [iteratedRelProj, iteratedRelData, Fin.lastCases_castSucc]
              exact pullback.condition.symm
            · simp only [iteratedRelProj, iteratedRelData, Fin.lastCases_last]
          · obtain ⟨r, hr1, hr2⟩ := ihRel j (Fin.last (k + 1))
            refine ⟨pullback.fst (iteratedRelProj E (k + 1) (Fin.last (k + 1))) E.fst ≫ r, ?_, ?_⟩
            · simp only [iteratedRelProj, iteratedRelData, Fin.lastCases_castSucc, Category.assoc, hr1]
            · simp only [iteratedRelProj, iteratedRelData, Fin.lastCases_castSucc, Category.assoc, hr2]
        intro i j
        exact (E.isHomEquivalenceRelation.2 (iteratedRelObj E (k + 2))).trans (hToMid i)
          ((E.isHomEquivalenceRelation.2 (iteratedRelObj E (k + 2))).symm (hToMid j))
      refine ⟨hRel, ?_, ?_⟩
      · intro W f g hfg
        apply pullback.hom_ext
        · apply ihMono
          intro j
          have h := hfg j.castSucc
          simp only [iteratedRelProj, iteratedRelData, Fin.lastCases_castSucc] at h
          simpa only [Category.assoc] using h
        · apply E.isHomEquivalenceRelation.1.right_cancellation
          · have h1 := hfg (Fin.last (k + 1)).castSucc
            simp only [iteratedRelProj, iteratedRelData, Fin.lastCases_castSucc] at h1
            rw [Category.assoc, Category.assoc, ← pullback.condition]
            exact h1
          · have h2 := hfg (Fin.last (k + 2))
            simp only [iteratedRelProj, iteratedRelData, Fin.lastCases_last] at h2
            simpa only [Category.assoc] using h2
      · intro W a ha
        obtain ⟨fPrev, hfPrev⟩ := ihLift (fun j : Fin (k + 2) ↦ a j.castSucc)
          (fun i j ↦ ha i.castSucc j.castSucc)
        obtain ⟨rLast, hr1, hr2⟩ := ha (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
        have hw : fPrev ≫ iteratedRelProj E (k + 1) (Fin.last (k + 1)) = rLast ≫ E.fst :=
          (hfPrev (Fin.last (k + 1))).trans hr1.symm
        refine ⟨pullback.lift fPrev rLast hw, fun i ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [iteratedRelProj, iteratedRelData, Fin.lastCases_last]
          rw [← Category.assoc, pullback.lift_snd, hr2]
        · simp only [iteratedRelProj, iteratedRelData, Fin.lastCases_castSucc]
          rw [← Category.assoc, pullback.lift_fst, hfPrev j]

/-- **HTT Example 6.4.3.3 (reverse construction, under `[HasPullbacks D]`).** Given an internal
equivalence relation `E` in `D`, constructs the associated simplicial object `U_n = R ×_X ⋯ ×_X R`. -/
@[expose] def groupoidSimplicialObjectOfRelation {D : Type u} [Category.{v} D] [HasPullbacks D]
    (E : InternalEquivalenceRelation D) : SimplicialObject D where
  obj n := iteratedRelObj E n.unop.len
  map {m n} θ :=
    Classical.choose ((iteratedRel_universal E n.unop.len).2.2
      (fun i ↦ iteratedRelProj E m.unop.len (θ.unop.toOrderHom i))
      (fun _ _ ↦ (iteratedRel_universal E m.unop.len).1 _ _))
  map_id n := by
    apply (iteratedRel_universal E n.unop.len).2.1
    intro i
    have h := Classical.choose_spec ((iteratedRel_universal E n.unop.len).2.2
      (fun j ↦ iteratedRelProj E n.unop.len (((𝟙 n.unop : n.unop ⟶ n.unop)).toOrderHom j))
      (fun _ _ ↦ (iteratedRel_universal E n.unop.len).1 _ _)) i
    rw [Category.id_comp]
    exact h
  map_comp {k m n} f g := by
    apply (iteratedRel_universal E n.unop.len).2.1
    intro i
    have hfg := Classical.choose_spec ((iteratedRel_universal E n.unop.len).2.2
      (fun j ↦ iteratedRelProj E k.unop.len ((f ≫ g).unop.toOrderHom j))
      (fun _ _ ↦ (iteratedRel_universal E k.unop.len).1 _ _)) i
    have hg := Classical.choose_spec ((iteratedRel_universal E n.unop.len).2.2
      (fun j ↦ iteratedRelProj E m.unop.len (g.unop.toOrderHom j))
      (fun _ _ ↦ (iteratedRel_universal E m.unop.len).1 _ _)) i
    have hf := Classical.choose_spec ((iteratedRel_universal E m.unop.len).2.2
      (fun j ↦ iteratedRelProj E k.unop.len (f.unop.toOrderHom j))
      (fun _ _ ↦ (iteratedRel_universal E k.unop.len).1 _ _)) (g.unop.toOrderHom i)
    rw [Category.assoc, hg, hf]
    exact hfg

private theorem groupoidSimplicialObjectOfRelation_map_proj {D : Type u} [Category.{v} D]
    [HasPullbacks D] (E : InternalEquivalenceRelation D) {m n : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌)
    (i : Fin (n + 1)) :
    (groupoidSimplicialObjectOfRelation E).map θ.op ≫ iteratedRelProj E n i =
      iteratedRelProj E m (θ.toOrderHom i) :=
  Classical.choose_spec ((iteratedRel_universal E n).2.2
    (fun j ↦ iteratedRelProj E m (θ.toOrderHom j))
    (fun _ _ ↦ (iteratedRel_universal E m).1 _ _)) i

theorem groupoidSimplicialObjectOfRelation_δ_one {D : Type u} [Category.{v} D] [HasPullbacks D]
    (E : InternalEquivalenceRelation D) :
    (groupoidSimplicialObjectOfRelation E).δ (1 : Fin 2) = E.fst := by
  have h := groupoidSimplicialObjectOfRelation_map_proj E (SimplexCategory.δ (1 : Fin 2)) 0
  change (groupoidSimplicialObjectOfRelation E).δ (1 : Fin 2) ≫ 𝟙 E.obj = E.fst at h
  exact (Category.comp_id _).symm.trans h

theorem groupoidSimplicialObjectOfRelation_δ_zero {D : Type u} [Category.{v} D] [HasPullbacks D]
    (E : InternalEquivalenceRelation D) :
    (groupoidSimplicialObjectOfRelation E).δ (0 : Fin 2) = E.snd := by
  have h := groupoidSimplicialObjectOfRelation_map_proj E (SimplexCategory.δ (0 : Fin 2)) 0
  change (groupoidSimplicialObjectOfRelation E).δ (0 : Fin 2) ≫ 𝟙 E.obj = E.snd at h
  exact (Category.comp_id _).symm.trans h

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Example 6.4.3.3 (reverse direction).** For every `E : InternalEquivalenceRelation D`
(assuming `[HasPullbacks D]`), `groupoidSimplicialObjectOfRelation E` is a 1-efficient groupoid
object of `nerve D`. -/
theorem isNEfficientGroupoid_one_of_relation {D : Type u} [SmallCategory D] [HasPullbacks D]
    (E : InternalEquivalenceRelation D) :
    IsNEfficientGroupoid 1 (ordinarySimplicialObjectToNerve (groupoidSimplicialObjectOfRelation E)) := by
  let X := groupoidSimplicialObjectOfRelation E
  refine ⟨?_, ?_⟩
  · -- Prove every face square `(n, S, T, s)` with `S ∪ T = univ`, `S ∩ T = {s}` is a pullback!
    intro n S T s hUnion hInter
    rw [isLimitDiagram_faceSquareDiagram_nerve_iff]
    have hs : s ∈ S := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1
    have ht : s ∈ T := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2
    have hS : S.Nonempty := ⟨s, hs⟩
    have hT : T.Nonempty := ⟨s, ht⟩
    have hs0 : ({s} : Finset (Fin (n + 1))).Nonempty := Finset.singleton_nonempty s
    have hU : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨s, Finset.mem_univ s⟩
    let fS := faceSubHom.{u} (Finset.subset_univ S) hS hU
    let fT := faceSubHom.{u} (Finset.subset_univ T) hT hU
    let gS := faceSubHom.{u} (Finset.singleton_subset_iff.2 hs) hs0 hS
    let gT := faceSubHom.{u} (Finset.singleton_subset_iff.2 ht) hs0 hT
    have hComm : X.map fS.op ≫ X.map gS.op = X.map fT.op ≫ X.map gT.op := by
      rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, faceSubHom_comp, faceSubHom_comp]
    have hUcard : (Finset.univ : Finset (Fin (n + 1))).card - 1 = n := by simp
    have hS0card : ({s} : Finset (Fin (n + 1))).card - 1 = 0 := by simp
    have hfS_eval (j : Fin ((S.card - 1) + 1)) :
        (fS.toOrderHom j).val = ((faceHom.{u} S hS).toOrderHom j).val := by
      have hcomp := congrArg (fun k : ⦋S.card - 1⦌ ⟶ ⦋n⦌ ↦ (k.toOrderHom j).val)
        (faceSubHom_comp_faceHom.{u} (Finset.subset_univ S) hS hU)
      rw [faceHom_univ] at hcomp
      exact (eqToHom_simplex_toOrderHom_val hUcard (fS.toOrderHom j)).symm.trans hcomp
    have hfT_eval (j : Fin ((T.card - 1) + 1)) :
        (fT.toOrderHom j).val = ((faceHom.{u} T hT).toOrderHom j).val := by
      have hcomp := congrArg (fun k : ⦋T.card - 1⦌ ⟶ ⦋n⦌ ↦ (k.toOrderHom j).val)
        (faceSubHom_comp_faceHom.{u} (Finset.subset_univ T) hT hU)
      rw [faceHom_univ] at hcomp
      exact (eqToHom_simplex_toOrderHom_val hUcard (fT.toOrderHom j)).symm.trans hcomp
    have hgS_eval : (faceHom.{u} S hS).toOrderHom (gS.toOrderHom ⟨0, by omega⟩) = s := by
      have hcomp := congrArg (fun k : ⦋({s} : Finset (Fin (n + 1))).card - 1⦌ ⟶ ⦋n⦌ ↦ k.toOrderHom ⟨0, by omega⟩)
        (faceSubHom_comp_faceHom.{u} (Finset.singleton_subset_iff.2 hs) hs0 hS)
      rw [faceHom_singleton] at hcomp
      exact hcomp
    have hgT_eval : (faceHom.{u} T hT).toOrderHom (gT.toOrderHom ⟨0, by omega⟩) = s := by
      have hcomp := congrArg (fun k : ⦋({s} : Finset (Fin (n + 1))).card - 1⦌ ⟶ ⦋n⦌ ↦ k.toOrderHom ⟨0, by omega⟩)
        (faceSubHom_comp_faceHom.{u} (Finset.singleton_subset_iff.2 ht) hs0 hT)
      rw [faceHom_singleton] at hcomp
      exact hcomp
    let liftTuple (c : PullbackCone (X.map gS.op) (X.map gT.op)) :
        Fin (((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1) → (c.pt ⟶ E.obj) := fun i ↦
      let i' : Fin (n + 1) := ⟨i.val, by omega⟩
      if hiS : i' ∈ S then
        c.fst ≫ iteratedRelProj E (S.card - 1) (Classical.choose ((range_faceHom.{u} S hS).symm.subset hiS))
      else
        have hiT : i' ∈ T := by
          have : i' ∈ S ∪ T := hUnion.symm ▸ Finset.mem_univ i'
          exact (Finset.mem_union.1 this).resolve_left hiS
        c.snd ≫ iteratedRelProj E (T.card - 1) (Classical.choose ((range_faceHom.{u} T hT).symm.subset hiT))
    have hLiftTupleS (c : PullbackCone (X.map gS.op) (X.map gT.op)) (j : Fin ((S.card - 1) + 1)) :
        liftTuple c (fS.toOrderHom j) = c.fst ≫ iteratedRelProj E (S.card - 1) j := by
      have hlt : (fS.toOrderHom j).val < n + 1 := by
        rw [hfS_eval j]; exact ((faceHom.{u} S hS).toOrderHom j).isLt
      have hmem : (⟨(fS.toOrderHom j).val, hlt⟩ : Fin (n + 1)) ∈ S := by
        have : (⟨(fS.toOrderHom j).val, hlt⟩ : Fin (n + 1)) = (faceHom.{u} S hS).toOrderHom j :=
          Fin.ext (hfS_eval j)
        rw [this]; exact (range_faceHom.{u} S hS).subset ⟨j, rfl⟩
      dsimp only [liftTuple]
      rw [dite_eq_left hmem]
      congr 2
      apply (strictMono_faceHom.{u} S hS).injective
      exact (Classical.choose_spec ((range_faceHom.{u} S hS).symm.subset hmem)).trans
        (Fin.ext (hfS_eval j))
    have hLiftTupleT (c : PullbackCone (X.map gS.op) (X.map gT.op)) (j : Fin ((T.card - 1) + 1)) :
        liftTuple c (fT.toOrderHom j) = c.snd ≫ iteratedRelProj E (T.card - 1) j := by
      have hlt : (fT.toOrderHom j).val < n + 1 := by
        rw [hfT_eval j]; exact ((faceHom.{u} T hT).toOrderHom j).isLt
      let i' : Fin (n + 1) := ⟨(fT.toOrderHom j).val, hlt⟩
      have hi'eq : i' = (faceHom.{u} T hT).toOrderHom j := Fin.ext (hfT_eval j)
      have hiT : i' ∈ T := hi'eq ▸ (range_faceHom.{u} T hT).subset ⟨j, rfl⟩
      dsimp only [liftTuple]
      by_cases hiS : i' ∈ S
      · rw [dite_eq_left hiS]
        have hi_eq_s : i' = s := Finset.mem_singleton.1 (hInter ▸ Finset.mem_inter.2 ⟨hiS, hiT⟩)
        have hjT : j = gT.toOrderHom ⟨0, by omega⟩ :=
          (strictMono_faceHom.{u} T hT).injective (hi'eq.symm.trans (hi_eq_s.trans hgT_eval.symm))
        have hjS : Classical.choose ((range_faceHom.{u} S hS).symm.subset hiS) = gS.toOrderHom ⟨0, by omega⟩ :=
          (strictMono_faceHom.{u} S hS).injective
            ((Classical.choose_spec ((range_faceHom.{u} S hS).symm.subset hiS)).trans
              (hi_eq_s.trans hgS_eval.symm))
        have hEqT : iteratedRelProj E (T.card - 1) j =
            iteratedRelProj E (T.card - 1) (gT.toOrderHom ⟨0, by omega⟩) :=
          congrArg (iteratedRelProj E (T.card - 1)) hjT
        rw [hjS, hEqT]
        have h1 : c.fst ≫ iteratedRelProj E (S.card - 1) (gS.toOrderHom ⟨0, by omega⟩) =
            c.fst ≫ X.map gS.op ≫ iteratedRelProj E (({s} : Finset (Fin (n + 1))).card - 1) ⟨0, by omega⟩ := by
          rw [groupoidSimplicialObjectOfRelation_map_proj]
        have h2 : c.snd ≫ iteratedRelProj E (T.card - 1) (gT.toOrderHom ⟨0, by omega⟩) =
            c.snd ≫ X.map gT.op ≫ iteratedRelProj E (({s} : Finset (Fin (n + 1))).card - 1) ⟨0, by omega⟩ := by
          rw [groupoidSimplicialObjectOfRelation_map_proj]
        rw [h1, h2, ← Category.assoc, ← Category.assoc, c.condition]
      · rw [dite_eq_right hiS]
        congr 2
        apply (strictMono_faceHom.{u} T hT).injective
        exact (Classical.choose_spec ((range_faceHom.{u} T hT).symm.subset hiT)).trans hi'eq
    have hLiftTupleRel (c : PullbackCone (X.map gS.op) (X.map gT.op)) :
        ∀ i j, ∃ r : c.pt ⟶ E.rel, r ≫ E.fst = liftTuple c i ∧ r ≫ E.snd = liftTuple c j := by
      let iS0 : Fin (((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1) :=
        fS.toOrderHom (gS.toOrderHom ⟨0, by omega⟩)
      have hToS (i : Fin (((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1)) :
          ∃ r : c.pt ⟶ E.rel, r ≫ E.fst = liftTuple c i ∧ r ≫ E.snd = liftTuple c iS0 := by
        let i' : Fin (n + 1) := ⟨i.val, by omega⟩
        by_cases hiS : i' ∈ S
        · obtain ⟨j, hj⟩ := (range_faceHom.{u} S hS).symm.subset hiS
          have hij : i = fS.toOrderHom j := Fin.ext (by rw [hfS_eval j, hj])
          rw [hij, hLiftTupleS c j, hLiftTupleS c (gS.toOrderHom ⟨0, by omega⟩)]
          obtain ⟨r, hr1, hr2⟩ := (iteratedRel_universal E (S.card - 1)).1 j (gS.toOrderHom ⟨0, by omega⟩)
          exact ⟨c.fst ≫ r, by rw [Category.assoc, hr1], by rw [Category.assoc, hr2]⟩
        · have hiT : i' ∈ T := (Finset.mem_union.1 (hUnion.symm ▸ Finset.mem_univ i')).resolve_left hiS
          obtain ⟨j, hj⟩ := (range_faceHom.{u} T hT).symm.subset hiT
          have hij : i = fT.toOrderHom j := Fin.ext (by rw [hfT_eval j, hj])
          have hiS0_T : iS0 = fT.toOrderHom (gT.toOrderHom ⟨0, by omega⟩) :=
            Fin.ext (by rw [hfS_eval, hfT_eval, hgS_eval, hgT_eval])
          rw [hij, hiS0_T, hLiftTupleT c j, hLiftTupleT c (gT.toOrderHom ⟨0, by omega⟩)]
          obtain ⟨r, hr1, hr2⟩ := (iteratedRel_universal E (T.card - 1)).1 j (gT.toOrderHom ⟨0, by omega⟩)
          exact ⟨c.snd ≫ r, by rw [Category.assoc, hr1], by rw [Category.assoc, hr2]⟩
      intro i j
      exact (E.isHomEquivalenceRelation.2 c.pt).trans (hToS i)
        ((E.isHomEquivalenceRelation.2 c.pt).symm (hToS j))
    let liftC (c : PullbackCone (X.map gS.op) (X.map gT.op)) :
        c.pt ⟶ X _⦋(Finset.univ : Finset (Fin (n + 1))).card - 1⦌ :=
      Classical.choose ((iteratedRel_universal E ((Finset.univ : Finset (Fin (n + 1))).card - 1)).2.2
        (liftTuple c) (hLiftTupleRel c))
    have hLiftC (c : PullbackCone (X.map gS.op) (X.map gT.op))
        (i : Fin (((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1)) :
        liftC c ≫ iteratedRelProj E ((Finset.univ : Finset (Fin (n + 1))).card - 1) i = liftTuple c i :=
      Classical.choose_spec ((iteratedRel_universal E ((Finset.univ : Finset (Fin (n + 1))).card - 1)).2.2
        (liftTuple c) (hLiftTupleRel c)) i
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hComm liftC (fun c ↦ ?_) (fun c ↦ ?_) (fun c m hm1 hm2 ↦ ?_))
    · -- `liftC c ≫ X.map fS.op = c.fst`
      apply (iteratedRel_universal E (S.card - 1)).2.1
      intro j
      rw [Category.assoc, groupoidSimplicialObjectOfRelation_map_proj, hLiftC c, hLiftTupleS c j]
    · -- `liftC c ≫ X.map fT.op = c.snd`
      apply (iteratedRel_universal E (T.card - 1)).2.1
      intro j
      rw [Category.assoc, groupoidSimplicialObjectOfRelation_map_proj, hLiftC c, hLiftTupleT c j]
    · -- Uniqueness of lift!
      apply (iteratedRel_universal E ((Finset.univ : Finset (Fin (n + 1))).card - 1)).2.1
      intro i
      rw [hLiftC c]
      have hiLt : i.val < n + 1 := by have := i.isLt; omega
      let i' : Fin (n + 1) := ⟨i.val, hiLt⟩
      by_cases hiS : i' ∈ S
      · obtain ⟨j, hj⟩ := (range_faceHom.{u} S hS).symm.subset hiS
        have hij : i = fS.toOrderHom j := Fin.ext (by rw [hfS_eval j, hj])
        rw [hij, hLiftTupleS c j, ← groupoidSimplicialObjectOfRelation_map_proj E fS j,
          ← Category.assoc, hm1]
      · have hiT : i' ∈ T := (Finset.mem_union.1 (hUnion.symm ▸ Finset.mem_univ i')).resolve_left hiS
        obtain ⟨j, hj⟩ := (range_faceHom.{u} T hT).symm.subset hiT
        have hij : i = fT.toOrderHom j := Fin.ext (by rw [hfT_eval j, hj])
        rw [hij, hLiftTupleT c j, ← groupoidSimplicialObjectOfRelation_map_proj E fT j,
          ← Category.assoc, hm2]
  · -- Prove `IsTruncatedObject (-1) (groupoidPairVertex ...)` via `JointlyMono₂`!
    have h1 : ((1 : ℕ) : ℤ) - 2 = -1 := by norm_num
    rw [h1, isTruncatedObject_groupoidPairVertex_nerve_iff]
    rw [groupoidSimplicialObjectOfRelation_δ_one, groupoidSimplicialObjectOfRelation_δ_zero]
    exact E.isHomEquivalenceRelation.1

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Example 6.4.3.3 (equivalence of categories).** For any small category `D` with pullbacks,
`oneEfficientGroupoidToRelation D` is an equivalence of categories between 1-efficient groupoid
objects of `D` and internal equivalence relations in `D`. -/
instance oneEfficientGroupoidToRelation_isEquivalence (D : Type u) [SmallCategory D]
    [HasPullbacks D] : (oneEfficientGroupoidToRelation D).IsEquivalence := by
  have : (oneEfficientGroupoidToRelation D).Full :=
    (oneEfficientGroupoidToRelation_fullyFaithful D).full
  have : (oneEfficientGroupoidToRelation D).Faithful :=
    (oneEfficientGroupoidToRelation_fullyFaithful D).faithful
  have : (oneEfficientGroupoidToRelation D).EssSurj := by
    refine ⟨fun E ↦ ⟨⟨groupoidSimplicialObjectOfRelation E,
      isNEfficientGroupoid_one_of_relation E⟩, ⟨?_⟩⟩⟩
    exact
      { hom :=
          { objHom := 𝟙 E.obj
            relHom := 𝟙 E.rel
            w_fst := (Category.id_comp E.fst).trans ((Category.comp_id E.fst).symm.trans
              (congrArg (· ≫ 𝟙 E.obj) (groupoidSimplicialObjectOfRelation_δ_one E).symm))
            w_snd := (Category.id_comp E.snd).trans ((Category.comp_id E.snd).symm.trans
              (congrArg (· ≫ 𝟙 E.obj) (groupoidSimplicialObjectOfRelation_δ_zero E).symm)) }
        inv :=
          { objHom := 𝟙 E.obj
            relHom := 𝟙 E.rel
            w_fst := (congrArg (𝟙 E.rel ≫ ·) (groupoidSimplicialObjectOfRelation_δ_one E)).trans
              ((Category.id_comp E.fst).trans (Category.comp_id E.fst).symm)
            w_snd := (congrArg (𝟙 E.rel ≫ ·) (groupoidSimplicialObjectOfRelation_δ_zero E)).trans
              ((Category.id_comp E.snd).trans (Category.comp_id E.snd).symm) }
        hom_inv_id := InternalEquivalenceRelation.Hom.ext (Category.id_comp _)
        inv_hom_id := InternalEquivalenceRelation.Hom.ext (Category.id_comp _) }
  exact Functor.IsEquivalence.mk

/-- **HTT Example 6.4.3.3 (bundled equivalence of categories).** -/
def oneEfficientGroupoidEquivalence (D : Type u) [SmallCategory D] [HasPullbacks D] :
    (oneEfficientGroupoidObjectProperty D).FullSubcategory ≌ InternalEquivalenceRelation D :=
  (oneEfficientGroupoidToRelation D).asEquivalence

/-- The full subcomplex of `simplicialObjectCategory (nerve D)` spanned by 1-efficient groupoid
objects in `nerve D`. -/
@[expose] def oneEfficientGroupoidSubcomplex (D : Type u) [SmallCategory D] :
    Subcomplex (simplicialObjectCategory (nerve D)) where
  obj d :=
    { s | ∀ i : Fin (d.unop.len + 1),
        IsNEfficientGroupoid 1 (simplicialObjectVertexEquiv (nerve D)
          ((simplicialObjectCategory (nerve D)).map
            (SimplexCategory.const ⦋0⦌ d.unop i).op s)) }
  map f := by
    intro s hs i
    rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop f, ← op_comp]
    exact hs (f.unop.toOrderHom i)

/-- Isomorphism between the nerve of 1-efficient ordinary groupoid objects in `D` and the full
subcomplex of `simplicialObjectCategory (nerve D)` spanned by 1-efficient groupoid objects. -/
def oneEfficientGroupoidSubcomplexIso (D : Type u) [SmallCategory D] :
    nerve (oneEfficientGroupoidObjectProperty D).FullSubcategory ≅
      (oneEfficientGroupoidSubcomplex D : SSet.{u}) := by
  let incl : (oneEfficientGroupoidObjectProperty D).FullSubcategory ⥤ SimplicialObject D :=
    (oneEfficientGroupoidObjectProperty D).ι
  let f : nerve (oneEfficientGroupoidObjectProperty D).FullSubcategory ⟶
      simplicialObjectCategory (nerve D) :=
    nerveMap incl ≫ (ordinarySimplicialObjectNerveIso D).hom
  have hFactor : ∀ n (s : (nerve (oneEfficientGroupoidObjectProperty D).FullSubcategory) _⦋n⦌),
      f.app (op ⦋n⦌) s ∈ (oneEfficientGroupoidSubcomplex D).obj (op ⦋n⦌) := by
    intro n s i
    change IsNEfficientGroupoid 1 (simplicialObjectVertexEquiv (nerve D)
      ((simplicialObjectCategory (nerve D)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
        ((ordinarySimplicialObjectNerveIso D).hom.app (op ⦋n⦌) ((nerveMap incl).app (op ⦋n⦌) s))))
    have hnat := NatTrans.naturality_apply (ordinarySimplicialObjectNerveIso D).hom
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op ((nerveMap incl).app (op ⦋n⦌) s)
    rw [← hnat]
    have hv : ((nerve (SimplicialObject D)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op)
        ((nerveMap incl).app (op ⦋n⦌) s) = nerveVertex (s.obj i).obj := by
      apply ComposableArrows.ext₀; rfl
    rw [hv, simplicialObjectVertexEquiv_ordinarySimplicialObjectNerveIso]
    exact (s.obj i).property
  let homMap : nerve (oneEfficientGroupoidObjectProperty D).FullSubcategory ⟶
      (oneEfficientGroupoidSubcomplex D : SSet.{u}) :=
    { app := fun ⟨⟨n⟩⟩ ↦ ↾fun s ↦ ⟨f.app (op ⦋n⦌) s, hFactor n s⟩
      naturality := by
        rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ ⟨θ⟩
        apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext
        exact ConcreteCategory.congr_hom (f.naturality θ.op) s }
  have : IsIso homMap := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun ⟨⟨n⟩⟩ ↦ ?_
    apply (CategoryTheory.isIso_iff_bijective _).2
    constructor
    · intro s t hst
      have hf : f.app (op ⦋n⦌) s = f.app (op ⦋n⦌) t := congrArg Subtype.val hst
      have hincl : (nerveMap incl).app (op ⦋n⦌) s = (nerveMap incl).app (op ⦋n⦌) t :=
        ((CategoryTheory.isIso_iff_bijective ((ordinarySimplicialObjectNerveIso D).hom.app (op ⦋n⦌))).1
          inferInstance).1 hf
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun {i j} hij ↦ ?_)
      · apply ObjectProperty.FullSubcategory.ext
        exact congrArg (fun c : ComposableArrows (SimplicialObject D) n ↦ c.obj i) hincl
      · apply InducedCategory.hom_ext
        have h1 := CategoryTheory.Functor.congr_hom hincl hij
        change (s.map hij).hom = eqToHom _ ≫ (t.map hij).hom ≫ eqToHom _ at h1
        have hEq {a b : (oneEfficientGroupoidObjectProperty D).FullSubcategory} (e : a = b) :
            (eqToHom e).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj e) := by
          subst e; rfl
        simpa only [ObjectProperty.FullSubcategory.comp_hom, hEq] using h1
    · rintro ⟨y, hy⟩
      let s₀ : ComposableArrows (SimplicialObject D) n :=
        (ordinarySimplicialObjectNerveIso D).inv.app (op ⦋n⦌) y
      have hprop (i : Fin (n + 1)) : oneEfficientGroupoidObjectProperty D (s₀.obj i) := by
        have hyi := hy i
        have hnat := NatTrans.naturality_apply (ordinarySimplicialObjectNerveIso D).hom
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s₀
        have hy_eq : (ordinarySimplicialObjectNerveIso D).hom.app (op ⦋n⦌) s₀ = y :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (ordinarySimplicialObjectNerveIso D).inv_hom_id _) y
        rw [hy_eq] at hnat
        have hv : ((nerve (SimplicialObject D)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) s₀ =
            nerveVertex (s₀.obj i) := by
          apply ComposableArrows.ext₀; rfl
        rw [hv] at hnat
        change IsNEfficientGroupoid 1 (ordinarySimplicialObjectToNerve (s₀.obj i))
        rw [← simplicialObjectVertexEquiv_ordinarySimplicialObjectNerveIso, hnat]
        exact hyi
      let s : ComposableArrows (oneEfficientGroupoidObjectProperty D).FullSubcategory n :=
        { obj := fun i ↦ ⟨s₀.obj i, hprop i⟩
          map := fun f ↦ ObjectProperty.homMk (s₀.map f)
          map_id := fun i ↦ InducedCategory.hom_ext (s₀.map_id i)
          map_comp := fun f g ↦ InducedCategory.hom_ext (s₀.map_comp f g) }
      refine ⟨s, Subtype.ext ?_⟩
      change (ordinarySimplicialObjectNerveIso D).hom.app (op ⦋n⦌) ((nerveMap incl).app (op ⦋n⦌) s) = y
      have : (nerveMap incl).app (op ⦋n⦌) s = s₀ := rfl
      rw [this]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (ordinarySimplicialObjectNerveIso D).inv_hom_id _) y
  exact asIso homMap

/-- **HTT Example 6.4.3.3 (∞-categorical / nerve comparison map).** Maps the full subcomplex of
1-efficient groupoid objects in `simplicialObjectCategory (nerve D)` to
`nerve (InternalEquivalenceRelation D)`. -/
def oneEfficientGroupoidNerveComparison (D : Type u) [SmallCategory D] :
    (oneEfficientGroupoidSubcomplex D : SSet.{u}) ⟶ nerve (InternalEquivalenceRelation D) :=
  (oneEfficientGroupoidSubcomplexIso D).inv ≫ nerveMap (oneEfficientGroupoidToRelation D)

/-- **HTT Example 6.4.3.3 (categorical equivalence on nerves).** For any small category `D` with
pullbacks, the ∞-category of 1-efficient groupoid objects in `nerve D` is categorically equivalent
to the nerve of the ordinary category of internal equivalence relations in `D`. -/
theorem isCategoricalEquivalence_oneEfficientGroupoidNerveComparison
    (D : Type u) [SmallCategory D] [HasPullbacks D] :
    SimplicialMap.IsCategoricalEquivalence (oneEfficientGroupoidNerveComparison D) := by
  dsimp only [oneEfficientGroupoidNerveComparison]
  exact SimplicialMap.IsCategoricalEquivalence.comp
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)
    (isCategoricalEquivalence_nerveMap_of_isEquivalence (oneEfficientGroupoidToRelation D))

end

end HigherToposTheory
