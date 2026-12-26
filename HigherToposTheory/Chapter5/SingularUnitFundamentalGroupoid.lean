module

public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic

import HigherToposTheory.Chapter1.FundamentalGroupoidComparison
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter4.SingularGroupoidCompletion
import HigherToposTheory.Chapter5.FiniteKanHomotopyClasses
import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

/-!
# Fundamental groupoids of simplicial sets and their singular replacements

The canonical groupoid completion of HTT Remark 1.2.5.5 induces an
equivalence on the ordinary fundamental groupoids. The source simplicial
set can be arbitrary, as needed for the finite models in HTT Remark 5.4.1.6.
-/

public section

open CategoryTheory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem toFundamentalGroupoid_natural {X Y : SSet.{u}} (f : X ⟶ Y) :
    mapHomotopyCategory f ⋙ toFundamentalGroupoid Y =
      toFundamentalGroupoid X ⋙ mapFundamentalGroupoid f := by
  refine SSet.Truncated.HomotopyCategory.functor_ext (fun _ ↦ rfl) ?_
  intro x y e
  let e' : SSet.Edge x y := SSet.Edge.ofTruncated e
  change (toFundamentalGroupoid Y).map
      ((mapHomotopyCategory f).map (SSet.HomotopyCategory.homMk e')) =
    𝟙 _ ≫ (mapFundamentalGroupoid f).map
      ((toFundamentalGroupoid X).map (SSet.HomotopyCategory.homMk e')) ≫ 𝟙 _
  simp

private theorem toFundamentalGroupoid_cancel {X : SSet.{u}} {G : Type u} [Groupoid G]
    {F F' : X.FundamentalGroupoid ⥤ G}
    (h : toFundamentalGroupoid X ⋙ F = toFundamentalGroupoid X ⋙ F') : F = F' := by
  refine SSet.FundamentalGroupoid.functor_ext
    (fun x ↦ Functor.congr_obj h (SSet.HomotopyCategory.mk x)) ?_
  intro x y e
  simpa only [Functor.comp_obj, Functor.comp_map, toFundamentalGroupoid_obj_mk,
    toFundamentalGroupoid_map_homMk] using
    Functor.congr_hom h (SSet.HomotopyCategory.homMk e)

private noncomputable def groupoidNerveDesc {X : SSet.{u}} {G : Type u} [Groupoid G]
    (g : X ⟶ nerve G) : X.FundamentalGroupoid ⥤ G :=
  letI : (nerve G).KanComplex := kanComplex_nerve_of_isGroupoid G
  mapFundamentalGroupoid g ⋙ fromFundamentalGroupoid (nerve G) ⋙
    (nerveAdjunction.counit.app (Cat.of G)).toFunctor

-- The nerve adjunction factors through the fundamental groupoid when the target is a groupoid.
private theorem groupoidNerveDesc_adj {X : SSet.{u}} {G : Type u} [Groupoid G]
    (g : X ⟶ nerve G) :
    toFundamentalGroupoid X ⋙ groupoidNerveDesc g =
      ((nerveAdjunction.homEquiv X (Cat.of G)).symm g).toFunctor := by
  let : (nerve G).KanComplex := kanComplex_nerve_of_isGroupoid G
  let counit : (nerve G).HomotopyCategory ⥤ G := (nerveAdjunction.counit.app (Cat.of G)).toFunctor
  have h : toFundamentalGroupoid (nerve G) ⋙ fromFundamentalGroupoid (nerve G) =
      𝟭 (nerve G).HomotopyCategory :=
    congrArg Cat.Hom.toFunctor (homotopyCategoryIsoFundamentalGroupoid (nerve G)).hom_inv_id
  change toFundamentalGroupoid X ⋙ (mapFundamentalGroupoid g ⋙
    (fromFundamentalGroupoid (nerve G) ⋙ counit)) = _
  calc
    _ = mapHomotopyCategory g ⋙
        ((toFundamentalGroupoid (nerve G) ⋙ fromFundamentalGroupoid (nerve G)) ⋙ counit) := by
      rw [← Functor.assoc, ← toFundamentalGroupoid_natural]
      simp only [Functor.assoc]
    _ = mapHomotopyCategory g ⋙ counit := by rw [h, Functor.id_comp]
    _ = _ := congrArg Cat.Hom.toFunctor
      (nerveAdjunction.homEquiv_counit X (Cat.of G) g).symm

private noncomputable def groupoidNerveMk {X : SSet.{u}} {G : Type u} [Groupoid G]
    (F : X.FundamentalGroupoid ⥤ G) : X ⟶ nerve G :=
  nerveAdjunction.homEquiv X (Cat.of G) (toFundamentalGroupoid X ⋙ F).toCatHom

private theorem groupoidNerveDesc_mk {X : SSet.{u}} {G : Type u} [Groupoid G]
    (F : X.FundamentalGroupoid ⥤ G) : groupoidNerveDesc (groupoidNerveMk F) = F := by
  apply toFundamentalGroupoid_cancel
  rw [groupoidNerveDesc_adj, groupoidNerveMk, Equiv.symm_apply_apply]
  rfl

private theorem groupoidNerveMk_desc {X : SSet.{u}} {G : Type u} [Groupoid G]
    (g : X ⟶ nerve G) : groupoidNerveMk (groupoidNerveDesc g) = g := by
  apply (nerveAdjunction.homEquiv X (Cat.of G)).symm.injective
  rw [groupoidNerveMk, Equiv.symm_apply_apply]
  exact Cat.Hom.ext (groupoidNerveDesc_adj g)

private theorem groupoidNerveMk_pre {X Y : SSet.{u}} {G : Type u} [Groupoid G]
    (f : X ⟶ Y) (F : Y.FundamentalGroupoid ⥤ G) :
    f ≫ groupoidNerveMk F = groupoidNerveMk (mapFundamentalGroupoid f ⋙ F) := by
  have h : hoFunctor.map f ≫ (toFundamentalGroupoid Y ⋙ F).toCatHom =
      (toFundamentalGroupoid X ⋙ (mapFundamentalGroupoid f ⋙ F)).toCatHom := by
    apply Cat.Hom.ext
    change mapHomotopyCategory f ⋙ (toFundamentalGroupoid Y ⋙ F) =
      toFundamentalGroupoid X ⋙ (mapFundamentalGroupoid f ⋙ F)
    rw [← Functor.assoc, toFundamentalGroupoid_natural, Functor.assoc]
  exact (nerveAdjunction.homEquiv_naturality_left f _).symm.trans
    (congrArg (nerveAdjunction.homEquiv X (Cat.of G)) h)

private theorem groupoidNerveMk_post {X : SSet.{u}} {G H : Type u} [Groupoid G] [Groupoid H]
    (F : X.FundamentalGroupoid ⥤ G) (L : G ⥤ H) :
    groupoidNerveMk F ≫ nerveMap L = groupoidNerveMk (F ⋙ L) := by
  exact (nerveAdjunction.homEquiv_naturality_right
    (toFundamentalGroupoid X ⋙ F).toCatHom L.toCatHom).symm

private theorem bijective_mapπ₀_pre {A B Q : SSet.{u}} (f : A ⟶ B)
    (h : HasSimplicialHomotopyInverse ((pre f).app Q)) :
    Function.Bijective (mapπ₀ ((pre f).app Q)) :=
  (CategoryTheory.isIso_iff_bijective (π₀Functor.map ((pre f).app Q))).mp
    (simplicialGeometricWeakEquivalences_invertedBy_components _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse h))

private theorem simplicialMapClass_pre {A B Q : SSet.{u}} (f : A ⟶ B) (g : B ⟶ Q) :
    mapπ₀ ((pre f).app Q) (simplicialMapClass g) = simplicialMapClass (f ≫ g) := by
  rw [simplicialMapClass, mapπ₀_mk, functionSpaceVertexEquiv_pre]
  rfl

private noncomputable def groupoidNerveDescIso {X : SSet.{u}} {G : Type u} [Groupoid G]
    {f g : X ⟶ nerve G} (h : SSet.Homotopy f g) :
    groupoidNerveDesc f ≅ groupoidNerveDesc g :=
  Functor.isoWhiskerRight (congrMapFundamentalGroupoid h) _

/-- A geometric weak equivalence induces an equivalence on fundamental groupoids
of arbitrary simplicial sets. -/
theorem isEquivalence_mapFundamentalGroupoid_of_simplicialGeometricWeakEquivalences
    {A B : SSet.{u}} {f : A ⟶ B} (hf : simplicialGeometricWeakEquivalences f) :
    (mapFundamentalGroupoid f).IsEquivalence := by
  let F := mapFundamentalGroupoid f
  let : (nerve A.FundamentalGroupoid).KanComplex :=
    kanComplex_nerve_of_isGroupoid A.FundamentalGroupoid
  let : (nerve B.FundamentalGroupoid).KanComplex :=
    kanComplex_nerve_of_isGroupoid B.FundamentalGroupoid
  let a := groupoidNerveMk (𝟭 A.FundamentalGroupoid)
  let b := groupoidNerveMk (𝟭 B.FundamentalGroupoid)
  -- Lift the identity test for A to obtain the inverse up to natural isomorphism on A.
  obtain ⟨z, hz⟩ := (bijective_mapπ₀_pre f
    (hasSimplicialHomotopyInverse_pre_of_geometricWeakEquivalence hf
      (nerve A.FundamentalGroupoid))).surjective (simplicialMapClass a)
  obtain ⟨g, rfl⟩ := simplicialMapClass_surjective B (nerve A.FundamentalGroupoid) z
  rw [simplicialMapClass_pre] at hz
  let G := groupoidNerveDesc g
  have hleft : F ⋙ G ≅ 𝟭 A.FundamentalGroupoid := by
    have i := groupoidNerveDescIso ((simplicialMapClass_eq_iff_homotopy _ _).1 hz).some
    rw [← groupoidNerveMk_desc g, groupoidNerveMk_pre, groupoidNerveDesc_mk] at i
    simpa only [a, groupoidNerveDesc_mk] using i
  have hn : a ≫ nerveMap F = f ≫ b := by
    simp only [a, b, groupoidNerveMk_post, groupoidNerveMk_pre, Functor.id_comp,
      Functor.comp_id, F]
  -- Injectivity of the test for B gives the inverse up to natural isomorphism on B.
  have hrightClass : simplicialMapClass (g ≫ nerveMap F) = simplicialMapClass b := by
    apply (bijective_mapπ₀_pre f
      (hasSimplicialHomotopyInverse_pre_of_geometricWeakEquivalence hf
        (nerve B.FundamentalGroupoid))).injective
    simp only [simplicialMapClass_pre]
    rw [← Category.assoc, ← hn, ← simplicialMapClasses_map_class (f ≫ g),
      ← simplicialMapClasses_map_class a, hz]
  have hright : G ⋙ F ≅ 𝟭 B.FundamentalGroupoid := by
    have i := groupoidNerveDescIso ((simplicialMapClass_eq_iff_homotopy _ _).1 hrightClass).some
    rw [← groupoidNerveMk_desc g, groupoidNerveMk_post, groupoidNerveDesc_mk] at i
    simpa only [b, groupoidNerveDesc_mk] using i
  exact (CategoryTheory.Equivalence.mk F G hleft.symm hright).isEquivalence_functor

/-- For every simplicial set, the actual realization–singular unit induces an
equivalence of fundamental groupoids. -/
theorem isEquivalence_mapFundamentalGroupoid_singularRealizationUnit (K : SSet.{u}) :
    (mapFundamentalGroupoid (sSetTopAdj.unit.app K)).IsEquivalence :=
  isEquivalence_mapFundamentalGroupoid_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_unit K)

end HigherToposTheory
