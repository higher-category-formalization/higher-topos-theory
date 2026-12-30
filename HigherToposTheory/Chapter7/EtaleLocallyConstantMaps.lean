module

public import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
public import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
public import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
public import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
public import HigherToposTheory.Chapter6.FinalInfinityTopos
public import HigherToposTheory.Chapter6.SliceGeometricMorphism
public import HigherToposTheory.Chapter6.SliceTautologicalArrow
public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
public import HigherToposTheory.Chapter7.LeftAdjointableSquares
public import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
public import HigherToposTheory.Chapter7.ToposSpaceTensoring
public import LeanFormalizations.Quasicategories.KanReplacement

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.RealizedLiftingTests
import HigherToposTheory.Chapter5.ColimitDiagramRestriction
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import HigherToposTheory.Chapter3.OppositeFunctorSimplicialSets
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.CompactProjectiveSpaces
import HigherToposTheory.Chapter5.LeftExactLimits
import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.EffectiveEpimorphismPullbacks
import HigherToposTheory.Chapter6.FilteredToposCartesianSections.ToposExactness
import HigherToposTheory.Chapter6.GiraudAxiomsFromDescent
import HigherToposTheory.Chapter6.InfinitySubobjects
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SiteSheafUniversalProperty
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Product and exponential comparisons for constant sheaves

For the constant-sheaf inverse image of an ∞-topos, we construct the natural product comparison
and its exponential mate on homotopy categories. The product comparison commutes with both
chosen projections. The exponential mate at a retract is invertible whenever it is invertible
at the ambient space. For compact exponents this reduces invertibility to the realizations of
finite simplicial sets. A section of a constant object also factors through constant points on an
effective-epimorphic family. When the exponential mate is invertible at the chosen source,
every chart identifies the restricted map with the constant image of a single map of spaces.
These results are used in the compact-source case of
[Martini–Wolf, Corollary B.3](https://arxiv.org/html/2209.05103).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open HigherToposTheory.ToposSpaceTensoring
open HigherToposTheory.FilteredDiagonalBaseChange
open HigherToposTheory.ElementaryToposCartesianClosed
open LeanFormalizations.Quasicategories (IsFinal IsInitial arrowEndpoint
  exists_edge_of_homotopyCategory_hom quasicategory_op)
open LeanFormalizations.Quasicategories (kanReplacement kanReplacementUnit
  kanComplex_kanReplacement toKanHomotopyCategory
  isIso_toKanHomotopyCategory_map_of_anodyneExtensions anodyneExtensions_kanReplacementUnit)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

namespace EtaleLocallyConstantMaps

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Categorical mates and homotopy-category natural isomorphisms -/

section OrdinaryMates

variable {𝒞 𝒟 ℰ ℱ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ] [Category ℱ]

private theorem map_homEquiv_comp_counit {P : 𝒞 ⥤ 𝒟} {E : 𝒟 ⥤ 𝒞} (adj : P ⊣ E)
    {X : 𝒞} {Y : 𝒟} (f : P.obj X ⟶ Y) :
    P.map (adj.homEquiv X Y f) ≫ adj.counit.app Y = f := by
  have h := (adj.homEquiv X Y).symm_apply_apply f
  rwa [adj.homEquiv_counit] at h

/-- The right-adjoint mate `E₁ ⋙ F' ⟶ F ⋙ E₂` associated to a natural transformation
`α : F' ⋙ P₂ ⟶ P₁ ⋙ F` and adjunctions `adj₁ : P₁ ⊣ E₁`, `adj₂ : P₂ ⊣ E₂`.
Explicitly, at `M : 𝒟`, it is the `adj₂`-transpose of `α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M)`. -/
def rightMate {P₁ : 𝒞 ⥤ 𝒟} {E₁ : 𝒟 ⥤ 𝒞} {P₂ : ℰ ⥤ ℱ} {E₂ : ℱ ⥤ ℰ}
    {F : 𝒟 ⥤ ℱ} {F' : 𝒞 ⥤ ℰ}
    (adj₁ : P₁ ⊣ E₁) (adj₂ : P₂ ⊣ E₂) (α : F' ⋙ P₂ ⟶ P₁ ⋙ F) :
    E₁ ⋙ F' ⟶ F ⋙ E₂ where
  app M := adj₂.homEquiv (F'.obj (E₁.obj M)) (F.obj M)
    (α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M))
  naturality M N f := by
    apply (adj₂.homEquiv _ _).symm.injective
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [adj₂.homEquiv_counit, adj₂.homEquiv_counit,
      P₂.map_comp, P₂.map_comp, Category.assoc, Category.assoc]
    have hL : P₂.map (adj₂.homEquiv (F'.obj (E₁.obj N)) (F.obj N)
        (α.app (E₁.obj N) ≫ F.map (adj₁.counit.app N))) ≫ adj₂.counit.app (F.obj N) =
        α.app (E₁.obj N) ≫ F.map (adj₁.counit.app N) :=
      map_homEquiv_comp_counit adj₂ (α.app (E₁.obj N) ≫ F.map (adj₁.counit.app N))
    have hR : P₂.map (adj₂.homEquiv (F'.obj (E₁.obj M)) (F.obj M)
        (α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M))) ≫ adj₂.counit.app (F.obj M) =
        α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M) :=
      map_homEquiv_comp_counit adj₂ (α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M))
    have hnat₁ : P₂.map (F'.map (E₁.map f)) ≫ α.app (E₁.obj N) =
        α.app (E₁.obj M) ≫ F.map (P₁.map (E₁.map f)) :=
      α.naturality (E₁.map f)
    have hnat₂ : P₂.map (E₂.map (F.map f)) ≫ adj₂.counit.app (F.obj N) =
        adj₂.counit.app (F.obj M) ≫ F.map f :=
      adj₂.counit.naturality (F.map f)
    have hnatC₁ : P₁.map (E₁.map f) ≫ adj₁.counit.app N = adj₁.counit.app M ≫ f :=
      adj₁.counit.naturality f
    calc
      P₂.map (F'.map (E₁.map f)) ≫
          P₂.map ((adj₂.homEquiv (F'.obj (E₁.obj N)) (F.obj N))
            (α.app (E₁.obj N) ≫ F.map (adj₁.counit.app N))) ≫
          adj₂.counit.app (F.obj N)
        = P₂.map (F'.map (E₁.map f)) ≫ α.app (E₁.obj N) ≫ F.map (adj₁.counit.app N) := by
          rw [hL]
      _ = α.app (E₁.obj M) ≫ F.map (P₁.map (E₁.map f) ≫ adj₁.counit.app N) := by
          rw [← Category.assoc, hnat₁, Category.assoc, ← F.map_comp]
      _ = (α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M)) ≫ F.map f := by
          rw [hnatC₁, F.map_comp, Category.assoc]
      _ = P₂.map ((adj₂.homEquiv (F'.obj (E₁.obj M)) (F.obj M))
            (α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M))) ≫
          adj₂.counit.app (F.obj M) ≫ F.map f := by
          rw [← Category.assoc, hR]
      _ = P₂.map ((adj₂.homEquiv (F'.obj (E₁.obj M)) (F.obj M))
            (α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M))) ≫
          P₂.map (E₂.map (F.map f)) ≫ adj₂.counit.app (F.obj N) := by
          rw [hnat₂]

theorem adj_homEquiv_symm_rightMate {P₁ : 𝒞 ⥤ 𝒟} {E₁ : 𝒟 ⥤ 𝒞} {P₂ : ℰ ⥤ ℱ} {E₂ : ℱ ⥤ ℰ}
    {F : 𝒟 ⥤ ℱ} {F' : 𝒞 ⥤ ℰ}
    (adj₁ : P₁ ⊣ E₁) (adj₂ : P₂ ⊣ E₂) (α : F' ⋙ P₂ ⟶ P₁ ⋙ F) (M : 𝒟) :
    (adj₂.homEquiv (F'.obj (E₁.obj M)) (F.obj M)).symm ((rightMate adj₁ adj₂ α).app M) =
      α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M) :=
  Equiv.symm_apply_apply _ _

theorem map_rightMate_comp_counit {P₁ : 𝒞 ⥤ 𝒟} {E₁ : 𝒟 ⥤ 𝒞} {P₂ : ℰ ⥤ ℱ} {E₂ : ℱ ⥤ ℰ}
    {F : 𝒟 ⥤ ℱ} {F' : 𝒞 ⥤ ℰ}
    (adj₁ : P₁ ⊣ E₁) (adj₂ : P₂ ⊣ E₂) (α : F' ⋙ P₂ ⟶ P₁ ⋙ F) (M : 𝒟) :
    P₂.map ((rightMate adj₁ adj₂ α).app M) ≫ adj₂.counit.app (F.obj M) =
      α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M) :=
  map_homEquiv_comp_counit adj₂ _

/-- Vertical pasting of right mates along a composition of adjunctions. -/
private theorem rightMate_comp {𝒢 ℋ : Type*} [Category 𝒢] [Category ℋ]
    {P₁ : 𝒞 ⥤ 𝒟} {E₁ : 𝒟 ⥤ 𝒞} {P₁' : 𝒟 ⥤ 𝒢} {E₁' : 𝒢 ⥤ 𝒟}
    {P₂ : ℰ ⥤ ℱ} {E₂ : ℱ ⥤ ℰ} {P₂' : ℱ ⥤ ℋ} {E₂' : ℋ ⥤ ℱ}
    {F_C : 𝒞 ⥤ ℰ} {F_D : 𝒟 ⥤ ℱ} {F_G : 𝒢 ⥤ ℋ}
    (adj₁ : P₁ ⊣ E₁) (adj₁' : P₁' ⊣ E₁')
    (adj₂ : P₂ ⊣ E₂) (adj₂' : P₂' ⊣ E₂')
    (α : F_C ⋙ P₂ ⟶ P₁ ⋙ F_D) (β : F_D ⋙ P₂' ⟶ P₁' ⋙ F_G) :
    rightMate (adj₁.comp adj₁') (adj₂.comp adj₂')
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α P₂' ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft P₁ β ≫
        (Functor.associator _ _ _).inv) =
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft E₁' (rightMate adj₁ adj₂ α) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (rightMate adj₁' adj₂' β) E₂ ≫
        (Functor.associator _ _ _).hom := by
  ext M
  apply ((adj₂.comp adj₂').homEquiv (F_C.obj ((E₁' ⋙ E₁).obj M)) (F_G.obj M)).symm.injective
  have hL := adj_homEquiv_symm_rightMate (adj₁.comp adj₁') (adj₂.comp adj₂')
    ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α P₂' ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft P₁ β ≫
      (Functor.associator _ _ _).inv) M
  rw [hL, (adj₂.comp adj₂').homEquiv_counit]
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj, Functor.comp_map]
  simp only [Category.id_comp, Category.comp_id, P₂.map_comp, P₂'.map_comp, Category.assoc]
  rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app]
  have h1 : P₂.map (E₂.map ((rightMate adj₁' adj₂' β).app M)) ≫
      adj₂.counit.app (E₂'.obj (F_G.obj M)) =
      adj₂.counit.app (F_D.obj (E₁'.obj M)) ≫ (rightMate adj₁' adj₂' β).app M :=
    adj₂.counit.naturality ((rightMate adj₁' adj₂' β).app M)
  have h2 := map_rightMate_comp_counit adj₁ adj₂ α (E₁'.obj M)
  have h3 := map_rightMate_comp_counit adj₁' adj₂' β M
  have hnat : P₂'.map (F_D.map (adj₁.counit.app (E₁'.obj M))) ≫ β.app (E₁'.obj M) =
      β.app (P₁.obj (E₁.obj (E₁'.obj M))) ≫ F_G.map (P₁'.map (adj₁.counit.app (E₁'.obj M))) :=
    β.naturality (adj₁.counit.app (E₁'.obj M))
  symm
  dsimp only [Functor.comp_obj, Functor.id_obj]
  calc
    P₂'.map (P₂.map ((rightMate adj₁ adj₂ α).app (E₁'.obj M))) ≫
        P₂'.map (P₂.map (E₂.map ((rightMate adj₁' adj₂' β).app M))) ≫
        P₂'.map (adj₂.counit.app (E₂'.obj (F_G.obj M))) ≫ adj₂'.counit.app (F_G.obj M)
      = P₂'.map (P₂.map ((rightMate adj₁ adj₂ α).app (E₁'.obj M))) ≫
          P₂'.map (P₂.map (E₂.map ((rightMate adj₁' adj₂' β).app M)) ≫
            adj₂.counit.app (E₂'.obj (F_G.obj M))) ≫
          adj₂'.counit.app (F_G.obj M) := by
        rw [P₂'.map_comp, Category.assoc]
    _ = P₂'.map (P₂.map ((rightMate adj₁ adj₂ α).app (E₁'.obj M)) ≫
          adj₂.counit.app (F_D.obj (E₁'.obj M))) ≫
          P₂'.map ((rightMate adj₁' adj₂' β).app M) ≫ adj₂'.counit.app (F_G.obj M) := by
        rw [h1, P₂'.map_comp, P₂'.map_comp, Category.assoc, Category.assoc]
    _ = P₂'.map (α.app (E₁.obj (E₁'.obj M))) ≫
          (P₂'.map (F_D.map (adj₁.counit.app (E₁'.obj M))) ≫ β.app (E₁'.obj M)) ≫
          F_G.map (adj₁'.counit.app M) := by
        rw [h2, h3, P₂'.map_comp, Category.assoc, Category.assoc]
    _ = P₂'.map (α.app (E₁.obj (E₁'.obj M))) ≫
          β.app (P₁.obj (E₁.obj (E₁'.obj M))) ≫
          F_G.map (P₁'.map (adj₁.counit.app (E₁'.obj M))) ≫ F_G.map (adj₁'.counit.app M) := by
        rw [hnat, Category.assoc]
    _ = P₂'.map (α.app (E₁.obj (E₁'.obj M))) ≫
          β.app (P₁.obj (E₁.obj (E₁'.obj M))) ≫
          F_G.map (P₁'.map (adj₁.counit.app (E₁'.obj M)) ≫ adj₁'.counit.app M) := by
        rw [F_G.map_comp]

/-- `rightMate adj₁ adj₂` is the left inverse of `pushPullTransform adj₂ adj₁`. -/
private theorem rightMate_pushPullTransform {P₁ : 𝒞 ⥤ 𝒟} {E₁ : 𝒟 ⥤ 𝒞} {P₂ : ℰ ⥤ ℱ} {E₂ : ℱ ⥤ ℰ}
    {F : 𝒟 ⥤ ℱ} {F' : 𝒞 ⥤ ℰ}
    (adj₁ : P₁ ⊣ E₁) (adj₂ : P₂ ⊣ E₂) (η : E₁ ⋙ F' ⟶ F ⋙ E₂) :
    rightMate adj₁ adj₂ (pushPullTransform adj₂ adj₁ η) = η := by
  ext M
  apply (adj₂.homEquiv (F'.obj (E₁.obj M)) (F.obj M)).symm.injective
  rw [adj_homEquiv_symm_rightMate, pushPullTransform_app, adj₂.homEquiv_counit]
  dsimp only [Functor.comp_obj, Functor.comp_map]
  simp only [Category.assoc]
  have hnatC : adj₂.counit.app (F.obj (P₁.obj (E₁.obj M))) ≫ F.map (adj₁.counit.app M) =
      P₂.map (E₂.map (F.map (adj₁.counit.app M))) ≫ adj₂.counit.app (F.obj M) :=
    (adj₂.counit.naturality (F.map (adj₁.counit.app M))).symm
  have hnatEta : η.app (P₁.obj (E₁.obj M)) ≫ E₂.map (F.map (adj₁.counit.app M)) =
      F'.map (E₁.map (adj₁.counit.app M)) ≫ η.app M :=
    (η.naturality (adj₁.counit.app M)).symm
  calc
    P₂.map (F'.map (adj₁.unit.app (E₁.obj M))) ≫
        P₂.map (η.app (P₁.obj (E₁.obj M))) ≫
        adj₂.counit.app (F.obj (P₁.obj (E₁.obj M))) ≫ F.map (adj₁.counit.app M)
      = P₂.map (F'.map (adj₁.unit.app (E₁.obj M))) ≫
          P₂.map (η.app (P₁.obj (E₁.obj M)) ≫ E₂.map (F.map (adj₁.counit.app M))) ≫
          adj₂.counit.app (F.obj M) := by
        rw [hnatC, P₂.map_comp, Category.assoc]
    _ = P₂.map (F'.map (adj₁.unit.app (E₁.obj M) ≫ E₁.map (adj₁.counit.app M))) ≫
          P₂.map (η.app M) ≫ adj₂.counit.app (F.obj M) := by
        rw [hnatEta, P₂.map_comp, Category.assoc, F'.map_comp, P₂.map_comp, Category.assoc]
    _ = P₂.map (η.app M) ≫ adj₂.counit.app (F.obj M) := by
        have htri : adj₁.unit.app (E₁.obj M) ≫ E₁.map (adj₁.counit.app M) = 𝟙 (E₁.obj M) :=
          adj₁.right_triangle_components M
        rw [htri]
        dsimp only [Functor.id_obj]
        rw [F'.map_id, P₂.map_id, Category.id_comp]

/-- `rightMate` is invariant under replacing the left/right adjoints by naturally isomorphic
functors. -/
private theorem rightMate_conjugate {P₁ P₁' : 𝒞 ⥤ 𝒟} {E₁ E₁' : 𝒟 ⥤ 𝒞}
    {P₂ P₂' : ℰ ⥤ ℱ} {E₂ E₂' : ℱ ⥤ ℰ} {F : 𝒟 ⥤ ℱ} {F' : 𝒞 ⥤ ℰ}
    (adj₁ : P₁ ⊣ E₁) (adj₁' : P₁' ⊣ E₁') (adj₂ : P₂ ⊣ E₂) (adj₂' : P₂' ⊣ E₂')
    (e₁ : P₁' ≅ P₁) (e₂ : P₂' ≅ P₂) (α : F' ⋙ P₂ ⟶ P₁ ⋙ F) :
    rightMate adj₁' adj₂'
        (Functor.whiskerLeft F' e₂.hom ≫ α ≫ Functor.whiskerRight e₁.inv F) =
      Functor.whiskerRight (adj₁.rightAdjointUniq (adj₁'.ofNatIsoLeft e₁)).inv F' ≫
        rightMate adj₁ adj₂ α ≫
        Functor.whiskerLeft F (adj₂.rightAdjointUniq (adj₂'.ofNatIsoLeft e₂)).hom := by
  ext M
  let i₁ : E₁ ≅ E₁' := adj₁.rightAdjointUniq (adj₁'.ofNatIsoLeft e₁)
  let i₂ : E₂ ≅ E₂' := adj₂.rightAdjointUniq (adj₂'.ofNatIsoLeft e₂)
  apply (adj₂'.homEquiv (F'.obj (E₁'.obj M)) (F.obj M)).symm.injective
  rw [adj_homEquiv_symm_rightMate]
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj, Functor.comp_map]
  rw [adj₂'.homEquiv_counit, P₂'.map_comp, P₂'.map_comp, Category.assoc, Category.assoc]
  have hi₂_counit : P₂'.map (i₂.hom.app (F.obj M)) ≫ adj₂'.counit.app (F.obj M) =
      e₂.hom.app (E₂.obj (F.obj M)) ≫ adj₂.counit.app (F.obj M) := by
    have h : P₂.map (i₂.hom.app (F.obj M)) ≫ e₂.inv.app (E₂'.obj (F.obj M)) ≫
        adj₂'.counit.app (F.obj M) = adj₂.counit.app (F.obj M) := by
      have h0 := adj₂.rightAdjointUniq_hom_app_counit (adj₂'.ofNatIsoLeft e₂) (F.obj M)
      dsimp only [Adjunction.ofNatIsoLeft, Adjunction.equivHomsetLeftOfNatIso,
        Functor.comp_obj] at h0
      exact h0
    have hnat : e₂.hom.app (E₂.obj (F.obj M)) ≫ P₂.map (i₂.hom.app (F.obj M)) =
        P₂'.map (i₂.hom.app (F.obj M)) ≫ e₂.hom.app (E₂'.obj (F.obj M)) :=
      (e₂.hom.naturality (i₂.hom.app (F.obj M))).symm
    calc
      P₂'.map (i₂.hom.app (F.obj M)) ≫ adj₂'.counit.app (F.obj M)
        = (P₂'.map (i₂.hom.app (F.obj M)) ≫ e₂.hom.app (E₂'.obj (F.obj M))) ≫
            e₂.inv.app (E₂'.obj (F.obj M)) ≫ adj₂'.counit.app (F.obj M) := by
          rw [Category.assoc, Iso.hom_inv_id_app_assoc]
      _ = e₂.hom.app (E₂.obj (F.obj M)) ≫ P₂.map (i₂.hom.app (F.obj M)) ≫
            e₂.inv.app (E₂'.obj (F.obj M)) ≫ adj₂'.counit.app (F.obj M) := by
          rw [← hnat, Category.assoc]
      _ = e₂.hom.app (E₂.obj (F.obj M)) ≫ adj₂.counit.app (F.obj M) := by
          rw [h]
  have h₂_nat : P₂'.map ((rightMate adj₁ adj₂ α).app M) ≫ e₂.hom.app (E₂.obj (F.obj M)) =
      e₂.hom.app (F'.obj (E₁.obj M)) ≫ P₂.map ((rightMate adj₁ adj₂ α).app M) :=
    e₂.hom.naturality ((rightMate adj₁ adj₂ α).app M)
  have h₁_counit : e₁.inv.app (E₁'.obj M) ≫ adj₁'.counit.app M =
      P₁.map (i₁.inv.app M) ≫ adj₁.counit.app M := by
    have h0 := (adj₁'.ofNatIsoLeft e₁).rightAdjointUniq_hom_app_counit adj₁ M
    dsimp only [Adjunction.ofNatIsoLeft, Adjunction.equivHomsetLeftOfNatIso] at h0
    exact h0.symm
  have hR_eval := map_rightMate_comp_counit adj₁ adj₂ α M
  have h₂_nat' : P₂'.map (F'.map (i₁.inv.app M)) ≫ e₂.hom.app (F'.obj (E₁.obj M)) =
      e₂.hom.app (F'.obj (E₁'.obj M)) ≫ P₂.map (F'.map (i₁.inv.app M)) :=
    e₂.hom.naturality (F'.map (i₁.inv.app M))
  have hα_nat : P₂.map (F'.map (i₁.inv.app M)) ≫ α.app (E₁.obj M) =
      α.app (E₁'.obj M) ≫ F.map (P₁.map (i₁.inv.app M)) :=
    α.naturality (i₁.inv.app M)
  simp only [Category.assoc]
  calc
    e₂.hom.app (F'.obj (E₁'.obj M)) ≫ α.app (E₁'.obj M) ≫ F.map (e₁.inv.app (E₁'.obj M)) ≫
        F.map (adj₁'.counit.app M)
      = e₂.hom.app (F'.obj (E₁'.obj M)) ≫ α.app (E₁'.obj M) ≫
          F.map (e₁.inv.app (E₁'.obj M) ≫ adj₁'.counit.app M) := by
        rw [F.map_comp]
    _ = e₂.hom.app (F'.obj (E₁'.obj M)) ≫ α.app (E₁'.obj M) ≫
          F.map (P₁.map (i₁.inv.app M)) ≫ F.map (adj₁.counit.app M) := by
        rw [h₁_counit, F.map_comp]
    _ = e₂.hom.app (F'.obj (E₁'.obj M)) ≫ (P₂.map (F'.map (i₁.inv.app M)) ≫ α.app (E₁.obj M)) ≫
          F.map (adj₁.counit.app M) := by
        rw [← Category.assoc (α.app (E₁'.obj M)), ← hα_nat, Category.assoc]
    _ = (e₂.hom.app (F'.obj (E₁'.obj M)) ≫ P₂.map (F'.map (i₁.inv.app M))) ≫
          α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M) := by
        simp only [Category.assoc]
    _ = P₂'.map (F'.map (i₁.inv.app M)) ≫ e₂.hom.app (F'.obj (E₁.obj M)) ≫
          P₂.map ((rightMate adj₁ adj₂ α).app M) ≫ adj₂.counit.app (F.obj M) := by
        rw [← h₂_nat', ← hR_eval, Category.assoc]
    _ = P₂'.map (F'.map (i₁.inv.app M)) ≫ P₂'.map ((rightMate adj₁ adj₂ α).app M) ≫
          e₂.hom.app (E₂.obj (F.obj M)) ≫ adj₂.counit.app (F.obj M) := by
        rw [← Category.assoc (e₂.hom.app (F'.obj (E₁.obj M))), ← h₂_nat, Category.assoc]
    _ = P₂'.map (F'.map (i₁.inv.app M)) ≫ P₂'.map ((rightMate adj₁ adj₂ α).app M) ≫
          P₂'.map (i₂.hom.app (F.obj M)) ≫ adj₂'.counit.app (F.obj M) := by
        rw [hi₂_counit]

/-- Naturality of `rightMate` along a morphism of left adjoints. -/
private theorem rightMate_natural_along_leftAdjoint
    {P₁ P₁' : 𝒞 ⥤ 𝒟} {E₁ E₁' : 𝒟 ⥤ 𝒞} {P₂ P₂' : ℰ ⥤ ℱ} {E₂ E₂' : ℱ ⥤ ℰ}
    {F : 𝒟 ⥤ ℱ} {F' : 𝒞 ⥤ ℰ}
    (adj₁ : P₁ ⊣ E₁) (adj₁' : P₁' ⊣ E₁') (adj₂ : P₂ ⊣ E₂) (adj₂' : P₂' ⊣ E₂')
    (τ₁ : P₁ ⟶ P₁') (τ₂ : P₂ ⟶ P₂')
    (α : F' ⋙ P₂ ⟶ P₁ ⋙ F) (α' : F' ⋙ P₂' ⟶ P₁' ⋙ F)
    (hcomm : Functor.whiskerLeft F' τ₂ ≫ α' = α ≫ Functor.whiskerRight τ₁ F) :
    Functor.whiskerRight (conjugateEquiv adj₁' adj₁ τ₁) F' ≫ rightMate adj₁ adj₂ α =
      rightMate adj₁' adj₂' α' ≫ Functor.whiskerLeft F (conjugateEquiv adj₂' adj₂ τ₂) := by
  ext M
  apply (adj₂.homEquiv (F'.obj (E₁'.obj M)) (F.obj M)).symm.injective
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj, Functor.comp_map]
  rw [adj₂.homEquiv_counit, adj₂.homEquiv_counit, P₂.map_comp, P₂.map_comp,
    Category.assoc, Category.assoc]
  have h1 := map_rightMate_comp_counit adj₁ adj₂ α M
  have h2 : P₂.map ((conjugateEquiv adj₂' adj₂ τ₂).app (F.obj M)) ≫ adj₂.counit.app (F.obj M) =
      τ₂.app (E₂'.obj (F.obj M)) ≫ adj₂'.counit.app (F.obj M) := by
    rw [conjugateEquiv_apply_app, ← E₂.map_comp, ← adj₂.homEquiv_unit]
    exact map_homEquiv_comp_counit adj₂ _
  have h3 : P₁.map ((conjugateEquiv adj₁' adj₁ τ₁).app M) ≫ adj₁.counit.app M =
      τ₁.app (E₁'.obj M) ≫ adj₁'.counit.app M := by
    rw [conjugateEquiv_apply_app, ← E₁.map_comp, ← adj₁.homEquiv_unit]
    exact map_homEquiv_comp_counit adj₁ _
  have h4 : P₂.map ((rightMate adj₁' adj₂' α').app M) ≫ τ₂.app (E₂'.obj (F.obj M)) =
      τ₂.app (F'.obj (E₁'.obj M)) ≫ P₂'.map ((rightMate adj₁' adj₂' α').app M) :=
    τ₂.naturality ((rightMate adj₁' adj₂' α').app M)
  have h5 := map_rightMate_comp_counit adj₁' adj₂' α' M
  have h6 : P₂.map (F'.map ((conjugateEquiv adj₁' adj₁ τ₁).app M)) ≫ α.app (E₁.obj M) =
      α.app (E₁'.obj M) ≫ F.map (P₁.map ((conjugateEquiv adj₁' adj₁ τ₁).app M)) :=
    α.naturality ((conjugateEquiv adj₁' adj₁ τ₁).app M)
  have hc := congrArg (fun t ↦ t.app (E₁'.obj M)) hcomm
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hc
  rw [h1, h2, ← Category.assoc, h6, Category.assoc, ← F.map_comp, h3, F.map_comp,
    ← Category.assoc, ← hc, Category.assoc, ← h5, ← Category.assoc, ← h4, Category.assoc]

/-- Retracts of isomorphisms in any category are isomorphisms. -/
private theorem isIso_of_retract_morphism {X₁ Y₁ X₂ Y₂ : 𝒞}
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} [IsIso g]
    (iX : X₁ ⟶ X₂) (rX : X₂ ⟶ X₁) (hX : iX ≫ rX = 𝟙 X₁)
    (iY : Y₁ ⟶ Y₂) (rY : Y₂ ⟶ Y₁) (hY : iY ≫ rY = 𝟙 Y₁)
    (h₁ : f ≫ iY = iX ≫ g) (h₂ : g ≫ rY = rX ≫ f) :
    IsIso f := by
  refine ⟨⟨iY ≫ inv g ≫ rX, ?_, ?_⟩⟩
  · rw [← Category.assoc, h₁, Category.assoc, IsIso.hom_inv_id_assoc, hX]
  · rw [Category.assoc, Category.assoc, ← h₂, IsIso.inv_hom_id_assoc, hY]

/-- A mate across two equivalence adjunctions is invertible if the original comparison is. -/
private theorem isIso_rightMate_of_equivalence
    {𝒞 𝒟 ℰ ℱ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ] [Category ℱ]
    (e₁ : 𝒞 ≌ 𝒟) (e₂ : ℰ ≌ ℱ) {F : 𝒟 ⥤ ℱ} {F' : 𝒞 ⥤ ℰ}
    (α : F' ⋙ e₂.functor ⟶ e₁.functor ⋙ F) [IsIso α] :
    IsIso (rightMate e₁.toAdjunction e₂.toAdjunction α) := by
  have : ∀ M : 𝒟, IsIso ((rightMate e₁.toAdjunction e₂.toAdjunction α).app M) := fun M ↦ by
    change IsIso (e₂.toAdjunction.unit.app (F'.obj (e₁.inverse.obj M)) ≫
      e₂.inverse.map (α.app (e₁.inverse.obj M) ≫ F.map (e₁.toAdjunction.counit.app M)))
    have : IsIso (e₂.toAdjunction.unit.app (F'.obj (e₁.inverse.obj M))) :=
      inferInstanceAs (IsIso (e₂.unitIso.hom.app _))
    have : IsIso (e₁.toAdjunction.counit.app M) :=
      inferInstanceAs (IsIso (e₁.counitIso.hom.app M))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- Taking opposites interchanges the two directions of the mate construction. -/
private theorem rightMate_op_eq_pushPullTransform_op
    {L₁ : 𝒞 ⥤ 𝒟} {R₁ : 𝒟 ⥤ 𝒞} {L₂ : ℰ ⥤ ℱ} {R₂ : ℱ ⥤ ℰ}
    {F : 𝒞 ⥤ ℰ} {G : 𝒟 ⥤ ℱ} (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
    (η : R₁ ⋙ F ⟶ G ⋙ R₂) :
    rightMate (F := F.op) (F' := G.op) a₁.op a₂.op (NatTrans.op η) =
      NatTrans.op (pushPullTransform a₂ a₁ η) := by
  apply NatTrans.ext
  funext M
  cases M with
  | op M =>
    apply (a₂.op.homEquiv (G.op.obj (L₁.op.obj (op M))) (F.op.obj (op M))).symm.injective
    rw [adj_homEquiv_symm_rightMate (F := F.op) (F' := G.op) a₁.op a₂.op (NatTrans.op η),
      a₂.op.homEquiv_counit]
    apply Quiver.Hom.unop_inj
    simpa only [NatTrans.op_app, Adjunction.op_counit_app, Functor.op_map, unop_comp,
      Quiver.Hom.unop_op, Functor.comp_obj, Functor.op_obj, Functor.id_obj, unop_op, Adjunction.homEquiv_unit] using
      (adj_homEquiv_pushPullTransform a₂ a₁ η M).symm

/-- Strictly commuting comparisons across equivalences transport invertibility of a mate. -/
private theorem isIso_rightMate_of_strict_equivalences
    {𝒜₁ ℬ₁ 𝒜₂ ℬ₂ : Type*} [Category 𝒜₁] [Category ℬ₁] [Category 𝒜₂] [Category ℬ₂]
    {L₁ : 𝒞 ⥤ 𝒟} {R₁ : 𝒟 ⥤ 𝒞} {L₂ : ℰ ⥤ ℱ} {R₂ : ℱ ⥤ ℰ}
    {L₁' : 𝒜₁ ⥤ ℬ₁} {R₁' : ℬ₁ ⥤ 𝒜₁} {L₂' : 𝒜₂ ⥤ ℬ₂} {R₂' : ℬ₂ ⥤ 𝒜₂}
    (e₁ : 𝒞 ≌ 𝒜₁) (d₁ : 𝒟 ≌ ℬ₁) (e₂ : ℰ ≌ 𝒜₂) (d₂ : ℱ ≌ ℬ₂)
    (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (a₁' : L₁' ⊣ R₁') (a₂' : L₂' ⊣ R₂')
    {F : 𝒞 ⥤ ℰ} {G : 𝒟 ⥤ ℱ} {F' : 𝒜₁ ⥤ 𝒜₂} {G' : ℬ₁ ⥤ ℬ₂}
    (h₁ : L₁ ⋙ d₁.functor = e₁.functor ⋙ L₁') (h₂ : L₂ ⋙ d₂.functor = e₂.functor ⋙ L₂')
    (hF : F ⋙ e₂.functor = e₁.functor ⋙ F') (hG : G ⋙ d₂.functor = d₁.functor ⋙ G')
    (h : F ⋙ L₂ = L₁ ⋙ G) (h' : F' ⋙ L₂' = L₁' ⋙ G')
    [IsIso (rightMate a₁' a₂' (eqToHom h'))] : IsIso (rightMate a₁ a₂ (eqToHom h)) := by
  let pasteA : F ⋙ (e₂.functor ⋙ L₂') ⟶ (e₁.functor ⋙ L₁') ⋙ G' :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (eqToHom hF) L₂' ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft e₁.functor (eqToHom h') ≫
      (Functor.associator _ _ _).inv
  let pasteB : F ⋙ (L₂ ⋙ d₂.functor) ⟶ (L₁ ⋙ d₁.functor) ⋙ G' :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (eqToHom h) d₂.functor ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft L₁ (eqToHom hG) ≫
      (Functor.associator _ _ _).inv
  have hPaste : Functor.whiskerLeft F (eqToIso h₂).hom ≫ pasteA ≫
      Functor.whiskerRight (eqToIso h₁).inv G' = pasteB := by
    ext x
    simp only [pasteA, pasteB, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
      eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_map, Category.assoc, Category.id_comp,
      Category.comp_id, eqToHom_trans]
  have : IsIso (rightMate e₁.toAdjunction e₂.toAdjunction (eqToHom hF)) :=
    isIso_rightMate_of_equivalence e₁ e₂ _
  have : IsIso (rightMate (e₁.toAdjunction.comp a₁') (e₂.toAdjunction.comp a₂') pasteA) := by
    dsimp only [pasteA]
    rw [rightMate_comp]
    infer_instance
  have hB : IsIso (rightMate (a₁.comp d₁.toAdjunction) (a₂.comp d₂.toAdjunction) pasteB) := by
    rw [← hPaste, rightMate_conjugate (e₁.toAdjunction.comp a₁') (a₁.comp d₁.toAdjunction)
      (e₂.toAdjunction.comp a₂') (a₂.comp d₂.toAdjunction)]
    infer_instance
  have : IsIso (rightMate d₁.toAdjunction d₂.toAdjunction (eqToHom hG)) :=
    isIso_rightMate_of_equivalence d₁ d₂ _
  dsimp only [pasteB] at hB
  rw [rightMate_comp] at hB
  have : ∀ M, IsIso ((rightMate a₁ a₂ (eqToHom h)).app M) := by
    intro M
    let i : M ≅ d₁.inverse.obj (d₁.functor.obj M) := d₁.unitIso.app M
    apply (NatTrans.isIso_app_iff_of_iso _ i).mpr
    have hBapp := @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ hB (d₁.functor.obj M)
    simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id] at hBapp
    exact IsIso.of_isIso_comp_right _ (R₂.map ((rightMate d₁.toAdjunction d₂.toAdjunction
      (eqToHom hG)).app (d₁.functor.obj M)))
  exact NatIso.isIso_of_isIso_app _

end OrdinaryMates

/-! ### Section 2: Homotopy-category opposite equivalence and simplicial homotopies -/

section HomotopyOp

/-- From `AreHomotopic F G` between maps into a quasicategory, extract a natural isomorphism
`mapHomotopyCategory F ≅ mapHomotopyCategory G`. -/
theorem nonempty_natIso_of_areHomotopic {A B : SSet.{v}} [B.Quasicategory] {F G : A ⟶ B}
    (h : AreHomotopic F G) :
    Nonempty (mapHomotopyCategory F ≅ mapHomotopyCategory G) := by
  obtain ⟨H, hH⟩ := h.exists_homotopy
  exact ⟨homotopyNatIsoOfHomotopy H fun x ↦ hH x⟩

/-- Reverse an edge of `X.op` back to an edge of `X`. -/
private def unopEdge {X : SSet.{v}} {x y : X.op _⦋0⦌} (e : SSet.Edge x y) :
    SSet.Edge (SSet.opObjEquiv y) (SSet.opObjEquiv x) :=
  SSet.Edge.mk (SSet.opObjEquiv e.edge)
    (by
      rw [SSet.δ_opObjEquiv]
      exact congrArg SSet.opObjEquiv e.tgt_eq)
    (by
      rw [SSet.δ_opObjEquiv]
      exact congrArg SSet.opObjEquiv e.src_eq)

private theorem hoOpFunctor_map_id (X : SSet.{v})
    (x : ((truncation 2).obj X.op).obj (op ⟨⦋0⦌, by decide⟩)) :
    (HomotopyCategory.homMk (unopEdge (X := X) (Edge.ofTruncated (Truncated.Edge.id x)))).op =
      𝟙 (Opposite.op (HomotopyCategory.mk (SSet.opObjEquiv (X := X) x))) := by
  apply Quiver.Hom.unop_inj
  rw [unop_id, Quiver.Hom.unop_op, ← HomotopyCategory.homMk_id]
  congr 1
  apply Edge.ext
  change SSet.opObjEquiv (X := X) (X.op.σ 0 x) = X.σ 0 (SSet.opObjEquiv (X := X) x)
  exact (SSet.σ_opObjEquiv (X := X) (0 : Fin 1) x).symm

private theorem hoOpFunctor_map_comp (X : SSet.{v})
    {x₀ x₁ x₂ : ((truncation 2).obj X.op).obj (op ⟨⦋0⦌, by decide⟩)}
    {e₀₁ : Truncated.Edge x₀ x₁} {e₁₂ : Truncated.Edge x₁ x₂} {e₀₂ : Truncated.Edge x₀ x₂}
    (h : e₀₁.CompStruct e₁₂ e₀₂) :
    (HomotopyCategory.homMk (unopEdge (X := X) (Edge.ofTruncated e₀₁))).op ≫
        (HomotopyCategory.homMk (unopEdge (X := X) (Edge.ofTruncated e₁₂))).op =
      (HomotopyCategory.homMk (unopEdge (X := X) (Edge.ofTruncated e₀₂))).op := by
  apply Quiver.Hom.unop_inj
  rw [unop_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op, Quiver.Hom.unop_op]
  refine HomotopyCategory.homMk_comp_homMk ?_
  exact Edge.CompStruct.mk (SSet.opObjEquiv (X := X) h.simplex)
    (by rw [SSet.δ_opObjEquiv]; exact congrArg (SSet.opObjEquiv (X := X)) h.d₀)
    (by rw [SSet.δ_opObjEquiv]; exact congrArg (SSet.opObjEquiv (X := X)) h.d₂)
    (by rw [SSet.δ_opObjEquiv]; exact congrArg (SSet.opObjEquiv (X := X)) h.d₁)

/-- For a simplicial set `X`, the opposite homotopy category functor
`(X.op).HomotopyCategory ⥤ (X.HomotopyCategory)ᵒᵖ`. -/
private def hoOpFunctor (X : SSet.{v}) :
    (X.op).HomotopyCategory ⥤ (X.HomotopyCategory)ᵒᵖ :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj X.op)
    (fun x ↦ Opposite.op (HomotopyCategory.mk (SSet.opObjEquiv (X := X) x)))
    (fun e ↦ (HomotopyCategory.homMk (unopEdge (X := X) (Edge.ofTruncated e))).op)
    (hoOpFunctor_map_id X) (fun h ↦ hoOpFunctor_map_comp X h)

private theorem hoOpInv_map_id (X : SSet.{v})
    (x : ((truncation 2).obj X).obj (op ⟨⦋0⦌, by decide⟩)) :
    (HomotopyCategory.homMk (opEdge (Edge.ofTruncated (Truncated.Edge.id x)))).op =
      𝟙 (Opposite.op (HomotopyCategory.mk (SSet.opObjEquiv.symm x))) := by
  apply Quiver.Hom.unop_inj
  rw [unop_id, Quiver.Hom.unop_op, ← HomotopyCategory.homMk_id]
  congr 1
  apply Edge.ext
  change SSet.opObjEquiv.symm (X.σ 0 x) = X.op.σ 0 (SSet.opObjEquiv.symm x)
  simp only [SSet.op_σ, Equiv.apply_symm_apply, show (0 : Fin 1).rev = 0 from rfl]

private theorem hoOpInv_map_comp (X : SSet.{v})
    {x₀ x₁ x₂ : ((truncation 2).obj X).obj (op ⟨⦋0⦌, by decide⟩)}
    {e₀₁ : Truncated.Edge x₀ x₁} {e₁₂ : Truncated.Edge x₁ x₂} {e₀₂ : Truncated.Edge x₀ x₂}
    (h : e₀₁.CompStruct e₁₂ e₀₂) :
    (HomotopyCategory.homMk (opEdge (Edge.ofTruncated e₀₁))).op ≫
        (HomotopyCategory.homMk (opEdge (Edge.ofTruncated e₁₂))).op =
      (HomotopyCategory.homMk (opEdge (Edge.ofTruncated e₀₂))).op := by
  apply Quiver.Hom.unop_inj
  rw [unop_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op, Quiver.Hom.unop_op]
  refine HomotopyCategory.homMk_comp_homMk ?_
  exact Edge.CompStruct.mk (SSet.opObjEquiv.symm h.simplex)
    (by rw [SSet.op_δ, Equiv.apply_symm_apply]; exact congrArg SSet.opObjEquiv.symm h.d₀)
    (by rw [SSet.op_δ, Equiv.apply_symm_apply]; exact congrArg SSet.opObjEquiv.symm h.d₂)
    (by rw [SSet.op_δ, Equiv.apply_symm_apply]; exact congrArg SSet.opObjEquiv.symm h.d₁)

/-- The inverse equivalence `(X.HomotopyCategory)ᵒᵖ ⥤ (X.op).HomotopyCategory`. -/
private def hoOpInv (X : SSet.{v}) :
    (X.HomotopyCategory)ᵒᵖ ⥤ (X.op).HomotopyCategory :=
  (Truncated.HomotopyCategory.lift (V := (truncation 2).obj X)
    (fun x ↦ Opposite.op (HomotopyCategory.mk (SSet.opObjEquiv.symm x)))
    (fun e ↦ (HomotopyCategory.homMk (opEdge (Edge.ofTruncated e))).op)
    (hoOpInv_map_id X) (fun h ↦ hoOpInv_map_comp X h)).leftOp

private theorem hoOpFunctor_map_homMk {X : SSet.{v}} {x y : X.op _⦋0⦌} (e : SSet.Edge x y) :
    (hoOpFunctor X).map (HomotopyCategory.homMk e) =
      (HomotopyCategory.homMk (unopEdge (X := X) e)).op :=
  Truncated.HomotopyCategory.lift_map_homMk (V := (truncation 2).obj X.op)
    (fun x ↦ Opposite.op (HomotopyCategory.mk (SSet.opObjEquiv (X := X) x)))
    (fun e ↦ (HomotopyCategory.homMk (unopEdge (X := X) (Edge.ofTruncated e))).op)
    (hoOpFunctor_map_id X) (fun h ↦ hoOpFunctor_map_comp X h) e.toTruncated

private theorem hoOpInv_map_homMk {X : SSet.{v}} {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    (hoOpInv X).map (HomotopyCategory.homMk e).op =
      HomotopyCategory.homMk (opEdge e) :=
  congrArg Quiver.Hom.unop (Truncated.HomotopyCategory.lift_map_homMk (V := (truncation 2).obj X)
    (fun x ↦ Opposite.op (HomotopyCategory.mk (SSet.opObjEquiv.symm x)))
    (fun e ↦ (HomotopyCategory.homMk (opEdge (Edge.ofTruncated e))).op)
    (hoOpInv_map_id X) (fun h ↦ hoOpInv_map_comp X h) e.toTruncated)

private theorem eqToHom_homMk_eq_homMk_eqToHom {X : SSet.{v}} {x x' y y' : X _⦋0⦌}
    (hx : x = x') (hy : y = y') {e : SSet.Edge x y} {e' : SSet.Edge x' y'}
    (he : e.edge = e'.edge) :
    HomotopyCategory.homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hy) =
      eqToHom (congrArg HomotopyCategory.mk hx) ≫ HomotopyCategory.homMk e' := by
  subst hx hy
  rw [Edge.ext he, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- For any quasicategory `X`, `(X.op).HomotopyCategory ≌ (X.HomotopyCategory)ᵒᵖ`. -/
private def hoOpEquiv (X : SSet.{v}) [X.Quasicategory] :
    (X.op).HomotopyCategory ≌ (X.HomotopyCategory)ᵒᵖ where
  functor := hoOpFunctor X
  inverse := hoOpInv X
  unitIso := NatIso.ofComponents
    (fun x ↦ eqToIso (show x = (hoOpInv X).obj ((hoOpFunctor X).obj x) from
      (congrArg HomotopyCategory.mk (Equiv.symm_apply_apply SSet.opObjEquiv x.as.as).symm)))
    (fun {x y} f ↦ by
      let : X.op.Quasicategory := quasicategory_op
      induction x using HomotopyCategory.rec with
      | mk x =>
        induction y using HomotopyCategory.rec with
        | mk y =>
          obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
          dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
            eqToIso.hom]
          rw [hoOpFunctor_map_homMk, hoOpInv_map_homMk]
          exact eqToHom_homMk_eq_homMk_eqToHom
            (Equiv.symm_apply_apply SSet.opObjEquiv x).symm
            (Equiv.symm_apply_apply SSet.opObjEquiv y).symm
            (Equiv.symm_apply_apply SSet.opObjEquiv e.edge).symm)
  counitIso := NatIso.ofComponents
    (fun x ↦ eqToIso (show (hoOpFunctor X).obj ((hoOpInv X).obj x) = x from
      congrArg (fun z ↦ Opposite.op (HomotopyCategory.mk z))
        (Equiv.apply_symm_apply SSet.opObjEquiv x.unop.as.as)))
    (fun {x y} f ↦ by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      induction x using HomotopyCategory.rec with
      | mk x =>
        induction y using HomotopyCategory.rec with
        | mk y =>
          let g : HomotopyCategory.mk y ⟶ HomotopyCategory.mk x := f.unop
          obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom g
          have hf : f = (HomotopyCategory.homMk e).op := by
            apply Quiver.Hom.unop_inj
            exact he.symm
          rw [hf]
          dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
            eqToIso.hom]
          rw [hoOpInv_map_homMk, hoOpFunctor_map_homMk]
          apply Quiver.Hom.unop_inj
          dsimp only [unop_comp, Quiver.Hom.unop_op]
          have hEq (z : X _⦋0⦌) :
              (eqToHom (congrArg (fun w ↦ Opposite.op (HomotopyCategory.mk w))
                (Equiv.apply_symm_apply SSet.opObjEquiv z))).unop =
              eqToHom (congrArg HomotopyCategory.mk
                (Equiv.apply_symm_apply SSet.opObjEquiv z).symm) := by
            generalize Equiv.apply_symm_apply SSet.opObjEquiv z = h
            cases h; rfl
          rw [hEq x, hEq y]
          exact eqToHom_homMk_eq_homMk_eqToHom
            (Equiv.apply_symm_apply SSet.opObjEquiv y).symm
            (Equiv.apply_symm_apply SSet.opObjEquiv x).symm
            (Equiv.apply_symm_apply SSet.opObjEquiv e.edge).symm)

private def hoToOpp (X : SSet.{v}) [X.Quasicategory] :
    X.HomotopyCategory ≌ X.op.HomotopyCategoryᵒᵖ :=
  (hoOpEquiv X).symm.rightOp

private theorem hoToOpp_naturality {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) : mapHomotopyCategory f ⋙ (hoToOpp Y).functor =
      (hoToOpp X).functor ⋙ (mapHomotopyCategory (opFunctor.map f)).op := by
  fapply CategoryTheory.Functor.ext
  · intro x
    induction x using HomotopyCategory.rec with | mk x => rfl
  · intro x y g
    induction x using HomotopyCategory.rec with
    | mk x =>
      induction y using HomotopyCategory.rec with
      | mk y =>
        obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom g
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        change ((hoOpInv Y).map ((mapHomotopyCategory f).map (homMk e)).op).op =
          ((mapHomotopyCategory (opFunctor.map f)).map ((hoOpInv X).map (homMk e).op)).op
        rw [mapHomotopyCategory_map_homMk, hoOpInv_map_homMk, hoOpInv_map_homMk,
          mapHomotopyCategory_map_homMk]
        rfl

private theorem mapHo_comp {X Y Z : SSet.{v}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

private def hoDiagramToOpp (J X : SSet.{v}) [X.Quasicategory] :
    ((ihom J).obj X).HomotopyCategory ≌ ((ihom J.op).obj X.op).HomotopyCategoryᵒᵖ :=
  let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
  (hoToOpp ((ihom J).obj X)).trans (Cat.equivOfIso (SSet.hoFunctor.mapIso (functorOpIso J X))).op

private theorem hoDiagramToOpp_diagonal (J X : SSet.{v}) [X.Quasicategory] :
    mapHomotopyCategory (diagonalFunctor J X) ⋙ (hoDiagramToOpp J X).functor =
      (hoToOpp X).functor ⋙ (mapHomotopyCategory (diagonalFunctor J.op X.op)).op := by
  let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
  change mapHomotopyCategory (diagonalFunctor J X) ⋙ ((hoToOpp ((ihom J).obj X)).functor ⋙
    (mapHomotopyCategory (functorOpIso J X).hom).op) = _
  rw [← Functor.assoc, hoToOpp_naturality, Functor.assoc]
  change (hoToOpp X).functor ⋙ ((mapHomotopyCategory (opFunctor.map (diagonalFunctor J X))) ⋙
    mapHomotopyCategory (functorOpIso J X).hom).op = _
  rw [← mapHo_comp, functorOpIso_diagonalFunctor]

private theorem hoDiagramToOpp_naturality (J : SSet.{v}) {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) :
    mapHomotopyCategory ((ihom J).map f) ⋙ (hoDiagramToOpp J Y).functor =
      (hoDiagramToOpp J X).functor ⋙ (mapHomotopyCategory ((ihom J.op).map (opFunctor.map f))).op := by
  let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
  let : ((ihom J).obj Y).Quasicategory := functorSimplicialSet_quasicategory J Y
  change mapHomotopyCategory ((ihom J).map f) ⋙ ((hoToOpp ((ihom J).obj Y)).functor ⋙
    (mapHomotopyCategory (functorOpIso J Y).hom).op) = ((hoToOpp ((ihom J).obj X)).functor ⋙
      (mapHomotopyCategory (functorOpIso J X).hom).op) ⋙ _
  rw [← Functor.assoc, hoToOpp_naturality, Functor.assoc, Functor.assoc]
  change (hoToOpp ((ihom J).obj X)).functor ⋙
    (mapHomotopyCategory (opFunctor.map ((ihom J).map f)) ⋙
      mapHomotopyCategory (functorOpIso J Y).hom).op =
    (hoToOpp ((ihom J).obj X)).functor ⋙ (mapHomotopyCategory (functorOpIso J X).hom ⋙
      mapHomotopyCategory ((ihom J.op).map (opFunctor.map f))).op
  rw [← mapHo_comp, ← mapHo_comp, functorOpIso_naturality]

private def cancelRightEquivalence {C D E : Type*} [Category C] [Category D] [Category E]
    {P : C ⥤ D} {Q : C ⥤ E} (e : D ≌ E) (h : P ⋙ e.functor = Q) : Q ⋙ e.inverse ≅ P :=
  eqToIso (congrArg (· ⋙ e.inverse) h.symm) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft P e.unitIso.symm ≪≫ Functor.rightUnitor P

/-- The right mate of the finite diagonal square for a constant-sheaf functor is invertible.
The ordinary adjunctions on homotopy categories come from the colimit adjunctions in the
opposite categories and the canonical comparison of opposite functor simplicial sets. -/
theorem exists_finiteDiagonalAdjunctions_with_isIso_mate {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (J : SSet.{u + 1}) [J.Finite] [FunctorToTypes.Small.{u} J] :
    ∃ (RS : ((ihom J).obj spaces.{u}).HomotopyCategory ⥤ spaces.{u}.HomotopyCategory)
      (RY : ((ihom J).obj Y).HomotopyCategory ⥤ Y.HomotopyCategory)
      (adjS : mapHomotopyCategory (diagonalFunctor J spaces.{u}) ⊣ RS)
      (adjY : mapHomotopyCategory (diagonalFunctor J Y) ⊣ RY),
      IsIso (rightMate adjS adjY (leftSquareIso J q.inverseImage).inv) := by
  let S := spaces.{u}
  let F := q.inverseImage
  let : Y.Quasicategory := q.sourceTopos.quasicategory_ambient
  let : S.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : Y.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : ((ihom J.op).obj S.op).Quasicategory := functorSimplicialSet_quasicategory J.op S.op
  let : ((ihom J.op).obj Y.op).Quasicategory := functorSimplicialSet_quasicategory J.op Y.op
  let : FunctorToTypes.Small.{u} J.op := fun n ↦ show Small.{u} (J.obj n) from inferInstance
  have hS : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} S.op :=
    FilteredToposCartesianSections.IsInfinityTopos.admitsSmallLimits isInfinityTopos_spaces
  have hY : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} Y.op :=
    FilteredToposCartesianSections.IsInfinityTopos.admitsSmallLimits q.sourceTopos
  obtain ⟨lS, hlS⟩ := exists_leftAdjoint_diagonalFunctor J.op hS
  obtain ⟨lY, hlY⟩ := exists_leftAdjoint_diagonalFunctor J.op hY
  let aS : mapHomotopyCategory lS ⊣ mapHomotopyCategory (diagonalFunctor J.op S.op) :=
    hlS.nonempty_adjunction.some
  let aY : mapHomotopyCategory lY ⊣ mapHomotopyCategory (diagonalFunctor J.op Y.op) :=
    hlY.nonempty_adjunction.some
  have hPres : PreservesColimitsOfShape J.op (opFunctor.map F) := fun _ hc ↦
    ((isLeftExact_iff_op F).1 q.leftExact).isColimitDiagram_postcomp
      ((hasCardinalLT_nondegenerate_op_iff J Cardinal.aleph0).2
        ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff J).2 inferInstance)) hc
  have hLeft := (isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape
    (fun d ↦ hS d) (fun d ↦ hY d) (opFunctor.map F)).2 hPres
  have : IsIso (pushPullTransform aY aS (leftSquareIso J.op (opFunctor.map F)).hom) :=
    (isLeftAdjointable_iff_isIso_pushPullTransform aY aS _).1 hLeft
  let adjS := ((hoToOpp S).toAdjunction.comp aS.op).comp (hoDiagramToOpp J S).symm.toAdjunction
  let adjY := ((hoToOpp Y).toAdjunction.comp aY.op).comp (hoDiagramToOpp J Y).symm.toAdjunction
  let a₁ := adjS.ofNatIsoLeft (cancelRightEquivalence _ (hoDiagramToOpp_diagonal J S))
  let a₂ := adjY.ofNatIsoLeft (cancelRightEquivalence _ (hoDiagramToOpp_diagonal J Y))
  refine ⟨_, _, a₁, a₂, ?_⟩
  let h : mapHomotopyCategory F ⋙ mapHomotopyCategory (diagonalFunctor J Y) =
      mapHomotopyCategory (diagonalFunctor J S) ⋙ mapHomotopyCategory ((ihom J).map F) := by
    rw [← mapHo_comp, ← mapHo_comp, diagonalFunctor_naturality]
  let h' : (mapHomotopyCategory (opFunctor.map F)).op ⋙
        (mapHomotopyCategory (diagonalFunctor J.op Y.op)).op =
      (mapHomotopyCategory (diagonalFunctor J.op S.op)).op ⋙
        (mapHomotopyCategory ((ihom J.op).map (opFunctor.map F))).op := by
    change (mapHomotopyCategory (opFunctor.map F) ⋙
        mapHomotopyCategory (diagonalFunctor J.op Y.op)).op =
      (mapHomotopyCategory (diagonalFunctor J.op S.op) ⋙
        mapHomotopyCategory ((ihom J.op).map (opFunctor.map F))).op
    rw [← mapHo_comp, ← mapHo_comp, diagonalFunctor_naturality]
  have hsquare : NatTrans.op (leftSquareIso J.op (opFunctor.map F)).hom = eqToHom h' := by
    ext x
    simp only [leftSquareIso, eqToIso.hom, NatTrans.op_app, eqToHom_app, eqToHom_op]
  have : IsIso (rightMate aS.op aY.op (eqToHom h')) := by
    rw [← hsquare, rightMate_op_eq_pushPullTransform_op]
    infer_instance
  change IsIso (rightMate a₁ a₂ (eqToHom h))
  exact isIso_rightMate_of_strict_equivalences (hoToOpp S) (hoDiagramToOpp J S)
    (hoToOpp Y) (hoDiagramToOpp J Y) a₁ a₂ aS.op aY.op (hoDiagramToOpp_diagonal J S)
    (hoDiagramToOpp_diagonal J Y) (hoToOpp_naturality F) (hoDiagramToOpp_naturality J F) h h'


end HomotopyOp

/-! ### Section 3: Tensor comparison and compact exponential mate isomorphism -/

section ExponentialComparison

/-- The identity geometric morphism on `spaces.{u}`. -/
@[expose] def idGeomSpaces : GeometricMorphism.{u, u + 1} spaces.{u} spaces.{u} where
  sourceTopos := isInfinityTopos_spaces
  targetTopos := isInfinityTopos_spaces
  pushforward := 𝟙 spaces.{u}
  inverseImage := 𝟙 spaces.{u}
  adjunction := isQuasicategoryLeftAdjoint_of_iso (Iso.refl spaces.{u})
  leftExact := (isLeftExact_iff_preservesFiniteLimitDiagrams
    isInfinityTopos_spaces.admitsFiniteColimits_op (𝟙 spaces.{u})).2 fun _ _ q hq ↦ by
      simpa only [Category.comp_id] using hq

/-- The canonical tensoring functor `⊗_S : spaces.{u} ⊗ spaces.{u} ⟶ spaces.{u}`. -/
abbrev spacesTensorCone :
    simplicialLeftCone binaryProductShape.{u + 1} ⟶
      functorSimplicialSet (spaces.{u} ⊗ spaces.{u}) spaces.{u} :=
  tensoringCone_geometricMorphism idGeomSpaces.{u}

/-- The canonical binary product functor on `spaces.{u}`. -/
abbrev spacesTensor : spaces.{u} ⊗ spaces.{u} ⟶ spaces.{u} :=
  tensoringFunctor spacesTensorCone.{u}

/-- The tensoring functor `(- × K) : spaces.{u} ⟶ spaces.{u}`. -/
abbrev spacesTensorRight (K : spaces.{u} _⦋0⦌) : spaces.{u} ⟶ spaces.{u} :=
  tensorRight spacesTensor.{u} K

/-- The tensoring functor `(- ⊗_Y K) : Y ⟶ Y` for a geometric morphism `q : Y ⟶ spaces.{u}`. -/
abbrev toposTensorRight {Y : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (K : spaces.{u} _⦋0⦌) : Y ⟶ Y :=
  tensorRight (tensoringFunctor_geometricMorphism q) K

/-- Chosen exponential functor `(-)^K : spaces.{u} ⟶ spaces.{u}` right adjoint to
`spacesTensorRight K`. -/
def spacesExp (K : spaces.{u} _⦋0⦌) : spaces.{u} ⟶ spaces.{u} :=
  (isInfinityTopos_spaces.{u}.exists_rightAdjoint isInfinityTopos_spaces.{u}
    (preservesSmallColimits_tensorRight_geometricMorphism idGeomSpaces.{u}
      (isTensoringCone_tensoringCone_geometricMorphism idGeomSpaces.{u}) K)).choose

theorem isQuasicategoryLeftAdjoint_spacesExp (K : spaces.{u} _⦋0⦌) :
    IsQuasicategoryLeftAdjoint (spacesTensorRight K) (spacesExp K) :=
  (isInfinityTopos_spaces.{u}.exists_rightAdjoint isInfinityTopos_spaces.{u}
    (preservesSmallColimits_tensorRight_geometricMorphism idGeomSpaces.{u}
      (isTensoringCone_tensoringCone_geometricMorphism idGeomSpaces.{u}) K)).choose_spec

/-- Chosen exponential functor `(-)^{Δ K} : Y ⟶ Y` right adjoint to `toposTensorRight q K`. -/
def toposExp {Y : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (K : spaces.{u} _⦋0⦌) : Y ⟶ Y :=
  (q.sourceTopos.exists_rightAdjoint q.sourceTopos
    (preservesSmallColimits_tensorRight_geometricMorphism q
      (isTensoringCone_tensoringCone_geometricMorphism q) K)).choose

theorem isQuasicategoryLeftAdjoint_toposExp {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K : spaces.{u} _⦋0⦌) :
    IsQuasicategoryLeftAdjoint (toposTensorRight q K) (toposExp q K) :=
  (q.sourceTopos.exists_rightAdjoint q.sourceTopos
    (preservesSmallColimits_tensorRight_geometricMorphism q
      (isTensoringCone_tensoringCone_geometricMorphism q) K)).choose_spec

/-- Homotopy-category adjunction `(- ⊗_S K) ⊣ (-)^K` in `spaces.{u}`. -/
def spacesExpAdj (K : spaces.{u} _⦋0⦌) :
    mapHomotopyCategory (spacesTensorRight K) ⊣ mapHomotopyCategory (spacesExp K) :=
  (isQuasicategoryLeftAdjoint_spacesExp K).nonempty_adjunction.some

/-- Homotopy-category adjunction `(- ⊗_Y K) ⊣ (-)^{Δ K}` in `Y`. -/
def toposExpAdj {Y : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (K : spaces.{u} _⦋0⦌) :
    mapHomotopyCategory (toposTensorRight q K) ⊣ mapHomotopyCategory (toposExp q K) :=
  have := q.sourceTopos.quasicategory_ambient
  (isQuasicategoryLeftAdjoint_toposExp q K).nonempty_adjunction.some

private theorem evalAtVertex_comp_ihom_map {A C D : SSet.{v}} (F : C ⟶ D) (a : A _⦋0⦌) :
    (ihom A).map F ≫ evalAtVertex a D = evalAtVertex a C ≫ F := by
  unfold evalAtVertex LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
  have h1 : (ihom A).map F ≫ lift (SSet.const a) (𝟙 ((ihom A).obj D)) =
      lift (SSet.const a) (𝟙 ((ihom A).obj C)) ≫ (A ◁ (ihom A).map F) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · simp
  rw [← Category.assoc, h1, Category.assoc]
  exact congrArg (lift (SSet.const a) (𝟙 ((ihom A).obj C)) ≫ ·) ((ihom.ev A).naturality F)

private theorem const_functorVertex_comp_ihom_map {K A C D : SSet.{v}} (g : A ⟶ C) (F : C ⟶ D) :
    (SSet.const ((functorSimplicialSetVertexEquiv A C).symm g) : K ⟶ (ihom A).obj C) ≫
      (ihom A).map F =
      SSet.const ((functorSimplicialSetVertexEquiv A D).symm (g ≫ F)) := by
  rw [SSet.const_comp]
  exact congrArg SSet.const ((functorSimplicialSetVertexEquiv A D).injective (by
    rw [Equiv.apply_symm_apply]; rfl))

private theorem const_functorVertex_comp_pre {K A B C : SSet.{v}} (g : B ⟶ C) (h : A ⟶ B) :
    (SSet.const ((functorSimplicialSetVertexEquiv B C).symm g) : K ⟶ (ihom B).obj C) ≫
      (pre h).app C =
      SSet.const ((functorSimplicialSetVertexEquiv A C).symm (h ≫ g)) := by
  rw [SSet.const_comp]
  exact congrArg SSet.const ((functorSimplicialSetVertexEquiv A C).injective (by
    rw [Equiv.apply_symm_apply]; rfl))

private theorem edge_ofSimplicialObjectHomotopy_edge {A B : SSet.{v}} {f g : A ⟶ B}
    (H : SSet.Homotopy f g) (z : A _⦋0⦌) :
    (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy z).edge =
      SSet.yonedaEquiv (lift (SSet.const z) (𝟙 (Δ[1] : SSet.{v})) ≫ H.h) := by
  rw [Edge.ofSimplicialObjectHomotopy_edge]
  change ((SSet.yonedaEquiv.symm z ▷ (Δ[1] : SSet.{v})) ≫ H.h).app (op ⦋1⦌)
      (SSet.prodStdSimplex₁.nonDegenerateEquiv (0 : Fin 1)).1 =
    SSet.yonedaEquiv (lift (SSet.const z) (𝟙 (Δ[1] : SSet.{v})) ≫ H.h)
  have hp : (SSet.prodStdSimplex₁.nonDegenerateEquiv (0 : Fin 1)).1 =
      SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 (Δ[1] : SSet.{v}))) := by
    refine Prod.ext ?_ ?_
    · ext k : 1; fin_cases k <;> rfl
    · ext k : 1; fin_cases k <;> rfl
  rw [hp, ← SSet.yonedaEquiv_comp, ← Category.assoc]
  refine congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ H.h)) ?_
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst, SSet.const_comp]
    congr 1
    have h0 : stdSimplex.obj₀Equiv.symm (0 : Fin 1) = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) := by
      ext k : 1; fin_cases k; rfl
    rw [h0, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  · simp

private theorem projTriangle_of_coneJoin {F Y : SSet.{u + 1}}
    {c₁ c₂ : simplicialLeftCone binaryProductShape.{u + 1} ⟶ F}
    {coneJoin : simplicialJoin (Δ[1] : SSet.{u + 1}) binaryProductShape.{u + 1} ⟶ F}
    {eApex : (Δ[1] : SSet.{u + 1}) ⟶ F}
    (hd0 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ coneJoin = c₂)
    (hd1 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ coneJoin = c₁)
    (hinl : simplicialJoinInl (Δ[1] : SSet.{u + 1}) binaryProductShape.{u + 1} ≫ coneJoin = eApex)
    (ι : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}) (ev : F ⟶ Y) :
    let τ : (Δ[2] : SSet.{u + 1}) ⟶ Y :=
      (simplicialJoinStdIso 1 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ ι) ≫ coneJoin ≫ ev
    Y.δ 2 (SSet.yonedaEquiv τ) = SSet.yonedaEquiv (eApex ≫ ev) ∧
      Y.δ 0 (SSet.yonedaEquiv τ) =
        SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫ c₂ ≫ ev) ∧
      Y.δ 1 (SSet.yonedaEquiv τ) =
        SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫ c₁ ≫ ev) := by
  intro τ
  have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u + 1} 1 0).inv =
      simplicialJoinInl (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
    rw [Iso.comp_inv_eq]
    refine Eq.trans ?_ (simplicialJoinStdIso_inl 1 0).symm
    change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
      stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌)
    congr 1; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  have hδi (i : Fin 2) :
      stdSimplex.δ.{u + 1} i.castSucc ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) := by
    have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
        SimplexCategory.δ i.castSucc := by fin_cases i <;> decide
    have hn := simplicialJoinStdIso_naturality.{u + 1} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
    rw [h, CategoryTheory.Functor.map_id] at hn
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact hn.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [τ]
    rw [← Category.assoc, hδ2, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
      ← Category.assoc, hinl]
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [τ]
    have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u + 1} 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) :=
      hδi 0
    have hfac : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ ι) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      refine congrArg simplicialJoinBifunctor.map ?_
      ext <;> simp
    rw [← Category.assoc, hδ0, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      hfac, Category.assoc]
    have hmid : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 binaryProductShape.{u + 1}) ≫
        coneJoin ≫ ev = c₂ ≫ ev := by
      rw [← Category.assoc, hd0]
    exact congrArg (fun m ↦ SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫ m)) hmid
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [τ]
    have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{u + 1} 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) :=
      hδi 1
    have hfac : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ ι) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      refine congrArg simplicialJoinBifunctor.map ?_
      ext <;> simp
    rw [← Category.assoc, hδ1, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      hfac, Category.assoc]
    have hmid : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 binaryProductShape.{u + 1}) ≫
        coneJoin ≫ ev = c₁ ≫ ev := by
      rw [← Category.assoc, hd1]
    exact congrArg (fun m ↦ SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫ m)) hmid

/-- Simplicial homotopy comparing `spacesTensor ≫ q.inverseImage` with
`(q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫ tensoringFunctor_geometricMorphism q`, together with
invertibility at all vertices and compatibility with both projections. -/
private theorem exists_tensorComparison_homotopy {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    ∃ H : SSet.Homotopy (spacesTensor.{u} ≫ q.inverseImage)
        ((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫ tensoringFunctor_geometricMorphism q),
      (∀ z : (spaces.{u} ⊗ spaces.{u}) _⦋0⦌,
        have := q.sourceTopos.quasicategory_ambient
        IsIso (homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy z))) ∧
      (∀ (x s : spaces.{u} _⦋0⦌),
        have := q.sourceTopos.quasicategory_ambient
        homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy (x, s)) ≫
          homMk (leftProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism q)
            (q.inverseImage.app (op ⦋0⦌) x) s) =
          (mapHomotopyCategory q.inverseImage).map
            (homMk (leftProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism
              idGeomSpaces.{u}) x s))) ∧
      (∀ (x s : spaces.{u} _⦋0⦌),
        have := q.sourceTopos.quasicategory_ambient
        homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy (x, s)) ≫
          homMk (rightProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism q)
            (q.inverseImage.app (op ⦋0⦌) x) s) =
          (mapHomotopyCategory q.inverseImage).map
            (homMk (rightProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism
              idGeomSpaces.{u}) x s))) := by
  let : Y.Quasicategory := q.sourceTopos.quasicategory_ambient
  let S := spaces.{u}
  let SS := S ⊗ S
  let Δ := q.inverseImage
  let F := (ihom SS).obj Y
  let : F.Quasicategory := functorSimplicialSet_quasicategory SS Y
  let cS := spacesTensorCone.{u}
  let hcS := isTensoringCone_tensoringCone_geometricMorphism idGeomSpaces.{u}
  let cY := tensoringCone_geometricMorphism q
  let hcY := isTensoringCone_tensoringCone_geometricMorphism q
  let c₁ : simplicialLeftCone binaryProductShape.{u + 1} ⟶ F :=
    cS ≫ (ihom SS).map Δ
  let c₂ : simplicialLeftCone binaryProductShape.{u + 1} ⟶ F :=
    cY ≫ (pre (Δ ⊗ₘ 𝟙 S)).app Y
  let b : binaryProductShape.{u + 1} ⟶ F :=
    coprod.desc
      (SSet.const ((functorSimplicialSetVertexEquiv SS Y).symm (fst S S ≫ Δ)))
      (SSet.const ((functorSimplicialSetVertexEquiv SS Y).symm (snd S S ≫ Δ)))
  have hb₁ : simplicialLeftConeDiagram.app binaryProductShape.{u + 1} ≫ c₁ = b := by
    dsimp only [c₁, b]
    rw [← Category.assoc, hcS.diagram_eq]
    apply coprod.hom_ext
    · dsimp only [tensorPairDiagram]
      rw [coprod.inl_desc_assoc, coprod.inl_desc]
      exact const_functorVertex_comp_ihom_map (fst S S) Δ
    · dsimp only [tensorPairDiagram]
      rw [coprod.inr_desc_assoc, coprod.inr_desc]
      have hid : idGeomSpaces.{u}.inverseImage = 𝟙 S := rfl
      rw [hid, Category.comp_id]
      exact const_functorVertex_comp_ihom_map (snd S S) Δ
  have hb₂ : simplicialLeftConeDiagram.app binaryProductShape.{u + 1} ≫ c₂ = b := by
    dsimp only [c₂, b]
    rw [← Category.assoc, hcY.diagram_eq]
    apply coprod.hom_ext
    · dsimp only [tensorPairDiagram]
      rw [coprod.inl_desc_assoc, coprod.inl_desc]
      simpa only [tensorHom_fst] using const_functorVertex_comp_pre (fst Y S) (Δ ⊗ₘ 𝟙 S)
    · dsimp only [tensorPairDiagram]
      rw [coprod.inr_desc_assoc, coprod.inr_desc]
      simpa only [tensorHom_snd_assoc, Category.id_comp] using
        const_functorVertex_comp_pre (snd Y S ≫ Δ) (Δ ⊗ₘ 𝟙 S)
  have hlim₁ : IsLimitDiagram c₁ := by
    refine isLimitDiagram_functorSimplicialSet_of_pointwise c₁ fun z ↦ ?_
    dsimp only [c₁]
    rw [Category.assoc, evalAtVertex_comp_ihom_map, ← Category.assoc]
    have hfin : (binaryProductShape.{u + 1}).Finite := by
      dsimp only [binaryProductShape]
      infer_instance
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams
      isInfinityTopos_spaces.admitsFiniteColimits_op Δ).1 q.leftExact
      binaryProductShape.{u + 1} (cS ≫ evalAtVertex z S)
      (isLimit_eval_geometricMorphism idGeomSpaces.{u} hcS z.1 z.2)
  have hlim₂ : IsLimitDiagram c₂ := by
    refine isLimitDiagram_functorSimplicialSet_of_pointwise c₂ fun z ↦ ?_
    dsimp only [c₂]
    rw [Category.assoc, pre_comp_evalAtVertex]
    exact isLimit_eval_geometricMorphism q hcY (Δ.app (op ⦋0⦌) z.1) z.2
  -- Both cones are final objects of `simplicialOvercategory b`, so there is an invertible edge
  -- `e_cone` between them in `simplicialOvercategory b`.
  let : (simplicialOvercategory b).Quasicategory := quasicategory_simplicialOvercategory b
  let v₁ : (simplicialOvercategory b) _⦋0⦌ := (simplicialOvercategoryVertexEquiv b).symm ⟨c₁, hb₁⟩
  let v₂ : (simplicialOvercategory b) _⦋0⦌ := (simplicialOvercategoryVertexEquiv b).symm ⟨c₂, hb₂⟩
  have hv₁ : IsFinal (simplicialOvercategory b) v₁ :=
    (isInfinityLimit_iff_isLimitDiagram b v₁).2 (by
      rw [Equiv.apply_symm_apply]; exact hlim₁)
  have hv₂ : IsFinal (simplicialOvercategory b) v₂ :=
    (isInfinityLimit_iff_isLimitDiagram b v₂).2 (by
      rw [Equiv.apply_symm_apply]; exact hlim₂)
  obtain ⟨ht₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hv₁).isTerminal_homotopyCategory
  obtain ⟨ht₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hv₂).isTerminal_homotopyCategory
  let isoCone : HomotopyCategory.mk v₁ ≅ HomotopyCategory.mk v₂ := ht₁.uniqueUpToIso ht₂
  obtain ⟨eCone, heCone⟩ := exists_edge_of_homotopyCategory_hom isoCone.hom
  have heConeIso : IsIso (homMk eCone) := heCone.symm ▸ inferInstanceAs (IsIso isoCone.hom)
  -- The projection of `eCone` to `F = Fun(S ⊗ S, Y)` is an invertible edge between the apexes.
  let proj := simplicialOvercategoryProjection b
  let eApex0 : F.Edge (proj.app (op ⦋0⦌) v₁) (proj.app (op ⦋0⦌) v₂) := eCone.map proj
  have hApex₁ : proj.app (op ⦋0⦌) v₁ =
      (functorSimplicialSetVertexEquiv SS Y).symm (spacesTensor.{u} ≫ Δ) := by
    have h1 : proj.app (op ⦋0⦌) v₁ = limitConeApex c₁ := by
      have hv := (simplicialOvercategoryVertexEquiv b).apply_symm_apply ⟨c₁, hb₁⟩
      have hpy : SSet.yonedaEquiv (SSet.yonedaEquiv.symm v₁ ≫ proj) = proj.app (op ⦋0⦌) v₁ := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [← hpy, simplicialOvercategoryProjection_homEquiv,
        ← simplicialOvercategoryVertexEquiv_apply_val, hv]
      rfl
    rw [h1]
    have h2 : limitConeApex c₁ = ((ihom SS).map Δ).app (op ⦋0⦌) (limitConeApex cS) := by
      dsimp only [limitConeApex, c₁]
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    rw [h2]
    have h3 : limitConeApex cS = (functorSimplicialSetVertexEquiv SS S).symm spacesTensor.{u} :=
      (Equiv.symm_apply_apply (functorSimplicialSetVertexEquiv SS S) (limitConeApex cS)).symm
    exact (congrArg (((ihom SS).map Δ).app (op ⦋0⦌)) h3).trans
      (congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (const_functorVertex_comp_ihom_map (K := Δ[0]) spacesTensor.{u} Δ))
  have hApex₂ : proj.app (op ⦋0⦌) v₂ =
      (functorSimplicialSetVertexEquiv SS Y).symm ((Δ ⊗ₘ 𝟙 S) ≫ tensoringFunctor_geometricMorphism q) := by
    have h1 : proj.app (op ⦋0⦌) v₂ = limitConeApex c₂ := by
      have hv := (simplicialOvercategoryVertexEquiv b).apply_symm_apply ⟨c₂, hb₂⟩
      have hpy : SSet.yonedaEquiv (SSet.yonedaEquiv.symm v₂ ≫ proj) = proj.app (op ⦋0⦌) v₂ := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [← hpy, simplicialOvercategoryProjection_homEquiv,
        ← simplicialOvercategoryVertexEquiv_apply_val, hv]
      rfl
    rw [h1]
    have h2 : limitConeApex c₂ = ((pre (Δ ⊗ₘ 𝟙 S)).app Y).app (op ⦋0⦌) (limitConeApex cY) := by
      dsimp only [limitConeApex, c₂]
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    rw [h2]
    have h3 : limitConeApex cY =
        (functorSimplicialSetVertexEquiv (Y ⊗ S) Y).symm (tensoringFunctor_geometricMorphism q) :=
      (Equiv.symm_apply_apply (functorSimplicialSetVertexEquiv (Y ⊗ S) Y) (limitConeApex cY)).symm
    exact (congrArg (((pre (Δ ⊗ₘ 𝟙 S)).app Y).app (op ⦋0⦌)) h3).trans
      (congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (const_functorVertex_comp_pre (K := Δ[0]) (tensoringFunctor_geometricMorphism q) (Δ ⊗ₘ 𝟙 S)))
  let eApex : F.Edge ((functorSimplicialSetVertexEquiv SS Y).symm (spacesTensor.{u} ≫ Δ))
      ((functorSimplicialSetVertexEquiv SS Y).symm ((Δ ⊗ₘ 𝟙 S) ≫ tensoringFunctor_geometricMorphism q)) :=
    eApex0.ofEq hApex₁ hApex₂
  let H : SSet.Homotopy (spacesTensor.{u} ≫ Δ) ((Δ ⊗ₘ 𝟙 S) ≫ tensoringFunctor_geometricMorphism q) :=
    (functorSimplicialSetEdgeEquiv (spacesTensor.{u} ≫ Δ)
      ((Δ ⊗ₘ 𝟙 S) ≫ tensoringFunctor_geometricMorphism q)) eApex
  -- The vertex edge of `H` at `z` equals `eApex.map (evalAtVertex z Y)` on underlying 1-simplices.
  have hHedge (z : SS _⦋0⦌) :
      (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy z).edge =
        (eApex.map (evalAtVertex z Y)).edge := by
    have hcur : curry H.h = SSet.yonedaEquiv.symm eApex.edge := by
      change curry (uncurry (SSet.yonedaEquiv.symm eApex.edge)) = _
      exact curry_uncurry _
    rw [edge_ofSimplicialObjectHomotopy_edge]
    have hev : (eApex.map (evalAtVertex z Y)).edge =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm eApex.edge ≫ evalAtVertex z Y) := by
      rw [Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hev]
    refine congrArg SSet.yonedaEquiv ?_
    rw [← hcur]
    unfold evalAtVertex LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
    rw [← Category.assoc]
    have hl : curry H.h ≫ lift (SSet.const z) (𝟙 ((ihom SS).obj Y)) =
        lift (SSet.const z) (𝟙 Δ[1]) ≫ (SS ◁ curry H.h) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
        rw [lift_fst]
      · simp
        exact Category.comp_id _
    rw [hl, Category.assoc, ← uncurry_eq, uncurry_curry]
  -- Helper for both projections using the 2-simplex in `F` obtained from `eCone`.
  let coneJoin : simplicialJoin (Δ[1] : SSet.{u + 1}) binaryProductShape.{u + 1} ⟶ F :=
    (simplicialOvercategoryHomEquiv b Δ[1] (SSet.yonedaEquiv.symm eCone.edge)).val
  have hconeJoin_d0 :
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ coneJoin = c₂ := by
    have h1 := simplicialOvercategoryHomEquiv_naturality b (stdSimplex.δ (0 : Fin 2))
      (SSet.yonedaEquiv.symm eCone.edge)
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eCone.edge =
        SSet.yonedaEquiv.symm v₂ := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact eCone.tgt_eq
    rw [h2] at h1
    rw [← h1, ← simplicialOvercategoryVertexEquiv_apply_val]
    exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv b).apply_symm_apply ⟨c₂, hb₂⟩)
  have hconeJoin_d1 :
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ coneJoin = c₁ := by
    have h1 := simplicialOvercategoryHomEquiv_naturality b (stdSimplex.δ (1 : Fin 2))
      (SSet.yonedaEquiv.symm eCone.edge)
    have h2 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eCone.edge =
        SSet.yonedaEquiv.symm v₁ := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact eCone.src_eq
    rw [h2] at h1
    rw [← h1, ← simplicialOvercategoryVertexEquiv_apply_val]
    exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv b).apply_symm_apply ⟨c₁, hb₁⟩)
  have hconeJoin_inl :
      simplicialJoinInl (Δ[1] : SSet.{u + 1}) binaryProductShape.{u + 1} ≫ coneJoin =
        SSet.yonedaEquiv.symm eApex.edge := by
    have hp := simplicialOvercategoryProjection_homEquiv b (SSet.yonedaEquiv.symm eCone.edge)
    change _ = SSet.yonedaEquiv.symm (proj.app (op ⦋1⦌) eCone.edge)
    rw [← SSet.yonedaEquiv_symm_comp, ← hp]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro z
    have hIso0 : IsIso (homMk eApex0) := by
      have := (mapHomotopyCategory proj).map_isIso (homMk eCone)
      rwa [mapHomotopyCategory_map_homMk] at this
    have hIsoApex : IsIso (homMk eApex) := by
      have : ∀ {a a' b b' : F _⦋0⦌} (ha : a = a') (hb : b = b') (e : F.Edge a b),
          IsIso (homMk e) → IsIso (homMk (e.ofEq ha hb)) := by
        rintro a _ b _ rfl rfl e h; exact h
      exact this hApex₁ hApex₂ eApex0 hIso0
    have hIsoEv : IsIso (homMk (eApex.map (evalAtVertex z Y))) := by
      have := (mapHomotopyCategory (evalAtVertex z Y)).map_isIso (homMk eApex)
      rwa [mapHomotopyCategory_map_homMk] at this
    have hEdgeEq : Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy z =
        (eApex.map (evalAtVertex z Y)).ofEq
          (by rw [← (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy z).src_eq,
              hHedge z, Edge.src_eq])
          (by rw [← (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy z).tgt_eq,
              hHedge z, Edge.tgt_eq]) := Edge.ext (hHedge z)
    rw [hEdgeEq]
    have : ∀ {a a' b b' : Y _⦋0⦌} (ha : a = a') (hb : b = b') (e : Y.Edge a b),
        IsIso (homMk e) → IsIso (homMk (e.ofEq ha hb)) := by
      rintro a _ b _ rfl rfl e h; exact h
    exact this _ _ _ hIsoEv
  · intro x s
    obtain ⟨hd2, hd0, hd1⟩ := projTriangle_of_coneJoin hconeJoin_d0 hconeJoin_d1 hconeJoin_inl
      (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ _) (evalAtVertex (x, s) Y)
    rw [mapHomotopyCategory_map_homMk]
    refine HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk _ (hd2.trans ?_) (hd0.trans ?_) (hd1.trans ?_))
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (hHedge (x, s)).symm
    · have hc2 : c₂ ≫ evalAtVertex (x, s) Y =
          cY ≫ evalAtVertex (Δ.app (op ⦋0⦌) x, s) Y := by
        dsimp only [c₂, functorSimplicialSet]
        rw [Category.assoc, pre_comp_evalAtVertex]
        rfl
      rw [hc2]
      rfl
    · have hc1 : c₁ ≫ evalAtVertex (x, s) Y = (cS ≫ evalAtVertex (x, s) S) ≫ Δ := by
        dsimp only [c₁, functorSimplicialSet]
        rw [Category.assoc, evalAtVertex_comp_ihom_map, ← Category.assoc]
      rw [hc1, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
  · intro x s
    obtain ⟨hd2, hd0, hd1⟩ := projTriangle_of_coneJoin hconeJoin_d0 hconeJoin_d1 hconeJoin_inl
      (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ _) (evalAtVertex (x, s) Y)
    rw [mapHomotopyCategory_map_homMk]
    refine HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk _ (hd2.trans ?_) (hd0.trans ?_) (hd1.trans ?_))
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (hHedge (x, s)).symm
    · have hc2 : c₂ ≫ evalAtVertex (x, s) Y =
          cY ≫ evalAtVertex (Δ.app (op ⦋0⦌) x, s) Y := by
        dsimp only [c₂, functorSimplicialSet]
        rw [Category.assoc, pre_comp_evalAtVertex]
        rfl
      rw [hc2]
      rfl
    · have hc1 : c₁ ≫ evalAtVertex (x, s) Y = (cS ≫ evalAtVertex (x, s) S) ≫ Δ := by
        dsimp only [c₁, functorSimplicialSet]
        rw [Category.assoc, evalAtVertex_comp_ihom_map, ← Category.assoc]
      rw [hc1, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl

/-- Chosen simplicial homotopy witnessing `spacesTensor ≫ q.inverseImage ≃ (q.inverseImage ⊗ₘ 𝟙) ≫ ⊗_Y`. -/
def tensorCompHomotopy {Y : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    SSet.Homotopy (spacesTensor.{u} ≫ q.inverseImage)
      ((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫ tensoringFunctor_geometricMorphism q) :=
  (exists_tensorComparison_homotopy q).choose

theorem tensorCompHomotopy_isIso {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (z : (spaces.{u} ⊗ spaces.{u}) _⦋0⦌) :
    have := q.sourceTopos.quasicategory_ambient
    IsIso (homMk (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy z)) :=
  (exists_tensorComparison_homotopy q).choose_spec.1 z

theorem tensorCompHomotopy_leftProjection {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (x s : spaces.{u} _⦋0⦌) :
    have := q.sourceTopos.quasicategory_ambient
    homMk (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy (x, s)) ≫
      homMk (leftProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism q)
        (q.inverseImage.app (op ⦋0⦌) x) s) =
      (mapHomotopyCategory q.inverseImage).map
        (homMk (leftProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism
          idGeomSpaces.{u}) x s)) :=
  (exists_tensorComparison_homotopy q).choose_spec.2.1 x s

theorem tensorCompHomotopy_rightProjection {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (x s : spaces.{u} _⦋0⦌) :
    have := q.sourceTopos.quasicategory_ambient
    homMk (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy (x, s)) ≫
      homMk (rightProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism q)
        (q.inverseImage.app (op ⦋0⦌) x) s) =
      (mapHomotopyCategory q.inverseImage).map
        (homMk (rightProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism
          idGeomSpaces.{u}) x s)) :=
  (exists_tensorComparison_homotopy q).choose_spec.2.2 x s

private theorem tensorLeft_app_zero {X : SSet.{u + 1}} (t : X ⊗ spaces.{u} ⟶ X)
    (x : X _⦋0⦌) (K : spaces.{u} _⦋0⦌) :
    (tensorLeft t x).app (op ⦋0⦌) K = t.app (op ⦋0⦌) (x, K) := by
  change t.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x, K) = _
  rw [SimplexCategory.const_eq_id, op_id, X.map_id_apply]

private theorem tensorRight_app_zero {X : SSet.{u + 1}} (t : X ⊗ spaces.{u} ⟶ X)
    (K : spaces.{u} _⦋0⦌) (x : X _⦋0⦌) :
    (tensorRight t K).app (op ⦋0⦌) x = t.app (op ⦋0⦌) (x, K) := by
  change t.app (op ⦋0⦌) (x, spaces.{u}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op K) = _
  rw [SimplexCategory.const_eq_id, op_id, spaces.{u}.map_id_apply]

/-- Restricting `tensorCompHomotopy q` to a fixed second variable `K : spaces.{u} _⦋0⦌` yields a
simplicial homotopy `spacesTensorRight K ≫ q.inverseImage ≃ q.inverseImage ≫ toposTensorRight q K`. -/
private def tensorCompHomotopyAt {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K : spaces.{u} _⦋0⦌) :
    SSet.Homotopy (spacesTensorRight K ≫ q.inverseImage)
      (q.inverseImage ≫ toposTensorRight q K) where
  h := (lift (𝟙 spaces.{u}) (SSet.const K) ▷ Δ[1]) ≫ (tensorCompHomotopy q).h
  h₀ := by
    have h0 : SSet.ι₀ ≫ (lift (𝟙 spaces.{u}) (SSet.const K) ▷ (Δ[1] : SSet.{u + 1})) =
        lift (𝟙 spaces.{u}) (SSet.const K) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
    rw [← Category.assoc, h0, Category.assoc, (tensorCompHomotopy q).h₀]
    rfl
  h₁ := by
    have h1 : SSet.ι₁ ≫ (lift (𝟙 spaces.{u}) (SSet.const K) ▷ (Δ[1] : SSet.{u + 1})) =
        lift (𝟙 spaces.{u}) (SSet.const K) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
    rw [← Category.assoc, h1, Category.assoc, (tensorCompHomotopy q).h₁,
      ← Category.assoc]
    change (lift (𝟙 spaces.{u}) (SSet.const K) ≫ (q.inverseImage ⊗ₘ 𝟙 spaces.{u})) ≫
        tensoringFunctor_geometricMorphism q =
      (q.inverseImage ≫ lift (𝟙 Y) (SSet.const K)) ≫ tensoringFunctor_geometricMorphism q
    refine congrArg (· ≫ tensoringFunctor_geometricMorphism q) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.comp_const]
  rel := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, h⟩, _⟩
    exact h.elim

private theorem tensorCompHomotopyAt_edge {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K x : spaces.{u} _⦋0⦌) :
    (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopyAt q K).toSimplicialObjectHomotopy x).edge =
      (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy (x, K)).edge := by
  rw [edge_ofSimplicialObjectHomotopy_edge, edge_ofSimplicialObjectHomotopy_edge]
  change SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫
      (lift (𝟙 spaces.{u}) (SSet.const K) ▷ Δ[1]) ≫ (tensorCompHomotopy q).h) =
    SSet.yonedaEquiv (lift (SSet.const (x, K)) (𝟙 Δ[1]) ≫ (tensorCompHomotopy q).h)
  rw [← Category.assoc]
  refine congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ (tensorCompHomotopy q).h)) ?_
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]; rfl
    · simp [SSet.comp_const]; rfl
  · simp

/-- Natural isomorphism `mapHo (spacesTensorRight K) ⋙ mapHo Δ ≅ mapHo Δ ⋙ mapHo (toposTensorRight q K)`
induced by `tensorCompHomotopy q`. -/
def tensorAlpha {Y : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (K : spaces.{u} _⦋0⦌) :
    mapHomotopyCategory (spacesTensorRight K) ⋙ mapHomotopyCategory q.inverseImage ≅
      mapHomotopyCategory q.inverseImage ⋙ mapHomotopyCategory (toposTensorRight q K) :=
  let : Y.Quasicategory := q.sourceTopos.quasicategory_ambient
  haveI : IsIso (homotopyNatTransOfHomotopy (tensorCompHomotopyAt q K)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro x
    induction x using HomotopyCategory.rec with
    | mk x =>
      rw [homotopyNatTransOfHomotopy_app]
      have hEdge := tensorCompHomotopyAt_edge q K x
      have hSrc : ((spacesTensorRight K ≫ q.inverseImage).app (op ⦋0⦌)) x =
          ((spacesTensor.{u} ≫ q.inverseImage).app (op ⦋0⦌)) (x, K) :=
        congrArg (q.inverseImage.app (op ⦋0⦌)) (tensorRight_app_zero spacesTensor.{u} K x)
      have hTgt : ((q.inverseImage ≫ toposTensorRight q K).app (op ⦋0⦌)) x =
          (((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫ tensoringFunctor_geometricMorphism q).app (op ⦋0⦌))
            (x, K) :=
        tensorRight_app_zero (tensoringFunctor_geometricMorphism q) K (q.inverseImage.app (op ⦋0⦌) x)
      have hEq : Edge.ofSimplicialObjectHomotopy (tensorCompHomotopyAt q K).toSimplicialObjectHomotopy x =
          (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy (x, K)).ofEq
            hSrc.symm hTgt.symm := Edge.ext hEdge
      rw [hEq]
      have : ∀ {a a' b b' : Y _⦋0⦌} (ha : a = a') (hb : b = b') (e : Y.Edge a b),
          IsIso (homMk e) → IsIso (homMk (e.ofEq ha hb)) := by
        rintro a _ b _ rfl rfl e h; exact h
      exact this hSrc.symm hTgt.symm _ (tensorCompHomotopy_isIso q (x, K))
  eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)).symm ≪≫
    asIso (homotopyNatTransOfHomotopy (tensorCompHomotopyAt q K)) ≪≫
    eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _))

private theorem tensorAlpha_hom_app_eq {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K x : spaces.{u} _⦋0⦌) :
    have := q.sourceTopos.quasicategory_ambient
    (tensorAlpha q K).hom.app (HomotopyCategory.mk x) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (tensorRight_app_zero (tensoringFunctor_geometricMorphism q) K
            (q.inverseImage.app (op ⦋0⦌) x))) =
      eqToHom (congrArg HomotopyCategory.mk
          (congrArg (q.inverseImage.app (op ⦋0⦌)) (tensorRight_app_zero spacesTensor.{u} K x))) ≫
        homMk (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy
          (x, K)) := by
  let : Y.Quasicategory := q.sourceTopos.quasicategory_ambient
  dsimp only [tensorAlpha, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, asIso_hom]
  rw [eqToHom_app, eqToHom_app, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
    homotopyNatTransOfHomotopy_app]
  exact eqToHom_homMk_eq_homMk_eqToHom
    (congrArg (q.inverseImage.app (op ⦋0⦌)) (tensorRight_app_zero spacesTensor.{u} K x))
    (tensorRight_app_zero (tensoringFunctor_geometricMorphism q) K (q.inverseImage.app (op ⦋0⦌) x))
    (tensorCompHomotopyAt_edge q K x)

/-- The canonical exponential comparison mate
`expMate q K : mapHo (spacesExp K) ⋙ mapHo q.inverseImage ⟶ mapHo q.inverseImage ⋙ mapHo (toposExp q K)`. -/
def expMate {Y : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (K : spaces.{u} _⦋0⦌) :
    mapHomotopyCategory (spacesExp K) ⋙ mapHomotopyCategory q.inverseImage ⟶
      mapHomotopyCategory q.inverseImage ⋙ mapHomotopyCategory (toposExp q K) :=
  rightMate (spacesExpAdj K) (toposExpAdj q K) (tensorAlpha q K).inv

/-- Any edge `u : K₁ ⟶ K₂` in `spaces.{u}` induces a natural transformation
`tensorRight t K₁ ⟶ tensorRight t K₂` on homotopy categories for any bifunctor
`t : X ⊗ spaces.{u} ⟶ X`. -/
private def tensorRightEdgeHomotopy {X : SSet.{u + 1}} (t : X ⊗ spaces.{u} ⟶ X)
    {K₁ K₂ : spaces.{u} _⦋0⦌} (u : spaces.{u}.Edge K₁ K₂) :
    SSet.Homotopy (tensorRight t K₁) (tensorRight t K₂) where
  h := lift (fst X Δ[1]) (snd X Δ[1] ≫ SSet.yonedaEquiv.symm u.edge) ≫ t
  h₀ := by
    change SSet.ι₀ ≫ lift (fst X Δ[1]) (snd X Δ[1] ≫ SSet.yonedaEquiv.symm u.edge) ≫ t =
      lift (𝟙 X) (SSet.const K₁) ≫ t
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.ι₀]
    · simp only [comp_lift, lift_snd]
      have h0 : SSet.ι₀ ≫ snd X (Δ[1] : SSet.{u + 1}) =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        simp [SSet.ι₀]
      rw [← Category.assoc, h0, SSet.const_comp]
      congr 1
      have hδ : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
          stdSimplex.δ (1 : Fin 2) := (stdSimplex.δ_one_eq_const).symm
      rw [← SSet.yonedaEquiv_const (X := spaces.{u})
        ((SSet.yonedaEquiv.symm u.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)),
        ← SSet.const_comp, hδ, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact u.src_eq
  h₁ := by
    change SSet.ι₁ ≫ lift (fst X Δ[1]) (snd X Δ[1] ≫ SSet.yonedaEquiv.symm u.edge) ≫ t =
      lift (𝟙 X) (SSet.const K₂) ≫ t
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.ι₁]
    · simp only [comp_lift, lift_snd]
      have h1 : SSet.ι₁ ≫ snd X (Δ[1] : SSet.{u + 1}) =
          SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
        simp [SSet.ι₁]
      rw [← Category.assoc, h1, SSet.const_comp]
      congr 1
      have hδ : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
          stdSimplex.δ (0 : Fin 2) := (stdSimplex.δ_zero_eq_const).symm
      rw [← SSet.yonedaEquiv_const (X := spaces.{u})
        ((SSet.yonedaEquiv.symm u.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)),
        ← SSet.const_comp, hδ, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact u.tgt_eq
  rel := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, h⟩, _⟩
    exact h.elim

private theorem tensorRightEdgeHomotopy_app {X : SSet.{u + 1}} [X.Quasicategory]
    (t : X ⊗ spaces.{u} ⟶ X) {K₁ K₂ : spaces.{u} _⦋0⦌} (u : spaces.{u}.Edge K₁ K₂)
    (x : X _⦋0⦌) :
    (homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy t u)).app (HomotopyCategory.mk x) ≫
        eqToHom (congrArg HomotopyCategory.mk
          ((tensorRight_app_zero t K₂ x).trans (tensorLeft_app_zero t x K₂).symm)) =
      eqToHom (congrArg HomotopyCategory.mk
          ((tensorRight_app_zero t K₁ x).trans (tensorLeft_app_zero t x K₁).symm)) ≫
        (mapHomotopyCategory (tensorLeft t x)).map (homMk u) := by
  rw [homotopyNatTransOfHomotopy_app, mapHomotopyCategory_map_homMk]
  refine eqToHom_homMk_eq_homMk_eqToHom
    ((tensorRight_app_zero t K₁ x).trans (tensorLeft_app_zero t x K₁).symm)
    ((tensorRight_app_zero t K₂ x).trans (tensorLeft_app_zero t x K₂).symm) ?_
  rw [edge_ofSimplicialObjectHomotopy_edge]
  have hr : (u.map (tensorLeft t x)).edge =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm u.edge ≫ tensorLeft t x) := by
    rw [Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hr]
  refine congrArg SSet.yonedaEquiv ?_
  change lift (SSet.const x) (𝟙 Δ[1]) ≫
      (lift (fst X Δ[1]) (snd X Δ[1] ≫ SSet.yonedaEquiv.symm u.edge) ≫ t) =
    SSet.yonedaEquiv.symm u.edge ≫ (lift (SSet.const x) (𝟙 spaces.{u}) ≫ t)
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ t) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.comp_const]
  · simp

/-- `IsIso (expMate q K)` is closed under retracts of `K` in `spaces.HomotopyCategory`. -/
theorem isIso_expMate_of_retract {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) {K L : spaces.{u} _⦋0⦌}
    (r : Retract (HomotopyCategory.mk K) (HomotopyCategory.mk L))
    [IsIso (expMate q L)] :
    IsIso (expMate q K) := by
  let : Y.Quasicategory := q.sourceTopos.quasicategory_ambient
  obtain ⟨ei0, hei0⟩ := exists_edge_of_homotopyCategory_hom r.i
  obtain ⟨er0, her0⟩ := exists_edge_of_homotopyCategory_hom r.r
  let ei : spaces.{u}.Edge K L := Edge.mk ei0.edge ei0.src_eq ei0.tgt_eq
  let er : spaces.{u}.Edge L K := Edge.mk er0.edge er0.src_eq er0.tgt_eq
  have hei : homMk ei = r.i := hei0
  have her : homMk er = r.r := her0
  let τS_i : mapHomotopyCategory (spacesTensorRight K) ⟶ mapHomotopyCategory (spacesTensorRight L) :=
    homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy spacesTensor.{u} ei)
  let τS_r : mapHomotopyCategory (spacesTensorRight L) ⟶ mapHomotopyCategory (spacesTensorRight K) :=
    homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy spacesTensor.{u} er)
  let τY_i : mapHomotopyCategory (toposTensorRight q K) ⟶ mapHomotopyCategory (toposTensorRight q L) :=
    homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy (tensoringFunctor_geometricMorphism q) ei)
  let τY_r : mapHomotopyCategory (toposTensorRight q L) ⟶ mapHomotopyCategory (toposTensorRight q K) :=
    homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy (tensoringFunctor_geometricMorphism q) er)
  have hτ_ret {X : SSet.{u + 1}} [X.Quasicategory] (t : X ⊗ spaces.{u} ⟶ X) :
      homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy t ei) ≫
        homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy t er) = 𝟙 _ := by
    ext x
    induction x using HomotopyCategory.rec with
    | mk x =>
      dsimp only [NatTrans.comp_app, NatTrans.id_app]
      have hK := tensorRightEdgeHomotopy_app t er x
      have hI := tensorRightEdgeHomotopy_app t ei x
      apply (cancel_mono (eqToHom (congrArg HomotopyCategory.mk
        ((tensorRight_app_zero t K x).trans (tensorLeft_app_zero t x K).symm)))).1
      rw [Category.id_comp, Category.assoc, hK, ← Category.assoc, hI,
        Category.assoc, ← Functor.map_comp, hei, her, r.retract]
      simp [CategoryTheory.Functor.map_id]
  have hτS_ret : τS_i ≫ τS_r = 𝟙 _ := hτ_ret spacesTensor.{u}
  have hτY_ret : τY_i ≫ τY_r = 𝟙 _ := hτ_ret (tensoringFunctor_geometricMorphism q)
  -- Naturality of `tensorAlpha` along any edge `u : K₁ ⟶ K₂`.
  have hAlphaNat {K₁ K₂ : spaces.{u} _⦋0⦌} (u : spaces.{u}.Edge K₁ K₂) :
      Functor.whiskerLeft (mapHomotopyCategory q.inverseImage)
          (homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy (tensoringFunctor_geometricMorphism q) u)) ≫
          (tensorAlpha q K₂).inv =
        (tensorAlpha q K₁).inv ≫
          Functor.whiskerRight
            (homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy spacesTensor.{u} u))
            (mapHomotopyCategory q.inverseImage) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    ext x
    induction x using HomotopyCategory.rec with
    | mk x =>
      dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.comp_obj]
      let yx := q.inverseImage.app (op ⦋0⦌) x
      let hY₁ := tensorRight_app_zero (tensoringFunctor_geometricMorphism q) K₁ yx
      let hY₂ := tensorRight_app_zero (tensoringFunctor_geometricMorphism q) K₂ yx
      let hS₁ := congrArg (q.inverseImage.app (op ⦋0⦌)) (tensorRight_app_zero spacesTensor.{u} K₁ x)
      let hS₂ := congrArg (q.inverseImage.app (op ⦋0⦌)) (tensorRight_app_zero spacesTensor.{u} K₂ x)
      let eu : (spaces.{u} ⊗ spaces.{u}).Edge (x, K₁) (x, K₂) :=
        Edge.mk (SSet.yonedaEquiv (lift (SSet.const x) (SSet.yonedaEquiv.symm u.edge)))
          (by
            rw [← stdSimplex.yonedaEquiv_δ_comp, comp_lift, SSet.comp_const]
            have hu : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge = SSet.const K₁ := by
              apply SSet.yonedaEquiv.injective
              rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
              exact u.src_eq
            have hconst : lift (SSet.const x) (SSet.const K₁) =
                (SSet.const (x, K₁) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} ⊗ spaces.{u}) := by
              apply CartesianMonoidalCategory.hom_ext <;> (simp; rfl)
            rw [hu, hconst, SSet.yonedaEquiv_const])
          (by
            rw [← stdSimplex.yonedaEquiv_δ_comp, comp_lift, SSet.comp_const]
            have hu : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge = SSet.const K₂ := by
              apply SSet.yonedaEquiv.injective
              rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
              exact u.tgt_eq
            have hconst : lift (SSet.const x) (SSet.const K₂) =
                (SSet.const (x, K₂) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} ⊗ spaces.{u}) := by
              apply CartesianMonoidalCategory.hom_ext <;> (simp; rfl)
            rw [hu, hconst, SSet.yonedaEquiv_const])
      have hnat := (homotopyNatTransOfHomotopy (tensorCompHomotopy q)).naturality (homMk eu)
      rw [homotopyNatTransOfHomotopy_app, homotopyNatTransOfHomotopy_app,
        mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hnat
      have hEdgeS : (mapHomotopyCategory q.inverseImage).map
            ((homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy spacesTensor.{u} u)).app
              (HomotopyCategory.mk x)) ≫
          eqToHom (congrArg HomotopyCategory.mk hS₂) =
          eqToHom (congrArg HomotopyCategory.mk hS₁) ≫
            homMk (eu.map (spacesTensor.{u} ≫ q.inverseImage)) := by
        rw [homotopyNatTransOfHomotopy_app, mapHomotopyCategory_map_homMk]
        refine eqToHom_homMk_eq_homMk_eqToHom hS₁ hS₂ ?_
        rw [Edge.map_edge, edge_ofSimplicialObjectHomotopy_edge]
        have hr : (eu.map (spacesTensor.{u} ≫ q.inverseImage)).edge =
            SSet.yonedaEquiv (SSet.yonedaEquiv.symm eu.edge ≫ spacesTensor.{u} ≫ q.inverseImage) := by
          rw [Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        have heu : SSet.yonedaEquiv.symm eu.edge =
            lift (SSet.const x) (SSet.yonedaEquiv.symm u.edge) :=
          Equiv.symm_apply_apply SSet.yonedaEquiv _
        rw [← SSet.yonedaEquiv_comp, hr, heu]
        refine congrArg SSet.yonedaEquiv ?_
        change (lift (SSet.const x) (𝟙 Δ[1]) ≫
            lift (fst spaces.{u} Δ[1]) (snd spaces.{u} Δ[1] ≫ SSet.yonedaEquiv.symm u.edge) ≫
              spacesTensor.{u}) ≫ q.inverseImage =
          lift (SSet.const x) (SSet.yonedaEquiv.symm u.edge) ≫ spacesTensor.{u} ≫ q.inverseImage
        rw [Category.assoc, Category.assoc, ← Category.assoc (lift (SSet.const x) (𝟙 Δ[1]))]
        refine congrArg (· ≫ spacesTensor.{u} ≫ q.inverseImage) ?_
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp
      have hEdgeY : (homotopyNatTransOfHomotopy
            (tensorRightEdgeHomotopy (tensoringFunctor_geometricMorphism q) u)).app
              (HomotopyCategory.mk yx) ≫
          eqToHom (congrArg HomotopyCategory.mk hY₂) =
          eqToHom (congrArg HomotopyCategory.mk hY₁) ≫
            homMk (eu.map ((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫
              tensoringFunctor_geometricMorphism q)) := by
        rw [homotopyNatTransOfHomotopy_app]
        refine eqToHom_homMk_eq_homMk_eqToHom hY₁ hY₂ ?_
        rw [edge_ofSimplicialObjectHomotopy_edge]
        have hr : (eu.map ((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫
            tensoringFunctor_geometricMorphism q)).edge =
            SSet.yonedaEquiv (SSet.yonedaEquiv.symm eu.edge ≫
              (q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫ tensoringFunctor_geometricMorphism q) := by
          rw [Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        have heu : SSet.yonedaEquiv.symm eu.edge =
            lift (SSet.const x) (SSet.yonedaEquiv.symm u.edge) :=
          Equiv.symm_apply_apply SSet.yonedaEquiv _
        rw [hr, heu]
        refine congrArg SSet.yonedaEquiv ?_
        change lift (SSet.const yx) (𝟙 Δ[1]) ≫
            (lift (fst Y Δ[1]) (snd Y Δ[1] ≫ SSet.yonedaEquiv.symm u.edge) ≫
              tensoringFunctor_geometricMorphism q) =
          lift (SSet.const x) (SSet.yonedaEquiv.symm u.edge) ≫
            ((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫ tensoringFunctor_geometricMorphism q)
        rw [← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ tensoringFunctor_geometricMorphism q) ?_
        apply CartesianMonoidalCategory.hom_ext
        · simp [yx]
        · simp
      have hA₁ := tensorAlpha_hom_app_eq q K₁ x
      have hA₂ := tensorAlpha_hom_app_eq q K₂ x
      apply (cancel_mono (eqToHom (congrArg HomotopyCategory.mk hY₂))).1
      rw [Category.assoc, Category.assoc]
      calc
        (tensorAlpha q K₁).hom.app (HomotopyCategory.mk x) ≫
            (homotopyNatTransOfHomotopy
              (tensorRightEdgeHomotopy (tensoringFunctor_geometricMorphism q) u)).app
              (HomotopyCategory.mk yx) ≫
            eqToHom (congrArg HomotopyCategory.mk hY₂)
          = (tensorAlpha q K₁).hom.app (HomotopyCategory.mk x) ≫
              eqToHom (congrArg HomotopyCategory.mk hY₁) ≫
              homMk (eu.map ((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫
                tensoringFunctor_geometricMorphism q)) := by rw [hEdgeY]
        _ = (eqToHom (congrArg HomotopyCategory.mk hS₁) ≫
              homMk (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy
                (x, K₁))) ≫
              homMk (eu.map ((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫
                tensoringFunctor_geometricMorphism q)) := by rw [← Category.assoc, hA₁]
        _ = eqToHom (congrArg HomotopyCategory.mk hS₁) ≫
              homMk (eu.map (spacesTensor.{u} ≫ q.inverseImage)) ≫
              homMk (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy
                (x, K₂)) := by rw [Category.assoc, ← hnat]
        _ = ((mapHomotopyCategory q.inverseImage).map
              ((homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy spacesTensor.{u} u)).app
                (HomotopyCategory.mk x)) ≫
              eqToHom (congrArg HomotopyCategory.mk hS₂)) ≫
              homMk (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy
                (x, K₂)) := by rw [← Category.assoc, ← hEdgeS]
        _ = (mapHomotopyCategory q.inverseImage).map
              ((homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy spacesTensor.{u} u)).app
                (HomotopyCategory.mk x)) ≫
            (tensorAlpha q K₂).hom.app (HomotopyCategory.mk x) ≫
            eqToHom (congrArg HomotopyCategory.mk hY₂) := by rw [Category.assoc, ← hA₂]
  -- Apply `rightMate_natural_along_leftAdjoint` to `ei` and `er` and deduce `IsIso (expMate q K)`.
  have h1 := rightMate_natural_along_leftAdjoint (spacesExpAdj K) (spacesExpAdj L)
    (toposExpAdj q K) (toposExpAdj q L) τS_i τY_i (tensorAlpha q K).inv (tensorAlpha q L).inv
    (hAlphaNat ei)
  have h2 := rightMate_natural_along_leftAdjoint (spacesExpAdj L) (spacesExpAdj K)
    (toposExpAdj q L) (toposExpAdj q K) τS_r τY_r (tensorAlpha q L).inv (tensorAlpha q K).inv
    (hAlphaNat er)
  have hConjS : conjugateEquiv (spacesExpAdj K) (spacesExpAdj L) τS_r ≫
      conjugateEquiv (spacesExpAdj L) (spacesExpAdj K) τS_i = 𝟙 _ := by
    rw [conjugateEquiv_comp, hτS_ret, conjugateEquiv_id]
  have hConjY : conjugateEquiv (toposExpAdj q K) (toposExpAdj q L) τY_r ≫
      conjugateEquiv (toposExpAdj q L) (toposExpAdj q K) τY_i = 𝟙 _ := by
    rw [conjugateEquiv_comp, hτY_ret, conjugateEquiv_id]
  have : IsIso (rightMate (spacesExpAdj L) (toposExpAdj q L) (tensorAlpha q L).inv) :=
    inferInstanceAs (IsIso (expMate q L))
  unfold expMate
  refine isIso_of_retract_morphism
    (Functor.whiskerRight (conjugateEquiv (spacesExpAdj K) (spacesExpAdj L) τS_r)
      (mapHomotopyCategory q.inverseImage))
    (Functor.whiskerRight (conjugateEquiv (spacesExpAdj L) (spacesExpAdj K) τS_i)
      (mapHomotopyCategory q.inverseImage))
    (by
      ext x
      dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.id_app, Functor.comp_obj]
      rw [← Functor.map_comp, ← NatTrans.comp_app, hConjS, NatTrans.id_app,
        CategoryTheory.Functor.map_id])
    (Functor.whiskerLeft (mapHomotopyCategory q.inverseImage)
      (conjugateEquiv (toposExpAdj q K) (toposExpAdj q L) τY_r))
    (Functor.whiskerLeft (mapHomotopyCategory q.inverseImage)
      (conjugateEquiv (toposExpAdj q L) (toposExpAdj q K) τY_i))
    (by
      ext x
      dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app, Functor.comp_obj]
      rw [← NatTrans.comp_app, hConjY, NatTrans.id_app])
    h2.symm h1.symm

/-- Invertibility of the canonical exponential mate for realizations of finite simplicial sets
implies its invertibility for every compact space. The retract is formed in the homotopy category
of spaces using Kan replacement. -/
theorem isIso_expMate_of_isCompactObject_of_finiteRealizations {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (hFinite : ∀ Z : SSet.{u}, Z.Finite →
      IsIso (expMate q (spaces.ofKan ⟨kanReplacement.obj Z, kanComplex_kanReplacement Z⟩)))
    {K : spaces.{u} _⦋0⦌} (hK : IsCompactObject.{u + 1, u} K) :
    IsIso (expMate q K) := by
  obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective K
  obtain ⟨Z, hZfin, ⟨r⟩⟩ := (isCompactObject_spaces_iff X).1 hK
  let RZ : KanCat.{u} := ⟨kanReplacement.obj Z, kanComplex_kanReplacement Z⟩
  let : X.obj.KanComplex := X.property
  let : (kanReplacement.obj Z).KanComplex := RZ.property
  have hη : IsIso (toKanHomotopyCategory.map (kanReplacementUnit.app Z)) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions_kanReplacementUnit Z)
  let e : toKanHomotopyCategory.obj Z ≅ toKanHomotopyCategory.obj (kanReplacement.obj Z) :=
    @asIso _ _ _ _ _ hη
  obtain ⟨i, p, ⟨H⟩⟩ :=
    (nonempty_retract_toKanHomotopyCategory_iff X.obj (kanReplacement.obj Z)).1
      ⟨r.trans (Retract.ofIso e)⟩
  let i' : X ⟶ RZ := ObjectProperty.homMk i
  let p' : RZ ⟶ X := ObjectProperty.homMk p
  let r' : Retract (HomotopyCategory.mk (spaces.ofKan X)) (HomotopyCategory.mk (spaces.ofKan RZ)) :=
    { i := homMk (spacesEdgeOfHom i')
      r := homMk (spacesEdgeOfHom p')
      retract := by
        refine (homMk_simplicialNerveEdge_comp i' p').trans ?_
        refine ((homMk_spacesEdgeOfHom_eq_iff_homotopy (i' ≫ p') (𝟙 X)).2 ⟨H⟩).trans ?_
        exact (congrArg homMk (simplicialNerveEdge_id X)).trans (HomotopyCategory.homMk_id _) }
  have : IsIso (expMate q (spaces.ofKan RZ)) := hFinite Z hZfin
  exact isIso_expMate_of_retract q r'

end ExponentialComparison

/-! ### Covering a section of a constant space -/

private def pointsToSpace (N : KanCat.{u}) : (discreteKan (N.obj _⦋0⦌)).obj ⟶ N.obj where
  app n := TypeCat.ofHom fun x ↦ N.obj.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x
  naturality n m g := by
    ext x
    change N.obj.map (SimplexCategory.const m.unop ⦋0⦌ 0).op x =
      N.obj.map g (N.obj.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl

private theorem pointsToSpace_cover (N : KanCat.{u}) :
    IsEffectiveEpimorphism (spacesEdgeOfHom (X := discreteKan (N.obj _⦋0⦌)) (Y := N)
      (ObjectProperty.homMk (pointsToSpace N))) := by
  let : N.obj.KanComplex := N.property
  rw [← spacesEdge_eq_spacesEdgeOfHom (pointsToSpace N)]
  apply (isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀ _).2
  intro v
  obtain ⟨x, rfl⟩ := π₀.mk_surjective v
  refine ⟨π₀.mk x, ?_⟩
  rw [mapπ₀_mk]
  change π₀.mk (N.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = _
  rw [SimplexCategory.const_eq_id, op_id, N.obj.map_id_apply]

private theorem exists_discreteCoproduct (A : Type u) :
    ∃ c : simplicialRightCone (nerve (Discrete (ULift.{u + 1} A))) ⟶ spaces.{u},
      simplicialJoinInl _ Δ[0] ≫ c = SSet.const (spaces.ofKan onePointSpace.{u}) ∧
      IsColimitDiagram c ∧ colimitConeApex c = spaces.ofKan (discreteKan A) := by
  obtain ⟨d, hd, hD, hA⟩ := exists_isColimitDiagram_const_onePointSpace (discreteKan A)
  let i : nerve (Discrete (ULift.{u + 1} A)) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (discreteKan A).obj :=
    SiteSheafUniversalProperty.discreteNerveConstIso (Equiv.refl _)
  refine ⟨simplicialRightConeFunctor.map i.hom ≫ d, ?_,
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso i.hom) d).1 hD, ?_⟩
  · change simplicialRightConeDiagram.app _ ≫ _ = _
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hd, SSet.comp_const]
  · change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ _) = _
    rw [← Category.assoc, ← simplicialRightConePoint.naturality, Category.assoc]
    exact hA

private theorem effectiveEpi_ofEq {Y : SSet.{u + 1}} {a b a' b' : Y _⦋0⦌}
    (e : Edge a b) (ha : a = a') (hb : b = b') (he : IsEffectiveEpimorphism e) :
    IsEffectiveEpimorphism (e.ofEq ha hb) := by
  subst a'; subst b'
  have h : e.ofEq rfl rfl = e := Edge.ext rfl
  rwa [h]

private theorem homMk_transport {Y : SSet.{u + 1}} {a b a' b' : Y _⦋0⦌}
    (e : Edge a b) (ha : a = a') (hb : b = b') :
    homMk (e.ofEq ha hb) =
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫
        homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hb) := by
  subst a'; subst b'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg homMk (Edge.ext rfl)

/-- A map into a constant space factors through constant points on an effective-epimorphic
family over its source. The family is presented by a discrete coproduct cone, and the factorization
uses each leg of that cone.

The cover is the pullback of the image of the family of all points of the space. Universality of
small coproducts identifies its summands with the individual pullbacks over those points. -/
theorem exists_cover_of_section {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (N : KanCat.{u}) {t : Y _⦋0⦌}
    (s : Edge t (q.inverseImage.app _ (spaces.ofKan N))) :
    let := q.sourceTopos.quasicategory_ambient
    let pt := spaces.ofKan onePointSpace.{u}
    ∃ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{u + 1} I))) ⟶ Y)
      (p : Edge (colimitConeApex c) t),
      IsColimitDiagram c ∧ IsEffectiveEpimorphism p ∧
      ∀ j : (nerve (Discrete (ULift.{u + 1} I))) _⦋0⦌,
        ∃ (b : HomotopyCategory.mk ((simplicialJoinInl _ Δ[0] ≫ c).app _ j) ⟶
            HomotopyCategory.mk (q.inverseImage.app _ pt))
          (v : HomotopyCategory.mk pt ⟶ HomotopyCategory.mk (spaces.ofKan N)),
          homMk (joinConeLeg c j) ≫ homMk p ≫ homMk s =
            b ≫ (mapHomotopyCategory q.inverseImage).map v := by
  let := q.sourceTopos.quasicategory_ambient
  let pt := spaces.ofKan onePointSpace.{u}
  let Δ := q.inverseImage
  let A := N.obj _⦋0⦌
  let J := nerve (Discrete (ULift.{u + 1} A))
  let i : J ≅ (SimplicialObject.const (Type (u + 1))).obj (ULift.{u + 1} A) :=
    SiteSheafUniversalProperty.discreteNerveConstIso (Equiv.refl _)
  let : FunctorToTypes.Small.{u} J := fun k ↦
    small_of_injective (f := fun x ↦ (i.hom.app k x).down) (fun x y h ↦ by
      have hi (z : J.obj k) : i.inv.app k (i.hom.app k z) = z :=
        ConcreteCategory.congr_hom (congr_app i.hom_inv_id k) z
      exact (hi x).symm.trans ((congrArg (i.inv.app k) (ULift.ext h)).trans (hi y)))
  obtain ⟨cS, hbase, hcol, hapex⟩ := exists_discreteCoproduct A
  let d := cS ≫ Δ
  have hd : IsColimitDiagram d := q.adjunction.isColimitDiagram_comp _ hcol
  have heApex : colimitConeApex d = Δ.app _ (spaces.ofKan (discreteKan A)) := by
    change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ cS ≫ Δ) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg (Δ.app _) hapex
  let e := spacesEdgeOfHom (X := discreteKan A) (Y := N) (ObjectProperty.homMk (pointsToSpace N))
  let eY := (e.map Δ).ofEq heApex.symm rfl
  let hU := q.sourceTopos.hasSmallUniversalColimits J
  let D := (simplexCategoryNerve.{u + 1}).op
  let : FunctorToTypes.Small.{u} D := small_simplexCategoryNerve_op
  let UΔ := q.sourceTopos.hasSmallUniversalColimits D
  let CΔ := exists_isInfinityColimit_of_admitsSmallColimits q.sourceTopos.admitsSmallColimits D
  obtain ⟨P, p, r, σ, hσ, hsq⟩ := exists_isPullbackSquare_isSquareWithSides hU.1 s eY
  have heff : IsEffectiveEpimorphism eY := by
    exact effectiveEpi_ofEq _ heApex.symm rfl
      (q.adjunction.isEffectiveEpimorphism_map q.leftExact (pointsToSpace_cover N))
  have hp : IsEffectiveEpimorphism p :=
    heff.baseChange_of_isPullbackSquare UΔ CΔ hσ hsq.right.symm hsq.left.symm
  let w := (arrowVertexEquiv Y).symm (SSet.yonedaEquiv.symm r.edge)
  have hw (k : Fin 2) : (arrowEndpoint Y k).app _ w = if k = 0 then P else colimitConeApex d := by
    fin_cases k
    · exact (arrowVertexEdge w).src_eq.symm.trans (by
        rw [arrowVertexEdge_edge_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact r.src_eq)
    · exact (arrowVertexEdge w).tgt_eq.symm.trans (by
        rw [arrowVertexEdge_edge_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact r.tgt_eq)
  have hwt : (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ arrowEndpoint Y 1 =
      simplicialJoinInr J Δ[0] ≫ d := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.const_comp, SSet.yonedaEquiv_const, hw]; rfl
  obtain ⟨β, hβ, hβt, hβa, hβcol⟩ :=
    exists_isCartesianTransformation_isColimitDiagram hU
      (exists_isInfinityColimit_of_admitsSmallColimits q.sourceTopos.admitsSmallColimits J) hd
      (SSet.const w) hwt
  let c := β ≫ arrowEndpoint Y 0
  have hcApex : colimitConeApex c = P := by
    change SSet.yonedaEquiv (simplicialJoinInr J Δ[0] ≫ β ≫ arrowEndpoint Y 0) = _
    rw [← Category.assoc, hβa, SSet.const_comp, SSet.yonedaEquiv_const, hw]; rfl
  let p' := p.ofEq hcApex.symm rfl
  refine ⟨A, c, p', hβcol, ?_, fun j ↦ ?_⟩
  · exact effectiveEpi_ofEq _ hcApex.symm rfl hp
  · let F := joinConeLeg β j
    have hF : SSet.yonedaEquiv (simplicialJoinInr J Δ[0] ≫ β) = w := by
      rw [hβa, SSet.yonedaEquiv_const]
    have hTop : (joinConeLeg d j).edge = ((joinConeLeg cS j).map Δ).edge := by
      rw [joinConeLeg_edge, Edge.map_edge, joinConeLeg_edge, ← SSet.yonedaEquiv_comp, Category.assoc]
      rfl
    have hLeg (k : Fin 2) : (F.map (arrowEndpoint Y k)).edge =
        SSet.yonedaEquiv (joinConeLegMap j ≫ β ≫ arrowEndpoint Y k) := by
      rw [Edge.map_edge, joinConeLeg_edge, ← SSet.yonedaEquiv_comp, Category.assoc]
    have ha : ((simplicialJoinInl J Δ[0] ≫ cS).app _ j) = pt := by
      have h := congrArg SSet.yonedaEquiv (congrArg ((SSet.const j : (Δ[0] : SSet.{u + 1}) ⟶ J) ≫ ·) hbase)
      simp only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.comp_const] at h
      exact h
    let a : Edge pt (spaces.ofKan (discreteKan A)) := (joinConeLeg cS j).ofEq ha hapex
    let b := (arrowVertexEdge ((simplicialJoinInl J Δ[0] ≫ β).app _ j)).ofEq rfl
      (show (arrowEndpoint Y 1).app _ ((simplicialJoinInl J Δ[0] ≫ β).app _ j) = Δ.app _ pt from by
        change ((simplicialJoinInl J Δ[0] ≫ β) ≫ arrowEndpoint Y 1).app _ j = _
        rw [Category.assoc, hβt]
        exact congrArg (Δ.app _) ha)
    have hLegSq := (isSquareWithSides_uncurry_edge F).of_edge_eq
      (xa' := b) (xb' := joinConeLeg c j)
      (ac' := (a.map Δ).ofEq rfl heApex.symm) (bc' := r.ofEq hcApex.symm rfl)
      rfl (hLeg 0).symm
      (hTop.symm.trans (by rw [hLeg, hβt]; rfl))
      (by change r.edge = (arrowVertexEdge _).edge; rw [hF, arrowVertexEdge_edge_eq,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    refine ⟨homMk b, homMk a ≫ homMk e, ?_⟩
    have hFirst := hsq.homMk_comp_eq
    have hSecond := hLegSq.homMk_comp_eq
    rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
    have hSecond' := congrArg
      (fun k ↦ k ≫ eqToHom (congrArg HomotopyCategory.mk heApex)) hSecond
    simp only [homMk_transport, eqToHom_refl, Category.id_comp, Category.comp_id,
      Category.assoc, eqToHom_trans] at hSecond'
    change homMk (joinConeLeg c j) ≫ homMk (p.ofEq hcApex.symm rfl) ≫ homMk s =
      homMk b ≫ homMk (a.map Δ) ≫ homMk (e.map Δ)
    rw [homMk_transport]
    simp only [eqToHom_refl, Category.comp_id, Category.assoc]
    rw [hFirst]
    dsimp only [eY]
    rw [homMk_transport]
    simp only [eqToHom_refl, Category.comp_id]
    rw [← Category.assoc (homMk b), hSecond']
    simp only [Category.assoc]

/-! ### Exponentials by finite realizations -/

private theorem uncurry_projection_face {A X : SSet.{v}}
    (g : (Δ[1] : SSet.{v}) ⟶ (ihom A).obj X) (i : Fin 2) :
    lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry g =
      transposeMap g ≫ arrowEndpoint X i := by
  rw [arrowEndpoint_eq_evalAtVertex, comp_evalAtVertex, transposeMap, uncurry_curry,
    ← Category.assoc]
  congr 1

private def rightProjectionHomotopy {X S : SSet.{v}} {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) (s : S _⦋0⦌) :
    SSet.Homotopy (tensorRight (tensoringFunctor c) s) (SSet.const (f.app _ s)) where
  h := (lift (𝟙 X) (SSet.const s) ▷ Δ[1]) ≫ uncurry (rightProjectionNatTrans c)
  h₀ := by
    have h0 : SSet.ι₀ ≫ (lift (𝟙 X) (SSet.const s) ▷ (Δ[1] : SSet.{v})) =
        lift (𝟙 X) (SSet.const s) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
    rw [← Category.assoc, h0, Category.assoc]
    congr 1
    have he : lift (𝟙 (X ⊗ S)) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
        SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    rw [← he, uncurry_projection_face]
    exact rightProjectionArrow_source c
  h₁ := by
    have h1 : SSet.ι₁ ≫ (lift (𝟙 X) (SSet.const s) ▷ (Δ[1] : SSet.{v})) =
        lift (𝟙 X) (SSet.const s) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
    have htgt : SSet.ι₁ ≫ uncurry (rightProjectionNatTrans c) = snd X S ≫ f := by
      have he : lift (𝟙 (X ⊗ S)) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
          SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
      rw [← he, uncurry_projection_face]
      exact hc.rightProjectionArrow_target
    rw [← Category.assoc, h1, Category.assoc, htgt, lift_snd_assoc, SSet.const_comp]
    rfl
  rel := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, h⟩, _⟩
    exact h.elim

private theorem rightProjectionHomotopy_edge {X S : SSet.{v}} {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) (s : S _⦋0⦌) (x : X _⦋0⦌) :
    (Edge.ofSimplicialObjectHomotopy (rightProjectionHomotopy hc s).toSimplicialObjectHomotopy x).edge =
      (rightProjectionEdge hc x s).edge := by
  rw [edge_ofSimplicialObjectHomotopy_edge]
  change SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫
      (lift (𝟙 X) (SSet.const s) ▷ Δ[1]) ≫ uncurry (rightProjectionNatTrans c)) =
    SSet.yonedaEquiv (rightProjectionNatTrans c ≫ evalAtVertex (x, s) X)
  refine congrArg SSet.yonedaEquiv ?_
  rw [← Category.assoc]
  have hl : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫ (lift (𝟙 X) (SSet.const s) ▷ Δ[1]) =
      lift (SSet.const (x, s)) (𝟙 Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]; rfl
      · simp [SSet.comp_const]; rfl
    · simp
  rw [hl, ← comp_evalAtVertex]

private abbrev point : spaces.{u} _⦋0⦌ := spaces.ofKan onePointSpace.{u}

private def tensorProjection {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (K : spaces.{u} _⦋0⦌) (x : Y _⦋0⦌) :
    (mapHomotopyCategory (toposTensorRight q K)).obj (HomotopyCategory.mk x) ⟶
      HomotopyCategory.mk (q.inverseImage.app _ K) :=
  eqToHom (congrArg HomotopyCategory.mk
      (tensorRight_app_zero (tensoringFunctor_geometricMorphism q) K x)) ≫
    homMk (rightProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism q) x K)

private theorem const_vertex {Y : SSet.{v}} (m x : Y _⦋0⦌) :
    (SSet.const m : Y ⟶ Y).app (op ⦋0⦌) x = m := by
  have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.const x : (Δ[0] : SSet.{v}) ⟶ Y) m)
  simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h

private theorem tensorProjection_eq {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K : spaces.{u} _⦋0⦌)
    (x : Y _⦋0⦌) :
    let := q.sourceTopos.quasicategory_ambient
    (homotopyNatTransOfHomotopy (rightProjectionHomotopy
      (isTensoringCone_tensoringCone_geometricMorphism q) K)).app (HomotopyCategory.mk x) ≫
      eqToHom (congrArg HomotopyCategory.mk (const_vertex (q.inverseImage.app _ K) x)) =
        tensorProjection q K x := by
  let := q.sourceTopos.quasicategory_ambient
  dsimp only
  rw [homotopyNatTransOfHomotopy_app]
  exact eqToHom_homMk_eq_homMk_eqToHom
    (tensorRight_app_zero (tensoringFunctor_geometricMorphism q) K x)
    (const_vertex (q.inverseImage.app _ K) x)
    (rightProjectionHomotopy_edge (isTensoringCone_tensoringCone_geometricMorphism q) K x)

private theorem tensorProjection_naturality {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K : spaces.{u} _⦋0⦌) {x y : Y _⦋0⦌}
    (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    (mapHomotopyCategory (toposTensorRight q K)).map f ≫ tensorProjection q K y =
      tensorProjection q K x := by
  let := q.sourceTopos.quasicategory_ambient
  let m := q.inverseImage.app (op ⦋0⦌) K
  let ρ := homotopyNatTransOfHomotopy (rightProjectionHomotopy
    (isTensoringCone_tensoringCone_geometricMorphism q) K)
  obtain ⟨e₀, he₀⟩ := exists_edge_of_homotopyCategory_hom f
  let e : Edge x y := Edge.mk e₀.edge e₀.src_eq e₀.tgt_eq
  have heq : homMk e = f := he₀
  have he : (e.map (SSet.const m)).edge = (Edge.id m).edge := by
    change Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op m =
      Y.map (SimplexCategory.σ (0 : Fin 1)).op m
    have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      exact Subsingleton.elim (α := Fin 1) _ _
    rw [hσ]
  have hComm := eqToHom_homMk_eq_homMk_eqToHom (const_vertex m x) (const_vertex m y) he
  rw [HomotopyCategory.homMk_id, Category.comp_id] at hComm
  let P := mapHomotopyCategory (toposTensorRight q K)
  have h : P.map (homMk e) ≫ ρ.app (HomotopyCategory.mk y) =
      ρ.app (HomotopyCategory.mk x) ≫ homMk (e.map (SSet.const m)) := by
    rw [← mapHomotopyCategory_map_homMk]; exact ρ.naturality (homMk e)
  rw [← heq, ← tensorProjection_eq q K x, ← tensorProjection_eq q K y]
  change P.map (homMk e) ≫ ρ.app (HomotopyCategory.mk y) ≫ _ =
    ρ.app (HomotopyCategory.mk x) ≫ _
  rw [← Category.assoc, h, Category.assoc, hComm]

private theorem isIso_tensorProjection_of_isFinal {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K : spaces.{u} _⦋0⦌) {x : Y _⦋0⦌}
    (hx : IsFinal Y x) : IsIso (tensorProjection q K x) := by
  let := q.sourceTopos.quasicategory_ambient
  let hc := isTensoringCone_tensoringCone_geometricMorphism q
  have hprod : ∀ d : binaryProductShape.{u + 1} ⟶ Y,
      ∃ c' : simplicialLeftCone binaryProductShape.{u + 1} ⟶ Y,
        simplicialLeftConeDiagram.app binaryProductShape.{u + 1} ≫ c' = d ∧ IsLimitDiagram c' := by
    intro d
    obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      q.sourceTopos.admitsFiniteColimits_op binaryProductShape.{u + 1} d
    exact ⟨(simplicialOvercategoryVertexEquiv d c).val,
      (simplicialOvercategoryVertexEquiv d c).property,
      (isInfinityLimit_iff_isLimitDiagram d c).1 hc⟩
  let t := (tensoringFunctor_geometricMorphism q).app (op ⦋0⦌) (x, K)
  let M := q.inverseImage.app (op ⦋0⦌) K
  let l := homMk (leftProjectionEdge hc x K)
  let r := homMk (rightProjectionEdge hc x K)
  have hP := hc.isHoProduct_eval hprod x K
  obtain ⟨ht⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hx).isTerminal_homotopyCategory
  obtain ⟨k, hk⟩ := (hP M).2 (ht.from (HomotopyCategory.mk M), 𝟙 (HomotopyCategory.mk M))
  have hkr : k ≫ r = 𝟙 _ := congrArg Prod.snd hk
  have hrk : r ≫ k = 𝟙 (HomotopyCategory.mk t) := by
    apply (hP t).1
    refine Prod.ext (ht.hom_ext _ _) ?_
    change (r ≫ k) ≫ r = (𝟙 _) ≫ r
    rw [Category.assoc, hkr, Category.comp_id, Category.id_comp]
  have : IsIso r := ⟨⟨k, hrk, hkr⟩⟩
  change IsIso (eqToHom _ ≫ r)
  infer_instance

private theorem tensorAlpha_comp_tensorProjection {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K x : spaces.{u} _⦋0⦌) :
    (tensorAlpha q K).hom.app (HomotopyCategory.mk x) ≫
      tensorProjection q K (q.inverseImage.app _ x) =
      (mapHomotopyCategory q.inverseImage).map (tensorProjection idGeomSpaces K x) := by
  rw [tensorProjection, tensorProjection, ← Category.assoc, tensorAlpha_hom_app_eq,
    Category.assoc, tensorCompHomotopy_rightProjection, Functor.map_comp, eqToHom_map]

private theorem exists_lift_tensorProjection {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K : spaces.{u} _⦋0⦌)
    (x : Y _⦋0⦌) {w : Y.HomotopyCategory}
    (left : w ⟶ HomotopyCategory.mk x) (right : w ⟶ HomotopyCategory.mk (q.inverseImage.app _ K)) :
    ∃ k : w ⟶ (mapHomotopyCategory (toposTensorRight q K)).obj (HomotopyCategory.mk x),
      k ≫ tensorProjection q K x = right := by
  let := q.sourceTopos.quasicategory_ambient
  have hprod : ∀ d : binaryProductShape.{u + 1} ⟶ Y,
      ∃ c' : simplicialLeftCone binaryProductShape.{u + 1} ⟶ Y,
        simplicialLeftConeDiagram.app binaryProductShape.{u + 1} ≫ c' = d ∧ IsLimitDiagram c' := by
    intro d
    obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      q.sourceTopos.admitsFiniteColimits_op binaryProductShape.{u + 1} d
    exact ⟨(simplicialOvercategoryVertexEquiv d c).val,
      (simplicialOvercategoryVertexEquiv d c).property,
      (isInfinityLimit_iff_isLimitDiagram d c).1 hc⟩
  let hc := isTensoringCone_tensoringCone_geometricMorphism q
  revert left right
  induction w using HomotopyCategory.rec with
  | mk w =>
    intro left right
    obtain ⟨k, hk⟩ := (hc.isHoProduct_eval hprod x K w).2 (left, right)
    refine ⟨k ≫ eqToHom (congrArg HomotopyCategory.mk
        (tensorRight_app_zero (tensoringFunctor_geometricMorphism q) K x).symm), ?_⟩
    rw [tensorProjection, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg Prod.snd hk

private theorem pushPullTransform_natural_along_functors
    {C' D' C D : Type*} [Category C'] [Category D'] [Category C] [Category D]
    {q' : C' ⥤ D'} {q'L : D' ⥤ C'} {q : C ⥤ D} {qL : D ⥤ C}
    (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    {p'₁ p'₂ : C' ⥤ C} {p₁ p₂ : D' ⥤ D}
    (η₁ : q' ⋙ p₁ ⟶ p'₁ ⋙ q) (η₂ : q' ⋙ p₂ ⟶ p'₂ ⋙ q)
    (τ : p₁ ⟶ p₂) (τ' : p'₁ ⟶ p'₂)
    (h : η₁ ≫ Functor.whiskerRight τ' q = Functor.whiskerLeft q' τ ≫ η₂) :
    Functor.whiskerRight τ qL ≫ pushPullTransform adj adj' η₂ =
      pushPullTransform adj adj' η₁ ≫ Functor.whiskerLeft q'L τ' := by
  ext X
  apply (adj.homEquiv (p₁.obj X) (p'₂.obj (q'L.obj X))).injective
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.comp_obj]
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
    adj_homEquiv_pushPullTransform, adj_homEquiv_pushPullTransform]
  have hnat := τ.naturality (adj'.unit.app X)
  have hX := congrArg (fun α ↦ α.app (q'L.obj X)) h
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hnat hX ⊢
  rw [Category.assoc, hX, ← Category.assoc, ← hnat, Category.assoc]

private theorem pushPullTransform_paste_horizontal
    {C'' D'' C' D' C D : Type*}
    [Category C''] [Category D''] [Category C'] [Category D'] [Category C] [Category D]
    {q'' : C'' ⥤ D''} {q''L : D'' ⥤ C''} {q' : C' ⥤ D'} {q'L : D' ⥤ C'}
    {q : C ⥤ D} {qL : D ⥤ C}
    (adj : qL ⊣ q) (adj' : q'L ⊣ q') (adj'' : q''L ⊣ q'')
    {p'₁ : C'' ⥤ C'} {p'₂ : C' ⥤ C} {p₁ : D'' ⥤ D'} {p₂ : D' ⥤ D}
    (η₁ : q'' ⋙ p₁ ⟶ p'₁ ⋙ q') (η₂ : q' ⋙ p₂ ⟶ p'₂ ⋙ q) :
    pushPullTransform adj adj''
        ((Functor.associator q'' p₁ p₂).inv ≫ Functor.whiskerRight η₁ p₂ ≫
          (Functor.associator p'₁ q' p₂).hom ≫ Functor.whiskerLeft p'₁ η₂ ≫
          (Functor.associator p'₁ p'₂ q).inv) =
      (Functor.associator p₁ p₂ qL).hom ≫ Functor.whiskerLeft p₁ (pushPullTransform adj adj' η₂) ≫
        (Functor.associator p₁ q'L p'₂).inv ≫
        Functor.whiskerRight (pushPullTransform adj' adj'' η₁) p'₂ ≫
        (Functor.associator q''L p'₁ p'₂).hom := by
  let θ₁ := TwoSquare.mk q'' p'₁ p₁ q' η₁
  let θ₂ := TwoSquare.mk q' p'₂ p₂ q η₂
  let τ₁ := (mateEquiv adj'' adj').symm θ₁
  let τ₂ := (mateEquiv adj' adj).symm θ₂
  rw [pushPullTransform_eq_mateEquiv_symm, pushPullTransform_eq_mateEquiv_symm,
    pushPullTransform_eq_mateEquiv_symm]
  change (mateEquiv adj'' adj).symm (TwoSquare.vComp θ₁ θ₂) = TwoSquare.hComp τ₁ τ₂
  apply (mateEquiv adj'' adj).injective
  rw [Equiv.apply_symm_apply, mateEquiv_vcomp adj'' adj' adj]
  simp only [τ₁, τ₂, Equiv.apply_symm_apply]

private def leftProjectionHomotopy {X S : SSet.{v}} {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) (s : S _⦋0⦌) :
    SSet.Homotopy (tensorRight (tensoringFunctor c) s) (𝟙 X) where
  h := (lift (𝟙 X) (SSet.const s) ▷ Δ[1]) ≫ uncurry (leftProjectionNatTrans c)
  h₀ := by
    have h0 : SSet.ι₀ ≫ (lift (𝟙 X) (SSet.const s) ▷ (Δ[1] : SSet.{v})) =
        lift (𝟙 X) (SSet.const s) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
    rw [← Category.assoc, h0, Category.assoc]
    congr 1
    have he : lift (𝟙 (X ⊗ S)) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
        SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    rw [← he, uncurry_projection_face]
    exact leftProjectionArrow_source c
  h₁ := by
    have h1 : SSet.ι₁ ≫ (lift (𝟙 X) (SSet.const s) ▷ (Δ[1] : SSet.{v})) =
        lift (𝟙 X) (SSet.const s) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
    have htgt : SSet.ι₁ ≫ uncurry (leftProjectionNatTrans c) = fst X S := by
      have he : lift (𝟙 (X ⊗ S)) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
          SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
      rw [← he, uncurry_projection_face]
      exact hc.leftProjectionArrow_target
    rw [← Category.assoc, h1, Category.assoc, htgt, lift_fst]
    rfl
  rel := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, h⟩, _⟩
    exact h.elim

private theorem leftProjectionHomotopy_edge {X S : SSet.{v}} {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) (s : S _⦋0⦌) (x : X _⦋0⦌) :
    (Edge.ofSimplicialObjectHomotopy (leftProjectionHomotopy hc s).toSimplicialObjectHomotopy x).edge =
      (leftProjectionEdge hc x s).edge := by
  rw [edge_ofSimplicialObjectHomotopy_edge]
  change SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫
      (lift (𝟙 X) (SSet.const s) ▷ Δ[1]) ≫ uncurry (leftProjectionNatTrans c)) =
    SSet.yonedaEquiv (leftProjectionNatTrans c ≫ evalAtVertex (x, s) X)
  refine congrArg SSet.yonedaEquiv ?_
  rw [← Category.assoc]
  have hl : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫ (lift (𝟙 X) (SSet.const s) ▷ Δ[1]) =
      lift (SSet.const (x, s)) (𝟙 Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]; rfl
      · simp [SSet.comp_const]; rfl
    · simp
  rw [hl, ← comp_evalAtVertex]

private theorem isIso_leftProjectionEdge_of_isFinal {X S : SSet.{v}} [X.Quasicategory]
    (hprod : ∀ d : binaryProductShape.{v} ⟶ X,
      ∃ c' : simplicialLeftCone binaryProductShape.{v} ⟶ X,
        simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ c' = d ∧ IsLimitDiagram c')
    {f : S ⟶ X} {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) (x : X _⦋0⦌) {s : S _⦋0⦌}
    (hs : IsFinal X (f.app (op ⦋0⦌) s)) :
    IsIso (homMk (leftProjectionEdge hc x s)) := by
  have hP := hc.isHoProduct_eval hprod x s
  obtain ⟨ht⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hs).isTerminal_homotopyCategory
  obtain ⟨k, hk⟩ := (hP x).2 (𝟙 (HomotopyCategory.mk x), ht.from (HomotopyCategory.mk x))
  have hk₁ : k ≫ homMk (leftProjectionEdge hc x s) = 𝟙 _ := congrArg Prod.fst hk
  refine ⟨⟨k, ?_, hk₁⟩⟩
  apply (hP ((tensoringFunctor c).app (op ⦋0⦌) (x, s))).1
  refine Prod.ext ?_ (ht.hom_ext _ _)
  change (homMk (leftProjectionEdge hc x s) ≫ k) ≫ homMk (leftProjectionEdge hc x s) =
    𝟙 _ ≫ homMk (leftProjectionEdge hc x s)
  simp only [Category.assoc, hk₁, Category.comp_id, Category.id_comp]

private noncomputable def lambdaIso {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    mapHomotopyCategory (toposTensorRight q (spaces.ofKan onePointSpace.{u})) ≅
      𝟭 Y.HomotopyCategory := by
  let : Y.Quasicategory := q.sourceTopos.quasicategory_ambient
  let pt := spaces.ofKan onePointSpace.{u}
  let hcY := isTensoringCone_tensoringCone_geometricMorphism q
  have hFin : IsFinal Y (q.inverseImage.app (op ⦋0⦌) pt) :=
    q.leftExact.isFinal_image isFinal_onePointSpace
  have hprod : ∀ d : binaryProductShape.{u + 1} ⟶ Y,
      ∃ c' : simplicialLeftCone binaryProductShape.{u + 1} ⟶ Y,
        simplicialLeftConeDiagram.app binaryProductShape.{u + 1} ≫ c' = d ∧ IsLimitDiagram c' := by
    intro d
    obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      q.sourceTopos.admitsFiniteColimits_op binaryProductShape.{u + 1} d
    exact ⟨(simplicialOvercategoryVertexEquiv d c).val,
      (simplicialOvercategoryVertexEquiv d c).property,
      (isInfinityLimit_iff_isLimitDiagram d c).1 hc⟩
  haveI : IsIso (homotopyNatTransOfHomotopy (leftProjectionHomotopy hcY pt)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro y
    induction y using HomotopyCategory.rec with
    | mk y =>
      rw [homotopyNatTransOfHomotopy_app]
      have hEdge := leftProjectionHomotopy_edge hcY pt y
      have hSrc : (toposTensorRight q pt).app (op ⦋0⦌) y =
          (tensoringFunctor_geometricMorphism q).app (op ⦋0⦌) (y, pt) :=
        tensorRight_app_zero (tensoringFunctor_geometricMorphism q) pt y
      have hEq : Edge.ofSimplicialObjectHomotopy
          (leftProjectionHomotopy hcY pt).toSimplicialObjectHomotopy y =
          (leftProjectionEdge hcY y pt).ofEq hSrc.symm rfl := Edge.ext hEdge
      rw [hEq]
      have : ∀ {a a' b b' : Y _⦋0⦌} (ha : a = a') (hb : b = b') (e : Y.Edge a b),
          IsIso (homMk e) → IsIso (homMk (e.ofEq ha hb)) := by
        rintro a _ b _ rfl rfl e h; exact h
      exact this hSrc.symm rfl _ (isIso_leftProjectionEdge_of_isFinal hprod hcY y hFin)
  exact asIso (homotopyNatTransOfHomotopy (leftProjectionHomotopy hcY pt)) ≪≫
    eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id Y))

private theorem lambdaIso_hom_app_eq {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (y : Y _⦋0⦌) :
    have := q.sourceTopos.quasicategory_ambient
    (lambdaIso q).hom.app (HomotopyCategory.mk y) =
      eqToHom (congrArg HomotopyCategory.mk
          (tensorRight_app_zero (tensoringFunctor_geometricMorphism q)
            (spaces.ofKan onePointSpace.{u}) y)) ≫
        homMk (leftProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism q)
          y (spaces.ofKan onePointSpace.{u})) := by
  let : Y.Quasicategory := q.sourceTopos.quasicategory_ambient
  let pt := spaces.ofKan onePointSpace.{u}
  let hcY := isTensoringCone_tensoringCone_geometricMorphism q
  dsimp only [lambdaIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, asIso_hom]
  rw [eqToHom_app, eqToHom_refl, Category.comp_id, homotopyNatTransOfHomotopy_app]
  simpa only [eqToHom_refl, Category.comp_id] using
    eqToHom_homMk_eq_homMk_eqToHom
      (tensorRight_app_zero (tensoringFunctor_geometricMorphism q) pt y)
      rfl
      (leftProjectionHomotopy_edge hcY pt y)

private theorem tensorAlpha_pt_comp_lambdaIso_app {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (x : spaces.{u} _⦋0⦌) :
    (tensorAlpha q point.{u}).hom.app (HomotopyCategory.mk x) ≫
      (lambdaIso q).hom.app (HomotopyCategory.mk (q.inverseImage.app (op ⦋0⦌) x)) =
      (mapHomotopyCategory q.inverseImage).map
        ((lambdaIso idGeomSpaces.{u}).hom.app (HomotopyCategory.mk x)) := by
  let : Y.Quasicategory := q.sourceTopos.quasicategory_ambient
  rw [lambdaIso_hom_app_eq q, lambdaIso_hom_app_eq idGeomSpaces, Functor.map_comp,
    ← Category.assoc, tensorAlpha_hom_app_eq, Category.assoc, tensorCompHomotopy_leftProjection,
    eqToHom_map]

/-- Any edge `e : x₁ ⟶ x₂` in `X` induces a simplicial homotopy `tensorLeft t x₁ ⟹ tensorLeft t x₂`. -/
private def tensorLeftEdgeHomotopy {X : SSet.{u + 1}} (t : X ⊗ spaces.{u} ⟶ X)
    {x₁ x₂ : X _⦋0⦌} (e : X.Edge x₁ x₂) :
    SSet.Homotopy (tensorLeft t x₁) (tensorLeft t x₂) where
  h := lift (snd spaces.{u} Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) (fst spaces.{u} Δ[1]) ≫ t
  h₀ := by
    change SSet.ι₀ ≫ lift (snd spaces.{u} Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)
        (fst spaces.{u} Δ[1]) ≫ t = lift (SSet.const x₁) (𝟙 spaces.{u}) ≫ t
    rw [← Category.assoc]
    refine congrArg (· ≫ t) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp only [comp_lift, lift_fst]
      have h0 : SSet.ι₀ ≫ snd spaces.{u} (Δ[1] : SSet.{u + 1}) =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        simp [SSet.ι₀]
      rw [← Category.assoc, h0, SSet.const_comp]
      congr 1
      have hδ : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
          stdSimplex.δ (1 : Fin 2) := (stdSimplex.δ_one_eq_const).symm
      rw [← SSet.yonedaEquiv_const (X := X)
        ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)),
        ← SSet.const_comp, hδ, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact e.src_eq
    · simp [SSet.ι₀]
  h₁ := by
    change SSet.ι₁ ≫ lift (snd spaces.{u} Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)
        (fst spaces.{u} Δ[1]) ≫ t = lift (SSet.const x₂) (𝟙 spaces.{u}) ≫ t
    rw [← Category.assoc]
    refine congrArg (· ≫ t) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp only [comp_lift, lift_fst]
      have h1 : SSet.ι₁ ≫ snd spaces.{u} (Δ[1] : SSet.{u + 1}) =
          SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
        simp [SSet.ι₁]
      rw [← Category.assoc, h1, SSet.const_comp]
      congr 1
      have hδ : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
          stdSimplex.δ (0 : Fin 2) := (stdSimplex.δ_zero_eq_const).symm
      rw [← SSet.yonedaEquiv_const (X := X)
        ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)),
        ← SSet.const_comp, hδ, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact e.tgt_eq
    · simp [SSet.ι₁]
  rel := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, h⟩, _⟩
    exact h.elim

private theorem tensorLeftEdgeHomotopy_app {X : SSet.{u + 1}} [X.Quasicategory]
    (t : X ⊗ spaces.{u} ⟶ X) {x₁ x₂ : X _⦋0⦌} (e : X.Edge x₁ x₂) (K : spaces.{u} _⦋0⦌) :
    (homotopyNatTransOfHomotopy (tensorLeftEdgeHomotopy t e)).app (HomotopyCategory.mk K) ≫
        eqToHom (congrArg HomotopyCategory.mk
          ((tensorLeft_app_zero t x₂ K).trans (tensorRight_app_zero t K x₂).symm)) =
      eqToHom (congrArg HomotopyCategory.mk
          ((tensorLeft_app_zero t x₁ K).trans (tensorRight_app_zero t K x₁).symm)) ≫
        (mapHomotopyCategory (tensorRight t K)).map (homMk e) := by
  rw [homotopyNatTransOfHomotopy_app, mapHomotopyCategory_map_homMk]
  refine eqToHom_homMk_eq_homMk_eqToHom
    ((tensorLeft_app_zero t x₁ K).trans (tensorRight_app_zero t K x₁).symm)
    ((tensorLeft_app_zero t x₂ K).trans (tensorRight_app_zero t K x₂).symm) ?_
  rw [edge_ofSimplicialObjectHomotopy_edge]
  have hr : (e.map (tensorRight t K)).edge =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ tensorRight t K) := by
    rw [Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hr]
  refine congrArg SSet.yonedaEquiv ?_
  change lift (SSet.const K) (𝟙 Δ[1]) ≫
      (lift (snd spaces.{u} Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) (fst spaces.{u} Δ[1]) ≫ t) =
    SSet.yonedaEquiv.symm e.edge ≫ (lift (𝟙 X) (SSet.const K) ≫ t)
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ t) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.comp_const]

/-- Restricting `tensorCompHomotopy q` to a fixed first variable `x : spaces.{u} _⦋0⦌` yields a
simplicial homotopy `tensorLeft spacesTensor x ≫ Δ ≃ tensorLeft (⊗_Y) (Δ x)`. -/
private def tensorCompHomotopyAtLeft {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (x : spaces.{u} _⦋0⦌) :
    SSet.Homotopy (tensorLeft spacesTensor.{u} x ≫ q.inverseImage)
      (tensorLeft (tensoringFunctor_geometricMorphism q) (q.inverseImage.app (op ⦋0⦌) x)) where
  h := (lift (SSet.const x) (𝟙 spaces.{u}) ▷ Δ[1]) ≫ (tensorCompHomotopy q).h
  h₀ := by
    have h0 : SSet.ι₀ ≫ (lift (SSet.const x) (𝟙 spaces.{u}) ▷ (Δ[1] : SSet.{u + 1})) =
        lift (SSet.const x) (𝟙 spaces.{u}) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
    rw [← Category.assoc, h0, Category.assoc, (tensorCompHomotopy q).h₀]
    rfl
  h₁ := by
    have h1 : SSet.ι₁ ≫ (lift (SSet.const x) (𝟙 spaces.{u}) ▷ (Δ[1] : SSet.{u + 1})) =
        lift (SSet.const x) (𝟙 spaces.{u}) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
    rw [← Category.assoc, h1, Category.assoc, (tensorCompHomotopy q).h₁, ← Category.assoc]
    change (lift (SSet.const x) (𝟙 spaces.{u}) ≫ (q.inverseImage ⊗ₘ 𝟙 spaces.{u})) ≫
        tensoringFunctor_geometricMorphism q =
      lift (SSet.const (q.inverseImage.app (op ⦋0⦌) x)) (𝟙 spaces.{u}) ≫
        tensoringFunctor_geometricMorphism q
    refine congrArg (· ≫ tensoringFunctor_geometricMorphism q) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  rel := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, h⟩, _⟩
    exact h.elim

private theorem tensorCompHomotopyAtLeft_edge {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (x K : spaces.{u} _⦋0⦌) :
    (Edge.ofSimplicialObjectHomotopy
        (tensorCompHomotopyAtLeft q x).toSimplicialObjectHomotopy K).edge =
      (Edge.ofSimplicialObjectHomotopy
        (tensorCompHomotopy q).toSimplicialObjectHomotopy (x, K)).edge := by
  rw [edge_ofSimplicialObjectHomotopy_edge, edge_ofSimplicialObjectHomotopy_edge]
  change SSet.yonedaEquiv (lift (SSet.const K) (𝟙 Δ[1]) ≫
      (lift (SSet.const x) (𝟙 spaces.{u}) ▷ Δ[1]) ≫ (tensorCompHomotopy q).h) =
    SSet.yonedaEquiv (lift (SSet.const (x, K)) (𝟙 Δ[1]) ≫ (tensorCompHomotopy q).h)
  rw [← Category.assoc]
  refine congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ (tensorCompHomotopy q).h)) ?_
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]; rfl
    · simp [SSet.comp_const]; rfl
  · simp

/-- The cylinder of postcomposition, with its formula retained for comparison on constant
charts. -/
private def ihomHomotopy (J : SSet.{v}) {A B : SSet.{v}} {F G : A ⟶ B} (H : SSet.Homotopy F G) :
    SSet.Homotopy ((ihom J).map F) ((ihom J).map G) where
  h := curry (lift
      (lift (fst J (((ihom J).obj A) ⊗ Δ[1]))
        (snd J (((ihom J).obj A) ⊗ Δ[1]) ≫ fst ((ihom J).obj A) Δ[1]) ≫ (ihom.ev J).app A)
      (snd J (((ihom J).obj A) ⊗ Δ[1]) ≫ snd ((ihom J).obj A) Δ[1]) ≫ H.h)
  h₀ := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have h1 : (J ◁ SSet.ι₀) ≫
        lift (lift (fst J _) (snd J _ ≫ fst ((ihom J).obj A) Δ[1]) ≫ (ihom.ev J).app A)
          (snd J _ ≫ snd ((ihom J).obj A) Δ[1]) =
        (ihom.ev J).app A ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Category.assoc, Category.assoc]
        have h2 : (J ◁ SSet.ι₀) ≫ lift (fst J _) (snd J _ ≫ fst ((ihom J).obj A) Δ[1]) =
            𝟙 (J ⊗ (ihom J).obj A) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [SSet.ι₀]
        rw [← Category.assoc, h2, Category.id_comp]
        simp [SSet.ι₀]
      · simp [SSet.ι₀, SSet.comp_const]
    rw [← Category.assoc, h1, Category.assoc, H.h₀]
    change (ihom.ev J).app A ≫ F = uncurry ((ihom J).map F)
    rw [uncurry_eq, ihom.ev_naturality]
  h₁ := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have h1 : (J ◁ SSet.ι₁) ≫
        lift (lift (fst J _) (snd J _ ≫ fst ((ihom J).obj A) Δ[1]) ≫ (ihom.ev J).app A)
          (snd J _ ≫ snd ((ihom J).obj A) Δ[1]) =
        (ihom.ev J).app A ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Category.assoc, Category.assoc]
        have h2 : (J ◁ SSet.ι₁) ≫ lift (fst J _) (snd J _ ≫ fst ((ihom J).obj A) Δ[1]) =
            𝟙 (J ⊗ (ihom J).obj A) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [SSet.ι₁]
        rw [← Category.assoc, h2, Category.id_comp]
        simp [SSet.ι₁]
      · simp [SSet.ι₁, SSet.comp_const]
    rw [← Category.assoc, h1, Category.assoc, H.h₁]
    change (ihom.ev J).app A ≫ G = uncurry ((ihom J).map G)
    rw [uncurry_eq, ihom.ev_naturality]
  rel := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, h⟩, _⟩
    exact h.elim

set_option maxHeartbeats 600000 in
/-- Postcomposition of the cylinder commutes with the diagonal on homotopy categories. -/
private theorem ihomHomotopy_leftSquare (J : SSet.{v}) {A B : SSet.{v}} [B.Quasicategory]
    {F G : A ⟶ B} (H : SSet.Homotopy F G) :
    let : ((ihom J).obj B).Quasicategory := functorSimplicialSet_quasicategory J B
    (leftSquareIso J F).hom ≫
        Functor.whiskerRight (homotopyNatTransOfHomotopy H) (mapHomotopyCategory (diagonalFunctor J B)) =
      Functor.whiskerLeft (mapHomotopyCategory (diagonalFunctor J A))
        (homotopyNatTransOfHomotopy (ihomHomotopy J H)) ≫ (leftSquareIso J G).hom := by
  let : ((ihom J).obj B).Quasicategory := functorSimplicialSet_quasicategory J B
  ext a
  induction a using HomotopyCategory.rec with
  | mk a =>
    dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.comp_obj, leftSquareIso, eqToIso.hom]
    dsimp only [mapHomotopyCategory_obj_mk]
    rw [eqToHom_app, eqToHom_app, homotopyNatTransOfHomotopy_app, homotopyNatTransOfHomotopy_app,
      mapHomotopyCategory_map_homMk]
    have hF : ((ihom J).map F).app (op ⦋0⦌) ((diagonalFunctor J A).app (op ⦋0⦌) a) =
        (diagonalFunctor J B).app (op ⦋0⦌) (F.app (op ⦋0⦌) a) :=
      congrArg (fun m ↦ m.app (op ⦋0⦌) a) (diagonalFunctor_naturality J F)
    have hG : ((ihom J).map G).app (op ⦋0⦌) ((diagonalFunctor J A).app (op ⦋0⦌) a) =
        (diagonalFunctor J B).app (op ⦋0⦌) (G.app (op ⦋0⦌) a) :=
      congrArg (fun m ↦ m.app (op ⦋0⦌) a) (diagonalFunctor_naturality J G)
    symm
    refine eqToHom_homMk_eq_homMk_eqToHom hF hG ?_
    rw [Edge.map_edge, edge_ofSimplicialObjectHomotopy_edge, edge_ofSimplicialObjectHomotopy_edge]
    have hL : ((diagonalFunctor J B).app (op ⦋1⦌))
        (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ H.h)) =
        SSet.yonedaEquiv ((lift (SSet.const a) (𝟙 Δ[1]) ≫ H.h) ≫ diagonalFunctor J B) :=
      (SSet.yonedaEquiv_comp _ _).symm
    rw [hL]
    refine congrArg SSet.yonedaEquiv ?_
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left]
    change (J ◁ lift (SSet.const ((diagonalFunctor J A).app (op ⦋0⦌) a)) (𝟙 Δ[1])) ≫
        uncurry (ihomHomotopy J H).h =
      (J ◁ (lift (SSet.const a) (𝟙 Δ[1]) ≫ H.h)) ≫ uncurry (diagonalFunctor J B)
    dsimp only [ihomHomotopy]
    rw [uncurry_curry]
    have hDiagB : uncurry (diagonalFunctor J B) = snd J B := uncurry_curry _
    rw [hDiagB, whiskerLeft_snd, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ H.h) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, Category.assoc]
      have h1 : (J ◁ lift (SSet.const ((diagonalFunctor J A).app (op ⦋0⦌) a)) (𝟙 Δ[1])) ≫
          lift (fst J _) (snd J _ ≫ fst ((ihom J).obj A) Δ[1]) =
          (J ◁ SSet.const ((diagonalFunctor J A).app (op ⦋0⦌) a)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.comp_const]
      rw [← Category.assoc, h1, ← uncurry_eq]
      have h2 : SSet.const ((diagonalFunctor J A).app (op ⦋0⦌) a) =
          (SSet.const a : (Δ[1] : SSet.{v}) ⟶ A) ≫ diagonalFunctor J A :=
        (SSet.const_comp _ _).symm
      rw [h2, uncurry_natural_left]
      have hDiagA : uncurry (diagonalFunctor J A) = snd J A := uncurry_curry _
      rw [hDiagA]
      simp [SSet.comp_const]
    · simp only [Category.assoc, whiskerLeft_snd_assoc, Functor.id_obj, lift_snd, Category.comp_id]


set_option maxHeartbeats 1000000 in
private theorem isIso_expMate_of_constPoint_colimit {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (J : SSet.{u + 1}) [J.Finite] [FunctorToTypes.Small.{u} J]
    {A : spaces.{u} _⦋0⦌}
    (cA : simplicialRightCone J ⟶ spaces.{u})
    (hcA_base : simplicialRightConeDiagram.app J ≫ cA = SSet.const (spaces.ofKan onePointSpace.{u}))
    (hcA : IsColimitDiagram cA)
    (hcA_apex : colimitConeApex cA = A) :
    IsIso (expMate q A) := by
  let : Y.Quasicategory := q.sourceTopos.quasicategory_ambient
  let S := spaces.{u}
  let Δ := q.inverseImage
  let pt := spaces.ofKan onePointSpace.{u}
  let : ((ihom J).obj S).Quasicategory := functorSimplicialSet_quasicategory J S
  let : ((ihom J).obj Y).Quasicategory := functorSimplicialSet_quasicategory J Y
  obtain ⟨sS, hsS⟩ := exists_colimitDiagramSection_of_colimits (K := J) (X := S)
    (fun d ↦ isInfinityTopos_spaces.admitsSmallColimits d)
  let colimS : ((ihom J).obj S) ⟶ S := colimitFunctorFromSection sS
  have hColimS : IsQuasicategoryLeftAdjoint colimS (diagonalFunctor J S) :=
    colimitFunctorFromSection_isQuasicategoryLeftAdjoint J isInfinityTopos_spaces.admitsSmallColimits
      sS hsS
  let adjColimS : mapHomotopyCategory colimS ⊣ mapHomotopyCategory (diagonalFunctor J S) :=
    hColimS.nonempty_adjunction.some
  obtain ⟨colimY, hColimY⟩ := exists_leftAdjoint_diagonalFunctor J q.sourceTopos.admitsSmallColimits
  let adjColimY : mapHomotopyCategory colimY ⊣ mapHomotopyCategory (diagonalFunctor J Y) :=
    hColimY.nonempty_adjunction.some
  obtain ⟨RS, RY, adjDiagS, adjDiagY, hIsoDiagMate⟩ := exists_finiteDiagonalAdjunctions_with_isIso_mate q J
  -- The pasted square uses preservation of colimits and the finite diagonal mate.
  let α₁ : mapHomotopyCategory Δ ⋙ mapHomotopyCategory (diagonalFunctor J Y) ⟶
      mapHomotopyCategory (diagonalFunctor J S) ⋙ mapHomotopyCategory ((ihom J).map Δ) :=
    (leftSquareIso J Δ).inv
  let α₂ : mapHomotopyCategory ((ihom J).map Δ) ⋙ mapHomotopyCategory colimY ⟶
      mapHomotopyCategory colimS ⋙ mapHomotopyCategory Δ :=
    pushPullTransform adjColimY adjColimS (leftSquareIso J Δ).hom
  have hIsoα₂ : IsIso α₂ := by
    have hPres : PreservesColimitsOfShape J Δ := fun c hc ↦ q.adjunction.isColimitDiagram_comp c hc
    exact (isLeftAdjointable_iff_isIso_pushPullTransform adjColimY adjColimS
      (leftSquareIso J Δ)).1
      ((isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape
        (fun d ↦ isInfinityTopos_spaces.admitsSmallColimits d)
        (fun d ↦ q.sourceTopos.admitsSmallColimits d) Δ).2 hPres)
  let γ : mapHomotopyCategory Δ ⋙
        (mapHomotopyCategory (diagonalFunctor J Y) ⋙ mapHomotopyCategory colimY) ⟶
      (mapHomotopyCategory (diagonalFunctor J S) ⋙ mapHomotopyCategory colimS) ⋙
        mapHomotopyCategory Δ :=
    (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight α₁ (mapHomotopyCategory colimY) ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (mapHomotopyCategory (diagonalFunctor J S)) α₂ ≫
      (Functor.associator _ _ _).inv
  have hIsoGammaMate : IsIso (rightMate (adjDiagS.comp adjColimS) (adjDiagY.comp adjColimY) γ) := by
    rw [rightMate_comp, rightMate_pushPullTransform]
    infer_instance
  -- Realize the indexing shape as the colimit of the constant point diagram.
  let dPt : ((ihom J).obj S) _⦋0⦌ := (diagonalFunctor J S).app (op ⦋0⦌) pt
  have heA : Nonempty ((mapHomotopyCategory colimS).obj
      ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt)) ≅
      HomotopyCategory.mk A) := by
    obtain ⟨hBase0, hCol0, hApex0⟩ := colimitFunctorFromSection_vertex (K := J) (C := S) hsS dPt
    let c₀ := functorSimplicialSetVertexEquiv (simplicialJoin J Δ[0]) S
      (sS.app (op ⦋0⦌) dPt).val
    have hBaseEq : simplicialRightConeDiagram.app J ≫ c₀ = simplicialRightConeDiagram.app J ≫ cA := by
      rw [hcA_base]
      exact hBase0.trans (diagonalFunctor_vertex J S pt)
    obtain ⟨i⟩ := hCol0.nonempty_apex_iso hcA (hBaseEq ▸ AreHomotopic.refl _)
    exact ⟨eqToIso (congrArg HomotopyCategory.mk hApex0) ≪≫ i ≪≫
      eqToIso (congrArg HomotopyCategory.mk hcA_apex)⟩
  obtain ⟨eA⟩ := heA
  -- Tensoring in the second variable preserves this colimit for each first variable.
  let mkBeta (X : SSet.{u + 1}) (p : GeometricMorphism.{u, u + 1} X spaces.{u})
      (colimX : ((ihom J).obj X) ⟶ X)
      (adjColimX :
        have := p.sourceTopos.quasicategory_ambient
        have := functorSimplicialSet_quasicategory J X
        mapHomotopyCategory colimX ⊣ mapHomotopyCategory (diagonalFunctor J X)) :
      have := p.sourceTopos.quasicategory_ambient
      have := functorSimplicialSet_quasicategory J X
      mapHomotopyCategory (diagonalFunctor J X) ⋙ mapHomotopyCategory colimX ≅
        mapHomotopyCategory (toposTensorRight p A) := by
    let : X.Quasicategory := p.sourceTopos.quasicategory_ambient
    let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
    let tX := tensoringFunctor_geometricMorphism p
    let hcX := isTensoringCone_tensoringCone_geometricMorphism p
    let Lx (x : X _⦋0⦌) : S ⟶ X := tensorLeft tX x
    have hIsoPhi (x : X _⦋0⦌) :
        IsIso (pushPullTransform adjColimX adjColimS (leftSquareIso J (Lx x)).hom) := by
      have hPres : PreservesColimitsOfShape J (Lx x) := fun c hc ↦
        preservesSmallColimits_tensorLeft_geometricMorphism p hcX x c hc
      exact (isLeftAdjointable_iff_isIso_pushPullTransform adjColimX adjColimS
        (leftSquareIso J (Lx x))).1
        ((isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape
          (fun d ↦ isInfinityTopos_spaces.admitsSmallColimits d)
          (fun d ↦ p.sourceTopos.admitsSmallColimits d) (Lx x)).2 hPres)
    let βApp (x : X _⦋0⦌) :
        (mapHomotopyCategory (diagonalFunctor J X) ⋙ mapHomotopyCategory colimX).obj
            (HomotopyCategory.mk x) ≅
          (mapHomotopyCategory (toposTensorRight p A)).obj (HomotopyCategory.mk x) :=
      (mapHomotopyCategory colimX).mapIso
          ((mapHomotopyCategory (diagonalFunctor J X)).mapIso
            (((lambdaIso p).symm.app (HomotopyCategory.mk x)) ≪≫
              eqToIso (congrArg HomotopyCategory.mk
                ((tensorRight_app_zero tX pt x).trans (tensorLeft_app_zero tX x pt).symm)))) ≪≫
        (mapHomotopyCategory colimX).mapIso
          ((leftSquareIso J (Lx x)).symm.app (HomotopyCategory.mk pt)) ≪≫
        (@asIso _ _ _ _ _ (hIsoPhi x)).app
          ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt)) ≪≫
        (mapHomotopyCategory (Lx x)).mapIso eA ≪≫
        eqToIso (congrArg HomotopyCategory.mk
          ((tensorLeft_app_zero tX x A).trans (tensorRight_app_zero tX A x).symm))
    refine NatIso.ofComponents (HomotopyCategory.rec βApp) (fun {x₁ x₂} f ↦ ?_)
    induction x₁ using HomotopyCategory.rec with
    | mk x₁ =>
      induction x₂ using HomotopyCategory.rec with
      | mk x₂ =>
        obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom f
        let e' : X.Edge x₁ x₂ := Edge.mk e.edge e.src_eq e.tgt_eq
        have he' : homMk e' = f := he
        rw [← he']
        let τ := homotopyNatTransOfHomotopy (tensorLeftEdgeHomotopy tX e')
        let τJ := homotopyNatTransOfHomotopy (ihomHomotopy J (tensorLeftEdgeHomotopy tX e'))
        have hPP := pushPullTransform_natural_along_functors adjColimX adjColimS
          (leftSquareIso J (Lx x₁)).hom (leftSquareIso J (Lx x₂)).hom τJ τ
          (ihomHomotopy_leftSquare J (tensorLeftEdgeHomotopy tX e'))
        have hPPPt := congrArg (fun α ↦ α.app
          ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt))) hPP
        have hLeftPt := tensorLeftEdgeHomotopy_app tX e' pt
        have hLeftA := tensorLeftEdgeHomotopy_app tX e' A
        have hLamNat := (lambdaIso p).inv.naturality (homMk e')
        have hTauNat := τ.naturality eA.hom
        have hSqPt := congrArg (fun α ↦ α.app (HomotopyCategory.mk pt))
          (ihomHomotopy_leftSquare J (tensorLeftEdgeHomotopy tX e'))
        dsimp only [βApp, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, HomotopyCategory.rec_mk,
          NatTrans.comp_app, Functor.comp_obj, Functor.comp_map, Functor.id_map, Functor.whiskerRight_app,
          Functor.whiskerLeft_app, eqToIso.hom] at hPPPt hLamNat hTauNat hSqPt ⊢
        simp only [Category.assoc]
        have hLeftPtInv : (mapHomotopyCategory (tensorRight tX pt)).map (homMk e') ≫
            eqToHom (congrArg HomotopyCategory.mk
              ((tensorRight_app_zero tX pt x₂).trans (tensorLeft_app_zero tX x₂ pt).symm)) =
            eqToHom (congrArg HomotopyCategory.mk
              ((tensorRight_app_zero tX pt x₁).trans (tensorLeft_app_zero tX x₁ pt).symm)) ≫
              τ.app (HomotopyCategory.mk pt) := by
          apply (cancel_mono (eqToHom (congrArg HomotopyCategory.mk
            ((tensorLeft_app_zero tX x₂ pt).trans (tensorRight_app_zero tX pt x₂).symm)))).1
          rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
            Category.assoc, hLeftPt, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have hStep1 : (mapHomotopyCategory (diagonalFunctor J X)).map (homMk e') ≫
            (mapHomotopyCategory (diagonalFunctor J X)).map
              ((lambdaIso p).inv.app (HomotopyCategory.mk x₂) ≫
                eqToHom (congrArg HomotopyCategory.mk
                  ((tensorRight_app_zero tX pt x₂).trans (tensorLeft_app_zero tX x₂ pt).symm))) ≫
            (leftSquareIso J (Lx x₂)).inv.app (HomotopyCategory.mk pt) =
            (mapHomotopyCategory (diagonalFunctor J X)).map
              ((lambdaIso p).inv.app (HomotopyCategory.mk x₁) ≫
                eqToHom (congrArg HomotopyCategory.mk
                  ((tensorRight_app_zero tX pt x₁).trans (tensorLeft_app_zero tX x₁ pt).symm))) ≫
            (leftSquareIso J (Lx x₁)).inv.app (HomotopyCategory.mk pt) ≫
            τJ.app ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt)) := by
          rw [← Category.assoc, ← (mapHomotopyCategory (diagonalFunctor J X)).map_comp,
            ← Category.assoc, hLamNat, Category.assoc, hLeftPtInv]
          simp only [Functor.map_comp, Category.assoc]
          have hinv : (mapHomotopyCategory (diagonalFunctor J X)).map (τ.app (HomotopyCategory.mk pt)) ≫
              (leftSquareIso J (Lx x₂)).inv.app (HomotopyCategory.mk pt) =
              (leftSquareIso J (Lx x₁)).inv.app (HomotopyCategory.mk pt) ≫
              τJ.app ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt)) := by
            apply (cancel_mono ((leftSquareIso J (Lx x₂)).hom.app (HomotopyCategory.mk pt))).1
            have hSqPt' : (leftSquareIso J (Lx x₁)).hom.app (HomotopyCategory.mk pt) ≫
                (mapHomotopyCategory (diagonalFunctor J X)).map (τ.app (HomotopyCategory.mk pt)) =
                τJ.app ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt)) ≫
                  (leftSquareIso J (Lx x₂)).hom.app (HomotopyCategory.mk pt) := hSqPt
            have h := congrArg (fun m ↦
              (leftSquareIso J (Lx x₁)).inv.app (HomotopyCategory.mk pt) ≫ m) hSqPt'
            rw [Iso.inv_hom_id_app_assoc] at h
            calc
              ((mapHomotopyCategory (diagonalFunctor J X)).map (τ.app (HomotopyCategory.mk pt)) ≫
                  (leftSquareIso J (Lx x₂)).inv.app (HomotopyCategory.mk pt)) ≫
                  (leftSquareIso J (Lx x₂)).hom.app (HomotopyCategory.mk pt) =
                  (mapHomotopyCategory (diagonalFunctor J X)).map (τ.app (HomotopyCategory.mk pt)) := by
                rw [Category.assoc, Iso.inv_hom_id_app]
                exact Category.comp_id _
              _ = _ := by simpa only [Category.assoc] using h
          erw [hinv]
        calc
          (mapHomotopyCategory colimX).map ((mapHomotopyCategory (diagonalFunctor J X)).map (homMk e')) ≫
              (mapHomotopyCategory colimX).map
                ((mapHomotopyCategory (diagonalFunctor J X)).map
                  ((lambdaIso p).inv.app (HomotopyCategory.mk x₂) ≫
                    eqToHom (congrArg HomotopyCategory.mk
                      ((tensorRight_app_zero tX pt x₂).trans (tensorLeft_app_zero tX x₂ pt).symm)))) ≫
              (mapHomotopyCategory colimX).map
                ((leftSquareIso J (Lx x₂)).inv.app (HomotopyCategory.mk pt)) ≫
              (pushPullTransform adjColimX adjColimS (leftSquareIso J (Lx x₂)).hom).app
                ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt)) ≫
              (mapHomotopyCategory (Lx x₂)).map eA.hom ≫
              eqToHom (congrArg HomotopyCategory.mk
                ((tensorLeft_app_zero tX x₂ A).trans (tensorRight_app_zero tX A x₂).symm))
            = (mapHomotopyCategory colimX).map
                ((mapHomotopyCategory (diagonalFunctor J X)).map (homMk e') ≫
                  (mapHomotopyCategory (diagonalFunctor J X)).map
                    ((lambdaIso p).inv.app (HomotopyCategory.mk x₂) ≫
                      eqToHom (congrArg HomotopyCategory.mk
                        ((tensorRight_app_zero tX pt x₂).trans (tensorLeft_app_zero tX x₂ pt).symm))) ≫
                  (leftSquareIso J (Lx x₂)).inv.app (HomotopyCategory.mk pt)) ≫
              (pushPullTransform adjColimX adjColimS (leftSquareIso J (Lx x₂)).hom).app
                ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt)) ≫
              (mapHomotopyCategory (Lx x₂)).map eA.hom ≫
              eqToHom (congrArg HomotopyCategory.mk
                ((tensorLeft_app_zero tX x₂ A).trans (tensorRight_app_zero tX A x₂).symm)) := by
              simp only [Functor.map_comp, Category.assoc]
          _ = (mapHomotopyCategory colimX).map
                ((mapHomotopyCategory (diagonalFunctor J X)).map
                  ((lambdaIso p).inv.app (HomotopyCategory.mk x₁) ≫
                    eqToHom (congrArg HomotopyCategory.mk
                      ((tensorRight_app_zero tX pt x₁).trans (tensorLeft_app_zero tX x₁ pt).symm)))) ≫
              (mapHomotopyCategory colimX).map
                ((leftSquareIso J (Lx x₁)).inv.app (HomotopyCategory.mk pt)) ≫
              ((mapHomotopyCategory colimX).map
                (τJ.app ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt))) ≫
              (pushPullTransform adjColimX adjColimS (leftSquareIso J (Lx x₂)).hom).app
                ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt))) ≫
              (mapHomotopyCategory (Lx x₂)).map eA.hom ≫
              eqToHom (congrArg HomotopyCategory.mk
                ((tensorLeft_app_zero tX x₂ A).trans (tensorRight_app_zero tX A x₂).symm)) := by
              rw [hStep1]; simp only [Functor.map_comp, Category.assoc]
          _ = (mapHomotopyCategory colimX).map
                ((mapHomotopyCategory (diagonalFunctor J X)).map
                  ((lambdaIso p).inv.app (HomotopyCategory.mk x₁) ≫
                    eqToHom (congrArg HomotopyCategory.mk
                      ((tensorRight_app_zero tX pt x₁).trans (tensorLeft_app_zero tX x₁ pt).symm)))) ≫
              (mapHomotopyCategory colimX).map
                ((leftSquareIso J (Lx x₁)).inv.app (HomotopyCategory.mk pt)) ≫
              (pushPullTransform adjColimX adjColimS (leftSquareIso J (Lx x₁)).hom).app
                ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt)) ≫
              ((τ.app ((mapHomotopyCategory colimS).obj
                  ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt))) ≫
                (mapHomotopyCategory (Lx x₂)).map eA.hom) ≫
              eqToHom (congrArg HomotopyCategory.mk
                ((tensorLeft_app_zero tX x₂ A).trans (tensorRight_app_zero tX A x₂).symm))) := by
              rw [hPPPt]; simp only [Category.assoc]
          _ = (mapHomotopyCategory colimX).map
                ((mapHomotopyCategory (diagonalFunctor J X)).map
                  ((lambdaIso p).inv.app (HomotopyCategory.mk x₁) ≫
                    eqToHom (congrArg HomotopyCategory.mk
                      ((tensorRight_app_zero tX pt x₁).trans (tensorLeft_app_zero tX x₁ pt).symm)))) ≫
              (mapHomotopyCategory colimX).map
                ((leftSquareIso J (Lx x₁)).inv.app (HomotopyCategory.mk pt)) ≫
              (pushPullTransform adjColimX adjColimS (leftSquareIso J (Lx x₁)).hom).app
                ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt)) ≫
              (mapHomotopyCategory (Lx x₁)).map eA.hom ≫
              (τ.app (HomotopyCategory.mk A) ≫
              eqToHom (congrArg HomotopyCategory.mk
                ((tensorLeft_app_zero tX x₂ A).trans (tensorRight_app_zero tX A x₂).symm))) := by
              rw [← hTauNat]; simp only [Category.assoc, Lx]
          _ = _ := by
              erw [hLeftA]
  let βS : mapHomotopyCategory (diagonalFunctor J S) ⋙ mapHomotopyCategory colimS ≅
      mapHomotopyCategory (spacesTensorRight A) :=
    mkBeta S idGeomSpaces.{u} colimS adjColimS
  let βY : mapHomotopyCategory (diagonalFunctor J Y) ⋙ mapHomotopyCategory colimY ≅
      mapHomotopyCategory (toposTensorRight q A) :=
    mkBeta Y q colimY adjColimY
  -- The pasted square transports to the canonical product comparison.
  have hCoh : Functor.whiskerLeft (mapHomotopyCategory Δ) βY.symm.hom ≫ γ ≫
      Functor.whiskerRight βS.symm.inv (mapHomotopyCategory Δ) = (tensorAlpha q A).inv := by
    have hEq : γ ≫ Functor.whiskerRight βS.hom (mapHomotopyCategory Δ) ≫ (tensorAlpha q A).hom =
        Functor.whiskerLeft (mapHomotopyCategory Δ) βY.hom := by
      ext x
      induction x using HomotopyCategory.rec with
      | mk x =>
        let yx := Δ.app (op ⦋0⦌) x
        let LxS : S ⟶ S := tensorLeft spacesTensor.{u} x
        let LxY : S ⟶ Y := tensorLeft (tensoringFunctor_geometricMorphism q) yx
        let Hx := tensorCompHomotopyAtLeft q x
        let σ : mapHomotopyCategory LxS ⋙ mapHomotopyCategory Δ ⟶ mapHomotopyCategory LxY :=
          eqToHom (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)).symm ≫
            homotopyNatTransOfHomotopy Hx
        let σJ : mapHomotopyCategory ((ihom J).map LxS) ⋙ mapHomotopyCategory ((ihom J).map Δ) ⟶
            mapHomotopyCategory ((ihom J).map LxY) :=
          eqToHom (congrArg Cat.Hom.toFunctor
              ((SSet.hoFunctor.map_comp ((ihom J).map LxS) ((ihom J).map Δ)).symm.trans
                (congrArg SSet.hoFunctor.map ((ihom J).map_comp LxS Δ).symm))) ≫
            homotopyNatTransOfHomotopy (ihomHomotopy J Hx)
        -- The homotopy `σ` intertwines the diagonal squares for the tensor functors.
        have hCompSq : (Functor.associator _ _ _).inv ≫
            Functor.whiskerRight (leftSquareIso J LxS).hom (mapHomotopyCategory ((ihom J).map Δ)) ≫
            (Functor.associator _ _ _).hom ≫
            Functor.whiskerLeft (mapHomotopyCategory LxS) (leftSquareIso J Δ).hom ≫
            (Functor.associator _ _ _).inv ≫
            Functor.whiskerRight σ (mapHomotopyCategory (diagonalFunctor J Y)) =
            Functor.whiskerLeft (mapHomotopyCategory (diagonalFunctor J S)) σJ ≫
              (leftSquareIso J LxY).hom := by
          have hIH := ihomHomotopy_leftSquare J Hx
          ext z
          induction z using HomotopyCategory.rec with
          | mk z =>
            have hIH_z := congrArg (fun α ↦ α.app (HomotopyCategory.mk z)) hIH
            have hσz : σ.app (HomotopyCategory.mk z) =
                (homotopyNatTransOfHomotopy Hx).app (HomotopyCategory.mk z) := by
              dsimp only [σ, NatTrans.comp_app]
              rw [eqToHom_app, eqToHom_refl]
              exact Category.id_comp _
            have hσJz : σJ.app ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk z)) =
                (homotopyNatTransOfHomotopy (ihomHomotopy J Hx)).app
                  ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk z)) := by
              dsimp only [σJ, NatTrans.comp_app]
              rw [eqToHom_app, eqToHom_refl]
              exact Category.id_comp _
            dsimp only [leftSquareIso, NatTrans.comp_app, Functor.whiskerRight_app,
              Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
              eqToIso.hom, Functor.comp_obj, Functor.comp_map] at hIH_z ⊢
            simp only [Category.id_comp, eqToHom_app, eqToHom_map,
              eqToHom_trans_assoc] at hIH_z ⊢
            rw [hσz, hσJz]
            exact hIH_z
        have hPPNat := pushPullTransform_natural_along_functors adjColimY adjColimS
          ((Functor.associator _ _ _).inv ≫
            Functor.whiskerRight (leftSquareIso J LxS).hom (mapHomotopyCategory ((ihom J).map Δ)) ≫
            (Functor.associator _ _ _).hom ≫
            Functor.whiskerLeft (mapHomotopyCategory LxS) (leftSquareIso J Δ).hom ≫
            (Functor.associator _ _ _).inv)
          (leftSquareIso J LxY).hom σJ σ (by simpa only [Category.assoc] using hCompSq)
        rw [pushPullTransform_paste_horizontal adjColimY adjColimS adjColimS
          (leftSquareIso J LxS).hom (leftSquareIso J Δ).hom] at hPPNat
        have hPP_pt := congrArg (fun α ↦ α.app
          ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt))) hPPNat
        -- Evaluation of this homotopy gives the product comparison.
        have hSigmaAt (K : S _⦋0⦌) :
            eqToHom (congrArg HomotopyCategory.mk
                (congrArg (Δ.app (op ⦋0⦌))
                  ((tensorRight_app_zero spacesTensor.{u} K x).trans
                    (tensorLeft_app_zero spacesTensor.{u} x K).symm))) ≫
              σ.app (HomotopyCategory.mk K) ≫
              eqToHom (congrArg HomotopyCategory.mk
                ((tensorLeft_app_zero (tensoringFunctor_geometricMorphism q) yx K).trans
                  (tensorRight_app_zero (tensoringFunctor_geometricMorphism q) K yx).symm)) =
              (tensorAlpha q K).hom.app (HomotopyCategory.mk x) := by
          dsimp only [σ, NatTrans.comp_app]
          rw [eqToHom_app, eqToHom_refl, Category.id_comp, homotopyNatTransOfHomotopy_app]
          have hA := tensorAlpha_hom_app_eq q K x
          apply (cancel_mono (eqToHom (congrArg HomotopyCategory.mk
            (tensorRight_app_zero (tensoringFunctor_geometricMorphism q) K yx)))).1
          rw [hA, Category.assoc, Category.assoc, eqToHom_trans]
          have hEq := eqToHom_homMk_eq_homMk_eqToHom
            (congrArg (Δ.app (op ⦋0⦌)) (tensorLeft_app_zero spacesTensor.{u} x K))
            (tensorLeft_app_zero (tensoringFunctor_geometricMorphism q) yx K)
            (tensorCompHomotopyAtLeft_edge q x K)
          rw [hEq, ← Category.assoc, eqToHom_trans]
        have hLamCoh := tensorAlpha_pt_comp_lambdaIso_app q x
        have hSigmaNat := σ.naturality eA.hom
        have hSqPt := congrArg (fun α ↦ α.app (HomotopyCategory.mk pt)) hCompSq
        dsimp only [γ, α₁, βS, βY, mkBeta, NatIso.ofComponents_hom_app, mapHomotopyCategory_obj_mk,
          HomotopyCategory.rec_mk, Iso.trans_hom, Iso.app_hom,
          Iso.symm_hom, Functor.mapIso_hom, asIso_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
          Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
          Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, eqToIso.hom,
          Functor.comp_obj, Functor.comp_map]
        dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
          Functor.associator_hom_app, Functor.associator_inv_app,
          Functor.comp_obj, Functor.comp_map] at hPP_pt hSigmaNat hSqPt
        simp only [Category.id_comp, Category.comp_id, Category.assoc] at hPP_pt hSigmaNat hSqPt ⊢
        have hLamInv : (mapHomotopyCategory Δ).map ((lambdaIso idGeomSpaces.{u}).inv.app (HomotopyCategory.mk x)) ≫
            (tensorAlpha q pt).hom.app (HomotopyCategory.mk x) =
            (lambdaIso q).inv.app (HomotopyCategory.mk yx) := by
          apply (cancel_mono ((lambdaIso q).hom.app (HomotopyCategory.mk yx))).1
          rw [Category.assoc, hLamCoh, ← Functor.map_comp, Iso.inv_hom_id_app,
            (mapHomotopyCategory Δ).map_id, Iso.inv_hom_id_app]
          rfl
        have hStepLeft : (leftSquareIso J Δ).inv.app (HomotopyCategory.mk x) ≫
            ((mapHomotopyCategory ((ihom J).map Δ)).map
              ((mapHomotopyCategory (diagonalFunctor J S)).map
                ((lambdaIso idGeomSpaces.{u}).inv.app (HomotopyCategory.mk x) ≫
                  eqToHom (congrArg HomotopyCategory.mk
                    ((tensorRight_app_zero spacesTensor.{u} pt x).trans
                      (tensorLeft_app_zero spacesTensor.{u} x pt).symm)))) ≫
            (mapHomotopyCategory ((ihom J).map Δ)).map
              ((leftSquareIso J LxS).inv.app (HomotopyCategory.mk pt))) ≫
            σJ.app ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt)) =
            (mapHomotopyCategory (diagonalFunctor J Y)).map
              ((lambdaIso q).inv.app (HomotopyCategory.mk yx) ≫
                eqToHom (congrArg HomotopyCategory.mk
                  ((tensorRight_app_zero (tensoringFunctor_geometricMorphism q) pt yx).trans
                    (tensorLeft_app_zero (tensoringFunctor_geometricMorphism q) yx pt).symm))) ≫
              (leftSquareIso J LxY).inv.app (HomotopyCategory.mk pt) := by
          have hNatL := (leftSquareIso J Δ).inv.naturality
            ((lambdaIso idGeomSpaces.{u}).inv.app (HomotopyCategory.mk x) ≫
              eqToHom (congrArg HomotopyCategory.mk
                ((tensorRight_app_zero spacesTensor.{u} pt x).trans
                  (tensorLeft_app_zero spacesTensor.{u} x pt).symm)))
          dsimp only [Functor.comp_map, Functor.id_obj] at hNatL
          rw [← Category.assoc, ← Category.assoc, ← hNatL]
          simp only [Category.assoc]
          have hSqInv : (leftSquareIso J Δ).inv.app ((mapHomotopyCategory LxS).obj (HomotopyCategory.mk pt)) ≫
              (mapHomotopyCategory ((ihom J).map Δ)).map ((leftSquareIso J LxS).inv.app (HomotopyCategory.mk pt)) ≫
              σJ.app ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt)) =
              (mapHomotopyCategory (diagonalFunctor J Y)).map (σ.app (HomotopyCategory.mk pt)) ≫
              (leftSquareIso J LxY).inv.app (HomotopyCategory.mk pt) := by
            have hSqPt' :
                (mapHomotopyCategory ((ihom J).map Δ)).map ((leftSquareIso J LxS).hom.app (HomotopyCategory.mk pt)) ≫
                  (leftSquareIso J Δ).hom.app ((mapHomotopyCategory LxS).obj (HomotopyCategory.mk pt)) ≫
                  (mapHomotopyCategory (diagonalFunctor J Y)).map (σ.app (HomotopyCategory.mk pt)) =
                σJ.app ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt)) ≫
                  (leftSquareIso J LxY).hom.app (HomotopyCategory.mk pt) := hSqPt
            apply (cancel_mono ((leftSquareIso J LxY).hom.app (HomotopyCategory.mk pt))).1
            simp only [Category.assoc, Iso.inv_hom_id_app]
            erw [Category.comp_id ((mapHomotopyCategory (diagonalFunctor J Y)).map
              (σ.app (HomotopyCategory.mk pt)))]
            rw [← hSqPt']
            let P := mapHomotopyCategory ((ihom J).map Δ)
            let e := (leftSquareIso J LxS).app (HomotopyCategory.mk pt)
            have he : P.map e.inv ≫ P.map e.hom = 𝟙 (P.obj ((mapHomotopyCategory LxS ⋙
                mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt))) := by
              rw [← P.map_comp, e.inv_hom_id]
              exact P.map_id _
            slice_lhs 2 3 => erw [he]
            let e' := (leftSquareIso J Δ).app ((mapHomotopyCategory LxS).obj (HomotopyCategory.mk pt))
            change e'.inv ≫ (𝟙 _ ≫ e'.hom) ≫ _ = _
            simp only [Category.id_comp, Iso.inv_hom_id_assoc]
          erw [hSqInv, ← Category.assoc, ← (mapHomotopyCategory (diagonalFunctor J Y)).map_comp,
            (mapHomotopyCategory Δ).map_comp, Category.assoc, eqToHom_map]
          have hSpt := hSigmaAt pt
          rw [← hLamInv]
          have hPt' : ((mapHomotopyCategory Δ).map
                ((lambdaIso idGeomSpaces.{u}).inv.app (HomotopyCategory.mk x)) ≫
              (tensorAlpha q pt).hom.app (HomotopyCategory.mk x)) ≫
              eqToHom (congrArg HomotopyCategory.mk
                ((tensorRight_app_zero (tensoringFunctor_geometricMorphism q) pt yx).trans
                  (tensorLeft_app_zero (tensoringFunctor_geometricMorphism q) yx pt).symm)) =
              (mapHomotopyCategory Δ).map
                ((lambdaIso idGeomSpaces.{u}).inv.app (HomotopyCategory.mk x)) ≫
              eqToHom (congrArg HomotopyCategory.mk
                (congrArg (Δ.app (op ⦋0⦌))
                  ((tensorRight_app_zero spacesTensor.{u} pt x).trans
                    (tensorLeft_app_zero spacesTensor.{u} x pt).symm))) ≫
              σ.app (HomotopyCategory.mk pt) := by
            rw [← hSpt, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans,
              eqToHom_refl, Category.comp_id]
          rw [hPt']
        have hNatA2 := α₂.naturality
          ((mapHomotopyCategory (diagonalFunctor J S)).map
            ((lambdaIso idGeomSpaces.{u}).inv.app (HomotopyCategory.mk x) ≫
              eqToHom (congrArg HomotopyCategory.mk
                ((tensorRight_app_zero spacesTensor.{u} pt x).trans
                  (tensorLeft_app_zero spacesTensor.{u} x pt).symm))) ≫
            (leftSquareIso J LxS).inv.app (HomotopyCategory.mk pt))
        dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hNatA2
        have hStepRight : (mapHomotopyCategory colimY).map
              ((leftSquareIso J Δ).inv.app (HomotopyCategory.mk x)) ≫
            α₂.app ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk x)) ≫
            (mapHomotopyCategory Δ).map
              ((mapHomotopyCategory colimS).map
                ((mapHomotopyCategory (diagonalFunctor J S)).map
                  ((lambdaIso idGeomSpaces.{u}).inv.app (HomotopyCategory.mk x) ≫
                    eqToHom (congrArg HomotopyCategory.mk
                      ((tensorRight_app_zero spacesTensor.{u} pt x).trans
                        (tensorLeft_app_zero spacesTensor.{u} x pt).symm))) ≫
                (leftSquareIso J LxS).inv.app (HomotopyCategory.mk pt))) =
            (mapHomotopyCategory colimY).map
              ((leftSquareIso J Δ).inv.app (HomotopyCategory.mk x) ≫
                (mapHomotopyCategory ((ihom J).map Δ)).map
                  ((mapHomotopyCategory (diagonalFunctor J S)).map
                    ((lambdaIso idGeomSpaces.{u}).inv.app (HomotopyCategory.mk x) ≫
                      eqToHom (congrArg HomotopyCategory.mk
                        ((tensorRight_app_zero spacesTensor.{u} pt x).trans
                          (tensorLeft_app_zero spacesTensor.{u} x pt).symm)))) ≫
                (mapHomotopyCategory ((ihom J).map Δ)).map
                  ((leftSquareIso J LxS).inv.app (HomotopyCategory.mk pt))) ≫
              α₂.app ((mapHomotopyCategory ((ihom J).map LxS)).obj
                ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt))) := by
          rw [← hNatA2]
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        have hSA := hSigmaAt A
        have hEnd : (mapHomotopyCategory Δ).map ((mapHomotopyCategory LxS).map eA.hom) ≫
            (mapHomotopyCategory Δ).map
              (eqToHom (congrArg HomotopyCategory.mk
                ((tensorLeft_app_zero spacesTensor.{u} x A).trans
                  (tensorRight_app_zero spacesTensor.{u} A x).symm))) ≫
            (tensorAlpha q A).hom.app (HomotopyCategory.mk x) =
            σ.app ((mapHomotopyCategory colimS).obj
                ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt))) ≫
              (mapHomotopyCategory LxY).map eA.hom ≫
              eqToHom (congrArg HomotopyCategory.mk
                ((tensorLeft_app_zero (tensoringFunctor_geometricMorphism q) yx A).trans
                  (tensorRight_app_zero (tensoringFunctor_geometricMorphism q) A yx).symm)) := by
          rw [← hSA, eqToHom_map, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
            Category.id_comp, ← Category.assoc, hSigmaNat, Category.assoc]
        have h1 := congrArg (· ≫
            (mapHomotopyCategory Δ).map
              ((pushPullTransform adjColimS adjColimS (leftSquareIso J LxS).hom).app
                ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt))) ≫
            (mapHomotopyCategory Δ).map ((mapHomotopyCategory LxS).map eA.hom) ≫
            (mapHomotopyCategory Δ).map
              (eqToHom (congrArg HomotopyCategory.mk
                ((tensorLeft_app_zero spacesTensor.{u} x A).trans
                  (tensorRight_app_zero spacesTensor.{u} A x).symm))) ≫
            (tensorAlpha q A).hom.app (HomotopyCategory.mk x)) hStepRight
        simp only [Functor.map_comp, Category.assoc] at h1 ⊢
        erw [h1, hEnd]
        dsimp only [α₂]
        slice_lhs 5 7 => erw [← hPP_pt]
        have hLeft := congrArg (fun g ↦ (mapHomotopyCategory colimY).map g ≫
          (pushPullTransform adjColimY adjColimS (leftSquareIso J LxY).hom).app
            ((mapHomotopyCategory (diagonalFunctor J S)).obj (HomotopyCategory.mk pt)) ≫
          (mapHomotopyCategory LxY).map eA.hom ≫
          eqToHom (congrArg HomotopyCategory.mk
            ((tensorLeft_app_zero (tensoringFunctor_geometricMorphism q) yx A).trans
              (tensorRight_app_zero (tensoringFunctor_geometricMorphism q) A yx).symm))) hStepLeft
        simpa only [Functor.map_comp, Category.assoc] using! hLeft
    apply (cancel_mono (tensorAlpha q A).hom).1
    simp only [Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.inv_hom_id]
    rw [hEq, ← Functor.whiskerLeft_comp, Iso.inv_hom_id, Functor.whiskerLeft_id']
  -- Transport the pasted mate to the chosen exponential adjunctions.
  have hFinal := rightMate_conjugate (adjDiagS.comp adjColimS) (spacesExpAdj A)
    (adjDiagY.comp adjColimY) (toposExpAdj q A) βS.symm βY.symm γ
  rw [hCoh] at hFinal
  unfold expMate
  rw [hFinal]
  infer_instance


/-- The constant-sheaf functor preserves the exponential by the realization of a finite simplicial
set. The indicated map is the mate of its product comparison. -/
theorem isIso_expMate_of_finiteRealization {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (Z : SSet.{u}) [Z.Finite] :
    IsIso (expMate q (spaces.ofKan ⟨kanReplacement.obj Z, kanComplex_kanReplacement Z⟩)) := by
  let A : KanCat.{u} := ⟨kanReplacement.obj Z, kanComplex_kanReplacement Z⟩
  let J := (SSet.uliftFunctor.{u + 1, u}).obj Z
  have : J.Finite := ⟨Finite.of_surjective (α := Z.N)
    (fun s ↦ SSet.N.mk (ULift.up s.simplex)
      ((LeanFormalizations.Quasicategories.nonDegenerate_ulift_iff Z s.simplex).2 s.nonDegenerate))
    (fun s ↦ ⟨SSet.N.mk s.simplex.down
      ((LeanFormalizations.Quasicategories.nonDegenerate_ulift_iff Z s.simplex.down).1 s.nonDegenerate), rfl⟩)⟩
  let : FunctorToTypes.Small.{u} J := fun _ ↦ small_of_injective ULift.down_injective
  obtain ⟨c, hb, hc, ha⟩ := exists_isColimitDiagram_constPoint_of_geometric A (kanReplacementUnit.app Z)
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_kanReplacementUnit Z))
  exact isIso_expMate_of_constPoint_colimit q J c hb hc ha

/-- The constant-sheaf functor preserves exponentials whose exponent is compact. -/
theorem isIso_expMate_of_isCompactObject {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    {K : spaces.{u} _⦋0⦌} (hK : IsCompactObject.{u + 1, u} K) : IsIso (expMate q K) :=
  isIso_expMate_of_isCompactObject_of_finiteRealizations q
    (fun Z hZ ↦ @isIso_expMate_of_finiteRealization Y q Z hZ) hK


/-! ### Restriction of maps of constant objects to the charts -/

open HigherToposTheory.SliceClassification (sliceOver sliceProj structEdge homEdge exists_counit)

private theorem map_sliceInverseImage_eq_of_tensorProjection {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K M : spaces.{u} _⦋0⦌) (U : Y _⦋0⦌)
    {π : GeometricMorphism.{u, u + 1} (sliceOver U) Y}
    (hπ : IsQuasicategoryLeftAdjoint (sliceProj U) π.inverseImage)
    {f g : HomotopyCategory.mk (q.inverseImage.app _ K) ⟶
      HomotopyCategory.mk (q.inverseImage.app _ M)}
    (h : tensorProjection q K U ≫ f = tensorProjection q K U ≫ g) :
    (mapHomotopyCategory π.inverseImage).map f = (mapHomotopyCategory π.inverseImage).map g := by
  let := q.sourceTopos.quasicategory_ambient
  let := π.sourceTopos.quasicategory_ambient
  let x := q.inverseImage.app (op ⦋0⦌) K
  let y := q.inverseImage.app (op ⦋0⦌) M
  let r := π.inverseImage
  let L := mapHomotopyCategory (sliceProj U)
  let R := mapHomotopyCategory r
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ
  obtain ⟨ε, -, hε⟩ := exists_counit η hη
  have hnat {i j : Y _⦋0⦌} (m : HomotopyCategory.mk i ⟶ HomotopyCategory.mk j) :
      L.map (R.map m) ≫ homMk (homEdge ε j) = homMk (homEdge ε i) ≫ m := by
    obtain ⟨e₀, he₀⟩ := exists_edge_of_homotopyCategory_hom m
    let e : Edge i j := Edge.mk e₀.edge e₀.src_eq e₀.tgt_eq
    have he : homMk e = m := he₀
    rw [← he]
    have h := (homotopyNatTransOfHomotopy ε).naturality (homMk e)
    have hcomp : e.map (r ≫ sliceProj U) = (e.map r).map (sliceProj U) := Edge.ext rfl
    have hId : e.map (𝟙 Y) = e := Edge.ext rfl
    rw [homotopyNatTransOfHomotopy_app, homotopyNatTransOfHomotopy_app,
      mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, hcomp, hId] at h
    change (mapHomotopyCategory (sliceProj U)).map
        ((mapHomotopyCategory r).map (homMk e)) ≫ _ = _
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
    exact h
  obtain ⟨k, hk⟩ := exists_lift_tensorProjection q K U
    (homMk (structEdge U (r.app (op ⦋0⦌) x))) (homMk (homEdge ε x))
  apply (hε (r.app (op ⦋0⦌) x) y).1
  change L.map (R.map f) ≫ homMk (homEdge ε y) =
    L.map (R.map g) ≫ homMk (homEdge ε y)
  rw [hnat, hnat, ← hk, Category.assoc, Category.assoc, h]

private theorem exists_const_comparison_for_slice {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (U : Y _⦋0⦌)
    (π : GeometricMorphism.{u, u + 1} (sliceOver U) Y) :
    ∃ qU : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u},
      Nonempty (mapHomotopyCategory q.inverseImage ⋙ mapHomotopyCategory π.inverseImage ≅
        mapHomotopyCategory qU.inverseImage) := by
  let := π.sourceTopos.quasicategory_ambient
  obtain ⟨qU⟩ := π.sourceTopos.nonempty_geometricMorphism_to_spaces
  obtain ⟨i⟩ := nonempty_natIso_of_areHomotopic (areHomotopic_inverseImage_to_spaces (π.comp q) qU)
  exact ⟨qU, ⟨eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)).symm ≪≫ i⟩⟩

private theorem exists_cover_of_point_from_expMate {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K M : spaces.{u} _⦋0⦌)
    (f : Edge (q.inverseImage.app _ K) (q.inverseImage.app _ M))
    [IsIso (expMate q K)] :
    let := q.sourceTopos.quasicategory_ambient
    let t := q.inverseImage.app (op ⦋0⦌) point.{u}
    IsFinal Y t ∧
      ∃ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{u + 1} I))) ⟶ Y)
        (p : Edge (colimitConeApex c) t),
        IsColimitDiagram c ∧ IsEffectiveEpimorphism p ∧
        ∀ j : (nerve (Discrete (ULift.{u + 1} I))) _⦋0⦌,
          ∃ a : spaces.{u}.Edge K M,
            tensorProjection q K ((simplicialJoinInl _ Δ[0] ≫ c).app _ j) ≫ homMk f =
              tensorProjection q K ((simplicialJoinInl _ Δ[0] ≫ c).app _ j) ≫
                (mapHomotopyCategory q.inverseImage).map (homMk a) := by
  let := q.sourceTopos.quasicategory_ambient
  let t := q.inverseImage.app (op ⦋0⦌) point.{u}
  have ht : IsFinal Y t := q.leftExact.isFinal_image isFinal_onePointSpace
  have hpt : IsFinal spaces.{u} point.{u} := isFinal_onePointSpace
  have := isIso_tensorProjection_of_isFinal idGeomSpaces K hpt
  let P := mapHomotopyCategory (toposTensorRight q K)
  let PS := mapHomotopyCategory (spacesTensorRight K)
  let F := mapHomotopyCategory q.inverseImage
  let m := HomotopyCategory.mk M
  let E := (spacesExp K).app (op ⦋0⦌) M
  let θ := tensorAlpha q K
  let A := spacesExpAdj K
  let B := toposExpAdj q K
  let g := (B.homEquiv (HomotopyCategory.mk t) (F.obj m)) (tensorProjection q K t ≫ homMk f)
  have hiso : IsIso ((expMate q K).app m) := inferInstance
  let s : HomotopyCategory.mk t ⟶ HomotopyCategory.mk (q.inverseImage.app _ E) :=
    g ≫ inv ((expMate q K).app m)
  have hs : s ≫ (expMate q K).app m = g := by simp [s]
  have hEval : P.map s ≫ θ.inv.app (HomotopyCategory.mk E) ≫ F.map (A.counit.app m) =
      tensorProjection q K t ≫ homMk f := by
    have hm : P.map ((expMate q K).app m) ≫ B.counit.app (F.obj m) =
        θ.inv.app (HomotopyCategory.mk E) ≫ F.map (A.counit.app m) :=
      map_rightMate_comp_counit A B θ.inv m
    rw [← hm, ← Functor.map_comp_assoc, hs]
    exact map_homEquiv_comp_counit B _
  obtain ⟨se, hse⟩ := exists_edge_of_homotopyCategory_hom s
  have hCover (N : KanCat.{u}) (en : spaces.ofKan N = E) :
      ∃ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{u + 1} I))) ⟶ Y)
        (p : Edge (colimitConeApex c) t),
        IsColimitDiagram c ∧ IsEffectiveEpimorphism p ∧
        ∀ j : (nerve (Discrete (ULift.{u + 1} I))) _⦋0⦌,
          ∃ (b : HomotopyCategory.mk ((simplicialJoinInl _ Δ[0] ≫ c).app _ j) ⟶ HomotopyCategory.mk t)
            (v : HomotopyCategory.mk point.{u} ⟶ HomotopyCategory.mk E),
            b ≫ s = b ≫ F.map v := by
    let s' := se.ofEq rfl (congrArg (q.inverseImage.app (op ⦋0⦌)) en.symm)
    obtain ⟨I, c, p, hcol, hp, hcharts⟩ := exists_cover_of_section q N s'
    refine ⟨I, c, p, hcol, hp, fun j ↦ ?_⟩
    obtain ⟨b, v, hv⟩ := hcharts j
    obtain ⟨t₀⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
    have hb : homMk (joinConeLeg c j) ≫ homMk p = b := t₀.hom_ext _ _
    let a := v ≫ eqToHom (congrArg HomotopyCategory.mk en)
    refine ⟨b, a, ?_⟩
    have he := congrArg (fun m ↦ m ≫ eqToHom
      (congrArg HomotopyCategory.mk (congrArg (q.inverseImage.app (op ⦋0⦌)) en))) hv
    simp only [s', homMk_transport, eqToHom_refl, Category.id_comp, Category.assoc,
      eqToHom_trans, Category.comp_id] at he
    rw [← Category.assoc (homMk (joinConeLeg c j)), hb, hse] at he
    simpa only [a, Functor.map_comp, eqToHom_map, Category.assoc] using he
  obtain ⟨I, c, p, hcol, hp, hcharts⟩ := hCover _ (spaces.ofKan_vertexEquiv E)
  refine ⟨ht, I, c, p, hcol, hp, fun j ↦ ?_⟩
  let U := (simplicialJoinInl _ Δ[0] ≫ c).app (op ⦋0⦌) j
  obtain ⟨b, v, hv⟩ := hcharts j
  let ρ := tensorProjection idGeomSpaces K point.{u}
  let a₀ := inv ρ ≫ PS.map v ≫ A.counit.app m
  obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom a₀
  refine ⟨a, ?_⟩
  change tensorProjection q K U ≫ homMk f = tensorProjection q K U ≫ F.map (homMk a)
  have hA : ρ ≫ homMk a = PS.map v ≫ A.counit.app m := by rw [ha]; simp [a₀]
  have hθ := θ.inv.naturality v
  change P.map (F.map v) ≫ θ.inv.app (HomotopyCategory.mk E) =
    θ.inv.app (HomotopyCategory.mk point.{u}) ≫ F.map (PS.map v) at hθ
  calc
    _ = P.map b ≫ (tensorProjection q K t ≫ homMk f) := by
      rw [← Category.assoc, tensorProjection_naturality q K b]
    _ = P.map b ≫ P.map (F.map v) ≫ θ.inv.app (HomotopyCategory.mk E) ≫
          F.map (A.counit.app m) := by
      rw [← hEval, ← Functor.map_comp_assoc, hv, Functor.map_comp_assoc]
    _ = P.map b ≫ θ.inv.app (HomotopyCategory.mk point.{u}) ≫ F.map (ρ ≫ homMk a) := by
      have hFA : F.map (ρ ≫ homMk a) = F.map (PS.map v) ≫ F.map (A.counit.app m) := by
        rw [hA, Functor.map_comp]
      rw [hFA, ← Category.assoc (P.map (F.map v)), hθ]
      simp only [Category.assoc]
    _ = _ := by
      have hρ := tensorAlpha_comp_tensorProjection q K point.{u}
      change θ.hom.app (HomotopyCategory.mk point.{u}) ≫ tensorProjection q K t = F.map ρ at hρ
      have hθρ : θ.inv.app (HomotopyCategory.mk point.{u}) ≫ F.map ρ =
          tensorProjection q K t := by rw [← hρ, Iso.inv_hom_id_app_assoc]
      rw [Functor.map_comp, ← Category.assoc (θ.inv.app _), hθρ, ← Category.assoc,
        tensorProjection_naturality q K b]

/-- If the canonical exponential mate is invertible for `K`, a map of constant objects with
source `Δ K` is étale-locally the constant image of a map of spaces. On each chart the same
natural isomorphism compares the two constant-object functors at both endpoints. -/
theorem exists_etale_charts_of_expMate {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K M : spaces.{u} _⦋0⦌)
    (f : Edge (q.inverseImage.app _ K) (q.inverseImage.app _ M))
    [IsIso (expMate q K)] :
    let := q.sourceTopos.quasicategory_ambient
    let t := q.inverseImage.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})
    IsFinal Y t ∧
      ∃ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{u + 1} I))) ⟶ Y)
        (p : Edge (colimitConeApex c) t),
        IsColimitDiagram c ∧ IsEffectiveEpimorphism p ∧
        ∀ j : (nerve (Discrete (ULift.{u + 1} I))) _⦋0⦌,
          let U := (simplicialJoinInl _ Δ[0] ≫ c).app (op ⦋0⦌) j
          ∃ (a : spaces.{u}.Edge K M) (π : GeometricMorphism.{u, u + 1} (sliceOver U) Y)
            (qU : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u})
            (i : mapHomotopyCategory q.inverseImage ⋙ mapHomotopyCategory π.inverseImage ≅
              mapHomotopyCategory qU.inverseImage),
            IsQuasicategoryLeftAdjoint (sliceProj U) π.inverseImage ∧
            i.hom.app (HomotopyCategory.mk K) ≫ (mapHomotopyCategory qU.inverseImage).map (homMk a) =
              (mapHomotopyCategory π.inverseImage).map (homMk f) ≫ i.hom.app (HomotopyCategory.mk M) := by
  let := q.sourceTopos.quasicategory_ambient
  obtain ⟨ht, I, c, p, hcol, hp, hcharts⟩ := exists_cover_of_point_from_expMate q K M f
  refine ⟨ht, I, c, p, hcol, hp, fun j ↦ ?_⟩
  let U := (simplicialJoinInl _ Δ[0] ≫ c).app (op ⦋0⦌) j
  obtain ⟨π, hπ, -⟩ := q.sourceTopos.exists_geometricMorphism_slice U
  obtain ⟨qU, ⟨i⟩⟩ := exists_const_comparison_for_slice q U π
  obtain ⟨a, ha⟩ := hcharts j
  have h := map_sliceInverseImage_eq_of_tensorProjection q K M U hπ ha
  refine ⟨a, π, qU, i, hπ, ?_⟩
  exact (i.hom.naturality (homMk a)).symm.trans
    (congrArg (· ≫ i.hom.app (HomotopyCategory.mk M)) h.symm)

/-- Martini–Wolf B.3 for maps between constants. If the source space is compact, the map becomes
a constant map of spaces after pullback to an effective-epimorphic family of étale charts. -/
theorem exists_etale_charts_of_isCompactObject {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K M : spaces.{u} _⦋0⦌)
    (f : Edge (q.inverseImage.app _ K) (q.inverseImage.app _ M))
    (hK : IsCompactObject.{u + 1, u} K) :
    let := q.sourceTopos.quasicategory_ambient
    let t := q.inverseImage.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})
    IsFinal Y t ∧
      ∃ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{u + 1} I))) ⟶ Y)
        (p : Edge (colimitConeApex c) t),
        IsColimitDiagram c ∧ IsEffectiveEpimorphism p ∧
        ∀ j : (nerve (Discrete (ULift.{u + 1} I))) _⦋0⦌,
          let U := (simplicialJoinInl _ Δ[0] ≫ c).app (op ⦋0⦌) j
          ∃ (a : spaces.{u}.Edge K M) (π : GeometricMorphism.{u, u + 1} (sliceOver U) Y)
            (qU : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u})
            (i : mapHomotopyCategory q.inverseImage ⋙ mapHomotopyCategory π.inverseImage ≅
              mapHomotopyCategory qU.inverseImage),
            IsQuasicategoryLeftAdjoint (sliceProj U) π.inverseImage ∧
            i.hom.app (HomotopyCategory.mk K) ≫ (mapHomotopyCategory qU.inverseImage).map (homMk a) =
              (mapHomotopyCategory π.inverseImage).map (homMk f) ≫ i.hom.app (HomotopyCategory.mk M) := by
  have : IsIso (expMate q K) := isIso_expMate_of_isCompactObject q hK
  exact exists_etale_charts_of_expMate q K M f

end

end EtaleLocallyConstantMaps

end HigherToposTheory
