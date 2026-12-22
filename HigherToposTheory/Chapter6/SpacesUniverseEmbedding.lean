module

public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter5.YonedaValueUniverse
public import HigherToposTheory.Chapter6.LargeSpaceSheaves

import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter7.SpacesPointClasses
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Universe enlargement for the ∞-category of spaces

This module establishes the basic properties of the universe-enlargement embedding
`spacesValueUniverseLift : spaces.{u}↑ ⟶ spaces.{u + 1}` needed for HTT Remark 6.3.5.17
and Lemma 6.3.5.25:

- `isFullyFaithful_spacesValueUniverseLift`: `spacesValueUniverseLift` is fully faithful.
- `essentiallySmallSpaces` and `categoricalEquivalences_spacesValueUniverseLiftToEssentialImage`:
  `spacesValueUniverseLift` induces a categorical equivalence onto the full subcategory of
  `spaces.{u + 1}` spanned by the essentially `u`-small spaces (`IsEssentiallySmallSpace`).
- `exists_smallSpaceFactorization_of_essentiallySmall`: every functor into `spaces.{u + 1}`
  taking essentially `u`-small values factors up to homotopy through `spacesValueUniverseLift`.
- `isLimitDiagram_spacesValueUniverseLift_iff` and `preservesSmallLimits_spacesValueUniverseLift`:
  `spacesValueUniverseLift` preserves and reflects all `(u + 1)`-small (hence `u`-small) limits.
- `exists_smallSpaceSheafFactorization_of_essentiallySmall`: every large-space-valued sheaf on `X`
  with essentially `u`-small values factors up to homotopy through a small-space-valued sheaf on
  `X`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse fullyFaithfulSSetULift sectionSpace sectionSpaceRestriction
    sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_restriction sectionSpaceHomEquiv_comp_parameter
    functionSpaceDiagramPoint
    uliftStdIso uliftJoinIso uliftJoinIso_inl uliftJoinIso_inr
    uliftJoinStdIso uliftJoinStdIso_inl
    kanComplex_ulift_iff kanComplex_of_iso quasicategory_ulift_iff
    isIso_toKanHomotopyCategory_map_iff_of_kan
    toKanHomotopyCategory kanComplex_sectionSpace_left
    categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
    hasSimplicialHomotopyInverse_of_iso_square)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev U := SSet.uliftFunctor.{u + 2, u + 1}

private def mkHomotopy {A B : SSet.{v}} {f g : A ⟶ B}
    (H : A ⊗ Δ[1] ⟶ B) (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g) :
    SSet.Homotopy f g where
  h := H
  h₀ := h₀
  h₁ := h₁
  rel := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim

private theorem hasSimplicialHomotopyInverse_of_isIso' {X Y : SSet.{v}} (f : X ⟶ Y) [IsIso f] :
    HasSimplicialHomotopyInverse f :=
  ⟨inv f,
    ⟨mkHomotopy (CartesianMonoidalCategory.fst X Δ[1]) (by simp [SSet.ι₀]) (by simp [SSet.ι₁])⟩,
    ⟨mkHomotopy (CartesianMonoidalCategory.fst Y Δ[1]) (by simp [SSet.ι₀]) (by simp [SSet.ι₁])⟩⟩

private theorem hasSimplicialHomotopyInverse_comp' {X Y Z : SSet.{v}}
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) := by
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at hf hg ⊢
  rw [CategoryTheory.Functor.map_comp]
  infer_instance

private theorem hasSimplicialHomotopyInverse_of_comp_right' {X Y Z : SSet.{v}}
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : HasSimplicialHomotopyInverse (f ≫ g)) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse f := by
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at hfg hg ⊢
  rw [CategoryTheory.Functor.map_comp] at hfg
  have h1 : toKanHomotopyCategory.map f =
      (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map g) ≫
        inv (toKanHomotopyCategory.map g) := by simp
  rw [h1]
  infer_instance

private theorem quasicategory_of_iso' {X Y : SSet.{v}} [X.Quasicategory] (e : X ≅ Y) :
    Y.Quasicategory :=
  ⟨fun {n i} σ₀ h0 hn ↦ by
    obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ₀ ≫ e.inv)
    refine ⟨τ ≫ e.hom, ?_⟩
    rw [← Category.assoc, ← hτ, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

private theorem kanComplex_of_iso' {X Y : SSet.{v}} [X.KanComplex] (e : X ≅ Y) :
    Y.KanComplex :=
  kanComplex_of_iso e.inv

/-! ### Full faithfulness and essential image of `spacesValueUniverseLift` -/

/-- `spacesValueUniverseLift : spaces.{u}↑ ⟶ spaces.{u + 1}` is fully faithful. -/
theorem isFullyFaithful_spacesValueUniverseLift :
    SimplicialMap.IsFullyFaithful spacesValueUniverseLift.{u} := by
  let S := simplicialNerveFunctor.obj (simplicialEnrichmentULift.{u, u + 1} KanCat.{u})
  let e₀ : spaces.{u} ≅ S := (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).symm
  let : S.Quasicategory := quasicategory_of_iso' e₀
  let : (U.{u}.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff spaces.{u}).2 inferInstance
  let : (U.{u}.obj S).Quasicategory := (quasicategory_ulift_iff S).2 inferInstance
  let e : U.{u}.obj spaces.{u} ≅ U.{u}.obj S := U.{u}.mapIso e₀
  have hff : SimplicialMap.IsFullyFaithful (liftedSimplicialNerveMap kanValueUniverseLift.{u}) := by
    apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
    intro a b
    let : IsIso (rightMappingSpaceMap (liftedSimplicialNerveMap kanValueUniverseLift.{u}) a b) :=
      isIso_rightMappingSpaceMap_liftedSimplicialNerveMap kanValueUniverseLift.{u} a b
        (kanValueUniverseLift_isIso_map _ _)
    exact hasSimplicialHomotopyInverse_of_isIso' _
  change SimplicialMap.IsFullyFaithful (e.hom ≫ liftedSimplicialNerveMap kanValueUniverseLift.{u})
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
  intro a b
  have h1 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).1 hff
    (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) b)
  let : IsIso (rightMappingSpaceMap e.hom a b) := isIso_rightMappingSpaceMap_of_iso e a b
  have hcomp : rightMappingSpaceMap (e.hom ≫ liftedSimplicialNerveMap kanValueUniverseLift.{u}) a b =
      rightMappingSpaceMap e.hom a b ≫
        rightMappingSpaceMap (liftedSimplicialNerveMap kanValueUniverseLift.{u})
          (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) b) := by
    apply (rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [← Category.id_comp (rightMappingSpaceMap (_ ≫ _) a b), rightMappingSpaceMap_homEquiv]
    change _ = (rightMappingSpaceHomEquiv _
      ((liftedSimplicialNerveMap kanValueUniverseLift.{u}).app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) a))
      ((liftedSimplicialNerveMap kanValueUniverseLift.{u}).app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) b))
      (rightMappingSpaceMap e.hom a b ≫
        rightMappingSpaceMap (liftedSimplicialNerveMap kanValueUniverseLift.{u})
          (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) b))).val
    rw [rightMappingSpaceMap_homEquiv, ← Category.id_comp (rightMappingSpaceMap e.hom a b),
      rightMappingSpaceMap_homEquiv, Category.assoc]
  rw [hcomp]
  let : (rightMappingSpace a b).KanComplex := rightMappingSpace_kanComplex a b
  let : (rightMappingSpace (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) b)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace
      ((e.hom ≫ liftedSimplicialNerveMap kanValueUniverseLift.{u}).app (op ⦋0⦌) a)
      ((e.hom ≫ liftedSimplicialNerveMap kanValueUniverseLift.{u}).app (op ⦋0⦌) b)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  exact hasSimplicialHomotopyInverse_comp' (hasSimplicialHomotopyInverse_of_isIso' _) h1

/-- The full subcategory of `spaces.{u + 1}` spanned by the essentially `u`-small spaces. -/
@[expose] def essentiallySmallSpaces : spaces.{u + 1}.Subcomplex :=
  fullSubcategory spaces.{u + 1} fun z ↦
    IsEssentiallySmallSpace.{u} (spaces.vertexEquiv (SSet.HomotopyCategory.objEquiv z)).obj

/-- Membership of a vertex in `essentiallySmallSpaces`. -/
theorem mem_essentiallySmallSpaces_vertex (z : spaces.{u + 1} _⦋0⦌) :
    z ∈ (essentiallySmallSpaces.{u}).obj (op ⦋0⦌) ↔
      IsEssentiallySmallSpace.{u} (spaces.vertexEquiv z).obj :=
  mem_fullSubcategory_obj_zero _ _

private theorem spacesValueUniverseLift_vertex_eq
    (w : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) _⦋0⦌) :
    spaces.vertexEquiv (spacesValueUniverseLift.{u}.app (op ⦋0⦌) w) =
      kanValueUniverseLift.{u}.obj (spaces.vertexEquiv w.down) := by
  let x := (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋0⦌) w.down
  have h1 : spacesValueUniverseLift.{u}.app (op ⦋0⦌) w =
      (liftedSimplicialNerveMap kanValueUniverseLift.{u}).app (op ⦋0⦌) (ULift.up x) := rfl
  rw [h1]
  have h2 : spaces.vertexEquiv
      ((liftedSimplicialNerveMap kanValueUniverseLift.{u}).app (op ⦋0⦌) (ULift.up x)) =
      kanValueUniverseLift.{u}.obj (coherentNerveVertexEquiv _ x) := by
    change ((x.comp SSet.{u + 1} kanValueUniverseLift.{u}).obj ⟨⟨0⟩⟩) =
      kanValueUniverseLift.{u}.obj (coherentNerveVertexEquiv _ x)
    rw [coherentNerveVertexEquiv_eval]
    rfl
  rw [h2]
  congr 1
  rw [← simplicialNerveEnrichmentULiftIso_vertex, Iso.inv_hom_id_app_apply]
  rfl

/-- Every vertex in the image of `spacesValueUniverseLift` is essentially `u`-small. -/
theorem isEssentiallySmallSpace_spacesValueUniverseLift_app
    (w : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) _⦋0⦌) :
    IsEssentiallySmallSpace.{u}
      (spaces.vertexEquiv (spacesValueUniverseLift.{u}.app (op ⦋0⦌) w)).obj := by
  rw [spacesValueUniverseLift_vertex_eq]
  let A : KanCat.{u} := spaces.vertexEquiv w.down
  let i : (rawKanLift.{u}.obj A).obj ≅ (kanValueUniverseLift.{u}.obj A).obj :=
    (ObjectProperty.ι _).mapIso (liftKanObjIso.{u} A)
  refine ⟨(SSet.uliftFunctor.{u + 1, u}).obj A.obj, IndAmbient.small_lift.{u, u + 1, u} A.obj,
    (kanComplex_ulift_iff A.obj).2 A.property, i.hom,
    simplicialGeometricWeakEquivalences.of_isIso i.hom⟩

/-- `spacesValueUniverseLift` corestricted to the essentially `u`-small spaces. -/
def spacesValueUniverseLiftToEssentialImage :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u} ⟶
      (essentiallySmallSpaces.{u} : SSet.{u + 2}) :=
  Subcomplex.lift spacesValueUniverseLift.{u}
    (range_le_fullSubcategory_of_vertices _ _ isEssentiallySmallSpace_spacesValueUniverseLift_app)

@[reassoc (attr := simp)]
theorem spacesValueUniverseLiftToEssentialImage_ι :
    spacesValueUniverseLiftToEssentialImage.{u} ≫ (essentiallySmallSpaces.{u}).ι =
      spacesValueUniverseLift.{u} :=
  Subcomplex.lift_ι _ _

private theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_cancel_right
    {X Y Z : SSet.{v}} [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    (p : X ⟶ Y) (ι : Y ⟶ Z) (f : X ⟶ Z) (h : p ≫ ι = f)
    (hf : SimplicialMap.IsFullyFaithful f) (hι : SimplicialMap.IsFullyFaithful ι)
    (a b : X _⦋0⦌) :
    HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap p a b) := by
  subst h
  have hff := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    (p ≫ ι)).1 hf a b
  have hι' := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    ι).1 hι (p.app (op ⦋0⦌) a) (p.app (op ⦋0⦌) b)
  have hcomp : LeanFormalizations.Quasicategories.rightMappingSpaceMap (p ≫ ι) a b =
      LeanFormalizations.Quasicategories.rightMappingSpaceMap p a b ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap ι (p.app (op ⦋0⦌) a) (p.app (op ⦋0⦌) b) :=
    LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp p ι a b
  let : (LeanFormalizations.Quasicategories.rightMappingSpace a b).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (p.app (op ⦋0⦌) a) (p.app (op ⦋0⦌) b)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      (ι.app (op ⦋0⦌) (p.app (op ⦋0⦌) a)) (ι.app (op ⦋0⦌) (p.app (op ⦋0⦌) b))).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact hasSimplicialHomotopyInverse_of_comp_right' (hcomp ▸ hff) hι'

/-- `spacesValueUniverseLift` induces a categorical equivalence onto the full subcategory of
essentially `u`-small spaces. -/
theorem categoricalEquivalences_spacesValueUniverseLiftToEssentialImage :
    SSet.categoricalEquivalences spacesValueUniverseLiftToEssentialImage.{u} := by
  let : (U.{u}.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff spaces.{u}).2 inferInstance
  let : (essentiallySmallSpaces.{u} : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).2
  refine ⟨?_, ?_⟩
  · refine ⟨fun Y ↦ ?_⟩
    let z : (essentiallySmallSpaces.{u} : SSet.{u + 2}) _⦋0⦌ := SSet.HomotopyCategory.objEquiv Y
    have hz : IsEssentiallySmallSpace.{u} (spaces.vertexEquiv z.val).obj :=
      (mem_essentiallySmallSpaces_vertex z.val).1 z.property
    obtain ⟨K, hK, hKan, f, hf⟩ := hz
    let : K.KanComplex := hKan
    let K₀ : SSet.{u} := FunctorToTypes.shrink.{u} K
    let eK : (SSet.uliftFunctor.{u + 1, u}).obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u, u + 1} K
    let : K₀.KanComplex := (kanComplex_ulift_iff K₀).1 (kanComplex_of_iso' eK.symm)
    let A : KanCat.{u} := ⟨K₀, inferInstance⟩
    let w : (U.{u}.obj spaces.{u}) _⦋0⦌ := ULift.up (spaces.ofKan A)
    let B : KanCat.{u + 1} := spaces.vertexEquiv (spacesValueUniverseLift.{u}.app (op ⦋0⦌) w)
    have hB : B = kanValueUniverseLift.{u}.obj A :=
      (spacesValueUniverseLift_vertex_eq w).trans (congrArg _ (spaces.vertexEquiv_ofKan A))
    let iB : B.obj ≅ (kanValueUniverseLift.{u}.obj A).obj :=
      eqToIso (congrArg (fun X : KanCat.{u + 1} ↦ X.obj) hB)
    let iL : (rawKanLift.{u}.obj A).obj ≅ (kanValueUniverseLift.{u}.obj A).obj :=
      (ObjectProperty.ι _).mapIso (liftKanObjIso.{u} A)
    let g : B ⟶ spaces.vertexEquiv z.val :=
      ObjectProperty.homMk (iB.hom ≫ iL.inv ≫ eK.hom ≫ f)
    have hg : simplicialGeometricWeakEquivalences g.hom := by
      refine simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso iB.hom)
        (simplicialGeometricWeakEquivalences.comp_mem _ _
          (simplicialGeometricWeakEquivalences.of_isIso iL.inv)
          (simplicialGeometricWeakEquivalences.comp_mem _ _
            (simplicialGeometricWeakEquivalences.of_isIso eK.hom) hf))
    let : B.obj.KanComplex := B.property
    let : (spaces.vertexEquiv z.val).obj.KanComplex := (spaces.vertexEquiv z.val).property
    have hInv : HasSimplicialHomotopyInverse g.hom :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan g.hom).1
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g.hom).1 hg)
    have hIsoSpace : IsIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom g)) :=
      isIso_homMk_spacesEdgeOfHom g hInv
    let w' : (essentiallySmallSpaces.{u} : SSet.{u + 2}) _⦋0⦌ :=
      spacesValueUniverseLiftToEssentialImage.{u}.app (op ⦋0⦌) w
    have hsrc : spaces.ofKan B = w'.val := spaces.ofKan_vertexEquiv _
    have htgt : spaces.ofKan (spaces.vertexEquiv z.val) = z.val := spaces.ofKan_vertexEquiv _
    let isoInSpaces : (mapHomotopyCategory (essentiallySmallSpaces.{u}).ι).obj
        (SSet.HomotopyCategory.mk w') ≅
        (mapHomotopyCategory (essentiallySmallSpaces.{u}).ι).obj (SSet.HomotopyCategory.mk z) :=
      eqToIso (congrArg SSet.HomotopyCategory.mk hsrc.symm) ≪≫
        asIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom g)) ≪≫
        eqToIso (congrArg SSet.HomotopyCategory.mk htgt)
    have hff := isFullyFaithful_fullSubcategory_ι
      (fun x : spaces.{u + 1}.HomotopyCategory ↦
        IsEssentiallySmallSpace.{u} (spaces.vertexEquiv (SSet.HomotopyCategory.objEquiv x)).obj)
    obtain ⟨ff⟩ := hff.ordinary
    let isoSub : SSet.HomotopyCategory.mk w' ≅ SSet.HomotopyCategory.mk z :=
      ff.preimageIso isoInSpaces
    refine ⟨SSet.HomotopyCategory.mk w, ⟨isoSub ≪≫
      eqToIso (SSet.HomotopyCategory.objEquiv.symm_apply_apply Y)⟩⟩
  · intro a b
    exact hasSimplicialHomotopyInverse_rightMappingSpaceMap_cancel_right
      spacesValueUniverseLiftToEssentialImage.{u} (essentiallySmallSpaces.{u}).ι
      spacesValueUniverseLift.{u} spacesValueUniverseLiftToEssentialImage_ι
      isFullyFaithful_spacesValueUniverseLift (isFullyFaithful_fullSubcategory_ι _) a b

/-- Every functor `A↑ ⟶ spaces.{u + 1}` whose values at all vertices are essentially `u`-small
factors up to homotopy through `spacesValueUniverseLift : spaces.{u}↑ ⟶ spaces.{u + 1}`. -/
theorem exists_smallSpaceFactorization_of_essentiallySmall {A : SSet.{u + 1}}
    (F : (SSet.uliftFunctor.{u + 2, u + 1}).obj A ⟶ spaces.{u + 1})
    (hF : ∀ a : A _⦋0⦌,
      IsEssentiallySmallSpace.{u} (spaces.vertexEquiv (F.app (op ⦋0⦌) (ULift.up a))).obj) :
    ∃ F₀ : A ⟶ spaces.{u},
      AreHomotopic ((SSet.uliftFunctor.{u + 2, u + 1}).map F₀ ≫ spacesValueUniverseLift.{u}) F := by
  let : (U.{u}.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff spaces.{u}).2 inferInstance
  let : (essentiallySmallSpaces.{u} : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  have hrange : Subcomplex.range F ≤ essentiallySmallSpaces.{u} :=
    range_le_fullSubcategory_of_vertices _ _ fun ⟨a⟩ ↦ hF a
  let F' : U.{u}.obj A ⟶ (essentiallySmallSpaces.{u} : SSet.{u + 2}) := Subcomplex.lift F hrange
  obtain ⟨r, -, hr⟩ := (SSet.categoricalEquivalences_iff_exists_inverse
    spacesValueUniverseLiftToEssentialImage.{u}).1
    categoricalEquivalences_spacesValueUniverseLiftToEssentialImage
  let F₀ : A ⟶ spaces.{u} := fullyFaithfulSSetULift.preimage (F' ≫ r)
  refine ⟨F₀, ?_⟩
  have hlift : U.{u}.map F₀ = F' ≫ r := fullyFaithfulSSetULift.map_preimage _
  rw [hlift, Category.assoc, ← spacesValueUniverseLiftToEssentialImage_ι, ← Category.assoc]
  have h1 : AreHomotopic (r ≫ spacesValueUniverseLiftToEssentialImage.{u}) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr
  have h2 : AreHomotopic (F' ≫ r ≫ spacesValueUniverseLiftToEssentialImage.{u}) F' := by
    simpa only [Category.comp_id] using h1.comp_left F'
  have h3 : AreHomotopic
      ((F' ≫ r ≫ spacesValueUniverseLiftToEssentialImage.{u}) ≫ (essentiallySmallSpaces.{u}).ι)
      (F' ≫ (essentiallySmallSpaces.{u}).ι) := h2.comp_right (essentiallySmallSpaces.{u}).ι
  simpa only [Category.assoc, F', Subcomplex.lift_ι] using h3

/-! ### Left cones under universe lift and limit preservation by `spacesValueUniverseLift` -/

private def uliftLeftConeIso (K : SSet.{u + 1}) :
    U.{u}.obj (simplicialLeftCone K) ≅ simplicialLeftCone (U.{u}.obj K) :=
  uliftJoinIso.{u + 1, u + 2} Δ[0] K ≪≫
    simplicialJoinBifunctor.mapIso ((uliftStdIso.{u + 1, u + 2} ⦋0⦌).prod (Iso.refl (U.{u}.obj K)))

set_option backward.isDefEq.respectTransparency false in
private theorem uliftLeftConeIso_inr (K : SSet.{u + 1}) :
    U.{u}.map (simplicialLeftConeDiagram.app K) ≫ (uliftLeftConeIso K).hom =
      simplicialLeftConeDiagram.app (U.{u}.obj K) := by
  have h := uliftJoinIso_inr.{u + 1, u + 2} (Δ[0] : SSet.{u + 1}) K
  change (SSet.uliftFunctor.{u + 2, u + 1}.map (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K) ≫
      (uliftJoinIso.{u + 1, u + 2} Δ[0] K).hom) ≫
      simplicialJoinBifunctor.map ((uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom ×ₘ 𝟙 (U.{u}.obj K)) =
    simplicialJoinInr Δ[0] (U.{u}.obj K)
  rw [h]
  exact (simplicialJoinInr_naturality (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom (𝟙 _)).trans
    (Category.id_comp _)

/-- Lift a left cone to the next simplicial universe. -/
def liftLeftCone {K B : SSet.{u + 1}} (q : simplicialLeftCone K ⟶ B) :
    simplicialLeftCone ((SSet.uliftFunctor.{u + 2, u + 1}).obj K) ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj B :=
  (uliftLeftConeIso K).inv ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map q

set_option backward.isDefEq.respectTransparency false in
private theorem liftLeftCone_diagram {K B : SSet.{u + 1}} (q : simplicialLeftCone K ⟶ B) :
    simplicialLeftConeDiagram.app (U.{u}.obj K) ≫ liftLeftCone q =
      U.{u}.map (simplicialLeftConeDiagram.app K ≫ q) := by
  rw [liftLeftCone, ← uliftLeftConeIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
    CategoryTheory.Functor.map_comp]

private def uliftOpIso (X : SSet.{u + 1}) : U.{u}.obj X.op ≅ (U.{u}.obj X).op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

private theorem uliftOpIso_naturality {X Y : SSet.{u + 1}} (f : X ⟶ Y) :
    U.{u}.map (SSet.opFunctor.map f) ≫ (uliftOpIso Y).hom =
      (uliftOpIso X).hom ≫ SSet.opFunctor.map (U.{u}.map f) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_iff_of_coneIso {K₁ K₂ C₁ C₂ : SSet.{v}}
    (eK : K₁ ≅ K₂) (eC : C₁ ≅ C₂)
    (e : simplicialRightCone K₁ ≅ simplicialRightCone K₂)
    (he : simplicialRightConeDiagram.app K₁ ≫ e.hom =
      eK.hom ≫ simplicialRightConeDiagram.app K₂)
    (q : simplicialRightCone K₂ ⟶ C₂) :
    IsColimitDiagram (e.hom ≫ q ≫ eC.inv) ↔ IsColimitDiagram q := by
  have hdir : ∀ {A₁ A₂ B₁ B₂ : SSet.{v}} (k : A₁ ≅ A₂) (c : B₁ ≅ B₂)
      (a : simplicialRightCone A₁ ≅ simplicialRightCone A₂)
      (_ : simplicialRightConeDiagram.app A₁ ≫ a.hom =
        k.hom ≫ simplicialRightConeDiagram.app A₂)
      (r : simplicialRightCone A₂ ⟶ B₂),
      IsColimitDiagram r → IsColimitDiagram (a.hom ≫ r ≫ c.inv) := by
    intro A₁ A₂ B₁ B₂ k c a ha r hr
    let i₁ : A₁ ⟶ simplicialRightCone A₁ := simplicialRightConeDiagram.app A₁
    let i₂ : A₂ ⟶ simplicialRightCone A₂ := simplicialRightConeDiagram.app A₂
    have ha' : i₁ ≫ a.hom = k.hom ≫ i₂ := ha
    have hbase : k.hom ≫ (i₂ ≫ r) ≫ c.inv = i₁ ≫ a.hom ≫ r ≫ c.inv := by
      simp only [← Category.assoc, ha']
    rw [isColimitDiagram_iff_trivialKanFibrations_restrict] at hr ⊢
    let R₂ := simplicialUndercategoryChange (r := i₂ ≫ r) r i₂ (𝟙 B₂) (by simp)
    let R₁ := simplicialUndercategoryChange (r := i₁ ≫ a.hom ≫ r ≫ c.inv)
      (a.hom ≫ r ≫ c.inv) i₁ (𝟙 B₁) (by simp)
    let E : simplicialUndercategory r ≅ simplicialUndercategory (a.hom ≫ r ≫ c.inv) :=
      { hom := simplicialUndercategoryChange (r := a.hom ≫ r ≫ c.inv) r a.hom c.inv (by simp)
        inv := simplicialUndercategoryChange (r := r) (a.hom ≫ r ≫ c.inv) a.inv c.hom (by
          simp [Category.assoc])
        hom_inv_id := by
          apply (simplicialUndercategoryHomEquiv r _).injective
          apply Subtype.ext
          rw [simplicialUndercategoryHomEquiv_change,
            ← Category.id_comp (simplicialUndercategoryChange r a.hom c.inv _),
            simplicialUndercategoryHomEquiv_change]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp]
          change simplicialJoinBifunctor.map ((a.inv ≫ a.hom) ×ₘ (𝟙 _ ≫ 𝟙 _)) ≫ _ = _
          rw [Iso.inv_hom_id, Category.id_comp, ← prod_id, CategoryTheory.Functor.map_id,
            Category.id_comp]
        inv_hom_id := by
          apply (simplicialUndercategoryHomEquiv (a.hom ≫ r ≫ c.inv) _).injective
          apply Subtype.ext
          rw [simplicialUndercategoryHomEquiv_change,
            ← Category.id_comp (simplicialUndercategoryChange (a.hom ≫ r ≫ c.inv) a.inv c.hom _),
            simplicialUndercategoryHomEquiv_change]
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          rw [← Category.assoc (simplicialJoinBifunctor.map _), ← simplicialJoinBifunctor.map_comp]
          change simplicialJoinBifunctor.map ((a.hom ≫ a.inv) ×ₘ (𝟙 _ ≫ 𝟙 _)) ≫ _ = _
          rw [Iso.hom_inv_id, Category.id_comp, ← prod_id, CategoryTheory.Functor.map_id,
            Category.id_comp] }
    let F : simplicialUndercategory (i₂ ≫ r) ≅
        simplicialUndercategory (i₁ ≫ a.hom ≫ r ≫ c.inv) :=
      { hom := simplicialUndercategoryChange (r := i₁ ≫ a.hom ≫ r ≫ c.inv) (i₂ ≫ r) k.hom c.inv hbase
        inv := simplicialUndercategoryChange (r := i₂ ≫ r) (i₁ ≫ a.hom ≫ r ≫ c.inv) k.inv c.hom (by
          rw [← hbase, ← Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
            Category.comp_id])
        hom_inv_id := by
          apply (simplicialUndercategoryHomEquiv (i₂ ≫ r) _).injective
          apply Subtype.ext
          rw [simplicialUndercategoryHomEquiv_change,
            ← Category.id_comp (simplicialUndercategoryChange (i₂ ≫ r) k.hom c.inv hbase),
            simplicialUndercategoryHomEquiv_change]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp]
          change simplicialJoinBifunctor.map ((k.inv ≫ k.hom) ×ₘ (𝟙 _ ≫ 𝟙 _)) ≫ _ = _
          rw [Iso.inv_hom_id, Category.id_comp, ← prod_id, CategoryTheory.Functor.map_id,
            Category.id_comp]
        inv_hom_id := by
          apply (simplicialUndercategoryHomEquiv (i₁ ≫ a.hom ≫ r ≫ c.inv) _).injective
          apply Subtype.ext
          rw [simplicialUndercategoryHomEquiv_change,
            ← Category.id_comp (simplicialUndercategoryChange (i₁ ≫ a.hom ≫ r ≫ c.inv) k.inv c.hom _),
            simplicialUndercategoryHomEquiv_change]
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          rw [← Category.assoc (simplicialJoinBifunctor.map _), ← simplicialJoinBifunctor.map_comp]
          change simplicialJoinBifunctor.map ((k.hom ≫ k.inv) ×ₘ (𝟙 _ ≫ 𝟙 _)) ≫ _ = _
          rw [Iso.hom_inv_id, Category.id_comp, ← prod_id, CategoryTheory.Functor.map_id,
            Category.id_comp] }
    have hcomp : E.hom ≫ R₁ = R₂ ≫ F.hom := by
      apply (simplicialUndercategoryHomEquiv (i₁ ≫ a.hom ≫ r ≫ c.inv) _).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change,
        ← Category.id_comp E.hom, simplicialUndercategoryHomEquiv_change,
        simplicialUndercategoryHomEquiv_change,
        ← Category.id_comp R₂, simplicialUndercategoryHomEquiv_change,
        Category.comp_id, Category.comp_id]
      simp only [Category.assoc]
      rw [← Category.assoc (simplicialJoinBifunctor.map (i₁ ×ₘ _)), ← simplicialJoinBifunctor.map_comp,
        ← Category.assoc (simplicialJoinBifunctor.map (k.hom ×ₘ _)), ← simplicialJoinBifunctor.map_comp]
      change simplicialJoinBifunctor.map ((i₁ ≫ a.hom) ×ₘ (𝟙 _ ≫ 𝟙 _)) ≫ _ =
        simplicialJoinBifunctor.map ((k.hom ≫ i₂) ×ₘ (𝟙 _ ≫ 𝟙 _)) ≫ _
      rw [ha']
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr ⊢
    let : IsIso E.hom := Iso.isIso_hom E
    let : IsIso F.hom := Iso.isIso_hom F
    have htriv : (MorphismProperty.monomorphisms SSet.{v}).rlp (E.hom ≫ R₁) := by
      rw [hcomp]
      exact (((MorphismProperty.monomorphisms SSet.{v}).rlp).cancel_right_of_respectsIso R₂ F.hom).2 hr
    exact (((MorphismProperty.monomorphisms SSet.{v}).rlp).cancel_left_of_respectsIso E.hom R₁).1 htriv
  refine ⟨fun h ↦ ?_, hdir eK eC e he q⟩
  have he' : simplicialRightConeDiagram.app K₂ ≫ e.inv =
      eK.inv ≫ simplicialRightConeDiagram.app K₁ := by
    rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]
  have h' := hdir eK.symm eC.symm e.symm he' (e.hom ≫ q ≫ eC.inv) h
  simpa only [Iso.symm_hom, Iso.symm_inv, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] using h'

set_option backward.isDefEq.respectTransparency false in
/-- Lifting a left cone preserves and reflects the limit-diagram property. -/
theorem isLimitDiagram_liftLeftCone_iff {K B : SSet.{u + 1}} (q : simplicialLeftCone K ⟶ B) :
    IsLimitDiagram (liftLeftCone q) ↔ IsLimitDiagram q := by
  rw [isLimitDiagram_iff_isColimitDiagram_opposite, isLimitDiagram_iff_isColimitDiagram_opposite,
    ← IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2}]
  let α : simplicialRightCone (U.{u}.obj K).op ≅ simplicialRightCone (U.{u}.obj K.op) :=
    (simplicialLeftConeOpIso (U.{u}.obj K)).symm ≪≫
      SSet.opFunctor.mapIso (uliftLeftConeIso K).symm ≪≫
      (uliftOpIso (simplicialLeftCone K)).symm ≪≫
      U.{u}.mapIso (simplicialLeftConeOpIso K) ≪≫
      uliftJoinStdIso.{u + 1, u + 2} K.op ⦋0⦌
  have hα : simplicialRightConeDiagram.app (U.{u}.obj K).op ≫ α.hom =
      (uliftOpIso K).inv ≫ simplicialRightConeDiagram.app (U.{u}.obj K.op) := by
    have hinr : simplicialLeftConeDiagram.app (U.{u}.obj K) ≫ (uliftLeftConeIso K).inv =
        U.{u}.map (simplicialLeftConeDiagram.app K) := by
      rw [Iso.comp_inv_eq]
      exact (uliftLeftConeIso_inr K).symm
    have hnat : SSet.opFunctor.map (U.{u}.map (simplicialLeftConeDiagram.app K)) ≫
        (uliftOpIso (simplicialLeftCone K)).inv =
        (uliftOpIso K).inv ≫ U.{u}.map (SSet.opFunctor.map (simplicialLeftConeDiagram.app K)) := by
      rw [Iso.comp_inv_eq, Category.assoc, uliftOpIso_naturality, Iso.inv_hom_id_assoc]
    have hstep1 : simplicialRightConeDiagram.app (U.{u}.obj K).op ≫
        (simplicialLeftConeOpIso (U.{u}.obj K)).inv ≫
        SSet.opFunctor.map (uliftLeftConeIso K).inv ≫
        (uliftOpIso (simplicialLeftCone K)).inv =
        (uliftOpIso K).inv ≫ U.{u}.map (SSet.opFunctor.map (simplicialLeftConeDiagram.app K)) := by
      rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, ← Category.assoc,
        ← SSet.opFunctor.map_comp, hinr, hnat]
    have hstep2 : SSet.opFunctor.map (simplicialLeftConeDiagram.app K) ≫
        (simplicialLeftConeOpIso K).hom = simplicialRightConeDiagram.app K.op := by
      rw [← simplicialLeftConeOpIso_inv_diagram, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hstep3 : U.{u}.map (SSet.opFunctor.map (simplicialLeftConeDiagram.app K)) ≫
        U.{u}.map (simplicialLeftConeOpIso K).hom =
        U.{u}.map (simplicialRightConeDiagram.app K.op) := by
      rw [← U.{u}.map_comp, hstep2]
    dsimp only [α]
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
    calc simplicialRightConeDiagram.app (U.{u}.obj K).op ≫
          (simplicialLeftConeOpIso (U.{u}.obj K)).inv ≫
          SSet.opFunctor.map (uliftLeftConeIso K).inv ≫
          (uliftOpIso (simplicialLeftCone K)).inv ≫
          U.{u}.map (simplicialLeftConeOpIso K).hom ≫
          (uliftJoinStdIso.{u + 1, u + 2} K.op ⦋0⦌).hom
        = (simplicialRightConeDiagram.app (U.{u}.obj K).op ≫
            (simplicialLeftConeOpIso (U.{u}.obj K)).inv ≫
            SSet.opFunctor.map (uliftLeftConeIso K).inv ≫
            (uliftOpIso (simplicialLeftCone K)).inv) ≫
            U.{u}.map (simplicialLeftConeOpIso K).hom ≫
            (uliftJoinStdIso.{u + 1, u + 2} K.op ⦋0⦌).hom := by simp only [Category.assoc]
      _ = (uliftOpIso K).inv ≫
            (U.{u}.map (SSet.opFunctor.map (simplicialLeftConeDiagram.app K)) ≫
            U.{u}.map (simplicialLeftConeOpIso K).hom) ≫
            (uliftJoinStdIso.{u + 1, u + 2} K.op ⦋0⦌).hom := by
          rw [hstep1]; simp only [Category.assoc]
      _ = (uliftOpIso K).inv ≫ U.{u}.map (simplicialRightConeDiagram.app K.op) ≫
            (uliftJoinStdIso.{u + 1, u + 2} K.op ⦋0⦌).hom := by rw [hstep3]
      _ = (uliftOpIso K).inv ≫ simplicialRightConeDiagram.app (U.{u}.obj K.op) :=
          congrArg ((uliftOpIso K).inv ≫ ·) (uliftJoinStdIso_inl K.op ⦋0⦌)
  have hq : α.hom ≫ IndAmbient.liftCone.{u + 1, u + 2} (oppositeLimitConeDiagram q) ≫
      (uliftOpIso B).hom = oppositeLimitConeDiagram (liftLeftCone q) := by
    have h1 : α.hom ≫ (uliftJoinStdIso.{u + 1, u + 2} K.op ⦋0⦌).inv =
        (simplicialLeftConeOpIso (U.{u}.obj K)).inv ≫
          SSet.opFunctor.map (uliftLeftConeIso K).inv ≫
          (uliftOpIso (simplicialLeftCone K)).inv ≫
          U.{u}.map (simplicialLeftConeOpIso K).hom := by
      dsimp only [α]
      simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    calc α.hom ≫ IndAmbient.liftCone.{u + 1, u + 2} (oppositeLimitConeDiagram q) ≫ (uliftOpIso B).hom
        = (α.hom ≫ (uliftJoinStdIso.{u + 1, u + 2} K.op ⦋0⦌).inv) ≫
            U.{u}.map (oppositeLimitConeDiagram q) ≫ (uliftOpIso B).hom := by
          unfold IndAmbient.liftCone
          simp only [Category.assoc]
      _ = (simplicialLeftConeOpIso (U.{u}.obj K)).inv ≫
            SSet.opFunctor.map (uliftLeftConeIso K).inv ≫
            (uliftOpIso (simplicialLeftCone K)).inv ≫
            (U.{u}.map (simplicialLeftConeOpIso K).hom ≫
              U.{u}.map ((simplicialLeftConeOpIso K).inv ≫ SSet.opFunctor.map q)) ≫
            (uliftOpIso B).hom := by
          rw [h1, oppositeLimitConeDiagram]
          simp only [Category.assoc]
      _ = (simplicialLeftConeOpIso (U.{u}.obj K)).inv ≫
            SSet.opFunctor.map (uliftLeftConeIso K).inv ≫
            (uliftOpIso (simplicialLeftCone K)).inv ≫
            (U.{u}.map (SSet.opFunctor.map q) ≫ (uliftOpIso B).hom) := by
          rw [← U.{u}.map_comp, Iso.hom_inv_id_assoc]
      _ = (simplicialLeftConeOpIso (U.{u}.obj K)).inv ≫
            SSet.opFunctor.map (uliftLeftConeIso K).inv ≫
            SSet.opFunctor.map (U.{u}.map q) := by
          rw [uliftOpIso_naturality, Iso.inv_hom_id_assoc]
      _ = oppositeLimitConeDiagram (liftLeftCone q) := by
          unfold oppositeLimitConeDiagram liftLeftCone
          rw [SSet.opFunctor.map_comp]
  rw [← hq]
  exact isColimitDiagram_iff_of_coneIso (uliftOpIso K).symm (uliftOpIso B).symm α hα _

/-! ### Direct section-space isomorphisms -/

private theorem sectionSpaceHomEquiv_eqToHom {E S B T : SSet.{v}} (p : E ⟶ S)
    {b₁ b₂ : B ⟶ S} (h : b₁ = b₂) (f : T ⟶ sectionSpace p b₁) :
    (sectionSpaceHomEquiv p b₂ T (f ≫ eqToHom (congrArg (sectionSpace p) h))).val =
      (sectionSpaceHomEquiv p b₁ T f).val := by
  subst h
  simp

private theorem uncurry_uliftExpComparison (B E : SSet.{u + 1}) :
    uncurry (simplicialULiftExpComparison.{u + 1, u + 2} B E) =
      Functor.LaxMonoidal.μ U.{u} B ((ihom B).obj E) ≫ U.{u}.map ((ihom.ev B).app E) := by
  have h := uncurry_map_simplicialULiftExpComparison (X := B) (Y := E) (𝟙 ((ihom B).obj E))
  simpa only [CategoryTheory.Functor.map_id, Category.id_comp, uncurry_id_eq_ev] using h

private theorem uliftExpComparison_post {B E S : SSet.{u + 1}} (p : E ⟶ S) :
    U.{u}.map ((ihom B).map p) ≫ simplicialULiftExpComparison.{u + 1, u + 2} B S =
      simplicialULiftExpComparison.{u + 1, u + 2} B E ≫ (ihom (U.{u}.obj B)).map (U.{u}.map p) := by
  apply uncurry_injective
  rw [uncurry_map_simplicialULiftExpComparison, uncurry_natural_right,
    uncurry_uliftExpComparison, Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← Category.id_comp ((ihom B).map p), uncurry_natural_right, uncurry_id_eq_ev]

private theorem uliftExpComparison_diagramPoint {B S : SSet.{u + 1}} (b : B ⟶ S) :
    U.{u}.map (functionSpaceDiagramPoint b) ≫ simplicialULiftExpComparison.{u + 1, u + 2} B S =
      (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom ≫ functionSpaceDiagramPoint (U.{u}.map b) := by
  apply uncurry_injective
  rw [uncurry_map_simplicialULiftExpComparison, uncurry_natural_left]
  have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have h3 := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint b (Δ[0] : SSet.{u + 1})
  have h4 := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint (U.{u}.map b) (Δ[0] : SSet.{u + 2})
  rw [h1, Category.id_comp] at h3
  rw [h2, Category.id_comp] at h4
  rw [h3, CategoryTheory.Functor.map_comp, ← Category.assoc,
    Functor.Monoidal.μ_fst, h4, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]

private def uliftSectionSpaceIso {E S B : SSet.{u + 1}} (p : E ⟶ S) (b : B ⟶ S) :
    U.{u}.obj (sectionSpace p b) ≅ sectionSpace (U.{u}.map p) (U.{u}.map b) := by
  let : PreservesLimitsOfShape WalkingCospan U.{u} := by
    unfold U SSet.uliftFunctor
    infer_instance
  let : IsIso (simplicialULiftExpComparison.{u + 1, u + 2} B E) :=
    isIso_simplicialULiftExpComparison B E
  let : IsIso (simplicialULiftExpComparison.{u + 1, u + 2} B S) :=
    isIso_simplicialULiftExpComparison B S
  let sq := ((IsPullback.of_hasPullback ((ihom B).map p) (functionSpaceDiagramPoint b)).map U.{u}).of_iso
    (Iso.refl _) (asIso (simplicialULiftExpComparison.{u + 1, u + 2} B E))
    (uliftStdIso.{u + 1, u + 2} ⦋0⦌) (asIso (simplicialULiftExpComparison.{u + 1, u + 2} B S))
    (Category.id_comp _).symm (Category.id_comp _).symm
    (uliftExpComparison_post p) (uliftExpComparison_diagramPoint b)
  exact sq.isoPullback

@[reassoc]
private theorem uliftSectionSpaceIso_hom_fst {E S B : SSet.{u + 1}} (p : E ⟶ S) (b : B ⟶ S) :
    (uliftSectionSpaceIso p b).hom ≫
        pullback.fst ((ihom (U.{u}.obj B)).map (U.{u}.map p)) (functionSpaceDiagramPoint (U.{u}.map b)) =
      U.{u}.map (pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b)) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} B E := by
  unfold uliftSectionSpaceIso
  exact (IsPullback.isoPullback_hom_fst _).trans (by simp)

private theorem uliftExpComparison_pre {D B E : SSet.{u + 1}} (i : D ⟶ B) :
    U.{u}.map ((pre i).app E) ≫ simplicialULiftExpComparison.{u + 1, u + 2} D E =
      simplicialULiftExpComparison.{u + 1, u + 2} B E ≫ (pre (U.{u}.map i)).app (U.{u}.obj E) := by
  apply uncurry_injective
  rw [uncurry_map_simplicialULiftExpComparison, uncurry_pre, uncurry_natural_left, uncurry_pre,
    ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, ← uncurry_eq,
    uncurry_uliftExpComparison, CategoryTheory.Functor.map_comp,
    ← Category.assoc, ← Category.assoc]
  congr 1
  exact (Functor.LaxMonoidal.μ_natural_left U.{u} i ((ihom B).obj E)).symm

private theorem uliftSectionSpaceIso_restriction {E S D B : SSet.{u + 1}} (p : E ⟶ S) (b : B ⟶ S)
    (i : D ⟶ B) :
    U.{u}.map (sectionSpaceRestriction i p b) ≫ (uliftSectionSpaceIso p (i ≫ b)).hom ≫
        eqToHom (congrArg (sectionSpace (U.{u}.map p)) (U.{u}.map_comp i b)) =
      (uliftSectionSpaceIso p b).hom ≫
        sectionSpaceRestriction (U.{u}.map i) (U.{u}.map p) (U.{u}.map b) := by
  apply pullback.hom_ext
  · have heq : ∀ {b₁ b₂ : U.{u}.obj D ⟶ U.{u}.obj S} (h : b₁ = b₂),
        eqToHom (congrArg (sectionSpace (U.{u}.map p)) h) ≫
          pullback.fst ((ihom (U.{u}.obj D)).map (U.{u}.map p)) (functionSpaceDiagramPoint b₂) =
        pullback.fst ((ihom (U.{u}.obj D)).map (U.{u}.map p)) (functionSpaceDiagramPoint b₁) := by
      intro b₁ b₂ h; subst h; simp
    rw [Category.assoc, Category.assoc, heq (U.{u}.map_comp i b), uliftSectionSpaceIso_hom_fst,
      ← CategoryTheory.Functor.map_comp_assoc]
    have hfst : sectionSpaceRestriction i p b ≫
        pullback.fst ((ihom D).map p) (functionSpaceDiagramPoint (i ≫ b)) =
        pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) ≫ (pre i).app E :=
      pullback.lift_fst ..
    rw [hfst, CategoryTheory.Functor.map_comp_assoc, uliftExpComparison_pre,
      ← uliftSectionSpaceIso_hom_fst_assoc]
    have hfst2 : sectionSpaceRestriction (U.{u}.map i) (U.{u}.map p) (U.{u}.map b) ≫
        pullback.fst ((ihom (U.{u}.obj D)).map (U.{u}.map p))
          (functionSpaceDiagramPoint (U.{u}.map i ≫ U.{u}.map b)) =
        pullback.fst ((ihom (U.{u}.obj B)).map (U.{u}.map p))
          (functionSpaceDiagramPoint (U.{u}.map b)) ≫ (pre (U.{u}.map i)).app (U.{u}.obj E) :=
      pullback.lift_fst ..
    rw [Category.assoc, hfst2]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

@[reassoc]
private theorem ulift_ι₀ (X : SSet.{u + 1}) :
    U.{u}.map (SSet.ι₀ (X := X)) ≫ (Functor.Monoidal.μIso U.{u} X Δ[1]).inv ≫
      (𝟙 (U.{u}.obj X) ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom) = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · have h1 : (Functor.Monoidal.μIso U.{u} X Δ[1]).inv ≫
        CartesianMonoidalCategory.fst (U.{u}.obj X) (U.{u}.obj Δ[1]) =
        U.{u}.map (CartesianMonoidalCategory.fst X Δ[1]) := by
      rw [Iso.inv_comp_eq]
      exact (Functor.Monoidal.μ_fst U.{u} X Δ[1]).symm
    rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.tensorHom_fst, Category.comp_id,
      h1, ← CategoryTheory.Functor.map_comp]
    simp [SSet.ι₀]
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

@[reassoc]
private theorem ulift_ι₁ (X : SSet.{u + 1}) :
    U.{u}.map (SSet.ι₁ (X := X)) ≫ (Functor.Monoidal.μIso U.{u} X Δ[1]).inv ≫
      (𝟙 (U.{u}.obj X) ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom) = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · have h1 : (Functor.Monoidal.μIso U.{u} X Δ[1]).inv ≫
        CartesianMonoidalCategory.fst (U.{u}.obj X) (U.{u}.obj Δ[1]) =
        U.{u}.map (CartesianMonoidalCategory.fst X Δ[1]) := by
      rw [Iso.inv_comp_eq]
      exact (Functor.Monoidal.μ_fst U.{u} X Δ[1]).symm
    rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.tensorHom_fst, Category.comp_id,
      h1, ← CategoryTheory.Functor.map_comp]
    simp [SSet.ι₁]
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

@[reassoc]
private theorem ι₀_ulift (X : SSet.{u + 1}) :
    SSet.ι₀ ≫ (𝟙 (U.{u}.obj X) ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
      (Functor.Monoidal.μIso U.{u} X Δ[1]).hom = U.{u}.map (SSet.ι₀ (X := X)) := by
  rw [← ulift_ι₀ X, Category.assoc, Category.assoc,
    ← Category.assoc (𝟙 (U.{u}.obj X) ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Iso.hom_inv_id, MonoidalCategory.id_tensorHom_id, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

@[reassoc]
private theorem ι₁_ulift (X : SSet.{u + 1}) :
    SSet.ι₁ ≫ (𝟙 (U.{u}.obj X) ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
      (Functor.Monoidal.μIso U.{u} X Δ[1]).hom = U.{u}.map (SSet.ι₁ (X := X)) := by
  rw [← ulift_ι₁ X, Category.assoc, Category.assoc,
    ← Category.assoc (𝟙 (U.{u}.obj X) ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Iso.hom_inv_id, MonoidalCategory.id_tensorHom_id, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem hasSimplicialHomotopyInverse_ulift_iff {X Y : SSet.{u + 1}} (f : X ⟶ Y) :
    HasSimplicialHomotopyInverse (U.{u}.map f) ↔ HasSimplicialHomotopyInverse f := by
  constructor
  · rintro ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩
    let g₀ := fullyFaithfulSSetULift.preimage g
    have hg₀ : U.{u}.map g₀ = g := fullyFaithfulSSetULift.map_preimage g
    let h₁ : X ⊗ Δ[1] ⟶ X := fullyFaithfulSSetULift.preimage
      ((Functor.Monoidal.μIso U.{u} X Δ[1]).inv ≫
        (𝟙 (U.{u}.obj X) ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom) ≫ H₁.h)
    let h₂ : Y ⊗ Δ[1] ⟶ Y := fullyFaithfulSSetULift.preimage
      ((Functor.Monoidal.μIso U.{u} Y Δ[1]).inv ≫
        (𝟙 (U.{u}.obj Y) ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom) ≫ H₂.h)
    refine ⟨g₀, ⟨mkHomotopy h₁ ?_ ?_⟩, ⟨mkHomotopy h₂ ?_ ?_⟩⟩
    · apply fullyFaithfulSSetULift.map_injective
      rw [CategoryTheory.Functor.map_comp, fullyFaithfulSSetULift.map_preimage,
        ulift_ι₀_assoc, H₁.h₀, CategoryTheory.Functor.map_comp, hg₀]
    · apply fullyFaithfulSSetULift.map_injective
      rw [CategoryTheory.Functor.map_comp, fullyFaithfulSSetULift.map_preimage,
        ulift_ι₁_assoc, H₁.h₁, CategoryTheory.Functor.map_id]
    · apply fullyFaithfulSSetULift.map_injective
      rw [CategoryTheory.Functor.map_comp, fullyFaithfulSSetULift.map_preimage,
        ulift_ι₀_assoc, H₂.h₀, CategoryTheory.Functor.map_comp, hg₀]
    · apply fullyFaithfulSSetULift.map_injective
      rw [CategoryTheory.Functor.map_comp, fullyFaithfulSSetULift.map_preimage,
        ulift_ι₁_assoc, H₂.h₁, CategoryTheory.Functor.map_id]
  · rintro ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩
    let h₁ : U.{u}.obj X ⊗ Δ[1] ⟶ U.{u}.obj X :=
      (𝟙 (U.{u}.obj X) ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
        (Functor.Monoidal.μIso U.{u} X Δ[1]).hom ≫ U.{u}.map H₁.h
    let h₂ : U.{u}.obj Y ⊗ Δ[1] ⟶ U.{u}.obj Y :=
      (𝟙 (U.{u}.obj Y) ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
        (Functor.Monoidal.μIso U.{u} Y Δ[1]).hom ≫ U.{u}.map H₂.h
    refine ⟨U.{u}.map g, ⟨mkHomotopy h₁ ?_ ?_⟩, ⟨mkHomotopy h₂ ?_ ?_⟩⟩
    · rw [ι₀_ulift_assoc, ← CategoryTheory.Functor.map_comp, H₁.h₀, CategoryTheory.Functor.map_comp]
    · rw [ι₁_ulift_assoc, ← CategoryTheory.Functor.map_comp, H₁.h₁, CategoryTheory.Functor.map_id]
    · rw [ι₀_ulift_assoc, ← CategoryTheory.Functor.map_comp, H₂.h₀, CategoryTheory.Functor.map_comp]
    · rw [ι₁_ulift_assoc, ← CategoryTheory.Functor.map_comp, H₂.h₁, CategoryTheory.Functor.map_id]

private def sectionSpacePullbackIso {E₁ E₂ S₁ S₂ B : SSet.{v}}
    {t : E₁ ⟶ E₂} {p₁ : E₁ ⟶ S₁} {p₂ : E₂ ⟶ S₂} {f : S₁ ⟶ S₂}
    (hpb : IsPullback t p₁ p₂ f) (b : B ⟶ S₁) :
    sectionSpace p₁ b ≅ sectionSpace p₂ (b ≫ f) where
  hom := (sectionSpaceHomEquiv p₂ (b ≫ f) (sectionSpace p₁ b)).symm
    ⟨(sectionSpaceHomEquiv p₁ b (sectionSpace p₁ b) (𝟙 _)).val ≫ t, by
      rw [Category.assoc, hpb.w, ← Category.assoc,
        (sectionSpaceHomEquiv p₁ b _ (𝟙 _)).property, Category.assoc]⟩
  inv := (sectionSpaceHomEquiv p₁ b (sectionSpace p₂ (b ≫ f))).symm
    ⟨hpb.lift (sectionSpaceHomEquiv p₂ (b ≫ f) (sectionSpace p₂ (b ≫ f)) (𝟙 _)).val
      (CartesianMonoidalCategory.fst B _ ≫ b)
      (by rw [(sectionSpaceHomEquiv p₂ (b ≫ f) _ (𝟙 _)).property, Category.assoc]),
      hpb.lift_snd ..⟩
  hom_inv_id := by
    apply (sectionSpaceHomEquiv p₁ b (sectionSpace p₁ b)).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    apply hpb.hom_ext
    · rw [Category.assoc, hpb.lift_fst, ← sectionSpaceHomEquiv_comp_parameter,
        Category.comp_id, Equiv.apply_symm_apply]
    · rw [Category.assoc, hpb.lift_snd, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
      exact (sectionSpaceHomEquiv p₁ b _ (𝟙 _)).property.symm
  inv_hom_id := by
    apply (sectionSpaceHomEquiv p₂ (b ≫ f) (sectionSpace p₂ (b ≫ f))).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, ← Category.assoc,
      ← sectionSpaceHomEquiv_comp_parameter, Category.comp_id, Equiv.apply_symm_apply, hpb.lift_fst]

private theorem sectionSpacePullbackIso_restriction {E₁ E₂ S₁ S₂ D B : SSet.{v}}
    {t : E₁ ⟶ E₂} {p₁ : E₁ ⟶ S₁} {p₂ : E₂ ⟶ S₂} {f : S₁ ⟶ S₂}
    (hpb : IsPullback t p₁ p₂ f) (b : B ⟶ S₁) (i : D ⟶ B) :
    sectionSpaceRestriction i p₁ b ≫ (sectionSpacePullbackIso hpb (i ≫ b)).hom ≫
        eqToHom (congrArg (sectionSpace p₂) (Category.assoc i b f)) =
      (sectionSpacePullbackIso hpb b).hom ≫ sectionSpaceRestriction i p₂ (b ≫ f) := by
  apply (sectionSpaceHomEquiv p₂ (i ≫ b ≫ f) (sectionSpace p₁ b)).injective
  apply Subtype.ext
  have hlhs : (sectionSpaceHomEquiv p₂ (i ≫ b ≫ f) (sectionSpace p₁ b)
      (sectionSpaceRestriction i p₁ b ≫ (sectionSpacePullbackIso hpb (i ≫ b)).hom ≫
        eqToHom (congrArg (sectionSpace p₂) (Category.assoc i b f)))).val =
      (D ◁ sectionSpaceRestriction i p₁ b) ≫
        (sectionSpaceHomEquiv p₁ (i ≫ b) _ (𝟙 _)).val ≫ t := by
    rw [← Category.assoc (sectionSpaceRestriction i p₁ b),
      sectionSpaceHomEquiv_eqToHom p₂ (Category.assoc i b f),
      sectionSpaceHomEquiv_comp_parameter]
    dsimp only [sectionSpacePullbackIso]
    rw [Equiv.apply_symm_apply]
  have hrhs : (sectionSpaceHomEquiv p₂ (i ≫ b ≫ f) (sectionSpace p₁ b)
      ((sectionSpacePullbackIso hpb b).hom ≫ sectionSpaceRestriction i p₂ (b ≫ f))).val =
      (i ▷ sectionSpace p₁ b) ≫
        (sectionSpaceHomEquiv p₁ b _ (𝟙 _)).val ≫ t := by
    rw [sectionSpaceHomEquiv_comp_restriction]
    dsimp only [sectionSpacePullbackIso]
    rw [Equiv.apply_symm_apply]
  rw [hlhs, hrhs, ← Category.assoc, ← sectionSpaceHomEquiv_comp_parameter,
    Category.comp_id, ← Category.id_comp (sectionSpaceRestriction i p₁ b),
    sectionSpaceHomEquiv_comp_restriction, Category.assoc]

private def sectionSpaceReindexIso {E S B₁ B₂ : SSet.{v}} (p : E ⟶ S) (e : B₁ ≅ B₂)
    (b : B₂ ⟶ S) :
    sectionSpace p b ≅ sectionSpace p (e.hom ≫ b) where
  hom := sectionSpaceRestriction e.hom p b
  inv := sectionSpaceRestriction e.inv p (e.hom ≫ b) ≫
    eqToHom (congrArg (sectionSpace p) (by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]))
  hom_inv_id := by
    apply (sectionSpaceHomEquiv p b (sectionSpace p b)).injective
    apply Subtype.ext
    rw [← Category.assoc, sectionSpaceHomEquiv_eqToHom p (by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]),
      sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpaceRestriction e.hom p b),
      sectionSpaceHomEquiv_comp_restriction, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  inv_hom_id := by
    apply (sectionSpaceHomEquiv p (e.hom ≫ b) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction,
      sectionSpaceHomEquiv_eqToHom p (by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]),
      ← Category.id_comp (sectionSpaceRestriction e.inv p (e.hom ≫ b)),
      sectionSpaceHomEquiv_comp_restriction, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      Iso.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- `spacesValueUniverseLift` preserves and reflects limit cones of any `(u + 1)`-small shape. -/
theorem isLimitDiagram_spacesValueUniverseLift_iff {K : SSet.{u + 1}}
    (q : simplicialLeftCone K ⟶ spaces.{u}) :
    IsLimitDiagram (liftLeftCone q ≫ spacesValueUniverseLift.{u}) ↔ IsLimitDiagram q := by
  rw [isLimitDiagram_iff_pointedSectionRestriction q,
    isLimitDiagram_iff_pointedSectionRestriction (liftLeftCone q ≫ spacesValueUniverseLift.{u})]
  rw [← hasSimplicialHomotopyInverse_ulift_iff
    (f := sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pointedSpacesProjection.{u} q)]
  let r₁ := U.{u}.map (sectionSpaceRestriction (simplicialLeftConeDiagram.app K)
    pointedSpacesProjection.{u} q)
  let r₂ := sectionSpaceRestriction (U.{u}.map (simplicialLeftConeDiagram.app K))
    (U.{u}.map pointedSpacesProjection.{u}) (U.{u}.map q)
  let r₃ := sectionSpaceRestriction (U.{u}.map (simplicialLeftConeDiagram.app K))
    pointedSpacesProjection.{u + 1} (U.{u}.map q ≫ spacesValueUniverseLift.{u})
  let r₄ := sectionSpaceRestriction (simplicialLeftConeDiagram.app (U.{u}.obj K))
    pointedSpacesProjection.{u + 1} (liftLeftCone q ≫ spacesValueUniverseLift.{u})
  let : (U.{u}.obj (sectionSpace pointedSpacesProjection.{u} q)).KanComplex :=
    (kanComplex_ulift_iff _).2 (kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection q)
  let : (U.{u}.obj (sectionSpace pointedSpacesProjection.{u}
      (simplicialLeftConeDiagram.app K ≫ q))).KanComplex :=
    (kanComplex_ulift_iff _).2 (kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection _)
  let : (sectionSpace pointedSpacesProjection.{u + 1}
      (U.{u}.map q ≫ spacesValueUniverseLift.{u})).KanComplex :=
    kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection _
  let : (sectionSpace pointedSpacesProjection.{u + 1}
      (U.{u}.map (simplicialLeftConeDiagram.app K) ≫ U.{u}.map q ≫ spacesValueUniverseLift.{u})).KanComplex :=
    kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection _
  let : (sectionSpace pointedSpacesProjection.{u + 1}
      (liftLeftCone q ≫ spacesValueUniverseLift.{u})).KanComplex :=
    kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection _
  let : (sectionSpace pointedSpacesProjection.{u + 1}
      (simplicialLeftConeDiagram.app (U.{u}.obj K) ≫ liftLeftCone q ≫ spacesValueUniverseLift.{u})).KanComplex :=
    kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection _
  let : (sectionSpace (U.{u}.map pointedSpacesProjection.{u}) (U.{u}.map q)).KanComplex :=
    kanComplex_of_iso' (uliftSectionSpaceIso pointedSpacesProjection.{u} q)
  let : (sectionSpace (U.{u}.map pointedSpacesProjection.{u})
      (U.{u}.map (simplicialLeftConeDiagram.app K) ≫ U.{u}.map q)).KanComplex :=
    kanComplex_of_iso' (uliftSectionSpaceIso pointedSpacesProjection.{u}
      (simplicialLeftConeDiagram.app K ≫ q) ≪≫
      eqToIso (congrArg (sectionSpace (U.{u}.map pointedSpacesProjection.{u}))
        (U.{u}.map_comp (simplicialLeftConeDiagram.app K) q)))
  have h12 : HasSimplicialHomotopyInverse r₁ ↔ HasSimplicialHomotopyInverse r₂ := by
    let aIso := uliftSectionSpaceIso pointedSpacesProjection.{u} q
    let bIso := uliftSectionSpaceIso pointedSpacesProjection.{u} (simplicialLeftConeDiagram.app K ≫ q) ≪≫
      eqToIso (congrArg (sectionSpace (U.{u}.map pointedSpacesProjection.{u}))
        (U.{u}.map_comp (simplicialLeftConeDiagram.app K) q))
    have w : r₁ ≫ bIso.hom = aIso.hom ≫ r₂ := by
      simpa only [aIso, bIso, Iso.trans_hom, eqToIso.hom, Category.assoc] using
        uliftSectionSpaceIso_restriction pointedSpacesProjection.{u} q (simplicialLeftConeDiagram.app K)
    constructor
    · exact fun h ↦ hasSimplicialHomotopyInverse_of_iso_square r₁ r₂ aIso.hom bIso.hom w h
    · exact fun h ↦ hasSimplicialHomotopyInverse_of_iso_square r₂ r₁ aIso.inv bIso.inv
        (by
          calc r₂ ≫ bIso.inv = aIso.inv ≫ (aIso.hom ≫ r₂) ≫ bIso.inv := by simp
            _ = aIso.inv ≫ (r₁ ≫ bIso.hom) ≫ bIso.inv := by rw [w]
            _ = aIso.inv ≫ r₁ := by simp) h
  have h23 : HasSimplicialHomotopyInverse r₂ ↔ HasSimplicialHomotopyInverse r₃ := by
    have hpb := isPullback_pointedSpacesValueUniverseLift.{u}
    let aIso := sectionSpacePullbackIso hpb (U.{u}.map q)
    let bIso := sectionSpacePullbackIso hpb (U.{u}.map (simplicialLeftConeDiagram.app K) ≫ U.{u}.map q) ≪≫
      eqToIso (congrArg (sectionSpace pointedSpacesProjection.{u + 1})
        (Category.assoc (U.{u}.map (simplicialLeftConeDiagram.app K)) (U.{u}.map q)
          spacesValueUniverseLift.{u}))
    have w : r₂ ≫ bIso.hom = aIso.hom ≫ r₃ := by
      simpa only [aIso, bIso, Iso.trans_hom, eqToIso.hom, Category.assoc] using
        sectionSpacePullbackIso_restriction hpb (U.{u}.map q)
          (U.{u}.map (simplicialLeftConeDiagram.app K))
    constructor
    · exact fun h ↦ hasSimplicialHomotopyInverse_of_iso_square r₂ r₃ aIso.hom bIso.hom w h
    · exact fun h ↦ hasSimplicialHomotopyInverse_of_iso_square r₃ r₂ aIso.inv bIso.inv
        (by
          calc r₃ ≫ bIso.inv = aIso.inv ≫ (aIso.hom ≫ r₃) ≫ bIso.inv := by simp
            _ = aIso.inv ≫ (r₂ ≫ bIso.hom) ≫ bIso.inv := by rw [w]
            _ = aIso.inv ≫ r₂ := by simp) h
  have h34 : HasSimplicialHomotopyInverse r₃ ↔ HasSimplicialHomotopyInverse r₄ := by
    let e := uliftLeftConeIso K
    have hl : e.inv ≫ U.{u}.map q ≫ spacesValueUniverseLift.{u} =
        liftLeftCone q ≫ spacesValueUniverseLift.{u} := by
      change (uliftLeftConeIso K).inv ≫ U.{u}.map q ≫ spacesValueUniverseLift.{u} =
        ((uliftLeftConeIso K).inv ≫ U.{u}.map q) ≫ spacesValueUniverseLift.{u}
      rw [Category.assoc]
    let aIso : sectionSpace pointedSpacesProjection.{u + 1} (U.{u}.map q ≫ spacesValueUniverseLift.{u}) ≅
        sectionSpace pointedSpacesProjection.{u + 1}
          (liftLeftCone q ≫ spacesValueUniverseLift.{u}) :=
      sectionSpaceReindexIso pointedSpacesProjection.{u + 1} e.symm
        (U.{u}.map q ≫ spacesValueUniverseLift.{u}) ≪≫
        eqToIso (congrArg (sectionSpace pointedSpacesProjection.{u + 1}) hl)
    have hbase : simplicialLeftConeDiagram.app (U.{u}.obj K) ≫
        (liftLeftCone q ≫ spacesValueUniverseLift.{u}) =
        U.{u}.map (simplicialLeftConeDiagram.app K) ≫ (U.{u}.map q ≫ spacesValueUniverseLift.{u}) := by
      rw [← Category.assoc, liftLeftCone_diagram, CategoryTheory.Functor.map_comp, Category.assoc]
    let bIso : sectionSpace pointedSpacesProjection.{u + 1}
        (U.{u}.map (simplicialLeftConeDiagram.app K) ≫ U.{u}.map q ≫ spacesValueUniverseLift.{u}) ≅
        sectionSpace pointedSpacesProjection.{u + 1}
          (simplicialLeftConeDiagram.app (U.{u}.obj K) ≫ liftLeftCone q ≫ spacesValueUniverseLift.{u}) :=
      eqToIso (congrArg (sectionSpace pointedSpacesProjection.{u + 1}) hbase.symm)
    have w : r₃ ≫ bIso.hom = aIso.hom ≫ r₄ := by
      apply (sectionSpaceHomEquiv pointedSpacesProjection.{u + 1} _ _).injective
      apply Subtype.ext
      have hcomm : simplicialLeftConeDiagram.app (U.{u}.obj K) ≫ e.inv =
          U.{u}.map (simplicialLeftConeDiagram.app K) := by
        rw [Iso.comp_inv_eq]
        exact (uliftLeftConeIso_inr K).symm
      have hlhs : (sectionSpaceHomEquiv pointedSpacesProjection.{u + 1} _ _ (r₃ ≫ bIso.hom)).val =
          (U.{u}.map (simplicialLeftConeDiagram.app K) ▷ _) ≫
            (sectionSpaceHomEquiv pointedSpacesProjection.{u + 1} _ _ (𝟙 _)).val := by
        change (sectionSpaceHomEquiv pointedSpacesProjection.{u + 1} _ _
          (r₃ ≫ eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u + 1}) hbase.symm))).val = _
        rw [sectionSpaceHomEquiv_eqToHom pointedSpacesProjection.{u + 1} hbase.symm,
          ← Category.id_comp r₃, sectionSpaceHomEquiv_comp_restriction]
      have hrhs : (sectionSpaceHomEquiv pointedSpacesProjection.{u + 1} _ _ (aIso.hom ≫ r₄)).val =
          (simplicialLeftConeDiagram.app (U.{u}.obj K) ▷ _) ≫ (e.inv ▷ _) ≫
            (sectionSpaceHomEquiv pointedSpacesProjection.{u + 1} _ _ (𝟙 _)).val := by
        rw [sectionSpaceHomEquiv_comp_restriction]
        change (simplicialLeftConeDiagram.app (U.{u}.obj K) ▷ _) ≫
          (sectionSpaceHomEquiv pointedSpacesProjection.{u + 1} _ _
            (sectionSpaceRestriction e.inv pointedSpacesProjection.{u + 1}
              (U.{u}.map q ≫ spacesValueUniverseLift.{u}) ≫
              eqToHom (congrArg (sectionSpace pointedSpacesProjection.{u + 1}) hl))).val = _
        rw [sectionSpaceHomEquiv_eqToHom pointedSpacesProjection.{u + 1} hl,
          ← Category.id_comp (sectionSpaceRestriction e.inv _ _),
          sectionSpaceHomEquiv_comp_restriction]
      rw [hlhs, hrhs, ← hcomm, MonoidalCategory.comp_whiskerRight, Category.assoc]
    constructor
    · exact fun h ↦ hasSimplicialHomotopyInverse_of_iso_square r₃ r₄ aIso.hom bIso.hom w h
    · exact fun h ↦ hasSimplicialHomotopyInverse_of_iso_square r₄ r₃ aIso.inv bIso.inv
        (by
          calc r₄ ≫ bIso.inv = aIso.inv ≫ (aIso.hom ≫ r₄) ≫ bIso.inv := by simp
            _ = aIso.inv ≫ (r₃ ≫ bIso.hom) ≫ bIso.inv := by rw [w]
            _ = aIso.inv ≫ r₃ := by simp) h
  exact (h12.trans (h23.trans h34)).symm

set_option backward.isDefEq.respectTransparency false in
/-- `spacesValueUniverseLift` preserves all `u`-small (in fact all `(u + 1)`-small) limits. -/
theorem preservesSmallLimits_spacesValueUniverseLift :
    PreservesSmallLimits.{u} spacesValueUniverseLift.{u} := by
  let : (U.{u}.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff spaces.{u}).2 inferInstance
  intro K hK q hq
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦ by
    let : Small.{u} (K.obj d) := hK d
    exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{u + 1}.symm)
  let K₀ : SSet.{u + 1} := FunctorToTypes.shrink.{u + 1} K
  let e : U.{u}.obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u + 1, u + 2} K
  let q' : simplicialLeftCone (U.{u}.obj K₀) ⟶ U.{u}.obj spaces.{u} :=
    simplicialLeftConeFunctor.map e.hom ≫ q
  have hq' : IsLimitDiagram q' :=
    (isLimitDiagram_restrict_iff_of_op_cofinal
      (isCofinal_of_isIso (SSet.opFunctor.map e.hom)) q).1 hq
  let q₀ : simplicialLeftCone K₀ ⟶ spaces.{u} :=
    fullyFaithfulSSetULift.preimage ((uliftLeftConeIso K₀).hom ≫ q')
  have hq₀ : liftLeftCone q₀ = q' := by
    rw [liftLeftCone, fullyFaithfulSSetULift.map_preimage, Iso.inv_hom_id_assoc]
  have hq₀Lim : IsLimitDiagram q₀ := (isLimitDiagram_liftLeftCone_iff q₀).1 (hq₀.symm ▸ hq')
  have hRes : IsLimitDiagram (q' ≫ spacesValueUniverseLift.{u}) := by
    rw [← hq₀]
    exact (isLimitDiagram_spacesValueUniverseLift_iff q₀).2 hq₀Lim
  have hcomp : simplicialLeftConeFunctor.map e.hom ≫ (q ≫ spacesValueUniverseLift.{u}) =
      q' ≫ spacesValueUniverseLift.{u} := by
    rw [Category.assoc]
  exact (isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (SSet.opFunctor.map e.hom)) (q ≫ spacesValueUniverseLift.{u})).2
      (hcomp ▸ hRes)

set_option backward.isDefEq.respectTransparency false in
/-- Every large-space-valued sheaf `F : X↑ᵒᵖ ⟶ spaces.{u + 1}` with essentially `u`-small values
factors up to homotopy through `spacesValueUniverseLift` via a small-space-valued sheaf
`F₀ : Xᵒᵖ ⟶ spaces.{u}` preserving `u`-small limits. -/
theorem exists_smallSpaceSheafFactorization_of_essentiallySmall {X : SSet.{u + 1}}
    (F : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op ⟶ spaces.{u + 1})
    (hLim : PreservesSmallLimits.{u} F)
    (hSmall : ∀ x : X _⦋0⦌,
      IsEssentiallySmallSpace.{u}
        (spaces.vertexEquiv (F.app (op ⦋0⦌) (opObjEquiv.symm (ULift.up x)))).obj) :
    ∃ F₀ : X.op ⟶ spaces.{u}, PreservesSmallLimits.{u} F₀ ∧
      AreHomotopic ((SSet.uliftFunctor.{u + 2, u + 1}).map F₀ ≫ spacesValueUniverseLift.{u}) F := by
  obtain ⟨F₀, hHom⟩ := exists_smallSpaceFactorization_of_essentiallySmall (A := X.op) F
    (fun y ↦ hSmall (opObjEquiv y))
  refine ⟨F₀, ?_, hHom⟩
  have hPres : PreservesSmallLimits.{u} (U.{u}.map F₀ ≫ spacesValueUniverseLift.{u}) :=
    (preservesSmallLimits_iff_of_areHomotopic hHom).2 hLim
  intro K hK q hq
  let : FunctorToTypes.Small.{u} (U.{u}.obj K) := IndAmbient.small_lift.{u + 1, u + 2, u} K
  have hqLift : IsLimitDiagram (liftLeftCone q) := (isLimitDiagram_liftLeftCone_iff q).2 hq
  have h1 : IsLimitDiagram (liftLeftCone q ≫ U.{u}.map F₀ ≫ spacesValueUniverseLift.{u}) :=
    hPres (liftLeftCone q) hqLift
  have h2 : liftLeftCone q ≫ U.{u}.map F₀ ≫ spacesValueUniverseLift.{u} =
      liftLeftCone (q ≫ F₀) ≫ spacesValueUniverseLift.{u} := by
    simp [liftLeftCone, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [h2] at h1
  exact (isLimitDiagram_spacesValueUniverseLift_iff (q ≫ F₀)).1 h1

end

end HigherToposTheory
