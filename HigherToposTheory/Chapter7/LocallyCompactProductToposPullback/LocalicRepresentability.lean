module

public import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback.SubterminalFinality
public import HigherToposTheory.Chapter7.ClosedSubtoposSubterminals

import HigherToposTheory.Chapter2.NCategoryTruncation
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.ColimitPreservingFunctorPresentability
import HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.IndAmbientArrows
import HigherToposTheory.Chapter5.LocalizationUniversalProperty
import HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter6.DiscreteEssentialImageLevelShift
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.NTopoi
import HigherToposTheory.Chapter6.ZeroTopoiGeometricMorphisms
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter7.RTopMappingSpaces
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter6.ZeroToposTheorem

/-!
# `0`-truncatedness and frame-homomorphism injectivity for `Shv(X)` in `RTop`

Internal support module for
`HigherToposTheory/Chapter7/LocallyCompactProductToposPullback.lean` (HTT Proposition 7.3.1.11).

Establishes:
1. `isTruncatedObject_zero_sheavesOfSpace_rTop`: for every `u`-small topological space `X`,
   `Shv(X)` is a `0`-truncated object of `rTop.{u}` (mapping spaces into `Shv(X)` are `0`-truncated).
2. `areHomotopic_of_geometricMorphismFrameHom_eq`: geometric morphisms `Z ⟶ Shv(X)` are
   determined up to homotopy by their induced frame homomorphism `Opens X →_Frm SubterminalClass Z`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open CartesianMonoidalCategory
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.CellLikeShapeEquivalence
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial leftMappingSpace rightMappingSpace rightMappingSpace_kanComplex
    HasSimplicialHomotopyInverse)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial Topology CategoryTheory.Prod

universe u v

namespace HigherToposTheory.LocallyCompactProductToposPullback

noncomputable section

section ZeroTruncatedSheafTopos

variable {Z : SSet.{u + 1}}

theorem small_opens_local (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    Small.{u} (Opens X) :=
  small_of_injective (β := Set X) (f := fun U ↦ (U : Set X)) SetLike.coe_injective

/-- A `u`-small partial order isomorphic to `Opens X`. -/
structure OpensSmall (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] : Type u where
  /-- The underlying shrunk element. -/
  down : @Shrink.{u} (Opens X) (small_opens_local X)

def opensSmallEquiv (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    OpensSmall X ≃ Opens X :=
  letI := small_opens_local X
  { toFun := fun a ↦ (equivShrink (Opens X)).symm a.down
    invFun := fun U ↦ ⟨equivShrink (Opens X) U⟩
    left_inv := fun ⟨a⟩ ↦ congrArg OpensSmall.mk (Equiv.apply_symm_apply _ a)
    right_inv := fun U ↦ Equiv.symm_apply_apply _ U }

instance opensSmallPartialOrder (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    PartialOrder (OpensSmall X) :=
  PartialOrder.lift (opensSmallEquiv X) (opensSmallEquiv X).injective

def opensSmallOrderIso (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    OpensSmall X ≃o Opens X where
  toEquiv := opensSmallEquiv X
  map_rel_iff' := Iff.rfl

/-- The isomorphism `ulift(nerve (OpensSmall X))ᵒᵖ ≅ nerve (Opens X)ᵒᵖ`. -/
def nerveOpOpensIso (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve (OpensSmall X)).op ≅ nerve (Opens X)ᵒᵖ :=
  (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso (OpensSmall X)).symm ≪≫
    NatIso.ofComponents (fun n ↦ Equiv.toIso
      { toFun := fun x ↦ x.down ⋙ (opensSmallOrderIso X).monotone.functor.op
        invFun := fun y ↦ ULift.up (y ⋙ (opensSmallOrderIso X).symm.monotone.functor.op)
        left_inv := fun x ↦ by
          apply ULift.ext
          refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
          exact congrArg op ((opensSmallOrderIso X).symm_apply_apply _)
        right_inv := fun y ↦ by
          refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
          exact congrArg op ((opensSmallOrderIso X).apply_symm_apply _) })
      (fun _ ↦ by
        ext x
        rfl)

theorem nerveOpOpensIso_hom_app_zero (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (v : OpensSmall X) :
    (nerveOpOpensIso X).hom.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm (nerveVertex v))) =
      posetOpVertex (opensSmallOrderIso X v) :=
  ComposableArrows.ext₀ rfl

def preIso {A B : SSet.{v}} (e : A ≅ B) (D : SSet.{v}) :
    (ihom A).obj D ≅ (ihom B).obj D where
  hom := (pre e.inv).app D
  inv := (pre e.hom).app D
  hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id]; rfl
  inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id]; rfl

/-- The canonical isomorphism identifying `PresheafAmbient.presheaves (nerve (OpensSmall X))`
with the presheaf ∞-category `Fun(nerve (Opens X)ᵒᵖ, spaces)`. -/
def opensPresheavesIso (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    PresheafAmbient.presheaves.{u, u + 1} (nerve (OpensSmall X)) ≅
      (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} :=
  uliftFunctorSelfIso.{u + 1} (printedPresheaves (nerve (OpensSmall X))) ≪≫
    preIso (nerveOpOpensIso X) spaces.{u}

private theorem nerveOpOpensIso_inv_posetOpVertex (X : Type (u + 1)) [TopologicalSpace X]
    [Small.{u} X] (U : Opens X) :
    (nerveOpOpensIso X).inv.app (op ⦋0⦌) (posetOpVertex U) =
      ULift.up (SSet.opObjEquiv.symm (nerveVertex ((opensSmallOrderIso X).symm U))) := by
  dsimp only [nerveOpOpensIso, Iso.trans_inv, NatTrans.comp_app, types_comp_apply]
  apply ULift.ext
  apply SSet.opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply ComposableArrows.ext₀
  rfl

private theorem yonedaRestriction_app_zero {A : SSet.{u}} {Z : SSet.{u + 1}}
    (F : PresheafAmbient.presheaves.{u, u + 1} A ⟶ Z)
    (hF : functionSpaceVertexEquiv _ Z F ∈
      (PresheafAmbient.colimitPreservingFunctors.{u, u + 1} A Z).obj (op ⦋0⦌)) :
    (PresheafAmbient.yonedaRestriction.{u, u + 1} A Z).app (op ⦋0⦌) ⟨_, hF⟩ =
      functionSpaceVertexEquiv _ Z (PresheafAmbient.yoneda.{u, u + 1} A ≫ F) := by
  rw [PresheafAmbient.yonedaRestriction_eq]
  exact functionSpaceVertexEquiv_pre (PresheafAmbient.yoneda.{u, u + 1} A) F

private theorem opensYoneda_app_eq (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (u : (nerve (OpensSmall X)) _⦋0⦌) :
    (PresheafAmbient.yoneda.{u, u + 1} (nerve (OpensSmall X))).app (op ⦋0⦌)
        (ULift.up (ULift.up u)) =
      ULift.up (printedYonedaVertex u) := rfl

private def presheavesToOpensIso (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    presheaves (nerve (OpensSmall X)) ≅ (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} :=
  preIso (nerveOpOpensIso X) spaces.{u}

private theorem opensPresheavesIso_hom_ulift (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (x : (presheaves (nerve (OpensSmall X))) _⦋0⦌) :
    (opensPresheavesIso X).hom.app (op ⦋0⦌) (ULift.up x) =
      (presheavesToOpensIso X).hom.app (op ⦋0⦌) x := rfl

private theorem kanValue_pullback_openSubterminal (X : Type (u + 1)) [TopologicalSpace X]
    [Small.{u} X] (U : Opens X) (v : (nerve (OpensSmall X)) _⦋0⦌) :
    (presheaves.kanValue
        ((presheavesToOpensIso X).inv.app (op ⦋0⦌)
          ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) (openSubterminal U))) v).obj =
      sheafSections (openSubterminal U) (opensSmallOrderIso X (v.obj 0)) := by
  let V : Opens X := opensSmallOrderIso X (v.obj 0)
  dsimp only [presheaves.kanValue, sheafSections, sheafValue, presheavesToOpensIso, preIso]
  have hv1 : (presheaves.vertexEquiv (nerve (OpensSmall X))
      (((pre (nerveOpOpensIso X).hom).app spaces.{u}).app (op ⦋0⦌)
        ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) (openSubterminal U)))).app (op ⦋0⦌)
      (ULift.up (SSet.opObjEquiv.symm v)) =
      ((functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}).symm
        ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) (openSubterminal U))).app (op ⦋0⦌)
        ((nerveOpOpensIso X).hom.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm v))) := by
    change ((functionSpaceVertexEquiv _ spaces.{u}).symm
        (((pre (nerveOpOpensIso X).hom).app spaces.{u}).app (op ⦋0⦌) _)).app (op ⦋0⦌) _ = _
    rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u})
        ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) (openSubterminal U)),
      functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    rfl
  have hv2 : (nerveOpOpensIso X).hom.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm v)) =
      posetOpVertex V := by
    have hEq : v = nerveVertex ((opensSmallOrderIso X).symm V) := by
      apply ComposableArrows.ext₀
      exact ((opensSmallOrderIso X).symm_apply_apply (v.obj 0)).symm
    rw [hEq, ← nerveOpOpensIso_inv_posetOpVertex X V]
    exact ConcreteCategory.congr_hom (congr_app (nerveOpOpensIso X).inv_hom_id (op ⦋0⦌)) _
  dsimp only [presheaves.liftedVertex]
  exact congrArg (fun x ↦ (HigherToposTheory.spaces.vertexEquiv x).obj)
    (hv1.trans (congrArg _ hv2))

private def mapHomotopyCategory_iso_transport {A B : SSet.{v}} (F : A ⟶ B)
    {x y : A _⦋0⦌} {x' y' : B _⦋0⦌}
    (hx : x' = F.app (op ⦋0⦌) x) (hy : F.app (op ⦋0⦌) y = y')
    (iso : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    HomotopyCategory.mk x' ≅ HomotopyCategory.mk y' := by
  subst hx; subst hy
  exact (mapHomotopyCategory F).mapIso iso

private theorem subterminalPresheaf_nonempty_iso_of_supportSieve_eq {C : SSet.{u}} [C.Quasicategory]
    {x y : (presheaves C) _⦋0⦌}
    (hx : IsTruncatedObject (-1) x) (hy : IsTruncatedObject (-1) y)
    (h : presheaves.supportSieve x = presheaves.supportSieve y) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  have hq : presheaves.subterminalPresheafClass x hx = presheaves.subterminalPresheafClass y hy := by
    apply (presheaves.subterminalPresheafClassesEquivSieve C).injective
    exact h
  exact Quotient.exact hq

/-- Every representable presheaf on `Opens X` is equivalent (already in presheaves) to the
corresponding `openSubterminal U` sheaf. -/
theorem opensYoneda_iso_openSubterminal (X : Type (u + 1)) [TopologicalSpace X]
    [Small.{u} X] (u : (nerve (OpensSmall X)) _⦋0⦌) :
    let : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    let U : Opens X := opensSmallOrderIso X (u.obj 0)
    let yU : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}) _⦋0⦌ :=
      (opensPresheavesIso X).hom.app (op ⦋0⦌)
        ((PresheafAmbient.yoneda.{u, u + 1} (nerve (OpensSmall X))).app (op ⦋0⦌)
          (ULift.up (ULift.up u)))
    Nonempty (HomotopyCategory.mk yU ≅
      HomotopyCategory.mk ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) (openSubterminal U))) := by
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let A := nerve (OpensSmall X)
  let : A.Quasicategory := (isNCategory_zero_nerve (OpensSmall X)).quasicategory
  let : (presheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let U : Opens X := opensSmallOrderIso X (u.obj 0)
  have hY := printedYonedaVertex_isTruncated_and_support (isNCategory_zero_nerve (OpensSmall X)) u
  let ePre : presheaves A ≅ (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} := presheavesToOpensIso X
  let sU : (presheaves A) _⦋0⦌ :=
    ePre.inv.app (op ⦋0⦌) ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) (openSubterminal U))
  have hsU_trunc : IsTruncatedObject (-1) sU := by
    have hShv : IsTruncatedObject (-1)
        ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) (openSubterminal U)) := by
      have hι : IsLeftExact (sheavesOfSpace X spaces.{u}).ι := by
        obtain ⟨a, ha, _⟩ := exists_leftAdjoint_sheavesOfSpace_ι X
        exact (isLeftExact_iff_preservesFiniteLimitDiagrams
          (IsInfinityTopos.admitsFiniteColimits_op (isInfinityTopos_sheavesOfSpace X)) _).2
          fun _ _ q hq ↦ ha.isLimitDiagram_comp q hq
      exact hι.isTruncatedObject_map
        (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
          (IsInfinityTopos.admitsFiniteColimits_op (isInfinityTopos_sheavesOfSpace X)))
        (-1) (isTruncatedObject_openSubterminal U)
    exact (isLeftExact_of_isIso ePre.inv).isTruncatedObject_map
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
        (admitsFiniteColimits_op_functorSpaces _)) (-1) hShv
  have hsU_supp : presheaves.supportSieve sU = presheaves.supportSieve (printedYonedaVertex u) := by
    apply InfinitySieve.ext
    intro c
    obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
    change (presheaves.supportSieve sU).obj (HomotopyCategory.mk v) ↔
      (presheaves.supportSieve (printedYonedaVertex u)).obj (HomotopyCategory.mk v)
    rw [presheaves.supportSieve_obj_mk, hY.2 v]
    let V : Opens X := opensSmallOrderIso X (v.obj 0)
    have hVal : (presheaves.kanValue sU v).obj = sheafSections (openSubterminal U) V :=
      kanValue_pullback_openSubterminal X U v
    rw [hVal, nonempty_sheafSections_openSubterminal_iff]
    constructor
    · intro hVU
      have hvu : v.obj 0 ≤ u.obj 0 := (opensSmallOrderIso X).le_iff_le.1 hVU
      let e : A.Edge v u := CategoryTheory.nerve.homEquiv.symm (homOfLE hvu)
      exact ⟨homMk e⟩
    · rintro ⟨f⟩
      obtain ⟨e⟩ := (nonempty_homotopyHom_iff_nonempty_edge v u).1 ⟨f⟩
      have hvu : v.obj 0 ≤ u.obj 0 := leOfHom (CategoryTheory.nerve.homEquiv e)
      exact (opensSmallOrderIso X).monotone hvu
  have hIsoPre : Nonempty (HomotopyCategory.mk (printedYonedaVertex u) ≅ HomotopyCategory.mk sU) :=
    subterminalPresheaf_nonempty_iso_of_supportSieve_eq hY.1 hsU_trunc hsU_supp.symm
  obtain ⟨iso⟩ := hIsoPre
  have hMapY : (opensPresheavesIso X).hom.app (op ⦋0⦌)
      ((PresheafAmbient.yoneda.{u, u + 1} A).app (op ⦋0⦌) (ULift.up (ULift.up u))) =
      ePre.hom.app (op ⦋0⦌) (printedYonedaVertex u) :=
    (congrArg ((opensPresheavesIso X).hom.app (op ⦋0⦌)) (opensYoneda_app_eq X u)).trans
      (opensPresheavesIso_hom_ulift X (printedYonedaVertex u))
  have hMapS : ePre.hom.app (op ⦋0⦌) sU =
      (sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) (openSubterminal U) :=
    ConcreteCategory.congr_hom (congr_app ePre.inv_hom_id (op ⦋0⦌)) _
  exact ⟨mapHomotopyCategory_iso_transport ePre.hom hMapY hMapS iso⟩

theorem opensPresheavesIso_hom_yoneda (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (u : OpensSmall X) :
    (opensPresheavesIso X).hom.app (op ⦋0⦌)
        ((PresheafAmbient.yoneda.{u, u + 1} (nerve (OpensSmall X))).app (op ⦋0⦌)
          (ULift.up (ULift.up (nerveVertex u)))) =
      (preIso (nerveOpOpensIso X) spaces.{u}).hom.app (op ⦋0⦌)
        (printedYonedaVertex (nerveVertex u)) :=
  (congrArg ((opensPresheavesIso X).hom.app (op ⦋0⦌)) (opensYoneda_app_eq X (nerveVertex u))).trans
    (opensPresheavesIso_hom_ulift X (printedYonedaVertex (nerveVertex u)))

/-- Applying sheafification to a representable presheaf on `Opens X` recovers `openSubterminal U`. -/
theorem sheafification_opensYoneda_iso_openSubterminal (X : Type (u + 1))
    [TopologicalSpace X] [Small.{u} X]
    {a : (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    (ha : IsQuasicategoryLeftAdjoint a (sheavesOfSpace X spaces.{u}).ι)
    (u : (nerve (OpensSmall X)) _⦋0⦌) :
    let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
      quasicategory_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace X)
    let U : Opens X := opensSmallOrderIso X (u.obj 0)
    let yU : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}) _⦋0⦌ :=
      (opensPresheavesIso X).hom.app (op ⦋0⦌)
        ((PresheafAmbient.yoneda.{u, u + 1} (nerve (OpensSmall X))).app (op ⦋0⦌)
          (ULift.up (ULift.up u)))
    Nonempty (HomotopyCategory.mk (a.app (op ⦋0⦌) yU) ≅
      HomotopyCategory.mk (openSubterminal U)) := by
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    quasicategory_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace X)
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨isoY⟩ := opensYoneda_iso_openSubterminal X u
  obtain ⟨adj⟩ := ha.nonempty_adjunction
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (sheafObjects X spaces.{u})).ordinary
  have : (mapHomotopyCategory (sheavesOfSpace X spaces.{u}).ι).Full := ff.full
  have : (mapHomotopyCategory (sheavesOfSpace X spaces.{u}).ι).Faithful := ff.faithful
  have : IsIso adj.counit := adj.counit_isIso_of_R_fully_faithful
  have hIsoApp : IsIso (adj.counit.app (HomotopyCategory.mk
      (openSubterminal (opensSmallOrderIso X (u.obj 0))))) :=
    NatIso.isIso_app_of_isIso adj.counit _
  exact ⟨(mapHomotopyCategory a).mapIso isoY ≪≫
    @asIso _ _ _ _ (adj.counit.app (HomotopyCategory.mk (openSubterminal (opensSmallOrderIso X (u.obj 0))))) hIsoApp⟩

/-- Every right mapping space between geometric morphisms `Z ⟶ Shv(X)` is `(-1)`-truncated. -/
private theorem isHomotopyTruncated_neg_one_rightMappingSpace_geometricMorphisms_sheavesOfSpace
    {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (x y : (geometricMorphisms Z (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌) :
    letI : (geometricMorphisms Z (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory := by
      let : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
      let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
        quasicategory_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace X)
      let : ((ihom Z).obj (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).Quasicategory :=
        functorSimplicialSet_quasicategory _ _
      exact fullSubcategory_quasicategory _
    IsHomotopyTruncated (-1) (rightMappingSpace x y) := by
  let Shv := (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
  let : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
  let : Shv.Quasicategory := quasicategory_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace X)
  let : ((ihom Z).obj Shv).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom Shv).obj Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (geometricMorphisms Z Shv : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let g₂ := (functionSpaceVertexEquiv Z Shv).symm x.val
  let g₁ := (functionSpaceVertexEquiv Z Shv).symm y.val
  obtain ⟨f₂, hf₂, hlex₂⟩ := isGeometricPushforward_vertex x
  obtain ⟨f₁, hf₁, hlex₁⟩ := isGeometricPushforward_vertex y
  have hffSub := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    (geometricMorphisms Z Shv).ι).1 (isFullyFaithful_fullSubcategory_ι _) x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace ((geometricMorphisms Z Shv).ι.app (op ⦋0⦌) x)
      ((geometricMorphisms Z Shv).ι.app (op ⦋0⦌) y)).KanComplex := rightMappingSpace_kanComplex _ _
  rw [isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hffSub]
  have hx : (geometricMorphisms Z Shv).ι.app (op ⦋0⦌) x = functionSpaceVertexEquiv Z Shv g₂ :=
    (Equiv.apply_symm_apply _ _).symm
  have hy : (geometricMorphisms Z Shv).ι.app (op ⦋0⦌) y = functionSpaceVertexEquiv Z Shv g₁ :=
    (Equiv.apply_symm_apply _ _).symm
  rw [hx, hy, isHomotopyTruncated_rightMappingSpace_adjunction_iff hf₁ hf₂ (-1),
    isHomotopyTruncated_leftMappingSpace_iff_rightMappingSpace]
  obtain ⟨a, ha, _⟩ := exists_leftAdjoint_sheavesOfSpace_ι X
  let P := (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom P).obj Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hLoc : IsLocalizationFunctor a := isLocalizationFunctor_of_leftAdjoint_fullSubcategory _ ha
  have hffPreA := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    ((pre a).app Z)).1 (hLoc.precomposition_isFullyFaithful Z)
    (functionSpaceVertexEquiv Shv Z f₁) (functionSpaceVertexEquiv Shv Z f₂)
  let : (rightMappingSpace (functionSpaceVertexEquiv Shv Z f₁)
      (functionSpaceVertexEquiv Shv Z f₂)).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (((pre a).app Z).app (op ⦋0⦌) (functionSpaceVertexEquiv Shv Z f₁))
      (((pre a).app Z).app (op ⦋0⦌) (functionSpaceVertexEquiv Shv Z f₂))).KanComplex :=
    rightMappingSpace_kanComplex _ _
  rw [isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hffPreA,
    functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre]
  let A := nerve (OpensSmall X)
  let PA := PresheafAmbient.presheaves.{u, u + 1} A
  let : PA.Quasicategory := quasicategory_of_iso (opensPresheavesIso X).symm
  let : ((ihom PA).obj Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  let ePre := preIso (opensPresheavesIso X).symm Z
  have hffPreIso := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    ePre.hom).1
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso ePre.hom)).1
    (functionSpaceVertexEquiv P Z (a ≫ f₁)) (functionSpaceVertexEquiv P Z (a ≫ f₂))
  let : (rightMappingSpace (functionSpaceVertexEquiv P Z (a ≫ f₁))
      (functionSpaceVertexEquiv P Z (a ≫ f₂))).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (ePre.hom.app (op ⦋0⦌) (functionSpaceVertexEquiv P Z (a ≫ f₁)))
      (ePre.hom.app (op ⦋0⦌) (functionSpaceVertexEquiv P Z (a ≫ f₂)))).KanComplex :=
    rightMappingSpace_kanComplex _ _
  rw [isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hffPreIso]
  let F₁ : PA ⟶ Z := (opensPresheavesIso X).hom ≫ a ≫ f₁
  let F₂ : PA ⟶ Z := (opensPresheavesIso X).hom ≫ a ≫ f₂
  have hF₁ : ePre.hom.app (op ⦋0⦌) (functionSpaceVertexEquiv P Z (a ≫ f₁)) =
      functionSpaceVertexEquiv PA Z F₁ := functionSpaceVertexEquiv_pre _ _
  have hF₂ : ePre.hom.app (op ⦋0⦌) (functionSpaceVertexEquiv P Z (a ≫ f₂)) =
      functionSpaceVertexEquiv PA Z F₂ := functionSpaceVertexEquiv_pre _ _
  rw [hF₁, hF₂]
  have hPres : ∀ {f : Shv ⟶ Z} {g : Z ⟶ Shv}, IsQuasicategoryLeftAdjoint f g →
      PresheafAmbient.PreservesSmallColimits.{u} ((opensPresheavesIso X).hom ≫ a ≫ f) := by
    intro f g hfg
    have hAdjAll : IsQuasicategoryLeftAdjoint ((opensPresheavesIso X).hom ≫ a ≫ f)
        (g ≫ (sheavesOfSpace X spaces.{u}).ι ≫ (opensPresheavesIso X).inv) := by
      have h1 := isQuasicategoryLeftAdjoint_comp _ _ _ _ ha hfg
      have h2 := isQuasicategoryLeftAdjoint_comp _ _ _ _
        (isQuasicategoryLeftAdjoint_of_iso (opensPresheavesIso X)) h1
      simpa only [Category.assoc] using h2
    exact fun {K} _ q hq ↦ hAdjAll.isColimitDiagram_comp q hq
  let CCol := PresheafAmbient.colimitPreservingFunctors.{u, u + 1} A Z
  have hCColEq : CCol = ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1} PA Z :=
    (ColimitPreservingFunctorPresentability.colimitPreservingFunctors_presheaves_eq.{u, u + 1} A Z).symm
  let : (CCol : SSet.{u + 1}).Quasicategory := by
    rw [hCColEq]; exact ColimitPreservingFunctorPresentability.colimitPreservingFunctors_quasicategory PA Z
  let v₁ : (CCol : SSet.{u + 1}) _⦋0⦌ := ⟨functionSpaceVertexEquiv PA Z F₁, by
    rw [hCColEq, ColimitPreservingFunctorPresentability.mem_colimitPreservingFunctors_zero,
      Equiv.symm_apply_apply]
    exact hPres hf₁⟩
  let v₂ : (CCol : SSet.{u + 1}) _⦋0⦌ := ⟨functionSpaceVertexEquiv PA Z F₂, by
    rw [hCColEq, ColimitPreservingFunctorPresentability.mem_colimitPreservingFunctors_zero,
      Equiv.symm_apply_apply]
    exact hPres hf₂⟩
  have hffCol := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    CCol.ι).1 (by rw [hCColEq]; exact isFullyFaithful_fullSubcategory_ι _) v₁ v₂
  have hColZ : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} Z := fun {K} _ d ↦
    admitsSmallColimitsOfSize_of_isInfinityTopos hZ K d
  have hYonCat := PresheafAmbient.categoricalEquivalences_yonedaRestriction.{u, u + 1} A hColZ
  have hffYon := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    (PresheafAmbient.yonedaRestriction.{u, u + 1} A Z)).1
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hYonCat)).1 v₁ v₂
  let A' := PresheafAmbient.ambientLift.{u, u + 1}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A)
  let : ((ihom A').obj Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (rightMappingSpace v₁ v₂).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (CCol.ι.app (op ⦋0⦌) v₁) (CCol.ι.app (op ⦋0⦌) v₂)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace ((PresheafAmbient.yonedaRestriction.{u, u + 1} A Z).app (op ⦋0⦌) v₁)
      ((PresheafAmbient.yonedaRestriction.{u, u + 1} A Z).app (op ⦋0⦌) v₂)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  change IsHomotopyTruncated (-1) (rightMappingSpace (CCol.ι.app (op ⦋0⦌) v₁) (CCol.ι.app (op ⦋0⦌) v₂))
  rw [← isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hffCol,
    isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hffYon]
  have hy₁ : (PresheafAmbient.yonedaRestriction.{u, u + 1} A Z).app (op ⦋0⦌) v₁ =
      functionSpaceVertexEquiv A' Z (PresheafAmbient.yoneda.{u, u + 1} A ≫ F₁) :=
    yonedaRestriction_app_zero F₁ v₁.property
  have hy₂ : (PresheafAmbient.yonedaRestriction.{u, u + 1} A Z).app (op ⦋0⦌) v₂ =
      functionSpaceVertexEquiv A' Z (PresheafAmbient.yoneda.{u, u + 1} A ≫ F₂) :=
    yonedaRestriction_app_zero F₂ v₂.property
  rw [hy₁, hy₂]
  have hSubVal : ∀ {f : Shv ⟶ Z}, IsLeftExact f →
      ∀ u' : A' _⦋0⦌, IsTruncatedObject (-1)
        ((PresheafAmbient.yoneda.{u, u + 1} A ≫ (opensPresheavesIso X).hom ≫ a ≫ f).app (op ⦋0⦌) u') := by
    intro f hlex ⟨⟨u⟩⟩
    obtain ⟨iso⟩ := sheafification_opensYoneda_iso_openSubterminal X ha u
    have hMap : IsTruncatedObject (-1) (f.app (op ⦋0⦌) (openSubterminal (opensSmallOrderIso X (u.obj 0)))) :=
      hlex.isTruncatedObject_map
        (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
          (IsInfinityTopos.admitsFiniteColimits_op (isInfinityTopos_sheavesOfSpace X)))
        (-1) (isTruncatedObject_openSubterminal _)
    exact (isTruncatedObject_iff_of_iso ((mapHomotopyCategory f).mapIso iso).symm (-1)).1 hMap
  let T := (truncatedObjects (-1) Z : SSet.{u + 1})
  let : T.Quasicategory := fullSubcategory_quasicategory _
  let : ((ihom A').obj T).Quasicategory := functorSimplicialSet_quasicategory _ _
  let Φ₁ : A' ⟶ T := Subcomplex.lift (PresheafAmbient.yoneda.{u, u + 1} A ≫ F₁)
    (range_le_fullSubcategory_of_vertices _ _ (hSubVal hlex₁))
  let Φ₂ : A' ⟶ T := Subcomplex.lift (PresheafAmbient.yoneda.{u, u + 1} A ≫ F₂)
    (range_le_fullSubcategory_of_vertices _ _ (hSubVal hlex₂))
  have hPostFF : SimplicialMap.IsFullyFaithful ((ihom A').map (truncatedObjects (-1) Z).ι) :=
    FilteredDiagonalBaseChange.isFullyFaithful_ihom_map (isFullyFaithful_fullSubcategory_ι _)
  have hffPost := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    ((ihom A').map (truncatedObjects (-1) Z).ι)).1 hPostFF
    (functionSpaceVertexEquiv A' T Φ₁) (functionSpaceVertexEquiv A' T Φ₂)
  have hp₁ : ((ihom A').map (truncatedObjects (-1) Z).ι).app (op ⦋0⦌)
      (functionSpaceVertexEquiv A' T Φ₁) =
      functionSpaceVertexEquiv A' Z (PresheafAmbient.yoneda.{u, u + 1} A ≫ F₁) := by
    rw [functionSpaceVertexEquiv_post, Subcomplex.lift_ι]
  have hp₂ : ((ihom A').map (truncatedObjects (-1) Z).ι).app (op ⦋0⦌)
      (functionSpaceVertexEquiv A' T Φ₂) =
      functionSpaceVertexEquiv A' Z (PresheafAmbient.yoneda.{u, u + 1} A ≫ F₂) := by
    rw [functionSpaceVertexEquiv_post, Subcomplex.lift_ι]
  let : (rightMappingSpace (functionSpaceVertexEquiv A' T Φ₁)
      (functionSpaceVertexEquiv A' T Φ₂)).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace
      (((ihom A').map (truncatedObjects (-1) Z).ι).app (op ⦋0⦌) (functionSpaceVertexEquiv A' T Φ₁))
      (((ihom A').map (truncatedObjects (-1) Z).ι).app (op ⦋0⦌) (functionSpaceVertexEquiv A' T Φ₂))).KanComplex :=
    rightMappingSpace_kanComplex _ _
  rw [← hp₁, ← hp₂, ← isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hffPost]
  exact functorSimplicialSet_rightMappingSpace_isHomotopyTruncated A' T (by decide)
    (fun a b ↦ DiscreteEssentialImageLevelShift.rightMappingSpace_truncatedObjects_isHomotopyTruncated
      (-1) a b) _ _

/-- **Localic sheaf ∞-topoi are `0`-truncated in `RTop` (HTT 6.4.5.6–7 for `Shv(X)`).**
For every `u`-small topological space `X`, the sheaf ∞-topos `Shv(X)` is a `0`-truncated object
of `rTop.{u}`. -/
theorem isTruncatedObject_zero_sheavesOfSpace_rTop
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    IsTruncatedObject (C := (rTop.{u} : SSet.{u + 2})) 0
      (toposVertex (isInfinityTopos_sheavesOfSpace X)) := by
  intro v
  let Z := vertexCarrier v.1
  have hZ : IsInfinityTopos.{u, u + 1} Z := isInfinityTopos_of_mem_rTop v
  let : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
  let Shv := (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
  let : Shv.Quasicategory := quasicategory_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace X)
  let : ((ihom Z).obj Shv).Quasicategory := functorSimplicialSet_quasicategory _ _
  let G := (geometricMorphisms Z Shv : SSet.{u + 1})
  let : G.Quasicategory := fullSubcategory_quasicategory _
  let : (geometricMorphismCore Z Shv).KanComplex := equivalenceCore_kanComplex G
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore Z Shv)).KanComplex :=
    inferInstance
  have hEqShv : vertexCarrier (toposVertex (isInfinityTopos_sheavesOfSpace X)).1 = Shv := by
    dsimp only [vertexCarrier, toposVertex]
    exact congrArg (·.1) (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _)
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (geometricMorphismCore Z
        (vertexCarrier (toposVertex (isInfinityTopos_sheavesOfSpace X)).1))).KanComplex :=
    hEqShv.symm ▸ inferInstance
  obtain ⟨c, hc, -⟩ := exists_equivalence_geometricMorphismCore_rightMappingSpace v
    (toposVertex (isInfinityTopos_sheavesOfSpace X))
  let : (rightMappingSpace v (toposVertex (isInfinityTopos_sheavesOfSpace X))).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let c' : (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore Z Shv) ⟶
      rightMappingSpace v (toposVertex (isInfinityTopos_sheavesOfSpace X)) :=
    (SSet.uliftFunctor.{u + 2, u + 1}).map
      (eqToHom (congrArg (geometricMorphismCore Z) hEqShv.symm)) ≫ c
  have hc' : HasSimplicialHomotopyInverse c' :=
    hasSimplicialHomotopyInverse_comp (hasSimplicialHomotopyInverse_of_isIso _) hc
  rw [← isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hc',
    isHomotopyTruncated_ulift_iff]
  have hTop : truncatedObjects (-1) G = ⊤ := by
    refine le_antisymm le_top ?_
    rintro d s - w
    exact fun x ↦ isHomotopyTruncated_neg_one_rightMappingSpace_geometricMorphisms_sheavesOfSpace hZ x _
  have hTr := DiscreteEssentialImageLevelShift.isHomotopyTruncated_equivalenceCore_truncatedObjects
    (X := G) (n := -1) (by decide)
  change IsHomotopyTruncated 0 (equivalenceCore (truncatedObjects (-1) G : SSet.{u + 1}) : SSet.{u + 1}) at hTr
  let eTop : (truncatedObjects (-1) G : SSet.{u + 1}) ≅ G :=
    (eqToIso (congrArg Subcomplex.toSSet hTop)) ≪≫ SSet.Subcomplex.topIso G
  let : (truncatedObjects (-1) G : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (equivalenceCore G : SSet.{u + 1}).KanComplex := equivalenceCore_kanComplex G
  let : (equivalenceCore (truncatedObjects (-1) G : SSet.{u + 1}) : SSet.{u + 1}).KanComplex :=
    equivalenceCore_kanComplex _
  let eCore : (equivalenceCore (truncatedObjects (-1) G : SSet.{u + 1}) : SSet.{u + 1}) ≅
      (equivalenceCore G : SSet.{u + 1}) :=
    { hom := Subcomplex.lift ((equivalenceCore _).ι ≫ eTop.hom)
        (range_le_equivalenceCore_of_kanComplex _)
      inv := Subcomplex.lift ((equivalenceCore G).ι ≫ eTop.inv)
        (range_le_equivalenceCore_of_kanComplex _)
      hom_inv_id := by
        apply (cancel_mono (equivalenceCore _).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
          Category.assoc, eTop.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono (equivalenceCore G).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
          Category.assoc, eTop.inv_hom_id, Category.comp_id, Category.id_comp] }
  let : IsIso eCore.hom := eCore.isIso_hom
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso eCore.hom) 0).1 hTr

/-- Two simplicial maps into the nerve of a partial order that agree on all vertices are equal. -/
theorem eq_of_app_zero_eq_nerve_poset {K : SSet.{v}} {P : Type v} [PartialOrder P]
    {f g : K ⟶ nerve P} (h : ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  ext n s i
  have hF : ((f.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op s)).obj 0) =
      (f.app n s).obj i := by
    have hnat := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ n.unop i).op) s
    exact congrArg (fun a : ComposableArrows P 0 ↦ a.obj 0) hnat
  have hG : ((g.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op s)).obj 0) =
      (g.app n s).obj i := by
    have hnat := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ n.unop i).op) s
    exact congrArg (fun a : ComposableArrows P 0 ↦ a.obj 0) hnat
  have h0 := congrArg (fun a : ComposableArrows P 0 ↦ a.obj 0)
    (h (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op s))
  exact hF.symm.trans (h0.trans hG)

/-- **Injectivity on geometric morphisms into `Shv(X)`.** If two geometric morphisms
`p, q : Z ⟶ Shv(X)` induce the same frame homomorphism `Opens X →_Frm SubterminalClass Z`,
then their pushforwards are homotopic (`AreHomotopic p.pushforward q.pushforward`). -/
theorem areHomotopic_of_geometricMorphismFrameHom_eq
    {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    {p q : GeometricMorphism.{u, u + 1} Z (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    (h : letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
         letI : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
         geometricMorphismFrameHom hZ p = geometricMorphismFrameHom hZ q) :
    AreHomotopic p.pushforward q.pushforward := by
  let Shv := (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
  let : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
  let : Shv.Quasicategory := quasicategory_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace X)
  let : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
  rw [GeometricMorphism.areHomotopic_pushforward_iff_inverseImage]
  obtain ⟨a, ha, _⟩ := exists_leftAdjoint_sheavesOfSpace_ι X
  let P := (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom Shv).obj Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom P).obj Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  let A := nerve (OpensSmall X)
  let PA := PresheafAmbient.presheaves.{u, u + 1} A
  let : PA.Quasicategory := quasicategory_of_iso (opensPresheavesIso X).symm
  let : ((ihom PA).obj Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  let A' := PresheafAmbient.ambientLift.{u, u + 1}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A)
  let : ((ihom A').obj Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  let F₁ : PA ⟶ Z := (opensPresheavesIso X).hom ≫ a ≫ p.inverseImage
  let F₂ : PA ⟶ Z := (opensPresheavesIso X).hom ≫ a ≫ q.inverseImage
  have hSubVal : ∀ (r : GeometricMorphism.{u, u + 1} Z Shv) (u' : A' _⦋0⦌),
      IsTruncatedObject (-1)
        ((PresheafAmbient.yoneda.{u, u + 1} A ≫ (opensPresheavesIso X).hom ≫ a ≫ r.inverseImage).app
          (op ⦋0⦌) u') := by
    intro r ⟨⟨u⟩⟩
    obtain ⟨iso⟩ := sheafification_opensYoneda_iso_openSubterminal X ha u
    have hMap : IsTruncatedObject (-1)
        (r.inverseImage.app (op ⦋0⦌) (openSubterminal (opensSmallOrderIso X (u.obj 0)))) :=
      r.leftExact.isTruncatedObject_map
        (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
          (IsInfinityTopos.admitsFiniteColimits_op (isInfinityTopos_sheavesOfSpace X)))
        (-1) (isTruncatedObject_openSubterminal _)
    exact (isTruncatedObject_iff_of_iso ((mapHomotopyCategory r.inverseImage).mapIso iso).symm (-1)).1 hMap
  let T := (truncatedObjects (-1) Z : SSet.{u + 1})
  let : T.Quasicategory := fullSubcategory_quasicategory _
  let : ((ihom A').obj T).Quasicategory := functorSimplicialSet_quasicategory _ _
  let Φ₁ : A' ⟶ T := Subcomplex.lift (PresheafAmbient.yoneda.{u, u + 1} A ≫ F₁)
    (range_le_fullSubcategory_of_vertices _ _ (hSubVal p))
  let Φ₂ : A' ⟶ T := Subcomplex.lift (PresheafAmbient.yoneda.{u, u + 1} A ≫ F₂)
    (range_le_fullSubcategory_of_vertices _ _ (hSubVal q))
  have h0 : IsNTopos.{u, u + 1} 0 (truncatedObjects (-1) Z : SSet.{u + 1}) :=
    hZ.isNTopos_truncatedObjects 0
  obtain ⟨L, _, e, he⟩ := h0.exists_frame_equivalence
  have hEqNer : Φ₁ ≫ e = Φ₂ ≫ e := by
    apply eq_of_app_zero_eq_nerve_poset
    rintro ⟨⟨u⟩⟩
    let U := opensSmallOrderIso X (u.obj 0)
    obtain ⟨isoU⟩ := sheafification_opensYoneda_iso_openSubterminal X ha u
    have hFrameU : geometricMorphismFrameHom hZ p U = geometricMorphismFrameHom hZ q U :=
      congrArg (fun φ : FrameHom (Opens X) (SubterminalClass Z) ↦ φ U) h
    rw [geometricMorphismFrameHom_apply, geometricMorphismFrameHom_apply] at hFrameU
    obtain ⟨isoPQ⟩ := (subterminalClassMk_eq_iff _ _).1 hFrameU
    have hIsoZ : HomotopyCategory.mk ((Φ₁.app (op ⦋0⦌) ⟨⟨u⟩⟩).val) ≅
        HomotopyCategory.mk ((Φ₂.app (op ⦋0⦌) ⟨⟨u⟩⟩).val) :=
      (mapHomotopyCategory p.inverseImage).mapIso isoU ≪≫ isoPQ ≪≫
        ((mapHomotopyCategory q.inverseImage).mapIso isoU).symm
    obtain ⟨ffι⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty (-1) Z)).ordinary
    let : (mapHomotopyCategory (truncatedObjects (-1) Z).ι).Full := ffι.full
    let : (mapHomotopyCategory (truncatedObjects (-1) Z).ι).Faithful := ffι.faithful
    have hIsoT : HomotopyCategory.mk (Φ₁.app (op ⦋0⦌) ⟨⟨u⟩⟩) ≅
        HomotopyCategory.mk (Φ₂.app (op ⦋0⦌) ⟨⟨u⟩⟩) :=
      (mapHomotopyCategory (truncatedObjects (-1) Z).ι).preimageIso hIsoZ
    have hIsoE := (mapHomotopyCategory e).mapIso hIsoT
    obtain ⟨f₁⟩ := (nonempty_homotopyHom_iff_nonempty_edge _ _).1 ⟨hIsoE.hom⟩
    obtain ⟨f₂⟩ := (nonempty_homotopyHom_iff_nonempty_edge _ _).1 ⟨hIsoE.inv⟩
    have hle₁ : ((e.app (op ⦋0⦌) (Φ₁.app (op ⦋0⦌) ⟨⟨u⟩⟩)).obj 0) ≤
        ((e.app (op ⦋0⦌) (Φ₂.app (op ⦋0⦌) ⟨⟨u⟩⟩)).obj 0) :=
      leOfHom (CategoryTheory.nerve.homEquiv f₁)
    have hle₂ : ((e.app (op ⦋0⦌) (Φ₂.app (op ⦋0⦌) ⟨⟨u⟩⟩)).obj 0) ≤
        ((e.app (op ⦋0⦌) (Φ₁.app (op ⦋0⦌) ⟨⟨u⟩⟩)).obj 0) :=
      leOfHom (CategoryTheory.nerve.homEquiv f₂)
    exact ComposableArrows.ext₀ (le_antisymm hle₁ hle₂)
  have hAreΦ : AreHomotopic Φ₁ Φ₂ := by
    have hmAll : ∀ K : SSet.{u + 1}, SimplicialMap.IsCategoricalEquivalence ((ihom K).map e) :=
      ((categoricalEquivalence_functorSpaces_tfae e).out 1 2).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)
    let : (mapHomotopyCategory ((ihom A').map e)).IsEquivalence :=
      (hmAll A').isEquivalence_mapHomotopyCategory
    rw [areHomotopic_iff_nonempty_iso]
    refine ⟨(mapHomotopyCategory ((ihom A').map e)).preimageIso (eqToIso ?_)⟩
    change HomotopyCategory.mk (((ihom A').map e).app (op ⦋0⦌) (functionSpaceVertexEquiv A' T Φ₁)) =
      HomotopyCategory.mk (((ihom A').map e).app (op ⦋0⦌) (functionSpaceVertexEquiv A' T Φ₂))
    rw [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post, hEqNer]
  have hAreYon : AreHomotopic (PresheafAmbient.yoneda.{u, u + 1} A ≫ F₁)
      (PresheafAmbient.yoneda.{u, u + 1} A ≫ F₂) := by
    have := hAreΦ.comp_right (truncatedObjects (-1) Z).ι
    rwa [Subcomplex.lift_ι, Subcomplex.lift_ι] at this
  have hPres : ∀ (r : GeometricMorphism.{u, u + 1} Z Shv),
      PresheafAmbient.PreservesSmallColimits.{u}
        ((opensPresheavesIso X).hom ≫ a ≫ r.inverseImage) := by
    intro r
    have hAdjAll : IsQuasicategoryLeftAdjoint ((opensPresheavesIso X).hom ≫ a ≫ r.inverseImage)
        (r.pushforward ≫ (sheavesOfSpace X spaces.{u}).ι ≫ (opensPresheavesIso X).inv) := by
      have h1 := isQuasicategoryLeftAdjoint_comp _ _ _ _ ha r.adjunction
      have h2 := isQuasicategoryLeftAdjoint_comp _ _ _ _
        (isQuasicategoryLeftAdjoint_of_iso (opensPresheavesIso X)) h1
      simpa only [Category.assoc] using h2
    exact fun {K} _ s hs ↦ hAdjAll.isColimitDiagram_comp s hs
  let CCol := PresheafAmbient.colimitPreservingFunctors.{u, u + 1} A Z
  have hCColEq : CCol = ColimitPreservingFunctorPresentability.colimitPreservingFunctors.{u, u + 1} PA Z :=
    (ColimitPreservingFunctorPresentability.colimitPreservingFunctors_presheaves_eq.{u, u + 1} A Z).symm
  let : (CCol : SSet.{u + 1}).Quasicategory := by
    rw [hCColEq]; exact ColimitPreservingFunctorPresentability.colimitPreservingFunctors_quasicategory PA Z
  let v₁ : (CCol : SSet.{u + 1}) _⦋0⦌ := ⟨functionSpaceVertexEquiv PA Z F₁, by
    rw [hCColEq, ColimitPreservingFunctorPresentability.mem_colimitPreservingFunctors_zero,
      Equiv.symm_apply_apply]
    exact hPres p⟩
  let v₂ : (CCol : SSet.{u + 1}) _⦋0⦌ := ⟨functionSpaceVertexEquiv PA Z F₂, by
    rw [hCColEq, ColimitPreservingFunctorPresentability.mem_colimitPreservingFunctors_zero,
      Equiv.symm_apply_apply]
    exact hPres q⟩
  have hColZ : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} Z := fun {K} _ d ↦
    admitsSmallColimitsOfSize_of_isInfinityTopos hZ K d
  have hYonCat := PresheafAmbient.categoricalEquivalences_yonedaRestriction.{u, u + 1} A hColZ
  let : (mapHomotopyCategory (PresheafAmbient.yonedaRestriction.{u, u + 1} A Z)).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      hYonCat).isEquivalence_mapHomotopyCategory
  obtain ⟨isoYon⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hAreYon
  have hy₁ : (PresheafAmbient.yonedaRestriction.{u, u + 1} A Z).app (op ⦋0⦌) v₁ =
      functionSpaceVertexEquiv A' Z (PresheafAmbient.yoneda.{u, u + 1} A ≫ F₁) :=
    yonedaRestriction_app_zero F₁ v₁.property
  have hy₂ : (PresheafAmbient.yonedaRestriction.{u, u + 1} A Z).app (op ⦋0⦌) v₂ =
      functionSpaceVertexEquiv A' Z (PresheafAmbient.yoneda.{u, u + 1} A ≫ F₂) :=
    yonedaRestriction_app_zero F₂ v₂.property
  have hIsoCol : HomotopyCategory.mk v₁ ≅ HomotopyCategory.mk v₂ :=
    (mapHomotopyCategory (PresheafAmbient.yonedaRestriction.{u, u + 1} A Z)).preimageIso
      (eqToIso (congrArg HomotopyCategory.mk hy₁) ≪≫ isoYon ≪≫
        eqToIso (congrArg HomotopyCategory.mk hy₂).symm)
  have hAreF : AreHomotopic F₁ F₂ :=
    (areHomotopic_iff_nonempty_iso F₁ F₂).2 ⟨(mapHomotopyCategory CCol.ι).mapIso hIsoCol⟩
  have hAreAF : AreHomotopic (a ≫ p.inverseImage) (a ≫ q.inverseImage) := by
    have := hAreF.comp_left (opensPresheavesIso X).inv
    simpa only [F₁, F₂, Iso.inv_hom_id_assoc] using this
  have hLoc : IsLocalizationFunctor a := isLocalizationFunctor_of_leftAdjoint_fullSubcategory _ ha
  obtain ⟨ffA⟩ := (hLoc.precomposition_isFullyFaithful Z).ordinary
  let : (mapHomotopyCategory ((pre a).app Z)).Full := ffA.full
  let : (mapHomotopyCategory ((pre a).app Z)).Faithful := ffA.faithful
  obtain ⟨isoAF⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hAreAF
  exact (areHomotopic_iff_nonempty_iso _ _).2
    ⟨(mapHomotopyCategory ((pre a).app Z)).preimageIso
      (eqToIso (congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre _ _)) ≪≫ isoAF ≪≫
        eqToIso (congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre _ _)).symm)⟩

end ZeroTruncatedSheafTopos

end

end HigherToposTheory.LocallyCompactProductToposPullback
