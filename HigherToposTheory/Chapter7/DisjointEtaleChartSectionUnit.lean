module

public import HigherToposTheory.Chapter7.DisjointEtaleChartSectionMate
import all HigherToposTheory.Chapter7.DisjointEtaleChartSectionMate
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import Mathlib.CategoryTheory.Adjunction.Unique

/-! A coherent composite adjunction unit with the exact transport to the
displayed chart-colimit and native product adjunction mate. -/

public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.FilteredDiagonalBaseChange HigherToposTheory.HypercoverDisplayedColimit
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

private instance (I : Type u) : FunctorToTypes.Small.{u} (chartIndex I) :=
  fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} _))

/-- The composite right adjoint giving the original diagonal-product sections. -/
abbrev chartSectionsFunctor (I : Type u) : spaces.{u} ⟶ spaces.{u} :=
  (chartSections I).inverseImage ≫ (chartSections I).pushforward

/-- The left adjoint built from the actual diagonal and chosen space colimit. -/
def chartSectionsLeft (I : Type u) : spaces.{u} ⟶ spaces.{u} :=
  (chartSections I).inverseImage ≫ spaceColimitFunctor (chartIndex I)

private theorem ho_comp {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    mapHomotopyCategory (a ≫ b) = mapHomotopyCategory a ⋙ mapHomotopyCategory b :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp a b)

private def displayedAdjunction (I : Type u) :
    (hoDiagonal I ⋙ mapHomotopyCategory (chartColim I)) ⊣ mapHomotopyCategory (chartSectionsFunctor I) :=
  ((chartSectionAdjunction I).comp (spaceColimitSectionAdjunction (chartIndex I))).ofNatIsoRight
    (eqToIso (ho_comp (diagonal I) (chartLimit I)).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem chartPointSectionMate_adjunction (I : Type u) (y : spaces.{u} _⦋0⦌)
    (f : HomotopyCategory.mk (chartPointColimit I) ⟶ HomotopyCategory.mk y) :
    chartPointSectionMate I y f =
      (displayedAdjunction I).homEquiv pointObj (HomotopyCategory.mk y)
        (eqToHom (congrArg HomotopyCategory.mk (chartDiagonalPoint_apex I)) ≫ f) := by
  simp only [chartPointSectionMate, displayedAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.comp_homEquiv, Equiv.trans_apply, eqToIso.hom, eqToHom_app, eqToHom_refl, Category.comp_id,
    Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom]
  rfl

private theorem chartSectionsLeft_adjoint (I : Type u) :
    IsQuasicategoryLeftAdjoint (chartSectionsLeft I) (chartSectionsFunctor I) := by
  have hL : IsQuasicategoryLeftAdjoint (chartColim I) (diagonal I) := by
    have h := colimitFunctorFromSection_isQuasicategoryLeftAdjoint (chartIndex I)
      isInfinityTopos_spaces.admitsSmallColimits
      (spaceColimitDiagramSection (chartIndex I)) (spaceColimitDiagramSection_restriction (chartIndex I))
    rw [colimitFunctorFromSection_spaceColimitDiagramSection] at h
    exact h
  exact isQuasicategoryLeftAdjoint_comp _ _ _ _ (chartSections I).adjunction hL

private theorem chartSectionsUnit_exists (I : Type u) :
    ∃ η : AdjunctionUnitTransformation (chartSectionsLeft I) (chartSectionsFunctor I), η.IsUnit := by
  let : ((ihom (chartIndex I)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 (chartSectionsLeft_adjoint I)

/-- An actual coherent unit for the pair of native composite functors. -/
def chartSectionsUnit (I : Type u) :
    AdjunctionUnitTransformation (chartSectionsLeft I) (chartSectionsFunctor I) :=
  (chartSectionsUnit_exists I).choose

theorem chartSectionsUnit_isUnit (I : Type u) : (chartSectionsUnit I).IsUnit :=
  (chartSectionsUnit_exists I).choose_spec

private def coherentOrdinaryAdjunction (I : Type u) :
    mapHomotopyCategory (chartSectionsLeft I) ⊣ mapHomotopyCategory (chartSectionsFunctor I) :=
  ordinaryAdjunction (chartSectionsUnit I) (chartSectionsUnit_isUnit I)

private def coherentLeftComparison (I : Type u) :
    mapHomotopyCategory (chartSectionsLeft I) ≅ hoDiagonal I ⋙ mapHomotopyCategory (chartColim I) :=
  (coherentOrdinaryAdjunction I).leftAdjointUniq (displayedAdjunction I)

/-- The unique ordinary left-adjoint comparison transports the point of the
coherent unit to the point of the displayed chart adjunction. -/
def chartSectionsUnitReadback (I : Type u) :
    HomotopyCategory.mk ((chartSectionsLeft I).app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) ≅
      HomotopyCategory.mk (chartPointColimit I) :=
  (coherentLeftComparison I).app pointObj ≪≫
    eqToIso (congrArg HomotopyCategory.mk (chartDiagonalPoint_apex I))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- The mate giving the original section coordinates is action on the
specific coherent adjunction unit, with the canonical left-adjoint transport. -/
theorem chartPointSectionMate_eq_unit (I : Type u) (y : spaces.{u} _⦋0⦌)
    (f : HomotopyCategory.mk (chartPointColimit I) ⟶ HomotopyCategory.mk y) :
    chartPointSectionMate I y f =
      homMk ((chartSectionsUnit I).component (spaces.ofKan onePointSpace.{u})) ≫
        (mapHomotopyCategory (chartSectionsFunctor I)).map ((chartSectionsUnitReadback I).hom ≫ f) := by
  let G := mapHomotopyCategory (chartSectionsFunctor I)
  let A := coherentOrdinaryAdjunction I
  let B := displayedAdjunction I
  let C := coherentLeftComparison I
  let s := eqToHom (congrArg HomotopyCategory.mk (chartDiagonalPoint_apex I))
  have hu : A.unit.app pointObj ≫ G.map (C.hom.app pointObj) = B.unit.app pointObj :=
    Adjunction.unit_leftAdjointUniq_hom_app A B pointObj
  have hpoint : A.unit.app pointObj = homMk ((chartSectionsUnit I).component point) :=
    ordinaryAdjunction_unit_app (chartSectionsUnit I) (chartSectionsUnit_isUnit I) point
  rw [chartPointSectionMate_adjunction, Adjunction.homEquiv_unit]
  change B.unit.app pointObj ≫ G.map (s ≫ f) =
    homMk ((chartSectionsUnit I).component point) ≫ G.map ((C.hom.app pointObj ≫ s) ≫ f)
  calc
    _ = (A.unit.app pointObj ≫ G.map (C.hom.app pointObj)) ≫ G.map (s ≫ f) :=
      congrArg (· ≫ G.map (s ≫ f)) hu.symm
    _ = A.unit.app pointObj ≫ G.map ((C.hom.app pointObj ≫ s) ≫ f) := by
      simp only [G.map_comp, Category.assoc]
    _ = _ := congrArg (· ≫ G.map ((C.hom.app pointObj ≫ s) ≫ f)) hpoint

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
