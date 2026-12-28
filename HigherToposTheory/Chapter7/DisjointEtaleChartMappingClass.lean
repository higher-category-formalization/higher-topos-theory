module

public import HigherToposTheory.Chapter7.DisjointEtaleChartSingularMate
public import HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter1.SimplicialGeometricOrdinaryAction
import all HigherToposTheory.Chapter7.DisjointEtaleChartSingularMate
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-! The coherent cylinder comparison for the actual chart section adjunction
acts on mapping-space points by the original labeled section coordinates. -/

public noncomputable section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "H" => SimplicialGeometricHomotopyCategory


abbrev chartSingularMappingKan (x y : spaces.{u} _⦋0⦌) : KanCat.{u + 1} :=
  ⟨printedYonedaObject x ⟶[SSet.{u + 1}] printedYonedaObject y,
    realizationSingularCategory_kanComplex spaces.{u} _ _⟩

private def geometricPointEquiv (X : SSet.{u}) : π₀ X ≃ (𝟙_ H ⟶ (Q).obj X) :=
  (localizedSimplexEquiv Q ⦋0⦌ X).trans (simplicialGeometricUnitPointEquiv X)

private theorem geometricPointEquiv_map {X Y : SSet.{u}} (f : X ⟶ Y) (c : π₀ X) :
    geometricPointEquiv Y (mapπ₀ f c) = geometricPointEquiv X c ≫ (Q).map f := by
  unfold geometricPointEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply, localizedSimplexEquiv_naturality]
  exact unitPointEquiv_postcomp _ _

set_option backward.isDefEq.respectTransparency false in
private theorem geometricPointEquiv_map_class {X Y : KanCat.{u}} (f : X ⟶ Y)
    (c : 𝟙_ H ⟶ (Q).obj X.obj) :
    geometricPointEquiv Y.obj (spacesπ₀.map (homMk (spacesEdgeOfHom f))
      ((geometricPointEquiv X.obj).symm c)) = c ≫ (Q).map f.hom := by
  let a := (geometricPointEquiv X.obj).symm c
  have h : spacesπ₀.map (homMk (spacesEdgeOfHom f)) a = mapπ₀ f.hom a :=
    (spacesπ₀_map_homMk (spacesEdgeOfHom f) a).trans
      (congrArg (fun g : X ⟶ Y ↦ mapπ₀ g.hom a) (spacesHom_spacesEdgeOfHom f))
  rw [h, geometricPointEquiv_map, Equiv.apply_symm_apply]

/-- The action on the transported one-point models of a homotopy-category
arrow between the two actual chart adjunction mapping spaces. -/
def chartMappingClassPointAction (I : Type u) (y : spaces.{u} _⦋0⦌)
    (m : HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan
        ((chartSectionsLeft I).app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) y)) ⟶
      HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan (spaces.ofKan onePointSpace.{u})
        ((chartSectionsFunctor I).app (op ⦋0⦌) y))))
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶ HomotopyCategory.mk y) :
    HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶ HomotopyCategory.mk ((chartSectionsFunctor I).app (op ⦋0⦌) y) :=
  let x := (chartSectionsLeft I).app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})
  let z := (chartSectionsFunctor I).app (op ⦋0⦌) y
  singularMappingPointEquiv (spaces.ofKan onePointSpace.{u}) z
    (geometricPointEquiv _ (spacesπ₀.map m
      ((geometricPointEquiv _).symm ((singularMappingPointEquiv x y).symm
        ((chartSectionsUnitReadback I).hom ≫ (chartLabeledDiscreteIso I).hom ≫ f)))))

set_option backward.isDefEq.respectTransparency false in
private theorem chartMappingClassPointAction_unit (I : Type u) (y : spaces.{u} _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶ HomotopyCategory.mk y) :
    chartMappingClassPointAction I y
        (homMk (spacesEdgeOfHom (ObjectProperty.homMk (unitMappingSpaceMap
          (chartSectionsUnit I) (spaces.ofKan onePointSpace.{u}) y)))) f = chartDiscreteSingularMate I y f := by
  let p := spaces.ofKan onePointSpace.{u}
  let x := (chartSectionsLeft I).app (op ⦋0⦌) p
  let z := (chartSectionsFunctor I).app (op ⦋0⦌) y
  let a := (singularMappingPointEquiv x y).symm
    ((chartSectionsUnitReadback I).hom ≫ (chartLabeledDiscreteIso I).hom ≫ f)
  let m : chartSingularMappingKan x y ⟶ chartSingularMappingKan p z :=
    ObjectProperty.homMk (unitMappingSpaceMap (chartSectionsUnit I) p y)
  exact congrArg (singularMappingPointEquiv p z) (geometricPointEquiv_map_class m a)

abbrev chartPointDiagram (K : SSet.{u + 1}) : K ⟶ spaces.{u}.op :=
  SSet.const (SSet.opObjEquiv.symm (spaces.ofKan onePointSpace.{u}))

/-- The explicit invertible class of the two original chart unit cylinders
on a diagram of Kan tests. -/
def chartSectionMappingComparison (I : Type u) {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :=
  let : IsIso ((chartSectionsUnit I).mappingSpaceCylinderClass (chartPointDiagram K) b) :=
    (chartSectionsUnit I).mappingSpaceCylinderClass_isIso (chartSectionsUnit_isUnit I) _ _
  asIso ((chartSectionsUnit I).mappingSpaceCylinderClass (chartPointDiagram K) b)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 450000 in
/-- At each test vertex, the evaluated coherent comparison, transported
to the original singular mapping spaces, acts by the native section mate. -/
private theorem chartSectionMappingComparison_point_aux (I : Type u) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (k : K _⦋0⦌) :
    let P := (SSet.uliftFunctor.{u + 2, u + 1}).obj K
    let E := PointwiseIsomorphisms.evaluation P spaces.{u + 1} (ULift.up k)
    let V := functorSimplicialSetVertexEquiv P spaces.{u + 1}
    let x := V.symm (mappingSpaceDiagram (chartPointDiagram K ≫ opFunctor.map (chartSectionsLeft I)) b)
    let z := V.symm (mappingSpaceDiagram (chartPointDiagram K) (b ≫ chartSectionsFunctor I))
    let y := b.app (op ⦋0⦌) k
    let e := (mapHomotopyCategory E).mapIso (chartSectionMappingComparison I b)
    ∃ (hs : HomotopyCategory.mk (E.app (op ⦋0⦌) x) = HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan
          ((chartSectionsLeft I).app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) y)))
      (ht : HomotopyCategory.mk (E.app (op ⦋0⦌) z) = HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan (spaces.ofKan onePointSpace.{u})
          ((chartSectionsFunctor I).app (op ⦋0⦌) y)))),
      ∀ f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶ HomotopyCategory.mk y,
        chartMappingClassPointAction I y (eqToHom hs.symm ≫ e.hom ≫ eqToHom ht) f =
          chartDiscreteSectionMate I y f := by
  dsimp only
  let p := spaces.ofKan onePointSpace.{u}
  let y := b.app (op ⦋0⦌) k
  have hv : SSet.opObjEquiv ((chartPointDiagram K).app (op ⦋0⦌) k) = p := by
    have hc := congrArg (SSet.yonedaEquiv (n := ⦋0⦌))
      (SSet.const_comp (X := (Δ[0] : SSet.{u + 1})) k (chartPointDiagram K))
    rw [chartPointDiagram, SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hc
    exact (congrArg SSet.opObjEquiv hc).symm.trans (Equiv.apply_symm_apply _ _)
  have h := (chartSectionsUnit I).mappingSpaceCylinderClass_at (chartPointDiagram K) b k
  dsimp only at h
  rw [hv] at h
  obtain ⟨hs, ht, h⟩ := h
  let s := congrArg HomotopyCategory.mk hs
  let t := congrArg HomotopyCategory.mk ht
  refine ⟨s, t, fun f ↦ ?_⟩
  have hm := congrArg (fun m ↦ eqToHom s.symm ≫ m ≫ eqToHom t) h
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id] at hm
  exact (congrArg (fun m ↦ chartMappingClassPointAction I y m f) hm).trans
    ((chartMappingClassPointAction_unit I y f).trans (chartDiscreteSingularMate_eq I y f))

/-- The evaluated cylinder class in the two original singular mapping-space
models, transported along their vertex equalities. -/
def chartSectionMappingEvaluation (I : Type u) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (k : K _⦋0⦌) :
    let p := spaces.ofKan onePointSpace.{u}
    let y := b.app (op ⦋0⦌) k
    HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan
      ((chartSectionsLeft I).app (op ⦋0⦌) p) y)) ⟶
    HomotopyCategory.mk (spaces.ofKan (chartSingularMappingKan p
      ((chartSectionsFunctor I).app (op ⦋0⦌) y))) :=
  let E := PointwiseIsomorphisms.evaluation ((SSet.uliftFunctor.{u + 2, u + 1}).obj K)
    spaces.{u + 1} (ULift.up k)
  let h := chartSectionMappingComparison_point_aux I b k
  eqToHom h.choose.symm ≫ (mapHomotopyCategory E).map (chartSectionMappingComparison I b).hom ≫
    eqToHom h.choose_spec.choose

/-- The actual evaluated cylinder class gives the native chart section mate
after the original point readback and labeled finite-discrete comparison. -/
theorem chartSectionMappingComparison_point (I : Type u) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (k : K _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    chartMappingClassPointAction I _ (chartSectionMappingEvaluation I b k) f =
      chartDiscreteSectionMate I _ f :=
  (chartSectionMappingComparison_point_aux I b k).choose_spec.choose_spec f

/-- At each original chart label, the evaluated comparison acts by composing
with that summand's original point inclusion. -/
theorem chartSectionMappingComparison_coordinate {I : Type u} (i : I) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (k : K _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) k)) :
    chartMappingClassPointAction I _ (chartSectionMappingEvaluation I b k) f ≫
        chartSectionProjection i (b.app (op ⦋0⦌) k) =
      homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint i) :
        onePointSpace.{u} ⟶ discreteKan I)) ≫ f := by
  rw [chartSectionMappingComparison_point, chartDiscreteSectionMate_coordinate]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
