module

public import HigherToposTheory.Chapter7.HypercoverNativeDegreeZero
public import HigherToposTheory.Foundations.SimplicialHomotopyGroupRecognition
import HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter5.FiniteKanHomotopyClasses
import HigherToposTheory.Chapter7.SheafSectionsMapClasses
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Positive homotopy groups of the native full hypercover comparison

The split comparison supplies positive groups at all its source vertices.
The fixed native comparison supplies the change of source, the endpoint
equivalence and the component bijection of the original full-DHI edge.
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisFullDHI

open HypercoverIndex CoherentHypercoverIndex DerivedHypercoverColimit HypercoverDisplayedColimit
open HoyoisLocalizedComparison HoyoisDegreeZero StrictHypercoverMapping LocalModelStructure
open HypercoverFiniteRefinement (representableSSet)

universe u

set_option backward.isDefEq.respectTransparency false

noncomputable section

attribute [local instance] kanQuillenModelCategory

/-- The positive group maps at each literal vertex of an edge of spaces. -/
abbrev PositiveBasedBijective {x y : spaces.{u} _⦋0⦌} (g : Edge x y) : Prop :=
  ∀ (z : (spaces.vertexEquiv x).obj _⦋0⦌) (n : ℕ),
    Function.Bijective (SimplicialHomotopyGroup.map (n := n + 1) (x := z) (spacesHom g).hom _ rfl)

private theorem positiveBasedBijective_comp {x y z : spaces.{u} _⦋0⦌}
    {i : Edge x y} {m : Edge y z} {g : Edge x z} (t : Edge.CompStruct i m g)
    (hi : PositiveBasedBijective i) (hm : PositiveBasedBijective m) :
    PositiveBasedBijective g := by
  let := (spaces.vertexEquiv x).property
  let := (spaces.vertexEquiv y).property
  let := (spaces.vertexEquiv z).property
  intro v n
  obtain ⟨H⟩ := (simplicialMapClass_eq_iff_homotopy _ _).1 (simplicialMapClass_spacesHom_comp t)
  apply (SimplicialHomotopyGroup.map_bijective_iff_of_homotopy H _ _ rfl rfl).1
  change Function.Bijective (SimplicialHomotopyGroup.map (n := n + 1) (x := v)
    ((spacesHom i).hom ≫ (spacesHom m).hom) _ rfl)
  have hComp : SimplicialHomotopyGroup.map (n := n + 1) (x := v)
      ((spacesHom i).hom ≫ (spacesHom m).hom) _ rfl =
      SimplicialHomotopyGroup.map (spacesHom m).hom _ rfl ∘
        SimplicialHomotopyGroup.map (spacesHom i).hom _ rfl :=
    funext fun c ↦ SimplicialHomotopyGroup.map_comp _ _ _ _ _ _ c
  rw [hComp]
  exact (hm ((spacesHom i).hom.app (op ⦋0⦌) v) n).comp (hi v n)

private theorem isIso_homMk_iff_kanWeakEquivalence {x y : spaces.{u} _⦋0⦌} (e : Edge x y) :
    IsIso (homMk e) ↔ simplicialGeometricWeakEquivalences (spacesHom e).hom := by
  obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  obtain ⟨B, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  have he : IsIso (homMk e) ↔ IsIso (homMk (spacesEdgeOfHom (spacesHom e))) := by
    rw [spacesEdgeOfHom_spacesHom e]
  exact he.trans (isIso_homMk_spacesEdgeOfHom_iff (spacesHom e))

private theorem positiveBasedBijective_of_iso {x y : spaces.{u} _⦋0⦌} {i : Edge x y}
    (hi : IsIso (homMk i)) : PositiveBasedBijective i := by
  let := (spaces.vertexEquiv x).property
  let := (spaces.vertexEquiv y).property
  have h := (isIso_toKanHomotopyCategory_map_iff_of_kan (spacesHom i).hom).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      ((isIso_homMk_iff_kanWeakEquivalence i).1 hi))
  intro v n
  exact SimplicialHomotopyGroup.map_bijective_of_hasSimplicialHomotopyInverse h _ rfl

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (K : KanCat.{u})

/-- A positive-degree comparison on a representative of the split mate
after a change of source coordinates. -/
abbrev NativeSplitPositiveAt : Prop :=
  let S := originalComparisonSource (J := J) (X := X) K
  ∃ (m : Edge S (largeTarget M dM (X := X) K))
    (r : HomotopyCategory.mk S ≅ HomotopyCategory.mk S),
    homMk m = r.hom ≫ homMk (originalFullComparison M hMcof hMw dM K) ∧ PositiveBasedBijective m

/-- Transport the positive groups of the split mate to the specified full-DHI edge. -/
theorem nativeGlobalSections_positiveBasedBijective_of_splitPositive
    {w : spaces.{u + 1} _⦋0⦌} {B : KanCat.{u + 1}}
    (j : HomotopyCategory.mk w ≅ HomotopyCategory.mk (originalComparisonSource (J := J) (X := X) K))
    {b : Edge (largeTarget M dM (X := X) K) (spaces.ofKan B)}
    (hb : IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge))
    {g : Edge w (spaces.ofKan B)}
    (hg : homMk g = j.hom ≫ homMk (originalFullComparison M hMcof hMw dM K) ≫ homMk b)
    (hPositive : NativeSplitPositiveAt M dM hMcof hMw (X := X) K) :
    PositiveBasedBijective g := by
  obtain ⟨m, r, hm, hπ⟩ := hPositive
  obtain ⟨i, hi⟩ := exists_edge_of_homotopyCategory_hom (j.hom ≫ r.inv)
  have hiIso : IsIso (homMk i) := hi ▸ inferInstance
  have hbIso : IsIso (homMk b) :=
    isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _) hb
  obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom (homMk m ≫ homMk b)
  obtain ⟨hMB⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hk.symm
  have hIK : homMk i ≫ homMk k = homMk g := by
    rw [hi, hk, hm, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    exact hg.symm
  obtain ⟨hIK⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hIK
  have hK := positiveBasedBijective_comp hMB hπ (positiveBasedBijective_of_iso hbIso)
  exact positiveBasedBijective_comp hIK (positiveBasedBijective_of_iso hiIso) hK

/-- Recognition on the specified full-DHI edge using the split mate
for positive groups and the Book component bijection in degree zero. -/
theorem nativeGlobalSections_isEquivalence_of_splitPositive
    {w : spaces.{u + 1} _⦋0⦌} {B : KanCat.{u + 1}}
    (j : HomotopyCategory.mk w ≅ HomotopyCategory.mk (originalComparisonSource (J := J) (X := X) K))
    {b : Edge (largeTarget M dM (X := X) K) (spaces.ofKan B)}
    (hb : IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge))
    {g : Edge w (spaces.ofKan B)}
    (hg : homMk g = j.hom ≫ homMk (originalFullComparison M hMcof hMw dM K) ≫ homMk b)
    (hPositive : NativeSplitPositiveAt M dM hMcof hMw (X := X) K) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm g.edge) := by
  have h₀ := nativeGlobalSections_bijective_components M dM hMcof hMw K j hb hg
  have hG := nativeGlobalSections_positiveBasedBijective_of_splitPositive M dM hMcof hMw K j hb hg hPositive
  let := (spaces.vertexEquiv w).property
  let := B.property
  have hIso := (isIso_homMk_iff_kanWeakEquivalence g).2
    (simplicialGeometricWeakEquivalences_of_bijective_homotopyGroups (spacesHom g).hom h₀ hG)
  exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm hIso

/-- At the named mapping space, the original global-sections edge keeps
its displayed radial equations and is an equivalence once its split
representative supplies the positive groups. -/
theorem exists_nativeGlobalSections_equivalence_of_site {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (X : C) (hX : IsTerminal X) (K : KanCat.{u})
    (hPositive : let D := fixedGlobalSectionsSiteData J
      NativeSplitPositiveAt D.M D.dM D.hMcof D.hMw (X := X) K) :
    let D := fixedGlobalSectionsSiteData J
    let π := namedGlobalSections J hX D.a D.L D.ha D.hL D.haLex D.hLLex
    let x := hypercompleteVertex J D.M D.hMcof D.dM D.F (representableSSet X)
    let Y := rightMappingSpace x (π.inverseImage.app (op ⦋0⦌) (spaces.ofKan K))
    let y := value D.M D.dM (X := X) K
    let U := homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙ mapHomotopyCategory spacesValueUniverseLift.{u}
    let i := smallOppositeInclusion J X
    IsFinal (Hypersheaves J) x ∧
      ∃ (hY : Y.KanComplex)
        (b : Edge (largeTarget D.M D.dM (X := X) K) (spaces.ofKan ⟨Y, hY⟩)),
        IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge) ∧
        ∃ (q : simplicialRightCone (IndexNerve (ObjectClass.all J X)).op ⟶ spaces.{u})
          (hq : colimitConeDiagram q = coefficientDiagram J X K) (_ : IsColimitDiagram q)
          (e : Edge (colimitConeApex q) y)
          (H : SSet.Homotopy (boundedCoefficientDiagram J X K) (SSet.const y))
          (g : Edge (spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (colimitConeApex q)))
            (spaces.ofKan ⟨Y, hY⟩)),
          Nonempty (Edge.CompStruct ((edgeULiftUp e).map spacesValueUniverseLift.{u}) b g) ∧
          (∀ v : (BoundedCoefficientIndex J X) _⦋0⦌,
            U.map (homMk (displayedConeLeg q hq rfl (i.app (op ⦋0⦌) v))) ≫ homMk g =
              U.map (homMk (SliceClassification.homEdge H v) ≫
                eqToHom (congrArg HomotopyCategory.mk (constMap_app_vertex y v))) ≫ homMk b) ∧
          ∃ j : HomotopyCategory.mk (spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (colimitConeApex q))) ≅
              HomotopyCategory.mk (originalComparisonSource (J := J) (X := X) K),
            homMk g = j.hom ≫ homMk (originalFullComparison D.M D.hMcof D.hMw D.dM K) ≫ homMk b ∧
            Function.Bijective (mapπ₀ (spacesHom g).hom) ∧
            IsEquivalenceEdge (SSet.yonedaEquiv.symm g.edge) := by
  dsimp only
  let D := fixedGlobalSectionsSiteData J
  obtain ⟨hx, hY, b, hb, q, hq, hc, e, H, g, hg, hLeg, j, hj, h₀⟩ :=
    exists_nativeGlobalSections_degreeZero_of_site J X hX K
  exact ⟨hx, hY, b, hb, q, hq, hc, e, H, g, hg, hLeg, j, hj, h₀,
    nativeGlobalSections_isEquivalence_of_splitPositive D.M D.dM D.hMcof D.hMw K j hb hj hPositive⟩

end

end HigherToposTheory.HoyoisFullDHI
