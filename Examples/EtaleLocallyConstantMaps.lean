module

import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter1.RealizedAdditiveCircle
import HigherToposTheory.Chapter1.RealizedLiftingTests
import LeanFormalizations.Quasicategories.FilteredUniverse
import HigherToposTheory.Chapter6.SiteSheafUniversalProperty
public import HigherToposTheory.Chapter6.SliceTautologicalArrow
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
public import HigherToposTheory.Chapter7.EtaleLocallyConstantMaps
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.EtaleLocallyConstantMaps
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.EtaleLocallyConstantMaps

noncomputable section

set_option backward.isDefEq.respectTransparency false

public abbrev two : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan Bool)
public abbrev point : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace

private theorem two_compact : IsCompactObject.{1, 0} two := by
  let X := (discreteKan Bool).obj
  have hNerve : (nerve (Discrete Bool)).Finite :=
    SSet.finite_of_iso (discreteNerveIsoCoproduct Bool).symm
  have hX : X.Finite := SSet.finite_of_iso
    (SiteSheafUniversalProperty.discreteNerveConstIso (Equiv.refl Bool))
  exact (isCompactObject_spaces_iff (discreteKan Bool)).2 ⟨X, hX, ⟨Retract.refl _⟩⟩

private theorem two_id_does_not_factor_through_point
    (f : HomotopyCategory.mk two ⟶ HomotopyCategory.mk point)
    (g : HomotopyCategory.mk point ⟶ HomotopyCategory.mk two) :
    f ≫ g ≠ 𝟙 (HomotopyCategory.mk two) := by
  intro h
  let x : spacesπ₀.obj (HomotopyCategory.mk two) := π₀.mk (X := (discreteKan Bool).obj) false
  let y : spacesπ₀.obj (HomotopyCategory.mk two) := π₀.mk (X := (discreteKan Bool).obj) true
  have hs : Subsingleton (spacesπ₀.obj (HomotopyCategory.mk point)) :=
    ⟨fun x y ↦ (π₀DiscreteKanEquiv PUnit).injective (Subsingleton.elim
      (π₀DiscreteKanEquiv PUnit x) (π₀DiscreteKanEquiv PUnit y))⟩
  have hValue (z : spacesπ₀.obj (HomotopyCategory.mk two)) :
      spacesπ₀.map g (spacesπ₀.map f z) = z := by
    have h' := congrArg spacesπ₀.map h
    rw [spacesπ₀.map_comp, spacesπ₀.map_id] at h'
    exact ConcreteCategory.congr_hom h' z
  have hxy : x = y := (hValue x).symm.trans
    ((congrArg (spacesπ₀.map g) (hs.elim (spacesπ₀.map f x) (spacesπ₀.map f y))).trans (hValue y))
  exact Bool.false_ne_true (congrArg (π₀DiscreteKanEquiv Bool) hxy)

open HigherToposTheory.SliceClassification (sliceOver sliceProj sliceOne)
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)

/-- On the slice of spaces over two points, the constant two-point object has an endomorphism
that is a different constant function over each component of the base. It cannot be the
constant image of any single function between the two-point spaces. -/
public theorem exists_moving_twoPoint_constant_map :
    let Y := sliceOver two
    ∃ q : GeometricMorphism.{0, 1} Y spaces.{0},
      let t := q.inverseImage.app (op ⦋0⦌) point
      let B := q.inverseImage.app (op ⦋0⦌) two
      IsCompactObject.{1, 0} two ∧ IsFinal Y t ∧
      ∃ f : Edge B B,
        (∀ a : spaces.{0}.Edge two two,
          homMk f ≠ (mapHomotopyCategory q.inverseImage).map (homMk a)) ∧
        ∃ (I : Type) (c : simplicialRightCone (nerve (Discrete (ULift.{1} I))) ⟶ Y)
          (p : Edge (colimitConeApex c) t),
          IsColimitDiagram c ∧ IsEffectiveEpimorphism p ∧
          ∀ j : (nerve (Discrete (ULift.{1} I))) _⦋0⦌,
            let U := (simplicialJoinInl _ Δ[0] ≫ c).app (op ⦋0⦌) j
            ∃ (a : spaces.{0}.Edge two two) (π : GeometricMorphism.{0, 1} (sliceOver U) Y)
              (qU : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0})
              (i : mapHomotopyCategory q.inverseImage ⋙ mapHomotopyCategory π.inverseImage ≅
                mapHomotopyCategory qU.inverseImage),
              IsQuasicategoryLeftAdjoint (sliceProj U) π.inverseImage ∧
              i.hom.app (HomotopyCategory.mk two) ≫ (mapHomotopyCategory qU.inverseImage).map (homMk a) =
                (mapHomotopyCategory π.inverseImage).map (homMk f) ≫
                  i.hom.app (HomotopyCategory.mk two) := by
  let Y := sliceOver two
  obtain ⟨q, hq, -⟩ := isInfinityTopos_spaces.exists_geometricMorphism_slice two
  let := q.sourceTopos.quasicategory_ambient
  let T := HomotopyCategory.mk point
  let K := HomotopyCategory.mk two
  let R := mapHomotopyCategory q.inverseImage
  let L := mapHomotopyCategory (sliceProj two)
  let adj : L ⊣ R := hq.nonempty_adjunction.some
  let z := sliceOne two
  let t := q.inverseImage.app (op ⦋0⦌) point
  let B := q.inverseImage.app (op ⦋0⦌) two
  have ht : IsFinal Y t := q.leftExact.isFinal_image isFinal_onePointSpace
  obtain ⟨T₀⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 isFinal_onePointSpace.{0}).isTerminal_homotopyCategory
  obtain ⟨T₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨Z₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_overcategoryVertex_id two)).isTerminal_homotopyCategory
  let e : R.obj T ≅ HomotopyCategory.mk z := T₁.uniqueUpToIso Z₁
  let k : L.obj (HomotopyCategory.mk z) ≅ K := eqToIso
    (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex (Edge.id two)))
  let s : HomotopyCategory.mk t ⟶ HomotopyCategory.mk B :=
    e.hom ≫ adj.homEquiv (HomotopyCategory.mk z) K k.hom
  let terminalMap : K ⟶ T := T₀.from K
  let v : T ⟶ K :=
    homMk (spacesEdgeOfHom (X := onePointSpace) (Y := discreteKan Bool)
      (discreteKanFunctor.map (TypeCat.ofHom (fun (_ : PUnit) ↦ false))))
  obtain ⟨f₀, hf₀⟩ := exists_edge_of_homotopyCategory_hom (R.map terminalMap ≫ s)
  let f : Edge B B := Edge.mk f₀.edge f₀.src_eq f₀.tgt_eq
  have hf : homMk f = R.map terminalMap ≫ s := hf₀
  refine ⟨q, two_compact, ht, f, ?_, ?_⟩
  · intro a ha
    have hv : v ≫ terminalMap = 𝟙 T := T₀.hom_ext _ _
    have hS : s = R.map (v ≫ homMk a) := by
      rw [Functor.map_comp, ← ha, hf, ← Functor.map_comp_assoc, hv, R.map_id, Category.id_comp]
    have hMate : adj.homEquiv (HomotopyCategory.mk z) K k.hom =
        e.inv ≫ R.map (v ≫ homMk a) := by
      rw [← hS]
      simp [s]
    have hMate' := congrArg (adj.homEquiv (HomotopyCategory.mk z) K).symm hMate
    rw [Equiv.symm_apply_apply, adj.homEquiv_naturality_right_symm] at hMate'
    exact two_id_does_not_factor_through_point
      (k.inv ≫ (adj.homEquiv (HomotopyCategory.mk z) T).symm e.inv) (v ≫ homMk a)
      (by rw [Category.assoc, ← hMate', Iso.inv_hom_id])
  · exact (exists_etale_charts_of_isCompactObject q two two f two_compact).2

open CategoryTheory.MonoidalClosed HigherToposTheory.FilteredDiagonalBaseChange
open LeanFormalizations.Quasicategories (kanReplacement kanReplacementUnit
  kanComplex_kanReplacement anodyneExtensions_kanReplacementUnit nonDegenerate_ulift_iff)

/-- The finite simplicial circle presents a compact space. In the slice of spaces over two
points, the canonical right mate for the diagonal indexed by this circle is invertible. -/
public theorem circle_diagonal_comparison_over_two_points :
    let J := (SSet.uliftFunctor.{1, 0}).obj simplicialCircle
    IsCompactObject.{1, 0} (spaces.ofKan
      ⟨kanReplacement.obj simplicialCircle, kanComplex_kanReplacement simplicialCircle⟩) ∧
    ∃ (q : GeometricMorphism.{0, 1} (sliceOver two) spaces.{0})
      (RS : ((ihom J).obj spaces.{0}).HomotopyCategory ⥤ spaces.{0}.HomotopyCategory)
      (RY : ((ihom J).obj (sliceOver two)).HomotopyCategory ⥤ (sliceOver two).HomotopyCategory)
      (aS : mapHomotopyCategory (diagonalFunctor J spaces.{0}) ⊣ RS)
      (aY : mapHomotopyCategory (diagonalFunctor J (sliceOver two)) ⊣ RY),
      IsQuasicategoryLeftAdjoint (sliceProj two) q.inverseImage ∧
      IsIso (rightMate aS aY (leftSquareIso J q.inverseImage).inv) := by
  let J := (SSet.uliftFunctor.{1, 0}).obj simplicialCircle
  have hZ : simplicialCircle.Finite := by
    change (coequalizer (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2))).Finite
    exact SSet.finite_of_epi (coequalizer.π _ _)
  have : J.Finite := ⟨Finite.of_surjective (α := simplicialCircle.N)
    (fun s ↦ SSet.N.mk (ULift.up s.simplex)
      ((nonDegenerate_ulift_iff simplicialCircle s.simplex).2 s.nonDegenerate))
    (fun s ↦ ⟨SSet.N.mk s.simplex.down
      ((nonDegenerate_ulift_iff simplicialCircle s.simplex.down).1 s.nonDegenerate), rfl⟩)⟩
  let : FunctorToTypes.Small.{0} J := fun _ ↦ small_of_injective ULift.down_injective
  let X : KanCat.{0} := ⟨kanReplacement.obj simplicialCircle, kanComplex_kanReplacement simplicialCircle⟩
  have hX := @isCompactObject_spaces_of_finite simplicialCircle hZ X (kanReplacementUnit.app simplicialCircle)
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (anodyneExtensions_kanReplacementUnit simplicialCircle))
  obtain ⟨q, hq, -⟩ := isInfinityTopos_spaces.exists_geometricMorphism_slice two
  obtain ⟨RS, RY, aS, aY, hmate⟩ := exists_finiteDiagonalAdjunctions_with_isIso_mate q J
  exact ⟨hX, q, RS, RY, aS, aY, hq, hmate⟩

/-- The exponential comparison at the realization of the simplicial circle, over the two-point
base. -/
public theorem exists_circle_exponential_comparison_over_two_points :
    ∃ q : GeometricMorphism.{0, 1} (sliceOver two) spaces.{0},
      IsQuasicategoryLeftAdjoint (sliceProj two) q.inverseImage ∧
      IsIso (expMate q (spaces.ofKan
        ⟨kanReplacement.obj simplicialCircle, kanComplex_kanReplacement simplicialCircle⟩)) := by
  obtain ⟨hK, q, _, _, _, _, hq, _⟩ := circle_diagonal_comparison_over_two_points
  exact ⟨q, hq, isIso_expMate_of_isCompactObject q hK⟩

end

end HigherToposTheory.Examples.EtaleLocallyConstantMaps
