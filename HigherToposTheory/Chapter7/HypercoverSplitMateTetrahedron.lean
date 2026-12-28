module

import all HigherToposTheory.Chapter7.HypercoverFixedColimitMate
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import all HigherToposTheory.Chapter6.AdjunctionUniverseLift
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter6.SpacesUniverseEmbedding

/-! Lift the full triangle of localization transformations, with its three
literal interval maps, into the Book universe of the original colimit. -/

open CategoryTheory Opposite SSet MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison LocalModelStructure FilteredDiagonalBaseChange HypercoverDisplayedColimit
open SSet.HomotopyCategory (homMk)

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

private abbrev L := SSet.uliftFunctor.{u + 2, u + 1}

private abbrev liftParameter (I : SSet.{u + 1}) (n : SimplexCategory) :
    L.obj I ⊗ stdSimplex.obj n ⟶ L.obj (I ⊗ stdSimplex.obj n) :=
  (L.obj I ◁ (uliftStdIso n).inv) ≫ Functor.LaxMonoidal.μ L I (stdSimplex.obj n)

private theorem liftParameter_interval (I : SSet.{u + 1}) :
    liftParameter I ⦋1⦌ = (AdjunctionUniverseLift.uliftIntervalProdIso I).hom := by
  rw [AdjunctionUniverseLift.uliftIntervalProdIso, Iso.trans_hom, tensorIso_hom, Iso.refl_hom,
    Iso.symm_hom, asIso_hom, tensorHom_def]
  simp

private theorem liftParameter_naturality (I : SSet.{u + 1}) {k l : SimplexCategory}
    (f : k ⟶ l) :
    (L.obj I ◁ SSet.stdSimplex.map f) ≫ liftParameter I l =
      liftParameter I k ≫ L.map (I ◁ SSet.stdSimplex.map f) := by
  have hStd : SSet.stdSimplex.{u + 2}.map f ≫ (uliftStdIso.{u + 1, u + 2} l).inv =
      (uliftStdIso.{u + 1, u + 2} k).inv ≫ L.map (SSet.stdSimplex.{u + 1}.map f) := rfl
  unfold liftParameter
  rw [← Category.assoc, ← whiskerLeft_comp, hStd, whiskerLeft_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_right, Category.assoc]

private abbrev liftedDiagram {I : SSet.{u + 1}} (f : I ⟶ spaces.{u}) : L.obj I ⟶ spaces.{u + 1} :=
  L.map f ≫ spacesValueUniverseLift.{u}

private def liftSimplex {I : SSet.{u + 1}} (n : SimplexCategory)
    (x : (functorSimplicialSet I spaces.{u}).obj (op n)) :
    (functorSimplicialSet (L.obj I) spaces.{u + 1}).obj (op n) :=
  (functorSimplicialSetSimplexEquiv (L.obj I) spaces.{u + 1} n).symm
    (liftParameter I n ≫ L.map (functorSimplicialSetSimplexEquiv I spaces.{u} n x) ≫ spacesValueUniverseLift.{u})

private theorem liftSimplex_face {I : SSet.{u + 1}} (σ : (functorSimplicialSet I spaces.{u}) _⦋2⦌)
    (i : Fin 3) :
    (functorSimplicialSet (L.obj I) spaces.{u + 1}).δ i (liftSimplex ⦋2⦌ σ) =
      liftSimplex ⦋1⦌ ((functorSimplicialSet I spaces.{u}).δ i σ) := by
  apply (functorSimplicialSetSimplexEquiv (L.obj I) spaces.{u + 1} ⦋1⦌).injective
  let d : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ i
  change functorSimplicialSetSimplexEquiv _ _ ⦋1⦌
      ((functorSimplicialSet _ _).map d.op (liftSimplex ⦋2⦌ σ)) =
    functorSimplicialSetSimplexEquiv _ _ ⦋1⦌
      (liftSimplex ⦋1⦌ ((functorSimplicialSet I spaces.{u}).map d.op σ))
  rw [functorSimplicialSetSimplexEquiv_naturality, liftSimplex, liftSimplex,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, functorSimplicialSetSimplexEquiv_naturality,
    Functor.map_comp, ← Category.assoc, liftParameter_naturality]
  simp only [Category.assoc]

/-- The actual upward universe lift of a localization transformation. -/
private def liftComparisonHomotopy {I : SSet.{u + 1}} {f g : I ⟶ spaces.{u}}
    (H : SSet.Homotopy f g) : SSet.Homotopy (liftedDiagram f) (liftedDiagram g) := by
  let P := AdjunctionUniverseLift.uliftIntervalProdIso.{u + 1, u + 2} I
  refine simplicialHomotopyOfCylinder (P.hom ≫ L.map H.h ≫ spacesValueUniverseLift.{u}) ?_ ?_
  · rw [← Category.assoc, AdjunctionUniverseLift.uliftIntervalProdIso_ι₀, ← Functor.map_comp_assoc, H.h₀]
  · rw [← Category.assoc, AdjunctionUniverseLift.uliftIntervalProdIso_ι₁, ← Functor.map_comp_assoc, H.h₁]

private theorem liftComparisonHomotopy_edge {I : SSet.{u + 1}} {f g : I ⟶ spaces.{u}}
    (H : SSet.Homotopy f g) :
    ((functorSimplicialSetEdgeEquiv _ _).symm (liftComparisonHomotopy H)).edge =
      liftSimplex ⦋1⦌ ((functorSimplicialSetEdgeEquiv _ _).symm H).edge := by
  apply (functorSimplicialSetSimplexEquiv (L.obj I) spaces.{u + 1} ⦋1⦌).injective
  rw [functorSimplicialSetEdgeEquiv_symm_apply_edge, liftSimplex, Equiv.apply_symm_apply,
    functorSimplicialSetEdgeEquiv_symm_apply_edge, Equiv.apply_symm_apply, liftParameter_interval,
    Equiv.apply_symm_apply]
  rfl

/-- The triangle is lifted as one simplex. Thus the separately lifted
coefficient, augmentation and comparison have the specified joint witness. -/
private def liftComparisonTriangle {I : SSet.{u + 1}} {f g h : I ⟶ spaces.{u}}
    {A : SSet.Homotopy f g} {B : SSet.Homotopy g h} {C : SSet.Homotopy f h}
    (t : Edge.CompStruct ((functorSimplicialSetEdgeEquiv _ _).symm A)
      ((functorSimplicialSetEdgeEquiv _ _).symm B) ((functorSimplicialSetEdgeEquiv _ _).symm C)) :
    Edge.CompStruct ((functorSimplicialSetEdgeEquiv _ _).symm (liftComparisonHomotopy A))
      ((functorSimplicialSetEdgeEquiv _ _).symm (liftComparisonHomotopy B))
      ((functorSimplicialSetEdgeEquiv _ _).symm (liftComparisonHomotopy C)) :=
  Edge.CompStruct.mk (liftSimplex ⦋2⦌ t.simplex)
    (by rw [liftSimplex_face, t.d₂, liftComparisonHomotopy_edge])
    (by rw [liftSimplex_face, t.d₀, liftComparisonHomotopy_edge])
    (by rw [liftSimplex_face, t.d₁, liftComparisonHomotopy_edge])

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

/-- The original localization comparison retains its coherent triangle after
lifting the entire fixed-coefficient diagram. -/
private theorem exists_liftedLocalizationTriangle :
    Nonempty (Edge.CompStruct
      ((functorSimplicialSetEdgeEquiv _ _).symm (liftComparisonHomotopy
        (comparisonCylinder (J := J) (X := X) M dM hMcof hMw K)))
      ((functorSimplicialSetEdgeEquiv _ _).symm (liftComparisonHomotopy
        (augmentationHomotopy (J := J) (X := X) M dM K)))
      ((functorSimplicialSetEdgeEquiv _ _).symm (liftComparisonHomotopy
        (coefficientHomotopy (J := J) (X := X) M dM K)))) := by
  obtain ⟨t⟩ := comparisonCylinder_triangle (J := J) (X := X) M dM hMcof hMw K
  exact ⟨liftComparisonTriangle t⟩

private abbrev I := largeComparisonIndex J X

private theorem liftedAugmentationSource :
    liftedDiagram (SSet.const (value M dM (X := X) K) : comparisonIndex J X ⟶ spaces.{u}) =
      SSet.const (largeTarget M dM (X := X) K) := by
  exact SSet.const_comp _ _

private abbrev liftedCoefficientEdge :=
  (functorSimplicialSetEdgeEquiv _ _).symm
    (liftComparisonHomotopy (coefficientHomotopy (J := J) (X := X) M dM K))

private abbrev liftedAugmentationEdge :=
  ((functorSimplicialSetEdgeEquiv _ _).symm (liftComparisonHomotopy
      (augmentationHomotopy (J := J) (X := X) M dM K))).ofEq
    ((congrArg coconeDiagramVertex (liftedAugmentationSource (J := J) (X := X) M dM K)).trans
      (coconeDiagonal_eq_constVertex (I (J := J) (X := X)) spaces.{u + 1} (largeTarget M dM K)).symm) rfl

private abbrev alignedComparisonEdge :=
  ((functorSimplicialSetEdgeEquiv _ _).symm
    (largeComparisonCylinder (J := J) (X := X) M dM hMcof hMw K)).ofEq rfl
    (coconeDiagonal_eq_constVertex (I (J := J) (X := X)) spaces.{u + 1} (largeTarget M dM K)).symm

private theorem exists_alignedLocalizationTriangle :
    Nonempty (Edge.CompStruct (alignedComparisonEdge (J := J) (X := X) M hMcof hMw dM K)
      (liftedAugmentationEdge (J := J) (X := X) M dM K)
      (liftedCoefficientEdge (J := J) (X := X) M dM K)) := by
  obtain ⟨t⟩ := exists_liftedLocalizationTriangle (J := J) (X := X) M hMcof hMw dM K
  have he : (alignedComparisonEdge (J := J) (X := X) M hMcof hMw dM K).edge =
      ((functorSimplicialSetEdgeEquiv _ _).symm (liftComparisonHomotopy
        (comparisonCylinder (J := J) (X := X) M dM hMcof hMw K))).edge := by
    change ((functorSimplicialSetEdgeEquiv _ _).symm (largeComparisonCylinder M dM hMcof hMw K)).edge = _
    rw [functorSimplicialSetEdgeEquiv_symm_apply_edge, functorSimplicialSetEdgeEquiv_symm_apply_edge]
    rfl
  exact ⟨Edge.CompStruct.mk t.simplex (t.d₂.trans he.symm) t.d₀ t.d₁⟩

private theorem splitMate_coconeTriangle :
    Nonempty (Edge.CompStruct (spaceColimitUnit (coconeDiagramVertex (largeStrictDiagram (J := J) (X := X) K)))
      ((fullColimitComparison (J := J) (X := X) M dM hMcof hMw K).map
        (diagonalFunctor (largeComparisonIndex J X) spaces.{u + 1}))
      (alignedComparisonEdge (J := J) (X := X) M hMcof hMw dM K)) := by
  let := functorSimplicialSet_quasicategory (largeComparisonIndex J X) spaces.{u + 1}
  apply ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
  rw [fullColimitComparison_cocone]
  unfold alignedComparisonEdge
  simpa only [eqToHom_refl, Category.id_comp] using
    (LeanFormalizations.Quasicategories.homMk_ofEq
      ((functorSimplicialSetEdgeEquiv _ _).symm (largeComparisonCylinder M dM hMcof hMw K))
      rfl (coconeDiagonal_eq_constVertex (largeComparisonIndex J X) spaces.{u + 1}
        (largeTarget M dM (X := X) K)).symm).symm

/-- The actual displayed cone unit, split mate, original large comparison,
and lifted augmentation and coefficient transformations lie on one
tetrahedron in the actual diagram quasicategory. -/
theorem exists_splitMateLocalizationTetrahedron :
    let m := fullColimitComparison (J := J) (X := X) M dM hMcof hMw K
    let I := I (J := J) (X := X)
    let F := largeStrictDiagram K
    let u := spaceColimitUnit (coconeDiagramVertex F)
    let m' := m.map (diagonalFunctor I spaces.{u + 1})
    let g := alignedComparisonEdge (J := J) (X := X) M hMcof hMw dM K
    let a := liftedAugmentationEdge (J := J) (X := X) M dM K
    let c := liftedCoefficientEdge (J := J) (X := X) M dM K
    ∃ (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet I spaces.{u + 1})
      (f₃ : Edge.CompStruct u m' g) (f₁ : Edge.CompStruct g a c)
      (r : Edge ((diagonalFunctor I spaces.{u + 1}).app (op ⦋0⦌) (((spaceColimitFunctor (largeComparisonIndex J X)).app (op ⦋0⦌)
          (coconeDiagramVertex (largeStrictDiagram K)))))
        (coconeDiagramVertex (liftedDiagram (localDiagram (J := J) (X := X) M dM K))))
      (f₀ : Edge.CompStruct m' a r),
      SSet.stdSimplex.δ 0 ≫ T = SSet.yonedaEquiv.symm f₀.simplex ∧
      SSet.stdSimplex.δ 1 ≫ T = SSet.yonedaEquiv.symm f₁.simplex ∧
      SSet.stdSimplex.δ 3 ≫ T = SSet.yonedaEquiv.symm f₃.simplex := by
  dsimp only
  let I := I (J := J) (X := X)
  let := functorSimplicialSet_quasicategory I spaces.{u + 1}
  obtain ⟨f₃⟩ := splitMate_coconeTriangle (J := J) (X := X) M hMcof hMw dM K
  obtain ⟨f₁⟩ := exists_alignedLocalizationTriangle (J := J) (X := X) M hMcof hMw dM K
  let m' := (fullColimitComparison (J := J) (X := X) M dM hMcof hMw K).map
    (diagonalFunctor I spaces.{u + 1})
  let a := liftedAugmentationEdge (J := J) (X := X) M dM K
  obtain ⟨r, hr⟩ := exists_edge_of_homotopyCategory_hom (homMk m' ≫ homMk a)
  obtain ⟨f₀⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hr.symm
  obtain ⟨σ, hσ₀, hσ₁, hσ₃⟩ := SSet.horn₃₂.exists_desc
    (SSet.yonedaEquiv.symm f₀.simplex) (SSet.yonedaEquiv.symm f₁.simplex)
    (SSet.yonedaEquiv.symm f₃.simplex) (by simp) (by simp [m']; rfl) (by simp [a])
  obtain ⟨T, hT⟩ := SSet.Quasicategory.hornFilling (by simp) (by simp) σ
  have face (i : Fin 4) (hi : i ≠ (2 : Fin 4)) :
      SSet.stdSimplex.δ i ≫ T = SSet.horn.ι 2 i hi ≫ σ := by
    rw [hT, ← Category.assoc, SSet.horn.ι_ι]
  exact ⟨T, f₃, f₁, r, f₀, (face 0 (by decide)).trans hσ₀,
    (face 1 (by decide)).trans hσ₁, (face 3 (by decide)).trans hσ₃⟩

end

end HigherToposTheory.HoyoisEquivalenceRecognition
