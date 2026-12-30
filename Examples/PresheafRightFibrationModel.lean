module

import HigherToposTheory.Chapter5.PresheafDiagramComparison
import HigherToposTheory.Chapter2.OrdinalStraighteningQuillenEquivalence
import HigherToposTheory.Chapter1.OrdinalThickeningEquivalence

/-!
# Moving example for the maps `f` and `g` of HTT Proposition 5.1.1.1

Over the non-quasicategory base `S = Λ[2, 1]`, the composite
`φ : C[Λ[2, 1]] ⟶ C[Δ[2]] ⟶ [2]` of the coherent realization of the inner horn
inclusion with the ordinal augmentation is an equivalence of simplicial categories
which is not an isomorphism. The coherent nerve of the simplicial unstraightening
functor `Un_φ`, restricted to fibrant-cofibrant objects, is then a categorical
equivalence from the fibrant-cofibrant simplicial presheaves on `[2]` to the
fibrant-cofibrant objects of the contravariant model on `Over Λ[2, 1]`, which are
exactly the right fibrations over `Λ[2, 1]`. The same holds over `Δ[2]` with the
non-invertible augmentation `C[Δ[2]] ⟶ [2]`. The restriction
`f : P''(φ) ⟶ P(Λ[2, 1])` along `φ` is a categorical equivalence as well.

The two models of `P''(φ)` (strict diagrams `[2]ᵒᵖ ⟶ SSet` and simplicial presheaf
diagrams on `[2]`) have isomorphic coherent nerves, so `f` and `g` have the common
source of HTT Proposition 5.1.1.1, and both are categorical equivalences.
-/

open CategoryTheory HomotopicalAlgebra SSet
open HigherToposTheory HigherToposTheory.PresheafModels
open HigherToposTheory.OrdinalStraighteningQuillen (Base)
open scoped Simplicial

namespace HigherToposTheory.Examples.PresheafRightFibrationModel

noncomputable section

private abbrev S : SSet.{0} := Λ[2, 1]
private abbrev hornInc : S ⟶ (Δ[2] : SSet.{0}) := (horn.{0} 2 1).ι

/-- The composite labeling functor `C[Λ[2, 1]] ⟶ C[Δ[2]] ⟶ [2]`. -/
private abbrev φ : coherentRealization.obj S ⟶ Base.{0} 2 :=
  coherentRealization.map hornInc ≫ coherentRealizationOrdinalAugmentation.{0} 2

private theorem isGeometricEquivalence_comp {A B C : SmallSimplicialCategory.{0}}
    (F : A ⟶ B) (G : B ⟶ C)
    (hF : SimplicialFunctor.IsGeometricEquivalence F)
    (hG : SimplicialFunctor.IsGeometricEquivalence G) :
    SimplicialFunctor.IsGeometricEquivalence (F ≫ G) := by
  rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff] at hF hG ⊢
  refine ⟨fun x y ↦ ?_, ?_⟩
  · let Q := simplicialGeometricWeakEquivalences.{0}.Q
    change IsIso (Q.map (F.map x y ≫ G.map (F.obj x) (F.obj y)))
    rw [Q.map_comp]
    let := hF.1 x y
    let := hG.1 (F.obj x) (F.obj y)
    infer_instance
  · have h1 := (SimplicialFunctor.isEssentiallySurjective_iff_geometric F).1 hF.2
    have h2 := (SimplicialFunctor.isEssentiallySurjective_iff_geometric G).1 hG.2
    apply (SimplicialFunctor.isEssentiallySurjective_iff_geometric (F ≫ G)).2
    constructor
    intro c
    obtain ⟨b, ⟨eb⟩⟩ := h2.mem_essImage c
    obtain ⟨a, ⟨ea⟩⟩ := h1.mem_essImage b
    exact ⟨a, ⟨(simplicialGeometricHomotopyFunctor G).forget.mapIso ea ≪≫ eb⟩⟩

private theorem φ_isGeometricEquivalence : SimplicialFunctor.IsGeometricEquivalence φ := by
  have hb : innerAnodyneExtensions hornInc :=
    innerAnodyneExtensions.horn_ι (by decide) (by decide)
  have hcat : SimplicialMap.IsCategoricalEquivalence hornInc :=
    SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hb
  exact isGeometricEquivalence_comp _ _ hcat
    (coherentRealizationOrdinalAugmentation_isGeometricEquivalence 2)

/-- `g : P''(φ) ⟶ P'(Λ[2, 1])` is a categorical equivalence. -/
example : SimplicialMap.IsCategoricalEquivalence (presheafToRightFibrationNerveMap φ) :=
  presheafToRightFibrationNerveMap_isCategoricalEquivalence φ φ_isGeometricEquivalence

/-- `f : P''(φ) ⟶ P(Λ[2, 1])`, restriction along `C[Λ[2, 1]ᵒᵖ] ≅ C[Λ[2, 1]]ᵒᵖ ⟶ [2]ᵒᵖ`,
is a categorical equivalence (corrected HTT 4.2.4.4). -/
example : SimplicialMap.IsCategoricalEquivalence (presheafStrictificationMap φ) :=
  presheafStrictificationMap_isCategoricalEquivalence φ φ_isGeometricEquivalence

/-- Both maps of HTT Proposition 5.1.1.1 over `Λ[2, 1]` are categorical equivalences. -/
example : SimplicialMap.IsCategoricalEquivalence (presheafStrictificationMap φ) ∧
      SimplicialMap.IsCategoricalEquivalence (presheafToRightFibrationNerveMap φ) :=
  presheafModels_equivalences φ φ_isGeometricEquivalence

/-- The opposite realization map of the non-invertible `φ` is a Bergner weak equivalence. -/
example : JoyalBergner.bergnerWeakEquivalences (opRealizationMap φ) :=
  opRealizationMap_bergner φ φ_isGeometricEquivalence

/-- The same over `Δ[2]` for the non-invertible augmentation `C[Δ[2]] ⟶ [2]`. -/
example : SimplicialMap.IsCategoricalEquivalence
    (presheafToRightFibrationNerveMap (coherentRealizationOrdinalAugmentation.{0} 2)) :=
  presheafToRightFibrationNerveMap_isCategoricalEquivalence _
    (coherentRealizationOrdinalAugmentation_isGeometricEquivalence 2)

/-- The target of `g` is the full subcategory of right fibrations over `Λ[2, 1]`. -/
example : letI := contravariantModelCategory S
    bifibrantObjects (Over S) = fun X : Over S ↦ LeanFormalizations.Quasicategories.rightFibrations X.hom :=
  bifibrantObjects_eq_rightFibrations S

/-- The terminal object `𝟙 : Λ[2, 1] ⟶ Λ[2, 1]` is fibrant-cofibrant, since identities
are right fibrations. -/
example : letI := contravariantModelCategory S
    bifibrantObjects (Over S) (Over.mk (𝟙 S)) := by
  rw [bifibrant_iff_isRightFibration, isRightFibration_iff_rightFibrations]
  exact MorphismProperty.id_mem _ _

/-- Every object of the contravariant model is cofibrant; in particular the horn
inclusion `Λ[2, 1] ⟶ Δ[2]`, viewed over `Δ[2]`. -/
example : letI := contravariantModelCategory (Δ[2] : SSet.{0})
    IsCofibrant (Over.mk hornInc) :=
  contravariant_isCofibrant _ _

/-- Over `Δ[2]`, the horn inclusion is fibrant-cofibrant exactly when it is a right
fibration. -/
example : letI := contravariantModelCategory (Δ[2] : SSet.{0})
    bifibrantObjects (Over (Δ[2] : SSet.{0})) (Over.mk hornInc) ↔ IsRightFibration hornInc :=
  bifibrant_iff_isRightFibration _ _


/-- **HTT Proposition 5.1.1.1 over `Λ[2, 1]`.** With the common source `P''(φ)`, both
`f : P''(φ) ⟶ P(Λ[2, 1])` and `g : P''(φ) ⟶ P'(Λ[2, 1])` are categorical equivalences. -/
example : SimplicialMap.IsCategoricalEquivalence (presheafModelRestrictionMap φ) ∧
    SimplicialMap.IsCategoricalEquivalence (presheafToRightFibrationNerveMap φ) :=
  presheafModels_isCategoricalEquivalence φ φ_isGeometricEquivalence

/-- On mapping spaces of simplicial presheaves on `[2]`, the comparison with the end
enrichment of strict diagrams is invertible. -/
example (F G : SimplicialPresheafDiagram (Base.{0} 2)) :
    homToDiagram F G ≫ diagramToHom F G = 𝟙 _ ∧ diagramToHom F G ≫ homToDiagram F G = 𝟙 _ :=
  ⟨homToDiagram_diagramToHom F G, diagramToHom_homToDiagram F G⟩

end

end HigherToposTheory.Examples.PresheafRightFibrationModel
