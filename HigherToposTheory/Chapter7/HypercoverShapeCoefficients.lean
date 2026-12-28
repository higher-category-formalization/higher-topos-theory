module

public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter6.LocalModelStructure.InjectivePresheafComparison
public import HigherToposTheory.Chapter6.LocalicSheafEquivalence
public import HigherToposTheory.Chapter7.BoundedHypercoverProSpace
public import HigherToposTheory.Chapter7.CompletedHypercoverColimit
public import HigherToposTheory.Chapter7.PresheafToposProducts
import all HigherToposTheory.Chapter7.CompletedHypercoverColimit
import HigherToposTheory.Chapter5.GeneratedLocalSmallness
import HigherToposTheory.Chapter5.PresheafPresentability
import all HigherToposTheory.Chapter7.PresheafToposProducts

/-!
# Coefficients for the varying bounded hypercover comparison

[Hoyois, *Higher Galois Theory*, Proposition 5.1](https://hoyois.app.uni-regensburg.de/papers/highergalois.pdf#page=13)
uses the constant coefficient followed by sheafification and hypercompletion.
The coefficient unit here acts on the entire product of the actual bounded
opposite index with the Kan test-space category.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

open LocalModelStructure

local notation "Sheaves" J => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology J))
local notation "Hypersheaves" J => SSet.Subcomplex.toSSet (hypercompletion (Sheaves J))

namespace StrictHypercoverMapping

open LocalModelStructure FilteredDiagonalBaseChange PresheafToposProducts

universe u

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  {X : C} (hX : IsTerminal X)
  (a : presheaves (nerve C) ⟶ (Sheaves J)) (L : (Sheaves J) ⟶ (Hypersheaves J))
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)
  (haLex : IsLeftExact a) (hLLex : IsLeftExact L)

/-- Global sections on a site with a final object are evaluation at it after the original
two inclusions. The specified inverse image uses the named reflectors. -/
@[expose] public noncomputable def namedGlobalSections :
    GeometricMorphism.{u, u + 1} (Hypersheaves J) spaces.{u} :=
  let e := evalAtFinalGeometricMorphism (nerve C)
    ((isFinal_nerve_iff_nonempty_isTerminal X).2 ⟨hX⟩) isInfinityTopos_spaces.{u}
  let s : GeometricMorphism.{u, u + 1} (Sheaves J) (presheaves (nerve C)) :=
    ⟨isInfinityTopos_sheavesOnSite (nerveTopology J), e.sourceTopos,
      (SiteSheaves.sheavesOnSite (nerveTopology J)).ι, a, ha, haLex⟩
  let h : GeometricMorphism.{u, u + 1} (Hypersheaves J) (Sheaves J) :=
    ⟨isInfinityTopos_hypercompletion_sheavesOnSite C J, s.sourceTopos,
      (hypercompletion (Sheaves J)).ι, L, hL, hLLex⟩
  (h.comp s).comp e

/-- The actual inverse image of the test space is its constant presheaf followed by
the chosen sheafification and hypercompletion. -/
public theorem namedGlobalSections_inverseImage (K : KanCat.{u}) :
    (namedGlobalSections J hX a L ha hL haLex hLLex).inverseImage.app (op ⦋0⦌)
        (spaces.ofKan K) =
      (a ≫ L).app (op ⦋0⦌) (presheaves.const (nerve C) K) := by
  have hdiag : (diagonalFunctor ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op)
      spaces.{u}).app (op ⦋0⦌) (spaces.ofKan K) = presheaves.const (nerve C) K := by
    apply (presheaves.vertexEquiv (nerve C)).injective
    rw [presheaves.vertexEquiv_const]
    exact diagonalFunctor_vertex _ _ _
  exact congrArg ((a ≫ L).app (op ⦋0⦌)) hdiag

end StrictHypercoverMapping

namespace HoyoisTestSpaceNaturality

open StrictHypercoverMapping LocalModelStructure FilteredDiagonalBaseChange PresheafToposProducts
open HypercoverInitiality HypercoverIndex

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  {X : C} (hX : IsTerminal X)
  (a : presheaves (nerve C) ⟶ (Sheaves J)) (L : (Sheaves J) ⟶ (Hypersheaves J))
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)
  (haLex : IsLeftExact a) (hLLex : IsLeftExact L)

/-- The named reflectors act on the coherent constant presheaf in every degree. -/
public theorem inverseImage_eq_testPresheaf :
    (namedGlobalSections J hX a L ha hL haLex hLLex).inverseImage =
      testPresheaf C ≫ a ≫ L := by
  change (testPresheaf C ≫ a ≫ L) = _
  rfl

/-- Evaluation at the original final site object recovers the whole test diagram. -/
public theorem testPresheaf_comp_evalAtFinal (x : (nerve C) _⦋0⦌) :
    testPresheaf C ≫ evalAtFinal (nerve C) x spaces.{u} = 𝟙 spaces.{u} :=
  diagonalFunctor_comp_evalAtVertex _ _ _

/-- The codomain functor in (5.2) is the shape functor for the displayed global sections. -/
public theorem namedShapeFunctor_eq_testPresheaf :
    let π := namedGlobalSections J hX a L ha hL haLex hLLex
    π.inverseImage ≫ π.pushforward =
      testPresheaf C ≫ a ≫ L ≫ (hypercompletion (Sheaves J)).ι ≫
        (SiteSheaves.sheavesOnSite (nerveTopology J)).ι ≫
          evalAtFinal (nerve C) (nerveEquiv.symm X) spaces.{u} := by
  dsimp only
  rw [inverseImage_eq_testPresheaf]
  simp only [Category.assoc]
  rfl

/-- The unit of the composite localization, with exactly the two named inclusions. -/
public def presheafLocalizationUnit :
    AdjunctionUnitTransformation (a ≫ L)
      ((hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι) := by
  let : (Sheaves J).Quasicategory := fullSubcategory_quasicategory _
  let : (Hypersheaves J).Quasicategory := fullSubcategory_quasicategory _
  exact ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).mp
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ ha hL)).choose

/-- The coefficient unit simultaneously on all simplices of the actual test-space category. -/
public def testCoefficientCylinder :
    spaces.{u} ⊗ (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve C) :=
  testPresheaf C ▷ _ ≫ (presheafLocalizationUnit J a L ha hL).h

public theorem testCoefficientCylinder_source :
    SSet.ι₀ ≫ testCoefficientCylinder J a L ha hL = testPresheaf C := by
  rw [testCoefficientCylinder, SSet.ι₀_comp_assoc, (presheafLocalizationUnit J a L ha hL).h₀,
    Category.comp_id]

public theorem testCoefficientCylinder_target :
    SSet.ι₁ ≫ testCoefficientCylinder J a L ha hL =
      testPresheaf C ≫ a ≫ L ≫ (hypercompletion (Sheaves J)).ι ≫
        (SiteSheaves.sheavesOnSite (nerveTopology J)).ι := by
  rw [testCoefficientCylinder, SSet.ι₁_comp_assoc, (presheafLocalizationUnit J a L ha hL).h₁]
  simp only [Category.assoc]

private theorem oppositeLocallySmall {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsLocallySmallQuasicategory.{u, u + 1} D) :
    ∀ x y : D.op _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y) := by
  intro x y
  obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := opObjEquiv.symm.surjective y
  exact (isEssentiallySmallSpace_rightMappingSpace_op_iff y x).2 (hD y x)

/-- The locally small covariant Yoneda pairing, evaluated on the given two variables. -/
public def smallMappingDiagram {D T : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsLocallySmallQuasicategory.{u, u + 1} D) (p : T ⟶ D.op) (q : T ⟶ D) :
    T ⟶ spaces.{u} :=
  letI : D.op.Quasicategory := quasicategory_op
  let e := (opFunctorCompOpFunctorIso.app D).inv
  lift (q ≫ e) (p ≫ locallySmallYonedaEmbedding D.op (oppositeLocallySmall hD)) ≫ uncurry (𝟙 ((ihom D.op.op).obj spaces.{u}))

private theorem smallMappingDiagram_pre {D T S : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsLocallySmallQuasicategory.{u, u + 1} D) (p : T ⟶ D.op) (q : T ⟶ D) (f : S ⟶ T) :
    f ≫ smallMappingDiagram hD p q = smallMappingDiagram hD (f ≫ p) (f ≫ q) := by
  unfold smallMappingDiagram
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
  simp only [Category.assoc]

variable (X)

/-- In the contravariant variable use the opposite of the original bounded inclusion
followed by the coherent projection of the completed hypercovers. -/
public def boundedPresheafProjectionOp : BoundedMappingIndex J X ⟶ (presheaves (nerve C)).op :=
  SSet.opFunctor.map (smallInclusion (ObjectClass.split J X) ≫ completedPresheafProjection)

private abbrev testIndex := BoundedMappingIndex J X ⊗ spaces.{u}

private abbrev projection := fst (BoundedMappingIndex J X) spaces.{u} ≫ boundedPresheafProjectionOp J X
private abbrev coefficient := snd (BoundedMappingIndex J X) spaces.{u} ≫ testPresheaf C

private abbrev locallySmallPresheaves (C : Type u) [SmallCategory C] :
    IsLocallySmallQuasicategory.{u, u + 1} (presheaves (nerve C)) :=
  isLocallySmallQuasicategory_printedPresheaves (nerve C)

/-- The actual projected presheaf paired with the original test space, valued in small spaces. -/
public def smallIntrinsicSource : BoundedMappingIndex J X ⊗ spaces.{u} ⟶ spaces.{u} :=
  smallMappingDiagram (locallySmallPresheaves C) (projection J X) (coefficient J X)

/-- The same pairing with the named localized coefficient. -/
public def smallIntrinsicLocalized : BoundedMappingIndex J X ⊗ spaces.{u} ⟶ spaces.{u} :=
  smallMappingDiagram (locallySmallPresheaves C) (projection J X)
    (coefficient J X ≫ a ≫ L ≫ (hypercompletion (Sheaves J)).ι ≫
      (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)

/-- The structured coefficient edge is induced by the named unit in every degree, in the same
universe as the bounded pro-space functor. -/
public def smallIntrinsicCoefficientCylinder :
    (BoundedMappingIndex J X ⊗ spaces.{u}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  smallMappingDiagram (locallySmallPresheaves C)
    (fst (testIndex J X) _ ≫ projection J X)
    (snd (BoundedMappingIndex J X) spaces.{u} ▷ _ ≫ testCoefficientCylinder J a L ha hL)

public theorem smallIntrinsicCoefficientCylinder_source :
    SSet.ι₀ ≫ smallIntrinsicCoefficientCylinder J X a L ha hL = smallIntrinsicSource J X := by
  rw [smallIntrinsicCoefficientCylinder, smallMappingDiagram_pre, SSet.ι₀_comp_assoc,
    testCoefficientCylinder_source]
  congr 1

public theorem smallIntrinsicCoefficientCylinder_target :
    SSet.ι₁ ≫ smallIntrinsicCoefficientCylinder J X a L ha hL = smallIntrinsicLocalized J X a L := by
  rw [smallIntrinsicCoefficientCylinder, smallMappingDiagram_pre, SSet.ι₁_comp_assoc,
    testCoefficientCylinder_target]
  unfold smallIntrinsicLocalized
  simp [SSet.ι₁]

end

end HoyoisTestSpaceNaturality

end HigherToposTheory
