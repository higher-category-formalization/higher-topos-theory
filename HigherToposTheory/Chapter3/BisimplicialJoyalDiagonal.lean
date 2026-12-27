module

public import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter1.ReedyCoendExamples
import HigherToposTheory.Chapter3.EnrichedModel.JoyalExcellentModelCategory
import all HigherToposTheory.Chapter1.ReedyModelStructure

/-! The standard-simplex weighted realization preserves degreewise Joyal equivalences.
This uses the Reedy coend with the Joyal model structure in both simplicial-set variables. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open scoped Simplicial

universe u

namespace HigherToposTheory

open ReedyCoendExamples ReedyCategory
open SimplicialHomotopyColimitRealization

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- A degreewise categorical equivalence of simplicial objects induces a categorical
equivalence of their literal diagonals. -/
theorem categoricalEquivalences_diagonal_of_objectwise {F G : BisimplicialDiagonal.Diagram.{u}}
    (f : F ⟶ G) (hf : ∀ n, categoricalEquivalences (f.app n)) :
    categoricalEquivalences (BisimplicialDiagonal.diagonal.map f) := by
  let : ModelCategory SSet.{u} := joyalModelCategory.{u}
  have : HasLimitsOfSize.{0, 0} SSet.{u} := hasLimitsOfSizeShrink.{0, 0, u, u} _
  have : HasColimitsOfSize.{0, 0} SSet.{u} := hasColimitsOfSizeShrink.{0, 0, u, u} _
  let : CategoryWithCofibrations (SimplexCategory ⥤ SSet.{u}) :=
    reedyCategoryWithCofibrations simplexReedyCategory SSet.{u}
  let : CategoryWithFibrations (SimplexCategory ⥤ SSet.{u}) :=
    reedyCategoryWithFibrations simplexReedyCategory SSet.{u}
  let : CategoryWithWeakEquivalences (SimplexCategory ⥤ SSet.{u}) :=
    reedyCategoryWithWeakEquivalences SimplexCategory SSet.{u}
  let : ModelCategory (SimplexCategory ⥤ SSet.{u}) :=
    reedyModelCategory simplexReedyCategory SSet.{u} simplexReedyCategory_hasTrivialEndomorphisms
  let : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
    reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{u}
  let : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
    reedyCategoryWithFibrations simplexReedyCategory.op SSet.{u}
  let : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
    reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{u}
  let : ModelCategory (SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
    reedyModelCategory simplexReedyCategory.op SSet.{u} simplexReedyCategory_hasTrivialEndomorphisms.op
  have : IsCofibrant SSet.stdSimplex.{u} := by
    refine ⟨fun n ↦ ?_⟩
    rw [joyalModelCategory_classes.{u}.1]
    exact (SSet.modelCategoryQuillen.cofibration_iff _).1
      (stdSimplex_relativeLatching_cofibration.{u} n.len)
  have cofibrant (X : BisimplicialDiagonal.Diagram.{u}) : IsCofibrant X := by
    rw [isCofibrant_iff_of_isInitial _ (Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial),
      cofibration_iff]
    intro ⟨⟨n⟩⟩
    rw [joyalModelCategory_classes.{u}.1]
    exact (BisimplicialReedy.mono_iff_literalRelativeLatching_mono
      ((Functor.isInitialConst SimplexCategoryᵒᵖ initialIsInitial).to X)).1
        (NatTrans.mono_of_mono_app _) n
  have := cofibrant F
  have := cofibrant G
  have : WeakEquivalence f := by
    refine ⟨fun n ↦ ?_⟩
    rw [joyalModelCategory_classes.{u}.2.1]
    exact hf n
  let T := selfEnrichedTensors SSet.{u}
  let R := selfEnrichedCotensors (S := SSet.{u}) fun K ↦
    ((internalHomAdjunction₂.adj K).ofNatIsoLeft
      ((BraidedCategory.curriedBraidingNatIso SSet.{u}).app K)).isLeftAdjoint
  have hTensor : IsLeftQuillenBifunctor T.tensorBifunctor :=
    JoyalExcellentModelCategory.isLeftQuillenBifunctor_tensor_joyal.of_iso
      (selfEnrichedTensorsIso SSet.{u}).symm
  have hCoend := isLeftQuillenBifunctor_coendBifunctor simplexReedyCategory
    simplexReedyCategory_hasTrivialEndomorphisms
    (R.tensorCotensorBifunctorAdjunction T) T.tensorHomAdjunction
    (isLeftQuillenBifunctor_flip.2 hTensor)
  let L := (coendBifunctor (ssetTensorCotensor.{u}).tensor.flip).obj SSet.stdSimplex.{u}
  have hL : WeakEquivalence (L.map f) := by
    apply map_weakEquivalence_of_trivialCofibrations
    intro X Y _ i hi
    obtain ⟨hic, hiw⟩ := (mem_trivialCofibrations_iff i).1 hi
    exact ((mem_trivialCofibrations_iff _).1
      ((hCoend.map_cofibration SSet.stdSimplex i hic).2 hiw)).2
  let e := coendRealizationIsoWeightedRealization ssetTensorCotensor.{u}
  let i (X : BisimplicialDiagonal.Diagram.{u}) :
      L.obj X ≅ BisimplicialDiagonal.diagonal.obj X :=
    e.app X ≪≫ sset_realizationIso X ≪≫ BisimplicialDiagonal.realizationIso X
  have h : L.map f ≫ (i G).hom = (i F).hom ≫ BisimplicialDiagonal.diagonal.map f := by
    change L.map f ≫ e.hom.app G ≫ (sset_realizationIso G).hom ≫
      (BisimplicialDiagonal.realizationIso G).hom = _
    rw [← Category.assoc (L.map f), e.hom.naturality]
    rw [Category.assoc, sset_realizationIso_natural_assoc,
      BisimplicialDiagonal.realizationIso_natural]
    simp only [i, Iso.trans_hom, Category.assoc]
    rfl
  have hh : categoricalEquivalences (L.map f) := by
    rw [← joyalModelCategory_classes.{u}.2.1]
    exact (weakEquivalence_iff _).1 hL
  apply categoricalEquivalences.of_precomp (i F).hom _ (categoricalEquivalences.of_isIso _)
  rw [← h]
  exact categoricalEquivalences.comp_mem _ _ hh (categoricalEquivalences.of_isIso _)

end

end HigherToposTheory
