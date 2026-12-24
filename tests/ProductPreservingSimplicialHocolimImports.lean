module

import HigherToposTheory.Chapter5.ProductPreservingSimplicialHocolim

/-! Narrow-import API regression test for
`HigherToposTheory.Chapter5.ProductPreservingSimplicialHocolim`
(HTT Proposition 5.5.9.14 and Lemma 5.5.9.15). -/

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open HigherToposTheory HigherToposTheory.ProductPreservingDiagramModel
open HigherToposTheory.ProductPreservingSimplicialHocolim
open LeanFormalizations.Quasicategories (toKanHomotopyCategory KanHomotopyCategory)

universe u

noncomputable section

section PublicAPI

variable {C : Type u} [SmallCategory C]

/-! ### Simplicial diagrams, diagonal, and strict colimit API -/

example : Type (u + 1) := SimplicialDiagram C
example : Type (u + 1) := SmallSimplicialDiagram C

example : SimplicialDiagram C ≌ SmallSimplicialDiagram C := reindexStrict
example (F : SimplicialDiagram C) (c : C) : BisimplicialDiagonal.Diagram.{u} := evalDiagram F c
example {F G : SimplicialDiagram C} (f : F ⟶ G) (c : C) :
    evalDiagram F c ⟶ evalDiagram G c := evalDiagramMap f c
example (D : BisimplicialDiagonal.Diagram.{u}) :
    BisimplicialDiagonal.diagonal.obj D ⟶ colimit D := diagAugmentation D
example (F : SimplicialDiagram C) : C ⥤ SSet.{u} := diagonalFunctor F
example (F : SimplicialDiagram C) : PreservesFiniteProducts (diagonalFunctor F) :=
  preservesFiniteProducts_diagonalFunctor F
example (F : SimplicialDiagram C) : Diagram C := diagonalObj F
example : SimplicialDiagram C ⥤ Diagram C := diagonal
example (F : SimplicialDiagram C) (c : C) :
    ((diagonal.obj F).obj).obj c = BisimplicialDiagonal.diagonal.obj (evalDiagram F c) :=
  diagonal_obj_app F c
example {F G : SimplicialDiagram C} (f : F ⟶ G) (c : C) :
    ((diagonal.map f).hom).app c = BisimplicialDiagonal.diagonal.map (evalDiagramMap f c) :=
  diagonal_map_app f c

-- Verify `@[expose]` transparency on core definitions
example (F : SimplicialDiagram C) (c : C) :
    evalDiagram F c = F ⋙ inclusion C ⋙ (CategoryTheory.evaluation C SSet.{u}).obj c := rfl
example (F : SimplicialDiagram C) : diagonal.obj F = diagonalObj F := rfl

section WithFiniteProducts

variable [HasFiniteProducts C]

example (X : Diagram C) : reflection.obj ((inclusion C).obj X) ≅ X := reflectionCounitIso X
example (F : SimplicialDiagram C) : Diagram C := strictColimit F
example (F : SimplicialDiagram C) (n : SimplexCategoryᵒᵖ) :
    F.obj n ⟶ strictColimit F := strictColimitι F n
example (F : SimplicialDiagram C) : Cocone F := strictColimitCocone F
example (F : SimplicialDiagram C) : IsColimit (strictColimitCocone F) := strictColimitIsColimit F
example {F G : SimplicialDiagram C} (f : F ⟶ G) :
    strictColimit F ⟶ strictColimit G := strictColimitMap f
example {F G : SimplicialDiagram C} (f : F ⟶ G) (n : SimplexCategoryᵒᵖ) :
    strictColimitι F n ≫ strictColimitMap f = f.app n ≫ strictColimitι G n :=
  strictColimitι_comp_map f n
example (F : SimplicialDiagram C) : strictColimitMap (𝟙 F) = 𝟙 (strictColimit F) :=
  strictColimitMap_id F
example {F G H : SimplicialDiagram C} (f : F ⟶ G) (g : G ⟶ H) :
    strictColimitMap (f ≫ g) = strictColimitMap f ≫ strictColimitMap g :=
  strictColimitMap_comp f g
example (F : SimplicialDiagram C) (c : C) :
    colimit (evalDiagram F c) ⟶ (strictColimit F).obj.obj c := colimitEvalComparison F c
example {F G : SimplicialDiagram C} (f : F ⟶ G) (c : C) :
    Limits.colimMap (evalDiagramMap f c) ≫ colimitEvalComparison G c =
      colimitEvalComparison F c ≫ ((strictColimitMap f).hom).app c :=
  colimitEvalComparison_naturality f c
example (F : SimplicialDiagram C) : diagonal.obj F ⟶ strictColimit F := augmentation F
example (F : SimplicialDiagram C) (c : C) :
    ((augmentation F).hom).app c =
      diagAugmentation (evalDiagram F c) ≫ colimitEvalComparison F c :=
  augmentation_app F c
example {F G : SimplicialDiagram C} (f : F ⟶ G) :
    diagonal.map f ≫ augmentation G = augmentation F ≫ strictColimitMap f :=
  augmentation_naturality f

/-! ### Projective model structure and HTT Proposition 5.5.9.14 -/

example : ModelCategory (SmallSimplicialDiagram C) := projectiveStrictModelCategory
example {F G : SmallSimplicialDiagram C} (f : F ⟶ G) :
    letI := projectiveStrictModelCategory (C := C)
    weakEquivalences (SmallSimplicialDiagram C) f ↔
      ∀ m c, simplicialGeometricWeakEquivalences ((f.app m).hom.app c) :=
  projectiveStrictModelCategory_weakEquivalences f
example {F G : SmallSimplicialDiagram C} (f : F ⟶ G) :
    letI := projectiveStrictModelCategory (C := C)
    fibrations (SmallSimplicialDiagram C) f ↔
      ∀ m c, modelCategoryQuillen.J.rlp ((f.app m).hom.app c) :=
  projectiveStrictModelCategory_fibrations f
example {F G : SimplicialDiagram C} (f : F ⟶ G)
    (hf : ∀ n c, simplicialGeometricWeakEquivalences ((f.app n).hom.app c)) :
    letI := modelCategory (C := C)
    weakEquivalences (Diagram C) (diagonal.map f) :=
  diagonal_map_weakEquivalence f hf
example (P : SimplicialDiagram C)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P)) :
    letI := modelCategory (C := C)
    weakEquivalences (Diagram C) (augmentation P) :=
  augmentation_weakEquivalence_of_isCofibrant P hP

example (F : SimplicialDiagram C) : SimplicialDiagram C := projectiveResolution F
example (F : SimplicialDiagram C) : projectiveResolution F ⟶ F := projectiveResolutionTo F
example (F : SimplicialDiagram C) :
    letI := projectiveStrictModelCategory (C := C)
    IsCofibrant (reindexStrict.functor.obj (projectiveResolution F)) :=
  projectiveResolution_isCofibrant F
example (F : SimplicialDiagram C) (n : SimplexCategoryᵒᵖ) (c : C) :
    trivialKanFibrations (((projectiveResolutionTo F).app n).hom.app c) :=
  projectiveResolutionTo_trivialKanFibration F n c
example (F : SimplicialDiagram C) (n : SimplexCategoryᵒᵖ) (c : C) :
    simplicialGeometricWeakEquivalences (((projectiveResolutionTo F).app n).hom.app c) :=
  projectiveResolutionTo_weakEquivalence F n c
example (F : SimplicialDiagram C) : StrictHomotopyCategory C := homotopyColimit F
example (F : SimplicialDiagram C) :
    homotopyColimit F ⟶ (toStrictHomotopyCategory C).obj (diagonal.obj F) := gamma F
example (F : SimplicialDiagram C) :
    (toStrictHomotopyCategory C).map (augmentation (projectiveResolution F)) ≫ gamma F =
      (toStrictHomotopyCategory C).map (diagonal.map (projectiveResolutionTo F)) :=
  gamma_fac F
example (F : SimplicialDiagram C) : IsIso (gamma F) := isIso_gamma F
example {F P : SimplicialDiagram C} (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P)) :
    (toStrictHomotopyCategory C).obj (strictColimit P) ⟶
      (toStrictHomotopyCategory C).obj (diagonal.obj F) :=
  gammaOf p hP
example {F P : SimplicialDiagram C} (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P)) :
    (toStrictHomotopyCategory C).map (augmentation P) ≫ gammaOf p hP =
      (toStrictHomotopyCategory C).map (diagonal.map p) :=
  gammaOf_fac p hP
example {F P : SimplicialDiagram C} (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P))
    (hp : ∀ n c, simplicialGeometricWeakEquivalences ((p.app n).hom.app c)) :
    IsIso (gammaOf p hP) :=
  isIso_gammaOf p hP hp

/-! ### HTT Lemma 5.5.9.15 -/

example (c : C) : StrictHomotopyCategory C ⥤ KanHomotopyCategory.{u} := derivedEval c
example (c : C) :
    ProductPreservingDiagramSimplicial.evaluationAt c ⋙ toKanHomotopyCategory ≅
      toStrictHomotopyCategory C ⋙ derivedEval c :=
  derivedEvalIso c
example {F P : SimplicialDiagram C} (c : C)
    (p : P ⟶ F) (hp : ∀ n c', trivialKanFibrations ((p.app n).hom.app c'))
    {Q : BisimplicialDiagonal.Diagram.{u}} (q : Q ⟶ evalDiagram F c)
    (hQ : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
      IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj Q)) :
    ∃ l : Q ⟶ evalDiagram P c, l ≫ evalDiagramMap p c = q :=
  exists_evalLift_of_trivialKanFibration c p hp q hQ
example {D Q : BisimplicialDiagonal.Diagram.{u}} (q : Q ⟶ D)
    (hQ : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
      IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj Q)) :
    toKanHomotopyCategory.obj (colimit Q) ⟶
      toKanHomotopyCategory.obj (BisimplicialDiagonal.diagonal.obj D) :=
  bisimplicialGammaOf q hQ
example {D Q : BisimplicialDiagonal.Diagram.{u}} (q : Q ⟶ D)
    (hQ : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
      IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj Q)) :
    toKanHomotopyCategory.map (diagAugmentation Q) ≫ bisimplicialGammaOf q hQ =
      toKanHomotopyCategory.map (BisimplicialDiagonal.diagonal.map q) :=
  bisimplicialGammaOf_fac q hQ
example {D Q : BisimplicialDiagonal.Diagram.{u}} (q : Q ⟶ D)
    (hQ : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
      IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj Q))
    (hq : ∀ n, simplicialGeometricWeakEquivalences (q.app n)) :
    IsIso (bisimplicialGammaOf q hQ) :=
  isIso_bisimplicialGammaOf q hQ hq
example {F P : SimplicialDiagram C} (c : C)
    (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P))
    (hp : ∀ n c', simplicialGeometricWeakEquivalences ((p.app n).hom.app c'))
    {Q : BisimplicialDiagonal.Diagram.{u}} (q : Q ⟶ evalDiagram F c)
    (hQ : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
      IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj Q))
    (hq : ∀ n, simplicialGeometricWeakEquivalences (q.app n))
    (l : Q ⟶ evalDiagram P c) (hl : l ≫ evalDiagramMap p c = q) :
    simplicialGeometricWeakEquivalences (Limits.colimMap l ≫ colimitEvalComparison P c) :=
  colimitEvalLift_weakEquivalence c p hP hp q hQ hq l hl
example {F P : SimplicialDiagram C} (c : C)
    (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P))
    {Q : BisimplicialDiagonal.Diagram.{u}} (q : Q ⟶ evalDiagram F c)
    (hQ : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
      IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj Q))
    (l : Q ⟶ evalDiagram P c) (hl : l ≫ evalDiagramMap p c = q) :
    (toKanHomotopyCategory.map (Limits.colimMap l ≫ colimitEvalComparison P c) ≫
      (derivedEvalIso c).hom.app (strictColimit P)) ≫
      (derivedEval c).map (gammaOf p hP) =
    bisimplicialGammaOf q hQ ≫ (derivedEvalIso c).hom.app (diagonal.obj F) :=
  colimitEvalLift_comp_gammaOf c p hP q hQ l hl
example {F P : SimplicialDiagram C} (c : C)
    (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P))
    (hp : ∀ n c', simplicialGeometricWeakEquivalences ((p.app n).hom.app c'))
    {Q : BisimplicialDiagonal.Diagram.{u}} (q : Q ⟶ evalDiagram F c)
    (hQ : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
      IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj Q))
    (hq : ∀ n, simplicialGeometricWeakEquivalences (q.app n))
    (l : Q ⟶ evalDiagram P c) (hl : l ≫ evalDiagramMap p c = q) :
    IsIso (toKanHomotopyCategory.map (Limits.colimMap l ≫ colimitEvalComparison P c) ≫
      (derivedEvalIso c).hom.app (strictColimit P)) :=
  isIso_colimitEvalLift c p hP hp q hQ hq l hl
example (F : SimplicialDiagram C) (c : C) :
    BisimplicialDiagonal.homotopyColimit (evalDiagram F c) ⟶
      (derivedEval c).obj (homotopyColimit F) :=
  evalHocolimComparison F c
example (F : SimplicialDiagram C) (c : C) :
    evalHocolimComparison F c ≫ (derivedEval c).map (gamma F) =
      BisimplicialDiagonal.gamma (evalDiagram F c) ≫
        (derivedEvalIso c).hom.app (diagonal.obj F) :=
  evalHocolimComparison_comp_gamma F c
example (F : SimplicialDiagram C) (c : C) : IsIso (evalHocolimComparison F c) :=
  isIso_evalHocolimComparison F c
example {F P : SimplicialDiagram C} (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P))
    (hp : ∀ n c, simplicialGeometricWeakEquivalences ((p.app n).hom.app c)) (c : C) :
    BisimplicialDiagonal.homotopyColimit (evalDiagram F c) ⟶
      (derivedEval c).obj ((toStrictHomotopyCategory C).obj (strictColimit P)) :=
  evalHocolimComparisonOf p hP hp c
example {F P : SimplicialDiagram C} (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P))
    (hp : ∀ n c, simplicialGeometricWeakEquivalences ((p.app n).hom.app c)) (c : C) :
    evalHocolimComparisonOf p hP hp c ≫ (derivedEval c).map (gammaOf p hP) =
      BisimplicialDiagonal.gamma (evalDiagram F c) ≫
        (derivedEvalIso c).hom.app (diagonal.obj F) :=
  evalHocolimComparisonOf_comp_gammaOf p hP hp c
example {F P : SimplicialDiagram C} (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P))
    (hp : ∀ n c, simplicialGeometricWeakEquivalences ((p.app n).hom.app c)) (c : C) :
    IsIso (evalHocolimComparisonOf p hP hp c) :=
  isIso_evalHocolimComparisonOf p hP hp c

end WithFiniteProducts

end PublicAPI

end
