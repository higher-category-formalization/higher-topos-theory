module

public import HigherToposTheory.Chapter1.GeometricKanLifting
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialMappingPathComparison
public import HigherToposTheory.Chapter2.CompositionFillerSpaces
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy

/-!
# Contractible space of composition choices on right mapping spaces

[HTT Remark 1.2.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=45)
(printed pp. 27–28) notes that while `Hom^R_S(x, y)` carries no canonical strict
composition law (see `StrictCompositeObstruction` and `StrictRightMappingComposition`),
when `S` is an `∞`-category there is a composition law
`Hom^R_S(x, y) × Hom^R_S(y, z) ⟶ Hom^R_S(x, z)` that is well-defined up to a
contractible space of choices.

We construct this space of composition choices `rightMappingCompositionChoices x y z`
directly for every quasicategory `S` and vertices `x, y, z : S _⦋0⦌`:
1. Set `P := rightMappingSpace x y ⊗ rightMappingSpace y z`. The canonical cylinder
   inclusions `Hom^R_S(x, y) ⟶ Hom_S(x, y)` and `Hom^R_S(y, z) ⟶ Hom_S(y, z)` yield
   a composable pair `rightMappingPairHorn x y z : Λ[2, 1] ⟶ (ihom P).obj S`, whose
   filler space `F := compositionFillerSpace (rightMappingPairHorn x y z)` is a
   contractible Kan complex (`compositionFillerSpace_contractible`).
2. Restricting a filler to its outer edge `δ 1` gives a canonical map
   `rightMappingOuterEdge x y z : F ⟶ (ihom P).obj (cylinderMappingFiber x z)`.
3. Since `rightMappingSpaceCylinderInclusion x z : Hom^R_S(x, z) ⟶ Hom_S(x, z)` is a
   simplicial homotopy equivalence between Kan complexes, postcomposition
   `inc : (ihom P).obj (Hom^R_S(x, z)) ⟶ (ihom P).obj (Hom_S(x, z))` is a geometric
   weak equivalence between Kan complexes, so `SimplicialMappingPath.target inc` is a
   trivial Kan fibration (`trivialKanFibrations_mappingPath_target_of_weakEquivalence`).
4. Pulling back `SimplicialMappingPath.target inc` along `rightMappingOuterEdge x y z`
   yields `rightMappingCompositionChoices x y z`:
   - it is a contractible Kan complex (`rightMappingCompositionChoices_trivialFibration`,
     `rightMappingCompositionChoices_contractible`);
   - in particular it is nonempty, giving a composition map
     `Hom^R_S(x, y) × Hom^R_S(y, z) ⟶ Hom^R_S(x, z)` (`exists_rightMappingComposition`);
   - any two vertices give simplicially homotopic composition maps
     (`rightMappingComposition_homotopic`);
   - on vertices `a : Hom^R_S(x, y)_0`, `b : Hom^R_S(y, z)_0`, any chosen composition
     realizes the composite `homMk a ≫ homMk b` in `S.HomotopyCategory`
     (`rightMappingComposition_homotopyCategory`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories (cylinderMappingFiber cylinderMappingFiberHomEquiv
  cylinderMappingFiber_kanComplex cylinderMappingFiberVertexEquiv
  homMk_eq_iff_nonempty_cylinderMappingFiberEdge HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  leftCylinderEndpoint functionSpaceDiagramPoint arrowEndpoint)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Mapping-path target of a weak equivalence between Kan complexes is a trivial fibration -/

section MappingPathTrivialFibration

private def isTerminal_mappingPath_terminal :
    IsTerminal (SimplicialMappingPath.obj (𝟙 (⊤_ SSet.{u}))) := by
  refine IsTerminal.ofUniqueHom (fun Z ↦ pullback.lift (curry (terminal.from _))
    (terminal.from Z) (terminalIsTerminal.hom_ext _ _)) (fun Z m ↦ ?_)
  apply pullback.hom_ext
  · apply uncurry_injective; exact terminalIsTerminal.hom_ext _ _
  · exact terminalIsTerminal.hom_ext _ _

private lemma mappingPath_source_rlp {X Y : SSet.{u}} [Y.KanComplex] (f : X ⟶ Y) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (SimplicialMappingPath.source f) := by
  let a : Arrow.mk f ⟶ Arrow.mk (𝟙 (⊤_ SSet.{u})) :=
    Arrow.homMk (terminal.from X) (terminal.from Y) (terminalIsTerminal.hom_ext _ _)
  have : Fibration a.right := show Fibration (terminal.from Y) from inferInstance
  have hrlp := SimplicialMappingPath.sourceComparison_rlp a
  have : IsIso (SimplicialMappingPath.source (𝟙 (⊤_ SSet.{u}))) :=
    isIso_of_isTerminal isTerminal_mappingPath_terminal terminalIsTerminal _
  have : IsIso (pullback.snd (SimplicialMappingPath.source (𝟙 (⊤_ SSet.{u}))) a.left) :=
    inferInstance
  have hfac : SimplicialMappingPath.sourceComparison a ≫
      pullback.snd (SimplicialMappingPath.source (𝟙 (⊤_ SSet.{u}))) a.left =
      SimplicialMappingPath.source f :=
    SimplicialMappingPath.sourceComparison_snd a
  rw [← hfac]
  exact MorphismProperty.comp_mem _ _ _ hrlp (MorphismProperty.of_isIso _ _)

private lemma mappingPath_target_fibration {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) : Fibration (SimplicialMappingPath.target f) := by
  let a : Arrow.mk f ⟶ Arrow.mk (𝟙 (⊤_ SSet.{u})) :=
    Arrow.homMk (terminal.from X) (terminal.from Y) (terminalIsTerminal.hom_ext _ _)
  have : Fibration a.left := show Fibration (terminal.from X) from inferInstance
  have : Fibration a.right := show Fibration (terminal.from Y) from inferInstance
  have : Fibration (SimplicialMappingPath.targetComparison a) :=
    SimplicialMappingPath.targetComparison_fibration a
  have : IsIso (SimplicialMappingPath.target (𝟙 (⊤_ SSet.{u}))) :=
    isIso_of_isTerminal isTerminal_mappingPath_terminal terminalIsTerminal _
  have : IsIso (pullback.snd (SimplicialMappingPath.target (𝟙 (⊤_ SSet.{u}))) a.right) :=
    inferInstance
  have hfac : SimplicialMappingPath.targetComparison a ≫
      pullback.snd (SimplicialMappingPath.target (𝟙 (⊤_ SSet.{u}))) a.right =
      SimplicialMappingPath.target f :=
    SimplicialMappingPath.targetComparison_snd a
  rw [← hfac]
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.comp_mem _ _ _
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance)
      (MorphismProperty.of_isIso _ _))

/-- For any geometric weak equivalence `f : X ⟶ Y` between Kan complexes, the mapping-path
target projection `SimplicialMappingPath.target f : SimplicialMappingPath.obj f ⟶ Y` is a
trivial Kan fibration. -/
theorem trivialKanFibrations_mappingPath_target_of_weakEquivalence
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    {f : X ⟶ Y} (hf : simplicialGeometricWeakEquivalences f) :
    trivialKanFibrations (SimplicialMappingPath.target f) := by
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have : Fibration (SimplicialMappingPath.source f) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 fun A B j hj ↦
      mappingPath_source_rlp f j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj)
  have hsrcW : simplicialGeometricWeakEquivalences (SimplicialMappingPath.source f) :=
    (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1
      (mappingPath_source_rlp f)
  have hincW : simplicialGeometricWeakEquivalences (SimplicialMappingPath.inclusion f) := by
    apply simplicialGeometricWeakEquivalences.of_postcomp _ (SimplicialMappingPath.source f) hsrcW
    rw [SimplicialMappingPath.inclusion_source]
    exact simplicialGeometricWeakEquivalences.of_isIso _
  have htgtW : simplicialGeometricWeakEquivalences (SimplicialMappingPath.target f) := by
    apply simplicialGeometricWeakEquivalences.of_precomp (SimplicialMappingPath.inclusion f) _ hincW
    rw [SimplicialMappingPath.inclusion_target]
    exact hf
  have : Fibration (SimplicialMappingPath.target f) := mappingPath_target_fibration f
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2 htgtW

end MappingPathTrivialFibration

/-! ### Construction of `rightMappingCompositionChoices` -/

section CompositionChoices

variable {S : SSet.{u}} (x y z : S _⦋0⦌)

/-- The product of composable right mapping spaces `Hom^R_S(x, y) × Hom^R_S(y, z)`. -/
abbrev rightMappingComposablePair : SSet.{u} :=
  rightMappingSpace x y ⊗ rightMappingSpace y z

private def leftFactorCylinder :
    rightMappingComposablePair x y z ⟶ cylinderMappingFiber x y :=
  fst _ _ ≫ rightMappingSpaceCylinderInclusion x y

private def rightFactorCylinder :
    rightMappingComposablePair x y z ⟶ cylinderMappingFiber y z :=
  snd _ _ ≫ rightMappingSpaceCylinderInclusion y z

private def leftFactorEdge : (Δ[1] : SSet.{u}) ⟶ (ihom (rightMappingComposablePair x y z)).obj S :=
  curry ((β_ _ (Δ[1] : SSet.{u})).hom ≫
    (cylinderMappingFiberHomEquiv x y (leftFactorCylinder x y z)).val)

private def rightFactorEdge : (Δ[1] : SSet.{u}) ⟶ (ihom (rightMappingComposablePair x y z)).obj S :=
  curry ((β_ _ (Δ[1] : SSet.{u})).hom ≫
    (cylinderMappingFiberHomEquiv y z (rightFactorCylinder x y z)).val)

private lemma whiskerRight_δ0_eq_leftCylinderEndpoint (P : SSet.{u}) :
    stdSimplex.δ (0 : Fin 2) ▷ P = snd (Δ[0] : SSet.{u}) P ≫ leftCylinderEndpoint 1 P := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
  · simp [leftCylinderEndpoint]

private lemma whiskerRight_δ1_eq_leftCylinderEndpoint (P : SSet.{u}) :
    stdSimplex.δ (1 : Fin 2) ▷ P = snd (Δ[0] : SSet.{u}) P ≫ leftCylinderEndpoint 0 P := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const]
  · simp [leftCylinderEndpoint]

private lemma leftFactorEdge_δ0 :
    stdSimplex.δ (0 : Fin 2) ≫ leftFactorEdge x y z =
      curry (SSet.const (X := rightMappingComposablePair x y z ⊗ Δ[0]) y) := by
  apply uncurry_injective
  rw [uncurry_natural_left, leftFactorEdge, uncurry_curry]
  have hbraid : (rightMappingComposablePair x y z ◁ stdSimplex.δ (0 : Fin 2)) ≫
      (β_ (rightMappingComposablePair x y z) Δ[1]).hom =
      (β_ (rightMappingComposablePair x y z) Δ[0]).hom ≫
        (stdSimplex.δ (0 : Fin 2) ▷ rightMappingComposablePair x y z) :=
    (BraidedCategory.braiding_naturality_right (rightMappingComposablePair x y z)
      (stdSimplex.δ (0 : Fin 2))).symm
  rw [← Category.assoc, hbraid, Category.assoc, whiskerRight_δ0_eq_leftCylinderEndpoint,
    Category.assoc, (cylinderMappingFiberHomEquiv x y (leftFactorCylinder x y z)).property.2,
    SSet.comp_const, SSet.comp_const, uncurry_curry]

private lemma leftFactorEdge_δ1 :
    stdSimplex.δ (1 : Fin 2) ≫ leftFactorEdge x y z =
      curry (SSet.const (X := rightMappingComposablePair x y z ⊗ Δ[0]) x) := by
  apply uncurry_injective
  rw [uncurry_natural_left, leftFactorEdge, uncurry_curry]
  have hbraid : (rightMappingComposablePair x y z ◁ stdSimplex.δ (1 : Fin 2)) ≫
      (β_ (rightMappingComposablePair x y z) Δ[1]).hom =
      (β_ (rightMappingComposablePair x y z) Δ[0]).hom ≫
        (stdSimplex.δ (1 : Fin 2) ▷ rightMappingComposablePair x y z) :=
    (BraidedCategory.braiding_naturality_right (rightMappingComposablePair x y z)
      (stdSimplex.δ (1 : Fin 2))).symm
  rw [← Category.assoc, hbraid, Category.assoc, whiskerRight_δ1_eq_leftCylinderEndpoint,
    Category.assoc, (cylinderMappingFiberHomEquiv x y (leftFactorCylinder x y z)).property.1,
    SSet.comp_const, SSet.comp_const, uncurry_curry]

private lemma rightFactorEdge_δ1 :
    stdSimplex.δ (1 : Fin 2) ≫ rightFactorEdge x y z =
      curry (SSet.const (X := rightMappingComposablePair x y z ⊗ Δ[0]) y) := by
  apply uncurry_injective
  rw [uncurry_natural_left, rightFactorEdge, uncurry_curry]
  have hbraid : (rightMappingComposablePair x y z ◁ stdSimplex.δ (1 : Fin 2)) ≫
      (β_ (rightMappingComposablePair x y z) Δ[1]).hom =
      (β_ (rightMappingComposablePair x y z) Δ[0]).hom ≫
        (stdSimplex.δ (1 : Fin 2) ▷ rightMappingComposablePair x y z) :=
    (BraidedCategory.braiding_naturality_right (rightMappingComposablePair x y z)
      (stdSimplex.δ (1 : Fin 2))).symm
  rw [← Category.assoc, hbraid, Category.assoc, whiskerRight_δ1_eq_leftCylinderEndpoint,
    Category.assoc, (cylinderMappingFiberHomEquiv y z (rightFactorCylinder x y z)).property.1,
    SSet.comp_const, SSet.comp_const, uncurry_curry]

private lemma rightFactorEdge_δ0 :
    stdSimplex.δ (0 : Fin 2) ≫ rightFactorEdge x y z =
      curry (SSet.const (X := rightMappingComposablePair x y z ⊗ Δ[0]) z) := by
  apply uncurry_injective
  rw [uncurry_natural_left, rightFactorEdge, uncurry_curry]
  have hbraid : (rightMappingComposablePair x y z ◁ stdSimplex.δ (0 : Fin 2)) ≫
      (β_ (rightMappingComposablePair x y z) Δ[1]).hom =
      (β_ (rightMappingComposablePair x y z) Δ[0]).hom ≫
        (stdSimplex.δ (0 : Fin 2) ▷ rightMappingComposablePair x y z) :=
    (BraidedCategory.braiding_naturality_right (rightMappingComposablePair x y z)
      (stdSimplex.δ (0 : Fin 2))).symm
  rw [← Category.assoc, hbraid, Category.assoc, whiskerRight_δ0_eq_leftCylinderEndpoint,
    Category.assoc, (cylinderMappingFiberHomEquiv y z (rightFactorCylinder x y z)).property.2,
    SSet.comp_const, SSet.comp_const, uncurry_curry]

/-- The canonical inner 2-horn `Λ[2, 1] ⟶ S^(Hom^R_S(x, y) × Hom^R_S(y, z))` encoding
the universal composable pair of right mapping morphisms. -/
def rightMappingPairHorn :
    (horn.{u} 2 1).toSSet ⟶ (ihom (rightMappingComposablePair x y z)).obj S :=
  horn₂₁.isPushout.desc (leftFactorEdge x y z) (rightFactorEdge x y z)
    ((leftFactorEdge_δ0 x y z).trans (rightFactorEdge_δ1 x y z).symm)

private lemma rightMappingPairHorn_ι₀₁ :
    horn₂₁.ι₀₁ ≫ rightMappingPairHorn x y z = leftFactorEdge x y z :=
  horn₂₁.isPushout.inl_desc _ _ _

private lemma rightMappingPairHorn_ι₁₂ :
    horn₂₁.ι₁₂ ≫ rightMappingPairHorn x y z = rightFactorEdge x y z :=
  horn₂₁.isPushout.inr_desc _ _ _

/-- The space of 2-simplex fillers for the universal composable pair in
`Fun(Hom^R_S(x, y) × Hom^R_S(y, z), S)`. -/
abbrev rightMappingHornFillers : SSet.{u} :=
  compositionFillerSpace (rightMappingPairHorn x y z)

private lemma δ1_comp_δ1 :
    (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ horn₂₁.ι₀₁ ≫ (horn.{u} 2 1).ι := by
  have h : stdSimplex.δ (2 : Fin 3) = horn₂₁.ι₀₁.{u} ≫ (horn.{u} 2 1).ι := by simp
  rw [← h]
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
    stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
  rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
  exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)

private lemma δ0_comp_δ1 :
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ horn₂₁.ι₁₂ ≫ (horn.{u} 2 1).ι := by
  have h : stdSimplex.δ (0 : Fin 3) = horn₂₁.ι₁₂.{u} ≫ (horn.{u} 2 1).ι := by simp
  rw [← h]
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
    stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
  rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
  exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)

/-- The outer edge `δ 1` of a universal 2-simplex filler lands in the mapping space
`(ihom P).obj (cylinderMappingFiber x z)`. -/
def rightMappingOuterEdge :
    rightMappingHornFillers x y z ⟶
      (ihom (rightMappingComposablePair x y z)).obj (cylinderMappingFiber x z) := by
  let P := rightMappingComposablePair x y z
  let F := rightMappingHornFillers x y z
  let q := (compositionFillerFamilyEquiv (rightMappingPairHorn x y z) (𝟙 F)).val
  have hq : ((horn.{u} 2 1).ι ▷ F) ≫ q = fst _ F ≫ rightMappingPairHorn x y z :=
    (compositionFillerFamilyEquiv (rightMappingPairHorn x y z) (𝟙 F)).property
  let u : (Δ[1] : SSet.{u}) ⊗ F ⟶ (ihom P).obj S := (stdSimplex.δ (1 : Fin 3) ▷ F) ≫ q
  let perm : (Δ[1] : SSet.{u}) ⊗ (P ⊗ F) ⟶ P ⊗ ((Δ[1] : SSet.{u}) ⊗ F) :=
    lift (snd (Δ[1] : SSet.{u}) (P ⊗ F) ≫ fst P F)
      (lift (fst (Δ[1] : SSet.{u}) (P ⊗ F)) (snd (Δ[1] : SSet.{u}) (P ⊗ F) ≫ snd P F))
  let cyl : (Δ[1] : SSet.{u}) ⊗ (P ⊗ F) ⟶ S := perm ≫ uncurry u
  have h0 : leftCylinderEndpoint 0 (P ⊗ F) ≫ cyl = SSet.const x := by
    have hperm0 : leftCylinderEndpoint 0 (P ⊗ F) ≫ perm =
        lift (fst P F) (lift (stdSimplex.isTerminalObj₀.from (P ⊗ F)) (snd P F)) ≫
          (P ◁ (stdSimplex.δ (1 : Fin 2) ▷ F)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [perm, leftCylinderEndpoint]
      · apply CartesianMonoidalCategory.hom_ext <;>
          simp [perm, leftCylinderEndpoint, stdSimplex.δ_one_eq_const]
    rw [show leftCylinderEndpoint 0 (P ⊗ F) ≫ cyl =
        (leftCylinderEndpoint 0 (P ⊗ F) ≫ perm) ≫ uncurry u from (Category.assoc _ _ _).symm,
      hperm0, Category.assoc, ← uncurry_natural_left]
    have hu0 : (stdSimplex.δ (1 : Fin 2) ▷ F) ≫ u =
        fst (Δ[0] : SSet.{u}) F ≫ curry (SSet.const (X := P ⊗ Δ[0]) x) := by
      dsimp only [u]
      rw [← Category.assoc, ← comp_whiskerRight, δ1_comp_δ1, comp_whiskerRight, comp_whiskerRight,
        Category.assoc, Category.assoc, hq, whiskerRight_fst_assoc,
        rightMappingPairHorn_ι₀₁, whiskerRight_fst_assoc, leftFactorEdge_δ1]
    rw [hu0, uncurry_natural_left, uncurry_curry]
    exact SSet.comp_const _ _
  have h1 : leftCylinderEndpoint 1 (P ⊗ F) ≫ cyl = SSet.const z := by
    have hperm1 : leftCylinderEndpoint 1 (P ⊗ F) ≫ perm =
        lift (fst P F) (lift (stdSimplex.isTerminalObj₀.from (P ⊗ F)) (snd P F)) ≫
          (P ◁ (stdSimplex.δ (0 : Fin 2) ▷ F)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [perm, leftCylinderEndpoint]
      · apply CartesianMonoidalCategory.hom_ext <;>
          simp [perm, leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
    rw [show leftCylinderEndpoint 1 (P ⊗ F) ≫ cyl =
        (leftCylinderEndpoint 1 (P ⊗ F) ≫ perm) ≫ uncurry u from (Category.assoc _ _ _).symm,
      hperm1, Category.assoc, ← uncurry_natural_left]
    have hu1 : (stdSimplex.δ (0 : Fin 2) ▷ F) ≫ u =
        fst (Δ[0] : SSet.{u}) F ≫ curry (SSet.const (X := P ⊗ Δ[0]) z) := by
      dsimp only [u]
      rw [← Category.assoc, ← comp_whiskerRight, δ0_comp_δ1, comp_whiskerRight, comp_whiskerRight,
        Category.assoc, Category.assoc, hq, whiskerRight_fst_assoc,
        rightMappingPairHorn_ι₁₂, whiskerRight_fst_assoc, rightFactorEdge_δ0]
    rw [hu1, uncurry_natural_left, uncurry_curry]
    exact SSet.comp_const _ _
  exact curry ((cylinderMappingFiberHomEquiv x z).symm ⟨cyl, h0, h1⟩)

/-- Postcomposition of maps out of `Hom^R_S(x, y) × Hom^R_S(y, z)` by the cylinder inclusion
`Hom^R_S(x, z) ⟶ Hom_S(x, z)`. -/
abbrev rightMappingCompositionInclusion :
    (ihom (rightMappingComposablePair x y z)).obj (rightMappingSpace x z) ⟶
      (ihom (rightMappingComposablePair x y z)).obj (cylinderMappingFiber x z) :=
  (ihom (rightMappingComposablePair x y z)).map (rightMappingSpaceCylinderInclusion x z)

/-- The simplicial set of composition choices
`Hom^R_S(x, y) × Hom^R_S(y, z) ⟶ Hom^R_S(x, z)` equipped with a 2-simplex composition witness
and a homotopy comparing its cylinder inclusion with the outer edge of the witness
(HTT Remark 1.2.2.4). -/
abbrev rightMappingCompositionChoices : SSet.{u} :=
  pullback (SimplicialMappingPath.target (rightMappingCompositionInclusion x y z))
    (rightMappingOuterEdge x y z)

/-- Extract the composition map `Hom^R_S(x, y) × Hom^R_S(y, z) ⟶ Hom^R_S(x, z)` from a
vertex of `rightMappingCompositionChoices x y z`. -/
def rightMappingCompositionOfVertex
    (v : (rightMappingCompositionChoices x y z) _⦋0⦌) :
    rightMappingComposablePair x y z ⟶ rightMappingSpace x z :=
  (SSet.functionSpaceVertexEquiv (rightMappingComposablePair x y z) (rightMappingSpace x z)).symm
    ((pullback.fst (SimplicialMappingPath.target (rightMappingCompositionInclusion x y z))
        (rightMappingOuterEdge x y z) ≫
      SimplicialMappingPath.source (rightMappingCompositionInclusion x y z)).app (op ⦋0⦌) v)

/-- For any quasicategory `S`, the terminal map from `rightMappingCompositionChoices x y z`
is a trivial Kan fibration. -/
theorem rightMappingCompositionChoices_trivialFibration [S.Quasicategory] :
    trivialKanFibrations (terminal.from (rightMappingCompositionChoices x y z)) := by
  let P := rightMappingComposablePair x y z
  have : (rightMappingSpace x z).KanComplex := rightMappingSpace_kanComplex x z
  have : (cylinderMappingFiber x z).KanComplex := cylinderMappingFiber_kanComplex x z
  have : ((ihom P).obj (rightMappingSpace x z)).KanComplex := inferInstance
  have : ((ihom P).obj (cylinderMappingFiber x z)).KanComplex := inferInstance
  have : ((ihom P).obj S).Quasicategory := inferInstance
  have hIncH : HasSimplicialHomotopyInverse (rightMappingCompositionInclusion x y z) :=
    hasSimplicialHomotopyInverse_ihom_map P
      (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion x z)
  have hIncW : simplicialGeometricWeakEquivalences (rightMappingCompositionInclusion x y z) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse hIncH
  have hTgt : trivialKanFibrations
      (SimplicialMappingPath.target (rightMappingCompositionInclusion x y z)) :=
    trivialKanFibrations_mappingPath_target_of_weakEquivalence hIncW
  have hProj : trivialKanFibrations
      (pullback.snd (SimplicialMappingPath.target (rightMappingCompositionInclusion x y z))
        (rightMappingOuterEdge x y z)) :=
    trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hTgt
  have hFiller : trivialKanFibrations (terminal.from (rightMappingHornFillers x y z)) := by
    have hp : trivialKanFibrations (compositionHornRestriction ((ihom P).obj S)) :=
      (quasicategory_iff_trivialKanFibrations_pre_horn ((ihom P).obj S)).1 inferInstance
    have hpull : trivialKanFibrations
        (pullback.snd (compositionHornRestriction ((ihom P).obj S))
          (functionSpaceDiagramPoint (rightMappingPairHorn x y z))) :=
      trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
    rw [show terminal.from (rightMappingHornFillers x y z) =
        pullback.snd _ _ ≫ terminal.from Δ[0] from terminalIsTerminal.hom_ext _ _]
    have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    exact trivialKanFibrations.comp_mem _ _ hpull (trivialKanFibrations.of_isIso _)
  rw [show terminal.from (rightMappingCompositionChoices x y z) =
      pullback.snd _ _ ≫ terminal.from (rightMappingHornFillers x y z) from
    terminalIsTerminal.hom_ext _ _]
  exact trivialKanFibrations.comp_mem _ _ hProj hFiller

/-- **HTT Remark 1.2.2.4**: for an `∞`-category `S`, the space of composition choices
`rightMappingCompositionChoices x y z` is a contractible Kan complex. -/
theorem rightMappingCompositionChoices_contractible [S.Quasicategory] :
    (rightMappingCompositionChoices x y z).KanComplex ∧
      HasSimplicialHomotopyInverse (terminal.from (rightMappingCompositionChoices x y z)) := by
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (terminal.from (rightMappingCompositionChoices x y z)) := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact rightMappingCompositionChoices_trivialFibration x y z
  refine ⟨?_, hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hrlp⟩
  change Fibration (terminal.from (rightMappingCompositionChoices x y z))
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact fun A B j hj ↦ hrlp j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj)

/-- In particular, `rightMappingCompositionChoices x y z` is nonempty. -/
theorem rightMappingCompositionChoices_nonempty [S.Quasicategory] :
    Nonempty ((rightMappingCompositionChoices x y z) _⦋0⦌) := by
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (terminal.from (rightMappingCompositionChoices x y z)) := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact rightMappingCompositionChoices_trivialFibration x y z
  let sq : CommSq (initial.to (rightMappingCompositionChoices x y z))
      (initial.to (Δ[0] : SSet.{u}))
      (terminal.from (rightMappingCompositionChoices x y z))
      (terminal.from (Δ[0] : SSet.{u})) := ⟨terminalIsTerminal.hom_ext _ _⟩
  have hmono : Mono (initial.to (Δ[0] : SSet.{u})) := by
    apply (NatTrans.mono_iff_mono_app _).2
    intro n
    apply (mono_iff_injective _).2
    intro a _ _
    exact ((initial.to ((Functor.const _).obj (ULift.{u} PEmpty))).app n a).down.elim
  have hlift : HasLiftingProperty (initial.to (Δ[0] : SSet.{u}))
      (terminal.from (rightMappingCompositionChoices x y z)) :=
    hrlp (initial.to (Δ[0] : SSet.{u})) hmono
  obtain ⟨L⟩ := (hlift.sq_hasLift sq).exists_lift
  exact ⟨SSet.yonedaEquiv L.l⟩

/-- Existence of a composition law `Hom^R_S(x, y) × Hom^R_S(y, z) ⟶ Hom^R_S(x, z)`
coming from a choice in the contractible choice space. -/
theorem exists_rightMappingComposition [S.Quasicategory] :
    ∃ v : (rightMappingCompositionChoices x y z) _⦋0⦌,
      ∃ c : rightMappingComposablePair x y z ⟶ rightMappingSpace x z,
        c = rightMappingCompositionOfVertex x y z v := by
  obtain ⟨v⟩ := rightMappingCompositionChoices_nonempty x y z
  exact ⟨v, rightMappingCompositionOfVertex x y z v, rfl⟩

private lemma lift_id_uncurry_yonedaEquiv_symm {A B : SSet.{u}} (f : A ⟶ B) :
    lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
      uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A B f)) = f := by
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀
  have h1 : SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A B f) = e.inv ≫ curry' f := by
    simp [SSet.functionSpaceVertexEquiv, e]
  rw [h1, uncurry_natural_left, ← Category.assoc]
  have h2 : lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫ (A ◁ e.inv) = (ρ_ A).inv := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  rw [h2, curry', uncurry_curry, Iso.inv_hom_id_assoc]

/-- Any two composition choices `v₁, v₂` in `rightMappingCompositionChoices x y z` induce
simplicially homotopic composition maps `Hom^R_S(x, y) × Hom^R_S(y, z) ⟶ Hom^R_S(x, z)`. -/
theorem rightMappingComposition_homotopic [S.Quasicategory]
    (v₁ v₂ : (rightMappingCompositionChoices x y z) _⦋0⦌) :
    Nonempty (SSet.Homotopy
      (rightMappingCompositionOfVertex x y z v₁)
      (rightMappingCompositionOfVertex x y z v₂)) := by
  let C := rightMappingCompositionChoices x y z
  let P := rightMappingComposablePair x y z
  let R := rightMappingSpace x z
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from C) := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact rightMappingCompositionChoices_trivialFibration x y z
  let ends : (boundary.{u} 1 : Subcomplex (Δ[1] : SSet.{u})).toSSet ⟶ C :=
    { app := fun n ↦ ↾fun s ↦
        if (SSet.stdSimplex.objEquiv s.1).toOrderHom 0 = 0 then
          (SSet.const (X := (Δ[1] : SSet.{u})) (Y := C) v₁).app n s.1
        else
          (SSet.const (X := (Δ[1] : SSet.{u})) (Y := C) v₂).app n s.1
      naturality := by
        intro n m f
        apply ConcreteCategory.hom_ext
        intro s
        have hconst : ∀ k : Fin (n.unop.len + 1),
            (SSet.stdSimplex.objEquiv s.1).toOrderHom k =
              (SSet.stdSimplex.objEquiv s.1).toOrderHom 0 := by
          have hns : ¬ Function.Surjective (SSet.stdSimplex.objEquiv s.1).toOrderHom := s.2
          intro k
          by_contra hne
          apply hns
          intro y
          fin_cases y
          · have : (SSet.stdSimplex.objEquiv s.1).toOrderHom 0 = 0 ∨
                (SSet.stdSimplex.objEquiv s.1).toOrderHom k = 0 := by
              generalize (SSet.stdSimplex.objEquiv s.1).toOrderHom 0 = a at hne
              generalize (SSet.stdSimplex.objEquiv s.1).toOrderHom k = b at hne
              fin_cases a <;> fin_cases b <;> simp_all
            rcases this with h | h
            · exact ⟨0, h⟩
            · exact ⟨k, h⟩
          · have : (SSet.stdSimplex.objEquiv s.1).toOrderHom 0 = 1 ∨
                (SSet.stdSimplex.objEquiv s.1).toOrderHom k = 1 := by
              generalize (SSet.stdSimplex.objEquiv s.1).toOrderHom 0 = a at hne
              generalize (SSet.stdSimplex.objEquiv s.1).toOrderHom k = b at hne
              fin_cases a <;> fin_cases b <;> simp_all
            rcases this with h | h
            · exact ⟨0, h⟩
            · exact ⟨k, h⟩
        have hmap : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f s.1)).toOrderHom 0 =
            (SSet.stdSimplex.objEquiv s.1).toOrderHom 0 :=
          hconst (f.unop.toOrderHom 0)
        change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f s.1)).toOrderHom 0 = 0 then _
            else _) =
          C.map f (if (SSet.stdSimplex.objEquiv s.1).toOrderHom 0 = 0 then _ else _)
        rw [hmap]
        split_ifs
        · exact ConcreteCategory.congr_hom
            ((SSet.const (X := (Δ[1] : SSet.{u})) (Y := C) v₁).naturality f) s.1
        · exact ConcreteCategory.congr_hom
            ((SSet.const (X := (Δ[1] : SSet.{u})) (Y := C) v₂).naturality f) s.1 }
  let sq : CommSq ends (boundary.{u} 1).ι (terminal.from C) (terminal.from Δ[1]) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have hmono : Mono (boundary.{u} 1).ι := inferInstance
  have hlift : HasLiftingProperty (boundary.{u} 1).ι (terminal.from C) :=
    hrlp (boundary.{u} 1).ι hmono
  obtain ⟨L⟩ := (hlift.sq_hasLift sq).exists_lift
  let proj : C ⟶ (ihom P).obj R :=
    pullback.fst (SimplicialMappingPath.target (rightMappingCompositionInclusion x y z))
      (rightMappingOuterEdge x y z) ≫
    SimplicialMappingPath.source (rightMappingCompositionInclusion x y z)
  let γ : (Δ[1] : SSet.{u}) ⟶ (ihom P).obj R := L.l ≫ proj
  have hγ₀ : stdSimplex.δ (1 : Fin 2) ≫ γ =
      SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv P R
        (rightMappingCompositionOfVertex x y z v₁)) := by
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ L.l = SSet.yonedaEquiv.symm v₁ := by
      let i₀ : (Δ[0] : SSet.{u}) ⟶ (boundary.{u} 1).toSSet :=
        Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
          rintro n _ ⟨t, rfl⟩
          intro h
          obtain ⟨k, hk⟩ := h (1 : Fin 2)
          rw [stdSimplex.δ_one_eq_const] at hk
          change (0 : Fin 2) = 1 at hk
          exact (by decide : (0 : Fin 2) ≠ 1) hk)
      have hi : i₀ ≫ (boundary.{u} 1).ι = stdSimplex.δ (1 : Fin 2) := Subcomplex.lift_ι _ _
      rw [← hi, Category.assoc, L.fac_left]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change ends.app (op ⦋0⦌) (i₀.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))) = v₁
      have hi0 : (SSet.stdSimplex.objEquiv
          ((i₀.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))).1)).toOrderHom 0 = 0 := by
        have h := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
          (SSet.stdSimplex.objEquiv (m.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])))).toOrderHom 0) hi
        simpa [stdSimplex.δ_one_eq_const] using h.trans (by rfl)
      simp [ends, SSet.const_app]
      intro hne; exact (hne hi0).elim
    change (stdSimplex.δ (1 : Fin 2) ≫ L.l) ≫ proj = _
    rw [h0, rightMappingCompositionOfVertex, Equiv.apply_symm_apply]
    exact SSet.yonedaEquiv_symm_comp v₁ proj
  have hγ₁ : stdSimplex.δ (0 : Fin 2) ≫ γ =
      SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv P R
        (rightMappingCompositionOfVertex x y z v₂)) := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ L.l = SSet.yonedaEquiv.symm v₂ := by
      let i₁ : (Δ[0] : SSet.{u}) ⟶ (boundary.{u} 1).toSSet :=
        Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
          rintro n _ ⟨t, rfl⟩
          intro h
          obtain ⟨k, hk⟩ := h (0 : Fin 2)
          rw [stdSimplex.δ_zero_eq_const] at hk
          change (1 : Fin 2) = 0 at hk
          exact (by decide : (1 : Fin 2) ≠ 0) hk)
      have hi : i₁ ≫ (boundary.{u} 1).ι = stdSimplex.δ (0 : Fin 2) := Subcomplex.lift_ι _ _
      rw [← hi, Category.assoc, L.fac_left]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change ends.app (op ⦋0⦌) (i₁.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))) = v₂
      have hi1 : (SSet.stdSimplex.objEquiv
          ((i₁.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))).1)).toOrderHom 0 = 1 := by
        have h := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
          (SSet.stdSimplex.objEquiv (m.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])))).toOrderHom 0) hi
        simpa [stdSimplex.δ_zero_eq_const] using h.trans (by rfl)
      simp [ends, SSet.const_app]
      intro h0; exact ((by decide : (1 : Fin 2) ≠ 0) (hi1.symm.trans h0)).elim
    change (stdSimplex.δ (0 : Fin 2) ≫ L.l) ≫ proj = _
    rw [h1, rightMappingCompositionOfVertex, Equiv.apply_symm_apply]
    exact SSet.yonedaEquiv_symm_comp v₂ proj
  refine ⟨{
    h := uncurry γ
    h₀ := by
      have hi : SSet.ι₀ (X := P) =
          lift (𝟙 P) (stdSimplex.isTerminalObj₀.from P) ≫ (P ◁ stdSimplex.δ (1 : Fin 2)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const]
      rw [hi, Category.assoc, ← uncurry_natural_left, hγ₀]
      exact lift_id_uncurry_yonedaEquiv_symm _
    h₁ := by
      have hi : SSet.ι₁ (X := P) =
          lift (𝟙 P) (stdSimplex.isTerminalObj₀.from P) ≫ (P ◁ stdSimplex.δ (0 : Fin 2)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const]
      rw [hi, Category.assoc, ← uncurry_natural_left, hγ₁]
      exact lift_id_uncurry_yonedaEquiv_symm _
    rel := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
      rintro ⟨e, _⟩; exact e.property.elim }⟩

private lemma cylinderToDelta1_eq_fst (f : (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (h0 : leftCylinderEndpoint 0 (Δ[0] : SSet.{u}) ≫ f =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
    (h1 : leftCylinderEndpoint 1 (Δ[0] : SSet.{u}) ≫ f =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) :
    f = fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨σ, t⟩
  change f.app (op n) (σ, t) = σ
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  let pt : ⦋0⦌ ⟶ n := SimplexCategory.const ⦋0⦌ n i
  have hnat := congrArg (fun g : ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})).obj (op n) ⟶
      (Δ[1] : SSet.{u}).obj (op ⦋0⦌) ↦ g (σ, t)) (f.naturality pt.op)
  have hval : (SSet.stdSimplex.objEquiv (f.app (op n) (σ, t))).toOrderHom i =
      (SSet.stdSimplex.objEquiv
        (f.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map pt.op σ, (Δ[0] : SSet.{u}).map pt.op t))).toOrderHom 0 :=
    congrArg (fun g : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ (SSet.stdSimplex.objEquiv g).toOrderHom 0) hnat.symm
  rw [hval]
  have hσi : ((SSet.stdSimplex.objEquiv σ).toOrderHom i = 0) ∨
      ((SSet.stdSimplex.objEquiv σ).toOrderHom i = 1) := by
    generalize (SSet.stdSimplex.objEquiv σ).toOrderHom i = k
    fin_cases k <;> simp
  rcases hσi with hzero | hone
  · have hpair : ((Δ[1] : SSet.{u}).map pt.op σ, (Δ[0] : SSet.{u}).map pt.op t) =
        (leftCylinderEndpoint 0 (Δ[0] : SSet.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      apply Prod.ext
      · apply SSet.stdSimplex.objEquiv.injective; ext j; fin_cases j
        exact congrArg Fin.val hzero
      · apply SSet.stdSimplex.obj₀Equiv.injective
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [hpair]
    have h0' := ConcreteCategory.congr_hom (NatTrans.congr_app h0 (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    change (f.app (op ⦋0⦌) ((leftCylinderEndpoint 0 Δ[0]).app (op ⦋0⦌) _)) = _ at h0'
    rw [h0', hzero]
    rfl
  · have hpair : ((Δ[1] : SSet.{u}).map pt.op σ, (Δ[0] : SSet.{u}).map pt.op t) =
        (leftCylinderEndpoint 1 (Δ[0] : SSet.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      apply Prod.ext
      · apply SSet.stdSimplex.objEquiv.injective; ext j; fin_cases j
        exact congrArg Fin.val hone
      · apply SSet.stdSimplex.obj₀Equiv.injective
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [hpair]
    have h1' := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    change (f.app (op ⦋0⦌) ((leftCylinderEndpoint 1 Δ[0]).app (op ⦋0⦌) _)) = _ at h1'
    rw [h1', hone]
    rfl

private lemma cylinderMappingFiberVertexEquiv_of_eq {w₁ w₂ w₁' w₂' : S _⦋0⦌}
    (h₁ : w₁ = w₁') (h₂ : w₂ = w₂') (u : (cylinderMappingFiber w₁ w₂) _⦋0⦌)
    (u' : (cylinderMappingFiber w₁' w₂') _⦋0⦌)
    (hu : (cylinderMappingFiberHomEquiv w₁ w₂ (SSet.yonedaEquiv.symm u)).val =
      (cylinderMappingFiberHomEquiv w₁' w₂' (SSet.yonedaEquiv.symm u')).val) :
    (cylinderMappingFiberVertexEquiv w₁ w₂ u).edge =
      (cylinderMappingFiberVertexEquiv w₁' w₂' u').edge := by
  subst h₁; subst h₂
  have heq : u = u' := SSet.yonedaEquiv.symm.injective
    ((cylinderMappingFiberHomEquiv w₁ w₂).injective (Subtype.ext hu))
  rw [heq]

private lemma cylinderMappingFiberVertexEquiv_edge_eq {w₁ w₂ : S _⦋0⦌}
    (u : (cylinderMappingFiber w₁ w₂) _⦋0⦌) :
    SSet.yonedaEquiv.symm (cylinderMappingFiberVertexEquiv w₁ w₂ u).edge =
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (cylinderMappingFiberHomEquiv w₁ w₂ (SSet.yonedaEquiv.symm u)).val := by
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
  let e_id : (Δ[1] : SSet.{u}).Edge v₀ v₁ :=
    SSet.Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.comp_id,
          stdSimplex.δ_one_eq_const]
        apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl)
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.comp_id,
          stdSimplex.δ_zero_eq_const]
        apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl)
  let u_id : (cylinderMappingFiber v₀ v₁) _⦋0⦌ := (cylinderMappingFiberVertexEquiv v₀ v₁).symm e_id
  have huid : (cylinderMappingFiberHomEquiv v₀ v₁ (SSet.yonedaEquiv.symm u_id)).val =
      fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) :=
    cylinderToDelta1_eq_fst _
      (cylinderMappingFiberHomEquiv v₀ v₁ (SSet.yonedaEquiv.symm u_id)).property.1
      (cylinderMappingFiberHomEquiv v₀ v₁ (SSet.yonedaEquiv.symm u_id)).property.2
  let m : (Δ[1] : SSet.{u}) ⟶ S :=
    lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      (cylinderMappingFiberHomEquiv w₁ w₂ (SSet.yonedaEquiv.symm u)).val
  have hm₀ : m.app (op ⦋0⦌) v₀ = w₁ := by
    have h0 := (cylinderMappingFiberHomEquiv w₁ w₂ (SSet.yonedaEquiv.symm u)).property.1
    have hcomp : stdSimplex.δ (1 : Fin 2) ≫ m = SSet.yonedaEquiv.symm w₁ := by
      dsimp only [m]
      rw [← Category.assoc,
        show stdSimplex.δ (1 : Fin 2) ≫
            lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) =
          leftCylinderEndpoint 0 (Δ[0] : SSet.{u}) by
          apply CartesianMonoidalCategory.hom_ext
          · simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _,
        h0]
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    have h := congrArg SSet.yonedaEquiv hcomp
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at h
    exact (congrArg (m.app (op ⦋0⦌)) (by rw [stdSimplex.δ_one_eq_const]; rfl)).symm.trans h
  have hm₁ : m.app (op ⦋0⦌) v₁ = w₂ := by
    have h1 := (cylinderMappingFiberHomEquiv w₁ w₂ (SSet.yonedaEquiv.symm u)).property.2
    have hcomp : stdSimplex.δ (0 : Fin 2) ≫ m = SSet.yonedaEquiv.symm w₂ := by
      dsimp only [m]
      rw [← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫
            lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) =
          leftCylinderEndpoint 1 (Δ[0] : SSet.{u}) by
          apply CartesianMonoidalCategory.hom_ext
          · simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _,
        h1]
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    have h := congrArg SSet.yonedaEquiv hcomp
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at h
    exact (congrArg (m.app (op ⦋0⦌)) (by rw [stdSimplex.δ_zero_eq_const]; rfl)).symm.trans h
  have hval : (cylinderMappingFiberHomEquiv (m.app (op ⦋0⦌) v₀) (m.app (op ⦋0⦌) v₁)
      (SSet.yonedaEquiv.symm
        ((LeanFormalizations.Quasicategories.cylinderMappingFiberMap m v₀ v₁).app (op ⦋0⦌) u_id))).val =
      (cylinderMappingFiberHomEquiv w₁ w₂ (SSet.yonedaEquiv.symm u)).val := by
    rw [← SSet.yonedaEquiv_symm_comp,
      LeanFormalizations.Quasicategories.cylinderMappingFiberMap_homEquiv, huid]
    dsimp only [m]
    rw [← Category.assoc]
    have hfst : fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hfst, Category.id_comp]
  have hedge : (cylinderMappingFiberVertexEquiv w₁ w₂ u).edge =
      (cylinderMappingFiberVertexEquiv (m.app (op ⦋0⦌) v₀) (m.app (op ⦋0⦌) v₁)
        ((LeanFormalizations.Quasicategories.cylinderMappingFiberMap m v₀ v₁).app (op ⦋0⦌) u_id)).edge :=
    (cylinderMappingFiberVertexEquiv_of_eq hm₀ hm₁ _ _ hval).symm
  rw [hedge, LeanFormalizations.Quasicategories.cylinderMappingFiberVertexEquiv_naturality,
    SSet.Edge.map_edge]
  dsimp only [u_id]
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change m.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = SSet.yonedaEquiv m
  rw [← SSet.yonedaEquiv_comp, Category.id_comp]

/-- The edge of `S` from `x` to `y` represented by a vertex of `rightMappingSpace x y`. -/
def rightMappingSpaceEdge {S : SSet.{u}} (x y : S _⦋0⦌)
    (a : (rightMappingSpace x y) _⦋0⦌) : S.Edge x y :=
  cylinderMappingFiberVertexEquiv x y
    ((rightMappingSpaceCylinderInclusion x y).app (op ⦋0⦌) a)

/-- `rightMappingSpaceEdge` agrees with the canonical vertex-to-edge bijection on right mapping
spaces. -/
theorem rightMappingSpaceEdge_eq_vertexEquiv {S : SSet.{u}} (x y : S _⦋0⦌)
    (a : (rightMappingSpace x y) _⦋0⦌) :
    rightMappingSpaceEdge x y a =
      LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y
        ((rightMappingSpaceIso x y).hom.app (op ⦋0⦌) a) := by
  apply SSet.Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [rightMappingSpaceEdge, cylinderMappingFiberVertexEquiv_edge_eq, ← SSet.yonedaEquiv_symm_comp,
    rightMappingSpaceCylinderInclusion_computation (n := 0), ← rightMappingSpaceIso_probe,
    SSet.yonedaEquiv_symm_comp, LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_vertex_val,
    ← Category.assoc _ _ (SSet.yonedaEquiv.symm _),
    LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_zero_comp_std, ← Category.assoc]
  rw [show lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) = 𝟙 Δ[1] by simp, Category.id_comp]

/-- Any vertex `v` of `rightMappingCompositionChoices x y z` realizes composition in
`S.HomotopyCategory` on every composable pair of vertices `(a, b)`. -/
theorem rightMappingComposition_homotopyCategory [S.Quasicategory]
    (v : (rightMappingCompositionChoices x y z) _⦋0⦌)
    (a : (rightMappingSpace x y) _⦋0⦌) (b : (rightMappingSpace y z) _⦋0⦌) :
    SSet.HomotopyCategory.homMk
      (rightMappingSpaceEdge x z
        ((rightMappingCompositionOfVertex x y z v).app (op ⦋0⦌) (a, b))) =
      SSet.HomotopyCategory.homMk (rightMappingSpaceEdge x y a) ≫
        SSet.HomotopyCategory.homMk (rightMappingSpaceEdge y z b) := by
  let P := rightMappingComposablePair x y z
  let F := rightMappingHornFillers x y z
  let inc := rightMappingCompositionInclusion x y z
  let c := rightMappingCompositionOfVertex x y z v
  let ptP : (Δ[0] : SSet.{u}) ⟶ P := SSet.yonedaEquiv.symm (a, b)
  let ptV : (Δ[0] : SSet.{u}) ⟶ rightMappingCompositionChoices x y z := SSet.yonedaEquiv.symm v
  let ptM : (Δ[0] : SSet.{u}) ⟶ SimplicialMappingPath.obj inc :=
    ptV ≫ pullback.fst (SimplicialMappingPath.target inc) (rightMappingOuterEdge x y z)
  let ptF : (Δ[0] : SSet.{u}) ⟶ F :=
    ptV ≫ pullback.snd (SimplicialMappingPath.target inc) (rightMappingOuterEdge x y z)
  let pm : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj ((ihom P).obj (cylinderMappingFiber x z)) :=
    ptM ≫ SimplicialMappingPath.path inc
  have hpm_ep (i : Fin 2) :
      leftCylinderEndpoint i (Δ[0] : SSet.{u}) ≫ uncurry pm = pm ≫ arrowEndpoint _ i := by
    rw [uncurry_eq, ← Category.assoc,
      show leftCylinderEndpoint i (Δ[0] : SSet.{u}) ≫ ((Δ[1] : SSet.{u}) ◁ pm) =
        pm ≫ leftCylinderEndpoint i _ by
        apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint],
      Category.assoc]
    rfl
  let p_edge : (Δ[1] : SSet.{u}) ⟶ (ihom P).obj (cylinderMappingFiber x z) :=
    lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ uncurry pm
  let e_fib : (Δ[1] : SSet.{u}) ⟶ cylinderMappingFiber x z :=
    lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptP) (𝟙 Δ[1]) ≫ uncurry p_edge
  have h_src : stdSimplex.δ (1 : Fin 2) ≫ e_fib =
      SSet.yonedaEquiv.symm ((rightMappingSpaceCylinderInclusion x z).app (op ⦋0⦌)
        (c.app (op ⦋0⦌) (a, b))) := by
    have hp0 : stdSimplex.δ (1 : Fin 2) ≫ p_edge =
        ptM ≫ SimplicialMappingPath.source inc ≫ inc := by
      dsimp only [p_edge]
      rw [← Category.assoc]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫
          lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) =
          leftCylinderEndpoint 0 (Δ[0] : SSet.{u}) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [h0, hpm_ep 0]
      dsimp only [pm]
      rw [Category.assoc, SimplicialMappingPath.path_initial inc]
    have hs1 : stdSimplex.δ (1 : Fin 2) ≫ e_fib =
        lift ptP (𝟙 Δ[0]) ≫ uncurry (stdSimplex.δ (1 : Fin 2) ≫ p_edge) := by
      dsimp only [e_fib]
      rw [uncurry_natural_left (stdSimplex.δ (1 : Fin 2)) p_edge,
        ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, whiskerLeft_fst]
        rw [← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (1 : Fin 2) ≫
            stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[0]), Category.id_comp]
      · simp
    rw [hs1, hp0]
    have hptS : ptM ≫ SimplicialMappingPath.source inc =
        SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv P (rightMappingSpace x z) c) := by
      dsimp only [c, rightMappingCompositionOfVertex, ptM, ptV]
      rw [Equiv.apply_symm_apply, Category.assoc, SSet.yonedaEquiv_symm_comp]
    rw [← Category.assoc, hptS, SSet.yonedaEquiv_symm_comp]
    have hcomp : ((ihom P).map (rightMappingSpaceCylinderInclusion x z)).app (op ⦋0⦌)
        (SSet.functionSpaceVertexEquiv P (rightMappingSpace x z) c) =
        SSet.functionSpaceVertexEquiv P (cylinderMappingFiber x z)
          (c ≫ rightMappingSpaceCylinderInclusion x z) :=
      SSet.functionSpaceVertexEquiv_post c (rightMappingSpaceCylinderInclusion x z)
    rw [hcomp]
    have hlift : lift ptP (𝟙 (Δ[0] : SSet.{u})) =
        ptP ≫ lift (𝟙 P) (stdSimplex.isTerminalObj₀.from P) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hlift, Category.assoc, lift_id_uncurry_yonedaEquiv_symm]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    have hptP : SSet.yonedaEquiv ptP = (a, b) := Equiv.apply_symm_apply _ _
    rw [hptP]
    rfl
  let outerAtP : (Δ[0] : SSet.{u}) ⟶ cylinderMappingFiber x z :=
    lift ptP (𝟙 Δ[0]) ≫ uncurry (ptF ≫ rightMappingOuterEdge x y z)
  have h_tgt : stdSimplex.δ (0 : Fin 2) ≫ e_fib = outerAtP := by
    have hp1 : stdSimplex.δ (0 : Fin 2) ≫ p_edge = ptF ≫ rightMappingOuterEdge x y z := by
      dsimp only [p_edge]
      rw [← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫
          lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) =
          leftCylinderEndpoint 1 (Δ[0] : SSet.{u}) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [h1, hpm_ep 1]
      dsimp only [pm, ptM, ptF]
      change (ptV ≫ pullback.fst _ _) ≫ SimplicialMappingPath.target inc = _
      rw [Category.assoc, pullback.condition, ← Category.assoc]
    have ht1 : stdSimplex.δ (0 : Fin 2) ≫ e_fib =
        lift ptP (𝟙 Δ[0]) ≫ uncurry (stdSimplex.δ (0 : Fin 2) ≫ p_edge) := by
      dsimp only [e_fib]
      rw [uncurry_natural_left (stdSimplex.δ (0 : Fin 2)) p_edge,
        ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, whiskerLeft_fst]
        rw [← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (0 : Fin 2) ≫
            stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[0]), Category.id_comp]
      · simp
    rw [ht1, hp1]
  let outerV : (cylinderMappingFiber x z) _⦋0⦌ := SSet.yonedaEquiv outerAtP
  have h_eq_outer :
      SSet.HomotopyCategory.homMk (rightMappingSpaceEdge x z (c.app (op ⦋0⦌) (a, b))) =
        SSet.HomotopyCategory.homMk (cylinderMappingFiberVertexEquiv x z outerV) := by
    rw [homMk_eq_iff_nonempty_cylinderMappingFiberEdge]
    refine ⟨SSet.Edge.mk (SSet.yonedaEquiv e_fib) ?_ ?_⟩
    · apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, h_src,
        rightMappingSpaceEdge, Equiv.symm_apply_apply]
    · apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, h_tgt,
        Equiv.symm_apply_apply]
      dsimp only [outerV]
      exact (Equiv.symm_apply_apply _ _).symm
  -- Step 2: The 2-simplex filler `ptF` evaluated at `ptP` gives a 2-simplex in `S` witnessing
  -- `homMk (outerV) = homMk (edge of a) ≫ homMk (edge of b)`.
  let q := (compositionFillerFamilyEquiv (rightMappingPairHorn x y z) (𝟙 F)).val
  have hq : ((horn.{u} 2 1).ι ▷ F) ≫ q = fst _ F ≫ rightMappingPairHorn x y z :=
    (compositionFillerFamilyEquiv (rightMappingPairHorn x y z) (𝟙 F)).property
  let σ : (Δ[2] : SSet.{u}) ⟶ S :=
    lift (stdSimplex.isTerminalObj₀.from Δ[2] ≫ ptP)
      (lift (𝟙 Δ[2]) (stdSimplex.isTerminalObj₀.from Δ[2] ≫ ptF)) ≫
      uncurry q
  have hptP : SSet.yonedaEquiv ptP = (a, b) := Equiv.apply_symm_apply _ _
  have hσ_edge (e_map : (Δ[1] : SSet.{u}) ⟶ Δ[2]) :
      e_map ≫ σ =
        lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptP)
          (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptF)) ≫
          uncurry ((e_map ▷ F) ≫ q) := by
    have hpre : e_map ≫
        lift (stdSimplex.isTerminalObj₀.from Δ[2] ≫ ptP)
          (lift (𝟙 Δ[2]) (stdSimplex.isTerminalObj₀.from Δ[2] ≫ ptF)) =
        lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptP)
          (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptF)) ≫
          (P ◁ (e_map ▷ F)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, whiskerLeft_fst]
        rw [← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (e_map ≫ stdSimplex.isTerminalObj₀.from Δ[2])
            (stdSimplex.isTerminalObj₀.from Δ[1])]
      · apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc, whiskerRight_snd]
          rw [← Category.assoc,
            stdSimplex.isTerminalObj₀.hom_ext (e_map ≫ stdSimplex.isTerminalObj₀.from Δ[2])
              (stdSimplex.isTerminalObj₀.from Δ[1])]
    dsimp only [σ]
    rw [← Category.assoc, hpre, Category.assoc, ← uncurry_natural_left]
  have hσ_d2 : S.δ 2 (SSet.yonedaEquiv σ) = (rightMappingSpaceEdge x y a).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, hσ_edge,
      show stdSimplex.δ (2 : Fin 3) = horn₂₁.ι₀₁.{u} ≫ (horn.{u} 2 1).ι by simp,
      comp_whiskerRight, Category.assoc, hq, whiskerRight_fst_assoc,
      rightMappingPairHorn_ι₀₁, leftFactorEdge, uncurry_natural_left, uncurry_curry]
    rw [rightMappingSpaceEdge, cylinderMappingFiberVertexEquiv_edge_eq,
      show SSet.yonedaEquiv.symm ((rightMappingSpaceCylinderInclusion x y).app (op ⦋0⦌) a) =
        ptP ≫ leftFactorCylinder x y z by
        dsimp only [leftFactorCylinder]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, hptP]
        rfl,
      LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_naturality]
    have hpre :
        (lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptP)
          (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptF)) ≫
          (P ◁ fst (Δ[1] : SSet.{u}) F)) ≫ (β_ P (Δ[1] : SSet.{u})).hom =
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{u}) ◁ ptP) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [show lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptP)
          (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptF)) ≫
          (P ◁ fst (Δ[1] : SSet.{u}) F) ≫ (β_ P (Δ[1] : SSet.{u})).hom ≫
          (cylinderMappingFiberHomEquiv x y (leftFactorCylinder x y z)).val =
        ((lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptP)
          (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptF)) ≫
          (P ◁ fst (Δ[1] : SSet.{u}) F)) ≫ (β_ P (Δ[1] : SSet.{u})).hom) ≫
          (cylinderMappingFiberHomEquiv x y (leftFactorCylinder x y z)).val by
        simp only [Category.assoc], hpre, Category.assoc]
  have hσ_d0 : S.δ 0 (SSet.yonedaEquiv σ) = (rightMappingSpaceEdge y z b).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, hσ_edge,
      show stdSimplex.δ (0 : Fin 3) = horn₂₁.ι₁₂.{u} ≫ (horn.{u} 2 1).ι by simp,
      comp_whiskerRight, Category.assoc, hq, whiskerRight_fst_assoc,
      rightMappingPairHorn_ι₁₂, rightFactorEdge, uncurry_natural_left, uncurry_curry]
    rw [rightMappingSpaceEdge, cylinderMappingFiberVertexEquiv_edge_eq,
      show SSet.yonedaEquiv.symm ((rightMappingSpaceCylinderInclusion y z).app (op ⦋0⦌) b) =
        ptP ≫ rightFactorCylinder x y z by
        dsimp only [rightFactorCylinder]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, hptP]
        rfl,
      LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_naturality]
    have hpre :
        (lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptP)
          (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptF)) ≫
          (P ◁ fst (Δ[1] : SSet.{u}) F)) ≫ (β_ P (Δ[1] : SSet.{u})).hom =
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{u}) ◁ ptP) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [show lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptP)
          (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptF)) ≫
          (P ◁ fst (Δ[1] : SSet.{u}) F) ≫ (β_ P (Δ[1] : SSet.{u})).hom ≫
          (cylinderMappingFiberHomEquiv y z (rightFactorCylinder x y z)).val =
        ((lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptP)
          (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptF)) ≫
          (P ◁ fst (Δ[1] : SSet.{u}) F)) ≫ (β_ P (Δ[1] : SSet.{u})).hom) ≫
          (cylinderMappingFiberHomEquiv y z (rightFactorCylinder x y z)).val by
        simp only [Category.assoc], hpre, Category.assoc]
  have hσ_d1 : S.δ 1 (SSet.yonedaEquiv σ) = (cylinderMappingFiberVertexEquiv x z outerV).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, hσ_edge]
    rw [cylinderMappingFiberVertexEquiv_edge_eq]
    dsimp only [outerV]
    rw [Equiv.symm_apply_apply]
    have houter : outerAtP = lift ptP ptF ≫ uncurry (rightMappingOuterEdge x y z) := by
      dsimp only [outerAtP]
      rw [uncurry_natural_left ptF (rightMappingOuterEdge x y z), ← Category.assoc]
      congr 1
    rw [houter, rightMappingOuterEdge, uncurry_curry,
      LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_naturality,
      Equiv.apply_symm_apply]
    have hpre :
        (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{u}) ◁ lift ptP ptF)) ≫
          lift (snd (Δ[1] : SSet.{u}) (P ⊗ F) ≫ fst P F)
            (lift (fst (Δ[1] : SSet.{u}) (P ⊗ F)) (snd (Δ[1] : SSet.{u}) (P ⊗ F) ≫ snd P F)) =
        lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptP)
          (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ ptF)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    change _ = (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      ((Δ[1] : SSet.{u}) ◁ lift ptP ptF)) ≫
      (lift (snd (Δ[1] : SSet.{u}) (P ⊗ F) ≫ fst P F)
        (lift (fst (Δ[1] : SSet.{u}) (P ⊗ F)) (snd (Δ[1] : SSet.{u}) (P ⊗ F) ≫ snd P F)) ≫
        uncurry ((stdSimplex.δ (1 : Fin 3) ▷ F) ≫ q))
    symm
    rw [← Category.assoc, hpre]
  let comp : SSet.Edge.CompStruct (rightMappingSpaceEdge x y a)
      (rightMappingSpaceEdge y z b) (cylinderMappingFiberVertexEquiv x z outerV) :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv σ) hσ_d2 hσ_d0 hσ_d1
  rw [h_eq_outer, ← SSet.HomotopyCategory.homMk_comp_homMk comp]

end CompositionChoices

end

end HigherToposTheory
