module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.WalkingArrowEvaluation
import all HigherToposTheory.Chapter4.WeakExponentialLimit.WalkingArrowBlocks
import all HigherToposTheory.Chapter4.WeakExponentialLimit.WalkingArrowTransformations
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonInduction
import all LeanFormalizations.Quasicategories.RightMappingSpaces
import all LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import all LeanFormalizations.Quasicategories.TwistedArrowCenteredFibers
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.TwistedArrowHorn

/-!
# The walking-arrow comparison is a homotopy equivalence

Evaluate the two section legs at their terminal vertices. On the source these
correspond respectively to restricting a cone to the initial vertex of `E`
and a slice section to the terminal vertex of `Z`. Both are equivalences;
the remaining maps are the point mapping-space comparisons.
-/

public section

set_option autoImplicit false

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories AugmentedSimplexCategory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.WeakExponentialLimit.WalkingArrowPrism

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "joinMap" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
local notation "I" => (Δ[1] : SSet)
local notation "P" => (Δ[0] : SSet)
local notation "RM" => LeanFormalizations.Quasicategories.rightMappingSpace
local notation "RMHom" => LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv

variable {A B C T : SSet.{u}}

local notation "op₀" => Iso.inv (stdSimplex.opIso ⦋0⦌)
local notation "op₁" => Iso.inv (stdSimplex.opIso ⦋1⦌)

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

private theorem point_fst (p : A ⟶ B) (x : P ⟶ B) (g : T ⟶ sectionSpace p x) :
    g ≫ (pointSectionSpaceIso p x).hom ≫ pullback.fst p x =
      lift (pt T) (𝟙 T) ≫ (sectionSpaceHomEquiv p x T g).val := by
  rw [pointSectionSpaceIso_hom_fst, pointCotensorNatIso_hom_app]
  change _ = _ ≫ uncurry (g ≫ pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint x))
  rw [uncurry_eq]
  simp only [← Category.assoc]
  apply congrArg (· ≫ (ihom.ev P).app A)
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd, Category.id_comp,
      Category.comp_id]

private def evaluate {p : A ⟶ B} {g : I ⟶ B} {v : P ⟶ B} {i : Fin 2}
    (h : stdSimplex.δ i ≫ g = v) : sectionSpace p g ⟶ pullback p v :=
  sectionSpaceRestrictTo p _ h ≫ (pointSectionSpaceIso p v).hom

private theorem evaluate_fst {p : A ⟶ B} {g : I ⟶ B} {v : P ⟶ B} {i : Fin 2}
    (h : stdSimplex.δ i ≫ g = v) (s : T ⟶ sectionSpace p g) :
    s ≫ evaluate h ≫ pullback.fst p v = lift (pt T ≫ stdSimplex.δ i) (𝟙 T) ≫
      (sectionSpaceHomEquiv p g T s).val := by
  rw [evaluate, Category.assoc, ← Category.assoc s, point_fst, restrict_val,
    ← Category.assoc, lift_whiskerRight]

private theorem evaluate_equiv {p : A ⟶ B} (hp : rightFibrations p)
    {g : I ⟶ B} {v : P ⟶ B} (h : stdSimplex.δ 0 ≫ g = v) :
    HasSimplicialHomotopyInverse (evaluate (p := p) h) := by
  refine hasSimplicialHomotopyInverse_of_isIso_square (sectionSpaceRestrictTo p _ h) _
    (𝟙 _) (pointSectionSpaceIso p v).hom (by rw [Category.id_comp]; rfl) ?_
  exact (hasSimplicialHomotopyInverse_sectionSpaceRestrictTo_iff p _ h).2
    (IsRightCofinal.hasSimplicialHomotopyInverse_restriction
      (isRightCofinal_of_rightAnodyne rightAnodyneExtensions_terminalEndpoint) hp g)

private theorem restrict_cone {q : I ⟶ C} {p : P ⟶ C} (h : stdSimplex.δ 1 ≫ q = p)
    (s : T ⟶ leftJoinExtensions q) :
    (((simplicialJoinUnderRightAdjunction P).homEquiv T (Under.mk p)).symm
      (s ≫ leftJoinExtensionsRestrictTo _ h)).right =
    joinMap (𝟙 T ×ₘ stdSimplex.δ 1) ≫
      (((simplicialJoinUnderRightAdjunction I).homEquiv T (Under.mk q)).symm s).right := by
  subst p
  rw [leftJoinExtensionsRestrictTo, eqToHom_refl, Category.comp_id]
  let e := (simplicialJoinUnderRightAdjunction I).homEquiv T (Under.mk q)
  obtain ⟨a, rfl⟩ := e.surjective s
  unfold e
  rw [leftJoinExtensionsRestrict_homEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

variable (Z E : (I : SSet.{u}) ⟶ C)

private theorem atZero : stdSimplex.δ 1 ≫ Z = SSet.const (start Z) :=
  SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm

/-- Evaluate a lower triangle on the vertical side at `1`. -/
def lowerLast : Lower Z E ⟶ RM (finish Z) (finish E) :=
  evaluate (p := sliceSource (finish E)) (atFinish Z)

/-- Evaluate an upper triangle on the vertical side at `0`. -/
def upperFirst : Upper Z E ⟶ RM (start Z) (start E) :=
  vertexFiberMap _ _ (leftJoinExtensionsRestrictTo _ (atZero E))
    (leftJoinExtensionsRestrictTo_projection _ _) _

theorem upperFirst_val (s : T ⟶ Upper Z E) :
    (RMHom T (start Z) (start E) (s ≫ upperFirst Z E)).val =
      joinMap (𝟙 T ×ₘ stdSimplex.δ 1) ≫ (upperEquiv Z E T s).val := by
  change (((simplicialJoinUnderRightAdjunction P).homEquiv T (Under.mk (SSet.const (start E)))).symm
    ((s ≫ upperFirst Z E) ≫ pullback.fst _ _)).right = _
  rw [upperFirst, vertexFiberMap, Category.assoc, pullback.lift_fst, ← Category.assoc]
  exact restrict_cone (atZero E) _

private theorem lower_val {x : C _⦋0⦌} {i : Fin 2} (h : stdSimplex.δ i ≫ Z = SSet.const x)
    (s : T ⟶ Lower Z E) :
    (RMHom T x (finish E) (s ≫ evaluate h)).val =
      joinMap (lift (pt T ≫ stdSimplex.δ i) (𝟙 T) ×ₘ 𝟙 P) ≫ (lowerEquiv Z E T s).val := by
  change (((simplicialJoinUnderRightAdjunction P).homEquiv T (Under.mk (SSet.const (finish E)))).symm
    ((s ≫ evaluate h) ≫ pullback.fst _ _)).right = _
  rw [Category.assoc, evaluate_fst]
  exact cones_natural _ _ _

theorem lowerLast_val (s : T ⟶ Lower Z E) :
    (RMHom T (finish Z) (finish E) (s ≫ lowerLast Z E)).val =
      joinMap (lift (pt T ≫ stdSimplex.δ 0) (𝟙 T) ×ₘ 𝟙 P) ≫ (lowerEquiv Z E T s).val :=
  lower_val Z E (atFinish Z) s

private theorem lowerMiddle_eq :
    lowerMiddle Z E = evaluate (p := sliceSource (finish E)) (atZero Z) := by
  apply (middleEquiv Z E _).injective
  apply Subtype.ext
  have h := middleEquiv_lowerMiddle Z E (𝟙 _)
  have k := lower_val Z E (atZero Z) (𝟙 _)
  rw [Category.id_comp] at h k
  exact h.trans k.symm

theorem fibration_lowerMiddle [C.Quasicategory] : Fibration (lowerMiddle Z E) := by
  rw [lowerMiddle_eq, evaluate]
  have := fibration_sectionSpaceRestrictTo (rightFibrations_leftJoinExtensionsProjection
    (SSet.const (finish E) : P ⟶ C)) _ (atZero Z)
  infer_instance

theorem lowerLast_equiv [C.Quasicategory] : HasSimplicialHomotopyInverse (lowerLast Z E) :=
  evaluate_equiv (rightFibrations_leftJoinExtensionsProjection _) (atFinish Z)

theorem upperFirst_equiv [C.Quasicategory] : HasSimplicialHomotopyInverse (upperFirst Z E) := by
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  refine MorphismProperty.of_isPullback (isPullback_vertexFiberMap _ _ _ _ _) ?_
  unfold leftJoinExtensionsRestrictTo
  exact MorphismProperty.comp_mem _ _ _
    (rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne _
      leftAnodyneExtensions_initialEndpoint E) (MorphismProperty.of_isIso _ _)

private abbrev twBase (x y : C _⦋0⦌) : P ⟶ C ⨯ C.op :=
  prod.lift (SSet.const x) (SSet.const (opObjEquiv.symm y))

private theorem op_point (x : C _⦋0⦌) :
    op₀ ≫ opFunctor.map (SSet.const x : P ⟶ C) = SSet.const (opObjEquiv.symm x) := by
  rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]

private theorem right_base :
    stdSimplex.δ 0 ≫ prod.lift Z (stdSimplex.σ 0 ≫ op₀ ≫ opFunctor.map (stdSimplex.δ 0 ≫ E)) =
      twBase (finish Z) (finish E) := by
  unfold twBase
  apply prod.hom_ext
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst, atFinish]
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 0 ≫ stdSimplex.σ 0) (𝟙 _),
      Category.id_comp, atFinish E, op_point]

private theorem left_base :
    stdSimplex.δ 0 ≫ prod.lift (stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ Z) (op₁ ≫ opFunctor.map E) =
      twBase (start Z) (start E) := by
  unfold twBase
  apply prod.hom_ext
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst, atZero Z, SSet.comp_const, SSet.comp_const]
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← Category.assoc,
      rev_endpoint 0 1 (by decide), Category.assoc, ← Functor.map_comp, atZero E, op_point]

private theorem middle_base :
    prod.lift (stdSimplex.δ 1 ≫ Z) (op₀ ≫ opFunctor.map (stdSimplex.δ 0 ≫ E)) =
      twBase (start Z) (finish E) := by
  rw [atZero Z, atFinish E, op_point, twBase]

private theorem right_square :
    lowerRight Z E ≫ evaluate (right_base Z E) =
      lowerLast Z E ≫ rightMappingSpaceToTwistedArrowFiber (finish Z) (finish E) := by
  apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  change _ = _ ≫ twistedArrowFiberInclusion (finish Z) (finish E)
  have h := lowerRight_val Z E (𝟙 _)
  have k := lowerLast_val Z E (𝟙 _)
  rw [Category.id_comp] at h k
  rw [Category.assoc, evaluate_fst, h, comp_blocks_assoc, Category.comp_id, lift_fst_assoc,
    Category.assoc, Category.assoc, ← blocks_point _ _ _ (pt _ ≫ op₀), k, twistedArrowMap_comp,
    blocks_map_assoc, Category.id_comp, opFunctor.map_id, Category.comp_id,
    ← Category.assoc (stdSimplex.δ 0),
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 0 ≫ stdSimplex.σ 0) (𝟙 _), Category.id_comp]

private theorem left_square :
    upperLeft Z E ≫ evaluate (left_base Z E) =
      upperFirst Z E ≫ rightMappingSpaceToTwistedArrowFiber (start Z) (start E) := by
  apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  change _ = _ ≫ twistedArrowFiberInclusion (start Z) (start E)
  have h := upperLeft_val Z E (𝟙 _)
  have k := upperFirst_val Z E (𝟙 _)
  rw [Category.id_comp] at h k
  rw [Category.assoc, evaluate_fst, h, comp_blocks_assoc, lift_snd, lift_fst_assoc,
    Category.assoc, Category.assoc, ← blocks_point _ _ _ (pt _ ≫ op₀), k, twistedArrowMap_comp,
    blocks_map_assoc, Category.id_comp, rev_endpoint 0 1 (by decide), Category.assoc]

private def middlePoint : walkingArrowMiddleEnd Z E ≅ twistedArrowFiber (start Z) (finish E) :=
  eqToIso (congrArg (sectionSpace (twistedArrowProjection C)) (middle_base Z E)) ≪≫
    pointSectionSpaceIso _ _

private theorem middle_square :
    middleEnd Z E ≫ (middlePoint Z E).hom =
      rightMappingSpaceToTwistedArrowFiber (start Z) (finish E) := by
  apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  change _ = _ ≫ twistedArrowFiberInclusion (start Z) (finish E)
  have h := middleEnd_val Z E (𝟙 _)
  rw [Category.id_comp] at h
  rw [middlePoint, Iso.trans_hom, eqToIso.hom, ← Category.assoc, Category.assoc _
    (pointSectionSpaceIso _ _).hom, point_fst, sectionSpaceHomEquiv_eqToHom _ (middle_base Z E),
    h, comp_blocks_assoc, lift_snd, lift_fst_assoc]
  simpa only [Category.id_comp] using
    blocks_point (start Z) (finish E) (𝟙 _) (pt _ ≫ op₀)

private theorem endpoint_equiv [C.Quasicategory] [A.KanComplex]
    {x y : C _⦋0⦌} {g : I ⟶ C ⨯ C.op}
    (f : A ⟶ sectionSpace (twistedArrowProjection C) g) (a : A ⟶ RM x y)
    (h : stdSimplex.δ 0 ≫ g = twBase x y)
    (w : f ≫ evaluate h = a ≫ rightMappingSpaceToTwistedArrowFiber x y)
    (ha : HasSimplicialHomotopyInverse a) : HasSimplicialHomotopyInverse f := by
  have hp := rightFibrations_twistedArrowProjection C
  have := kanComplex_sectionSpace_right hp g
  have : (P : SSet.{u}).KanComplex := kanComplex_standardPoint
  have := kanComplex_pullback_of_rightFibrations _ hp (twBase x y)
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan a).2 ha
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan (evaluate (p := twistedArrowProjection C) h)).2
    (evaluate_equiv hp h)
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
  rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (evaluate (p := twistedArrowProjection C) h)),
    ← Functor.map_comp, w, Functor.map_comp, isIso_comp_left_iff]
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_rightMappingSpaceToTwistedArrowFiber x y)

private theorem kanLower [C.Quasicategory] : (Lower Z E).KanComplex :=
  kanComplex_sectionSpace_right (rightFibrations_leftJoinExtensionsProjection _) Z

private theorem kanUpper [C.Quasicategory] : (Upper Z E).KanComplex := by
  have : (P : SSet.{u}).KanComplex := kanComplex_standardPoint
  exact kanComplex_pullback_of_rightFibrations _ (rightFibrations_leftJoinExtensionsProjection E) _

theorem lowerRight_equiv [C.Quasicategory] : HasSimplicialHomotopyInverse (lowerRight Z E) := by
  have := kanLower Z E
  exact endpoint_equiv (lowerRight Z E) (lowerLast Z E) (right_base Z E) (right_square Z E)
    (lowerLast_equiv Z E)

theorem upperLeft_equiv [C.Quasicategory] : HasSimplicialHomotopyInverse (upperLeft Z E) := by
  have := kanUpper Z E
  exact endpoint_equiv (upperLeft Z E) (upperFirst Z E) (left_base Z E) (left_square Z E)
    (upperFirst_equiv Z E)

theorem middleEnd_equiv [C.Quasicategory] : HasSimplicialHomotopyInverse (middleEnd Z E) := by
  refine hasSimplicialHomotopyInverse_of_isIso_square _ _ (𝟙 _) (middlePoint Z E).inv ?_
    (hasSimplicialHomotopyInverse_rightMappingSpaceToTwistedArrowFiber (start Z) (finish E))
  rw [← middle_square, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]

/-- The canonical comparison on the prism is the map of the two strict
pullbacks. In each cospan the lower/right map to the overlap is a Kan fibration. -/
theorem comparison_equiv [C.Quasicategory] :
    HasSimplicialHomotopyInverse (rightTransformationsToEnd Z E) := by
  have hp := rightFibrations_twistedArrowProjection C
  have := kanLower Z E
  have := kanUpper Z E
  have : (Middle Z E).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have : (walkingArrowLeftEnd Z E).KanComplex := kanComplex_sectionSpace_right hp _
  have : (walkingArrowRightEnd Z E).KanComplex := kanComplex_sectionSpace_right hp _
  have : (walkingArrowMiddleEnd Z E).KanComplex := kanComplex_sectionSpace_right hp _
  have := fibration_lowerMiddle Z E
  have : Fibration (walkingArrowRightMiddle Z E) := fibration_sectionSpaceRestrictTo hp _ _
  exact hasSimplicialHomotopyInverse_of_isPullback_of_kanCospans'
    (isPullback_rightTransformations Z E).flip (isPullback_comparisonEnd_walkingArrow Z E).flip
    (upperLeft Z E) (lowerRight Z E) (middleEnd Z E) _
    (upperLeft_middle Z E) (lowerRight_middle Z E) (comparison_right Z E) (comparison_left Z E)
    (upperLeft_equiv Z E) (lowerRight_equiv Z E) (middleEnd_equiv Z E)

end

end HigherToposTheory.WeakExponentialLimit.WalkingArrowPrism

namespace HigherToposTheory.WeakExponentialLimit

/-- The walking-arrow case of the mapping-space end comparison, with the
original transformation-to-section map. -/
theorem endComparisonEquivalence_stdSimplex_one : EndComparisonEquivalence (Δ[1] : SSet.{u}) :=
  fun _ _ Z E ↦ WalkingArrowPrism.comparison_equiv Z E

end HigherToposTheory.WeakExponentialLimit
