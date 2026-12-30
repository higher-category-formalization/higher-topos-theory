module

public import HigherToposTheory.Chapter6.SpacesSliceSphereCotensor
public import HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import all HigherToposTheory.Chapter6.SpacesSliceSphereCotensor
import all HigherToposTheory.Chapter6.SpacesSliceChart
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import HigherToposTheory.Chapter2.EnrichedCartesianSquares
import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanLimit

/-!
# The sphere cone in the strict Kan slice

For [HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676),
turn the universal evaluation family into a cone in the coherent nerve. Retraction
of the left mapping space inclusion preserves the specified edges strictly:
the two cylinder comparisons coincide on a point.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift toUnit)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory.SpacesSliceMapping

noncomputable section

attribute [local instance] kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false

section Cylinder

variable {D : SSet.{u}} [D.Quasicategory] (x y : D _⦋0⦌)

private theorem leftRetraction_exists :
    ∃ r : cylinderMappingFiber x y ⟶ leftMappingSpace x y,
      leftMappingSpaceToCylinderFiber x y ≫ r = 𝟙 _ := by
  let i := leftMappingSpaceToCylinderFiber x y
  let := leftMappingSpace_kanComplex x y
  let := cylinderMappingFiber_kanComplex x y
  let : Cofibration i := (SSet.modelCategoryQuillen.cofibration_iff _).2
    (mono_leftMappingSpaceToCylinderFiber x y)
  let : WeakEquivalence i :=
    (RelativeNerve.weakEquivalence_iff_hasSimplicialHomotopyInverse_of_kan i).2
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y)
  let sq : CommSq (𝟙 _) i (terminal.from _) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- A right mapping family gives a cone under its source with constant target. -/
public def rightFamilyCone {K : SSet.{u}} (f : K ⟶ rightMappingSpace x y) :
    simplicialJoin (Δ[0] : SSet.{u}) K ⟶ D :=
  (leftMappingSpaceHomEquiv K x y (f ≫ rightMappingSpaceCylinderInclusion x y ≫
    (leftRetraction_exists x y).choose)).val

public theorem rightFamilyCone_inr {K : SSet.{u}} (f : K ⟶ rightMappingSpace x y) :
    simplicialJoinInr _ _ ≫ rightFamilyCone x y f = SSet.const y :=
  (leftMappingSpaceHomEquiv K x y (f ≫ rightMappingSpaceCylinderInclusion x y ≫
    (leftRetraction_exists x y).choose)).property.2

public theorem rightFamilyCone_inl {K : SSet.{u}} (f : K ⟶ rightMappingSpace x y) :
    simplicialJoinInl _ _ ≫ rightFamilyCone x y f = SSet.const x :=
  (leftMappingSpaceHomEquiv K x y (f ≫ rightMappingSpaceCylinderInclusion x y ≫
    (leftRetraction_exists x y).choose)).property.1

private theorem rightFamilyCone_point (f : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace x y) :
    rightFamilyCone x y f = (rightMappingSpaceHomEquiv Δ[0] x y f).val := by
  let t := rightMappingSpaceHomEquiv Δ[0] x y f
  let e := leftMappingSpaceHomEquiv Δ[0] x y
  let l := e.symm ⟨t.val, t.property⟩
  have hl : (e l).val = t.val := congrArg Subtype.val (e.apply_symm_apply _)
  have hi : l ≫ leftMappingSpaceToCylinderFiber x y = f ≫ rightMappingSpaceCylinderInclusion x y := by
    apply (cylinderMappingFiberHomEquiv x y).injective
    apply Subtype.ext
    rw [leftMappingSpaceToCylinderFiber_computation, rightMappingSpaceCylinderInclusion_computation,
      show (leftMappingSpaceHomEquiv Δ[0] x y l).val = _ from hl]
    have c : cylinderToPrefixPointJoin.{u} 0 = cylinderToSuffixPointJoin.{u} 0 := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1
      rw [cylinderToPrefixPointJoin_zero_comp_std, cylinderToSuffixPointJoin_zero_comp_std]
    rw [c]
  rw [rightFamilyCone, ← Category.assoc, ← hi, Category.assoc,
    (leftRetraction_exists x y).choose_spec, Category.comp_id]
  exact hl

/-- Every vertex of the parameter recovers the very same edge. -/
public theorem rightFamilyCone_leg {K : SSet.{u}} (f : K ⟶ rightMappingSpace x y)
    (v : K _⦋0⦌) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v) ≫
      rightFamilyCone x y f = (rightMappingSpaceHomEquiv Δ[0] x y (SSet.const v ≫ f)).val := by
  rw [← rightFamilyCone_point, rightFamilyCone, rightFamilyCone, Category.assoc,
    leftMappingSpaceHomEquiv_naturality x y (SSet.const v)]
  rfl

end Cylinder

section Family

open BifibrantSliceNerve KanAmbientComparison

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

attribute [local instance] liftedModelCategory cotensor_fibration cotensor_kan

variable {X Y B K : SSet.{u}}

private def universalMap (p : X ⟶ Y) (K : SSet.{u}) :
    K ⟶ (ihom (leftFibrationCotensor p K)).obj X :=
  curry ((β_ _ _).hom ≫
    (relativePowerEquiv p K (leftFibrationCotensorProjection p K) ⟨𝟙 _, Category.id_comp _⟩).val)

private theorem universalMap_over (p : X ⟶ Y) (K : SSet.{u}) :
    universalMap p K ≫ (ihom _).map p = toUnit K ≫
      eHomEquiv SSet.{u} (leftFibrationCotensorProjection p K) := by
  apply uncurry_injective
  rw [universalMap, uncurry_natural_right, uncurry_curry, Category.assoc,
    (relativePowerEquiv p K (leftFibrationCotensorProjection p K)
      ⟨𝟙 _, Category.id_comp _⟩).property, enrichedOrdinaryCategorySelf_homEquiv,
    curry', uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem universalMap_eval (p : X ⟶ Y) (v : K _⦋0⦌) :
    (SSet.const v : 𝟙_ SSet.{u} ⟶ K) ≫ universalMap p K =
      eHomEquiv SSet.{u} (relativeEval p v) := by
  apply uncurry_injective
  rw [universalMap, uncurry_natural_left, uncurry_curry, enrichedOrdinaryCategorySelf_homEquiv,
    curry', uncurry_curry, relativeEval, ← Category.assoc, ← Category.assoc]
  congr 1

variable [X.KanComplex] [Y.KanComplex] [B.KanComplex]

private abbrev objOf (p : X ⟶ Y) [Fibration p] : comparisonSource SSet.{u} Y (kanBifibrant Y) :=
  ofFibration _ (apexHom_fibration p)

private theorem strictPost (b : B ⟶ Y) [Fibration b] (p : X ⟶ Y) [Fibration p] :
    eHomWhiskerLeft SSet.{u+1} (objOf b).val.left (objOf p).val.hom = (SSet.uliftFunctor.{u+1,u}).map ((ihom B).map p) := by
  refine (strictPostcompose_down (objOf b) (objOf p)).trans ?_
  have h : (originalArrow (objOf p)).hom = p := by
    change (down SSet.{u}).functor.map
      ((DerivedQuillenAdjunction.bifibrantInclusion
        (liftedModelEnrichment.{u,u+1,u} SSet.{u})).forget.map
          (apexHom (kanBifibrant X) (kanBifibrant Y) p)) = _
    rw [apexHom_ι, down_up_arrow]
  rw [h, enrichedOrdinaryCategorySelf_eHomWhiskerLeft]
  rfl

variable (p : X ⟶ Y) [Fibration p]

private def strictFamily (K : SSet.{u}) :
    (SSet.uliftFunctor.{u+1,u}).obj K ⟶ (objOf (leftFibrationCotensorProjection p K) ⟶[SSet.{u+1}] objOf p) := by
  let b := leftFibrationCotensorProjection p K
  change _ ⟶ pullback (eHomWhiskerLeft SSet.{u+1} (objOf b).val.left (objOf p).val.hom)
    (eHomEquiv SSet.{u+1} (objOf b).val.hom)
  refine pullback.lift ((SSet.uliftFunctor.{u+1,u}).map (universalMap p K)) (toUnit _) ?_
  rw [strictPost, ← Functor.map_comp, universalMap_over, Functor.map_comp]
  change _ = toUnit _ ≫ eHomEquiv SSet.{u+1} (apexHom (kanBifibrant _) (kanBifibrant Y) b)
  rw [eHomEquiv_apexHom, ← Category.assoc, Functor.Monoidal.toUnit_ε]

private theorem strictFamily_eval (v : K _⦋0⦌) :
    (SSet.const (ULift.up v) : 𝟙_ SSet.{u+1} ⟶ (SSet.uliftFunctor.{u+1,u}).obj K) ≫
      strictFamily p K =
    pointOfTriangle (apexHom_fibration (leftFibrationCotensorProjection p K))
      (apexHom_fibration p) _ (apexHom_triangle _ p _ (relativeEval_over p v)) := by
  let b := leftFibrationCotensorProjection p K
  let F := strictFibers (liftedApex SSet.{u} Y (kanBifibrant Y))
  apply F.hom_ext (a := (objOf b).val) (b := (objOf p).val)
  rw [Category.assoc, pointOfTriangle, EnrichedOver.Fibers.point_ι]
  change _ ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ =
    eHomEquiv SSet.{u+1} (apexHom (kanBifibrant _) (kanBifibrant X) (relativeEval p v))
  rw [pullback.lift_fst, eHomEquiv_apexHom, ← universalMap_eval, Functor.map_comp,
    ← Category.assoc]
  congr 1

variable (n : ℕ)

/-- The right mapping family of the universal relative evaluation, changing
universe on the actual boundary, not on a fibrant replacement of it. -/
public def strictSphereRightFamily :
    (∂Δ[n + 1] : SSet.{u+1}) ⟶
      rightMappingSpace (strictVertex (leftFibrationCotensorProjection p ∂Δ[n + 1]))
        (strictVertex p) :=
  (uliftBoundaryIso n.succ).inv ≫ strictFamily p ∂Δ[n + 1] ≫
    coherentHomToRightMapping (C := comparisonSource SSet.{u} Y (kanBifibrant Y)) _ _

/-- The strict cone with the cotensor apex in the coherent nerve. -/
public def strictSphereCone :
    simplicialJoin (Δ[0] : SSet.{u+1}) (∂Δ[n + 1] : SSet.{u+1}) ⟶ strictSliceNerve Y :=
  let := strictSliceNerve_quasicategory Y
  rightFamilyCone _ _ (strictSphereRightFamily p n)

public theorem strictSphereCone_inr :
    simplicialJoinInr _ _ ≫ strictSphereCone p n = SSet.const (strictVertex p) := by
  let := strictSliceNerve_quasicategory Y
  exact rightFamilyCone_inr _ _ (strictSphereRightFamily p n)

public theorem strictSphereCone_inl :
    simplicialJoinInl _ _ ≫ strictSphereCone p n =
      SSet.const (strictVertex (leftFibrationCotensorProjection p ∂Δ[n + 1])) := by
  let := strictSliceNerve_quasicategory Y
  exact rightFamilyCone_inl _ _ (strictSphereRightFamily p n)

private theorem coherentFamily_edge {C : SmallSimplicialCategory.{u}} {a b : C}
    {T : SSet.{u}} (f : T ⟶ (a ⟶[SSet.{u}] b)) (v : T _⦋0⦌)
    (i : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)) (h : SSet.const v ≫ f = i) :
    edgeOfRightPoint (SSet.const v ≫ f ≫ coherentHomToRightMapping a b) =
      (coherentNerveEdgeOfPoint i).val := by
  have hi := canonicalRightEdge (coherentNerveEdgeOfPoint (C := C) (b := a) (c := b) i)
  rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply] at hi
  rw [← pointUnitIso_const, ← h, ← Category.assoc, SSet.comp_const, Category.assoc] at hi
  rw [coherentNerveEdgeOfPoint_eq, ← h]
  exact hi

/-- Include a sphere vertex in the cone, raising the universe of the boundary. -/
public def sphereLeg (v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) :
    (Δ[1] : SSet.{u+1}) ⟶ simplicialJoin (Δ[0] : SSet.{u+1}) (∂Δ[n + 1] : SSet.{u+1}) :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ
      SSet.const ((uliftBoundaryIso n.succ).hom.app (op ⦋0⦌) (ULift.up v)))

/-- Every leg of the strict cone is the edge of the corresponding evaluation. -/
public theorem strictSphereCone_leg (v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) :
    SSet.yonedaEquiv.symm (strictTriangle _ p _ (relativeEval_over p v)).edge =
      sphereLeg n v ≫ strictSphereCone p n := by
  let := strictSliceNerve_quasicategory Y
  rw [sphereLeg, Category.assoc, strictSphereCone, rightFamilyCone_leg]
  let K := (∂Δ[n + 1] : SSet.{u})
  have hv : (SSet.const ((uliftBoundaryIso n.succ).hom.app (op ⦋0⦌) (ULift.up v)) : 𝟙_ SSet.{u+1} ⟶ _) ≫
      (uliftBoundaryIso n.succ).inv ≫ strictFamily p K =
        pointOfTriangle (apexHom_fibration (leftFibrationCotensorProjection p K))
          (apexHom_fibration p) _ (apexHom_triangle _ p _ (relativeEval_over p v)) := by
    rw [← Category.assoc, SSet.const_comp]
    exact strictFamily_eval p v
  have he := coherentFamily_edge (C := comparisonSource SSet.{u} Y (kanBifibrant Y))
    (a := objOf (leftFibrationCotensorProjection p K)) (b := objOf p)
    _ _ _ hv
  rw [Category.assoc] at he
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _
  rw [Equiv.symm_apply_apply]
  exact he.symm

/-- Last-vertex evaluation of the cone is the edge of the strict triangle,
not just the class of that edge in the homotopy category. -/
public theorem strictSphereCone_eval :
    SSet.yonedaEquiv.symm (strictSphereEdge p n).edge = sphereEvaluationEdge n ≫ strictSphereCone p n := by
  exact strictSphereCone_leg p n (boundaryLastVertex n)

end Family

end

end HigherToposTheory.SpacesSliceMapping
