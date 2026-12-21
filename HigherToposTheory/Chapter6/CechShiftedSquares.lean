module

public import HigherToposTheory.Chapter6.CechDecalage
public import HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter6.GroupoidObjects
import all HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# The shifted squares of a Čech nerve

For an augmented simplicial object `W`, `Chapter6/CechDecalage` builds the comparison
`W.decalageTransformation : W.decalage ⟶ W` in `Fun(Δ¹, C)`. Its square over an edge `g : a ⟶ b`
of `N(Δ₊)ᵒᵖ` has the corners `W(a ⋆ [0])`, `W(a)`, `W(b ⋆ [0])` and `W(b)`. This module proves that
the squares over the edges `[n] → [-1]` are pullbacks whenever `W` is a Čech nerve
(`AugmentedSimplicialObjectIn.isCartesianEdge_decalageTransformation_of_isCechNerve`). This was
the last hypothesis of the route of `Chapter6/CechDecalage` to HTT Proposition 6.2.3.4, which now
holds without it (`CechTruncation.isTruncation_of_isCechNerveOf`).

The square over `g` is the nerve of an explicit functor `[1] × [1] ⥤ N(Δ₊)ᵒᵖ`
(`shiftSquareFunctor`). Read on the cone `Δ⁰ ⋆ N(FaceCospan)` through `faceSquareShapeIso`, it is
the nerve of `shiftConeFunctor g`. For two edges this functor is the index functor of a square that
is already known to be a pullback.

- Over `[0] → [-1]` it is the index of the degree-one square `W₁ → W₀` over `W₀ → W₋₁` of HTT
  Proposition 6.1.2.11 (`isCartesianEdge_shiftedSquare_zero`).
- Over the edge `[n] → [0]` at the vertex `n` (`lastVertexEdge`) it is the index of the groupoid
  face square of `W_{n+1}` for the faces `{0, …, n}` and `{n, n + 1}`
  (`isCartesianEdge_shiftedSquare_lastVertexEdge`).

The edge `[n] → [-1]` factors through `[0]`, so HTT Proposition 2.4.1.7 pastes the two squares.
Only the Čech nerve condition on `W` is used; its groupoid need not be effective.

The face square is matched with the explicit face square `mySquareData` of
`Chapter6/GroupoidObjects`, which `isLimitDiagram_mySquare_iff_faceSquareDiagram` there compares
with `faceSquareDiagram`. Its faces are enumerated by `faceSimplexMap`, and the values of the
enumeration are computed from `Finset.orderEmbOfFin_unique`.

Private Book declarations reached through `import all`: `PointCat`, `leftConeNerveIso`,
`faceCospanConeToAug`, `mySquareData`, `mySquareIndexMap`,
`isLimitDiagram_mySquare_iff_faceSquareDiagram`, `spanSubset`, `faceOrderIso`, `faceSimplexMap`,
`faceInclOfSubset` and their lemmas (`Chapter6/GroupoidObjects`); `nerve_poset_join_hom_ext`,
`stdZeroIsoNerveDiscretePUnit` and `joinCospanNerveIsoSquare` (`Chapter4/PushoutPasting`); and
the formulas `simplicialJoinInl_horn22LeftConeIsoSquare` and
`simplicialJoinInr_horn22LeftConeIsoSquare` (`Chapter6/SquareShapeComparison`). The module also
unfolds the non-exposed `nerveProdComparison` (`Chapter4/NerveHomotopyTheorems`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

open SimplicialObjectRestriction (FaceCospan)

noncomputable section

namespace CechShiftedSquares

/-- The two-object category `[1]`, lifted to universe `u`. -/
abbrev Interval : Type u := ULift.{u} (Fin 2)

/-- The edge `a ⟶ b` of a category as a functor out of `[1]`. -/
@[expose] def edgeFunctor {J : Type u} [SmallCategory J] {a b : J} (g : a ⟶ b) : Interval.{u} ⥤ J :=
  (show Monotone (ULift.down : ULift.{u} (Fin 2) → Fin 2) from fun _ _ h ↦ h).functor ⋙
    ComposableArrows.mk₁ g

/-- An edge of a nerve, as a map out of `Δ[1]`, is the nerve of the corresponding functor out of
`[1]`. -/
theorem yonedaEquiv_symm_mk₁ {J : Type u} [SmallCategory J] {a b : J} (g : a ⟶ b) :
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ g : (nerve J) _⦋1⦌) : (Δ[1] : SSet.{u}) ⟶ nerve J) =
      (stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap (edgeFunctor g) := by
  apply SSet.yonedaEquiv.injective
  refine (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans ?_
  rw [SSet.yonedaEquiv_comp]
  refine ComposableArrows.ext₁ rfl rfl ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The square `[1] × [1] ⥤ N(Δ₊)ᵒᵖ` of the projection `a ⋆ [0] ⟶ a` over an edge `g : a ⟶ b`. -/
@[expose] def shiftSquareFunctor {a b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ} (g : a ⟶ b) :
    Interval.{u} × Interval.{u} ⥤ (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  (𝟭 Interval.{u}).prod (edgeFunctor g) ⋙ Functor.uncurry.obj augmentedShiftArrowCurried.{u}

/-- The square of the shift over an edge `g`, as a map `Δ¹ ⊗ Δ¹ ⟶ N(Δ₊)ᵒᵖ`, is the nerve of
`shiftSquareFunctor g`. -/
theorem whiskerLeft_comp_augmentedShiftArrow {a b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ}
    (g : a ⟶ b) :
    ((Δ[1] : SSet.{u}) ◁ (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ g :
      augmentedSimplicialObjectIndex.{u} _⦋1⦌))) ≫ augmentedShiftArrow.{u} =
      ((stdSimplex.isoNerve.{u} 1).hom ⊗ₘ (stdSimplex.isoNerve.{u} 1).hom) ≫
        nerveProdComparison _ _ ≫ nerveMap (shiftSquareFunctor g) := by
  refine (congrArg (fun e : (Δ[1] : SSet.{u}) ⟶ nerve (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ ↦
    ((Δ[1] : SSet.{u}) ◁ e) ≫ augmentedShiftArrow.{u}) (yonedaEquiv_symm_mk₁ g)).trans ?_
  rfl

private instance : Quiver.IsThin (Interval.{u} × Interval.{u}) := fun _ _ ↦
  inferInstanceAs (Subsingleton (_ × _))

/-- The square poset `Fin 2 × Fin 2` as the product category `[1] × [1]`. -/
@[expose] def squarePosetToProd : SquarePoset.{u} ⥤ Interval.{u} × Interval.{u} where
  obj p := (ULift.up p.down.1, ULift.up p.down.2)
  map h := (homOfLE (leOfHom h).1, homOfLE (leOfHom h).2)

/-- The two identifications of `Δ¹ ⊗ Δ¹` with a nerve, through the product category `[1] × [1]`
and through the square poset, agree. -/
theorem tensorHom_isoNerve_comp_nerveProdComparison :
    ((stdSimplex.isoNerve.{u} 1).hom ⊗ₘ (stdSimplex.isoNerve.{u} 1).hom) ≫
        nerveProdComparison Interval.{u} Interval.{u} =
      squareIsoNerve.hom ≫ nerveMap squarePosetToProd.{u} := by
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  exact ComposableArrows.ext (fun k ↦ rfl) (fun i hi ↦ Subsingleton.elim _ _)

/-- The point of `Fin 2 × Fin 2` of an object of the cone `Δ⁰ ⋆ N(FaceCospan)`: the cone point
goes to `(0, 0)`, the cospan to `{(1, 0), (0, 1), (1, 1)}`. -/
@[expose] def coneSquarePoint (x : Join (ULift.{u} (Fin 1)) FaceCospan.{u}) : Fin 2 × Fin 2 :=
  match x with
  | Join.left _ => (0, 0)
  | Join.right c => (SquareShapeComparison.faceCospanPoint.{u} (AsSmall.down.obj c)).down.1

/-- `coneSquarePoint` is monotone. -/
theorem coneSquarePoint_le {x y : Join (ULift.{u} (Fin 1)) FaceCospan.{u}} (f : x ⟶ y) :
    coneSquarePoint x ≤ coneSquarePoint y := by
  cases x with
  | left _ =>
    cases y with
    | left _ => exact le_rfl
    | right _ => exact ⟨Fin.zero_le _, Fin.zero_le _⟩
  | right c =>
    cases y with
    | left _ => exact (f : PEmpty).elim
    | right d =>
      exact SquareShapeComparison.faceCospanPoint_le
        (ULift.down (show Join.Hom (.right c) (.right d) from f)).down

/-- The cone `Δ⁰ ⋆ N(FaceCospan)` as the square poset. -/
@[expose] def coneToSquarePoset : Join (ULift.{u} (Fin 1)) FaceCospan.{u} ⥤ SquarePoset.{u} where
  obj x := ULift.up (coneSquarePoint x)
  map f := homOfLE (coneSquarePoint_le f)

private theorem simplicialJoinInl_leftConeNerveIso (J : Type u) [SmallCategory J] :
    simplicialJoinInl (Δ[0] : SSet.{u}) (nerve J) ≫ (leftConeNerveIso J).hom =
      (stdSimplex.isoNerve.{u} 0).hom ≫ nerveMap (Join.inclLeft PointCat.{u} J) := by
  change LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 _) ≫
    (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} _ _).inv = _
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
    Category.assoc, LeanFormalizations.Quasicategories.nerveJoinIso_inl]

private theorem simplicialJoinInr_leftConeNerveIso (J : Type u) [SmallCategory J] :
    simplicialJoinInr (Δ[0] : SSet.{u}) (nerve J) ≫ (leftConeNerveIso J).hom =
      nerveMap (Join.inclRight PointCat.{u} J) := by
  change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 _) ≫
    (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} _ _).inv = _
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
    Category.id_comp, LeanFormalizations.Quasicategories.nerveJoinIso_inr]

/-- On the square poset, `faceSquareShapeIso` is the nerve of `coneToSquarePoset`. -/
@[reassoc]
private theorem faceSquareShapeIso_hom_comp_squareIsoNerve :
    faceSquareShapeIso.{u}.hom ≫ squareIsoNerve.hom =
      (leftConeNerveIso FaceCospan.{u}).hom ≫ nerveMap coneToSquarePoset.{u} := by
  apply nerve_poset_join_hom_ext
  · intro x
    have h1 : simplicialJoinInl (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫
        faceSquareShapeIso.hom ≫ squareIsoNerve.hom =
        stdZeroIsoNerveDiscretePUnit.hom ≫
          nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
          joinCospanNerveIsoSquare.hom := by
      dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
      rw [Iso.prod_hom, Iso.refl_hom, Category.assoc, ← Category.assoc (simplicialJoinInl _ _),
        simplicialJoinInl_naturality, Category.id_comp, simplicialJoinInl_horn22LeftConeIsoSquare]
    rw [h1, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_leftConeNerveIso]
    refine ComposableArrows.ext₀ ?_
    rfl
  · intro y
    have h1 : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫
        faceSquareShapeIso.hom ≫ squareIsoNerve.hom =
        nerveMap SquareShapeComparison.faceCospanToCospanPoset ≫
          nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
          joinCospanNerveIsoSquare.hom := by
      dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
      rw [Iso.prod_hom, Iso.refl_hom, Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
        simplicialJoinInr_naturality, Category.assoc, simplicialJoinInr_horn22LeftConeIsoSquare]
      dsimp only [nerveFaceCospanIsoHorn, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      rfl
    rw [h1, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_leftConeNerveIso]
    refine ComposableArrows.ext₀ ?_
    rfl

/-- The square of the projection `a ⋆ [0] ⟶ a` over an edge `g : a ⟶ b`, on the cone
`Δ⁰ ⋆ N(FaceCospan)`: the cone point goes to `a ⋆ [0]`, the cospan to `a → b ← b ⋆ [0]`. -/
@[expose] def shiftConeFunctor {a b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ} (g : a ⟶ b) :
    Join (ULift.{u} (Fin 1)) FaceCospan.{u} ⥤ (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  coneToSquarePoset ⋙ squarePosetToProd ⋙ shiftSquareFunctor g

/-- The square of the shift over `g`, read on `Δ⁰ ⋆ N(FaceCospan)`, is the nerve of
`shiftConeFunctor g`. -/
private theorem faceSquareShapeIso_hom_comp_shiftSquare
    {a b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ} (g : a ⟶ b) :
    faceSquareShapeIso.{u}.hom ≫ ((Δ[1] : SSet.{u}) ◁ (SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ g : augmentedSimplicialObjectIndex.{u} _⦋1⦌))) ≫
        augmentedShiftArrow.{u} =
      (leftConeNerveIso FaceCospan.{u}).hom ≫ nerveMap (shiftConeFunctor g) := by
  rw [whiskerLeft_comp_augmentedShiftArrow, ← Category.assoc
    ((stdSimplex.isoNerve.{u} 1).hom ⊗ₘ (stdSimplex.isoNerve.{u} 1).hom),
    tensorHom_isoNerve_comp_nerveProdComparison, Category.assoc]
  erw [faceSquareShapeIso_hom_comp_squareIsoNerve_assoc]
  rfl

/-- The square of `W.decalageTransformation` over an edge `g`, read on `Δ⁰ ⋆ N(FaceCospan)`. -/
private theorem isCartesianEdge_iff_isLimitDiagram_shiftCone {C : SSet.{u}} [C.Quasicategory]
    (W : AugmentedSimplicialObjectIn C) {a b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ}
    (g : a ⟶ b) :
    IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ g : augmentedSimplicialObjectIndex.{u} _⦋1⦌) ≫
        W.decalageTransformation) ↔
      IsLimitDiagram ((leftConeNerveIso FaceCospan.{u}).hom ≫ nerveMap (shiftConeFunctor g) ≫ W) := by
  rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram_faceSquareShapeIso,
    AugmentedSimplicialObjectIn.decalageTransformation, uncurry_natural_left, uncurry_curry]
  have h := congrArg (· ≫ W) (faceSquareShapeIso_hom_comp_shiftSquare g)
  simp only [Category.assoc] at h
  exact Iff.of_eq (congrArg IsLimitDiagram h)

private instance : Quiver.IsThin (Join (ULift.{u} (Fin 1)) FaceCospan.{u}) := by
  intro x y
  cases x <;> cases y <;> change Subsingleton (Join.Hom _ _) <;> unfold Join.Hom <;> infer_instance

/-- A form of `Functor.ext` for objects that agree by definition. -/
private theorem eq_eqToHom_comp_comp_eqToHom {D : Type*} [Category D] {X Y : D} {f g : X ⟶ Y}
    (p : X = X) (q : Y = Y) (h : f = g) : f = eqToHom p ≫ g ≫ eqToHom q := by
  simp [h]

/-- Over `[0] → [-1]`, the shift cone is the index functor of the degree-one square of HTT
Proposition 6.1.2.11. -/
private theorem shiftConeFunctor_augmentation :
    shiftConeFunctor.{u} (augmentedEmptyIsTerminal.from
      (op (AsSmall.up.obj (WithInitial.of ⦋0⦌)))) = faceCospanConeToAug.{u} := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
  · rcases x with _ | ⟨⟨_ | (_ | _)⟩⟩ <;> rfl
  · rcases x with _ | ⟨⟨_ | (_ | _)⟩⟩ <;> rcases y with _ | ⟨⟨_ | (_ | _)⟩⟩
    all_goals refine eq_eqToHom_comp_comp_eqToHom _ _ ?_
    all_goals first
      | exact (f : PEmpty).elim
      | (have g : WidePullbackShape.Hom _ _ :=
           (ULift.down (show Join.Hom (.right _) (.right _) from f)).down
         cases g; done)
      | (apply Quiver.Hom.unop_inj
         apply ULift.ext
         first
           | exact WithInitial.starInitial.hom_ext _ _
           | (apply SimplexCategory.Hom.ext
              ext i
              fin_cases i <;> rfl))

/-- The explicit face square of `GroupoidObjects` as a functor into `N(Δ₊)ᵒᵖ`. -/
private abbrev faceConeFunctor {N : ℕ} (S T : Finset (Fin (N + 1))) (s : Fin (N + 1))
    (hS : s ∈ S) (hT : s ∈ T) :
    Join PointCat.{u} FaceCospan.{u} ⥤ (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  (opOpEquivalence _).inverse ⋙ (mySquareData S T s hS hT ⋙
    SimplicialObjectRestriction.ordinalProjection Δ[N] ⋙ AsSmall.down ⋙
      AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op

/-- The explicit face square of a simplicial object `W.forget` is `W` on the nerve of
`faceConeFunctor`. -/
private theorem mySquareIndexMap_comp_diagram {C : SSet.{u}} (W : AugmentedSimplicialObjectIn C)
    {N : ℕ} (S T : Finset (Fin (N + 1))) (s : Fin (N + 1)) (hS : s ∈ S) (hT : s ∈ T) :
    mySquareIndexMap S T s hS hT ≫ SimplicialObjectRestriction.diagram W.forget Δ[N] =
      (leftConeNerveIso FaceCospan.{u}).hom ≫ nerveMap (faceConeFunctor S T s hS hT) ≫ W := by
  rw [SimplicialObjectRestriction.diagram, SimplicialObjectRestriction.projection,
    AugmentedSimplicialObjectIn.forget_eq, simplicialObjectAugmentationInclusion_eq]
  dsimp only [mySquareIndexMap]
  simp only [Category.assoc]
  congr 1
  have hA : SSet.opFunctor.map (nerveMap (mySquareData S T s hS hT)) ≫
      SSet.opFunctor.map (nerveMap (SimplicialObjectRestriction.ordinalProjection Δ[N])) =
      SSet.opFunctor.map (nerveMap (mySquareData S T s hS hT ⋙
        SimplicialObjectRestriction.ordinalProjection Δ[N])) := by
    rw [← Functor.map_comp, nerveMap_comp]
  erw [reassoc_of% hA, ← nerveMap_op_comp_nerveOpIso_hom_assoc]
  erw [Category.assoc ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv), Iso.hom_inv_id_assoc]
  rfl

/-- The face `{0, …, n}` of `[n + 1]`. -/
abbrev initialFace (n : ℕ) : Finset (Fin (n + 2)) := Finset.univ.erase (Fin.last (n + 1))

/-- The face `{n, n + 1}` of `[n + 1]`. -/
abbrev lastEdgeFace (n : ℕ) : Finset (Fin (n + 2)) := {Fin.castSucc (Fin.last n), Fin.last (n + 1)}

/-- The vertex `n` lies in the face `{0, …, n}`. -/
theorem castSucc_last_mem_initialFace (n : ℕ) : Fin.castSucc (Fin.last n) ∈ initialFace n :=
  Finset.mem_erase.2 ⟨Fin.castSucc_ne_last _, Finset.mem_univ _⟩

/-- The vertex `n` lies in the face `{n, n + 1}`. -/
theorem castSucc_last_mem_lastEdgeFace (n : ℕ) : Fin.castSucc (Fin.last n) ∈ lastEdgeFace n :=
  Finset.mem_insert_self _ _

/-- The faces `{0, …, n}` and `{n, n + 1}` cover `[n + 1]`. -/
theorem initialFace_union_lastEdgeFace (n : ℕ) : initialFace n ∪ lastEdgeFace n = Finset.univ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
    Finset.mem_singleton, iff_true]
  by_cases hx : x = Fin.last (n + 1)
  · exact Or.inr (Or.inr hx)
  · exact Or.inl hx

/-- The faces `{0, …, n}` and `{n, n + 1}` meet in the vertex `n`. -/
theorem initialFace_inter_lastEdgeFace (n : ℕ) :
    initialFace n ∩ lastEdgeFace n = {Fin.castSucc (Fin.last n)} := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hx, rfl | rfl⟩
    · rfl
    · exact absurd rfl hx
  · rintro rfl
    exact ⟨Fin.castSucc_ne_last _, Or.inl rfl⟩

/-- The face `{0, …, n}` has dimension `n`. -/
theorem card_initialFace (n : ℕ) : (initialFace n).card - 1 = n := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- The face `{n, n + 1}` has dimension `1`. -/
theorem card_lastEdgeFace (n : ℕ) : (lastEdgeFace n).card - 1 = 1 := by
  rw [Finset.card_pair (Fin.castSucc_ne_last _)]

/-- The edge `[n] ⟶ [0]` of `N(Δ₊)ᵒᵖ` at the last vertex `n`. -/
@[expose] def lastVertexEdge (n : ℕ) :
    (op (AsSmall.up.obj (WithInitial.of ⦋n⦌)) : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) ⟶
      op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) :=
  (AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)))).op

/-- Two maps of `N(Δ₊)ᵒᵖ` between nonempty ordinals of equal size agree when their values agree. -/
private theorem augOp_hom_eq {a b a' b' : ℕ}
    (f : (op (AsSmall.up.obj (WithInitial.of ⦋a⦌)) : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) ⟶
      op (AsSmall.up.obj (WithInitial.of ⦋b⦌)))
    (g : (op (AsSmall.up.obj (WithInitial.of ⦋a'⦌)) : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) ⟶
      op (AsSmall.up.obj (WithInitial.of ⦋b'⦌)))
    (ha : a = a') (hb : b = b')
    (h : ∀ i : Fin (b + 1), ((show ⦋b⦌ ⟶ ⦋a⦌ from f.unop.down).toOrderHom i).val =
      ((show ⦋b'⦌ ⟶ ⦋a'⦌ from g.unop.down).toOrderHom (Fin.cast (congrArg (· + 1) hb) i)).val)
    (p : op (AsSmall.up.obj (WithInitial.of ⦋a⦌)) = op (AsSmall.up.obj (WithInitial.of ⦋a'⦌)))
    (q : op (AsSmall.up.obj (WithInitial.of ⦋b'⦌)) = op (AsSmall.up.obj (WithInitial.of ⦋b⦌))) :
    f = eqToHom p ≫ g ≫ eqToHom q := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply Quiver.Hom.unop_inj
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  ext i
  exact h i

/-- The projection `Δ/K ⥤ Δ` sends the map of simplices induced by `φ` to `φ`. -/
private theorem ordinalProjection_map_homMk {K : SSet.{u}} {x y : CategoryOfSimplices K}
    (φ : ⦋x.dim⦌ ⟶ ⦋y.dim⦌) (w : stdSimplex.map φ ≫ y.simplex = x.simplex) :
    (SimplicialObjectRestriction.ordinalProjection K).map
      (CategoryOfSimplices.homMk (stdSimplex.map φ) w) = AsSmall.up.map φ := by
  change AsSmall.up.map (stdSimplex.fullyFaithful.preimage
    (CategoryOfSimplices.homMk (stdSimplex.map φ) w).hom.left) = _
  rw [CategoryOfSimplices.homMk_hom_left, Functor.FullyFaithful.preimage_map]

/-- The enumeration of a face is the unique strictly monotone map onto it. -/
private theorem faceSimplexMap_apply_eq {N : ℕ} (D : Finset (Fin (N + 1))) (hD : D.Nonempty)
    (f : Fin (D.card - 1 + 1) → Fin (N + 1)) (hfs : ∀ x, f x ∈ D) (hmono : StrictMono f)
    (i : Fin (D.card - 1 + 1)) : (faceSimplexMap D hD).toOrderHom i = f i := by
  have hc : D.card = D.card - 1 + 1 := by have := Finset.card_pos.2 hD; omega
  have h := Finset.orderEmbOfFin_unique hc hfs hmono
  change ((faceOrderIso D hD i : D) : Fin (N + 1)) = f i
  rw [h]
  exact Finset.coe_orderIsoOfFin_apply D hc i

/-- The inclusion of one face into another, computed through the enumeration of the larger
face. -/
private theorem faceInclOfSubset_apply_eq {N : ℕ} {D₁ D₂ : Finset (Fin (N + 1))}
    (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty) (hSub : D₁ ⊆ D₂)
    (f : Fin (D₂.card - 1 + 1) → Fin (N + 1)) (hfs : ∀ x, f x ∈ D₂) (hmono : StrictMono f)
    (i : Fin (D₁.card - 1 + 1)) (j : Fin (D₂.card - 1 + 1))
    (hj : f j = (faceSimplexMap D₁ h₁).toOrderHom i) :
    (faceInclOfSubset h₁ h₂ hSub).toOrderHom i = j := by
  apply faceSimplexMap_injective D₂ h₂
  have h := congrArg (fun φ : ⦋D₁.card - 1⦌ ⟶ ⦋N⦌ ↦ φ.toOrderHom i)
    (faceInclOfSubset_comp_faceSimplexMap h₁ h₂ hSub)
  refine h.trans ?_
  rw [faceSimplexMap_apply_eq D₂ h₂ f hfs hmono, hj]

/-- Over the edge `[n] → [0]` at the vertex `n`, the shift cone is the index functor of the face
square of `[n + 1]` for `{0, …, n}` and `{n, n + 1}`. -/
private theorem faceConeFunctor_eq (n : ℕ) :
    faceConeFunctor.{u} (initialFace n) (lastEdgeFace n) (Fin.castSucc (Fin.last n))
      (castSucc_last_mem_initialFace n) (castSucc_last_mem_lastEdgeFace n) =
      shiftConeFunctor (lastVertexEdge n) := by
  have hS := card_initialFace n
  have hT := card_lastEdgeFace n
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
  · rcases x with _ | ⟨⟨_ | (_ | _)⟩⟩
    · rfl
    · rfl
    · change op (AsSmall.up.obj (WithInitial.of ⦋(initialFace n).card - 1⦌)) = _
      rw [hS]
      rfl
    · change op (AsSmall.up.obj (WithInitial.of ⦋(lastEdgeFace n).card - 1⦌)) = _
      rw [hT]
      rfl
  · rcases x with _ | ⟨⟨_ | (_ | _)⟩⟩ <;> rcases y with _ | ⟨⟨_ | (_ | _)⟩⟩
    all_goals try first
      | exact (f : PEmpty).elim
      | (have g : WidePullbackShape.Hom _ _ :=
           (ULift.down (show Join.Hom (.right _) (.right _) from f)).down
         cases g; done)
    case left.right.some.left =>
      refine augOp_hom_eq _ _ rfl hS (fun i ↦ ?_) _ _
      dsimp [faceConeFunctor, mySquareData]
      rw [ordinalProjection_map_homMk]
      erw [faceSimplexMap_apply_eq (initialFace n) _
        (fun x ↦ (⟨x.val, by have := x.isLt; omega⟩ : Fin (n + 2)))
        (fun x ↦ Finset.mem_erase.2 ⟨Fin.ne_of_lt (by simp [Fin.lt_def]; omega), Finset.mem_univ _⟩)
        (fun x y h ↦ h)]
      rfl
    case left.right.some.right =>
      refine augOp_hom_eq _ _ rfl hT (fun i ↦ ?_) _ _
      dsimp [faceConeFunctor, mySquareData]
      rw [ordinalProjection_map_homMk]
      erw [faceSimplexMap_apply_eq (lastEdgeFace n) _
        (fun x ↦ (⟨n + x.val, by have := x.isLt; omega⟩ : Fin (n + 2)))
        (fun x ↦ by
          rcases (show x.val = 0 ∨ x.val = 1 by have := x.isLt; omega) with h | h
          · refine Finset.mem_insert.2 (Or.inl (Fin.ext ?_))
            change n + x.val = n
            omega
          · refine Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Fin.ext ?_)))
            change n + x.val = n + 1
            omega)
        (fun x y h ↦ by simp only [Fin.lt_def] at h ⊢; omega)]
      obtain ⟨iv, hi⟩ := i
      rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl <;> rfl
    case left.right.none =>
      refine augOp_hom_eq _ _ rfl rfl (fun i ↦ ?_) _ _
      dsimp [faceConeFunctor, mySquareData]
      rw [ordinalProjection_map_homMk]
      erw [faceSimplexMap_singleton]
      obtain ⟨iv, hi⟩ := i
      obtain rfl : iv = 0 := by have hi' : iv < 0 + 1 := hi; omega
      rfl
    case right.some.left.right.none =>
      refine augOp_hom_eq _ _ hS rfl (fun i ↦ ?_) _ _
      dsimp [faceConeFunctor, mySquareData]
      erw [ordinalProjection_map_homMk]
      erw [faceInclOfSubset_apply_eq (D₁ := {Fin.castSucc (Fin.last n)}) (D₂ := initialFace n)
        (Finset.singleton_nonempty _) ⟨_, castSucc_last_mem_initialFace n⟩
        (Finset.singleton_subset_iff.2 (castSucc_last_mem_initialFace n))
        (fun x ↦ (⟨x.val, by have := x.isLt; omega⟩ : Fin (n + 2)))
        (fun x ↦ Finset.mem_erase.2 ⟨Fin.ne_of_lt (by simp [Fin.lt_def]; omega), Finset.mem_univ _⟩)
        (fun x y h ↦ h) i ⟨n, by omega⟩ (by erw [faceSimplexMap_singleton]; rfl)]
      obtain ⟨iv, hi⟩ := i
      obtain rfl : iv = 0 := by have hi' : iv < 0 + 1 := hi; omega
      rfl
    case right.some.right.right.none =>
      refine augOp_hom_eq _ _ hT rfl (fun i ↦ ?_) _ _
      dsimp [faceConeFunctor, mySquareData]
      erw [ordinalProjection_map_homMk]
      erw [faceInclOfSubset_apply_eq (D₁ := {Fin.castSucc (Fin.last n)}) (D₂ := lastEdgeFace n)
        (Finset.singleton_nonempty _) ⟨_, castSucc_last_mem_lastEdgeFace n⟩
        (Finset.singleton_subset_iff.2 (castSucc_last_mem_lastEdgeFace n))
        (fun x ↦ (⟨n + x.val, by have := x.isLt; omega⟩ : Fin (n + 2)))
        (fun x ↦ by
          rcases (show x.val = 0 ∨ x.val = 1 by have := x.isLt; omega) with h | h
          · refine Finset.mem_insert.2 (Or.inl (Fin.ext ?_))
            change n + x.val = n
            omega
          · refine Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Fin.ext ?_)))
            change n + x.val = n + 1
            omega)
        (fun x y h ↦ by simp only [Fin.lt_def] at h ⊢; omega) i ⟨0, by omega⟩
        (by erw [faceSimplexMap_singleton]; rfl)]
      obtain ⟨iv, hi⟩ := i
      obtain rfl : iv = 0 := by have hi' : iv < 0 + 1 := hi; omega
      rfl
    case left.left a b =>
      obtain rfl : a = b := Subsingleton.elim _ _
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    all_goals
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

variable {C : SSet.{u}} [C.Quasicategory]

/-- The square of the shift over `[0] → [-1]` is the degree-one square of HTT
Proposition 6.1.2.11. -/
theorem isCartesianEdge_shiftedSquare_zero {W : AugmentedSimplicialObjectIn C}
    (hW : IsCechNerve W) :
    IsCartesianEdge (arrowEndpoint C 1)
      (augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) ≫
        W.decalageTransformation) := by
  rw [isCartesianEdge_iff_isLimitDiagram_shiftCone, shiftConeFunctor_augmentation]
  have h := ((isCechNerve_iff W).1 hW).2
  rw [augmentationPullbackSquare, augmentationPullbackSquareIndex] at h
  exact h

/-- The square of the shift over the edge `[n] → [0]` at the last vertex is the groupoid face
square of `W_{n+1}` for the faces `{0, …, n}` and `{n, n + 1}`. -/
theorem isCartesianEdge_shiftedSquare_lastVertexEdge {W : AugmentedSimplicialObjectIn C}
    (hW : IsCechNerve W) (n : ℕ) :
    IsCartesianEdge (arrowEndpoint C 1)
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (lastVertexEdge n) :
        augmentedSimplicialObjectIndex.{u} _⦋1⦌) ≫ W.decalageTransformation) := by
  rw [isCartesianEdge_iff_isLimitDiagram_shiftCone, ← faceConeFunctor_eq,
    ← mySquareIndexMap_comp_diagram, isLimitDiagram_mySquare_iff_faceSquareDiagram W.forget _ _ _
      (initialFace_inter_lastEdgeFace n)]
  exact ((isCechNerve_iff W).1 hW).1 (n + 1) _ _ _ (initialFace_union_lastEdgeFace n)
    (initialFace_inter_lastEdgeFace n)

end CechShiftedSquares

namespace AugmentedSimplicialObjectIn

open CechShiftedSquares

variable {C : SSet.{u}} [C.Quasicategory]

/-- **The shifted squares of a Čech nerve are pullbacks.** For a Čech nerve `W` and every `n`,
the square `W_{n+1} → W_n` over `W₀ → W₋₁` of `W.decalageTransformation` is a pullback. It is
the paste of the groupoid face square of `W_{n+1}` for `{0, …, n}` and `{n, n + 1}` with the
degree-one square of HTT Proposition 6.1.2.11, by HTT Proposition 2.4.1.7 in `Fun(Δ¹, C)`. -/
theorem isCartesianEdge_decalageTransformation_of_isCechNerve {W : AugmentedSimplicialObjectIn C}
    (hW : IsCechNerve W) (n : ℕ) :
    IsCartesianEdge (arrowEndpoint C 1)
      (augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋n⦌))) ≫
        W.decalageTransformation) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let T := W.decalageTransformation
  let a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ := op (AsSmall.up.obj (WithInitial.of ⦋n⦌))
  let b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ := op (AsSmall.up.obj (WithInitial.of ⦋0⦌))
  let σ : (Δ[2] : SSet.{u}) ⟶ augmentedSimplicialObjectIndex.{u} :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₂ (lastVertexEdge n) (augmentedEmptyIsTerminal.from b))
  have h0 : stdSimplex.δ 0 ≫ σ = augmentedEdgeToEmpty b :=
    (stdSimplex.δ_comp_yonedaEquiv_symm
      (X := nerve (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) _ 0).trans
      (congrArg SSet.yonedaEquiv.symm (nerve.δ₀_mk₂_eq _ _))
  have h1 : stdSimplex.δ 1 ≫ σ = augmentedEdgeToEmpty a := by
    refine (stdSimplex.δ_comp_yonedaEquiv_symm
      (X := nerve (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) _ 1).trans
      (congrArg SSet.yonedaEquiv.symm ((nerve.δ₁_mk₂_eq _ _).trans ?_))
    rw [augmentedEmptyIsTerminal.hom_ext (lastVertexEdge n ≫ augmentedEmptyIsTerminal.from b)
      (augmentedEmptyIsTerminal.from a)]
  have h2 : stdSimplex.δ 2 ≫ σ = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (lastVertexEdge n) :
      augmentedSimplicialObjectIndex.{u} _⦋1⦌) :=
    (stdSimplex.δ_comp_yonedaEquiv_symm
      (X := nerve (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) _ 2).trans
      (congrArg SSet.yonedaEquiv.symm (nerve.δ₂_mk₂_eq _ _))
  have key := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1)
    (σ ≫ T) (by rw [← Category.assoc, h0]; exact isCartesianEdge_shiftedSquare_zero hW)
  rw [← Category.assoc, h2, ← Category.assoc, h1] at key
  exact key.1 (isCartesianEdge_shiftedSquare_lastVertexEdge hW n)

/-- **The shift of a Čech nerve is a Cartesian transformation.** Let `C` admit pullbacks. For a
Čech nerve `W`, the transformation `W.decalageTransformation : W.decalage ⟶ W` is Cartesian. -/
theorem isCartesianTransformation_decalageTransformation_of_isCechNerve
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {W : AugmentedSimplicialObjectIn C}
    (hW : IsCechNerve W) : IsCartesianTransformation W.decalageTransformation :=
  W.isCartesianTransformation_decalageTransformation_of_forall hp
    (isCartesianEdge_decalageTransformation_of_isCechNerve hW)

end AugmentedSimplicialObjectIn

namespace CechTruncation

variable {C : SSet.{u}}

/-- **HTT Proposition 6.2.3.4 for a Čech nerve.** Let `C` have universal `N(Δ)ᵒᵖ`-indexed
colimits and all `N(Δ)ᵒᵖ`-indexed colimits, let `W` be a Čech nerve of `p : U₀ → X`, and let `Φ`
be a diagram `U• → V → X` whose inner cone is a colimit diagram and whose outer cone is the cone
of `W`. Then the cone point `p₀ : V → X` is `(-1)`-truncated in `C_{/X}`, and for every
`(-1)`-truncated object `q` of `C_{/X}` it maps to `q` exactly when `p` does. So `p₀` is a
`(-1)`-truncation of `p`. The Čech nerve need not be effective. -/
theorem isTruncation_of_isCechNerveOf [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {W : AugmentedSimplicialObjectIn C} {c d : C _⦋0⦌} {p : SSet.Edge c d} (hW : IsCechNerveOf W p)
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ))
    (hout : simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ =
      augmentedSimplicialObjectConeEquiv C W) :
    IsTruncatedObject (-1) (apex Φ) ∧
      ∀ {q : (simplicialOvercategory (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌},
        IsTruncatedObject (-1) q →
          (Nonempty (SSet.Edge (apex Φ) q) ↔ Nonempty (SSet.Edge (base Φ (degreeVertex 0)) q)) :=
  isTruncation_of_isCechNerveOf_of_forall hU hColim hW hΦ hout
    (AugmentedSimplicialObjectIn.isCartesianEdge_decalageTransformation_of_isCechNerve hW.1)

end CechTruncation

end

end HigherToposTheory
