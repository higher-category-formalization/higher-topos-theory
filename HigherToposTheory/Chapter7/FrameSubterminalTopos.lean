module

public import HigherToposTheory.Chapter6.ZeroToposTheorem
public import HigherToposTheory.Chapter7.FrameSheafTopos

import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import HigherToposTheory.Chapter5.TruncatedPresheaves
import HigherToposTheory.Chapter6.PresheafMappingContractibility
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups

/-!
# Realizing small locales as subterminal frame sheaves (completing HTT Theorem 6.4.2.1)

Completes the unconditional formalization of **HTT Theorem 6.4.2.1**
([April 9, 2017 edition, printed p. 642 / PDF p. 660](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=660))
by proving the remaining implication **(3) ⇒ (2)**: every `0`-topos `X : SSet.{u + 1}`
(`IsLiteralZeroTopos X`) is categorically equivalent to `τ_{≤ -1} Y` for an `∞`-topos
`Y : SSet.{u + 1}` (`IsInfinityTopos.{u, u + 1} Y`), with no hypothesis that the corresponding
locale has enough points and without assuming general higher-site Proposition 6.2.2.7.

## Method

Given a `u`-small frame `U : Type u` (`[Order.Frame U]`, obtained from
`isLiteralZeroTopos_iff_exists_locale` and `IsLocale.exists_frame`), let
`P := ULift.{u + 1, u} U` carry its transported frame `uliftFrame U`, and let
`FrameSheaves U` be the full subcategory of `(ihom (nerve Pᵒᵖ)).obj spaces.{u}` spanned by
`latticeSheafObjects P spaces.{u}`. By `FrameSheafTopos`, `FrameSheaves U` is an `∞`-topos in
`SSet.{u + 1}` whose inclusion into `(ihom (nerve Pᵒᵖ)).obj spaces.{u}` admits a left-exact left
adjoint.

1. **Truncation and presheaf comparison (`isTruncatedObject_frameSheaves_iff`, `frameSourceIso`,
   `framePresheafIso`, `evalAtVertex_framePresheafIso_hom`, `isTruncatedObject_framePresheaf_iff`)**:
   - An object of `FrameSheaves U` is `(-1)`-truncated there iff it is `(-1)`-truncated in the
     ambient diagram category (forward via the frame sheafification adjunction and
     `isTruncatedObject_rightAdjoint_of_isQuasicategoryLeftAdjoint`; backward via full
     faithfulness of the inclusion).
   - Precomposition with `frameSourceIso U : nerve Pᵒᵖ ≅ ulift ((nerve U).op)` identifies
     `(ihom (nerve Pᵒᵖ)).obj spaces.{u}` with `presheaves (nerve U)`, preserving vertex
     evaluations (`evalAtVertex_framePresheafIso_hom`) and detecting `(-1)`-truncation pointwise on `P`.
2. **Exact principal-support criterion for subterminal frame sheaves
   (`isLimitDiagram_spaces_of_subterminalValues_iff`, `posetSupportLowerSet`,
   `latticeSheafObjects_subterminal_iff_forall_lowerSet`,
   `latticeSheafObjects_subterminal_iff_eq_principalLowerSet_sup`,
   `latticeSheafObjects_subterminal_iff_isPrincipalLowerSet`)**:
   - For any cone `q : K◁ ⟶ spaces.{u}` whose apex and base values are `(-1)`-truncated, `q` is a
     limit diagram iff nonemptiness of its apex is equivalent to nonemptiness of all base values
     (including empty `K`, where a limit apex must be final and hence nonempty).
   - Consequently, a `(-1)`-truncated presheaf `F : nerve Pᵒᵖ ⟶ spaces.{u}` lies in
     `latticeSheafObjects P spaces.{u}` iff its support lower set `D = posetSupportLowerSet F`
     satisfies `lowerSetSup P T ∈ D ↔ ∀ t ∈ T, t ∈ D` for every `T : LowerSet P`, iff
     `D = principalLowerSet P (lowerSetSup P D)` (`IsPrincipalLowerSet D`).
3. **Categorical equivalence `τ_{≤ -1}(FrameSheaves U) ⟶ nerve P` and full Theorem 6.4.2.1
   (`subterminalFrameSheafInclusion`, `subterminalFrameSheafSupport`,
   `categoricalEquivalences_subterminalFrameSheafSupport`,
   `exists_infinityTopos_of_isLiteralZeroTopos`,
   `isLiteralZeroTopos_iff_exists_infinityTopos`,
   `zeroTopos_theorem_6421_unconditional_tfae`)**:
   - Composing the vertex-certified full-subcategory inclusion into
     `SubterminalPresheaves (nerve U)` with `(localeSieveReflection U).presheafReflector` yields a
     fully faithful and vertex-surjective functor
     `(truncatedObjects (-1) (FrameSheaves U)).toSSet ⟶ nerve (ULift.{u + 1, u} U)`, hence a
     categorical equivalence, completing all four equivalences of HTT Theorem 6.4.2.1
     unconditionally.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### 1. Universe-lifted frame sheaves, `(-1)`-truncation, and presheaf comparison -/

/-- Transported `Order.Frame` structure on `ULift.{u + 1, u} U` extending the standard `ULift`
complete-lattice structure definitionally. -/
abbrev uliftFrame (U : Type u) [Order.Frame U] : Order.Frame (ULift.{u + 1, u} U) where
  __ := ULift.instCompleteLattice
  himp a b := ULift.up (a.down ⇨ b.down)
  le_himp_iff _ _ _ := le_himp_iff (α := U)
  compl a := ULift.up a.downᶜ
  himp_bot a := congrArg ULift.up (himp_bot a.down)

/-- The `∞`-category of space-valued sheaves on a `u`-small frame `U`, realized in `SSet.{u + 1}` as
the full subcategory of `(ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u}` spanned by
`latticeSheafObjects`. -/
abbrev FrameSheaves (U : Type u) [Order.Frame U] : SSet.{u + 1} :=
  (fullSubcategory ((ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u})
    (latticeSheafObjects (ULift.{u + 1, u} U) spaces.{u})).toSSet

/-- `FrameSheaves U` is an `∞`-topos in `SSet.{u + 1}` for every `u`-small frame `U`, with no
spatiality hypothesis on `U`. -/
theorem isInfinityTopos_frameSheaves (U : Type u) [Order.Frame U] :
    IsInfinityTopos.{u, u + 1} (FrameSheaves U) := by
  let _ : Order.Frame (ULift.{u + 1, u} U) := uliftFrame U
  exact isInfinityTopos_latticeSheafObjects (ULift.{u + 1, u} U)

/-- The inclusion of `FrameSheaves U` into `(ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u}`
admits a left-exact left adjoint. -/
theorem exists_leftAdjoint_frameSheaves_ι (U : Type u) [Order.Frame U] :
    ∃ a : (ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u} ⟶ FrameSheaves U,
      IsQuasicategoryLeftAdjoint a
        (fullSubcategory ((ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u})
          (latticeSheafObjects (ULift.{u + 1, u} U) spaces.{u})).ι ∧
      IsLeftExact a := by
  let _ : Order.Frame (ULift.{u + 1, u} U) := uliftFrame U
  exact exists_leftAdjoint_latticeSheafObjects_ι (ULift.{u + 1, u} U)

/-- An object `y` of `FrameSheaves U` is `(-1)`-truncated in `FrameSheaves U` if and only if its
underlying presheaf `y.val` is `(-1)`-truncated in
`(ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u}`. -/
theorem isTruncatedObject_frameSheaves_iff (U : Type u) [Order.Frame U]
    (y : (FrameSheaves U) _⦋0⦌) :
    IsTruncatedObject (-1) y ↔ IsTruncatedObject (-1) y.val := by
  let B := (ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u}
  let Q : ObjectProperty B.HomotopyCategory :=
    latticeSheafObjects (ULift.{u + 1, u} U) spaces.{u}
  let : B.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (FrameSheaves U).Quasicategory := fullSubcategory_quasicategory _
  constructor
  · intro hy
    obtain ⟨a, ha, _⟩ := exists_leftAdjoint_frameSheaves_ι U
    exact isTruncatedObject_rightAdjoint_of_isQuasicategoryLeftAdjoint ha (-1) hy
  · intro hy z
    have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (fullSubcategory B Q).ι z y) :=
      isIso_rightMappingSpaceMap_fullSubcategory_ι Q z y
    apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso
        (HigherToposTheory.rightMappingSpaceIso z y).hom) (-1)).2
    apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (fullSubcategory B Q).ι z y)) (-1)).2
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso
        (HigherToposTheory.rightMappingSpaceIso z.val y.val).hom) (-1)).1 (hy z.val)

private theorem nerveOpIso_hom_nerveVertex' {J : Type u} [SmallCategory J] (a : J) :
    (nerveOpIso J).hom.app (op ⦋0⦌) (nerveVertex (op a)) =
      SSet.opObjEquiv.symm (nerveVertex a) := by
  apply SSet.opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact ComposableArrows.ext₀ (nerveOpIso_hom_app_obj J (nerveVertex (op a)) 0)

private theorem nerveOpIso_inv_nerveVertex' {J : Type u} [SmallCategory J] (a : J) :
    (nerveOpIso J).inv.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex a)) =
      nerveVertex (op a) := by
  have h := congrArg ((nerveOpIso J).inv.app (op ⦋0⦌)) (nerveOpIso_hom_nerveVertex' a).symm
  rwa [Iso.hom_inv_id_app_apply] at h

/-- Canonical source isomorphism `nerve (ULift.{u + 1, u} U)ᵒᵖ ≅ ulift ((nerve U).op)` factoring
through `nerveOpLiftIso ULift.orderIso` and `(SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso U)`. -/
def frameSourceIso (U : Type u) [PartialOrder U] :
    nerve (ULift.{u + 1, u} U)ᵒᵖ ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve U).op :=
  nerveOpLiftIso (ULift.orderIso : ULift.{u + 1, u} U ≃o U) ≪≫
    (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso U)

/-- `(frameSourceIso U).inv` sends the evaluation vertex of `nerveEquiv.symm u` in
`ulift ((nerve U).op)` to `posetOpVertex (ULift.up u)`. -/
@[simp]
theorem frameSourceIso_inv_printedYonedaEvaluationVertex (U : Type u) [PartialOrder U] (u : U) :
    (frameSourceIso U).inv.app (op ⦋0⦌) (printedYonedaEvaluationVertex (nerveEquiv.symm u)) =
      posetOpVertex (ULift.up u) := by
  have hInv : (nerveOpIso U).inv.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveEquiv.symm u)) =
      nerveVertex (op u) := nerveOpIso_inv_nerveVertex' u
  change (nerveOpLiftIso (ULift.orderIso : ULift.{u + 1, u} U ≃o U)).inv.app (op ⦋0⦌)
    (ULift.up ((nerveOpIso U).inv.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveEquiv.symm u)))) = _
  rw [hInv]
  exact ComposableArrows.ext₀ rfl

/-- `(frameSourceIso U).hom` sends `posetOpVertex (ULift.up u)` to
`printedYonedaEvaluationVertex (nerveEquiv.symm u)`. -/
@[simp]
theorem frameSourceIso_hom_posetOpVertex (U : Type u) [PartialOrder U] (u : U) :
    (frameSourceIso U).hom.app (op ⦋0⦌) (posetOpVertex (ULift.up u)) =
      printedYonedaEvaluationVertex (nerveEquiv.symm u) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (frameSourceIso U).inv_hom_id (op ⦋0⦌))
    (printedYonedaEvaluationVertex (nerveEquiv.symm u))
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply,
    frameSourceIso_inv_printedYonedaEvaluationVertex, NatTrans.id_app,
    ConcreteCategory.id_apply] using h

/-- Internal-hom precomposition isomorphism identifying diagrams on `nerve (ULift.{u + 1, u} U)ᵒᵖ`
with `presheaves (nerve U)`. -/
def framePresheafIso (U : Type u) [PartialOrder U] :
    (ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u} ≅ presheaves (nerve U) where
  hom := (pre (frameSourceIso U).inv).app spaces.{u}
  inv := (pre (frameSourceIso U).hom).app spaces.{u}
  hom_inv_id := by
    change (pre (frameSourceIso U).inv ≫ pre (frameSourceIso U).hom).app spaces.{u} = _
    rw [← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id, NatTrans.id_app]
  inv_hom_id := by
    change (pre (frameSourceIso U).hom ≫ pre (frameSourceIso U).inv).app spaces.{u} = _
    rw [← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id]
    rfl

/-- `framePresheafIso U` acts on diagram vertices by literal precomposition with
`(frameSourceIso U).inv`. -/
@[simp]
theorem framePresheafIso_hom_functionSpaceVertexEquiv (U : Type u) [PartialOrder U]
    (F : nerve (ULift.{u + 1, u} U)ᵒᵖ ⟶ spaces.{u}) :
    (framePresheafIso U).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F) =
      functionSpaceVertexEquiv _ _ ((frameSourceIso U).inv ≫ F) :=
  SSet.functionSpaceVertexEquiv_pre (frameSourceIso U).inv F

/-- Evaluating `(framePresheafIso U).hom` at `printedYonedaEvaluationVertex (nerveEquiv.symm u)`
recovers the exact vertex of `spaces.{u}` assigned by `F` to `posetOpVertex (ULift.up u)`. -/
@[simp]
theorem evalAtVertex_framePresheafIso_hom (U : Type u) [PartialOrder U]
    (F : nerve (ULift.{u + 1, u} U)ᵒᵖ ⟶ spaces.{u}) (u : U) :
    (evalAtVertex (printedYonedaEvaluationVertex (nerveEquiv.symm u)) spaces.{u}).app (op ⦋0⦌)
      ((framePresheafIso U).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F)) =
      F.app (op ⦋0⦌) (posetOpVertex (ULift.up u)) := by
  rw [framePresheafIso_hom_functionSpaceVertexEquiv, evalAtVertex_functionSpaceVertexEquiv]
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using
    congrArg (F.app (op ⦋0⦌)) (frameSourceIso_inv_printedYonedaEvaluationVertex U u)

/-- Under `(framePresheafIso U).hom`, mapping any edge `e` of `nerve (ULift.{u + 1, u} U)ᵒᵖ` along
`(frameSourceIso U).hom` and evaluating the resulting diagram recovers `e.map F`. -/
theorem framePresheafIso_hom_restrictionEdge (U : Type u) [PartialOrder U]
    (F : nerve (ULift.{u + 1, u} U)ᵒᵖ ⟶ spaces.{u})
    {x y : (nerve (ULift.{u + 1, u} U)ᵒᵖ) _⦋0⦌} (e : (nerve (ULift.{u + 1, u} U)ᵒᵖ).Edge x y) :
    ((e.map (frameSourceIso U).hom).map
        ((functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (nerve U).op)
          spaces.{u}).symm
          ((framePresheafIso U).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F)))).edge =
      (e.map F).edge := by
  let A := (SSet.uliftFunctor.{u + 1, u}).obj (nerve U).op
  have hComp {X Y Z : SSet.{u + 1}} {a b : X _⦋0⦌} (e₀ : X.Edge a b) (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z) :
      ((e₀.map f₁).map f₂).edge = (e₀.map (f₁ ≫ f₂)).edge := rfl
  have hMap : (functionSpaceVertexEquiv A spaces.{u}).symm
      ((framePresheafIso U).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F)) =
      (frameSourceIso U).inv ≫ F :=
    (congrArg (functionSpaceVertexEquiv A spaces.{u}).symm
      (framePresheafIso_hom_functionSpaceVertexEquiv U F)).trans
      ((functionSpaceVertexEquiv A spaces.{u}).symm_apply_apply ((frameSourceIso U).inv ≫ F))
  exact (congrArg (fun g : A ⟶ spaces.{u} ↦ ((e.map (frameSourceIso U).hom).map g).edge) hMap).trans
    ((hComp e (frameSourceIso U).hom ((frameSourceIso U).inv ≫ F)).trans
      (congrArg (fun k : nerve (ULift.{u + 1, u} U)ᵒᵖ ⟶ spaces.{u} ↦ (e.map k).edge)
        (Iso.hom_inv_id_assoc (frameSourceIso U) F)))

/-- A diagram `F : nerve (ULift.{u + 1, u} U)ᵒᵖ ⟶ spaces.{u}` is `(-1)`-truncated in
`(ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u}` if and only if each value
`F(posetOpVertex p)` is `(-1)`-truncated in `spaces.{u}`. -/
theorem isTruncatedObject_framePresheaf_iff (U : Type u) [PartialOrder U]
    (F : nerve (ULift.{u + 1, u} U)ᵒᵖ ⟶ spaces.{u}) :
    IsTruncatedObject (-1) (functionSpaceVertexEquiv _ _ F) ↔
      ∀ p : ULift.{u + 1, u} U, IsTruncatedObject (-1) (F.app (op ⦋0⦌) (posetOpVertex p)) := by
  let : ((ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hIso : IsTruncatedObject (-1) (functionSpaceVertexEquiv _ _ F) ↔
      IsTruncatedObject (-1)
        ((framePresheafIso U).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F)) :=
    (isTruncatedObject_iff_of_categoricalEquivalence
      (categoricalEquivalences.of_isIso (framePresheafIso U).hom) _).symm
  have hPrint := isTruncatedObject_printedPresheaves_iff
    (A := nerve U) ((framePresheafIso U).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F)) (-1)
  refine hIso.trans (hPrint.trans ⟨fun h p ↦ ?_, fun h a ↦ ?_⟩)
  · have hp := h (nerveEquiv.symm p.down)
    rwa [evalAtVertex_framePresheafIso_hom] at hp
  · have ha : nerveEquiv.symm (nerveEquiv a) = a := Equiv.symm_apply_apply nerveEquiv a
    rw [← ha, evalAtVertex_framePresheafIso_hom]
    exact h (ULift.up (nerveEquiv a))

/-! ### 2. Limit cones of `(-1)`-truncated spaces and principal-support frame sheaves -/

private theorem stdSimplex_zero_vertex_eq (a b : (Δ[0] : SSet.{u + 1}) _⦋0⦌) : a = b :=
  stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))

private theorem yonedaEquiv_zero_eq_app {X : SSet.{u + 1}} (f : (Δ[0] : SSet.{u + 1}) ⟶ X)
    (x : (Δ[0] : SSet.{u + 1}) _⦋0⦌) :
    SSet.yonedaEquiv f = f.app (op ⦋0⦌) x := by
  have h : SSet.const x ≫ f = f := by
    rw [show (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.{u + 1}.hom_ext (SSet.const x) (𝟙 _), Category.id_comp]
  exact (congrArg SSet.yonedaEquiv h.symm).trans (by rw [SSet.const_comp, SSet.yonedaEquiv_const])

private theorem spaceNonempty_of_spaces_edge {x y : spaces.{u} _⦋0⦌} (e : SSet.Edge x y)
    (hx : Nonempty ((spaces.vertexEquiv x).obj _⦋0⦌)) :
    Nonempty ((spaces.vertexEquiv y).obj _⦋0⦌) := by
  obtain ⟨e₀⟩ := (nonempty_edge_onePointSpace_iff x).2 hx
  obtain ⟨e₁, _⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk e₀ ≫ HomotopyCategory.homMk e)
  exact (nonempty_edge_onePointSpace_iff y).1 ⟨e₁⟩

private theorem isFinal_onePointSpace : IsFinal spaces.{u} (spaces.ofKan onePointSpace.{u}) := by
  apply isFinal_of_isTruncatedObject_neg_one
  · rw [isTruncatedObject_spaces_iff, isHomotopyTruncated_neg_one_iff]
    right
    have hIso : stdSimplex.isTerminalObj₀.from onePointSpace.{u}.obj =
        ((Functor.isTerminalConst _ Types.isTerminalPUnit).uniqueUpToIso
          stdSimplex.isTerminalObj₀).hom :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hIso]
    exact hasSimplicialHomotopyInverse_of_isIso _
  · rw [spaces.vertexEquiv_ofKan]
    exact ⟨PUnit.unit⟩

private theorem δ_zero_comp_simplicialJoinStdIso_inv' :
    stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
    CosimplicialObject.δ]
  congr 1; ext i : 3; fin_cases i; rfl

private theorem δ_one_comp_simplicialJoinStdIso_inv' :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl,
    CosimplicialObject.δ]
  congr 1; ext i : 3; fin_cases i; rfl

private def leftConeLegEdge (K : SSet.{u + 1}) (k : K _⦋0⦌) :
    SSet.Edge ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) K).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))
      ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) K).app (op ⦋0⦌) k) :=
  SSet.Edge.mk
    (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const k)))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        δ_one_comp_simplicialJoinStdIso_inv', simplicialJoinInl_naturality, Category.id_comp]
      exact yonedaEquiv_zero_eq_app (simplicialJoinInl (Δ[0] : SSet.{u + 1}) K)
        (stdSimplex.obj₀Equiv.symm 0))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        δ_zero_comp_simplicialJoinStdIso_inv', simplicialJoinInr_naturality,
        SSet.const_comp, SSet.yonedaEquiv_const])

private theorem mono_simplicialJoinInr (X Y : SSet.{u + 1}) : Mono (simplicialJoinInr X Y) := by
  let i := initial.to X
  have : IsIso (simplicialJoinInr (⊥_ SSet.{u + 1}) Y) := isIso_simplicialJoinInr_initial Y
  have : Mono (simplicialJoinBifunctor.map (i ×ₘ 𝟙 Y)) :=
    HigherToposTheory.simplicialJoin_map_mono i (𝟙 Y)
  have h := simplicialJoinInr_naturality i (𝟙 Y)
  rw [Category.id_comp] at h
  rw [← h]
  infer_instance

/-- **Limit criterion for cones of `(-1)`-truncated spaces**: let `q : K◁ ⟶ spaces.{u}` be a cone
whose apex and base vertices are `(-1)`-truncated in `spaces.{u}`. Then `q` is a limit diagram if
and only if nonemptiness of its apex Kan complex is equivalent to nonemptiness of the Kan complex
at every base vertex `k : K _⦋0⦌` (including the case where `K` is empty, in which case `q` is a
limit diagram iff its apex is nonempty). -/
theorem isLimitDiagram_spaces_of_subterminalValues_iff {K : SSet.{u + 1}}
    (q : simplicialLeftCone K ⟶ spaces.{u})
    (hApex : IsTruncatedObject (-1)
      ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) K ≫ q).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)))
    (hBase : ∀ k : K _⦋0⦌, IsTruncatedObject (-1)
      ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) :
    IsLimitDiagram q ↔
      (Nonempty ((spaces.vertexEquiv
          ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) K ≫ q).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))).obj _⦋0⦌) ↔
        ∀ k : K _⦋0⦌, Nonempty ((spaces.vertexEquiv
          ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)).obj _⦋0⦌)) := by
  let pt₀ : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let apex := (simplicialJoinInl (Δ[0] : SSet.{u + 1}) K ≫ q).app (op ⦋0⦌) pt₀
  let b : K ⟶ spaces.{u} := simplicialLeftConeDiagram.app K ≫ q
  have hApexImpBase (hNe : Nonempty ((spaces.vertexEquiv apex).obj _⦋0⦌)) (k : K _⦋0⦌) :
      Nonempty ((spaces.vertexEquiv (b.app (op ⦋0⦌) k)).obj _⦋0⦌) :=
    spaceNonempty_of_spaces_edge ((leftConeLegEdge K k).map q) hNe
  by_cases hAllBase : ∀ k : K _⦋0⦌,
      Nonempty ((spaces.vertexEquiv (b.app (op ⦋0⦌) k)).obj _⦋0⦌)
  · have hBaseFinal (k : K _⦋0⦌) : IsFinal spaces.{u} (b.app (op ⦋0⦌) k) :=
      isFinal_of_isTruncatedObject_neg_one (hBase k) (hAllBase k)
    constructor
    · intro hq
      refine ⟨hApexImpBase, fun _ ↦ ?_⟩
      let W := fullSubcategory spaces.{u} (stronglyFinal spaces.{u})
      have hTriv : trivialKanFibrations (terminal.from W.toSSet) :=
        (fullSubcategory_stronglyFinal_contractibleKan
          ⟨HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}),
            (stronglyFinal_iff_isFinal _).2 isFinal_onePointSpace⟩).2
      have hRlp : (monomorphisms SSet.{u + 1}).rlp (terminal.from W.toSSet) := by
        rwa [← trivialKanFibrations_eq_rlp_monomorphisms]
      let b₀ : K ⟶ W.toSSet := Subcomplex.lift b
        (range_le_fullSubcategory_of_vertices _ _ fun k ↦
          (stronglyFinal_iff_isFinal _).2 (hBaseFinal k))
      let sq : CommSq b₀ (simplicialJoinInr (Δ[0] : SSet.{u + 1}) K)
          (terminal.from W.toSSet) (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
      let : sq.HasLift := (hRlp _ (mono_simplicialJoinInr (Δ[0] : SSet.{u + 1}) K)).sq_hasLift sq
      let q' : simplicialLeftCone K ⟶ spaces.{u} := sq.lift ≫ W.ι
      have hq'Base : simplicialJoinInr (Δ[0] : SSet.{u + 1}) K ≫ q' = b :=
        (Category.assoc _ sq.lift W.ι).symm.trans
          ((congrArg (· ≫ W.ι) sq.fac_left).trans (Subcomplex.lift_ι _ _))
      have hq'Final (z : (simplicialLeftCone K) _⦋0⦌) :
          IsFinal spaces.{u} (q'.app (op ⦋0⦌) z) :=
        (stronglyFinal_iff_isFinal _).1
          ((mem_fullSubcategory_obj_zero _ _).1 (sq.lift.app (op ⦋0⦌) z).property)
      let c' : (simplicialOvercategory b) _⦋0⦌ :=
        (simplicialOvercategoryVertexEquiv b).symm ⟨q', hq'Base⟩
      let c : (simplicialOvercategory b) _⦋0⦌ :=
        (simplicialOvercategoryVertexEquiv b).symm ⟨q, rfl⟩
      have hcLim : IsInfinityLimit b c := by
        rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
        exact hq
      obtain ⟨eOver, h₁, h₀⟩ := hcLim.exists_hom c'
      let apex' := (simplicialJoinInl (Δ[0] : SSet.{u + 1}) K ≫ q').app (op ⦋0⦌) pt₀
      have hProj (v : (simplicialOvercategory b) _⦋0⦌) :
          (simplicialOvercategoryProjection b).app (op ⦋0⦌) v =
            (simplicialJoinInl (Δ[0] : SSet.{u + 1}) K ≫
              ((simplicialOvercategoryVertexEquiv b) v).val).app (op ⦋0⦌) pt₀ := by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app
            (simplicialOvercategoryProjection_homEquiv b (SSet.yonedaEquiv.symm v)) (op ⦋0⦌)) pt₀
        have hv : ((SSet.yonedaEquiv.symm v ≫
            simplicialOvercategoryProjection b).app (op ⦋0⦌)) pt₀ =
            (simplicialOvercategoryProjection b).app (op ⦋0⦌) v := by
          rw [← yonedaEquiv_zero_eq_app _ pt₀, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        have hHom : ((simplicialOvercategoryHomEquiv b Δ[0]) (SSet.yonedaEquiv.symm v)).val =
            ((simplicialOvercategoryVertexEquiv b) v).val := by
          rw [← simplicialOvercategoryVertexEquiv_apply_val]
        exact hv.symm.trans (h.trans (congrArg (fun g : simplicialLeftCone K ⟶ spaces.{u} ↦
          (simplicialJoinInl (Δ[0] : SSet.{u + 1}) K ≫ g).app (op ⦋0⦌) pt₀) hHom))
      have hc'Proj : (simplicialOvercategoryProjection b).app (op ⦋0⦌) c' = apex' := by
        rw [hProj c', Equiv.apply_symm_apply]
      have hcProj : (simplicialOvercategoryProjection b).app (op ⦋0⦌) c = apex := by
        rw [hProj c, Equiv.apply_symm_apply]
      let eApex : SSet.Edge apex' apex :=
        ((SSet.Edge.mk eOver h₁ h₀).map (simplicialOvercategoryProjection b)).ofEq hc'Proj hcProj
      have hApex'Final : IsFinal spaces.{u} apex' :=
        hq'Final ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) K).app (op ⦋0⦌) pt₀)
      exact spaceNonempty_of_spaces_edge eApex (nonempty_vertex_of_isFinal_spaces hApex'Final)
    · intro hIff
      have hApexNe : Nonempty ((spaces.vertexEquiv apex).obj _⦋0⦌) := hIff.2 hAllBase
      have hApexFinal : IsFinal spaces.{u} apex :=
        isFinal_of_isTruncatedObject_neg_one hApex hApexNe
      apply isLimitDiagram_of_forall_isFinal q
      intro z
      rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 1}) K z with ⟨x, rfl⟩ | ⟨k, rfl⟩
      · rw [stdSimplex_zero_vertex_eq x pt₀]
        exact hApexFinal
      · exact hBaseFinal k
  · obtain ⟨k₀, hk₀⟩ : ∃ k : K _⦋0⦌,
        ¬ Nonempty ((spaces.vertexEquiv (b.app (op ⦋0⦌) k)).obj _⦋0⦌) :=
      not_forall.mp hAllBase
    have hLim : IsLimitDiagram q :=
      isLimitDiagram_of_isEmpty_value q k₀ (not_nonempty_iff.mp hk₀)
    exact ⟨fun _ ↦ ⟨fun hA _ ↦ (hk₀ (hApexImpBase hA k₀)).elim,
      fun hB ↦ (hk₀ (hB k₀)).elim⟩, fun _ ↦ hLim⟩

/-- The support lower set of a diagram `F : nerve Pᵒᵖ ⟶ spaces.{u}` on a partially ordered set
`P`: an element `p : P` lies in `posetSupportLowerSet F` iff the Kan complex at `posetOpVertex p`
is nonempty. -/
def posetSupportLowerSet {P : Type (u + 1)} [PartialOrder P]
    (F : nerve Pᵒᵖ ⟶ spaces.{u}) : LowerSet P where
  carrier := Set.ofPred fun p : P ↦
    Nonempty ((spaces.vertexEquiv (F.app (op ⦋0⦌) (posetOpVertex p))).obj _⦋0⦌)
  lower' {_ _} hab ha :=
    spaceNonempty_of_spaces_edge (posetRestrictionEdge F hab) ha

@[simp]
theorem mem_posetSupportLowerSet {P : Type (u + 1)} [PartialOrder P]
    (F : nerve Pᵒᵖ ⟶ spaces.{u}) (p : P) :
    p ∈ posetSupportLowerSet F ↔
      Nonempty ((spaces.vertexEquiv (F.app (op ⦋0⦌) (posetOpVertex p))).obj _⦋0⦌) :=
  Iff.rfl

private theorem nonempty_kanComplex_iff_isHomotopyTruncated_neg_two {X : SSet.{u + 1}}
    [X.KanComplex] (hX : IsHomotopyTruncated (-1) X) :
    Nonempty (X _⦋0⦌) ↔ IsHomotopyTruncated (-2) X := by
  rw [isHomotopyTruncated_neg_one_iff] at hX
  constructor
  · rintro ⟨x⟩
    rcases hX with ⟨⟨hi⟩⟩ | h
    · exact ((hi.to ((CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj PEmpty)).app
        (op ⦋0⦌) x).elim
    · exact isHomotopyTruncated_neg_two_iff.2 h
  · intro h2
    have hContr := isHomotopyTruncated_neg_two_iff.1 h2
    obtain ⟨s, _, _⟩ := hContr
    exact ⟨s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)⟩

private theorem nonempty_spaces_iff_isTruncatedObject_neg_two {y : spaces.{u} _⦋0⦌}
    (hy : IsTruncatedObject (-1) y) :
    Nonempty ((spaces.vertexEquiv y).obj _⦋0⦌) ↔ IsTruncatedObject (-2) y :=
  ⟨fun hne ↦ (isTruncatedObject_neg_two_iff_isFinal y).2
      (isFinal_of_isTruncatedObject_neg_one hy hne),
    fun h2 ↦ nonempty_vertex_of_isFinal_spaces ((isTruncatedObject_neg_two_iff_isFinal y).1 h2)⟩

/-- Under `framePresheafIso U`, for any diagram `F : nerve (ULift.{u + 1, u} U)ᵒᵖ ⟶ spaces.{u}`
with `(-1)`-truncated space values, membership of `ULift.up u` in `posetSupportLowerSet F`
coincides with membership of `HomotopyCategory.mk (nerveEquiv.symm u)` in
`presheaves.supportSieve`. -/
theorem mem_posetSupportLowerSet_iff_supportSieve (U : Type u) [PartialOrder U]
    (F : nerve (ULift.{u + 1, u} U)ᵒᵖ ⟶ spaces.{u})
    (hF : ∀ p : ULift.{u + 1, u} U, IsTruncatedObject (-1) (F.app (op ⦋0⦌) (posetOpVertex p)))
    (u : U) :
    ULift.up u ∈ posetSupportLowerSet F ↔
      (presheaves.supportSieve
        ((framePresheafIso U).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F))).obj
          (HomotopyCategory.mk (nerveEquiv.symm u)) := by
  let a : (nerve U) _⦋0⦌ := nerveEquiv.symm u
  let G : (presheaves (nerve U)) _⦋0⦌ :=
    (framePresheafIso U).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F)
  let : ((ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hG_tr : IsTruncatedObject (-1) G :=
    (isTruncatedObject_iff_of_categoricalEquivalence
      (categoricalEquivalences.of_isIso (framePresheafIso U).hom) _).2
      ((isTruncatedObject_framePresheaf_iff U F).2 hF)
  let R := HigherToposTheory.rightMappingSpace (printedYonedaVertex a) G
  let R' := LeanFormalizations.Quasicategories.rightMappingSpace (printedYonedaVertex a) G
  let : R'.KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have hRIso : R ≅ R' := HigherToposTheory.rightMappingSpaceIso (printedYonedaVertex a) G
  have hR'_tr1 : IsHomotopyTruncated (-1) R' :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso hRIso.hom) (-1)).1
      (hG_tr (printedYonedaVertex a))
  have hR_tr2_iff : IsHomotopyTruncated (-2) R ↔ IsHomotopyTruncated (-2) R' :=
    isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso hRIso.hom) (-2)
  have hEdgeIff : Nonempty ((presheaves (nerve U)).Edge (printedYonedaVertex a) G) ↔
      Nonempty (R' _⦋0⦌) := by
    let eqv := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv
      (printedYonedaVertex a) G
    exact ⟨fun ⟨e⟩ ↦ ⟨eqv.symm e⟩, fun ⟨r⟩ ↦ ⟨eqv r⟩⟩
  rw [mem_posetSupportLowerSet,
    nonempty_spaces_iff_isTruncatedObject_neg_two (hF (ULift.up u)),
    ← evalAtVertex_framePresheafIso_hom U F u,
    ← isHomotopyTruncated_rightMappingSpace_printedYonedaVertex_iff a G (-2),
    hR_tr2_iff,
    ← nonempty_kanComplex_iff_isHomotopyTruncated_neg_two hR'_tr1,
    ← hEdgeIff, ← presheaves.nonempty_kanValue_iff_nonempty_edge,
    ← presheaves.supportSieve_obj_mk]

/-- **Exact support-join criterion for subterminal lattice sheaves**: for any complete lattice `P`
and any diagram `F : nerve Pᵒᵖ ⟶ spaces.{u}` with `(-1)`-truncated space values, `F` satisfies
`latticeSheafObjects P spaces.{u}` if and only if for every lower set `T : LowerSet P`,
`lowerSetSup P T ∈ posetSupportLowerSet F ↔ ∀ t ∈ T, t ∈ posetSupportLowerSet F`. -/
theorem latticeSheafObjects_subterminal_iff_forall_lowerSet
    {P : Type (u + 1)} [CompleteLattice P] (F : nerve Pᵒᵖ ⟶ spaces.{u})
    (hF : ∀ p : P, IsTruncatedObject (-1) (F.app (op ⦋0⦌) (posetOpVertex p))) :
    latticeSheafObjects P spaces.{u}
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)) ↔
      ∀ T : LowerSet P,
        lowerSetSup P T ∈ posetSupportLowerSet F ↔ ∀ t ∈ T, t ∈ posetSupportLowerSet F := by
  refine (coneLimitObjects_mk (fun S : LowerSet P ↦ posetCone (· ∈ S) (lowerSetSup P S)) F).trans ?_
  refine forall_congr' fun T ↦ ?_
  let K := nerve (posetSubBelow (· ∈ T) (lowerSetSup P T))ᵒᵖ
  let q : simplicialLeftCone K ⟶ spaces.{u} :=
    posetCone (· ∈ T) (lowerSetSup P T) ≫ F
  have hApexEq : (simplicialJoinInl (Δ[0] : SSet.{u + 1}) K ≫ q).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) =
      F.app (op ⦋0⦌) (posetOpVertex (lowerSetSup P T)) := by
    change ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) K ≫
      posetCone (· ∈ T) (lowerSetSup P T)) ≫ F).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [posetCone_inl]
    rfl
  have hBaseEq (k : K _⦋0⦌) :
      (simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k =
        F.app (op ⦋0⦌) (posetOpVertex (nerveEquiv k).unop.1) := by
    change ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) K ≫
      posetCone (· ∈ T) (lowerSetSup P T)) ≫ F).app (op ⦋0⦌) k = _
    rw [posetCone_inr]
    exact congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hLim := isLimitDiagram_spaces_of_subterminalValues_iff q
    (hApexEq ▸ hF (lowerSetSup P T)) (fun k ↦ hBaseEq k ▸ hF (nerveEquiv k).unop.1)
  refine hLim.trans ?_
  rw [hApexEq, ← mem_posetSupportLowerSet]
  refine iff_congr Iff.rfl ⟨fun hAll t ht ↦ ?_, fun hAll k ↦ ?_⟩
  · have htSup : t ≤ lowerSetSup P T := le_sSup ht
    let k : K _⦋0⦌ := posetOpVertex (⟨t, htSup, ht⟩ : posetSubBelow (· ∈ T) (lowerSetSup P T))
    have hk := hAll k
    rwa [hBaseEq] at hk
  · rw [hBaseEq]
    exact hAll (nerveEquiv k).unop.1 (nerveEquiv k).unop.2.2

/-- A subterminal diagram `F : nerve Pᵒᵖ ⟶ spaces.{u}` on a complete lattice `P` is a lattice
sheaf if and only if its support lower set equals `principalLowerSet P (lowerSetSup P D)`. -/
theorem latticeSheafObjects_subterminal_iff_eq_principalLowerSet_sup
    {P : Type (u + 1)} [CompleteLattice P] (F : nerve Pᵒᵖ ⟶ spaces.{u})
    (hF : ∀ p : P, IsTruncatedObject (-1) (F.app (op ⦋0⦌) (posetOpVertex p))) :
    latticeSheafObjects P spaces.{u}
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)) ↔
      posetSupportLowerSet F = principalLowerSet P (lowerSetSup P (posetSupportLowerSet F)) := by
  rw [latticeSheafObjects_subterminal_iff_forall_lowerSet F hF]
  let D := posetSupportLowerSet F
  constructor
  · intro h
    have hSupMem : lowerSetSup P D ∈ D := (h D).2 fun _ ht ↦ ht
    ext p
    exact ⟨fun hp ↦ le_sSup hp, fun hp ↦ D.lower hp hSupMem⟩
  · intro hEq T
    have hMem (p : P) : p ∈ D ↔ p ≤ lowerSetSup P D := SetLike.ext_iff.1 hEq p
    rw [hMem (lowerSetSup P T)]
    change sSup (T : Set P) ≤ lowerSetSup P D ↔ _
    rw [sSup_le_iff]
    exact forall₂_congr fun t _ ↦ (hMem t).symm

/-- A subterminal diagram `F : nerve Pᵒᵖ ⟶ spaces.{u}` on a complete lattice `P` is a lattice
sheaf if and only if its support lower set `posetSupportLowerSet F` is principal. -/
theorem latticeSheafObjects_subterminal_iff_isPrincipalLowerSet
    {P : Type (u + 1)} [CompleteLattice P] (F : nerve Pᵒᵖ ⟶ spaces.{u})
    (hF : ∀ p : P, IsTruncatedObject (-1) (F.app (op ⦋0⦌) (posetOpVertex p))) :
    latticeSheafObjects P spaces.{u}
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)) ↔
      IsPrincipalLowerSet (posetSupportLowerSet F) := by
  rw [latticeSheafObjects_subterminal_iff_eq_principalLowerSet_sup F hF]
  refine ⟨fun h ↦ ⟨lowerSetSup P (posetSupportLowerSet F), h.symm⟩, ?_⟩
  rintro ⟨a, ha⟩
  rw [← ha, lowerSetSup_principalLowerSet]

/-- Every subterminal lattice sheaf on a complete lattice `P` contains `⊥` in its support lower set
(from the empty-base covering cone `T = ⊥`). -/
theorem bot_mem_posetSupportLowerSet_of_latticeSheafObjects
    {P : Type (u + 1)} [CompleteLattice P] (F : nerve Pᵒᵖ ⟶ spaces.{u})
    (hTr : ∀ p : P, IsTruncatedObject (-1) (F.app (op ⦋0⦌) (posetOpVertex p)))
    (hShv : latticeSheafObjects P spaces.{u}
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F))) :
    (⊥ : P) ∈ posetSupportLowerSet F := by
  have hBot := ((latticeSheafObjects_subterminal_iff_forall_lowerSet F hTr).1 hShv
    (⊥ : LowerSet P)).2 (fun _ ht ↦ False.elim ht)
  have hSup : lowerSetSup P (⊥ : LowerSet P) = ⊥ := sSup_empty
  rwa [hSup] at hBot

/-- For every subterminal lattice sheaf `F` on a complete lattice `P`, the value
`F(posetOpVertex ⊥)` at the bottom element is final in `spaces.{u}`. -/
theorem isFinal_bot_of_latticeSheafObjects_subterminal
    {P : Type (u + 1)} [CompleteLattice P] (F : nerve Pᵒᵖ ⟶ spaces.{u})
    (hTr : ∀ p : P, IsTruncatedObject (-1) (F.app (op ⦋0⦌) (posetOpVertex p)))
    (hShv : latticeSheafObjects P spaces.{u}
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F))) :
    IsFinal spaces.{u} (F.app (op ⦋0⦌) (posetOpVertex (⊥ : P))) :=
  isFinal_of_isTruncatedObject_neg_one (hTr ⊥)
    (bot_mem_posetSupportLowerSet_of_latticeSheafObjects F hTr hShv)

/-! ### 3. Categorical equivalence `τ_{≤ -1}(FrameSheaves U) ⟶ nerve P` and Theorem 6.4.2.1 -/

private theorem hasSimplicialHomotopyInverse_of_comp_right' {A B C : SSet.{u + 1}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hg : HasSimplicialHomotopyInverse g) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse f := by
  have : IsIso (toKanHomotopyCategory.map g) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan g).2 hg
  have : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map g) := by
    rw [← CategoryTheory.Functor.map_comp]
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hfg
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
    (IsIso.of_isIso_comp_right (toKanHomotopyCategory.map f) (toKanHomotopyCategory.map g))

private theorem nerveSieveSupportOrderIso_mk_symm (U : Type u) [PartialOrder U] (u : U) :
    nerveSieveSupportOrderIso U (HomotopyCategory.mk (nerveEquiv.symm u)) = u := by
  change (nerveAdjunction.counit.app (Cat.of U)).toFunctor.obj
    (HomotopyCategory.mk (ComposableArrows.mk₀ u : (nerve U) _⦋0⦌)) = u
  have h := congrArg nerveEquiv (ConcreteCategory.congr_hom
    (NatTrans.congr_app (nerveAdjunction.right_triangle_components (Cat.of U)) (op ⦋0⦌))
    (ComposableArrows.mk₀ u : (nerve U) _⦋0⦌))
  change (nerveAdjunction.counit.app (Cat.of U)).toFunctor.obj
    (nerveEquiv ((nerveAdjunction.unit.app (nerve U)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ u : (nerve U) _⦋0⦌))) = u at h
  exact (congrArg (nerveAdjunction.counit.app (Cat.of U)).toFunctor.obj
    (nerveAdjunction_unit_vertex (C := nerve U) (ComposableArrows.mk₀ u))).symm.trans h

private theorem nerveSieveSupportOrderIso_symm_eq_mk (U : Type u) [PartialOrder U] (u : U) :
    (nerveSieveSupportOrderIso U).symm u = HomotopyCategory.mk (nerveEquiv.symm u) :=
  (nerveSieveSupportOrderIso U).injective
    (((nerveSieveSupportOrderIso U).apply_symm_apply u).trans
      (nerveSieveSupportOrderIso_mk_symm U u).symm)

/-- Full-subcategory inclusion of `(-1)`-truncated frame sheaves into
`SubterminalPresheaves (nerve U)` induced by `framePresheafIso U`. -/
def subterminalFrameSheafInclusion (U : Type u) [Order.Frame U] :
    (truncatedObjects (-1) (FrameSheaves U)).toSSet ⟶
      (SubterminalPresheaves (nerve U)).toSSet := by
  let B := (ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u}
  let Q : ObjectProperty B.HomotopyCategory :=
    latticeSheafObjects (ULift.{u + 1, u} U) spaces.{u}
  let : B.Quasicategory := functorSimplicialSet_quasicategory _ _
  exact Subcomplex.lift
    ((truncatedObjects (-1) (FrameSheaves U)).ι ≫ (fullSubcategory B Q).ι ≫
      (framePresheafIso U).hom)
    (range_le_fullSubcategory_of_vertices _ _ fun s ↦ by
      have hs : IsTruncatedObject (-1) s.val.val :=
        (isTruncatedObject_frameSheaves_iff U s.val).1 (isTruncatedObject_val s)
      exact (isTruncatedObject_iff_of_categoricalEquivalence
        (categoricalEquivalences.of_isIso (framePresheafIso U).hom) s.val.val).2 hs)

@[reassoc (attr := simp)]
theorem subterminalFrameSheafInclusion_ι (U : Type u) [Order.Frame U] :
    subterminalFrameSheafInclusion U ≫ (SubterminalPresheaves (nerve U)).ι =
      (truncatedObjects (-1) (FrameSheaves U)).ι ≫
        (fullSubcategory ((ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u})
          (latticeSheafObjects (ULift.{u + 1, u} U) spaces.{u})).ι ≫
        (framePresheafIso U).hom :=
  Subcomplex.lift_ι _ _

/-- `subterminalFrameSheafInclusion U` is fully faithful. -/
theorem isFullyFaithful_subterminalFrameSheafInclusion (U : Type u) [Order.Frame U] :
    SimplicialMap.IsFullyFaithful (subterminalFrameSheafInclusion U) := by
  let B := (ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u}
  let Q : ObjectProperty B.HomotopyCategory :=
    latticeSheafObjects (ULift.{u + 1, u} U) spaces.{u}
  let : B.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (FrameSheaves U).Quasicategory := fullSubcategory_quasicategory _
  let iSub := subterminalFrameSheafInclusion U
  have hIsoFF : SimplicialMap.IsFullyFaithful (framePresheafIso U).hom :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (framePresheafIso U).hom)).1
  have hComp : SimplicialMap.IsFullyFaithful
      (iSub ≫ (SubterminalPresheaves (nerve U)).ι) := by
    rw [subterminalFrameSheafInclusion_ι]
    exact (isFullyFaithful_fullSubcategory_ι _).comp
      ((isFullyFaithful_fullSubcategory_ι _).comp hIsoFF)
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
  intro x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      (iSub.app (op ⦋0⦌) x) (iSub.app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      ((SubterminalPresheaves (nerve U)).ι.app (op ⦋0⦌) (iSub.app (op ⦋0⦌) x))
      ((SubterminalPresheaves (nerve U)).ι.app (op ⦋0⦌) (iSub.app (op ⦋0⦌) y))).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have h1 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
    hComp x y
  have h2 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty (-1) (presheaves (nerve U))))
    (iSub.app (op ⦋0⦌) x) (iSub.app (op ⦋0⦌) y)
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at h1
  exact hasSimplicialHomotopyInverse_of_comp_right' h2 h1

/-- Canonical support functor `(truncatedObjects (-1) (FrameSheaves U)).toSSet ⟶
nerve (ULift.{u + 1, u} U)` taking each subterminal frame sheaf to the join of its support sieve. -/
def subterminalFrameSheafSupport (U : Type u) [Order.Frame U] :
    (truncatedObjects (-1) (FrameSheaves U)).toSSet ⟶ nerve (ULift.{u + 1, u} U) :=
  subterminalFrameSheafInclusion U ≫ (localeSieveReflection U).presheafReflector

private theorem lowerSet_eq_principalLocaleSieve_of_frameSheaf (U : Type u) [Order.Frame U]
    (F : nerve (ULift.{u + 1, u} U)ᵒᵖ ⟶ spaces.{u})
    (hTr : ∀ p : ULift.{u + 1, u} U,
      IsTruncatedObject (-1) (F.app (op ⦋0⦌) (posetOpVertex p)))
    (hShv : latticeSheafObjects (ULift.{u + 1, u} U) spaces.{u}
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F))) :
    let G := (framePresheafIso U).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F)
    let L := InfinitySieve.lowerSetOrderIso (nerve U) (presheaves.supportSieve G)
    L = principalLocaleSieve U (localeSieveJoin U L) := by
  intro G L
  obtain ⟨⟨u₀⟩, hu₀⟩ :=
    (latticeSheafObjects_subterminal_iff_isPrincipalLowerSet F hTr).1 hShv
  have hL : L = principalLocaleSieve U u₀ := by
    ext x
    obtain ⟨u, rfl⟩ := (nerveSieveSupportOrderIso U).symm.surjective x
    change ((nerveSieveSupportOrderIso U).symm u ∈ L) ↔
      nerveSieveSupportOrderIso U ((nerveSieveSupportOrderIso U).symm u) ≤ u₀
    rw [OrderIso.apply_symm_apply]
    change (presheaves.supportSieve G).obj ((nerveSieveSupportOrderIso U).symm u) ↔ _
    rw [nerveSieveSupportOrderIso_symm_eq_mk,
      ← mem_posetSupportLowerSet_iff_supportSieve U F hTr u, ← hu₀]
    rfl
  have hJoin : localeSieveJoin U (principalLocaleSieve U u₀) = u₀ :=
    (localeSieveReflection U).counit u₀
  rw [hL, hJoin]

/-- Composing `subterminalFrameSheafSupport U` with the principal-sieve inclusion equals
`subterminalFrameSheafInclusion U ≫ presheaves.subterminalSupportMap (nerve U)`. -/
theorem subterminalFrameSheafSupport_comp_principalInclusion (U : Type u) [Order.Frame U] :
    subterminalFrameSheafSupport U ≫
      nerveMap (localeSieveReflection U).liftedInclusion.monotone.functor =
      subterminalFrameSheafInclusion U ≫ presheaves.subterminalSupportMap (nerve U) := by
  let B := (ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u}
  let : B.Quasicategory := functorSimplicialSet_quasicategory _ _
  apply nerve_poset_hom_ext
  intro s
  obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv _ _).surjective s.val.val
  have hTrB : IsTruncatedObject (-1) (functionSpaceVertexEquiv _ _ F) := by
    rw [hF]
    exact (isTruncatedObject_frameSheaves_iff U s.val).1 (isTruncatedObject_val s)
  have hTrPt := (isTruncatedObject_framePresheaf_iff U F).1 hTrB
  have hShv : latticeSheafObjects (ULift.{u + 1, u} U) spaces.{u}
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)) := by
    have hs := (mem_fullSubcategory_obj_zero _ _).1 s.val.property
    rwa [← hF] at hs
  have hPrin := lowerSet_eq_principalLocaleSieve_of_frameSheaf U F hTrPt hShv
  let G := (subterminalFrameSheafInclusion U).app (op ⦋0⦌) s
  have hGval : G.val =
      (framePresheafIso U).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F) := by
    change ((subterminalFrameSheafInclusion U ≫ (SubterminalPresheaves (nerve U)).ι).app (op ⦋0⦌) s) = _
    rw [subterminalFrameSheafInclusion_ι]
    change (framePresheafIso U).hom.app (op ⦋0⦌) s.val.val = _
    rw [hF]
  apply nerveEquiv.injective
  have hRhs := presheaves.subterminalSupportMap_vertex (nerve U) G
  dsimp [posetNerveEval] at hRhs
  change (localeSieveReflection U).liftedInclusion
    ((localeSieveReflection U).liftedReflect
      (SieveReflection.liftedSieveOrderIso (nerve U)
        (nerveEquiv ((presheaves.subterminalSupportMap (nerve U)).app (op ⦋0⦌) G)))) =
    nerveEquiv ((presheaves.subterminalSupportMap (nerve U)).app (op ⦋0⦌) G)
  rw [hRhs, hGval]
  apply ULift.ext
  change (InfinitySieve.lowerSetOrderIso (nerve U)).symm
      (principalLocaleSieve U (localeSieveJoin U
        (InfinitySieve.lowerSetOrderIso (nerve U) (presheaves.supportSieve _)))) = _
  rw [← hPrin, OrderIso.symm_apply_apply]

private def toInfinitySieve (U : Type u) [PartialOrder U]
    (L : LowerSet (ULift.{u + 1, u} U)) : InfinitySieve (nerve U) where
  obj x := ULift.up (nerveSieveSupportOrderIso U x) ∈ L
  closed {x y} f hy :=
    L.lower ((nerveSieveSupportOrderIso U).monotone
      (⟨f⟩ : (show SieveSupport (nerve U) from x) ≤ (show SieveSupport (nerve U) from y))) hy

/-- Canonical `(-1)`-truncated space-valued presheaf on `nerve (ULift.{u + 1, u} U)ᵒᵖ` with support
lower set `L`, obtained by transporting `presheaves.ofSieve` across `frameSourceIso U`. -/
def lowerSetFramePresheaf (U : Type u) [PartialOrder U]
    (L : LowerSet (ULift.{u + 1, u} U)) :
    nerve (ULift.{u + 1, u} U)ᵒᵖ ⟶ spaces.{u} :=
  (frameSourceIso U).hom ≫
    (functionSpaceVertexEquiv _ _).symm (presheaves.ofSieve (toInfinitySieve U L))

private theorem framePresheafIso_hom_lowerSetFramePresheaf (U : Type u) [PartialOrder U]
    (L : LowerSet (ULift.{u + 1, u} U)) :
    (framePresheafIso U).hom.app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ (lowerSetFramePresheaf U L)) =
      presheaves.ofSieve (toInfinitySieve U L) :=
  (framePresheafIso_hom_functionSpaceVertexEquiv U _).trans
    ((congrArg (functionSpaceVertexEquiv _ _) (Iso.inv_hom_id_assoc (frameSourceIso U) _)).trans
      ((functionSpaceVertexEquiv _ _).apply_symm_apply _))

/-- Every value of `lowerSetFramePresheaf U L` is `(-1)`-truncated in `spaces.{u}`. -/
theorem isTruncatedObject_lowerSetFramePresheaf_app (U : Type u) [PartialOrder U]
    (L : LowerSet (ULift.{u + 1, u} U)) (p : ULift.{u + 1, u} U) :
    IsTruncatedObject (-1) ((lowerSetFramePresheaf U L).app (op ⦋0⦌) (posetOpVertex p)) := by
  let : ((ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hG : IsTruncatedObject (-1)
      ((framePresheafIso U).hom.app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ _ (lowerSetFramePresheaf U L))) := by
    rw [framePresheafIso_hom_lowerSetFramePresheaf]
    exact presheaves.ofSieve_isTruncatedObject _
  have hF : IsTruncatedObject (-1) (functionSpaceVertexEquiv _ _ (lowerSetFramePresheaf U L)) :=
    (isTruncatedObject_iff_of_categoricalEquivalence
      (categoricalEquivalences.of_isIso (framePresheafIso U).hom) _).1 hG
  exact (isTruncatedObject_framePresheaf_iff U _).1 hF p

/-- The support lower set of `lowerSetFramePresheaf U L` is `L`. -/
@[simp]
theorem posetSupportLowerSet_lowerSetFramePresheaf (U : Type u) [PartialOrder U]
    (L : LowerSet (ULift.{u + 1, u} U)) :
    posetSupportLowerSet (lowerSetFramePresheaf U L) = L := by
  apply SetLike.ext
  rintro ⟨u⟩
  rw [mem_posetSupportLowerSet_iff_supportSieve U _
      (isTruncatedObject_lowerSetFramePresheaf_app U L) u,
    framePresheafIso_hom_lowerSetFramePresheaf, presheaves.supportSieve_ofSieve]
  change ULift.up (nerveSieveSupportOrderIso U (HomotopyCategory.mk (nerveEquiv.symm u))) ∈ L ↔
    ULift.up u ∈ L
  rw [nerveSieveSupportOrderIso_mk_symm]

/-- `lowerSetFramePresheaf U L` satisfies `latticeSheafObjects` if and only if `L` is principal. -/
@[simp]
theorem latticeSheafObjects_lowerSetFramePresheaf_iff (U : Type u) [CompleteLattice U]
    (L : LowerSet (ULift.{u + 1, u} U)) :
    latticeSheafObjects (ULift.{u + 1, u} U) spaces.{u}
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (lowerSetFramePresheaf U L))) ↔
      IsPrincipalLowerSet L := by
  rw [latticeSheafObjects_subterminal_iff_isPrincipalLowerSet _
    (isTruncatedObject_lowerSetFramePresheaf_app U L), posetSupportLowerSet_lowerSetFramePresheaf]

private theorem nerveEquiv_subterminalFrameSheafSupport_app (U : Type u) [Order.Frame U]
    (s : ((truncatedObjects (-1) (FrameSheaves U)).toSSet) _⦋0⦌) :
    nerveEquiv ((subterminalFrameSheafSupport U).app (op ⦋0⦌) s) =
      ULift.up (localeSieveJoin U (InfinitySieve.lowerSetOrderIso (nerve U)
        (presheaves.supportSieve (((subterminalFrameSheafInclusion U).app (op ⦋0⦌) s).val)))) := by
  let G := (subterminalFrameSheafInclusion U).app (op ⦋0⦌) s
  have hSupp := presheaves.subterminalSupportMap_vertex (nerve U) G
  dsimp [posetNerveEval] at hSupp
  change (localeSieveReflection U).liftedReflect
    (SieveReflection.liftedSieveOrderIso (nerve U)
      (nerveEquiv ((presheaves.subterminalSupportMap (nerve U)).app (op ⦋0⦌) G))) = _
  rw [hSupp]
  rfl

/-- The canonical subterminal frame sheaf on `U` associated to the principal lower set `↓p`. -/
def principalSubterminalFrameSheaf (U : Type u) [Order.Frame U] (p : ULift.{u + 1, u} U) :
    ((truncatedObjects (-1) (FrameSheaves U)).toSSet) _⦋0⦌ := by
  let B := (ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u}
  let : B.Quasicategory := functorSimplicialSet_quasicategory _ _
  let F := lowerSetFramePresheaf U (principalLowerSet (ULift.{u + 1, u} U) p)
  have hShv : latticeSheafObjects (ULift.{u + 1, u} U) spaces.{u}
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)) :=
    (latticeSheafObjects_lowerSetFramePresheaf_iff U _).2 ⟨p, rfl⟩
  let y₀ : (FrameSheaves U) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ _ F, (mem_fullSubcategory_obj_zero _ _).2 hShv⟩
  have hy₀ : IsTruncatedObject (-1) y₀ :=
    (isTruncatedObject_frameSheaves_iff U y₀).2
      ((isTruncatedObject_framePresheaf_iff U F).2
        (isTruncatedObject_lowerSetFramePresheaf_app U _))
  exact ⟨y₀, (mem_fullSubcategory_obj_zero _ _).2 hy₀⟩

private theorem subterminalFrameSheafInclusion_principalSubterminalFrameSheaf_val
    (U : Type u) [Order.Frame U] (p : ULift.{u + 1, u} U) :
    (((subterminalFrameSheafInclusion U).app (op ⦋0⦌)
      (principalSubterminalFrameSheaf U p)).val) =
      presheaves.ofSieve (toInfinitySieve U (principalLowerSet (ULift.{u + 1, u} U) p)) := by
  change ((subterminalFrameSheafInclusion U ≫
    (SubterminalPresheaves (nerve U)).ι).app (op ⦋0⦌) (principalSubterminalFrameSheaf U p)) = _
  rw [subterminalFrameSheafInclusion_ι]
  exact framePresheafIso_hom_lowerSetFramePresheaf U (principalLowerSet (ULift.{u + 1, u} U) p)

/-- `subterminalFrameSheafSupport U` sends `principalSubterminalFrameSheaf U p` to
`nerveVertex p`. -/
@[simp]
theorem subterminalFrameSheafSupport_principalSubterminalFrameSheaf
    (U : Type u) [Order.Frame U] (p : ULift.{u + 1, u} U) :
    (subterminalFrameSheafSupport U).app (op ⦋0⦌) (principalSubterminalFrameSheaf U p) =
      nerveVertex p := by
  apply nerveEquiv.injective
  rw [nerveEquiv_subterminalFrameSheafSupport_app,
    subterminalFrameSheafInclusion_principalSubterminalFrameSheaf_val,
    presheaves.supportSieve_ofSieve]
  have hSieve : InfinitySieve.lowerSetOrderIso (nerve U)
      (toInfinitySieve U (principalLowerSet (ULift.{u + 1, u} U) p)) =
      principalLocaleSieve U p.down :=
    SetLike.ext fun _ ↦ Iff.rfl
  apply ULift.ext
  change localeSieveJoin U
    (InfinitySieve.lowerSetOrderIso (nerve U)
      (toInfinitySieve U (principalLowerSet (ULift.{u + 1, u} U) p))) = p.down
  rw [hSieve]
  exact (localeSieveReflection U).counit p.down

private theorem subterminalFrameSheafSupport_surjective (U : Type u) [Order.Frame U] :
    Function.Surjective ((subterminalFrameSheafSupport U).app (op ⦋0⦌)) := by
  intro y
  refine ⟨principalSubterminalFrameSheaf U (nerveEquiv y), ?_⟩
  rw [subterminalFrameSheafSupport_principalSubterminalFrameSheaf]
  exact ComposableArrows.ext₀ rfl

/-- `subterminalFrameSheafSupport U` is a categorical equivalence between the `(-1)`-truncated
objects of the frame-sheaf `∞`-topos `FrameSheaves U` and `nerve (ULift.{u + 1, u} U)`. -/
theorem categoricalEquivalences_subterminalFrameSheafSupport (U : Type u) [Order.Frame U] :
    categoricalEquivalences (subterminalFrameSheafSupport U) := by
  let B := (ihom (nerve (ULift.{u + 1, u} U)ᵒᵖ)).obj spaces.{u}
  let : B.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (FrameSheaves U).Quasicategory := fullSubcategory_quasicategory _
  let f := subterminalFrameSheafSupport U
  let incl := (localeSieveReflection U).liftedInclusion
  let e := nerveMap incl.monotone.functor
  have hff_incl : incl.monotone.functor.FullyFaithful :=
    { preimage := fun {x y} g ↦ homOfLE (by
        have hb : incl x ≤ incl y := leOfHom g
        have hLow : principalLocaleSieve U x.down ≤ principalLocaleSieve U y.down :=
          (InfinitySieve.lowerSetOrderIso (nerve U)).symm.map_rel_iff.1 hb
        rw [← localeSieveJoin_le_iff] at hLow
        have hCou : localeSieveJoin U (principalLocaleSieve U x.down) = x.down :=
          (localeSieveReflection U).counit x.down
        rwa [hCou] at hLow) }
  have hff_e : SimplicialMap.IsFullyFaithful e := isFullyFaithful_nerveMap hff_incl
  have hff_sup : SimplicialMap.IsFullyFaithful (presheaves.subterminalSupportMap (nerve U)) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (presheaves.subterminalSupportMap_categoricalEquivalence (nerve U)))).1
  have hff_f : SimplicialMap.IsFullyFaithful f := by
    have hComp := (isFullyFaithful_subterminalFrameSheafInclusion U).comp hff_sup
    rw [← subterminalFrameSheafSupport_comp_principalInclusion] at hComp
    apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
    intro x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (e.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) (e.app (op ⦋0⦌) (f.app (op ⦋0⦌) y))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have h1 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
      hComp x y
    have h2 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
      hff_e (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at h1
    exact hasSimplicialHomotopyInverse_of_comp_right' h2 h1
  apply (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse f).2
  refine ⟨⟨fun y ↦ ?_⟩,
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap f).1
      hff_f⟩
  obtain ⟨x, hx⟩ := subterminalFrameSheafSupport_surjective U (HomotopyCategory.objEquiv y)
  exact ⟨HomotopyCategory.mk x, ⟨eqToIso (HomotopyCategory.objEquiv.injective hx)⟩⟩

private theorem nonempty_nerve_edge_iff {P : Type (u + 1)} [PartialOrder P]
    (a b : (nerve P) _⦋0⦌) :
    Nonempty ((nerve P).Edge a b) ↔ nerveEquiv a ≤ nerveEquiv b := by
  constructor
  · rintro ⟨e⟩
    have h₀ : e.edge.obj 0 = nerveEquiv a := congrArg nerveEquiv e.src_eq
    have h₁ : e.edge.obj 1 = nerveEquiv b := congrArg nerveEquiv e.tgt_eq
    exact h₀ ▸ h₁ ▸ leOfHom (e.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  · intro h
    exact ⟨SSet.Edge.mk (ComposableArrows.mk₁ (homOfLE h))
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)⟩

/-- Two objects `x, y` of `(truncatedObjects (-1) (FrameSheaves U)).toSSet` are connected by an
edge if and only if the support of `x` is below the support of `y` under
`subterminalFrameSheafSupport U`. -/
theorem nonempty_edge_subterminalFrameSheaves_iff (U : Type u) [Order.Frame U]
    (x y : ((truncatedObjects (-1) (FrameSheaves U)).toSSet) _⦋0⦌) :
    Nonempty (((truncatedObjects (-1) (FrameSheaves U)).toSSet).Edge x y) ↔
      nerveEquiv ((subterminalFrameSheafSupport U).app (op ⦋0⦌) x) ≤
        nerveEquiv ((subterminalFrameSheafSupport U).app (op ⦋0⦌) y) := by
  let : (FrameSheaves U).Quasicategory := fullSubcategory_quasicategory _
  let f := subterminalFrameSheafSupport U
  rw [← nonempty_nerve_edge_iff]
  constructor
  · rintro ⟨e⟩
    exact ⟨e.map f⟩
  · rintro ⟨e'⟩
    have hff : SimplicialMap.IsFullyFaithful f :=
      ((SimplicialMap.isGeometricEquivalence_iff f).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f
          (categoricalEquivalences_subterminalFrameSheafSupport U))).1
    obtain ⟨g, _, _⟩ :=
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap f).1
        hff x y
    let r' := (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv
      (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).symm e'
    exact ⟨LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y
      (g.app (op ⦋0⦌) r')⟩

/-- Principal subterminal frame sheaves `principalSubterminalFrameSheaf U p` and
`principalSubterminalFrameSheaf U q` admit an edge between them if and only if `p ≤ q`. -/
@[simp]
theorem nonempty_edge_principalSubterminalFrameSheaf_iff (U : Type u) [Order.Frame U]
    (p q : ULift.{u + 1, u} U) :
    Nonempty (((truncatedObjects (-1) (FrameSheaves U)).toSSet).Edge
      (principalSubterminalFrameSheaf U p) (principalSubterminalFrameSheaf U q)) ↔ p ≤ q := by
  rw [nonempty_edge_subterminalFrameSheaves_iff,
    subterminalFrameSheafSupport_principalSubterminalFrameSheaf,
    subterminalFrameSheafSupport_principalSubterminalFrameSheaf]
  rfl

/-- **HTT Theorem 6.4.2.1, `(3) ⇒ (2)`**: every `0`-topos `X : SSet.{u + 1}` (`IsLiteralZeroTopos X`)
is categorically equivalent to `τ_{≤ -1} Y` for an `∞`-topos `Y : SSet.{u + 1}`
(`IsInfinityTopos.{u, u + 1} Y`), namely the frame-sheaf `∞`-topos `FrameSheaves U` on a `u`-small
frame `U` representing `X`. -/
theorem exists_infinityTopos_of_isLiteralZeroTopos {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsLiteralZeroTopos X) :
    ∃ (Y : SSet.{u + 1}) (_ : Y.Quasicategory), IsInfinityTopos.{u, u + 1} Y ∧
      ∃ e : X ⟶ (truncatedObjects (-1) Y).toSSet, categoricalEquivalences e := by
  obtain ⟨U, hPO, hLoc, e₀, he₀⟩ := isLiteralZeroTopos_iff_exists_locale.1 hX
  obtain ⟨F, hF⟩ := hLoc.exists_frame
  subst hF
  let _ : Order.Frame U := F
  let Y := FrameSheaves U
  let : Y.Quasicategory := fullSubcategory_quasicategory _
  have hf : categoricalEquivalences (subterminalFrameSheafSupport U) :=
    categoricalEquivalences_subterminalFrameSheafSupport U
  obtain ⟨g, hfg, hgf⟩ :=
    (categoricalEquivalences_iff_exists_inverse (subterminalFrameSheafSupport U)).1 hf
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨subterminalFrameSheafSupport U, hgf, hfg⟩
  refine ⟨Y, inferInstance, isInfinityTopos_frameSheaves U,
    e₀ ≫ (EndpointChain.posetNerveULiftIso U).hom ≫ g,
    categoricalEquivalences.comp_mem _ _ he₀
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hg)⟩

/-- Unconditional equivalence **(3) ↔ (2)** of HTT Theorem 6.4.2.1 (and rank-zero case of HTT
Theorem 6.4.1.5 `(2) ↔ (3)`): a quasicategory `X : SSet.{u + 1}` is a `0`-topos
(`IsLiteralZeroTopos X`) if and only if `X` is categorically equivalent to `τ_{≤ -1} Y` for some
`∞`-topos `Y : SSet.{u + 1}`. -/
theorem isLiteralZeroTopos_iff_exists_infinityTopos {X : SSet.{u + 1}} [X.Quasicategory] :
    IsLiteralZeroTopos X ↔
      ∃ (Y : SSet.{u + 1}) (_ : Y.Quasicategory), IsInfinityTopos.{u, u + 1} Y ∧
        ∃ e : X ⟶ (truncatedObjects (-1) Y).toSSet, categoricalEquivalences e :=
  ⟨exists_infinityTopos_of_isLiteralZeroTopos, isLiteralZeroTopos_of_exists_infinityTopos⟩

/-- **HTT Theorem 6.4.2.1 (unconditional)** ([April 9, 2017, printed p. 642 / PDF p. 660](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=660)):
for any presentable `0`-category `X : SSet.{u + 1}`, the following four conditions are equivalent
with no additional sheafification hypothesis:
1. There exists a small `0`-category `C` admitting finite limits, a Grothendieck topology `J` on
   `C`, and a categorical equivalence `X ⟶ Shv_{≤ -1}(C, J)`.
2. There exists an `∞`-topos `Y` and a categorical equivalence `X ⟶ τ_{≤ -1} Y`.
3. `X` is a `0`-topos (`IsLiteralZeroTopos X`).
4. Small colimits in `X` are universal (`HasSmallUniversalColimits.{u + 1, u} X`). -/
theorem zeroTopos_theorem_6421_unconditional_tfae {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X) (h0 : IsNCategory 0 X) :
    List.TFAE
      [ ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory 0 C ∧
          AdmitsFiniteColimits C.op ∧
          ∃ (J : InfinityGrothendieckTopology C)
            (e : X ⟶ (subterminalGrothendieckSheaves J).toSSet),
            categoricalEquivalences e,
        ∃ (Y : SSet.{u + 1}) (_ : Y.Quasicategory), IsInfinityTopos.{u, u + 1} Y ∧
          ∃ e : X ⟶ (truncatedObjects (-1) Y).toSSet, categoricalEquivalences e,
        IsLiteralZeroTopos X,
        HasSmallUniversalColimits.{u + 1, u} X ] := by
  tfae_have 1 → 3 := isLiteralZeroTopos_of_exists_subterminalGrothendieckSheaves
  tfae_have 3 → 1 := exists_subterminalGrothendieckSheaves_of_isLiteralZeroTopos
  tfae_have 2 → 3 := isLiteralZeroTopos_of_exists_infinityTopos
  tfae_have 3 → 2 := exists_infinityTopos_of_isLiteralZeroTopos
  tfae_have 3 ↔ 4 :=
    (hasSmallUniversalColimits_iff_isLiteralZeroTopos_of_presentable_zeroCat h0 hPres).symm
  tfae_finish

end

end HigherToposTheory
