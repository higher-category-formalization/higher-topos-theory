module

import HigherToposTheory.Chapter6.RepresentableToposSheaves
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter7.InfinityToposPoints
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanCube
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowKanSquare
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowPresentation
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowPushout

/-!
# Examples for representable sheaves on `LTop^op` and universal colimit legs

Concrete positive and negative/boundary witnesses for
`HigherToposTheory.Chapter6.RepresentableToposSheaves` (HTT Example 6.3.5.20 & Remark 6.3.5.24):

1. **Positive witness (HTT Example 6.3.5.20, terminal site & `spaces`)**:
   - On `L = Δ[0]` (modeling a single topos, such as `S`), the representable presheaf `e_pt` is a
     representable sheaf (`ToposSliceSite.IsRepresentableSheaf`), with a canonical vertex in
     `sheafSubcomplex`.
   - On the concrete ∞-topos `spaces.{0}` (`isInfinityTopos_spaces`), `inverseImageCoreId` gives
     the canonical identity vertex in `inverseImageCore spaces.{0} spaces.{0}`, and precomposition
     with the identity equivalence induces a categorical equivalence on `inverseImageCore`.
2. **Positive witness (HTT Example 6.3.5.20, nontrivial 2-object site `Δ[1]`)**:
   - On `L = Δ[1]` with the identity slice functor `Δ[1]↑.op ⟶ Δ[1]↑.op`, both `e_0` and `e_1`
     are representable sheaves whose values at their representing objects are nonempty.
3. **Negative witness (HTT Example 6.3.5.20, non-representable sheaf)**:
   - On `L = Δ[0]`, the constant empty-space functor `const ∅ : Δ[0]↑ ⟶ spaces.{0}` is a sheaf on
     the empty-index site, yet is **not representable** (`¬ IsRepresentableSheaf`), because
     `e_pt(pt)` is nonempty (`nonempty_corepresentableFunctor_self`) while `∅` has no vertices.
4. **Positive witness (HTT Remark 6.3.5.24, unconditional pushout of universal morphisms)**:
   - In `E = Fun(Δ¹, spaces.{0})` with the identity base-change transformation `θ`, a concrete
     non-monomorphic pushout cube `kanCubeNerve F hF` (collapsing `coherentIso ⟶ Δ[0]` horizontally
     with identity vertical maps) has universal transition edges on `Λ[2, 0]`; hence by
     `isUniversalAt_colimitLeg_horn20_spaces`, every colimit leg `colimitLeg p v` is unconditionally
     universal.
5. **Negative/boundary witness (HTT Remark 6.3.5.24, non-universal transition breaks leg)**:
   - In `E = Fun(Δ¹, spaces.{0})` with the same `θ`, the pushout cube with top pushout
     `∅ ← ∅ → Δ[0]` (pushout `Δ[0]`) over bottom pushout `Δ[0] ← Δ[0] → Δ[0]` (pushout `Δ[0]`)
     satisfies both colimit-diagram hypotheses and has a universal north edge, yet its west
     transition edge (`∅ → Δ[0]` over `Δ[0] → Δ[0]`) fails universality, and the resulting
     colimit leg at vertex `1 ∈ Λ[2, 0]` (`∅ → Δ[0]` over `Δ[0] → Δ[0]`) is **not universal**.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Opposite SSet HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.RepresentableToposSheaves
open OriginalArrowSquare RelativeNerve
open LeanFormalizations.Quasicategories (arrowEndpoint kanComplex_standardPoint
  toKanHomotopyCategory isIso_toKanHomotopyCategory_map_iff_of_kan)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.RepresentableToposSheaves

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance : (SSet.coherentIso.{0}).KanComplex := coherentIso_kanComplex
local instance : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
local instance : (discreteKan PEmpty.{1}).obj.KanComplex := (discreteKan PEmpty.{1}).property

/-! ### Example 1: Positive witness for HTT Example 6.3.5.20 (`L = Δ[0]` and `spaces.{0}`) -/

private def pointSite : ToposSliceSite.{0, 0} where
  ambient := (Δ[0] : SSet.{0})
  quasicategory := inferInstance
  Index := PUnit
  topos _ := ((SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0})).op
  sliceFunctor _ := 𝟙 _

private theorem pointSite_sliceColimitPreservation : pointSite.SliceColimitPreservation.{0} := by
  intro _ K _ q hq
  exact (congrArg IsColimitDiagram (Category.comp_id q)).mpr hq

/-- Positive witness: on `Δ[0]`, `e_pt` is a representable sheaf and defines a vertex of
`pointSite.sheafSubcomplex`, and `spaces.{0}` carries its canonical identity vertex in
`inverseImageCore`. -/
example :
    let pt : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    pointSite.IsSheaf.{0} (corepresentableFunctor (Δ[0] : SSet.{0}) pt) ∧
      pointSite.IsRepresentableSheaf.{0} (corepresentableFunctor (Δ[0] : SSet.{0}) pt) ∧
      Nonempty ((pointSite.sheafSubcomplex.{0} : SSet.{1}) _⦋0⦌) ∧
      Nonempty ((inverseImageCore spaces.{0} spaces.{0}) _⦋0⦌) ∧
      (∃ φ : GeometricMorphism.{0, 1} spaces.{0} spaces.{0},
        φ.inverseImage = 𝟙 spaces.{0} ∧
        SSet.categoricalEquivalences
          (inverseImageCoreRestriction (.of_geometricMorphism φ) spaces.{0})) := by
  let pt : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hS := pointSite_sliceColimitPreservation
  refine ⟨pointSite.isSheaf_corepresentableFunctor hS pt,
    pointSite.isRepresentableSheaf_corepresentableFunctor hS pt,
    ⟨pointSite.representableSheafVertex hS pt⟩,
    ⟨inverseImageCoreId spaces.{0}⟩,
    inverseImageCoreRestriction_categoricalEquivalences_of_equivalence
      isInfinityTopos_spaces isInfinityTopos_spaces isInfinityTopos_spaces
      (SSet.categoricalEquivalences.id_mem spaces.{0})⟩

/-! ### Example 2: Positive witness for HTT Example 6.3.5.20 (`L = Δ[1]`) -/

private def arrowSite : ToposSliceSite.{0, 0} where
  ambient := (Δ[1] : SSet.{0})
  quasicategory := inferInstance
  Index := PUnit
  topos _ := ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})).op
  sliceFunctor _ := 𝟙 _

private theorem arrowSite_sliceColimitPreservation : arrowSite.SliceColimitPreservation.{0} := by
  intro _ K _ q hq
  exact (congrArg IsColimitDiagram (Category.comp_id q)).mpr hq

/-- Positive witness: on the nontrivial 2-object quasicategory `Δ[1]`, both `e_0` and `e_1` are
representable sheaves with nonempty values at their representing objects. -/
example :
    let v₀ : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let v₁ : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    arrowSite.IsRepresentableSheaf.{0} (corepresentableFunctor (Δ[1] : SSet.{0}) v₀) ∧
      arrowSite.IsRepresentableSheaf.{0} (corepresentableFunctor (Δ[1] : SSet.{0}) v₁) ∧
      Nonempty ((spaces.vertexEquiv
        ((corepresentableFunctor (Δ[1] : SSet.{0}) v₀).app (op ⦋0⦌) (ULift.up v₀))).obj _⦋0⦌) := by
  let v₀ : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have hS := arrowSite_sliceColimitPreservation
  exact ⟨arrowSite.isRepresentableSheaf_corepresentableFunctor hS v₀,
    arrowSite.isRepresentableSheaf_corepresentableFunctor hS v₁,
    nonempty_corepresentableFunctor_self (Δ[1] : SSet.{0}) v₀⟩

/-! ### Example 3: Negative witness for HTT Example 6.3.5.20 (non-representable empty sheaf) -/

private def emptyIndexPointSite : ToposSliceSite.{0, 0} where
  ambient := (Δ[0] : SSet.{0})
  quasicategory := inferInstance
  Index := PEmpty
  topos i := i.elim
  sliceFunctor i := i.elim

private abbrev emptySpaceVertex : spaces.{0} _⦋0⦌ :=
  spaces.vertexEquiv.symm (discreteKan PEmpty.{1})

private abbrev emptyConstFunctor :
    (SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0}) ⟶ spaces.{0} :=
  SSet.const emptySpaceVertex

/-- Negative witness: the constant empty-space functor is a sheaf on `emptyIndexPointSite` yet
is NOT representable (`¬ IsRepresentableSheaf`), because every corepresentable functor `e_x`
takes a nonempty value at `x`. -/
example :
    emptyIndexPointSite.IsSheaf.{0} emptyConstFunctor ∧
      ¬ emptyIndexPointSite.IsRepresentableSheaf.{0} emptyConstFunctor := by
  refine ⟨fun i ↦ i.elim, ?_⟩
  rintro ⟨-, x, hHom⟩
  have hNonempty := nonempty_corepresentableFunctor_self (Δ[0] : SSet.{0}) x
  have hEmptyNonempty := (nonempty_app_iff_of_areHomotopic hHom (ULift.up x)).2 hNonempty
  have hApp : emptyConstFunctor.app (op ⦋0⦌) (ULift.up x) = emptySpaceVertex := by
    change spaces.{0}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op emptySpaceVertex = emptySpaceVertex
    have hId : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by ext i; fin_cases i; rfl
    rw [hId, op_id, CategoryTheory.Functor.map_id]
    rfl
  change Nonempty ((spaces.vertexEquiv (emptyConstFunctor.app (op ⦋0⦌) (ULift.up x))).obj _⦋0⦌)
    at hEmptyNonempty
  rw [hApp] at hEmptyNonempty
  have hObj : (spaces.vertexEquiv emptySpaceVertex).obj = (discreteKan PEmpty.{1}).obj := by
    simp only [emptySpaceVertex, Equiv.apply_symm_apply]
  rw [hObj] at hEmptyNonempty
  exact hEmptyNonempty.elim PEmpty.elim

/-! ### Example 4: Positive witness for HTT Remark 6.3.5.24 (unconditional pushout in `spaces.{0}`) -/

private def idBaseChangeSpaces : BaseChangeTransformation SpaceArrows.{0} where
  target := spaces.{0}
  quasicategory := inferInstance
  comparison := 𝟙 SpaceArrows.{0}

private abbrev X₀ := SSet.coherentIso.{0}
private abbrev Y₀ := (Δ[0] : SSet.{0})
private abbrev p₀ : X₀ ⟶ Y₀ := stdSimplex.isTerminalObj₀.from X₀

private def firstCoord : ArrowCubeIndex.{0} ⥤ Fin 2 where
  obj x := x.1.down.1
  map f := homOfLE (leOfHom f.1).1
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private abbrev FPos : ArrowCubeIndex.{0} ⥤ SSet.{0} :=
  firstCoord ⋙ ComposableArrows.mk₁ p₀

private theorem hFPos (x : ArrowCubeIndex.{0}) : (FPos.obj x).KanComplex := by
  change ((ComposableArrows.mk₁ p₀).obj (firstCoord.obj x)).KanComplex
  generalize firstCoord.obj x = i
  fin_cases i
  · exact coherentIso_kanComplex
  · exact kanComplex_standardPoint

private abbrev sPos : SpaceArrowSquare.{0} := kanCubeNerve FPos hFPos
private abbrev pPos : simplicialRightCone (Λ[2, 0] : SSet.{1}) ⟶ SpaceArrows.{0} :=
  horn20RightConeIsoSquare.hom ≫ sPos

set_option backward.isDefEq.respectTransparency false in
private theorem pos_endpoint_vertical_isIso (k : Fin 2) :
    IsIso ((kanCubeEndpoint FPos k).map squareWest) ∧
      IsIso ((kanCubeEndpoint FPos k).map squareEast) := by
  constructor
  · change IsIso ((ComposableArrows.mk₁ p₀).map
      (firstCoord.map (cubeProdHom squareWest (𝟙 (ULift.up k)))))
    rw [show firstCoord.map (cubeProdHom squareWest (𝟙 (ULift.up k))) = 𝟙 (0 : Fin 2) from
      Subsingleton.elim _ _, (ComposableArrows.mk₁ p₀).map_id (0 : Fin 2)]
    exact inferInstanceAs (IsIso (𝟙 X₀))
  · change IsIso ((ComposableArrows.mk₁ p₀).map
      (firstCoord.map (cubeProdHom squareEast (𝟙 (ULift.up k)))))
    rw [show firstCoord.map (cubeProdHom squareEast (𝟙 (ULift.up k))) = 𝟙 (1 : Fin 2) from
      Subsingleton.elim _ _, (ComposableArrows.mk₁ p₀).map_id (1 : Fin 2)]
    exact inferInstanceAs (IsIso (𝟙 Y₀))

set_option backward.isDefEq.respectTransparency false in
private theorem pos_endpoint_isPushout (k : Fin 2) :
    IsPushoutSquare (sPos ≫ arrowEndpoint spaces.{0} k) := by
  rw [kanCubeNerve_endpoint]
  let G := kanCubeEndpoint FPos k
  let c := opFunctor.mapCocone (kanSquareCocone G)
  let f₁ : kanSpanRoot.{0} ⟶ kanSpanLeft := homOfLE (ULift.up_le.2 (by decide))
  let f₂ : kanSpanRoot.{0} ⟶ kanSpanRight := homOfLE (ULift.up_le.2 (by decide))
  let : IsIso (G.map squareWest) := (pos_endpoint_vertical_isIso k).1
  let : IsIso (G.map squareEast) := (pos_endpoint_vertical_isIso k).2
  let D := (squareSpanInclusion ⋙ G) ⋙ opFunctor
  let : IsIso (D.map f₂) := inferInstanceAs (IsIso (opFunctor.map (G.map squareWest)))
  let : IsIso (c.ι.app kanSpanLeft) := inferInstanceAs (IsIso (opFunctor.map (G.map squareEast)))
  have hpo : IsPushout (D.map f₁) (D.map f₂) (c.ι.app kanSpanLeft) (c.ι.app kanSpanRight) :=
    IsPushout.of_vert_isIso ⟨(c.w f₁).trans (c.w f₂).symm⟩
  have hc (x : SpanPoset.{0}) : (D.obj x).KanComplex := by
    let : (G.obj (squareSpanInclusion.obj x)).KanComplex :=
      hFPos (squareSpanInclusion.obj x, ULift.up k)
    exact inferInstanceAs (G.obj (squareSpanInclusion.obj x)).op.KanComplex
  apply (isPushoutSquare_iff_weakEquivalence_relativeNerveCoconeMap G (fun x ↦ hFPos (x, ULift.up k))).2
  apply (weakEquivalence_relativeNerveCoconeMap_iff_pushout_desc c hc f₁ f₂).2
  have he : hpo.isoPushout.inv =
      Limits.pushout.desc (c.ι.app kanSpanLeft) (c.ι.app kanSpanRight)
        ((c.w f₁).trans (c.w f₂).symm) := by
    apply Limits.pushout.hom_ext
    · exact hpo.inl_isoPushout_inv.trans (Limits.pushout.inl_desc _ _ _).symm
    · exact hpo.inr_isoPushout_inv.trans (Limits.pushout.inr_desc _ _ _).symm
  rw [← he]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem pos_structure_map (x : SquarePoset.{0}) :
    ((kanCubeArrowDiagram FPos).obj x).hom = 𝟙 ((kanCubeArrowDiagram FPos).obj x).left := by
  change (ComposableArrows.mk₁ p₀).map
    (firstCoord.map (cubeProdHom (𝟙 x) cubeIntervalArrow)) =
      𝟙 ((ComposableArrows.mk₁ p₀).obj x.down.1)
  rw [show firstCoord.map (cubeProdHom (𝟙 x) cubeIntervalArrow) = 𝟙 x.down.1 from
    Subsingleton.elim _ _, (ComposableArrows.mk₁ p₀).map_id x.down.1]

set_option backward.isDefEq.respectTransparency false in
private theorem pos_modelCartesian {x y : SquarePoset.{0}} (f : x ⟶ y) :
    IsKanHomotopyCartesian (((kanCubeArrowDiagram FPos) ⋙ opFunctor.mapArrow).map f) := by
  apply (isKanHomotopyCartesian_iff_opMapArrow ((kanCubeArrowDiagram FPos).map f)).1
  have eq : ((kanCubeArrowDiagram FPos).map f).right = ((kanCubeArrowDiagram FPos).map f).left := by
    change (ComposableArrows.mk₁ p₀).map
      (firstCoord.map (cubeProdHom f (𝟙 (ULift.up 1)))) =
        (ComposableArrows.mk₁ p₀).map (firstCoord.map (cubeProdHom f (𝟙 (ULift.up 0))))
    exact congrArg (ComposableArrows.mk₁ p₀).map (Subsingleton.elim _ _)
  let : Fibration ((kanCubeArrowDiagram FPos).obj y).hom := by rw [pos_structure_map]; infer_instance
  apply isKanHomotopyCartesian_of_isPullback
  rw [pos_structure_map x, pos_structure_map y, eq]
  exact IsPullback.id_vert _

private theorem pos_side_cartesian (v : Bool) (i : Fin 2) :
    Cartesian (axisInclusion v i ≫ sPos) :=
  (originalArrowCartesian_iff_kanCubeFace_model FPos hFPos (AreHomotopic.refl _) v i).2
    (pos_modelCartesian _)

set_option backward.isDefEq.respectTransparency false in
/-- Every edge of `Λ[2, 0]` is either constant or one of the two span edges `(0, 0) → (1, 0)` and
`(0, 0) → (0, 1)`. -/
private theorem horn20_edge_eq_const_or_axes (e : (Δ[1] : SSet.{1}) ⟶ (Λ[2, 0] : SSet.{1})) :
    let t := e ≫ simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{1}) ≫ horn20RightConeIsoSquare.hom
    (∃ u w : Fin 2, t = lift (SSet.const (stdSimplex.obj₀Equiv.symm u))
        (SSet.const (stdSimplex.obj₀Equiv.symm w))) ∨
      t = OriginalArrowSquare.horizontal 0 ∨
      t = OriginalArrowSquare.vertical 0 := by
  intro t
  let a : Fin 2 → Fin 2 := fun i ↦
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (t ≫ fst _ _))).toOrderHom i
  let b : Fin 2 → Fin 2 := fun i ↦
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (t ≫ snd _ _))).toOrderHom i
  have ha : a 0 ≤ a 1 :=
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (t ≫ fst _ _))).toOrderHom.monotone
      (show (0 : Fin 2) ≤ 1 by decide)
  have hb : b 0 ≤ b 1 :=
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (t ≫ snd _ _))).toOrderHom.monotone
      (show (0 : Fin 2) ≤ 1 by decide)
  have hNotTop (i : Fin 2) : ¬ (a i = 1 ∧ b i = 1) := by
    have hEq := congrArg (fun f : (Δ[1] : SSet.{1}) ⟶ nerve SquarePoset.{1} ↦
      (SSet.yonedaEquiv f).obj i)
      (by
        change e ≫ (simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom) = _
        rw [horn20RightConeIsoSquare_hom_inl] :
        t ≫ squareIsoNerve.hom = e ≫ horn20IsoNerveSpan.hom ≫ nerveMap _)
    rintro ⟨hai, hbi⟩
    have hL : (SSet.yonedaEquiv (t ≫ squareIsoNerve.hom)).obj i = ⟨(a i, b i)⟩ := rfl
    rw [hL, hai, hbi] at hEq
    exact (((SSet.yonedaEquiv (e ≫ horn20IsoNerveSpan.hom)).obj i).down.2) (congrArg ULift.down hEq.symm)
  have edge_eq (f : (Δ[1] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}) ⊗ Δ[1])
      (h01 : a 0 = (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ fst _ _))).toOrderHom 0)
      (h02 : a 1 = (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ fst _ _))).toOrderHom 1)
      (h11 : b 0 = (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ snd _ _))).toOrderHom 0)
      (h12 : b 1 = (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ snd _ _))).toOrderHom 1) :
      t = f := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      ext i; fin_cases i
      · exact congrArg Fin.val h01
      · exact congrArg Fin.val h02
    · apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      ext i; fin_cases i
      · exact congrArg Fin.val h11
      · exact congrArg Fin.val h12
  have hN0 := hNotTop 0
  have hN1 := hNotTop 1
  generalize ha0 : a 0 = x0
  generalize ha1 : a 1 = x1
  generalize hb0 : b 0 = y0
  generalize hb1 : b 1 = y1
  rw [ha0, ha1] at ha
  rw [hb0, hb1] at hb
  rw [ha0, hb0] at hN0
  rw [ha1, hb1] at hN1
  fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1
  · exact Or.inl ⟨0, 0, edge_eq _ ha0 ha1 hb0 hb1⟩
  · exact Or.inr (Or.inr (edge_eq (OriginalArrowSquare.vertical 0) ha0 ha1 hb0 hb1))
  · exact absurd hb (by decide)
  · exact Or.inl ⟨0, 1, edge_eq _ ha0 ha1 hb0 hb1⟩
  · exact Or.inr (Or.inl (edge_eq (OriginalArrowSquare.horizontal 0) ha0 ha1 hb0 hb1))
  · exact absurd ⟨rfl, rfl⟩ hN1
  · exact absurd hb (by decide)
  · exact absurd ⟨rfl, rfl⟩ hN1
  · exact absurd ha (by decide)
  · exact absurd ha (by decide)
  · exact absurd ha (by decide)
  · exact absurd ha (by decide)
  · exact Or.inl ⟨1, 0, edge_eq _ ha0 ha1 hb0 hb1⟩
  · exact absurd ⟨rfl, rfl⟩ hN1
  · exact absurd hb (by decide)
  · exact absurd ⟨rfl, rfl⟩ hN0

set_option backward.isDefEq.respectTransparency false in
/-- Positive witness (HTT Remark 6.3.5.24): for the concrete pushout diagram `pPos` in
`SpaceArrows.{0}`, every transition edge of `Λ[2, 0]` is universal at `idBaseChangeSpaces`, and
hence by `isUniversalAt_colimitLeg_horn20_spaces`, every colimit leg `colimitLeg pPos v` is
unconditionally universal. -/
example :
    IsColimitDiagram (pPos ≫ idBaseChangeSpaces.sourceFunctor) ∧
      IsColimitDiagram (pPos ≫ idBaseChangeSpaces.targetFunctor) ∧
      (∀ e : (Δ[1] : SSet.{1}) ⟶ (Λ[2, 0] : SSet.{1}),
        IsUniversalAt idBaseChangeSpaces (e ≫ simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{1}) ≫ pPos)) ∧
      (∀ v : (Λ[2, 0] : SSet.{1}) _⦋0⦌,
        IsUniversalAt idBaseChangeSpaces (colimitLeg pPos v)) := by
  have h0 : IsColimitDiagram (pPos ≫ idBaseChangeSpaces.sourceFunctor) := by
    have hEq : pPos ≫ idBaseChangeSpaces.sourceFunctor =
        horn20RightConeIsoSquare.hom ≫ (sPos ≫ arrowEndpoint spaces.{0} 0) := by
      simp only [pPos, idBaseChangeSpaces, BaseChangeTransformation.sourceFunctor,
        Category.id_comp, Category.assoc]
    rw [hEq]
    exact pos_endpoint_isPushout 0
  have h1 : IsColimitDiagram (pPos ≫ idBaseChangeSpaces.targetFunctor) := by
    have hEq : pPos ≫ idBaseChangeSpaces.targetFunctor =
        horn20RightConeIsoSquare.hom ≫ (sPos ≫ arrowEndpoint spaces.{0} 1) := by
      simp only [pPos, idBaseChangeSpaces, BaseChangeTransformation.targetFunctor,
        Category.id_comp, Category.assoc]
    rw [hEq]
    exact pos_endpoint_isPushout 1
  have hEdges : ∀ e : (Δ[1] : SSet.{1}) ⟶ (Λ[2, 0] : SSet.{1}),
      IsUniversalAt idBaseChangeSpaces (e ≫ simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{1}) ≫ pPos) := by
    intro e
    rw [isUniversalAt_iff_isCartesianEdge]
    have hComp : (e ≫ simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{1}) ≫ pPos) ≫
        idBaseChangeSpaces.comparison =
        (e ≫ simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{1}) ≫ horn20RightConeIsoSquare.hom) ≫
          sPos := by
      simp only [pPos, idBaseChangeSpaces, Category.comp_id, Category.assoc]
    rw [hComp]
    rcases horn20_edge_eq_const_or_axes e with ⟨u, w, ht⟩ | ht | ht
    · rw [ht]
      have hEq : lift (SSet.const (stdSimplex.obj₀Equiv.symm u))
          (SSet.const (stdSimplex.obj₀Equiv.symm w)) ≫ sPos =
          SSet.yonedaEquiv.symm (SSet.Edge.id (sPos.app (op ⦋0⦌) (squareShapeVertex u w))).edge := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        have hconst : lift (SSet.const (stdSimplex.obj₀Equiv.symm u))
            (SSet.const (stdSimplex.obj₀Equiv.symm w)) =
            (SSet.const (squareShapeVertex u w) : (Δ[1] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}) ⊗ Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext <;> rfl
        rw [hconst, SSet.const_comp]
        change SpaceArrows.{0}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _ =
          SpaceArrows.{0}.map (SimplexCategory.σ 0).op _
        have hMap : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
          ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
        rw [hMap]
      rw [hEq]
      let : InnerFibration (arrowEndpoint spaces.{0} 1) := arrowTarget_innerFibration
      exact HigherToposTheory.isPCartesianEdge_id (arrowEndpoint spaces.{0} 1) _
    · rw [ht]
      exact pos_side_cartesian false 0
    · rw [ht]
      exact pos_side_cartesian true 0
  exact ⟨h0, h1, hEdges, fun v ↦
    isUniversalAt_colimitLeg_horn20_spaces idBaseChangeSpaces rfl pPos h0 h1 hEdges v⟩

/-! ### Example 5: Negative/boundary witness for HTT Remark 6.3.5.24 (non-universal transition) -/

private abbrev E₀ : SSet.{0} := (discreteKan PEmpty.{1}).obj

private def emptyToPoint : E₀ ⟶ Y₀ where
  app _ := TypeCat.ofHom fun x ↦ PEmpty.elim x
  naturality _ _ _ := by ext x; exact PEmpty.elim x

private theorem mono_emptyToPoint : Mono emptyToPoint := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x
  exact PEmpty.elim x

private def badCoord : ArrowCubeIndex.{0} ⥤ Fin 2 where
  obj x := if x.2.down = 0 ∧ x.1.down.2 = 0 then 0 else 1
  map {x y} f := homOfLE (by
    have h1 : x.1.down.2 ≤ y.1.down.2 := (leOfHom f.1).2
    have h2 : x.2.down ≤ y.2.down := leOfHom f.2
    by_cases hx : x.2.down = 0 ∧ x.1.down.2 = 0
    · simp [hx]
    · have hy : ¬ (y.2.down = 0 ∧ y.1.down.2 = 0) := by
        rintro ⟨hy2, hy1⟩
        apply hx
        exact ⟨le_antisymm (h2.trans hy2.le) (Fin.zero_le _),
          le_antisymm (h1.trans hy1.le) (Fin.zero_le _)⟩
      simp [hx, hy])
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private abbrev FBad : ArrowCubeIndex.{0} ⥤ SSet.{0} :=
  badCoord ⋙ ComposableArrows.mk₁ emptyToPoint

private theorem hFBad (x : ArrowCubeIndex.{0}) : (FBad.obj x).KanComplex := by
  change ((ComposableArrows.mk₁ emptyToPoint).obj (badCoord.obj x)).KanComplex
  generalize badCoord.obj x = i
  fin_cases i
  · exact (discreteKan PEmpty.{1}).property
  · exact kanComplex_standardPoint

private abbrev sBad : SpaceArrowSquare.{0} := kanCubeNerve FBad hFBad
private abbrev pBad : simplicialRightCone (Λ[2, 0] : SSet.{1}) ⟶ SpaceArrows.{0} :=
  horn20RightConeIsoSquare.hom ≫ sBad

set_option backward.isDefEq.respectTransparency false in
private theorem bad_endpoint_horiz_isIso (k : Fin 2) :
    IsIso ((kanCubeEndpoint FBad k).map squareNorth) ∧
      IsIso ((kanCubeEndpoint FBad k).map squareSouth) := by
  constructor
  · change IsIso ((ComposableArrows.mk₁ emptyToPoint).map
      (badCoord.map (cubeProdHom squareNorth (𝟙 (ULift.up k)))))
    rcases k with ⟨_ | n, hk⟩
    · rw [show badCoord.map (cubeProdHom squareNorth (𝟙 (ULift.up (⟨0, hk⟩ : Fin 2)))) =
        𝟙 (0 : Fin 2) from Subsingleton.elim _ _,
        (ComposableArrows.mk₁ emptyToPoint).map_id (0 : Fin 2)]
      exact inferInstanceAs (IsIso (𝟙 E₀))
    · obtain rfl : n = 0 := by omega
      rw [show badCoord.map (cubeProdHom squareNorth (𝟙 (ULift.up (⟨1, hk⟩ : Fin 2)))) =
        𝟙 (1 : Fin 2) from Subsingleton.elim _ _,
        (ComposableArrows.mk₁ emptyToPoint).map_id (1 : Fin 2)]
      exact inferInstanceAs (IsIso (𝟙 Y₀))
  · change IsIso ((ComposableArrows.mk₁ emptyToPoint).map
      (badCoord.map (cubeProdHom squareSouth (𝟙 (ULift.up k)))))
    rcases k with ⟨_ | n, hk⟩
    · rw [show badCoord.map (cubeProdHom squareSouth (𝟙 (ULift.up (⟨0, hk⟩ : Fin 2)))) =
        𝟙 (1 : Fin 2) from Subsingleton.elim _ _,
        (ComposableArrows.mk₁ emptyToPoint).map_id (1 : Fin 2)]
      exact inferInstanceAs (IsIso (𝟙 Y₀))
    · obtain rfl : n = 0 := by omega
      rw [show badCoord.map (cubeProdHom squareSouth (𝟙 (ULift.up (⟨1, hk⟩ : Fin 2)))) =
        𝟙 (1 : Fin 2) from Subsingleton.elim _ _,
        (ComposableArrows.mk₁ emptyToPoint).map_id (1 : Fin 2)]
      exact inferInstanceAs (IsIso (𝟙 Y₀))

set_option backward.isDefEq.respectTransparency false in
private theorem bad_endpoint_west_mono (k : Fin 2) :
    Mono ((kanCubeEndpoint FBad k).map squareWest) := by
  change Mono ((ComposableArrows.mk₁ emptyToPoint).map
    (badCoord.map (cubeProdHom squareWest (𝟙 (ULift.up k)))))
  rcases k with ⟨_ | n, hk⟩
  · rw [show badCoord.map (cubeProdHom squareWest (𝟙 (ULift.up (⟨0, hk⟩ : Fin 2)))) =
      homOfLE (by decide : (0 : Fin 2) ≤ 1) from Subsingleton.elim _ _]
    exact mono_emptyToPoint
  · obtain rfl : n = 0 := by omega
    rw [show badCoord.map (cubeProdHom squareWest (𝟙 (ULift.up (⟨1, hk⟩ : Fin 2)))) =
      𝟙 (1 : Fin 2) from Subsingleton.elim _ _,
      (ComposableArrows.mk₁ emptyToPoint).map_id (1 : Fin 2)]
    exact inferInstanceAs (Mono (𝟙 Y₀))

set_option backward.isDefEq.respectTransparency false in
private theorem bad_endpoint_isPushout (k : Fin 2) :
    IsPushoutSquare (sBad ≫ arrowEndpoint spaces.{0} k) := by
  rw [kanCubeNerve_endpoint]
  let G := kanCubeEndpoint FBad k
  let c := opFunctor.mapCocone (kanSquareCocone G)
  let f₁ : kanSpanRoot.{0} ⟶ kanSpanLeft := homOfLE (ULift.up_le.2 (by decide))
  let f₂ : kanSpanRoot.{0} ⟶ kanSpanRight := homOfLE (ULift.up_le.2 (by decide))
  let : IsIso (G.map squareNorth) := (bad_endpoint_horiz_isIso k).1
  let : IsIso (G.map squareSouth) := (bad_endpoint_horiz_isIso k).2
  let : Mono (G.map squareWest) := bad_endpoint_west_mono k
  let D := (squareSpanInclusion ⋙ G) ⋙ opFunctor
  let : IsIso (D.map f₁) := inferInstanceAs (IsIso (opFunctor.map (G.map squareNorth)))
  let : IsIso (c.ι.app kanSpanRight) := inferInstanceAs (IsIso (opFunctor.map (G.map squareSouth)))
  let : Mono (D.map f₂) := by
    change Mono (opFunctor.map (G.map squareWest))
    let : SSet.opFunctor.{0}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    exact Functor.map_mono opFunctor (G.map squareWest)
  have hpo : IsPushout (D.map f₁) (D.map f₂) (c.ι.app kanSpanLeft) (c.ι.app kanSpanRight) :=
    IsPushout.of_horiz_isIso ⟨(c.w f₁).trans (c.w f₂).symm⟩
  have hc (x : SpanPoset.{0}) : (D.obj x).KanComplex := by
    let : (G.obj (squareSpanInclusion.obj x)).KanComplex :=
      hFBad (squareSpanInclusion.obj x, ULift.up k)
    exact inferInstanceAs (G.obj (squareSpanInclusion.obj x)).op.KanComplex
  apply (isPushoutSquare_iff_weakEquivalence_relativeNerveCoconeMap G (fun x ↦ hFBad (x, ULift.up k))).2
  apply (weakEquivalence_relativeNerveCoconeMap_iff_pushout_desc c hc f₁ f₂).2
  have he : hpo.isoPushout.inv =
      Limits.pushout.desc (c.ι.app kanSpanLeft) (c.ι.app kanSpanRight)
        ((c.w f₁).trans (c.w f₂).symm) := by
    apply Limits.pushout.hom_ext
    · exact hpo.inl_isoPushout_inv.trans (Limits.pushout.inl_desc _ _ _).symm
    · exact hpo.inr_isoPushout_inv.trans (Limits.pushout.inr_desc _ _ _).symm
  rw [← he]
  infer_instance

private theorem not_weakEquivalence_emptyToPoint : ¬ WeakEquivalence emptyToPoint := by
  intro hW
  have hGeo : simplicialGeometricWeakEquivalences emptyToPoint := (weakEquivalence_iff _).1 hW
  have hIso : IsIso (toKanHomotopyCategory.map emptyToPoint) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map emptyToPoint).1 hGeo
  obtain ⟨g, -, -⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan emptyToPoint).1 hIso
  exact PEmpty.elim (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))

set_option backward.isDefEq.respectTransparency false in
private theorem bad_east_not_cartesian :
    ¬ Cartesian (OriginalArrowSquare.vertical 1 ≫ sBad) := by
  change ¬ Cartesian (axisInclusion true 1 ≫ sBad)
  rw [originalArrowCartesian_iff_kanCubeFace_model FBad hFBad (AreHomotopic.refl _) true 1]
  have hAxis : (squareAxis true 1).map cubeIntervalArrow = squareEast := Subsingleton.elim _ _
  change ¬ IsKanHomotopyCartesian
    (opFunctor.mapArrow.map ((kanCubeArrowDiagram FBad).map ((squareAxis true 1).map cubeIntervalArrow)))
  rw [hAxis, ← isKanHomotopyCartesian_iff_opMapArrow]
  intro hCart
  let a := (kanCubeArrowDiagram FBad).map squareEast
  have hQ : ((kanCubeArrowDiagram FBad).obj squareTop).hom = 𝟙 Y₀ := by
    change (ComposableArrows.mk₁ emptyToPoint).map
      (badCoord.map (cubeProdHom (𝟙 squareTop) cubeIntervalArrow)) = 𝟙 Y₀
    rw [show badCoord.map (cubeProdHom (𝟙 squareTop) cubeIntervalArrow) = 𝟙 (1 : Fin 2) from
      Subsingleton.elim _ _, (ComposableArrows.mk₁ emptyToPoint).map_id (1 : Fin 2)]
    rfl
  have hR : a.right = 𝟙 Y₀ := by
    change (ComposableArrows.mk₁ emptyToPoint).map
      (badCoord.map (cubeProdHom squareEast (𝟙 (ULift.up (1 : Fin 2))))) = 𝟙 Y₀
    rw [show badCoord.map (cubeProdHom squareEast (𝟙 (ULift.up (1 : Fin 2)))) = 𝟙 (1 : Fin 2) from
      Subsingleton.elim _ _, (ComposableArrows.mk₁ emptyToPoint).map_id (1 : Fin 2)]
    rfl
  have hL : a.left = emptyToPoint := by
    change (ComposableArrows.mk₁ emptyToPoint).map
      (badCoord.map (cubeProdHom squareEast (𝟙 (ULift.up (0 : Fin 2))))) = emptyToPoint
    rw [show badCoord.map (cubeProdHom squareEast (𝟙 (ULift.up (0 : Fin 2)))) =
      homOfLE (by decide : (0 : Fin 2) ≤ 1) from Subsingleton.elim _ _]
    rfl
  have hQ_iso : IsIso ((kanCubeArrowDiagram FBad).obj squareTop).hom := by
    rw [hQ]; exact inferInstanceAs (IsIso (𝟙 Y₀))
  have hR_iso : IsIso a.right := by
    rw [hR]; exact inferInstanceAs (IsIso (𝟙 Y₀))
  let : Fibration ((kanCubeArrowDiagram FBad).obj squareTop).hom := inferInstance
  have hGap : WeakEquivalence (arrowGap a (𝟙 _) (Category.id_comp _)) :=
    (isKanHomotopyCartesian_iff_gap a (𝟙 _) (Category.id_comp _)).1 hCart
  have hFst : IsIso (pullback.fst ((kanCubeArrowDiagram FBad).obj squareTop).hom a.right) :=
    (IsPullback.of_hasPullback ((kanCubeArrowDiagram FBad).obj squareTop).hom a.right).flip.isIso_snd_of_isIso
  have hComp : WeakEquivalence (arrowGap a (𝟙 _) (Category.id_comp _) ≫
      pullback.fst ((kanCubeArrowDiagram FBad).obj squareTop).hom a.right) :=
    inferInstance
  have hEq : arrowGap a (𝟙 _) (Category.id_comp _) ≫
      pullback.fst ((kanCubeArrowDiagram FBad).obj squareTop).hom a.right = emptyToPoint := by
    rw [arrowGap_fst, Category.comp_id, hL]
  rw [hEq] at hComp
  exact not_weakEquivalence_emptyToPoint hComp

set_option backward.isDefEq.respectTransparency false in
/-- Negative/boundary witness (HTT Remark 6.3.5.24): for `pBad : (Λ²₀)▷ ⟶ SpaceArrows.{0}`,
both endpoint cones are pushout diagrams (`IsColimitDiagram`), yet because the west transition
edge is non-universal (`∅ → Δ[0]` over `Δ[0] → Δ[0]`), the colimit leg at vertex `1 ∈ Λ[2, 0]`
fails universality (`¬ IsUniversalAt`). -/
example :
    IsColimitDiagram (pBad ≫ idBaseChangeSpaces.sourceFunctor) ∧
      IsColimitDiagram (pBad ≫ idBaseChangeSpaces.targetFunctor) ∧
      ∃ v : (Λ[2, 0] : SSet.{1}) _⦋0⦌,
        ¬ IsUniversalAt idBaseChangeSpaces (colimitLeg pBad v) := by
  have h0 : IsColimitDiagram (pBad ≫ idBaseChangeSpaces.sourceFunctor) := by
    have hEq : pBad ≫ idBaseChangeSpaces.sourceFunctor =
        horn20RightConeIsoSquare.hom ≫ (sBad ≫ arrowEndpoint spaces.{0} 0) := by
      simp only [pBad, idBaseChangeSpaces, BaseChangeTransformation.sourceFunctor,
        Category.id_comp, Category.assoc]
    rw [hEq]
    exact bad_endpoint_isPushout 0
  have h1 : IsColimitDiagram (pBad ≫ idBaseChangeSpaces.targetFunctor) := by
    have hEq : pBad ≫ idBaseChangeSpaces.targetFunctor =
        horn20RightConeIsoSquare.hom ≫ (sBad ≫ arrowEndpoint spaces.{0} 1) := by
      simp only [pBad, idBaseChangeSpaces, BaseChangeTransformation.targetFunctor,
        Category.id_comp, Category.assoc]
    rw [hEq]
    exact bad_endpoint_isPushout 1
  -- Vertex `1 ∈ Λ[2, 0]`, corresponding to `(1, 0) ∈ Δ[1] ⊗ Δ[1]`, whose colimit leg is `vertical 1`.
  let v₁ : (Λ[2, 0] : SSet.{1}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm (1 : Fin 3), by rw [horn_obj_zero]; trivial⟩
  refine ⟨h0, h1, v₁, ?_⟩
  rw [isUniversalAt_iff_isCartesianEdge]
  have hLeg : rightConeLegEdge (Λ[2, 0] : SSet.{1}) v₁ ≫ horn20RightConeIsoSquare.hom =
      OriginalArrowSquare.vertical 1 := by
    apply (cancel_mono squareIsoNerve.{1}.hom).1
    apply SSet.yonedaEquiv.injective
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    fin_cases k
    · have hSrc := congrArg (fun m : (Δ[0] : SSet.{1}) ⟶ nerve SquarePoset.{1} ↦
          (SSet.yonedaEquiv m).obj 0)
        (by
          have h := congrArg (· ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom)
            (rightConeLegEdge_source (Λ[2, 0] : SSet.{1}) v₁)
          simpa only [Category.assoc] using h)
      have hL : (SSet.yonedaEquiv (rightConeLegEdge (Λ[2, 0] : SSet.{1}) v₁ ≫
          horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom)).obj 0 =
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLegEdge (Λ[2, 0] : SSet.{1}) v₁ ≫
            horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom)).obj 0 := by
        rw [stdSimplex.yonedaEquiv_δ_comp]; rfl
      rw [Category.assoc]
      change (SSet.yonedaEquiv (rightConeLegEdge (Λ[2, 0] : SSet.{1}) v₁ ≫
        horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom)).obj 0 = _
      rw [hL, hSrc]
      change (SSet.yonedaEquiv (SSet.const v₁ ≫
        (simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom))).obj 0 = _
      rw [horn20RightConeIsoSquare_hom_inl]
      rfl
    · have hTgt := congrArg (fun m : (Δ[0] : SSet.{1}) ⟶ nerve SquarePoset.{1} ↦
          (SSet.yonedaEquiv m).obj 0)
        (by
          have h := congrArg (· ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom)
            (rightConeLegEdge_target (Λ[2, 0] : SSet.{1}) v₁)
          simpa only [Category.assoc] using h)
      have hL : (SSet.yonedaEquiv (rightConeLegEdge (Λ[2, 0] : SSet.{1}) v₁ ≫
          horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom)).obj 1 =
          (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ rightConeLegEdge (Λ[2, 0] : SSet.{1}) v₁ ≫
            horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom)).obj 0 := by
        rw [stdSimplex.yonedaEquiv_δ_comp]; rfl
      rw [Category.assoc]
      change (SSet.yonedaEquiv (rightConeLegEdge (Λ[2, 0] : SSet.{1}) v₁ ≫
        horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom)).obj 1 = _
      rw [hL, hTgt]
      change (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ horn20RightConeIsoSquare.hom ≫
        squareIsoNerve.hom)).obj 0 = _
      rw [horn20RightConeIsoSquare_hom_inr]
      rfl
  have hComp : colimitLeg pBad v₁ ≫ idBaseChangeSpaces.comparison =
      OriginalArrowSquare.vertical 1 ≫ sBad := by
    simp only [colimitLeg, pBad, idBaseChangeSpaces, Category.comp_id, ← Category.assoc, hLeg]
  rw [hComp]
  exact bad_east_not_cartesian

end

end HigherToposTheory.Examples.RepresentableToposSheaves
