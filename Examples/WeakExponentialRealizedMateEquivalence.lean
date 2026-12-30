module

import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedMateEquivalence
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter4.GeneralLeftExtension
import all HigherToposTheory.Chapter4.WeakExponentialLimit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelRealization
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import all Examples.WeakExponentialExponentMate
import all Examples.WeakExponentialCofinalUnit

/-!
# Moving fixtures for the realized original mate equivalence (HTT A.3.6.15)

On the four-element chain `A = Fin 4` (`0 < 1 < 2 < 3`, `⊤ = 3`) with minimum
multiplication:

1. **Positive moving example (`movingColimitInput`)**:
   `X = 1`, `Y = (0, 1, 3, 3)` (taking three distinct values on `BelowTop A`
   with `sup {0, 1, 3} = 3 = Y(⊤)`), and `Z(a) = (Y(a) ⇒ 1) = (3, 3, 1, 1)`
   (moving on `(BelowTop A)ᵒᵖ` since `Z(0) = 3 ≠ 1 = Z(2)`).
   - `topChart ≫ realizedY` is a genuine colimit diagram (`IsColimitDiagram`).
   - All realized diagonal evaluation tests `p.diagonalTest hp a W` are bijective,
     discharging `DiagonalEquivalences` on `p.matePoint` via
     `ProductComparison.diagonalEquivalences_iff`.
   - `ProductComparison.exists_realizedMateEquivalence` constructs a moving
     equivalence `e : DiagramEdge (realizedZ ...) (exponentialDiagram ...)`
     (`IsIso (homMk e)`).
   - `ProductAdjointFamily.isLimitDiagram_oppositeCocone_of_interchange` (and
     `ProductAdjointFamily.symmetricAdjunction`) combined with
     `ProductComparison.isLimitDiagram_realizedZ_of_diagonalEquivalences`
     yields `IsLimitDiagram (topChartOp ≫ realizedZ movingColimitInput r₀)`.

2. **Moving non-colimit counterexample (`nonColimitInput`)**:
   `X = 2`, `Y = 𝟭 A = (0, 1, 2, 3)` (where `sup {0, 1, 2} = 2 ≠ 3 = Y(⊤)`),
   and `Z(a) = (a ⇒ 2) = (3, 3, 3, 2)`.
   - All diagonal evaluation tests are still bijective, so `DiagonalEquivalences`
     and `functionSpaceIsoClass (realizedZ ...) = functionSpaceIsoClass (exponentialDiagram ...)`
     still hold.
   - However, `topChart ≫ realizedY` is **not** a colimit diagram, and
     `topChartOp ≫ realizedZ` is **not** a limit diagram (`lim_{a < 3} Z(a) = 3 ≠ 2 = Z(3)`),
     confirming by `isLimitDiagram_realizedZ_iff_of_diagonalEquivalences` that
     the opposite exponential limit hypothesis is genuinely necessary.
-/

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed MorphismProperty Opposite OrderDual SSet
open HigherToposTheory HigherToposTheory.AdjointFunctorCategories
  HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace WeakExponentialRealizedMateExamples

noncomputable section

open WeakExponentialExponentMateExamples (A C minimum implication minimum_gc mul chosen
  interchange point ext_from_vertices)

local instance : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op

private abbrev I₀ := Raised.{0,0} A
private abbrev J₀ := nerve (Index I₀)
private abbrev r₀ : ModelNerve.{0,0,0} A ⟶ C := nerveMap AsSmall.down

private theorem chainHomExt {V W : C.HomotopyCategory} (f g : V ⟶ W) : f = g := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨e', rfl⟩ := exists_edge_of_homotopyCategory_hom g
  rw [show e = e' from nerve.homEquiv.injective (Subsingleton.elim _ _)]

private theorem projectionEdge {F G : J₀ ⟶ C} (H : J₀ ⊗ Δ[1] ⟶ C)
    (h : SSet.ι₀ ≫ H = F ∧ SSet.ι₁ ≫ H = G) : ∃ e : DiagramEdge F G, diagramEdgeCylinder e = H := by
  refine ⟨⟨SSet.yonedaEquiv (curry H), ?_, ?_⟩, ?_⟩
  · exact (LeftExtension.curry_edge_face H 1).trans (congrArg diagramVertex h.1)
  · exact (LeftExtension.curry_edge_face H 0).trans (congrArg diagramVertex h.2)
  · change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H))) = H
    rw [Equiv.symm_apply_apply, uncurry_curry]

/-- Build a `ModelDiagram A A` for any monotone `Y` and target `x` with
`Z(a) = implication (Y(a)) x` and `P(a, b) = min (Z(a)) (Y(b))`. -/
private def heytingDiagramOf (Y : A ⥤ A) (x : A) : ModelDiagram A A :=
  let Z : Aᵒᵖ ⥤ A :=
    { obj := fun a ↦ implication (Y.obj a.unop) x
      map := fun {a b} f ↦ by
        have hab : Y.obj b.unop ≤ Y.obj a.unop := leOfHom (Y.map f.unop)
        apply homOfLE
        dsimp [implication]
        by_cases ha : Y.obj a.unop ≤ x
        · have hb : Y.obj b.unop ≤ x := le_trans hab ha
          simp [ha, hb]
        · by_cases hb : Y.obj b.unop ≤ x
          · simp [ha, hb]
          · simp [ha, hb] }
  let P : Index A ⥤ A := ((first ⋙ Z).prod' (second ⋙ Y)) ⋙ minimum
  { X := x
    Y := Y
    Z := Z
    P := P
    fst := { app := fun _ ↦ homOfLE (min_le_left _ _)
             naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
    snd := { app := fun _ ↦ homOfLE (min_le_right _ _)
             naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
    eval :=
      { app := fun p ↦ homOfLE (by
          change min (implication (Y.obj (ofDual p.val.1)) x) (Y.obj p.val.2) ≤ x
          have hY : Y.obj p.val.2 ≤ Y.obj (ofDual p.val.1) := leOfHom (Y.map (homOfLE p.property))
          exact (min_le_min_left _ hY).trans ((minimum_gc (Y.obj (ofDual p.val.1)) _ x).2 le_rfl))
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } }

set_option backward.isDefEq.respectTransparency false in
private theorem heytingDiagramOf_realizedP (Y : A ⥤ A) (x : A) :
    ModelDiagram.realizedP.{0,0,0,0} (heytingDiagramOf Y x) r₀ =
      ModelDiagram.productDiagram.{0,0,0,0} (heytingDiagramOf Y x) r₀ mul := by
  apply ext_from_vertices
  intro v
  apply nerveEquiv.injective
  simp only [ModelDiagram.productDiagram, mul, NatTrans.comp_app, ConcreteCategory.comp_apply,
    lift_app_value, nerveProdComparison_app]
  rfl

private theorem heytingDiagramOf_productComparison (Y : A ⥤ A) (x : A) :
    ∃ p : ProductComparison.{0,0,0,0} (heytingDiagramOf Y x) r₀ mul,
      ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J₀ C a))) := by
  let d := heytingDiagramOf Y x
  obtain ⟨f, hf⟩ := projectionEdge _ (ModelDiagram.realizedFst_endpoints.{0,0,0,0} d r₀)
  obtain ⟨g, hg⟩ := projectionEdge _ (ModelDiagram.realizedSnd_endpoints.{0,0,0,0} d r₀)
  let P := ModelDiagram.realizedP.{0,0,0,0} d r₀
  let T := ModelDiagram.productDiagram.{0,0,0,0} d r₀ mul
  obtain ⟨c, hc, ht⟩ : ∃ c : DiagramEdge P T,
      (∀ a, IsIso (homMk (c.map (PointwiseIsomorphisms.evaluation J₀ C a)))) ∧
      ∀ {F : J₀ ⟶ C} (e : DiagramEdge P F),
        ∃ e' : DiagramEdge T F, Nonempty (c.CompStruct e' e) := by
    rw [show T = P from (heytingDiagramOf_realizedP Y x).symm]
    refine ⟨SSet.Edge.id _, ?_, fun e ↦ ⟨e, ⟨SSet.Edge.CompStruct.idComp e⟩⟩⟩
    intro a
    rw [SSet.Edge.map_id, SSet.HomotopyCategory.homMk_id]
    infer_instance
  obtain ⟨f', ⟨tf⟩⟩ := ht f
  obtain ⟨g', ⟨tg⟩⟩ := ht g
  exact ⟨⟨c, f', g', f, g, tf, tg, hf, hg⟩, hc⟩

set_option backward.isDefEq.respectTransparency false in
private theorem heytingDiagramOf_diagonalTest_bijective (Y : A ⥤ A) (x : A)
    (p : ProductComparison.{0,0,0,0} (heytingDiagramOf Y x) r₀ mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J₀ C a))))
    (a : A) (W : C.HomotopyCategory) :
    Function.Bijective (p.diagonalTest hp a W) := by
  let d := heytingDiagramOf Y x
  refine ⟨fun f g _ ↦ chainHomExt f g, ?_⟩
  intro g
  let w := HomotopyCategory.objEquiv W
  let y := (ModelDiagram.realizedY.{0,0,0,0} d r₀).app (op ⦋0⦌)
    (nerveEquiv.symm (ULift.up a : I₀))
  let L₀ := atPoint C (SSet.yonedaEquiv.symm y) ≫ mul
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom g
  have hi : nerveEquiv (L₀.app (op ⦋0⦌) w) ≤ x := leOfHom (nerve.homEquiv e)
  have hL : nerveEquiv (L₀.app (op ⦋0⦌) w) = min (nerveEquiv w) (Y.obj a) := by
    rw [show L₀.app (op ⦋0⦌) w = _ from fixedProduct_app_vertex mul y w]
    simp only [mul, NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app]
    rfl
  rw [hL] at hi
  have hw : nerveEquiv w ≤ implication (Y.obj a) x := (minimum_gc (Y.obj a) (nerveEquiv w) x).1 hi
  let z := (ModelDiagram.realizedZ.{0,0,0,0} d r₀).app (op ⦋0⦌)
    (nerveEquiv.symm (op (ULift.up a : I₀)))
  have hz : nerveEquiv z = implication (Y.obj a) x := rfl
  let f : C.Edge w z := nerve.homEquiv.symm (homOfLE (hz ▸ hw))
  exact ⟨homMk f, chainHomExt _ _⟩

/-! ### 1. Positive moving example: `Y = (0, 1, 3, 3)`, `X = 1`, `Z = (3, 3, 1, 1)` -/

private def movingY : A ⥤ A :=
  (show Monotone (fun a : A ↦ if a ≤ 1 then a else 3) from by
    intro a b hab
    dsimp
    split_ifs with ha hb hb
    · exact hab
    · exact le_top
    · exact absurd (hab.trans hb) ha
    · exact le_rfl).functor

private def movingColimitInput : ModelDiagram A A :=
  heytingDiagramOf movingY 1

private def chartInclusion : Raised.{0,0} (BelowTop A) ⥤ Raised.{0,0} A :=
  (show Monotone (fun a : Raised.{0,0} (BelowTop A) ↦
    (ULift.up a.down.val : Raised.{0,0} A)) from fun _ _ h ↦ h).functor

private def chartTopCocone : Cocone chartInclusion where
  pt := ULift.up ⊤
  ι :=
    { app := fun a ↦ homOfLE (le_top : a.down.val ≤ ⊤)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private theorem topChart_comp_realizedY_eq (d : ModelDiagram A A) :
    topChart.{0,0} ≫ ModelDiagram.realizedY.{0,0,0,0} d r₀ =
      nerveCoconeDiagram ((lower ⋙ d.Y).mapCocone chartTopCocone) := by
  change nerveCoconeDiagram chartTopCocone ≫
      (nerveMap ((lower ⋙ d.Y) ⋙ AsSmall.up) ≫ nerveMap AsSmall.down) = _
  rw [nerveMap_comp_nerveMap, show ((lower ⋙ d.Y) ⋙ AsSmall.up) ⋙ AsSmall.down = lower ⋙ d.Y from rfl,
    nerveCoconeDiagram_comp_nerveMap]

private theorem movingColimitInput_isColimitDiagram_realizedY :
    IsColimitDiagram (topChart.{0,0} ≫ ModelDiagram.realizedY.{0,0,0,0} movingColimitInput r₀) := by
  rw [topChart_comp_realizedY_eq]
  apply (isColimitDiagram_nerveCoconeDiagram_iff _).2
  refine ⟨{ desc := fun s ↦ homOfLE ?_
            fac := fun _ _ ↦ Subsingleton.elim _ _
            uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩
  let b₂ : Raised.{0,0} (BelowTop A) := ULift.up ⟨2, by decide⟩
  exact leOfHom (s.ι.app b₂)

/-- End-to-end moving witness for the realized original mate equivalence:
both `Y = (0, 1, 3, 3)` and `Z = (3, 3, 1, 1)` move on `BelowTop (Fin 4)`,
`topChart ≫ realizedY` is a colimit diagram, `p.diagonalTest` bijectivity gives
`DiagonalEquivalences` and an explicit moving equivalence `e : DiagramEdge`
in `Fun((nerve I₀ᵒᵖ), C)`, and `isLimitDiagram_realizedZ_of_diagonalEquivalences`
(together with `isLimitDiagram_oppositeCocone_of_interchange` / `symmetricAdjunction`)
proves `IsLimitDiagram (topChartOp ≫ realizedZ movingColimitInput r₀)` and
confirming `IsLimit movingColimitInput.zCone`. -/
private theorem movingRealizedMateLimit :
    movingColimitInput.Y.obj 0 ≠ movingColimitInput.Y.obj 1 ∧
    movingColimitInput.Y.obj 1 ≠ movingColimitInput.Y.obj 2 ∧
    movingColimitInput.Z.obj (op 0) ≠ movingColimitInput.Z.obj (op 2) ∧
    IsColimitDiagram (topChart.{0,0} ≫ ModelDiagram.realizedY.{0,0,0,0} movingColimitInput r₀) ∧
    (∃ (p : ProductComparison.{0,0,0,0} movingColimitInput r₀ mul)
      (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J₀ C a)))),
      let x := ModelDiagram.realizedX.{0,0,0,0} movingColimitInput r₀
      DiagonalEquivalences
        (p.matePoint hp (chosen.exponential x) (chosen.realizedEndMate.{0,0,0,0} movingColimitInput r₀)) ∧
      (∃ e : DiagramEdge (ModelDiagram.realizedZ.{0,0,0,0} movingColimitInput r₀)
          (ModelDiagram.exponentialDiagram.{0,0,0,0} movingColimitInput r₀ (chosen.exponential x)),
        IsIso (homMk e) ∧
        (DiagramEdge.component e (nerveEquiv.symm (op (ULift.up (0 : A) : I₀)))).edge ≠
          (DiagramEdge.component e (nerveEquiv.symm (op (ULift.up (2 : A) : I₀)))).edge)) ∧
    IsLimitDiagram (topChartOp.{0,0} ≫ ModelDiagram.realizedZ.{0,0,0,0} movingColimitInput r₀) ∧
    Nonempty (IsLimit movingColimitInput.zCone) := by
  have hy : IsColimitDiagram
      (topChart.{0,0} ≫ ModelDiagram.realizedY.{0,0,0,0} movingColimitInput r₀) :=
    movingColimitInput_isColimitDiagram_realizedY
  obtain ⟨p, hp⟩ := heytingDiagramOf_productComparison movingY 1
  have hTest := heytingDiagramOf_diagonalTest_bijective movingY 1 p hp
  have hd := (p.diagonalEquivalences_iff hp chosen).2 hTest
  let x := ModelDiagram.realizedX.{0,0,0,0} movingColimitInput r₀
  have hExpLim : IsLimitDiagram
      (oppositeCoconeDiagram
        (topChart.{0,0} ≫ ModelDiagram.realizedY.{0,0,0,0} movingColimitInput r₀) ≫
        chosen.exponential x) :=
    chosen.isLimitDiagram_oppositeCocone_of_interchange interchange x _ hy
  -- Also check the `symmetricAdjunction` route on `exponentialDiagram`:
  have _ : IsLimitDiagram
      (topChartOp.{0,0} ≫
        ModelDiagram.exponentialDiagram.{0,0,0,0} movingColimitInput r₀ (chosen.exponential x)) :=
    ModelDiagram.exponentialDiagram_isLimit_of_interchange.{0,0,0,0}
      movingColimitInput r₀ chosen interchange hy
  have hZLim :
      IsLimitDiagram (topChartOp.{0,0} ≫ ModelDiagram.realizedZ.{0,0,0,0} movingColimitInput r₀) :=
    p.isLimitDiagram_realizedZ_of_diagonalEquivalences hp chosen hd hExpLim
  obtain ⟨e, hiso, hcomp, _⟩ := p.exists_realizedMateEquivalence hp chosen hd
  refine ⟨by decide, by decide, by decide, hy, ⟨p, hp, hd, e, hiso, ?_⟩, hZLim, ?_⟩
  · intro heq
    have hsrc (i : A) :
        nerveEquiv (C.δ 1 (DiagramEdge.component e
          (nerveEquiv.symm (op (ULift.up i : I₀)))).edge) =
          movingColimitInput.Z.obj (op i) :=
      congrArg nerveEquiv (DiagramEdge.component e _).src_eq
    have eq := (hsrc 0).symm.trans ((congrArg (fun u ↦ nerveEquiv (C.δ 1 u)) heq).trans (hsrc 2))
    exact (by decide : (3 : A) ≠ 1) eq
  · refine ⟨{ lift := fun s ↦ homOfLE ?_
              fac := fun _ _ ↦ Subsingleton.elim _ _
              uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩
    let b₂ : (BelowTop A)ᵒᵖ := op ⟨2, by decide⟩
    exact leOfHom (s.π.app b₂)

/-! ### 2. Moving non-colimit counterexample: `Y = (0, 1, 2, 3)`, `X = 2`, `Z = (3, 3, 3, 2)` -/

private def nonColimitInput : ModelDiagram A A :=
  heytingDiagramOf (𝟭 A) 2

private theorem nonColimitInput_not_isColimitDiagram_realizedY :
    ¬ IsColimitDiagram (topChart.{0,0} ≫ ModelDiagram.realizedY.{0,0,0,0} nonColimitInput r₀) := by
  rw [topChart_comp_realizedY_eq, isColimitDiagram_nerveCoconeDiagram_iff]
  rintro ⟨hc⟩
  let s : Cocone (chartInclusion ⋙ lower ⋙ nonColimitInput.Y) :=
    { pt := 2
      ι :=
        { app := fun a ↦ homOfLE (by
            have hne : a.down.val ≠ (3 : A) := a.down.property
            have hv : a.down.val.val < 4 := a.down.val.isLt
            have hne' : a.down.val.val ≠ 3 := fun h ↦ hne (Fin.ext h)
            change a.down.val.val ≤ 2
            omega)
          naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } }
  have hle : (3 : A) ≤ 2 := leOfHom (hc.desc s)
  exact (by decide : ¬ (3 : A) ≤ 2) hle

private def doubleOpNerveIso : (nerve Aᵒᵖ).op ≅ nerve A :=
  (nerveOpIso Aᵒᵖ).symm ≪≫
    { hom := nerveMap (unopUnop A)
      inv := nerveMap (opOp A)
      hom_inv_id := by ext d x; rfl
      inv_hom_id := by ext d x; rfl }

private theorem nonColimitInput_not_isLimitDiagram_realizedZ :
    ¬ IsLimitDiagram (topChartOp.{0,0} ≫ ModelDiagram.realizedZ.{0,0,0,0} nonColimitInput r₀) := by
  let : (nerve Aᵒᵖ).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have heq :
      topChartOp.{0,0} ≫ ModelDiagram.realizedZ.{0,0,0,0} nonColimitInput r₀ =
        oppositeCoconeDiagram
          (nerveCoconeDiagram ((lower.op ⋙ nonColimitInput.Z).rightOp.mapCocone chartTopCocone)) ≫
        doubleOpNerveIso.hom := by
    change (oppositeCoconeDiagram (nerveCoconeDiagram chartTopCocone) ≫ (nerveOpIso I₀).inv) ≫
        (nerveMap ((lower.op ⋙ nonColimitInput.Z) ⋙ AsSmall.up) ≫ nerveMap AsSmall.down) = _
    rw [nerveMap_comp_nerveMap,
      show ((lower.op ⋙ nonColimitInput.Z) ⋙ AsSmall.up) ⋙ AsSmall.down =
        lower.op ⋙ nonColimitInput.Z from rfl,
      oppositeCoconeDiagram_comp_nerveMap]
    rfl
  rw [heq]
  have hcat : categoricalEquivalences doubleOpNerveIso.hom :=
    MorphismProperty.of_isIso categoricalEquivalences doubleOpNerveIso.hom
  rw [isLimitDiagram_comp_iff_of_categoricalEquivalences hcat,
    ← isColimitDiagram_iff_isLimitDiagram_opposite,
    isColimitDiagram_nerveCoconeDiagram_iff]
  rintro ⟨hc⟩
  let s : Cocone (chartInclusion ⋙ (lower.op ⋙ nonColimitInput.Z).rightOp) :=
    { pt := op (3 : A)
      ι :=
        { app := fun a ↦ (homOfLE (by
            have hne : a.down.val ≠ (3 : A) := a.down.property
            have hle : a.down.val ≤ (2 : A) := by
              have hv : a.down.val.val < 4 := a.down.val.isLt
              have hne' : a.down.val.val ≠ 3 := fun h ↦ hne (Fin.ext h)
              change a.down.val.val ≤ 2
              omega
            change (3 : A) ≤ implication a.down.val 2
            simp [implication, hle])).op
          naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } }
  have hle : (3 : A) ≤ 2 := leOfHom (hc.desc s).unop
  exact (by decide : ¬ (3 : A) ≤ 2) hle

/-- Moving counterexample: `DiagonalEquivalences` and natural equivalence of
`realizedZ` with `exponentialDiagram` hold for `nonColimitInput`, yet neither
`topChart ≫ realizedY` is a colimit diagram nor `topChartOp ≫ realizedZ` (nor
the opposite exponential cocone) is a limit diagram. -/
private theorem nonColimitCounterexample :
    nonColimitInput.Z.obj (op 0) ≠ nonColimitInput.Z.obj (op 3) ∧
    (∃ (p : ProductComparison.{0,0,0,0} nonColimitInput r₀ mul)
      (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J₀ C a)))),
      let x := ModelDiagram.realizedX.{0,0,0,0} nonColimitInput r₀
      DiagonalEquivalences
        (p.matePoint hp (chosen.exponential x) (chosen.realizedEndMate.{0,0,0,0} nonColimitInput r₀)) ∧
      functionSpaceIsoClass (ModelDiagram.realizedZ.{0,0,0,0} nonColimitInput r₀) =
        functionSpaceIsoClass (ModelDiagram.exponentialDiagram.{0,0,0,0} nonColimitInput r₀
          (chosen.exponential x)) ∧
      ¬ IsLimitDiagram
        (oppositeCoconeDiagram
          (topChart.{0,0} ≫ ModelDiagram.realizedY.{0,0,0,0} nonColimitInput r₀) ≫
          chosen.exponential x)) ∧
    ¬ IsColimitDiagram (topChart.{0,0} ≫ ModelDiagram.realizedY.{0,0,0,0} nonColimitInput r₀) ∧
    ¬ IsLimitDiagram (topChartOp.{0,0} ≫ ModelDiagram.realizedZ.{0,0,0,0} nonColimitInput r₀) := by
  obtain ⟨p, hp⟩ := heytingDiagramOf_productComparison (𝟭 A) 2
  have hd := (p.diagonalEquivalences_iff hp chosen).2
    (heytingDiagramOf_diagonalTest_bijective (𝟭 A) 2 p hp)
  have hnotZ := nonColimitInput_not_isLimitDiagram_realizedZ
  have hnotExp : ¬ IsLimitDiagram
      (oppositeCoconeDiagram
        (topChart.{0,0} ≫ ModelDiagram.realizedY.{0,0,0,0} nonColimitInput r₀) ≫
        chosen.exponential (ModelDiagram.realizedX.{0,0,0,0} nonColimitInput r₀)) :=
    fun h ↦ hnotZ (p.isLimitDiagram_realizedZ_of_diagonalEquivalences hp chosen hd h)
  exact ⟨by decide, ⟨p, hp, hd, p.functionSpaceIsoClass_realizedZ_eq hp chosen hd, hnotExp⟩,
    nonColimitInput_not_isColimitDiagram_realizedY, hnotZ⟩

end

end WeakExponentialRealizedMateExamples
