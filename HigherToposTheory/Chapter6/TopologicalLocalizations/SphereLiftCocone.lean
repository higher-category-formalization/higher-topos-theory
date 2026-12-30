module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafLocalization
public import HigherToposTheory.Chapter6.SlicePullbackSquares
public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusInvertsHigherSpheres

import all HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafLocalization
import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter4.FatOvercategory
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.UndercategoryFilteredColimits
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter4.RightAnodyneJoins
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter6.SlicePullbackCocones
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter2.RelativeCones
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations

/-!
# The sphere lifting arrows as folds of colimit cocones

Let `f : x ⟶ y` be an arrow of `P(A)` and `s = sphereLiftArrow f (n + 1) : P ⟶ y`. By
construction, `s` is the opposite of the constant-cone edge `v ⟶ v ^ ∂Δ[n + 1]` in
`P(A)ᵒᵖ_{/x}`, where `v` is `f`. Here we read this datum in `P(A)` itself: it is a cocone

```
x ⟶ y (one copy for each vertex of ∂Δ[n + 1]) ⟶ P ⟶ y
```

that is, a map `((Δ⁰ᵒᵖ ⋆ ∂Δ[n + 1]ᵒᵖ) ⋆ Δ⁰) ⋆ Δ⁰ ⟶ P(A)` (`sphereCoconeMap f n`), whose
restriction to `(Δ⁰ᵒᵖ ⋆ ∂Δ[n + 1]ᵒᵖ) ⋆ Δ⁰` is a colimit diagram, whose edge from the apex to the
last vertex is `s`, whose edge from the vertex `Δ⁰ᵒᵖ` is `f` and whose edges from the vertices of
`∂Δ[n + 1]ᵒᵖ` are identities of `y`.

If `f` is a monomorphism, pulling this cocone back along `f` gives a diagram of equivalences over
`x` (`x ×_y x ≃ x` for the vertex `Δ⁰ᵒᵖ`, and `x ×_y y ≃ x` for the others). Since colimits in
`P(A)` are universal and the index `Δ⁰ᵒᵖ ⋆ ∂Δ[n + 1]ᵒᵖ` is weakly contractible, the pullback of `s`
along `f` is an equivalence onto `x` (`SlicePullback.isIso_apex_of_isColimitDiagram`). This is
`sphereBaseChange_of_isMonomorphism`: the sphere base change of HTT Proposition 6.2.2.7.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories hiding IsPullbackSquare rightMappingSpace
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial


universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SphereLiftCocone

private abbrev LJ (X Y : SSet.{u}) : SSet.{u} := LeanFormalizations.Quasicategories.simplicialJoin X Y
local notation "Linl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "Linr" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "LStd" => LeanFormalizations.Quasicategories.simplicialJoinStdIso

@[reassoc]
private theorem joinMap_comp {X X' X'' Y Y' Y'' : SSet.{u}} (a : X ⟶ X') (b : Y ⟶ Y')
    (c : X' ⟶ X'') (d : Y' ⟶ Y'') :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (a ×ₘ b) ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (c ×ₘ d) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((a ≫ c) ×ₘ (b ≫ d)) := by
  rw [← CategoryTheory.Functor.map_comp]
  rfl

private theorem joinMap_id {X Y : SSet.{u}} :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 X ×ₘ 𝟙 Y) = 𝟙 (LJ X Y) := by
  rw [← prod_id, CategoryTheory.Functor.map_id]

private theorem inl_comp_joinStdIso_hom :
    Linl (Δ[0] : SSet.{u}) Δ[0] ≫ (LStd 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
  exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl

private theorem inr_comp_joinStdIso_hom :
    Linr (Δ[0] : SSet.{u}) Δ[0] ≫ (LStd 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
  exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr

variable {A : SSet.{u}} (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A) (n : ℕ)

/-- The base point `op x` of the slice `P(A)ᵒᵖ_{/op x}` of the sphere cotensor data. -/
private abbrev base : (Δ[0] : SSet.{u + 1}) ⟶ (presheaves A).op :=
  SSet.const (opObjEquiv.symm (edgeSource f))

/-- The shape `Δ¹ ⋆ ∂Δ[n + 1]` of the constant-cone morphism. -/
private abbrev shape : SSet.{u + 1} := LJ (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1})

/-- The constant-cone morphism of the sphere cotensor data, as a diagram in `P(A)ᵒᵖ`. -/
private def coneMap : LJ (shape n) (Δ[0] : SSet.{u + 1}) ⟶ (presheaves A).op :=
  (simplicialOvercategoryHomEquiv (base f) (shape n) (chooseSphereCotensorData f n).κ).val

/-- The index shape `Δ⁰ᵒᵖ ⋆ ∂Δ[n + 1]ᵒᵖ` of the cocone: the cone point is `x`. -/
private abbrev index : SSet.{u + 1} :=
  LJ (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op

/-- The identification of `((Δ⁰ᵒᵖ ⋆ ∂Δ[n + 1]ᵒᵖ) ⋆ Δ⁰) ⋆ Δ⁰` with `((Δ¹ ⋆ ∂Δ[n + 1]) ⋆ Δ⁰)ᵒᵖ`. -/
private def reindex : LJ (LJ (index n) (Δ[0] : SSet.{u + 1})) Δ[0] ⟶
    (LJ (shape n) (Δ[0] : SSet.{u + 1})).op :=
  (LeanFormalizations.Quasicategories.simplicialJoinAssociator (index n) Δ[0] Δ[0]).hom ≫
    (LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op
      (LJ Δ[0] Δ[0])).hom ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 _ ×ₘ ((LStd 0 0).hom ≫ (stdSimplex.opIso ⦋1⦌).inv))) ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[1] : SSet.{u + 1})
      (∂Δ[n + 1] : SSet.{u + 1})).inv) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinOpIso (shape n) (Δ[0] : SSet.{u + 1})).inv

/-- **The sphere cocone.** The constant-cone morphism of the sphere cotensor data, read in `P(A)`:
`x`, then a copy of `y` for each vertex of `∂Δ[n + 1]`, then the apex, then `y`. -/
private def sphereCoconeMap :
    LJ (LJ (index n) (Δ[0] : SSet.{u + 1})) Δ[0] ⟶ presheaves A :=
  reindex n ≫ opFunctor.map (coneMap f n) ≫ (opFunctorCompOpFunctorIso.app _).hom

/-- The restriction of `reindex` to the cocone part. -/
private theorem inl_reindex :
    Linl (LJ (index n) (Δ[0] : SSet.{u + 1})) Δ[0] ≫ reindex n =
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u + 1}).op
        (∂Δ[n + 1] : SSet.{u + 1}).op Δ[0]).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ ((stdSimplex.opIso ⦋0⦌).inv ≫
        opFunctor.map (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])))) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (LeanFormalizations.Quasicategories.simplicialJoinOpIso
        (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1})).inv) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso (shape n)
        (Δ[0] : SSet.{u + 1})).inv := by
  have h₁ := LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator (index n)
    (Δ[0] : SSet.{u + 1}) Δ[0]
  have h₂ := LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality
    (𝟙 (Δ[0] : SSet.{u + 1}).op) (𝟙 (∂Δ[n + 1] : SSet.{u + 1}).op)
    (Linl (Δ[0] : SSet.{u + 1}) Δ[0])
  rw [joinMap_id] at h₂
  have hδ : Linl (Δ[0] : SSet.{u + 1}) Δ[0] ≫
      ((LStd 0 0).hom ≫ (stdSimplex.opIso ⦋1⦌).inv) =
      (stdSimplex.opIso ⦋0⦌).inv ≫
        opFunctor.map (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) := by
    rw [← Category.assoc, inl_comp_joinStdIso_hom]
    exact δ_comp_opIso_inv (1 : Fin 2)
  dsimp only [reindex]
  rw [← Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc, joinMap_comp_assoc,
    joinMap_comp, Category.id_comp, Category.id_comp, hδ]

/-- The normal form of the cocone part of `reindex`. -/
private abbrev coconeNF : LJ (index n) (Δ[0] : SSet.{u + 1}) ⟶
    (LJ (shape n) (Δ[0] : SSet.{u + 1})).op :=
  (LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u + 1}).op
      (∂Δ[n + 1] : SSet.{u + 1}).op Δ[0]).hom ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ ((stdSimplex.opIso ⦋0⦌).inv ≫
      opFunctor.map (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])))) ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (LeanFormalizations.Quasicategories.simplicialJoinOpIso
      (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1})).inv) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinOpIso (shape n)
      (Δ[0] : SSet.{u + 1})).inv

/-- The join extension of the opposite of the limit cone of the sphere cotensor data. -/
private theorem undercategoryHomEquiv_oppositeCone :
    (LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u + 1}).op
        (∂Δ[n + 1] : SSet.{u + 1}).op Δ[0]).hom ≫
      (simplicialUndercategoryHomEquiv (opFunctor.map (base f))
        (simplicialJoin (∂Δ[n + 1] : SSet.{u + 1}).op Δ[0])
        (oppositeLimitConeDiagram (chooseSphereCotensorData f n).q ≫
          (simplicialOvercategoryOpIso (base f)).hom)).val =
      coconeNF n ≫ opFunctor.map (coneMap f n) := by
  let d := chooseSphereCotensorData f n
  have hnat := simplicialUndercategoryHomEquiv_naturality (opFunctor.map (base f))
    (simplicialLeftConeOpIso (∂Δ[n + 1] : SSet.{u + 1})).inv
    (opFunctor.map d.q ≫ (simplicialOvercategoryOpIso (base f)).hom)
  have hop := simplicialOvercategoryOpIso_homEquiv (base f) d.q
  have hnat₂ := simplicialOvercategoryHomEquiv_naturality (base f)
    (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (∂Δ[n + 1] : SSet.{u + 1}))) d.κ
  rw [d.hconst.target] at hnat₂
  have hc : oppositeLimitConeDiagram d.q ≫ (simplicialOvercategoryOpIso (base f)).hom =
      (simplicialLeftConeOpIso (∂Δ[n + 1] : SSet.{u + 1})).inv ≫
        (opFunctor.map d.q ≫ (simplicialOvercategoryOpIso (base f)).hom) :=
    Category.assoc _ _ _
  rw [hc]
  erw [hnat, hop, hnat₂]
  change (LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u + 1}).op
        (∂Δ[n + 1] : SSet.{u + 1}).op Δ[0]).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u + 1})
          (∂Δ[n + 1] : SSet.{u + 1})).inv)) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso
          (LJ (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1})) Δ[0]).inv ≫
      opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (∂Δ[n + 1] : SSet.{u + 1})) ×ₘ
        𝟙 (Δ[0] : SSet.{u + 1})) ≫ coneMap f n) = _
  have h₃ := LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality
    (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ×ₘ
      𝟙 (∂Δ[n + 1] : SSet.{u + 1}))) (𝟙 (Δ[0] : SSet.{u + 1}))
  have h₄ := LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) (𝟙 (∂Δ[n + 1] : SSet.{u + 1}))
  rw [CategoryTheory.Functor.map_id] at h₃ h₄
  have h₃' : (LeanFormalizations.Quasicategories.simplicialJoinOpIso
        (LJ (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1})) Δ[0]).inv ≫
      opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ×ₘ
        𝟙 (∂Δ[n + 1] : SSet.{u + 1})) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.δ (0 : Fin 2) :
        (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ×ₘ 𝟙 (∂Δ[n + 1] : SSet.{u + 1})))) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso (shape n)
          (Δ[0] : SSet.{u + 1})).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h₃
  have h₄' : opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ×ₘ
        𝟙 (∂Δ[n + 1] : SSet.{u + 1}))) =
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u + 1})
          (∂Δ[n + 1] : SSet.{u + 1})).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ opFunctor.map (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[1] : SSet.{u + 1})
          (∂Δ[n + 1] : SSet.{u + 1})).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact h₄
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc
    (LeanFormalizations.Quasicategories.simplicialJoinOpIso _ _).inv, h₃', h₄']
  simp only [coconeNF, Category.assoc, joinMap_comp_assoc, Category.id_comp, Iso.inv_hom_id_assoc]

/-- **The cocone part of the sphere cocone is a colimit diagram.** -/
private theorem isColimitDiagram_inl :
    IsColimitDiagram (K := index n)
      (Linl (LJ (index n) (Δ[0] : SSet.{u + 1})) Δ[0] ≫ sphereCoconeMap f n) := by
  let d := chooseSphereCotensorData f n
  let D := simplicialOvercategory (base f)
  let : (presheaves A).op.Quasicategory := quasicategory_op
  let : D.Quasicategory := quasicategory_simplicialOvercategory _
  let : D.op.Quasicategory := quasicategory_op
  let : (presheaves A).op.op.Quasicategory := quasicategory_op
  let : ((opFunctor ⋙ opFunctor).obj (presheaves A)).Quasicategory :=
    (inferInstance : (presheaves A).op.op.Quasicategory)
  let : ((𝟭 SSet.{u + 1}).obj (presheaves A)).Quasicategory :=
    (inferInstance : (presheaves A).Quasicategory)
  let : (simplicialUndercategory (opFunctor.map (base f))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have hc := (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso (simplicialOvercategoryOpIso (base f)).hom)
    (oppositeLimitConeDiagram d.q)).2 ((isLimitDiagram_iff_isColimitDiagram_opposite _).1 d.hlim)
  have ht := (isColimitDiagram_iff_isColimitDiagram_joinTranspose _).1 hc
  have ht' : IsColimitDiagram (coconeNF n ≫ opFunctor.map (coneMap f n)) := by
    rw [← undercategoryHomEquiv_oppositeCone]
    exact ht
  have h := (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso (opFunctorCompOpFunctorIso.app (presheaves A)).hom)
    _).2 ht'
  dsimp only [sphereCoconeMap]
  rw [← Category.assoc, inl_reindex]
  simpa only [Category.assoc] using h

private theorem inr_comp_associator (X Y Z : SSet.{u}) :
    Linr (LJ X Y) Z ≫ (LeanFormalizations.Quasicategories.simplicialJoinAssociator X Y Z).hom =
      Linr Y Z ≫ Linr X (LJ Y Z) := by
  have h := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (Linr X Y) (𝟙 Z)
  rw [Category.id_comp] at h
  rw [← h, Category.assoc,
    LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator]

private theorem inr_comp_joinOpIso_inv (X Y : SSet.{u}) :
    Linr Y.op X.op ≫ (LeanFormalizations.Quasicategories.simplicialJoinOpIso X Y).inv =
      opFunctor.map (Linl X Y) := by
  rw [← LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private theorem inl_comp_joinOpIso_inv (X Y : SSet.{u}) :
    Linl Y.op X.op ≫ (LeanFormalizations.Quasicategories.simplicialJoinOpIso X Y).inv =
      opFunctor.map (Linr X Y) := by
  rw [← LeanFormalizations.Quasicategories.simplicialJoinOpIso_inr, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The restriction of `reindex` to the edge from the inner cone point to the outer one. -/
private theorem mapInr_reindex :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (Linr (index n) (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ reindex n =
      ((LStd 0 0).hom ≫ (stdSimplex.opIso ⦋1⦌).inv) ≫
        opFunctor.map (Linl (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ≫
          Linl (shape n) (Δ[0] : SSet.{u + 1})) := by
  have n₁ := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
    (𝟙 (Δ[0] : SSet.{u + 1}).op)
    (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (∂Δ[n + 1] : SSet.{u + 1}).op ×ₘ ((LStd 0 0).hom ≫ (stdSimplex.opIso ⦋1⦌).inv)))
  have n₂ := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
    (𝟙 (∂Δ[n + 1] : SSet.{u + 1}).op) ((LStd 0 0).hom ≫ (stdSimplex.opIso ⦋1⦌).inv)
  have n₃ := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
    (𝟙 (Δ[0] : SSet.{u + 1}).op) (LeanFormalizations.Quasicategories.simplicialJoinOpIso
      (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1})).inv
  dsimp only [reindex]
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator,
    ← Category.assoc, inr_comp_associator]
  simp only [Category.assoc]
  rw [reassoc_of% n₁, reassoc_of% n₂, reassoc_of% n₃, reassoc_of% (inr_comp_joinOpIso_inv
    (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1})), inr_comp_joinOpIso_inv,
    CategoryTheory.Functor.map_comp]

/-- **The apex edge of the sphere cocone is the sphere lifting arrow.** -/
private theorem apexEdge_sphereCoconeMap :
    CechTruncation.apexEdge (sphereCoconeMap f n) = sphereLiftArrow f (n + 1) := by
  let d := chooseSphereCotensorData f n
  change (LStd 0 0).inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (Linr (index n) (Δ[0] : SSet.{u + 1}) ×ₘ
    𝟙 (Δ[0] : SSet.{u + 1})) ≫ sphereCoconeMap f n = _
  have hπ : SSet.yonedaEquiv.symm
      (d.hconst.apexEdge.map (simplicialOvercategoryProjection (base f))).edge =
      Linl (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ≫
        Linl (shape n) (Δ[0] : SSet.{u + 1}) ≫ coneMap f n := by
    have e₁ : SSet.yonedaEquiv.symm
        (d.hconst.apexEdge.map (simplicialOvercategoryProjection (base f))).edge =
        SSet.yonedaEquiv.symm d.hconst.apexEdge.edge ≫ simplicialOvercategoryProjection (base f) :=
      (SSet.yonedaEquiv_symm_comp _ _).symm
    rw [e₁, d.hconst.yonedaEquiv_symm_apexEdge_edge, Category.assoc,
      simplicialOvercategoryProjection_homEquiv]
    rfl
  have hs : sphereLiftArrow f (n + 1) = unopEdge (Linl (Δ[1] : SSet.{u + 1})
      (∂Δ[n + 1] : SSet.{u + 1}) ≫ Linl (shape n) (Δ[0] : SSet.{u + 1}) ≫ coneMap f n) := by
    rw [← hπ]
    rfl
  rw [hs, sphereCoconeMap, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
    mapInr_reindex]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc]
  rfl

private theorem inr_comp_g :
    Linr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (LStd 0 0).hom ≫ (stdSimplex.opIso ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫
        opFunctor.map (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) := by
  rw [← Category.assoc, inr_comp_joinStdIso_hom]
  exact δ_comp_opIso_inv (0 : Fin 2)

private theorem mapOp_comp_joinOpIso_inv {X X' : SSet.{u}} (Y : SSet.{u}) (c : X ⟶ X') :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Y.op ×ₘ opFunctor.map c) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso X' Y).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso X Y).inv ≫
        opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (c ×ₘ 𝟙 Y)) := by
  have h := LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality c (𝟙 Y)
  rw [CategoryTheory.Functor.map_id] at h
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The restriction of `reindex` to the edge from the vertex `x` of the diagram to the outer
cone point. -/
private theorem mapInlInl_reindex (a : (Δ[0] : SSet.{u + 1}) ⟶ (Δ[0] : SSet.{u + 1}).op) :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (((a ≫ Linl (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op) ≫
        Linl (index n) (Δ[0] : SSet.{u + 1})) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ reindex n =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (a ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u + 1})
          (Δ[0] : SSet.{u + 1})).inv ≫
        opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          Linl (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1})) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) := by
  have n₂ := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
    (𝟙 (∂Δ[n + 1] : SSet.{u + 1}).op) ((LStd 0 0).hom ≫ (stdSimplex.opIso ⦋1⦌).inv)
  have s₁ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (((a ≫ Linl (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op) ≫
        Linl (index n) (Δ[0] : SSet.{u + 1})) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((a ≫ Linl (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op) ×ₘ
        𝟙 (Δ[0] : SSet.{u + 1})) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (Linl (index n) (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) := by
    rw [joinMap_comp, Category.comp_id]
  have s₂ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((a ≫ Linl (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op) ×ₘ
        Linr (Δ[0] : SSet.{u + 1}) Δ[0]) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (a ×ₘ Linr (Δ[0] : SSet.{u + 1}) Δ[0]) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (Linl (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op ×ₘ
        𝟙 (LJ (Δ[0] : SSet.{u + 1}) Δ[0])) := by
    rw [joinMap_comp, Category.comp_id]
  dsimp only [reindex]
  rw [s₁, Category.assoc, reassoc_of%
    (LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator (index n)
      (Δ[0] : SSet.{u + 1}) Δ[0]), joinMap_comp_assoc, Category.comp_id, Category.id_comp, s₂,
    Category.assoc, reassoc_of%
    (LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator
      (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op (LJ (Δ[0] : SSet.{u + 1}) Δ[0])),
    joinMap_comp_assoc, joinMap_comp_assoc, joinMap_comp_assoc]
  simp only [Category.comp_id, Category.assoc]
  rw [reassoc_of% n₂, reassoc_of% inr_comp_g, inr_comp_joinOpIso_inv,
    ← CategoryTheory.Functor.map_comp, ← mapOp_comp_joinOpIso_inv, joinMap_comp_assoc,
    Category.comp_id]

/-- The restriction of `reindex` to the edge from a vertex `y` of the diagram to the outer cone
point. -/
private theorem mapInrInl_reindex {T : SSet.{u + 1}} (b : T ⟶ (∂Δ[n + 1] : SSet.{u + 1}).op) :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (((b ≫ Linr (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op) ≫
        Linl (index n) (Δ[0] : SSet.{u + 1})) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ reindex n =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (b ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u + 1})
          (∂Δ[n + 1] : SSet.{u + 1})).inv ≫
        opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ×ₘ
          𝟙 (∂Δ[n + 1] : SSet.{u + 1})) ≫ Linl (shape n) (Δ[0] : SSet.{u + 1})) := by
  have n₁ := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
    (𝟙 (Δ[0] : SSet.{u + 1}).op)
    (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (∂Δ[n + 1] : SSet.{u + 1}).op ×ₘ ((LStd 0 0).hom ≫ (stdSimplex.opIso ⦋1⦌).inv)))
  have n₃ := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
    (𝟙 (Δ[0] : SSet.{u + 1}).op) (LeanFormalizations.Quasicategories.simplicialJoinOpIso
      (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1})).inv
  have s₁ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (((b ≫ Linr (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op) ≫
        Linl (index n) (Δ[0] : SSet.{u + 1})) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((b ≫ Linr (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op) ×ₘ
        𝟙 (Δ[0] : SSet.{u + 1})) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (Linl (index n) (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) := by
    rw [joinMap_comp, Category.comp_id]
  have s₂ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((b ≫ Linr (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op) ×ₘ
        Linr (Δ[0] : SSet.{u + 1}) Δ[0]) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (b ×ₘ Linr (Δ[0] : SSet.{u + 1}) Δ[0]) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (Linr (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op ×ₘ
        𝟙 (LJ (Δ[0] : SSet.{u + 1}) Δ[0])) := by
    rw [joinMap_comp, Category.comp_id]
  dsimp only [reindex]
  rw [s₁, Category.assoc, reassoc_of%
    (LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator (index n)
      (Δ[0] : SSet.{u + 1}) Δ[0]), joinMap_comp_assoc, Category.comp_id, Category.id_comp, s₂,
    Category.assoc, reassoc_of%
    (LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator
      (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op (LJ (Δ[0] : SSet.{u + 1}) Δ[0])),
    reassoc_of% n₁, reassoc_of% n₃, inr_comp_joinOpIso_inv, joinMap_comp_assoc]
  simp only [Category.comp_id]
  have s₃ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (b ×ₘ ((stdSimplex.opIso ⦋0⦌).inv ≫
      opFunctor.map (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]))) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (b ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ opFunctor.map (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])) := by
    rw [joinMap_comp, Category.comp_id]
  rw [inr_comp_g, s₃, Category.assoc, reassoc_of% (mapOp_comp_joinOpIso_inv
    (∂Δ[n + 1] : SSet.{u + 1}) (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])),
    CategoryTheory.Functor.map_comp]

private theorem stdSimplex_one_endo_eq_id (φ : (Δ[1] : SSet.{u}) ⟶ Δ[1]) [IsIso φ] :
    φ = 𝟙 _ := by
  obtain ⟨ψ, rfl⟩ := stdSimplex.{u}.map_surjective φ
  have : IsIso ψ := isIso_of_fully_faithful stdSimplex.{u} ψ
  rw [SimplexCategory.eq_id_of_isIso ψ, CategoryTheory.Functor.map_id]

private theorem phi_eq_id :
    (LStd 0 0).inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u + 1})
        (Δ[0] : SSet.{u + 1})).inv ≫
      opFunctor.map (LStd 0 0).hom ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv ≫
      opFunctorCompOpFunctorIso.hom.app (Δ[1] : SSet.{u + 1}) = 𝟙 _ := by
  let e : (Δ[0 + 0 + 1] : SSet.{u + 1}) ≅ Δ[1] := (LStd 0 0).symm ≪≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
      (Iso.prod (stdSimplex.opIso ⦋0⦌).symm (stdSimplex.opIso ⦋0⦌).symm) ≪≫
    (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u + 1})
      (Δ[0] : SSet.{u + 1})).symm ≪≫
    opFunctor.mapIso (LStd 0 0) ≪≫ opFunctor.mapIso (stdSimplex.opIso ⦋1⦌).symm ≪≫
    opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u + 1})
  exact stdSimplex_one_endo_eq_id e.hom

private theorem const_eq_from_comp {X : SSet.{u}} (Z : SSet.{u}) (x : X _⦋0⦌) :
    (SSet.const x : Z ⟶ X) = stdSimplex.isTerminalObj₀.from Z ≫ SSet.yonedaEquiv.symm x := by
  rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem exists_const_of_factor {X : SSet.{u + 1}}
    (g : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[0] : SSet.{u + 1}).op) (h : (Δ[0] : SSet.{u + 1}).op ⟶ X) :
    ∃ w, g ≫ h = SSet.const w := by
  refine ⟨SSet.yonedaEquiv ((stdSimplex.opIso ⦋0⦌).inv ≫ h), ?_⟩
  have hg : g = stdSimplex.isTerminalObj₀.from _ ≫ (stdSimplex.opIso ⦋0⦌).inv := by
    have h₁ : g ≫ (stdSimplex.opIso ⦋0⦌).hom = stdSimplex.isTerminalObj₀.from _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hc : (stdSimplex.opIso ⦋0⦌).inv ≫ h =
      SSet.const (SSet.yonedaEquiv ((stdSimplex.opIso ⦋0⦌).inv ≫ h)) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [hg, Category.assoc]
  conv_lhs => rw [hc]
  rw [SSet.comp_const]

/-- The vertex `x` of the index shape `Δ⁰ᵒᵖ ⋆ ∂Δ[n + 1]ᵒᵖ`. -/
private abbrev leftVertex : (index n) _⦋0⦌ :=
  SSet.yonedaEquiv ((stdSimplex.opIso ⦋0⦌).inv ≫
    Linl (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op)

/-- **The edge of the sphere cocone from `x` to the outer cone point is `f`.** -/
private theorem baseEdge_sphereCoconeMap_leftVertex :
    CechTruncation.baseEdge (sphereCoconeMap f n) (leftVertex n) = f := by
  let d := chooseSphereCotensorData f n
  have hk : (SSet.const (leftVertex n) : (Δ[0] : SSet.{u + 1}) ⟶ index n) =
      (stdSimplex.opIso ⦋0⦌).inv ≫
        Linl (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hc : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
      Linl (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1})) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      coneMap f n = (LStd 0 0).hom ≫ edgeOp f := by
    have h₁ : (simplicialOvercategoryHomEquiv (base f) Δ[0]
        (((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          Linl (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1})) ≫ d.κ)).val =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          Linl (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1})) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        coneMap f n :=
      simplicialOvercategoryHomEquiv_naturality _ _ _
    have hs : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ×ₘ
        𝟙 (∂Δ[n + 1] : SSet.{u + 1})) ≫ d.κ = SSet.const (overcategoryVertex (opEdgeOf f)) :=
      d.hconst.source
    have hn := LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
      (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) (𝟙 (∂Δ[n + 1] : SSet.{u + 1}))
    have h₂ : ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
        Linl (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1})) ≫ d.κ =
        SSet.const (overcategoryVertex (opEdgeOf f)) := by
      rw [← hn, Category.assoc, hs, SSet.comp_const]
    rw [← h₁, h₂, ← SSet.yonedaEquiv_symm_zero, ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex]
    change _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (edgeOp f)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  change (LStd 0 0).inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((SSet.const (leftVertex n) ≫
    Linl (index n) (Δ[0] : SSet.{u + 1})) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ sphereCoconeMap f n = f
  rw [hk, sphereCoconeMap, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _), mapInlInl_reindex]
  simp only [Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, hc, CategoryTheory.Functor.map_comp, edgeOp,
    CategoryTheory.Functor.map_comp]
  have hnat := opFunctorCompOpFunctorIso.hom.naturality f
  simp only [Category.assoc]
  erw [hnat]
  rw [reassoc_of% phi_eq_id]
  rfl

/-- **The edges of the sphere cocone from the copies of `y` to the outer cone point are
constant.** -/
private theorem exists_baseEdge_sphereCoconeMap_rightVertex
    (b : (Δ[0] : SSet.{u + 1}) ⟶ (∂Δ[n + 1] : SSet.{u + 1}).op) :
    ∃ w, CechTruncation.baseEdge (sphereCoconeMap f n)
      (SSet.yonedaEquiv (b ≫ Linr (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op)) =
        SSet.const w := by
  let d := chooseSphereCotensorData f n
  have hk : (SSet.const (SSet.yonedaEquiv (b ≫
      Linr (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op)) :
        (Δ[0] : SSet.{u + 1}) ⟶ index n) =
      b ≫ Linr (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hs : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ×ₘ
      𝟙 (∂Δ[n + 1] : SSet.{u + 1})) ≫ d.κ = SSet.const (overcategoryVertex (opEdgeOf f)) :=
    d.hconst.source
  have hπ : Linl (shape n) (Δ[0] : SSet.{u + 1}) ≫ coneMap f n =
      d.κ ≫ simplicialOvercategoryProjection (base f) :=
    (simplicialOvercategoryProjection_homEquiv (base f) d.κ).symm
  change ∃ w, (LStd 0 0).inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((SSet.const _ ≫
    Linl (index n) (Δ[0] : SSet.{u + 1})) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ sphereCoconeMap f n =
      SSet.const w
  rw [hk, sphereCoconeMap, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _), mapInrInl_reindex]
  simp only [Category.assoc]
  have h₁ : (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ×ₘ
      𝟙 (∂Δ[n + 1] : SSet.{u + 1})) ≫ d.κ) ≫ simplicialOvercategoryProjection (base f) =
      SSet.const ((simplicialOvercategoryProjection (base f)).app (op ⦋0⦌)
        (overcategoryVertex (opEdgeOf f))) := by
    rw [hs, SSet.const_comp]
  have key : (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ×ₘ
      𝟙 (∂Δ[n + 1] : SSet.{u + 1})) ≫ Linl (shape n) (Δ[0] : SSet.{u + 1})) ≫ coneMap f n =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm
        ((simplicialOvercategoryProjection (base f)).app (op ⦋0⦌)
          (overcategoryVertex (opEdgeOf f))) := by
    rw [Category.assoc, hπ, ← const_eq_from_comp, ← h₁, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, key, CategoryTheory.Functor.map_comp]
  simp only [← Category.assoc]
  rw [Category.assoc]
  exact exists_const_of_factor _ _

private theorem small_index : FunctorToTypes.Small.{u} (index.{u} n) := by
  have h₀ : FunctorToTypes.Small.{u}
      (simplicialJoin (∂Δ[n + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) :=
    small_boundary_rightCone n
  have h₁ : FunctorToTypes.Small.{u}
      (simplicialJoin (∂Δ[n + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).op :=
    fun m ↦ h₀ (op (SimplexCategory.rev.obj m.unop))
  intro d
  exact @small_of_injective _ _ (h₁ d) ((LeanFormalizations.Quasicategories.simplicialJoinOpIso
    (∂Δ[n + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).inv.app d)
    ((mono_iff_injective _).1 inferInstance)

private theorem isWeaklyContractible_index : IsWeaklyContractible (index.{u} n) := by
  let e : LJ (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}).op ≅ index n :=
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
      (Iso.prod (stdSimplex.opIso ⦋0⦌).symm (Iso.refl _))
  refine (isWeaklyContractible_iff_of_iso e).1 ?_
  exact isWeaklyContractible_of_anodyne_vertex (Linl (Δ[0] : SSet.{u + 1}) _)
    (LeanFormalizations.Quasicategories.leftAnodyneExtensions_le_anodyneExtensions _
      (LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point _))

private theorem isIso_homMk_congr {C : SSet.{u}} {a b a' b' : C _⦋0⦌} {e : Edge a b}
    {e' : Edge a' b'} (h : e.edge = e'.edge) (he : IsIso (homMk e)) : IsIso (homMk e') := by
  have ha : a = a' := by rw [← e.src_eq, h, e'.src_eq]
  have hb : b = b' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  subst ha; subst hb
  rwa [show e' = e from Edge.ext h.symm]

private theorem arrow_mk_homMk_congr {C : SSet.{u}} {a b a' b' : C _⦋0⦌} {e : Edge a b}
    {e' : Edge a' b'} (h : e.edge = e'.edge) : Arrow.mk (homMk e) = Arrow.mk (homMk e') := by
  have ha : a = a' := by rw [← e.src_eq, h, e'.src_eq]
  have hb : b = b' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  subst ha; subst hb
  rw [show e' = e from Edge.ext h.symm]

private theorem isMonomorphism_congr {C : SSet.{u}} [C.Quasicategory] {a b a' b' : C _⦋0⦌}
    {e : Edge a b} {e' : Edge a' b'} (h : e.edge = e'.edge) (he : IsMonomorphism e) :
    IsMonomorphism e' := by
  have ha : a = a' := by rw [← e.src_eq, h, e'.src_eq]
  have hb : b = b' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  subst ha; subst hb
  rwa [show e' = e from Edge.ext h.symm]

end SphereLiftCocone

local notation "Linr" => LeanFormalizations.Quasicategories.simplicialJoinInr

open SphereLiftCocone in
/-- **Sphere folds of monomorphisms are base changes of them (the key step of HTT Proposition
6.2.2.7).** Let `i : x ⟶ y` be a monomorphism of presheaves. The sphere lifting arrow
`sphereLiftArrow i (n + 1)` is the fold `x ⊔ (∂Δ[n + 1] copies of y) ⟶ y`. Its pullback along `i`
is an equivalence onto `x`: the base change of the colimit cocone along `i` is a diagram of copies
of `x` (one is `x ×_y x ≃ x` since `i` is a monomorphism), so its colimit is `x` itself
(`SlicePullback.isIso_apex_of_isColimitDiagram`). -/
theorem sphereBaseChange_of_isMonomorphism {A : SSet.{u}} [A.Quasicategory]
    (i : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A) (hi : IsMonomorphism (coveringEdge i)) (n : ℕ) :
    SphereBaseChange i n := by
  let Φ := sphereCoconeMap i n
  have : FunctorToTypes.Small.{u} (index n) := small_index n
  have hU : HasUniversalColimitsOfShape (index n) (presheaves A) :=
    functorSpaces_hasSmallUniversalColimits _ _
  have hColim : ∀ d : index n ⟶ presheaves A, ∃ c, IsInfinityColimit d c := fun p ↦ by
    obtain ⟨t, ht, h⟩ := exists_colimitDiagram_functorSpaces p
    subst ht
    exact ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨t, rfl⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩
  have hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin (index n) Δ[0]) Δ[0] ≫ Φ) :=
    isColimitDiagram_inl i n
  have hE₂ : CechTruncation.baseEdge Φ (leftVertex n) = i :=
    baseEdge_sphereCoconeMap_leftVertex i n
  have hE₁ : CechTruncation.apexEdge Φ = sphereLiftArrow i (n + 1) := apexEdge_sphereCoconeMap i n
  let e := CechTruncation.baseEdgeToTarget Φ (leftVertex n)
  have he_edge : e.edge = (coveringEdge i).edge := by
    change SSet.yonedaEquiv (CechTruncation.baseEdge Φ (leftVertex n)) = SSet.yonedaEquiv i
    rw [hE₂]
  have he : IsMonomorphism e := isMonomorphism_congr he_edge.symm hi
  obtain ⟨P⟩ := nonempty_slicePullback hU.1 e
  have hk (k : (index n) _⦋0⦌) : IsIso (homMk (overVertexEdgeStruct _
      (P.functor.app (op ⦋0⦌) (CechTruncation.base Φ k)))) := by
    rcases simplicialJoin_vertex_cases (SSet.yonedaEquiv.symm k) with ⟨y, hy⟩ | ⟨z, hz⟩
    · have hy' : y = (stdSimplex.opIso ⦋0⦌).inv := by
        rw [← Iso.comp_hom_eq_id]
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hk' : k = leftVertex n := by
        have h := congrArg SSet.yonedaEquiv hy
        rw [Equiv.apply_symm_apply] at h
        rw [h, hy']
        rfl
      subst hk'
      rw [CechTruncation.base_eq_overcategoryVertex]
      exact P.isIso_overVertexEdgeStruct_functor_of_isMonomorphism hU.1 he
    · have hk' : k = SSet.yonedaEquiv
          (z ≫ Linr (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op) := by
        have h := congrArg SSet.yonedaEquiv hz
        rw [Equiv.apply_symm_apply] at h
        rw [h]
        rfl
      subst hk'
      obtain ⟨w, hw⟩ := exists_baseEdge_sphereCoconeMap_rightVertex i n z
      have hbc : IsIso (homMk (overVertexEdgeStruct (CechTruncation.target Φ)
          (CechTruncation.base Φ (SSet.yonedaEquiv
            (z ≫ Linr (Δ[0] : SSet.{u + 1}).op (∂Δ[n + 1] : SSet.{u + 1}).op))))) := by
        refine isIso_homMk_congr (e := Edge.id w) ?_
          (by rw [HomotopyCategory.homMk_id]; infer_instance)
        rw [CechTruncation.base_eq_overcategoryVertex, overVertexEdgeStruct_overcategoryVertex]
        change _ = SSet.yonedaEquiv (CechTruncation.baseEdge (sphereCoconeMap i n) _)
        rw [hw, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
          stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      exact IsPullbackSquare.isIso_homMk_left_of_isIso_right (P.isPullbackSquare_objectSquare _)
        ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor _, (P.objectSquare_zero _).symm,
          (P.objectSquare_one _).symm, P.yonedaEquiv_symm_overVertexEdgeStruct _⟩ hbc
  have hApex := P.isIso_apex_of_isColimitDiagram hU hColim (isWeaklyContractible_index n) hΦ hk
  have ht : (presheaves A).δ 1 (SSet.yonedaEquiv (CechTruncation.baseEdge Φ (leftVertex n))) =
      edgeSource i := by
    rw [← e.src_eq, he_edge, (coveringEdge i).src_eq]
  have hz : CechTruncation.target Φ = edgeTarget (sphereLiftArrow i (n + 1)) := by
    rw [← (CechTruncation.apexEdgeToTarget Φ).tgt_eq]
    change (presheaves A).δ 0 (SSet.yonedaEquiv (CechTruncation.apexEdge (sphereCoconeMap i n))) = _
    rw [hE₁]
    exact (coveringEdge (sphereLiftArrow i (n + 1))).tgt_eq
  have hb : (simplicialOvercategoryProjection (SSet.const (CechTruncation.target Φ))).app (op ⦋0⦌)
      (CechTruncation.apex Φ) = edgeSource (sphereLiftArrow i (n + 1)) := by
    rw [CechTruncation.apex_eq_overcategoryVertex, simplicialOvercategoryProjection_overcategoryVertex]
    change (presheaves A).δ 1 (SSet.yonedaEquiv (CechTruncation.apexEdge (sphereCoconeMap i n))) = _
    rw [hE₁]
    exact (coveringEdge (sphereLiftArrow i (n + 1))).src_eq
  have hbc : (overVertexEdgeStruct (CechTruncation.target Φ) (CechTruncation.apex Φ)).edge =
      (coveringEdge (sphereLiftArrow i (n + 1))).edge := by
    rw [CechTruncation.apex_eq_overcategoryVertex, overVertexEdgeStruct_overcategoryVertex]
    change SSet.yonedaEquiv (CechTruncation.apexEdge (sphereCoconeMap i n)) = _
    rw [hE₁]
    rfl
  refine ⟨P.objectSquare (CechTruncation.apex Φ), _,
    (overVertexEdgeStruct _ (P.functor.app (op ⦋0⦌) (CechTruncation.apex Φ))).ofEq rfl ht,
    (P.edge (CechTruncation.apex Φ)).ofEq rfl hb, e.ofEq ht hz,
    (overVertexEdgeStruct (CechTruncation.target Φ) (CechTruncation.apex Φ)).ofEq hb hz,
    arrow_mk_homMk_congr he_edge, congrArg homMk (Edge.ext hbc),
    P.isPullbackSquare_objectSquare _,
    ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor _, (P.objectSquare_zero _).symm,
      (P.objectSquare_one _).symm, P.yonedaEquiv_symm_overVertexEdgeStruct _⟩,
    isIso_homMk_congr (e := overVertexEdgeStruct _
      (P.functor.app (op ⦋0⦌) (CechTruncation.apex Φ))) rfl hApex⟩

namespace SphereLiftCocone

end SphereLiftCocone

end

end HigherToposTheory
