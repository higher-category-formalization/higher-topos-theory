module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFatPresentation
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFree
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarEvaluatedCell
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D) (x : D)

private abbrev R := (restrict i).obj F
private abbrev E := extend i ⋙ evaluate x
private abbrev J := SemiSimplexCategory.toSimplexCategory

local instance : HasLimitsOfShape (Discrete WalkingPair) (MarkedSimplicialPresheafDiagram B) :=
  hasLimitsOfShape_of_markedValues

private theorem isIso_markedScalarExtend_barDegree (A : MarkedSSet.{u}) (n : ℕ) :
    IsIso ((markedScalarExtend i A).app ((markedBarSimplicialDiagram (R i F)).obj (op ⦋n⦌))) := by
  let F' := R i F
  let T := markedScalarFunctor A ⋙ extend i
  let U := extend i ⋙ markedScalarFunctor A
  let τ := markedScalarExtend i A
  let e := markedBarHorizontalFreeIso F' n
  let : HasColimitsOfShape (Discrete (Fin (n + 1) → B)) (MarkedSimplicialPresheafDiagram B) :=
    hasColimitsOfShape_of_markedValues
  let : IsIso (τ.app (markedBarDegree F' n)) := by
    unfold markedBarDegree
    exact isIso_markedScalarExtend_coproductFree i A (fun b : Fin (n + 1) → B ↦ b 0) (markedBarChain F' n)
  have h := τ.naturality e.hom
  change T.map e.hom ≫ τ.app _ = τ.app _ ≫ U.map e.hom at h
  let : IsIso (T.map e.hom ≫ τ.app ((markedBarSimplicialDiagram F').obj (op ⦋n⦌))) := h.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left (T.map e.hom) _

/-- Before evaluation, the literal marked left extension of a fat
cell is the original marked tensor of the extended coefficient. -/
def markedExtendedFatDiagramCellIso (p q : SemiSimplexCategory) :
    (extend i).obj (((markedFatBarBifunctor ((restrict i).obj F)).obj (op q)).obj p) ≅
      markedScalarDiagram (relativeFatWeight p.len)
        ((extend i).obj ((markedBarSimplicialDiagram ((restrict i).obj F)).obj (op ⦋q.len⦌))) := by
  let A := relativeFatWeight.{u} p.len
  let G := fatBarDegree (R i F) q
  letI : IsIso ((markedScalarExtend i A).app G) := isIso_markedScalarExtend_barDegree i F A q.len
  exact (extend i).mapIso (fatBarScalarCellIso (R i F) p q) ≪≫
    asIso ((markedScalarExtend i A).app G)

private theorem markedExtendedFatDiagramCellIso_hom (p q : SemiSimplexCategory) :
    (markedExtendedFatDiagramCellIso i F p q).hom =
      (extend i).map (fatBarScalarCellIso (R i F) p q).hom ≫
        (markedScalarExtend i (relativeFatWeight p.len)).app (fatBarDegree (R i F) q) := rfl

private def markedExtendedFatCellComparison (p q : SemiSimplexCategory) :
    (E i x).obj (fatBarCell (R i F) p q) ⟶ relativeFatWeight p.len ⊗ relativeFatValue i F x q.len := by
  let A := relativeFatWeight.{u} p.len
  let G := fatBarDegree (R i F) q
  let t := (markedScalarExtend i A).app G
  let a := (E i x).map (fatBarScalarCellIso (R i F) p q).hom
  let b := (evaluate x).map t
  change (E i x).obj (fatBarCell (R i F) p q) ⟶ (evaluate x).obj ((extend i ⋙ markedScalarFunctor A).obj G)
  exact a ≫ b

/-- The actual evaluated marked left extension of a fat cell retains
its sharp parameter and the original extended coefficient. -/
def markedExtendedFatCellIso (p q : SemiSimplexCategory) :
    (extend i ⋙ evaluate x).obj (((markedFatBarBifunctor ((restrict i).obj F)).obj (op q)).obj p) ≅
      relativeFatWeight p.len ⊗ relativeFatValue i F x q.len := by
  let A := relativeFatWeight.{u} p.len
  let G := fatBarDegree (R i F) q
  letI : IsIso ((markedScalarExtend i A).app G) := isIso_markedScalarExtend_barDegree i F A q.len
  letI : IsIso (markedExtendedFatCellComparison i F x p q) := by
    change IsIso ((E i x).map (fatBarScalarCellIso (R i F) p q).hom ≫
      (evaluate x).map ((markedScalarExtend i A).app G))
    infer_instance
  exact asIso (markedExtendedFatCellComparison i F x p q)

private theorem markedExtendedFatCellIso_hom (p q : SemiSimplexCategory) :
    (markedExtendedFatCellIso i F x p q).hom =
      (E i x).map (fatBarScalarCellIso (R i F) p q).hom ≫
        (evaluate x).map ((markedScalarExtend i (relativeFatWeight p.len)).app (fatBarDegree (R i F) q)) :=
  rfl

private theorem markedExtendedFatDiagramCellIso_evaluate (p q : SemiSimplexCategory) :
    (evaluate x).map (markedExtendedFatDiagramCellIso i F p q).hom =
      (markedExtendedFatCellIso i F x p q).hom := by
  rw [markedExtendedFatDiagramCellIso_hom, markedExtendedFatCellIso_hom, Functor.map_comp]
  rfl

private theorem markedExtendedFatCellIso_horizontal {p q : SemiSimplexCategory} (k : p ⟶ q)
    (r : SemiSimplexCategory) :
    (E i x).map (((markedFatBarBifunctor (R i F)).map k.op).app r) ≫
      (markedExtendedFatCellIso i F x r p).hom =
    (markedExtendedFatCellIso i F x r q).hom ≫
      (relativeFatWeight r.len ◁
        (E i x).map ((markedBarSimplicialDiagram (R i F)).map (J.map k).op)) := by
  let V := evaluate x
  let A := relativeFatWeight.{u} r.len
  let K := extend i
  let m := (markedBarSimplicialDiagram (R i F)).map (J.map k).op
  let τ := markedScalarExtend i A
  have h := τ.naturality m
  change K.map (markedScalarMap A m) ≫ τ.app _ = τ.app _ ≫ markedScalarMap A (K.map m) at h
  rw [markedExtendedFatCellIso_hom, markedExtendedFatCellIso_hom, ← Category.assoc, ← Functor.map_comp,
    fatBarScalarCellIso_hom_horizontal, Functor.map_comp, Category.assoc, Category.assoc]
  apply congrArg ((E i x).map (fatBarScalarCellIso (R i F) r q).hom ≫ ·)
  change V.map (K.map (markedScalarMap A m)) ≫ V.map (τ.app _) =
    V.map (τ.app _) ≫ A ◁ V.map (K.map m)
  change _ = _ ≫ A ◁ component (K.map m) x
  rw [← markedScalarMap_component A (K.map m) x]
  change V.map (K.map (markedScalarMap A m)) ≫ V.map (τ.app _) =
    V.map (τ.app _) ≫ V.map (markedScalarMap A (K.map m))
  rw [← V.map_comp, ← V.map_comp]
  exact congrArg V.map h

private theorem markedExtendedFatCellIso_weight {p q : SemiSimplexCategory} (k : p ⟶ q)
    (r : SemiSimplexCategory) :
    (E i x).map (((markedFatBarBifunctor (R i F)).obj (op r)).map k) ≫
      (markedExtendedFatCellIso i F x q r).hom =
    (markedExtendedFatCellIso i F x p r).hom ≫
      (sharp.map (stdSimplex.map (J.map k)) ▷ relativeFatValue i F x r.len) := by
  let V := evaluate x
  let K := extend i
  let G := fatBarDegree (R i F) r
  let m := cellWeightMap k
  let τ := markedScalarExtend i (relativeFatWeight p.len)
  let τ' := markedScalarExtend i (relativeFatWeight q.len)
  have h := markedScalarExtend_parameter i (relativeFatWeight p.len) m G
  rw [markedExtendedFatCellIso_hom, markedExtendedFatCellIso_hom, ← Category.assoc, ← Functor.map_comp,
    fatBarScalarCellIso_hom_weight, Functor.map_comp, Category.assoc, Category.assoc]
  apply congrArg ((E i x).map (fatBarScalarCellIso (R i F) p r).hom ≫ ·)
  change V.map (K.map (markedScalarDiagramMapParameter G m)) ≫ V.map (τ'.app G) =
    V.map (τ.app G) ≫ m ▷ (K.obj G).value x
  rw [← markedScalarDiagramMapParameter_component (K.obj G) m x]
  change V.map (K.map (markedScalarDiagramMapParameter G m)) ≫ V.map (τ'.app G) =
    V.map (τ.app G) ≫ V.map (markedScalarDiagramMapParameter (K.obj G) m)
  rw [← V.map_comp, ← V.map_comp]
  exact congrArg V.map h

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
