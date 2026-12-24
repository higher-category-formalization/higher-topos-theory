module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndPushouts
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndWeakEquivalences
public import HigherToposTheory.Chapter1.HomotopyPushout
public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndWeakEquivalences

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {D : SmallSimplicialCategory.{u}}

local notation "C" => MarkedSimplicialPresheafDiagram D

/-- Mapping into a projectively fibrant marked diagram takes a
projective homotopy pushout of cofibrant marked diagrams to a homotopy
Cartesian square of the original sharply parametrized mapping spaces. -/
theorem isHomotopyCartesian_markedSharpEnd_of_isHomotopyPushout [ModelCategory C]
    (hC : cofibrations C = projectiveCofibrations D)
    (hF : fibrations C = projectiveFibrations D)
    (Z : C) [IsFibrant Z]
    {A B C' P : C} [IsCofibrant A] [IsCofibrant B] [IsCofibrant C'] [IsCofibrant P]
    {f : A ⟶ B} {g : A ⟶ C'} {l : B ⟶ P} {r : C' ⟶ P}
    {sq : CommSq f g l r} (h : IsHomotopyPushout sq) :
    IsHomotopyCartesian (markedSharpEndPrecomp l Z) (markedSharpEndPrecomp r Z)
      (markedSharpEndPrecomp f Z) (markedSharpEndPrecomp g Z) := by
  let T := markedSharpEndSourceFunctor Z
  let S := CofibrantSpanResolution.ofSpan f g
  let q := S.comparison sq
  let hZ : projectiveFibrations D (terminal.from Z) := hF ▸ mem_fibrations _
  let : IsCofibrant S.apex := S.cofibrant_apex
  let : Cofibration S.i := S.cofibration_i
  let : Cofibration S.j := S.cofibration_j
  let : IsCofibrant S.left := isCofibrant_of_cofibration S.i
  let : IsCofibrant S.right := isCofibrant_of_cofibration S.j
  let : IsCofibrant (pushout S.i S.j) :=
    isCofibrant_of_cofibration (pushout.inl S.i S.j)
  let : WeakEquivalence S.π := S.weakEquivalence_π
  let : WeakEquivalence S.π₀ := S.weakEquivalence_π₀
  let : WeakEquivalence S.π₁ := S.weakEquivalence_π₁
  let : WeakEquivalence q := (isHomotopyPushout_iff sq S).1 h
  let : (T.obj (op A)).KanComplex := markedSharpDiagramEnd_kan_of_model hC hF Z A
  let : (T.obj (op B)).KanComplex := markedSharpDiagramEnd_kan_of_model hC hF Z B
  let : (T.obj (op C')).KanComplex := markedSharpDiagramEnd_kan_of_model hC hF Z C'
  let : (T.obj (op P)).KanComplex := markedSharpDiagramEnd_kan_of_model hC hF Z P
  let : (T.obj (op S.apex)).KanComplex := markedSharpDiagramEnd_kan_of_model hC hF Z S.apex
  let : (T.obj (op S.left)).KanComplex := markedSharpDiagramEnd_kan_of_model hC hF Z S.left
  let : (T.obj (op S.right)).KanComplex := markedSharpDiagramEnd_kan_of_model hC hF Z S.right
  let : Fibration (T.map S.i.op) :=
    fibration_markedSharpEndPrecomp S.i (hC ▸ mem_cofibrations _) Z hZ
  have w : CommSq (T.map l.op) (T.map r.op) (T.map f.op) (T.map g.op) :=
    ⟨by rw [← T.map_comp, ← T.map_comp, ← op_comp, ← op_comp, sq.w]⟩
  have h₀ : T.map S.π₀.op ≫ T.map S.i.op = T.map f.op ≫ T.map S.π.op := by
    rw [← T.map_comp, ← T.map_comp, ← op_comp, ← op_comp, S.i_π₀]
  have h₁ : T.map S.π₁.op ≫ T.map S.j.op = T.map g.op ≫ T.map S.π.op := by
    rw [← T.map_comp, ← T.map_comp, ← op_comp, ← op_comp, S.j_π₁]
  let Q := isPullback_markedSharpEndPrecomp (IsPushout.of_hasPushout S.i S.j) Z
  let a := T.map S.π₀.op
  let b := T.map S.π₁.op
  let c := T.map S.π.op
  let m := T.map q.op
  have hm : HasSimplicialHomotopyInverse m :=
    hasSimplicialHomotopyInverse_markedSharpEndPrecomp hC hF Z q
  have ha : HasSimplicialHomotopyInverse a :=
    hasSimplicialHomotopyInverse_markedSharpEndPrecomp hC hF Z S.π₀
  have hb : HasSimplicialHomotopyInverse b :=
    hasSimplicialHomotopyInverse_markedSharpEndPrecomp hC hF Z S.π₁
  have hc : HasSimplicialHomotopyInverse c :=
    hasSimplicialHomotopyInverse_markedSharpEndPrecomp hC hF Z S.π
  apply (isHomotopyCartesian_iff_of_kanCospan w a b c h₀ h₁ ha hb hc).2
  have hLeft : m ≫ T.map (pushout.inl S.i S.j).op = T.map l.op ≫ a := by
    change T.map q.op ≫ T.map (pushout.inl S.i S.j).op = T.map l.op ≫ T.map S.π₀.op
    rw [← T.map_comp, ← T.map_comp, ← op_comp, ← op_comp, S.inl_comparison]
  have hRight : m ≫ T.map (pushout.inr S.i S.j).op = T.map r.op ≫ b := by
    change T.map q.op ≫ T.map (pushout.inr S.i S.j).op = T.map r.op ≫ T.map S.π₁.op
    rw [← T.map_comp, ← T.map_comp, ← op_comp, ← op_comp, S.inr_comparison]
  have hQ : T.map (pushout.inl S.i S.j).op ≫ T.map S.i.op =
      T.map (pushout.inr S.i S.j).op ≫ T.map S.j.op := Q.w
  have hd : (T.map l.op ≫ a) ≫ T.map S.i.op = (T.map r.op ≫ b) ≫ T.map S.j.op := by
    calc
      (T.map l.op ≫ a) ≫ T.map S.i.op = m ≫ (T.map (pushout.inl S.i S.j).op ≫ T.map S.i.op) :=
        (congrArg (· ≫ T.map S.i.op) hLeft.symm).trans (Category.assoc _ _ _)
      _ = m ≫ (T.map (pushout.inr S.i S.j).op ≫ T.map S.j.op) := congrArg (m ≫ ·) hQ
      _ = (T.map r.op ≫ b) ≫ T.map S.j.op :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.map S.j.op) hRight)
  let d := pullback.lift (f := T.map S.i.op) (g := T.map S.j.op) (T.map l.op ≫ a) (T.map r.op ≫ b) hd
  have hEq : d = m ≫ Q.isoPullback.hom := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans
        (hLeft.symm.trans ((congrArg (m ≫ ·) Q.isoPullback_hom_fst.symm).trans (Category.assoc _ _ _).symm))
    · exact (pullback.lift_snd _ _ _).trans
        (hRight.symm.trans ((congrArg (m ≫ ·) Q.isoPullback_hom_snd.symm).trans (Category.assoc _ _ _).symm))
  change HasSimplicialHomotopyInverse d
  rw [hEq]
  exact hasSimplicialHomotopyInverse_comp_of_isIso m Q.isoPullback.hom hm

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
