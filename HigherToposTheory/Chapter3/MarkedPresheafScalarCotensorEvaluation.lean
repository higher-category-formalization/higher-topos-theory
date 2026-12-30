module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarCotensorAdjunction
public import HigherToposTheory.Chapter3.MarkedPresheafScalarFreeEvaluation
public import Mathlib.CategoryTheory.Adjunction.Mates
import all HigherToposTheory.Chapter3.MarkedPresheafScalarFreeEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedEvaluationFree
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}}

local notation "D" => MarkedSimplicialPresheafDiagram B

private theorem scalarFreeEvaluation_natural_coeff (b : B) (W : MarkedSSet.{u})
    {M N : MarkedSSet.{u}} (p : M ⟶ N) :
    markedScalarMap W ((freeMarkedEvaluation b).map p) ≫ (markedScalarFreeEvaluationIso b W N).hom =
      (markedScalarFreeEvaluationIso b W M).hom ≫ (freeMarkedEvaluation b).map (W ◁ p) := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  let L := freeMarkedEvaluation b
  change E.map (_ ≫ _) = E.map (_ ≫ _)
  rw [E.map_comp, E.map_comp]
  change component (markedScalarMap W (L.map p)) x ≫ component (scalarFreeEvaluationHom b W N) x =
    component (scalarFreeEvaluationHom b W M) x ≫ component (L.map (W ◁ p)) x
  have hp := freeMarkedEvaluation_map_component b x p
  have hq := freeMarkedEvaluation_map_component b x (W ◁ p)
  change component (L.map p) x ≫ 𝟙 _ = 𝟙 _ ≫ sharpHom x b ◁ p at hp
  change component (L.map (W ◁ p)) x ≫ 𝟙 _ = 𝟙 _ ≫ sharpHom x b ◁ (W ◁ p) at hq
  rw [Category.comp_id, Category.id_comp] at hp hq
  rw [markedScalarMap_component, scalarFreeEvaluationHom, component_ofMarkedComponents,
    scalarFreeEvaluationHom, component_ofMarkedComponents, hp, hq]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨w, h, m⟩
  rfl

private def markedScalarFreeEvaluationNatIso (b : B) (W : MarkedSSet.{u}) :
    freeMarkedEvaluation b ⋙ markedScalarFunctor W ≅ tensorLeft W ⋙ freeMarkedEvaluation b :=
  NatIso.ofComponents (markedScalarFreeEvaluationIso b W) (fun p ↦
    scalarFreeEvaluation_natural_coeff b W p)

/-- Evaluating the actual right adjoint to the marked scalar functor
gives the original pointwise marked internal Hom. -/
def markedScalarCotensorEvaluationIso (W : MarkedSSet.{u}) (b : B) :
    markedScalarCotensorFunctor W ⋙ evaluate b ≅ evaluate b ⋙ ihom W :=
  conjugateIsoEquiv ((freeMarkedEvaluationAdjunction b).comp (markedScalarCotensorAdjunction W))
    ((ihom.adjunction W).comp (freeMarkedEvaluationAdjunction b))
    (markedScalarFreeEvaluationNatIso b W).symm

/-- The map of marked scalar functors induced by a map of parameters. -/
def markedScalarParameter {W W' : MarkedSSet.{u}} (p : W ⟶ W') :
    markedScalarFunctor W (C := B) ⟶ markedScalarFunctor W' where
  app := markedScalarFunctorMapParameter p
  naturality _ _ f := markedScalarMap_comm W p f

/-- The original contravariance of the marked cotensor in its parameter. -/
def markedScalarCotensorParameter {W W' : MarkedSSet.{u}} (p : W ⟶ W') :
    markedScalarCotensorFunctor W' (B := B) ⟶ markedScalarCotensorFunctor W :=
  conjugateEquiv (markedScalarCotensorAdjunction W') (markedScalarCotensorAdjunction W)
    (markedScalarParameter p)

private theorem conjugate_comparison_square {C E : Type*} [Category* C] [Category* E]
    {L₀ L₁ M₀ M₁ : C ⥤ E} {R₀ R₁ S₀ S₁ : E ⥤ C}
    (a₀ : L₀ ⊣ R₀) (a₁ : L₁ ⊣ R₁) (b₀ : M₀ ⊣ S₀) (b₁ : M₁ ⊣ S₁)
    (e₀ : L₀ ≅ M₀) (e₁ : L₁ ≅ M₁) (l : L₀ ⟶ L₁) (m : M₀ ⟶ M₁)
    (h : l ≫ e₁.hom = e₀.hom ≫ m) :
    conjugateEquiv a₁ a₀ l ≫ conjugateEquiv a₀ b₀ e₀.inv =
      conjugateEquiv a₁ b₁ e₁.inv ≫ conjugateEquiv b₁ b₀ m := by
  have h' : e₀.inv ≫ l = m ≫ e₁.inv := by
    apply (cancel_mono e₁.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]
  rw [conjugateEquiv_comp, conjugateEquiv_comp, h']

/-- Under evaluation, cotensor restriction is the actual precomposition
map of the pointwise marked internal Hom. -/
theorem markedScalarCotensorEvaluationIso_parameter {W W' : MarkedSSet.{u}} (p : W ⟶ W')
    (b : B) (G : D) :
    (evaluate b).map ((markedScalarCotensorParameter p).app G) ≫
      (markedScalarCotensorEvaluationIso W b).hom.app G =
    (markedScalarCotensorEvaluationIso W' b).hom.app G ≫ (pre p).app ((evaluate b).obj G) := by
  let d := freeMarkedEvaluationAdjunction b
  let a := markedScalarCotensorAdjunction W (B := B)
  let a' := markedScalarCotensorAdjunction W' (B := B)
  let c := ihom.adjunction W
  let c' := ihom.adjunction W'
  let e := markedScalarFreeEvaluationNatIso b W
  let e' := markedScalarFreeEvaluationNatIso b W'
  let l := Functor.whiskerLeft (freeMarkedEvaluation b) (markedScalarParameter (B := B) p)
  let m := Functor.whiskerRight ((tensoringLeft MarkedSSet).map p) (freeMarkedEvaluation b)
  have h : l ≫ e'.hom = e.hom ≫ m := by
    ext M
    exact markedScalarFreeEvaluationIso_naturality b W M p
  have hl := conjugateEquiv_whiskerLeft a' a d (markedScalarParameter (B := B) p)
  have hm := conjugateEquiv_whiskerRight c' c d ((tensoringLeft MarkedSSet).map p)
  have hSquare := conjugate_comparison_square (d.comp a) (d.comp a') (c.comp d) (c'.comp d)
    e e' l m h
  have hp := congrArg (fun t ↦ t.app G) (hl ▸ hm ▸ hSquare)
  exact hp

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
