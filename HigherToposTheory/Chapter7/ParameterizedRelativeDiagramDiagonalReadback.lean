module

public import HigherToposTheory.Chapter7.RelativeDiagramCoreBaseChange
public import HigherToposTheory.Chapter7.RelativeDiagramDiagonalProduct
public import HigherToposTheory.Chapter6.GeometricMorphismDuality
import all HigherToposTheory.Chapter2.ProductSimplexTests

/-! The index diagonal of the actual opposite parameterized family is the product
of the fixed opposite index diagonal with the opposite parameter. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.BisimplicialDiagonal LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem opTensorIso_whiskerRight {J S X : SSet.{u}} (q : J ⟶ S) :
    (opTensorIso J X).hom ≫ (opFunctor.map q ▷ X.op) =
      opFunctor.map (q ▷ X) ≫ (opTensorIso S X).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerRight_fst, opTensorIso, lift_fst_assoc, lift_fst,
      ← CategoryTheory.Functor.map_comp, whiskerRight_fst]
  · simp only [Category.assoc, whiskerRight_snd, opTensorIso, lift_snd, ← CategoryTheory.Functor.map_comp,
      whiskerRight_snd]

/-- Moving the entire presheaf parameter outside the native relative-core diagonal gives
one isomorphism compatible with the original opposite site projection and total evaluation. -/
theorem exists_parameterizedRelativeDiagramDiagonalProduct {J S X : SSet.{u}} (q : J ⟶ S)
    (hq : IsCocartesianFibration q) (hqX : IsCocartesianFibration (q ▷ X)) :
    let h : IsCartesianFibration (opFunctor.map q) := hq
    let hX : IsCartesianFibration (opFunctor.map (q ▷ X)) := hqX
    let D := diagonal.obj (relativeDiagramCoreSimplicialDiagram h)
    let DX := diagonal.obj (relativeDiagramCoreSimplicialDiagram hX)
    ∃ i : DX ≅ D ⊗ X.op,
      i.hom ≫ (relativeDiagramCoreDiagonalProjection h ▷ X.op) =
        relativeDiagramCoreDiagonalProjection hX ≫ (opTensorIso S X).hom ∧
      i.hom ≫ (relativeDiagramCoreDiagonalEvaluation h ▷ X.op) =
        relativeDiagramCoreDiagonalEvaluation hX ≫ (opTensorIso J X).hom := by
  intro h hX D DX
  let HP : IsCartesianFibration (opFunctor.map q ▷ X.op) :=
    isCartesianFibration_of_isPullback (isPullback_whiskerRight_fst (T := X.op) (opFunctor.map q)).flip h
  have hIso : IsPullback (opTensorIso J X).hom (opFunctor.map (q ▷ X))
      (opFunctor.map q ▷ X.op) (opTensorIso S X).hom :=
    IsPullback.of_horiz_isIso ⟨opTensorIso_whiskerRight q⟩
  let m := diagonal.map (relativeDiagramCoreSimplicialBaseChange hIso HP)
  have hD : IsPullback m (relativeDiagramCoreDiagonalProjection hX)
      (relativeDiagramCoreDiagonalProjection HP) (opTensorIso S X).hom :=
    isPullback_relativeDiagramCoreDiagonalBaseChange hIso HP
  let : IsIso m := hD.isIso_fst_of_isIso
  obtain ⟨i, hi, he⟩ := exists_relativeDiagramCoreDiagonal_parameterProduct h X.op HP
  refine ⟨asIso m ≪≫ i, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, hi]
    exact hD.w
  · rw [Iso.trans_hom, Category.assoc, he]
    exact relativeDiagramCoreDiagonalEvaluation_baseChange hIso HP

set_option backward.isDefEq.respectTransparency false in
private theorem opTensorIso_double (A B : SSet.{u}) :
    opFunctor.map (opTensorIso A B).hom ≫ (opTensorIso A.op B.op).hom ≫
        ((opFunctorCompOpFunctorIso.app A).hom ⊗ₘ (opFunctorCompOpFunctorIso.app B).hom) =
      (opFunctorCompOpFunctorIso.app (A ⊗ B)).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, tensorHom_fst, opTensorIso, lift_fst_assoc]
    exact opFunctorCompOpFunctorIso.hom.naturality (fst A B)
  · simp only [Category.assoc, tensorHom_snd, opTensorIso, lift_snd_assoc]
    exact opFunctorCompOpFunctorIso.hom.naturality (snd A B)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_op_parameterProductEvaluation {D DX J X : SSet.{u}}
    {e : D ⟶ J.op} {g : DX ⟶ (J ⊗ X).op} (i : DX ≅ D ⊗ X.op)
    (h : i.hom ≫ (e ▷ X.op) = g ≫ (opTensorIso J X).hom) :
    ∃ j : DX.op ≅ D.op ⊗ X,
      opFunctor.map g ≫ (opFunctorCompOpFunctorIso.app (J ⊗ X)).hom =
        j.hom ≫ ((opFunctor.map e ≫ (opFunctorCompOpFunctorIso.app J).hom) ▷ X) := by
  let ηJ : J.op.op ⟶ J := (opFunctorCompOpFunctorIso.app J).hom
  let ηX : X.op.op ⟶ X := (opFunctorCompOpFunctorIso.app X).hom
  let j := opFunctor.mapIso i ≪≫ opTensorIso D X.op ≪≫
    whiskerLeftIso D.op (opFunctorCompOpFunctorIso.app X)
  have hl : (opFunctor.map e ▷ X.op.op) ≫ (ηJ ⊗ₘ ηX) =
      (D.op ◁ ηX) ≫ ((opFunctor.map e ≫ ηJ) ▷ X) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, whiskerRight_fst_assoc, whiskerRight_fst,
        whiskerLeft_fst_assoc]
    · simp only [Category.assoc, tensorHom_snd, whiskerRight_snd_assoc, whiskerRight_snd, whiskerLeft_snd]
  have hh := congrArg (fun k ↦ opFunctor.map k ≫ (opTensorIso J.op X.op).hom ≫ (ηJ ⊗ₘ ηX)) h
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at hh
  rw [← Category.assoc (opFunctor.map (e ▷ X.op)), ← opTensorIso_whiskerRight e,
    Category.assoc, hl, opTensorIso_double] at hh
  refine ⟨j, ?_⟩
  change opFunctor.map g ≫ (opFunctorCompOpFunctorIso.app (J ⊗ X)).hom =
    (opFunctor.map i.hom ≫ (opTensorIso D X.op).hom ≫ (D.op ◁ ηX)) ≫ ((opFunctor.map e ≫ ηJ) ▷ X)
  simpa only [Category.assoc] using hh.symm

set_option backward.isDefEq.respectTransparency false in
/-- On the fixed native index diagonal and over the complete presheaf parameter, the
actual pointed relative-core product is classified by literal presheaf precomposition. -/
theorem exists_parameterizedRelativeCoreDiagonal_pointedReadback
    {J S X : SSet.{u + 1}} (q : J ⟶ S) (hq : IsCocartesianFibration q)
    (R : X ⟶ functorSimplicialSet S spaces.{u}) :
    let hQ := isCocartesianFibration_parameterizedPresheafIndex q hq X
    let P := diagonal.obj (relativeDiagramCoreSimplicialProducts
      (opFunctor.map (pullback.snd pointedSpacesProjection (uncurry R))) hQ)
    let D := diagonal.obj (relativeDiagramCoreSimplicialDiagram hq)
    let e : D.op ⟶ J := opFunctor.map (relativeDiagramCoreDiagonalEvaluation hq) ≫
      (opFunctorCompOpFunctorIso.app J).hom
    ∃ (w : P.op ⟶ simplicialUndercategory (onePointSpaceVertex.{u})) (l : P.op ⟶ D.op ⊗ X),
      IsPullback w l pointedSpacesProjection (uncurry (R ≫ (pre (e ≫ q)).app spaces.{u})) := by
  intro hQ P D e
  let Q := q ▷ X
  let DX := diagonal.obj (relativeDiagramCoreSimplicialDiagram hQ)
  let b := uncurry R
  let g := pullback.snd pointedSpacesProjection (Q ≫ b)
  let : opFunctor.{u + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
  have hPull := (isPullback_pointedPresheafDiagonalTotalMap Q b).map opFunctor
  have hRight : rightFibrations (opFunctor.map (pullback.snd pointedSpacesProjection b)) :=
    (leftFibrations_iff_op_rightFibrations _).1
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  let hp := isCartesianFibration_pointedPresheafDiagonalRelativeProjection Q b hQ
  let a := relativeDiagramCoreProductDiagonalEvaluation hPull hRight hQ hp
  obtain ⟨v, hv, _⟩ := exists_isPullback_relativeDiagramCoreProductDiagonalEvaluation hPull hRight hQ hp
  obtain ⟨i, -, hi⟩ := exists_parameterizedRelativeDiagramDiagonalProduct q hq hQ
  obtain ⟨j, hj⟩ := exists_op_parameterProductEvaluation i hi
  have hOp := hv.map opFunctor
  have hT : IsPullback (opFunctor.map a ≫ (opFunctorCompOpFunctorIso.app _).hom) (opFunctor.map v ≫ j.hom) g
      (e ▷ X) := hOp.of_iso (Iso.refl _) (opFunctorCompOpFunctorIso.app _) j
    (opFunctorCompOpFunctorIso.app (J ⊗ X)) (by rw [Iso.refl_hom, Category.id_comp])
    (by rw [Iso.refl_hom, Category.id_comp]) (opFunctorCompOpFunctorIso.hom.naturality g) hj
  have hP := hT.paste_horiz (IsPullback.of_hasPullback pointedSpacesProjection (Q ≫ b))
  rw [← Category.assoc, ← comp_whiskerRight, ← uncurry_parameterizedPresheafDiagonal (e ≫ q) R] at hP
  exact ⟨_, _, hP⟩

end
end HigherToposTheory
