module

public import HigherToposTheory.Chapter7.RelativeDiagramDiagonalEvaluation
import all HigherToposTheory.Chapter7.RelativeDiagramDiagonalEvaluation
import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import HigherToposTheory.Chapter6.FibrewiseComponents
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import all HigherToposTheory.Chapter2.ProductSimplexTests
import all HigherToposTheory.Chapter7.CompactArrowCommaDegrees
import all HigherToposTheory.Chapter3.LeftFibrationCotensor

/-! A change of the base of a Cartesian fibration commutes with its actual relative
core diagram. The comparison keeps the same total, shape restriction and base. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {E' E B' B : SSet.{u}} {f : E' ⟶ E} {q' : E' ⟶ B'} {q : E ⟶ B} {b : B' ⟶ B}

private theorem cotensorConstant_base (K : SSet.{u}) :
    b ≫ curry (snd K B) = curry (snd K B') ≫ (ihom K).map b := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_right, uncurry_curry, uncurry_curry, whiskerLeft_snd]

private def relativeCotensorBaseChangeMap (h : IsPullback f q' q b) (K : SSet.{u}) :
    leftFibrationCotensor q' K ⟶ leftFibrationCotensor q K :=
  pullback.lift (relativeDiagramForgetBase q' K ≫ (ihom K).map f)
    (leftFibrationCotensorProjection q' K ≫ b) (by
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, h.w,
        CategoryTheory.Functor.map_comp, ← Category.assoc, pullback.condition,
        Category.assoc, ← cotensorConstant_base, Category.assoc])

@[reassoc]
private theorem relativeCotensorBaseChangeMap_fst (h : IsPullback f q' q b) (K : SSet.{u}) :
    relativeCotensorBaseChangeMap h K ≫ relativeDiagramForgetBase q K =
      relativeDiagramForgetBase q' K ≫ (ihom K).map f := pullback.lift_fst _ _ _

@[reassoc]
private theorem relativeCotensorBaseChangeMap_snd (h : IsPullback f q' q b) (K : SSet.{u}) :
    relativeCotensorBaseChangeMap h K ≫ leftFibrationCotensorProjection q K =
      leftFibrationCotensorProjection q' K ≫ b := pullback.lift_snd _ _ _

private theorem isPullback_relativeCotensorBaseChangeMap (h : IsPullback f q' q b) (K : SSet.{u}) :
    IsPullback (relativeCotensorBaseChangeMap h K) (leftFibrationCotensorProjection q' K)
      (leftFibrationCotensorProjection q K) b := by
  let : PreservesLimits (ihom K) := (ihom.adjunction K).rightAdjoint_preservesLimits
  have h' := (IsPullback.of_hasPullback ((ihom K).map q') (curry (snd K B'))).paste_horiz
    ((ihom K).map_isPullback h)
  rw [← cotensorConstant_base, ← relativeCotensorBaseChangeMap_fst h K] at h'
  exact h'.of_right (relativeCotensorBaseChangeMap_snd h K)
    (IsPullback.of_hasPullback ((ihom K).map q) (curry (snd K B)))

set_option backward.isDefEq.respectTransparency false in
/-- The strict map of relative cores from an actual base change of the original Cartesian fibration. -/
def relativeDiagramCoreBaseChangeMap (h : IsPullback f q' q b) (hq : IsCartesianFibration q)
    (K : SSet.{u}) : relativeDiagramCore q' K ⟶ relativeDiagramCore q K :=
  Subcomplex.lift ((cartesianEdgeSubcomplex (leftFibrationCotensorProjection q' K)).ι ≫
    relativeCotensorBaseChangeMap h K) (by
      rintro n _ ⟨s, rfl⟩ j
      rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc, ← Category.assoc]
      exact ((isCartesianFibration_relativeDiagrams hq K).isCartesianEdge_iff_of_isPullback
        (isPullback_relativeCotensorBaseChangeMap h K) _).1
        (isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (j ≫ SSet.yonedaEquiv.symm s)))

@[reassoc]
private theorem relativeDiagramCoreBaseChangeMap_ι (h : IsPullback f q' q b) (hq : IsCartesianFibration q)
    (K : SSet.{u}) : relativeDiagramCoreBaseChangeMap h hq K ≫
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q K)).ι =
    (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q' K)).ι ≫ relativeCotensorBaseChangeMap h K :=
  Subcomplex.lift_ι _ _

set_option backward.isDefEq.respectTransparency false in
/-- Right-fibration cores in each shape commute with the actual Cartesian base change. -/
theorem isPullback_relativeDiagramCoreBaseChangeMap (h : IsPullback f q' q b)
    (hq : IsCartesianFibration q) (K : SSet.{u}) :
    IsPullback (relativeDiagramCoreBaseChangeMap h hq K) (relativeDiagramCoreBase q' K)
      (relativeDiagramCoreBase q K) b := by
  let u := relativeCotensorBaseChangeMap h K
  let r := leftFibrationCotensorProjection q K
  let r' := leftFibrationCotensorProjection q' K
  let i := (cartesianEdgeSubcomplex r).ι
  let i' := (cartesianEdgeSubcomplex r').ι
  let m := relativeDiagramCoreBaseChangeMap h hq K
  have hi : m ≫ i = i' ≫ u := relativeDiagramCoreBaseChangeMap_ι h hq K
  have hU := isPullback_relativeCotensorBaseChangeMap h K
  have hw : m ≫ (i ≫ r) = (i' ≫ r') ≫ b := by rw [← Category.assoc, hi, Category.assoc, hU.w, Category.assoc]
  refine isPullback_of_isPullback_app hw fun n ↦ ?_
  have hN := (Types.isPullback_iff _ _ _ _).1 (hU.app n)
  refine (Types.isPullback_iff _ _ _ _).2 ⟨congr_app hw n, ?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    apply hN.2.1
    refine ⟨?_, he.2⟩
    have hx := congrArg (fun k ↦ k.app n x) hi
    have hy := congrArg (fun k ↦ k.app n y) hi
    calc
      u.app n x.val = i.app n (m.app n x) := hx.symm
      _ = i.app n (m.app n y) := congrArg (fun z ↦ i.app n z) he.1
      _ = u.app n y.val := hy
  · intro x y he
    have he' : r.app n x.val = b.app n y := he
    obtain ⟨z, hz, hz'⟩ := hN.2.2 _ _ he'
    have hzCart : z ∈ (cartesianEdgeSubcomplex r').obj n := by
      intro e
      apply ((isCartesianFibration_relativeDiagrams hq K).isCartesianEdge_iff_of_isPullback hU
        (e ≫ SSet.yonedaEquiv.symm z)).2
      rw [Category.assoc, SSet.yonedaEquiv_symm_comp, hz]
      exact x.property e
    let z' : (relativeDiagramCore q' K).obj n := ⟨z, hzCart⟩
    refine ⟨z', ?_, hz'⟩
    apply Subtype.ext
    have hh := congrArg (fun k ↦ k.app n z') hi
    change (i.app n (m.app n z')) = _
    exact hh.trans hz

set_option backward.isDefEq.respectTransparency false in
private theorem relativeCotensorBaseChangeMap_restrict (h : IsPullback f q' q b)
    {K L : SSet.{u}} (a : K ⟶ L) :
    relativeCotensorBaseChangeMap h L ≫ leftFibrationCotensorMap q a =
      leftFibrationCotensorMap q' a ≫ relativeCotensorBaseChangeMap h K := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ relativeDiagramForgetBase q K = (_ ≫ _) ≫ relativeDiagramForgetBase q K
    rw [Category.assoc, Category.assoc, leftFibrationCotensorMap_fst, relativeCotensorBaseChangeMap_fst_assoc,
      relativeCotensorBaseChangeMap_fst, (pre a).naturality f, leftFibrationCotensorMap_fst_assoc]
  · simp only [Category.assoc, leftFibrationCotensorMap_projection,
      relativeCotensorBaseChangeMap_snd, leftFibrationCotensorMap_projection_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Strict base change commutes with the original restriction maps in shape. -/
theorem relativeDiagramCoreBaseChangeMap_restrict (h : IsPullback f q' q b)
    (hq : IsCartesianFibration q) {K L : SSet.{u}} (a : K ⟶ L) :
    let hq' := isCartesianFibration_of_isPullback h hq
    relativeDiagramCoreBaseChangeMap h hq L ≫ relativeDiagramCoreRestrict hq a =
      relativeDiagramCoreRestrict hq' a ≫ relativeDiagramCoreBaseChangeMap h hq K := by
  intro hq'
  apply (cancel_mono (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q K)).ι).1
  simp only [Category.assoc, relativeDiagramCoreRestrict_ι,
    relativeDiagramCoreBaseChangeMap_ι_assoc, relativeDiagramCoreBaseChangeMap_ι, relativeDiagramCoreRestrict_ι_assoc]
  rw [relativeCotensorBaseChangeMap_restrict h a]

/-- The strict base-change maps form a transformation of standard-simplex diagrams. -/
def relativeDiagramCoreSimplicialBaseChange (h : IsPullback f q' q b) (hq : IsCartesianFibration q) :
    relativeDiagramCoreSimplicialDiagram (isCartesianFibration_of_isPullback h hq) ⟶
      relativeDiagramCoreSimplicialDiagram hq where
  app n := relativeDiagramCoreBaseChangeMap h hq (stdSimplex.obj n.unop)
  naturality {_ _} a := (relativeDiagramCoreBaseChangeMap_restrict h hq (stdSimplex.map a.unop)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal projection has a strict base-change square for the same map of relative cores. -/
theorem isPullback_relativeDiagramCoreDiagonalBaseChange (h : IsPullback f q' q b)
    (hq : IsCartesianFibration q) :
    let hq' := isCartesianFibration_of_isPullback h hq
    IsPullback (BisimplicialDiagonal.diagonal.map (relativeDiagramCoreSimplicialBaseChange h hq))
      (relativeDiagramCoreDiagonalProjection hq') (relativeDiagramCoreDiagonalProjection hq) b := by
  intro hq'
  apply isPullback_of_isPullback_app
  · apply NatTrans.ext
    funext n
    exact congr_app (isPullback_relativeDiagramCoreBaseChangeMap h hq (stdSimplex.obj n.unop)).w n
  · intro n
    exact (isPullback_relativeDiagramCoreBaseChangeMap h hq (stdSimplex.obj n.unop)).app n

set_option backward.isDefEq.respectTransparency false in
private theorem relativeDiagramCoreToCotensor_baseChange (h : IsPullback f q' q b)
    (hq : IsCartesianFibration q) :
    let hq' := isCartesianFibration_of_isPullback h hq
    relativeDiagramCoreSimplicialBaseChange h hq ≫ relativeDiagramCoreToCotensor hq =
      relativeDiagramCoreToCotensor hq' ≫ BisimplicialDiagonal.cotensorDiagram.map f := by
  intro hq'
  apply NatTrans.ext
  funext n
  let K := stdSimplex.obj n.unop
  change relativeDiagramCoreBaseChangeMap h hq K ≫
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q K)).ι ≫ relativeDiagramForgetBase q K =
    ((cartesianEdgeSubcomplex (leftFibrationCotensorProjection q' K)).ι ≫
      relativeDiagramForgetBase q' K) ≫ (ihom K).map f
  rw [relativeDiagramCoreBaseChangeMap_ι_assoc, relativeCotensorBaseChangeMap_fst, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on the diagonal is natural for the actual map of total objects in any base change. -/
theorem relativeDiagramCoreDiagonalEvaluation_baseChange (h : IsPullback f q' q b)
    (hq : IsCartesianFibration q) :
    let hq' := isCartesianFibration_of_isPullback h hq
    BisimplicialDiagonal.diagonal.map (relativeDiagramCoreSimplicialBaseChange h hq) ≫
        relativeDiagramCoreDiagonalEvaluation hq = relativeDiagramCoreDiagonalEvaluation hq' ≫ f := by
  intro hq'
  simp only [relativeDiagramCoreDiagonalEvaluation, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, relativeDiagramCoreToCotensor_baseChange h hq,
    CategoryTheory.Functor.map_comp, Category.assoc, BisimplicialDiagonal.diagonalCounit_natural]

set_option backward.isDefEq.respectTransparency false in
/-- The fixed diagonal of the relative cores acquires an independent parameter by taking
its product with that parameter. The same isomorphism tracks the projection and evaluation. -/
theorem exists_relativeDiagramCoreDiagonal_parameterProduct (hq : IsCartesianFibration q)
    (X : SSet.{u}) (hqX : IsCartesianFibration (q ▷ X)) :
    let D := BisimplicialDiagonal.diagonal.obj (relativeDiagramCoreSimplicialDiagram hq)
    let DX := BisimplicialDiagonal.diagonal.obj (relativeDiagramCoreSimplicialDiagram hqX)
    ∃ i : DX ≅ D ⊗ X,
      i.hom ≫ (relativeDiagramCoreDiagonalProjection hq ▷ X) = relativeDiagramCoreDiagonalProjection hqX ∧
      i.hom ≫ (relativeDiagramCoreDiagonalEvaluation hq ▷ X) = relativeDiagramCoreDiagonalEvaluation hqX := by
  intro D DX
  let h := (isPullback_whiskerRight_fst (T := X) q).flip
  let a := BisimplicialDiagonal.diagonal.map (relativeDiagramCoreSimplicialBaseChange h hq)
  have hD : IsPullback a (relativeDiagramCoreDiagonalProjection hqX)
      (relativeDiagramCoreDiagonalProjection hq) (fst B X) :=
    isPullback_relativeDiagramCoreDiagonalBaseChange h hq
  let hP := (isPullback_whiskerRight_fst (T := X) (relativeDiagramCoreDiagonalProjection hq)).flip
  let i := hD.isoPullback ≪≫ hP.isoPullback.symm
  have hfst : i.hom ≫ fst D X = a := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_fst,
      IsPullback.isoPullback_hom_fst]
  have hsnd : i.hom ≫ (relativeDiagramCoreDiagonalProjection hq ▷ X) =
      relativeDiagramCoreDiagonalProjection hqX := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_snd,
      IsPullback.isoPullback_hom_snd]
  refine ⟨i, hsnd, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, hfst]
    exact relativeDiagramCoreDiagonalEvaluation_baseChange h hq
  · rw [Category.assoc, whiskerRight_snd, ← whiskerRight_snd q X, ← Category.assoc,
      relativeDiagramCoreDiagonalEvaluation_comp, ← hsnd, Category.assoc, whiskerRight_snd]

end
end HigherToposTheory
