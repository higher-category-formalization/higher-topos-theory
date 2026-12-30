module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter5.FilteredEquivalenceCores
public import LeanFormalizations.Quasicategories.EquivalenceCore
public import LeanFormalizations.Quasicategories.CardinalSmallness
public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits

import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import LeanFormalizations.Quasicategories.SimplicialCardinalPresentability

/-!
# Strict colimits of small functor simplicial set cores

The ordinary colimit calculation in the proof of (3) ⇒ (5) of
[HTT Proposition 5.4.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=438)
(April 2017, printed p. 420) uses the core of the actual function simplicial
set. A small domain makes its cotensor preserve the specified colimit.
Finitely many witnessed equivalence edges can be lifted to one common stage.
The evaluation comparison adapts the lean-formalizations contributors’
[finite cotensor comparison](https://github.com/higher-category-formalization/lean-formalizations/blob/32c97649131366aac2c061604732b3854bd60489/LeanFormalizations/Quasicategories/FilteredColimitFiniteCotensor.lean#L29-L40)
under the Shared [Apache-2.0 license](https://github.com/higher-category-formalization/lean-formalizations/blob/add9228c0df77a23adcc9653d123929c556bdde1/LICENSE-APACHE).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem hasCardinalLT_degree_of_isKappaSmall {K : SSet.{u}} {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (hK : IsKappaSmall K κ) (n : ℕ) : HasCardinalLT (K _⦋n⦌) κ := by
  have hPresentation : HasCardinalLT (Σ x : K.N, ⦋n⦌ ⟶ ⦋x.dim⦌) κ :=
    hasCardinalLT_sigma _ κ hK fun x ↦
      hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le
  refine hPresentation.of_surjective (fun ⟨x, f⟩ ↦ K.map f.op x.simplex) ?_
  intro x
  obtain ⟨m, f, _, y, hy⟩ := K.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.1 y.2, f⟩, hy.symm⟩

private theorem isKappaSmall_of_degree {K : SSet.{u}} {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (hK : ∀ n : ℕ, HasCardinalLT (K _⦋n⦌) κ) : IsKappaSmall K κ := by
  have hNat : HasCardinalLT ℕ κ := by simpa [HasCardinalLT] using hκ
  refine (hasCardinalLT_sigma _ κ hNat hK).of_injective
    (fun x : K.N ↦ ⟨x.dim, x.simplex⟩) ?_
  intro x y h
  obtain ⟨n, x, rfl⟩ := x.mk_surjective
  obtain ⟨m, y, rfl⟩ := y.mk_surjective
  obtain rfl : n = m := congrArg Sigma.fst h
  exact congrArg (fun z : K.nonDegenerate n ↦ SSet.N.mk z.1 z.2)
    (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))

private theorem isKappaSmall_tensor_stdSimplex {K : SSet.{u}} {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hK : IsKappaSmall K κ)
    (n : SimplexCategory) : IsKappaSmall (K ⊗ SSet.stdSimplex.obj n) κ := by
  apply isKappaSmall_of_degree hκ
  intro d
  change HasCardinalLT ((K _⦋d⦌) × (SSet.stdSimplex.{u}.obj n).obj (op ⦋d⦌)) κ
  let : Finite ((SSet.stdSimplex.{u}.obj n).obj (op ⦋d⦌)) :=
    Finite.of_equiv _ SSet.stdSimplex.objEquiv.symm
  exact hasCardinalLT_prod hκ.le (hasCardinalLT_degree_of_isKappaSmall hK d)
    (hasCardinalLT_of_finite _ κ hκ.le)

-- This is the evaluation comparison from Shared's FilteredColimitFiniteCotensor,
-- used with cardinal presentability rather than finite presentability.
private def smallIhomEvaluationIso (K : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    coyoneda.obj (op (K ⊗ SSet.stdSimplex.obj n.unop)) ≅
      ihom K ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj n := by
  let evaluationIso :
      coyoneda.obj (op (SSet.stdSimplex.{u}.obj n.unop)) ≅
        (evaluation SimplexCategoryᵒᵖ (Type u)).obj n :=
    NatIso.ofComponents (fun _ ↦ SSet.yonedaEquiv.toIso) (by
      intro X Y f
      ext g
      exact SSet.yonedaEquiv_comp g f)
  exact ((ihom.adjunction K).compCoyonedaIso.app (op (SSet.stdSimplex.obj n.unop))) ≪≫
    Functor.isoWhiskerLeft (ihom K) evaluationIso

/-- Cotensor with a `κ`-small simplicial set preserves ordinary `κ`-filtered colimits. -/
theorem preservesCardinalFilteredColimits_ihom {K : SSet.{u}} {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hK : IsKappaSmall K κ)
    (J : Type v) [Category.{w} J] [EssentiallySmall.{u} J] [IsCardinalFiltered J κ] :
    PreservesColimitsOfShape J (ihom K) := by
  apply preservesColimitsOfShape_of_evaluation
  intro n
  let : IsCardinalPresentable (K ⊗ SSet.stdSimplex.obj n.unop) κ :=
    isCardinalPresentable_of_isKappaSmall (isKappaSmall_tensor_stdSimplex hκ hK n.unop)
  let : PreservesColimitsOfShape J (coyoneda.obj (op (K ⊗ SSet.stdSimplex.obj n.unop))) :=
    preservesColimitsOfShape_of_isCardinalPresentable_of_essentiallySmall _ κ J
  exact preservesColimitsOfShape_of_natIso (smallIhomEvaluationIso K n)


/-- The actual equivalence core sends the specified colimit of quasicategories to a colimit
in simplicial sets. Eventual invertibility only needs witnesses for the edges of one simplex. -/
def isColimit_equivalenceCoreMapCocone {J : Type v} [Category.{w} J]
    [EssentiallySmall.{u} J] {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hκ : Cardinal.aleph0 < κ) {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, (F.obj j).Quasicategory) : IsColimit (equivalenceCoreFunctor.mapCocone c) := by
  -- Keep the hypotheses of the original Book API; only ordinary filteredness is needed here.
  let _ := hκ
  let _ := hF
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  exact isColimit_filteredEquivalenceCoreMapCocone hc

/-- In the ordinary simplicial-set colimit calculation of HTT 5.4.1.2, the core
of the function simplicial set out of a `κ`-small domain preserves the given cocone. -/
def isColimit_smallFunctorCoreMapCocone {J : Type v} [Category.{w} J]
    [EssentiallySmall.{u} J] {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hκ : Cardinal.aleph0 < κ) {K : SSet.{u}} (hK : IsKappaSmall K κ)
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, (F.obj j).Quasicategory) :
    IsColimit ((ihom K ⋙ equivalenceCoreFunctor).mapCocone c) := by
  let : PreservesColimitsOfShape J (ihom K) := preservesCardinalFilteredColimits_ihom hκ hK J
  exact isColimit_equivalenceCoreMapCocone hκ (isColimitOfPreserves (ihom K) hc)
    (fun j ↦ letI := hF j; functorSimplicialSet_quasicategory K (F.obj j))

/-- The canonical comparison sends the colimit injections to the actual cotensor-core legs. -/
@[reassoc]
theorem colimitSmallFunctorCoreComparison_ι {J : Type v} [Category.{w} J]
    [EssentiallySmall.{u} J] {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hκ : Cardinal.aleph0 < κ) {K : SSet.{u}} (hK : IsKappaSmall K κ)
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, (F.obj j).Quasicategory)
    [HasColimit (F ⋙ (ihom K ⋙ equivalenceCoreFunctor))] (j : J) :
    colimit.ι (F ⋙ (ihom K ⋙ equivalenceCoreFunctor)) j ≫
        (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
          (isColimit_smallFunctorCoreMapCocone hκ hK hc hF)).hom =
      equivalenceCoreMap ((ihom K).map (c.ι.app j)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _

end

end HigherToposTheory
