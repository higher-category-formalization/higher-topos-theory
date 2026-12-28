module

public import HigherToposTheory.Chapter7.RelativeDiagramCoreProductFiber
import all HigherToposTheory.Chapter7.RelativeDiagramCoreProduct
import all HigherToposTheory.Chapter2.ProductSimplexTests
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.FibrationDuality

/-! # The pointed diagonal for a parameterized presheaf family

The comparisons form a single natural transformation in the shape over the site.
For a presheaf family, its universal evaluation uses the product of the original site
with the parameter, and restriction uses the literal base change of the original index.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable {T P Q S : SSet.{v}} {f : T ⟶ P} {g : T ⟶ Q} {p : P ⟶ S} {q : Q ⟶ S}

/-- The product with a fixed right fibration over the site, taken in each relative diagram
core. Shape restriction changes only the diagram in the index factor. -/
@[expose]
def relativeDiagramCoreProducts (p : P ⟶ S) (hq : IsCartesianFibration q) :
    (SSet.{v})ᵒᵖ ⥤ Over S where
  obj D := Over.mk (pullback.fst p (relativeDiagramCoreBase q D.unop) ≫ p)
  map {K L} a := Over.homMk (relativeDiagramCoreProductRestrict p hq a.unop) (by
    change relativeDiagramCoreProductRestrict p hq a.unop ≫
        (pullback.fst p (relativeDiagramCoreBase q L.unop) ≫ p) =
      pullback.fst p (relativeDiagramCoreBase q K.unop) ≫ p
    rw [← Category.assoc, relativeDiagramCoreProductRestrict_fst])
  map_id D := by
    apply Over.OverMorphism.ext
    change relativeDiagramCoreProductRestrict p hq ((𝟙 D).unop) = 𝟙 _
    rw [unop_id]
    apply pullback.hom_ext
    · rw [relativeDiagramCoreProductRestrict_fst, Category.id_comp]
    · rw [relativeDiagramCoreProductRestrict_snd, relativeDiagramCoreRestrict_id,
        Category.comp_id, Category.id_comp]
  map_comp a b := by
    apply Over.OverMorphism.ext
    change relativeDiagramCoreProductRestrict p hq (a ≫ b).unop =
      relativeDiagramCoreProductRestrict p hq a.unop ≫ relativeDiagramCoreProductRestrict p hq b.unop
    apply pullback.hom_ext
    · rw [Category.assoc, relativeDiagramCoreProductRestrict_fst, relativeDiagramCoreProductRestrict_fst,
        relativeDiagramCoreProductRestrict_fst]
    · rw [Category.assoc, relativeDiagramCoreProductRestrict_snd p hq (a ≫ b).unop,
        relativeDiagramCoreProductRestrict_snd p hq b.unop,
        relativeDiagramCoreProductRestrict_snd_assoc p hq a.unop,
        unop_comp, relativeDiagramCoreRestrict_comp]

/-- One natural transformation over the site contains the product comparisons in every shape. -/
@[expose]
def relativeDiagramCoreProductsComparison (h : IsPullback f g p q) (hp : rightFibrations p)
    (hq : IsCartesianFibration q) (ht : IsCartesianFibration (g ≫ q)) :
    relativeDiagramCoreProducts p hq ⟶ relativeDiagramCores ht where
  app D := Over.homMk (relativeDiagramCoreProductMap h hp hq D.unop)
    (relativeDiagramCoreProductMap_base h hp hq D.unop)
  naturality {K L} a := by
    apply Over.OverMorphism.ext
    exact relativeDiagramCoreProductMap_pre h hp hq ht a.unop

/-- Evaluating a complete family after the literal presheaf restriction pulls back its
original evaluation along the product of the index projection with the parameter. -/
theorem uncurry_parameterizedPresheafDiagonal {S J X : SSet.{u + 1}} (q : J ⟶ S)
    (R : X ⟶ functorSimplicialSet S spaces.{u}) :
    uncurry (R ≫ (pre q).app spaces.{u}) = (q ▷ X) ≫ uncurry R :=
  uncurry_pre_app (X := spaces.{u}) R q

/-- The parameterized index is the Cartesian product base change of the original index. -/
theorem isCocartesianFibration_parameterizedPresheafIndex {S J : SSet.{u + 1}}
    (q : J ⟶ S) (hq : IsCocartesianFibration q) (X : SSet.{u + 1}) :
    IsCocartesianFibration (q ▷ X) :=
  (isCocartesianFibration_iff_shared _).2
    (cocartesianFibrations_of_isPullback (isPullback_whiskerRight_fst (T := X) q).flip
      ((isCocartesianFibration_iff_shared _).1 hq))

/-- The actual comparison for the entire presheaf family, over the opposite of the product
of the original site and the parameter. -/
@[expose]
def parameterizedPresheafDiagonalRelativeCoresComparison {S J X : SSet.{u + 1}}
    (q : J ⟶ S) (hq : IsCocartesianFibration q) (R : X ⟶ functorSimplicialSet S spaces.{u}) :
    let b := uncurry R
    let Q := q ▷ X
    let hQ := isCocartesianFibration_parameterizedPresheafIndex q hq X
    let p := opFunctor.map (pullback.snd pointedSpacesProjection b)
    relativeDiagramCoreProducts p hQ ⟶
      relativeDiagramCores (isCartesianFibration_pointedPresheafDiagonalRelativeProjection Q b hQ) := by
  intro b Q hQ p
  have hPullback : IsPullback (opFunctor.map (pointedPresheafDiagonalTotalMap Q b))
      (opFunctor.map (pullback.snd pointedSpacesProjection (Q ≫ b))) p (opFunctor.map Q) := by
    let : opFunctor.{u + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
    exact (isPullback_pointedPresheafDiagonalTotalMap Q b).map opFunctor
  have hRight : rightFibrations p := by
    exact (leftFibrations_iff_op_rightFibrations _).1
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  exact relativeDiagramCoreProductsComparison hPullback hRight hQ
    (isCartesianFibration_pointedPresheafDiagonalRelativeProjection Q b hQ)

/-- Every simplex-degree component of the same parameterized comparison has a homotopy
inverse over the whole site and parameter together. -/
theorem hasSimplicialHomotopyInverseOver_parameterizedPresheafDiagonal {S J X : SSet.{u + 1}}
    [(S ⊗ X).op.Quasicategory] (q : J ⟶ S) (hq : IsCocartesianFibration q)
    (R : X ⟶ functorSimplicialSet S spaces.{u}) (n : ℕ) :
    HasSimplicialHomotopyInverseOver
      ((parameterizedPresheafDiagonalRelativeCoresComparison q hq R).app (op (Δ[n] : SSet.{u + 1}))) :=
  hasSimplicialHomotopyInverseOver_pointedPresheafDiagonalRelativeCoreMap (q ▷ X) (uncurry R)
    (isCocartesianFibration_parameterizedPresheafIndex q hq X) n

end
end HigherToposTheory
