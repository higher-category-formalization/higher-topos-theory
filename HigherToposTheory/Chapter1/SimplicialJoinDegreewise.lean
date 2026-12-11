module

public import HigherToposTheory.Chapter1.AugmentedOrdinalCuts
public import HigherToposTheory.Chapter1.SimplicialJoin
public import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# The simplices of a join

The cuts of an augmented ordinal form a final discrete diagram in
its pointwise join index. The resulting coproduct computes each
ordinary degree of the actual join, as in HTT Definition 1.2.8.1.

For the corresponding coproduct argument in the Lean companion,
see [Keima Akasaka's degreewise join](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/SimplicialJoinDegreewise.lean).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct

universe u

namespace HigherToposTheory

noncomputable section

/-- The pointwise join index at an augmented ordinal. -/
abbrev AugmentedJoinIndex (d : AugmentedSimplexCategory) :=
  CostructuredArrow augmentedOrdinalSum (op d)

/-- The discrete diagram of the canonical cuts of an augmented ordinal. -/
def augmentedJoinCutIndex (d : AugmentedSimplexCategory) :
    Discrete (Fin (augmentedOrdinalSize d + 1)) ⥤ AugmentedJoinIndex d :=
  Discrete.functor fun k ↦ CostructuredArrow.mk (augmentedOrdinalCutIso d k).hom.op

private def cutArrowEquiv {d : AugmentedSimplexCategory} (j : AugmentedJoinIndex d) :
    StructuredArrow j (augmentedJoinCutIndex d) ≃
      (Σ k, { g : augmentedOrdinalCutBlocks d k ⟶ j.left.unop //
        (augmentedOrdinalCutIso d k).hom ≫ (tensor AugmentedSimplexCategory).map g = j.hom.unop }) where
  toFun s := ⟨s.right.as, s.hom.left.unop, congrArg Quiver.Hom.unop (CostructuredArrow.w s.hom)⟩
  invFun f := by
    let g : j.left ⟶ ((augmentedJoinCutIndex d).obj ⟨f.1⟩).left := by
      change op j.left.unop ⟶ op (augmentedOrdinalCutBlocks d f.1)
      exact f.2.val.op
    exact StructuredArrow.mk (CostructuredArrow.homMk g (congrArg Quiver.Hom.op f.2.property))
  left_inv s := by
    obtain ⟨⟨k⟩, g, rfl⟩ := StructuredArrow.mk_surjective s
    rfl
  right_inv f := by
    obtain ⟨k, g, hg⟩ := f
    rfl

/-- Every join index maps to exactly one canonical cut by a unique morphism. -/
theorem augmentedJoinCutIndex_final (d : AugmentedSimplexCategory) :
    (augmentedJoinCutIndex d).Final where
  out j := by
    let e := cutArrowEquiv j
    let := augmentedOrdinalCutFactorization j.hom.unop
    let : Nonempty (StructuredArrow j (augmentedJoinCutIndex d)) := ⟨e.symm default⟩
    let : Subsingleton (StructuredArrow j (augmentedJoinCutIndex d)) := e.injective.subsingleton
    infer_instance

private abbrev ordinaryOrdinal (d : SimplexCategoryᵒᵖ) : AugmentedSimplexCategory :=
  WithInitial.of d.unop

/-- The two augmented input values at a cut of an ordinary degree. -/
abbrev simplicialJoinCutTerms (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (k : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1)) : Type u :=
  let p := augmentedOrdinalCutBlocks (WithInitial.of d.unop) k
  (terminalAugmentation.obj X).obj (op p.1) × (terminalAugmentation.obj Y).obj (op p.2)

private abbrev joinDegreeExtension (X Y : SSet.{u}) :
    augmentedOrdinalSum.LeftExtension
      (augmentedJoinInput (terminalAugmentation.obj X) (terminalAugmentation.obj Y)) :=
  Functor.LeftExtension.mk (augmentedJoinBifunctor.obj (terminalAugmentation.obj X, terminalAugmentation.obj Y))
    (augmentedOrdinalSum.lanUnit.app (augmentedJoinInput (terminalAugmentation.obj X) (terminalAugmentation.obj Y)))

/-- The canonical Kan extension leg for a cut of an ordinary degree. -/
def simplicialJoinCutLeg (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (k : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1)) :
    simplicialJoinCutTerms X Y d k ⟶ (simplicialJoin X Y).obj d := by
  let t := (joinDegreeExtension X Y).coconeAt (op (ordinaryOrdinal d))
  let j := (augmentedJoinCutIndex (ordinaryOrdinal d)).obj ⟨k⟩
  change (augmentedJoinInput (terminalAugmentation.obj X) (terminalAugmentation.obj Y)).obj j.left ⟶ t.pt
  exact t.ι.app j

private def degreeCofan (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    Cofan (simplicialJoinCutTerms X Y d) :=
  Cofan.mk ((simplicialJoin X Y).obj d) (simplicialJoinCutLeg X Y d)

private def degreeCofan_isColimit (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    IsColimit (degreeCofan X Y d) := by
  let a := ordinaryOrdinal d
  let T := augmentedOrdinalSum
  let F := augmentedJoinInput (terminalAugmentation.obj X) (terminalAugmentation.obj Y)
  let t := (joinDegreeExtension X Y).coconeAt (op a)
  letI : (augmentedJoinCutIndex a).Final := augmentedJoinCutIndex_final a
  let j (k : Fin (augmentedOrdinalSize a + 1)) : AugmentedJoinIndex a :=
    (augmentedJoinCutIndex a).obj ⟨k⟩
  let e := Discrete.compNatIsoDiscrete j (CostructuredArrow.proj T (op a) ⋙ F)
  have hc : IsColimit (t.whisker (augmentedJoinCutIndex a)) :=
    (Functor.Final.isColimitWhiskerEquiv (augmentedJoinCutIndex a) t).symm
      (augmentedJoinIsPointwiseLeftKanExtension
        (terminalAugmentation.obj X) (terminalAugmentation.obj Y) (op a))
  have hc' := (IsColimit.precomposeHomEquiv e.symm (t.whisker (augmentedJoinCutIndex a))).symm hc
  refine hc'.ofIsoColimit (Cocone.ext ?_ ?_)
  · change (simplicialJoin X Y).obj d ≅ (simplicialJoin X Y).obj d
    exact Iso.refl _
  · rintro ⟨k⟩
    change 𝟙 _ ≫ t.ι.app (j k) ≫ 𝟙 _ = t.ι.app (j k)
    rw [Category.id_comp, Category.comp_id]

/-- Each ordinary degree of the actual join is the coproduct over ordered cuts. -/
def simplicialJoinDegreeEquiv (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    (Σ k, simplicialJoinCutTerms X Y d k) ≃ (simplicialJoin X Y).obj d :=
  CofanTypes.equivOfIsColimit
    ((Cofan.isColimit_cofanTypes_iff (degreeCofan X Y d)).2 ⟨degreeCofan_isColimit X Y d⟩)

/-- Every summand is included by its actual pointwise Kan extension leg. -/
theorem simplicialJoinDegreeEquiv_mk (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (k : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1)) (z : simplicialJoinCutTerms X Y d k) :
    simplicialJoinDegreeEquiv X Y d ⟨k, z⟩ = simplicialJoinCutLeg X Y d k z := by
  let C := (degreeCofan X Y d).cofanTypes
  let hc : C.IsColimit :=
    (Cofan.isColimit_cofanTypes_iff (degreeCofan X Y d)).2 ⟨degreeCofan_isColimit X Y d⟩
  change CofanTypes.equivOfIsColimit hc ⟨k, z⟩ = C.inj k z
  exact CofanTypes.equivOfIsColimit_apply hc k z

/-- Input maps act on the two values of a summand and preserve its cut. -/
theorem simplicialJoinDegreeEquiv_map {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (d : SimplexCategoryᵒᵖ) (k : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1))
    (z : simplicialJoinCutTerms X Y d k) :
    (simplicialJoinBifunctor.map (f ×ₘ g)).app d (simplicialJoinDegreeEquiv X Y d ⟨k, z⟩) =
      let p := augmentedOrdinalCutBlocks (WithInitial.of d.unop) k
      simplicialJoinDegreeEquiv X' Y' d ⟨k,
        ((terminalAugmentation.map f).app (op p.1) z.1,
         (terminalAugmentation.map g).app (op p.2) z.2)⟩ := by
  rw [simplicialJoinDegreeEquiv_mk, simplicialJoinDegreeEquiv_mk]
  let j := (augmentedJoinCutIndex (ordinaryOrdinal d)).obj ⟨k⟩
  let F := augmentedJoinInput (terminalAugmentation.obj X) (terminalAugmentation.obj Y)
  let F' := augmentedJoinInput (terminalAugmentation.obj X') (terminalAugmentation.obj Y')
  let P := (prodOpEquiv (D := AugmentedSimplexCategory) AugmentedSimplexCategory).functor
  let α : F ⟶ F' := Functor.whiskerLeft P ((externalProductBifunctor _ _ _).map
    (terminalAugmentation.map f ×ₘ terminalAugmentation.map g))
  let L := augmentedOrdinalSum
  let T := L.lan.map α
  let s := (joinDegreeExtension X Y).coconeAt (op (ordinaryOrdinal d))
  let t := (joinDegreeExtension X' Y').coconeAt (op (ordinaryOrdinal d))
  change T.app _ (s.ι.app j z) = t.ι.app j (α.app j.left z)
  have h : s.ι.app j ≫ T.app _ = α.app j.left ≫ t.ι.app j := by
    let J := L.lan.obj F
    let J' := L.lan.obj F'
    let η : F ⟶ L ⋙ J := L.lanUnit.app F
    let η' : F' ⟶ L ⋙ J' := L.lanUnit.app F'
    have hη : α.app j.left ≫ η'.app j.left = η.app j.left ≫ T.app (L.obj j.left) :=
      NatTrans.congr_app (L.lanUnit.naturality α) j.left
    change (η.app j.left ≫ J.map j.hom) ≫ T.app _ =
      α.app j.left ≫ (η'.app j.left ≫ J'.map j.hom)
    rw [Category.assoc, T.naturality, ← Category.assoc, ← hη, Category.assoc]
  exact ConcreteCategory.congr_hom (CC := fun U : Type u ↦ U) h z

end

end HigherToposTheory
