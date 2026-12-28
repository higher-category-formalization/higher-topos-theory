module

public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter7.CompactCommaSiteColimitAdjunction
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-! # Pointed total of the compact comma presheaf diagonal

Precomposition along the compact index projection pulls back the original pointed total.
The strict fibers of this total over the site are products with the original index fibers.
The selected relative colimit apex then restricts along a fully faithful diagram inclusion
when the localized diagonal agrees with this precomposition.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.ParametrizedFatUndercategory
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private def pullbackOverPointProductIso {X T : SSet.{v}}
    (f : X ⟶ (Δ[0] : SSet.{v})) (g : T ⟶ (Δ[0] : SSet.{v})) : pullback f g ≅ X ⊗ T where
  hom := lift (pullback.fst f g) (pullback.snd f g)
  inv := pullback.lift (fst X T) (snd X T) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  hom_inv_id := by
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp

private def pullbackConstProductIso {X Y T : SSet.{v}} (f : X ⟶ Y) (y : Y _⦋0⦌) :
    pullback f (SSet.const (X := T) y) ≅
      pullback f (SSet.const (X := (Δ[0] : SSet.{v})) y) ⊗ T :=
  let c : (Δ[0] : SSet.{v}) ⟶ Y := SSet.const y
  let t : T ⟶ (Δ[0] : SSet.{v}) := stdSimplex.isTerminalObj₀.from T
  pullback.congrHom rfl (SSet.comp_const t y).symm ≪≫
    (pullbackLeftPullbackSndIso f c t).symm ≪≫ pullbackOverPointProductIso (pullback.snd f c) t

@[reassoc (attr := simp)]
private theorem pullbackConstProductIso_hom_snd {X Y T : SSet.{v}} (f : X ⟶ Y) (y : Y _⦋0⦌) :
    (pullbackConstProductIso (T := T) f y).hom ≫ snd _ _ = pullback.snd f (SSet.const y) := by
  let c : (Δ[0] : SSet.{v}) ⟶ Y := SSet.const y
  let t : T ⟶ (Δ[0] : SSet.{v}) := stdSimplex.isTerminalObj₀.from T
  change ((pullback.congrHom rfl (SSet.comp_const t y).symm).hom ≫
      (pullbackLeftPullbackSndIso f c t).inv ≫ (pullbackOverPointProductIso _ t).hom) ≫ snd _ _ = _
  dsimp only [c]
  simp only [Category.assoc, pullbackOverPointProductIso, lift_snd, pullbackLeftPullbackSndIso_inv_snd_snd,
    pullback.congrHom_hom, pullback.map, pullback.lift_snd, Category.comp_id]

@[reassoc (attr := simp)]
private theorem pullbackConstProductIso_hom_fst_fst {X Y T : SSet.{v}} (f : X ⟶ Y) (y : Y _⦋0⦌) :
    (pullbackConstProductIso (T := T) f y).hom ≫ fst _ _ ≫ pullback.fst f (SSet.const y) =
      pullback.fst f (SSet.const y) := by
  let c : (Δ[0] : SSet.{v}) ⟶ Y := SSet.const y
  let t : T ⟶ (Δ[0] : SSet.{v}) := stdSimplex.isTerminalObj₀.from T
  change ((pullback.congrHom rfl (SSet.comp_const t y).symm).hom ≫
      (pullbackLeftPullbackSndIso f c t).inv ≫ (pullbackOverPointProductIso _ t).hom) ≫
      fst _ _ ≫ pullback.fst f c = _
  dsimp only [c]
  simp only [Category.assoc, pullbackOverPointProductIso, lift_fst_assoc, pullbackLeftPullbackSndIso_inv_fst,
    pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]

/-- The map from the actual pointed total of the external diagonal to the original presheaf's
pointed total, over the supplied site projection `q`. -/
def pointedPresheafDiagonalTotalMap {S J : SSet.{u + 1}} (q : J ⟶ S) (b : S ⟶ spaces.{u}) :
    pullback pointedSpacesProjection (q ≫ b) ⟶ pullback pointedSpacesProjection b :=
  pullback.lift (pullback.fst pointedSpacesProjection (q ≫ b))
    (pullback.snd pointedSpacesProjection (q ≫ b) ≫ q) (by
      rw [Category.assoc]
      exact pullback.condition)

/-- The external diagonal reuses the original presheaf pointed total by pullback along `q`. -/
theorem isPullback_pointedPresheafDiagonalTotalMap {S J : SSet.{u + 1}}
    (q : J ⟶ S) (b : S ⟶ spaces.{u}) :
    IsPullback (pointedPresheafDiagonalTotalMap q b)
      (pullback.snd pointedSpacesProjection (q ≫ b)) (pullback.snd pointedSpacesProjection b) q := by
  have h : IsPullback ((pointedPresheafDiagonalTotalMap q b) ≫ pullback.fst pointedSpacesProjection b)
      (pullback.snd pointedSpacesProjection (q ≫ b)) pointedSpacesProjection (q ≫ b) := by
    rw [pointedPresheafDiagonalTotalMap, pullback.lift_fst]
    exact IsPullback.of_hasPullback _ _
  exact IsPullback.of_right h (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)

/-- Over a site point, the exact pointed total of the external diagonal is the product of the
pointed fiber of the original presheaf value with the original strict index fiber. -/
def pointedPresheafDiagonalFiberIso {S J : SSet.{u + 1}} (q : J ⟶ S) (b : S ⟶ spaces.{u})
    (s : S _⦋0⦌) :
    pullback (pullback.snd pointedSpacesProjection (q ≫ b) ≫ q) (SSet.const (X := (Δ[0] : SSet.{u + 1})) s) ≅
      pullback pointedSpacesProjection (SSet.const (X := (Δ[0] : SSet.{u + 1})) (b.app (op ⦋0⦌) s)) ⊗
        pullback q (SSet.const (X := (Δ[0] : SSet.{u + 1})) s) :=
  let p := pointedSpacesProjection.{u}
  let t : (Δ[0] : SSet.{u + 1}) ⟶ S := SSet.const s
  have h : pullback.fst q t ≫ q ≫ b = SSet.const (b.app (op ⦋0⦌) s) := by
    rw [← Category.assoc, pullback.condition, Category.assoc, SSet.const_comp, SSet.comp_const]
  (pullbackRightPullbackFstIso q t (pullback.snd p (q ≫ b))).symm ≪≫
    pullbackLeftPullbackSndIso p (q ≫ b) (pullback.fst q t) ≪≫
      pullback.congrHom rfl h ≪≫ pullbackConstProductIso p (b.app (op ⦋0⦌) s)

/-- The product comparison uses the literal map to the original strict index fiber. -/
theorem pointedPresheafDiagonalFiberIso_hom_snd {S J : SSet.{u + 1}}
    (q : J ⟶ S) (b : S ⟶ spaces.{u}) (s : S _⦋0⦌) :
    (pointedPresheafDiagonalFiberIso q b s).hom ≫ snd _ _ ≫ pullback.fst q (SSet.const (X := (Δ[0] : SSet.{u + 1})) s) =
      pullback.fst _ (SSet.const (X := (Δ[0] : SSet.{u + 1})) s) ≫ pullback.snd pointedSpacesProjection (q ≫ b) := by
  simp only [pointedPresheafDiagonalFiberIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pullbackConstProductIso_hom_snd_assoc, pullback.congrHom_hom, pullback.lift_snd_assoc,
    Category.id_comp, pullbackLeftPullbackSndIso_hom_snd_assoc,
    pullbackRightPullbackFstIso_inv_snd_fst]

/-- The space factor projects by the original classifier map to the pointed-space universe. -/
theorem pointedPresheafDiagonalFiberIso_hom_fst {S J : SSet.{u + 1}}
    (q : J ⟶ S) (b : S ⟶ spaces.{u}) (s : S _⦋0⦌) :
    (pointedPresheafDiagonalFiberIso q b s).hom ≫ fst _ _ ≫
      pullback.fst pointedSpacesProjection (SSet.const (X := (Δ[0] : SSet.{u + 1})) (b.app (op ⦋0⦌) s)) =
        pullback.fst _ (SSet.const (X := (Δ[0] : SSet.{u + 1})) s) ≫ pullback.fst pointedSpacesProjection (q ≫ b) := by
  simp only [pointedPresheafDiagonalFiberIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pullbackConstProductIso_hom_fst_fst, pullback.congrHom_hom, pullback.lift_fst,
    Category.comp_id, pullbackLeftPullbackSndIso_hom_fst,
    pullbackRightPullbackFstIso_inv_fst_assoc]

/-- The diagram vertex of literal presheaf precomposition has classifier the original presheaf
vertex composed with the original site projection. -/
theorem presheafDiagonal_vertex {S J : SSet.{u + 1}} (q : J ⟶ S)
    (b : ((ihom S).obj spaces.{u}) _⦋0⦌) :
    (functionSpaceVertexEquiv J spaces.{u}).symm (((pre q).app spaces.{u}).app (op ⦋0⦌) b) =
      q ≫ (functionSpaceVertexEquiv S spaces.{u}).symm b := by
  obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv S spaces.{u}).surjective b
  rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The selected relative compact comma colimit descends along the diagram inclusion once the
localized diagonal agrees with literal precomposition along the original `q`. The composite
is itself the left adjoint, so no separate internal colimit adjunction is required. -/
theorem isQuasicategoryLeftAdjoint_localizedRelativeColimitApex
    {J S X E : SSet.{u + 1}} [X.Quasicategory] [E.Quasicategory]
    {χ : S ⟶ catInfinity.{u}} {q : J ⟶ S}
    (hq : ClassifiesLargeCocartesianFibration q χ)
    {i : E ⟶ functorSimplicialSet J spaces.{u}} (hi : SimplicialMap.IsFullyFaithful i)
    {L : functorSimplicialSet S spaces.{u} ⟶ X} {R : X ⟶ functorSimplicialSet S spaces.{u}}
    (hL : IsQuasicategoryLeftAdjoint L R) {δ : X ⟶ E}
    (hδ : AreHomotopic (δ ≫ i) (R ≫ (pre q).app spaces.{u})) :
    let D := functorSimplicialSet J spaces.{u}
    let W := functorSimplicialSet D spaces.{u}
    let b : J ⟶ W := curry ((β_ D J).hom ≫ uncurry (𝟙 D))
    let K := Over.mk q
    let Z := Over.mk (𝟙 S)
    let d : K ⟶ Over.mk (snd W S) := Over.homMk (lift b q) (lift_snd _ _)
    ∀ c : FiberwiseColimitExtensions d Z,
      let f : D ⟶ functorSimplicialSet S spaces.{u} := curry
        ((β_ S D).hom ≫ uncurry ((RelativeFatJoin.inrOver K Z ≫ c.val.val).left ≫ fst W S))
      IsQuasicategoryLeftAdjoint (i ≫ f ≫ L) δ := by
  intro D W b K Z d c f
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet S spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hf : IsQuasicategoryLeftAdjoint f ((pre q).app spaces.{u}) :=
    isQuasicategoryLeftAdjoint_relativeColimitApex hq c
  have hComp := isQuasicategoryLeftAdjoint_comp f L ((pre q).app spaces.{u}) R hf hL
  have hId := ((SimplicialMap.isGeometricEquivalence_iff (𝟙 X)).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 X))).1
  apply isQuasicategoryLeftAdjoint_of_fullyFaithful hi hId hComp
  · simpa only [Category.comp_id] using AreHomotopic.refl (i ≫ f ≫ L)
  · simpa only [Category.id_comp] using hδ.symm

end
end HigherToposTheory
