module

public import HigherToposTheory.Chapter7.CompactArrowCommaDegrees
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.CartesianComposition
import all HigherToposTheory.Chapter7.CompactArrowCommaDegrees
import all HigherToposTheory.Chapter3.LeftFibrationCotensor

/-! The actual relative core compares an arbitrary right fibration with its original
index over the same Cartesian base. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open CategoryTheory.MorphismProperty LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {T Q B : SSet.{u}} {g : T ⟶ Q} {q : Q ⟶ B}

/-- A right fibration over a Cartesian index is Cartesian over the original site. -/
theorem isCartesianFibration_composite_rightFibration (hg : rightFibrations g)
    (hq : IsCartesianFibration q) : IsCartesianFibration (g ≫ q) :=
  (isCartesianFibration_iff_shared _).2
    (cartesianFibrations_comp _ _ (cartesianFibrations_of_rightFibrations _ hg)
      ((isCartesianFibration_iff_shared _).1 hq))

/-- For an arbitrary right fibration over the original Cartesian index, a total edge
is Cartesian over the site exactly when its projection to the index is. -/
theorem isCartesianEdge_composite_rightFibration_iff (hg : rightFibrations g)
    (hq : IsCartesianFibration q) (e : (Δ[1] : SSet.{u}) ⟶ T) :
    IsCartesianEdge (g ≫ q) e ↔ IsCartesianEdge q (e ≫ g) := by
  let hG := (isCartesianFibration_iff_shared _).2 (cartesianFibrations_of_rightFibrations g hg)
  let hT := isCartesianFibration_composite_rightFibration hg hq
  refine ⟨hT.isCartesianEdge_comp_of_forall_exists hq (F := g) (G := 𝟙 B) (Category.comp_id _).symm ?_,
    isCartesianEdge_comp g q e ((isCartesianEdge_iff_shared _ _).2 (LeanFormalizations.Quasicategories.isCartesianEdge_of_rightFibrations g hg e))⟩
  intro y σ hσ
  obtain ⟨v, hv, hvq, hvC⟩ := hq.2 σ (y ≫ g) (by rw [Category.assoc]; exact hσ)
  obtain ⟨w, hw, hwg, hwC⟩ := hG.2 v y hv.symm
  have hW : IsCartesianEdge q (w ≫ g) := hwg.symm ▸ hvC
  refine ⟨w, hw, ?_, isCartesianEdge_comp g q w hwC hW, hW⟩
  rw [← Category.assoc, hwg, hvq]

private def relativeCotensorRightFibrationMap (g : T ⟶ Q) (q : Q ⟶ B) (K : SSet.{u}) :
    leftFibrationCotensor (g ≫ q) K ⟶ leftFibrationCotensor q K :=
  pullback.lift (relativeDiagramForgetBase (g ≫ q) K ≫ (ihom K).map g)
    (leftFibrationCotensorProjection (g ≫ q) K) (by
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
      exact pullback.condition)

@[reassoc]
private theorem relativeCotensorRightFibrationMap_fst (g : T ⟶ Q) (q : Q ⟶ B) (K : SSet.{u}) :
    relativeCotensorRightFibrationMap g q K ≫ relativeDiagramForgetBase q K =
      relativeDiagramForgetBase (g ≫ q) K ≫ (ihom K).map g := pullback.lift_fst _ _ _

@[reassoc]
private theorem relativeCotensorRightFibrationMap_snd (g : T ⟶ Q) (q : Q ⟶ B) (K : SSet.{u}) :
    relativeCotensorRightFibrationMap g q K ≫ leftFibrationCotensorProjection q K =
      leftFibrationCotensorProjection (g ≫ q) K := pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianEdge_relativeCotensorRightFibrationMap_iff (hg : rightFibrations g)
    (hq : IsCartesianFibration q) (K : SSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ leftFibrationCotensor (g ≫ q) K) :
    IsCartesianEdge (leftFibrationCotensorProjection (g ≫ q) K) e ↔
      IsCartesianEdge (leftFibrationCotensorProjection q K) (e ≫ relativeCotensorRightFibrationMap g q K) := by
  rw [isCartesianEdge_relativeDiagrams_iff (isCartesianFibration_composite_rightFibration hg hq),
    isCartesianEdge_relativeDiagrams_iff hq]
  apply forall_congr'
  intro k
  have hn : (ihom K).map g ≫ evalAtVertex k Q = evalAtVertex k T ≫ g := by
    rw [comp_evalAtVertex, uncurry_eq, ihom.ev_naturality, ← Category.assoc]
    rfl
  rw [isCartesianEdge_composite_rightFibration_iff hg hq]
  simp only [Category.assoc, relativeCotensorRightFibrationMap_fst_assoc, hn]

set_option backward.isDefEq.respectTransparency false in
/-- Postcompose the relative diagrams with the actual map of the right fibration over the index. -/
def relativeDiagramCoreRightFibrationMap (hg : rightFibrations g) (hq : IsCartesianFibration q)
    (K : SSet.{u}) : relativeDiagramCore (g ≫ q) K ⟶ relativeDiagramCore q K :=
  Subcomplex.lift ((cartesianEdgeSubcomplex (leftFibrationCotensorProjection (g ≫ q) K)).ι ≫
    relativeCotensorRightFibrationMap g q K) (by
      rintro n _ ⟨s, rfl⟩ a
      rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc, ← Category.assoc]
      exact (isCartesianEdge_relativeCotensorRightFibrationMap_iff hg hq K _).1
        (isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (a ≫ SSet.yonedaEquiv.symm s)))

@[reassoc]
private theorem relativeDiagramCoreRightFibrationMap_ι (hg : rightFibrations g)
    (hq : IsCartesianFibration q) (K : SSet.{u}) :
    relativeDiagramCoreRightFibrationMap hg hq K ≫
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q K)).ι =
    (cartesianEdgeSubcomplex (leftFibrationCotensorProjection (g ≫ q) K)).ι ≫
      relativeCotensorRightFibrationMap g q K := Subcomplex.lift_ι _ _

/-- The original projection to the site is preserved by the relative core postcomposition. -/
@[reassoc]
theorem relativeDiagramCoreRightFibrationMap_base (hg : rightFibrations g)
    (hq : IsCartesianFibration q) (K : SSet.{u}) :
    relativeDiagramCoreRightFibrationMap hg hq K ≫ relativeDiagramCoreBase q K =
      relativeDiagramCoreBase (g ≫ q) K := by
  rw [relativeDiagramCoreBase, ← Category.assoc, relativeDiagramCoreRightFibrationMap_ι,
    Category.assoc, relativeCotensorRightFibrationMap_snd]

private theorem rightFibrations_ihom_map_relativeCore (hg : rightFibrations g) (K : SSet.{u}) :
    rightFibrations ((ihom K).map g) := by
  rintro _ _ _ @⟨n, k, hk⟩
  let j := (horn.{u} (n + 1) k).ι
  let i := initial.to K
  let : Mono i := inferInstanceAs (Mono (initial.to K))
  have hj : rightAnodyneExtensions j := fun _ _ q hq ↦
    hq _ (rightHornInclusions.intro k hk)
  apply ((ihom.adjunction K).hasLiftingProperty_iff j g).1
  exact rightAnodyneExtensions_cartesianPushoutProduct hj
    (Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor _) i j initialIsInitial) _ hg

private theorem isPullback_relativeCotensorRightFibrationMap (g : T ⟶ Q) (q : Q ⟶ B) (K : SSet.{u}) :
    IsPullback (relativeDiagramForgetBase (g ≫ q) K) (relativeCotensorRightFibrationMap g q K)
      ((ihom K).map g) (relativeDiagramForgetBase q K) := by
  have h : IsPullback (relativeDiagramForgetBase (g ≫ q) K)
      (relativeCotensorRightFibrationMap g q K ≫ leftFibrationCotensorProjection q K)
      ((ihom K).map g ≫ (ihom K).map q) (curry (snd K B)) := by
    rw [relativeCotensorRightFibrationMap_snd, ← CategoryTheory.Functor.map_comp]
    exact IsPullback.of_hasPullback _ _
  exact h.of_bot (relativeCotensorRightFibrationMap_fst g q K).symm (IsPullback.of_hasPullback _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The relative core of a right fibration is the strict preimage of the core of its original index. -/
private theorem isPullback_relativeDiagramCoreRightFibrationMap (hg : rightFibrations g)
    (hq : IsCartesianFibration q) (K : SSet.{u}) :
    IsPullback (relativeDiagramCoreRightFibrationMap hg hq K)
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection (g ≫ q) K)).ι
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q K)).ι
      (relativeCotensorRightFibrationMap g q K) := by
  let f := relativeCotensorRightFibrationMap g q K
  let U := cartesianEdgeSubcomplex (leftFibrationCotensorProjection (g ≫ q) K)
  let V := cartesianEdgeSubcomplex (leftFibrationCotensorProjection q K)
  have he : V.preimage f = U := by
    ext n x
    change (∀ a, IsCartesianEdge (leftFibrationCotensorProjection q K)
      (a ≫ SSet.yonedaEquiv.symm (f.app n x))) ↔
      (∀ a, IsCartesianEdge (leftFibrationCotensorProjection (g ≫ q) K) (a ≫ SSet.yonedaEquiv.symm x))
    apply forall_congr'
    intro a
    rw [← SSet.yonedaEquiv_symm_comp (n := n.unop) x f, ← Category.assoc]
    exact (isCartesianEdge_relativeCotensorRightFibrationMap_iff hg hq K _).symm
  let e := Subcomplex.eqToIso he
  have heI : e.hom ≫ U.ι = (V.preimage f).ι := by
    dsimp only [e]
    rw [Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  refine (V.isPullback_fromPreimage f).of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id]
    apply (cancel_mono V.ι).1
    rw [V.fromPreimage_ι, Category.assoc, relativeDiagramCoreRightFibrationMap_ι, ← Category.assoc, heI]
  · rw [Iso.refl_hom, Category.comp_id, heI]
  · change V.ι ≫ 𝟙 _ = 𝟙 _ ≫ V.ι
    rw [Category.comp_id, Category.id_comp]
  · change f ≫ 𝟙 _ = 𝟙 _ ≫ f
    rw [Category.comp_id, Category.id_comp]

/-- The degree map from the actual relative cores of a right fibration to those of its index
is still a right fibration. -/
theorem rightFibrations_relativeDiagramCoreRightFibrationMap (hg : rightFibrations g)
    (hq : IsCartesianFibration q) (K : SSet.{u}) : rightFibrations (relativeDiagramCoreRightFibrationMap hg hq K) := by
  have ht := rightFibrations.of_isPullback (isPullback_relativeCotensorRightFibrationMap g q K)
    (rightFibrations_ihom_map_relativeCore hg K)
  exact rightFibrations.of_isPullback (isPullback_relativeDiagramCoreRightFibrationMap hg hq K).flip ht

set_option backward.isDefEq.respectTransparency false in
private theorem relativeCotensorRightFibrationMap_restrict {K L : SSet.{u}} (a : K ⟶ L) :
    relativeCotensorRightFibrationMap g q L ≫ leftFibrationCotensorMap q a =
      leftFibrationCotensorMap (g ≫ q) a ≫ relativeCotensorRightFibrationMap g q K := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ relativeDiagramForgetBase q K = (_ ≫ _) ≫ relativeDiagramForgetBase q K
    rw [Category.assoc, Category.assoc, leftFibrationCotensorMap_fst,
      relativeCotensorRightFibrationMap_fst_assoc, relativeCotensorRightFibrationMap_fst,
      (pre a).naturality g, leftFibrationCotensorMap_fst_assoc]
  · simp only [Category.assoc, leftFibrationCotensorMap_projection,
      relativeCotensorRightFibrationMap_snd]

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition with the actual right fibration commutes with restricting the relative
core along any map of shapes. -/
theorem relativeDiagramCoreRightFibrationMap_restrict (hg : rightFibrations g)
    (hq : IsCartesianFibration q) (hT : IsCartesianFibration (g ≫ q)) {K L : SSet.{u}} (a : K ⟶ L) :
    relativeDiagramCoreRightFibrationMap hg hq L ≫ relativeDiagramCoreRestrict hq a =
      relativeDiagramCoreRestrict hT a ≫ relativeDiagramCoreRightFibrationMap hg hq K := by
  apply (cancel_mono (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q K)).ι).1
  simp only [Category.assoc, relativeDiagramCoreRestrict_ι, relativeDiagramCoreRightFibrationMap_ι_assoc,
    relativeDiagramCoreRightFibrationMap_ι, relativeDiagramCoreRestrict_ι_assoc]
  rw [relativeCotensorRightFibrationMap_restrict a]

set_option backward.isDefEq.respectTransparency false in
private theorem rlp_monomorphisms_relativeCotensorRightFibrationComparison
    (hg : rightFibrations g) {K L : SSet.{u}} {a : K ⟶ L} (ha : rightAnodyneExtensions a) :
    let _mK := relativeCotensorRightFibrationMap g q K
    let mL := relativeCotensorRightFibrationMap g q L
    let rT := leftFibrationCotensorMap (g ≫ q) a
    let _rQ := leftFibrationCotensorMap q a
    (monomorphisms SSet.{u}).rlp
      (pullback.lift rT mL (relativeCotensorRightFibrationMap_restrict a).symm) := by
  intro mK mL rT rQ
  let W := CategoryTheory.Functor.PullbackObjObj.ofHasPullback internalHom a g
  let C := pullback mK rQ
  let α : leftFibrationCotensor (g ≫ q) L ⟶ C :=
    pullback.lift rT mL (relativeCotensorRightFibrationMap_restrict a).symm
  let A := relativeDiagramForgetBase (g ≫ q) K
  let B := relativeDiagramForgetBase q L
  let b := relativeDiagramForgetBase q K
  have hC := (IsPullback.of_hasPullback mK rQ).paste_horiz (isPullback_relativeCotensorRightFibrationMap g q K)
  have hr : rQ ≫ b = B ≫ (pre a).app Q := leftFibrationCotensorMap_fst q a
  rw [hr] at hC
  let u : C ⟶ W.pt := W.isPullback.lift (pullback.fst mK rQ ≫ A) (pullback.snd mK rQ ≫ B) hC.w
  have hu_fst : u ≫ W.fst = pullback.fst mK rQ ≫ A := W.isPullback.lift_fst _ _ _
  have hu_snd : u ≫ W.snd = pullback.snd mK rQ ≫ B := W.isPullback.lift_snd _ _ _
  have hU : IsPullback u (pullback.snd mK rQ) W.snd B := by
    rw [← hu_fst] at hC
    exact hC.of_right hu_snd W.isPullback
  have hOuter : IsPullback (relativeDiagramForgetBase (g ≫ q) L)
      (α ≫ pullback.snd mK rQ) (W.π ≫ W.snd) B := by
    rw [W.π_snd, show α ≫ pullback.snd mK rQ = mL from pullback.lift_snd _ _ _]
    exact isPullback_relativeCotensorRightFibrationMap g q L
  have hComm : relativeDiagramForgetBase (g ≫ q) L ≫ W.π = α ≫ u := by
    apply W.hom_ext
    · rw [Category.assoc, W.π_fst, Category.assoc, hu_fst, ← Category.assoc,
        show α ≫ pullback.fst mK rQ = rT from pullback.lift_fst _ _ _]
      exact (leftFibrationCotensorMap_fst (g ≫ q) a).symm
    · rw [Category.assoc, W.π_snd, Category.assoc, hu_snd, ← Category.assoc,
        show α ≫ pullback.snd mK rQ = mL from pullback.lift_snd _ _ _]
      exact (relativeCotensorRightFibrationMap_fst g q L).symm
  have hα := hOuter.of_bot hComm hU
  exact (monomorphisms SSet.{u}).rlp.of_isPullback hα
    (rlp_monomorphisms_internalHomComparison_of_rightAnodyne ha hg W)

set_option backward.isDefEq.respectTransparency false in
/-- Restricting relative cores along a right-anodyne shape inclusion gives a
trivial Kan comparison to the pullback of the two actual maps. In particular this
applies to the final vertex of each standard simplex. -/
theorem rlp_monomorphisms_relativeDiagramCoreRightFibrationComparison
    (hg : rightFibrations g) (hq : IsCartesianFibration q)
    (hT : IsCartesianFibration (g ≫ q)) {K L : SSet.{u}} {a : K ⟶ L} (ha : rightAnodyneExtensions a) :
    let _mK := relativeDiagramCoreRightFibrationMap hg hq K
    let mL := relativeDiagramCoreRightFibrationMap hg hq L
    let rT := relativeDiagramCoreRestrict hT a
    let _rQ := relativeDiagramCoreRestrict hq a
    (monomorphisms SSet.{u}).rlp
      (pullback.lift rT mL (relativeDiagramCoreRightFibrationMap_restrict hg hq hT a).symm) := by
  intro mK mL rT rQ
  let mK' := relativeCotensorRightFibrationMap g q K
  let mL' := relativeCotensorRightFibrationMap g q L
  let rT' := leftFibrationCotensorMap (g ≫ q) a
  let rQ' := leftFibrationCotensorMap q a
  let C := pullback mK rQ
  let C' := pullback mK' rQ'
  let iTK := (cartesianEdgeSubcomplex (leftFibrationCotensorProjection (g ≫ q) K)).ι
  let iTL := (cartesianEdgeSubcomplex (leftFibrationCotensorProjection (g ≫ q) L)).ι
  let iQK := (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q K)).ι
  let iQL := (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q L)).ι
  let α : relativeDiagramCore (g ≫ q) L ⟶ C :=
    pullback.lift rT mL (relativeDiagramCoreRightFibrationMap_restrict hg hq hT a).symm
  let α' : leftFibrationCotensor (g ≫ q) L ⟶ C' :=
    pullback.lift rT' mL' (relativeCotensorRightFibrationMap_restrict a).symm
  have hmK : mK ≫ iQK = iTK ≫ mK' := relativeDiagramCoreRightFibrationMap_ι hg hq K
  have hmL : mL ≫ iQL = iTL ≫ mL' := relativeDiagramCoreRightFibrationMap_ι hg hq L
  have hrQ : rQ ≫ iQK = iQL ≫ rQ' := relativeDiagramCoreRestrict_ι hq a
  have hrT : rT ≫ iTK = iTL ≫ rT' := relativeDiagramCoreRestrict_ι hT a
  have hOuter := (IsPullback.of_hasPullback mK rQ).paste_horiz
    (isPullback_relativeDiagramCoreRightFibrationMap hg hq K).flip
  rw [hrQ] at hOuter
  let u : C ⟶ C' := pullback.lift (pullback.fst mK rQ ≫ iTK) (pullback.snd mK rQ ≫ iQL) hOuter.w
  have hu_fst : u ≫ pullback.fst mK' rQ' = pullback.fst mK rQ ≫ iTK := pullback.lift_fst _ _ _
  have hu_snd : u ≫ pullback.snd mK' rQ' = pullback.snd mK rQ ≫ iQL := pullback.lift_snd _ _ _
  have hU : IsPullback u (pullback.snd mK rQ) (pullback.snd mK' rQ') iQL := by
    rw [← hu_fst] at hOuter
    exact hOuter.of_right hu_snd (IsPullback.of_hasPullback mK' rQ')
  have hTop : IsPullback iTL (α ≫ pullback.snd mK rQ) (α' ≫ pullback.snd mK' rQ') iQL := by
    rw [show α ≫ pullback.snd mK rQ = mL from pullback.lift_snd _ _ _,
      show α' ≫ pullback.snd mK' rQ' = mL' from pullback.lift_snd _ _ _]
    exact (isPullback_relativeDiagramCoreRightFibrationMap hg hq L).flip
  have hComm : iTL ≫ α' = α ≫ u := by
    apply pullback.hom_ext
    · rw [Category.assoc, show α' ≫ pullback.fst mK' rQ' = rT' from pullback.lift_fst _ _ _,
        Category.assoc, hu_fst, ← Category.assoc,
        show α ≫ pullback.fst mK rQ = rT from pullback.lift_fst _ _ _]
      exact hrT.symm
    · rw [Category.assoc, show α' ≫ pullback.snd mK' rQ' = mL' from pullback.lift_snd _ _ _,
        Category.assoc, hu_snd, ← Category.assoc,
        show α ≫ pullback.snd mK rQ = mL from pullback.lift_snd _ _ _]
      exact hmL.symm
  exact (monomorphisms SSet.{u}).rlp.of_isPullback (hTop.of_bot hComm hU)
    (rlp_monomorphisms_relativeCotensorRightFibrationComparison (q := q) hg ha)

end
end HigherToposTheory
