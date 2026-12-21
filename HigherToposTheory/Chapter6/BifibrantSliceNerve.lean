module

public import HigherToposTheory.Chapter2.StrictSliceComparison
public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter5.DerivedQuillenAdjunction
import all HigherToposTheory.Chapter2.EnrichedCartesianSquares
import all HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CylinderSpan
import all HigherToposTheory.Chapter2.StrictSliceComparison
import all HigherToposTheory.Chapter5.DerivedQuillenAdjunction
import all LeanFormalizations.Quasicategories.IteratedOvercategory
import LeanFormalizations.Quasicategories.KanPullbackCospans
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import Mathlib.AlgebraicTopology.ModelCategory.Over

/-!
# The coherent nerve of a bifibrant model category slice

[HTT Lemma 6.1.3.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=567)
(April 2017, printed pp. 549–550).
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

namespace BifibrantSliceNerve

private abbrev Point := (Δ[0] : SSet.{u})

/-! ### Right mapping spaces in an ordinary slice -/

section SliceMapping

variable {S K : SSet.{u}} (p : K ⟶ S)
local notation "D" => leftJoinExtensions p

private abbrev joinedEdge (b : D _⦋0⦌) := overcategoryConeDiagram p b

private abbrev joinedEdgeRestrict (b : D _⦋0⦌) :=
  simplicialOvercategoryRestrict (simplicialJoinInr Point K) (simplicialJoinInr_overcategoryConeDiagram p b)

private theorem restrict_isoShared {L : SSet.{u}} (q : L ⟶ S) (j : K ⟶ L) (hj : j ≫ q = p) :
    simplicialOvercategoryRestrict j hj ≫ (simplicialOvercategoryIsoShared p).hom =
      (simplicialOvercategoryIsoShared q).hom ≫ leftJoinExtensionsRestrict j q ≫
        eqToHom (congrArg leftJoinExtensions hj) := by
  subst p
  simpa only [eqToHom_refl, Category.comp_id] using simplicialOvercategoryRestrict_isoShared j q

private def coneIso (b : D _⦋0⦌) :
    leftJoinExtensions (SSet.const b : Point ⟶ D) ≅ simplicialOvercategory (joinedEdge p b) :=
  iteratedOvercategoryIso p b ≪≫ (simplicialOvercategoryIsoShared _).symm

private theorem coneIso_projection (b : D _⦋0⦌) :
    (coneIso p b).hom ≫ joinedEdgeRestrict p b ≫ (simplicialOvercategoryIsoShared p).hom =
      leftJoinExtensionsProjection (SSet.const b : Point ⟶ D) := by
  erw [restrict_isoShared p (joinedEdge p b) (simplicialJoinInr Point K)
    (simplicialJoinInr_overcategoryConeDiagram p b)]
  simp only [coneIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact iteratedOvercategoryIso_hom_comp_restrict p b

private abbrev baseVertex (a : D _⦋0⦌) : Point ⟶ S :=
  SSet.const a ≫ leftJoinExtensionsProjection p

private def sourceVertex (a : D _⦋0⦌) : Point ⟶ simplicialOvercategoryFiber p (baseVertex p a) :=
  pullback.lift (SSet.const (X := Point) a ≫ (simplicialOvercategoryIsoShared p).inv) (𝟙 _)
    (by rw [Category.id_comp, Category.assoc, ← simplicialOvercategoryIsoShared_projection p,
      Iso.inv_hom_id_assoc])

private abbrev targetRestriction (a b : D _⦋0⦌) :=
  simplicialOvercategoryFiberRestrict (simplicialJoinInr Point K)
    (simplicialJoinInr_overcategoryConeDiagram p b) (baseVertex p a)

private theorem sliceMapping_originalPullback (a b : D _⦋0⦌) :
    IsPullback (pullback.fst (leftJoinExtensionsProjection (SSet.const b : Point ⟶ D))
        (SSet.const (X := Point) a) ≫ (coneIso p b).hom)
      (pullback.snd (leftJoinExtensionsProjection (SSet.const b : Point ⟶ D)) (SSet.const (X := Point) a))
      (joinedEdgeRestrict p b) (SSet.const (X := Point) a ≫ (simplicialOvercategoryIsoShared p).inv) := by
  let P := LeanFormalizations.Quasicategories.rightMappingSpace a b
  let r := joinedEdgeRestrict p b
  let π := leftJoinExtensionsProjection (SSet.const b : Point ⟶ D)
  let e := coneIso p b
  let E := simplicialOvercategoryIsoShared p
  refine (IsPullback.of_hasPullback π (SSet.const (X := Point) a)).of_iso
    (Iso.refl P) e (Iso.refl Point) E.symm ?_ ?_ ?_ ?_
  · exact (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · apply (cancel_mono E.hom).1
    change π ≫ E.inv ≫ E.hom = (e.hom ≫ r) ≫ E.hom
    erw [E.inv_hom_id, Category.comp_id, Category.assoc]
    exact (coneIso_projection p b).symm
  · exact (Category.id_comp _).symm

private theorem sliceMapping_pastedPullback (a b : D _⦋0⦌) :
    IsPullback (pullback.fst (targetRestriction p a b) (sourceVertex p a) ≫
        pullback.fst (simplicialOvercategoryProjection (joinedEdge p b)) (baseVertex p a))
      (pullback.snd (targetRestriction p a b) (sourceVertex p a))
      (joinedEdgeRestrict p b) (SSet.const (X := Point) a ≫ (simplicialOvercategoryIsoShared p).inv) := by
  let r := joinedEdgeRestrict p b
  let x := baseVertex p a
  let t := sourceVertex p a
  let s := targetRestriction p a b
  have middle : IsPullback (pullback.fst (simplicialOvercategoryProjection (joinedEdge p b)) x)
      s r (pullback.fst (simplicialOvercategoryProjection p) x) := by
    have h : IsPullback
        (s ≫ pullback.snd (simplicialOvercategoryProjection p) x)
        (pullback.fst (simplicialOvercategoryProjection (joinedEdge p b)) x)
        x (r ≫ simplicialOvercategoryProjection p) := by
      erw [simplicialOvercategoryFiberRestrict_snd, simplicialOvercategoryRestrict_projection]
      exact (IsPullback.of_hasPullback _ _).flip
    exact (h.of_right (simplicialOvercategoryFiberRestrict_fst _ _ _)
      (IsPullback.of_hasPullback _ _).flip).flip
  have pasted := (IsPullback.of_hasPullback s t).paste_horiz middle
  have hp : t ≫ pullback.fst (simplicialOvercategoryProjection p) x =
      SSet.const a ≫ (simplicialOvercategoryIsoShared p).inv := pullback.lift_fst _ _ _
  rw [hp] at pasted
  exact pasted

/-- The ordinary slice's right mapping space is the original strict fiber of
restriction of a cone on the target edge. -/
private def sliceMappingPullbackIso (a b : D _⦋0⦌) :
    LeanFormalizations.Quasicategories.rightMappingSpace a b ≅
      pullback (targetRestriction p a b) (sourceVertex p a) :=
  (sliceMapping_originalPullback p a b).isoIsPullback _ _ (sliceMapping_pastedPullback p a b)

private theorem sliceMappingPullbackIso_fst (a b : D _⦋0⦌) :
    (sliceMappingPullbackIso p a b).hom ≫ pullback.fst _ _ ≫
      pullback.fst (simplicialOvercategoryProjection (joinedEdge p b)) (baseVertex p a) =
    pullback.fst (leftJoinExtensionsProjection (SSet.const b : Point ⟶ D)) (SSet.const (X := Point) a) ≫
      (coneIso p b).hom :=
  IsPullback.isoIsPullback_hom_fst _ _ (sliceMapping_originalPullback p a b)
    (sliceMapping_pastedPullback p a b)

private abbrev transposeCone {T L : SSet.{u}} (q : L ⟶ S)
    (h : T ⟶ leftJoinExtensions q) : simplicialJoin T L ⟶ S :=
  ((simplicialJoinUnderRightAdjunction L).homEquiv T (Under.mk q)).symm h |>.right

set_option backward.isDefEq.respectTransparency false in
private theorem coneIso_probe {T : SSet.{u}} (b : D _⦋0⦌)
    (f : T ⟶ leftJoinExtensions (SSet.const b : Point ⟶ D)) :
    (simplicialOvercategoryHomEquiv (joinedEdge p b) T (f ≫ (coneIso p b).hom)).val =
      (simplicialJoinAssociator T Point K).inv ≫
        transposeCone p (transposeCone (SSet.const b) f) := by
  rw [← simplicialOvercategoryIsoShared_homEquiv]
  dsimp only [coneIso, Iso.trans_hom, Iso.symm_hom]
  have hCanc : f ≫ ((iteratedOvercategoryIso p b).hom ≫
        (simplicialOvercategoryIsoShared (joinedEdge p b)).inv) ≫
        (simplicialOvercategoryIsoShared (joinedEdge p b)).hom =
      f ≫ (iteratedOvercategoryIso p b).hom := by simp
  erw [hCanc]
  rw [show f ≫ (iteratedOvercategoryIso p b).hom =
    overConeHomEquiv T p b f from by
      change f ≫ overConeHomEquiv _ p b (𝟙 _) = _
      rw [← overConeHomEquiv_naturality, Category.comp_id]]
  change (((simplicialJoinUnderRightAdjunction (simplicialJoin Point K)).homEquiv T
    (Under.mk (joinedEdge p b))).symm
      (((simplicialJoinUnderRightAdjunction (simplicialJoin Point K)).homEquiv T
        (Under.mk (joinedEdge p b))) (overConeUnderEquiv T p b
          (((simplicialJoinUnderRightAdjunction Point).homEquiv T
            (Under.mk (SSet.const b))).symm f)))).right = _
  rw [Equiv.symm_apply_apply]
  rfl

end SliceMapping

private theorem fiberRestrict_comp {A B D S : SSet.{u}} {q : D ⟶ S} {p : B ⟶ S} {r : A ⟶ S}
    (i : A ⟶ B) (j : B ⟶ D) (hi : i ≫ p = r) (hj : j ≫ q = p) (x : Point ⟶ S) :
    simplicialOvercategoryFiberRestrict j hj x ≫ simplicialOvercategoryFiberRestrict i hi x =
      simplicialOvercategoryFiberRestrict (i ≫ j) (by rw [Category.assoc, hj, hi]) x := by
  let T := simplicialOvercategoryFiber q x
  apply (simplicialOvercategoryFiberHomEquiv r x T).injective
  apply Subtype.ext
  rw [simplicialOvercategoryFiberHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryFiberRestrict j hj x),
    simplicialOvercategoryFiberHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryFiberRestrict (i ≫ j) _ x),
    simplicialOvercategoryFiberHomEquiv_restrict, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]

private theorem fiberRestrict_id {A S : SSet.{u}} (p : A ⟶ S) (x : Point ⟶ S) :
    simplicialOvercategoryFiberRestrict (𝟙 A) (Category.id_comp p) x = 𝟙 _ := by
  let U := simplicialOvercategoryFiber p x
  apply (simplicialOvercategoryFiberHomEquiv p x U).injective
  apply Subtype.ext
  rw [← Category.id_comp (simplicialOvercategoryFiberRestrict (𝟙 A) _ x), simplicialOvercategoryFiberHomEquiv_restrict]
  change simplicialJoinBifunctor.map (𝟙 (U, A)) ≫ _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

private def fiberRestrictIso {A B S : SSet.{u}} {q : B ⟶ S} {p : A ⟶ S}
    (e : A ≅ B) (h : e.hom ≫ q = p) (x : Point ⟶ S) :
    simplicialOvercategoryFiber q x ≅ simplicialOvercategoryFiber p x where
  hom := simplicialOvercategoryFiberRestrict e.hom h x
  inv := simplicialOvercategoryFiberRestrict e.inv (by rw [← h, Iso.inv_hom_id_assoc]) x
  hom_inv_id := by
    rw [fiberRestrict_comp]
    generalize_proofs h'
    exact (show ∀ {i : B ⟶ B}, i = 𝟙 B → ∀ hi : i ≫ q = q,
        simplicialOvercategoryFiberRestrict i hi x = 𝟙 _ from by
      rintro i rfl hi
      exact fiberRestrict_id q x) e.inv_hom_id h'
  inv_hom_id := by
    rw [fiberRestrict_comp]
    generalize_proofs h'
    exact (show ∀ {i : A ⟶ A}, i = 𝟙 A → ∀ hi : i ≫ p = p,
        simplicialOvercategoryFiberRestrict i hi x = 𝟙 _ from by
      rintro i rfl hi
      exact fiberRestrict_id p x) e.hom_inv_id h'

private theorem fiberJoinAssociator {S : SSet.{u}} (p : Point ⟶ S)
    (a b : (leftJoinExtensions p) _⦋0⦌) {T : SSet.{u}}
    (f : T ⟶ LeanFormalizations.Quasicategories.rightMappingSpace a b) :
    (simplicialOvercategoryFiberHomEquiv (joinedEdge p b) (baseVertex p a) T
      (f ≫ (sliceMappingPullbackIso p a b).hom ≫ pullback.fst _ _)).val =
      (simplicialJoinAssociator T Point Point).inv ≫
        transposeCone p ((LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T a b f).val) := by
  let A := leftJoinExtensions (SSet.const b : Point ⟶ leftJoinExtensions p)
  let π : LeanFormalizations.Quasicategories.rightMappingSpace a b ⟶ A := pullback.fst _ _
  let e := sliceMappingPullbackIso p a b
  let m := pullback.fst (targetRestriction p a b) (sourceVertex p a)
  let d := pullback.fst (simplicialOvercategoryProjection (joinedEdge p b)) (baseVertex p a)
  have h : (f ≫ e.hom ≫ m) ≫ d = (f ≫ π) ≫ (coneIso p b).hom := calc
    _ = f ≫ (e.hom ≫ m ≫ d) :=
      (Category.assoc f (e.hom ≫ m) d).trans
        (congrArg (f ≫ ·) (Category.assoc e.hom m d))
    _ = f ≫ π ≫ (coneIso p b).hom := congrArg (f ≫ ·) (sliceMappingPullbackIso_fst p a b)
    _ = _ := (Category.assoc _ _ _).symm
  change (simplicialOvercategoryHomEquiv (joinedEdge p b) T ((f ≫ e.hom ≫ m) ≫ d)).val = _
  exact (congrArg (fun k ↦ (simplicialOvercategoryHomEquiv (joinedEdge p b) T k).val) h).trans
    (coneIso_probe p b (f ≫ π))

/-! ### The actual strict slice cone and its induced maps -/

section NerveCone

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
local notation "N" => simplicialNerveFunctor

private abbrev objectVertex {C : SmallSimplicialCategory.{u}} (x : C) :=
  (coherentNerveVertexEquiv C).symm x

private theorem nativeVertex_eq_nervePoint {C : SmallSimplicialCategory.{u}} (x : C) :
    nativeVertex C x = EnrichedOver.nervePoint (ForgetEnrichment.of V x) := by
  apply SSet.yonedaEquiv.injective
  apply (coherentNerveVertexEquiv C).injective
  rw [nativeVertex, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  let q : (N).obj C _⦋0⦌ := EnrichedOver.constant V
    (SimplicialThickening (ULift.{u} (Fin 1))) (ForgetEnrichment.of V x)
  have h : SSet.yonedaEquiv (EnrichedOver.nervePoint (ForgetEnrichment.of V x)) = q :=
    EnrichedOver.yonedaEquiv_nervePoint (ForgetEnrichment.of V x)
  have hq : (coherentNerveVertexEquiv C) q = x :=
    (coherentNerveVertexEquiv_eval q).trans (show q.obj _ = x from rfl)
  exact hq.symm.trans ((congrArg (coherentNerveVertexEquiv C) h).symm)

private theorem objectVertex_nervePoint {D : Type u} [Category.{u} D] [SimplicialCategory D]
    (a : D) :
    (SSet.yonedaEquiv (EnrichedOver.nervePoint (C := D) a) :
      (N).obj (EnrichedCat.of V D) _⦋0⦌) =
      objectVertex (C := EnrichedCat.of V D) a := by
  let J := EnrichedCat.of V D
  apply (coherentNerveVertexEquiv J).injective
  let q : (N).obj J _⦋0⦌ :=
    EnrichedOver.constant (C := D) V (SimplicialThickening (ULift.{u} (Fin 1))) a
  have h : SSet.yonedaEquiv (EnrichedOver.nervePoint (C := D) a) = q :=
    EnrichedOver.yonedaEquiv_nervePoint (C := D) a
  have h₀ := (congrArg (coherentNerveVertexEquiv J) h).trans
    ((coherentNerveVertexEquiv_eval q).trans (show q.obj _ = a from rfl))
  exact h₀.trans ((coherentNerveVertexEquiv J).apply_symm_apply (show J from a)).symm

private theorem inL_tailFace (n : ℕ) :
    AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌ = enrichedOrdinalTailFace n := by
  ext j : 3
  apply Fin.ext
  rw [inL_val]
  simp [enrichedOrdinalTailFace, SimplexCategory.δ]

set_option backward.isDefEq.respectTransparency false in
private theorem nerveJoin_append {C D : Type u} [Category.{u} C] [SimplicialCategory C]
    [Category.{u} D] [SimplicialCategory D] {n : ℕ}
    (f : (Δ[n] : V) ⟶ SimplicialNerve C) (y : D) :
    let J : SmallSimplicialCategory.{u} := EnrichedCat.of V (EnrichedJoin C D)
    let G₀ : EnrichedFunctor V (cosimplicialThickening.{u}.obj ⦋n⦌) C := SSet.yonedaEquiv f
    let G : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ J :=
      G₀.comp V (EnrichedJoin.inclLeft V C D)
    let e : ForgetEnrichment.of V (G.obj (enrichedOrdinalLast n)) ⟶
        ForgetEnrichment.of V (EnrichedJoin.right y : EnrichedJoin C D) :=
      ForgetEnrichment.homOf V (𝟙 (𝟙_ V))
    (simplicialJoinStdIso n 0).inv ≫ simplicialJoinBifunctor.map (f ×ₘ EnrichedOver.nervePoint y) ≫
        (simplicialNerveJoinIso C D).inv =
      SSet.yonedaEquiv.symm (show ((N).obj J) _⦋n + 1⦌ from appendEnrichedOrdinalArrow G e) := by
  intro J G₀ G e
  let left : EnrichedFunctor V C (ForgetEnrichment V (EnrichedJoin C D)) :=
    EnrichedJoin.inclLeft V C D
  let right : EnrichedFunctor V D (ForgetEnrichment V (EnrichedJoin C D)) :=
    EnrichedJoin.inclRight V C D
  let r := EnrichedOver.nervePoint y
  let k := simplicialJoinStdIso.{u} n 0
  let t : (Δ[n + 1] : V) ⟶ (N).obj J := SSet.yonedaEquiv.symm
    (show ((N).obj J) _⦋n + 1⦌ from appendEnrichedOrdinalArrow G e)
  let s : (Δ[n + 1] : V) ⟶ (N).obj J :=
    k.inv ≫ simplicialJoinBifunctor.map (f ×ₘ r) ≫ (simplicialNerveJoinIso C D).inv
  let P := uniqueMixedSimplices_simplicialNerve (C := C) (D := D)
    (E := ForgetEnrichment V (EnrichedJoin C D)) left right
    (fun x y ↦ (show IsTerminal ((EnrichedJoin.left x : EnrichedJoin C D) ⟶[V]
      (EnrichedJoin.right y : EnrichedJoin C D)) from
      CartesianMonoidalCategory.isTerminalTensorUnit (C := V)))
  have ht : SSet.yonedaEquiv t = (show (N).obj J _⦋n + 1⦌ from
    appendEnrichedOrdinalArrow G e) := Equiv.apply_symm_apply _ _
  have htL : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫ t =
      f ≫ SimplicialNerve.map left := by
    apply SSet.yonedaEquiv.injective
    erw [nerveYoneda_pre, ht, inL_tailFace, appendEnrichedOrdinalArrow_face,
      SSet.yonedaEquiv_comp]
    rfl
  have htR : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫ t =
      r ≫ SimplicialNerve.map right := by
    apply SSet.yonedaEquiv.injective
    apply (coherentNerveVertexEquiv J).injective
    erw [nerveYoneda_pre, ht, EnrichedOver.nervePoint_map,
      EnrichedOver.yonedaEquiv_nervePoint, coherentNerveVertexEquiv_eval,
      coherentNerveVertexEquiv_eval]
    change (appendEnrichedOrdinalArrow G e).obj
        ((cosimplicialThickening.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌)).obj
          (enrichedOrdinalLast 0)) = _
    rw [map_inR₀_obj, appendEnrichedOrdinalArrow_last]
    rfl
  have hsL : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫ s =
      f ≫ SimplicialNerve.map left := by
    dsimp only [s]
    rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    exact congrArg (f ≫ ·) (simplicialNerveJoinIso_inl C D)
  have hsR : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫ s =
      r ≫ SimplicialNerve.map right := by
    dsimp only [s]
    rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
    exact congrArg (r ≫ ·) (simplicialNerveJoinIso_inr C D)
  exact (P f r).unique ⟨hsL, hsR⟩ ⟨htL, htR⟩

private theorem stdSimplex_iso_unique {n : ℕ} (f : (Δ[n] : V) ⟶ Δ[n]) [IsIso f] :
    f = 𝟙 _ := by
  let k := SSet.stdSimplex.preimage f
  have hk : SSet.stdSimplex.map k = f := SSet.stdSimplex.map_preimage _
  let : IsIso (SSet.stdSimplex.map k) := hk.symm ▸ inferInstanceAs (IsIso f)
  let : IsIso k := isIso_of_reflects_iso k SSet.stdSimplex
  rw [← hk, SimplexCategory.eq_id_of_isIso k, CategoryTheory.Functor.map_id]

set_option backward.isDefEq.respectTransparency false in
private theorem associator_joinPoint (n : ℕ) :
    (simplicialJoinAssociator (Δ[n] : V) Point Point).inv ≫
        simplicialJoinBifunctor.map ((simplicialJoinStdIso n 0).hom ×ₘ 𝟙 Point) ≫
          (simplicialJoinStdIso (n + 1) 0).hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[n] : V) ×ₘ (simplicialJoinStdIso 0 0).hom) ≫
        (simplicialJoinStdIso n 1).hom := by
  let l := (simplicialJoinAssociator (Δ[n] : V) Point Point).symm ≪≫
    simplicialJoinBifunctor.mapIso (Iso.prod (simplicialJoinStdIso n 0) (Iso.refl Point)) ≪≫
    simplicialJoinStdIso (n + 1) 0
  let r := simplicialJoinBifunctor.mapIso (Iso.prod (Iso.refl (Δ[n] : V))
    (simplicialJoinStdIso 0 0)) ≪≫ simplicialJoinStdIso n 1
  change l.hom = r.hom
  apply (cancel_epi r.inv).1
  rw [r.inv_hom_id]
  exact stdSimplex_iso_unique _

private abbrev strictFibers {C : SmallSimplicialCategory.{u}} (z : C) :=
  EnrichedOver.Fibers.ofHasPullbacks V (ForgetEnrichment.of V z)

private abbrev strictEnrichedSlice {C : SmallSimplicialCategory.{u}} (z : C) :
    SmallSimplicialCategory.{u} :=
  letI := (strictFibers z).enrichment
  EnrichedCat.of V (Over (ForgetEnrichment.of V z))

private abbrev strictForget {C : SmallSimplicialCategory.{u}} (z : C) :
    strictEnrichedSlice z ⟶ C :=
  (strictFibers z).forget

private abbrev strictComparison {C : SmallSimplicialCategory.{u}} (z : C) :
    (N).obj (strictEnrichedSlice z) ⟶ leftJoinExtensions (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) :=
  (strictFibers z).nerveComparison

set_option backward.isDefEq.respectTransparency false in
private theorem strictCone_append {C : SmallSimplicialCategory.{u}} (z : C)
    {n : ℕ} (f : (Δ[n] : V) ⟶ (N).obj (strictEnrichedSlice z)) :
    let G : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ strictEnrichedSlice z := SSet.yonedaEquiv f
    let b : Over (ForgetEnrichment.of V z) := G.obj (enrichedOrdinalLast n)
    (simplicialJoinStdIso n 0).inv ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 Point) ≫
      (strictFibers z).nerveCone =
    SSet.yonedaEquiv.symm (show (N).obj C _⦋n + 1⦌ from
      appendEnrichedOrdinalArrow (G ≫ strictForget z) b.hom) := by
  intro G b
  let F := strictFibers z
  let := F.enrichment
  let D := Over (ForgetEnrichment.of V z)
  let U := ForgetEnrichment V C
  let J := EnrichedCat.of V (EnrichedJoin D U)
  let h : J ⟶ C := F.cone U
  let L : strictEnrichedSlice z ⟶ J := EnrichedJoin.inclLeft V D U
  let e : ForgetEnrichment.of V ((G ≫ L).obj (enrichedOrdinalLast n)) ⟶
      ForgetEnrichment.of V (EnrichedJoin.right (ForgetEnrichment.of V z) : J) :=
    ForgetEnrichment.homOf V (𝟙 (𝟙_ V))
  have hL : L ≫ h = strictForget z := F.inclLeft_comp_cone U
  have he : h.forget.map e = b.hom := by
    apply (eHomEquiv V).injective
    change (𝟙 (𝟙_ V)) ≫ h.map (.left b) (.right (ForgetEnrichment.of V z)) = eHomEquiv V b.hom
    rw [Category.id_comp]
    exact F.cone_map_mixed U b (ForgetEnrichment.of V z)
  have hjoint : simplicialJoinBifunctor.map (f ×ₘ 𝟙 Point) ≫
      simplicialJoinBifunctor.map (𝟙 ((N).obj (strictEnrichedSlice z)) ×ₘ
        EnrichedOver.nervePoint (ForgetEnrichment.of V z)) =
      simplicialJoinBifunctor.map (f ×ₘ EnrichedOver.nervePoint (ForgetEnrichment.of V z)) := by
    rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
  have hAppend := nerveJoin_append
    (C := D) (D := U) f (ForgetEnrichment.of V z)
  change (simplicialJoinStdIso n 0).inv ≫ simplicialJoinBifunctor.map _ ≫
    (simplicialNerveJoinIso D U).inv =
    SSet.yonedaEquiv.symm (show (N).obj J _⦋n + 1⦌ from appendEnrichedOrdinalArrow (G ≫ L) e) at hAppend
  have hY : SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (show (N).obj J _⦋n + 1⦌ from appendEnrichedOrdinalArrow (G ≫ L) e))
        = (show (N).obj J _⦋n + 1⦌ from appendEnrichedOrdinalArrow (G ≫ L) e) :=
    Equiv.apply_symm_apply _ _
  change (simplicialJoinStdIso n 0).inv ≫ simplicialJoinBifunctor.map _ ≫
    simplicialJoinBifunctor.map _ ≫ (simplicialNerveJoinIso D U).inv ≫ (N).map h = _
  erw [← Category.assoc (simplicialJoinBifunctor.map (f ×ₘ 𝟙 Point)), hjoint,
    ← Category.assoc, ← Category.assoc, hAppend]
  apply SSet.yonedaEquiv.injective
  erw [SSet.yonedaEquiv_comp, hY, Equiv.apply_symm_apply]
  change appendEnrichedOrdinalArrow (G ≫ L) e ≫ h =
    appendEnrichedOrdinalArrow (G ≫ strictForget z) b.hom
  rw [appendEnrichedOrdinalArrow_post]
  have aux {P Q : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ C} (hPQ : P = Q)
      (hP : P.obj (enrichedOrdinalLast n) = b.left) (hQ : Q.obj (enrichedOrdinalLast n) = b.left) :
      appendEnrichedOrdinalArrow P (eqToHom (congrArg (ForgetEnrichment.of V) hP) ≫ b.hom) =
      appendEnrichedOrdinalArrow Q (eqToHom (congrArg (ForgetEnrichment.of V) hQ) ≫ b.hom) := by
    subst Q
    rfl
  have hh := aux ((Category.assoc G L h).trans (congrArg (G ≫ ·) hL)) rfl rfl
  have h' := hh
  simp only [eqToHom_refl, Category.id_comp] at h'
  rw [he]
  exact h'

private abbrev strictVertex {C : SmallSimplicialCategory.{u}} (z : C)
    (a : strictEnrichedSlice z) := (coherentNerveVertexEquiv (strictEnrichedSlice z)).symm a

private abbrev comparedVertex {C : SmallSimplicialCategory.{u}} (z : C)
    (a : strictEnrichedSlice z) :=
  (strictComparison z).app (op ⦋0⦌) (strictVertex z a)

private abbrev strictSlicePoint {C : SmallSimplicialCategory.{u}} (z : C) (a : strictEnrichedSlice z) :
    𝟙_ V ⟶ (a.left ⟶[V] z) :=
  eHomEquiv V a.hom

set_option backward.isDefEq.respectTransparency false in
private theorem appendPoint_eq_edge {C : SmallSimplicialCategory.{u}}
    (G : cosimplicialThickening.{u}.obj ⦋0⦌ ⟶ C) {z : C}
    (e : ForgetEnrichment.of V (G.obj (enrichedOrdinalLast 0)) ⟶ ForgetEnrichment.of V z) :
    SSet.yonedaEquiv.symm (show (N).obj C _⦋1⦌ from appendEnrichedOrdinalArrow G e) =
      (coherentNerveEdgeOfPoint (C := C) (eHomEquiv V e)).val := by
  let H := appendEnrichedOrdinalArrow G e
  let g : (Δ[1] : V) ⟶ (N).obj C := SSet.yonedaEquiv.symm (show (N).obj C _⦋1⦌ from H)
  have hg : SSet.yonedaEquiv g = (show (N).obj C _⦋1⦌ from H) := Equiv.apply_symm_apply _ _
  have hleft : H.obj coherentIntervalSource = G.obj (enrichedOrdinalLast 0) := by
    have hr := congrArg (fun J : cosimplicialThickening.{u}.obj ⦋0⦌ ⟶ C ↦
      J.obj (enrichedOrdinalLast 0)) (appendEnrichedOrdinalArrow_face G e)
    exact hr
  have hright : H.obj coherentIntervalTarget = z := appendEnrichedOrdinalArrow_last G e
  let d : CoherentNerveEdge (G.obj (enrichedOrdinalLast 0)) z := ⟨g, by
    rw [coherentNerveEdge_source, coherentNerveEdge_target, hg]
    exact ⟨hleft, hright⟩⟩
  change d.val = _
  apply congrArg Subtype.val
  apply (coherentNerveEdgeEquiv (G.obj (enrichedOrdinalLast 0)) z).injective
  let E := coherentNerveEdgeEquiv (G.obj (enrichedOrdinalLast 0)) z
  change E d = E (E.symm (SSet.unitHomEquiv _ (eHomEquiv V e)))
  rw [Equiv.apply_symm_apply, coherentNerveEdgeEquiv_apply]
  apply congrArg (SSet.unitHomEquiv _)
  generalize_proofs hl hr
  revert hl hr
  change ∀ (hl : (SSet.yonedaEquiv g).obj coherentIntervalSource = G.obj (enrichedOrdinalLast 0))
      (hr : (SSet.yonedaEquiv g).obj coherentIntervalTarget = z), _
  rw [hg]
  intro _ _
  unfold LeanFormalizations.Quasicategories.RightMappingComparison.homMap
  rw [coherentIntervalPathIso_hom]
  exact appendEnrichedOrdinalArrow_last_edge G e

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_vertex_joinedEdge {C : SmallSimplicialCategory.{u}}
    (z : C) (a : strictEnrichedSlice z) :
    joinedEdge (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) (comparedVertex z a) =
      (simplicialJoinStdIso 0 0).hom ≫ (coherentNerveEdgeOfPoint (strictSlicePoint z a)).val := by
  let p := EnrichedOver.nervePoint (ForgetEnrichment.of V z)
  let F := strictFibers z
  let := F.enrichment
  change ((F.nerveComparison.app (op ⦋0⦌)) (strictVertex z a)).right = _
  rw [F.nerveComparison_app_right]
  have hVertex : SSet.yonedaEquiv.symm (strictVertex z a) =
      EnrichedOver.nervePoint (C := Over (ForgetEnrichment.of V z)) a := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (objectVertex_nervePoint (show Over (ForgetEnrichment.of V z) from a)).symm
  erw [hVertex]
  apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
  rw [Iso.inv_hom_id_assoc]
  let f : Point ⟶ (N).obj (strictEnrichedSlice z) :=
    EnrichedOver.nervePoint (C := Over (ForgetEnrichment.of V z)) a
  change (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 Point) ≫
    (strictFibers z).nerveCone = _
  have h := strictCone_append z f
  refine h.trans ?_
  let G : cosimplicialThickening.{u}.obj ⦋0⦌ ⟶ strictEnrichedSlice z :=
    SSet.yonedaEquiv (EnrichedOver.nervePoint (C := Over (ForgetEnrichment.of V z)) a)
  have hG : G.obj (enrichedOrdinalLast 0) = a := by
    change (SSet.yonedaEquiv (EnrichedOver.nervePoint (C := Over (ForgetEnrichment.of V z)) a)).obj (enrichedOrdinalLast 0) = a
    erw [EnrichedOver.yonedaEquiv_nervePoint]
    rfl
  exact (appendPoint_eq_edge (G ≫ strictForget z) ((G.obj (enrichedOrdinalLast 0)).hom)).trans
    (congrArg (fun b : strictEnrichedSlice z ↦
      (coherentNerveEdgeOfPoint (strictSlicePoint z b)).val) hG)

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_vertex_base {C : SmallSimplicialCategory.{u}} (z : C)
    (a : strictEnrichedSlice z) :
    baseVertex (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) (comparedVertex z a) =
      nativeVertex C a.left := by
  let := (strictFibers z).enrichment
  have h : SSet.const (strictVertex z a) =
      EnrichedOver.nervePoint (C := Over (ForgetEnrichment.of V z)) a := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact (objectVertex_nervePoint (show Over (ForgetEnrichment.of V z) from a)).symm
  change SSet.const ((strictComparison z).app (op ⦋0⦌) (strictVertex z a)) ≫
    leftJoinExtensionsProjection _ = _
  rw [← SSet.const_comp, h]
  exact ((strictFibers z).nerveComparison_point_projection a).trans (nativeVertex_eq_nervePoint a.left).symm

set_option maxHeartbeats 650000 in
private def joinedTargetIso {C : SmallSimplicialCategory.{u}} (z : C)
    (a b : strictEnrichedSlice z) :
    simplicialOvercategoryFiber (coherentNerveEdgeOfPoint (strictSlicePoint z b)).val
      (nativeVertex C a.left) ≅
    simplicialOvercategoryFiber
      (joinedEdge (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) (comparedVertex z b))
      (baseVertex (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) (comparedVertex z a)) :=
  fiberRestrictIso (simplicialJoinStdIso 0 0) (comparison_vertex_joinedEdge z b).symm _ ≪≫
    simplicialOvercategoryFiberCongr rfl (comparison_vertex_base z a).symm

private theorem joinedTargetIso_probe {C : SmallSimplicialCategory.{u}} (z : C)
    (a b : strictEnrichedSlice z) {T : SSet.{u}}
    (g : T ⟶ simplicialOvercategoryFiber (coherentNerveEdgeOfPoint (strictSlicePoint z b)).val
      (nativeVertex C a.left)) :
    (simplicialOvercategoryFiberHomEquiv
      (joinedEdge (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) (comparedVertex z b))
      (baseVertex (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) (comparedVertex z a)) T
      (g ≫ (joinedTargetIso z a b).hom)).val =
    simplicialJoinBifunctor.map (𝟙 T ×ₘ (simplicialJoinStdIso 0 0).hom) ≫
      (simplicialOvercategoryFiberHomEquiv (coherentNerveEdgeOfPoint (strictSlicePoint z b)).val
        (nativeVertex C a.left) T g).val := by
  let h := simplicialOvercategoryFiberRestrict (simplicialJoinStdIso 0 0).hom
    (comparison_vertex_joinedEdge z b).symm (nativeVertex C a.left)
  let e := simplicialOvercategoryFiberCongr
    (rfl : joinedEdge (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) (comparedVertex z b) = _)
    (comparison_vertex_base z a).symm
  let E := simplicialOvercategoryFiberHomEquiv
    (joinedEdge (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) (comparedVertex z b))
    (baseVertex (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) (comparedVertex z a)) T
  change (E (g ≫ h ≫ e.hom)).val = _
  exact (congrArg (fun k ↦ (E k).val) (Category.assoc g h e.hom).symm).trans
    ((simplicialOvercategoryFiberHomEquiv_congr_hom rfl (comparison_vertex_base z a).symm (g ≫ h)).trans
      (simplicialOvercategoryFiberHomEquiv_restrict _ _ _ g))

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem strictTranspose {C : SmallSimplicialCategory.{u}} (z : C) {T : SSet.{u}}
    (g : T ⟶ (N).obj (strictEnrichedSlice z)) :
    transposeCone (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) (g ≫ strictComparison z) =
      simplicialJoinBifunctor.map (g ×ₘ 𝟙 Point) ≫ (strictFibers z).nerveCone := by
  let p := EnrichedOver.nervePoint (ForgetEnrichment.of V z)
  let F := strictFibers z
  let := F.enrichment
  let E := simplicialJoinUnderRightAdjunction Point
  let A := (N).obj (strictEnrichedSlice z)
  let r : (simplicialJoinUnderRight Point).obj A ⟶ Under.mk p :=
    Under.homMk F.nerveCone F.nerveCone_inr
  change ((E.homEquiv T (Under.mk p)).symm (g ≫ E.homEquiv A (Under.mk p) r)).right = _
  have h := (E.homEquiv_naturality_left_symm g (E.homEquiv A (Under.mk p) r)).trans
    (congrArg ((simplicialJoinUnderRight Point).map g ≫ ·) (Equiv.symm_apply_apply _ r))
  exact congrArg Under.Hom.right h

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem comparison_mapping_probe {C : SmallSimplicialCategory.{u}} (z : C)
    (a b : strictEnrichedSlice z) :
    (rightMappingSpaceIso (strictVertex z a) (strictVertex z b)).hom ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap (strictComparison z)
          (strictVertex z a) (strictVertex z b) ≫
        (sliceMappingPullbackIso (EnrichedOver.nervePoint (ForgetEnrichment.of V z))
          (comparedVertex z a) (comparedVertex z b)).hom ≫ pullback.fst _ _ =
      pointMappingMap (strictForget z) a b ≫ coneSection a.left (strictSlicePoint z b) ≫
        (joinedTargetIso z a b).hom := by
  let p := EnrichedOver.nervePoint (ForgetEnrichment.of V z)
  let a' := comparedVertex z a
  let b' := comparedVertex z b
  let J := simplicialJoinBifunctor.{u}
  let u := strictSlicePoint z b
  apply simplicial_map_ext_std
  intro n f
  apply (simplicialOvercategoryFiberHomEquiv (joinedEdge p b') (baseVertex p a') Δ[n]).injective
  apply Subtype.ext
  let g := (HigherToposTheory.rightMappingSpaceHomEquiv Δ[n] (strictVertex z a) (strictVertex z b) f).val
  let t := f ≫ pointMappingMap (strictForget z) a b
  have hf : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[n] a' b'
        ((f ≫ (rightMappingSpaceIso (strictVertex z a) (strictVertex z b)).hom) ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap (strictComparison z)
            (strictVertex z a) (strictVertex z b))).val = g ≫ strictComparison z := by
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv, rightMappingSpaceIso_probe]
  simp only [Category.assoc] at hf
  have hLeft : (simplicialOvercategoryFiberHomEquiv (joinedEdge p b') (baseVertex p a') Δ[n]
        (f ≫ (rightMappingSpaceIso (strictVertex z a) (strictVertex z b)).hom ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap (strictComparison z)
            (strictVertex z a) (strictVertex z b) ≫
          (sliceMappingPullbackIso p a' b').hom ≫ pullback.fst _ _)).val =
      (simplicialJoinAssociator (Δ[n] : V) Point Point).inv ≫
        J.map (g ×ₘ 𝟙 Point) ≫ (strictFibers z).nerveCone := by
    have h := fiberJoinAssociator p a' b'
      (f ≫ (rightMappingSpaceIso (strictVertex z a) (strictVertex z b)).hom ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap (strictComparison z)
          (strictVertex z a) (strictVertex z b))
    rw [hf, strictTranspose] at h
    simpa only [Category.assoc] using h
  have hRight : (simplicialOvercategoryFiberHomEquiv (joinedEdge p b') (baseVertex p a') Δ[n]
        (f ≫ pointMappingMap (strictForget z) a b ≫ coneSection a.left u ≫ (joinedTargetIso z a b).hom)).val =
      J.map (𝟙 (Δ[n] : V) ×ₘ (simplicialJoinStdIso 0 0).hom) ≫
        (simplicialJoinStdIso n 1).hom ≫ appendConeNerveSimplex a.left u t := by
    let E := simplicialOvercategoryFiberHomEquiv (joinedEdge p b') (baseVertex p a') Δ[n]
    let i := joinedTargetIso z a b
    let c := coneSection a.left u
    let θ := J.map (𝟙 (Δ[n] : V) ×ₘ (simplicialJoinStdIso 0 0).hom)
    let E' := simplicialOvercategoryFiberHomEquiv (coherentNerveEdgeOfPoint u).val (nativeVertex C a.left) Δ[n]
    have h : (E' (t ≫ c)).val = (simplicialJoinStdIso n 1).hom ≫ appendConeNerveSimplex a.left u t := by
      change (E' (t ≫ coneSection a.left u)).val = _
      have h := congrArg (fun k ↦ (E' k).val) (comp_coneSection a.left u t)
      exact h.trans (congrArg Subtype.val (E'.apply_symm_apply _))
    have h₀ : (E (f ≫ pointMappingMap (strictForget z) a b ≫ c ≫ i.hom)).val =
        (E ((t ≫ c) ≫ i.hom)).val := by
      exact congrArg (fun k ↦ (E k).val)
        ((Category.assoc f _ _).symm.trans (Category.assoc t c i.hom).symm)
    exact h₀.trans ((joinedTargetIso_probe z a b (t ≫ c)).trans (congrArg (θ ≫ ·) h))
  let k := (simplicialJoinStdIso n 0).hom
  let A := (simplicialJoinAssociator (Δ[n] : V) Point Point).inv
  let k' := (simplicialJoinStdIso (n + 1) 0).hom
  let g' := (simplicialJoinStdIso n 0).inv ≫ g
  have hg' : k ≫ g' = g := Iso.hom_inv_id_assoc _ _
  have hprod : g ×ₘ 𝟙 Point = (k ×ₘ 𝟙 Point) ≫ (g' ×ₘ 𝟙 Point) := by
    rw [prod_comp, Category.id_comp, hg']
  let G : cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶ strictEnrichedSlice z := SSet.yonedaEquiv g'
  let L := strictForget z
  let b₀ := G.obj (enrichedOrdinalLast (n + 1))
  have hF : coneFunctor a.left b.left t = G ≫ L := coneFunctor_map L a b f
  have hLast : b₀ = b := coneFunctor_last (C := strictEnrichedSlice z) a b f
  have hLeg : b₀.hom = eqToHom (congrArg (fun d : strictEnrichedSlice z ↦ d.left) hLast) ≫ b.hom := by
    have aux {d e : strictEnrichedSlice z} (h : d = e) :
        d.hom = eqToHom (congrArg (fun q : strictEnrichedSlice z ↦ q.left) h) ≫ e.hom := by
      subst e
      simp
    exact aux hLast
  have hAppend : (simplicialJoinStdIso (n + 1) 0).inv ≫ J.map (g' ×ₘ 𝟙 Point) ≫
      (strictFibers z).nerveCone = appendConeNerveSimplex a.left u t := by
    refine (strictCone_append z g').trans ?_
    unfold appendConeNerveSimplex appendConeFunctor
    apply congrArg SSet.yonedaEquiv.symm
    change appendEnrichedOrdinalArrow (G ≫ L) b₀.hom =
      appendEnrichedOrdinalArrow (coneFunctor a.left b.left t)
        (eqToHom (congrArg (ForgetEnrichment.of V) (coneFunctor_last a.left b.left t)) ≫ b.hom)
    rw [hLeg]
    have aux {P Q : cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶ C} (h : P = Q)
        (hp : P.obj (enrichedOrdinalLast (n + 1)) = b.left)
        (hq : Q.obj (enrichedOrdinalLast (n + 1)) = b.left) :
        appendEnrichedOrdinalArrow P (eqToHom (congrArg (ForgetEnrichment.of V) hp) ≫ b.hom) =
        appendEnrichedOrdinalArrow Q (eqToHom (congrArg (ForgetEnrichment.of V) hq) ≫ b.hom) := by
      subst Q
      rfl
    exact aux hF.symm (congrArg (fun d : strictEnrichedSlice z ↦ d.left) hLast)
      (coneFunctor_last a.left b.left t)
  have hTail : J.map (g ×ₘ 𝟙 Point) ≫ (strictFibers z).nerveCone =
      J.map (k ×ₘ 𝟙 Point) ≫ k' ≫ appendConeNerveSimplex a.left u t := by
    have h := congrArg (k' ≫ ·) hAppend
    simp only [k', Iso.hom_inv_id_assoc] at h
    rw [hprod, CategoryTheory.Functor.map_comp, Category.assoc, h]
  have hAssoc : A ≫ J.map (k ×ₘ 𝟙 Point) ≫ k' =
      J.map (𝟙 (Δ[n] : V) ×ₘ (simplicialJoinStdIso 0 0).hom) ≫ (simplicialJoinStdIso n 1).hom :=
    associator_joinPoint n
  have hJoin : A ≫ J.map (g ×ₘ 𝟙 Point) ≫ (strictFibers z).nerveCone =
      J.map (𝟙 (Δ[n] : V) ×ₘ (simplicialJoinStdIso 0 0).hom) ≫
        (simplicialJoinStdIso n 1).hom ≫ appendConeNerveSimplex a.left u t := by
    rw [hTail]
    simpa only [Category.assoc] using congrArg (· ≫ appendConeNerveSimplex a.left u t) hAssoc
  simpa only [Category.assoc] using hLeft.trans (hJoin.trans hRight.symm)

private def baseIso {C : SmallSimplicialCategory.{u}} (z : C)
    (a : strictEnrichedSlice z) :
    HigherToposTheory.rightMappingSpace (objectVertex (C := C) a.left) (objectVertex (C := C) z) ≅
      simplicialOvercategoryFiber (EnrichedOver.nervePoint (ForgetEnrichment.of V z))
        (baseVertex (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) (comparedVertex z a)) :=
  simplicialOvercategoryFiberCongr (nativeVertex_eq_nervePoint z) (comparison_vertex_base z a).symm

private def pointUnitIso : Point ≅ 𝟙_ V :=
  stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit

private theorem pointUnitIso_const {A : SSet.{u}} (v : 𝟙_ V ⟶ A) :
    pointUnitIso.hom ≫ v = SSet.const (SSet.unitHomEquiv A v) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  change v.app (op ⦋0⦌) (SSet.yonedaEquiv (pointUnitIso.hom)) = v.app (op ⦋0⦌) PUnit.unit
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem sourceVertex_probe {C : SmallSimplicialCategory.{u}} (z : C)
    (a : strictEnrichedSlice z) :
    pointUnitIso.hom ≫ strictSlicePoint z a ≫ coherentHomToRightMapping a.left z ≫
      (baseIso z a).hom =
    sourceVertex (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) (comparedVertex z a) := by
  let p := EnrichedOver.nervePoint (ForgetEnrichment.of V z)
  let a' := comparedVertex z a
  let u := strictSlicePoint z a
  let r := coherentHomToRightMapping a.left z
  let g := pointUnitIso.hom ≫ u ≫ r
  let E := simplicialOvercategoryIsoShared p
  apply (simplicialOvercategoryFiberHomEquiv p (baseVertex p a') Point).injective
  apply Subtype.ext
  let P := simplicialOvercategoryFiberHomEquiv p (baseVertex p a') Point
  have hg₀ : pointUnitIso.hom ≫ u ≫ r ≫ (baseIso z a).hom = g ≫ (baseIso z a).hom :=
    (Category.assoc pointUnitIso.hom u (r ≫ (baseIso z a).hom)).symm.trans
      (Category.assoc (pointUnitIso.hom ≫ u) r (baseIso z a).hom).symm
  have hg₁ := (congrArg (fun k ↦ (P k).val) hg₀).trans
    (simplicialOvercategoryFiberHomEquiv_congr_hom (nativeVertex_eq_nervePoint z)
      (comparison_vertex_base z a).symm g)
  refine hg₁.trans ?_
  have h₁ : (simplicialOvercategoryFiberHomEquiv p (baseVertex p a') Point (sourceVertex p a')).val =
      joinedEdge p a' := by
    rw [simplicialOvercategoryFiberHomEquiv_val, sourceVertex, pullback.lift_fst,
      ← simplicialOvercategoryIsoShared_homEquiv, Category.assoc, E.inv_hom_id, Category.comp_id]
    have h := overcategoryConeDiagram_homEquiv p a'
    let A := (simplicialJoinUnderRightAdjunction Point).homEquiv Point (Under.mk p)
    have h₀ : A.symm (SSet.const a') = Under.homMk (joinedEdge p a')
        (simplicialJoinInr_overcategoryConeDiagram p a') :=
      (congrArg A.symm h.symm).trans (Equiv.symm_apply_apply _ _)
    exact congrArg Under.Hom.right h₀
  rw [h₁, comparison_vertex_joinedEdge]
  apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
  rw [Iso.inv_hom_id_assoc]
  change edgeOfRightPoint g = _
  have h' := congrArg (fun f : Point ⟶ (a.left ⟶[V] z) ↦ f ≫ r) (pointUnitIso_const u)
  have h'' : pointUnitIso.hom ≫ u ≫ r =
      SSet.const (coherentNerveEdgeEquiv a.left z (coherentNerveEdgeOfPoint u)) ≫ r := by
    rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply, ← Category.assoc]
    exact h'
  rw [show g = _ from h'']
  exact canonicalRightEdge (coherentNerveEdgeOfPoint u)

set_option backward.isDefEq.respectTransparency false in
private theorem joinedTargetIso_restrict {C : SmallSimplicialCategory.{u}} (z : C)
    (a b : strictEnrichedSlice z) :
    (joinedTargetIso z a b).hom ≫ targetRestriction (EnrichedOver.nervePoint (ForgetEnrichment.of V z))
        (comparedVertex z a) (comparedVertex z b) =
      coneRestrictTarget a.left (strictSlicePoint z b) ≫ (baseIso z a).hom := by
  let p := EnrichedOver.nervePoint (ForgetEnrichment.of V z)
  let a' := comparedVertex z a
  let b' := comparedVertex z b
  let J := simplicialJoinBifunctor.{u}
  let T := simplicialOvercategoryFiber (coherentNerveEdgeOfPoint (strictSlicePoint z b)).val
    (nativeVertex C a.left)
  apply (simplicialOvercategoryFiberHomEquiv p (baseVertex p a') T).injective
  apply Subtype.ext
  let H := simplicialOvercategoryFiberHomEquiv p (baseVertex p a') T
  let E := joinedTargetIso z a b
  let F := baseIso z a
  let i := simplicialJoinInr Point Point
  let φ := (simplicialJoinStdIso 0 0).hom
  let c := coneRestrictTarget a.left (strictSlicePoint z b)
  let q := (coherentNerveEdgeOfPoint (strictSlicePoint z b)).val
  let x := nativeVertex C a.left
  let r := targetRestriction p a' b'
  let W := simplicialOvercategoryFiberHomEquiv q x T
  have h₀ := (simplicialOvercategoryFiberHomEquiv_restrict i
    (simplicialJoinInr_overcategoryConeDiagram p b') (baseVertex p a') E.hom)
  have h₁ : (simplicialOvercategoryFiberHomEquiv (joinedEdge p b') (baseVertex p a') T E.hom).val =
      J.map (𝟙 T ×ₘ φ) ≫ (W (𝟙 T)).val := by
    simpa only [Category.id_comp] using joinedTargetIso_probe z a b (𝟙 T)
  have h₂ := (simplicialOvercategoryFiberHomEquiv_congr_hom (nativeVertex_eq_nervePoint z)
    (comparison_vertex_base z a).symm c)
  have h₃ := simplicialOvercategoryFiberHomEquiv_restrict (stdSimplex.δ (0 : Fin 2))
    (coherentNerveEdgeOfPoint_target (strictSlicePoint z b)) x (𝟙 T)
  have hi : (𝟙 T ×ₘ i) ≫ (𝟙 T ×ₘ φ) = 𝟙 T ×ₘ stdSimplex.δ (0 : Fin 2) := by
    rw [prod_comp, Category.id_comp]
    exact congrArg (𝟙 T ×ₘ ·) LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr
  change (H (E.hom ≫ r)).val = (H (c ≫ F.hom)).val
  calc
    _ = J.map (𝟙 T ×ₘ i) ≫ (J.map (𝟙 T ×ₘ φ) ≫ (W (𝟙 T)).val) :=
      h₀.trans (congrArg (J.map (𝟙 T ×ₘ i) ≫ ·) h₁)
    _ = J.map (𝟙 T ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ (W (𝟙 T)).val := by
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hi]
    _ = (simplicialOvercategoryFiberHomEquiv (nativeVertex C z) x T c).val := by
      simpa only [Category.id_comp] using h₃.symm
    _ = _ := h₂.symm

private theorem coherentHomToRightMapping_postcompose {C : SmallSimplicialCategory.{u}}
    (a : C) {b z : C} (u : 𝟙_ V ⟶ (b ⟶[V] z)) :
    coherentHomToRightMapping a b ≫ coneSection a u ≫ coneRestrictTarget a u =
      enrichedHomPostcompose a u ≫ coherentHomToRightMapping a z := by
  let E := coherentNerveRightMappingIsoOfObjects a z
  let q := projectionMate coherentRightMappingAdjunction coherentRightMappingProjection
  apply (cancel_mono E.hom).1
  have h := coneSectionPostcomp_compare a u
  have h' : coneSection a u ≫ coneRestrictTarget a u ≫ E.hom =
      (coherentNerveRightMappingIsoOfObjects a b).hom ≫
        (rightMappingSingular coherentRealizationObjectsIso).map (enrichedHomPostcompose a u) :=
    (Category.assoc _ _ _).symm.trans h
  change (q.app _ ≫ (coherentNerveRightMappingIsoOfObjects a b).inv) ≫
      (coneSection a u ≫ coneRestrictTarget a u) ≫ E.hom =
    (enrichedHomPostcompose a u ≫ q.app _ ≫ E.inv) ≫ E.hom
  simp only [Category.assoc, h', Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact (q.naturality (enrichedHomPostcompose a u)).symm

private theorem coherentHom_homotopyInverse {C : SmallSimplicialCategory.{u}}
    [localKan : ∀ x y : C, (x ⟶[V] y).KanComplex] (a b : C) :
    HasSimplicialHomotopyInverse (coherentHomToRightMapping a b) := by
  have : ((N).obj C).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment V C) _ _ localKan
  let := rightMappingSpace_kanComplex (objectVertex (C := C) a) (objectVertex (C := C) b)
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (coherentHomToRightMapping_geometric a b (localKan a b)))

private theorem coneSection_homotopyInverse {C : SmallSimplicialCategory.{u}} [((N).obj C).Quasicategory]
    (a : C) {b z : C} (u : 𝟙_ V ⟶ (b ⟶[V] z)) :
    HasSimplicialHomotopyInverse (coneSection a u) := by
  let K := toKanHomotopyCategory.{u}
  let := kanComplex_simplicialOvercategoryFiber (coherentNerveEdgeOfPoint u).val (nativeVertex C a)
  let := rightMappingSpace_kanComplex (objectVertex (C := C) a) (objectVertex (C := C) b)
  have aux (v : Point ⟶ (N).obj C)
      (h : stdSimplex.δ (1 : Fin 2) ≫ (coherentNerveEdgeOfPoint u).val = v) :
      trivialKanFibrations (simplicialOvercategoryFiberRestrict _ h (nativeVertex C a)) := by
    subst v
    exact trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne _
      leftAnodyneExtensions_initialEndpoint (coherentNerveEdgeOfPoint u).val (nativeVertex C a)
  have h : trivialKanFibrations (coneRestrictSource a u) :=
    aux _ (coherentNerveEdgeOfPoint_source u)
  let : IsIso (K.map (coneRestrictSource a u)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations h)
  let : IsIso (K.map (coneSection a u) ≫ K.map (coneRestrictSource a u)) := by
    rw [← CategoryTheory.Functor.map_comp, coneSection_comp_source, CategoryTheory.Functor.map_id]
    infer_instance
  let : IsIso (K.map (coneSection a u)) := IsIso.of_isIso_comp_right _ (K.map (coneRestrictSource a u))
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 inferInstance

private theorem coherentHom_pointMapping {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) (a b : C) :
    coherentHomToRightMapping a b ≫ pointMappingMap F a b =
      F.map a b ≫ coherentHomToRightMapping (F.obj a) (F.obj b) := by
  let E := coherentNerveRightMappingIsoOfObjects (F.obj a) (F.obj b)
  let q := projectionMate coherentRightMappingAdjunction coherentRightMappingProjection
  apply (cancel_mono E.hom).1
  change (q.app _ ≫ (coherentNerveRightMappingIsoOfObjects a b).inv) ≫ pointMappingMap F a b ≫ E.hom =
    (F.map a b ≫ (q.app _ ≫ E.inv)) ≫ E.hom
  have h : pointMappingMap F a b ≫ E.hom = (coherentNerveRightMappingIsoOfObjects a b).hom ≫
      (rightMappingSingular coherentRealizationObjectsIso).map (F.map a b) :=
    pointMappingIso_naturality F a b
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact (q.naturality (F.map a b)).symm

private theorem homotopyInverse_comp {A B D : SSet.{u}} [A.KanComplex] [B.KanComplex] [D.KanComplex]
    {f : A ⟶ B} {g : B ⟶ D} (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) := by
  let K := toKanHomotopyCategory.{u}
  let : IsIso (K.map f) := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hf
  let : IsIso (K.map g) := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hg
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  rw [CategoryTheory.Functor.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem strictComparison_mapping {C : SmallSimplicialCategory.{u}} (z : C)
    [localKan : ∀ x y : C, (x ⟶[V] y).KanComplex]
    (a b : strictEnrichedSlice z) [Fibration (enrichedHomPostcompose a.left (strictSlicePoint z b))] :
    HasSimplicialHomotopyInverse (coherentHomToRightMapping a b ≫
      (rightMappingSpaceIso (strictVertex z a) (strictVertex z b)).hom ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap (strictComparison z)
        (strictVertex z a) (strictVertex z b) ≫
      (sliceMappingPullbackIso (EnrichedOver.nervePoint (ForgetEnrichment.of V z))
        (comparedVertex z a) (comparedVertex z b)).hom) := by
  let p := EnrichedOver.nervePoint (ForgetEnrichment.of V z)
  let a' := comparedVertex z a
  let b' := comparedVertex z b
  let u := strictSlicePoint z b
  let v := strictSlicePoint z a
  let e := joinedTargetIso z a b
  let j := baseIso z a
  let h := enrichedHomPostcompose a.left u
  let s := targetRestriction p a' b'
  let k := sourceVertex p a'
  let m := coherentHomToRightMapping a.left b.left ≫ coneSection a.left u ≫ e.hom
  let l := coherentHomToRightMapping a.left z ≫ j.hom
  let t := pointUnitIso.{u}.inv
  let : ((N).obj C).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment V C) _ _ localKan
  let := rightMappingSpace_kanComplex (objectVertex (C := C) a.left) (objectVertex (C := C) b.left)
  let := rightMappingSpace_kanComplex (objectVertex (C := C) a.left) (objectVertex (C := C) z)
  let := kanComplex_simplicialOvercategoryFiber (coherentNerveEdgeOfPoint u).val (nativeVertex C a.left)
  let := kanComplex_simplicialOvercategoryFiber (joinedEdge p b') (baseVertex p a')
  let := kanComplex_simplicialOvercategoryFiber p (baseVertex p a')
  let j₀ := simplicialJoinInr Point Point
  let : Mono j₀ := by
    let φ := (simplicialJoinStdIso 0 0).hom
    have hi : j₀ ≫ φ = stdSimplex.δ (0 : Fin 2) :=
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr
    let : Mono (j₀ ≫ φ) := hi.symm ▸ inferInstance
    exact mono_of_mono _ φ
  let : Fibration s := fibration_of_isRightFibration_of_kanComplex _
    (isRightFibration_simplicialOvercategoryFiberRestrict j₀ _ _)
  let : Fibration h := inferInstance
  let : (𝟙_ V).KanComplex := (kanComplex_iff_hornFilling _).2 fun _ _ f ↦
    ⟨CartesianMonoidalCategory.isTerminalTensorUnit.from _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩
  let : Point.KanComplex := (kanComplex_iff_hornFilling _).2 fun _ _ f ↦
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have ha : t ≫ k = v ≫ l := by
    dsimp only [t, k, v, l]
    rw [← sourceVertex_probe, Iso.inv_hom_id_assoc]
  have hb : m ≫ s = h ≫ l := by
    change (coherentHomToRightMapping a.left b.left ≫ coneSection a.left u ≫ e.hom) ≫ s =
      h ≫ coherentHomToRightMapping a.left z ≫ j.hom
    calc
      _ = coherentHomToRightMapping a.left b.left ≫ coneSection a.left u ≫ (e.hom ≫ s) := by
        simp only [Category.assoc]
      _ = _ := by
        rw [joinedTargetIso_restrict z a b]
        have hp := congrArg (· ≫ j.hom) (coherentHomToRightMapping_postcompose a.left u)
        simpa only [Category.assoc] using hp
  have hm : HasSimplicialHomotopyInverse m := homotopyInverse_comp
    (coherentHom_homotopyInverse a.left b.left) (homotopyInverse_comp
      (coneSection_homotopyInverse a.left u) (hasSimplicialHomotopyInverse_of_isIso e.hom))
  have hl : HasSimplicialHomotopyInverse l := homotopyInverse_comp
    (coherentHom_homotopyInverse a.left z) (hasSimplicialHomotopyInverse_of_isIso j.hom)
  have hE := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    t m l ha hb (hasSimplicialHomotopyInverse_of_isIso t) hm hl
  suffices eq : coherentHomToRightMapping a b ≫
      (rightMappingSpaceIso (strictVertex z a) (strictVertex z b)).hom ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap (strictComparison z)
        (strictVertex z a) (strictVertex z b) ≫ (sliceMappingPullbackIso p a' b').hom =
      pullback.map h v s k m t l hb.symm ha.symm by
    rw [eq]
    exact hE
  apply pullback.hom_ext
  · have hFst : pullback.map h v s k m t l hb.symm ha.symm ≫ pullback.fst s k =
        pullback.fst h v ≫ m := pullback.lift_fst _ _ _
    rw [hFst]
    simp only [Category.assoc]
    rw [← Category.assoc (rightMappingSpaceIso (strictVertex z a) (strictVertex z b)).hom,
      Category.assoc, comparison_mapping_probe]
    rw [← Category.assoc (coherentHomToRightMapping a b), coherentHom_pointMapping]
    exact Category.assoc ((strictForget z).map a b)
      (coherentHomToRightMapping a.left b.left)
      (coneSection a.left u ≫ (joinedTargetIso z a b).hom)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private def ordinaryPointEdge {C : SmallSimplicialCategory.{u}} {a b : C}
    (g : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) :
    SSet.Edge (objectVertex (C := C) a) (objectVertex (C := C) b) := by
  let e := coherentNerveEdgeOfPoint (C := C) (eHomEquiv V g)
  exact SSet.Edge.mk (SSet.yonedaEquiv e.val)
    (by
      rw [← (coherentNerveVertexEquiv C).apply_eq_iff_eq, Equiv.apply_symm_apply,
        ← SSet.stdSimplex.yonedaEquiv_δ_comp]
      exact e.property.1)
    (by
      rw [← (coherentNerveVertexEquiv C).apply_eq_iff_eq, Equiv.apply_symm_apply,
        ← SSet.stdSimplex.yonedaEquiv_δ_comp]
      exact e.property.2)

private abbrev ordinaryPointHom {C : SmallSimplicialCategory.{u}} {a b : C}
    (g : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) :=
  SSet.HomotopyCategory.homMk (ordinaryPointEdge (C := C) g)

private theorem ordinaryNerve_vertex {C : SmallSimplicialCategory.{u}} (a : C) :
    (ordinaryToSimplicialNerve (ForgetEnrichment V C)).app (op ⦋0⦌)
      (nerveEquiv.symm (ForgetEnrichment.of V a)) = objectVertex (C := C) a := by
  let e := coherentNerveVertexEquiv C
  let v : (N).obj C _⦋0⦌ :=
    ordinaryChainSimplex (C := ForgetEnrichment V C) (nerveEquiv.symm (ForgetEnrichment.of V a))
  apply e.injective
  change e v = e (e.symm a)
  exact ((coherentNerveVertexEquiv_eval v).trans (show v.obj _ = a from rfl)).trans
    (e.apply_symm_apply a).symm

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryNerve_edge {C : SmallSimplicialCategory.{u}} {a b : C}
    (g : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) :
    ((nerve.edgeMk g).map (ordinaryToSimplicialNerve (ForgetEnrichment V C))).ofEq
        (ordinaryNerve_vertex a) (ordinaryNerve_vertex b) =
      ordinaryPointEdge (C := C) g := by
  let U := ForgetEnrichment V C
  let f := ordinaryToSimplicialNerve U
  let H := ordinaryChainSimplex (ComposableArrows.mk₁ g)
  let e : CoherentNerveEdge a b := ⟨SSet.yonedaEquiv.symm
    (show (N).obj C _⦋1⦌ from H), by
      rw [coherentNerveEdge_source, coherentNerveEdge_target, Equiv.apply_symm_apply]
      exact ⟨rfl, rfl⟩⟩
  have h : e = coherentNerveEdgeOfPoint (eHomEquiv V g) := by
    apply (coherentNerveEdgeEquiv a b).injective
    let E := coherentNerveEdgeEquiv a b
    change E e = E (E.symm (SSet.unitHomEquiv _ (eHomEquiv V g)))
    rw [Equiv.apply_symm_apply, coherentNerveEdgeEquiv_apply]
    apply congrArg (SSet.unitHomEquiv _)
    generalize_proofs h₀ h₁
    revert h₀ h₁
    let j : (N).obj C _⦋1⦌ := H
    have he : SSet.yonedaEquiv e.val = j := Equiv.apply_symm_apply _ _
    change ∀ hs ht, coherentIntervalPathIso.hom ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap (SSet.yonedaEquiv e.val) hs ht = _
    rw [he]
    intro _ _
    simp only [LeanFormalizations.Quasicategories.RightMappingComparison.homMap, eqToHom_refl, Category.comp_id]
    change coherentIntervalPathIso.hom ≫ H.map coherentIntervalSource coherentIntervalTarget = _
    rw [ordinaryChainSimplex_map (ComposableArrows.mk₁ g) _ _ (by decide), ← Category.assoc]
    have ht : coherentIntervalPathIso.hom ≫ CartesianMonoidalCategory.toUnit _ = 𝟙 (𝟙_ V) :=
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    rw [ht, Category.id_comp]
    rfl
  apply SSet.Edge.ext
  change H = SSet.yonedaEquiv (coherentNerveEdgeOfPoint (eHomEquiv V g)).val
  rw [← h]
  exact (Equiv.apply_symm_apply _ _).symm

private theorem ordinaryPointHom_id {C : SmallSimplicialCategory.{u}} (a : C) :
    ordinaryPointHom (C := C) (𝟙 (ForgetEnrichment.of V a)) = 𝟙 _ := by
  let X := ForgetEnrichment.of V a
  let F := ordinaryToSimplicialNerve (ForgetEnrichment V C)
  let h := ordinaryNerve_vertex a
  have idEq : ((nerve.edgeMk (𝟙 X)).map F).ofEq h h = SSet.Edge.id (objectVertex (C := C) a) := by
    apply SSet.Edge.ext
    change ((nerve.edgeMk (𝟙 X)).map F).edge = (SSet.Edge.id (objectVertex (C := C) a)).edge
    have hw := (congrArg (fun d ↦ d.map F) (nerve.edgeMk_id X)).trans (SSet.Edge.map_id _ _)
    exact (congrArg SSet.Edge.edge hw).trans (congrArg (fun d ↦ (SSet.Edge.id d).edge) h)
  change SSet.HomotopyCategory.homMk (ordinaryPointEdge (C := C) (𝟙 X)) = _
  rw [← ordinaryNerve_edge, idEq, SSet.HomotopyCategory.homMk_id]

private theorem ordinaryPointHom_comp {C : SmallSimplicialCategory.{u}} {a b c : C}
    (g : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b)
    (h : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c) :
    ordinaryPointHom (C := C) g ≫ ordinaryPointHom (C := C) h = ordinaryPointHom (C := C) (g ≫ h) := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff g h (g ≫ h)).2 rfl
  have t' := t.map (ordinaryToSimplicialNerve (ForgetEnrichment V C))
  let T : SSet.Edge.CompStruct (ordinaryPointEdge (C := C) g) (ordinaryPointEdge (C := C) h)
      (ordinaryPointEdge (C := C) (g ≫ h)) :=
    SSet.Edge.CompStruct.mk t'.simplex
      (t'.d₂.trans (congrArg SSet.Edge.edge (ordinaryNerve_edge g)))
      (t'.d₀.trans (congrArg SSet.Edge.edge (ordinaryNerve_edge h)))
      (t'.d₁.trans (congrArg SSet.Edge.edge (ordinaryNerve_edge (g ≫ h))))
  exact SSet.HomotopyCategory.homMk_comp_homMk T

private theorem rightMappingFace (i : Fin 2) :
    AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by
  fin_cases i <;> ext k : 3 <;> fin_cases k <;> rfl

private def rightPointEdge {Q : SSet.{u}} {x y : Q _⦋0⦌}
    (f : Point ⟶ HigherToposTheory.rightMappingSpace x y) : SSet.Edge x y := by
  let e := rightMappingSpaceStdSimplexEquiv x y 0 f
  refine SSet.Edge.mk (SSet.yonedaEquiv e.val) ?_ ?_
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    have hi : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by
      ext i : 3
      fin_cases i
      rfl
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ e.val) = _
    rw [← hi, e.property.1, SSet.yonedaEquiv_const]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    have hi : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
      ext i : 3
      fin_cases i
      rfl
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ e.val) = _
    rw [← hi, e.property.2, SSet.yonedaEquiv_const]

private theorem rightPointEdge_compStruct {Q : SSet.{u}} {x y : Q _⦋0⦌}
    (g : (Δ[1] : V) ⟶ HigherToposTheory.rightMappingSpace x y) :
    Nonempty (SSet.Edge.CompStruct (SSet.Edge.id x)
      (rightPointEdge (SSet.stdSimplex.δ (0 : Fin 2) ≫ g))
      (rightPointEdge (SSet.stdSimplex.δ (1 : Fin 2) ≫ g))) := by
  let e := rightMappingSpaceStdSimplexEquiv x y 1 g
  have hr (i : Fin 2) : Q.δ i.castSucc (SSet.yonedaEquiv e.val) =
      (rightPointEdge (SSet.stdSimplex.δ i ≫ g)).edge := by
    have h := rightMappingSpaceStdSimplexEquiv_naturality x y (SimplexCategory.δ i) g
    rw [rightMappingFace] at h
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg SSet.yonedaEquiv h.symm
  refine ⟨SSet.Edge.CompStruct.mk (SSet.yonedaEquiv e.val) ?_ (hr 0) (hr 1)⟩
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
  have hlast : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) := by
    ext i : 3
    fin_cases i <;> rfl
  change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ e.val) = _
  rw [← hlast, e.property.1]
  rw [← SSet.comp_const (SSet.stdSimplex.σ (0 : Fin 1)) x,
    SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const, SSet.Edge.id_edge]

private def rightMappingComponents {Q : SSet.{u}} {x y : Q _⦋0⦌} :
    π₀ (HigherToposTheory.rightMappingSpace x y) →
      (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :=
  π₀.lift (fun d ↦ SSet.HomotopyCategory.homMk (rightPointEdge (SSet.yonedaEquiv.symm d))) fun a b g ↦ by
    let p := SSet.yonedaEquiv.symm g.edge
    obtain ⟨h⟩ := rightPointEdge_compStruct p
    have h' := SSet.HomotopyCategory.homMk_comp_homMk h
    rw [SSet.HomotopyCategory.homMk_id, Category.id_comp] at h'
    rw [g.δ_zero_yonedaEquiv_symm, g.δ_one_yonedaEquiv_symm] at h'
    exact h'.symm

private theorem rightMappingComponents_point {C : SmallSimplicialCategory.{u}} {a b : C}
    (g : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) :
    rightMappingComponents (π₀.mk (SSet.yonedaEquiv (pointUnitIso.hom ≫
      eHomEquiv V g ≫ coherentHomToRightMapping a b))) = ordinaryPointHom (C := C) g := by
  rw [rightMappingComponents, π₀.lift_mk, Equiv.symm_apply_apply]
  congr 1
  apply SSet.Edge.ext
  change SSet.yonedaEquiv (rightMappingSpaceStdSimplexEquiv _ _ 0 _).val = _
  rw [rightMappingSpaceStdSimplexEquiv_val, ← rightMappingSpaceHomEquiv_val]
  change SSet.yonedaEquiv (edgeOfRightPoint (pointUnitIso.hom ≫
    eHomEquiv V g ≫ coherentHomToRightMapping a b)) = _
  let u := eHomEquiv V g
  let r := coherentHomToRightMapping a b
  let G := coherentNerveEdgeOfPoint (C := C) u
  have hu : SSet.unitHomEquiv _ u = coherentNerveEdgeEquiv a b G :=
    ((coherentNerveEdgeEquiv a b).apply_symm_apply _).symm
  have h : pointUnitIso.hom ≫ u ≫ r =
      (SSet.const (coherentNerveEdgeEquiv a b G) : Point ⟶ _) ≫ r :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ r) ((pointUnitIso_const u).trans (congrArg SSet.const hu)))
  exact congrArg SSet.yonedaEquiv ((congrArg edgeOfRightPoint h).trans (canonicalRightEdge G))

private theorem ordinaryPointHom_eq_of_components {C : SmallSimplicialCategory.{u}} {a b : C}
    (f g : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b)
    (h : π₀.mk (SSet.unitHomEquiv _ (eHomEquiv V f)) =
      π₀.mk (SSet.unitHomEquiv _ (eHomEquiv V g))) :
    ordinaryPointHom (C := C) f = ordinaryPointHom (C := C) g := by
  have hh := congrArg (mapπ₀ (coherentHomToRightMapping a b)) h
  change π₀.mk ((coherentHomToRightMapping a b).app (op ⦋0⦌) (SSet.unitHomEquiv _ (eHomEquiv V f))) =
    π₀.mk ((coherentHomToRightMapping a b).app (op ⦋0⦌) (SSet.unitHomEquiv _ (eHomEquiv V g))) at hh
  have he (j : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) :
      SSet.yonedaEquiv (pointUnitIso.hom ≫ eHomEquiv V j ≫ coherentHomToRightMapping a b) =
      (coherentHomToRightMapping a b).app (op ⦋0⦌) (SSet.unitHomEquiv _ (eHomEquiv V j)) := by
    let u := eHomEquiv V j
    let r := coherentHomToRightMapping a b
    have h₀ : pointUnitIso.hom ≫ u ≫ r = (SSet.const (SSet.unitHomEquiv _ u) : Point ⟶ _) ≫ r :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) (pointUnitIso_const u))
    let q : Point ⟶ (a ⟶[V] b) := SSet.const (SSet.unitHomEquiv _ u)
    exact (congrArg SSet.yonedaEquiv h₀).trans
      ((SSet.yonedaEquiv_comp q r).trans (congrArg (r.app (op ⦋0⦌)) (SSet.yonedaEquiv_const _)))
  exact (rightMappingComponents_point f).symm.trans ((congrArg rightMappingComponents
    ((congrArg π₀.mk (he f)).trans (hh.trans (congrArg π₀.mk (he g)).symm))).trans
    (rightMappingComponents_point g))

private theorem isIso_homMk_congr_edge {Q : SSet.{u}} {x y x' y' : Q _⦋0⦌}
    (e : SSet.Edge x y) (f : SSet.Edge x' y') (h : e.edge = f.edge)
    (hf : IsIso (SSet.HomotopyCategory.homMk f)) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  have hx : x = x' := e.src_eq.symm.trans ((congrArg (Q.δ 1) h).trans f.src_eq)
  have hy : y = y' := e.tgt_eq.symm.trans ((congrArg (Q.δ 0) h).trans f.tgt_eq)
  subst x' y'
  exact (SSet.Edge.ext h : e = f).symm ▸ hf

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryPointEdge_map_simplex {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) {x y : C}
    (g : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V y) :
    ((ordinaryPointEdge (C := C) g).map ((N).map F)).edge =
      (ordinaryPointEdge (C := D) (F.forget.map g)).edge := by
  rw [ordinaryPointEdge, ordinaryPointEdge]
  change ((N).map F).app (op ⦋1⦌) (SSet.yonedaEquiv
      (coherentNerveEdgeOfPoint (C := C) (eHomEquiv V g)).val) =
    SSet.yonedaEquiv (coherentNerveEdgeOfPoint (C := D) (eHomEquiv V (F.forget.map g))).val
  rw [← SSet.yonedaEquiv_comp]
  apply congrArg SSet.yonedaEquiv
  exact pointEdge_ambient F (eHomEquiv V g)

/-! ### The bifibrant model slice -/

section ModelSlice

variable {C : SmallSimplicialCategory.{u}} [ModelCategory (ForgetEnrichment V C)]

private abbrev B := DerivedQuillenAdjunction.bifibrant C

private abbrev Bι : B (C := C) ⟶ C := DerivedQuillenAdjunction.bifibrantInclusion C

private theorem bifibrantInclusion_map {x y : B (C := C)}
    (f : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V y) :
    (Bι (C := C)).forget.map f =
      ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f) := by
  change ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f ≫ 𝟙 _) = _
  rw [Category.comp_id]

private theorem bifibrantInclusion_fromMap {x y : B (C := C)}
    (f : ForgetEnrichment.of V x.val ⟶ ForgetEnrichment.of V y.val) :
    (Bι (C := C)).forget.map
      (show ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V y from
        ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f)) = f := by
  rw [bifibrantInclusion_map, ForgetEnrichment.homTo_homOf]
  exact ForgetEnrichment.homOf_homTo V f

/-- A strict slice arrow is fibrant when its original structure map is a fibration. -/
private def IsFibratingSliceObject (z : B (C := C)) (a : strictEnrichedSlice z) : Prop :=
  Fibration ((Bι (C := C)).forget.map a.hom)

/-- The full enriched subcategory of the strict slice on bifibrant slice objects. -/
def fibratingSlice (z : DerivedQuillenAdjunction.bifibrant C) : SmallSimplicialCategory.{u} :=
  fullSimplicialSubcategory (strictEnrichedSlice z) (IsFibratingSliceObject z)

private abbrev sliceInclusion (z : B (C := C)) : fibratingSlice z ⟶ strictEnrichedSlice z :=
  fullSimplicialInclusion _ _

/-- The canonical comparison to the ordinary slice of the coherent nerve.
It is the restriction of the existing strict-slice nerve comparison. -/
def comparison (z : DerivedQuillenAdjunction.bifibrant C) :
    (N).obj (fibratingSlice z) ⟶
      leftJoinExtensions (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) :=
  (N).map (sliceInclusion z) ≫ strictComparison z

/-- An original fibration from a bifibrant object gives an object of the bifibrant slice. -/
def ofFibration {x z : DerivedQuillenAdjunction.bifibrant C}
    (f : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V z)
    (hf : Fibration ((DerivedQuillenAdjunction.bifibrantInclusion C).forget.map f)) :
    fibratingSlice z :=
  ⟨Over.mk f, hf⟩

private theorem overBifibrant_iff {A : Type*} [Category A] [ModelCategory A]
    {x z : A} (f : x ⟶ z) :
    IsCofibrant (Over.mk f) ∧ IsFibrant (Over.mk f) ↔ IsCofibrant x ∧ Fibration f := by
  let i : Over.mk (initial.to z) ⟶ Over.mk f :=
    Over.homMk (initial.to x) (initialIsInitial.hom_ext (initial.to x ≫ f) (initial.to z))
  let t : Over.mk f ⟶ Over.mk (𝟙 z) := Over.homMk f (Category.comp_id _)
  let h₀ : IsInitial (Over.mk (initial.to z)) :=
    IsInitial.ofUniqueHom (fun Y ↦ Over.homMk (initial.to Y.left) (initialIsInitial.hom_ext _ _))
      (fun _ g ↦ Over.OverMorphism.ext (initialIsInitial.hom_ext _ _))
  exact and_congr ((isCofibrant_iff_of_isInitial i h₀).trans (cofibrations_over_iff z i))
    ((isFibrant_iff_of_isTerminal t Over.mkIdTerminal).trans (fibrations_over_iff z t))

/-- The original model slice gives the inputs to the canonical comparison. The
domain is fibrant because its structure fibration has fibrant codomain. -/
def ofOriginalSlice {x : ForgetEnrichment V C} (z : DerivedQuillenAdjunction.bifibrant C)
    (f : x ⟶ ForgetEnrichment.of V z.val)
    (hf : IsCofibrant (Over.mk f) ∧ IsFibrant (Over.mk f)) : fibratingSlice z := by
  let h := (overBifibrant_iff f).1 hf
  let : Fibration f := h.2
  let x' : DerivedQuillenAdjunction.bifibrant C :=
    ⟨ForgetEnrichment.to V x, h.1, isFibrant_of_fibration f⟩
  let f' : ForgetEnrichment.of V x' ⟶ ForgetEnrichment.of V z :=
    ForgetEnrichment.homOf V (eHomEquiv V f)
  refine ofFibration f' ?_
  change Fibration ((Bι (C := C)).forget.map f')
  rw [show (Bι (C := C)).forget.map f' = f from bifibrantInclusion_fromMap (x := x') (y := z) f]
  exact h.2

/-- The structure arrow of a strict slice object in the original model slice. -/
def originalSliceArrow (z : DerivedQuillenAdjunction.bifibrant C) (a : fibratingSlice z) :
    Over (ForgetEnrichment.of V z.val) :=
  Over.mk ((DerivedQuillenAdjunction.bifibrantInclusion C).forget.map a.val.hom)

/-- A selected arrow in the strict enriched slice is bifibrant for the
original induced model structure on the ordinary slice. -/
theorem originalSliceBifibrant (z : DerivedQuillenAdjunction.bifibrant C) (a : fibratingSlice z) :
    IsCofibrant (originalSliceArrow z a) ∧ IsFibrant (originalSliceArrow z a) :=
  (overBifibrant_iff _).2 ⟨a.val.left.property.1, a.property⟩

/-- The enriched projection sends a fibrant slice arrow to its original domain. -/
def projection (z : DerivedQuillenAdjunction.bifibrant C) :
    fibratingSlice z ⟶ DerivedQuillenAdjunction.bifibrant C :=
  sliceInclusion z ≫ strictForget z

/-- The comparison projects to the nerve of the original functor forgetting the slice leg. -/
theorem comparison_projection (z : DerivedQuillenAdjunction.bifibrant C) :
    comparison z ≫ leftJoinExtensionsProjection (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) =
      (N).map (projection z) := by
  have h := (strictFibers z).nerveComparison_projection
  change strictComparison z ≫ leftJoinExtensionsProjection
    (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) = (N).map (strictForget z) at h
  rw [comparison, Category.assoc, h, projection, CategoryTheory.Functor.map_comp]
  rfl

/-- The actual enriched Hom point associated to a commuting triangle of
two fibrations with bifibrant domains. -/
def pointOfTriangle {x y z : DerivedQuillenAdjunction.bifibrant C}
    {f : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V z}
    {g : ForgetEnrichment.of V y ⟶ ForgetEnrichment.of V z}
    (hf : Fibration ((DerivedQuillenAdjunction.bifibrantInclusion C).forget.map f))
    (hg : Fibration ((DerivedQuillenAdjunction.bifibrantInclusion C).forget.map g))
    (i : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V y) (h : i ≫ g = f) :
    𝟙_ V ⟶ ofFibration f hf ⟶[V] ofFibration g hg :=
  (strictFibers z).point (Over.homMk i h)

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- Under the nerve comparison and the domain projection, the strict triangle
gives the edge of its original morphism between domains. -/
theorem comparison_ofTriangle {x y z : DerivedQuillenAdjunction.bifibrant C}
    {f : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V z}
    {g : ForgetEnrichment.of V y ⟶ ForgetEnrichment.of V z}
    (hf : Fibration ((DerivedQuillenAdjunction.bifibrantInclusion C).forget.map f))
    (hg : Fibration ((DerivedQuillenAdjunction.bifibrantInclusion C).forget.map g))
    (i : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V y) (h : i ≫ g = f) :
    (coherentNerveEdgeOfPoint (C := fibratingSlice z) (pointOfTriangle hf hg i h)).val ≫
        comparison z ≫ leftJoinExtensionsProjection (EnrichedOver.nervePoint (ForgetEnrichment.of V z)) =
      (coherentNerveEdgeOfPoint (C := DerivedQuillenAdjunction.bifibrant C) (eHomEquiv V i)).val := by
  rw [comparison_projection]
  refine (pointEdge_ambient (projection z) (pointOfTriangle hf hg i h)).trans ?_
  let r : Over.mk f ⟶ Over.mk g := Over.homMk i h
  have hpoint : pointOfTriangle hf hg i h ≫
      (projection z).map (ofFibration f hf) (ofFibration g hg) = eHomEquiv V i := by
    change (strictFibers z).point r ≫ (strictFibers z).ι (Over.mk f) (Over.mk g) = _
    exact (strictFibers z).point_ι r
  exact congrArg (fun t ↦
    (coherentNerveEdgeOfPoint (C := DerivedQuillenAdjunction.bifibrant C) (b := x) (c := y) t).val)
    hpoint

private theorem bifibrantKan (M : SimplicialModelHomAxiom C) (a b : B (C := C)) :
    (a ⟶[V] b).KanComplex :=
  M.kanComplex (ForgetEnrichment.of V a.val) (ForgetEnrichment.of V b.val)

private theorem postcomposeFibration (M : SimplicialModelHomAxiom C) (z : B (C := C))
    (a b : fibratingSlice z) :
    Fibration (enrichedHomPostcompose a.val.left (strictSlicePoint z b.val)) := by
  let : Fibration ((Bι (C := C)).forget.map b.val.hom) := b.property
  let : IsCofibrant (ForgetEnrichment.of V a.val.left.val) := a.val.left.property.1
  exact (M.postcompose_comparison (ForgetEnrichment.of V a.val.left.val)
    ((Bι (C := C)).forget.map b.val.hom)).1

private theorem fibratingSliceKan (M : SimplicialModelHomAxiom C) (z : B (C := C))
    (a b : fibratingSlice z) : (a ⟶[V] b).KanComplex := by
  let : Fibration (enrichedHomPostcompose a.val.left (strictSlicePoint z b.val)) :=
    postcomposeFibration M z a b
  let : (𝟙_ V).KanComplex := (kanComplex_iff_hornFilling _).2 fun _ _ f ↦
    ⟨CartesianMonoidalCategory.isTerminalTensorUnit.from _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩
  change (pullback (enrichedHomPostcompose a.val.left (strictSlicePoint z b.val))
    (strictSlicePoint z a.val)).KanComplex
  let : Fibration (pullback.snd (enrichedHomPostcompose a.val.left (strictSlicePoint z b.val))
    (strictSlicePoint z a.val)) := kanFibration_pullback_snd _ _
  exact isFibrant_of_fibration (pullback.snd _ _)

private theorem comparison_vertex (z : B (C := C)) (a : fibratingSlice z) :
    (comparison z).app (op ⦋0⦌) (objectVertex (C := fibratingSlice z) a) = comparedVertex z a.val := by
  change (strictComparison z).app (op ⦋0⦌) (((N).map (sliceInclusion z)).app (op ⦋0⦌)
    (objectVertex (C := fibratingSlice z) a)) = _
  rw [nerveMap_vertex_of_object]
  rfl

/-- At an original fibration, the canonical comparison represents its actual leg. -/
theorem comparison_ofFibration {x z : DerivedQuillenAdjunction.bifibrant C}
    (f : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V z)
    (hf : Fibration ((DerivedQuillenAdjunction.bifibrantInclusion C).forget.map f)) :
    overcategoryConeDiagram (EnrichedOver.nervePoint (ForgetEnrichment.of V z))
      ((comparison z).app (op ⦋0⦌)
        ((coherentNerveVertexEquiv (fibratingSlice z)).symm (ofFibration f hf))) =
    (simplicialJoinStdIso 0 0).hom ≫ (coherentNerveEdgeOfPoint
      (C := DerivedQuillenAdjunction.bifibrant C) (eHomEquiv V f)).val := by
  rw [comparison_vertex]
  exact comparison_vertex_joinedEdge z (Over.mk f)

set_option backward.isDefEq.respectTransparency false in
private theorem trivialCofibration_ordinaryPointHom_isIso (M : SimplicialModelHomAxiom C)
    {a b : B (C := C)} (i : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b)
    (hi : Cofibration ((Bι (C := C)).forget.map i))
    (hi' : WeakEquivalence ((Bι (C := C)).forget.map i)) :
    IsIso (ordinaryPointHom (C := B) i) := by
  let x := ForgetEnrichment.of V a.val
  let y := ForgetEnrichment.of V b.val
  let j : x ⟶ y := (Bι (C := C)).forget.map i
  let : Cofibration j := hi
  let : WeakEquivalence j := hi'
  let sq : CommSq (𝟙 x) j (terminal.from x) (terminal.from y) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let ret := sq.lift
  let r : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V a :=
    ForgetEnrichment.homOf V (eHomEquiv V ret)
  have hr : i ≫ r = 𝟙 _ := sq.fac_left
  have hl : ordinaryPointHom (C := B) i ≫ ordinaryPointHom (C := B) r = 𝟙 _ := by
    rw [ordinaryPointHom_comp, hr, ordinaryPointHom_id]
  let p := eHomWhiskerRight V j y
  have hp : (MorphismProperty.monomorphisms V).rlp p := M.precompose_trivialCofibration j y
  have ht : trivialKanFibrations p := by
    rwa [trivialKanFibrations_eq_rlp_monomorphisms]
  have hpi : Function.Injective (mapπ₀ p) :=
    (bijective_mapπ₀_of_localized_isIso simplicialGeometricWeakEquivalences.Q p
      (Localization.inverts _ _ _ (simplicialGeometricWeakEquivalences_of_trivialKanFibrations ht))).1
  have hEq : π₀.mk (SSet.unitHomEquiv _ (eHomEquiv V (r ≫ i))) =
      π₀.mk (SSet.unitHomEquiv _ (eHomEquiv V (𝟙 (ForgetEnrichment.of V b)))) := by
    apply hpi
    simp only [mapπ₀_mk]
    have hpv (k : y ⟶ y) : p.app (op ⦋0⦌) (SSet.unitHomEquiv _ (eHomEquiv V k)) =
        SSet.unitHomEquiv _ (eHomEquiv V (j ≫ k)) := by
      change SSet.unitHomEquiv _ (eHomEquiv V k ≫ eHomWhiskerRight V j y) = _
      apply congrArg (SSet.unitHomEquiv _)
      rw [eHomWhiskerRight, eHomEquiv_comp, leftUnitor_inv_comp_tensorHom_assoc]
    change π₀.mk (p.app (op ⦋0⦌) (SSet.unitHomEquiv _ (eHomEquiv V (ret ≫ j)))) =
      π₀.mk (p.app (op ⦋0⦌) (SSet.unitHomEquiv _ (eHomEquiv V (𝟙 y))))
    rw [hpv, hpv, Category.comp_id, ← Category.assoc, sq.fac_left, Category.id_comp]
  have hright : ordinaryPointHom (C := B) r ≫ ordinaryPointHom (C := B) i = 𝟙 _ := by
    rw [ordinaryPointHom_comp, ordinaryPointHom_eq_of_components _ _ hEq, ordinaryPointHom_id]
  exact ⟨⟨ordinaryPointHom (C := B) r, hl, hright⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_essentiallySurjective (M : SimplicialModelHomAxiom C)
    (z : B (C := C)) : SimplicialMap.IsEssentiallySurjective (comparison z) := by
  let p := EnrichedOver.nervePoint (ForgetEnrichment.of V z)
  let π := leftJoinExtensionsProjection p
  let : (SimplicialNerve (ForgetEnrichment V (B (C := C)))).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment V (B (C := C))) _ _ (bifibrantKan M)
  let : (leftJoinExtensions p).Quasicategory := quasicategory_leftJoinExtensions p
  change (mapHomotopyCategory (comparison z)).EssSurj
  constructor
  intro v
  induction v using SSet.HomotopyCategory.rec with
  | mk t =>
    let d := (simplicialJoinStdIso 0 0).inv ≫ joinedEdge p t
    let x := coherentNerveVertexEquiv (B (C := C)) (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ d))
    have hd : SSet.stdSimplex.δ 0 ≫ d = p := by
      change SSet.stdSimplex.δ 0 ≫ (simplicialJoinStdIso 0 0).inv ≫ joinedEdge p t = p
      calc
        _ = (simplicialJoinInr Point Point ≫ (simplicialJoinStdIso 0 0).hom) ≫
            (simplicialJoinStdIso 0 0).inv ≫ joinedEdge p t :=
          congrArg (· ≫ (simplicialJoinStdIso 0 0).inv ≫ joinedEdge p t)
            LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.symm
        _ = simplicialJoinInr Point Point ≫ joinedEdge p t :=
          (Category.assoc _ _ _).trans (congrArg (simplicialJoinInr Point Point ≫ ·)
            (Iso.hom_inv_id_assoc _ _))
        _ = _ := simplicialJoinInr_overcategoryConeDiagram p t
    let de : CoherentNerveEdge x z := ⟨d, rfl, by
      change coherentNerveVertexEquiv (B (C := C)) (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ d)) = z
      rw [hd]
      exact (congrArg (fun f ↦ coherentNerveVertexEquiv (B (C := C)) (SSet.yonedaEquiv f))
        (nativeVertex_eq_nervePoint (C := B (C := C)) z).symm).trans (by
          rw [nativeVertex, SSet.yonedaEquiv_const, Equiv.apply_symm_apply])⟩
    let u := (SSet.unitHomEquiv _).symm (coherentNerveEdgeEquiv x z de)
    let f : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V z := ForgetEnrichment.homOf V u
    let a : strictEnrichedSlice z := Over.mk f
    have ht : comparedVertex z a = t := by
      apply Under.UnderMorphism.ext
      change joinedEdge p (comparedVertex z a) = joinedEdge p t
      rw [comparison_vertex_joinedEdge]
      have hleg : coherentNerveEdgeOfPoint (strictSlicePoint z a) = de := by
        apply (coherentNerveEdgeEquiv x z).injective
        let E := coherentNerveEdgeEquiv x z
        change E (E.symm (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm (E de)))) = E de
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hleg]
      exact Iso.hom_inv_id_assoc _ _
    let f₀ : ForgetEnrichment.of V x.val ⟶ ForgetEnrichment.of V z.val :=
      (Bι (C := C)).forget.map f
    let : IsCofibrant (ForgetEnrichment.of V x.val) := x.property.1
    let : IsFibrant (ForgetEnrichment.of V z.val) := z.property.2
    let F := MorphismProperty.factorizationData (trivialCofibrations (ForgetEnrichment V C)) (fibrations (ForgetEnrichment V C)) f₀
    let : Cofibration F.i := (cofibration_iff _).2 F.hi.1
    let : WeakEquivalence F.i := (weakEquivalence_iff _).2 F.hi.2
    let : Fibration F.p := (fibration_iff _).2 F.hp
    let x' : B (C := C) :=
      ⟨ForgetEnrichment.to V F.Z, isCofibrant_of_cofibration F.i, isFibrant_of_fibration F.p⟩
    let i : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V x' :=
      ForgetEnrichment.homOf V (eHomEquiv V F.i)
    let f' : ForgetEnrichment.of V x' ⟶ ForgetEnrichment.of V z :=
      ForgetEnrichment.homOf V (eHomEquiv V F.p)
    have hi₀ : (Bι (C := C)).forget.map i = F.i := bifibrantInclusion_fromMap (x := x) (y := x') F.i
    have hi₁ : (Bι (C := C)).forget.map f' = F.p := bifibrantInclusion_fromMap (x := x') (y := z) F.p
    let b : fibratingSlice z := ofFibration f' (hi₁.symm ▸ inferInstanceAs (Fibration F.p))
    have hw : i ≫ f' = f := by
      suffices h : ForgetEnrichment.homTo V (i ≫ f') = ForgetEnrichment.homTo V f from
        congrArg (ForgetEnrichment.homOf V) h
      have h₀ (g : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V z) :
          ForgetEnrichment.homTo V ((Bι (C := C)).forget.map g) = ForgetEnrichment.homTo V g := by
        rw [bifibrantInclusion_map]
        rfl
      have w : (Bι (C := C)).forget.map (i ≫ f') = f₀ := by
        rw [CategoryTheory.Functor.map_comp, hi₀, hi₁, F.fac]
      rw [← h₀ (i ≫ f'), w, h₀ f]
    let r : Over.mk f ⟶ Over.mk f' := Over.homMk i hw
    let r' : ForgetEnrichment.of V (C := strictEnrichedSlice z) a ⟶
        ForgetEnrichment.of V (C := strictEnrichedSlice z) b.val :=
      ForgetEnrichment.homOf V ((strictFibers z).point r)
    let e := (ordinaryPointEdge (C := strictEnrichedSlice z) r').map (strictComparison z)
    have hi : IsIso (ordinaryPointHom (C := B) i) :=
      trivialCofibration_ordinaryPointHom_isIso M i (hi₀.symm ▸ inferInstanceAs (Cofibration F.i))
        (hi₀.symm ▸ inferInstanceAs (WeakEquivalence F.i))
    have hePr : (e.map π).edge = (ordinaryPointEdge (C := B) i).edge := by
      have hh := (strictFibers z).nerveComparison_projection
      change strictComparison z ≫ π = (N).map (strictForget z) at hh
      change (strictComparison z ≫ π).app (op ⦋1⦌) (ordinaryPointEdge (C := strictEnrichedSlice z) r').edge = _
      rw [hh]
      change ((ordinaryPointEdge (C := strictEnrichedSlice z) r').map ((N).map (strictForget z))).edge = _
      have hp : ((strictForget z).forget.map r') = i := by
        apply (eHomEquiv V).injective
        exact (strictFibers z).point_ι r
      exact (ordinaryPointEdge_map_simplex (strictForget z) r').trans
        (congrArg (fun j ↦ (ordinaryPointEdge (C := B) j).edge) hp)
    have he : IsIso (SSet.HomotopyCategory.homMk e) :=
      isIso_homMk_of_isRightFibration π
        ((isRightFibration_iff_rightFibrations _).2
          (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection p))
        e (isIso_homMk_congr_edge _ _ hePr hi)
    refine ⟨SSet.HomotopyCategory.mk (objectVertex (C := fibratingSlice z) b), ⟨?_⟩⟩
    change SSet.HomotopyCategory.mk ((comparison z).app (op ⦋0⦌) (objectVertex (C := fibratingSlice z) b)) ≅
      SSet.HomotopyCategory.mk t
    exact eqToIso (congrArg SSet.HomotopyCategory.mk (comparison_vertex z b)) ≪≫
      (asIso (SSet.HomotopyCategory.homMk e)).symm ≪≫ eqToIso (congrArg SSet.HomotopyCategory.mk ht)

private theorem sharedRightMapping_congr {X Y : SSet.{u}} (g : X ⟶ Y)
    {x x' y y' : X _⦋0⦌} (hx : x = x') (hy : y = y') :
    (eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace hx hy)) ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap g x' y' =
      LeanFormalizations.Quasicategories.rightMappingSpaceMap g x y ≫
        eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace
          (congrArg (g.app (op ⦋0⦌)) hx) (congrArg (g.app (op ⦋0⦌)) hy)) := by
  subst x' y'
  simp

private theorem namedRightMap_shared {A D : SmallSimplicialCategory.{u}}
    (F : A ⟶ D) (a b : A) :
    (rightMappingSpaceIso (objectVertex a) (objectVertex b)).hom ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap ((N).map F) (objectVertex a)
        (objectVertex b) ≫
      eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace
        (nerveMap_vertex_of_object F a) (nerveMap_vertex_of_object F b)) =
      namedRightMap F a b ≫
        (rightMappingSpaceIso (objectVertex (F.obj a)) (objectVertex (F.obj b))).hom := by
  let H := HigherToposTheory.rightMappingSpaceMap ((N).map F) (objectVertex a) (objectVertex b)
  let J := LeanFormalizations.Quasicategories.rightMappingSpaceMap ((N).map F)
    (objectVertex a) (objectVertex b)
  let E := (rightMappingSpaceIso (objectVertex a) (objectVertex b)).hom
  let E' := (rightMappingSpaceIso (((N).map F).app (op ⦋0⦌) (objectVertex a))
    (((N).map F).app (op ⦋0⦌) (objectVertex b))).hom
  let Q := eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace
    (nerveMap_vertex_of_object F a) (nerveMap_vertex_of_object F b))
  have h₀ : E ≫ J ≫ Q = H ≫ E' ≫ Q :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Q) (rightMappingSpaceIso_naturality ((N).map F) (objectVertex a)
        (objectVertex b)).symm).trans (Category.assoc _ _ _))
  refine h₀.trans ?_
  let x := ((N).map F).app (op ⦋0⦌) (objectVertex a)
  let y := ((N).map F).app (op ⦋0⦌) (objectVertex b)
  have hx : x = objectVertex (F.obj a) := nerveMap_vertex_of_object F a
  have hy : y = objectVertex (F.obj b) := nerveMap_vertex_of_object F b
  have aux {a b : ((N).obj D) _⦋0⦌} {c d : ((N).obj D) _⦋0⦌} (h : a = c) (h' : b = d) :
      (rightMappingSpaceIso a b).hom ≫ eqToHom
        (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace h h') =
      eqToHom (congrArg₂ HigherToposTheory.rightMappingSpace h h') ≫ (rightMappingSpaceIso c d).hom := by
    subst c d
    simp
  have hh := congrArg (H ≫ ·) (aux hx hy)
  exact hh.trans (Category.assoc _ _ _).symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem comparison_fullyFaithful (M : SimplicialModelHomAxiom C) (z : B (C := C)) :
    SimplicialMap.IsFullyFaithful (comparison z) := by
  let p := EnrichedOver.nervePoint (ForgetEnrichment.of V z)
  let B₀ := B (C := C)
  let A := fibratingSlice z
  let G := sliceInclusion z
  let I := (N).map G
  let F := strictComparison z
  let : ∀ x y : B₀, (x ⟶[V] y).KanComplex := bifibrantKan M
  let : ∀ x y : A, (x ⟶[V] y).KanComplex := fibratingSliceKan M z
  let : ((N).obj B₀).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment V B₀) _ _ (bifibrantKan M)
  let : ((N).obj A).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment V A) _ _ (fibratingSliceKan M z)
  let : (leftJoinExtensions p).Quasicategory := quasicategory_leftJoinExtensions p
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
  intro x y
  obtain ⟨a, rfl⟩ := (coherentNerveVertexEquiv A).symm.surjective x
  obtain ⟨b, rfl⟩ := (coherentNerveVertexEquiv A).symm.surjective y
  let x := objectVertex a
  let y := objectVertex b
  let a' := strictVertex z a.val
  let b' := strictVertex z b.val
  let hx := nerveMap_vertex_of_object G a
  let hy := nerveMap_vertex_of_object G b
  let f := LeanFormalizations.Quasicategories.rightMappingSpaceMap (comparison z) x y
  let m := coherentHomToRightMapping a b ≫ (rightMappingSpaceIso x y).hom
  let T := eqToIso (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace
      (congrArg (F.app (op ⦋0⦌)) hx) (congrArg (F.app (op ⦋0⦌)) hy)) ≪≫
    sliceMappingPullbackIso p (comparedVertex z a.val) (comparedVertex z b.val)
  let K := toKanHomotopyCategory.{u}
  let := HigherToposTheory.rightMappingSpace_kanComplex x y
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    ((comparison z).app (op ⦋0⦌) x) ((comparison z).app (op ⦋0⦌) y)
  let : Fibration (enrichedHomPostcompose a.val.left (strictSlicePoint z b.val)) :=
    postcomposeFibration M z a b
  have hm : IsIso (K.map m) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (homotopyInverse_comp (coherentHom_homotopyInverse a b)
        (hasSimplicialHomotopyInverse_of_isIso _))
  have hcomp := strictComparison_mapping z a.val b.val
  have he : m ≫ f ≫ T.hom =
      coherentHomToRightMapping a.val b.val ≫ (rightMappingSpaceIso a' b').hom ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap F a' b' ≫
          (sliceMappingPullbackIso p (comparedVertex z a.val) (comparedVertex z b.val)).hom := by
    let r := LeanFormalizations.Quasicategories.rightMappingSpaceMap I x y
    let s := LeanFormalizations.Quasicategories.rightMappingSpaceMap F
      (I.app (op ⦋0⦌) x) (I.app (op ⦋0⦌) y)
    let s' := LeanFormalizations.Quasicategories.rightMappingSpaceMap F a' b'
    let i₀ := eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace hx hy)
    let i₁ := eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace
      (congrArg (F.app (op ⦋0⦌)) hx) (congrArg (F.app (op ⦋0⦌)) hy))
    let c := (sliceMappingPullbackIso p (comparedVertex z a.val) (comparedVertex z b.val)).hom
    let e := (rightMappingSpaceIso x y).hom
    let e' := (rightMappingSpaceIso a' b').hom
    let H := coherentHomToRightMapping a b
    let H' := coherentHomToRightMapping a.val b.val
    have hf : f = r ≫ s := LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp I F x y
    have hs : s ≫ i₁ = i₀ ≫ s' := (sharedRightMapping_congr F hx hy).symm
    have hr : e ≫ r ≫ i₀ = namedRightMap G a b ≫ e' := namedRightMap_shared G a b
    have hH : H ≫ namedRightMap G a b = H' :=
      (coherentHomToRightMapping_naturality G a b).trans
        (show 𝟙 (a ⟶[V] b) ≫ H' = H' from Category.id_comp _)
    calc
      m ≫ f ≫ T.hom = (H ≫ e) ≫ (r ≫ s) ≫ i₁ ≫ c :=
        congrArg (m ≫ · ≫ T.hom) hf
      _ = H ≫ e ≫ r ≫ (s ≫ i₁) ≫ c := by simp only [Category.assoc]
      _ = H ≫ (e ≫ r ≫ i₀) ≫ s' ≫ c := by rw [hs]; simp only [Category.assoc]
      _ = (H ≫ namedRightMap G a b) ≫ e' ≫ s' ≫ c := by
        rw [hr]
        simp only [Category.assoc]
      _ = _ := congrArg (· ≫ e' ≫ s' ≫ c) hH
  let : IsIso (K.map m) := hm
  let : IsIso (K.map T.hom) := inferInstance
  let : IsIso (K.map m ≫ K.map f ≫ K.map T.hom) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, he]
    let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (comparedVertex z a.val) (comparedVertex z b.val)
    let := kanComplex_simplicialOvercategoryFiber p (baseVertex p (comparedVertex z a.val))
    let Tf := targetRestriction p (comparedVertex z a.val) (comparedVertex z b.val)
    let kf := sourceVertex p (comparedVertex z a.val)
    let j₀ := simplicialJoinInr Point Point
    let : Mono j₀ := by
      let e := (simplicialJoinStdIso 0 0).hom
      have hδ : j₀ ≫ e = stdSimplex.δ (0 : Fin 2) :=
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr
      let : Mono (j₀ ≫ e) := hδ.symm ▸ inferInstance
      exact mono_of_mono _ e
    let : Fibration Tf := fibration_of_isRightFibration_of_kanComplex _
      (isRightFibration_simplicialOvercategoryFiberRestrict j₀ _ _)
    let : Point.KanComplex := (kanComplex_iff_hornFilling _).2 fun _ _ f ↦
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    let : Fibration (pullback.snd Tf kf) := kanFibration_pullback_snd _ _
    let : (pullback Tf kf).KanComplex := isFibrant_of_fibration (pullback.snd Tf kf)
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hcomp
  let : IsIso (K.map f ≫ K.map T.hom) := IsIso.of_isIso_comp_left (K.map m) _
  let : IsIso (K.map f) := IsIso.of_isIso_comp_right _ (K.map T.hom)
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 inferInstance

/-- HTT Lemma 6.1.3.13. The original strict bifibrant slice and the
ordinary slice of the coherent nerve are categorically equivalent via
the canonical comparison. -/
theorem categoricalEquivalence (M : SimplicialModelHomAxiom C) (z : DerivedQuillenAdjunction.bifibrant C) :
    HigherToposTheory.SimplicialMap.IsCategoricalEquivalence (comparison z) := by
  apply (HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_simplicial _).2
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
  exact ⟨comparison_fullyFaithful M z,
    (SimplicialMap.isEssentiallySurjective_iff _).1 (comparison_essentiallySurjective M z)⟩

end ModelSlice

end NerveCone

end BifibrantSliceNerve

end
end HigherToposTheory
