module

public import HigherToposTheory.Chapter3.RelativeNerveFiberEquivalence
import all HigherToposTheory.Chapter3.RelativeNerveUnstraightening
import HigherToposTheory.Chapter2.OvercategoryChange

/-!
# Reindexing the relative nerve comparison

Postcomposing the indexing chain maps the old block of each coherent cone
along the ordinary functor, keeps its apex fixed, and acts by the identity
on the diagram values that form the mixed Homs.
This compares the reindexing of [HTT Remark 3.2.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=214)
with the Book's unmarked relative nerve comparison.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.MixedPathQuotient (pt tip)
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open HigherToposTheory.SimplicialPresheaf.Correspondence (asSCat old apex inclusion)
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

private abbrev oppositeIndexMap (Q : D ⥤ C) : OrdinaryOppositeBase D ⟶ OrdinaryOppositeBase C :=
  discreteSimplicialMap Q.op.toCatHom

private theorem reindex_action (Q : D ⥤ C) (F : C ⥤ SSet.{u})
    (a b : OrdinaryOppositeBase D) :
    (ordinaryOppositePresheaf (Q ⋙ F)).action a b ≫ 𝟙 _ =
      ((oppositeIndexMap Q).map a b ⊗ₘ 𝟙 _) ≫
        (ordinaryOppositePresheaf F).action ((oppositeIndexMap Q).obj a) ((oppositeIndexMap Q).obj b) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, z⟩
  have e := ordinaryOppositePresheaf_action_app (Q ⋙ F) (d := d) a.unop b.unop f.unop z
  have e' := ordinaryOppositePresheaf_action_app F (d := d)
    (Q.obj a.unop) (Q.obj b.unop) (Q.map f.unop) z
  exact e.trans e'.symm

/-- The map of the actual one-apex correspondences for ordinary reindexing. -/
def ordinaryOppositeCorrespondenceReindex (Q : D ⥤ C) (F : C ⥤ SSet.{u}) :
    asSCat (ordinaryOppositePresheaf (Q ⋙ F)) ⟶ asSCat (ordinaryOppositePresheaf F) :=
  correspondenceMapAlong (oppositeIndexMap Q) (fun _ ↦ 𝟙 _) (reindex_action Q F)

private abbrev reindexedSimplex (Q : D ⥤ C) {F : C ⥤ SSet.{u}} {n : ℕ}
    (x : Simplex (Q ⋙ F) n) : Simplex F n := (relativeNerveReindex Q F).app (op ⦋n⦌) x

private theorem reverseNerveChain_reindex (Q : D ⥤ C) {n : ℕ}
    (x : ComposableArrows D n) :
    reverseNerveChain C (x ⋙ Q) = reverseNerveChain D x ⋙ Q.op := by
  rfl

private theorem ordinaryOppositeCorrespondenceReindex_inclusion (Q : D ⥤ C) (F : C ⥤ SSet.{u}) :
    inclusion (ordinaryOppositePresheaf (Q ⋙ F)) ≫ ordinaryOppositeCorrespondenceReindex Q F =
      oppositeIndexMap Q ≫ inclusion (ordinaryOppositePresheaf F) :=
  correspondenceMapAlong_inclusion _ _ _

/-- Reindexing a relative simplex is computed by postcomposing its actual
enriched cone with the map of correspondences. -/
theorem relativeSimplexCoherentCone_reindex (Q : D ⥤ C) {F : C ⥤ SSet.{u}} {n : ℕ}
    (x : Simplex (Q ⋙ F) n) :
    relativeSimplexCoherentCone x ≫ ordinaryOppositeCorrespondenceReindex Q F =
      relativeSimplexCoherentCone ((relativeNerveReindex Q F).app (op ⦋n⦌) x) := by
  let J := ordinaryOppositeCorrespondenceReindex Q F
  let y := reindexedSimplex Q x
  have hOld : relativeSimplexOldChain x ≫ oppositeIndexMap Q = relativeSimplexOldChain y := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (nerveToDiscreteSimplicialNerve_naturality Q.op) (op ⦋n⦌))
      (reverseNerveChain D x.base)
    exact h.symm.trans
      (congrArg discreteNerveChain (reverseNerveChain_reindex Q x.base).symm)
  have h₀ : relativeConeOldInclusion n ≫ (relativeSimplexCoherentCone x ≫ J) =
      relativeConeOldInclusion n ≫ relativeSimplexCoherentCone y := by
    rw [← Category.assoc, relativeSimplexCoherentCone_old, Category.assoc,
      ordinaryOppositeCorrespondenceReindex_inclusion, ← Category.assoc, hOld]
    exact (relativeSimplexCoherentCone_old y).symm
  have h₁ : (relativeSimplexCoherentCone x ≫ J).obj (tip n) =
      (relativeSimplexCoherentCone y).obj (tip n) :=
    (congrArg J.obj (relativeSimplexCoherentCone_tip x)).trans (relativeSimplexCoherentCone_tip y).symm
  apply coneOrdinal_hom_ext h₀ h₁
  intro t
  obtain ⟨i, rfl⟩ : ∃ i, i.rev = t := ⟨t.rev, Fin.rev_rev t⟩
  apply homMap_cancel_transport _ h₁ (relativeSimplexCoherentCone_old_obj y i) (relativeSimplexCoherentCone_tip y)
  have h := homMap_comp (F := relativeSimplexCoherentCone x) (G := J) (H := relativeSimplexCoherentCone x ≫ J)
    rfl (relativeSimplexCoherentCone_old_obj x i) (relativeSimplexCoherentCone_tip x)
    rfl rfl
    (congrArg J.obj (relativeSimplexCoherentCone_old_obj x i))
    (congrArg J.obj (relativeSimplexCoherentCone_tip x))
  refine h.symm.trans ?_
  rw [relativeSimplexCoherentCone_mixed]
  change mixedHomEvaluation x i ≫ 𝟙 _ = _
  rw [Category.comp_id, relativeSimplexCoherentCone_mixed, mixedHomEvaluation_reindex]

private theorem nerveOpIso_inv_reindex (Q : D ⥤ C) :
    opFunctor.map (nerveMap Q) ≫ (nerveOpIso C).inv = (nerveOpIso D).inv ≫ nerveMap Q.op := by
  ext d z
  rcases d with ⟨⟨n⟩⟩
  let x : ComposableArrows D n := opObjEquiv z
  exact (nerveOpIso_inv_app C (x ⋙ Q)).trans
    ((reverseNerveChain_reindex Q x).trans (congrArg (· ⋙ Q.op) (nerveOpIso_inv_app D x).symm))

private theorem ordinaryOppositeAugmentation_reindex (Q : D ⥤ C) :
    coherentRealization.map (opFunctor.map (nerveMap Q)) ≫ ordinaryOppositeAugmentation C =
      ordinaryOppositeAugmentation D ≫ oppositeIndexMap Q := by
  rw [ordinaryOppositeAugmentation, ← Category.assoc, ← Functor.map_comp, nerveOpIso_inv_reindex,
    Functor.map_comp, Category.assoc, coherentRealizationOrdinaryAugmentation_naturality,
    ← Category.assoc]
  rfl

private abbrev reindexNerveMap (Q : D ⥤ C) (F : C ⥤ SSet.{u}) :=
  simplicialNerveFunctor.map (ordinaryOppositeCorrespondenceReindex Q F)

private abbrev apexPoint (F : C ⥤ SSet.{u}) :=
  coherentUnstraighteningNervePoint (D := asSCat (ordinaryOppositePresheaf F))
    (apex (ordinaryOppositePresheaf F))

private abbrev baseLabelMap (F : C ⥤ SSet.{u}) :=
  (coherentRealizationAdjunction.homEquiv _ _)
    (ordinaryOppositeAugmentation C ≫ inclusion (ordinaryOppositePresheaf F))

private theorem baseLabelMap_reindex (Q : D ⥤ C) (F : C ⥤ SSet.{u}) :
    baseLabelMap (Q ⋙ F) ≫ reindexNerveMap Q F =
      opFunctor.map (nerveMap Q) ≫ baseLabelMap F := by
  rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left]
  congr 1
  rw [Category.assoc, ordinaryOppositeCorrespondenceReindex_inclusion, ← Category.assoc,
    ← ordinaryOppositeAugmentation_reindex, Category.assoc]

private theorem apexPoint_reindex (Q : D ⥤ C) (F : C ⥤ SSet.{u}) :
    𝟙 _ ≫ apexPoint (Q ⋙ F) ≫ reindexNerveMap Q F = apexPoint F := by
  rw [Category.id_comp]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  apply (coherentNerveVertexEquiv (asSCat (ordinaryOppositePresheaf F))).injective
  exact (coherentNerveVertexEquiv_naturality _ _).trans
    ((congrArg (ordinaryOppositeCorrespondenceReindex Q F).obj (Equiv.apply_symm_apply _ _)).trans
      (Equiv.apply_symm_apply _ _).symm)

private abbrev sliceReindex (Q : D ⥤ C) (F : C ⥤ SSet.{u}) :=
  simplicialOvercategoryChange (apexPoint (Q ⋙ F)) (𝟙 _) (reindexNerveMap Q F) (apexPoint_reindex Q F)

private theorem sliceReindex_projection (Q : D ⥤ C) (F : C ⥤ SSet.{u}) :
    sliceReindex Q F ≫ simplicialOvercategoryProjection (apexPoint F) =
      simplicialOvercategoryProjection (apexPoint (Q ⋙ F)) ≫ reindexNerveMap Q F :=
  simplicialOvercategoryChange_projection _ _ _ _

/-- Coherent unstraightening reindexes by postcomposing the slice
component with the map of correspondences, and the base component
with the opposite nerve of the ordinary functor. -/
def ordinaryOppositeUnstraighteningReindex (Q : D ⥤ C) (F : C ⥤ SSet.{u}) :
    (ordinaryOppositeUnstraightening (Q ⋙ F)).left ⟶ (ordinaryOppositeUnstraightening F).left :=
  pullback.lift (pullback.fst (simplicialOvercategoryProjection (apexPoint (Q ⋙ F)))
    (baseLabelMap (Q ⋙ F)) ≫ sliceReindex Q F)
    ((ordinaryOppositeUnstraightening (Q ⋙ F)).hom ≫ opFunctor.map (nerveMap Q)) (by
      let p := simplicialOvercategoryProjection (apexPoint (Q ⋙ F))
      let b := baseLabelMap (Q ⋙ F)
      change (pullback.fst p b ≫ sliceReindex Q F) ≫ simplicialOvercategoryProjection (apexPoint F) =
        (pullback.snd p b ≫ opFunctor.map (nerveMap Q)) ≫ baseLabelMap F
      have h : pullback.fst p b ≫ p = pullback.snd p b ≫ b := pullback.condition
      exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst p b ≫ ·) (sliceReindex_projection Q F)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ reindexNerveMap Q F) h).trans
          ((Category.assoc _ _ _).trans ((congrArg (pullback.snd p b ≫ ·) (baseLabelMap_reindex Q F)).trans
            (Category.assoc _ _ _).symm))))))

@[reassoc]
theorem ordinaryOppositeUnstraighteningReindex_projection (Q : D ⥤ C) (F : C ⥤ SSet.{u}) :
    ordinaryOppositeUnstraighteningReindex Q F ≫ (ordinaryOppositeUnstraightening F).hom =
      (ordinaryOppositeUnstraightening (Q ⋙ F)).hom ≫ opFunctor.map (nerveMap Q) :=
  pullback.lift_snd _ _ _

private theorem sliceReindex_probe (Q : D ⥤ C) {F : C ⥤ SSet.{u}} {Y : SSet.{u}}
    (z : Y ⟶ simplicialOvercategory (apexPoint (Q ⋙ F))) :
    (simplicialOvercategoryHomEquiv (apexPoint F) Y (z ≫ sliceReindex Q F)).val =
      (simplicialOvercategoryHomEquiv (apexPoint (Q ⋙ F)) Y z).val ≫ reindexNerveMap Q F := by
  rw [sliceReindex, simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

private theorem relativeNerveCoherentSliceMap_reindex (Q : D ⥤ C) (F : C ⥤ SSet.{u}) :
    relativeNerveCoherentSliceMap (Q ⋙ F) ≫ sliceReindex Q F =
      opFunctor.map (relativeNerveReindex Q F) ≫ relativeNerveCoherentSliceMap F := by
  ext d z
  rcases d with ⟨⟨n⟩⟩
  let x : Simplex (Q ⋙ F) n := opObjEquiv z
  let y := reindexedSimplex Q x
  let p := SSet.yonedaEquiv.symm z
  have hProbe : p ≫ opFunctor.map (relativeNerveReindex Q F) = SSet.yonedaEquiv.symm (opObjEquiv.symm y) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hCone : SSet.yonedaEquiv.symm (relativeSimplexCoherentCone x) ≫ reindexNerveMap Q F =
      (SSet.yonedaEquiv.symm (relativeSimplexCoherentCone y) : (Δ[n + 1] : SSet.{u}) ⟶ _) := by
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    exact (congrArg ((reindexNerveMap Q F).app (op ⦋n + 1⦌)) (Equiv.apply_symm_apply _ _)).trans
      ((relativeSimplexCoherentCone_reindex Q x).trans (Equiv.apply_symm_apply _ _).symm)
  have h : p ≫ (relativeNerveCoherentSliceMap (Q ⋙ F) ≫ sliceReindex Q F) =
      p ≫ (opFunctor.map (relativeNerveReindex Q F) ≫ relativeNerveCoherentSliceMap F) := by
    apply (simplicialOvercategoryHomEquiv (apexPoint F) Δ[n]).injective
    apply Subtype.ext
    rw [← Category.assoc, sliceReindex_probe, ← Category.assoc, hProbe]
    change (simplicialOvercategoryHomEquiv _ Δ[n]
        (SSet.yonedaEquiv.symm (opObjEquiv.symm x) ≫ relativeNerveCoherentSliceMap (Q ⋙ F))).val ≫ _ =
      (simplicialOvercategoryHomEquiv _ Δ[n]
        (SSet.yonedaEquiv.symm (opObjEquiv.symm y) ≫ relativeNerveCoherentSliceMap F)).val
    rw [relativeNerveCoherentSliceMap_generator, relativeNerveCoherentSliceMap_generator, Category.assoc, hCone]
  change (relativeNerveCoherentSliceMap (Q ⋙ F) ≫ sliceReindex Q F).app (op ⦋n⦌) z =
    (opFunctor.map (relativeNerveReindex Q F) ≫ relativeNerveCoherentSliceMap F).app (op ⦋n⦌) z
  have hEval (f : (relativeNerve (Q ⋙ F)).op ⟶ simplicialOvercategory (apexPoint F)) :
      SSet.yonedaEquiv (p ≫ f) = f.app (op ⦋n⦌) z :=
    (SSet.yonedaEquiv_comp _ _).trans (congrArg (f.app (op ⦋n⦌)) (Equiv.apply_symm_apply _ _))
  exact (hEval _).symm.trans ((congrArg SSet.yonedaEquiv h).trans (hEval _))

/-- The relative nerve comparison commutes with ordinary reindexing on
the actual total spaces over the opposite map of indexing nerves. -/
theorem relativeNerveToCoherentUnstraightening_reindex (Q : D ⥤ C) (F : C ⥤ SSet.{u}) :
    (relativeNerveToCoherentUnstraightening (Q ⋙ F)).left ≫ ordinaryOppositeUnstraighteningReindex Q F =
      opFunctor.map (relativeNerveReindex Q F) ≫ (relativeNerveToCoherentUnstraightening F).left := by
  apply pullback.hom_ext
  · let p := simplicialOvercategoryProjection (apexPoint F)
    let b := baseLabelMap F
    change (_ ≫ ordinaryOppositeUnstraighteningReindex Q F) ≫ pullback.fst p b =
      (_ ≫ (relativeNerveToCoherentUnstraightening F).left) ≫ pullback.fst p b
    have h : ordinaryOppositeUnstraighteningReindex Q F ≫ pullback.fst p b =
        pullback.fst (simplicialOvercategoryProjection (apexPoint (Q ⋙ F))) (baseLabelMap (Q ⋙ F)) ≫
          sliceReindex Q F := pullback.lift_fst _ _ _
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ sliceReindex Q F) (relativeNerveToCoherentUnstraightening_left_fst (Q ⋙ F))).trans ?_
    refine (relativeNerveCoherentSliceMap_reindex Q F).trans ?_
    exact (congrArg (_ ≫ ·) (relativeNerveToCoherentUnstraightening_left_fst F).symm).trans
      (Category.assoc _ _ _).symm
  · change (_ ≫ _) ≫ (ordinaryOppositeUnstraightening F).hom =
      (_ ≫ _) ≫ (ordinaryOppositeUnstraightening F).hom
    rw [Category.assoc, ordinaryOppositeUnstraighteningReindex_projection, ← Category.assoc, Over.w,
      Category.assoc, Over.w]
    change opFunctor.map (relativeNerveProjection (Q ⋙ F)) ≫ opFunctor.map (nerveMap Q) =
      opFunctor.map (relativeNerveReindex Q F) ≫ opFunctor.map (relativeNerveProjection F)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg opFunctor.map (isPullback_relativeNerveReindex Q F).w.symm

/-- In the Kan-valued case, the geometric weak equivalence condition on
the actual reindexing map can be checked on the opposite relative nerve. -/
theorem geometricWeakEquivalence_ordinaryOppositeUnstraighteningReindex_iff
    (Q : D ⥤ C) (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    simplicialGeometricWeakEquivalences (ordinaryOppositeUnstraighteningReindex Q F) ↔
      simplicialGeometricWeakEquivalences (opFunctor.map (relativeNerveReindex Q F)) := by
  let : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hD := relativeNerveToCoherentUnstraightening_geometricWeakEquivalence (Q ⋙ F) (fun d ↦ hF (Q.obj d))
  have hC := relativeNerveToCoherentUnstraightening_geometricWeakEquivalence F hF
  have h := relativeNerveToCoherentUnstraightening_reindex Q F
  constructor
  · intro hq
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hC
      (h ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ hD hq)
  · intro hq
    exact simplicialGeometricWeakEquivalences.of_precomp _ _ hD
      (h.symm ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ hq hC)

end

end HigherToposTheory.RelativeNerve
