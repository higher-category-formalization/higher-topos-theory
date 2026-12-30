module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.NormalizedUnitCylinder
public import HigherToposTheory.Chapter6.GroupoidObjects
import all HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import all HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter6.SemiSimplexCoskeletal

/-!
# The coskeletal predicate and the pointwise condition of the actual coskeleton

The Book's `IsCoskeletal n` on the literal opposite simplex nerve tests the original right
comma cones of the truncated inclusion. The actual right extension of Book #1214
(`SimplicialCoskeleton.RightExtension`) is pointwise right Kan for the degree bound
`diagramDegreeAtMost n` on `N(Δ)ᵒᵖ`. Both tests use the original comma cone. The comparison
changes only the presentation of the ambient simplex nerve and its degree bound. It then
discharges the `hV` premise of the HTT 6.5.3.9 finite matching chain: the actual coskeleton
is `k`-coskeletal.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

open SemiSimplexCoskeletal PointwiseKanExtension SimplicialCoskeleton

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev LeftKan {B D : SSet.{u}} (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ D) :=
  ∀ x : B _⦋0⦌, IsColimitDiagram (inducedCommaCone P F x)

private theorem leftKan_precomp_iso_iff {B A D : SSet.{u}} [D.Quasicategory]
    (e : A ≅ B) (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ D) :
    LeftKan (P.inverseImage (mapHomotopyCategory e.hom)) (e.hom ≫ F) ↔ LeftKan P F := by
  have he : IsRightFibration e.hom :=
    (isRightFibration_iff_rightFibrations _).2 (MorphismProperty.of_isIso _ _)
  have h (x : A _⦋0⦌) :
      IsColimitDiagram (inducedCommaCone P F (e.hom.app (op ⦋0⦌) x)) ↔
      IsColimitDiagram (inducedCommaCone (P.inverseImage (mapHomotopyCategory e.hom)) (e.hom ≫ F) x) := by
    have hk := trivialKanFibrations_commaProjection e.hom he P x
    have hCof := isCofinal_of_trivialKanFibrations hk
    rw [← commaProjection_inducedCone e.hom P F x]
    exact isColimitDiagram_restrict_iff hCof _
  refine ⟨fun H y ↦ ?_, fun H x ↦ (h x).1 (H _)⟩
  have hy : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) y) = y := Iso.inv_hom_id_app_apply _ _ _
  rw [← hy]
  exact (h _).2 (H _)

private theorem rightKan_iff_leftKan_op {B D : SSet.{u}} [D.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ D) :
    IsPointwiseRightKan P F ↔ LeftKan (oppositeObjectProperty P) (SSet.opFunctor.map F) := by
  rw [isPointwiseRightKan_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    exact (SimplicialCoskeleton.isLimitDiagram_iff_oppositeRightCommaCone P F x).1 (h x)
  · exact (SimplicialCoskeleton.isLimitDiagram_iff_oppositeRightCommaCone P F x).2 (h _)


private def exchangedPullbackIso {A A' B D : SSet.{u}} (i : A ⟶ B) (j : A' ⟶ B)
    (p : D ⟶ B) (e : A ≅ A') (h : e.hom ≫ j = i) : pullback i p ≅ pullback p j where
  hom := pullback.lift (pullback.snd i p) (pullback.fst i p ≫ e.hom) (by
    rw [Category.assoc, h]
    exact pullback.condition.symm)
  inv := pullback.lift (pullback.snd p j ≫ e.inv) (pullback.fst p j) (by
    rw [Category.assoc, ← h, Iso.inv_hom_id_assoc]
    exact pullback.condition.symm)
  hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc]
  inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc]


private theorem rightKan_precomp_iso_iff {A B X : SSet.{u}} [X.Quasicategory]
    (e : A ≅ B) (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ X) :
    IsPointwiseRightKan (P.inverseImage (mapHomotopyCategory e.hom)) (e.hom ≫ F) ↔
      IsPointwiseRightKan P F := by
  let : X.op.Quasicategory := quasicategory_op
  rw [rightKan_iff_leftKan_op, rightKan_iff_leftKan_op, CategoryTheory.Functor.map_comp]
  have hP : oppositeObjectProperty (P.inverseImage (mapHomotopyCategory e.hom)) =
      (oppositeObjectProperty P).inverseImage (mapHomotopyCategory (SSet.opFunctor.map e.hom)) := by
    funext z
    obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    change P ((mapHomotopyCategory e.hom).obj (HomotopyCategory.mk (SSet.opObjEquiv z))) =
      oppositeObjectProperty P ((mapHomotopyCategory (SSet.opFunctor.map e.hom)).obj
        (HomotopyCategory.mk z))
    rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk]
    change P (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) (SSet.opObjEquiv z))) =
      P (HomotopyCategory.mk (SSet.opObjEquiv (SSet.opObjEquiv.symm
        (e.hom.app (op ⦋0⦌) (SSet.opObjEquiv z)))))
    rw [Equiv.apply_symm_apply]
  rw [hP]
  exact leftKan_precomp_iso_iff (SSet.opFunctor.mapIso e) _ _

private abbrev literalBound (n : ℕ) : ObjectProperty SimplexIndex.{u}.HomotopyCategory :=
  fun a ↦ (AsSmall.down.obj ((HomotopyCategory.objEquiv a).obj 0).unop).len ≤ n

private abbrev prefixFunctor (n : ℕ) := (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion n)).op

private instance (n : ℕ) : (prefixFunctor.{u} n).Full := by
  let : (AsSmall.down : AsSmall.{u} (SimplexCategory.Truncated n) ⥤ _).IsEquivalence :=
    (AsSmall.equiv (C := SimplexCategory.Truncated n)).isEquivalence_inverse
  let : (AsSmall.up : SimplexCategory ⥤ AsSmall.{u} SimplexCategory).IsEquivalence :=
    (AsSmall.equiv (C := SimplexCategory)).isEquivalence_functor
  let : (SimplexCategory.Truncated.inclusion n).Full := inferInstanceAs (ObjectProperty.ι _).Full
  dsimp only [prefixFunctor, raisedFunctor]
  infer_instance

private instance (n : ℕ) : (prefixFunctor.{u} n).Faithful := by
  let : (AsSmall.down : AsSmall.{u} (SimplexCategory.Truncated n) ⥤ _).IsEquivalence :=
    (AsSmall.equiv (C := SimplexCategory.Truncated n)).isEquivalence_inverse
  let : (AsSmall.up : SimplexCategory ⥤ AsSmall.{u} SimplexCategory).IsEquivalence :=
    (AsSmall.equiv (C := SimplexCategory)).isEquivalence_functor
  let : (SimplexCategory.Truncated.inclusion n).Faithful := inferInstanceAs (ObjectProperty.ι _).Faithful
  dsimp only [prefixFunctor, raisedFunctor]
  infer_instance

private theorem prefixRange_simplex (n : ℕ) :
    Subcomplex.range (nerveMap (prefixFunctor.{u} n)) = fullSubcategory _ (literalBound n) := by
  apply le_antisymm
  · apply range_le_fullSubcategory_of_vertices
    intro x
    exact (AsSmall.down.obj (x.obj 0).unop).property
  · rintro ⟨⟨k⟩⟩ x hx
    have h (j : Fin (k + 1)) : ∃ a, (prefixFunctor.{u} n).obj a = x.obj j :=
      ⟨op ⟨⟨AsSmall.down.obj (x.obj j).unop, hx (SimplexCategory.const ⦋0⦌ ⦋k⦌ j)⟩⟩, rfl⟩
    exact lift_chain (prefixFunctor n) x h

private def prefixIso_simplex (n : ℕ) :
    nerve (AsSmall.{u} (SimplexCategory.Truncated n))ᵒᵖ ≅
      (fullSubcategory SimplexIndex.{u} (literalBound n) : SSet.{u}) := by
  let F := prefixFunctor.{u} n
  let : Mono (nerveMap F) := nerveMap_mono_of_injective F (by
    intro a b h
    apply Opposite.unop_injective
    apply ULift.ext
    apply ObjectProperty.FullSubcategory.ext
    exact congrArg (fun t ↦ (AsSmall.down.obj t.unop : SimplexCategory)) h)
  exact asIso (Subcomplex.toRange (nerveMap F)) ≪≫ Subcomplex.eqToIso (prefixRange_simplex n)

private theorem prefixIso_simplex_ι (n : ℕ) :
    (prefixIso_simplex n).hom ≫ (fullSubcategory SimplexIndex.{u} (literalBound n)).ι =
      nerveMap (prefixFunctor n) := by
  simp only [prefixIso_simplex, Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom,
    Subcomplex.homOfLE_ι]
  exact Subcomplex.toRange_ι _

private theorem isCoskeletal_iff_pointwise_literal {X : SSet.{u}} {n : ℕ} (U : SimplexIndex.{u} ⟶ X) :
    IsCoskeletal n U ↔ IsPointwiseRightKan (literalBound n) U := by
  change IsRightKanFrom (SimplexCategory.Truncated.inclusion n) U ↔ _
  unfold IsRightKanFrom IsPointwiseRightKan
  have h (b : SimplexCategory) :
      IsLimitDiagram (simplicialRightCommaCone (SimplexCategory.Truncated.inclusion n) b ≫ U) ↔
      IsLimitDiagram (inducedRightCommaCone (literalBound n) U (nerveVertex (op ⟨b⟩))) := by
    let F := prefixFunctor.{u} n
    let i := (fullSubcategory _ (literalBound n)).ι
    let σ : (Δ[0] : SSet.{u}) ⟶ SimplexIndex.{u} := SSet.const (nerveVertex (op ⟨b⟩))
    let p := simplicialUndercategoryProjection σ
    let e := exchangedPullbackIso (nerveMap F) i p (prefixIso_simplex n) (prefixIso_simplex_ι n)
    have he : e.hom ≫ pullback.fst p i = pullback.snd (nerveMap F) p := by
      unfold e exchangedPullbackIso
      rw [pullback.lift_fst]
    unfold inducedRightCommaCone rightCommaLink
    rw [show SSet.yonedaEquiv.symm (nerveVertex (op ⟨b⟩) : SimplexIndex.{u} _⦋0⦌) = σ from
      SSet.yonedaEquiv_symm_zero _]
    have hh : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ coLinkEvaluation i σ =
        simplicialRightCommaCone (SimplexCategory.Truncated.inclusion n) b := by
      rw [coLinkEvaluation, ← simplicialUndercategoryHomEquiv_naturality, he, simplicialRightCommaCone]
      rfl
    have hIso := isLimitDiagram_precomp_iso_iff e (coLinkEvaluation i σ ≫ U)
    rw [← Category.assoc, hh] at hIso
    exact hIso
  refine ⟨fun H x ↦ ?_, fun H b ↦ (h b).2 (H _)⟩
  obtain ⟨⟨⟨b⟩⟩, rfl⟩ := nerveVertex_surjective x
  exact (h b).1 (H b)

private theorem diagramBound_on_literal (n : ℕ) :
    (diagramDegreeAtMost (n : ℕ)).inverseImage
        (mapHomotopyCategory (nerveOpIso (AsSmall.{u} SimplexCategory)).hom) = literalBound n := by
  funext a
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
  apply propext
  change diagramDegreeAtMost (n : ℕ)
    ((mapHomotopyCategory (nerveOpIso (AsSmall.{u} SimplexCategory)).hom).obj
      (HomotopyCategory.mk x)) ↔ _
  rw [mapHomotopyCategory_obj_mk]
  change (((AsSmall.down.obj (nerveEquiv
      (SSet.opObjEquiv ((nerveOpIso _).hom.app (op ⦋0⦌) x)))).len : WithBot ℕ) ≤ (n : ℕ)) ↔
      (AsSmall.down.obj (x.obj 0).unop).len ≤ n
  have h : (nerveEquiv (SSet.opObjEquiv ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app
      (op ⦋0⦌) x))) = (x.obj 0).unop := nerveOpIso_hom_app_obj _ _ _
  rw [h]
  exact WithBot.coe_le_coe

/-- The Book's coskeletal predicate on the literal opposite nerve is
equivalent to the pointwise condition used by the actual coskeleton
(`isCoskeletal_iff_pointwiseRightKan`). -/
theorem isCoskeletal_simplexIndex_iff_isPointwiseRightKan {X : SSet.{u}} (n : ℕ) (U : SimplicialObjectIn X)
    [X.Quasicategory] :
    IsCoskeletal n ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ U) ↔
      IsPointwiseRightKan (diagramDegreeAtMost (n : ℕ)) U := by
  rw [isCoskeletal_iff_pointwise_literal, ← diagramBound_on_literal]
  exact rightKan_precomp_iso_iff (nerveOpIso _) _ _

/-- The actual right extension of a `k`-truncated diagram is `k`-coskeletal on the literal
opposite simplex nerve. -/
theorem isCoskeletal_rightExtension_diagram {X : SSet.{u}} [X.Quasicategory] (k : ℕ)
    (R : RightExtension (k : WithBot ℕ) X) (F : truncatedIndex.{u} (k : WithBot ℕ) ⟶ X) :
    IsCoskeletal k (simplexIndexIso.hom ≫ R.diagram F) :=
  (isCoskeletal_simplexIndex_iff_isPointwiseRightKan k (R.diagram F)).2
    (R.pointwise (functionSpaceVertexEquiv _ X F))

/-- **The `hV` premise.** The actual `k`-coskeleton of a simplicial object is
`k`-coskeletal. -/
theorem isCoskeletal_coskeleton {X : SSet.{u}} [X.Quasicategory] (k : ℕ)
    (R : RightExtension (k : WithBot ℕ) X) (U : (simplexCategoryNerve.{u}).op ⟶ X) :
    IsCoskeletal k (simplexIndexIso.hom ≫ R.diagram (inclusion (k : WithBot ℕ) ≫ U)) :=
  isCoskeletal_rightExtension_diagram k R _

open Classical in
/-- **HTT 6.5.3.9, the finite matching chain for the actual coskeleton, with `hV`
discharged.** For a quasicategory `X` with countable limits, the actual `k`-coskeleton
right extension `R`, any adjunction unit `η` for it, and a simplicial object `U` that is
`(k+1)`-coskeletal (the source hypothesis on `U•`), all the stage data of
`exists_stageChain_homotopic_normalizedUnit` exist; the coskeleton's `k`-coskeletality is
`isCoskeletal_coskeleton`. -/
theorem exists_stageChain_homotopic_coskeletonUnit {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsCountableLimits X) {k m : ℕ} (R : RightExtension (k : WithBot ℕ) X)
    (η : AdjunctionUnitTransformation (restriction (k : WithBot ℕ) X) R.extension)
    (hη : letI := functorSimplicialSet_quasicategory (simplexCategoryNerve.{u}).op X
      η.IsUnit)
    (U : (simplexCategoryNerve.{u}).op ⟶ X)
    (hU : IsCoskeletal (k + 1) (simplexIndexIso.hom ≫ U))
    (full : Finset (TopFace k m)) (hFullMem : ∀ f, f ∈ full) (hNonempty : full ≠ ∅) :
    let v := functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X
    let V := (restriction (k : WithBot ℕ) X ≫ R.extension).app (op ⦋0⦌) (v U)
    let ev := evalAtVertex (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋m⦌))) X
    let : X.op.Quasicategory := quasicategory_op
    ∃ (t : ((ihom (simplexCategoryNerve.{u}).op).obj X).Edge (v U) V)
      (w : HomotopyCategory.mk V ⟶ HomotopyCategory.mk V),
      IsIso w ∧ HomotopyCategory.homMk t = HomotopyCategory.homMk (η.component (v U)) ≫ w ∧
      (∃ w' : HomotopyCategory.mk (ev.app (op ⦋0⦌) V) ⟶ HomotopyCategory.mk (ev.app (op ⦋0⦌) V),
        IsIso w' ∧ HomotopyCategory.homMk (t.map ev) =
          HomotopyCategory.homMk ((η.component (v U)).map ev) ≫ w') ∧
      ∃ c : ∀ s : Finset (TopFace k m), FaceLimitCone (simplexIndexIso.hom ≫ U) (stage s),
        c ∅ = originalEmptyStageLimit (isCoskeletal_coskeleton k R U)
          (sliceDiagram_rightExtension_diagram k R U m) ∧
        c full = originalFullStageLimit hU full hFullMem ∧
        ∃ (hle : stage.{u} (∅ : Finset (TopFace k m)) ≤ stage full) (σ : X.op _⦋1⦌),
          StageEdge hle (c ∅) (c full) σ ∧
          ∃ f f' : SSet.Edge (coneApex (oppositeLimitConeDiagram (c ∅).cone))
              (coneApex (oppositeLimitConeDiagram (c full).cone)),
            f.edge = σ ∧
            f'.edge = opObjEquiv.symm (t.map ev).edge ∧
            HomotopyCategory.homMk f = HomotopyCategory.homMk f' :=
  exists_stageChain_homotopic_normalizedUnit hX R η hη U hU (isCoskeletal_coskeleton k R U) full
    hFullMem hNonempty

end

end HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
