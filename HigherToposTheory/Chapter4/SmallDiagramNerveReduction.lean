module

public import HigherToposTheory.Chapter4.CofinalUndercategories
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter1.SimplicialCones
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.CofinalNerve
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback

/-!
# Small ordinary nerve indices for limits and colimits

The cofinal nerve of HTT Proposition 4.2.3.14 can be chosen with a small
ordinary indexing category even when the diagram is given in a larger simplicial
universe. The transport uses the actual cone inclusions in both variances.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

universe u v

set_option backward.isDefEq.respectTransparency false in
/-- A colimit of the reindexed diagram gives a colimit extending the original diagram. -/
theorem exists_colimitDiagram_of_cofinal_restriction
    {K L C : SSet.{u}} [C.Quasicategory] {t : L ⟶ K} (ht : IsCofinal t) (p : K ⟶ C)
    {q : simplicialRightCone L ⟶ C} (hq : simplicialRightConeDiagram.app L ≫ q = t ≫ p)
    (hc : IsColimitDiagram q) :
    ∃ r : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ r = p ∧
      IsColimitDiagram r := by
  let x := (simplicialUndercategoryVertexEquiv (t ≫ p)).symm ⟨q, hq⟩
  have hx : SimplicialMap.IsHInitial x :=
    (isInfinityColimit_iff_isHInitial _ x).1 ((isInfinityColimit_iff_isColimitDiagram _ x).2
      (by simpa only [x, Equiv.apply_symm_apply] using hc))
  let r := simplicialUndercategoryChange (r := t ≫ p) p t (𝟙 C) (by simp)
  let F := mapHomotopyCategory r
  let : F.IsEquivalence :=
    (ht.isCategoricalEquivalence_simplicialUndercategoryRestrict p).isEquivalence_mapHomotopyCategory
  let y := HomotopyCategory.objEquiv (F.objPreimage (HomotopyCategory.mk x))
  have hy : HomotopyCategory.mk y = F.objPreimage (HomotopyCategory.mk x) :=
    HomotopyCategory.objEquiv.symm_apply_apply _
  have e : HomotopyCategory.mk (r.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk x :=
    eqToIso (congrArg F.obj hy) ≪≫ F.objObjPreimageIso (HomotopyCategory.mk x)
  have hy' := (ht.isHInitial_simplicialUndercategoryRestrict_iff p y).2
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).2 hx)
  exact ⟨_, (simplicialUndercategoryVertexEquiv p y).property,
    (isInfinityColimit_iff_isColimitDiagram p y).1 ((isInfinityColimit_iff_isHInitial p y).2 hy')⟩

/-- Opposition of an actual cone preserves the base equation. -/
@[reassoc]
theorem oppositeLimitConeDiagram_diagram {K C : SSet.{u}} (q : simplicialLeftCone K ⟶ C) :
    simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram q =
      opFunctor.map (simplicialLeftConeDiagram.app K ≫ q) := by
  rw [oppositeLimitConeDiagram, simplicialLeftConeOpIso_inv_diagram_assoc, Functor.map_comp]

/-- The actual opposite cocone construction is bijective on cone maps. -/
theorem oppositeLimitConeDiagram_bijective (K C : SSet.{u}) :
    Function.Bijective (oppositeLimitConeDiagram (K := K) (C := C)) := by
  let ff : opFunctor.{u}.FullyFaithful := opEquivalence.fullyFaithfulFunctor
  refine ⟨fun _ _ h ↦ ff.map_injective ?_, fun s ↦ ?_⟩
  · have h' := congrArg ((simplicialLeftConeOpIso K).hom ≫ ·) h
    simpa only [oppositeLimitConeDiagram, Iso.hom_inv_id_assoc] using h'
  · refine ⟨ff.preimage ((simplicialLeftConeOpIso K).hom ≫ s), ?_⟩
    rw [oppositeLimitConeDiagram, ff.map_preimage, Iso.inv_hom_id_assoc]

/-- A limit of the reindexed diagram gives a limit extending the original diagram
when the opposite of the index map is cofinal. -/
theorem exists_limitDiagram_of_op_cofinal_restriction
    {K L C : SSet.{u}} [C.Quasicategory] {t : L ⟶ K} (ht : IsCofinal (opFunctor.map t))
    (p : K ⟶ C) {q : simplicialLeftCone L ⟶ C}
    (hq : simplicialLeftConeDiagram.app L ≫ q = t ≫ p) (hc : IsLimitDiagram q) :
    ∃ r : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ r = p ∧
      IsLimitDiagram r := by
  let : C.op.Quasicategory := quasicategory_op
  have hbase : simplicialRightConeDiagram.app L.op ≫ oppositeLimitConeDiagram q =
      opFunctor.map t ≫ opFunctor.map p := by
    rw [oppositeLimitConeDiagram_diagram, hq, Functor.map_comp]
  obtain ⟨s, hs, hlim⟩ := exists_colimitDiagram_of_cofinal_restriction ht _ hbase
    ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hc)
  obtain ⟨r, rfl⟩ := (oppositeLimitConeDiagram_bijective K C).2 s
  rw [oppositeLimitConeDiagram_diagram] at hs
  let ff : opFunctor.{u}.FullyFaithful := opEquivalence.fullyFaithfulFunctor
  exact ⟨r, ff.map_injective hs, (isLimitDiagram_iff_isColimitDiagram_opposite r).2 hlim⟩

set_option backward.isDefEq.respectTransparency false in
/-- A degreewise small simplicial set in a larger universe has a cofinal
ordinary nerve with objects and arrows in the small universe. -/
theorem exists_isCofinal_liftedNerve (K : SSet.{max u v}) [FunctorToTypes.Small.{u} K] :
    ∃ (I : Type u) (_ : SmallCategory I)
      (t : (SSet.uliftFunctor.{v, u}).obj (nerve I) ⟶ K), IsCofinal t := by
  let A := FunctorToTypes.shrink.{u} K
  let e := simplicialShrinkLiftIsoMax.{u, v} K
  obtain ⟨I, hi, f, hf⟩ := exists_isCofinal_nerve A
  let L := SSet.uliftFunctor.{v, u}
  exact ⟨I, hi, L.map f ≫ e.hom, ((isCofinal_cofinalLift_iff f).2 hf).comp
    (isCofinal_of_isCategoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
        (categoricalEquivalences.of_isIso e.hom)))⟩

set_option backward.isDefEq.respectTransparency false in
/-- A degreewise small simplicial set has a coinitial lifted ordinary nerve. -/
theorem exists_op_isCofinal_liftedNerve (K : SSet.{max u v}) [FunctorToTypes.Small.{u} K] :
    ∃ (I : Type u) (_ : SmallCategory I)
      (t : (SSet.uliftFunctor.{v, u}).obj (nerve I) ⟶ K), IsCofinal (opFunctor.map t) := by
  let : FunctorToTypes.Small.{u} K.op := fun d ↦
    small_of_injective (f := opObjEquiv (X := K) (n := d)) (Equiv.injective _)
  obtain ⟨I, hI, t, ht⟩ := exists_isCofinal_liftedNerve.{u, v} K.op
  let L := SSet.uliftFunctor.{v, u}
  let e : L.obj ((nerve I).op) ≅ (L.obj (nerve I)).op :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  let j : (L.obj (nerve Iᵒᵖ)).op ≅ L.obj (nerve I) :=
    opFunctor.mapIso (L.mapIso (nerveOpIso I) ≪≫ e) ≪≫
      opFunctorCompOpFunctorIso.app (L.obj (nerve I))
  let ff : opFunctor.{max u v}.FullyFaithful := opEquivalence.fullyFaithfulFunctor
  refine ⟨Iᵒᵖ, inferInstance, ff.preimage (j.hom ≫ t), ?_⟩
  rw [ff.map_preimage]
  exact (isCofinal_of_isCategoricalEquivalence
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalences.of_isIso j.hom))).comp ht

/-- To construct colimits of degreewise small diagrams it suffices to treat
ordinary small indices in the fixed ambient universe. -/
theorem exists_small_colimitDiagrams_of_liftedNerves {C : SSet.{max u v}} [C.Quasicategory]
    (h : ∀ (I : Type u) [SmallCategory I]
      (p : (SSet.uliftFunctor.{v, u}).obj (nerve I) ⟶ C),
      ∃ q : simplicialRightCone ((SSet.uliftFunctor.{v, u}).obj (nerve I)) ⟶ C,
        simplicialRightConeDiagram.app _ ≫ q = p ∧ IsColimitDiagram q)
    {K : SSet.{max u v}} [FunctorToTypes.Small.{u} K] (p : K ⟶ C) :
    ∃ q : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ q = p ∧
      IsColimitDiagram q := by
  obtain ⟨I, hI, t, ht⟩ := exists_isCofinal_liftedNerve.{u, v} K
  obtain ⟨q, hq, hcolim⟩ := h I (t ≫ p)
  exact exists_colimitDiagram_of_cofinal_restriction ht p hq hcolim

/-- To construct limits of degreewise small diagrams it suffices to treat
ordinary small indices in the fixed ambient universe. -/
theorem exists_small_limitDiagrams_of_liftedNerves {C : SSet.{max u v}} [C.Quasicategory]
    (h : ∀ (I : Type u) [SmallCategory I]
      (p : (SSet.uliftFunctor.{v, u}).obj (nerve I) ⟶ C),
      ∃ q : simplicialLeftCone ((SSet.uliftFunctor.{v, u}).obj (nerve I)) ⟶ C,
        simplicialLeftConeDiagram.app _ ≫ q = p ∧ IsLimitDiagram q)
    {K : SSet.{max u v}} [FunctorToTypes.Small.{u} K] (p : K ⟶ C) :
    ∃ q : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ q = p ∧
      IsLimitDiagram q := by
  obtain ⟨I, hI, t, ht⟩ := exists_op_isCofinal_liftedNerve.{u, v} K
  obtain ⟨q, hq, hlim⟩ := h I (t ≫ p)
  exact exists_limitDiagram_of_op_cofinal_restriction ht p hq hlim

end HigherToposTheory
