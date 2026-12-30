module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.BifibrantCoconeComparison
public import HigherToposTheory.Chapter4.OriginalModelSmallColimits
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.WeakExponentialLimit.BifibrantRealization

/-!
# The projective cocone comparison for HTT A.3.6.15 (iv)

A projectively cofibrant `F` admits a diagram section of `QF ⟶ F`.
Factor its composite `F ⟶ RQF` in the projective model. The intermediate
object is projectively cofibrant and pointwise fibrant. We compare the
colimit map of the pulled-back cocone with the original one before using
any coherent-nerve recognition. In particular, `RQF` itself need not be
projectively cofibrant.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {M : Type (u + 1)} [Category.{u} M] [ModelCategory M]
  [IsLocallyPresentable.{u} M]
  {I G : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)

section Projective

variable {J : Type u} [SmallCategory J] [HasColimitsOfShape J M] {F : J ⥤ M}

set_option backward.isDefEq.respectTransparency false in
omit [HasColimitsOfShape J M] in
private theorem exists_cofSection (hF : ProjectivelyCofibrant F) :
    ∃ s : F ⟶ F ⋙ cofReplacement hI,
      ∀ j, s.app j ≫ (cofProjection hI).app (F.obj j) = 𝟙 _ := by
  let q : F ⋙ cofReplacement hI ⟶ F := Functor.whiskerLeft F (cofProjection hI)
  have hq : (projectiveFibrations J M ⊓ diagramWeakEquivalences J M) q :=
    ⟨(projectiveFibrations_iff _).2 fun j ↦ (cofProjection_trivial hI (F.obj j)).1,
      (diagramWeakEquivalences_iff _).2 fun j ↦ (cofProjection_trivial hI (F.obj j)).2⟩
  let : HasLiftingProperty (initial.to F) q := hF q hq
  have sq : CommSq (initial.to _) (initial.to F) q (𝟙 F) := ⟨initial.hom_ext _ _⟩
  exact ⟨sq.lift, fun j ↦ NatTrans.congr_app sq.fac_right j⟩

set_option backward.isDefEq.respectTransparency false in
private theorem desc_section (c : Cocone F) (hc : WeakEquivalence (colimit.desc F c))
    (s : F ⟶ F ⋙ cofReplacement hI)
    (hs : ∀ j, s.app j ≫ (cofProjection hI).app (F.obj j) = 𝟙 _) :
    WeakEquivalence (colimit.desc F ((Cocone.precompose s).obj
      ((cofReplacement hI).mapCocone c))) := by
  let := (cofProjection_trivial hI c.pt).2
  apply weakEquivalence_of_postcomp_of_fac (g := (cofProjection hI).app c.pt)
    (fg := colimit.desc F c)
  apply colimit.hom_ext
  intro j
  rw [colimit.ι_desc_assoc, colimit.ι_desc]
  change (s.app j ≫ (cofReplacement hI).map (c.ι.app j)) ≫ _ = _
  rw [Category.assoc, (cofProjection hI).naturality (Y := c.pt) (c.ι.app j), ← Category.assoc, hs, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A strict projectively cofibrant, pointwise bifibrant replacement of the
objectwise replacement diagram. Its projection is an objectwise trivial
fibration, and the cocone with the *same* replaced apex still computes the
homotopy colimit. -/
theorem exists_projective_cocone_comparison (c : Cocone F) (hF : ProjectivelyCofibrant F)
    (hc : WeakEquivalence (colimit.desc F c)) :
    ∃ (P : J ⥤ M) (p : P ⟶ F ⋙ (cofReplacement hI ⋙ fibReplacement hG)),
      projectiveCofibrations J M ((Functor.isInitialConst J initialIsInitial).to P) ∧
      (∀ j, IsCofibrant (P.obj j) ∧ IsFibrant (P.obj j)) ∧
      (∀ j, Fibration (p.app j) ∧ WeakEquivalence (p.app j)) ∧
      WeakEquivalence (colimit.desc P ((Cocone.precompose p).obj
        ((cofReplacement hI ⋙ fibReplacement hG).mapCocone c))) := by
  obtain ⟨s, hs⟩ := exists_cofSection hI hF
  let t := s ≫ Functor.whiskerLeft F (fibInclusion hI hG)
  let : ModelCategory (J ⥤ M) := projectiveDiagramModelCategory J M I G hI hG
  obtain ⟨hFib, hW, hC⟩ := projectiveDiagramModelCategory_classes I G hI hG (J := J)
  let d := factorizationData (cofibrations (J ⥤ M)) (trivialFibrations (J ⥤ M)) t
  have ht : WeakEquivalence t := by
    rw [weakEquivalence_iff, hW, diagramWeakEquivalences_iff]
    intro j
    let := (cofProjection_trivial hI (F.obj j)).2
    let := weakEquivalence_of_postcomp_of_fac (hs j)
    let := (fibInclusion_trivial hI hG (F.obj j)).2
    change WeakEquivalence (s.app j ≫ (fibInclusion hI hG).app (F.obj j))
    infer_instance
  let := (mem_trivialFibrations_iff _).1 d.hp
  let hp := this.2
  let hi := weakEquivalence_of_postcomp_of_fac d.fac
  let : IsCofibrant F := by rw [isCofibrant_iff, cofibration_iff, hC]; exact hF
  let := (cofibration_iff _).2 d.hi
  let := isCofibrant_of_cofibration d.i
  have hp' : ∀ j, Fibration (d.p.app j) ∧ WeakEquivalence (d.p.app j) := by
    have hd := d.hp
    change (fibrations (J ⥤ M) ⊓ weakEquivalences (J ⥤ M)) d.p at hd
    rw [hFib, hW] at hd
    exact fun j ↦ ⟨(projectiveFibrations_iff _).1 hd.1 j, (diagramWeakEquivalences_iff _).1 hd.2 j⟩
  refine ⟨d.Z, d.p, OriginalModelSmallColimits.projectiveCofibrations_of_isCofibrant hFib hW _,
    ?_, hp', ?_⟩
  · intro j
    let := (hp' j).1
    let : IsFibrant ((F ⋙ (cofReplacement hI ⋙ fibReplacement hG)).obj j) :=
      ((bifibrantReplacement hI hG).obj (F.obj j)).property.2
    have hP := OriginalModelSmallColimits.projectiveCofibrations_of_isCofibrant hFib hW d.Z
    let : HasLimitsOfSize.{u,u} M := hasLimitsOfSize_of_isLocallyPresentable
    exact ⟨(isCofibrant_iff _).2 ((injectiveCofibrations_iff _).1
      (projectiveCofibrations_le_injectiveCofibrations _ hP) j), isFibrant_of_fibration (d.p.app j)⟩
  · let := (isQuillenAdjunction_colimConst_projective hFib hW).map_weakEquivalence_of_cofibrant d.i
    let := desc_section hI c hc s hs
    let := (fibInclusion_trivial hI hG c.pt).2
    apply weakEquivalence_of_precomp_of_fac (f := colim.map d.i)
      (fg := colimit.desc F ((Cocone.precompose s).obj ((cofReplacement hI).mapCocone c)) ≫
        (fibInclusion hI hG).app c.pt)
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_map_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
    change d.i.app j ≫ d.p.app j ≫ (cofReplacement hI ⋙ fibReplacement hG).map (c.ι.app j) =
      (s.app j ≫ (cofReplacement hI).map (c.ι.app j)) ≫ _
    rw [← Category.assoc, ← NatTrans.comp_app, d.fac, Category.assoc,
      (fibInclusion hI hG).naturality (Y := c.pt) (c.ι.app j)]
    exact Category.assoc _ _ _

end Projective

variable [EnrichedOrdinaryCategory SSet.{u} M]

set_option backward.isDefEq.respectTransparency false in
/-- Test 2 of `ModelPresentation.of_tests`, from the projective half of the
strict nerve recognition tests for HTT 4.2.4.8. This concerns the actual
realized cocone, not just a colimit of an equivalent base diagram. -/
theorem isColimitDiagram_bifibrantRealization_of_projectiveColimitNerveTest
    (hM : IsSimplicialModelCategory.{u} M)
    (test : OriginalModelSmallColimits.ProjectiveColimitNerveTest M)
    {J : Type u} [PartialOrder J] [HasColimitsOfShape J M] {F : J ⥤ M}
    (c : Cocone F) (hF : ProjectivelyCofibrant F) (hc : WeakEquivalence (colimit.desc F c)) :
    IsColimitDiagram (realizeCocone.{u+1,u,u} (c.whisker lower.{u,u+1})
      (bifibrantRealization hI hG)) := by
  obtain ⟨P, p, hP, hB, hp, hd⟩ := exists_projective_cocone_comparison hI hG c hF hc
  let B := bifibrantReplacement hI hG
  let d := (Cocone.precompose p).obj ((cofReplacement hI ⋙ fibReplacement hG).mapCocone c)
  have ha : IsCofibrant d.pt ∧ IsFibrant d.pt := (B.obj c.pt).property
  let e := pointwiseBifibrantCocone hB d ha
  let β : pointwiseBifibrantDiagram P hB ⟶ F ⋙ B :=
    { app := fun j ↦ ObjectProperty.homMk (p.app j)
      naturality := fun _ _ f ↦ ObjectProperty.hom_ext _ (p.naturality f) }
  have h := functionSpaceIsoClass_raised_bifibrantCoconeNerve_eq hM
    (c := e) (c' := B.mapCocone c) β (𝟙 e.pt) (fun _ ↦ Category.comp_id _)
    (fun j ↦ (hp j).2) (show WeakEquivalence (𝟙 d.pt) by infer_instance)
  let : (modelBifibrantNerve.{u,u+1,u} M).Quasicategory :=
    bifibrantNerve_quasicategory.{u,u+1,u,0} M hM
  rw [realizeCocone_bifibrantRealization]
  exact isColimitDiagram_of_functionSpaceIsoClass_eq h
    ((isColimitDiagram_iff_of_iso (raisedNerveIso J) (bifibrantCoconeNerve e)).1
      (test J P hP hB d ha hd))

/-- The projective recognition test and the separate limit *reflection*
test suffice for the simplicial model presentation. -/
theorem ModelPresentation.of_projectiveColimitNerveTest
    (hM : IsSimplicialModelCategory.{u} M)
    (test : OriginalModelSmallColimits.ProjectiveColimitNerveTest M)
    (limTest : ∀ (J : Type u) [PartialOrder J] [HasLimitsOfShape Jᵒᵖ M] (F : Jᵒᵖ ⥤ M)
      (c : Cone F), IsInjectivelyFibrant F →
        IsLimitDiagram (realizeCone.{u+1,u,u} (c.whisker (Functor.op lower.{u,u+1}))
          (bifibrantRealization hI hG)) → WeakEquivalence (limit.lift F c)) :
    ModelPresentation.{u,u+1,u,u} (bifibrantRealization hI hG) :=
  ModelPresentation.of_bifibrantRealization hI hG hM
    (fun _ _ _ _ ↦ isColimitDiagram_bifibrantRealization_of_projectiveColimitNerveTest
      hI hG hM test) limTest

end

end HigherToposTheory.WeakExponentialLimit
