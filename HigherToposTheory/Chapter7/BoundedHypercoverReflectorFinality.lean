module

public import HigherToposTheory.Chapter7.BoundedHypercoverStrictCocone
public import HigherToposTheory.Chapter7.HypercoverReflectorFinality
import all HigherToposTheory.Chapter7.BoundedHypercoverStrictCocone
import all HigherToposTheory.Chapter7.BoundedHypercoverColimit
import all HigherToposTheory.Chapter7.HypercoverReflectorFinality
import all HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramCurrying

/-!
# Reflecting the actual bounded hypercover projection

The whole-site evaluation of the completed projection agrees at each bounded
vertex with the pointwise Kan chart of the original decoded presheaf. Over a
terminal site object, the named reflectors therefore take the vertices of
the opposite projection to initial objects. This supplies the bounded finality
input for Hoyois, *Higher Galois Theory*, Proposition 5.1, before (5.2).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialSelfEnrichment SSet.modelCategoryQuillen
open scoped HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open EnrichedFunctorCategory StrictSimplicialDiagrams
open HypercoverFiniteRefinement LocalModelStructure RestrictionEquivalence
open CoherentHypercoverIndex HypercoverIndex HypercoverInitiality
open LocalEquivalences

universe u

noncomputable section

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory
attribute [local instance 4000] StrictDiagram.kanEnriched

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type u} [SmallCategory C]

private theorem eq_kanBifibrantNerveIso {n : SimplexCategoryᵒᵖ}
    (f : spaces.{u}.obj n)
    (g : (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory).obj n)
    (hObj : ∀ x, (f.obj x).obj = (ForgetEnrichment.to SSet.{u} (g.obj x)).obj)
    (hMap : ∀ x y, f.map x y ≫ eqToHom (congrArg₂
      (fun (A B : SSet.{u}) ↦ (ihom A).obj B) (hObj x) (hObj y)) = g.map x y) :
    f = kanBifibrantNerveIso.hom.app n g := by
  suffices H : ∀ (Q : ObjectProperty SSet.{u}) (hQ : Q = fun X ↦ X.KanComplex)
      (g : (enrichedNerve Q.FullSubcategory).obj n)
      (hObj : ∀ x, (f.obj x).obj = (ForgetEnrichment.to SSet.{u} (g.obj x)).obj),
      (∀ x y, f.map x y ≫ eqToHom (congrArg₂
        (fun (A B : SSet.{u}) ↦ (ihom A).obj B) (hObj x) (hObj y)) = g.map x y) →
      f = (eqToIso ((congrArg (fun P : ObjectProperty SSet.{u} ↦ enrichedNerve P.FullSubcategory)
        hQ).trans (by with_unfolding_all rfl))).hom.app n g from
    H _ bifibrantObjects_top_eq g hObj hMap
  intro Q hQ g hg hm
  subst Q
  with_unfolding_all change f = (show spaces.{u}.obj n from g)
  exact EnrichedFunctor.ext _ (fun x ↦ ObjectProperty.FullSubcategory.ext (hg x)) hm

private theorem evaluate_constant_map (P : Cᵒᵖ ⥤ SSet.{u}) (hP : ∀ c, (P.obj c).KanComplex)
    {T : Type u} [EnrichedCategory SSet.{u} T]
    (β : EnrichedFunctor SSet.{u} T (presheafIndex C)) (x y : T) :
    let α := EnrichedOver.constant SSet.{u} T (pointwiseKanDiagram P hP)
    (evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
      (fun F X ↦ F.property X) α β).map x y =
        β.map x y ≫ (presheafObj C P).map (β.obj x) (β.obj y) := by
  let G := (presheafToStrict C).obj P
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro f
  rw [evaluate_map_app]
  have h := diagram_eHomEquiv_π (𝟙 G) (β.obj x)
  rw [component_id, eHomEquiv_id, eHomEquiv_id] at h
  have hp := ConcreteCategory.congr_hom (NatTrans.congr_app h n) PUnit.unit
  have hα :
      ((EnrichedOver.constant SSet.{u} T (pointwiseKanDiagram P hP)).map x y).app n f =
        StrictSimplicialDiagrams.idAt n G := by
    change (CartesianMonoidalCategory.toUnit _ ≫
      eHomEquiv SSet.{u} (𝟙 (pointwiseKanDiagram P hP))).app n f = _
    rw [eHomEquiv_id]
    rfl
  rw [hα]
  change compAt ((diagramEnrichedHomProjection G.toEnrichedFunctor G.toEnrichedFunctor
    (β.obj x)).app n (StrictSimplicialDiagrams.idAt n G))
    (((presheafObj C P).map (β.obj x) (β.obj y)).app n ((β.map x y).app n f)) = _
  change compAt (((eId SSet.{u} G ≫ diagramEnrichedHomProjection G.toEnrichedFunctor
    G.toEnrichedFunctor (β.obj x)).app n) PUnit.unit)
    (((presheafObj C P).map (β.obj x) (β.obj y)).app n ((β.map x y).app n f)) = _
  rw [hp]
  exact idAt_comp' (B := SSet.{u}) _

private theorem pointwiseKanPresheaf_strictKanDiagramNerve
    (P : Cᵒᵖ ⥤ SSet.{u}) (hP : ∀ c, (P.obj c).KanComplex) :
    pointwiseKanPresheaf P hP =
      (presheaves.vertexEquiv (nerve C)).symm
        ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso C).inv ≫ strictKanDiagramNerve P hP) := by
  let w := simplicialNerveVertex (pointwiseKanDiagram P hP)
  let e := (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso C)
  let ψ := (functionSpaceVertexEquiv _ _).symm ((objectwiseRestriction C).app (op ⦋0⦌) w)
  apply (presheaves.vertexEquiv (nerve C)).injective
  change (functionSpaceVertexEquiv _ _).symm
    ((projectivePresheafTargetIso C).hom.app (op ⦋0⦌)
      ((objectwiseRestriction C).app (op ⦋0⦌) w)) = _
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  refine (vertexEquiv_functorSimplicialSetIso e kanBifibrantNerveIso
    ((objectwiseRestriction C).app (op ⦋0⦌) w)).trans ?_
  apply congrArg (e.inv ≫ ·)
  rw [← strictKanDiagramEnriched_nerve]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro τ
  let β := (nerveToDiscreteSimplicialNerve Cᵒᵖ).app n τ.down
  change kanBifibrantNerveIso.hom.app n (ψ.app n τ) =
    β.comp SSet.{u} (strictKanDiagramEnriched P hP)
  rw [vertexEquiv_objectwiseRestriction_app w τ]
  have hw : (enrichedNerve (objectwiseKan C).FullSubcategory).map (strictCmpToZero n) w =
      EnrichedOver.constant SSet.{u} _
        (ForgetEnrichment.of SSet.{u} (pointwiseKanDiagram P hP)) := by
    change (SimplicialThickening.functor _).comp SSet.{u}
      (EnrichedOver.constant SSet.{u} _
        (ForgetEnrichment.of SSet.{u} (pointwiseKanDiagram P hP))) = _
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    simp only [EnrichedFunctor.comp, EnrichedOver.constant, eqToHom_refl, Category.comp_id,
      CartesianMonoidalCategory.comp_toUnit_assoc]
  change kanBifibrantNerveIso.hom.app n
    (evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
      (fun F X ↦ F.property X)
      ((enrichedNerve (objectwiseKan C).FullSubcategory).map (strictCmpToZero n) w) β) = _
  rw [hw]
  apply (eq_kanBifibrantNerveIso _ _ (fun _ ↦ rfl) ?_).symm
  intro x y
  rw [eqToHom_refl, Category.comp_id]
  refine Eq.trans ?_ (evaluate_constant_map P hP β x y).symm
  rfl

variable (J : GrothendieckTopology C) (X : C)

local notation "H" => ObjectClass.split J X

/-- The whole completed presheaf at a bounded vertex comes from the original
strict hypercover selected by the actual inclusion. -/
public theorem boundedCompletedPresheafProjection_vertex (x : boundedNerve J X _⦋0⦌) :
    (smallInclusion H ≫ completedPresheafProjection).app (op ⦋0⦌) x =
      completedHypercoverPresheaf (originalStage J X x).obj.left := by
  rw [← strictConeAt_base J X x]
  unfold colimitConeDiagram strictConeAt
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  erw [strictKanCoconeNerve_base]
  exact (pointwiseKanPresheaf_strictKanDiagramNerve _ _).symm

/-- On a coded vertex the inclusion selects exactly the Book's decoded
augmentation over the original representable. -/
public theorem originalStage_boundedVertex (i : BoundedSplitHypercover.Index J X) :
    originalStage J X (boundedVertex J X i) = decode H i := by
  unfold originalStage boundedVertex
  change (simplicialNerveVertexEquiv (KanIndex H))
    ((boundedInclusion H).app (op ⦋0⦌)
      (((smallIndexIso H).inv ≫ (smallIndexIso H).hom).app (op ⦋0⦌) _)) = _
  rw [Iso.inv_hom_id]
  exact (simplicialNerveVertexEquiv (KanIndex H)).apply_symm_apply _

/-- The named sheafification and hypercompletion send the actual bounded
opposite projection to initial objects at every vertex. -/
public theorem boundedProjectedHypercoversAreFinal (hX : IsTerminal X)
    {a : presheaves (nerve C) ⟶ (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})}
    {L : (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) ⟶
      (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) : SSet.{u + 1})}
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
    (hL : IsQuasicategoryLeftAdjoint L
      (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})).ι)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) :
    ∀ k : (boundedNerve J X).op _⦋0⦌, IsInitial
      (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) : SSet.{u + 1}).op
      ((SSet.opFunctor.map (smallInclusion H ≫ completedPresheafProjection) ≫
        SSet.opFunctor.map (a ≫ L)).app (op ⦋0⦌) k) := by
  apply projectedHypercoversAreFinal J hX
    (SSet.opFunctor.map (smallInclusion H ≫ completedPresheafProjection)) _ ha hL haLex hLLex
  intro k
  let s := originalStage J X (opObjEquiv k)
  refine ⟨s.obj.left, s.obj.hom, (ObjectClass.split J X).isHypercover _ s.property, ?_⟩
  exact congrArg opObjEquiv.symm (boundedCompletedPresheafProjection_vertex J X (opObjEquiv k))

end

end HigherToposTheory.HoyoisTestSpaceNaturality
