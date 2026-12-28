module

public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
public import HigherToposTheory.Chapter5.PresheafRestrictionAdjunction
public import HigherToposTheory.Chapter7.HypercoverAugmentation
public import LeanFormalizations.Quasicategories.ExInfinityWeakEquivalence
public import Mathlib.CategoryTheory.Sites.Over
import all HigherToposTheory.Chapter3.EnrichedModel.EnrichedRestriction
import all HigherToposTheory.Chapter3.EnrichedModel.EvaluationClasses
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramRestriction
import all HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import all HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.SmallSetLocalityTransfer
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.SheafPlusUnit
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import all HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison
import all HigherToposTheory.Chapter6.LocalModelStructure.ConnectivityComparison
import HigherToposTheory.Chapter6.LocalModelStructure.NerveMappingComparison

/-!
# Finality under the named hypercover reflectors

The original strict augmentation is a local equivalence. We compare its image under the
specified sheafification and hypercompletion using the Book's ordinary-site model comparison.
For a hypercover of any site object `X`, we also follow the pulled-back augmentation on
the slice site `C/X` with the induced topology.
This is the finality step before (5.2) in [Hoyois, *Higher Galois Theory*, §5,
p. 13](https://hoyois.app.uni-regensburg.de/papers/highergalois.pdf#page=13), a prerequisite
for HTT Example 7.1.6.9(2).
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen SimplicialSelfEnrichment

namespace HigherToposTheory.HypercoverFiniteRefinement

open LocalModelStructure LocalEquivalences HypercompletePresentation
open StrictSimplicialDiagrams EnrichedFunctorCategory
open SSet.HomotopyCategory (homMk)
open StrictLocalLifting

universe u

attribute [local instance] kanQuillenModelCategory diagramSimplicialEnrichment

set_option backward.isDefEq.respectTransparency false

private theorem vertex_comp_eq {A B D E : SSet.{u}} (f : A ⟶ B) (g : B ⟶ E)
    (j : A ⟶ D) (k : D ⟶ E) (h : f ≫ g = j ≫ k) (w : A _⦋0⦌) :
    g.app (op ⦋0⦌) (f.app (op ⦋0⦌) w) = k.app (op ⦋0⦌) (j.app (op ⦋0⦌) w) :=
  congrArg (fun t : A ⟶ E ↦ t.app (op ⦋0⦌) w) h

private theorem isEquivalenceEdge_of_localEquivalenceEdge
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {a : presheaves (nerve C) ⟶ (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})}
    {L : (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) ⟶
      (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) : SSet.{u + 1})}
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})).ι)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I) (he : e ∈ localEquivalenceEdges J I) :
    IsEquivalenceEdge (e ≫ injectivePresheafComparison C I hIcof hIw ≫ a ≫ L) := by
  let : (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (SSet.Subcomplex.toSSet (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}))).Quasicategory := fullSubcategory_quasicategory _
  let : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
  let θ := injectivePresheafComparison C I hIcof hIw
  let i := (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι
  let inc := bifibrantNerveInclusion J M I hMcof hMw hIcof hIw
  obtain ⟨F, hF, hFe⟩ :=
    exists_categoricalEquivalence_hypercompletion_localModel_unconditional J M I hMcof hMw hIcof hIw
  have hθff := ((SimplicialMap.isGeometricEquivalence_iff θ).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences θ
      (injectivePresheafComparison_categoricalEquivalence C I hIcof hIw))).1
  let : (bifibrantNerve M).Quasicategory := bifibrantNerve_localModel_quasicategory J M hMcof hMw
  have : (mapHomotopyCategory F).EssSurj := ((SimplicialMap.isGeometricEquivalence_iff F).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F hFe)).2
  have hadj : IsQuasicategoryLeftAdjoint (a ≫ L) i := isQuasicategoryLeftAdjoint_comp _ _ _ _ ha hL
  rw [← Category.assoc e θ]
  refine LocalEquivalences.isEquivalenceEdge_of_isLocalEquivalence_empty fun z _ ↦ ?_
  apply (SmallSetLocality.isEquivalenceEdge_representedEdge_rightAdjoint_iff hadj (e ≫ θ) z).1
  obtain ⟨W, ⟨iso⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory F)
    (HomotopyCategory.mk z)
  induction W using HomotopyCategory.rec with
  | mk w =>
    have hw' : IsLocal (localEquivalenceEdges J I) (inc.app (op ⦋0⦌) w) := by
      apply (isFibrant_local_iff_isLocal_nerve J M I hMcof hMw hIcof hIw _).1
      exact (ForgetEnrichment.to SSet.{u} ((simplicialNerveVertexEquiv _ w))).property.2
    have hcomparison : inc ≫ θ = F ≫ i := hF.symm
    have hvertex := vertex_comp_eq inc θ F i hcomparison w
    have h := (isEquivalenceEdge_representedEdge_comp_iff hθff e _).1 (hw' e he)
    have hlocal : IsLocal ({e ≫ θ} : Set _) (i.app (op ⦋0⦌) (F.app (op ⦋0⦌) w)) := by
      refine fun t ht ↦ ?_
      rw [Set.mem_singleton_iff.mp ht]
      exact hvertex ▸ h
    exact isLocal_of_iso ((mapHomotopyCategory i).mapIso iso) hlocal _ (Set.mem_singleton _)

noncomputable section

variable {C : Type u} [SmallCategory C]

private abbrev PointwiseKan (C : Type u) [SmallCategory C] :=
  ForgetEnrichment SSet.{u} (objectwiseKan C).FullSubcategory

private def pointwiseKanDiagram (P : Cᵒᵖ ⥤ SSet.{u})
    (hP : ∀ x, (P.obj x).KanComplex) : PointwiseKan C :=
  ForgetEnrichment.of SSet.{u}
    ⟨(presheafToStrict C).obj P, fun x ↦ (congrFun bifibrantObjects_top_eq _).mpr (hP x)⟩

private def pointwiseKanHom {P Q : Cᵒᵖ ⥤ SSet.{u}}
    {hP : ∀ x, (P.obj x).KanComplex} {hQ : ∀ x, (Q.obj x).KanComplex} (f : P ⟶ Q) :
    pointwiseKanDiagram P hP ⟶ pointwiseKanDiagram Q hQ :=
  ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} f ≫ (presheafToStrict C).map P Q)

private theorem pointwiseKanHom_id {P : Cᵒᵖ ⥤ SSet.{u}} (hP : ∀ x, (P.obj x).KanComplex) :
    pointwiseKanHom (hP := hP) (hQ := hP) (𝟙 P) = 𝟙 _ := by
  unfold pointwiseKanHom
  rw [← ForgetEnrichment.homOf_homTo SSet.{u} (𝟙 _), ForgetEnrichment.homTo_id]
  congr 1
  rw [eHomEquiv_id, (presheafToStrict C).map_id]
  rfl

private theorem pointwiseKanHom_comp {P Q R : Cᵒᵖ ⥤ SSet.{u}}
    (hP : ∀ x, (P.obj x).KanComplex) (hQ : ∀ x, (Q.obj x).KanComplex)
    (hR : ∀ x, (R.obj x).KanComplex) (f : P ⟶ Q) (g : Q ⟶ R) :
    pointwiseKanHom (hP := hP) (hQ := hR) (f ≫ g) =
      pointwiseKanHom (hP := hP) (hQ := hQ) f ≫ pointwiseKanHom (hP := hQ) (hQ := hR) g := by
  unfold pointwiseKanHom
  rw [← ForgetEnrichment.homOf_homTo SSet.{u} (_ ≫ _), ForgetEnrichment.homTo_comp,
    ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf]
  congr 1
  let T := presheafToStrict C
  change _ = _ ≫ eComp SSet.{u} (T.obj P) (T.obj Q) (T.obj R)
  simp only [eHomEquiv_comp, Category.assoc]
  refine (congrArg (fun k ↦ (λ_ (𝟙_ SSet.{u})).inv ≫
    (eHomEquiv SSet.{u} f ⊗ₘ eHomEquiv SSet.{u} g) ≫ k) (T.map_comp P Q R)).trans ?_
  rw [tensorHom_comp_tensorHom_assoc]

private def pointwiseKanChart (C : Type u) [SmallCategory C] :
    enrichedNerve (objectwiseKan C).FullSubcategory ⟶ presheaves (nerve C) :=
  objectwiseRestriction C ≫ (projectivePresheafTargetIso C).hom

/-- A pointwise Kan simplicial presheaf, viewed in the Book presheaf category
by the strict enriched diagram and its ordinary-site restriction. -/
def pointwiseKanPresheaf (P : Cᵒᵖ ⥤ SSet.{u}) (hP : ∀ x, (P.obj x).KanComplex) :
    (presheaves (nerve C)) _⦋0⦌ :=
  (pointwiseKanChart C).app (op ⦋0⦌) (simplicialNerveVertex (pointwiseKanDiagram P hP))

/-- The presheaf edge of the actual strict map between pointwise Kan diagrams. -/
def pointwiseKanPresheafEdge {P Q : Cᵒᵖ ⥤ SSet.{u}}
    (hP : ∀ x, (P.obj x).KanComplex) (hQ : ∀ x, (Q.obj x).KanComplex) (f : P ⟶ Q) :
    (presheaves (nerve C)).Edge (pointwiseKanPresheaf P hP) (pointwiseKanPresheaf Q hQ) :=
  (simplicialNerveEdge (pointwiseKanHom (hP := hP) (hQ := hQ) f)).map (pointwiseKanChart C)

section RestrictPointwiseKan

open MonoidalClosed EnrichedModel.DiagramCurrying
open EnrichedModel.EvaluationMap (corestrict fullSubcategoryInclusion)

variable {D : Type u} [SmallCategory D]

private abbrev indexMap (F : D ⥤ C) :
    EnrichedFunctor SSet.{u} (presheafIndex D) (presheafIndex C) :=
  discreteSimplicialMap F.op.toCatHom

private def kanRestriction (F : D ⥤ C) :
    EnrichedFunctor SSet.{u} (objectwiseKan C).FullSubcategory (objectwiseKan D).FullSubcategory :=
  corestrict ((fullSubcategoryInclusion SSet.{u} (objectwiseKan C)).comp SSet.{u}
    (enrichedRestriction SSet.{u} (indexMap F))) (objectwiseKan D)
    (fun G x ↦ G.property ((indexMap F).obj x))

private theorem evaluate_kanRestriction (F : D ⥤ C)
    {J : Type u} [EnrichedCategory SSet.{u} J]
    (α : EnrichedFunctor SSet.{u} J (objectwiseKan C).FullSubcategory)
    (γ : EnrichedFunctor SSet.{u} J (presheafIndex D)) :
    evaluate (presheafIndex D) (objectwiseKan D) (bifibrantObjects ⊤)
      (fun G x ↦ G.property x) (α.comp _ (kanRestriction F)) γ =
    evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
      (fun G x ↦ G.property x) α (γ.comp _ (indexMap F)) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro p
  refine (evaluate_map_app (presheafIndex D) _ _ _ (α.comp _ (kanRestriction F)) γ x y n p).trans ?_
  refine Eq.trans ?_ (evaluate_map_app (presheafIndex C) _ _ _ α (γ.comp _ (indexMap F)) x y n p).symm
  congr 1
  have h := enrichedRestriction_map_projection (A := SSet.{u}) (indexMap F)
    (α.obj x).obj (α.obj y).obj (γ.obj x)
  have hh := congrArg (fun k ↦ ((α.map x y ≫ k).app n p)) h
  change (((α.map x y ≫ (𝟙 _ ≫ (enrichedRestriction SSet.{u} (indexMap F)).map
    (α.obj x).obj (α.obj y).obj)) ≫ _).app n p) = _
  simpa only [Category.id_comp, Category.assoc] using! hh

private theorem uncurry_objectwiseRestriction_naturality (F : D ⥤ C) :
    uncurry (simplicialNerveMapOfEnrichedFunctor.{u,u+1} _ (kanRestriction F) ≫ objectwiseRestriction D) =
      (SSet.uliftFunctor.{u+1,u}.map (nerveMap F.op) ▷ _) ≫ uncurry (objectwiseRestriction C) := by
  rw [uncurry_natural_left, objectwiseRestriction, objectwiseRestriction,
    uncurry_restriction, uncurry_restriction]
  simp only [coherentRealizationOrdinaryAugmentation, Equiv.apply_symm_apply]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨t, α⟩
  have hn := ConcreteCategory.congr_hom
    (NatTrans.congr_app (nerveToDiscreteSimplicialNerve_naturality F.op) n) t.down
  change (nerveToDiscreteSimplicialNerve Cᵒᵖ).app n ((nerveMap F.op).app n t.down) =
    ((nerveToDiscreteSimplicialNerve Dᵒᵖ).app n t.down).comp _ (indexMap F) at hn
  change evaluate (presheafIndex D) (objectwiseKan D) (bifibrantObjects ⊤)
      (fun G x ↦ G.property x) (α.comp _ (kanRestriction F))
      ((nerveToDiscreteSimplicialNerve Dᵒᵖ).app n t.down) =
    evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
      (fun G x ↦ G.property x) α
      ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app n ((nerveMap F.op).app n t.down))
  exact (evaluate_kanRestriction F α _).trans (congrArg _ hn.symm)

private abbrev liftedNerveOp (E : Type u) [SmallCategory E] :=
  SSet.uliftFunctor.{u+1,u}.mapIso (nerveOpIso E)

private theorem uncurry_pointwiseKanChart_comp {E : Type u} [SmallCategory E]
    {W : SSet.{u+1}} (k : W ⟶ enrichedNerve (objectwiseKan E).FullSubcategory) :
    uncurry (k ≫ pointwiseKanChart E) =
      (liftedNerveOp E).inv ▷ W ≫ uncurry (k ≫ objectwiseRestriction E) ≫
        kanBifibrantNerveIso.{u}.hom := by
  unfold pointwiseKanChart projectivePresheafTargetIso functorSimplicialSetIso
  rw [Iso.trans_hom]
  change uncurry (((k ≫ objectwiseRestriction E) ≫ (pre (liftedNerveOp E).inv).app _) ≫
    (ihom _).map _) = _
  rw [uncurry_natural_right, MonoidalClosed.uncurry_pre_app, Category.assoc]

private theorem pointwiseKanChart_restrict (F : D ⥤ C) :
    simplicialNerveMapOfEnrichedFunctor.{u,u+1} _ (kanRestriction F) ≫ pointwiseKanChart D =
      pointwiseKanChart C ≫ presheaves.restrict (nerveMap F) := by
  apply uncurry_injective
  rw [uncurry_pointwiseKanChart_comp, uncurry_objectwiseRestriction_naturality, presheaves.restrict_uncurry]
  have hc := uncurry_pointwiseKanChart_comp (𝟙 (enrichedNerve (objectwiseKan C).FullSubcategory))
  simp only [Category.id_comp] at hc
  rw [hc]
  simp only [Category.assoc, ← comp_whiskerRight_assoc]
  congr 2

private theorem kanRestriction_diagram (F : D ⥤ C) (P : Cᵒᵖ ⥤ SSet.{u})
    (hP : ∀ x, (P.obj x).KanComplex) :
    (kanRestriction F).obj (ForgetEnrichment.to SSet.{u} (pointwiseKanDiagram P hP)) =
      ForgetEnrichment.to SSet.{u} (pointwiseKanDiagram (F.op ⋙ P) (fun x ↦ hP (F.op.obj x))) := by
  apply ObjectProperty.FullSubcategory.ext
  change EnrichedFunctorCategory.of ((indexMap F).comp _ (presheafObj C P)) =
    EnrichedFunctorCategory.of (presheafObj D (F.op ⋙ P))
  congr 1

private theorem pointwiseKanPresheaf_restrict (F : D ⥤ C) (P : Cᵒᵖ ⥤ SSet.{u})
    (hP : ∀ x, (P.obj x).KanComplex) :
    (presheaves.restrict (nerveMap F)).app (op ⦋0⦌) (pointwiseKanPresheaf P hP) =
      pointwiseKanPresheaf (F.op ⋙ P) (fun x ↦ hP (F.op.obj x)) := by
  let v := simplicialNerveVertex (pointwiseKanDiagram P hP)
  have hv : (simplicialNerveMapOfEnrichedFunctor.{u,u+1} _ (kanRestriction F)).app (op ⦋0⦌) v =
      simplicialNerveVertex (pointwiseKanDiagram (F.op ⋙ P) (fun x ↦ hP (F.op.obj x))) := by
    apply (simplicialNerveVertexEquiv _).injective
    exact congrArg (ForgetEnrichment.of SSet.{u}) (kanRestriction_diagram F P hP)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pointwiseKanChart_restrict F) (op ⦋0⦌)) v
  exact h.symm.trans (congrArg ((pointwiseKanChart D).app (op ⦋0⦌)) hv)

private theorem kanRestriction_pointwiseKanHom (F : D ⥤ C)
    {P Q : Cᵒᵖ ⥤ SSet.{u}} (hP : ∀ x, (P.obj x).KanComplex)
    (hQ : ∀ x, (Q.obj x).KanComplex) (f : P ⟶ Q) :
    (kanRestriction F).forget.map (pointwiseKanHom (hP := hP) (hQ := hQ) f) =
      pointwiseKanHom (hP := fun x ↦ hP (F.op.obj x)) (hQ := fun x ↦ hQ (F.op.obj x))
        (Functor.whiskerLeft F.op f) := by
  unfold pointwiseKanHom
  rw [EnrichedFunctor.forget_map, ForgetEnrichment.homTo_homOf]
  congr 1
  let RF := enrichedRestriction SSet.{u} (indexMap F)
  change _ ≫ (𝟙 _ ≫ RF.map ((presheafToStrict C).obj P) ((presheafToStrict C).obj Q)) = _
  rw [Category.id_comp]
  apply ext_projection
  intro x
  have hC := congrArg (eHomEquiv SSet.{u})
    (component_presheafToStrict_map f ((indexMap F).obj x))
  have hD := congrArg (eHomEquiv SSet.{u})
    (component_presheafToStrict_map (Functor.whiskerLeft F.op f) x)
  rw [← diagram_eHomEquiv_π, Equiv.apply_symm_apply] at hC hD
  exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (enrichedRestriction_map_projection (A := SSet.{u}) (indexMap F)
      ((presheafToStrict C).obj P) ((presheafToStrict C).obj Q) x)).trans hC)).trans hD.symm

private theorem pointwiseKanPresheafEdge_restrict (F : D ⥤ C)
    {P Q : Cᵒᵖ ⥤ SSet.{u}} (hP : ∀ x, (P.obj x).KanComplex)
    (hQ : ∀ x, (Q.obj x).KanComplex) (f : P ⟶ Q) :
    ((pointwiseKanPresheafEdge hP hQ f).map (presheaves.restrict (nerveMap F))).edge =
      (pointwiseKanPresheafEdge (fun x ↦ hP (F.op.obj x)) (fun x ↦ hQ (F.op.obj x))
        (Functor.whiskerLeft F.op f)).edge := by
  let t := (simplicialNerveEdge (pointwiseKanHom (hP := hP) (hQ := hQ) f)).edge
  let N := simplicialNerveMapOfEnrichedFunctor.{u,u+1} _ (kanRestriction F)
  let A := ForgetEnrichment SSet.{u} (objectwiseKan C).FullSubcategory
  let B := ForgetEnrichment SSet.{u} (objectwiseKan D).FullSubcategory
  have ht : N.app (op ⦋1⦌) t =
      (simplicialNerveEdge (pointwiseKanHom (hP := fun x ↦ hP (F.op.obj x))
        (hQ := fun x ↦ hQ (F.op.obj x)) (Functor.whiskerLeft F.op f))).edge := by
    rw [← ordinaryToSimplicialNerve_simplicialNerveEdgeHom (N.app (op ⦋1⦌) t)]
    change (ordinaryToSimplicialNerve B).app (op ⦋1⦌) (ComposableArrows.mk₁
      (simplicialNerveEdgeHom (C := B)
        (EnrichedFunctor.comp SSet.{u} t (kanRestriction F)))) = _
    rw [simplicialNerveEdgeHom_comp']
    change (ordinaryToSimplicialNerve B).app (op ⦋1⦌) (ComposableArrows.mk₁
      ((kanRestriction F).forget.map (simplicialNerveEdgeHom (C := A)
        ((ordinaryToSimplicialNerve A).app (op ⦋1⦌) (ComposableArrows.mk₁
          (pointwiseKanHom (hP := hP) (hQ := hQ) f)))))) = _
    rw [simplicialNerveEdgeHom_ordinaryToSimplicialNerve, kanRestriction_pointwiseKanHom]
    rfl
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pointwiseKanChart_restrict F) (op ⦋1⦌)) t
  exact h.symm.trans (congrArg ((pointwiseKanChart D).app (op ⦋1⦌)) ht)

end RestrictPointwiseKan

private theorem isIso_pointwiseKanPresheafEdge_of_weakEquivalence {P Q : Cᵒᵖ ⥤ SSet.{u}}
    (hP : ∀ x, (P.obj x).KanComplex) (hQ : ∀ x, (Q.obj x).KanComplex)
    (f : P ⟶ Q) (hf : diagramWeakEquivalences Cᵒᵖ SSet.{u} f) :
    IsIso (homMk (pointwiseKanPresheafEdge hP hQ f)) := by
  let E := ForgetEnrichment SSet.{u} (objectwiseKan C).FullSubcategory
  let f' : pointwiseKanDiagram P hP ⟶ pointwiseKanDiagram Q hQ :=
    pointwiseKanHom (hP := hP) (hQ := hQ) f
  let simplex := (ordinaryToSimplicialNerve E).app (op ⦋1⦌) (ComposableArrows.mk₁ f')
  let s : (Δ[1] : SSet.{u + 1}) ⟶ enrichedNerve (objectwiseKan C).FullSubcategory :=
    SSet.yonedaEquiv.symm simplex
  have hcomp (x : presheafIndex C) : strictEdgeComponent C simplex x = f.app x := by
    refine (strictEdgeComponent_eq C simplex x).trans ?_
    have he : simplicialNerveEdgeHom (C := E) simplex = f' :=
      simplicialNerveEdgeHom_ordinaryToSimplicialNerve f'
    have hh := congrArg (ForgetEnrichment.homTo (C := (objectwiseKan C).FullSubcategory) SSet.{u}) he
    have hmap : ForgetEnrichment.homTo (C := (objectwiseKan C).FullSubcategory) SSet.{u} f' =
        eHomEquiv SSet.{u} f ≫ (presheafToStrict C).map P Q := ForgetEnrichment.homTo_homOf _ _
    exact (congrArg (fun k ↦ component ((eHomEquiv SSet.{u}
      (C := EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u})).symm k) x)
      (hh.trans hmap)).trans (component_presheafToStrict_map f x)
  have hwe (x : presheafIndex C) :
      simplicialGeometricWeakEquivalences (strictEdgeComponent C simplex x) := hcomp x ▸ hf x
  have eq : SSet.yonedaEquiv s = simplex := Equiv.apply_symm_apply _ _
  have he := isEquivalenceEdge_objectwiseRestriction C s (eq.symm ▸ hwe)
  have he' : IsEquivalenceEdge (s ≫ pointwiseKanChart C) := by
    have h := LocalModelStructure.isEquivalenceEdge_comp (s ≫ objectwiseRestriction C)
      (projectivePresheafTargetIso C).hom he
    exact (Category.assoc s (objectwiseRestriction C) (projectivePresheafTargetIso C).hom) ▸ h
  exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (s ≫ pointwiseKanChart C)))
    (pointwiseKanPresheafEdge hP hQ f) (by
      change SSet.yonedaEquiv (s ≫ pointwiseKanChart C) = _
      rw [SSet.yonedaEquiv_comp, eq]
      rfl) he'

private theorem pointwiseKanPresheaf_iso_of_weakEquivalence {P Q : Cᵒᵖ ⥤ SSet.{u}}
    (hP : ∀ x, (P.obj x).KanComplex) (hQ : ∀ x, (Q.obj x).KanComplex)
    (f : P ⟶ Q) (hf : diagramWeakEquivalences Cᵒᵖ SSet.{u} f) :
    Nonempty (HomotopyCategory.mk (pointwiseKanPresheaf P hP) ≅
      HomotopyCategory.mk (pointwiseKanPresheaf Q hQ)) :=
  ⟨@asIso _ _ _ _ _ (isIso_pointwiseKanPresheafEdge_of_weakEquivalence hP hQ f hf)⟩

private theorem homMk_pointwiseKanPresheafEdge_comp {P Q R : Cᵒᵖ ⥤ SSet.{u}}
    (hP : ∀ x, (P.obj x).KanComplex) (hQ : ∀ x, (Q.obj x).KanComplex)
    (hR : ∀ x, (R.obj x).KanComplex) (f : P ⟶ Q) (g : Q ⟶ R) :
    homMk (pointwiseKanPresheafEdge hP hQ f) ≫ homMk (pointwiseKanPresheafEdge hQ hR g) =
      homMk (pointwiseKanPresheafEdge hP hR (f ≫ g)) := by
  simp only [pointwiseKanPresheafEdge, ← mapHomotopyCategory_map_homMk,
    ← Functor.map_comp, homMk_simplicialNerveEdge_comp]
  exact congrArg (fun k ↦ (mapHomotopyCategory (pointwiseKanChart C)).map
    (homMk (simplicialNerveEdge k))) (pointwiseKanHom_comp _ _ _ _ _).symm

private theorem injectiveVertex_eq_pointwiseKanPresheaf
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (P : Cᵒᵖ ⥤ SSet.{u}) (hP : BifibrantFor I P) (hKan : ∀ x, (P.obj x).KanComplex) :
    (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I P hP) =
      pointwiseKanPresheaf P hKan := by
  let v := strictBifibrantVertex I P hP
  let N := LocalModelStructure.toObjectwiseKan I hIcof hIw
  have hv : N.app (op ⦋0⦌) v = simplicialNerveVertex (pointwiseKanDiagram P hKan) := by
    apply (simplicialNerveVertexEquiv _).injective
    rfl
  have he := ConcreteCategory.congr_hom
    (NatTrans.congr_app (injectivePresheafComparison_eq I hIcof hIw) (op ⦋0⦌)) v
  exact he.trans (congrArg ((pointwiseKanChart C).app (op ⦋0⦌)) hv)

private theorem injectiveArrow_eq_pointwiseKanPresheafEdge
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {P Q : Cᵒᵖ ⥤ SSet.{u}} (hP : BifibrantFor I P) (hQ : BifibrantFor I Q)
    (hPKan : ∀ x, (P.obj x).KanComplex) (hQKan : ∀ x, (Q.obj x).KanComplex)
    (f : P ⟶ Q) :
    strictBifibrantArrow I hP hQ f ≫ injectivePresheafComparison C I hIcof hIw =
      SSet.yonedaEquiv.symm (pointwiseKanPresheafEdge hPKan hQKan f).edge := by
  let N := LocalModelStructure.toObjectwiseKan I hIcof hIw
  have hχ : injectivePresheafComparison C I hIcof hIw = N ≫ pointwiseKanChart C := by
    rw [injectivePresheafComparison_eq I hIcof hIw, pointwiseKanChart, Category.assoc]
  rw [hχ]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change (pointwiseKanChart C).app (op ⦋1⦌)
    (N.app (op ⦋1⦌) (SSet.yonedaEquiv (strictBifibrantArrow I hP hQ f))) =
    (pointwiseKanChart C).app (op ⦋1⦌) (simplicialNerveEdge (pointwiseKanHom f)).edge
  apply congrArg ((pointwiseKanChart C).app (op ⦋1⦌))
  let t := SSet.yonedaEquiv (strictBifibrantArrow I hP hQ f)
  let := presheafFirstModel C
  let E := ForgetEnrichment SSet.{u} (objectwiseKan C).FullSubcategory
  let t' := N.app (op ⦋1⦌) t
  change t' = (simplicialNerveEdge (pointwiseKanHom f)).edge
  rw [← ordinaryToSimplicialNerve_simplicialNerveEdgeHom t']
  have h : simplicialNerveEdgeHom (C := E) t' = pointwiseKanHom (hP := hPKan) (hQ := hQKan) f := by
    have hf := edgePresheafMap_strictBifibrantArrow I hP hQ f
    have hf' : ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom t) =
        eHomEquiv SSet.{u} f := by
      with_unfolding_all simpa only [edgePresheafMap, Equiv.apply_symm_apply] using! congrArg (eHomEquiv SSet.{u}) hf
    apply (show Function.Injective (ForgetEnrichment.homTo SSet.{u}) from fun _ _ h ↦ h)
    refine (eHomEquiv_thickeningFunctorHom (C := E) t' thickenedIntervalPath).trans ?_
    have hf'' := (eHomEquiv_thickeningFunctorHom t thickenedIntervalPath).symm.trans hf'
    rw [pointwiseKanHom, ForgetEnrichment.homTo_homOf]
    change eHomEquiv SSet.{u} thickenedIntervalPath ≫
      ((t.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ 𝟙 _) ≫ 𝟙 _) ≫
        (𝟙 _ ≫ (presheafToStrict C).map P Q) = _
    simp only [Category.comp_id, Category.id_comp, ← Category.assoc]
    exact congrArg (· ≫ (presheafToStrict C).map P Q) hf''
  rw [h]
  rfl

private theorem isLocalEquivalence_over_map (J : GrothendieckTopology C)
    {X Y : C} (f : Y ⟶ X) {P Q : (Over X)ᵒᵖ ⥤ SSet.{u}} (p : P ⟶ Q)
    (hp : IsLocalEquivalence (J.over X) p) :
    IsLocalEquivalence (J.over Y) (Functor.whiskerLeft (Over.map f).op p) := by
  rw [isLocalEquivalence_iff_sieve] at hp ⊢
  intro c n a b sq
  have h := hp ((Over.map f).obj c) n a b sq
  have hS : (diskRelLiftSieve p a b).functorPullback (Over.map f) ∈ (J.over Y) c := by
    rw [J.mem_over_iff, Sieve.overEquiv_functorPullback_map]
    exact (J.mem_over_iff _).1 h
  exact hS

private theorem isIso_reflected_pointwiseKanPresheafEdge (J : GrothendieckTopology C)
    {a : presheaves (nerve C) ⟶ (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})}
    {L : (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) ⟶
      (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) : SSet.{u + 1})}
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})).ι)
    {P Q : Cᵒᵖ ⥤ SSet.{u}} (hP : ∀ x, (P.obj x).KanComplex)
    (hQ : ∀ x, (Q.obj x).KanComplex) (p : P ⟶ Q) (hp : IsLocalEquivalence J p) :
    IsIso (homMk ((pointwiseKanPresheafEdge hP hQ p).map (a ≫ L))) := by
  obtain ⟨M, hMcof, hMw, _, _, _⟩ := exists_localModelStructure J
  obtain ⟨I, hIcof, hIw⟩ := exists_injectiveModel_presheaves C
  let := I
  let t := factorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _) (terminal.from Q)
  let hT : BifibrantFor I t.Z := ⟨isCofibrant_injective I hIcof t.Z, by
    rw [isFibrant_iff, Subsingleton.elim (terminal.from t.Z) t.p, fibration_iff]
    exact t.hp⟩
  let d := factorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _) (p ≫ t.i)
  have : IsFibrant t.Z := hT.2
  have hd : Fibration d.p := (fibration_iff _).2 d.hp
  let hD : BifibrantFor I d.Z := ⟨isCofibrant_injective I hIcof d.Z, isFibrant_of_fibration d.p⟩
  let kT := pointwise_kanComplex_of_bifibrantFor I hIcof hIw hT
  let kD := pointwise_kanComplex_of_bifibrantFor I hIcof hIw hD
  have hiT : diagramWeakEquivalences Cᵒᵖ SSet.{u} t.i := hIw ▸ t.hi.2
  have hiD : diagramWeakEquivalences Cᵒᵖ SSet.{u} d.i := hIw ▸ d.hi.2
  have hpD : IsLocalEquivalence J d.p :=
    (localEquivalences J).of_precomp _ _ (diagramWeakEquivalences_le_localEquivalences J _ hiD)
      (d.fac.symm ▸ (localEquivalences J).comp_mem _ _ hp
        (diagramWeakEquivalences_le_localEquivalences J _ hiT))
  let e := strictBifibrantArrow I hD hT d.p
  have he : e ∈ localEquivalenceEdges J I := by
    change IsLocalEquivalence J (edgePresheafMap I e)
    rw [edgePresheafMap_strictBifibrantArrow]
    exact hpD
  have heL := isEquivalenceEdge_of_localEquivalenceEdge J M I hMcof hMw hIcof hIw ha hL e he
  rw [← Category.assoc, injectiveArrow_eq_pointwiseKanPresheafEdge I hIcof hIw hD hT kD kT] at heL
  let : (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hoD : IsIso (homMk ((pointwiseKanPresheafEdge kD kT d.p).map (a ≫ L))) :=
    isIso_homMk_of_edge_eq
      (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
        (pointwiseKanPresheafEdge kD kT d.p).edge ≫ a ≫ L))) _
      (by
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (pointwiseKanPresheafEdge kD kT d.p).edge ≫ a ≫ L) = _
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl) heL
  let G := mapHomotopyCategory (a ≫ L)
  have hi0 := isIso_pointwiseKanPresheafEdge_of_weakEquivalence hP kD d.i hiD
  have hi1 := isIso_pointwiseKanPresheafEdge_of_weakEquivalence hQ kT t.i hiT
  have hs := congrArg (fun k ↦ G.map k)
    ((homMk_pointwiseKanPresheafEdge_comp hP hQ kT p t.i).trans
      ((congrArg (fun k ↦ homMk (pointwiseKanPresheafEdge hP kT k)) d.fac.symm).trans
        (homMk_pointwiseKanPresheafEdge_comp hP kD kT d.i d.p).symm))
  change IsIso (G.map (homMk (pointwiseKanPresheafEdge hP hQ p)))
  simp only [Functor.map_comp] at hs
  have hd' : IsIso (G.map (homMk (pointwiseKanPresheafEdge kD kT d.p))) := hoD
  exact (isIso_comp_right_iff _ (G.map (homMk (pointwiseKanPresheafEdge hQ kT t.i)))).1
    (hs.symm ▸ (inferInstance : IsIso (G.map (homMk (pointwiseKanPresheafEdge hP kD d.i)) ≫
      G.map (homMk (pointwiseKanPresheafEdge kD kT d.p)))))

/-- The original strict presheaf represented by applying Ex∞ at each site object. -/
def completedHypercoverPresheaf (P : Cᵒᵖ ⥤ SSet.{u}) : (presheaves (nerve C)) _⦋0⦌ :=
  pointwiseKanPresheaf (P ⋙ exInfinity) (fun _ ↦ kanComplex_exInfinity _)

private theorem exInfinityUnit_objectwiseWeak (P : Cᵒᵖ ⥤ SSet.{u}) :
    diagramWeakEquivalences Cᵒᵖ SSet.{u} (Functor.whiskerLeft P exInfinityUnit) :=
  fun x ↦ (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    (isIso_toKanHomotopyCategory_map_exInfinityUnit (P.obj x))

private theorem isFinal_of_mapped_edge {D : SSet.{u + 1}} [D.Quasicategory]
    {v w : D _⦋0⦌} (e : D.Edge v w) (he : IsIso (homMk e)) (hw : IsFinal D w) :
    IsFinal D v :=
  isFinal_of_nonempty_iso hw ⟨(@asIso _ _ _ _ _ he).symm⟩

private theorem isIso_of_final_endpoints {D : SSet.{u + 1}} [D.Quasicategory]
    {v w : D _⦋0⦌} (e : D.Edge v w) (hv : IsFinal D v) (hw : IsFinal D w) :
    IsIso (homMk e) :=
  isIso_of_isTerminal
    ((SimplicialMap.isHFinal_iff_isFinal _).2 hv).isTerminal_homotopyCategory.some
    ((SimplicialMap.isHFinal_iff_isFinal _).2 hw).isTerminal_homotopyCategory.some _

private theorem isFinal_completedHypercoverPresheaf' (J : GrothendieckTopology C)
    {X : C} (hX : IsTerminal X) {P : Cᵒᵖ ⥤ SSet.{u}} {p : P ⟶ representableSSet X}
    (hp : IsLocalEquivalence J p)
    {a : presheaves (nerve C) ⟶ (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})}
    {L : (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) ⟶
      (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) : SSet.{u + 1})}
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})).ι)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) :
    IsFinal (SSet.Subcomplex.toSSet (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}))) ((a ≫ L).app (op ⦋0⦌) (completedHypercoverPresheaf P)) ∧
    IsFinal (SSet.Subcomplex.toSSet (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}))) ((a ≫ L).app (op ⦋0⦌) (completedHypercoverPresheaf (representableSSet X))) := by
  let : (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (SSet.Subcomplex.toSSet (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}))).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨M, hMcof, hMw, _, _, _⟩ := exists_localModelStructure J
  obtain ⟨I, hIcof, hIw⟩ := exists_injectiveModel_presheaves C
  let := I
  let θ := injectivePresheafComparison C I hIcof hIw
  let Y := representableSSet X
  let hY : BifibrantFor I Y := bifibrantFor_constantSimplicialPresheaf I hIcof hIw (yoneda.obj X)
  let d := factorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _) p
  have : IsFibrant Y := hY.2
  have : Fibration d.p := (fibration_iff _).2 d.hp
  let hA : BifibrantFor I d.Z := ⟨isCofibrant_injective I hIcof d.Z, isFibrant_of_fibration d.p⟩
  have hi : diagramWeakEquivalences Cᵒᵖ SSet.{u} d.i := hIw ▸ d.hi.2
  have hq : IsLocalEquivalence J d.p := by
    have hcomp : localEquivalences J (d.i ≫ d.p) := d.fac.symm ▸ hp
    have hiLocal : localEquivalences J d.i := diagramWeakEquivalences_le_localEquivalences _ _ hi
    exact (localEquivalences J).of_precomp _ _ hiLocal hcomp
  let e := strictBifibrantArrow I hA hY d.p
  have he : e ∈ localEquivalenceEdges J I := by
    change IsLocalEquivalence J (edgePresheafMap I e)
    rw [edgePresheafMap_strictBifibrantArrow]
    exact hq
  have hl := isEquivalenceEdge_of_localEquivalenceEdge J M I hMcof hMw hIcof hIw ha hL e he
  let q := ((strictBifibrantEdge I hA hY d.p).map θ).map (a ≫ L)
  have hqIso : IsIso (homMk q) := by
    apply isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (e ≫ θ ≫ a ≫ L))) q _ hl
    simp only [q, Edge.map_edge, SSet.yonedaEquiv_comp]
    rfl
  have finalYoneda := hLLex.isFinal_image (haLex.isFinal_image
    (isFinal_printedYonedaVertex ((isFinal_nerve_iff_nonempty_isTerminal X).2 ⟨hX⟩)))
  obtain ⟨y, hy, _⟩ := exists_iso_printedYonedaVertex_representable I hIcof hIw X
  have finalY : IsFinal (SSet.Subcomplex.toSSet (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}))) ((a ≫ L).app (op ⦋0⦌) (θ.app (op ⦋0⦌)
      (strictBifibrantVertex I Y hY))) := by
    exact isFinal_of_nonempty_iso finalYoneda
      ⟨(mapHomotopyCategory (a ≫ L)).mapIso (@asIso _ _ _ _ _ hy)⟩
  have finalA := isFinal_of_mapped_edge q hqIso finalY
  have H {T : Cᵒᵖ ⥤ SSet.{u}} (hT : BifibrantFor I T)
      (h : IsFinal (SSet.Subcomplex.toSSet (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}))) ((a ≫ L).app (op ⦋0⦌)
        (θ.app (op ⦋0⦌) (strictBifibrantVertex I T hT)))) :
      IsFinal (SSet.Subcomplex.toSSet (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}))) ((a ≫ L).app (op ⦋0⦌) (completedHypercoverPresheaf T)) := by
    let hKan := pointwise_kanComplex_of_bifibrantFor I hIcof hIw hT
    rw [injectiveVertex_eq_pointwiseKanPresheaf I hIcof hIw T hT hKan] at h
    obtain ⟨iso⟩ := pointwiseKanPresheaf_iso_of_weakEquivalence hKan (fun _ ↦ kanComplex_exInfinity _)
      (Functor.whiskerLeft T exInfinityUnit) (exInfinityUnit_objectwiseWeak T)
    exact isFinal_of_nonempty_iso h
      ⟨(mapHomotopyCategory (a ≫ L)).mapIso iso⟩
  have hEx : diagramWeakEquivalences Cᵒᵖ SSet.{u} (Functor.whiskerRight d.i exInfinity) := by
    intro x
    have hη : simplicialGeometricWeakEquivalences (exInfinityUnit.app (P.obj x)) :=
      exInfinityUnit_objectwiseWeak P x
    apply simplicialGeometricWeakEquivalences.of_precomp _ _ hη
    change simplicialGeometricWeakEquivalences
      (exInfinityUnit.app (P.obj x) ≫ exInfinity.map (d.i.app x))
    rw [← exInfinityUnit.naturality (d.i.app x)]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ (hi x) (exInfinityUnit_objectwiseWeak d.Z x)
  obtain ⟨hiIso⟩ := pointwiseKanPresheaf_iso_of_weakEquivalence (fun _ ↦ kanComplex_exInfinity _)
    (fun _ ↦ kanComplex_exInfinity _) (Functor.whiskerRight d.i exInfinity) hEx
  exact ⟨isFinal_of_nonempty_iso (H hA finalA)
    ⟨(mapHomotopyCategory (a ≫ L)).mapIso hiIso.symm⟩, H hY finalY⟩

/-- At the original terminal site object, the original hypercover's completed presheaf
becomes final under the specified sheafification and hypercompletion. -/
theorem isFinal_completedHypercoverPresheaf (J : GrothendieckTopology C)
    {X : C} (hX : IsTerminal X) {P : Cᵒᵖ ⥤ SSet.{u}} {p : P ⟶ representableSSet X}
    (hp : IsHypercover J p)
    {a : presheaves (nerve C) ⟶ (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})}
    {L : (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) ⟶
      (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) : SSet.{u + 1})}
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})).ι)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) :
    IsFinal (SSet.Subcomplex.toSSet (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}))) ((a ≫ L).app (op ⦋0⦌) (completedHypercoverPresheaf P)) :=
  (isFinal_completedHypercoverPresheaf' J hX hp.1.isLocalEquivalence ha hL haLex hLLex).1

/-- The coherent presheaf edge represented by the pointwise Ex∞ image of a strict map. -/
def completedPresheafEdge {P Q : Cᵒᵖ ⥤ SSet.{u}} (p : P ⟶ Q) :
    (presheaves (nerve C)).Edge (completedHypercoverPresheaf P)
      (completedHypercoverPresheaf Q) :=
  pointwiseKanPresheafEdge (fun _ ↦ kanComplex_exInfinity _) (fun _ ↦ kanComplex_exInfinity _)
    (Functor.whiskerRight p exInfinity)

/-- The edge induced by the original augmentation on the pointwise Ex∞ diagrams. -/
def completedHypercoverAugmentation {X : C} {P : Cᵒᵖ ⥤ SSet.{u}} (p : P ⟶ representableSSet X) :
    (presheaves (nerve C)).Edge (completedHypercoverPresheaf P)
      (completedHypercoverPresheaf (representableSSet X)) :=
  completedPresheafEdge p

/-- The given pointwise completion and its actual edges, viewed in the homotopy
category of the Book's coherent presheaves. -/
@[expose] def completedPresheafFunctor :
    (Cᵒᵖ ⥤ SSet.{u}) ⥤ (presheaves (nerve C)).HomotopyCategory where
  obj P := HomotopyCategory.mk (completedHypercoverPresheaf P)
  map f := homMk (completedPresheafEdge f)
  map_id P := by
    change homMk (completedPresheafEdge (𝟙 P)) = _
    have hi : Functor.whiskerRight (𝟙 P) exInfinity = 𝟙 (P ⋙ exInfinity) :=
      ((Functor.whiskeringRight _ _ _).obj exInfinity).map_id P
    simp only [completedPresheafEdge, hi, pointwiseKanPresheafEdge,
      pointwiseKanHom_id, simplicialNerveEdge_id, ← mapHomotopyCategory_map_homMk,
      HomotopyCategory.homMk_id]
    exact (mapHomotopyCategory (pointwiseKanChart C)).map_id _
  map_comp f g := by
    change homMk (completedPresheafEdge (f ≫ g)) =
      homMk (completedPresheafEdge f) ≫ homMk (completedPresheafEdge g)
    simp only [completedPresheafEdge, Functor.whiskerRight_comp]
    exact (homMk_pointwiseKanPresheafEdge_comp _ _ _ _ _).symm

/-- The completed chart commutes with the public coherent presheaf restriction on objects. -/
theorem completedHypercoverPresheaf_restrict {D : Type u} [SmallCategory D] (F : D ⥤ C) (P : Cᵒᵖ ⥤ SSet.{u}) :
    (presheaves.restrict (nerveMap F)).app (op ⦋0⦌) (completedHypercoverPresheaf P) =
      completedHypercoverPresheaf (F.op ⋙ P) :=
  pointwiseKanPresheaf_restrict F (P ⋙ exInfinity) (fun _ ↦ kanComplex_exInfinity _)

/-- Restriction of the actual completed coherent edge is completion of the strict
restriction, with its two endpoints identified by the same chart. -/
theorem completedPresheafEdge_restrict {D : Type u} [SmallCategory D] (F : D ⥤ C)
    {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    ((completedPresheafEdge f).map (presheaves.restrict (nerveMap F))).ofEq
        (completedHypercoverPresheaf_restrict F P) (completedHypercoverPresheaf_restrict F Q) =
      completedPresheafEdge (Functor.whiskerLeft F.op f) :=
  Edge.ext (pointwiseKanPresheafEdge_restrict F (fun _ ↦ kanComplex_exInfinity _)
    (fun _ ↦ kanComplex_exInfinity _) (Functor.whiskerRight f exInfinity))

/-- Under the named reflectors, the actual completed augmentation is an equivalence
between final objects. -/
theorem isIso_completedHypercoverAugmentation (J : GrothendieckTopology C)
    {X : C} (hX : IsTerminal X) {P : Cᵒᵖ ⥤ SSet.{u}} {p : P ⟶ representableSSet X}
    (hp : IsHypercover J p)
    {a : presheaves (nerve C) ⟶ (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})}
    {L : (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) ⟶
      (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) : SSet.{u + 1})}
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})).ι)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) :
    IsIso (homMk ((completedHypercoverAugmentation p).map (a ≫ L))) := by
  let : (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (SSet.Subcomplex.toSSet (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}))).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨hs, ht⟩ := isFinal_completedHypercoverPresheaf' J hX hp.1.isLocalEquivalence
    ha hL haLex hLLex
  exact isIso_of_final_endpoints _ hs ht

/-- The actual small opposite projection takes initial values after the two named reflectors
if each projected vertex is the completed presheaf of an original strict hypercover. -/
theorem projectedHypercoversAreFinal
    (J : GrothendieckTopology C)
    {X : C} (hX : IsTerminal X) {K : SSet.{u}}
    (projection : ((SSet.uliftFunctor.{u + 1, u}).obj K).op ⟶ (presheaves (nerve C)).op)
    (hprojection : ∀ k : ((SSet.uliftFunctor.{u + 1, u}).obj K).op _⦋0⦌,
      ∃ (P : Cᵒᵖ ⥤ SSet.{u}) (p : P ⟶ representableSSet X),
        IsHypercover J p ∧
          projection.app (op ⦋0⦌) k = opObjEquiv.symm (completedHypercoverPresheaf P))
    {a : presheaves (nerve C) ⟶ (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})}
    {L : (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) ⟶
      (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) : SSet.{u + 1})}
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})).ι)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) :
    ∀ k, IsInitial
      (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) : SSet.{u + 1}).op
      ((projection ≫ opFunctor.map (a ≫ L)).app (op ⦋0⦌) k) := by
  intro k
  obtain ⟨P, p, hp, hk⟩ := hprojection k
  change IsInitial _ ((opFunctor.map (a ≫ L)).app (op ⦋0⦌) (projection.app (op ⦋0⦌) k))
  rw [hk]
  change IsInitial _ (opObjEquiv.symm ((a ≫ L).app (op ⦋0⦌) (completedHypercoverPresheaf P)))
  exact (isFinal_iff_isInitial_op _).1 (isFinal_completedHypercoverPresheaf J hX hp ha hL haLex hLLex)

section RepresentableSlice

variable {X : C} {P : Cᵒᵖ ⥤ SSet.{u}}

/-- On the slice site, the terminal representable maps to the restriction of `yX`
by the structural arrows of the objects over `X`. -/
def representableSliceSection (X : C) :
    representableSSet (Over.mk (𝟙 X)) ⟶ (Over.forget X).op ⋙ representableSSet X :=
  Functor.whiskerRight
    (yonedaEquiv.symm (𝟙 X) : yoneda.obj (Over.mk (𝟙 X)) ⟶ (Over.forget X).op ⋙ yoneda.obj X)
    (Functor.const SimplexCategoryᵒᵖ)

/-- In every degree, the section remembers the given arrow `T ⟶ X`. -/
theorem representableSliceSection_app (T : Over X) (n : SimplexCategoryᵒᵖ)
    (f : T ⟶ Over.mk (𝟙 X)) :
    ((representableSliceSection X).app (op T)).app n f = T.hom := by
  change f.left ≫ 𝟙 X = T.hom
  exact Over.w f

/-- The original augmentation over `X` pulled back to the terminal representable of `C/X`. -/
def representableSliceAugmentation (p : P ⟶ representableSSet X) :
    pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X) ⟶
      representableSSet (Over.mk (𝟙 X)) :=
  pullback.snd _ _

/-- The comparison square of the original augmentation and its passage to the slice site. -/
theorem isPullback_representableSliceAugmentation (p : P ⟶ representableSSet X) :
    IsPullback (pullback.fst _ _) (representableSliceAugmentation p)
      (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X) :=
  IsPullback.of_hasPullback _ _

private theorem strictLocalAcyclic_whiskerOver (J : GrothendieckTopology C)
    {Q : Cᵒᵖ ⥤ SSet.{u}} {f : P ⟶ Q} (hf : StrictLocalAcyclic J f) :
    StrictLocalAcyclic (J.over X) (Functor.whiskerLeft (Over.forget X).op f) := by
  intro n
  rw [locallyLift_iff_exists]
  intro T a b w
  obtain ⟨S, hS, lifts⟩ := (locallyLift_iff_exists J _ f).1 (hf n) T.left a b w
  exact ⟨(Sieve.overEquiv T).symm S, J.overEquiv_symm_mem_over T S hS,
    fun _ g hg ↦ lifts g.left ((Sieve.overEquiv_symm_iff S g).1 hg)⟩

/-- The chosen slice augmentation inherits the original strict local boundary lifts. -/
theorem strictLocalAcyclic_representableSliceAugmentation (J : GrothendieckTopology C)
    {p : P ⟶ representableSSet X} (hp : StrictLocalAcyclic J p) :
    StrictLocalAcyclic (J.over X) (representableSliceAugmentation p) :=
  (strictLocalAcyclic_whiskerOver J hp).of_isPullback fun T ↦
    ((evaluation _ _).obj T).map_isPullback (isPullback_representableSliceAugmentation p)

variable {Y : C}

/-- The original augmentation pulled back along the map `yY ⟶ yX` induced by `f`. -/
def representableBaseChangeAugmentation (f : Y ⟶ X) (p : P ⟶ representableSSet X) :
    pullback p (Functor.whiskerRight (yoneda.map f) (Functor.const SimplexCategoryᵒᵖ)) ⟶
      representableSSet Y :=
  pullback.snd _ _

/-- Base change along `yY ⟶ yX` retains the strict local lifts on the original site. -/
theorem strictLocalAcyclic_representableBaseChangeAugmentation (J : GrothendieckTopology C)
    (f : Y ⟶ X) {p : P ⟶ representableSSet X} (hp : StrictLocalAcyclic J p) :
    StrictLocalAcyclic J (representableBaseChangeAugmentation f p) :=
  hp.of_isPullback fun T ↦ ((evaluation _ _).obj T).map_isPullback (IsPullback.of_hasPullback _ _)

/-- The terminal representable of `C/Y` identifies with the restriction of the terminal
representable of `C/X` along postcomposition with `f`. -/
def representableSliceRestrictionTargetIso (f : Y ⟶ X) :
    representableSSet (Over.mk (𝟙 Y)) ≅ (Over.map f).op ⋙ representableSSet (Over.mk (𝟙 X)) :=
  ((Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ)).mapIso
    (NatIso.ofComponents (F := yoneda.obj (Over.mk (𝟙 Y)))
      (G := (Over.map f).op ⋙ yoneda.obj (Over.mk (𝟙 X))) (fun T ↦ Equiv.toIso
      { toFun := fun _ ↦ Over.mkIdTerminal.from ((Over.map f).obj T.unop)
        invFun := fun _ ↦ Over.mkIdTerminal.from T.unop
        left_inv := fun _ ↦ Over.mkIdTerminal.hom_ext _ _
        right_inv := fun _ ↦ Over.mkIdTerminal.hom_ext _ _ })
      (by intro T U g; exact ConcreteCategory.ext_apply fun _ ↦ Over.mkIdTerminal.hom_ext _ _))

private theorem representableSliceRestriction_section (f : Y ⟶ X) :
    (representableSliceRestrictionTargetIso f).hom ≫
        Functor.whiskerLeft (Over.map f).op (representableSliceSection X) =
      representableSliceSection Y ≫ Functor.whiskerLeft (Over.forget Y).op
        (Functor.whiskerRight (yoneda.map f) (Functor.const SimplexCategoryᵒᵖ)) := by
  apply NatTrans.ext
  funext T
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.ext_apply
  intro t
  change ((representableSliceSection X).app (op ((Over.map f).obj T.unop))).app n
      (Over.mkIdTerminal.from ((Over.map f).obj T.unop)) =
    ((representableSliceSection Y).app (op T.unop)).app n t ≫ f
  rw [representableSliceSection_app, representableSliceSection_app]
  rfl

private theorem isPullback_representableSliceBaseChange (f : Y ⟶ X)
    (p : P ⟶ representableSSet X) :
    IsPullback
      (pullback.fst _ _ ≫ Functor.whiskerLeft (Over.forget Y).op (pullback.fst p _))
      (representableSliceAugmentation (representableBaseChangeAugmentation f p))
      (Functor.whiskerLeft (Over.forget Y).op p)
      ((representableSliceRestrictionTargetIso f).hom ≫
        Functor.whiskerLeft (Over.map f).op (representableSliceSection X)) := by
  rw [representableSliceRestriction_section]
  exact (isPullback_representableSliceAugmentation (representableBaseChangeAugmentation f p)).paste_horiz
    (((Functor.whiskeringLeft _ _ _).obj (Over.forget Y).op).map_isPullback
      (IsPullback.of_hasPullback p _))

private theorem isPullback_representableSliceRestriction (f : Y ⟶ X)
    (p : P ⟶ representableSSet X) :
    IsPullback (Functor.whiskerLeft (Over.map f).op (pullback.fst _ _))
      (Functor.whiskerLeft (Over.map f).op (representableSliceAugmentation p) ≫
        (representableSliceRestrictionTargetIso f).inv)
      (Functor.whiskerLeft (Over.forget Y).op p)
      ((representableSliceRestrictionTargetIso f).hom ≫
        Functor.whiskerLeft (Over.map f).op (representableSliceSection X)) := by
  have h := ((Functor.whiskeringLeft _ _ _).obj (Over.map f).op).map_isPullback
    (isPullback_representableSliceAugmentation p)
  exact h.of_iso (Iso.refl _) (Iso.refl _) (representableSliceRestrictionTargetIso f).symm
    (Iso.refl _) (by simp) (by simp) (by simp; rfl) (by simp)

/-- Passing first to `yY` and then to the slice gives the source of the restricted
augmentation. This is the canonical comparison of the two pullbacks. -/
def representableSliceRestrictionIso (f : Y ⟶ X) (p : P ⟶ representableSSet X) :
    pullback (Functor.whiskerLeft (Over.forget Y).op (representableBaseChangeAugmentation f p))
      (representableSliceSection Y) ≅
    (Over.map f).op ⋙ pullback (Functor.whiskerLeft (Over.forget X).op p)
      (representableSliceSection X) :=
  (isPullback_representableSliceBaseChange f p).isoIsPullback _ _
    (isPullback_representableSliceRestriction f p)

/-- The comparison preserves the projection to the original presheaf on `C/Y`. -/
theorem representableSliceRestrictionIso_hom_fst (f : Y ⟶ X) (p : P ⟶ representableSSet X) :
    (representableSliceRestrictionIso f p).hom ≫
        Functor.whiskerLeft (Over.map f).op (pullback.fst _ _) =
      pullback.fst _ _ ≫ Functor.whiskerLeft (Over.forget Y).op (pullback.fst p _) :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The comparison commutes with the actual augmentations on `C/Y`. -/
theorem representableSliceRestrictionIso_hom_snd (f : Y ⟶ X) (p : P ⟶ representableSSet X) :
    (representableSliceRestrictionIso f p).hom ≫
        Functor.whiskerLeft (Over.map f).op (representableSliceAugmentation p) =
      representableSliceAugmentation (representableBaseChangeAugmentation f p) ≫
        (representableSliceRestrictionTargetIso f).hom := by
  rw [← cancel_mono (representableSliceRestrictionTargetIso f).inv, Category.assoc,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- The two completed endpoints of the strict base-change comparison commute with the
actual augmentation in the homotopy category of coherent lower-slice presheaves. -/
theorem completedRepresentableSliceRestriction_augmentation (f : Y ⟶ X)
    (p : P ⟶ representableSSet X) :
    ((completedPresheafFunctor (C := Over Y)).mapIso (representableSliceRestrictionIso f p)).hom ≫
        (completedPresheafFunctor (C := Over Y)).map
          (Functor.whiskerLeft (Over.map f).op (representableSliceAugmentation p)) =
      homMk (completedHypercoverAugmentation
          (representableSliceAugmentation (representableBaseChangeAugmentation f p))) ≫
        ((completedPresheafFunctor (C := Over Y)).mapIso (representableSliceRestrictionTargetIso f)).hom := by
  let T := completedPresheafFunctor (C := Over Y)
  change T.map _ ≫ T.map _ = T.map _ ≫ T.map _
  rw [← T.map_comp, ← T.map_comp, representableSliceRestrictionIso_hom_snd]

/-- The strict pullback square identifies the lower completed augmentation with the
public coherent restriction of the original completed augmentation. -/
theorem completedRepresentableSliceRestriction_coherent
    (f : Y ⟶ X) (p : P ⟶ representableSSet X) :
    let F := Over.map f
    let R := pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X)
    let ρ := presheaves.restrict (nerveMap F)
    let T := completedPresheafFunctor (C := Over Y)
    (T.mapIso (representableSliceRestrictionIso f p)).hom ≫
        homMk (((completedHypercoverAugmentation (representableSliceAugmentation p)).map ρ).ofEq
          (completedHypercoverPresheaf_restrict F R)
          (completedHypercoverPresheaf_restrict F (representableSSet (Over.mk (𝟙 X))))) =
      homMk (completedHypercoverAugmentation
          (representableSliceAugmentation (representableBaseChangeAugmentation f p))) ≫
        (T.mapIso (representableSliceRestrictionTargetIso f)).hom := by
  dsimp only
  have h := completedPresheafEdge_restrict (Over.map f) (representableSliceAugmentation p)
  change _ ≫ homMk (((completedPresheafEdge (representableSliceAugmentation p)).map _).ofEq _ _) = _
  rw [h]
  exact completedRepresentableSliceRestriction_augmentation f p

private def completedRestrictionIso {D : Type u} [SmallCategory D] (g : D ⥤ C)
    (R : Cᵒᵖ ⥤ SSet.{u}) :
    HomotopyCategory.mk (completedHypercoverPresheaf (g.op ⋙ R)) ≅
      HomotopyCategory.mk ((presheaves.restrict (nerveMap g)).app (op ⦋0⦌)
        (completedHypercoverPresheaf R)) := by
  let h := completedHypercoverPresheaf_restrict g R
  let t := congrArg (@HomotopyCategory.mk (presheaves (nerve D))) h
  exact (eqToIso t).symm

set_option maxHeartbeats 200000 in
/-- The source comparison from the actual completed lower pullback to the
restriction of the completed upper pullback. -/
def completedRepresentableSliceRestrictionSourceIso (f : Y ⟶ X) (p : P ⟶ representableSSet X) :
    let pY := representableBaseChangeAugmentation f p
    let R := pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X)
    let RY := pullback (Functor.whiskerLeft (Over.forget Y).op pY) (representableSliceSection Y)
    let ρ := presheaves.restrict (nerveMap (Over.map f))
    HomotopyCategory.mk (completedHypercoverPresheaf RY) ≅
      HomotopyCategory.mk (ρ.app (op ⦋0⦌) (completedHypercoverPresheaf R)) := by
  let R := pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X)
  let RY := pullback (Functor.whiskerLeft (Over.forget Y).op (representableBaseChangeAugmentation f p))
    (representableSliceSection Y)
  let g : Over Y ⥤ Over X := Over.map f
  let H := completedPresheafFunctor (C := Over Y)
  let k := H.mapIso (representableSliceRestrictionIso f p)
  let l := completedRestrictionIso g R
  change HomotopyCategory.mk (completedHypercoverPresheaf RY) ≅
    HomotopyCategory.mk ((presheaves.restrict (nerveMap g)).app (op ⦋0⦌) (completedHypercoverPresheaf R))
  refine Iso.trans (Y := HomotopyCategory.mk (completedHypercoverPresheaf (g.op ⋙ R))) ?_ ?_
  · exact k
  · exact l

set_option maxHeartbeats 200000 in
/-- The target comparison from the completed lower terminal representable to
the restriction of the completed upper terminal representable. -/
def completedRepresentableSliceRestrictionTargetIso (f : Y ⟶ X) :
    let ρ := presheaves.restrict (nerveMap (Over.map f))
    HomotopyCategory.mk (completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 Y)))) ≅
      HomotopyCategory.mk (ρ.app (op ⦋0⦌)
        (completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 X))))) := by
  let B := representableSSet (Over.mk (𝟙 X))
  let BY := representableSSet (Over.mk (𝟙 Y))
  let g : Over Y ⥤ Over X := Over.map f
  let H := completedPresheafFunctor (C := Over Y)
  let k := H.mapIso (representableSliceRestrictionTargetIso f)
  let l := completedRestrictionIso g B
  change HomotopyCategory.mk (completedHypercoverPresheaf BY) ≅
    HomotopyCategory.mk ((presheaves.restrict (nerveMap g)).app (op ⦋0⦌) (completedHypercoverPresheaf B))
  refine Iso.trans (Y := HomotopyCategory.mk (completedHypercoverPresheaf (g.op ⋙ B))) ?_ ?_
  · exact k
  · exact l

private theorem transportCompletedSquare {D : SSet.{u}} {x y x' y' a b : D _⦋0⦌}
    (e : Edge x y) (hx : x = x') (hy : y = y') (d : Edge a b)
    (j : HomotopyCategory.mk a ⟶ HomotopyCategory.mk x')
    (k : HomotopyCategory.mk b ⟶ HomotopyCategory.mk y')
    (h : j ≫ homMk (e.ofEq hx hy) = homMk d ≫ k) :
    (j ≫ eqToHom (congrArg (@HomotopyCategory.mk D) hx.symm)) ≫ homMk e =
      homMk d ≫ k ≫ eqToHom (congrArg (@HomotopyCategory.mk D) hy.symm) := by
  subst x' y'
  simp only [eqToHom_refl, Category.comp_id]
  exact h

set_option maxHeartbeats 700000 in
private theorem completedRepresentableSliceRestrictionIso_naturality (f : Y ⟶ X)
    (p : P ⟶ representableSSet X) :
    let ρ := presheaves.restrict (nerveMap (Over.map f))
    (completedRepresentableSliceRestrictionSourceIso f p).hom ≫
        homMk ((completedHypercoverAugmentation (representableSliceAugmentation p)).map ρ) =
      homMk (completedHypercoverAugmentation
        (representableSliceAugmentation (representableBaseChangeAugmentation f p))) ≫
        (completedRepresentableSliceRestrictionTargetIso f).hom := by
  dsimp only
  let ρ := presheaves.restrict (nerveMap (Over.map f))
  let e := (completedHypercoverAugmentation (representableSliceAugmentation p)).map ρ
  let R : (Over X)ᵒᵖ ⥤ SSet.{u} :=
    pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X)
  let B : (Over X)ᵒᵖ ⥤ SSet.{u} := representableSSet (Over.mk (𝟙 X))
  let g : Over Y ⥤ Over X := Over.map f
  let hU := completedHypercoverPresheaf_restrict g R
  let hB := completedHypercoverPresheaf_restrict g B
  let T := completedPresheafFunctor (C := Over Y)
  exact transportCompletedSquare e hU hB
    (completedHypercoverAugmentation
      (representableSliceAugmentation (representableBaseChangeAugmentation f p)))
    (T.mapIso (representableSliceRestrictionIso f p)).hom
    (T.mapIso (representableSliceRestrictionTargetIso f)).hom
    (completedRepresentableSliceRestriction_coherent f p)

/-- The actual restricted augmentation has strict local lifts for the slice topology `J.over Y`. -/
theorem strictLocalAcyclic_restrictRepresentableSliceAugmentation (J : GrothendieckTopology C)
    (f : Y ⟶ X) {p : P ⟶ representableSSet X} (hp : StrictLocalAcyclic J p) :
    StrictLocalAcyclic (J.over Y) (Functor.whiskerLeft (Over.map f).op
      (representableSliceAugmentation p)) := by
  have h := strictLocalAcyclic_representableSliceAugmentation J
    (strictLocalAcyclic_representableBaseChangeAugmentation J f hp)
  have hs : IsPullback (representableSliceRestrictionIso f p).inv
      (Functor.whiskerLeft (Over.map f).op (representableSliceAugmentation p))
      (representableSliceAugmentation (representableBaseChangeAugmentation f p))
      (representableSliceRestrictionTargetIso f).inv :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Iso.inv_comp_eq, ← Category.assoc, representableSliceRestrictionIso_hom_snd,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  exact h.of_isPullback (fE := (representableSliceRestrictionIso f p).inv)
    (q := (representableSliceRestrictionTargetIso f).inv)
    fun T ↦ ((evaluation _ _).obj T).map_isPullback hs

variable {Q : Cᵒᵖ ⥤ SSet.{u}}

/-- A refinement over `yX` induces the actual map of the chosen slice augmentations. -/
def representableSliceAugmentationMap {p : P ⟶ representableSSet X}
    {q : Q ⟶ representableSSet X} (r : P ⟶ Q) (hr : r ≫ q = p) :
    pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X) ⟶
      pullback (Functor.whiskerLeft (Over.forget X).op q) (representableSliceSection X) :=
  pullback.map _ _ _ _ (Functor.whiskerLeft (Over.forget X).op r) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ← Functor.whiskerLeft_comp, hr]) (by simp)

@[reassoc (attr := simp)]
theorem representableSliceAugmentationMap_fst {p : P ⟶ representableSSet X}
    {q : Q ⟶ representableSSet X} (r : P ⟶ Q) (hr : r ≫ q = p) :
    representableSliceAugmentationMap r hr ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ Functor.whiskerLeft (Over.forget X).op r := by
  simp [representableSliceAugmentationMap]

@[reassoc (attr := simp)]
theorem representableSliceAugmentationMap_snd {p : P ⟶ representableSSet X}
    {q : Q ⟶ representableSSet X} (r : P ⟶ Q) (hr : r ≫ q = p) :
    representableSliceAugmentationMap r hr ≫ representableSliceAugmentation q =
      representableSliceAugmentation p := by
  simp [representableSliceAugmentationMap, representableSliceAugmentation]

/-- Pullback along `yY ⟶ yX` sends the original refinement to the induced refinement over `yY`. -/
def representableBaseChangeAugmentationMap (f : Y ⟶ X) {p : P ⟶ representableSSet X}
    {q : Q ⟶ representableSSet X} (r : P ⟶ Q) (hr : r ≫ q = p) :
    pullback p (Functor.whiskerRight (yoneda.map f) (Functor.const SimplexCategoryᵒᵖ)) ⟶
      pullback q (Functor.whiskerRight (yoneda.map f) (Functor.const SimplexCategoryᵒᵖ)) :=
  pullback.map _ _ _ _ r (𝟙 _) (𝟙 _) (by simpa using hr.symm) (by simp)

@[reassoc (attr := simp)]
theorem representableBaseChangeAugmentationMap_fst (f : Y ⟶ X)
    {p : P ⟶ representableSSet X} {q : Q ⟶ representableSSet X} (r : P ⟶ Q) (hr : r ≫ q = p) :
    representableBaseChangeAugmentationMap f r hr ≫ pullback.fst q _ = pullback.fst p _ ≫ r := by
  simp [representableBaseChangeAugmentationMap]

@[reassoc (attr := simp)]
theorem representableBaseChangeAugmentationMap_snd (f : Y ⟶ X)
    {p : P ⟶ representableSSet X} {q : Q ⟶ representableSSet X} (r : P ⟶ Q) (hr : r ≫ q = p) :
    representableBaseChangeAugmentationMap f r hr ≫ representableBaseChangeAugmentation f q =
      representableBaseChangeAugmentation f p := by
  simp [representableBaseChangeAugmentationMap, representableBaseChangeAugmentation]

/-- The comparison of the two slice augmentations is natural on the original refinement `r`. -/
theorem representableSliceRestrictionIso_naturality (f : Y ⟶ X)
    {p : P ⟶ representableSSet X} {q : Q ⟶ representableSSet X} (r : P ⟶ Q) (hr : r ≫ q = p) :
    representableSliceAugmentationMap (representableBaseChangeAugmentationMap f r hr)
        (representableBaseChangeAugmentationMap_snd f r hr) ≫
        (representableSliceRestrictionIso f q).hom =
      (representableSliceRestrictionIso f p).hom ≫
        Functor.whiskerLeft (Over.map f).op (representableSliceAugmentationMap r hr) := by
  apply (((Functor.whiskeringLeft _ _ _).obj (Over.map f).op).map_isPullback
    (isPullback_representableSliceAugmentation q)).hom_ext
  · change (_ ≫ _) ≫ Functor.whiskerLeft (Over.map f).op (pullback.fst _ _) =
      (_ ≫ _) ≫ Functor.whiskerLeft (Over.map f).op (pullback.fst _ _)
    simp only [Category.assoc, representableSliceRestrictionIso_hom_fst,
      ← Functor.whiskerLeft_comp, representableSliceAugmentationMap_fst_assoc,
      representableBaseChangeAugmentationMap_fst, representableSliceAugmentationMap_fst]
    simp only [Functor.whiskerLeft_comp, ← Category.assoc, representableSliceRestrictionIso_hom_fst]
    rfl
  · change (_ ≫ _) ≫ Functor.whiskerLeft (Over.map f).op (representableSliceAugmentation q) =
      (_ ≫ _) ≫ Functor.whiskerLeft (Over.map f).op (representableSliceAugmentation q)
    simp only [Category.assoc, representableSliceRestrictionIso_hom_snd,
      representableSliceAugmentationMap_snd_assoc, ← Functor.whiskerLeft_comp,
      representableSliceAugmentationMap_snd]

variable {Z : C}

local notation "yMap(" f ")" =>
  Functor.whiskerRight (yoneda.map f) (Functor.const SimplexCategoryᵒᵖ)

private theorem isPullback_representableBaseChangeComp (g : Z ⟶ Y) (f : Y ⟶ X)
    (p : P ⟶ representableSSet X) :
    IsPullback (pullback.fst (representableBaseChangeAugmentation f p) (yMap(g)) ≫
        pullback.fst p (yMap(f)))
      (representableBaseChangeAugmentation g (representableBaseChangeAugmentation f p))
      p (yMap(g ≫ f)) := by
  rw [yoneda.map_comp, Functor.whiskerRight_comp]
  exact (IsPullback.of_hasPullback (representableBaseChangeAugmentation f p) (yMap(g))).paste_horiz
    (IsPullback.of_hasPullback p (yMap(f)))

/-- The iterated pullback along `yZ ⟶ yY ⟶ yX` identifies with the pullback along the composite. -/
def representableBaseChangeAugmentationCompIso (g : Z ⟶ Y) (f : Y ⟶ X)
    (p : P ⟶ representableSSet X) :
    pullback (representableBaseChangeAugmentation f p) (yMap(g)) ≅ pullback p (yMap(g ≫ f)) :=
  (isPullback_representableBaseChangeComp g f p).isoPullback

@[reassoc (attr := simp)]
theorem representableBaseChangeAugmentationCompIso_hom_fst (g : Z ⟶ Y) (f : Y ⟶ X)
    (p : P ⟶ representableSSet X) :
    (representableBaseChangeAugmentationCompIso g f p).hom ≫ pullback.fst p (yMap(g ≫ f)) =
      pullback.fst (representableBaseChangeAugmentation f p) (yMap(g)) ≫ pullback.fst p (yMap(f)) :=
  (isPullback_representableBaseChangeComp g f p).isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem representableBaseChangeAugmentationCompIso_hom_snd (g : Z ⟶ Y) (f : Y ⟶ X)
    (p : P ⟶ representableSSet X) :
    (representableBaseChangeAugmentationCompIso g f p).hom ≫
        representableBaseChangeAugmentation (g ≫ f) p =
      representableBaseChangeAugmentation g (representableBaseChangeAugmentation f p) :=
  (isPullback_representableBaseChangeComp g f p).isoPullback_hom_snd

/-- Successive restriction agrees with restriction along the composite via `Over.mapComp`. -/
def representableSliceRestrictionCompIso (g : Z ⟶ Y) (f : Y ⟶ X)
    (D : (Over X)ᵒᵖ ⥤ SSet.{u}) :
    (Over.map g).op ⋙ ((Over.map f).op ⋙ D) ≅ (Over.map (g ≫ f)).op ⋙ D :=
  (Functor.associator (Over.map g).op (Over.map f).op D).symm ≪≫
    Functor.isoWhiskerRight
      ((Functor.opComp (Over.map g) (Over.map f)).symm ≪≫ NatIso.op (Over.mapComp g f)) D

private theorem representableSliceRestrictionCompIso_naturality (g : Z ⟶ Y) (f : Y ⟶ X)
    {D E : (Over X)ᵒᵖ ⥤ SSet.{u}} (k : D ⟶ E) :
    (representableSliceRestrictionCompIso g f D).hom ≫ Functor.whiskerLeft (Over.map (g ≫ f)).op k =
      Functor.whiskerLeft (Over.map g).op (Functor.whiskerLeft (Over.map f).op k) ≫
        (representableSliceRestrictionCompIso g f E).hom := by
  apply NatTrans.ext
  funext T
  simp [representableSliceRestrictionCompIso, Functor.opComp]

private theorem representableSliceRestrictionCompIso_hom_forget (g : Z ⟶ Y) (f : Y ⟶ X)
    (P : Cᵒᵖ ⥤ SSet.{u}) :
    (representableSliceRestrictionCompIso g f ((Over.forget X).op ⋙ P)).hom =
      (𝟙 ((Over.forget Z).op ⋙ P)) := by
  apply NatTrans.ext
  funext T
  simp [representableSliceRestrictionCompIso, Functor.opComp]

private theorem representableSliceRestrictionTargetIso_comp (g : Z ⟶ Y) (f : Y ⟶ X) :
    (representableSliceRestrictionTargetIso (g ≫ f)).hom =
      (representableSliceRestrictionTargetIso g).hom ≫
        Functor.whiskerLeft (Over.map g).op (representableSliceRestrictionTargetIso f).hom ≫
        (representableSliceRestrictionCompIso g f (representableSSet (Over.mk (𝟙 X)))).hom := by
  apply NatTrans.ext
  funext T
  apply NatTrans.ext
  funext n
  exact ConcreteCategory.ext_apply fun _ ↦ Over.mkIdTerminal.hom_ext _ _

/-- The original slice augmentation comparison commutes with successive actual restriction. -/
theorem representableSliceRestrictionIso_comp (g : Z ⟶ Y) (f : Y ⟶ X)
    (p : P ⟶ representableSSet X) :
    representableSliceAugmentationMap (representableBaseChangeAugmentationCompIso g f p).hom
        (representableBaseChangeAugmentationCompIso_hom_snd g f p) ≫
        (representableSliceRestrictionIso (g ≫ f) p).hom =
      (representableSliceRestrictionIso g (representableBaseChangeAugmentation f p)).hom ≫
        Functor.whiskerLeft (Over.map g).op (representableSliceRestrictionIso f p).hom ≫
        (representableSliceRestrictionCompIso g f
          (pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X))).hom := by
  apply (((Functor.whiskeringLeft _ _ _).obj (Over.map (g ≫ f)).op).map_isPullback
    (isPullback_representableSliceAugmentation p)).hom_ext
  · change (_ ≫ _) ≫ Functor.whiskerLeft (Over.map (g ≫ f)).op (pullback.fst _ _) =
      (_ ≫ _ ≫ _) ≫ Functor.whiskerLeft (Over.map (g ≫ f)).op (pullback.fst _ _)
    simp only [Category.assoc, representableSliceRestrictionIso_hom_fst,
      representableSliceAugmentationMap_fst_assoc, representableSliceRestrictionCompIso_naturality,
      representableSliceRestrictionCompIso_hom_forget]
    let π := Functor.whiskerLeft (Over.map g).op (Functor.whiskerLeft (Over.map f).op
      (pullback.fst (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X)))
    change _ = _ ≫ _ ≫ (π ≫ 𝟙 _)
    rw [Category.comp_id π]
    dsimp only [π]
    rw [← Functor.whiskerLeft_comp (Over.forget Z).op,
      representableBaseChangeAugmentationCompIso_hom_fst, ← Functor.whiskerLeft_comp (Over.map g).op,
      representableSliceRestrictionIso_hom_fst, Functor.whiskerLeft_comp (Over.map g).op,
      ← Category.assoc, representableSliceRestrictionIso_hom_fst,
      Functor.whiskerLeft_comp (Over.forget Z).op, Category.assoc]
    rfl
  · change (_ ≫ _) ≫ Functor.whiskerLeft (Over.map (g ≫ f)).op (representableSliceAugmentation p) =
      (_ ≫ _ ≫ _) ≫ Functor.whiskerLeft (Over.map (g ≫ f)).op (representableSliceAugmentation p)
    simp only [Category.assoc, representableSliceRestrictionIso_hom_snd,
      representableSliceAugmentationMap_snd_assoc, representableSliceRestrictionCompIso_naturality]
    rw [← Functor.whiskerLeft_comp_assoc, representableSliceRestrictionIso_hom_snd,
      Functor.whiskerLeft_comp, representableSliceRestrictionTargetIso_comp]
    simp only [Category.assoc, reassoc_of% representableSliceRestrictionIso_hom_snd]

local notation "Shv" K => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology K))
local notation "Hyp" K => SSet.Subcomplex.toSSet (hypercompletion (Shv K))

/-- For an ordinary hypercover of any object `X`, its actual augmentation on `C/X` becomes
an equivalence between final objects under the specified slice-site reflectors. -/
theorem reflected_representableSliceAugmentation (J : GrothendieckTopology C)
    {p : P ⟶ representableSSet X} (hp : IsHypercover J p)
    {a : presheaves (nerve (Over X)) ⟶ Shv (J.over X)}
    {L : (Shv (J.over X)) ⟶ (Hyp (J.over X))}
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology (J.over X))).ι)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Shv (J.over X))).ι)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) :
    let R := pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X)
    IsFinal (Hyp (J.over X)) ((a ≫ L).app (op ⦋0⦌) (completedHypercoverPresheaf R)) ∧
      IsFinal (Hyp (J.over X)) ((a ≫ L).app (op ⦋0⦌)
        (completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 X))))) ∧
      IsIso (homMk ((completedHypercoverAugmentation (representableSliceAugmentation p)).map
        (a ≫ L))) := by
  let : (Shv (J.over X)).Quasicategory := fullSubcategory_quasicategory _
  let : (Hyp (J.over X)).Quasicategory := fullSubcategory_quasicategory _
  have hp' := (strictLocalAcyclic_representableSliceAugmentation J hp.1).isLocalEquivalence
  obtain ⟨hs, ht⟩ := isFinal_completedHypercoverPresheaf' (J.over X) Over.mkIdTerminal hp'
    ha hL haLex hLLex
  exact ⟨hs, ht, isIso_of_final_endpoints _ hs ht⟩

/-- The named reflectors on the lower slice invert the original base-changed
augmentation. Its strict local lifts suffice for this conclusion. -/
theorem isIso_reflected_representableBaseChangeAugmentation (J : GrothendieckTopology C)
    {Y : C} (f : Y ⟶ X) {p : P ⟶ representableSSet X} (hp : IsHypercover J p)
    {a : presheaves (nerve (Over Y)) ⟶ (Shv (J.over Y))}
    {L : (Shv (J.over Y)) ⟶ (Hyp (J.over Y))}
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology (J.over Y))).ι)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Shv (J.over Y))).ι)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) :
    IsIso (homMk ((completedHypercoverAugmentation
      (representableSliceAugmentation (representableBaseChangeAugmentation f p))).map (a ≫ L))) := by
  let : (Shv (J.over Y)).Quasicategory := fullSubcategory_quasicategory _
  let : (Hyp (J.over Y)).Quasicategory := fullSubcategory_quasicategory _
  have hq := strictLocalAcyclic_representableSliceAugmentation J
    (strictLocalAcyclic_representableBaseChangeAugmentation J f hp.1)
  obtain ⟨hs, ht⟩ := isFinal_completedHypercoverPresheaf' (J.over Y) Over.mkIdTerminal
    hq.isLocalEquivalence ha hL haLex hLLex
  exact isIso_of_final_endpoints _ hs ht

end RepresentableSlice

section RepresentableSliceMapping

local notation "Shv" K => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology K))
local notation "Hyp" K => SSet.Subcomplex.toSSet (hypercompletion (Shv K))
local notation "H" => SimplicialGeometricHomotopyCategory
local notation "vertex" => SimplicialMap.homotopyEnrichmentVertex

/-- The stage map in Hoyois (5.2) on the actual slice site, in the homotopy category of
spaces. Restricting it along the reflected augmentation gives the action of the
composite reflector on mapping spaces.
Taking its adjoint and restricting along the original augmentation reads back as
postcomposition with the unit at the coefficient. The target is a mapping space out
of the reflected terminal representable, which the slice finality theorem makes final. -/
theorem existsUnique_representableSliceMappingTest (J : GrothendieckTopology C)
    {X : C} {P : Cᵒᵖ ⥤ SSet.{u}} {p : P ⟶ representableSSet X} (hp : IsHypercover J p)
    {a : presheaves (nerve (Over X)) ⟶ Shv (J.over X)}
    {L : (Shv (J.over X)) ⟶ (Hyp (J.over X))}
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology (J.over X))).ι)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Shv (J.over X))).ι)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L)
    (η : AdjunctionUnitTransformation (a ≫ L)
      ((hypercompletion (Shv (J.over X))).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology (J.over X))).ι))
    (hη : η.IsUnit) (K : (presheaves (nerve (Over X))) _⦋0⦌) :
    let F := a ≫ L
    let U := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X))
    let B := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 X)))
    let z := F.app (op ⦋0⦌) K
    let e := completedHypercoverAugmentation (representableSliceAugmentation p)
    let restrict := homotopyHomPrecompose (homotopyEnrichmentEdge (e.map F)) (vertex _ z)
    IsIso restrict ∧ IsIso (η.geometricHomMap B z) ∧
    ∃! comparison : (vertex _ U ⟶[H] vertex _ K) ⟶
        (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ z),
      comparison ≫ restrict = homotopyHomMap F (x := U) (y := K) rfl rfl ∧
      comparison ≫ η.geometricHomMap B z ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e) (vertex _ ((
          (hypercompletion (Shv (J.over X))).ι ≫
          (SiteSheaves.sheavesOnSite (nerveTopology (J.over X))).ι).app (op ⦋0⦌) z)) =
        homotopyHomPostcompose (vertex _ U) (homotopyEnrichmentEdge (η.component K)) := by
  dsimp only
  let : (Shv (J.over X)).Quasicategory := fullSubcategory_quasicategory _
  let : (Hyp (J.over X)).Quasicategory := fullSubcategory_quasicategory _
  let F := a ≫ L
  let e := completedHypercoverAugmentation (representableSliceAugmentation p)
  let z := F.app (op ⦋0⦌) K
  have he := (reflected_representableSliceAugmentation J hp ha hL haLex hLLex).2.2
  let : IsIso (eEdge (e.map F)) := (isIso_eEdge_iff _).2 he
  let restrict := eHomWhiskerRight H (eEdge (e.map F)) (eVertex _ z)
  let : IsIso restrict := isIso_preHom _ _
  refine ⟨inferInstanceAs (IsIso restrict), η.isIso_geometricHomMap hη _ z, ?_⟩
  let reflect := homotopyHomMap F (x := completedHypercoverPresheaf
    (pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X)))
    (y := K) rfl rfl
  have hfactor : (reflect ≫ inv restrict) ≫ restrict = reflect := by simp
  refine ⟨reflect ≫ inv restrict, ⟨hfactor, ?_⟩, ?_⟩
  · change (reflect ≫ inv restrict) ≫ η.geometricHomMap _ z ≫
      eHomWhiskerRight H (eEdge e) (eVertex _ _) = _
    rw [← SmallSetLocality.unitHom_precomp η e z, ← Category.assoc, hfactor]
    exact (postHom_component η _ K).symm
  · intro comparison h
    exact (cancel_mono restrict).1 (h.1.trans hfactor.symm)

end RepresentableSliceMapping

section RestrictionMapping

local notation "PSh" X => presheaves (nerve (Over X))
local notation "Shv" K => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology K))
local notation "Hyp" K => SSet.Subcomplex.toSSet (hypercompletion (Shv K))
local notation "incl" K => SSet.Subcomplex.ι (hypercompletion (Shv K)) ≫
  SSet.Subcomplex.ι (SiteSheaves.sheavesOnSite (nerveTopology K))
local notation "res" f => presheaves.restrict (nerveMap (Over.map f))
local notation "vertex" => SimplicialMap.homotopyEnrichmentVertex
local notation "H" => SimplicialGeometricHomotopyCategory

/-- Apply the lower named reflector to the restriction of the upper named unit.
This comparison has values in the actual lower hypercompletion. -/
def representableSliceReflectorUnitComparison (J : GrothendieckTopology C)
    {X Y : C} (f : Y ⟶ X)
    {aX : (PSh X) ⟶ (Shv (J.over X))} {LX : (Shv (J.over X)) ⟶ (Hyp (J.over X))}
    (aY : (PSh Y) ⟶ (Shv (J.over Y))) (LY : (Shv (J.over Y)) ⟶ (Hyp (J.over Y)))
    (η : AdjunctionUnitTransformation (aX ≫ LX) (incl (J.over X))) :
    SSet.Homotopy ((res f) ≫ aY ≫ LY) ((aX ≫ LX) ≫ (incl (J.over X)) ≫ (res f) ≫ aY ≫ LY) := by
  let G := (res f) ≫ aY ≫ LY
  refine simplicialHomotopyOfCylinder (η.h ≫ G) ?_ ?_
  · rw [← Category.assoc, η.h₀, Category.id_comp]
  · rw [← Category.assoc, η.h₁, Category.assoc]

private theorem representableSliceReflectorUnitComparison_component (J : GrothendieckTopology C)
    {X Y : C} (f : Y ⟶ X)
    {aX : (PSh X) ⟶ (Shv (J.over X))} {LX : (Shv (J.over X)) ⟶ (Hyp (J.over X))}
    (aY : (PSh Y) ⟶ (Shv (J.over Y))) (LY : (Shv (J.over Y)) ⟶ (Hyp (J.over Y)))
    (η : AdjunctionUnitTransformation (aX ≫ LX) (incl (J.over X))) (K : (PSh X) _⦋0⦌) :
    Edge.ofSimplicialObjectHomotopy
      (representableSliceReflectorUnitComparison J f aY LY η).toSimplicialObjectHomotopy K =
      (η.component K).map ((res f) ≫ aY ≫ LY) := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    AdjunctionUnitTransformation.component_yoneda]
  change vertexEvaluation K (η.h ≫ ((res f) ≫ aY ≫ LY)) = _
  exact vertexEvaluation_postcomp _ _ _

private theorem isIso_restricted_representableSliceReflectorUnit (J : GrothendieckTopology C)
    {X Y : C} (f : Y ⟶ X)
    {aX : (PSh X) ⟶ (Shv (J.over X))} {LX : (Shv (J.over X)) ⟶ (Hyp (J.over X))}
    {aY : (PSh Y) ⟶ (Shv (J.over Y))} {LY : (Shv (J.over Y)) ⟶ (Hyp (J.over Y))}
    (haX : IsQuasicategoryLeftAdjoint aX (SiteSheaves.sheavesOnSite (nerveTopology (J.over X))).ι)
    (hLX : IsQuasicategoryLeftAdjoint LX (hypercompletion (Shv (J.over X))).ι)
    (haY : IsQuasicategoryLeftAdjoint aY (SiteSheaves.sheavesOnSite (nerveTopology (J.over Y))).ι)
    (hLY : IsQuasicategoryLeftAdjoint LY (hypercompletion (Shv (J.over Y))).ι)
    (η : AdjunctionUnitTransformation (aX ≫ LX) (incl (J.over X)))
    (hη : η.IsUnit) (K : (PSh X) _⦋0⦌) :
    IsIso (homMk ((η.component K).map ((res f) ≫ aY ≫ LY))) := by
  let JX := J.over X
  let JY := J.over Y
  let F := aX ≫ LX
  let i := incl JX
  let ρ := res f
  let G := ρ ≫ aY ≫ LY
  let : (Shv JX).Quasicategory := fullSubcategory_quasicategory _
  let : (Hyp JX).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨M, hMcof, hMw, _, _, _⟩ := exists_localModelStructure JX
  obtain ⟨I, hIcof, hIw⟩ := exists_injectiveModel_presheaves (Over X)
  let χ := injectivePresheafComparison (Over X) I hIcof hIw
  let : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory _ I hIcof hIw
  have : (mapHomotopyCategory χ).EssSurj := ((SimplicialMap.isGeometricEquivalence_iff χ).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences χ
      (injectivePresheafComparison_categoricalEquivalence _ I hIcof hIw))).2
  obtain ⟨v, ⟨vIso⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory χ)
    (HomotopyCategory.mk K)
  induction v using HomotopyCategory.rec with
  | mk v =>
    let P := vertexPresheaf I v
    let hP : BifibrantFor I P := (ForgetEnrichment.to SSet.{u} (simplicialNerveVertexEquiv _ v)).property
    have hv : strictBifibrantVertex I P hP = v := by
      unfold strictBifibrantVertex
      exact Equiv.symm_apply_apply _ _
    let d := letI := M
      factorizationData (trivialCofibrations ((Over X)ᵒᵖ ⥤ SSet.{u})) (fibrations _) (terminal.from P)
    let hQ : BifibrantFor M d.Z := by
      let := M
      refine ⟨isCofibrant_injective M hMcof d.Z, ?_⟩
      rw [isFibrant_iff, Subsingleton.elim (terminal.from d.Z) d.p, fibration_iff]
      exact d.hp
    let hQI := bifibrantFor_injective_of_local JX M I hMcof hMw hIcof hIw hQ
    let kP := pointwise_kanComplex_of_bifibrantFor I hIcof hIw hP
    let kQ := pointwise_kanComplex_of_bifibrantFor I hIcof hIw hQI
    have hd : IsLocalEquivalence JX d.i :=
      show localEquivalences JX d.i from hMw ▸ d.hi.2
    let e := (strictBifibrantEdge I hP hQI d.i).map χ
    have he : e.edge = (pointwiseKanPresheafEdge kP kQ d.i).edge := by
      change SSet.yonedaEquiv (strictBifibrantArrow I hP hQI d.i ≫ χ) = _
      rw [injectiveArrow_eq_pointwiseKanPresheafEdge I hIcof hIw]
      exact Equiv.apply_symm_apply _ _
    have hF : IsIso (homMk (e.map F)) :=
      isIso_homMk_of_edge_eq ((pointwiseKanPresheafEdge kP kQ d.i).map F) _
        (congrArg (F.app (op ⦋1⦌)) he.symm)
        (isIso_reflected_pointwiseKanPresheafEdge JX haX hLX kP kQ d.i hd)
    have hr := pointwiseKanPresheafEdge_restrict (Over.map f) kP kQ d.i
    have hG : IsIso (homMk (e.map G)) := by
      let kPY := fun x ↦ kP ((Over.map f).op.obj x)
      let kQY := fun x ↦ kQ ((Over.map f).op.obj x)
      have h := isIso_reflected_pointwiseKanPresheafEdge JY haY hLY kPY kQY
        (Functor.whiskerLeft (Over.map f).op d.i) (isLocalEquivalence_over_map J f d.i hd)
      let : (Shv JY).Quasicategory := fullSubcategory_quasicategory _
      let : (Hyp JY).Quasicategory := fullSubcategory_quasicategory _
      exact isIso_homMk_of_edge_eq ((pointwiseKanPresheafEdge kPY kQY
        (Functor.whiskerLeft (Over.map f).op d.i)).map (aY ≫ LY)) _ (congrArg ((aY ≫ LY).app (op ⦋1⦌))
        (hr.symm.trans (congrArg (ρ.app (op ⦋1⦌)) he.symm))) h
    obtain ⟨Q, hQeq, _⟩ :=
      exists_categoricalEquivalence_hypercompletion_localModel_unconditional JX M I hMcof hMw hIcof hIw
    let inc := bifibrantNerveInclusion JX M I hMcof hMw hIcof hIw
    let w := strictBifibrantVertex M d.Z hQ
    let z := Q.app (op ⦋0⦌) w
    have hw : inc.app (op ⦋0⦌) w = strictBifibrantVertex I d.Z hQI := by
      apply (simplicialNerveVertexEquiv _).injective
      rfl
    have hz := vertex_comp_eq Q i inc χ hQeq w
    change i.app (op ⦋0⦌) z = χ.app (op ⦋0⦌) (inc.app (op ⦋0⦌) w) at hz
    rw [hw] at hz
    let u := vIso.inv ≫ eqToHom (congrArg (fun t ↦ HomotopyCategory.mk (χ.app (op ⦋0⦌) t)) hv.symm) ≫
      homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hz.symm)
    have heF : IsIso ((mapHomotopyCategory F).map (homMk e)) := hF
    have heG : IsIso ((mapHomotopyCategory G).map (homMk e)) := hG
    have huF : IsIso ((mapHomotopyCategory F).map u) := by
      dsimp only [u]
      simp only [Functor.map_comp]
      exact inferInstance
    have huG : IsIso ((mapHomotopyCategory G).map u) := by
      dsimp only [u]
      simp only [Functor.map_comp]
      exact inferInstance
    have hi : SimplicialMap.IsFullyFaithful i :=
      (isFullyFaithful_fullSubcategory_ι _).comp (isFullyFaithful_fullSubcategory_ι _)
    have hzIso : IsIso ((ordinaryUnit η).app (HomotopyCategory.mk (i.app (op ⦋0⦌) z))) :=
      isIso_unit_at hi η hη z
    have hs := congrArg (fun k ↦ (mapHomotopyCategory G).map k) ((ordinaryUnit η).naturality u)
    change (mapHomotopyCategory G).map
        (u ≫ (ordinaryUnit η).app (HomotopyCategory.mk (i.app (op ⦋0⦌) z))) =
      (mapHomotopyCategory G).map ((ordinaryUnit η).app (HomotopyCategory.mk K) ≫
        (mapHomotopyCategory i).map ((mapHomotopyCategory F).map u)) at hs
    simp only [Functor.map_comp] at hs
    change IsIso ((mapHomotopyCategory G).map ((ordinaryUnit η).app (HomotopyCategory.mk K)))
    exact (isIso_comp_right_iff _ _).1 (hs ▸ (inferInstance : IsIso
      ((mapHomotopyCategory G).map u ≫
        (mapHomotopyCategory G).map ((ordinaryUnit η).app (HomotopyCategory.mk (i.app (op ⦋0⦌) z))))))

/-- The lower named reflector inverts the restriction of the actual upper
sheafification–hypercompletion unit on each coefficient of the slice mapping test. -/
theorem isIso_representableSliceReflectorUnitComparison (J : GrothendieckTopology C)
    {X Y : C} (f : Y ⟶ X)
    {aX : (PSh X) ⟶ (Shv (J.over X))} {LX : (Shv (J.over X)) ⟶ (Hyp (J.over X))}
    {aY : (PSh Y) ⟶ (Shv (J.over Y))} {LY : (Shv (J.over Y)) ⟶ (Hyp (J.over Y))}
    (haX : IsQuasicategoryLeftAdjoint aX (SiteSheaves.sheavesOnSite (nerveTopology (J.over X))).ι)
    (hLX : IsQuasicategoryLeftAdjoint LX (hypercompletion (Shv (J.over X))).ι)
    (haY : IsQuasicategoryLeftAdjoint aY (SiteSheaves.sheavesOnSite (nerveTopology (J.over Y))).ι)
    (hLY : IsQuasicategoryLeftAdjoint LY (hypercompletion (Shv (J.over Y))).ι)
    (η : AdjunctionUnitTransformation (aX ≫ LX) (incl (J.over X)))
    (hη : η.IsUnit) (K : (PSh X) _⦋0⦌) :
    IsIso (homMk (Edge.ofSimplicialObjectHomotopy
      (representableSliceReflectorUnitComparison J f aY LY η).toSimplicialObjectHomotopy K)) := by
  rw [representableSliceReflectorUnitComparison_component]
  exact isIso_restricted_representableSliceReflectorUnit J f haX hLX haY hLY η hη K

/-- The upper stage map, after restriction and lower reflection, reads back against
the comparison induced by the upper coefficient unit. Both routes land in maps into
the lower reflection of the restricted upper hypersheaf coefficient. -/
theorem representableSliceMappingTest_restrict_readback (J : GrothendieckTopology C)
    {X Y : C} (f : Y ⟶ X) {P : Cᵒᵖ ⥤ SSet.{u}} (p : P ⟶ representableSSet X)
    {aX : (PSh X) ⟶ (Shv (J.over X))} {LX : (Shv (J.over X)) ⟶ (Hyp (J.over X))}
    (aY : (PSh Y) ⟶ (Shv (J.over Y))) (LY : (Shv (J.over Y)) ⟶ (Hyp (J.over Y)))
    (η : AdjunctionUnitTransformation (aX ≫ LX) (incl (J.over X))) (K : (PSh X) _⦋0⦌) :
    let F := aX ≫ LX
    let G := (res f) ≫ aY ≫ LY
    let T := (incl (J.over X)) ≫ G
    let β := (representableSliceReflectorUnitComparison J f aY LY η).toSimplicialObjectHomotopy
    let U := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X))
    let B := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 X)))
    let e := completedHypercoverAugmentation (representableSliceAugmentation p)
    let z := F.app (op ⦋0⦌) K
    ∀ m : (vertex _ U ⟶[H] vertex _ K) ⟶ (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ z),
      m ≫ homotopyHomPrecompose (homotopyEnrichmentEdge (e.map F)) (vertex _ z) =
        homotopyHomMap F (x := U) (y := K) rfl rfl →
      homotopyHomMap G (x := U) (y := K) rfl rfl ≫
        homotopyHomPostcompose (vertex _ (G.app (op ⦋0⦌) U))
          (homotopyEnrichmentEdge (Edge.ofSimplicialObjectHomotopy β K)) =
      m ≫ homotopyHomMap T (x := F.app (op ⦋0⦌) B) (y := z) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge ((e.map F).map T))
          (vertex _ (T.app (op ⦋0⦌) z)) ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (Edge.ofSimplicialObjectHomotopy β U))
          (vertex _ (T.app (op ⦋0⦌) z)) := by
  dsimp only
  intro m hm
  let F := aX ≫ LX
  let G := (res f) ≫ aY ≫ LY
  let T := (incl (J.over X)) ≫ G
  let U := completedHypercoverPresheaf
    (pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X))
  let e := completedHypercoverAugmentation (representableSliceAugmentation p)
  let β := representableSliceReflectorUnitComparison J f aY LY η
  have hnatural := mapHom_naturality β U K
  change _ = homotopyHomMap (F ≫ T) (x := U) (y := K) rfl rfl ≫ _ at hnatural
  have hcomp := homotopyHomMap_comp F T (F ≫ T) rfl
    (x := U) (y := K) rfl rfl rfl rfl rfl rfl
  have hpre := preHom_map T (e.map F) (F.app (op ⦋0⦌) K)
  have hfactor := congrArg (· ≫ homotopyHomMap T (x := F.app (op ⦋0⦌) U)
    (y := F.app (op ⦋0⦌) K) rfl rfl) hm.symm
  have hmap := hcomp.symm.trans
    (hfactor.trans ((Category.assoc _ _ _).trans (congrArg (m ≫ ·) hpre)))
  refine hnatural.trans ((congrArg (· ≫ _) hmap).trans ?_)
  exact (Category.assoc m _ _).trans (congrArg (m ≫ ·) (Category.assoc _ _ _))

local notation "pre" => eHomWhiskerRight H
local notation "post" => eHomWhiskerLeft H

set_option maxHeartbeats 1000000 in
/- Transport the two stage maps of the original Hoyois mapping test across the
completed pullback comparison and the named unit comparison. Both routes have
target the mapping space from the reflected lower base to the restricted and
reflected upper coefficient. -/
private theorem restrict_mate_post (J : GrothendieckTopology C)
    {X Y : C} (f : Y ⟶ X) {P : Cᵒᵖ ⥤ SSet.{u}} {p : P ⟶ representableSSet X}
    (hp : IsHypercover J p)
    {aX : (PSh X) ⟶ (Shv (J.over X))} {LX : (Shv (J.over X)) ⟶ (Hyp (J.over X))}
    {aY : (PSh Y) ⟶ (Shv (J.over Y))} {LY : (Shv (J.over Y)) ⟶ (Hyp (J.over Y))}
    (haY : IsQuasicategoryLeftAdjoint aY (SiteSheaves.sheavesOnSite (nerveTopology (J.over Y))).ι)
    (hLY : IsQuasicategoryLeftAdjoint LY (hypercompletion (Shv (J.over Y))).ι)
    (haYLex : IsLeftExact aY) (hLYLex : IsLeftExact LY)
    (η : AdjunctionUnitTransformation (aX ≫ LX) (incl (J.over X))) (K : (PSh X) _⦋0⦌) :
    let ρ := res f
    let F := aX ≫ LX
    let L := aY ≫ LY
    let G := ρ ≫ L
    let T := (incl (J.over X)) ≫ G
    let β := (representableSliceReflectorUnitComparison J f aY LY η).toSimplicialObjectHomotopy
    let pY := representableBaseChangeAugmentation f p
    let eX := completedHypercoverAugmentation (representableSliceAugmentation p)
    let eY := completedHypercoverAugmentation (representableSliceAugmentation pY)
    let U := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X))
    let UY := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget Y).op pY) (representableSliceSection Y))
    let B := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 X)))
    let BY := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 Y)))
    let KY := ρ.app (op ⦋0⦌) K
    let z := F.app (op ⦋0⦌) K
    let zY := L.app (op ⦋0⦌) KY
    let zT := T.app (op ⦋0⦌) z
    ∃ (jU : (PSh Y).Edge UY (ρ.app (op ⦋0⦌) U))
      (jB : (PSh Y).Edge BY (ρ.app (op ⦋0⦌) B)),
      homMk jU = (completedRepresentableSliceRestrictionSourceIso f p).hom ∧
      homMk jB = (completedRepresentableSliceRestrictionTargetIso f).hom ∧
      ∀ (mX : (vertex _ U ⟶[H] vertex _ K) ⟶ (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ z))
        (mY : (vertex _ UY ⟶[H] vertex _ KY) ⟶ (vertex _ (L.app (op ⦋0⦌) BY) ⟶[H] vertex _ zY)),
        mX ≫ pre (eEdge (eX.map F)) (eVertex _ z) = mapHom F U K →
        mY ≫ pre (eEdge (eY.map L)) (eVertex _ zY) = mapHom L UY KY →
        mapHom ρ U K ≫ pre (eEdge jU) (eVertex _ KY) ≫ mY ≫
            post (eVertex _ (L.app (op ⦋0⦌) BY)) (eEdge (Edge.ofSimplicialObjectHomotopy β K)) =
          mX ≫ mapHom T (F.app (op ⦋0⦌) B) z ≫
            pre (eEdge (Edge.ofSimplicialObjectHomotopy β B)) (eVertex _ zT) ≫
            pre (eEdge (jB.map L)) (eVertex _ zT) := by
  dsimp only
  let ρ := res f
  let F := aX ≫ LX
  let L := aY ≫ LY
  let G := ρ ≫ L
  let T := (incl (J.over X)) ≫ G
  let β := representableSliceReflectorUnitComparison J f aY LY η
  let pY := representableBaseChangeAugmentation f p
  let eX := completedHypercoverAugmentation (representableSliceAugmentation p)
  let eY := completedHypercoverAugmentation (representableSliceAugmentation pY)
  let U := completedHypercoverPresheaf
    (pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X))
  let UY := completedHypercoverPresheaf
    (pullback (Functor.whiskerLeft (Over.forget Y).op pY) (representableSliceSection Y))
  let B := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 X)))
  let BY := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 Y)))
  let KY := ρ.app (op ⦋0⦌) K
  let z := F.app (op ⦋0⦌) K
  let zY := L.app (op ⦋0⦌) KY
  let zT := T.app (op ⦋0⦌) z
  let βB : Edge (G.app (op ⦋0⦌) B) (T.app (op ⦋0⦌) (F.app (op ⦋0⦌) B)) :=
    Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy B
  let βU : Edge (G.app (op ⦋0⦌) U) (T.app (op ⦋0⦌) (F.app (op ⦋0⦌) U)) :=
    Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy U
  let βK : Edge zY zT := Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy K
  obtain ⟨u, hu⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (completedRepresentableSliceRestrictionSourceIso f p).hom
  obtain ⟨b, hb⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (completedRepresentableSliceRestrictionTargetIso f).hom
  let jU : (PSh Y).Edge UY (ρ.app (op ⦋0⦌) U) := u
  let jB : (PSh Y).Edge BY (ρ.app (op ⦋0⦌) B) := b
  have hjU : homMk jU = (completedRepresentableSliceRestrictionSourceIso f p).hom := hu
  have hjB : homMk jB = (completedRepresentableSliceRestrictionTargetIso f).hom := hb
  refine ⟨jU, jB, hjU, hjB, ?_⟩
  intro mX mY hmX hmY
  have hj := completedRepresentableSliceRestrictionIso_naturality f p
  rw [← hjU, ← hjB] at hj
  have hjL := congrArg (mapHomotopyCategory L).map hj
  simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at hjL
  have hβ := (HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy eX)).trans
    (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.ofSimplicialObjectHomotopy' β.toSimplicialObjectHomotopy eX)).symm
  change homMk (eX.map G) ≫ homMk βB = homMk βU ≫ homMk ((eX.map F).map T) at hβ
  have hbase : homMk (eY.map L) ≫ homMk (jB.map L) ≫ homMk βB =
      homMk (jU.map L) ≫ homMk βU ≫ homMk ((eX.map F).map T) := by
    change homMk (jU.map L) ≫ homMk (eX.map G) =
      homMk (eY.map L) ≫ homMk (jB.map L) at hjL
    calc
      _ = (homMk (eY.map L) ≫ homMk (jB.map L)) ≫ homMk βB := (Category.assoc _ _ _).symm
      _ = (homMk (jU.map L) ≫ homMk (eX.map G)) ≫ homMk βB := congrArg (· ≫ homMk βB) hjL.symm
      _ = _ := (Category.assoc _ _ _).trans (congrArg (homMk (jU.map L) ≫ ·) hβ)
  have hpre := congrArg (fun k ↦ pre (homEnrichedEquiv _ _ k) (eVertex _ zT)) hbase
  simp only [homEnrichedEquiv_comp, homEnrichedEquiv_homMk, eHomWhiskerRight_comp,
    Category.assoc] at hpre
  let : (Shv (J.over Y)).Quasicategory := fullSubcategory_quasicategory _
  let : (Hyp (J.over Y)).Quasicategory := fullSubcategory_quasicategory _
  have heY := isIso_reflected_representableBaseChangeAugmentation J f hp haY hLY haYLex hLYLex
  have : IsIso (eEdge (eY.map L)) := (isIso_eEdge_iff _).2 heY
  have : IsIso (pre (eEdge (eY.map L)) (eVertex _ zT)) := isIso_preHom _ _
  apply (cancel_mono (pre (eEdge (eY.map L)) (eVertex _ zT))).1
  simp only [Category.assoc]
  have hrestrict := preHom_map L jU KY
  have hmap := mapHom_comp ρ L U K
  have hleft :
      mapHom ρ U K ≫ pre (eEdge jU) (eVertex _ KY) ≫
          mY ≫ post (eVertex _ (L.app (op ⦋0⦌) BY)) (eEdge βK) ≫ pre (eEdge (eY.map L)) (eVertex _ zT) =
        mapHom G U K ≫ post (eVertex _ (G.app (op ⦋0⦌) U)) (eEdge βK) ≫ pre (eEdge (jU.map L)) (eVertex _ zT) := by
    calc
      _ = mapHom ρ U K ≫ pre (eEdge jU) (eVertex _ KY) ≫
          (mY ≫ pre (eEdge (eY.map L)) (eVertex _ zY)) ≫ post (eVertex _ (L.app (op ⦋0⦌) UY)) (eEdge βK) := by
        simp only [Category.assoc]
        exact congrArg
          (fun k ↦ mapHom ρ U K ≫ pre (eEdge jU) (eVertex _ KY) ≫ mY ≫ k)
          (eHom_whisker_exchange H (eEdge (eY.map L)) (eEdge βK))
      _ = mapHom ρ U K ≫
          (pre (eEdge jU) (eVertex _ KY) ≫ mapHom L UY KY) ≫ post (eVertex _ (L.app (op ⦋0⦌) UY)) (eEdge βK) := by
        exact congrArg (fun k ↦ mapHom ρ U K ≫ pre (eEdge jU) (eVertex _ KY) ≫
          k ≫ post (eVertex _ (L.app (op ⦋0⦌) UY)) (eEdge βK)) hmY |>.trans
          (congrArg (mapHom ρ U K ≫ ·) (Category.assoc _ _ _).symm)
      _ = (mapHom ρ U K ≫ mapHom L (ρ.app (op ⦋0⦌) U) KY) ≫
          (pre (eEdge (jU.map L)) (eVertex _ zY) ≫ post (eVertex _ (L.app (op ⦋0⦌) UY)) (eEdge βK)) := by
        rw [hrestrict]
        simp only [Category.assoc]
        rfl
      _ = _ := by
        rw [hmap]
        exact congrArg (mapHom G U K ≫ ·)
          (eHom_whisker_exchange H (eEdge (jU.map L)) (eEdge βK)).symm
  refine hleft.trans ?_
  rw [hpre]
  have h := representableSliceMappingTest_restrict_readback J f p aY LY η K mX hmX
  have hh := congrArg (· ≫ pre (eEdge (jU.map L)) (eVertex _ zT)) h
  simp only [Category.assoc] at hh
  exact hh

set_option maxHeartbeats 600000 in
/-- Transport the two stage maps of the original Hoyois mapping test across the
completed pullback comparison and the named unit comparison. The inverse induced by
the upper unit returns the transported map to the actual lower coefficient.
Each stage map is uniquely determined by its reflected augmentation. -/
theorem representableSliceMappingTest_restrict_mate (J : GrothendieckTopology C)
    {X Y : C} (f : Y ⟶ X) {P : Cᵒᵖ ⥤ SSet.{u}} {p : P ⟶ representableSSet X}
    (hp : IsHypercover J p)
    {aX : (PSh X) ⟶ (Shv (J.over X))} {LX : (Shv (J.over X)) ⟶ (Hyp (J.over X))}
    {aY : (PSh Y) ⟶ (Shv (J.over Y))} {LY : (Shv (J.over Y)) ⟶ (Hyp (J.over Y))}
    (haX : IsQuasicategoryLeftAdjoint aX (SiteSheaves.sheavesOnSite (nerveTopology (J.over X))).ι)
    (hLX : IsQuasicategoryLeftAdjoint LX (hypercompletion (Shv (J.over X))).ι)
    (haY : IsQuasicategoryLeftAdjoint aY (SiteSheaves.sheavesOnSite (nerveTopology (J.over Y))).ι)
    (hLY : IsQuasicategoryLeftAdjoint LY (hypercompletion (Shv (J.over Y))).ι)
    (haXLex : IsLeftExact aX) (hLXLex : IsLeftExact LX)
    (haYLex : IsLeftExact aY) (hLYLex : IsLeftExact LY)
    (η : AdjunctionUnitTransformation (aX ≫ LX) (incl (J.over X)))
    (hη : η.IsUnit) (K : (PSh X) _⦋0⦌) :
    let ρ := res f
    let F := aX ≫ LX
    let L := aY ≫ LY
    let G := ρ ≫ L
    let T := (incl (J.over X)) ≫ G
    let β := (representableSliceReflectorUnitComparison J f aY LY η).toSimplicialObjectHomotopy
    let pY := representableBaseChangeAugmentation f p
    let eX := completedHypercoverAugmentation (representableSliceAugmentation p)
    let eY := completedHypercoverAugmentation (representableSliceAugmentation pY)
    let U := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X))
    let UY := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget Y).op pY) (representableSliceSection Y))
    let B := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 X)))
    let BY := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 Y)))
    let KY := ρ.app (op ⦋0⦌) K
    let z := F.app (op ⦋0⦌) K
    let zY := L.app (op ⦋0⦌) KY
    let zT := T.app (op ⦋0⦌) z
    let rX := homotopyHomPrecompose (homotopyEnrichmentEdge (eX.map F)) (vertex _ z)
    let rY := homotopyHomPrecompose (homotopyEnrichmentEdge (eY.map L)) (vertex _ zY)
    ∃ (jU : (PSh Y).Edge UY (ρ.app (op ⦋0⦌) U))
      (jB : (PSh Y).Edge BY (ρ.app (op ⦋0⦌) B))
      (i : (vertex _ (L.app (op ⦋0⦌) BY) ⟶[H] vertex _ zY) ≅
        (vertex _ (L.app (op ⦋0⦌) BY) ⟶[H] vertex _ zT)),
      homMk jU = (completedRepresentableSliceRestrictionSourceIso f p).hom ∧
      homMk jB = (completedRepresentableSliceRestrictionTargetIso f).hom ∧
      i.hom = homotopyHomPostcompose (vertex _ (L.app (op ⦋0⦌) BY))
        (homotopyEnrichmentEdge (Edge.ofSimplicialObjectHomotopy β K)) ∧
      IsIso rX ∧ IsIso rY ∧
      ∃! mX : (vertex _ U ⟶[H] vertex _ K) ⟶ (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ z),
        mX ≫ rX = homotopyHomMap F (x := U) (y := K) rfl rfl ∧
        ∃! mY : (vertex _ UY ⟶[H] vertex _ KY) ⟶ (vertex _ (L.app (op ⦋0⦌) BY) ⟶[H] vertex _ zY),
          mY ≫ rY = homotopyHomMap L (x := UY) (y := KY) rfl rfl ∧
          homotopyHomMap ρ (x := U) (y := K) rfl rfl ≫
              homotopyHomPrecompose (homotopyEnrichmentEdge jU) (vertex _ KY) ≫ mY =
            mX ≫ homotopyHomMap T (x := F.app (op ⦋0⦌) B) (y := z) rfl rfl ≫
              homotopyHomPrecompose (homotopyEnrichmentEdge (Edge.ofSimplicialObjectHomotopy β B))
                (vertex _ zT) ≫
              homotopyHomPrecompose (homotopyEnrichmentEdge (jB.map L)) (vertex _ zT) ≫ i.inv := by
  dsimp only
  let ρ := res f
  let F := aX ≫ LX
  let L := aY ≫ LY
  let G := ρ ≫ L
  let T := (incl (J.over X)) ≫ G
  let β := representableSliceReflectorUnitComparison J f aY LY η
  let pY := representableBaseChangeAugmentation f p
  let eY := completedHypercoverAugmentation (representableSliceAugmentation pY)
  let U := completedHypercoverPresheaf
    (pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X))
  let UY := completedHypercoverPresheaf
    (pullback (Functor.whiskerLeft (Over.forget Y).op pY) (representableSliceSection Y))
  let B := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 X)))
  let BY := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 Y)))
  let KY := ρ.app (op ⦋0⦌) K
  let z := F.app (op ⦋0⦌) K
  let zY := L.app (op ⦋0⦌) KY
  let zT := T.app (op ⦋0⦌) z
  let : (Shv (J.over Y)).Quasicategory := fullSubcategory_quasicategory _
  let : (Hyp (J.over Y)).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨hrX, _, mX, hmX, _⟩ := existsUnique_representableSliceMappingTest J hp
    haX hLX haXLex hLXLex η hη K
  have heY := isIso_reflected_representableBaseChangeAugmentation J f hp haY hLY haYLex hLYLex
  let : IsIso (eEdge (eY.map L)) := (isIso_eEdge_iff _).2 heY
  let rY := pre (eEdge (eY.map L)) (eVertex _ zY)
  let : IsIso rY := isIso_preHom _ _
  let mY := mapHom L UY KY ≫ inv rY
  have hmY : mY ≫ rY = mapHom L UY KY := by simp [mY]
  let βK : Edge zY zT := Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy K
  let : IsIso (eEdge βK) := (isIso_eEdge_iff _).2
    (isIso_representableSliceReflectorUnitComparison J f haX hLX haY hLY η hη K)
  let t := post (eVertex _ (L.app (op ⦋0⦌) BY)) (eEdge βK)
  let : IsIso t := isIso_postHom _ _
  obtain ⟨jU, jB, hjU, hjB, h⟩ := restrict_mate_post J f hp haY hLY haYLex hLYLex η K
  refine ⟨jU, jB, asIso t, hjU, hjB, rfl, hrX, inferInstanceAs (IsIso rY),
    mX, ⟨hmX.1, ⟨mY, ⟨hmY, ?_⟩, ?_⟩⟩, ?_⟩
  · simp only [← Category.assoc]
    apply (asIso t).eq_comp_inv.mpr
    simp only [Category.assoc]
    exact h mX mY hmX.1 hmY
  · intro m hm
    exact (cancel_mono rY).1 (hm.1.trans hmY.symm)
  · intro m hm
    exact (cancel_mono _).1 (hm.1.trans hmX.1.symm)

/-- The two named units form a square on the restricted coefficient. The bottom arrow
is the actual restricted upper unit after lower reflection. -/
theorem representableSliceReflectorUnitComparison_unit_square (J : GrothendieckTopology C)
    {X Y : C} (f : Y ⟶ X)
    {aX : (PSh X) ⟶ (Shv (J.over X))} {LX : (Shv (J.over X)) ⟶ (Hyp (J.over X))}
    {aY : (PSh Y) ⟶ (Shv (J.over Y))} {LY : (Shv (J.over Y)) ⟶ (Hyp (J.over Y))}
    (η : AdjunctionUnitTransformation (aX ≫ LX) (incl (J.over X)))
    (θ : AdjunctionUnitTransformation (aY ≫ LY) (incl (J.over Y))) (K : (PSh X) _⦋0⦌) :
    let K' := (res f).app (op ⦋0⦌) K
    let Z := (res f).app (op ⦋0⦌) (((aX ≫ LX) ≫ (incl (J.over X))).app (op ⦋0⦌) K)
    let β := (representableSliceReflectorUnitComparison J f aY LY η).toSimplicialObjectHomotopy
    homMk ((η.component K).map (res f)) ≫ homMk (θ.component Z) =
      homMk (θ.component K') ≫
        homMk ((Edge.ofSimplicialObjectHomotopy β K).map (incl (J.over Y))) := by
  dsimp only
  let e := (η.component K).map (res f)
  have hβ := (representableSliceReflectorUnitComparison_component J f aY LY η K).trans
    (show (η.component K).map ((res f) ≫ aY ≫ LY) = e.map (aY ≫ LY) from Edge.ext rfl)
  have h := (HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.ofSimplicialObjectHomotopy θ.toSimplicialObjectHomotopy e)).trans
    (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.ofSimplicialObjectHomotopy' θ.toSimplicialObjectHomotopy e)).symm
  have hid : e.map (𝟙 (PSh Y)) = e := Edge.ext rfl
  have hcomp : e.map ((aY ≫ LY) ≫ (incl (J.over Y))) =
      (e.map (aY ≫ LY)).map (incl (J.over Y)) := Edge.ext rfl
  calc
    _ = homMk (θ.component ((res f).app (op ⦋0⦌) K)) ≫
        homMk ((e.map (aY ≫ LY)).map (incl (J.over Y))) := by
      simpa only [hid, hcomp, AdjunctionUnitTransformation.component] using! h
    _ = _ := congrArg (fun edge ↦ homMk (θ.component ((res f).app (op ⦋0⦌) K)) ≫
      homMk (edge.map (incl (J.over Y)))) hβ.symm

set_option maxHeartbeats 600000 in
/-- Completion carries the strict refinement square to the actual coherent restriction,
with the same source comparisons used in the cross-slice mapping test. -/
theorem completedRepresentableSliceRestrictionSourceIso_naturality
    {X Y : C} (f : Y ⟶ X) {P Q : Cᵒᵖ ⥤ SSet.{u}}
    {p : P ⟶ representableSSet X} {q : Q ⟶ representableSSet X} (r : P ⟶ Q) (hr : r ≫ q = p) :
    let rX := representableSliceAugmentationMap r hr
    let rY := representableSliceAugmentationMap (representableBaseChangeAugmentationMap f r hr)
      (representableBaseChangeAugmentationMap_snd f r hr)
    (completedRepresentableSliceRestrictionSourceIso f p).hom ≫
        homMk ((completedPresheafEdge rX).map (res f)) =
      homMk (completedPresheafEdge rY) ≫ (completedRepresentableSliceRestrictionSourceIso f q).hom := by
  let rX := representableSliceAugmentationMap r hr
  let rY := representableSliceAugmentationMap (representableBaseChangeAugmentationMap f r hr)
    (representableBaseChangeAugmentationMap_snd f r hr)
  let g : Over Y ⥤ Over X := Over.map f
  let T := completedPresheafFunctor (C := Over Y)
  have h := congrArg T.map (representableSliceRestrictionIso_naturality f r hr).symm
  simp only [Functor.map_comp] at h
  refine transportCompletedSquare ((completedPresheafEdge rX).map (res f))
    (completedHypercoverPresheaf_restrict g _) (completedHypercoverPresheaf_restrict g _)
    (completedPresheafEdge rY) (T.mapIso (representableSliceRestrictionIso f p)).hom
    (T.mapIso (representableSliceRestrictionIso f q)).hom ?_
  rw [completedPresheafEdge_restrict]
  exact h

private theorem stageFactor_refinement {A D : SSet.{u}} (F : A ⟶ D)
    {U V B : A _⦋0⦌} (r : Edge U V) (p : Edge U B) (q : Edge V B)
    (hr : homMk r ≫ homMk q = homMk p) (K : A _⦋0⦌)
    (m : (vertex _ U ⟶[H] vertex _ K) ⟶
      (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ (F.app (op ⦋0⦌) K)))
    (n : (vertex _ V ⟶[H] vertex _ K) ⟶
      (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ (F.app (op ⦋0⦌) K)))
    (hi : IsIso (pre (eEdge (p.map F)) (eVertex _ (F.app (op ⦋0⦌) K))))
    (hm : m ≫ pre (eEdge (p.map F)) (eVertex _ (F.app (op ⦋0⦌) K)) = mapHom F U K)
    (hn : n ≫ pre (eEdge (q.map F)) (eVertex _ (F.app (op ⦋0⦌) K)) = mapHom F V K) :
    pre (eEdge r) (eVertex _ K) ≫ m = n := by
  let z := F.app (op ⦋0⦌) K
  have h := congrArg (mapHomotopyCategory F).map hr
  simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at h
  have hpre := congrArg (fun k ↦ pre (homEnrichedEquiv _ _ k) (eVertex _ z)) h
  simp only [homEnrichedEquiv_comp, homEnrichedEquiv_homMk, eHomWhiskerRight_comp] at hpre
  apply (cancel_mono (pre (eEdge (p.map F)) (eVertex _ z))).1
  rw [Category.assoc, hm, ← hpre, ← Category.assoc, hn]
  exact preHom_map F r K

/-- The unique stage factors commute with strict refinement. This uses only the
augmentation test at the finer stage, so it also applies on the lower slice
where the base-changed augmentation is known to be strictly locally acyclic. -/
theorem representableSliceMappingTest_refinement {X : C} {P Q : Cᵒᵖ ⥤ SSet.{u}}
    {p : P ⟶ representableSSet X} {q : Q ⟶ representableSSet X} (r : P ⟶ Q) (hr : r ≫ q = p)
    {D : SSet.{u + 1}} (F : (PSh X) ⟶ D) (K : (PSh X) _⦋0⦌) :
    let U := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X))
    let V := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget X).op q) (representableSliceSection X))
    let B := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 X)))
    let z := F.app (op ⦋0⦌) K
    let e := completedHypercoverAugmentation (representableSliceAugmentation p)
    let d := completedHypercoverAugmentation (representableSliceAugmentation q)
    let a := completedPresheafEdge (representableSliceAugmentationMap r hr)
    let t := homotopyHomPrecompose (homotopyEnrichmentEdge (e.map F)) (vertex _ z)
    IsIso t →
    ∀ (m : (vertex _ U ⟶[H] vertex _ K) ⟶ (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ z))
      (n : (vertex _ V ⟶[H] vertex _ K) ⟶ (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ z)),
      m ≫ t = homotopyHomMap F (x := U) (y := K) rfl rfl →
      n ≫ homotopyHomPrecompose (homotopyEnrichmentEdge (d.map F)) (vertex _ z) =
        homotopyHomMap F (x := V) (y := K) rfl rfl →
      homotopyHomPrecompose (homotopyEnrichmentEdge a) (vertex _ K) ≫ m = n := by
  intro U V B z e d a t hi m n hm hn
  have h := congrArg (completedPresheafFunctor (C := Over X)).map
    (representableSliceAugmentationMap_snd r hr)
  rw [Functor.map_comp] at h
  exact stageFactor_refinement F a e d h K m n hi hm hn

set_option maxHeartbeats 600000 in
/-- The lower mates, transported to the upper mapping spaces along the actual
completed comparisons, commute with the same upper refinement. The hypotheses
on the factors and the representatives are precisely the projections of
`representableSliceMappingTest_restrict_mate` at the two stages. -/
theorem representableSliceMappingTest_restrict_refinement
    {X Y : C} (f : Y ⟶ X) {P Q : Cᵒᵖ ⥤ SSet.{u}}
    {p : P ⟶ representableSSet X} {q : Q ⟶ representableSSet X} (r : P ⟶ Q) (hr : r ≫ q = p)
    {D : SSet.{u + 1}} (L : (PSh Y) ⟶ D) (K : (PSh X) _⦋0⦌) :
    let ρ := res f
    let KY := ρ.app (op ⦋0⦌) K
    let U := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X))
    let V := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget X).op q) (representableSliceSection X))
    let pY := representableBaseChangeAugmentation f p
    let qY := representableBaseChangeAugmentation f q
    let UY := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget Y).op pY) (representableSliceSection Y))
    let VY := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget Y).op qY) (representableSliceSection Y))
    let B := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 Y)))
    let z := L.app (op ⦋0⦌) KY
    let e := completedHypercoverAugmentation (representableSliceAugmentation pY)
    let d := completedHypercoverAugmentation (representableSliceAugmentation qY)
    let a := completedPresheafEdge (representableSliceAugmentationMap r hr)
    let t := homotopyHomPrecompose (homotopyEnrichmentEdge (e.map L)) (vertex _ z)
    IsIso t →
    ∀ (jU : Edge UY (ρ.app (op ⦋0⦌) U)) (jV : Edge VY (ρ.app (op ⦋0⦌) V))
      (m : (vertex _ UY ⟶[H] vertex _ KY) ⟶ (vertex _ (L.app (op ⦋0⦌) B) ⟶[H] vertex _ z))
      (n : (vertex _ VY ⟶[H] vertex _ KY) ⟶ (vertex _ (L.app (op ⦋0⦌) B) ⟶[H] vertex _ z)),
      homMk jU = (completedRepresentableSliceRestrictionSourceIso f p).hom →
      homMk jV = (completedRepresentableSliceRestrictionSourceIso f q).hom →
      m ≫ t = homotopyHomMap L (x := UY) (y := KY) rfl rfl →
      n ≫ homotopyHomPrecompose (homotopyEnrichmentEdge (d.map L)) (vertex _ z) =
        homotopyHomMap L (x := VY) (y := KY) rfl rfl →
      homotopyHomPrecompose (homotopyEnrichmentEdge a) (vertex _ K) ≫
          homotopyHomMap ρ (x := U) (y := K) rfl rfl ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge jU) (vertex _ KY) ≫ m =
        homotopyHomMap ρ (x := V) (y := K) rfl rfl ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge jV) (vertex _ KY) ≫ n := by
  intro ρ KY U V pY qY UY VY B z e d a t hi jU jV m n hjU hjV hm hn
  let s := representableBaseChangeAugmentationMap f r hr
  have hs := representableBaseChangeAugmentationMap_snd f r hr
  let b := completedPresheafEdge (representableSliceAugmentationMap s hs)
  have hmn := representableSliceMappingTest_refinement s hs L KY hi m n hm hn
  have h := completedRepresentableSliceRestrictionSourceIso_naturality f r hr
  rw [← hjU, ← hjV] at h
  change homMk jU ≫ homMk (a.map ρ) = homMk b ≫ homMk jV at h
  have hpre := congrArg (fun k ↦ pre (homEnrichedEquiv _ _ k) (eVertex _ KY)) h
  simp only [homEnrichedEquiv_comp, homEnrichedEquiv_homMk, eHomWhiskerRight_comp] at hpre
  have hmap := preHom_map ρ a K
  change pre (eEdge a) (eVertex _ K) ≫ mapHom ρ U K ≫ pre (eEdge jU) (eVertex _ KY) ≫ m =
    mapHom ρ V K ≫ pre (eEdge jV) (eVertex _ KY) ≫ n
  change pre (eEdge b) (eVertex _ KY) ≫ m = n at hmn
  rw [← Category.assoc, hmap, Category.assoc, ← Category.assoc _ _ m, hpre,
    Category.assoc, hmn]

variable {X Y Z : C}

private def completedRestrictionChart {D : Type u} [SmallCategory D] (g : D ⥤ C)
    (R : Cᵒᵖ ⥤ SSet.{u}) :
    completedPresheafFunctor.obj (g.op ⋙ R) ≅
      (mapHomotopyCategory (presheaves.restrict (nerveMap g))).obj (completedPresheafFunctor.obj R) :=
  completedRestrictionIso g R

private theorem completedRestrictionIso_naturality {D : Type u} [SmallCategory D] (g : D ⥤ C)
    {A B : Cᵒᵖ ⥤ SSet.{u}} (k : A ⟶ B) :
    (mapHomotopyCategory (presheaves.restrict (nerveMap g))).map (completedPresheafFunctor.map k) ≫
        (completedRestrictionChart g B).inv =
      (completedRestrictionChart g A).inv ≫ completedPresheafFunctor.map (Functor.whiskerLeft g.op k) := by
  have h := LeanFormalizations.Quasicategories.homMk_ofEq
    ((completedPresheafEdge k).map (presheaves.restrict (nerveMap g)))
    (completedHypercoverPresheaf_restrict g A) (completedHypercoverPresheaf_restrict g B)
  rw [completedPresheafEdge_restrict] at h
  exact h.symm

/-- Compare two actual coherent restrictions of a completed diagram with the
single restriction via the completion of the canonical `Over.mapComp` chart. -/
def completedRepresentableSliceRestrictionCompIso (g : Z ⟶ Y) (f : Y ⟶ X)
    (R : (Over X)ᵒᵖ ⥤ SSet.{u}) :
    (mapHomotopyCategory (res g)).obj
        ((mapHomotopyCategory (res f)).obj (completedPresheafFunctor.obj R)) ≅
      (mapHomotopyCategory (res (g ≫ f))).obj (completedPresheafFunctor.obj R) := by
  let F := mapHomotopyCategory (res g)
  let T := completedPresheafFunctor (C := Over Z)
  let i := F.mapIso (completedRestrictionChart (Over.map f) R)
  let j := completedRestrictionChart (Over.map g) ((Over.map f).op ⋙ R)
  let k := T.mapIso (representableSliceRestrictionCompIso g f R)
  let l := completedRestrictionChart (Over.map (g ≫ f)) R
  exact i.symm ≪≫ j.symm ≪≫ k ≪≫ l

private theorem completedRestrictionPaste {D E : Type*} [Category D] [Category E]
    (F : D ⥤ E) {x y z : D} {a b c d e : E} (j : x ⟶ y) (i : y ≅ z)
    (k : a ⟶ b) (u : b ≅ F.obj x) (v : c ≅ F.obj y) (w : c ≅ d) (l : d ≅ e)
    (r : b ⟶ c) (h : F.map j ≫ v.inv = u.inv ≫ r) :
    (k ≫ u.hom) ≫ F.map (j ≫ i.hom) ≫ ((F.mapIso i).symm ≪≫ v.symm ≪≫ w ≪≫ l).hom =
      (k ≫ r ≫ w.hom) ≫ l.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Functor.map_comp,
    Category.assoc, Iso.hom_inv_id_map_assoc]
  rw [← Category.assoc _ v.inv, h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

set_option maxHeartbeats 250000 in
/-- The completed source comparisons paste along the canonical comparison
from the twice pulled back augmentation to the direct pullback. -/
theorem completedRepresentableSliceRestrictionSourceIso_comp (g : Z ⟶ Y) (f : Y ⟶ X)
    {P : Cᵒᵖ ⥤ SSet.{u}} (p : P ⟶ representableSSet X) :
    let R := pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X)
    let r := representableSliceAugmentationMap (representableBaseChangeAugmentationCompIso g f p).hom
      (representableBaseChangeAugmentationCompIso_hom_snd g f p)
    let jf := (mapHomotopyCategory (res g)).map (completedRepresentableSliceRestrictionSourceIso f p).hom
    homMk (completedPresheafEdge r) ≫ (completedRepresentableSliceRestrictionSourceIso (g ≫ f) p).hom =
      (completedRepresentableSliceRestrictionSourceIso g (representableBaseChangeAugmentation f p)).hom ≫
        jf ≫ (completedRepresentableSliceRestrictionCompIso g f R).hom := by
  let T := completedPresheafFunctor (C := Over Z)
  let R : (Over X)ᵒᵖ ⥤ SSet.{u} :=
    pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X)
  let j := (representableSliceRestrictionIso f p).hom
  let k := (representableSliceRestrictionIso g (representableBaseChangeAugmentation f p)).hom
  let jHom := completedPresheafFunctor.map j
  let chartF := completedRestrictionChart (Over.map f) R
  let kHom := T.map k
  let A : (Over Y)ᵒᵖ ⥤ SSet.{u} := pullback
    (Functor.whiskerLeft (Over.forget Y).op (representableBaseChangeAugmentation f p)) (representableSliceSection Y)
  let chartG := completedRestrictionChart (Over.map g) A
  let chartGF := completedRestrictionChart (Over.map g) ((Over.map f).op ⋙ R)
  let compIso := T.mapIso (representableSliceRestrictionCompIso g f R)
  let chartComp := completedRestrictionChart (Over.map (g ≫ f)) R
  let restrictedHom := T.map (Functor.whiskerLeft (Over.map g).op j)
  let naturality := completedRestrictionIso_naturality (Over.map g) j
  have h := completedRestrictionPaste (mapHomotopyCategory (res g)) jHom chartF kHom
    chartG chartGF compIso chartComp restrictedHom naturality
  have he := congrArg T.map (representableSliceRestrictionIso_comp g f p)
  simp only [Functor.map_comp] at he
  have hh := congrArg (· ≫ (completedRestrictionChart (Over.map (g ≫ f)) R).hom) he
  rw [Category.assoc] at hh
  exact hh.trans h.symm

set_option maxHeartbeats 250000 in
/-- The completed terminal representable comparison uses the same composition chart. -/
theorem completedRepresentableSliceRestrictionTargetIso_comp (g : Z ⟶ Y) (f : Y ⟶ X) :
    let jf := (mapHomotopyCategory (res g)).map (completedRepresentableSliceRestrictionTargetIso f).hom
    (completedRepresentableSliceRestrictionTargetIso (g ≫ f)).hom =
      (completedRepresentableSliceRestrictionTargetIso g).hom ≫
        jf ≫ (completedRepresentableSliceRestrictionCompIso g f (representableSSet (Over.mk (𝟙 X)))).hom := by
  let T := completedPresheafFunctor (C := Over Z)
  let R : (Over X)ᵒᵖ ⥤ SSet.{u} := representableSSet (Over.mk (𝟙 X))
  let j := (representableSliceRestrictionTargetIso f).hom
  let k := (representableSliceRestrictionTargetIso g).hom
  let jHom := completedPresheafFunctor.map j
  let chartF := completedRestrictionChart (Over.map f) R
  let kHom := T.map k
  let A : (Over Y)ᵒᵖ ⥤ SSet.{u} := representableSSet (Over.mk (𝟙 Y))
  let chartG := completedRestrictionChart (Over.map g) A
  let chartGF := completedRestrictionChart (Over.map g) ((Over.map f).op ⋙ R)
  let compIso := T.mapIso (representableSliceRestrictionCompIso g f R)
  let chartComp := completedRestrictionChart (Over.map (g ≫ f)) R
  let restrictedHom := T.map (Functor.whiskerLeft (Over.map g).op j)
  let naturality := completedRestrictionIso_naturality (Over.map g) j
  have h := completedRestrictionPaste (mapHomotopyCategory (res g)) jHom chartF kHom
    chartG chartGF compIso chartComp restrictedHom naturality
  have he := congrArg T.map (representableSliceRestrictionTargetIso_comp g f)
  simp only [Functor.map_comp] at he
  have hh := congrArg (· ≫ (completedRestrictionChart (Over.map (g ≫ f)) R).hom) he
  exact hh.trans h.symm

set_option maxHeartbeats 800000 in
/-- The twice pulled back stage reads back through the named bottom unit.
After transport along the two completed source comparisons and `Over.mapComp`,
its mate agrees with the direct mate on the restricted coefficient. -/
theorem representableSliceMappingTest_restrict_comp (J : GrothendieckTopology C)
    (g : Z ⟶ Y) (f : Y ⟶ X) {P : Cᵒᵖ ⥤ SSet.{u}} {p : P ⟶ representableSSet X}
    (hp : IsHypercover J p)
    {a : (PSh Z) ⟶ (Shv (J.over Z))} {L : (Shv (J.over Z)) ⟶ (Hyp (J.over Z))}
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology (J.over Z))).ι)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Shv (J.over Z))).ι)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L)
    (θ : AdjunctionUnitTransformation (a ≫ L) (incl (J.over Z))) (hθ : θ.IsUnit)
    (K : (PSh X) _⦋0⦌) :
    let ρ := res (g ≫ f)
    let F := a ≫ L
    let R := pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X)
    let U := completedHypercoverPresheaf R
    let q := representableBaseChangeAugmentation (g ≫ f) p
    let t := representableBaseChangeAugmentation g (representableBaseChangeAugmentation f p)
    let V := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget Z).op q) (representableSliceSection Z))
    let W := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget Z).op t) (representableSliceSection Z))
    let B := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 Z)))
    let d := completedHypercoverAugmentation (representableSliceAugmentation q)
    let e := completedHypercoverAugmentation (representableSliceAugmentation t)
    let KZ := ρ.app (op ⦋0⦌) K
    let z := F.app (op ⦋0⦌) KZ
    let jf := (mapHomotopyCategory (res g)).map (completedRepresentableSliceRestrictionSourceIso f p).hom
    IsIso (θ.geometricHomMap B z) ∧
    ∃ j : Edge W (ρ.app (op ⦋0⦌) U),
      homMk j =
        (completedRepresentableSliceRestrictionSourceIso g (representableBaseChangeAugmentation f p)).hom ≫
          jf ≫
          (completedRepresentableSliceRestrictionCompIso g f R).hom ∧
      ∃! m : (vertex _ W ⟶[H] vertex _ KZ) ⟶ (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ z),
        m ≫ homotopyHomPrecompose (homotopyEnrichmentEdge (e.map F)) (vertex _ z) =
          homotopyHomMap F (x := W) (y := KZ) rfl rfl ∧
        m ≫ θ.geometricHomMap B z ≫ homotopyHomPrecompose (homotopyEnrichmentEdge e)
            (vertex _ ((incl (J.over Z)).app (op ⦋0⦌) z)) =
          homotopyHomPostcompose (vertex _ W) (homotopyEnrichmentEdge (θ.component KZ)) ∧
        ∀ (i : Edge V (ρ.app (op ⦋0⦌) U))
          (n : (vertex _ V ⟶[H] vertex _ KZ) ⟶ (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ z)),
          homMk i = (completedRepresentableSliceRestrictionSourceIso (g ≫ f) p).hom →
          n ≫ homotopyHomPrecompose (homotopyEnrichmentEdge (d.map F)) (vertex _ z) =
            homotopyHomMap F (x := V) (y := KZ) rfl rfl →
          homotopyHomPrecompose (homotopyEnrichmentEdge j) (vertex _ KZ) ≫ m =
            homotopyHomPrecompose (homotopyEnrichmentEdge i) (vertex _ KZ) ≫ n := by
  intro ρ F R U q t V W B d e KZ z jf
  let : (Shv (J.over Z)).Quasicategory := fullSubcategory_quasicategory _
  let : (Hyp (J.over Z)).Quasicategory := fullSubcategory_quasicategory _
  have ht := strictLocalAcyclic_representableSliceAugmentation J
    (strictLocalAcyclic_representableBaseChangeAugmentation J g
      (strictLocalAcyclic_representableBaseChangeAugmentation J f hp.1))
  obtain ⟨hs, hb⟩ := isFinal_completedHypercoverPresheaf' (J.over Z) Over.mkIdTerminal
    ht.isLocalEquivalence ha hL haLex hLLex
  let : IsIso (eEdge (e.map F)) := (isIso_eEdge_iff _).2 (isIso_of_final_endpoints _ hs hb)
  let test := pre (eEdge (e.map F)) (eVertex _ z)
  let : IsIso test := isIso_preHom _ _
  let m := mapHom F W KZ ≫ inv test
  have hm : m ≫ test = mapHom F W KZ := by simp [m]
  let r := (representableBaseChangeAugmentationCompIso g f p).hom
  have hr := representableBaseChangeAugmentationCompIso_hom_snd g f p
  let b := completedPresheafEdge (representableSliceAugmentationMap r hr)
  obtain ⟨j, hj⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (homMk b ≫ (completedRepresentableSliceRestrictionSourceIso (g ≫ f) p).hom)
  refine ⟨θ.isIso_geometricHomMap hθ B z, j, hj.trans
    (completedRepresentableSliceRestrictionSourceIso_comp g f p), m, ⟨hm, ?_, ?_⟩, ?_⟩
  · change m ≫ θ.geometricHomMap B z ≫ pre (eEdge e) (eVertex _ _) = _
    rw [← SmallSetLocality.unitHom_precomp θ e z, ← Category.assoc, hm]
    exact (postHom_component θ _ KZ).symm
  · intro i n hi hn
    have h : homMk b ≫ homMk i = homMk j := (congrArg (homMk b ≫ ·) hi).trans hj.symm
    have hpre := congrArg (fun k ↦ pre (homEnrichedEquiv _ _ k) (eVertex _ KZ)) h
    simp only [homEnrichedEquiv_comp, homEnrichedEquiv_homMk, eHomWhiskerRight_comp] at hpre
    have hmn := representableSliceMappingTest_refinement r hr F KZ
      (inferInstanceAs (IsIso test)) m n hm hn
    change pre (eEdge b) (eVertex _ KZ) ≫ m = n at hmn
    change pre (eEdge j) (eVertex _ KZ) ≫ m = pre (eEdge i) (eVertex _ KZ) ≫ n
    rw [← hpre, Category.assoc, hmn]
  · intro m' h
    exact (cancel_mono test).1 (h.1.trans hm.symm)

/-- The equality underlying `Over.mapComp` acts on the entire presheaf restriction. -/
theorem representableSliceRestriction_comp (g : Z ⟶ Y) (f : Y ⟶ X) :
    (res f) ≫ (res g) = res (g ≫ f) := by
  rw [Over.mapComp_eq]
  exact (CoveringSievePlus.restrict_comp (nerveMap (Over.map g)) (nerveMap (Over.map f))).symm

/-- The actual coefficient of the iterated restriction identifies with the
coefficient of the direct restriction, before any localization. -/
theorem representableSliceCoefficient_comp (g : Z ⟶ Y) (f : Y ⟶ X) (K : (PSh X) _⦋0⦌) :
    (res g).app (op ⦋0⦌) ((res f).app (op ⦋0⦌) K) = (res (g ≫ f)).app (op ⦋0⦌) K := by
  rw [← representableSliceRestriction_comp]
  rfl

/-- Transport of the bottom unit at the twice restricted coefficient. -/
theorem representableSliceUnit_comp (J : GrothendieckTopology C) (g : Z ⟶ Y) (f : Y ⟶ X)
    {a : (PSh Z) ⟶ (Shv (J.over Z))} {L : (Shv (J.over Z)) ⟶ (Hyp (J.over Z))}
    (θ : AdjunctionUnitTransformation (a ≫ L) (incl (J.over Z))) (K : (PSh X) _⦋0⦌) :
    let KI := (res g).app (op ⦋0⦌) ((res f).app (op ⦋0⦌) K)
    let KD := (res (g ≫ f)).app (op ⦋0⦌) K
    let h := representableSliceCoefficient_comp g f K
    (θ.component KI).ofEq h
        (congrArg (fun k ↦ (incl (J.over Z)).app (op ⦋0⦌) ((a ≫ L).app (op ⦋0⦌) k)) h) =
      θ.component KD := by
  intro KI KD h
  suffices ∀ (k : (PSh Z) _⦋0⦌) (e : k = KD), (θ.component k).ofEq e
      (congrArg (fun x ↦ (incl (J.over Z)).app (op ⦋0⦌) ((a ≫ L).app (op ⦋0⦌) x)) e) =
        θ.component KD from this KI h
  rintro _ rfl
  rfl

set_option maxHeartbeats 600000 in
/-- Compare the stage at the twice restricted coefficient to the direct stage.
The source comparison is the completed paste. The input and reflected output
mapping spaces are transported by the coefficient equality from `Over.mapComp`. -/
theorem representableSliceMappingTest_restrict_comp_coefficient (J : GrothendieckTopology C)
    (g : Z ⟶ Y) (f : Y ⟶ X) {P : Cᵒᵖ ⥤ SSet.{u}} {p : P ⟶ representableSSet X}
    (hp : IsHypercover J p)
    {a : (PSh Z) ⟶ (Shv (J.over Z))} {L : (Shv (J.over Z)) ⟶ (Hyp (J.over Z))}
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology (J.over Z))).ι)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Shv (J.over Z))).ι)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L)
    (θ : AdjunctionUnitTransformation (a ≫ L) (incl (J.over Z))) (hθ : θ.IsUnit)
    (K : (PSh X) _⦋0⦌) :
    let ρ := res (g ≫ f)
    let F := a ≫ L
    let R := pullback (Functor.whiskerLeft (Over.forget X).op p) (representableSliceSection X)
    let U := completedHypercoverPresheaf R
    let q := representableBaseChangeAugmentation (g ≫ f) p
    let t := representableBaseChangeAugmentation g (representableBaseChangeAugmentation f p)
    let V := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget Z).op q) (representableSliceSection Z))
    let W := completedHypercoverPresheaf
      (pullback (Functor.whiskerLeft (Over.forget Z).op t) (representableSliceSection Z))
    let B := completedHypercoverPresheaf (representableSSet (Over.mk (𝟙 Z)))
    let d := completedHypercoverAugmentation (representableSliceAugmentation q)
    let e := completedHypercoverAugmentation (representableSliceAugmentation t)
    let KZ := ρ.app (op ⦋0⦌) K
    let z := F.app (op ⦋0⦌) KZ
    let jf := (mapHomotopyCategory (res g)).map (completedRepresentableSliceRestrictionSourceIso f p).hom
    let comparison := fun (KI : (PSh Z) _⦋0⦌) (h : KI = KZ) ↦
      let zI := F.app (op ⦋0⦌) KI
      let input := fun k ↦ (vertex _ (ρ.app (op ⦋0⦌) U) ⟶[H] vertex (PSh Z) k)
      let output := fun k ↦ (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ (F.app (op ⦋0⦌) k))
      IsIso (θ.geometricHomMap B zI) ∧
      ∃ j : Edge W (ρ.app (op ⦋0⦌) U),
        homMk j =
          (completedRepresentableSliceRestrictionSourceIso g (representableBaseChangeAugmentation f p)).hom ≫
            jf ≫
            (completedRepresentableSliceRestrictionCompIso g f R).hom ∧
        ∃! m : (vertex _ W ⟶[H] vertex _ KI) ⟶ (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ zI),
          m ≫ homotopyHomPrecompose (homotopyEnrichmentEdge (e.map F)) (vertex _ zI) =
            homotopyHomMap F (x := W) (y := KI) rfl rfl ∧
          m ≫ θ.geometricHomMap B zI ≫ homotopyHomPrecompose (homotopyEnrichmentEdge e)
              (vertex _ ((incl (J.over Z)).app (op ⦋0⦌) zI)) =
            homotopyHomPostcompose (vertex _ W) (homotopyEnrichmentEdge (θ.component KI)) ∧
          ∀ (i : Edge V (ρ.app (op ⦋0⦌) U))
            (n : (vertex _ V ⟶[H] vertex _ KZ) ⟶ (vertex _ (F.app (op ⦋0⦌) B) ⟶[H] vertex _ z)),
            homMk i = (completedRepresentableSliceRestrictionSourceIso (g ≫ f) p).hom →
            n ≫ homotopyHomPrecompose (homotopyEnrichmentEdge (d.map F)) (vertex _ z) =
              homotopyHomMap F (x := V) (y := KZ) rfl rfl →
            homotopyHomPrecompose (homotopyEnrichmentEdge j) (vertex _ KI) ≫
                m ≫ eqToHom (congrArg output h) =
              eqToHom (congrArg input h) ≫
                homotopyHomPrecompose (homotopyEnrichmentEdge i) (vertex _ KZ) ≫ n
    comparison ((res g).app (op ⦋0⦌) ((res f).app (op ⦋0⦌) K))
      (representableSliceCoefficient_comp g f K) := by
  intro ρ F R U q t V W B d e KZ z jf comparison
  suffices ∀ (k : (PSh Z) _⦋0⦌) (h : k = KZ), comparison k h from
    this _ (representableSliceCoefficient_comp g f K)
  intro k h
  subst k
  simp only [comparison, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact representableSliceMappingTest_restrict_comp J g f hp ha hL haLex hLLex θ hθ K

end RestrictionMapping

end

end HigherToposTheory.HypercoverFiniteRefinement
