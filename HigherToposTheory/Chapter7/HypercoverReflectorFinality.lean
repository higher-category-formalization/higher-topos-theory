module

public import HigherToposTheory.Chapter7.HypercoverAugmentation
public import LeanFormalizations.Quasicategories.ExInfinityWeakEquivalence
public import Mathlib.CategoryTheory.Sites.Over
import HigherToposTheory.Chapter5.SmallSetLocalityTransfer
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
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

private theorem pointwiseKanPresheaf_iso_of_weakEquivalence {P Q : Cᵒᵖ ⥤ SSet.{u}}
    (hP : ∀ x, (P.obj x).KanComplex) (hQ : ∀ x, (Q.obj x).KanComplex)
    (f : P ⟶ Q) (hf : diagramWeakEquivalences Cᵒᵖ SSet.{u} f) :
    Nonempty (HomotopyCategory.mk (pointwiseKanPresheaf P hP) ≅
      HomotopyCategory.mk (pointwiseKanPresheaf Q hQ)) := by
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
  have h0 : edgeSource s = simplicialNerveVertex (pointwiseKanDiagram P hP) := by
    refine (edge_δ_one s).symm.trans ((congrArg
      (fun t ↦ (enrichedNerve (objectwiseKan C).FullSubcategory).δ 1 t) eq).trans ?_)
    apply (simplicialNerveVertexEquiv _).injective
    rfl
  have h1 : edgeTarget s = simplicialNerveVertex (pointwiseKanDiagram Q hQ) := by
    refine (edge_δ_zero s).symm.trans ((congrArg
      (fun t ↦ (enrichedNerve (objectwiseKan C).FullSubcategory).δ 0 t) eq).trans ?_)
    apply (simplicialNerveVertexEquiv _).injective
    rfl
  let G := pointwiseKanChart C
  have hs : edgeSource (s ≫ G) = G.app (op ⦋0⦌) (simplicialNerveVertex (pointwiseKanDiagram P hP)) :=
    congrArg (G.app (op ⦋0⦌)) h0
  have ht : edgeTarget (s ≫ G) = G.app (op ⦋0⦌) (simplicialNerveVertex (pointwiseKanDiagram Q hQ)) :=
    congrArg (G.app (op ⦋0⦌)) h1
  have endpointIso {T : SSet.{u + 1}} [T.Quasicategory] (e : (Δ[1] : SSet.{u + 1}) ⟶ T)
      (heq : IsEquivalenceEdge e) {x y : T _⦋0⦌}
      (hx : edgeSource e = x) (hy : edgeTarget e = y) :
      Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
    subst x y
    let b := HypercompletePresentation.vertexEdge e
    have : IsIso (HomotopyCategory.homMk b) :=
      isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv e)) b rfl heq
    exact ⟨asIso (HomotopyCategory.homMk b)⟩
  exact endpointIso (s ≫ G) he' hs ht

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

/-- The edge induced by the original augmentation on the pointwise Ex∞ diagrams. -/
def completedHypercoverAugmentation {X : C} {P : Cᵒᵖ ⥤ SSet.{u}} (p : P ⟶ representableSSet X) :
    (presheaves (nerve C)).Edge (completedHypercoverPresheaf P)
      (completedHypercoverPresheaf (representableSSet X)) :=
  pointwiseKanPresheafEdge (fun _ ↦ kanComplex_exInfinity _) (fun _ ↦ kanComplex_exInfinity _)
    (Functor.whiskerRight p exInfinity)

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

end RepresentableSlice

end

end HigherToposTheory.HypercoverFiniteRefinement
