module

public import HigherToposTheory.Chapter4.OrdinaryCofibrantStrictification
public import HigherToposTheory.Chapter4.OrdinaryWeakFibrantReplacement
public import HigherToposTheory.Chapter4.CoherentDiagramWeakEquivalence
import all HigherToposTheory.Chapter4.CoherentDiagramWeakEquivalence
public import HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter4.CoherentNerveAdjunctLift
import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import HigherToposTheory.Chapter3.EnrichedModel.BaseWeakTests
import HigherToposTheory.Chapter4.WeightedStrictificationLifting

/-!
# Same-target strictification with compatible replacement

The cofibrant strictification is performed in the original model category.
A compatible strict terminal replacement of that output then yields the
homotopy of the original simplicial diagrams in its bifibrant nerve.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra Opposite SSet
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.CoherentDiagramWeakEquivalence
open HigherToposTheory.OrdinaryCofibrantStrictification
open HigherToposTheory.OriginalOrdinaryStrictModelComparison
open HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.SplitUniverseQuillen HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.OriginalOrdinaryStrictification

universe u v w

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option quotPrecheck false

attribute [local instance] underlyingModel kanQuillenModelCategory kanQuillen_isMonoidalModelCategory
attribute [local instance] CategoryTheory.uliftCategory uliftEnrichment

variable {I : Type u} [SmallCategory I] {A : Type v} [Category.{w} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

local notation "Src" => coherentRealization.obj (nerve I)
local notation "Dst" => discreteSimplicialCategory (Cat.of I)
set_option hygiene false in
local notation "TopBif" => (bifibrantObjects (⊤ : ObjectProperty A)).FullSubcategory
set_option hygiene false in
local notation "LiftBif" => ULift.{u} (BifibrantObject A)

set_option hygiene false in
set_option quotPrecheck false in
local notation "Base" => (SSet.uliftFunctor.{v,u}).obj (nerve I)

private theorem bifibrant_iff (X : A) : Bifibrant A X ↔ IsCofibrant X ∧ IsFibrant X :=
  and_congr (underlyingModel_isCofibrant_iff A X) (underlyingModel_isFibrant_iff A X)

private def toTop : EnrichedFunctor SSet.{u} (BifibrantCategory A) TopBif where
  obj X := ⟨X.val, trivial, (bifibrant_iff _).1 X.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id SSet.{u} A).map_comp x.val y.val z.val

private def forgetTop : EnrichedFunctor SSet.{u} TopBif A where
  obj X := X.obj
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id SSet.{u} A).map_comp x.obj y.obj z.obj

private def toTopNerve : ObjectPresentation.nerve.{u,v} (BifibrantCategory A) ⟶
    enrichedNerve.{u,v} TopBif where
  app _ := ↾fun σ ↦ σ.comp _ toTop
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
    HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _

private def decodeTop (p : Base ⟶ modelBifibrantNerve.{u,v,w} A) :
    EnrichedFunctor SSet.{u} Src TopBif :=
  (coherentAdjunctLarge
    (p ≫ (simplicialNerveEnrichmentULiftIso.{u,v} (ForgetEnrichment SSet.{u} LiftBif)).hom)).comp _
      liftToTopBifibrant

/-- The actual coherent adjunct of the original diagram, valued in the
original model category. -/
def coherentOf (p : Base ⟶ modelBifibrantNerve.{u,v,w} A) :
    EnrichedFunctorCategory SSet.{u} Src A :=
  EnrichedFunctorCategory.of ((decodeTop p).comp _ forgetTop)

private theorem coherentOf_selected (p : Base ⟶ modelBifibrantNerve.{u,v,w} A) :
    Selected (coherentOf p) :=
  fun x ↦ (bifibrant_iff _).2 ((decodeTop p).obj x).property.2

private theorem recover_original (p : Base ⟶ modelBifibrantNerve.{u,v,w} A) :
    diagram (realizedSimplexMap (nerve I)) (coherentOf p) (coherentOf_selected p) ≫
      toTopNerve ≫ (ambientNerveIso (A := A)).hom = p := by
  let B := LiftBif
  let e := simplicialNerveEnrichmentULiftIso.{u,v} (ForgetEnrichment SSet.{u} B)
  let q := p ≫ e.hom
  have h : diagram (realizedSimplexMap (nerve I)) (coherentOf p) (coherentOf_selected p) ≫
      toTopNerve = q ≫ (topBifibrantNerveIso (A := A)).inv := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    change ((diagram (realizedSimplexMap (nerve I)) (coherentOf p) (coherentOf_selected p)).app n x).comp _
      toTop = (q.app n x).comp _ liftToTopBifibrant
    rw [diagram_app, HigherToposTheory.EnrichedFunctor.comp_assoc]
    have ht : (restrictValues (coherentOf p) (coherentOf_selected p)).comp _ toTop =
        decodeTop p := by
      refine CategoryTheory.EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ ?_)
      simp only [EnrichedFunctor.comp, restrictValues, coherentOf, forgetTop,
        toTop, eqToHom_refl, Category.comp_id]
      rfl
    rw [ht]
    change ((realizedSimplexMap (nerve I)).app n x.down).comp _
      ((coherentAdjunctLarge q).comp _ liftToTopBifibrant) = _
    rw [← HigherToposTheory.EnrichedFunctor.comp_assoc,
      realizedSimplexMap_comp_coherentAdjunctLarge]
    rfl
  rw [← Category.assoc, h, Category.assoc]
  change q ≫ (topBifibrantNerveIso (A := A)).inv ≫
    (topBifibrantNerveIso (A := A)).hom ≫ e.inv = p
  simp only [Iso.inv_hom_id_assoc, q, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private def restricted (G : I ⥤ A) : EnrichedFunctorCategory SSet.{u} Src A :=
  (restriction A (coherentRealizationOrdinaryAugmentation I)).obj
    (EnrichedFunctorCategory.of (DiscreteIndex.enrich G))

private theorem restricted_selected (G : I ⥤ A)
    (hG : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j)) : Selected (restricted G) :=
  fun x ↦ (bifibrant_iff _).2 (hG ((coherentRealizationOrdinaryAugmentation I).obj x))

private theorem recover_strict (G : I ⥤ A) (hG : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j)) :
    diagram (realizedSimplexMap (nerve I)) (restricted G) (restricted_selected G hG) ≫
      toTopNerve ≫ (ambientNerveIso (A := A)).hom =
      bifibrantDiagramNerve (pointwiseBifibrantDiagram G hG) := by
  let P : ObjectProperty (EnrichedFunctorCategory SSet.{u} Dst A) :=
    fun F ↦ ∀ j, IsCofibrant (F.toEnrichedFunctor.obj j) ∧ IsFibrant (F.toEnrichedFunctor.obj j)
  let x : P.FullSubcategory := ⟨EnrichedFunctorCategory.of (DiscreteIndex.enrich G), hG⟩
  let b (F : P.FullSubcategory) (j : Dst) :
      bifibrantObjects (⊤ : ObjectProperty A) (F.obj.toEnrichedFunctor.obj j) :=
    ⟨trivial, F.property j⟩
  have hg := ordinaryDiagramNerve_ambient (I := I) b x
  change ordinaryDiagramNerve b x ≫ (ambientNerveIso (A := A)).hom =
    bifibrantDiagramNerve (pointwiseBifibrantDiagram (DiscreteIndex.forget (DiscreteIndex.enrich G)) _) at hg
  have hstrict {H : I ⥤ A} (e : H = G)
      (hH : ∀ j, IsCofibrant (H.obj j) ∧ IsFibrant (H.obj j)) :
      bifibrantDiagramNerve (pointwiseBifibrantDiagram H hH) =
        bifibrantDiagramNerve (pointwiseBifibrantDiagram G hG) := by
    subst H
    rfl
  rw [hstrict (DiscreteIndex.forget_enrich G) _] at hg
  rw [← hg, ← Category.assoc]
  congr 1
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  let ε := coherentRealizationOrdinaryAugmentation I
  let j := (realizedSimplexMap (nerve I)).app n z.down
  have hε : j.comp SSet.{u} ε = (nerveToDiscreteSimplicialNerve I).app n z.down := by
    have e : coherentRealizationAdjunction.homEquiv _ _ ε = nerveToDiscreteSimplicialNerve I :=
      Equiv.apply_symm_apply _ _
    rw [Adjunction.homEquiv_unit] at e
    exact congr($(e).app n z.down)
  change ((diagram (realizedSimplexMap (nerve I)) (restricted G)
    (restricted_selected G hG)).app n z).comp _ toTop =
      ((nerveToDiscreteSimplicialNerve I).app n z.down).comp _ (evaluatedDiagram b x)
  rw [diagram_app, HigherToposTheory.EnrichedFunctor.comp_assoc, ← hε,
    HigherToposTheory.EnrichedFunctor.comp_assoc]
  rfl

private theorem modelCondition (hA : IsSimplicialModelCategory.{u} A) :
    IsEnrichedModelCategory SSet.{u} A :=
  isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hA

private abbrev tensors (hA : IsSimplicialModelCategory.{u} A) := (modelCondition hA).tensored.some
private abbrev cotensors (hA : IsSimplicialModelCategory.{u} A) := (modelCondition hA).cotensored.some

/-- The actual output of the cofibrant strictification of the original
simplicial diagram. Its codomain is the original model category. -/
def cofibrantStrictification [HasColimitsOfSize.{u,u} A]
    (hA : IsSimplicialModelCategory.{u} A) (p : Base ⟶ modelBifibrantNerve.{u,v,w} A) :
    Result (coherentOf p) :=
  strictification (tensors hA) (cotensors hA)
    (((tensors hA).isLeftQuillenBifunctor_iff (cotensors hA)).1 ((modelCondition hA).tensor _))
    (coherentOf p) (fun x ↦ ((bifibrant_iff _).1 (coherentOf_selected p x)).1)

/-- A natural pointwise weak equivalence from the actual strict output to a
pointwise bifibrant diagram identifies that diagram with the original one
up to homotopy in the same bifibrant nerve. -/
theorem homotopic_of_bifibrantReplacement [HasColimitsOfSize.{u,u} A]
    (hA : IsSimplicialModelCategory.{u} A) (p : Base ⟶ modelBifibrantNerve.{u,v,w} A)
    {G : I ⥤ A} (hG : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j))
    (i : (cofibrantStrictification hA p).strict ⟶ G)
    (hi : ∀ j, WeakEquivalence (i.app j)) :
    AreHomotopic p (bifibrantDiagramNerve (pointwiseBifibrantDiagram G hG)) := by
  have sm7 := (isEnrichedModelCategory_iff_pullbackComparison.1 (modelCondition hA)).2.2
  obtain ⟨S, hS⟩ := (cofibrantStrictification hA p).exists_bifibrantSpan_of_weakReplacement
    (tensors hA) sm7 (fun x ↦ ((bifibrant_iff _).1 (coherentOf_selected p x)).2)
    i (fun j ↦ (hG j).2) hi
  let s := realizedSimplexMap (nerve I)
  have hMid : Selected S.apex := fun x ↦ (bifibrant_iff _).2 ⟨S.cofibrant_apex x, hS x⟩
  have hl := areHomotopic s hA hMid (coherentOf_selected p) S.left S.weak_left
  have hg := areHomotopic s hA hMid (restricted_selected G hG) S.right S.weak_right
  have h := (hl.symm.trans hg).comp_right (toTopNerve ≫ (ambientNerveIso (A := A)).hom)
  dsimp only [s] at h
  rwa [recover_original p, recover_strict G hG] at h

/-- A compatible replacement of the actual strict output yields a strict
pointwise bifibrant representative homotopic to the original diagram in
the same bifibrant nerve. -/
theorem exists_strict_of_compatibleReplacement [HasColimitsOfSize.{u,u} A]
    (hA : IsSimplicialModelCategory.{u} A) (p : Base ⟶ modelBifibrantNerve.{u,v,w} A)
    (hr : HasCompatibleReplacement (cofibrantStrictification hA p)) :
    ∃ (G : I ⥤ A) (hG : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j)),
      AreHomotopic p (bifibrantDiagramNerve (pointwiseBifibrantDiagram G hG)) := by
  obtain ⟨G, i, hG, hi⟩ := hr
  have hbf (j : I) : IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j) := by
    let := (cofibrantStrictification hA p).cofibrant j
    let := ((mem_trivialCofibrations_iff _).1 (hi j)).1
    exact ⟨isCofibrant_of_cofibration (i.app j), hG j⟩
  exact ⟨G, hbf, homotopic_of_bifibrantReplacement hA p hbf i
    (fun j ↦ ((mem_trivialCofibrations_iff _).1 (hi j)).2)⟩

/-- A functorial terminal replacement on the full subcategory of cofibrant
objects suffices for same-target strictification on any small ordinary index.
Its unit is a trivial cofibration and its values are fibrant. -/
theorem exists_strict_of_functorialFibrantReplacement [HasColimitsOfSize.{u,u} A]
    (hA : IsSimplicialModelCategory.{u} A) (p : Base ⟶ modelBifibrantNerve.{u,v,w} A)
    (R : CofibrantObject A ⥤ A) (η : CofibrantObject.ι ⟶ R)
    (hR : ∀ X, IsFibrant (R.obj X)) (hη : ∀ X, trivialCofibrations A (η.app X)) :
    ∃ (G : I ⥤ A) (hG : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j)),
      AreHomotopic p (bifibrantDiagramNerve (pointwiseBifibrantDiagram G hG)) := by
  let r := cofibrantStrictification hA p
  let K := (cofibrantObjects A).lift r.strict r.cofibrant
  exact exists_strict_of_compatibleReplacement hA p
    ⟨K ⋙ R, Functor.whiskerLeft K η, fun j ↦ hR (K.obj j), fun j ↦ hη (K.obj j)⟩

/-- Functorial trivial-cofibration/fibration factorization supplies the
compatible replacement by factoring the maps to the terminal object. -/
theorem exists_strict_of_functorialFactorization [HasColimitsOfSize.{u,u} A]
    (hA : IsSimplicialModelCategory.{u} A) (p : Base ⟶ modelBifibrantNerve.{u,v,w} A)
    (d : MorphismProperty.FunctorialFactorizationData (trivialCofibrations A) (fibrations A)) :
    ∃ (G : I ⥤ A) (hG : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j)),
      AreHomotopic p (bifibrantDiagramNerve (pointwiseBifibrantDiagram G hG)) :=
  exists_strict_of_functorialFibrantReplacement hA p
    (CofibrantObject.ι ⋙ EnrichedModel.replacement d)
    (Functor.whiskerLeft CofibrantObject.ι (EnrichedModel.toReplacement d))
    (fun X ↦ EnrichedModel.replacement_fibrant d X.obj)
    (fun X ↦ d.hi (EnrichedModel.arrowToTerminal.obj X.obj))

/-- A pointwise weak fibrant replacement of the actual strict output and a
pointwise weak cover by a strict bifibrant diagram identify the cover with
the original diagram up to homotopy in its bifibrant nerve. -/
theorem homotopic_of_bifibrantCover [HasColimitsOfSize.{u,u} A]
    (hA : IsSimplicialModelCategory.{u} A) (p : Base ⟶ modelBifibrantNerve.{u,v,w} A)
    {Q Y : I ⥤ A} (q : Q ⟶ Y)
    (hQ : ∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j))
    (hY : ∀ j, IsFibrant (Y.obj j)) (hq : ∀ j, WeakEquivalence (q.app j))
    (η : (cofibrantStrictification hA p).strict ⟶ Y)
    (hη : ∀ j, WeakEquivalence (η.app j)) :
    AreHomotopic p (bifibrantDiagramNerve (pointwiseBifibrantDiagram Q hQ)) := by
  let T := tensors hA
  let R := cotensors hA
  have hT := (T.isLeftQuillenBifunctor_iff R).1 ((modelCondition hA).tensor T)
  obtain ⟨i, hi⟩ := strictification_exists_weak_lift_of_fibrantCover T R hT (coherentOf p)
    (fun x ↦ ((bifibrant_iff _).1 (coherentOf_selected p x)).1)
    q (fun j ↦ (hQ j).2) hY hq η hη
  exact homotopic_of_bifibrantReplacement hA p hQ i hi

/-- For arbitrary ordinary indices, it suffices to give a bifibrant weak
cover of the chosen strict weak fibrant replacement of the weighted output. -/
theorem homotopic_of_bifibrantCover_of_weakFibrantReplacement
    [HasLimitsOfSize.{u,u} A] [HasColimitsOfSize.{u,u} A]
    (hA : IsSimplicialModelCategory.{u} A) (p : Base ⟶ modelBifibrantNerve.{u,v,w} A)
    {Q : I ⥤ A}
    (q : Q ⟶ (weakFibrantDiagramReplacement hA (cofibrantStrictification hA p).strict).target)
    (hQ : ∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j))
    (hq : ∀ j, WeakEquivalence (q.app j)) :
    AreHomotopic p (bifibrantDiagramNerve (pointwiseBifibrantDiagram Q hQ)) := by
  let r := weakFibrantDiagramReplacement hA (cofibrantStrictification hA p).strict
  exact homotopic_of_bifibrantCover hA p q hQ r.fibrant hq r.η r.weakEquivalence

end

end HigherToposTheory.OriginalOrdinaryStrictification
