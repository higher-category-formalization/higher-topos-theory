module

public import HigherToposTheory.Chapter7.CompletedHypercoverColimit
public import HigherToposTheory.Chapter7.CompletedStrictCocone
import HigherToposTheory.Chapter7.BoundedHypercoverProjectiveCofibrancy
import all HigherToposTheory.Chapter7.CompletedHypercoverColimit
import all HigherToposTheory.Chapter7.CompletedHypercoverProjection
import all HigherToposTheory.Chapter7.DerivedHypercoverColimit
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter4.CofinalUndercategories
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter4.OrdinaryEnrichedCoconeRecognition
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramCurrying
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter6.LocalModelStructure.StrictPresheafComparison

/-!
# The strict colimit cocone at a bounded hypercover

At each vertex of the bounded index, the actual strict Kan cocone has
the completed original presheaf as base and the completed original
colimit as apex. It is universal by the decoded stage's projective
cofibrancy.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial SimplicialSelfEnrichment HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality CoherentHypercoverIndex HypercoverIndex
open FilteredDiagonalBaseChange SliceClassification LocalModelStructure

noncomputable section

universe u

section FixedEvaluation

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialSelfEnrichment SSet.modelCategoryQuillen
open scoped HigherToposTheory.HypercoverExInfinity

open EnrichedFunctorCategory StrictSimplicialDiagrams
open DerivedHypercoverColimit HypercoverExInfinity CoherentHypercoverIndex HypercoverIndex
open LocalModelStructure RestrictionEquivalence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

attribute [local instance] diagramSimplicialEnrichment prodEnrichment kanQuillenModelCategory
attribute [local instance 4000] StrictDiagram.kanEnriched

variable {C : Type u} [SmallCategory C]

private abbrev atDiagram (P : Cᵒᵖ ⥤ SSet.{u}) (x : presheafIndex C) : EvaluationInput C :=
  (⟨(presheafToStrict C).obj P, trivial⟩, x)

private theorem strictEvaluation_atDiagram
    (P : Cᵒᵖ ⥤ SSet.{u}) {x y : presheafIndex C} :
    prod.lift (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} (atDiagram P x).1) (𝟙 (x ⟶[SSet.{u}] y)) ≫
      strictEvaluation.map (atDiagram P x) (atDiagram P y) =
        (presheafObj C P).map x y := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro f
  let i := prod.lift (CartesianMonoidalCategory.toUnit (x ⟶[SSet.{u}] y) ≫ eId SSet.{u} (atDiagram P x).1) (𝟙 _)
  change ((evaluate (presheafIndex C) ⊤ ⊤ (fun _ _ ↦ trivial)
    (prodFst SSet.{u} (AllStrict C) (presheafIndex C)) (siteProjection (C := C))).map
      (atDiagram P x) (atDiagram P y)).app n (i.app n f) = _
  rw [evaluate_map_app]
  let f₁ : (((atDiagram P x).1 ⟶[SSet.{u}] (atDiagram P x).1) ⨯ (x ⟶[SSet.{u}] y)) ⟶
      ((atDiagram P x).1 ⟶[SSet.{u}] (atDiagram P x).1) := prod.fst
  let f₂ : (((atDiagram P x).1 ⟶[SSet.{u}] (atDiagram P x).1) ⨯ (x ⟶[SSet.{u}] y)) ⟶
      (x ⟶[SSet.{u}] y) := prod.snd
  have h₁ : f₁.app n (i.app n f) = (eId SSet.{u} (atDiagram P x).1).app n PUnit.unit :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (prod.lift_fst (CartesianMonoidalCategory.toUnit (x ⟶[SSet.{u}] y) ≫ eId SSet.{u} (atDiagram P x).1) (𝟙 _)) n) f
  have h₂ : f₂.app n (i.app n f) = f :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (prod.lift_snd (CartesianMonoidalCategory.toUnit (x ⟶[SSet.{u}] y) ≫ eId SSet.{u} (atDiagram P x).1) (𝟙 _)) n) f
  let G := (presheafToStrict C).obj P
  have h := diagram_eHomEquiv_π (𝟙 G) x
  rw [component_id, eHomEquiv_id, eHomEquiv_id] at h
  have hp := ConcreteCategory.congr_hom (NatTrans.congr_app h n) PUnit.unit
  change compAt ((diagramEnrichedHomProjection G.toEnrichedFunctor G.toEnrichedFunctor x).app n
    (f₁.app n (i.app n f))) (((presheafObj C P).map x y).app n (f₂.app n (i.app n f))) = _
  rw [h₁, h₂]
  change compAt (((eId SSet.{u} G ≫ diagramEnrichedHomProjection G.toEnrichedFunctor
    G.toEnrichedFunctor x).app n) PUnit.unit) (((presheafObj C P).map x y).app n f) = _
  rw [hp]
  exact idAt_comp' (B := SSet.{u}) _

private theorem mergeUnits {M A B : SSet.{u}} (f : M ⟶ A) (g : M ⟶ B) :
    mergeMaps (f ≫ exInfinityUnit.app A) (g ≫ exInfinityUnit.app B) =
      prod.lift f g ≫ exInfinityUnit.app (A ⨯ B) := by
  apply (cancel_mono (prodComparison exInfinity A B)).mp
  apply prod.hom_ext
  · simp only [Category.assoc, prodComparison_fst, mergeMaps_fst]
    rw [← exInfinityUnit.naturality, Functor.id_map, prod.lift_fst_assoc]
  · simp only [Category.assoc, prodComparison_snd, mergeMaps_snd]
    rw [← exInfinityUnit.naturality, Functor.id_map, prod.lift_snd_assoc]

private theorem exInfinity_presheafObj_map (P : Cᵒᵖ ⥤ SSet.{u}) (x y : presheafIndex C) :
    exInfinityUnit.app (x ⟶[SSet.{u}] y) ≫ exInfinity.map ((presheafObj C P).map x y) ≫
      enrichedExpComparison exInfinity (P.obj x) (P.obj y) =
        (presheafObj C (P ⋙ exInfinity)).map x y := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro f
  let i : (𝟙_ SSet.{u}) ⟶ (x ⟶[SSet.{u}] y) :=
    { app _ := TypeCat.ofHom (fun _ ↦ f)
      naturality m k θ := by
        apply ConcreteCategory.hom_ext
        rintro ⟨⟩
        exact (discreteSimplicialHom_restrict (C := Cat.of Cᵒᵖ) θ f).symm }
  have hi : i ≫ (presheafObj C P).map x y = curry' (P.map f) := by
    apply SSet.hom_ext
    intro m
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    rfl
  have hi' : i ≫ (presheafObj C (P ⋙ exInfinity)).map x y = curry' (exInfinity.map (P.map f)) := by
    apply SSet.hom_ext
    intro m
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    rfl
  have hp : i ≫ (exInfinityUnit.app _ ≫ exInfinity.map ((presheafObj C P).map x y) ≫
      enrichedExpComparison exInfinity (P.obj x) (P.obj y)) =
        i ≫ (presheafObj C (P ⋙ exInfinity)).map x y := by
    have hn := exInfinityUnit.naturality i
    rw [Functor.id_map] at hn
    rw [reassoc_of% hn, ← Functor.map_comp_assoc, hi, hi', unitAtTerminal]
    exact enrichedExpComparison_curry' exInfinity (P.map f)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hp n) PUnit.unit

private theorem completedEvaluation_constant_map {J : GrothendieckTopology C} {X : C}
    (U : Index (ObjectClass.split J X)) {T : Type u} [EnrichedCategory SSet.{u} T]
    (β : EnrichedFunctor SSet.{u} T (presheafIndex C)) (x y : T) :
    let α := EnrichedOver.constant SSet.{u} T (complete U)
    (completedEvaluation α β).map x y =
      β.map x y ≫ (presheafObj C (U.obj.left ⋙ exInfinity)).map (β.obj x) (β.obj y) := by
  let P := U.obj.left
  let A : AllStrict C := ⟨(presheafToStrict C).obj P, trivial⟩
  let H := β.map x y
  let d : (x ⟶[SSet.{u}] y) ⟶ (A ⟶[SSet.{u}] A) := CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} A
  let α := EnrichedOver.constant SSet.{u} T (complete U)
  have hα : (α.comp SSet.{u} (enrichedFunctorTransport exInfinity strictDiagramProjection)).map x y =
      d ≫ exInfinityUnit.app (A ⟶[SSet.{u}] A) := by
    let R := enrichedFunctorTransport exInfinity
      (strictDiagramProjection (J := J) (X := X))
    change (CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u} (𝟙 (complete U))) ≫ R.map (complete U) (complete U) = _
    rw [eHomEquiv_id, Category.assoc, R.map_id]
    change CartesianMonoidalCategory.toUnit _ ≫ Functor.LaxMonoidal.ε exInfinity ≫ exInfinity.map (eId SSet.{u} A) =
      (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} A) ≫ exInfinityUnit.app _
    rw [← unitAtTerminal, Category.assoc]
    have he := exInfinityUnit.naturality (eId SSet.{u} A)
    rw [Functor.id_map] at he
    exact (congrArg (CartesianMonoidalCategory.toUnit (x ⟶[SSet.{u}] y) ≫ ·) he.symm).trans (Category.assoc _ _ _).symm
  change mergeMaps
      ((α.comp SSet.{u} (enrichedFunctorTransport exInfinity strictDiagramProjection)).map x y)
      (H ≫ exInfinityUnit.app _) ≫
    (exInfinity.map (strictEvaluation.map (atDiagram P (β.obj x)) (atDiagram P (β.obj y))) ≫
      enrichedExpComparison exInfinity (P.obj (β.obj x)) (P.obj (β.obj y))) = _
  rw [hα]
  erw [mergeUnits d H]
  let g := prod.lift (CartesianMonoidalCategory.toUnit (β.obj x ⟶[SSet.{u}] β.obj y) ≫ eId SSet.{u} A)
    (𝟙 (β.obj x ⟶[SSet.{u}] β.obj y))
  have hg : prod.lift d H = H ≫ g := by
    change prod.lift d H = H ≫ prod.lift _ _
    erw [prod.comp_lift, CartesianMonoidalCategory.comp_toUnit_assoc, Category.comp_id]
  rw [hg]
  have hn := exInfinityUnit.naturality g
  rw [Functor.id_map] at hn
  simp only [Category.assoc]
  erw [reassoc_of% hn, ← exInfinity.map_comp_assoc, strictEvaluation_atDiagram]
  exact congrArg (H ≫ ·) (exInfinity_presheafObj_map P (β.obj x) (β.obj y))

private theorem functionSpaceVertexEquiv_curry_app {A B D : SSet.{u + 1}} (e : A ⊗ B ⟶ D)
    (v : B _⦋0⦌) :
    (functionSpaceVertexEquiv A D).symm ((curry e).app (op ⦋0⦌) v) =
      CartesianMonoidalCategory.lift (𝟙 A) (SSet.const v) ≫ e := by
  rw [Equiv.symm_apply_eq]
  change _ = SSet.yonedaEquiv (curry
    (SemiCartesianMonoidalCategory.fst A (Δ[0] : SSet.{u + 1}) ≫ CartesianMonoidalCategory.lift (𝟙 A) (SSet.const v) ≫ e))
  have h : SSet.const v ≫ curry e =
      curry (SemiCartesianMonoidalCategory.fst A (Δ[0] : SSet.{u + 1}) ≫ CartesianMonoidalCategory.lift (𝟙 A) (SSet.const v) ≫ e) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
    have he : A ◁ (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ B) =
        SemiCartesianMonoidalCategory.fst A (Δ[0] : SSet.{u + 1}) ≫ CartesianMonoidalCategory.lift (𝟙 A) (SSet.const v) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const,
          CartesianMonoidalCategory.whiskerLeft_snd]
    rw [he, Category.assoc]
  rw [← h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]


end FixedEvaluation

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The site-universe bounded nerve lifted to the universe of spaces. -/
public abbrev boundedNerve :=
  (SSet.uliftFunctor.{u + 1, u}).obj (SmallBoundedIndex (ObjectClass.split J X))

/-- The lifted nerve of the site with its arrows reversed. -/
public abbrev siteOp := (SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op

/-- The original strict augmentation, read from the actual included vertex. -/
public def originalStage (x : boundedNerve J X _⦋0⦌) : Index (ObjectClass.split J X) :=
  simplicialNerveVertexEquiv (KanIndex (ObjectClass.split J X)) ((smallInclusion (ObjectClass.split J X)).app (op ⦋0⦌) x)

/-- The strict completed colimit cocone of the decoded stage over the lifted site opposite. -/
public def strictConeAt (x : boundedNerve J X _⦋0⦌) :
    simplicialJoin (siteOp (C := C)) (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} :=
  let U := (originalStage J X x).obj.left
  simplicialJoinBifunctor.map
      ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso C).inv ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
    strictKanCoconeNerve (completedStrictCocone U)
      (fun j ↦ kanComplex_exInfinity (U.obj j)) (kanComplex_exInfinity (colimit U))


private theorem fixedProjectionEvaluation_strict (U : Index (ObjectClass.split J X)) :
    CartesianMonoidalCategory.lift (𝟙 ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ)))
        (SSet.const ((simplicialNerveVertexEquiv (KanIndex (ObjectClass.split J X))).symm (complete U))) ≫
      completedProjectionEvaluation =
    strictKanDiagramNerve (U.obj.left ⋙ exInfinity)
      (fun T ↦ kanComplex_exInfinity (U.obj.left.obj T)) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro τ
  let P := U.obj.left ⋙ exInfinity
  let hP : ∀ T, (P.obj T).KanComplex := fun T ↦ kanComplex_exInfinity (U.obj.left.obj T)
  let β := (nerveToDiscreteSimplicialNerve Cᵒᵖ).app n τ.down
  let v := (simplicialNerveVertexEquiv (KanIndex (ObjectClass.split J X))).symm (complete U)
  with_unfolding_all change completedEvaluation ((SimplicialNerve (KanIndex (ObjectClass.split J X))).map (strictCmpToZero n) v) β =
    ordinaryChainSimplex (τ.down ⋙ strictKanDiagram P hP)
  have ha : (SimplicialNerve (KanIndex (ObjectClass.split J X))).map (strictCmpToZero n) v =
      EnrichedOver.constant SSet.{u} _ (complete U) := by
    change (SimplicialThickening.functor _).comp SSet.{u}
      (EnrichedOver.constant SSet.{u} _ (complete U)) = _
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    simp only [EnrichedFunctor.comp, EnrichedOver.constant, eqToHom_refl, Category.comp_id,
      CartesianMonoidalCategory.comp_toUnit_assoc]
  rw [ha]
  with_unfolding_all
    refine EnrichedFunctor.ext (C := SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))))
      (D := KanCat.{u}) SSet.{u} (fun x ↦ ?_) (fun x y ↦ ?_)
  · apply ObjectProperty.FullSubcategory.ext
    rfl
  rw [eqToHom_refl, Category.comp_id, completedEvaluation_constant_map]
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro p
  let p₀ : ComposableArrows (SimplicialThickening.Path x.as y.as) m.unop.len := p
  have hxy : x.as ≤ y.as := pathDownLE (i := x) (j := y) (p₀.obj 0)
  rw [ordinaryChainSimplex_map _ _ _ hxy]
  have hb := discreteNerveChain_map τ.down x y m p
  change ((presheafObj C P).map (β.obj x) (β.obj y)).app m ((β.map x y).app m p) = _
  rw [show (β.map x y).app m p = τ.down.map (homOfLE hxy) from hb]
  with_unfolding_all rfl

/-- The base of the strict cocone is the original projected presheaf as a
diagram over the whole site. -/
public theorem strictConeAt_base (x : boundedNerve J X _⦋0⦌) :
    SSet.functionSpaceVertexEquiv (siteOp (C := C)) spaces.{u}
        (colimitConeDiagram (strictConeAt J X x)) =
      (smallInclusion (ObjectClass.split J X) ≫ completedPresheafProjection).app (op ⦋0⦌) x := by
  let a := originalStage J X x
  let v := (smallInclusion (ObjectClass.split J X)).app (op ⦋0⦌) x
  let e := (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso C).inv
  have hv : (simplicialNerveVertexEquiv (KanIndex (ObjectClass.split J X))).symm (complete a) = v :=
    (simplicialNerveVertexEquiv (KanIndex (ObjectClass.split J X))).symm_apply_apply _
  apply (SSet.functionSpaceVertexEquiv (siteOp (C := C)) spaces.{u}).symm.injective
  rw [Equiv.symm_apply_apply, colimitConeDiagram, strictConeAt,
    ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  erw [strictKanCoconeNerve_base]
  change e ≫ strictKanDiagramNerve (a.obj.left ⋙ exInfinity) _ =
    (functionSpaceVertexEquiv _ _).symm
      (((pre e).app spaces.{u}).app (op ⦋0⦌)
        ((curry completedProjectionEvaluation).app (op ⦋0⦌) v))
  have h := functionSpaceVertexEquiv_curry_app
    (completedProjectionEvaluation (J := J) (X := X)) v
  rw [Equiv.symm_apply_eq] at h
  erw [h, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
  exact congrArg (e ≫ ·) (by simpa only [hv] using (fixedProjectionEvaluation_strict J X a).symm)

/-- The strict Kan cocone has the actual original strict colimit stage as apex
after the site-opposite chart and completion. -/
public theorem strictConeAt_apex (x : boundedNerve J X _⦋0⦌) :
    colimitConeApex (strictConeAt J X x) = (boundedToSpaces J X).app (op ⦋0⦌) x := by
  let a := originalStage J X x
  let U := a.obj.left
  let c := completedStrictCocone U
  rw [strictConeAt, colimitConeApex, ← Category.assoc, simplicialJoinInr_naturality,
    Category.id_comp, strictKanCoconeNerve, ← Category.assoc]
  have ha := DiscreteIndex.liftedRightConeIso_apex.{u, u + 1} Cᵒᵖ
  change simplicialJoinInr _ _ ≫
        (HigherToposTheory.liftedOrdinaryRightConeIso Cᵒᵖ).inv = _ at ha
  erw [ha, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, strictKanDiagramNerve_vertex]
  change spaces.ofKan ⟨c.pt, _⟩ =
    DerivedHypercoverColimit.toSpaces.app (op ⦋0⦌) ((smallInclusion (ObjectClass.split J X)).app (op ⦋0⦌) x)
  have hx : (simplicialNerveVertexEquiv (KanIndex (ObjectClass.split J X))).symm (complete a) =
      (smallInclusion (ObjectClass.split J X)).app (op ⦋0⦌) x :=
    (simplicialNerveVertexEquiv (KanIndex (ObjectClass.split J X))).symm_apply_apply _
  rw [← hx, DerivedHypercoverColimit.toSpaces_vertex]
  rfl

/-- At every bounded vertex, the unit of the completed family must be the
entire natural transformation on the original site supplied by the strict
Kan colimit cocone in the Book's presheaf chart. -/
def BoundedStrictCoconeReadback : Prop :=
  ∀ x : boundedNerve J X _⦋0⦌,
    (homEdge (boundedCompletedColimitHomotopy J X) x).edge =
      (colimitConeNatTransEdge (strictConeAt J X x)).edge

private theorem originalStage_eq_decode (x : boundedNerve J X _⦋0⦌) :
    ∃ i : BoundedSplitHypercover.Index J X, originalStage J X x = decode (ObjectClass.split J X) i := by
  let H := ObjectClass.split J X
  let y := (smallIndexIso H).hom.app (op ⦋0⦌) x
  have hy := (mem_fullSubcategory_obj_zero (IsCoded H) y.val).1 y.property
  obtain ⟨i, hi⟩ := hy
  refine ⟨i, ?_⟩
  change simplicialNerveVertex (complete (decode H i)) =
    (smallInclusion H).app (op ⦋0⦌) x at hi
  rw [originalStage, ← hi]
  exact (simplicialNerveVertexEquiv (KanIndex H)).apply_symm_apply _

/-- The cocone at every bounded vertex is universal. Its original stage is
one of the Book's decoded projectively cofibrant representatives. -/
public theorem isColimitDiagram_strictConeAt (x : boundedNerve J X _⦋0⦌) :
    IsColimitDiagram (strictConeAt J X x) := by
  let := kanQuillenModelCategory.{u}
  have h : IsProjectivelyCofibrant (originalStage J X x).obj.left := by
    obtain ⟨i, hi⟩ := originalStage_eq_decode J X x
    rw [hi]
    exact isProjectivelyCofibrant_decode i
  let e := (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso C)
  have hc := isColimitDiagram_completedStrictCocone (originalStage J X x).obj.left h
  exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) _).1 hc

end

end HigherToposTheory.HoyoisTestSpaceNaturality
