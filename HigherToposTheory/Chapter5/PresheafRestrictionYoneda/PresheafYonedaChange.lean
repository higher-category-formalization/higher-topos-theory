module

import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all HigherToposTheory.Chapter5.PresheafRestrictionAdjunction

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.presheaves

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private abbrev U := SSet.uliftFunctor.{u + 1, u}
private abbrev N := simplicialNerveFunctor.{u}
private abbrev D := realizationSingularCategory.{u}
private abbrev O := NativeCoherentOpposite.O
private abbrev P (A : SSet.{u}) := SimplicialCategoryProduct.obj (O (D A)) (D A)

private abbrev realizationSingularMap {A B : SSet.{u}} (f : A ⟶ B) : D A ⟶ D B :=
  cgSingularEnrichmentFunctor.map (topologicalCoherentRealization.map f)

private abbrev pairMap {A B : SSet.{u}} (f : A ⟶ B) : P A ⟶ P B :=
  SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom (realizationSingularMap f))
    (realizationSingularMap f)

private abbrev homLabel (A : SSet.{u}) :=
  coherentTwoVariableHom (D A) (rsKan A)

private abbrev homMap {A B : SSet.{u}} (f : A ⟶ B) (a : P A) :=
  (realizationSingularMap f).map a.1.unop a.2

set_option backward.isDefEq.respectTransparency false in
private theorem realizationSingularMap_comp_simplex {A B : SSet.{u}} (f : A ⟶ B)
    {a b c : D A} (d : SimplexCategoryᵒᵖ)
    (h : (a ⟶[SSet.{u}] b).obj d) (k : (b ⟶[SSet.{u}] c).obj d) :
    ((realizationSingularMap f).map a c).app d (cmp h k) =
      cmp (((realizationSingularMap f).map a b).app d h) (((realizationSingularMap f).map b c).app d k) :=
  congrArg (fun t : ((a ⟶[SSet.{u}] b) ⊗ (b ⟶[SSet.{u}] c)) ⟶
      ((realizationSingularMap f).obj a ⟶[SSet.{u}] (realizationSingularMap f).obj c) ↦
        t.app d (h, k)) ((realizationSingularMap f).map_comp a b c)

set_option backward.isDefEq.respectTransparency false in
private def homMapTransformation {A B : SSet.{u}} (f : A ⟶ B) :
    GradedNatTrans (𝟙_ (Center SSet.{u})) (homLabel A)
      ((pairMap f).comp SSet.{u} (homLabel B)) where
  app a := MonoidalClosed.curry' (homMap f a)
  naturality a b := by
    rw [RelativeNerve.kanComposition, RelativeNerve.kanComposition]
    apply uncurry_injective
    simp only [uncurry_natural_left]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨h, ⟨⟨⟩, r, s⟩⟩
    let F := realizationSingularMap f
    let X := homValue (D A) a
    let Y := homValue (D A) b
    let X' := homValue (D B) ((pairMap f).obj a)
    let Y' := homValue (D B) ((pairMap f).obj b)
    let m : X ⟶ X' := homMap f a
    let n : Y ⟶ Y' := homMap f b
    let Ha := MonoidalClosed.curry (homAction a b)
    let Hb := MonoidalClosed.curry (homAction ((pairMap f).obj a) ((pairMap f).obj b))
    change ((ihom.ev Y).app Y').app d
        ⟨((ihom.ev X).app Y).app d ⟨h, Ha.app d (r, s)⟩, (MonoidalClosed.curry' n).app d PUnit.unit⟩ =
      ((ihom.ev X').app Y').app d
        ⟨((ihom.ev X).app X').app d ⟨h, (MonoidalClosed.curry' m).app d PUnit.unit⟩,
          Hb.app d (((F.map b.1.unop a.1.unop).app d r), ((F.map a.2 b.2).app d s))⟩
    simp only [MonoidalClosed.curry', eval_curry, Ha, Hb, NatTrans.comp_app, ConcreteCategory.comp_apply]
    change n.app d (((ihom.ev X).app Y).app d ⟨h, Ha.app d (r, s)⟩) =
      ((ihom.ev X').app Y').app d
        ⟨m.app d h, Hb.app d ((F.map b.1.unop a.1.unop).app d r, (F.map a.2 b.2).app d s)⟩
    dsimp only [Ha, Hb]
    rw [eval_curry, eval_curry]
    change (F.map b.1.unop b.2).app d (cmp r (cmp h s)) =
      cmp ((F.map b.1.unop a.1.unop).app d r)
        (cmp ((F.map a.1.unop a.2).app d h) ((F.map a.2 b.2).app d s))
    rw [realizationSingularMap_comp_simplex, realizationSingularMap_comp_simplex]

set_option backward.isDefEq.respectTransparency false in
private theorem homMap_identity {A B : SSet.{u}} (f : A ⟶ B) (a : D A) :
    eId SSet.{u} a ≫ (realizationSingularMap f).map a a =
      eId SSet.{u} ((realizationSingularMap f).obj a) :=
  (realizationSingularMap f).map_id a

private abbrev collageLabel {A B : SSet.{u}} (f : A ⟶ B) :
    EnrichedFunctor SSet.{u} (simplicialCollage (pairMap f)) KanCat.{u} :=
  SimplicialEnrichedCollage.desc (pairMap f) (homLabel A) (homLabel B) (homMapTransformation f)

private def originalPair (A : SSet.{u}) : A.op ⊗ A ⟶ N.obj (P A) :=
  ((opFunctor.map (topUnit A) ≫ (reversedNerveIso (D A)).hom) ⊗ₘ topUnit A) ≫
    (coherentNerveProductIso (O (D A)) (D A)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem originalPair_simplex {A : SSet.{u}} (d : SimplexCategoryᵒᵖ) (s : (A.op ⊗ A).obj d) :
    (originalPair A).app d s =
      SimplicialCategoryProduct.pair
        ((opFunctor.map (topUnit A) ≫ (reversedNerveIso (D A)).hom).app d s.1)
        ((topUnit A).app d s.2) := by
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
  · change _ ≫ SimplicialCategoryProduct.π₁ _ _ = _ ≫ SimplicialCategoryProduct.π₁ _ _
    rw [SimplicialCategoryProduct.pair_π₁]
    have h : originalPair A ≫ N.map (SimplicialCategoryProduct.π₁ (O (D A)) (D A)) =
        fst A.op A ≫ (opFunctor.map (topUnit A) ≫ (reversedNerveIso (D A)).hom) := by
      rw [originalPair, Category.assoc, coherentNerveProductIso_π₁,
        CartesianMonoidalCategory.tensorHom_fst]
    exact congrArg (fun k : A.op ⊗ A ⟶ N.obj (O (D A)) ↦ k.app d s) h
  · change _ ≫ SimplicialCategoryProduct.π₂ _ _ = _ ≫ SimplicialCategoryProduct.π₂ _ _
    rw [SimplicialCategoryProduct.pair_π₂]
    have h : originalPair A ≫ N.map (SimplicialCategoryProduct.π₂ (O (D A)) (D A)) =
        snd A.op A ≫ topUnit A := by
      rw [originalPair, Category.assoc, coherentNerveProductIso_π₂,
        CartesianMonoidalCategory.tensorHom_snd]
    exact congrArg (fun k : A.op ⊗ A ⟶ N.obj (D A) ↦ k.app d s) h

set_option backward.isDefEq.respectTransparency false in
private theorem originalPair_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    originalPair A ≫ N.map (pairMap f) = (opFunctor.map f ⊗ₘ f) ≫ originalPair B := by
  have hf : topUnit A ≫ N.map (realizationSingularMap f) = f ≫ topUnit B :=
    (topologicalCoherentRealizationAdjunction.unit.naturality f).symm
  have hfop : (opFunctor.map (topUnit A) ≫ (reversedNerveIso (D A)).hom) ≫
      N.map (NativeCoherentOpposite.opHom (realizationSingularMap f)) =
        opFunctor.map f ≫ (opFunctor.map (topUnit B) ≫ (reversedNerveIso (D B)).hom) := by
    rw [Category.assoc, ← reverseNerve_naturality, ← Functor.map_comp_assoc, hf, Functor.map_comp,
      Category.assoc]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  change (originalPair A).app d s ≫ pairMap f =
    (originalPair B).app d ((opFunctor.map f).app d s.1, f.app d s.2)
  rw [originalPair_simplex, originalPair_simplex]
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
  · change _ ≫ SimplicialCategoryProduct.π₁ _ _ = _ ≫ SimplicialCategoryProduct.π₁ _ _
    simp only [pairMap, SimplicialCategoryProduct.map, Category.assoc,
      SimplicialCategoryProduct.pair_π₁, SimplicialCategoryProduct.pair_π₁_assoc]
    exact congrArg (fun k : A.op ⟶ N.obj (O (D B)) ↦ k.app d s.1) hfop
  · change _ ≫ SimplicialCategoryProduct.π₂ _ _ = _ ≫ SimplicialCategoryProduct.π₂ _ _
    simp only [pairMap, SimplicialCategoryProduct.map, Category.assoc,
      SimplicialCategoryProduct.pair_π₂, SimplicialCategoryProduct.pair_π₂_assoc]
    exact congrArg (fun k : A ⟶ N.obj (D B) ↦ k.app d s.2) hf

private theorem printedYonedaMap_originalPair (A : SSet.{u}) :
    U.map (originalPair A) ≫ liftedSimplicialNerveMap (homLabel A) = printedYonedaMap A := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨s⟩
  change ((originalPair A).app d s).comp SSet.{u} (homLabel A) =
    (printedYonedaMap A).app d (ULift.up s)
  rw [originalPair_simplex, printedYonedaMap_simplex]

private theorem liftedNerveMap_pre {C E : SmallSimplicialCategory.{u}} (k : C ⟶ E)
    (F : EnrichedFunctor SSet.{u} E KanCat.{u}) :
    U.map (N.map k) ≫ liftedSimplicialNerveMap F =
      liftedSimplicialNerveMap (k.comp SSet.{u} F) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨s⟩
  exact EnrichedFunctor.comp_assoc s k F

/-- The literal realization–singular Hom prism, before currying in the
opposite indexing variable. Its mixed arrows come from the Hom map of `f`. -/
def printedYonedaHomPrism {A B : SSet.{u}} (f : A ⟶ B) :
    (U.obj A.op ⊗ U.obj A) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  ((Functor.LaxMonoidal.μ U A.op A ≫ U.map (originalPair A)) ▷ _) ≫
    (liftCylinderIso.{u, u + 1} (N.obj (P A))).inv ≫
      U.map (coherentCollageCylinder (pairMap f)) ≫ liftedSimplicialNerveMap (collageLabel f)

private theorem endpoint_whisker {X Y : SSet.{u + 1}} (r : X ⟶ Y) (i : Fin 2) :
    coherentCylinderEndpoint X i ≫ (r ▷ (Δ[1] : SSet.{u + 1})) =
      r ≫ coherentCylinderEndpoint Y i := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [coherentCylinderEndpoint, SSet.comp_const]

private theorem endpoint₀_eq {X : SSet.{u}} : coherentCylinderEndpoint X 0 = SSet.ι₀ := rfl
private theorem endpoint₁_eq {X : SSet.{u}} : coherentCylinderEndpoint X 1 = SSet.ι₁ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem printedYonedaHomPrism_zero {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.ι₀ ≫ printedYonedaHomPrism f = MonoidalClosed.uncurry (printedYonedaEmbedding A) := by
  rw [printedYonedaEmbedding, uncurry_curry, printedYonedaHomPrism, ← endpoint₀_eq,
    ← Category.assoc, endpoint_whisker, endpoint₀_eq, Category.assoc,
    ← liftCylinderIso_ι₀]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← U.map_comp_assoc (SSet.ι₀ : N.obj (P A) ⟶ _), ← endpoint₀_eq, coherentCollageCylinder_source,
    liftedNerveMap_pre, SimplicialEnrichedCollage.sourceInclusion_comp_desc]
  simp only [printedYonedaMap_originalPair]

set_option backward.isDefEq.respectTransparency false in
theorem printedYonedaHomPrism_one {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.ι₁ ≫ printedYonedaHomPrism f =
      MonoidalClosed.uncurry (U.map f ≫ printedYonedaEmbedding B ≫ restrict f) := by
  rw [← Category.assoc, restrict_uncurry, uncurry_natural_left, printedYonedaEmbedding, uncurry_curry,
    printedYonedaHomPrism, ← endpoint₁_eq, ← Category.assoc, endpoint_whisker, endpoint₁_eq,
    Category.assoc, ← liftCylinderIso_ι₁]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← U.map_comp_assoc (SSet.ι₁ : N.obj (P A) ⟶ _), ← endpoint₁_eq, coherentCollageCylinder_target,
    U.map_comp, Category.assoc, liftedNerveMap_pre, SimplicialEnrichedCollage.targetInclusion_comp_desc]
  rw [← U.map_comp_assoc (originalPair A), originalPair_naturality, U.map_comp, Category.assoc,
    printedYonedaMap_originalPair, ← Functor.LaxMonoidal.μ_natural_assoc]
  simp only [oppositeLift, tensorHom_def, Category.assoc]

private abbrev homPrismAssoc (A : SSet.{u}) :=
  (α_ (U.obj A.op) (U.obj A) (Δ[1] : SSet.{u + 1})).inv

private theorem homPrismAssoc_endpoint (A : SSet.{u}) (i : Fin 2) :
    (U.obj A.op ◁ coherentCylinderEndpoint (U.obj A) i) ≫ homPrismAssoc A =
      coherentCylinderEndpoint (U.obj A.op ⊗ U.obj A) i := by
  unfold coherentCylinderEndpoint
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
  · simp [Category.assoc, SSet.comp_const]

/-- The source natural transformation on the original map, curried from the
two-variable realization–singular Hom prism. -/
def printedYonedaChange {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.Homotopy (printedYonedaEmbedding A) (U.map f ≫ printedYonedaEmbedding B ≫ restrict f) :=
  simplicialHomotopyOfCylinder (curry (homPrismAssoc A ≫ printedYonedaHomPrism f))
    (by
      rw [← curry_natural_left, ← Category.assoc, ← endpoint₀_eq, homPrismAssoc_endpoint,
        endpoint₀_eq, printedYonedaHomPrism_zero, curry_uncurry])
    (by
      rw [← curry_natural_left, ← Category.assoc, ← endpoint₁_eq, homPrismAssoc_endpoint,
        endpoint₁_eq, printedYonedaHomPrism_one, curry_uncurry])

set_option backward.isDefEq.respectTransparency false in
/-- Uncurrying retains the whole realization–singular prism on the original
contravariant and covariant indexing variables. -/
theorem printedYonedaChange_uncurry {A B : SSet.{u}} (f : A ⟶ B) :
    uncurry (printedYonedaChange f).h = homPrismAssoc A ≫ printedYonedaHomPrism f :=
  by rw [printedYonedaChange, simplicialHomotopyOfCylinder, uncurry_curry]

private abbrev originalPairObject {A : SSet.{u}} (y x : A _⦋0⦌) : P A :=
  (op (printedYonedaObject y), printedYonedaObject x)

private theorem const_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm x) y)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem originalPair_vertex {A : SSet.{u}} (y x : A _⦋0⦌) :
    (originalPair A).app (op ⦋0⦌) (opObjEquiv.symm y, x) =
      (coherentNerveVertexEquiv (P A)).symm (originalPairObject y x) := by
  apply (coherentNerveVertexEquiv (P A)).injective
  rw [Equiv.apply_symm_apply, originalPair_simplex, coherentNerveVertexEquiv_eval]
  let z : (Δ[0] : SSet.{u}).obj (op ⦋0⦌) := yonedaEquiv (𝟙 _)
  have hy := oppositeUnit_constant A y (op ⦋0⦌) z
  have hx := topUnit_const A x (op ⦋0⦌) z
  rw [const_zero] at hy hx
  change (opFunctor.map (topUnit A) ≫ (reversedNerveIso (D A)).hom).app (op ⦋0⦌)
    (opObjEquiv.symm y) = _ at hy
  change (topUnit A).app (op ⦋0⦌) x = _ at hx
  change (((opFunctor.map (topUnit A) ≫ (reversedNerveIso (D A)).hom).app (op ⦋0⦌)
    (opObjEquiv.symm y)).obj ⟨⟨0⟩⟩, ((topUnit A).app (op ⦋0⦌) x).obj ⟨⟨0⟩⟩) = _
  rw [hy, hx]
  rfl

private abbrev mixedEdgeAt {A B : SSet.{u}} (f : A ⟶ B) (y x : A _⦋0⦌) :=
  coherentCollageBridge (pairMap f) (originalPairObject y x)

set_option backward.isDefEq.respectTransparency false in
private theorem lift_vertical {X : SSet.{u}} (z : X _⦋0⦌) :
    lift (SSet.const (ULift.up z)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ (liftCylinderIso.{u, u + 1} X).inv =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
        U.map (lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u}))) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The component of the uncurried prism at the original pair of vertices
is the actual enriched collage bridge, labelled by the Hom map of `f`. -/
theorem printedYonedaHomPrism_vertical {A B : SSet.{u}} (f : A ⟶ B) (y x : A _⦋0⦌) :
    lift (SSet.const (printedYonedaEvaluationVertex y, ULift.up x)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        printedYonedaHomPrism f =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ U.map (mixedEdgeAt f y x).val ≫
        liftedSimplicialNerveMap (collageLabel f) := by
  let r := Functor.LaxMonoidal.μ U A.op A ≫ U.map (originalPair A)
  have hr : r.app (op ⦋0⦌) (printedYonedaEvaluationVertex y, ULift.up x) =
      ULift.up ((coherentNerveVertexEquiv (P A)).symm (originalPairObject y x)) := by
    change ULift.up ((originalPair A).app (op ⦋0⦌)
      ((Functor.LaxMonoidal.μ U A.op A).app (op ⦋0⦌)
        (printedYonedaEvaluationVertex y, ULift.up x)).down) = _
    rw [liftedProduct_apply]
    exact congrArg ULift.up (originalPair_vertex y x)
  have h : lift (SSet.const (printedYonedaEvaluationVertex y, ULift.up x)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      (r ▷ (Δ[1] : SSet.{u + 1})) =
        lift (SSet.const (ULift.up ((coherentNerveVertexEquiv (P A)).symm (originalPairObject y x)))) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp, hr]
    · simp
  rw [printedYonedaHomPrism, ← Category.assoc, h, ← Category.assoc,
    lift_vertical, Category.assoc, ← U.map_comp_assoc, coherentCollageCylinder_vertical]

/-- The edge labelling the actual vertical component acts on the original
realization–singular Hom by the enriched map of `f`. -/
theorem printedYonedaHomPrism_bridge {A B : SSet.{u}} (f : A ⟶ B) (y x : A _⦋0⦌) :
    SimplicialEnrichedCollage.mixedEdge (pairMap f) (originalPairObject y x) ≫
      (collageLabel f).map
        (SimplicialEnrichedCollage.source (pairMap f) (originalPairObject y x))
        (SimplicialEnrichedCollage.target (pairMap f) ((pairMap f).obj (originalPairObject y x))) =
      MonoidalClosed.curry' (homMap f (originalPairObject y x)) :=
  SimplicialEnrichedCollage.mixedEdge_desc (pairMap f) (homLabel A) (homLabel B)
    (homMapTransformation f) (originalPairObject y x)

set_option backward.isDefEq.respectTransparency false in
private theorem realizationSingularMap_object {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (realizationSingularMap f).obj (printedYonedaObject x) =
      printedYonedaObject (f.app (op ⦋0⦌) x) := by
  rw [← printedYonedaObject_unit, ← printedYonedaObject_unit, ← coherentNerveVertexEquiv_naturality]
  exact congrArg (fun k : A ⟶ N.obj (D B) ↦
    coherentNerveVertexEquiv (D B) (k.app (op ⦋0⦌) x))
    (topologicalCoherentRealizationAdjunction.unit.naturality f).symm

/-- The Hom component takes the original enriched identity to the identity
of the image of the same original vertex. -/
theorem printedYonedaHomPrism_identity {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    HEq ((homMap f (originalPairObject x x)).app (op ⦋0⦌) (printedYonedaIdentity x))
      (printedYonedaIdentity (f.app (op ⦋0⦌) x)) := by
  have h := homMap_identity f (printedYonedaObject x)
  change HEq ((eId SSet.{u} (printedYonedaObject x) ≫
    (realizationSingularMap f).map (printedYonedaObject x) (printedYonedaObject x)).app
      (op ⦋0⦌) PUnit.unit) _
  rw [h]
  have eqOfObj {a b : D B} (h : a = b) :
      HEq ((eId SSet.{u} a).app (op ⦋0⦌) PUnit.unit)
        ((eId SSet.{u} b).app (op ⦋0⦌) PUnit.unit) := by cases h; rfl
  exact eqOfObj (realizationSingularMap_object f x)

private def yonedaPrismShuffle (K T : SSet.{u + 1}) :
    (K ⊗ (Δ[1] : SSet.{u + 1})) ⊗ T ⟶ (K ⊗ T) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

private theorem yonedaPrismShuffle_endpoint (K T : SSet.{u + 1}) (i : Fin 2) :
    (coherentCylinderEndpoint K i ▷ T) ≫ yonedaPrismShuffle K T =
      coherentCylinderEndpoint (K ⊗ T) i := by
  unfold yonedaPrismShuffle coherentCylinderEndpoint
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp [SSet.comp_const]

private theorem yonedaPrismShuffle_comp (K T : SSet.{u + 1}) :
    extensionPrismShuffle K T ≫ yonedaPrismShuffle K T = (α_ K T (Δ[1] : SSet.{u + 1})).inv := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [extensionPrismShuffle, yonedaPrismShuffle]
  · simp [extensionPrismShuffle, yonedaPrismShuffle]

private abbrev originalCylinderTensorPushout {A B : SSet.{u}} (f : A ⟶ B) :=
  (tensorRight (U.obj A)).map_isPushout (LeftExtensionCylinder.isPushout (oppositeLift f))

private abbrev yonedaPrism {A B : SSet.{u}} (f : A ⟶ B) :=
  yonedaPrismShuffle (U.obj A.op) (U.obj A) ≫ printedYonedaHomPrism f

private abbrev yonedaTarget {A B : SSet.{u}} (f : A ⟶ B) :=
  uncurry (U.map f ≫ printedYonedaEmbedding B)

set_option backward.isDefEq.respectTransparency false in
private theorem yonedaPrism_timeOne {A B : SSet.{u}} (f : A ⟶ B) :
    (SSet.ι₁ ▷ U.obj A) ≫ yonedaPrism f = (oppositeLift f ▷ U.obj A) ≫ yonedaTarget f := by
  change (SSet.ι₁ ▷ U.obj A) ≫ yonedaPrismShuffle _ _ ≫ printedYonedaHomPrism f = _
  rw [← Category.assoc, ← endpoint₁_eq, yonedaPrismShuffle_endpoint, endpoint₁_eq,
    printedYonedaHomPrism_one, ← Category.assoc, restrict_uncurry]

/-- The Yoneda transition and the target representables, on the literal
time-one extension cylinder of the original lifted opposite map. -/
def printedYonedaExtensionFamily {A B : SSet.{u}} (f : A ⟶ B) :
    U.obj A ⟶ (ihom (LeftExtensionCylinder (oppositeLift f))).obj spaces.{u} :=
  curry ((originalCylinderTensorPushout f).desc (yonedaPrism f) (yonedaTarget f)
    (yonedaPrism_timeOne f))

@[reassoc]
theorem printedYonedaExtensionFamily_prism {A B : SSet.{u}} (f : A ⟶ B) :
    extensionPrismShuffle (U.obj A.op) (U.obj A) ≫
      (LeftExtensionCylinder.prismIn (oppositeLift f) ▷ U.obj A) ≫
        uncurry (printedYonedaExtensionFamily f) = uncurry (printedYonedaChange f).h := by
  rw [printedYonedaExtensionFamily, uncurry_curry]
  rw [show (LeftExtensionCylinder.prismIn (oppositeLift f) ▷ U.obj A) ≫
    (originalCylinderTensorPushout f).desc (yonedaPrism f) (yonedaTarget f) (yonedaPrism_timeOne f) =
      yonedaPrism f from (originalCylinderTensorPushout f).inl_desc ..]
  rw [printedYonedaChange_uncurry, ← Category.assoc, yonedaPrismShuffle_comp]

theorem printedYonedaExtensionFamily_source {A B : SSet.{u}} (f : A ⟶ B) :
    printedYonedaExtensionFamily f ≫ (pre (LeftExtensionCylinder.sourceIn (oppositeLift f))).app spaces.{u} =
      printedYonedaEmbedding A := by
  apply uncurry_injective
  rw [uncurry_pre_app, printedYonedaExtensionFamily, uncurry_curry,
    LeftExtensionCylinder.sourceIn, comp_whiskerRight_assoc]
  change (SSet.ι₀ ▷ U.obj A) ≫ (LeftExtensionCylinder.prismIn (oppositeLift f) ▷ U.obj A) ≫ _ = _
  rw [show (LeftExtensionCylinder.prismIn (oppositeLift f) ▷ U.obj A) ≫
    (originalCylinderTensorPushout f).desc (yonedaPrism f) (yonedaTarget f) (yonedaPrism_timeOne f) =
      yonedaPrism f from (originalCylinderTensorPushout f).inl_desc ..]
  change (SSet.ι₀ ▷ U.obj A) ≫ yonedaPrismShuffle _ _ ≫ printedYonedaHomPrism f = _
  rw [← Category.assoc, ← endpoint₀_eq, yonedaPrismShuffle_endpoint, endpoint₀_eq,
    printedYonedaHomPrism_zero]

theorem printedYonedaExtensionFamily_target {A B : SSet.{u}} (f : A ⟶ B) :
    printedYonedaExtensionFamily f ≫ (pre (LeftExtensionCylinder.targetIn (oppositeLift f))).app spaces.{u} =
      U.map f ≫ printedYonedaEmbedding B := by
  apply uncurry_injective
  rw [uncurry_pre_app, printedYonedaExtensionFamily, uncurry_curry]
  exact (originalCylinderTensorPushout f).inr_desc ..

end

end HigherToposTheory.presheaves
