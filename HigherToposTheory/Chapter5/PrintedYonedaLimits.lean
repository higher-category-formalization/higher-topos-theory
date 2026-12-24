module

public import HigherToposTheory.Chapter5.PrintedYoneda
public import HigherToposTheory.Chapter5.Presheaves
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter2.FiberInitialSections
import all HigherToposTheory.Chapter4.FiberwiseColimitExtensions
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategorySections
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiberNaturality
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProduct
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse

/-!
# Limit preservation by the printed Yoneda embedding

[HTT Proposition 5.1.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=338)
(April 9, 2017, printed pp. 320–321). The representable section criterion
works on the original simplicial shape. It identifies the section restriction
of each literal evaluation, and pointwise limit assembly then applies.

The fat-join fiber comparison is adapted from Book #913. It uses the
product-family section equivalence already available at this revision, and
only the sufficiency direction of pointwise assembly is needed.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory

noncomputable section

local instance (priority := 2000) printedYonedaLimitsEnrichment : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private abbrev embedding (A : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1,u}).obj A ⟶ (ihom (SSet.uliftFunctor.{u + 1,u}.obj A.op)).obj spaces.{u} :=
  curry (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1,u} A.op A ≫ printedYonedaMap A)

private abbrev sourceObject {A : SSet.{u}} (x : A _⦋0⦌) : realizationSingularCategory A :=
  RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso x

/-- Present the original category as the opposite nerve of the opposite
realization–singular category. -/
private def evaluationPresentation (A : SSet.{u}) :
    L.obj A ⟶ (N.obj (coherentYonedaLift (NativeCoherentOpposite.O (realizationSingularCategory A)))).op :=
  L.map (topUnit A ≫ N.map (NativeCoherentOpposite.toOpOpHom (realizationSingularCategory A)) ≫
      (reversedNerveIso (NativeCoherentOpposite.O (realizationSingularCategory A))).inv) ≫
    opFunctor.map (coherentYonedaLiftNerveIso (NativeCoherentOpposite.O (realizationSingularCategory A))).hom

private theorem evaluationPresentation_isCategoricalEquivalence (A : SSet.{u}) :
    SimplicialMap.IsCategoricalEquivalence (evaluationPresentation A) := by
  let B := realizationSingularCategory A
  let : IsIso (NativeCoherentOpposite.toOpOpHom B) :=
    inferInstanceAs (IsIso (NativeCoherentOpposite.involution.app B).inv)
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply categoricalEquivalences.comp_mem
  · apply categoricalEquivalences_uliftFunctor_map
    exact categoricalEquivalences.comp_mem _ _
      (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences
      (MorphismProperty.of_isIso _ _)
  · exact MorphismProperty.of_isIso _ _

private theorem liftProduct_apply {X Y : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (a : (L.obj X).obj d) (b : (L.obj Y).obj d) :
    (Functor.LaxMonoidal.μ L X Y).app d ⟨a, b⟩ = ULift.up (a.down, b.down) := by
  apply ULift.ext
  apply Prod.ext
  · exact congrArg ULift.down (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Functor.Monoidal.μ_fst L X Y) d) ⟨a, b⟩)
  · exact congrArg ULift.down (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Functor.Monoidal.μ_snd L X Y) d) ⟨a, b⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeUnit_constant (A : SSet.{u}) (x : A _⦋0⦌) (d : SimplexCategoryᵒᵖ)
    (s : (Δ[0] : SSet.{u}).obj d) :
    ((opFunctor.map (topUnit A) ≫ (reversedNerveIso (realizationSingularCategory A)).hom).app d
      ((SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ A.op).app d s)) =
      constantLabel (cosimplicialThickening.obj d.unop) (NativeCoherentOpposite.O (realizationSingularCategory A))
        (op (sourceObject x)) := by
  let e := SSet.stdSimplex.opIso (⦋0⦌)
  have h := LeanFormalizations.Quasicategories.opFunctor_map_const_vertex x
  have hs : (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ A.op) ≫
      opFunctor.map (topUnit A) ≫ (reversedNerveIso (realizationSingularCategory A)).hom =
      e.inv ≫ opFunctor.map ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ A) ≫ topUnit A) ≫
        (reversedNerveIso (realizationSingularCategory A)).hom := by
    rw [Functor.map_comp, h]
    simp [e]
  change ((SSet.const (opObjEquiv.symm x) ≫ opFunctor.map (topUnit A) ≫
    (reversedNerveIso (realizationSingularCategory A)).hom).app d) s = _
  rw [hs]
  change (reversedNerveIso (realizationSingularCategory A)).hom.app d
    (opObjEquiv.symm ((topUnit A).app d
      ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ A).app d
        (opObjEquiv (e.inv.app d s))))) = _
  rw [topUnit_const]
  change (NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
    (enrichedOppositeFunctor (constantLabel _ _ (sourceObject x))) = _
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun i j ↦ ?_)
  simp only [constantLabel, EnrichedOver.constant, enrichedOppositeFunctor, eHomEquiv_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem fixedSourceHom {D B : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) (a : B) (F : D ⟶ B) :
    (SimplicialCategoryProduct.pair (constantLabel D (NativeCoherentOpposite.O B) (op a)) F).comp SSet.{u}
      (coherentTwoVariableHom B hB) =
    (F ≫ NativeCoherentOpposite.toOpOpHom B).comp SSet.{u}
      (reverseKanLabel (presheafLabel (B := NativeCoherentOpposite.O B) (op a) (fun b ↦ hB a b.unop))) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  apply uncurry_injective
  simp only [uncurry_natural_left, uncurry_curry, coherentTwoVariableHom, reverseKanLabel, presheafLabel,
    coherentKanPresheafLabel, coherentRepresentableDiagram, NativeCoherentOpposite.toOpOpHom,
    EnrichedFunctor.comp, SimplicialCategoryProduct.pair, enrichedHomPresheaf]
  simp only [CategoryStruct.comp, EnrichedFunctor.comp]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨h, f⟩
  change cmp (idAt a d) (cmp h ((F.map x y).app d f)) =
    cmp h ((F.map x y).app d f)
  exact id_cmp _

private abbrev evalVertex {A : SSet.{u}} (x : A _⦋0⦌) : (L.obj A.op) _⦋0⦌ :=
  ULift.up (opObjEquiv.symm x)

set_option backward.isDefEq.respectTransparency false in
private theorem evaluationPresentation_op (A : SSet.{u}) :
    opFunctor.map (evaluationPresentation A) ≫ (opFunctorCompOpFunctorIso.app _).hom =
      opFunctor.map (L.map (topUnit A ≫
        N.map (NativeCoherentOpposite.toOpOpHom (realizationSingularCategory A)) ≫
        (reversedNerveIso (NativeCoherentOpposite.O (realizationSingularCategory A))).inv)) ≫
      (opFunctorCompOpFunctorIso.app (L.obj (N.obj (NativeCoherentOpposite.O
        (realizationSingularCategory A))))).hom ≫ (coherentYonedaLiftNerveIso _).hom := by
  rw [evaluationPresentation, Functor.map_comp, Category.assoc]
  let f := (coherentYonedaLiftNerveIso (NativeCoherentOpposite.O (realizationSingularCategory A))).hom
  have hf := opFunctorCompOpFunctorIso.hom.naturality f
  change opFunctor.map (opFunctor.map f) ≫ _ = _ ≫ f at hf
  exact congrArg (opFunctor.map (L.map _) ≫ ·) hf

set_option backward.isDefEq.respectTransparency false in
private theorem embedding_evaluation {A : SSet.{u}} (x : A _⦋0⦌) :
    embedding A ≫ evalAtVertex (evalVertex x) spaces.{u} =
      coherentCovariantYonedaDiagram (evaluationPresentation A) (op (sourceObject x))
        (fun b ↦ rsKan A _ b.unop) := by
  let B := realizationSingularCategory A
  let a := sourceObject x
  let e := simplicialNerveOppositeIso KanCat.{u}
  let G := presheafLabel (B := NativeCoherentOpposite.O B) (op a) (fun b ↦ rsKan A a b.unop)
  let : opFunctor.IsEquivalence := opEquivalence.isEquivalence_functor
  apply opFunctor.map_injective
  apply (cancel_mono e.hom).1
  rw [coherentCovariantYonedaDiagram_op, evaluationPresentation_op]
  simp only [Category.assoc]
  rw [liftedRepresentableNerve]
  apply (cancel_mono e.inv).1
  rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let y := (opObjEquiv s).down
  let w := (topUnit A).app d y
  let r := reversedNerveIso (NativeCoherentOpposite.O B)
  let F := opObjEquiv (r.inv.app d (w ≫ NativeCoherentOpposite.toOpOpHom B))
  apply opObjEquiv.injective
  change ((embedding A ≫ evalAtVertex (evalVertex x) spaces.{u}).app d (ULift.up y)) =
    opObjEquiv (e.inv.app d (F.comp SSet.{u} G))
  rw [comp_evalAtVertex, embedding, uncurry_curry]
  change (printedYonedaMap A).app d ((Functor.LaxMonoidal.μ L A.op A).app d
      ⟨(SSet.const (X := L.obj A) (evalVertex x)).app d (ULift.up y), ULift.up y⟩) = _
  rw [liftProduct_apply, printedYonedaMap_simplex, inverseOppositeNerve_comp]
  let t : (Δ[0] : SSet.{u}).obj d :=
    (SSet.const (SSet.yonedaEquiv (𝟙 Δ[0]))).app d y
  change (SimplicialCategoryProduct.pair
    ((opFunctor.map (topUnit A) ≫ (reversedNerveIso B).hom).app d
      ((SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ A.op).app d t)) w).comp
    SSet.{u} (coherentTwoVariableHom B (rsKan A)) = _
  rw [oppositeUnit_constant]
  have hF : r.hom.app d (opObjEquiv.symm F) = w ≫ NativeCoherentOpposite.toOpOpHom B := by
    dsimp only [F]
    rw [Equiv.symm_apply_apply, Iso.inv_hom_id_app_apply]
  change _ = (r.hom.app d (opObjEquiv.symm F)).comp SSet.{u} (reverseKanLabel G)
  rw [hF]
  exact fixedSourceHom (rsKan A) a w

set_option backward.isDefEq.respectTransparency false in
private theorem covariantYoneda_precomp {B : SmallSimplicialCategory.{u}}
    {S T : SSet.{u + 1}} (f : T ⟶ S) (i : S ⟶ (N.obj (coherentYonedaLift B)).op)
    (a : B) (h : ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex) :
    f ≫ coherentCovariantYonedaDiagram i a h = coherentCovariantYonedaDiagram (f ≫ i) a h := by
  let : opFunctor.IsEquivalence := opEquivalence.isEquivalence_functor
  apply opFunctor.map_injective
  apply (cancel_mono (simplicialNerveOppositeIso KanCat.{u}).hom).1
  rw [Functor.map_comp, Category.assoc, coherentCovariantYonedaDiagram_op,
    coherentCovariantYonedaDiagram_op, Functor.map_comp]
  simp only [Category.assoc]

/-- Evaluation of the actual image cone is limiting at each original
presheaf parameter. The comparison uses the restriction of sections of the
representable left fibration along the given cone and its base. -/
theorem isLimitDiagram_printedYoneda_evaluation {A : SSet.{u}} {K : SSet.{u + 1}}
    [A.Quasicategory] (q : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{u + 1,u}).obj A)
    (hq : IsLimitDiagram q) (x : (SSet.uliftFunctor.{u + 1,u}.obj A.op) _⦋0⦌) :
    IsLimitDiagram (q ≫
      curry (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1,u} A.op A ≫ printedYonedaMap A) ≫
      evalAtVertex x spaces.{u}) := by
  let y : A _⦋0⦌ := opObjEquiv x.down
  have hx : x = evalVertex y := by
    apply ULift.ext
    exact (Equiv.symm_apply_apply opObjEquiv x.down).symm
  change IsLimitDiagram (q ≫ embedding A ≫ evalAtVertex x spaces.{u})
  rw [hx, embedding_evaluation]
  let i := evaluationPresentation A
  let B := NativeCoherentOpposite.O (realizationSingularCategory A)
  let a : B := op (sourceObject y)
  let h : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex := fun b ↦ rsKan A _ b.unop
  let D := (N.obj (coherentYonedaLift B)).op
  have he := covariantYoneda_precomp q i a h
  change IsLimitDiagram (q ≫ coherentCovariantYonedaDiagram i a h)
  apply (congrArg (fun c : simplicialLeftCone K ⟶ spaces.{u} ↦ IsLimitDiagram c) he).mpr
  let p := simplicialUndercategoryProjection
    (SSet.const (coherentCovariantYonedaVertex a) : (Δ[0] : SSet.{u + 1}) ⟶ D)
  have hD : ∀ b c : coherentYonedaLift B, (b ⟶[SSet.{u + 1}] c).KanComplex := fun b c ↦
    (kanComplex_ulift_iff _).2 (rsKan A c.down.unop b.down.unop)
  let : (N.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift B)) _ _ hD
  let : D.Quasicategory := quasicategory_op
  let : (L.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  have hi : IsLimitDiagram (q ≫ i) :=
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (evaluationPresentation_isCategoricalEquivalence A) q).2 hq
  have ht := (isLimitDiagram_iff_representableSectionRestriction (q ≫ i)).1 hi
    (coherentCovariantYonedaVertex a)
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hpb := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback pointedSpacesProjection (coherentCovariantYonedaDiagram (q ≫ i) a h))
    leftFibrations_pointedSpacesProjection
  have e := coherentCovariantYonedaDiagramIso (q ≫ i) a h
  exact (isLimitDiagram_iff_classifiedSectionRestriction _ _ (LeftFibrationCovariantZigzag.of_iso e hpb)).2
    ((sectionRestriction_iff_baseChange hp (q ≫ i) (simplicialLeftConeDiagram.app K)).1 ht)

section Pointwise

open ParametrizedFatUndercategory

variable {K S D P Q : SSet.{u}}

private abbrev relativeProductDiagram (p : K ⟶ (ihom S).obj D) := parameterHomEquiv S K D p

private theorem sectionComparison_precomp (p : K ⟶ (ihom S).obj D) (i : P ⟶ Q)
    (a : Q ⟶ fatUndercategory p) :
    sectionSpaceHomComparison p P (i ≫ a) = i ≫ sectionSpaceHomComparison p Q a := by
  apply (sectionSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [sectionSpaceHomComparison_family, sectionSpaceHomEquiv_comp_parameter,
    sectionSpaceHomComparison_family, sectionHomEquiv_precomp]
  change (β_ S P).hom ≫ (i ▷ S) ≫ (sectionHomEquiv p Q a).left =
    (S ◁ i) ≫ (β_ S Q).hom ≫ (sectionHomEquiv p Q a).left
  have heb : (β_ S P).hom ≫ (i ▷ S) = (S ◁ i) ≫ (β_ S Q).hom := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  simpa only [Category.assoc] using congrArg (· ≫ (sectionHomEquiv p Q a).left) heb

private def productFatConeIso (p : K ⟶ (ihom S).obj D) :
    fatUndercategory p ≅ sectionSpace (obj (relativeProductDiagram p)).hom (𝟙 S) where
  hom := sectionSpaceHomComparison p _ (𝟙 _)
  inv := (sectionSpaceHomComparison p _).symm (𝟙 _)
  hom_inv_id := by
    apply (sectionSpaceHomComparison p _).injective
    rw [sectionComparison_precomp, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← sectionComparison_precomp, Category.comp_id, Equiv.apply_symm_apply]

private def fatConeSection (p : K ⟶ (ihom S).obj D)
    (a : (Δ[0] : SSet.{u}) ⟶ fatUndercategory p) :
    Over.mk (𝟙 S) ⟶ obj (relativeProductDiagram p) :=
  (Over.homMk (lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S)) (lift_snd _ _) :
    Over.mk (𝟙 S) ⟶ constantShape Δ[0] S) ≫ sectionHomEquiv p Δ[0] a

private theorem sectionHomEquiv_point (p : K ⟶ (ihom S).obj D)
    (a : (Δ[0] : SSet.{u}) ⟶ fatUndercategory p) :
    sectionHomEquiv p Δ[0] a =
      (Over.homMk (snd (Δ[0] : SSet.{u}) S) (Category.comp_id _) :
        constantShape Δ[0] S ⟶ Over.mk (𝟙 S)) ≫ fatConeSection p a := by
  apply Over.OverMorphism.ext
  change _ = snd Δ[0] S ≫ lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S) ≫ _
  have h : snd (Δ[0] : SSet.{u}) S ≫ lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  rw [← Category.assoc, h, Category.id_comp]

private theorem productFatConeIso_vertex (p : K ⟶ (ihom S).obj D)
    (a : (Δ[0] : SSet.{u}) ⟶ fatUndercategory p) :
    (productFatConeIso p).hom.app (op ⦋0⦌) (SSet.yonedaEquiv a) =
      sectionVertex (obj (relativeProductDiagram p)).hom (fatConeSection p a).left (Over.w _) := by
  rw [← SSet.yonedaEquiv_comp]
  have ha : a ≫ (productFatConeIso p).hom = sectionSpaceHomComparison p Δ[0] a := by
    change a ≫ sectionSpaceHomComparison p _ (𝟙 _) = _
    rw [← sectionComparison_precomp, Category.comp_id]
  rw [ha]
  unfold sectionVertex
  congr 1
  apply (sectionSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [sectionSpaceHomComparison_family, Equiv.apply_symm_apply]
  rw [sectionHomEquiv_point]
  change (β_ S Δ[0]).hom ≫ snd (Δ[0] : SSet.{u}) S ≫ (fatConeSection p a).left = _
  rw [← Category.assoc, braiding_hom_snd]

private abbrev point := (Δ[0] : SSet.{u})

private abbrev atVertex (A : SSet.{u}) (s : point.{u} ⟶ S) : A ⟶ A ⊗ S :=
  lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A ≫ s)

open RelativeFatJoin in
private theorem constantFatJoin_baseChange (K A : SSet.{u}) (s : point.{u} ⟶ S) :
    let L := constantShape K S
    let R := constantShape A S
    let F := Over.pullback s
    (RelativeFatJoin.baseChangeIso L R s).hom.left ≫ pullback.fst (RelativeFatJoin.obj L R).hom s ≫
        (constantFatJoinIso K A S).hom.left =
      (RelativeFatJoin.terminalIso (F.obj L) (F.obj R) stdSimplex.isTerminalObj₀).hom ≫
        fatJoin.map (constantShapeVertexIso K s).hom (constantShapeVertexIso A s).hom ≫
        atVertex (fatJoin K A) s := by
  dsimp only
  have leftLeg := congrArg (·.left) (inl_baseChangeIso (constantShape K S) (constantShape A S) s)
  have rightLeg := congrArg (·.left) (inr_baseChangeIso (constantShape K S) (constantShape A S) s)
  have leftProd := congrArg (·.left) (inl_constantFatJoinIso_hom K A S)
  have rightProd := congrArg (·.left) (inr_constantFatJoinIso_hom K A S)
  have midProd := congrArg (·.left) (middle_constantFatJoinHom K A S)
  simp only [Over.comp_left, inlOver_left, inrOver_left] at leftLeg rightLeg
  simp only [Over.comp_left, inlOver_left, inrOver_left, constantShapeMap_left] at leftProd rightProd
  simp only [Over.comp_left, middleOver_left, constantShapeMap_left,
    cylinderOverToProduct, Over.homMk_left] at midProd
  change middle _ _ ≫ (constantFatJoinIso K A S).hom.left = _ at midProd
  apply CartesianMonoidalCategory.hom_ext
  · apply RelativeFatJoin.hom_ext
    · simp only [Category.assoc, reassoc_of% leftLeg, Over.pullback_map_left,
        pullback.lift_fst_assoc, inlOver_left, reassoc_of% leftProd, whiskerRight_fst,
        inl_terminalIso_assoc, fatJoin.inl_map, atVertex, lift_fst,
        Category.comp_id, constantShapeVertexIso]
    · simp only [Category.assoc, middle_baseChangeIso_assoc, Over.pullback_map_left,
        pullback.lift_fst_assoc, middleOver_left]
      simp only [reassoc_of% midProd, whiskerRight_fst, middle_terminalIso_assoc,
        fatJoin.cylinder_map, atVertex, lift_fst, Category.comp_id]
      suffices h : (cylinderBaseChangeIso (constantShape K S) (constantShape A S) s).hom ≫
          pullback.fst (cylinderOver (constantShape K S) (constantShape A S)).hom s ≫
            (cylinderProductIso K A S).hom ≫ fst ((K ⊗ A) ⊗ Δ[1]) S =
          (pairsTerminalIso ((Over.pullback s).obj (constantShape K S))
            ((Over.pullback s).obj (constantShape A S)) stdSimplex.isTerminalObj₀).hom ▷ Δ[1] ≫
              (((constantShapeVertexIso K s).hom ⊗ₘ (constantShapeVertexIso A s).hom) ▷ Δ[1]) from
        by simpa only [Category.assoc] using congrArg (· ≫ fatJoinCylinder K A) h
      have hcy := cylinderBaseChangeIso_fst (constantShape K S) (constantShape A S) s
      change _ ≫ pullback.fst (cylinderProjection (constantShape K S) (constantShape A S)) s = _ at hcy
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [cylinderProductIso, swapMiddleIso, pairOverIso, pairCoordinates, constantShapeVertexIso,
            reassoc_of% hcy, pairsTerminalIso, pairsToProduct]
          exact congrArg (fst _ _ ≫ ·) (pairsBaseChangeIso_fst_first_assoc _ _ _ _)
        · simp [cylinderProductIso, swapMiddleIso, pairOverIso, pairCoordinates, constantShapeVertexIso,
            reassoc_of% hcy, pairsTerminalIso, pairsToProduct]
          exact congrArg (fst _ _ ≫ ·) (pairsBaseChangeIso_fst_second_assoc _ _ _ _)
      · simp [cylinderProductIso, swapMiddleIso, reassoc_of% hcy]
    · simp only [Category.assoc, reassoc_of% rightLeg, Over.pullback_map_left,
        pullback.lift_fst_assoc, inrOver_left, reassoc_of% rightProd, whiskerRight_fst,
        inr_terminalIso_assoc, fatJoin.inr_map, atVertex, lift_fst,
        Category.comp_id, constantShapeVertexIso]
  · have w := Over.w (constantFatJoinIso K A S).hom
    change _ ≫ snd (fatJoin K A) S = (RelativeFatJoin.obj _ _).hom at w
    simp only [Category.assoc, w, pullback.condition, atVertex, lift_snd]
    simp only [← Category.assoc _ _ s]
    exact congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)

set_option maxHeartbeats 500000 in
open RelativeFatJoin in
private theorem evaluatedRelativeFatCone (p : K ⟶ (ihom S).obj D)
    (a : (Δ[0] : SSet.{u}) ⟶ fatUndercategory p)
    (z : (constantShape (Δ[0] : SSet.{u}) S).left _⦋0⦌) :
    let s := (constantShape (Δ[0] : SSet.{u}) S).hom.app (op ⦋0⦌) z
    let t := (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
    restrictExtension (extend (relativeProductDiagram p) (sectionHomEquiv p Δ[0] a)) z ≫
        (constantShapeVertexIso D t).hom =
      fatJoin.map (constantShapeVertexIso K t).hom (𝟙 (Δ[0] : SSet.{u})) ≫
        (fatUndercategoryHomEquiv p Δ[0] a).val ≫ evalAtVertex s D := by
  dsimp only
  let s := (constantShape (Δ[0] : SSet.{u}) S).hom.app (op ⦋0⦌) z
  let t := (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  let J := constantShape K S
  let R := constantShape (Δ[0] : SSet.{u}) S
  let Y := constantShape D S
  let F := Over.pullback t
  let T := Over.mk (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}))
  let e := RelativeFatJoin.terminalIso (F.obj J) T stdSimplex.isTerminalObj₀
  let f := (fatUndercategoryHomEquiv p Δ[0] a).val
  let g := parameterHomEquiv S _ D f
  have hpt : (vertexLift z).left ≫ (constantShapeVertexIso (Δ[0] : SSet.{u}) t).hom = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [extend_sectionHomEquiv]
  change (e.inv ≫ (mapRight (F.obj J) T (vertexLift z)).left ≫
    (RelativeFatJoin.baseChangeIso J R t).hom.left ≫
    ((Over.pullback t).map ((constantFatJoinIso K Δ[0] S).hom ≫ g)).left) ≫
      pullback.fst Y.hom t ≫ fst D S = _
  have hp := Over.pullback_map_left t (RelativeFatJoin.obj J R)
    (k := (constantFatJoinIso K Δ[0] S).hom ≫ g)
  have hpFst : ((Over.pullback t).map ((constantFatJoinIso K Δ[0] S).hom ≫ g)).left ≫
      pullback.fst Y.hom t =
        pullback.fst (RelativeFatJoin.obj J R).hom t ≫
          ((constantFatJoinIso K Δ[0] S).hom ≫ g).left :=
    (congrArg (· ≫ pullback.fst Y.hom t) hp).trans (pullback.lift_fst _ _ _)
  have hb := constantFatJoin_baseChange K (Δ[0] : SSet.{u}) t
  simp only [Category.assoc]
  erw [reassoc_of% hpFst]
  simp only [Over.comp_left, Category.assoc]
  dsimp only at hb
  rw [reassoc_of% hb]
  have hm := mapRight_terminalIso stdSimplex.isTerminalObj₀ (F.obj J) (vertexLift z)
  rw [reassoc_of% hm, e.inv_hom_id_assoc, ← fatJoin.map_comp_assoc, Category.id_comp, hpt]
  rw [parameterHomEquiv_left_fst, comp_evalAtVertex, ← Category.assoc (atVertex _ _) (β_ _ _).hom]
  congr 2

private theorem evaluatedRelativeDiagram (p : K ⟶ (ihom S).obj D) (s : S _⦋0⦌) :
    vertexDiagram (relativeProductDiagram p) s ≫ (constantShapeVertexIso D (SSet.const s)).hom =
      (constantShapeVertexIso K (SSet.const s)).hom ≫ p ≫ evalAtVertex s D := by
  let t := (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  let F := Over.pullback t
  let g := relativeProductDiagram p
  change (F.map g).left ≫ pullback.fst (constantShape D S).hom t ≫ fst D S =
    (pullback.fst (constantShape K S).hom t ≫ fst K S) ≫ p ≫ evalAtVertex s D
  have hp := Over.pullback_map_left t (constantShape K S) (k := g)
  have hfst : (F.map g).left ≫ pullback.fst (constantShape D S).hom t =
      pullback.fst (constantShape K S).hom t ≫ g.left :=
    (congrArg (· ≫ pullback.fst (constantShape D S).hom t) hp).trans (pullback.lift_fst _ _ _)
  rw [← Category.assoc, hfst, Category.assoc, parameterHomEquiv_left_fst,
    Category.assoc, comp_evalAtVertex]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, braiding_hom_fst, lift_fst]
    change pullback.fst (snd K S) t ≫ snd K S = _
    rw [pullback.condition, ← Category.assoc]
    change pullback.snd (snd K S) t ≫ t =
      (pullback.fst (snd K S) t ≫ fst K S ≫ stdSimplex.isTerminalObj₀.from K) ≫ t
    exact congrArg (· ≫ t) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · simp

private theorem fatCone_fiberInitial {p : K ⟶ (ihom S).obj D} [D.Quasicategory]
    (a : (Δ[0] : SSet.{u}) ⟶ fatUndercategory p)
    (ha : ∀ s : S _⦋0⦌, SimplicialMap.IsHInitial
      (SSet.yonedaEquiv (a ≫ fatUndercategoryPostcomp p (evalAtVertex s D)))) :
    ∀ s : S _⦋0⦌, IsFiberInitial (obj (relativeProductDiagram p)).hom
      ((fatConeSection p a).left.app (op ⦋0⦌) s) := by
  let hp := isCartesianFibration_productSnd D S
  have hv := (isFiberwiseColimitExtension_iff hp (sectionHomEquiv p Δ[0] a)).1 (by
    intro z
    let s := (constantShape (Δ[0] : SSet.{u}) S).hom.app (op ⦋0⦌) z
    let t : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
    let eK := constantShapeVertexIso K t
    let eD := constantShapeVertexIso D t
    let v := vertexDiagram (relativeProductDiagram p) s
    have h : eK.inv ≫ v ≫ eD.hom = p ≫ evalAtVertex s D := by
      rw [evaluatedRelativeDiagram, eK.inv_hom_id_assoc]
    let e := fatUndercategoryIsoOfDiagramIso v eK.symm eD h
    let b := (fatUndercategorySimplexEquiv v ⦋0⦌).symm
      ⟨restrictExtension (homEquiv _ _ (sectionHomEquiv p Δ[0] a)).val z,
        fatJoinInl_restrictExtension _ _ (homEquiv _ _ (sectionHomEquiv p Δ[0] a)).property z⟩
    have hb : e.hom.app (op ⦋0⦌) b =
        SSet.yonedaEquiv (a ≫ fatUndercategoryPostcomp p (evalAtVertex s D)) := by
      apply (fatUndercategorySimplexEquiv _ ⦋0⦌).injective
      apply Subtype.ext
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv b, ← SSet.yonedaEquiv_comp, ← fatUndercategoryHomEquiv_stdSimplex,
        ← fatUndercategoryHomEquiv_stdSimplex, fatUndercategoryHomEquiv_postcomp]
      change (fatUndercategoryHomEquiv _ Δ[0] (SSet.yonedaEquiv.symm b ≫
        fatUndercategoryChange v eK.inv eD.hom h)).val = _
      rw [fatUndercategoryHomEquiv_change, fatUndercategoryHomEquiv_stdSimplex, Equiv.apply_symm_apply]
      dsimp only [b]
      rw [Equiv.apply_symm_apply]
      change fatJoin.map eK.inv (𝟙 (Δ[0] : SSet.{u})) ≫
        restrictExtension (homEquiv _ _ (sectionHomEquiv p Δ[0] a)).val z ≫ eD.hom = _
      rw [homEquiv_apply_val, evaluatedRelativeFatCone,
        ← fatJoin.map_comp_assoc, eK.inv_hom_id, Category.id_comp, fatJoin.map_id, Category.id_comp]
    change SimplicialMap.IsHInitial b
    apply (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) b).1
    rw [hb]
    exact ha s)
  intro s
  let j := lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S : S ⟶ S)
  exact hv (j.app (op ⦋0⦌) s)

set_option backward.isDefEq.respectTransparency false in
private theorem colimitDiagram_of_pointwise {p : simplicialRightCone K ⟶ (ihom S).obj D}
    [D.Quasicategory] (h : ∀ s : S _⦋0⦌, IsColimitDiagram (p ≫ evalAtVertex s D)) :
    IsColimitDiagram p := by
  let : ((ihom S).obj D).Quasicategory := functorSimplicialSet_quasicategory S D
  let q := simplicialRightConeDiagram.app K ≫ p
  let c := (simplicialUndercategoryVertexEquiv q).symm ⟨p, rfl⟩
  let a := SSet.yonedaEquiv.symm ((fatUndercategoryComparison q).app (op ⦋0⦌) c)
  change IsInfinityColimit q c
  rw [isInfinityColimit_iff_isHInitial, ← isHInitial_fatUndercategoryComparison_iff]
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv ((fatUndercategoryComparison q).app (op ⦋0⦌) c)]
  change SimplicialMap.IsHInitial (SSet.yonedaEquiv a)
  apply (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (productFatConeIso q).hom) _).1
  rw [productFatConeIso_vertex]
  let P := (obj (relativeProductDiagram q)).hom
  have hP := isCartesianFibration_parametrizedProductProjection K (relativeProductDiagram q)
  let : InnerFibration P := hP.innerFibration
  let : (sectionSpace P (𝟙 S)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd ((ihom S).map P) (functionSpaceDiagramPoint (𝟙 S)))
  apply (SimplicialMap.isHInitial_iff_isInitial _).2
  apply isInitial_sectionVertex_of_fiberInitial hP
  apply fatCone_fiberInitial
  intro s
  let f := evalAtVertex s D
  let c' := (simplicialUndercategoryPostcomp q f).app (op ⦋0⦌) c
  have hc : (simplicialUndercategoryVertexEquiv (q ≫ f) c').val = p ≫ f := by
    rw [simplicialUndercategoryVertexEquiv_postcomp]
    dsimp only [c]
    rw [Equiv.apply_symm_apply]
  have h' := (isInfinityColimit_iff_isColimitDiagram (q ≫ f) c').2 (hc ▸ h s)
  have hcomp := ConcreteCategory.congr_hom
    (congr_app (fatUndercategoryComparison_postcomp q f) (op ⦋0⦌)) c
  change (fatUndercategoryPostcomp q f).app (op ⦋0⦌) ((fatUndercategoryComparison q).app (op ⦋0⦌) c) =
    (fatUndercategoryComparison (q ≫ f)).app (op ⦋0⦌) c' at hcomp
  rw [SSet.yonedaEquiv_comp]
  dsimp only [a]
  rw [Equiv.apply_symm_apply]
  change SimplicialMap.IsHInitial ((fatUndercategoryPostcomp q f).app (op ⦋0⦌)
    ((fatUndercategoryComparison q).app (op ⦋0⦌) c))
  rw [hcomp]
  exact (isHInitial_fatUndercategoryComparison_iff (q ≫ f) c').2
      ((isInfinityColimit_iff_isHInitial _ _).1 h')

private def functorOppositeIso (S D : SSet.{u}) :
    ((ihom S).obj D).op ≅ (ihom S.op).obj D.op := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let : MonoidalClosedFunctor opFunctor.{u} :=
    cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts opFunctor
      (show opFunctor ⊣ opFunctor from opEquivalence.symm.toAdjunction)
  exact asIso ((expComparison opFunctor S).app D)

set_option backward.isDefEq.respectTransparency false in
private theorem functorOppositeIso_evaluation (s : S _⦋0⦌) :
    (functorOppositeIso S D).hom ≫ evalAtVertex (opObjEquiv.symm s) D.op =
      opFunctor.map (evalAtVertex s D) := by
  rw [comp_evalAtVertex]
  change lift (SSet.const (opObjEquiv.symm s)) (𝟙 (((ihom S).obj D).op)) ≫
    uncurry ((expComparison opFunctor S).app D) = opFunctor.map (evalAtVertex s D)
  rw [uncurry_expComparison, ← Category.assoc, ← Category.id_comp (evalAtVertex s D),
    comp_evalAtVertex, uncurry_id_eq_ev, Functor.map_comp]
  congr 1
  apply (cancel_mono (prodComparisonIso opFunctor S ((ihom S).obj D)).hom).1
  rw [Category.assoc]
  rw [prodComparisonIso_hom, IsIso.inv_hom_id, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lift_fst, Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
      ← Functor.map_comp, lift_fst]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  · simp only [lift_snd, Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
      ← Functor.map_comp, lift_snd]
    exact (opFunctor.map_id _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem limitDiagram_of_pointwise [D.Quasicategory]
    (p : simplicialLeftCone K ⟶ (ihom S).obj D)
    (h : ∀ s : S _⦋0⦌, IsLimitDiagram (p ≫ evalAtVertex s D)) :
    IsLimitDiagram p := by
  let : D.op.Quasicategory := quasicategory_op
  let : ((ihom S).obj D).Quasicategory := functorSimplicialSet_quasicategory S D
  let : ((ihom S).obj D).op.Quasicategory := quasicategory_op
  let : ((ihom S.op).obj D.op).Quasicategory := functorSimplicialSet_quasicategory S.op D.op
  apply (isLimitDiagram_iff_isColimitDiagram_opposite p).2
  apply (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (functorOppositeIso S D).hom) _).1
  apply colimitDiagram_of_pointwise
  intro s
  let x := opObjEquiv s
  have hs : s = opObjEquiv.symm x := (Equiv.symm_apply_apply opObjEquiv s).symm
  rw [Category.assoc, hs, functorOppositeIso_evaluation]
  have hcomp : oppositeLimitConeDiagram p ≫ opFunctor.map (evalAtVertex x D) =
      oppositeLimitConeDiagram (p ≫ evalAtVertex x D) := by
    unfold oppositeLimitConeDiagram
    rw [Functor.map_comp, Category.assoc]
  rw [hcomp]
  exact (isLimitDiagram_iff_isColimitDiagram_opposite _).1 (h x)

end Pointwise

private def liftBoundaryIso (n : ℕ) :
    (SSet.uliftFunctor.{w,u}).obj (∂Δ[n] : SSet.{u}) ≅ (∂Δ[n] : SSet.{max u w}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem final_ulift {X : SSet.{u}} {x : X _⦋0⦌} (h : IsFinal X x) :
    IsFinal ((SSet.uliftFunctor.{w,u}).obj X) (ULift.up x) := by
  intro n f hf
  let ff := fullyFaithfulSSetULift.{u, w}
  let b := liftBoundaryIso.{u,w} (n + 1)
  let d := uliftStdIso.{u, w} ⦋n + 1⦌
  let f' := ff.preimage (b.hom ≫ f)
  have hv := congrArg (fun m : (SSet.uliftFunctor.{w,u}).obj (∂Δ[n + 1] : SSet.{u}) ⟶ (SSet.uliftFunctor.{w,u}).obj X ↦
    m.app (op ⦋0⦌) (ULift.up (boundaryLastVertex.{u} n))) (ff.map_preimage (b.hom ≫ f))
  change ULift.up (f'.app (op ⦋0⦌) (boundaryLastVertex n)) =
    f.app (op ⦋0⦌) (boundaryLastVertex n) at hv
  rw [hf] at hv
  obtain ⟨g, hg⟩ := h n f' (ULift.up.inj hv)
  refine ⟨d.inv ≫ (SSet.uliftFunctor.{w,u}).map g, ?_⟩
  apply (cancel_epi b.hom).1
  have hi : b.hom ≫ (boundary (n + 1)).ι = (SSet.uliftFunctor.{w,u}).map (boundary (n + 1)).ι ≫ d.hom := rfl
  rw [← Category.assoc, hi, Category.assoc, d.hom_inv_id_assoc, ← Functor.map_comp, hg]
  exact ff.map_preimage _

set_option backward.isDefEq.respectTransparency false in
private theorem final_of_ulift {X : SSet.{u}} {x : X _⦋0⦌}
    (h : IsFinal ((SSet.uliftFunctor.{w,u}).obj X) (ULift.up x)) : IsFinal X x := by
  intro n f hf
  let V := SSet.uliftFunctor.{w,u}
  let ff := fullyFaithfulSSetULift.{u,w}
  let b := liftBoundaryIso.{u,w} (n + 1)
  let d := uliftStdIso.{u,w} ⦋n + 1⦌
  have hv : (b.inv ≫ V.map f).app (op ⦋0⦌) (boundaryLastVertex n) = ULift.up x := by
    change ULift.up (f.app (op ⦋0⦌) (boundaryLastVertex n)) = _
    rw [hf]
  obtain ⟨g, hg⟩ := h n (b.inv ≫ V.map f) hv
  refine ⟨ff.preimage (d.hom ≫ g), ff.map_injective ?_⟩
  have hi : b.hom ≫ (boundary (n + 1)).ι = V.map (boundary (n + 1)).ι ≫ d.hom := rfl
  rw [Functor.map_comp, ff.map_preimage, ← Category.assoc, ← hi, Category.assoc, hg,
    Iso.hom_inv_id_assoc]

private theorem sharedConeVertex {K A : SSet.{u}} (p : K ⟶ A)
    (q : simplicialLeftCone K ⟶ A) (hq : simplicialLeftConeDiagram.app K ≫ q = p) :
    (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌)
      ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩) = Under.homMk q hq := by
  apply Under.UnderMorphism.ext
  rw [sharedOvercategoryVertex_right, Equiv.apply_symm_apply]
  rfl

/-- The domain change identifies the lift of the original join with the
left cone on the lifted diagram shape. -/
def printedYonedaLiftedConeIso (K : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1,u}).obj (simplicialLeftCone K) ≅
      simplicialLeftCone ((SSet.uliftFunctor.{u + 1,u}).obj K) :=
  uliftStdJoinIso.{u, u + 1} ⦋0⦌ K

/-- The domain change preserves the given base inclusion. -/
theorem printedYonedaLiftedConeIso_diagram (K : SSet.{u}) :
    simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u + 1,u}).obj K) ≫
        (printedYonedaLiftedConeIso K).inv =
      (SSet.uliftFunctor.{u + 1,u}).map (simplicialLeftConeDiagram.app K) := by
  apply (Iso.comp_inv_eq _).2
  exact (uliftStdJoinIso_inr.{u, u + 1} ⦋0⦌ K).symm

/-- Change the ambient universe of a left cone, including its cone point. -/
def uliftLeftConeIso (K : SSet.{u}) :
    (SSet.uliftFunctor.{w,u}).obj (simplicialLeftCone K) ≅
      simplicialLeftCone ((SSet.uliftFunctor.{w,u}).obj K) :=
  uliftStdJoinIso.{u,w} ⦋0⦌ K

/-- The universe change identifies the original base inclusions. -/
@[reassoc]
theorem uliftLeftConeIso_inv_diagram (K : SSet.{u}) :
    simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{w,u}).obj K) ≫
      (uliftLeftConeIso.{u,w} K).inv =
        (SSet.uliftFunctor.{w,u}).map (simplicialLeftConeDiagram.app K) :=
  (Iso.comp_inv_eq _).2 (uliftStdJoinIso_inr.{u,w} ⦋0⦌ K).symm

set_option backward.isDefEq.respectTransparency false in
/-- Changing the ambient universe preserves and reflects the limit of the specified cone. -/
theorem isLimitDiagram_uliftLeftCone_iff {K A : SSet.{u}} (q : simplicialLeftCone K ⟶ A) :
    IsLimitDiagram ((uliftLeftConeIso.{u,w} K).inv ≫ (SSet.uliftFunctor.{w,u}).map q) ↔
      IsLimitDiagram q := by
  let V := SSet.uliftFunctor.{w,u}
  let p := simplicialLeftConeDiagram.app K ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let x := (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c
  let q' := (uliftLeftConeIso.{u,w} K).inv ≫ V.map q
  have hq' : simplicialLeftConeDiagram.app (V.obj K) ≫ q' = V.map p := by
    rw [← Category.assoc, uliftLeftConeIso_inv_diagram, ← Functor.map_comp]
  let e := uliftLeftJoinExtensionsIso.{u,w} p
  have he : e.hom.app (op ⦋0⦌) (ULift.up x) =
      (Under.homMk q' hq' : (leftJoinExtensions (V.map p)) _⦋0⦌) := by
    apply Under.UnderMorphism.ext
    rw [show x = Under.homMk q rfl from sharedConeVertex _ _ _]
    simp only [e, uliftLeftJoinExtensionsIso, NatIso.ofComponents_hom_app]
    change (q' ≫ 𝟙 _ : _ ⟶ _) = q'
    exact Category.comp_id _
  let c' := (simplicialOvercategoryVertexEquiv (V.map p)).symm ⟨q', hq'⟩
  have hv := sharedConeVertex (V.map p) q' hq'
  have hc : IsLimitDiagram q ↔ IsFinal _ c := by
    simpa only [c, Equiv.apply_symm_apply, IsInfinityLimit] using
      (isInfinityLimit_iff_isLimitDiagram p c).symm
  have hc' : IsLimitDiagram q' ↔ IsFinal _ c' := by
    simpa only [c', Equiv.apply_symm_apply, IsInfinityLimit] using
      (isInfinityLimit_iff_isLimitDiagram (V.map p) c').symm
  change IsLimitDiagram q' ↔ IsLimitDiagram q
  rw [hc, hc']
  have isFinalIso {X Y : SSet.{max u w}} (f : X ≅ Y) (z : X _⦋0⦌) :
      IsFinal X z ↔ IsFinal Y (f.hom.app (op ⦋0⦌) z) := by
    constructor
    · exact fun h ↦ h.map_iso f
    · intro h
      have h' := h.map_iso f.symm
      change IsFinal _ (f.inv.app (op ⦋0⦌) (f.hom.app (op ⦋0⦌) z)) at h'
      rwa [Iso.hom_inv_id_app_apply] at h'
  have hh := (isFinalIso (simplicialOvercategoryIsoShared (V.map p)) c')
  rw [hv, ← he] at hh
  exact hh.trans ((isFinalIso e (ULift.up x)).symm.trans
    ((Iff.intro (final_of_ulift.{u,w} (x := x)) (final_ulift.{u,w} (x := x))).trans
      (by
        constructor
        · intro h
          have h' := h.map_iso (simplicialOvercategoryIsoShared p).symm
          change IsFinal _ ((simplicialOvercategoryIsoShared p).inv.app (op ⦋0⦌)
            ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c)) at h'
          rwa [Iso.hom_inv_id_app_apply] at h'
        · exact fun h ↦ h.map_iso (simplicialOvercategoryIsoShared p))))

/-- The specified limit cone stays limiting in the larger ambient universe. -/
theorem isLimitDiagram_uliftLeftCone {K A : SSet.{u}} (q : simplicialLeftCone K ⟶ A)
    (h : IsLimitDiagram q) :
    IsLimitDiagram ((uliftLeftConeIso.{u,w} K).inv ≫ (SSet.uliftFunctor.{w,u}).map q) :=
  (isLimitDiagram_uliftLeftCone_iff q).2 h

/-- The specified cone stays limiting after lifting its simplicial degrees
to the universe used by the presheaf classifier. -/
theorem isLimitDiagram_printedYonedaLiftedCone {K A : SSet.{u}} (q : simplicialLeftCone K ⟶ A)
    (h : IsLimitDiagram q) :
    IsLimitDiagram ((printedYonedaLiftedConeIso K).inv ≫ (SSet.uliftFunctor.{u + 1,u}).map q) :=
  isLimitDiagram_uliftLeftCone q h

set_option backward.isDefEq.respectTransparency false in
/-- The literal Yoneda map preserves a limit cone given in the universe
of the presheaf classifier. The map in the conclusion is the curry of
the printed two-variable map. -/
theorem isLimitDiagram_printedYoneda_of_lifted {A : SSet.{u}} [A.Quasicategory]
    {K : SSet.{u + 1}} (q : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{u + 1,u}).obj A)
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫
      curry (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1,u} A.op A ≫ printedYonedaMap A) :
        simplicialLeftCone K ⟶ presheaves A) := by
  change IsLimitDiagram (q ≫ embedding A)
  apply limitDiagram_of_pointwise
  intro x
  rw [Category.assoc]
  exact isLimitDiagram_printedYoneda_evaluation q hq x

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.1.3.2.** The Yoneda embedding of a small
quasicategory preserves every existing small limit. The supplied cone is
lifted to the universe of the presheaf classifier and then postcomposed
with the literal printed Yoneda map. -/
theorem isLimitDiagram_printedYoneda {K A : SSet.{u}} [A.Quasicategory]
    (q : simplicialLeftCone K ⟶ A) (hq : IsLimitDiagram q) :
    IsLimitDiagram ((printedYonedaLiftedConeIso K).inv ≫
      (SSet.uliftFunctor.{u + 1,u}).map q ≫
      curry (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1,u} A.op A ≫ printedYonedaMap A) :
        simplicialLeftCone ((SSet.uliftFunctor.{u + 1,u}).obj K) ⟶ presheaves A) := by
  change IsLimitDiagram ((printedYonedaLiftedConeIso K).inv ≫ L.map q ≫ embedding A)
  rw [← Category.assoc]
  exact isLimitDiagram_printedYoneda_of_lifted _ (isLimitDiagram_printedYonedaLiftedCone q hq)

end

end HigherToposTheory
