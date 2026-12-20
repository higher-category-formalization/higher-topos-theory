module

public import HigherToposTheory.Chapter5.RealizationSingularYoneda
public import HigherToposTheory.Chapter4.CoherentRealizationProducts
public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.CorepresentableColimits
import HigherToposTheory.Chapter4.SmoothMaps
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import all HigherToposTheory.Chapter3.PointedSpacesClassifier

/-!
# The two-variable Yoneda map of HTT §5.1.3

The source constructs the map by coherent realization of the two
projections, followed by the realization–singular enriched Hom functor.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev O := NativeCoherentOpposite.O
private abbrev prod := SimplicialCategoryProduct.obj

private abbrev homValue (B : SmallSimplicialCategory.{u}) (x : prod (O B) B) :=
  (x.1.unop ⟶[SSet.{u}] x.2)

private def homAction {B : SmallSimplicialCategory.{u}} (x y : prod (O B) B) :
    homValue B x ⊗ (x ⟶[SSet.{u}] y) ⟶ homValue B y :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ eComp SSet.{u} x.1.unop x.2 y.2) ≫
    eComp SSet.{u} y.1.unop x.1.unop y.2

private theorem eval_curry {A K Y : SSet.{u}} (f : A ⊗ K ⟶ Y)
    {d : SimplexCategoryᵒᵖ} (a : A.obj d) (k : K.obj d) :
    ((ihom.ev A).app Y).app d ⟨a, (MonoidalClosed.curry f).app d k⟩ = f.app d ⟨a, k⟩ :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (MonoidalClosed.whiskerLeft_curry_ihom_ev_app A Y f) d) ⟨a, k⟩

private abbrev cmp {B : SmallSimplicialCategory.{u}} {x y z : B} {d : SimplexCategoryᵒᵖ}
    (f : (x ⟶[SSet.{u}] y).obj d) (g : (y ⟶[SSet.{u}] z).obj d) :=
  (eComp SSet.{u} x y z).app d (f, g)

private theorem cmp_assoc {B : SmallSimplicialCategory.{u}} {w x y z : B}
    {d : SimplexCategoryᵒᵖ} (f : (w ⟶[SSet.{u}] x).obj d)
    (g : (x ⟶[SSet.{u}] y).obj d) (h : (y ⟶[SSet.{u}] z).obj d) :
    cmp (cmp f g) h = cmp f (cmp g h) :=
  congr($(e_assoc SSet.{u} w x y z).app d (f, g, h))

private abbrev idAt {B : SmallSimplicialCategory.{u}} (a : B) (d : SimplexCategoryᵒᵖ) :=
  (eId SSet.{u} a).app d PUnit.unit

private theorem cmp_id {B : SmallSimplicialCategory.{u}} {a b : B}
    {d : SimplexCategoryᵒᵖ} (f : (a ⟶[SSet.{u}] b).obj d) :
    cmp f (idAt b d) = f :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} a b) d) f

private theorem id_cmp {B : SmallSimplicialCategory.{u}} {a b : B}
    {d : SimplexCategoryᵒᵖ} (f : (a ⟶[SSet.{u}] b).obj d) :
    cmp (idAt a d) f = f :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} a b) d) f

set_option backward.isDefEq.respectTransparency false in
/-- The enriched two-variable Hom with locally Kan values. Its action sends
a simplex of maps `(f,g)` to the action `h ↦ g ∘ h ∘ f`. -/
def coherentTwoVariableHom (B : SmallSimplicialCategory.{u})
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) :
    EnrichedFunctor SSet.{u}
      (SimplicialCategoryProduct.obj (NativeCoherentOpposite.O B) B) KanCat.{u} where
  obj x := ⟨homValue B x, hB x.1.unop x.2⟩
  map x y := MonoidalClosed.curry (homAction x y)
  map_id x := by
    change _ ≫ MonoidalClosed.curry (homAction x x) = MonoidalClosed.id (homValue B x)
    apply uncurry_injective
    simp only [uncurry_natural_left, uncurry_curry, MonoidalClosed.id_eq]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, ⟨⟩⟩
    change cmp (idAt x.1.unop d) (cmp f (idAt x.2 d)) = f
    rw [cmp_id, id_cmp]
  map_comp x y z := by
    rw [RelativeNerve.kanComposition]
    change eComp SSet.{u} x y z ≫ MonoidalClosed.curry (homAction x z) =
      (MonoidalClosed.curry (homAction x y) ⊗ₘ MonoidalClosed.curry (homAction y z)) ≫
        MonoidalClosed.comp (homValue B x) (homValue B y) (homValue B z)
    apply uncurry_injective
    simp only [uncurry_natural_left, uncurry_curry, MonoidalClosed.comp_eq, compTranspose]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨h, ⟨f₁, g₁⟩, ⟨f₂, g₂⟩⟩
    change _ = ((ihom.ev (homValue B y)).app (homValue B z)).app d
      ⟨((ihom.ev (homValue B x)).app (homValue B y)).app d
        ⟨h, (MonoidalClosed.curry (homAction x y)).app d (f₁, g₁)⟩,
          (MonoidalClosed.curry (homAction y z)).app d (f₂, g₂)⟩
    rw [eval_curry, eval_curry]
    change cmp (cmp (x := z.1.unop) (y := y.1.unop) (z := x.1.unop) f₂ f₁)
        (cmp (x := x.1.unop) (y := x.2) (z := z.2) h (cmp (y := y.2) g₁ g₂)) =
      cmp (x := z.1.unop) (y := y.1.unop) (z := z.2) f₂
        (cmp (x := y.1.unop) (y := y.2) (z := z.2)
          (cmp (x := y.1.unop) (y := x.1.unop) (z := y.2) f₁
            (cmp (x := x.1.unop) (y := x.2) (z := y.2) h g₁)) g₂)
    with_unfolding_all
      rw [cmp_assoc (w := z.1.unop) (x := y.1.unop) (y := x.1.unop) (z := z.2) f₂ f₁,
        cmp_assoc (w := y.1.unop) (x := x.1.unop) (y := y.2) (z := z.2) f₁,
        cmp_assoc (w := x.1.unop) (x := x.2) (y := y.2) (z := z.2) h]

private abbrev N := simplicialNerveFunctor.{u}
private abbrev R := coherentRealization.{u}
private abbrev reversedNerveIso (B : SmallSimplicialCategory.{u}) :
    (N.obj B).op ≅ N.obj (O B) :=
  simplicialNerveOppositeIso (ForgetEnrichment SSet.{u} B)

private theorem reverseNerve_naturality {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B) :
    opFunctor.map (N.map F) ≫ (reversedNerveIso B).hom =
      (reversedNerveIso A).hom ≫ N.map (NativeCoherentOpposite.opHom F) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  change (NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
      (enrichedOppositeFunctor ((opObjEquiv s).comp SSet.{u} F)) =
    ((NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
      (enrichedOppositeFunctor (opObjEquiv s))).comp SSet.{u} (NativeCoherentOpposite.opHom F)
  exact (EnrichedFunctor.comp_assoc (NativeCoherentOpposite.revForward d.unop)
    (enrichedOppositeFunctor (opObjEquiv s)) (NativeCoherentOpposite.opHom F)).symm

/-- The adjoint of the reversed coherent nerve unit, the opposite-realization
map used for the first projection in §5.1.3. -/
def printedYonedaOppositeRealization (A : SSet.{u}) :
    coherentRealization.obj A.op ⟶ NativeCoherentOpposite.O (coherentRealization.obj A) :=
  (coherentRealizationAdjunction.homEquiv _ _).symm
    (opFunctor.map (coherentRealizationAdjunction.unit.app A) ≫ (reversedNerveIso _).hom)

/-- The source map from the realization of the product to
`C[A]ᵒᵖ × C[A]`, specified by its two projections. -/
def printedYonedaProductComparison (A : SSet.{u}) :
    coherentRealization.obj (A.op ⊗ A) ⟶
      SimplicialCategoryProduct.obj (NativeCoherentOpposite.O (coherentRealization.obj A))
        (coherentRealization.obj A) :=
  coherentRealizationProductComparison A.op A ≫
    SimplicialCategoryProduct.map (printedYonedaOppositeRealization A) (𝟙 _)

private abbrev rsUnit (A : SSet.{u}) :
    R.obj A ⟶ realizationSingularCategory A :=
  cgEnrichmentAdjunction.unit.app (R.obj A)

private abbrev rsKan (A : SSet.{u}) (a b : realizationSingularCategory A) :=
  singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj A) a b

/-- The simplicial functor in §5.1.3, including the unit on both
coordinates and the enriched composition on the realization–singular Homs. -/
def printedYonedaLabel (A : SSet.{u}) :
    EnrichedFunctor SSet.{u} (coherentRealization.obj (A.op ⊗ A)) KanCat.{u} :=
  (printedYonedaProductComparison A ≫
    SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom (rsUnit A)) (rsUnit A)).comp _
      (coherentTwoVariableHom (realizationSingularCategory A) (rsKan A))

/-- The uncurried Yoneda map `t : Aᵒᵖ × A → S` of §5.1.3, with its domain
lifted into the universe of the classifier. -/
def printedYonedaMap (A : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (A.op ⊗ A) ⟶ spaces.{u} :=
  L.map (coherentRealizationAdjunction.unit.app (A.op ⊗ A)) ≫
    liftedSimplicialNerveMap (printedYonedaLabel A)

/-- Insert the chosen vertex into the second variable of the printed Yoneda map
for the opposite index. -/
def printedCovariantYonedaRestriction {K : SSet.{u}} (x : K _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ spaces.{u} :=
  L.map (lift (opFunctorCompOpFunctorIso.app K).inv
      (SSet.const (SSet.opObjEquiv.symm x : K.op _⦋0⦌))) ≫ printedYonedaMap K.op

private abbrev presheafLabel {B : SmallSimplicialCategory.{u}} (a : B)
    (h : ∀ b, (b ⟶[SSet.{u}] a).KanComplex) :=
  coherentKanPresheafLabel (coherentRepresentableDiagram a).presheaf h

set_option backward.isDefEq.respectTransparency false in
private theorem liftedRepresentableNerve {B : SmallSimplicialCategory.{u}} (a : B)
    (h : ∀ b, (b ⟶[SSet.{u}] a).KanComplex) :
    (coherentYonedaLiftNerveIso B).hom ≫ simplicialNerveFunctor.map (coherentRepresentableKanLabel a h) ≫
      (simplicialNerveEnrichmentULiftIso.{u, u + 1} (KanCat.{u}ᵒᵖ)).hom =
      liftedSimplicialNerveMap (presheafLabel a h) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply (enrichedFunctorTransportEquiv L fullyFaithfulSSetULift).injective
  let V := ((coherentYonedaLiftNerveIso B).hom.app d s).comp SSet.{u + 1}
    (coherentRepresentableKanLabel a h)
  change enrichedFunctorTransport L
    ((simplicialNerveEnrichmentULiftIso.{u, u + 1} (KanCat.{u}ᵒᵖ)).hom.app d V) =
      enrichedFunctorTransport L (s.down.comp _ (presheafLabel a h))
  change enrichedFunctorTransport L (HigherToposTheory.nerveSimplexEquiv (KanCat.{u}ᵒᵖ) d V) = _
  rw [nerveSimplexEquiv_transport]
  dsimp only [V]
  rw [← EnrichedFunctor.comp_assoc]
  have hs := nerveSimplexEquiv_precomp B d s
  simp only [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at hs
  change (uliftOrdinalEnrichedFunctor.{u, u + 1} d.unop.len).comp _
    ((coherentYonedaLiftNerveIso B).hom.app d s) = _ at hs
  rw [hs, coherentRepresentableKanLabel, ← enrichedFunctorTransport_comp]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem actualYoneda_op_raw {K : SSet.{u}} (x : K _⦋0⦌) :
    opFunctor.map (realizationSingularCovariantYoneda x) ≫ (simplicialNerveOppositeIso KanCat.{u}).hom =
      L.map (topologicalCoherentRealizationAdjunction.unit.app K.op) ≫
        liftedSimplicialNerveMap (presheafLabel (realizationSingularCovariantObject x)
          (fun b ↦ rsKan K.op b _)) := by
  rw [realizationSingularCovariantYoneda, coherentCovariantYonedaDiagram_op,
    realizationSingularCovariantPresentation_op, Category.assoc, liftedRepresentableNerve]

open SimplicialCategoryProduct (pair π₁ π₂)

set_option backward.isDefEq.respectTransparency false in
private theorem printedYonedaLabel_pair (A : SSet.{u}) :
    printedYonedaLabel A =
      (pair (R.map (fst A.op A) ≫ printedYonedaOppositeRealization A ≫
          NativeCoherentOpposite.opHom (rsUnit A)) (R.map (snd A.op A) ≫ rsUnit A)).comp _
        (coherentTwoVariableHom (realizationSingularCategory A) (rsKan A)) := by
  unfold printedYonedaLabel printedYonedaProductComparison
  congr 1
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
  · simp [Category.assoc, coherentRealizationProductComparison_π₁_assoc]
  · simp [Category.assoc, coherentRealizationProductComparison_π₂_assoc]

private abbrev η := coherentRealizationAdjunction.{u}.unit
private abbrev topUnit (A : SSet.{u}) : A ⟶ N.obj (realizationSingularCategory A) :=
  topologicalCoherentRealizationAdjunction.unit.app A

private theorem topologicalUnit_eq (A : SSet.{u}) : topUnit A = η.app A ≫ N.map (rsUnit A) :=
  Adjunction.comp_unit_app coherentRealizationAdjunction cgEnrichmentAdjunction A

set_option backward.isDefEq.respectTransparency false in
private theorem unit_op_eq (A : SSet.{u}) :
    η.app A.op ≫ N.map (printedYonedaOppositeRealization A ≫
      NativeCoherentOpposite.opHom (rsUnit A)) =
      opFunctor.map (topUnit A) ≫ (reversedNerveIso (realizationSingularCategory A)).hom := by
  have h : η.app A.op ≫ N.map (printedYonedaOppositeRealization A) =
      opFunctor.map (η.app A) ≫ (reversedNerveIso (R.obj A)).hom := by
    exact (coherentRealizationAdjunction.homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  rw [N.map_comp, ← Category.assoc, h, topologicalUnit_eq, Functor.map_comp]
  simp only [Category.assoc, reverseNerve_naturality (rsUnit A)]

set_option backward.isDefEq.respectTransparency false in
private theorem printedYonedaMap_simplex (A : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (s : (A.op ⊗ A).obj d) :
    (printedYonedaMap A).app d (ULift.up s) =
      (pair ((opFunctor.map (topUnit A) ≫ (reversedNerveIso _).hom).app d s.1)
        ((topUnit A).app d s.2)).comp SSet.{u}
          (coherentTwoVariableHom (realizationSingularCategory A) (rsKan A)) := by
  let F := R.map (fst A.op A) ≫ printedYonedaOppositeRealization A ≫
    NativeCoherentOpposite.opHom (rsUnit A)
  let G := R.map (snd A.op A) ≫ rsUnit A
  let E := (η.app (A.op ⊗ A)).app d s
  have hpair : E ≫ pair F G = pair (E ≫ F) (E ≫ G) := by
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _) <;> simp [Category.assoc]
  have hF : E ≫ F = (opFunctor.map (topUnit A) ≫ (reversedNerveIso _).hom).app d s.1 := by
    change (η.app (A.op ⊗ A) ≫ N.map F).app d s = _
    dsimp only [F]
    have w : η.app (A.op ⊗ A) ≫ N.map (R.map (fst A.op A)) = fst A.op A ≫ η.app A.op :=
      (η.naturality (fst A.op A)).symm
    rw [N.map_comp, ← Category.assoc, w, Category.assoc, unit_op_eq]
    rfl
  have hG : E ≫ G = (topUnit A).app d s.2 := by
    change (η.app (A.op ⊗ A) ≫ N.map G).app d s = _
    dsimp only [G]
    have w : η.app (A.op ⊗ A) ≫ N.map (R.map (snd A.op A)) = snd A.op A ≫ η.app A :=
      (η.naturality (snd A.op A)).symm
    rw [N.map_comp, ← Category.assoc, w, Category.assoc, ← topologicalUnit_eq]
    rfl
  change E.comp _ (printedYonedaLabel A) = _
  rw [printedYonedaLabel_pair, ← EnrichedFunctor.comp_assoc]
  change (E ≫ pair F G).comp _ _ = _
  rw [hpair, hF, hG]

private abbrev constantLabel (D B : SmallSimplicialCategory.{u}) (b : B) : D ⟶ B :=
  EnrichedOver.constant SSet.{u} D (show ForgetEnrichment SSet.{u} B from b)

set_option backward.isDefEq.respectTransparency false in
private theorem topUnit_const (A : SSet.{u}) (a : A _⦋0⦌) (d : SimplexCategoryᵒᵖ)
    (s : (Δ[0] : SSet.{u}).obj d) :
    (topUnit A).app d ((SSet.const a : (Δ[0] : SSet.{u}) ⟶ A).app d s) =
      constantLabel (cosimplicialThickening.obj d.unop) (realizationSingularCategory A)
        (vertex coherentRealization coherentRealizationObjectsIso a) := by
  change ((SSet.const a ≫ topUnit A).app d) s = _
  rw [SSet.const_comp]
  let t := topologicalCoherentRealization.obj A
  let v := (topUnit A).app (op ⦋0⦌) a
  have hv : topologicalNerveVertexEquiv t v =
      vertex coherentRealization coherentRealizationObjectsIso a := by
    rw [← topologicalCoherentRealizationCounit_obj, ← vertex_map coherentRealization
      coherentRealizationObjectsIso (topUnit A)]
    exact congrArg (fun g : t ⟶ t ↦ g.obj (vertex coherentRealization coherentRealizationObjectsIso a))
      (topologicalCoherentRealizationAdjunction.left_triangle_components A)
  change (SimplicialThickening.functor (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap).comp _
      v = _
  rw [← enrichedFunctor_pointThickening_eq_constant
    (C := ForgetEnrichment SSet.{u} (realizationSingularCategory A)) v]
  change coherentNerveVertexEquiv (realizationSingularCategory A) v = _ at hv
  rw [coherentNerveVertexEquiv_eval] at hv
  rw [← hv]
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp [constantLabel, EnrichedOver.constant]

set_option backward.isDefEq.respectTransparency false in
private def reverseKanLabel {B : SmallSimplicialCategory.{u}}
    (G : EnrichedFunctor SSet.{u} B KanCat.{u}ᵒᵖ) :
    EnrichedFunctor SSet.{u} (O B) KanCat.{u} where
  obj x := (G.obj x.unop).unop
  map x y := G.map y.unop x.unop
  map_id x := G.map_id x.unop
  map_comp x y z := by
    have h := G.map_comp z.unop y.unop x.unop
    rw [tensorHom_eComp_op_eq] at h
    rw [eComp_op_eq, Category.assoc, h, SymmetricCategory.symmetry_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem hom_fixed {D B : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) (a : B) (F : D ⟶ O B) :
    (pair F (constantLabel D B a)).comp SSet.{u} (coherentTwoVariableHom B hB) =
      F.comp SSet.{u} (reverseKanLabel (presheafLabel a (fun b ↦ hB b a))) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  change _ ≫ MonoidalClosed.curry (homAction (F.obj x, a) (F.obj y, a)) =
    _ ≫ MonoidalClosed.curry ((β_ _ _).hom ≫ (𝟙 _) ▷ _ ≫ eComp SSet.{u} (F.obj y).unop (F.obj x).unop a)
  apply uncurry_injective
  simp only [uncurry_natural_left, uncurry_curry, id_whiskerRight, Category.id_comp]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨h, f⟩
  change cmp (x := (F.obj y).unop) (y := (F.obj x).unop) (z := a)
      ((F.map x y).app d f) (cmp (x := (F.obj x).unop) (y := a) (z := a) h (idAt a d)) =
    cmp (x := (F.obj y).unop) (y := (F.obj x).unop) (z := a) ((F.map x y).app d f) h
  with_unfolding_all rw [cmp_id (a := (F.obj x).unop) (b := a) h]

set_option backward.isDefEq.respectTransparency false in
private theorem inverseOppositeNerve_comp {B : SmallSimplicialCategory.{u}}
    {d : SimplexCategoryᵒᵖ} (F : cosimplicialThickening.obj d.unop ⟶ B)
    (G : EnrichedFunctor SSet.{u} B KanCat.{u}ᵒᵖ) :
    opObjEquiv (((simplicialNerveOppositeIso KanCat.{u}).inv.app d (F.comp SSet.{u} G))) =
      ((reversedNerveIso B).hom.app d (opObjEquiv.symm F)).comp SSet.{u}
        (reverseKanLabel G) := by
  change enrichedUnopFunctor ((NativeCoherentOpposite.revBack d.unop).comp SSet.{u}
      (F.comp SSet.{u} G)) =
    ((NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
      (enrichedOppositeFunctor F)).comp SSet.{u} (reverseKanLabel G)
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  change (NativeCoherentOpposite.revForward d.unop).map x y ≫ _ =
    ((NativeCoherentOpposite.revForward d.unop).map x y ≫ _) ≫ _
  exact (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-object comparison is literally the restriction of the
two-variable map of §5.1.3, evaluated on the opposite index. -/
theorem printedCovariantYonedaRestriction_eq {K : SSet.{u}} (x : K _⦋0⦌) :
    printedCovariantYonedaRestriction x = realizationSingularCovariantYoneda x := by
  let : opFunctor.IsEquivalence := opEquivalence.isEquivalence_functor
  apply opFunctor.map_injective
  let e := simplicialNerveOppositeIso KanCat.{u}
  have h := actualYoneda_op_raw x
  change opFunctor.map (realizationSingularCovariantYoneda x) ≫ e.hom = _ at h
  rw [← Category.comp_id (opFunctor.map (realizationSingularCovariantYoneda x)),
    ← e.hom_inv_id, ← Category.assoc, h]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let y := (opObjEquiv s).down
  let a := realizationSingularCovariantObject x
  let z : K.op _⦋0⦌ := opObjEquiv.symm x
  let F := (topUnit K.op).app d (opObjEquiv.symm y)
  let G := presheafLabel a (fun b ↦ rsKan K.op b a)
  change (printedYonedaMap K.op).app d
      (ULift.up (opObjEquiv.symm (opObjEquiv.symm y),
        (SSet.const z : (Δ[0] : SSet.{u}) ⟶ K.op).app d (SSet.const (X := K) (Y := Δ[0])
          (SSet.yonedaEquiv (𝟙 Δ[0])) |>.app d y))) = opObjEquiv (e.inv.app d (F.comp SSet.{u} G))
  rw [printedYonedaMap_simplex, topUnit_const, inverseOppositeNerve_comp]
  have hF : (opFunctor.map (topUnit K.op)).app d (opObjEquiv.symm (opObjEquiv.symm y)) =
      opObjEquiv.symm F := rfl
  change (pair ((reversedNerveIso _).hom.app d ((opFunctor.map (topUnit K.op)).app d _))
      (constantLabel _ _ a)).comp _ _ = _
  rw [hF, hom_fixed]

/-- The literal pointed pullback of a functor equivalent to the printed
covariant Yoneda restriction is joined by a covariant zigzag to the
restricted point undercategory. -/
theorem printedCovariantYonedaRestriction_zigzag {K : SSet.{u}} (x : K _⦋0⦌)
    {f : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ spaces.{u}}
    (hf : AreHomotopic f (printedCovariantYonedaRestriction x)) :
    LeftFibrationCovariantZigzag (Over.mk (pullback.snd pointedSpacesProjection f))
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (X := Δ[0]) ((realizationSingularCovariantPresentation K).app (op ⦋0⦌) (ULift.up x))))
        (realizationSingularCovariantPresentation K))) :=
  realizationSingularCovariantYoneda_zigzag x ((printedCovariantYonedaRestriction_eq x) ▸ hf)

set_option backward.isDefEq.respectTransparency false in
/-- The literal pointed pullback of a diagram equivalent to the printed
covariant Yoneda restriction has weakly contractible total space. -/
theorem isWeaklyContractible_pointedPullback_of_printedCovariantYoneda {K : SSet.{u}}
    (x : K _⦋0⦌) {f : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ spaces.{u}}
    (hf : AreHomotopic f (printedCovariantYonedaRestriction x)) :
    IsWeaklyContractible (pullback pointedSpacesProjection f) := by
  let B := realizationSingularCategory K.op
  let hKan (a b : coherentYonedaLift B) : (a ⟶[SSet.{u + 1}] b).KanComplex :=
    (kanComplex_ulift_iff (a.down ⟶[SSet.{u}] b.down)).2 (rsKan K.op a.down b.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift B)) _ _ hKan
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  let i := realizationSingularCovariantPresentation K
  let a := i.app (op ⦋0⦌) (ULift.up x)
  let p := simplicialUndercategoryProjection (SSet.const a : Δ[0] ⟶ _)
  have hp : HigherToposTheory.IsLeftFibration p := isLeftFibration_simplicialUndercategoryProjection _
  have hc : IsCofinal (pullback.fst p i) :=
    (isCofinal_of_isCategoricalEquivalence (realizationSingularCovariantPresentation_isCategoricalEquivalence K))
      |>.of_isPullback_isSmooth (IsPullback.of_hasPullback p i).flip (isSmooth_of_isLeftFibration hp)
  have ht : IsWeaklyContractible (pullback p i) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_isCofinal hc)).2 (isWeaklyContractible_simplicialUndercategory_vertex a)
  obtain ⟨e⟩ := (printedCovariantYonedaRestriction_zigzag x hf).nonempty_totalIso
  exact isWeaklyContractible_of_totalIso e.symm ht

/-- HTT 5.3.3.2 for a simplicial index in the universe of the space values,
with corepresentability expressed using the printed Yoneda map. -/
theorem isWeaklyContractible_colimitApex_of_printedCovariantYoneda {K : SSet.{u}} (x : K _⦋0⦌)
    (q : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ spaces.{u})
    (hq : IsColimitDiagram q)
    (hf : AreHomotopic (simplicialRightConeDiagram.app _ ≫ q) (printedCovariantYonedaRestriction x)) :
    IsWeaklyContractible (spaces.vertexEquiv (colimitConeApex q)).obj :=
  isWeaklyContractible_colimitApex_of_realizationSingularCovariantYoneda x q hq
    ((printedCovariantYonedaRestriction_eq x) ▸ hf)

end

end HigherToposTheory
