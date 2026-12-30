module

public import HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedProductNerve
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter3.PointedSpacesClassifier

/-!
# Yoneda under change of site

The enriched map on realization–singular Hom objects induces a single prism
on the two original index variables. Currying gives a natural transformation
from Yoneda to the restriction of the target Yoneda diagram.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalClosed MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open SimplicialCategoryProduct (pair)
open CartesianMonoidalCategory (fst snd)

private abbrev printedSiteLift := SSet.uliftFunctor.{u+1,u}
private abbrev nerve := simplicialNerveFunctor.{u}
private abbrev B := realizationSingularCategory
private abbrev O := NativeCoherentOpposite.O
private abbrev P (A : SSet.{u}) := SimplicialCategoryProduct.obj (O (B A)) (B A)
private abbrev H (A : SSet.{u}) := coherentTwoVariableHom (B A) (rsKan A)
private abbrev rsMap {A B' : SSet.{u}} (g : A ⟶ B') : B A ⟶ B B' :=
  (topologicalCoherentRealization ⋙ cgSingularEnrichmentFunctor).map g
private abbrev Pmap {A B' : SSet.{u}} (g : A ⟶ B') : P A ⟶ P B' :=
  SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom (rsMap g)) (rsMap g)

private abbrev Hmap {A B' : SSet.{u}} (g : A ⟶ B') :=
  (Pmap g).comp SSet.{u} (H B')

set_option backward.isDefEq.respectTransparency false in
private theorem hom_action_natural {A B' : SSet.{u}} (g : A ⟶ B') (x y : P A) :
    homAction x y ≫ (rsMap g).map y.1.unop y.2 =
      ((rsMap g).map x.1.unop x.2 ⊗ₘ (Pmap g).map x y) ≫
        homAction ((Pmap g).obj x) ((Pmap g).obj y) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨h, f, k⟩
  change ((rsMap g).map y.1.unop y.2).app d (cmp f (cmp h k)) =
    cmp (((rsMap g).map y.1.unop x.1.unop).app d f)
      (cmp (((rsMap g).map x.1.unop x.2).app d h) (((rsMap g).map x.2 y.2).app d k))
  have comp (a b c : B A) (s : (a ⟶[SSet.{u}] b).obj d) (t : (b ⟶[SSet.{u}] c).obj d) :
      ((rsMap g).map a c).app d (cmp s t) =
        cmp (((rsMap g).map a b).app d s) (((rsMap g).map b c).app d t) :=
    congr($((rsMap g).map_comp a b c).app d (s, t))
  exact (comp _ _ _ f (cmp h k)).trans (congrArg (cmp _) (comp _ _ _ h k))

set_option backward.isDefEq.respectTransparency false in
private def homTransformation {A B' : SSet.{u}} (g : A ⟶ B') :
    GradedNatTrans (𝟙_ (Center SSet.{u})) (H A)
      ((𝟙 (P A) : P A ⟶ P A).comp SSet.{u} (Hmap g)) where
  app x := MonoidalClosed.curry ((ρ_ _).hom ≫ (rsMap g).map x.1.unop x.2)
  naturality x y := by
    rw [Center.tensorUnit_β, RelativeNerve.kanComposition, RelativeNerve.kanComposition]
    change _ ≫ (MonoidalClosed.curry (homAction x y) ⊗ₘ _ ) ≫ _ = _
    apply uncurry_injective
    -- Evaluate the naturality square on a simplex of the source Hom.
    simp only [uncurry_natural_left]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨h, ⟨⟩, f, k⟩
    let F := rsMap g
    let G := Pmap g
    let hx := homAction x y
    let hx' := homAction (G.obj x) (G.obj y)
    let a := (ρ_ ((H A).obj x).obj).hom ≫ F.map x.1.unop x.2
    let b := (ρ_ ((H A).obj y).obj).hom ≫ F.map y.1.unop y.2
    let ev (T V : SSet.{u}) := (ihom.ev T).app V
    let c := ((G.map x y).app d (f,k))
    have h0 := eval_curry hx h (f,k)
    have h1 := eval_curry b (hx.app d (h,(f,k))) PUnit.unit
    have h2 := eval_curry a h PUnit.unit
    have h3 := eval_curry hx' (a.app d (h,PUnit.unit)) c
    have hleft :
        (ev ((H A).obj y).obj ((Hmap g).obj y).obj).app d
          ⟨(ev ((H A).obj x).obj ((H A).obj y).obj).app d ⟨h, (MonoidalClosed.curry hx).app d (f,k)⟩,
            (MonoidalClosed.curry b).app d PUnit.unit⟩ = b.app d (hx.app d (h,(f,k)), PUnit.unit) :=
      (congrArg (fun z ↦ (ev ((H A).obj y).obj ((Hmap g).obj y).obj).app d
        (z, (MonoidalClosed.curry b).app d PUnit.unit)) h0).trans h1
    have hright :
        (ev ((Hmap g).obj x).obj ((Hmap g).obj y).obj).app d
          ⟨(ev ((H A).obj x).obj ((Hmap g).obj x).obj).app d ⟨h, (MonoidalClosed.curry a).app d PUnit.unit⟩,
            (MonoidalClosed.curry hx').app d c⟩ = hx'.app d (a.app d (h,PUnit.unit), c) :=
      (congrArg (fun z ↦ (ev ((Hmap g).obj x).obj ((Hmap g).obj y).obj).app d
        (z, (MonoidalClosed.curry hx').app d c)) h2).trans h3
    exact hleft.trans ((congrArg (fun m : homValue (B A) x ⊗ (x ⟶[SSet.{u}] y) ⟶ _ ↦
      m.app d (h, (f,k))) (hom_action_natural g x y)).trans hright.symm)

private theorem liftedNerve_comp {A B : SmallSimplicialCategory.{u}} (j : A ⟶ B)
    (F : EnrichedFunctor SSet.{u} B KanCat.{u}) :
    printedSiteLift.map (nerve.map j) ≫ liftedSimplicialNerveMap F =
      liftedSimplicialNerveMap (j.comp SSet.{u} F) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x⟩
  exact EnrichedFunctor.comp_assoc x j F

private def labelPrism {A : SmallSimplicialCategory.{u}}
    {F G : EnrichedFunctor SSet.{u} A KanCat.{u}}
    (t : GradedNatTrans (𝟙_ (Center SSet.{u})) F
      ((𝟙 A : A ⟶ A).comp SSet.{u} G)) :
    (printedSiteLift.obj (nerve.obj A) ⊗ Δ[1]) ⟶ spaces.{u} :=
  (liftCylinderIso.{u,u+1} _).inv ≫ printedSiteLift.map (coherentCollageCylinder (𝟙 A)) ≫
    liftedSimplicialNerveMap (SimplicialEnrichedCollage.desc (𝟙 A) F G t)

set_option backward.isDefEq.respectTransparency false in
private theorem labelPrism_source {A : SmallSimplicialCategory.{u}}
    {F G : EnrichedFunctor SSet.{u} A KanCat.{u}}
    (t : GradedNatTrans (𝟙_ (Center SSet.{u})) F
      ((𝟙 A : A ⟶ A).comp SSet.{u} G)) :
    SSet.ι₀ ≫ labelPrism t = liftedSimplicialNerveMap F := by
  unfold labelPrism
  rw [← liftCylinderIso_ι₀, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc]
  have h : (SSet.ι₀ : nerve.obj A ⟶ _) = coherentCylinderEndpoint (nerve.obj A) 0 := by
    rfl
  rw [h]
  rw [coherentCollageCylinder_source, liftedNerve_comp, SimplicialEnrichedCollage.sourceInclusion_comp_desc]

set_option backward.isDefEq.respectTransparency false in
private theorem labelPrism_target {A : SmallSimplicialCategory.{u}}
    {F G : EnrichedFunctor SSet.{u} A KanCat.{u}}
    (t : GradedNatTrans (𝟙_ (Center SSet.{u})) F
      ((𝟙 A : A ⟶ A).comp SSet.{u} G)) :
    SSet.ι₁ ≫ labelPrism t = liftedSimplicialNerveMap G := by
  unfold labelPrism
  rw [← liftCylinderIso_ι₁, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc]
  have h : (SSet.ι₁ : nerve.obj A ⟶ _) = coherentCylinderEndpoint (nerve.obj A) 1 := by
    rfl
  rw [h]
  rw [coherentCollageCylinder_target, CategoryTheory.Functor.map_id, Category.id_comp,
    liftedNerve_comp, SimplicialEnrichedCollage.targetInclusion_comp_desc]

private def modelPair (A : SSet.{u}) : printedSiteLift.obj A.op ⊗ printedSiteLift.obj A ⟶ printedSiteLift.obj (nerve.obj (P A)) :=
  (printedSiteLift.map (opFunctor.map (spaceUnit A) ≫ (reversedNerveIso (B A)).hom) ⊗ₘ
    printedSiteLift.map (spaceUnit A)) ≫
      Functor.LaxMonoidal.μ printedSiteLift _ _ ≫ printedSiteLift.map (coherentNerveProductIso (O (B A)) (B A)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem modelPair_yoneda (A : SSet.{u}) :
    modelPair A ≫ liftedSimplicialNerveMap (H A) =
      Functor.LaxMonoidal.μ printedSiteLift A.op A ≫ printedYonedaMap A := by
  simp only [modelPair, Category.assoc]
  change (_ ⊗ₘ _) ≫ liftedProductNerveLabel (H A) = _
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨a⟩,⟨b⟩⟩
  change (liftedProductNerveLabel (H A)).app d (ULift.up ((opFunctor.map (spaceUnit A) ≫ (reversedNerveIso (B A)).hom).app d a),
      ULift.up ((spaceUnit A).app d b)) =
    (printedYonedaMap A).app d ((Functor.LaxMonoidal.μ printedSiteLift A.op A).app d (ULift.up a, ULift.up b))
  rw [liftedProductNerveLabel_simplex, liftedProduct_apply, printedYonedaMap_simplex]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem modelPair_naturality {A B' : SSet.{u}} (g : A ⟶ B') :
    modelPair A ≫ printedSiteLift.map (nerve.map (Pmap g)) =
      (printedSiteLift.map (opFunctor.map g) ⊗ₘ printedSiteLift.map g) ≫ modelPair B' := by
  have h₂ : g ≫ spaceUnit B' = spaceUnit A ≫ nerve.map (rsMap g) :=
    (topologicalCoherentRealizationAdjunction.unit.naturality g)
  have h₁ : opFunctor.map g ≫ (opFunctor.map (spaceUnit B') ≫ (reversedNerveIso (B B')).hom) =
      (opFunctor.map (spaceUnit A) ≫ (reversedNerveIso (B A)).hom) ≫
        nerve.map (NativeCoherentOpposite.opHom (rsMap g)) := by
    rw [← Functor.map_comp_assoc, h₂, Functor.map_comp, Category.assoc, reverseNerve_naturality,
      Category.assoc]
  let N := nerve.{u}
  let π₁ := SimplicialCategoryProduct.π₁ (O (B B')) (B B')
  let π₂ := SimplicialCategoryProduct.π₂ (O (B B')) (B B')
  have hProd :
      (coherentNerveProductIso (O (B A)) (B A)).hom ≫ N.map (Pmap g) =
        (N.map (NativeCoherentOpposite.opHom (rsMap g)) ⊗ₘ N.map (rsMap g)) ≫
          (coherentNerveProductIso (O (B B')) (B B')).hom := by
    apply (cancel_mono (coherentNerveProductIso (O (B B')) (B B')).inv).1
    apply CartesianMonoidalCategory.hom_ext
    · have h : (coherentNerveProductIso (O (B B')) (B B')).inv ≫ fst _ _ = N.map π₁ :=
        (Iso.inv_comp_eq _).2 (coherentNerveProductIso_π₁ _ _).symm
      simp only [Category.assoc, h]
      rw [← N.map_comp, show Pmap g ≫ π₁ =
        SimplicialCategoryProduct.π₁ (O (B A)) (B A) ≫ NativeCoherentOpposite.opHom (rsMap g) from rfl,
        N.map_comp, coherentNerveProductIso_π₁_assoc, coherentNerveProductIso_π₁]
      exact (CartesianMonoidalCategory.tensorHom_fst _ _).symm
    · have h : (coherentNerveProductIso (O (B B')) (B B')).inv ≫ snd _ _ = N.map π₂ :=
        (Iso.inv_comp_eq _).2 (coherentNerveProductIso_π₂ _ _).symm
      simp only [Category.assoc, h]
      rw [← N.map_comp, show Pmap g ≫ π₂ = SimplicialCategoryProduct.π₂ (O (B A)) (B A) ≫ rsMap g from rfl,
        N.map_comp, coherentNerveProductIso_π₂_assoc, coherentNerveProductIso_π₂]
      exact (CartesianMonoidalCategory.tensorHom_snd _ _).symm
  unfold modelPair
  simp only [Category.assoc]
  rw [← printedSiteLift.map_comp, hProd, printedSiteLift.map_comp
      (N.map (NativeCoherentOpposite.opHom (rsMap g)) ⊗ₘ N.map (rsMap g))
        (coherentNerveProductIso (O (B B')) (B B')).hom]
  rw [← Functor.LaxMonoidal.μ_natural_assoc]
  simp only [tensorHom_comp_tensorHom_assoc, ← printedSiteLift.map_comp]
  dsimp only [N]
  rw [← h₁, ← h₂]

set_option backward.isDefEq.respectTransparency false in
/-- Coherent comparison from the original Yoneda diagram to restriction of the
target Yoneda diagram along the actual opposite site map. -/
def printedYonedaChangeOfSite {A B' : SSet.{u}} (g : A ⟶ B') :
    SSet.Homotopy (printedYonedaEmbedding A)
      ((SSet.uliftFunctor.{u+1,u}).map g ≫ printedYonedaEmbedding B' ≫ (pre ((SSet.uliftFunctor.{u+1,u}).map (opFunctor.map g))).app spaces.{u}) where
  h := MonoidalClosed.curry ((α_ _ _ _).inv ≫ (modelPair A ▷ Δ[1]) ≫ labelPrism (homTransformation g))
  h₀ := by
    change _ ≫ MonoidalClosed.curry _ = printedYonedaEmbedding A
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, printedYonedaEmbedding, uncurry_curry]
    have he : (printedSiteLift.obj A.op ◁ (SSet.ι₀ : printedSiteLift.obj A ⟶ _)) ≫ (α_ _ _ _).inv ≫
        (modelPair A ▷ Δ[1]) = modelPair A ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    have hc := congrArg (· ≫ labelPrism (homTransformation g)) he
    simpa only [Category.assoc, labelPrism_source, modelPair_yoneda] using hc
  h₁ := by
    change _ ≫ MonoidalClosed.curry _ =
      printedSiteLift.map g ≫ printedYonedaEmbedding B' ≫
        (pre (printedSiteLift.map (opFunctor.map g))).app spaces.{u}
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc (printedSiteLift.map g), uncurry_pre_app, uncurry_natural_left,
      printedYonedaEmbedding, uncurry_curry]
    have he : (printedSiteLift.obj A.op ◁ (SSet.ι₁ : printedSiteLift.obj A ⟶ _)) ≫ (α_ _ _ _).inv ≫
        (modelPair A ▷ Δ[1]) = modelPair A ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    have hc := congrArg (· ≫ labelPrism (homTransformation g)) he
    have ht : (SSet.ι₁ : printedSiteLift.obj (nerve.obj (P A)) ⟶ _) ≫
        labelPrism (homTransformation g) =
        printedSiteLift.map (nerve.map (Pmap g)) ≫ liftedSimplicialNerveMap (H B') :=
      (labelPrism_target _).trans (liftedNerve_comp _ _).symm
    rw [← MonoidalCategory.tensorHom_def_assoc]
    simpa only [Category.assoc, ht, modelPair_naturality_assoc, modelPair_yoneda] using hc
  rel := ((SSet.Subcomplex.isInitialBot (X := printedSiteLift.obj A)).isInitialObj (tensorRight Δ[1])).hom_ext _ _

end

end HigherToposTheory
