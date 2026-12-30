module

public import HigherToposTheory.Chapter4.ModelCategorySmallDiagramReduction
public import HigherToposTheory.Chapter4.StrictEnrichedSupportedChunkCover
public import HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import all HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import all HigherToposTheory.Chapter1.StrictSimplicialDiagrams
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import all HigherToposTheory.Chapter4.EnrichedChunkHomotopyClasses
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramUncurrying
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter5.SimplicialModelUniverseTransport

/-!
# Strict representatives on the original ordinary nerve

The ambient form of HTT Proposition 4.2.4.4 applies to the discrete
simplicial enrichment of the original ordinary index. The vertex of the
comparison is the nerve of that same strict diagram, as required in
HTT Corollary 4.2.4.8. For the injective model, the projective source
is sent through enriched injective fibrant replacement. Evaluation of the
replacement maps gives paths whose projections are the two restrictions.
The diagonal section makes both projections categorical equivalences.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra
  Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.EnrichedFunctorCategory
open LeanFormalizations.Quasicategories (enrichedFunctorTransport enrichedFunctorTransportEquiv
  fullyFaithfulSSetULift)
open scoped Simplicial

namespace HigherToposTheory.OriginalOrdinaryStrictModelComparison

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u v w

variable {I : Type u} [SmallCategory I]
  {A : Type v} [Category.{w} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

local notation "D" => discreteSimplicialCategory (Cat.of I)
local notation "E" => EnrichedFunctorCategory SSet D A
local notation "B" => (bifibrantObjects (⊤ : ObjectProperty A)).FullSubcategory

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] uliftEnrichment

/-- The canonical augmentation is a Bergner equivalence, since its
adjoint is the nerve isomorphism for the discrete enrichment. -/
theorem ordinaryAugmentation_bergnerWeakEquivalence (I : Type u) [SmallCategory I] :
    JoyalBergner.bergnerWeakEquivalences (coherentRealizationOrdinaryAugmentation I) := by
  let : ∀ x y : discreteSimplicialCategory (Cat.of I), (x ⟶[SSet.{u}] y).KanComplex := fun x y ↦ by
    let hom := (show I from x) ⟶ (show I from y)
    let e : (x ⟶[SSet.{u}] y) ≅ (SimplicialObject.const (Type u)).obj hom :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun α ↦ by
        simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
        apply ConcreteCategory.hom_ext
        exact DiscreteIndex.restrict α)
    exact LeanFormalizations.Quasicategories.kanComplex_of_iso e.hom
  rw [JoyalBergner.bergnerWeakEquivalences_iff]
  apply (SimplicialMap.isCategoricalEquivalence_iff_coherentNerveAdjunct
    (nerveToDiscreteSimplicialNerve I)).1
  rw [← discreteSimplicialNerveIso_hom]
  exact SimplicialMap.IsCategoricalEquivalence.of_isIso _

private def topBifibrantToLift :
    EnrichedFunctor SSet.{u} B (ULift.{u} (BifibrantObject A)) where
  obj b := ⟨⟨b.obj, b.property.2⟩⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]

private def liftToTopBifibrant :
    EnrichedFunctor SSet.{u} (ULift.{u} (BifibrantObject A)) B where
  obj b := ⟨b.down.obj, trivial, b.down.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]

private def topBifibrantNerveIso :
    enrichedNerve B ≅ enrichedNerve (ULift.{u} (BifibrantObject A)) where
  hom :=
    { app _ := ↾fun σ ↦ σ.comp SSet.{u} topBifibrantToLift
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
        EnrichedFunctor.comp_assoc _ _ _ }
  inv :=
    { app _ := ↾fun σ ↦ σ.comp SSet.{u} liftToTopBifibrant
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
        EnrichedFunctor.comp_assoc _ _ _ }
  hom_inv_id := by
    ext d σ
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
      simp [EnrichedFunctor.comp, topBifibrantToLift, liftToTopBifibrant])
  inv_hom_id := by
    ext d σ
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
      simp [EnrichedFunctor.comp, topBifibrantToLift, liftToTopBifibrant])

private def ambientNerveIso : enrichedNerve B ≅ modelBifibrantNerve.{u,v,w} A :=
  topBifibrantNerveIso ≪≫
    (simplicialNerveEnrichmentULiftIso.{u,v}
      (ForgetEnrichment SSet.{u} (ULift.{u} (BifibrantObject A)))).symm

private theorem functionSpaceVertexEquiv_curry_fst {K C : SSet.{v}} (g : K ⟶ C) :
    functionSpaceVertexEquiv K C g =
      SSet.yonedaEquiv (curry (CartesianMonoidalCategory.fst K Δ[0] ≫ g)) := by
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry',
    ← curry_natural_left, CartesianMonoidalCategory.rightUnitor_hom,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private theorem curry_vertex {K X Y : SSet.{v}} (f : K ⊗ X ⟶ Y) (x : X _⦋0⦌) :
    (functionSpaceVertexEquiv K Y).symm ((curry f).app _ x) =
      CartesianMonoidalCategory.lift (𝟙 K) (SSet.const x) ≫ f := by
  apply (functionSpaceVertexEquiv K Y).injective
  rw [Equiv.apply_symm_apply, functionSpaceVertexEquiv_curry_fst]
  let a : (Δ[0] : SSet.{v}) ⟶ X := SSet.yonedaEquiv.symm x
  have ha : SSet.yonedaEquiv a = x := Equiv.apply_symm_apply _ _
  rw [← ha, ← SSet.yonedaEquiv_comp, ← curry_natural_left]
  apply congrArg SSet.yonedaEquiv
  have h : K ◁ a = CartesianMonoidalCategory.fst K Δ[0] ≫
      CartesianMonoidalCategory.lift (𝟙 K) (SSet.const x) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [a, SSet.comp_const, SSet.yonedaEquiv_symm_zero]
  rw [h, ha, Category.assoc]

private abbrev evaluatedDiagram {P : ObjectProperty E}
    (h : ∀ (F : P.FullSubcategory) (j : D), bifibrantObjects (⊤ : ObjectProperty A)
      (F.obj.toEnrichedFunctor.obj j)) (F : P.FullSubcategory) :
    EnrichedFunctor SSet.{u} D B where
  obj j := ⟨F.obj.toEnrichedFunctor.obj j, h F j⟩
  map := F.obj.toEnrichedFunctor.map
  map_id := F.obj.toEnrichedFunctor.map_id
  map_comp := F.obj.toEnrichedFunctor.map_comp

private def ordinaryDiagramNerve {P : ObjectProperty E}
    (h : ∀ (F : P.FullSubcategory) (j : D), bifibrantObjects (⊤ : ObjectProperty A)
      (F.obj.toEnrichedFunctor.obj j)) (F : P.FullSubcategory) :
    (SSet.uliftFunctor.{v,u}).obj (nerve I) ⟶ enrichedNerve B where
  app n := ↾fun c ↦ ((nerveToDiscreteSimplicialNerve I).app n c.down).comp _
    (evaluatedDiagram h F)
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro c
    change ((nerveToDiscreteSimplicialNerve I).app e ((nerve I).map f c.down)).comp _
        (evaluatedDiagram h F) =
      (SimplicialThickening.functor f.unop.toOrderHom.uliftMap).comp _
        (((nerveToDiscreteSimplicialNerve I).app d c.down).comp _ (evaluatedDiagram h F))
    rw [← EnrichedFunctor.comp_assoc]
    exact congrArg (fun σ ↦ σ.comp _ (evaluatedDiagram h F))
      ((nerveToDiscreteSimplicialNerve I).naturality_apply f c.down)

private theorem restriction_vertex {P : ObjectProperty E}
    (h : ∀ (F : P.FullSubcategory) (j : D), bifibrantObjects (⊤ : ObjectProperty A)
      (F.obj.toEnrichedFunctor.obj j))
    (x : (enrichedNerve P.FullSubcategory) _⦋0⦌) :
    (functionSpaceVertexEquiv _ _).symm
      ((restriction D P (bifibrantObjects ⊤) h (coherentRealizationOrdinaryAugmentation I)).app _ x) =
      ordinaryDiagramNerve h (x.obj ⟨⟨0⟩⟩) := by
  change (functionSpaceVertexEquiv _ _).symm ((curry
    ((SSet.uliftFunctor.{v,u}).map
      (coherentRealizationAdjunction.homEquiv _ _ (coherentRealizationOrdinaryAugmentation I)) ▷
        enrichedNerve P.FullSubcategory ≫ nerveEvaluation D P (bifibrantObjects ⊤) h)).app _ x) = _
  rw [curry_vertex]
  simp only [coherentRealizationOrdinaryAugmentation, Equiv.apply_symm_apply]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro c
  let β := (nerveToDiscreteSimplicialNerve I).app n c.down
  let F := x.obj ⟨⟨0⟩⟩
  let θ := SimplexCategory.const n.unop ⦋0⦌ 0
  let α := (SimplicialThickening.functor θ.toOrderHom.uliftMap).comp SSet.{u} x
  change evaluate D P (bifibrantObjects ⊤) h α β =
    β.comp SSet.{u} (evaluatedDiagram h F)
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id, EnrichedFunctor.comp]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  rw [evaluate_map_app]
  change compAt ((EnrichedFunctorCategory.diagramEnrichedHomProjection F.obj.toEnrichedFunctor
      F.obj.toEnrichedFunctor (β.obj i)).app d
    ((α.map i j).app d t)) _ = _
  have he : (α.map i j).app d t = (eId SSet.{u} F).app d PUnit.unit := by
    let z : SimplicialThickening (ULift.{u} (Fin 1)) := ⟨⟨0⟩⟩
    change (x.map z z).app d _ = _
    have hconst := SimplicialThickening.hom_ext_of_subsingleton (i := z) (j := z)
      ((SimplicialThickening.functor θ.toOrderHom.uliftMap).map i j)
      (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} z)
    exact (congrArg (fun p ↦ (x.map z z).app d p) (congr($(hconst).app d t))).trans
      (congr($(x.map_id z).app d PUnit.unit))
  rw [he]
  have hπ := congr($(EnrichedFunctorCategory.diagram_eId_π F.obj (β.obj i)).app d PUnit.unit)
  change (EnrichedFunctorCategory.diagramEnrichedHomProjection F.obj.toEnrichedFunctor
      F.obj.toEnrichedFunctor (β.obj i)).app d
    ((eId SSet.{u} F).app d PUnit.unit) = idAt d (F.obj.toEnrichedFunctor.obj (β.obj i)) at hπ
  rw [hπ]
  exact idAt_comp _


private theorem transport_chain {C : Type (max u v)} [EnrichedCategory SSet.{u} C]
    (G : I ⥤ ForgetEnrichment SSet.{u} C) {n : ℕ} (c : ComposableArrows I n) :
    enrichedFunctorTransport (SSet.uliftFunctor.{v,u}) (ordinaryChainSimplex (c ⋙ G)) =
      (uliftOrdinalEnrichedFunctor.{u,v} n).comp SSet.{max u v}
        (ordinaryChainSimplex (c ⋙ (G ⋙ (SplitUniverseQuillen.ordinaryEquiv.{u,v} C).functor))) := by
  let L := SSet.uliftFunctor.{v,u}
  let H := (SplitUniverseQuillen.ordinaryEquiv.{u,v} C).functor
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  let i' : SimplicialThickening (ULift.{u} (Fin (n + 1))) := i
  let j' : SimplicialThickening (ULift.{u} (Fin (n + 1))) := j
  let k : i'.as.down ≤ j'.as.down := pathDownLE (i := i') (j := j') (t.down.obj 0)
  let hi := (uliftOrdinalEnrichedFunctor.{u,v} n).obj i
  let hj := (uliftOrdinalEnrichedFunctor.{u,v} n).obj j
  have k' : hi.as.down ≤ hj.as.down := k
  change ULift.up (((ordinaryChainSimplex (c ⋙ G)).map i' j').app d t.down) =
    ((ordinaryChainSimplex (c ⋙ (G ⋙ H))).map hi hj).app d
      (((uliftOrdinalEnrichedFunctor.{u,v} n).map i j).app d t)
  rw [ordinaryChainSimplex_map _ _ _ k, ordinaryChainSimplex_map _ _ _ k']
  let f := G.map (c.map (homOfLE k))
  change ULift.up ((ForgetEnrichment.homTo SSet.{u} f).app d PUnit.unit) =
    (ForgetEnrichment.homTo SSet.{max u v} (H.map f)).app d PUnit.unit
  rw [SplitUniverseQuillen.ordinaryEquiv_homTo]
  rfl

private theorem ordinaryDiagramNerve_ambient {P : ObjectProperty E}
    (h : ∀ (F : P.FullSubcategory) (j : D), bifibrantObjects (⊤ : ObjectProperty A)
      (F.obj.toEnrichedFunctor.obj j)) (F : P.FullSubcategory) :
    ordinaryDiagramNerve h F ≫ (ambientNerveIso (A := A)).hom =
      bifibrantDiagramNerve (pointwiseBifibrantDiagram
        (DiscreteIndex.forget F.obj.toEnrichedFunctor) (fun j ↦ (h F j).2)) := by
  let F' := pointwiseBifibrantDiagram (DiscreteIndex.forget F.obj.toEnrichedFunctor) (fun j ↦ (h F j).2)
  let C := ULift.{u} (BifibrantObject A)
  let : EnrichedOrdinaryCategory SSet.{u} C :=
    { __ := uliftEnrichment (BifibrantObject A)
      homEquiv := eHomEquiv SSet.{u} (C := BifibrantObject A)
      homEquiv_id X := eHomEquiv_id SSet.{u} X.down
      homEquiv_comp {X Y Z} f g := eHomEquiv_comp SSet.{u}
        (show X.down ⟶ Y.down from f) (show Y.down ⟶ Z.down from g) }
  let G : I ⥤ ForgetEnrichment SSet.{u} C :=
    F' ⋙ ULift.upFunctor ⋙ ForgetEnrichment.equivInverse SSet.{u} C
  have hG : (evaluatedDiagram h F).comp SSet.{u} topBifibrantToLift =
      (show EnrichedFunctor SSet.{u} D (ForgetEnrichment SSet.{u} C) from ordinaryFunctorEnriched G) := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id, EnrichedFunctor.comp]
    change F.obj.toEnrichedFunctor.map i j =
      (DiscreteIndex.enrich (DiscreteIndex.forget F.obj.toEnrichedFunctor)).map i j
    apply DiscreteIndex.point_ext
    intro f
    rw [DiscreteIndex.point_enrich, DiscreteIndex.point_forget]
  apply (cancel_mono (simplicialNerveEnrichmentULiftIso.{u,v} (ForgetEnrichment SSet.{u} C)).hom).1
  rw [Category.assoc]
  change ordinaryDiagramNerve h F ≫ ((topBifibrantNerveIso (A := A)).hom ≫
      (simplicialNerveEnrichmentULiftIso.{u,v} (ForgetEnrichment SSet.{u} C)).inv) ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro c
  apply (enrichedFunctorTransportEquiv (SSet.uliftFunctor.{v,u}) fullyFaithfulSSetULift).injective
  let σ := ordinaryChainSimplex
    (c.down ⋙ (G ⋙ (SplitUniverseQuillen.ordinaryEquiv.{u,v} C).functor))
  change enrichedFunctorTransport (SSet.uliftFunctor.{v,u})
      ((((nerveToDiscreteSimplicialNerve I).app d c.down).comp _ (evaluatedDiagram h F)).comp _
        topBifibrantToLift) =
    enrichedFunctorTransport (SSet.uliftFunctor.{v,u})
      (HigherToposTheory.nerveSimplexEquiv (ForgetEnrichment SSet.{u} C) d σ)
  rw [nerveSimplexEquiv_transport, EnrichedFunctor.comp_assoc, hG]
  change enrichedFunctorTransport (SSet.uliftFunctor.{v,u})
    ((discreteNerveChain c.down).comp _ (ordinaryFunctorEnriched G)) = _
  rw [discreteNerveChain_comp_enriched]
  exact transport_chain G c.down

section AmbientTensors

variable (S : SimplicialTensorCotensor.{u} (C := A))

private def tensors : EnrichedTensors SSet.{u} A where
  tensor X K := (S.tensor.obj X).obj K
  unit X K := (S.tensorHom.adj X).unit.app K
  represents X Y K L := by
    let m := (S.tensorHom.adj X).unit.app K
    let g := (m ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} X ((S.tensor.obj X).obj K) Y
    let : IsIso (curry g) := S.isIso_tensor X Y K
    let e : (L ⟶ ((S.tensor.obj X).obj K ⟶[SSet.{u}] Y)) ≃ (K ⊗ L ⟶ (X ⟶[SSet.{u}] Y)) :=
      (Iso.homCongr (Iso.refl _) (asIso (curry g))).trans ((ihom.adjunction K).homEquiv L _).symm
    convert e.bijective using 1
    funext f
    change _ = uncurry (f ≫ curry g)
    rw [uncurry_natural_left, uncurry_curry]
    simp only [g, ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    rfl

private def cotensors : EnrichedCotensors SSet.{u} A where
  cotensor Y K := (S.cotensor.obj (op K)).obj Y
  counit Y K := S.tensorHom.homEquiv ((S.tensorCotensor.adj K).counit.app Y)
  represents Y X K L := by
    let m := S.tensorHom.homEquiv ((S.tensorCotensor.adj K).counit.app Y)
    let Q := X ⟶[SSet.{u}] (S.cotensor.obj (op K)).obj Y
    let g := (β_ K Q).hom ≫ Q ◁ m ≫ eComp SSet.{u} X ((S.cotensor.obj (op K)).obj Y) Y
    let : IsIso (curry g) := S.isIso_cotensor X Y K
    let e : (L ⟶ Q) ≃ (L ⊗ K ⟶ (X ⟶[SSet.{u}] Y)) :=
      (Iso.homCongr (Iso.refl _) (asIso (curry g))).trans
        (((ihom.adjunction K).homEquiv L _).symm.trans (Iso.homCongr (β_ K L) (Iso.refl _)))
    convert e.bijective using 1
    funext f
    change _ = (β_ K L).inv ≫ uncurry (f ≫ curry g)
    rw [uncurry_natural_left, uncurry_curry]
    change _ = (β_ K L).inv ≫ K ◁ f ≫ (β_ K Q).hom ≫ Q ◁ m ≫ _
    rw [BraidedCategory.braiding_naturality_right_assoc, Iso.inv_hom_id_assoc]
    change (f ⊗ₘ m) ≫ _ = f ▷ K ≫ Q ◁ m ≫ _
    rw [tensorHom_def_assoc]

omit [ModelCategory A] in
private theorem tensors_homEquiv (X : A) (K : SSet.{u}) {Y : A} (f : (tensors S).tensor X K ⟶ Y) :
    (tensors S).homEquiv X K Y f = (S.tensorHom.adj X).homEquiv K Y f := by
  rw [EnrichedTensors.homEquiv_apply, Adjunction.homEquiv_unit]
  rfl

omit [ModelCategory A] in
private theorem tensors_bifunctor : (tensors S).tensorBifunctor = S.tensor := by
  have hx (X : A) : (tensors S).tensorParameter X = S.tensor.obj X := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun K L f ↦ ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply ((tensors S).homEquiv X K _).injective
    rw [EnrichedTensors.homEquiv_apply, EnrichedTensors.unit_tensorParameter_map, tensors_homEquiv,
      Adjunction.homEquiv_unit]
    exact (S.tensorHom.adj X).unit.naturality f
  refine CategoryTheory.Functor.ext hx (fun X Y f ↦ ?_)
  ext K
  simp only [eqToHom_app, eqToHom_refl, NatTrans.comp_app, Category.id_comp, Category.comp_id]
  apply ((tensors S).homEquiv X K _).injective
  change (tensors S).homEquiv X K _ ((tensors S).coefficientMap f K) =
    (tensors S).homEquiv X K _ ((S.tensor.map f).app K)
  rw [EnrichedTensors.coefficientMap, Equiv.apply_symm_apply, tensors_homEquiv]
  have hn := S.tensorHom.homEquiv_naturality_one f (𝟙 ((S.tensor.obj Y).obj K))
  rw [Category.comp_id] at hn
  exact (congrArg (fun a ↦ a ≫ eHomWhiskerRight SSet.{u} f _)
    ((S.tensorHom.adj Y).homEquiv_id _).symm).trans hn.symm

attribute [local instance] kanQuillenModelCategory

private theorem tensors_compatible (hS : S.IsModelCompatible) : (tensors S).IsModelCompatible := by
  have h (T : A ⥤ SSet.{u} ⥤ A) (hT : T = S.tensor) :
      ∀ ⦃X Y : A⦄ ⦃K L : SSet.{u}⦄ (i : X ⟶ Y) (j : K ⟶ L) (P : T.PushoutObjObj i j),
        cofibrations A i → cofibrations SSet.{u} j → cofibrations A P.ι ∧
        ((weakEquivalences A i ∨ weakEquivalences SSet.{u} j) → weakEquivalences A P.ι) := by
    subst T
    intro X Y K L i j P hi hj
    let : Mono j := (SSet.modelCategoryQuillen.cofibration_iff j).1 ((cofibration_iff j).2 hj)
    let Q := Functor.PushoutObjObj.ofHasPushout S.tensor i j
    let e := Q.isPushout.isoIsPushout _ _ P.isPushout
    have he : e.hom ≫ P.ι = Q.ι := by
      apply Q.hom_ext <;> simp [e]
    let e' : Arrow.mk Q.ι ≅ Arrow.mk P.ι :=
      Arrow.isoMk e (Iso.refl _) (by simpa only [Arrow.mk_hom, Iso.refl_hom, Category.comp_id] using he)
    have hc := hS.1 i j ((cofibration_iff i).2 hi) inferInstance
    refine ⟨((cofibrations A).arrow_mk_iso_iff e').1 ((cofibration_iff _).1 hc), ?_⟩
    intro hw
    apply ((weakEquivalences A).arrow_mk_iso_iff e').1
    exact (hS.2 i j ((cofibration_iff i).2 hi) inferInstance
      (hw.imp ((weakEquivalence_iff i).2) (fun hj' ↦
        (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).2 ⟨inferInstance, hj'⟩))).2
  exact h _ (tensors_bifunctor S)

end AmbientTensors

section FibrantReplacement

open SimplicialArrowFactorization

variable {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory SSet.{u} C] [HasTerminal C]
  (T : EnrichedTensors SSet.{u} C)

private def terminalArrowFamily : EnrichedFunctor SSet.{u} C (Arrows C) where
  obj X := arrowDiagram (terminal.from X)
  map X Y := squareLift (𝟙 _) (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} _)
    (by
      let : (eCoyoneda SSet.{u} X).IsRightAdjoint := (T.tensorParameterAdjunction X).isRightAdjoint
      exact (IsTerminal.isTerminalObj (eCoyoneda SSet.{u} X) _ terminalIsTerminal).hom_ext _ _)
  map_id X := by
    apply diagramEnrichedHom_ext
    intro j
    cases j
    · simp only [Category.assoc, squareLift_source, diagram_eId_π, Category.comp_id]
      rfl
    · simp only [Category.assoc, squareLift_target, diagram_eId_π]
      let : (eCoyoneda SSet.{u} (⊤_ C)).IsRightAdjoint :=
        (T.tensorParameterAdjunction (⊤_ C)).isRightAdjoint
      exact (IsTerminal.isTerminalObj (eCoyoneda SSet.{u} (⊤_ C)) _ terminalIsTerminal).hom_ext _ _
  map_comp X Y Z := by
    apply diagramEnrichedHom_ext
    intro j
    cases j
    · simp only [Category.assoc, squareLift_source, diagram_eComp_π,
        tensorHom_comp_tensorHom_assoc, id_tensorHom_id, Category.id_comp, Category.comp_id]
      rfl
    · simp only [Category.assoc, squareLift_target, diagram_eComp_π,
        tensorHom_comp_tensorHom_assoc]
      let : (eCoyoneda SSet.{u} (⊤_ C)).IsRightAdjoint :=
        (T.tensorParameterAdjunction (⊤_ C)).isRightAdjoint
      exact (IsTerminal.isTerminalObj (eCoyoneda SSet.{u} (⊤_ C)) _ terminalIsTerminal).hom_ext _ _

@[simp, reassoc]
private theorem terminalArrowFamily_map_source (X Y : C) :
    (terminalArrowFamily T).map X Y ≫
      diagramEnrichedHomProjection ((terminalArrowFamily T).obj X).toEnrichedFunctor
          ((terminalArrowFamily T).obj Y).toEnrichedFunctor .source = 𝟙 _ :=
  by
    unfold terminalArrowFamily
    rw [squareLift_source]

end FibrantReplacement

section PathTransport

open EnrichedChunkPathObject
open CartesianMonoidalCategory (lift fst snd)

variable {C : Type (max u v)} [Category.{u} C] [ModelCategory C]
  [EnrichedOrdinaryCategory SSet.{u} C] {U : ObjectProperty C}
  (T : EnrichedTensors SSet.{u} C) (R : EnrichedCotensors SSet.{u} C)

attribute [local instance] kanQuillenModelCategory

include R in
private theorem pathLeft_fibration (hT : T.IsModelCompatible) (X Y : Paths U) :
    Fibration (Span.leftMap X.val Y.val) := by
  let : (Span.RightHom X.val Y.val).KanComplex := by
    let : IsCofibrant X.val.right.obj := X.property.2.2.1.1
    let : IsFibrant Y.val.right.obj := Y.property.2.2.1.2
    exact T.kanComplex_hom R hT _ _
  let : Fibration (Span.endMap X.val Y.val) := endpointHom_fibration T R hT X Y
  let : Fibration (fst (Span.LeftHom X.val Y.val) (Span.RightHom X.val Y.val)) := by
    let e := CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})
    have hR : Fibration (e.from (Span.RightHom X.val Y.val)) :=
      (isFibrant_iff_of_isTerminal _ e).1 inferInstance
    exact (fibration_iff _).2 ((fibrations SSet.{u}).of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _) e).flip (mem_fibrations _))
  infer_instance

include R in
private theorem pathLeft_isCategoricalEquivalence (hT : T.IsModelCompatible)
    (F : ProductFactorization.{u} U) :
    SimplicialMap.IsCategoricalEquivalence
      (simplicialNerveMapOfEnrichedFunctor (Paths U) leftEndpoint) := by
  let p := simplicialEnrichmentULiftMap.{u,v} (Paths U) (leftEndpoint (U := U))
  let e₁ := simplicialNerveEnrichmentULiftIso.{u,v} (ForgetEnrichment SSet.{u} (Paths U))
  let e₂ := simplicialNerveEnrichmentULiftIso.{u,v} (ForgetEnrichment SSet.{u} (BifibrantChunk U))
  suffices hp : SimplicialMap.IsCategoricalEquivalence (simplicialNerveFunctor.map p) by
    have he := simplicialNerveEnrichmentULiftIso_naturality.{u,v} (Paths U) (leftEndpoint (U := U))
    change simplicialNerveFunctor.map p ≫ e₂.hom = e₁.hom ≫ _ at he
    exact .of_precomp (.of_isIso e₁.hom) (he ▸ hp.comp (.of_isIso e₂.hom))
  have hp : (monomorphisms SSet.{max u v}).rlp (simplicialNerveFunctor.map p) := by
    apply JoyalBergner.nerve_rlp_monomorphisms
    apply (JoyalBergner.bergnerGenerators_rlp_iff p).2
    refine ⟨fun Y ↦ ⟨(sectionFunctor F).obj Y, rfl⟩, fun X Y ↦ ?_⟩
    let : Fibration (Span.leftMap X.val Y.val) := pathLeft_fibration T R hT X Y
    change (monomorphisms SSet.{max u v}).rlp
      ((SSet.uliftFunctor.{v,u}).map (Span.leftMap X.val Y.val))
    exact (SplitUniverseQuillen.trivialFibration_ulift.{u,v} _
      ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2
        (leftEndpoint_hom_weakEquivalence T R hT X Y))).2
  let := joyalModelCategory.{max u v}
  apply (joyalModelCategory_weakEquivalences_iff _).1
  have ht : trivialFibrations SSet.{max u v} (simplicialNerveFunctor.map p) := by
    rw [← cofibrations_rlp, joyalModelCategory_classes.1]
    exact hp
  exact ht.2

include R in
private theorem pathPostcompositions (hT : T.IsModelCompatible)
    (F : ProductFactorization.{u} U) (J : SSet.{max u v}) :
    SimplicialMap.IsCategoricalEquivalence ((ihom J).map
      (simplicialNerveMapOfEnrichedFunctor (Paths U) leftEndpoint)) ∧
    SimplicialMap.IsCategoricalEquivalence ((ihom J).map
      (simplicialNerveMapOfEnrichedFunctor (Paths U) rightEndpoint)) := by
  let l := simplicialNerveMapOfEnrichedFunctor (Paths U) leftEndpoint
  let r := simplicialNerveMapOfEnrichedFunctor (Paths U) rightEndpoint
  let j := simplicialNerveMapOfEnrichedFunctor (BifibrantChunk U) (sectionFunctor F)
  let hB (X Y : BifibrantChunk U) : (X ⟶[SSet.{u}] Y).KanComplex := by
    let : IsCofibrant X.obj := X.property.2.1
    let : IsFibrant Y.obj := Y.property.2.2
    exact T.kanComplex_hom R hT _ _
  let hP (X Y : Paths U) : (X ⟶[SSet.{u}] Y).KanComplex := by
    let : (X.left ⟶[SSet.{u}] Y.left).KanComplex := hB _ _
    let : Fibration (leftEndpoint.map X Y) := pathLeft_fibration T R hT X Y
    exact isFibrant_of_fibration (leftEndpoint.map X Y)
  let : (enrichedNerve (BifibrantChunk U)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} (BifibrantChunk U)) _ _ hB
  let : (enrichedNerve (Paths U)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} (Paths U)) _ _ hP
  have hl : SimplicialMap.IsCategoricalEquivalence l := pathLeft_isCategoricalEquivalence T R hT F
  have h₁ : j ≫ l = 𝟙 (enrichedNerve (BifibrantChunk U)) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    change (x.comp _ (sectionFunctor F)).comp _ leftEndpoint = x
    rw [EnrichedFunctor.comp_assoc, section_left]
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
      simp [EnrichedFunctor.comp, EnrichedFunctor.id])
  have h₂ : j ≫ r = 𝟙 (enrichedNerve (BifibrantChunk U)) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    change (x.comp _ (sectionFunctor F)).comp _ rightEndpoint = x
    rw [EnrichedFunctor.comp_assoc, section_right]
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
      simp [EnrichedFunctor.comp, EnrichedFunctor.id])
  have hj : SimplicialMap.IsCategoricalEquivalence j :=
    .of_postcomp hl (h₁.symm ▸ .id _)
  have hr : SimplicialMap.IsCategoricalEquivalence r :=
    .of_precomp hj (h₂.symm ▸ .id _)
  exact ⟨hl.functorSimplicialSet_postcomp J, hr.functorSimplicialSet_postcomp J⟩

end PathTransport

section ReplacementPaths

open EnrichedChunkPathObject

variable {A₁ : Type (max u v)} [Category.{u} A₁] [ModelCategory A₁]
  [EnrichedOrdinaryCategory SSet.{u} A₁]

local notation "E₁" => EnrichedFunctorCategory SSet D A₁
local notation "B₁" => (bifibrantObjects (⊤ : ObjectProperty A₁)).FullSubcategory

private structure Replacement
    (Pd Qd : ObjectProperty (EnrichedFunctorCategory SSet.{u} (discreteSimplicialCategory (Cat.of I)) A₁)) where
  functor : EnrichedFunctor SSet.{u} Pd.FullSubcategory Qd.FullSubcategory
  app (X : Pd.FullSubcategory) : X.obj ⟶ (functor.obj X).obj
  naturality (X Y : Pd.FullSubcategory) :
    (show (X.obj ⟶[SSet.{u}] Y.obj) ⟶ ((functor.obj X).obj ⟶[SSet.{u}] (functor.obj Y).obj)
      from functor.map X Y) ≫ eHomWhiskerRight SSet.{u} (C := E₁) (app X) (functor.obj Y).obj =
      eHomWhiskerLeft SSet.{u} (C := E₁) X.obj (app Y)


private abbrev Replacement.component
    {Pd Qd : ObjectProperty E₁} (replacement : Replacement Pd Qd) (X : Pd.FullSubcategory) (j : D) :
    X.obj.toEnrichedFunctor.obj j ⟶ (replacement.functor.obj X).obj.toEnrichedFunctor.obj j :=
  EnrichedFunctorCategory.component (V := SSet.{u}) (C := ↑D) (A := A₁) (replacement.app X) j

variable {K : SmallSimplicialCategory.{u}}
variable {Pd Qd : ObjectProperty (EnrichedFunctorCategory SSet.{u} (discreteSimplicialCategory (Cat.of I)) A₁)}
private abbrev EvaluatesBifibrant (Pd : ObjectProperty E₁) : Prop :=
  ∀ (F : Pd.FullSubcategory) (j : D), bifibrantObjects (⊤ : ObjectProperty A₁) (F.obj.toEnrichedFunctor.obj j)

private abbrev evaluated {Pd : ObjectProperty E₁}
    (h : ∀ (F : Pd.FullSubcategory) (j : D), bifibrantObjects (⊤ : ObjectProperty A₁)
      (F.obj.toEnrichedFunctor.obj j))
    (α : EnrichedFunctor SSet.{u} K Pd.FullSubcategory) (β : K ⟶ D) :
    EnrichedFunctor SSet.{u} K B₁ :=
  evaluate D Pd (bifibrantObjects ⊤) h α β

private abbrev Replacement.mapFamily (replacement : Replacement Pd Qd)
    (α : EnrichedFunctor SSet.{u} K Pd.FullSubcategory) :
    EnrichedFunctor SSet.{u} K Qd.FullSubcategory :=
  α.comp SSet.{u} replacement.functor

private abbrev Replacement.PointwiseWeak (replacement : Replacement Pd Qd) : Prop :=
  ∀ (X : Pd.FullSubcategory) (j : D), WeakEquivalence (replacement.component X j)

private theorem evaluatedNaturality
    (hP : EvaluatesBifibrant Pd) (hQ : EvaluatesBifibrant Qd) (replacement : Replacement Pd Qd)
    (α : EnrichedFunctor SSet.{u} K Pd.FullSubcategory) (β : K ⟶ D) (i j : K) :
    (evaluated (Pd := Pd) hP α β).map i j ≫ eHomWhiskerLeft SSet.{u} (C := A₁)
      ((evaluated (Pd := Pd) hP α β).obj i).obj (replacement.component (α.obj j) (β.obj j)) =
    (evaluated (Pd := Qd) hQ (replacement.mapFamily α) β).map i j ≫ eHomWhiskerRight SSet.{u} (C := A₁)
      (replacement.component (α.obj i) (β.obj i))
      ((evaluated (Pd := Qd) hQ (replacement.mapFamily α) β).obj j).obj := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro t
  let x := β.obj i
  let y := β.obj j
  let f := (β.map i j).app n t
  let a := replacement.component (α.obj i) x
  let b := replacement.component (α.obj j) y
  have h₁ := congr($(component_naturality (replacement.app (α.obj j)) x y).app n f)
  have h₂ := congrArg (fun k ↦ k ≫ diagramEnrichedHomProjection (α.obj i).obj.toEnrichedFunctor
      (replacement.functor.obj (α.obj j)).obj.toEnrichedFunctor x)
    (replacement.naturality (α.obj i) (α.obj j)).symm
  simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π] at h₂
  rw [← Category.assoc] at h₂
  have hh := congr($(h₂).app n ((α.map i j).app n t))
  change (eHomWhiskerLeft SSet.{u} _ b).app n (((evaluated (Pd := Pd) hP α β).map i j).app n t) =
    (eHomWhiskerRight SSet.{u} a _).app n
      (((evaluated (Pd := Qd) hQ (replacement.mapFamily α) β).map i j).app n t)
  rw [evaluate_map_app, evaluate_map_app]
  simp only [NatTrans.comp_app, types_comp_apply] at h₁ hh
  rw [whiskerLeft_app, whiskerRight_app] at h₁ hh ⊢
  rw [compAt_assoc', h₁, ← compAt_assoc']
  exact (congrArg (fun z ↦ compAt z
    (((replacement.functor.obj (α.obj j)).obj.toEnrichedFunctor.map x y).app n f)) hh).trans
    (compAt_assoc' _ _ _)

private def evaluatedSpan
    (hP : EvaluatesBifibrant Pd) (hQ : EvaluatesBifibrant Qd) (replacement : Replacement Pd Qd)
    (α : EnrichedFunctor SSet.{u} K Pd.FullSubcategory) (β : K ⟶ D) :
    EnrichedFunctor SSet.{u} K (Span (⊤ : ObjectProperty A₁)) := by
  let X : EnrichedFunctor SSet.{u} K B₁ := evaluated (Pd := Pd) hP α β
  let Y : EnrichedFunctor SSet.{u} K B₁ := evaluated (Pd := Qd) hQ (replacement.mapFamily α) β
  let obj (i : K) : Span (⊤ : ObjectProperty A₁) :=
    ⟨⟨(X.obj i).obj, trivial⟩, ⟨(X.obj i).obj, trivial⟩, ⟨(Y.obj i).obj, trivial⟩,
      𝟙 _, replacement.component (α.obj i) (β.obj i)⟩
  let hom (i j : K) := Span.homLift (X := obj i) (Y := obj j)
    (X.map i j) (X.map i j) (Y.map i j)
    (by simp [obj, eHomWhiskerLeft_id, eHomWhiskerRight_id])
    (evaluatedNaturality hP hQ replacement α β i j)
  exact
    { obj
      map := hom
      map_id i := by
        apply Span.hom_ext
        · change (eId SSet.{u} i ≫ hom i i) ≫ _ = Span.id (obj i) ≫ Span.apexMap _ _
          simp only [hom, Category.assoc, Span.homLift_apex, Span.id_apex, X.map_id]
          rfl
        · change (eId SSet.{u} i ≫ hom i i) ≫ _ = Span.id (obj i) ≫ Span.leftMap _ _
          simp only [hom, Category.assoc, Span.homLift_left, Span.id_left, X.map_id]
          rfl
        · change (eId SSet.{u} i ≫ hom i i) ≫ _ = Span.id (obj i) ≫ Span.rightMap _ _
          simp only [hom, Category.assoc, Span.homLift_right, Span.id_right, Y.map_id]
          rfl
      map_comp i j k := by
        apply Span.hom_ext
        · change (eComp SSet.{u} i j k ≫ hom i k) ≫ Span.apexMap _ _ =
            ((hom i j ⊗ₘ hom j k) ≫ Span.comp (obj i) (obj j) (obj k)) ≫ Span.apexMap _ _
          simp only [hom, Category.assoc, Span.homLift_apex, Span.comp_apex,
            tensorHom_comp_tensorHom_assoc, X.map_comp]
          rfl
        · change (eComp SSet.{u} i j k ≫ hom i k) ≫ Span.leftMap _ _ =
            ((hom i j ⊗ₘ hom j k) ≫ Span.comp (obj i) (obj j) (obj k)) ≫ Span.leftMap _ _
          simp only [hom, Category.assoc, Span.homLift_left, Span.comp_left,
            tensorHom_comp_tensorHom_assoc, X.map_comp]
          rfl
        · change (eComp SSet.{u} i j k ≫ hom i k) ≫ Span.rightMap _ _ =
            ((hom i j ⊗ₘ hom j k) ≫ Span.comp (obj i) (obj j) (obj k)) ≫ Span.rightMap _ _
          simp only [hom, Category.assoc, Span.homLift_right, Span.comp_right,
            tensorHom_comp_tensorHom_assoc, Y.map_comp]
          rfl }

private def evaluatedPath
    (hP : EvaluatesBifibrant Pd) (hQ : EvaluatesBifibrant Qd) (replacement : Replacement Pd Qd)
    (F : ProductFactorization.{u} (⊤ : ObjectProperty A₁))
    (α : EnrichedFunctor SSet.{u} K Pd.FullSubcategory) (β : K ⟶ D)
    (hr : replacement.PointwiseWeak) :
    EnrichedFunctor SSet.{u} K (Paths (⊤ : ObjectProperty A₁)) := by
  let X : EnrichedFunctor SSet.{u} K B₁ := evaluated (Pd := Pd) hP α β
  let Y : EnrichedFunctor SSet.{u} K B₁ := evaluated (Pd := Qd) hQ (replacement.mapFamily α) β
  let H := evaluatedSpan hP hQ replacement α β
  let p := H.comp SSet.{u} F.replace
  exact
    { obj i := ⟨p.obj i, F.isPath_replace (H.obj i)
        (X.obj i).property.2.1 (X.obj i).property.2 (Y.obj i).property.2
        (inferInstanceAs (WeakEquivalence (𝟙 (X.obj i).obj))) (hr (α.obj i) (β.obj i))⟩
      map := p.map
      map_id := p.map_id
      map_comp := p.map_comp }

private theorem evaluatedPath_left
    (hP : EvaluatesBifibrant Pd) (hQ : EvaluatesBifibrant Qd) (replacement : Replacement Pd Qd)
    (F : ProductFactorization.{u} (⊤ : ObjectProperty A₁))
    (α : EnrichedFunctor SSet.{u} K Pd.FullSubcategory) (β : K ⟶ D)
    (hr : replacement.PointwiseWeak) :
    (evaluatedPath hP hQ replacement F α β hr).comp SSet.{u} leftEndpoint = evaluated (Pd := Pd) hP α β := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
  simp [evaluatedPath, evaluatedSpan, ProductFactorization.replace, EnrichedFunctor.comp, leftEndpoint]

private theorem evaluatedPath_right
    (hP : EvaluatesBifibrant Pd) (hQ : EvaluatesBifibrant Qd) (replacement : Replacement Pd Qd)
    (F : ProductFactorization.{u} (⊤ : ObjectProperty A₁))
    (α : EnrichedFunctor SSet.{u} K Pd.FullSubcategory) (β : K ⟶ D)
    (hr : replacement.PointwiseWeak) :
    (evaluatedPath hP hQ replacement F α β hr).comp SSet.{u} rightEndpoint =
      evaluated (Pd := Qd) hQ (replacement.mapFamily α) β := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
  simp [evaluatedPath, evaluatedSpan, ProductFactorization.replace, EnrichedFunctor.comp, rightEndpoint]

private theorem enrichedMap_heq {X Y : Type*} [EnrichedCategory SSet.{u} X]
    [EnrichedCategory SSet.{u} Y] {F G : EnrichedFunctor SSet.{u} X Y}
    (h : F = G) (i j : X) : HEq (F.map i j) (G.map i j) := h ▸ HEq.rfl

set_option maxHeartbeats 1000000 in
private theorem evaluatedPath_precomp
    (hP : EvaluatesBifibrant Pd) (hQ : EvaluatesBifibrant Qd) (replacement : Replacement Pd Qd)
    {J : SmallSimplicialCategory.{u}} (k : J ⟶ K)
    (F : ProductFactorization.{u} (⊤ : ObjectProperty A₁))
    (α : EnrichedFunctor SSet.{u} K Pd.FullSubcategory) (β : K ⟶ D)
    (hr : replacement.PointwiseWeak) :
    evaluatedPath hP hQ replacement F (k.comp _ α) (k.comp _ β) hr =
      k.comp SSet.{u} (evaluatedPath hP hQ replacement F α β hr) := by
  have hleft := evaluate_precomp D Pd (bifibrantObjects ⊤) hP α β k
  have hright := evaluate_precomp D Qd (bifibrantObjects ⊤) hQ (replacement.mapFamily α) β k
  change evaluate D Qd (bifibrantObjects ⊤) hQ (k.comp SSet.{u} (α.comp SSet.{u} replacement.functor))
    (k.comp _ β) = _ at hright
  rw [← EnrichedFunctor.comp_assoc] at hright
  let X := evaluatedSpan hP hQ replacement (k.comp SSet.{u} α) (k.comp SSet.{u} β)
  let Y := evaluatedSpan hP hQ replacement α β
  have hSpan : X = k.comp SSet.{u} Y := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id]
    apply Span.hom_ext
    · change X.map i j ≫ Span.apexMap (X.obj i) (X.obj j) =
        (k.map i j ≫ Y.map (k.obj i) (k.obj j)) ≫ Span.apexMap (Y.obj (k.obj i)) (Y.obj (k.obj j))
      simp only [X, Y, evaluatedSpan, Category.assoc, Span.homLift_apex]
      exact eq_of_heq (enrichedMap_heq hleft i j)
    · change X.map i j ≫ Span.leftMap (X.obj i) (X.obj j) =
        (k.map i j ≫ Y.map (k.obj i) (k.obj j)) ≫ Span.leftMap (Y.obj (k.obj i)) (Y.obj (k.obj j))
      simp only [X, Y, evaluatedSpan, Category.assoc, Span.homLift_left]
      exact eq_of_heq (enrichedMap_heq hleft i j)
    · change X.map i j ≫ Span.rightMap (X.obj i) (X.obj j) =
        (k.map i j ≫ Y.map (k.obj i) (k.obj j)) ≫ Span.rightMap (Y.obj (k.obj i)) (Y.obj (k.obj j))
      simp only [X, Y, evaluatedSpan, Category.assoc, Span.homLift_right]
      exact eq_of_heq (enrichedMap_heq hright i j)
  have hcomp := (congrArg (fun f : EnrichedFunctor SSet.{u} J (Span (⊤ : ObjectProperty A₁)) ↦
    f.comp SSet.{u} F.replace) hSpan).trans (EnrichedFunctor.comp_assoc _ _ _)
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  exact eq_of_heq (enrichedMap_heq hcomp i j)

private def pathRestriction
    (hP : EvaluatesBifibrant Pd) (hQ : EvaluatesBifibrant Qd) (replacement : Replacement Pd Qd)
    (F : ProductFactorization.{u} (⊤ : ObjectProperty A₁))
    (hr : replacement.PointwiseWeak) :
    enrichedNerve Pd.FullSubcategory ⟶
      (ihom ((SSet.uliftFunctor.{max u v,u}).obj (nerve I))).obj
        (enrichedNerve (Paths (⊤ : ObjectProperty A₁))) :=
  curry {
    app n := ↾fun (c, α) ↦ evaluatedPath (K := cosimplicialThickening.{u}.obj n.unop) hP hQ replacement F α
      ((nerveToDiscreteSimplicialNerve I).app n c.down) hr
    naturality d e θ := by
      apply ConcreteCategory.hom_ext
      rintro ⟨c, α⟩
      let k := cosimplicialThickening.{u}.map θ.unop
      let β := (nerveToDiscreteSimplicialNerve I).app d c.down
      change evaluatedPath (K := cosimplicialThickening.{u}.obj e.unop) hP hQ replacement F (k.comp _ α)
          ((nerveToDiscreteSimplicialNerve I).app e ((nerve I).map θ c.down)) hr =
        k.comp SSet.{u} (evaluatedPath (K := cosimplicialThickening.{u}.obj d.unop) hP hQ replacement F α β hr)
      rw [(nerveToDiscreteSimplicialNerve I).naturality_apply]
      exact evaluatedPath_precomp hP hQ replacement k F α β hr }

private theorem pathRestriction_left
    (hP : EvaluatesBifibrant Pd) (hQ : EvaluatesBifibrant Qd) (replacement : Replacement Pd Qd)
    (F : ProductFactorization.{u} (⊤ : ObjectProperty A₁))
    (hr : replacement.PointwiseWeak) :
    pathRestriction hP hQ replacement F hr ≫ (ihom ((SSet.uliftFunctor.{max u v,u}).obj (nerve I))).map
      (simplicialNerveMapOfEnrichedFunctor (Paths (⊤ : ObjectProperty A₁)) leftEndpoint) =
    restriction D Pd (bifibrantObjects ⊤) hP (coherentRealizationOrdinaryAugmentation I) := by
  apply (uncurry_injective (A := (SSet.uliftFunctor.{max u v,u}).obj (nerve I)))
  rw [uncurry_natural_right, pathRestriction, uncurry_curry, uncurry_restriction]
  simp only [coherentRealizationOrdinaryAugmentation, Equiv.apply_symm_apply]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨c, α⟩
  exact evaluatedPath_left (K := cosimplicialThickening.{u}.obj n.unop) hP hQ replacement F α
    ((nerveToDiscreteSimplicialNerve I).app n c.down) hr

private theorem pathRestriction_right
    (hP : EvaluatesBifibrant Pd) (hQ : EvaluatesBifibrant Qd) (replacement : Replacement Pd Qd)
    (F : ProductFactorization.{u} (⊤ : ObjectProperty A₁))
    (hr : replacement.PointwiseWeak) :
    pathRestriction hP hQ replacement F hr ≫ (ihom ((SSet.uliftFunctor.{max u v,u}).obj (nerve I))).map
      (simplicialNerveMapOfEnrichedFunctor (Paths (⊤ : ObjectProperty A₁)) rightEndpoint) =
    simplicialNerveMapOfEnrichedFunctor Pd.FullSubcategory replacement.functor ≫
      restriction D Qd (bifibrantObjects ⊤) hQ (coherentRealizationOrdinaryAugmentation I) := by
  apply (uncurry_injective (A := (SSet.uliftFunctor.{max u v,u}).obj (nerve I)))
  rw [uncurry_natural_right, pathRestriction, uncurry_curry, uncurry_natural_left, uncurry_restriction]
  simp only [coherentRealizationOrdinaryAugmentation, Equiv.apply_symm_apply]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨c, α⟩
  exact evaluatedPath_right (K := cosimplicialThickening.{u}.obj n.unop) hP hQ replacement F α
    ((nerveToDiscreteSimplicialNerve I).app n c.down) hr

end ReplacementPaths

section OrdinaryModel

variable [ModelCategory (I ⥤ A)]

private theorem restrict_isBifibrant [ModelCategory E]
    (hC : cofibrations E ≤ (cofibrations (I ⥤ A)).inverseImage DiscreteIndex.restrictDiagrams)
    (hF : fibrations E ≤ (fibrations (I ⥤ A)).inverseImage DiscreteIndex.restrictDiagrams)
    (F : E) (hc : IsCofibrant F) (hf : IsFibrant F) :
    IsCofibrant (DiscreteIndex.restrictDiagrams.obj F) ∧
      IsFibrant (DiscreteIndex.restrictDiagrams.obj F) := by
  let e : E ≌ (I ⥤ A) := DiscreteIndex.diagramEquivalence
  let R := e.functor
  let : R.IsEquivalence := inferInstanceAs e.functor.IsEquivalence
  exact ⟨(isCofibrant_iff_of_isInitial (R.map (initial.to F))
      (IsInitial.isInitialObj R _ initialIsInitial)).2
      ((cofibration_iff _).2 (hC _ ((cofibration_iff _).1 ((isCofibrant_iff _).1 hc)))),
    (isFibrant_iff_of_isTerminal (R.map (terminal.from F))
      (IsTerminal.isTerminalObj R _ terminalIsTerminal)).2
      ((fibration_iff _).2 (hF _ ((fibration_iff _).1 ((isFibrant_iff _).1 hf))))⟩

private def ofRestriction {P : ObjectProperty E}
    (hC : cofibrations (I ⥤ A) ≤ injectiveCofibrations I A)
    (hF : fibrations (I ⥤ A) ≤ projectiveFibrations I A)
    (hRep : ∀ F : P.FullSubcategory, IsCofibrant (DiscreteIndex.restrictDiagrams.obj F.obj) ∧
      IsFibrant (DiscreteIndex.restrictDiagrams.obj F.obj))
    (hEval : ∀ (F : P.FullSubcategory) (j : D),
      bifibrantObjects (⊤ : ObjectProperty A) (F.obj.toEnrichedFunctor.obj j))
    {S : SSet.{max u v}} (f : S ⟶ enrichedNerve P.FullSubcategory)
    (he : SimplicialMap.IsCategoricalEquivalence
      (f ≫ restriction D P (bifibrantObjects ⊤) hEval (coherentRealizationOrdinaryAugmentation I))) :
    StrictModelDiagramComparison hC hF where
  source := S
  comparison := (f ≫ restriction D P (bifibrantObjects ⊤) hEval (coherentRealizationOrdinaryAugmentation I)) ≫
    (ihom ((SSet.uliftFunctor.{v,u}).obj (nerve I))).map (ambientNerveIso (A := A)).hom
  isCategoricalEquivalence := he.comp (SimplicialMap.IsCategoricalEquivalence.of_isIso _)
  representative x :=
    let X := (f.app _ x).obj ⟨⟨0⟩⟩
    ⟨DiscreteIndex.restrictDiagrams.obj X.obj, hRep X⟩
  comparison_vertex x := by
    let y := f.app (op ⦋0⦌) x
    let F := y.obj ⟨⟨0⟩⟩
    let res := restriction D P (bifibrantObjects ⊤) hEval (coherentRealizationOrdinaryAugmentation I)
    let e := ambientNerveIso (A := A)
    have hv := restriction_vertex hEval y
    change (functionSpaceVertexEquiv _ _).symm
      (((ihom _).map e.hom).app _ (res.app _ y)) = _
    rw [← (functionSpaceVertexEquiv _ _).apply_symm_apply (res.app _ y), functionSpaceVertexEquiv_post,
      Equiv.symm_apply_apply, hv]
    exact ordinaryDiagramNerve_ambient hEval F

attribute [local instance] kanQuillenModelCategory

variable [IsLocallyPresentable.{u} A] [LocallySmall.{u} A]
  (T : EnrichedTensors SSet.{u} A) (R : EnrichedCotensors SSet.{u} A)
  (hT : T.IsModelCompatible)
  (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
  (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A)

set_option maxHeartbeats 900000 in
/-- The comparison for the supplied ordinary projective model. Its vertices
retain the restricted ordinary diagrams of the original native projective source. -/
def projective
    (hC : cofibrations (I ⥤ A) ≤ injectiveCofibrations I A)
    (hF : fibrations (I ⥤ A) = projectiveFibrations I A)
    (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A) :
    StrictModelDiagramComparison hC hF.le := by
  let M := projectiveModel D T R hT I₀ J₀ hI₀ hJ₀
  let : ModelCategory E := M.model
  let P := bifibrantDiagrams D (⊤ : ObjectProperty A)
  have hCP : cofibrations (I ⥤ A) = projectiveCofibrations I A := by
    rw [← trivialFibrations_llp]
    change (fibrations (I ⥤ A) ⊓ weakEquivalences (I ⥤ A)).llp = _
    rw [hF, hW, projectiveCofibrations]
  have hCE : cofibrations E = EnrichedFunctorCategory.projectiveCofibrations := by
    rw [← trivialFibrations_llp]
    change (fibrations E ⊓ weakEquivalences E).llp = _
    rw [M.fibrations_eq, M.weakEquivalences_eq, EnrichedFunctorCategory.projectiveCofibrations]
  have hRep (F : P.FullSubcategory) : IsCofibrant (DiscreteIndex.restrictDiagrams.obj F.obj) ∧
      IsFibrant (DiscreteIndex.restrictDiagrams.obj F.obj) := by
    apply restrict_isBifibrant _ _ F.obj F.property.2.1 F.property.2.2
    · intro X Y f hf
      exact hCP.symm ▸ (DiscreteIndex.projectiveCofibrations_iff_restrict f).1 (hCE ▸ hf)
    · intro X Y f hf
      exact hF.symm ▸ (M.fibrations_eq ▸ hf : EnrichedFunctorCategory.projectiveFibrations f)
  let hEval (F : P.FullSubcategory) (j : D) : bifibrantObjects (⊤ : ObjectProperty A)
      (F.obj.toEnrichedFunctor.obj j) :=
    ⟨trivial, ProjectiveModel.bifibrant_evaluation D T R M F.obj F.property.2.1 F.property.2.2 j⟩
  apply ofRestriction hC hF.le hRep hEval (𝟙 _)
  rw [Category.id_comp]
  obtain ⟨N, _, hNC, hNW, _⟩ := JoyalBergner.exists_bergnerModelCategory_quillenEquivalence.{u}
  let := N
  exact projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient
    D T R hT M I₀ J₀ hI₀ hJ₀ hNC hNW (coherentRealizationOrdinaryAugmentation I)
    (ordinaryAugmentation_bergnerWeakEquivalence I)

/-- The ordinary projective comparison from the usual simplicial model
hypothesis in the statement of HTT Corollary 4.2.4.8. -/
def projectiveOfSimplicialModel (hA : IsSimplicialModelCategory.{u} A)
    (hC : cofibrations (I ⥤ A) ≤ injectiveCofibrations I A)
    (hF : fibrations (I ⥤ A) = projectiveFibrations I A)
    (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A) :
    StrictModelDiagramComparison hC hF.le :=
  let S := Classical.choose hA
  projective (tensors S) (cotensors S) (tensors_compatible S (Classical.choose_spec hA))
    I₀ J₀ hI₀ hJ₀ hC hF hW

end OrdinaryModel

section Injective

open EnrichedChunkPathObject SimplicialArrowFactorization

variable {A₁ : Type (max u v)} [Category.{u} A₁] [ModelCategory A₁]
  [EnrichedOrdinaryCategory SSet.{u} A₁] [IsLocallyPresentable.{u} A₁]
  [ModelCategory (I ⥤ A₁)]

local notation "E₁" => EnrichedFunctorCategory SSet D A₁

attribute [local instance] kanQuillenModelCategory

set_option maxHeartbeats 2000000 in
/-- The comparison for the supplied ordinary injective model. The source is
the original projective nerve. Its representatives are the actual native
injective fibrant replacements restricted to the ordinary index. -/
theorem nonempty_injective
    (T : EnrichedTensors SSet.{u} A₁) (R : EnrichedCotensors SSet.{u} A₁)
    (hT : T.IsModelCompatible)
    (I₀ J₀ : MorphismProperty A₁) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
    (hI₀ : I₀.rlp = trivialFibrations A₁) (hJ₀ : J₀.rlp = fibrations A₁)
    (hC : cofibrations (I ⥤ A₁) = injectiveCofibrations I A₁)
    (hF : fibrations (I ⥤ A₁) = injectiveFibrations I A₁)
    (hPoint : fibrations (I ⥤ A₁) ≤ projectiveFibrations I A₁) :
    Nonempty (StrictModelDiagramComparison hC.le hPoint) := by
  let M := projectiveModel D T R hT I₀ J₀ hI₀ hJ₀
  let P := letI := M.model; bifibrantDiagrams D (⊤ : ObjectProperty A₁)
  let hP (F : P.FullSubcategory) (j : D) : bifibrantObjects (⊤ : ObjectProperty A₁)
      (F.obj.toEnrichedFunctor.obj j) :=
    ⟨trivial, ProjectiveModel.bifibrant_evaluation D T R M F.obj F.property.2.1 F.property.2.2 j⟩
  have hproj : SimplicialMap.IsCategoricalEquivalence
      (restriction D P (bifibrantObjects ⊤) hP (coherentRealizationOrdinaryAugmentation I)) := by
    obtain ⟨N, _, hNC, hNW, _⟩ := JoyalBergner.exists_bergnerModelCategory_quillenEquivalence.{u}
    let := N
    exact projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient
      D T R hT M I₀ J₀ hI₀ hJ₀ hNC hNW (coherentRealizationOrdinaryAugmentation I)
      (ordinaryAugmentation_bergnerWeakEquivalence I)
  have hKan (K : SSet.{u}) : IsCofibrant K :=
    (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  obtain ⟨N, K₀, K₁, hSmall₀, hSmall₁, hLP, hNC, hNW, hNF, hK₀, hK₁⟩ :=
    exists_injectiveEnrichedDiagramModel (C := D) T R hKan hT I₀ J₀ hI₀ hJ₀
  let : ModelCategory E₁ := N
  let : IsLocallyPresentable.{u} E₁ := hLP
  let : IsSmall.{u} K₀ := hSmall₀
  let : IsSmall.{u} K₁ := hSmall₁
  have hK₀' : K₀.rlp = trivialFibrations E₁ := by
    rw [← rlp_weakSaturation.{u}, ← hK₀, cofibrations_rlp]
  have hK₁' : K₁.rlp = fibrations E₁ := by
    rw [← rlp_weakSaturation.{u}, ← hK₁, trivialCofibrations_rlp]
  let Q := bifibrantDiagrams D (⊤ : ObjectProperty A₁)
  let F := (chunkFactorizations (diagramTensors T) (diagramCotensors R)
    (diagramTensors_isModelCompatible_injective T R hT hNC hNW) K₀ K₁ hK₀' hK₁').product
  let U := terminalArrowFamily (diagramTensors (C := D) T)
  let V := U.comp SSet.{u} F.middle
  let f (X : P.FullSubcategory) : X.obj ⟶ V.obj X.obj := F.left (U.obj X.obj)
  have hf (X : P.FullSubcategory) : trivialCofibrations E₁ (f X) := F.left_mem _
  have hcof (X : P.FullSubcategory) : IsCofibrant (V.obj X.obj) := by
    let : IsCofibrant X.obj := by
      have h : let := M.model; cofibrations E₁ (initial.to X.obj) := by
        let := M.model
        exact (cofibration_iff _).1 ((isCofibrant_iff _).1 X.property.2.1)
      have hc := M.cofibrations_le (initial.to X.obj) h
      exact (isCofibrant_iff _).2 ((cofibration_iff _).2 (hNC.symm ▸ hc))
    let : Cofibration (f X) := (cofibration_iff _).2 (hf X).1
    exact isCofibrant_of_cofibration (f X)
  have hfib (X : P.FullSubcategory) : IsFibrant (V.obj X.obj) := by
    let p : V.obj X.obj ⟶ ⊤_ E₁ := F.right (U.obj X.obj)
    let : Fibration p := (fibration_iff _).2 (F.right_mem _)
    exact (isFibrant_iff_of_isTerminal p terminalIsTerminal).2 inferInstance
  let G : EnrichedFunctor SSet.{u} P.FullSubcategory Q.FullSubcategory :=
    { obj X := ⟨V.obj X.obj, fun _ ↦ trivial, hcof X, hfib X⟩
      map X Y := V.map X.obj Y.obj
      map_id X := V.map_id X.obj
      map_comp X Y Z := V.map_comp X.obj Y.obj Z.obj }
  have hnat (X Y : P.FullSubcategory) :
      (show (X.obj ⟶[SSet.{u}] Y.obj) ⟶ ((G.obj X).obj ⟶[SSet.{u}] (G.obj Y).obj)
        from G.map X Y) ≫ eHomWhiskerRight SSet.{u} (C := E₁) (f X) (G.obj Y).obj =
        eHomWhiskerLeft SSet.{u} (C := E₁) X.obj (f Y) := by
    have e := congrArg (fun t ↦ U.map X.obj Y.obj ≫ t) (F.left_natural (U.obj X.obj) (U.obj Y.obj))
    change U.map X.obj Y.obj ≫ _ ≫ _ = U.map X.obj Y.obj ≫ _ ≫ _ at e
    have hSource : U.map X.obj Y.obj ≫ diagramEnrichedHomProjection (U.obj X.obj).toEnrichedFunctor
        (U.obj Y.obj).toEnrichedFunctor .source = 𝟙 _ :=
      terminalArrowFamily_map_source (diagramTensors T) _ _
    change (U.map X.obj Y.obj ≫ _) ≫ _ = _
    rw [Category.assoc]
    refine e.symm.trans ?_
    rw [← Category.assoc, hSource, Category.id_comp]
    rfl
  have hWeak (X : P.FullSubcategory) (j : D) : WeakEquivalence (component (f X) j) :=
    (weakEquivalence_iff _).2 ((hNW ▸ (hf X).2 : EnrichedFunctorCategory.diagramWeakEquivalences (f X)) j)
  have hRep (X : Q.FullSubcategory) : IsCofibrant (DiscreteIndex.restrictDiagrams.obj X.obj) ∧
      IsFibrant (DiscreteIndex.restrictDiagrams.obj X.obj) := by
    apply restrict_isBifibrant _ _ X.obj X.property.2.1 X.property.2.2
    · intro Y Z i hi
      exact hC.symm ▸ (hNC ▸ hi : EnrichedFunctorCategory.injectiveCofibrations i)
    · intro Y Z i hi
      exact hF.symm ▸ (DiscreteIndex.injectiveFibrations_iff_restrict i).1 (hNF ▸ hi)
  let hQ (X : Q.FullSubcategory) (j : D) : bifibrantObjects (⊤ : ObjectProperty A₁)
      (X.obj.toEnrichedFunctor.obj j) := by
    let : IsCofibrant (DiscreteIndex.restrictDiagrams.obj X.obj) := (hRep X).1
    let : IsFibrant (DiscreteIndex.restrictDiagrams.obj X.obj) := (hRep X).2
    exact ⟨trivial, diagram_pointwise_bifibrant hC.le hPoint (DiscreteIndex.restrictDiagrams.obj X.obj) j⟩
  let chunk : SimplicialChunk (⊤ : ObjectProperty A₁) :=
    ⟨chunkFactorizations T R hT I₀ J₀ hI₀ hJ₀, fun _ _ _ _ ↦ trivial⟩
  let path := SimplicialChunk.pathProductFactorization T chunk
  let replacement : Replacement P Q := ⟨G, f, hnat⟩
  let g := simplicialNerveMapOfEnrichedFunctor P.FullSubcategory G
  have hPost := pathPostcompositions T R hT path ((SSet.uliftFunctor.{max u v,u}).obj (nerve I))
  have he := SimplicialMap.IsCategoricalEquivalence.of_postcomp hPost.1
    ((pathRestriction_left hP hQ replacement path hWeak).symm ▸ hproj)
  refine ⟨ofRestriction hC.le hPoint hRep hQ g ?_⟩
  rw [← pathRestriction_right hP hQ replacement path hWeak]
  exact he.comp hPost.2

/-- The injective comparison from the usual simplicial model hypothesis. -/
theorem nonempty_injectiveOfSimplicialModel (hA : IsSimplicialModelCategory.{u} A₁)
    (I₀ J₀ : MorphismProperty A₁) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
    (hI₀ : I₀.rlp = trivialFibrations A₁) (hJ₀ : J₀.rlp = fibrations A₁)
    (hC : cofibrations (I ⥤ A₁) = injectiveCofibrations I A₁)
    (hF : fibrations (I ⥤ A₁) = injectiveFibrations I A₁)
    (hPoint : fibrations (I ⥤ A₁) ≤ projectiveFibrations I A₁) :
    Nonempty (StrictModelDiagramComparison hC.le hPoint) := by
  obtain ⟨S, hS⟩ := hA
  exact nonempty_injective (tensors S) (cotensors S) (tensors_compatible S hS)
    I₀ J₀ hI₀ hJ₀ hC hF hPoint

end Injective

end

end HigherToposTheory.OriginalOrdinaryStrictModelComparison
