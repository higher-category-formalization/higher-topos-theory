module

public import HigherToposTheory.Chapter3.MarkedStraighteningProducts
public import Mathlib.CategoryTheory.Adjunction.Unique
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedStraighteningExtension
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter3.MarkedDiagramExteriorProduct
import all HigherToposTheory.Chapter3.MarkedStraighteningProductPointCases
import all HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
public import HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
public import HigherToposTheory.Chapter3.MarkedEvaluationFree
public import HigherToposTheory.Chapter3.MarkedPresheafProjectiveTargetChange
public import HigherToposTheory.Chapter3.MarkedPresheafProjectiveModel
import HigherToposTheory.Chapter3.MarkedPresheafBarFreeExtensionRelabel
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedPresheafFullyFaithfulExtension

/-!
# Products with a fixed marked simplicial set (HTT Corollary 3.2.1.15)

[HTT Corollary 3.2.1.15, April 9, 2017, printed p. 178](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=196):
for a simplicial set `S`, a small simplicial category `B` (the category written `C^op` in the
source), a simplicial functor `φ : C[S] ⟶ B`, an object `M ∈ (Set⁺_Δ)/S` and a marked simplicial
set `K`, there is a natural map `St⁺_φ(M × K) ⟶ St⁺_φ(M) ⊠ K` which is an objectwise Cartesian
equivalence.

Here `St⁺_φ(M) ⊠ K` is the marked diagram `x ↦ St⁺_φ(M)(x) × K`, obtained by restricting the
exterior product (Notation 3.2.1.12) with the constant diagram at `K` on `C[Δ⁰]` along
`x ↦ (x, *)`. The comparison is the composite of Proposition 3.2.1.13 for `S' = Δ⁰`,
`φ' = id`, with Proposition 3.2.1.14 in the second factor, exactly as in the printed proof.
-/

public section

open CategoryTheory Limits Opposite SSet EnrichedCategory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MarkedSimplicialPresheafDiagram

variable {B D E : SmallSimplicialCategory.{u}}

/-! ### Restriction along composites and identities -/

private theorem restrict_presheaf_action (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D)
    (x y : B) :
    ((restrict i).obj F).diagram.presheaf.action x y =
      i.map x y ▷ F.diagram.presheaf.value (i.obj y) ≫
        F.diagram.presheaf.action (i.obj x) (i.obj y) :=
  SimplicialPresheafDiagram.restrict_action i F.diagram x y

/-- Functor-level packaging of `main`'s objectwise `restrictCompIso`; only its naturality is
added here. -/
private def restrictCompNatIso (i : B ⟶ D) (j : D ⟶ E) :
    restrict (i ≫ j) ≅ restrict j ⋙ restrict i :=
  NatIso.ofComponents (fun F ↦ restrictCompIso i j F) (fun {F G} a ↦ by
    have h : ∀ (H : MarkedSimplicialPresheafDiagram E) (x : B),
        SimplicialPresheafDiagram.component (restrictCompIso i j H).hom.hom x = 𝟙 _ :=
      fun H x ↦ by
        dsimp only [restrictCompIso, restrictCompHom]
        exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
    apply Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    refine (SimplicialPresheafDiagram.component_comp _ _ x).trans
      (Eq.trans ?_ (SimplicialPresheafDiagram.component_comp _ _ x).symm)
    rw [h, h, Category.comp_id, Category.id_comp]
    rfl)

/-- Restriction along the identity is the identity. -/
def restrictIdIso : restrict (𝟙 B) ≅ 𝟭 (MarkedSimplicialPresheafDiagram B) :=
  NatIso.ofComponents (fun F ↦
    { hom := ⟨SimplicialPresheaf.Transformation.ofAction (fun x ↦ 𝟙 (F.diagram.presheaf.value x)) (fun x y ↦ by
          rw [restrict_presheaf_action]
          apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨f, v⟩; rfl), fun x e he ↦ by
          simp only [SimplicialPresheafDiagram.component,
            SimplicialPresheaf.Transformation.mapValue_ofAction]
          erw [Category.comp_id]
          exact he⟩
      inv := ⟨SimplicialPresheaf.Transformation.ofAction (fun x ↦ 𝟙 (F.diagram.presheaf.value x)) (fun x y ↦ by
          rw [restrict_presheaf_action]
          apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨f, v⟩; rfl), fun x e he ↦ by
          simp only [SimplicialPresheafDiagram.component,
            SimplicialPresheaf.Transformation.mapValue_ofAction]
          erw [Category.comp_id]
          exact he⟩
      hom_inv_id := by
        apply Hom.ext
        apply SimplicialPresheafDiagram.hom_ext
        intro x
        refine (SimplicialPresheafDiagram.component_comp _ _ x).trans ?_
        simp only [SimplicialPresheafDiagram.component,
          SimplicialPresheaf.Transformation.mapValue_ofAction]
        exact (SimplicialPresheafDiagram.component_id _ x).symm
      inv_hom_id := by
        apply Hom.ext
        apply SimplicialPresheafDiagram.hom_ext
        intro x
        refine (SimplicialPresheafDiagram.component_comp _ _ x).trans ?_
        simp only [SimplicialPresheafDiagram.component,
          SimplicialPresheaf.Transformation.mapValue_ofAction]
        exact (SimplicialPresheafDiagram.component_id _ x).symm })
    (fun {F G} a ↦ by
      apply Hom.ext
      apply SimplicialPresheafDiagram.hom_ext
      intro x
      refine (SimplicialPresheafDiagram.component_comp _ _ x).trans
        (Eq.trans ?_ (SimplicialPresheafDiagram.component_comp _ _ x).symm)
      simp only [SimplicialPresheafDiagram.component,
        SimplicialPresheaf.Transformation.mapValue_ofAction]
      rfl)

/-- Restriction along mutually inverse simplicial functors is an equivalence. -/
def restrictEquivalenceOfInverse (i : B ⟶ D) (j : D ⟶ B) (hij : i ≫ j = 𝟙 B)
    (hji : j ≫ i = 𝟙 D) :
    MarkedSimplicialPresheafDiagram B ≌ MarkedSimplicialPresheafDiagram D :=
  CategoryTheory.Equivalence.mk (restrict j) (restrict i)
    (restrictIdIso.symm ≪≫ eqToIso (congrArg restrict hij.symm) ≪≫ restrictCompNatIso i j)
    ((restrictCompNatIso j i).symm ≪≫ eqToIso (congrArg restrict hji) ≪≫ restrictIdIso)

/-- Left Kan extension along an isomorphism of simplicial categories is restriction along its
inverse. -/
def extendIsoRestrictOfInverse (i : B ⟶ D) (j : D ⟶ B) (hij : i ≫ j = 𝟙 B)
    (hji : j ≫ i = 𝟙 D) : extend i ≅ restrict j :=
  (extendAdjunction i).leftAdjointUniq (restrictEquivalenceOfInverse i j hij hji).toAdjunction

/-- Restriction along a simplicial functor evaluates components at the image object. -/
private theorem restrict_map_component (i : B ⟶ D) {F G : MarkedSimplicialPresheafDiagram D}
    (a : F ⟶ G) (x : B) :
    component ((restrict i).map a) x = component a (i.obj x) := by
  apply MarkedSSet.hom_ext
  rw [component_hom, component_hom]
  exact SimplicialPresheafDiagram.restrict_component i a.hom x

end MarkedSimplicialPresheafDiagram

/-! ### The realized point and the slice `B ≅ B × C[Δ⁰]` -/

/-- Any two simplicial functors into the coherent realization of the point agree. -/
theorem pointParameterCategory_functor_ext {A : SmallSimplicialCategory.{u}}
    (f g : A ⟶ coherentRealization.obj (straighteningBasePoint : SSet.{u})) : f = g := by
  refine EnrichedFunctor.ext _
    (fun x ↦ (pointObject_unique (f.obj x)).trans (pointObject_unique (g.obj x)).symm)
    fun x y ↦ ?_
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  exact (pointHom_subsingleton _ _ d).elim _ _

/-- The inclusion `x ↦ (x, *)` of `B` into `B × C[Δ⁰]`. -/
abbrev pointSliceFunctor (B : SmallSimplicialCategory.{u}) :
    B ⟶ SimplicialCategoryProduct.obj B (coherentRealization.obj (straighteningBasePoint : SSet.{u})) :=
  MarkedSimplicialPresheafDiagram.sliceLeftFunctor straighteningPointObject

theorem pointSliceFunctor_π₁ (B : SmallSimplicialCategory.{u}) :
    pointSliceFunctor B ≫ SimplicialCategoryProduct.π₁ B _ = 𝟙 B :=
  MarkedSimplicialPresheafDiagram.sliceLeftFunctor_π₁ _

theorem π₁_pointSliceFunctor (B : SmallSimplicialCategory.{u}) :
    SimplicialCategoryProduct.π₁ B _ ≫ pointSliceFunctor B = 𝟙 _ := by
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit B _)
  · change (SimplicialCategoryProduct.π₁ B _ ≫ pointSliceFunctor B) ≫ SimplicialCategoryProduct.π₁ B _ =
      𝟙 _ ≫ SimplicialCategoryProduct.π₁ B _
    rw [Category.assoc, pointSliceFunctor_π₁, Category.comp_id, Category.id_comp]
  · exact pointParameterCategory_functor_ext _ _

/-! ### `St⁺_φ(M) ⊠ K` and `M × K` -/

/-- The marked diagram `x ↦ F(x) × K`: the exterior product (Notation 3.2.1.12) of `F` with the
constant diagram at `K` on the realized point, restricted along `x ↦ (x, *)`. -/
@[expose] def markedDiagramTensor {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)
    (K : MarkedSSet.{u}) : MarkedSimplicialPresheafDiagram B :=
  (MarkedSimplicialPresheafDiagram.restrict (pointSliceFunctor B)).obj
    (MarkedSimplicialPresheafDiagram.exteriorProduct F (markedPointConstantDiagram K))

/-- The value of `F ⊠ K` at `x` is `F(x) × K`. -/
theorem markedDiagramTensor_value {B : SmallSimplicialCategory.{u}}
    (F : MarkedSimplicialPresheafDiagram B) (K : MarkedSSet.{u}) (x : B) :
    (markedDiagramTensor F K).value x = F.value x ⊗ K := by
  unfold markedDiagramTensor
  rw [MarkedSimplicialPresheafDiagram.restrict_value,
    MarkedSimplicialPresheafDiagram.exteriorProduct_value]
  rfl

/-- The product `M × K ∈ (Set⁺_Δ)/S` of `M ∈ (Set⁺_Δ)/S` with a marked simplicial set `K`,
lying over `S` through the first projection. -/
@[expose] def markedSSetOverProduct {S : SSet.{u}} (M : MarkedSSetOver S) (K : MarkedSSet.{u}) :
    MarkedSSetOver S :=
  MarkedSSetOver.mk (M.left ⊗ K) (fst M.left.obj K.obj ≫ M.hom.hom)

/-- `M × K` is the exterior product with `K` over the point, pushed forward along
`S × Δ⁰ ⟶ S`. -/
def markedSSetOverProductIso {S : SSet.{u}} (M : MarkedSSetOver S) (K : MarkedSSet.{u}) :
    markedSSetOverProduct M K ≅
      (Over.map (MarkedSSet.sharp.map (fst S (Δ[0] : SSet.{u})))).obj
        ((MarkedSSet.exteriorProduct (MarkedSSet.overPointFunctor.obj K)).obj M) :=
  Over.isoMk (Iso.refl _) (by
    apply MarkedSSet.hom_ext
    change 𝟙 _ ≫ ((M.hom.hom ⊗ₘ (MarkedSSet.overPointFunctor.obj K).hom.hom) ≫ fst S _) =
      fst M.left.obj K.obj ≫ M.hom.hom
    rw [Category.id_comp, tensorHom_fst]
    rfl)

/-- The map `f × g : M × K ⟶ N × L` over `S`. -/
@[expose] def markedSSetOverProductMap {S : SSet.{u}} {M N : MarkedSSetOver S} {K L : MarkedSSet.{u}}
    (f : M ⟶ N) (g : K ⟶ L) : markedSSetOverProduct M K ⟶ markedSSetOverProduct N L :=
  Over.homMk (f.left ⊗ₘ g) (by
    apply MarkedSSet.hom_ext
    change (f.left.hom ⊗ₘ g.hom) ≫ (fst N.left.obj L.obj ≫ N.hom.hom) =
      fst M.left.obj K.obj ≫ M.hom.hom
    rw [tensorHom_fst_assoc]
    exact congrArg (fst M.left.obj K.obj ≫ ·) (congrArg MarkedSSet.Hom.hom (Over.w f)))

/-- The functorial action on `f × g` is `(f ⊗ g)` on underlying marked simplicial sets. -/
theorem markedSSetOverProductMap_left {S : SSet.{u}} {M N : MarkedSSetOver S}
    {K L : MarkedSSet.{u}} (f : M ⟶ N) (g : K ⟶ L) :
    (markedSSetOverProductMap f g).left = f.left ⊗ₘ g :=
  rfl

/-- The map `a ⊠ g : F ⊠ K ⟶ G ⊠ L` of marked diagrams. -/
def markedDiagramTensorMap {B : SmallSimplicialCategory.{u}}
    {F G : MarkedSimplicialPresheafDiagram B} {K L : MarkedSSet.{u}} (a : F ⟶ G) (g : K ⟶ L) :
    markedDiagramTensor F K ⟶ markedDiagramTensor G L :=
  (MarkedSimplicialPresheafDiagram.restrict (pointSliceFunctor B)).map
    (MarkedSimplicialPresheafDiagram.exteriorProductMap a (markedPointConstantDiagramMap g))

/-! ### HTT Corollary 3.2.1.15 -/

section Corollary

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)

/-- Source change along `S × Δ⁰ ⟶ S`, target change along `B × C[Δ⁰] ⟶ B`
(Proposition 3.2.1.4) and the isomorphism `B ≅ B × C[Δ⁰]` identify straightening over `S` of a
marked simplicial set over `S × Δ⁰` with the restriction to `B × {*}` of its straightening along
`φ ⊠ id`. -/
def markedStraighteningPointSliceIso :
    Over.map (MarkedSSet.sharp.map (fst S (Δ[0] : SSet.{u}))) ⋙ coherentMarkedStraighteningFunctor φ ≅
      coherentMarkedStraighteningFunctor
          (exteriorProductLabel φ (𝟙 (coherentRealization.obj (straighteningBasePoint : SSet.{u})))) ⋙
        MarkedSimplicialPresheafDiagram.restrict (pointSliceFunctor B) :=
  coherentMarkedStraighteningSourceChange (fst S (Δ[0] : SSet.{u})) φ ≪≫
    eqToIso (congrArg coherentMarkedStraighteningFunctor (SimplicialCategoryProduct.pair_π₁ _ _).symm) ≪≫
    coherentMarkedStraighteningTargetChange _ (SimplicialCategoryProduct.π₁ B _) ≪≫
    Functor.isoWhiskerLeft _ (MarkedSimplicialPresheafDiagram.extendIsoRestrictOfInverse
      (SimplicialCategoryProduct.π₁ B _) (pointSliceFunctor B)
      (π₁_pointSliceFunctor B) (pointSliceFunctor_π₁ B))

/-- The identification `St⁺_φ(M × K) ≅ St⁺_{φ ⊠ id}(M × K)|_{B × {*}}`. -/
def markedStraighteningProductPointIso (M : MarkedSSetOver S) (K : MarkedSSet.{u}) :
    (coherentMarkedStraighteningFunctor φ).obj (markedSSetOverProduct M K) ≅
      (MarkedSimplicialPresheafDiagram.restrict (pointSliceFunctor B)).obj
        ((coherentMarkedStraighteningFunctor
            (exteriorProductLabel φ (𝟙 (coherentRealization.obj (straighteningBasePoint : SSet.{u}))))).obj
          ((MarkedSSet.exteriorProduct (MarkedSSet.overPointFunctor.obj K)).obj M)) :=
  (coherentMarkedStraighteningFunctor φ).mapIso (markedSSetOverProductIso M K) ≪≫
    (markedStraighteningPointSliceIso φ).app _

/-- The natural map `St⁺_φ(M × K) ⟶ St⁺_φ(M) ⊠ K` of **HTT Corollary 3.2.1.15**: the comparison of
Proposition 3.2.1.13 for `S' = Δ⁰` and `φ' = id`, followed by the map of Proposition 3.2.1.14
in the second factor. -/
def markedStraighteningProductPointComparison (M : MarkedSSetOver S) (K : MarkedSSet.{u}) :
    (coherentMarkedStraighteningFunctor φ).obj (markedSSetOverProduct M K) ⟶
      markedDiagramTensor ((coherentMarkedStraighteningFunctor φ).obj M) K :=
  (markedStraighteningProductPointIso φ M K).hom ≫
    (MarkedSimplicialPresheafDiagram.restrict (pointSliceFunctor B)).map
      (coherentMarkedStraighteningProductComparison φ
          (𝟙 (coherentRealization.obj (straighteningBasePoint : SSet.{u}))) M
          (MarkedSSet.overPointFunctor.obj K) ≫
        MarkedSimplicialPresheafDiagram.exteriorProductMap (𝟙 _)
          (pointEvaluationAssemble (markedPointStraighteningComparison K)))

/-- **HTT Corollary 3.2.1.15.** The natural map `St⁺_φ(M × K) ⟶ St⁺_φ(M) ⊠ K` is an objectwise
Cartesian equivalence. -/
theorem markedStraighteningProductPointComparison_cartesianEquivalence
    (M : MarkedSSetOver S) (K : MarkedSSet.{u}) (x : B) :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        (markedStraighteningProductPointComparison φ M K) x) := by
  unfold markedStraighteningProductPointComparison
  rw [MarkedSimplicialPresheafDiagram.component_comp,
    MarkedSimplicialPresheafDiagram.restrict_map_component,
    MarkedSimplicialPresheafDiagram.component_comp,
    MarkedSimplicialPresheafDiagram.exteriorProductMap_component,
    MarkedSimplicialPresheafDiagram.component_id]
  have hIso : IsIso (MarkedSimplicialPresheafDiagram.component
      (markedStraighteningProductPointIso φ M K).hom x) :=
    inferInstanceAs (IsIso ((MarkedSimplicialPresheafDiagram.evaluateAt x).map
      (markedStraighteningProductPointIso φ M K).hom))
  have hK : MarkedSimplicialPresheafDiagram.component
      (pointEvaluationAssemble (markedPointStraighteningComparison K))
      ((pointSliceFunctor B).obj x).2 = markedPointStraighteningComparison K := by
    apply MarkedSSet.hom_ext
    rw [MarkedSimplicialPresheafDiagram.component_hom, pointEvaluationAssemble_component]
    simp [pointEvaluationMap]
  rw [hK, id_tensorHom]
  refine MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _
    (MarkedSSet.absoluteCartesianEquivalences.of_isIso _)
    (MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _
      (coherentMarkedStraighteningProductComparison_cartesianEquivalence φ _ M _ _)
      (MarkedSSet.absoluteCartesianEquivalences_whiskerLeft _
        (markedPointStraighteningComparison_cartesianEquivalence K)))

private theorem markedPointConstantDiagramMap_id' (K : MarkedSSet.{u}) :
    markedPointConstantDiagramMap (𝟙 K) = 𝟙 _ :=
  pointConstant.map_id K

private theorem exteriorProductMap_comp' {B B' : SmallSimplicialCategory.{u}}
    {F G H : MarkedSimplicialPresheafDiagram B} {F' G' H' : MarkedSimplicialPresheafDiagram B'}
    (a : F ⟶ G) (a' : G ⟶ H) (b : F' ⟶ G') (b' : G' ⟶ H') :
    MarkedSimplicialPresheafDiagram.exteriorProductMap a b ≫
        MarkedSimplicialPresheafDiagram.exteriorProductMap a' b' =
      MarkedSimplicialPresheafDiagram.exteriorProductMap (a ≫ a') (b ≫ b') := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  have h : MarkedSimplicialPresheafDiagram.component
      (MarkedSimplicialPresheafDiagram.exteriorProductMap a b ≫
        MarkedSimplicialPresheafDiagram.exteriorProductMap a' b') x =
      MarkedSimplicialPresheafDiagram.component
        (MarkedSimplicialPresheafDiagram.exteriorProductMap (a ≫ a') (b ≫ b')) x := by
    rw [MarkedSimplicialPresheafDiagram.component_comp,
      MarkedSimplicialPresheafDiagram.exteriorProductMap_component,
      MarkedSimplicialPresheafDiagram.exteriorProductMap_component,
      MarkedSimplicialPresheafDiagram.exteriorProductMap_component,
      MarkedSimplicialPresheafDiagram.component_comp,
      MarkedSimplicialPresheafDiagram.component_comp, tensorHom_comp_tensorHom]
  simpa only [MarkedSimplicialPresheafDiagram.component_hom] using congrArg MarkedSSet.Hom.hom h

private theorem pointComparison_natural {K L : MarkedSSet.{u}} (g : K ⟶ L) :
    (coherentMarkedStraighteningFunctor straighteningPointIdentity).map
        (MarkedSSet.overPointFunctor.map g) ≫
      pointEvaluationAssemble (markedPointStraighteningComparison L) =
    pointEvaluationAssemble (markedPointStraighteningComparison K) ≫
      markedPointConstantDiagramMap g := by
  have h3 : pointEvaluation.map ((coherentMarkedStraighteningFunctor straighteningPointIdentity).map
        (MarkedSSet.overPointFunctor.map g)) ≫ markedPointStraighteningComparison L =
      markedPointStraighteningComparison K ≫ g :=
    markedPointStraighteningComparisonNat.naturality g
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  obtain rfl := pointObject_unique x
  change SimplicialPresheafDiagram.component (_ ≫ _) _ = SimplicialPresheafDiagram.component (_ ≫ _) _
  rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp,
    pointEvaluationAssemble_component, pointEvaluationAssemble_component,
    pointConstantMap_component]
  simp only [pointEvaluationMap, eqToHom_refl, Category.id_comp]
  exact congrArg MarkedSSet.Hom.hom h3

/-- Naturality of the map of Corollary 3.2.1.15 in `M`. -/
theorem markedStraighteningProductPointComparison_natural_left
    {M N : MarkedSSetOver S} (f : M ⟶ N) (K : MarkedSSet.{u}) :
    (coherentMarkedStraighteningFunctor φ).map (markedSSetOverProductMap f (𝟙 K)) ≫
      markedStraighteningProductPointComparison φ N K =
    markedStraighteningProductPointComparison φ M K ≫
      markedDiagramTensorMap ((coherentMarkedStraighteningFunctor φ).map f) (𝟙 K) := by
  have hP : markedSSetOverProductMap f (𝟙 K) ≫ (markedSSetOverProductIso N K).hom =
      (markedSSetOverProductIso M K).hom ≫
        (Over.map (MarkedSSet.sharp.map (fst S (Δ[0] : SSet.{u})))).map
          ((MarkedSSet.exteriorProduct (MarkedSSet.overPointFunctor.obj K)).map f) := by
    apply Over.OverMorphism.ext
    change (f.left ⊗ₘ 𝟙 K) ≫ 𝟙 _ = 𝟙 _ ≫ (f.left ▷ K)
    rw [Category.comp_id, Category.id_comp, tensorHom_id]
  have hNat := (markedStraighteningPointSliceIso φ).hom.naturality
    ((MarkedSSet.exteriorProduct (MarkedSSet.overPointFunctor.obj K)).map f)
  simp only [Functor.comp_map] at hNat
  have hs := coherentMarkedStraighteningProductComparison_natural_left φ
    (𝟙 (coherentRealization.obj (straighteningBasePoint : SSet.{u}))) f
    (MarkedSSet.overPointFunctor.obj K)
  unfold markedStraighteningProductPointComparison markedStraighteningProductPointIso
    markedDiagramTensorMap
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, hP, Functor.map_comp_assoc, reassoc_of% hNat]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg (MarkedSimplicialPresheafDiagram.restrict (pointSliceFunctor B)).map ?_
  rw [reassoc_of% hs, Category.assoc, exteriorProductMap_comp', exteriorProductMap_comp',
    markedPointConstantDiagramMap_id']
  simp only [Category.comp_id, Category.id_comp]

/-- Naturality of the map of Corollary 3.2.1.15 in `K`. -/
theorem markedStraighteningProductPointComparison_natural_right
    (M : MarkedSSetOver S) {K L : MarkedSSet.{u}} (g : K ⟶ L) :
    (coherentMarkedStraighteningFunctor φ).map (markedSSetOverProductMap (𝟙 M) g) ≫
      markedStraighteningProductPointComparison φ M L =
    markedStraighteningProductPointComparison φ M K ≫
      markedDiagramTensorMap (𝟙 _) g := by
  have hP : markedSSetOverProductMap (𝟙 M) g ≫ (markedSSetOverProductIso M L).hom =
      (markedSSetOverProductIso M K).hom ≫
        (Over.map (MarkedSSet.sharp.map (fst S (Δ[0] : SSet.{u})))).map
          (markedExteriorProductMapRight M (MarkedSSet.overPointFunctor.map g)) := by
    apply Over.OverMorphism.ext
    change (𝟙 M.left ⊗ₘ g) ≫ 𝟙 _ = 𝟙 _ ≫ (M.left ◁ g)
    rw [Category.comp_id, Category.id_comp, id_tensorHom]
  have hNat := (markedStraighteningPointSliceIso φ).hom.naturality
    (markedExteriorProductMapRight M (MarkedSSet.overPointFunctor.map g))
  simp only [Functor.comp_map] at hNat
  have hs := coherentMarkedStraighteningProductComparison_natural_right φ
    (𝟙 (coherentRealization.obj (straighteningBasePoint : SSet.{u}))) M
    (MarkedSSet.overPointFunctor.map g)
  unfold markedStraighteningProductPointComparison markedStraighteningProductPointIso
    markedDiagramTensorMap
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, hP, Functor.map_comp_assoc, reassoc_of% hNat]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg (MarkedSimplicialPresheafDiagram.restrict (pointSliceFunctor B)).map ?_
  rw [reassoc_of% hs, Category.assoc, exteriorProductMap_comp', exteriorProductMap_comp',
    pointComparison_natural]

/-- **Bridge to `main`'s special case of Corollary 3.2.1.15.** `main`'s
`projectiveWeakEquivalences_markedStraighteningTensorComparison` treats the identity label and a
maximally marked parameter `K♯`, comparing with the product of the constant parameter diagram.
Corollary 3.2.1.15 above specializes to that case as a projective weak equivalence. -/
theorem projectiveWeakEquivalences_markedStraighteningProductPointComparison_sharp
    (M : MarkedSSetOver S) (K : SSet.{u}) :
    MarkedSimplicialPresheafDiagram.projectiveWeakEquivalences (coherentRealization.obj S)
      (markedStraighteningProductPointComparison (𝟙 (coherentRealization.obj S)) M
        (MarkedSSet.sharp.obj K)) :=
  markedStraighteningProductPointComparison_cartesianEquivalence _ M _

end Corollary

/-! ### Agreement with `main`'s free-diagram extension isomorphism -/

namespace MarkedSimplicialPresheafDiagram

variable {B D : SmallSimplicialCategory.{u}}

/-- `main`'s two free marked diagram functors at `x` (`freeMarkedDiagramFunctor x` from
`MarkedStraighteningExtension` and `freeMarkedEvaluation x` from `MarkedEvaluationFree`) are both
left adjoint to evaluation at `x`, hence canonically isomorphic. -/
def freeMarkedDiagramFunctorIsoFreeMarkedEvaluation (x : B) :
    freeMarkedDiagramFunctor x ≅ freeMarkedEvaluation x :=
  (freeMarkedDiagramAdjunction x).leftAdjointUniq (freeMarkedEvaluationAdjunction x)

/-- `extendFreeIso` is `main`'s `extendFreeMarkedEvaluationIso`, transported along the canonical
isomorphism between `main`'s two free functors. -/
theorem extendFreeIso_hom_eq (i : B ⟶ D) (x : B) :
    (extendFreeIso i x).hom =
      Functor.whiskerRight (freeMarkedDiagramFunctorIsoFreeMarkedEvaluation x).hom (extend i) ≫
        (extendFreeMarkedEvaluationIso i x).hom ≫
        (freeMarkedDiagramFunctorIsoFreeMarkedEvaluation (i.obj x)).inv := by
  let aF := freeMarkedDiagramAdjunction x
  let aM := freeMarkedEvaluationAdjunction x
  let aF' := freeMarkedDiagramAdjunction (i.obj x)
  let aM' := freeMarkedEvaluationAdjunction (i.obj x)
  let e := extendAdjunction i
  let u := freeMarkedDiagramFunctorIsoFreeMarkedEvaluation x
  let u' := freeMarkedDiagramFunctorIsoFreeMarkedEvaluation (i.obj x)
  ext K
  apply ((aF.comp e).homEquiv K ((freeMarkedDiagramFunctor (i.obj x)).obj K)).injective
  refine (Adjunction.homEquiv_leftAdjointUniq_hom_app (aF.comp e) aF' K).trans ?_
  let g := (extendFreeMarkedEvaluationIso i x).hom.app K ≫ u'.inv.app K
  have hu : aF.unit.app K ≫ (evaluateAt x).map (u.hom.app K) = aM.unit.app K :=
    Adjunction.unit_leftAdjointUniq_hom_app aF aM K
  have hu' : aF'.unit.app K ≫ (evaluateAt (i.obj x)).map (u'.hom.app K) = aM'.unit.app K :=
    Adjunction.unit_leftAdjointUniq_hom_app aF' aM' K
  have hA (Z : MarkedSimplicialPresheafDiagram B) (h : (freeMarkedEvaluation x).obj K ⟶ Z) :
      aF.homEquiv K Z (u.hom.app K ≫ h) = aM.homEquiv K Z h := by
    rw [aF.homEquiv_unit, aM.homEquiv_unit, Functor.map_comp, ← Category.assoc]
    exact congrArg (· ≫ (evaluateAt x).map h) hu
  have hB := extendFreeMarkedEvaluationIso_homEquiv i x (u'.inv.app K)
  have hR : (restrictionValueNatIso i x).inv.app ((freeMarkedDiagramFunctor (i.obj x)).obj K) =
      𝟙 _ := rfl
  have hC : aM'.homEquiv K _ (u'.inv.app K) = aF'.unit.app K := by
    rw [aM'.homEquiv_unit, ← hu', Category.assoc]
    refine (congrArg (aF'.unit.app K ≫ ·) ?_).trans (Category.comp_id _)
    exact ((evaluateAt (i.obj x)).map_comp _ _).symm.trans
      ((congrArg (evaluateAt (i.obj x)).map (u'.hom_inv_id_app K)).trans
        ((evaluateAt (i.obj x)).map_id _))
  have hF (f : (freeMarkedDiagramFunctor x ⋙ extend i).obj K ⟶
      (freeMarkedDiagramFunctor (i.obj x)).obj K) :
      (aF.comp e).homEquiv _ _ f = aF.homEquiv _ _ (e.homEquiv _ _ f) := by
    rw [Adjunction.comp_homEquiv]; rfl
  have hM (f : (freeMarkedEvaluation x ⋙ extend i).obj K ⟶
      (freeMarkedDiagramFunctor (i.obj x)).obj K) :
      (aM.comp e).homEquiv _ _ f = aM.homEquiv _ _ (e.homEquiv _ _ f) := by
    rw [Adjunction.comp_homEquiv]; rfl
  change aF'.unit.app K = (aF.comp e).homEquiv _ _ ((extend i).map (u.hom.app K) ≫ g)
  rw [hF, e.homEquiv_naturality_left, hA, ← hM]
  exact (hB.trans ((congrArg (_ ≫ ·) hR).trans ((Category.comp_id _).trans hC))).symm

end MarkedSimplicialPresheafDiagram

end

end HigherToposTheory
