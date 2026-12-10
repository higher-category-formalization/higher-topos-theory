module

public import HigherToposTheory.Chapter1.WeakHausdorffProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan

/-!
# Binary products in the enriching category CG

The product has its ordinary underlying product type and the topology
coinduced by the compact Hausdorff test maps into the ordinary product.
The coordinate projections give its categorical universal property, as
required for the enriching product of HTT Definition 1.1.1.6.

The coinducing map is the evaluation used by Dagur Asgeirsson and Etienne
Marion in [Mathlib's compactly generated topology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/CompactlyGeneratedSpace.lean#L64-L75).
-/

public section

open CategoryTheory Limits
open scoped Topology

universe u

namespace HigherToposTheory

private def testEvaluation (Z : Type u) [TopologicalSpace Z] :
    (Σ p : (K : CompHaus.{u}) × C(K, Z), p.fst) → Z :=
  fun ⟨⟨_, f⟩, z⟩ ↦ f z

/-- The topology coinduced by compact Hausdorff test maps is compactly generated. -/
theorem compactGeneration_isCompactlyGenerated (Z : Type u) [TopologicalSpace Z] :
    @UCompactlyGeneratedSpace.{u} Z (TopologicalSpace.compactlyGenerated.{u} Z) := by
  exact uCompactlyGeneratedSpace_of_coinduced
    (tY := TopologicalSpace.compactlyGenerated.{u} Z) (f := testEvaluation Z)
    continuous_coinduced_rng rfl

private theorem test_continuous_into_compactGeneration {Z : Type u} [TopologicalSpace Z]
    (K : CompHaus.{u}) (f : C(K, Z)) :
    Continuous[K.toTop.str, TopologicalSpace.compactlyGenerated.{u} Z] f := by
  have hEval : Continuous[inferInstance, TopologicalSpace.compactlyGenerated.{u} Z]
      (testEvaluation Z) := continuous_coinduced_rng
  let tests := (S : CompHaus.{u}) × C(S, Z)
  let test : tests := ⟨K, f⟩
  let includeTest : K → (Σ p : tests, p.fst) := @Sigma.mk tests (fun p ↦ p.fst) test
  have hInclude : Continuous includeTest := continuous_sigmaMk (i := test)
  exact @Continuous.comp K _ Z K.toTop.str _ (TopologicalSpace.compactlyGenerated.{u} Z)
    includeTest (testEvaluation Z) hEval hInclude

private theorem continuous_into_compactGeneration {W Z : Type u} [tW : TopologicalSpace W]
    [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} W] (f : C(W, Z)) :
    Continuous[tW, TopologicalSpace.compactlyGenerated.{u} Z] f := by
  apply continuous_from_uCompactlyGeneratedSpace
    (tY := TopologicalSpace.compactlyGenerated.{u} Z) (⇑f)
  intro K g
  exact test_continuous_into_compactGeneration K (f.comp g)

/-- Compact generation gives a topology finer than the original topology. -/
theorem compactGeneration_refines (Z : Type u) [tZ : TopologicalSpace Z] :
    TopologicalSpace.compactlyGenerated.{u} Z ≤ tZ :=
  continuous_id_iff_le.1 (continuous_from_compactlyGenerated id (fun _ f ↦ f.continuous))

/-- The product type with the compact generation of its product topology. -/
@[expose]
def cgProduct (X Y : CompactlyGeneratedWeakHausdorff.{u}) : CompactlyGeneratedWeakHausdorff.{u} :=
  let P : Type u := Prod X.obj Y.obj
  let Q : CompactlyGenerated.{u, u} :=
    { toTop := @TopCat.of P (TopologicalSpace.compactlyGenerated.{u} P)
      is_compactly_generated := compactGeneration_isCompactlyGenerated P }
  ObjectProperty.FullSubcategory.mk Q (X.property.prod Y.property).compactlyGenerated

/-- A continuous map gives a morphism in the full subcategory CG. -/
abbrev cgHom {X Y : CompactlyGeneratedWeakHausdorff.{u}} (f : C(X.obj, Y.obj)) : X ⟶ Y :=
  ObjectProperty.homMk (ConcreteCategory.ofHom (C := CompactlyGenerated.{u, u}) f)

private abbrev cgMap {X Y : CompactlyGeneratedWeakHausdorff.{u}} (f : X ⟶ Y) : C(X.obj, Y.obj) :=
  ConcreteCategory.hom f.hom

/-- The ordinary coordinate projections are morphisms out of the compactly generated product. -/
@[expose]
def cgBinaryFan (X Y : CompactlyGeneratedWeakHausdorff.{u}) : BinaryFan X Y :=
  BinaryFan.mk (P := cgProduct X Y)
    (cgHom ⟨Prod.fst, continuous_le_dom (compactGeneration_refines (X.obj × Y.obj)) continuous_fst⟩)
    (cgHom ⟨Prod.snd, continuous_le_dom (compactGeneration_refines (X.obj × Y.obj)) continuous_snd⟩)

/-- Pairing continuous maps from a CG object satisfies the binary product universal property. -/
def cgBinaryFanIsLimit (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    IsLimit (cgBinaryFan X Y) := by
  let lift {W : CompactlyGeneratedWeakHausdorff.{u}} (f : W ⟶ X) (g : W ⟶ Y) :
      W ⟶ cgProduct X Y :=
    let pairing := (cgMap f).prodMk (cgMap g)
    cgHom ⟨pairing.toFun, continuous_into_compactGeneration pairing⟩
  refine BinaryFan.IsLimit.mk _ lift (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  intro W f g m hm₁ hm₂
  apply ObjectProperty.hom_ext
  apply ConcreteCategory.hom_ext
  intro w
  exact Prod.ext (congrArg (fun h ↦ cgMap h w) hm₁) (congrArg (fun h ↦ cgMap h w) hm₂)

private def finiteDiscreteCG (n : ℕ) : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of (Fin n), isWeakHausdorff_of_t2 (Fin n)⟩

example :
    cgMap (cgBinaryFan (finiteDiscreteCG 2) (finiteDiscreteCG 3)).fst
      ((1 : Fin 2), (2 : Fin 3)) = (1 : Fin 2) ∧
    cgMap (cgBinaryFan (finiteDiscreteCG 2) (finiteDiscreteCG 3)).snd
      ((1 : Fin 2), (2 : Fin 3)) = (2 : Fin 3) :=
  ⟨rfl, rfl⟩

end HigherToposTheory
