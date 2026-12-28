module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.LimitsOver
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Topological connected components of étale schemes

Use the connected-component quotient of the underlying space in each degree of an
actual simplicial étale scheme. The coproduct comparison identifies its inclusions
with the component functions of the original scheme inclusions.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HigherToposTheory.EtaleSchemeComponents

universe u

/-- The topological connected-component functor of schemes. -/
def schemeComponents : Scheme.{u} ⥤ Type u where
  obj U := ConnectedComponents U
  map f := TypeCat.ofHom f.continuous.connectedComponentsMap
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    rfl

/-- Forget the structure map to the base scheme. -/
abbrev underlying (X : Scheme.{u}) : X.Etale ⥤ Scheme.{u} :=
  Scheme.Etale.forget X ⋙ Over.forget X

/-- Components on the actual étale slice. -/
abbrev components (X : Scheme.{u}) : X.Etale ⥤ Type u :=
  underlying X ⋙ schemeComponents

/-- Apply topological connected components to the individual scheme stages. -/
def simplicialComponents (X : Scheme.{u}) :
    (SimplexCategoryᵒᵖ ⥤ X.Etale) ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (components X)

/-- An actual refinement sends the component of a point to the component of its image. -/
theorem simplicialComponents_map_mk (X : Scheme.{u}) {U V : SimplexCategoryᵒᵖ ⥤ X.Etale}
    (f : U ⟶ V) (n : SimplexCategoryᵒᵖ) (x : (U.obj n).left) :
    ((simplicialComponents X).map f).app n (ConnectedComponents.mk x) =
      ConnectedComponents.mk ((f.app n).left x) :=
  rfl

/-- The components of a coproduct of schemes are the disjoint union of the summands' components. -/
def schemeCoproductEquiv {I : Type u} (U : I → Scheme.{u}) :
    (Σ i, ConnectedComponents (U i)) ≃ ConnectedComponents (∐ U : Scheme.{u}) :=
  Equiv.ofBijective (fun z ↦ schemeComponents.map (Sigma.ι U z.1) z.2) ⟨by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    have hxy := congrArg (sigmaMk U).symm.continuous.connectedComponentsMap h
    change ConnectedComponents.mk ((sigmaMk U).symm (Sigma.ι U i x)) =
      ConnectedComponents.mk ((sigmaMk U).symm (Sigma.ι U j y)) at hxy
    rw [← sigmaMk_mk, ← sigmaMk_mk, (sigmaMk U).symm_apply_apply,
      (sigmaMk U).symm_apply_apply, ConnectedComponents.coe_eq_coe'] at hxy
    have hcl := isClopen_range_sigmaMk (X := fun i ↦ ↥(U i)) (i := j)
    have hsub : connectedComponent (Sigma.mk j y : Σ i, U i) ⊆ Set.range (Sigma.mk j) :=
      hcl.connectedComponent_subset (Set.mem_range_self y)
    obtain ⟨z, hz⟩ := hsub hxy
    obtain rfl : j = i := congrArg Sigma.fst hz
    have hc := isConnected_connectedComponent.preimage_of_isOpenMap
      sigma_mk_injective isOpenMap_sigmaMk hsub
    exact congrArg (Sigma.mk j) (ConnectedComponents.coe_eq_coe'.2
      (hc.isPreconnected.subset_connectedComponent mem_connectedComponent hxy)),
    by
      intro a
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk U).surjective x
      exact ⟨⟨i, ConnectedComponents.mk y⟩, congrArg ConnectedComponents.mk (sigmaMk_mk U i y).symm⟩⟩

@[simp]
theorem schemeCoproductEquiv_apply {I : Type u} (U : I → Scheme.{u}) (i : I)
    (z : ConnectedComponents (U i)) :
    schemeCoproductEquiv U ⟨i, z⟩ = schemeComponents.map (Sigma.ι U i) z :=
  rfl

instance etaleLocalAtSource : IsZariskiLocalAtSource (@Etale.{u}) :=
  HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)

set_option backward.isDefEq.respectTransparency false in
instance (X : Scheme.{u}) : HasCoproducts.{u} X.Etale := by
  change HasCoproducts.{u} (MorphismProperty.Over @Etale.{u} ⊤ X)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
instance (X : Scheme.{u}) (I : Type u) : PreservesColimitsOfShape (Discrete I) (underlying X) := by
  change PreservesColimitsOfShape (Discrete I)
    (MorphismProperty.Over.forget @Etale.{u} ⊤ X ⋙ Over.forget X)
  infer_instance

/-- The coproduct comparison in the actual étale slice. -/
def coproductEquiv {X : Scheme.{u}} {I : Type u} (U : I → X.Etale) :
    (Σ i, ConnectedComponents (U i).left) ≃ ConnectedComponents (∐ U).left :=
  (schemeCoproductEquiv fun i ↦ (U i).left).trans
    (schemeComponents.mapIso (PreservesCoproduct.iso (underlying X) U).symm).toEquiv

/-- Each coproduct label is sent by the original étale injection. -/
@[simp]
theorem coproductEquiv_apply {X : Scheme.{u}} {I : Type u} (U : I → X.Etale) (i : I)
    (z : ConnectedComponents (U i).left) :
    coproductEquiv U ⟨i, z⟩ = (components X).map (Sigma.ι U i) z := by
  change schemeComponents.map (PreservesCoproduct.iso (underlying X) U).inv
    (schemeComponents.map (Sigma.ι _ i) z) = schemeComponents.map ((underlying X).map (Sigma.ι U i)) z
  have h := (schemeComponents.map_comp (Sigma.ι _ i) (sigmaComparison (underlying X) U)).symm.trans
    (schemeComponents.congr_map (ι_comp_sigmaComparison (underlying X) U i))
  exact ConcreteCategory.congr_hom h z

end HigherToposTheory.EtaleSchemeComponents
