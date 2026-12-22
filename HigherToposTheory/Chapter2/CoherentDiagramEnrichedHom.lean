module

public import HigherToposTheory.Chapter2.CoherentDiagramCotensor
public import HigherToposTheory.Chapter2.CoherentDiagramProjective
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import all HigherToposTheory.Chapter2.CoherentDiagramTensor
import all HigherToposTheory.Chapter2.CoherentDiagramProjective
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment

import all Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The projective mapping space adjunction

A pointwise Leibniz cotensor against a monomorphism carries projective
trivial fibrations to projective trivial fibrations. This makes the tensor
of a projectively cofibrant diagram left Quillen in the simplicial parameter.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
  HomotopicalAlgebra
open scoped CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.SimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B : SmallSimplicialCategory.{u}}

theorem tensorMappingHomEquiv_parameter (F G : SimplicialPresheafDiagram B)
    {K L : SSet.{u}} (k : K ⟶ L) (f : tensorObject F L ⟶ G) :
    tensorMappingHomEquiv F G K (tensorMap (𝟙 F) k ≫ f) =
      k ≫ tensorMappingHomEquiv F G L f := by
  simp only [tensorMappingHomEquiv, Equiv.trans_apply]
  rw [← SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv_reparameterize]
  congr 1
  apply SimplicialPresheaf.ParameterizedTransformation.ext
  funext x
  change component (tensorMap (𝟙 F) k ≫ f) x = F.presheaf.value x ◁ k ≫ component f x
  rw [component_comp, tensorMap_component, component_id, id_tensorHom]

/-- The actual enriched Hom, functorial in the target, represents the parameter. -/
@[expose] def tensorHomFunctor (F : SimplicialPresheafDiagram B) :
    SimplicialPresheafDiagram B ⥤ SSet.{u} :=
  Adjunction.rightAdjointOfEquiv
    (F := Prod.sectR F SSet.{u} ⋙ tensorBifunctor B)
    (fun K G ↦ tensorMappingHomEquiv F G K)
    (fun _ _ G k f ↦ tensorMappingHomEquiv_parameter F G k f)

/-- The tensor-parameter adjunction for the original enriched Hom. -/
def tensorHomAdjunction (F : SimplicialPresheafDiagram B) :
    (Prod.sectR F SSet.{u} ⋙ tensorBifunctor B) ⊣ tensorHomFunctor F :=
  Adjunction.adjunctionOfEquivRight
    (F := Prod.sectR F SSet.{u} ⋙ tensorBifunctor B)
    (fun K G ↦ tensorMappingHomEquiv F G K)
    (fun _ _ G k f ↦ tensorMappingHomEquiv_parameter F G k f)

theorem tensorHomAdjunction_homEquiv (F G : SimplicialPresheafDiagram B) (K : SSet.{u}) :
    (tensorHomAdjunction F).homEquiv K G = tensorMappingHomEquiv F G K :=
  by
    unfold tensorHomAdjunction Adjunction.adjunctionOfEquivRight
    exact congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) K) G

private theorem projectiveTrivialFibrations_leibnizCotensor
    {K L : SSet.{u}} (k : K ⟶ L) [Mono k]
    {X Y : SimplicialPresheafDiagram B} (p : X ⟶ Y)
    (hp : projectiveTrivialFibrations B p) (sq : (cotensorBifunctor B).PullbackObjObj k p) :
    projectiveTrivialFibrations B sq.π := by
  intro x
  let : PreservesLimitsOfShape WalkingCospan (valueFunctor x) :=
    preservesLimitsOfShape_valueFunctor x
  have hmap (T : SSet.{u}) (f : X ⟶ Y) :
      component (((cotensorBifunctor B).obj (op T)).map f) x =
        (ihom T).map (component f x) := by
    change component (cotensorMap (𝟙 T) f) x = _
    exact cotensorMap_id_parameter T f x
  have happ (Z : SimplicialPresheafDiagram B) :
      component (((cotensorBifunctor B).map k.op).app Z) x =
        (internalHom.map k.op).app (Z.presheaf.value x) := by
    change component (cotensorMap k (𝟙 Z)) x = _
    exact cotensorMap_id_diagram k Z x
  let test : internalHom.PullbackObjObj k (component p x) :=
    { pt := sq.pt.presheaf.value x
      fst := component sq.fst x
      snd := component sq.snd x
      isPullback := by
        have h := sq.isPullback.map (valueFunctor x)
        change IsPullback (component sq.fst x) (component sq.snd x)
          (component (((cotensorBifunctor B).obj (op K)).map p) x)
          (component (((cotensorBifunctor B).map k.op).app Y) x) at h
        rw [hmap, happ] at h
        exact h
      π := component sq.π x
      π_fst := by rw [← component_comp, sq.π_fst, happ]
      π_snd := by rw [← component_comp, sq.π_snd, hmap]; rfl }
  exact rlp_monomorphisms_leibnizCotensor (hp x) test

/-- A monomorphism of parameters induces a projective cofibration on
tensoring with a projectively cofibrant diagram. -/
theorem projectiveCofibrations_tensorParameter (F : SimplicialPresheafDiagram B)
    (hF : ProjectivelyCofibrant B F) {K L : SSet.{u}} (k : K ⟶ L) [Mono k] :
    projectiveCofibrations B (tensorMap (𝟙 F) k) := by
  intro X Y p hp
  let T := Functor.curry.obj (tensorBifunctor B)
  let : ∀ Z : SSet.{u}, (T.flip.obj Z).IsLeftAdjoint := fun Z ↦
    ((tensorCotensorAdjunction B).adj Z).isLeftAdjoint
  let sq := Functor.PushoutObjObj.ofIsInitialLeft T (initial.to F) k initialIsInitial
  let test := Functor.PullbackObjObj.ofHasPullback (cotensorBifunctor B) k p
  change HasLiftingProperty sq.flip.ι p
  change projectiveCofibrations B (initial.to F) at hF
  exact ((tensorCotensorAdjunction B).hasLiftingProperty_iff sq.flip test).2
    (hF _ (projectiveTrivialFibrations_leibnizCotensor k p hp test))

/-- Cofibrancy of the diagram makes the actual tensor-parameter adjunction left Quillen. -/
theorem isQuillenAdjunction_tensorHom (F : SimplicialPresheafDiagram B)
    (hF : ProjectivelyCofibrant B F) :
    letI := kanQuillenModelCategory.{u}
    letI := projectiveModelCategory B
    IsQuillenAdjunction (tensorHomAdjunction F) := by
  let := kanQuillenModelCategory.{u}
  let := projectiveModelCategory B
  constructor
  · intro K L k hk
    let : Mono k := hk
    exact projectiveCofibrations_tensorParameter F hF k
  · intro K L k hk
    change Mono k ∧ simplicialGeometricWeakEquivalences k at hk
    let : Mono k := hk.1
    change projectiveCofibrations B (tensorMap (𝟙 F) k) ∧
      projectiveWeakEquivalences B (tensorMap (𝟙 F) k)
    exact ⟨projectiveCofibrations_tensorParameter F hF k, fun x ↦ by
      rw [tensorMap_component, component_id]
      exact simplicialGeometricWeakEquivalences_tensor _ _
        (simplicialGeometricWeakEquivalences.id_mem _) hk.2⟩

end

end HigherToposTheory.SimplicialPresheafDiagram
