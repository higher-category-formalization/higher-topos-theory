module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerComparison
public import HigherToposTheory.Chapter4.BifibrantDiagramNerves
public import HigherToposTheory.Chapter3.EnrichedModel.BaseWeakTests
import HigherToposTheory.Chapter4.StrictEnrichedDiagramChunkExistence
import HigherToposTheory.Chapter4.EnrichedChunkPathObject
import all HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves

/-!
# Functorial bifibrant realization for HTT A.3.6.15

After the reduction to a simplicial model category (printed p. 903), the
realization must be defined on *all* arrows, not just on bifibrant objects.
Use the two generating classes to factor `∅ ⟶ X` and then `Q X ⟶ *`. The
resulting zigzag `X ⟵ Q X ⟶ R Q X` is natural before taking any nerves.

For a simplicial model category the induced map inverts weak equivalences.
The remaining two hypotheses of `ModelPresentation.of_bifibrantRealization`
are recognition of the literal realized cocone and reflection for the literal
realized cone. They are not assumed consequences of forward recognition for
strict diagrams of bifibrant objects.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u v w s

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

section Replacement

variable {M : Type v} [Category.{w} M] [ModelCategory M]

variable [IsLocallyPresentable.{s} M] {I G : MorphismProperty M}
  [IsSmall.{s} I] [IsSmall.{s} G]
  (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)

private def fibFactor : FunctorialFactorizationData (trivialCofibrations M) (fibrations M) :=
  (StrictSimplicialDiagrams.nonempty_functorialFactorizationOfGenerators G hG).some

/-- The middle objects in the factorizations of `X ⟶ *`. -/
def fibReplacement : M ⥤ M := EnrichedModel.replacement (fibFactor hG)

/-- The second leg of the natural zigzag, a trivial cofibration. -/
def fibInclusion : cofReplacement hI ⟶ cofReplacement hI ⋙ fibReplacement hG :=
  Functor.whiskerLeft (cofReplacement hI) (EnrichedModel.toReplacement (fibFactor hG))

theorem fibInclusion_trivial (X : M) :
    Cofibration ((fibInclusion hI hG).app X) ∧ WeakEquivalence ((fibInclusion hI hG).app X) :=
  (mem_trivialCofibrations_iff _).1 ((fibFactor hG).hi
    (EnrichedModel.arrowToTerminal.obj ((cofReplacement hI).obj X)))

/-- Functorial bifibrant replacement. The second step preserves cofibrancy
because it starts with a trivial cofibration. -/
def bifibrantReplacement : M ⥤ BifibrantObject M where
  obj X := ⟨(fibReplacement hG).obj ((cofReplacement hI).obj X), by
    let := cofReplacement_cofibrant hI X
    let hX := (fibInclusion_trivial hI hG X).1
    exact ⟨isCofibrant_of_cofibration ((fibInclusion hI hG).app X),
      EnrichedModel.replacement_fibrant (fibFactor hG) ((cofReplacement hI).obj X)⟩⟩
  map f := ObjectProperty.homMk ((cofReplacement hI ⋙ fibReplacement hG).map f)
  map_id X := ObjectProperty.hom_ext _
    ((cofReplacement hI ⋙ fibReplacement hG).map_id X)
  map_comp f g := ObjectProperty.hom_ext _
    ((cofReplacement hI ⋙ fibReplacement hG).map_comp f g)

/-- Both legs of the zigzag are objectwise weak equivalences, so two-out-of-three
applied to their naturality squares gives the claim on replacement arrows. -/
theorem bifibrantReplacement_map_weakEquivalence {X Y : M} (f : X ⟶ Y) (hf : WeakEquivalence f) :
    WeakEquivalence ((bifibrantReplacement hI hG).map f).hom := by
  have hQ : WeakEquivalence ((cofReplacement hI).map f) := by
    let hX := (cofProjection_trivial hI X).2
    let := (cofProjection_trivial hI Y).2
    let hmap : WeakEquivalence ((𝟭 M).map f) := hf
    exact weakEquivalence_of_postcomp_of_fac ((cofProjection hI).naturality f)
  let hX := (fibInclusion_trivial hI hG X).2
  let := (fibInclusion_trivial hI hG Y).2
  exact (weakEquivalence_of_precomp_of_fac ((fibInclusion hI hG).naturality f).symm :
    WeakEquivalence ((cofReplacement hI ⋙ fibReplacement hG).map f))

end Replacement

section Inversion

open LeanFormalizations.Quasicategories

set_option backward.isDefEq.respectTransparency false

local instance bifibrantRealizationKanModel : ModelCategory SSet.{u} :=
  kanQuillenModelCategory

variable {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- The underlying ordinary category of the bifibrant simplicial category. -/
private abbrev BifibrantOrdinary (A : Type (u + 1)) [Category.{u} A] [ModelCategory A]
    [EnrichedOrdinaryCategory SSet.{u} A] :=
  ForgetEnrichment SSet.{u+1} (bifibrantSimplicialCategory.{u,u+1,u,0} A)

/-- The edge of the bifibrant nerve of an ordinary morphism between bifibrant objects. -/
private def bifibrantEdge {X Y : BifibrantObject A} (f : X ⟶ Y) :
    (modelBifibrantNerve.{u,u+1,u} A) _⦋1⦌ :=
  (ordinaryToSimplicialNerve (BifibrantOrdinary A)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ ((liftedBifibrantOrdinary A).map f))

/-- The coherent edge of an ordinary morphism between bifibrant objects. -/
private def bifibrantCoherentEdge {X Y : BifibrantObject A} (f : X ⟶ Y) :
    CoherentNerveEdge (C := bifibrantSimplicialCategory.{u,u+1,u,0} A) (ULift.up X) (ULift.up Y) :=
  ⟨SSet.yonedaEquiv.symm (bifibrantEdge f),
    by rw [coherentNerveEdge_source, Equiv.apply_symm_apply]; rfl,
    by rw [coherentNerveEdge_target, Equiv.apply_symm_apply]; rfl⟩

private theorem coherentNerveEdgeEquiv_bifibrantCoherentEdge {X Y : BifibrantObject A} (f : X ⟶ Y) :
    coherentNerveEdgeEquiv _ _ (bifibrantCoherentEdge f) = ULift.up (pointVertex A f.hom) := by
  rw [coherentNerveEdgeEquiv_apply]
  rfl

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

private theorem isIso_toBifibrantComponents_map (M : EnrichedModelTensors SSet.{u} A)
    {X Y : BifibrantObject A} (f : X ⟶ Y) [WeakEquivalence f.hom] :
    IsIso ((toBifibrantComponents.{u,u+1,u,0} A).map f) := by
  let H := toBifibrantComponents.{u,u+1,u,0} A
  have hf : IsIso ((Q[A]).map f.hom) := Localization.inverts _ (weakEquivalences A) _
    (by rw [← weakEquivalence_iff]; infer_instance)
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization (Q[A]) Y.obj X.obj
    (inv ((Q[A]).map f.hom))
  refine ⟨H.map (ObjectProperty.homMk g), ?_, ?_⟩
  · rw [← H.map_comp, ← H.map_id]
    apply toBifibrantComponents_map_eq A M
    change (Q[A]).map (f.hom ≫ g) = (Q[A]).map (𝟙 _)
    rw [Functor.map_comp, hg, IsIso.hom_inv_id, (Q[A]).map_id]
  · rw [← H.map_comp, ← H.map_id]
    apply toBifibrantComponents_map_eq A M
    change (Q[A]).map (g ≫ f.hom) = (Q[A]).map (𝟙 _)
    rw [Functor.map_comp, hg, IsIso.inv_hom_id, (Q[A]).map_id]

/-- A weak equivalence between bifibrant objects goes to an
equivalence of the coherent nerve of the bifibrant objects. -/
private theorem isIso_bifibrantEdge (hA : IsSimplicialModelCategory.{u} A)
    {X Y : BifibrantObject A} (f : X ⟶ Y) [WeakEquivalence f.hom] :
    IsIso (HomotopyCategory.homMk (Edge.mk' (bifibrantEdge f))) := by
  obtain ⟨T, hT⟩ := hA
  let M := T.enrichedModelTensors hT
  let := bifibrant_hom_kan.{u,u+1,u,0} A M
  have h := (EnrichedChunkPathObject.coherentNerveEdgeEquiv_isIso_iff
    (bifibrantCoherentEdge f)).2 (by
      rw [coherentNerveEdgeEquiv_bifibrantCoherentEdge]
      exact isIso_toBifibrantComponents_map M f)
  dsimp only [bifibrantCoherentEdge] at h
  rwa [Equiv.apply_symm_apply] at h

end Inversion

variable {M : Type (u + 1)} [Category.{u} M] [ModelCategory M]
  [EnrichedOrdinaryCategory SSet.{u} M] [IsLocallyPresentable.{u} M]
  {I G : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)

/-- The actual map into the coherent nerve used by `bifibrantDiagramNerve`.
The source is the ordinary nerve of the whole model in the same universe. -/
def bifibrantRealization : ModelNerve.{u+1,u,u} M ⟶ modelBifibrantNerve.{u,u+1,u} M :=
  nerveMap (AsSmall.down ⋙ bifibrantReplacement hI hG ⋙ liftedBifibrantOrdinary M) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u+1}
      (bifibrantSimplicialCategory.{u,u+1,u,0} M))

set_option backward.isDefEq.respectTransparency false in
/-- Test 1 of `ModelPresentation.of_tests` on the original arrows, not merely
on those between bifibrant objects. -/
theorem bifibrantRealization_inverts (hM : IsSimplicialModelCategory.{u} M)
    {X Y : M} (f : X ⟶ Y) (hf : WeakEquivalence f) :
    IsIso (HomotopyCategory.homMk (Edge.mk' ((bifibrantRealization hI hG).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (AsSmall.up.map f))))) := by
  let := bifibrantReplacement_map_weakEquivalence hI hG f hf
  rw [bifibrantRealization, NatTrans.comp_app, ConcreteCategory.comp_apply, nerveMap_app_mk₁]
  exact isIso_bifibrantEdge hM ((bifibrantReplacement hI hG).map f)

/-- In the simplicial case only the two cone tests remain. In particular,
there is no assumption on the existence or functoriality of replacements. -/
theorem ModelPresentation.of_bifibrantRealization (hM : IsSimplicialModelCategory.{u} M)
    (colimTest : ∀ (J : Type u) [PartialOrder J] [HasColimitsOfShape J M] (F : J ⥤ M)
      (c : Cocone F), ProjectivelyCofibrant F → WeakEquivalence (colimit.desc F c) →
        IsColimitDiagram (realizeCocone.{u+1,u,u} (c.whisker lower.{u,u+1})
          (bifibrantRealization hI hG)))
    (limTest : ∀ (J : Type u) [PartialOrder J] [HasLimitsOfShape Jᵒᵖ M] (G' : Jᵒᵖ ⥤ M)
      (c : Cone G'), IsInjectivelyFibrant G' →
        IsLimitDiagram (realizeCone.{u+1,u,u} (c.whisker (Functor.op lower.{u,u+1}))
          (bifibrantRealization hI hG)) → WeakEquivalence (limit.lift G' c)) :
    ModelPresentation.{u,u+1,u,u} (bifibrantRealization hI hG) := by
  let : (modelBifibrantNerve.{u,u+1,u} M).Quasicategory :=
    bifibrantNerve_quasicategory.{u,u+1,u,0} M hM
  exact ModelPresentation.of_tests (fun _ _ f ↦ bifibrantRealization_inverts hI hG hM f)
    colimTest limTest (fun _ _ F ↦ exists_injectiveFibrantReplacement hI hG F)

end

end HigherToposTheory.WeakExponentialLimit
