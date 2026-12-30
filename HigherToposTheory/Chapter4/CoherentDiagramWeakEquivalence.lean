module

public import HigherToposTheory.Chapter4.DiagramModelStructureComparison
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.BifibrantCollageUniverse
public import HigherToposTheory.Chapter5.SimplicialObjectPresentation
import all HigherToposTheory.Chapter4.DiagramModelStructureComparison
import HigherToposTheory.Chapter1.NerveEdgeLocalization
import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison

/-!
# Weak equivalences of diagrams in the bifibrant nerve
-/

public section

open CategoryTheory HomotopicalAlgebra SSet LeanFormalizations.Quasicategories
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.SplitUniverseQuillen HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open scoped Simplicial

namespace HigherToposTheory.CoherentDiagramWeakEquivalence

universe u a h

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] underlyingModel

variable {C : Type u} [EnrichedCategory SSet.{u} C]
  {A : Type a} [Category.{h} A] [ModelCategory A] [EnrichedOrdinaryCategory SSet.{u} A]

set_option hygiene false in
set_option quotPrecheck false in
local notation "Diagrams" => EnrichedFunctorCategory SSet.{u} C A

abbrev Selected (F : Diagrams) :=
  ∀ x : C, Bifibrant A (F.toEnrichedFunctor.obj x)

private abbrev point (F : Diagrams) (hF : Selected F) :=
  (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} (FullSubcategory (Selected (C := C) (A := A))))).symm
    (ForgetEnrichment.of SSet.{u} ⟨F, hF⟩)

/-- Evaluate a pointwise bifibrant diagram on a simplicial set mapping to the
coherent nerve of its enriched index. -/
def diagram {S : SSet.{u}} (s : S ⟶ nerve C) (F : Diagrams) (hF : Selected F) :
    (SSet.uliftFunctor.{a, u}).obj S ⟶ nerve (BifibrantCategory A) :=
  (functorSimplicialSetVertexEquiv _ _)
    ((evaluationMap (fun _ h x ↦ h x) s).app (Opposite.op ⦋0⦌) (point F hF))

/-- Regard an enriched diagram as valued in the original bifibrant subcategory. -/
def restrictValues (F : Diagrams) (hF : Selected F) :
    EnrichedFunctor SSet.{u} C (BifibrantCategory A) where
  obj x := ⟨F.toEnrichedFunctor.obj x, hF x⟩
  map := F.toEnrichedFunctor.map
  map_id := F.toEnrichedFunctor.map_id
  map_comp := F.toEnrichedFunctor.map_comp

/-- Evaluating a vertex is postcomposition of each actual index simplex
with the corresponding diagram in the original bifibrant category. -/
theorem diagram_app {S : SSet.{u}} (s : S ⟶ nerve C) (F : Diagrams) (hF : Selected F)
    (n : SimplexCategoryᵒᵖ) (c : ((SSet.uliftFunctor.{a, u}).obj S).obj n) :
    (diagram s F hF).app n c = ((s.app n c.down).comp SSet.{u} (restrictValues F hF)) := by
  have hv : diagram s F hF = (functionSpaceVertexEquiv _ _).symm
      ((evaluationMap (fun _ h x ↦ h x) s).app _ (point F hF)) := by
    apply (functionSpaceVertexEquiv _ _).injective
    rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      diagram, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rw [hv, evaluationMap, OriginalOrdinaryStrictModelComparison.curry_vertex]
  let z : SimplicialThickening (ULift.{u} (Fin 1)) := ⟨⟨0⟩⟩
  let θ := SimplexCategory.const n.unop ⦋0⦌ 0
  let α := (SimplicialThickening.functor θ.toOrderHom.uliftMap).comp SSet.{u} (point F hF)
  let β := s.app n c.down
  change evaluateFull (fun _ h x ↦ h x) β α = β.comp SSet.{u} (restrictValues F hF)
  refine CategoryTheory.EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  let X := (α.obj i).val
  change (eComp SSet.{u} _ _ _).app d
    ((evaluationHom X (α.obj j).val (β.obj i)).app d ((α.map i j).app d t),
      (F.toEnrichedFunctor.map _ _).app d ((β.map i j).app d t)) = _
  have he : (α.map i j).app d t = (eId SSet.{u} X).app d PUnit.unit := by
    change ((point F hF).map z z).app d _ = _
    have hconst := SimplicialThickening.hom_ext_of_subsingleton (i := z) (j := z)
      ((SimplicialThickening.functor θ.toOrderHom.uliftMap).map i j)
      (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} z)
    have hid := congr($((point F hF).map_id z).app d PUnit.unit)
    exact (congrArg (fun p ↦ ((point F hF).map z z).app d p)
      (congr($(hconst).app d t))).trans hid
  rw [he]
  have hπ := congr($(EnrichedFunctorCategory.diagram_eId_π X (β.obj i)).app d PUnit.unit)
  rw [show (evaluationHom X (α.obj j).val (β.obj i)).app d
      ((eId SSet.{u} X).app d PUnit.unit) =
      (eId SSet.{u} (F.toEnrichedFunctor.obj (β.obj i))).app d PUnit.unit from hπ]
  exact congr($(e_id_comp SSet.{u} _ _).app d ((F.toEnrichedFunctor.map _ _).app d ((β.map i j).app d t)))

/-- An enriched natural transformation with weak-equivalence components
induces a homotopy of the evaluated diagrams in the same bifibrant nerve. -/
theorem areHomotopic {S : SSet.{u}} (s : S ⟶ nerve C)
    (hA : IsSimplicialModelCategory.{u} A) {F G : Diagrams}
    (hF : Selected F) (hG : Selected G) (f : F ⟶ G)
    (hf : ∀ x, WeakEquivalence (component f x)) :
    AreHomotopic (diagram s F hF) (diagram s G hG) := by
  let hA' := underlying_isSimplicialModelCategory hA
  let : (nerve (BifibrantCategory A)).Quasicategory := quasicategory_nerve_bifibrantCategory hA'
  let X : FullSubcategory (Selected (C := C) (A := A)) := ⟨F, hF⟩
  let Y : FullSubcategory (Selected (C := C) (A := A)) := ⟨G, hG⟩
  let τ : ForgetEnrichment.of SSet.{u} X ⟶ ForgetEnrichment.of SSet.{u} Y :=
    ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} f)
  let e := nerveEdgeOfHom τ
  let ev := evaluationMap (fun (D : Diagrams) (h : Selected D) x ↦ h x) s
  have hi : IsIso (SSet.HomotopyCategory.homMk (e.map ev)) := by
    apply isIso_homMk_map_evaluationMap hA (fun D h x ↦ h x) s e
    intro x
    dsimp only [e]
    rw [homOfNerveEdge_nerveEdgeOfHom]
    have hf' : (ForgetEnrichment.equiv SSet.{u} (D := Diagrams)).functor.map
        ((HigherToposTheory.fullInclusion (Selected (C := C) (A := A))).forget.map τ) = f := by
      change (eHomEquiv SSet.{u}).symm ((eHomEquiv SSet.{u}) f ≫ 𝟙 _) = f
      rw [Category.comp_id, Equiv.symm_apply_apply]
    rw [hf']
    exact (weakEquivalence_iff _).1 (hf x)
  simpa only [AreHomotopic, diagram, Equiv.symm_apply_apply] using
    (show Nonempty (_ ≅ _) from ⟨asIso (SSet.HomotopyCategory.homMk (e.map ev))⟩)

end

end HigherToposTheory.CoherentDiagramWeakEquivalence
