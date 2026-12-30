module

import HigherToposTheory.Chapter6.HypercompleteModelPresentation
import HigherToposTheory.Chapter6.LocalModelStructure.Hypercompletion
import HigherToposTheory.Chapter6.LocalModelStructure.ProjectivePresheafComparison
import HigherToposTheory.Chapter6.LocalModelStructure.InjectivePresheafComparison
import HigherToposTheory.Chapter1.DiagramModelStructures

/-!
# The abstract argument of HTT Proposition 6.5.2.14

For an arbitrary quasicategory `P`, take `θ` the identity, `T` empty (so every object is a
sheaf), and `S` the edges of `P` that are `∞`-connective when read in the full subcategory of all
objects. The abstract theorem then identifies the `S`-local objects of `P` with the hypercompletion
of that full subcategory. The instance below is the presheaf ∞-category on the nerve of any small
category.

The last example identifies the simplicial nerve of the full simplicial subcategory of simplicial
presheaves with nonempty value at a fixed object `c` with a full subcategory of the nerve of all
simplicial presheaves.

The final example is the projective comparison `θ` into `P(N(C))` for simplicial presheaves on
the arrow category `0 → 1`, which has a non-identity morphism.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial
open HigherToposTheory HigherToposTheory.HypercompletePresentation

namespace HigherToposTheoryExamples.HypercompleteModelPresentation

universe u

/-- The edges of `P` whose lift to the full subcategory of `∅`-local objects is `∞`-connective
there. -/
def connectiveLifts (P : SSet.{u}) : Set ((Δ[1] : SSet.{u}) ⟶ P) :=
  {s | ∀ g : (Δ[1] : SSet.{u}) ⟶ (localSubcategory (∅ : Set ((Δ[1] : SSet.{u}) ⟶ P)) : SSet.{u}),
    g ≫ (localSubcategory (∅ : Set ((Δ[1] : SSet.{u}) ⟶ P))).ι = s →
      g ∈ infinityConnectiveEdges _}

/-- In any quasicategory, the objects local for the `∞`-connective edges (computed in the full
subcategory of all objects) form an ∞-category equivalent to its hypercompletion. -/
theorem exists_categoricalEquivalence_hypercompletion_self (P : SSet.{u}) [P.Quasicategory] :
    ∃ F : (localSubcategory (connectiveLifts P) : SSet.{u}) ⟶
        (hypercompletion (localSubcategory (∅ : Set ((Δ[1] : SSet.{u}) ⟶ P)) : SSet.{u}) :
          SSet.{u}),
      SSet.categoricalEquivalences F := by
  let ι := (localSubcategory (∅ : Set ((Δ[1] : SSet.{u}) ⟶ P))).ι
  obtain ⟨F, -, hF⟩ := exists_categoricalEquivalence_hypercompletion (𝟙 P) ∅ (connectiveLifts P)
    (MorphismProperty.id_mem _ _) (fun _ ht ↦ absurd ht (Set.notMem_empty _))
    (fun x _ h ↦ (isLocal_iff _ x).2 fun s hs ↦
      h s hs (range_le_fullSubcategory_of_vertices _ _ fun _ ↦ isLocal_empty _))
    (fun s g hg ↦ by
      rw [Category.comp_id] at hg
      refine ⟨fun hs ↦ hs g hg, fun h g' hg' ↦ ?_⟩
      have : g' = g := by rw [← cancel_mono ι]; exact hg'.trans hg.symm
      exact this ▸ h)
  exact ⟨F, hF⟩

/-- The case of presheaves on the nerve of a small category. -/
example (C : Type u) [SmallCategory C] :
    ∃ F : (localSubcategory (connectiveLifts (presheaves (nerve C))) : SSet.{u + 1}) ⟶
        (hypercompletion (localSubcategory
          (∅ : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve C)))) : SSet.{u + 1}),
      SSet.categoricalEquivalences F :=
  exists_categoricalEquivalence_hypercompletion_self _

attribute [local instance] HigherToposTheory.LocalModelStructure.diagramSimplicialEnrichment in
/-- The nerve of the full simplicial subcategory of simplicial presheaves with a vertex at `c` is a
full subcategory of the nerve of all simplicial presheaves, through the nerve of the inclusion. -/
example (C : Type u) [SmallCategory C] (c : Cᵒᵖ) :
    let P : (Cᵒᵖ ⥤ SSet.{u}) → Prop := fun F ↦ Nonempty ((F.obj c) _⦋0⦌)
    (LocalModelStructure.fullNerveIso P (fun _ ↦ True) (fun _ _ ↦ trivial)).hom ≫
        (fullSubcategory _ _).ι =
      LocalModelStructure.fullNerveInclusion P (fun _ ↦ True) (fun _ _ ↦ trivial) :=
  LocalModelStructure.fullNerveIso_hom_ι _ _ _

/-- The projective comparison into `P(N(C))` is a categorical equivalence for presheaves on the
arrow category `0 → 1`. -/
example : SSet.categoricalEquivalences
    (LocalModelStructure.projectivePresheafComparison (Fin 2)
      (LocalModelStructure.presheafProjectiveModel (Fin 2))) :=
  LocalModelStructure.projectivePresheafComparison_categoricalEquivalence _ _

/-- The injective comparison into `P(N(C))` is a categorical equivalence for presheaves on the
arrow category `0 → 1`, and `Shv(N(Fin 2))^∧` is a hypercomplete ∞-topos for the canonical
(dense) topology. -/
example :
    (letI : HomotopicalAlgebra.ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
     ∃ (I : HomotopicalAlgebra.ModelCategory ((Fin 2)ᵒᵖ ⥤ SSet.{0}))
       (hIcof : letI := I; HomotopicalAlgebra.cofibrations ((Fin 2)ᵒᵖ ⥤ SSet.{0}) =
         injectiveCofibrations (Fin 2)ᵒᵖ SSet.{0})
       (hIw : letI := I; HomotopicalAlgebra.weakEquivalences ((Fin 2)ᵒᵖ ⥤ SSet.{0}) =
         diagramWeakEquivalences (Fin 2)ᵒᵖ SSet.{0}),
       SSet.categoricalEquivalences
         (LocalModelStructure.injectivePresheafComparison (Fin 2) I hIcof hIw)) ∧
    IsInfinityTopos.{0, 1}
      (hypercompletion
        (SiteSheaves.sheavesOnSite
          (LocalModelStructure.nerveTopology (⊤ : GrothendieckTopology (Fin 2))) : SSet.{1}) :
        SSet.{1}) ∧
    hypercompletion
      (hypercompletion
        (SiteSheaves.sheavesOnSite
          (LocalModelStructure.nerveTopology (⊤ : GrothendieckTopology (Fin 2))) : SSet.{1}) :
        SSet.{1}) = ⊤ := by
  refine ⟨?_, LocalModelStructure.isInfinityTopos_hypercompletion_sheavesOnSite (Fin 2) ⊤,
    LocalModelStructure.hypercompletion_hypercompletion_sheavesOnSite_eq_top (Fin 2) ⊤⟩
  let : HomotopicalAlgebra.ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
  let : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : CategoryTheory.IsLocallyPresentable.{0} SSet.{0} :=
    ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : MorphismProperty.IsSmall.{0} SSet.modelCategoryQuillen.I.{0} :=
    MorphismProperty.isSmall_ofHoms _
  have hI : SSet.modelCategoryQuillen.I.rlp = HomotopicalAlgebra.trivialFibrations SSet.{0} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq,
      HomotopicalAlgebra.cofibrations_rlp]
  obtain ⟨N, -, -, -, -, hcN, hwN, -⟩ :=
    exists_injectiveDiagramModelCategory (Fin 2)ᵒᵖ SSet.{0} SSet.modelCategoryQuillen.I
      SSet.modelCategoryQuillen.J hI SSet.modelCategoryQuillen.fibrations_eq.symm
  exact ⟨N, hcN, hwN,
    LocalModelStructure.injectivePresheafComparison_categoricalEquivalence (Fin 2) N hcN hwN⟩

end HigherToposTheoryExamples.HypercompleteModelPresentation
