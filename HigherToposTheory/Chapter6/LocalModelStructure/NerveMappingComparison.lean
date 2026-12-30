module

public import HigherToposTheory.Chapter6.CoherentNerveLocality
public import HigherToposTheory.Chapter6.LocalModelStructure.FibrantLocality
public import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
import all HigherToposTheory.Chapter6.HypercompleteModelPresentation
import all HigherToposTheory.Chapter6.CoherentNerveLocality
import all HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter4.MixedCoherentNerveCounit
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter4.MixedCoherentNerveCounit
import all HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import all HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter5.TwoVariableHomEdges

/-!
# The nerve mapping-space comparison for `N(A°)`

For an injective model structure `I` on simplicial presheaves, an edge of the bifibrant nerve
`N(A°)` is local (in the sense of `IsEquivalenceEdge (representedEdge x s)`) exactly when
precomposition with the corresponding map of `A°` is a weak equivalence of mapping spaces
(HTT 2.2.4.1 in this setting).  This discharges `NerveMappingComparison I`, and so the input
`hfib` of `exists_categoricalEquivalence_hypercompletion_localModel`.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable (D : Type (u + 1)) [Category.{u} D] [SimplicialCategory D]

/-- The inverse of the mixed nerve comparison sends the edge of a morphism of `D` to the edge
of the lifted Hom vertex. -/
private theorem mixedCoherentNerveIso_inv_edgePoint (σ : (SimplicialNerve D) _⦋1⦌) :
    coherentIntervalPathIso.hom ≫
        ((mixedCoherentNerveIso.{u, u + 1} D).inv.app (op ⦋1⦌) σ).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ =
      (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
        SSet.uliftFunctor.{u + 1, u}.map (eHomEquiv SSet.{u} (simplicialNerveEdgeHom σ)) :
        𝟙_ SSet.{u + 1} ⟶
          SSet.uliftFunctor.{u + 1, u}.obj (σ.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] σ.obj ⟨⟨1⟩⟩)) := by
  let G := (mixedCoherentNerveIso.{u, u + 1} D).inv.app (op ⦋1⦌) σ
  let τ := (mixedCoherentObjectNerveIso.{u, u + 1} D).inv.app (op ⦋1⦌) σ
  have hG : G = (nerveSimplexEquiv (mixedCoherentObjectLift.{u, u + 1} D) (op ⦋1⦌)).symm τ := rfl
  have ht := nerveSimplexEquiv_transport (mixedCoherentObjectLift.{u, u + 1} D) (op ⦋1⦌) G
  rw [hG, Equiv.apply_symm_apply] at ht
  rw [← hG] at ht
  let a : TransportEnrichment SSet.uliftFunctor.{u + 1, u}
      (SimplicialThickening (ULift.{u} (Fin 2))) := (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2)))
  let b : TransportEnrichment SSet.uliftFunctor.{u + 1, u}
      (SimplicialThickening (ULift.{u} (Fin 2))) := (⟨⟨1⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2)))
  change enrichedFunctorTransport SSet.uliftFunctor.{u + 1, u} τ =
    (uliftOrdinalEnrichedFunctor.{u, u + 1} 1).comp _ G at ht
  have hm : SSet.uliftFunctor.{u + 1, u}.map (τ.map _ _) =
      (uliftOrdinalEnrichedFunctor.{u, u + 1} 1).map a b ≫ G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ := by
    have hm0 : HEq ((enrichedFunctorTransport SSet.uliftFunctor.{u + 1, u} τ).map a b)
        (((uliftOrdinalEnrichedFunctor.{u, u + 1} 1).comp _ G).map a b) := by rw [ht]; exact HEq.rfl
    exact eq_of_heq hm0
  rw [mixedCoherentObjectNerveIso_inv_map] at hm
  unfold simplicialNerveEdgeHom
  rw [eHomEquiv_thickeningFunctorHom σ thickenedIntervalPath, Functor.map_comp]
  have hpt : (coherentIntervalPathIso.{u + 1}.hom :
      𝟙_ SSet.{u + 1} ⟶ (coherentIntervalSource ⟶[SSet.{u + 1}] coherentIntervalTarget)) =
      (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
        SSet.uliftFunctor.{u + 1, u}.map (eHomEquiv SSet.{u} thickenedIntervalPath)) ≫
        (uliftOrdinalEnrichedFunctor.{u, u + 1} 1).map a b := by
    apply (cancel_mono coherentIntervalPathIso.{u + 1}.inv).1
    exact CartesianMonoidalCategory.toUnit_unique _ _
  refine (congrArg (· ≫ G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) hpt).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg
      (SSet.uliftFunctor.{u + 1, u}.map (eHomEquiv SSet.{u} thickenedIntervalPath) ≫ ·) hm.symm))

private theorem mixedCoherentNerveIso_inv_vertex (x : (SimplicialNerve D) _⦋0⦌) :
    ((coherentNerveVertexEquiv (mixedCoherentNerveAmbient.{u, u + 1} D))
      ((mixedCoherentNerveIso.{u, u + 1} D).inv.app (op ⦋0⦌) x)).down =
      simplicialNerveVertexEquiv D x := by
  rw [← mixedCoherentNerveIso_vertex D]
  congr 1
  exact Iso.inv_hom_id_apply ((mixedCoherentNerveIso D).app (op ⦋0⦌)) x

/-- Precomposition with a lifted vertex in the lifted enrichment is the lift of precomposition. -/
private theorem precomposeVertex_lift {a b c : mixedCoherentNerveAmbient.{u, u + 1} D}
    (w : 𝟙_ SSet.{u} ⟶ (a.down ⟶[SSet.{u}] b.down)) :
    precomposeVertex (B := mixedCoherentNerveAmbient.{u, u + 1} D)
        (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫ SSet.uliftFunctor.{u + 1, u}.map w) c =
      SSet.uliftFunctor.{u + 1, u}.map
        ((λ_ _).inv ≫ w ▷ _ ≫ eComp SSet.{u} a.down b.down c.down) := by
  unfold precomposeVertex
  change (λ_ _).inv ≫ (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
      SSet.uliftFunctor.{u + 1, u}.map w) ▷ _ ≫ Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} _ _ ≫
      SSet.uliftFunctor.{u + 1, u}.map (eComp SSet.{u} a.down b.down c.down) = _
  rw [Functor.map_comp, Functor.map_comp, comp_whiskerRight, Category.assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.left_unitality_inv_assoc]

end

namespace LocalModelStructure

open HigherToposTheory.LocalEquivalences HigherToposTheory.HypercompletePresentation
open HigherToposTheory.SiteSheaves

noncomputable section

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

local notation "preₘ" => eHomWhiskerRight SSet

/-- **HTT 2.2.4.1 for `N(A°)`.** An edge of the bifibrant nerve represents an equivalence in
the mapping spaces into `x` exactly when precomposition with the corresponding map of `A°` is a
weak equivalence of simplicial mapping spaces. -/
theorem nerveMappingComparison (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    NerveMappingComparison I := by
  intro x s
  let D := ForgetEnrichment SSet.{u} (BifibrantSubcategory I)
  have hC : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex := fun a b ↦ by
    let := I
    have : IsCofibrant (ForgetEnrichment.to SSet.{u} a).val := (ForgetEnrichment.to SSet.{u} a).2.1
    have : IsFibrant (ForgetEnrichment.to SSet.{u} b).val := (ForgetEnrichment.to SSet.{u} b).2.2
    exact IsSimplicialModelCategory.kanComplex_eHom
      ⟨_, isModelCompatible_injective I hIcof hIw⟩ (ForgetEnrichment.to SSet.{u} a).val
      (ForgetEnrichment.to SSet.{u} b).val
  have : (bifibrantNerve I).Quasicategory := @CategoryTheory.SimplicialNerve.quasicategory D _ _ hC
  let B := mixedCoherentNerveAmbient.{u, u + 1} D
  have hB : ∀ a b : B, (a ⟶[SSet.{u + 1}] b).KanComplex := fun a b ↦
    (kanComplex_ulift_iff _).2 (hC a.down b.down)
  have : (simplicialNerveFunctor.obj B).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} B) _ _ hB
  let ι := (mixedCoherentNerveIso.{u, u + 1} D).inv
  have hι : SimplicialMap.IsFullyFaithful ι :=
    ((SimplicialMap.isGeometricEquivalence_iff ι).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso ι)).1
  rw [HypercompletePresentation.isEquivalenceEdge_representedEdge_comp_iff hι s x]
  let f := s ≫ ι
  let ce : CoherentNerveEdge (C := B)
      (coherentNerveVertexEquiv B ((simplicialNerveFunctor.obj B).δ 1 (SSet.yonedaEquiv f)))
      (coherentNerveVertexEquiv B ((simplicialNerveFunctor.obj B).δ 0 (SSet.yonedaEquiv f))) :=
    ⟨f, congrArg _ (SSet.yonedaEquiv_naturality _ _).symm,
      congrArg _ (SSet.yonedaEquiv_naturality _ _).symm⟩
  let e := HypercompletePresentation.edgeOf f
  have h := isEquivalenceEdge_representedEdge_iff_precomposeVertex (B := B) e (ι.app (op ⦋0⦌) x)
    ce (HypercompletePresentation.yonedaEquiv_symm_edgeOf f).symm
    ((SSet.unitHomEquiv _).symm (coherentNerveEdgeEquiv _ _ ce)) (Equiv.apply_symm_apply _ _).symm
  rw [HypercompletePresentation.yonedaEquiv_symm_edgeOf] at h
  refine h.trans ?_
  let σ := SSet.yonedaEquiv s
  let G := ι.app (op ⦋1⦌) σ
  have hyf : SSet.yonedaEquiv f = G := rfl
  have hv : (SSet.unitHomEquiv _).symm (coherentNerveEdgeEquiv _ _ ce) =
      coherentIntervalPathIso.hom ≫ G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom (by
        rw [← (coherentNerveEdge_source f).symm.trans ce.property.1,
          ← (coherentNerveEdge_target f).symm.trans ce.property.2]; rfl) := by
    rw [coherentNerveEdgeEquiv_apply, Equiv.symm_apply_apply]
    rfl
  rw [hv]
  have hedge := mixedCoherentNerveIso_inv_edgePoint D σ
  refine (precomposeVertex_cast
    ((coherentNerveEdge_source f).symm.trans ce.property.1)
    ((coherentNerveEdge_target f).symm.trans ce.property.2) rfl
    (coherentIntervalPathIso.hom ≫ G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) _ (Category.assoc _ _ _)).symm.trans ?_
  refine (iff_of_eq (congrArg (fun w ↦ simplicialGeometricWeakEquivalences
    (precomposeVertex (B := B) w (coherentNerveVertexEquiv B (ι.app (op ⦋0⦌) x)))) hedge)).trans ?_
  refine (iff_of_eq (congrArg (fun g ↦ simplicialGeometricWeakEquivalences g)
    (precomposeVertex_lift D (a := G.obj ⟨⟨0⟩⟩) (b := G.obj ⟨⟨1⟩⟩)
      (c := coherentNerveVertexEquiv B (ι.app (op ⦋0⦌) x)) _))).trans ?_
  refine (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).trans ?_
  unfold eHomWhiskerRight edgePresheafMap
  rw [Equiv.apply_symm_apply]
  have hz := mixedCoherentNerveIso_inv_vertex D x
  have key : ∀ {a b z z' : D} (_ : z = z') (w : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)),
      simplicialGeometricWeakEquivalences ((λ_ _).inv ≫ w ▷ _ ≫ eComp SSet.{u} a b z) ↔
        simplicialGeometricWeakEquivalences ((λ_ _).inv ≫ w ▷ _ ≫ eComp SSet.{u} a b z') := by
    intro _ _ _ _ h _; subst h; rfl
  exact key hz _

/-- **`hfib` for `N(A°)`.** A vertex of the bifibrant nerve is fibrant in the local model
structure exactly when it is local for the local-equivalence edges. -/
theorem isFibrant_local_iff_isLocal_nerve (J : GrothendieckTopology C)
    (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (x : (bifibrantNerve I) _⦋0⦌) :
    (letI := M; IsFibrant (vertexPresheaf I x)) ↔ IsLocal (localEquivalenceEdges J I) x :=
  isFibrant_local_iff_isLocal J M I hMcof hMw hIcof hIw
    (nerveMappingComparison I hIcof hIw) x

/-- **HTT Proposition 6.5.2.14 for `N(A°)`, with `hfib` discharged.** The statement of
`exists_categoricalEquivalence_hypercompletion_localModel` without the input `hfib`. -/
theorem exists_categoricalEquivalence_hypercompletion_localModel_nerve
    (J : GrothendieckTopology C) (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    [(bifibrantNerve I).Quasicategory]
    (θ : bifibrantNerve I ⟶ presheaves (nerve C)) (hθ : SSet.categoricalEquivalences θ)
    (hsieve : ∀ t ∈ coveringSubobjectMaps (nerveTopology J),
      ∃ s ∈ localEquivalenceEdges J I, Nonempty (arrowOf (s ≫ θ) ≅ arrowOf t))
    (hrestrict : ∀ x : (bifibrantNerve I) _⦋0⦌,
      θ.app (op ⦋0⦌) x ∈ (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) →
      (∀ s ∈ localEquivalenceEdges J I,
        Subcomplex.range (s ≫ θ) ≤ sheavesOnSite (nerveTopology J) →
          IsEquivalenceEdge (representedEdge x s)) → IsLocal (localEquivalenceEdges J I) x)
    (hconn : ∀ (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I)
      (g : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOnSite (nerveTopology J) : SSet.{u + 1})),
      g ≫ (sheavesOnSite (nerveTopology J)).ι = s ≫ θ →
        (s ∈ localEquivalenceEdges J I ↔ g ∈ infinityConnectiveEdges _)) :
    ∃ F : bifibrantNerve M ⟶
        (hypercompletion (sheavesOnSite (nerveTopology J) : SSet.{u + 1}) : SSet.{u + 1}),
      F ≫ (hypercompletion _).ι ≫ (sheavesOnSite (nerveTopology J)).ι =
          bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫ θ ∧
        SSet.categoricalEquivalences F :=
  exists_categoricalEquivalence_hypercompletion_localModel_of_mapping J M I hMcof hMw hIcof hIw θ hθ
    (nerveMappingComparison I hIcof hIw) hsieve hrestrict hconn

end

end LocalModelStructure

end HigherToposTheory
