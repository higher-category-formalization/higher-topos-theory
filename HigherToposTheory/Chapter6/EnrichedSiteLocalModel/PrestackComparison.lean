module

public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
public import HigherToposTheory.Chapter1.EnrichedPresheafEmbedding
public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedYonedaEmbedding
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
public import HigherToposTheory.Chapter4.StrictEnrichedSupportedChunkCover
public import HigherToposTheory.Chapter5.PresheafDiagramComparison
public import HigherToposTheory.Chapter6.EnrichedSiteLocalModel
public import HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction
public import HigherToposTheory.Chapter6.YonedaPointClasses

import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter5.PresheafDiagramComparison
import all HigherToposTheory.Chapter5.ProjectivePresheafSimplicialModel
import all HigherToposTheory.Chapter6.YonedaPointClasses

/-!
# Unrestricted enriched prestack comparison `Θ` and canonical Yoneda comparison (Toward HTT 6.5.2.15)

Toward [HTT Remark 6.5.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=689)
(IAS April 9, 2017, printed p. 671 / PDF p. 689), this module constructs the unrestricted enriched
prestack comparison equivalence `Θ : N(SPr(T)°) ≃ P(N(T))` for any locally Kan small simplicial
category `T`, establishes exact literal evaluation formulas for `Θ` on objects, transformation
components, and degree-zero actions, and proves that the canonical enriched Yoneda comparison
`y(t) ⟶ Θ(h_t)` is an equivalence in `P(N(T))` naturally in degree-zero morphisms of `T`.

## Attribution

The mathematical route and proof architecture follow `@Yonoha`'s Step 1 route comment on Hub `#4085`:
- `@Yonoha`, [Hub `#4085#issuecomment-8164007239`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8164007239)
  (using `NativeCoherentOpposite.stdOppositeIso` / `stdOpposite_natural` via
  `simplicialNerveOppositeIso`, `coherentNerveCounit_isGeometricEquivalence`,
  `StrictSimplicialDiagrams.projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient`,
  `PresheafModels.bifibrantNerveSpacesIso`, `PresheafModels.presheafModelNerveIso`,
  `EnrichedModel.EnrichedYoneda`, and `presheaves.yonedaClassEquiv`).

## Scope

This module proves:
1. **Opposite coherent nerve isomorphism `ν` and realization augmentation `φ`**:
   `nerveOppositeIso T : (simplicialNerveFunctor.obj T).op ≅ simplicialNerveFunctor.obj (NativeCoherentOpposite.O T)`
   (reusing `simplicialNerveOppositeIso`) and
   `oppositeRealizationAugmentation T = C[ν] ≫ counit_{O T}`, whose adjoint under
   `coherentRealizationAdjunction` is literally `ν.hom` and which is a geometric / Bergner
   equivalence whenever `T` is locally Kan (`oppositeRealizationAugmentation_isGeometricEquivalence`,
   `oppositeRealizationAugmentation_bergnerWeakEquivalence`).
2. **Unrestricted enriched prestack comparison `Θ`**:
   - For any projective model `M` on strict enriched diagrams `O T ⟶ SSet`,
     `strictPrestackComparison T M` is a categorical equivalence into `presheaves (N(T))`
     (`strictPrestackComparison_isCategoricalEquivalence`), with literal uncurried evaluation along
     `ν` (`uncurry_strictPrestackComparison`).
   - On `SimplicialPresheafDiagram T`, `prestackComparison T` (obtained via
     `PresheafModels.presheafModelNerveIso T`) is likewise a categorical equivalence into
     `presheaves (N(T))` (`prestackComparison_isCategoricalEquivalence`).
3. **Literal evaluation formulas for `Θ`**:
   - Values on vertices (`kanValue_strictPrestackComparison_obj`,
     `kanValue_strictPrestackComparison_vertex`, `kanValue_prestackComparison_vertex`),
   - Transformation components (`kanValueMap_strictPrestackComparison_hom`,
     `kanValueMap_prestackComparison_hom`),
   - Degree-zero restriction actions (`kanRestriction_strictPrestackComparison_hom`,
     `kanRestriction_prestackComparison_hom`).
4. **Enriched Yoneda and canonical `y(t) ⟶ Θ(h_t)` equivalence**:
   - All-degree enriched Yoneda isomorphism `strictRepresentableHomIso T t F` for arbitrary strict
     diagrams `F`,
   - Projective bifibrancy of representables when `T` is locally Kan,
   - Canonical unique homotopy class `yonedaToStrictPrestackHom` / `yonedaToPrestackHom` sending
     `yonedaPoint` to `π₀.mk (id_t)`, proved to be an isomorphism in `Ho(P(N(T)))`
     (`isIso_yonedaToStrictPrestackHom`, `isIso_yonedaToPrestackHom`), represented by an
     equivalence edge (`isEquivalenceEdge_yonedaToStrictPrestackEdge`,
     `isEquivalenceEdge_yonedaToPrestackEdge`), and natural in degree-zero morphisms of `T`
     (`yonedaToStrictPrestackHom_naturality`, `yonedaToPrestackHom_naturality`).

**Companion modules completing HTT Remark 6.5.2.15:**
- Identifying `enrichedLocalWeakEquivalences` with arrows inverted by hypercomplete sheafification
  of `Θ` is proved in `LocalClassIdentification`, identifying local bifibrant objects with
  `W`-local objects in the nerve is proved in `LocalFibrantLocality`, transfer to arbitrary
  (non-locally-Kan) simplicial categories `T` is proved in `ArbitraryBaseTransfer`, and the
  unconditional Remark `6.5.2.15` equivalence is assembled in `HypercompletionEquivalence`.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open HigherToposTheory.StrictSimplicialDiagrams
  HigherToposTheory.JoyalBergner HigherToposTheory.PresheafModels
  HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedModel.EnrichedYoneda
  HigherToposTheory.EnrichedPresheafEmbedding HigherToposTheory.LocalModelStructure
  HigherToposTheory.SiteSheaves
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.EnrichedSiteLocalModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

local notation "OpCat" => NativeCoherentOpposite.O

/-! ### Helper for `spacesHom` on `1`-simplices of `spaces` (standard `SSet` enrichment) -/

section SpacesEdgeHelper

private theorem spacesHom_edge_curry (s' : spaces.{u} _⦋1⦌) :
    curry ((ρ_ (spaces.vertexEquiv (spaces.{u}.δ 1 s')).obj).hom ≫
        (spacesHom (Edge.mk' s')).hom) =
      eHomEquiv SSet.{u} thickenedIntervalPath ≫ s'.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ := by
  have h1 : (spacesHom (Edge.mk' s')).hom = (simplicialNerveEdgeHom s').hom := by
    simp [spacesHom]
  have h2 : eHomEquiv SSet.{u} (C := KanCat.{u}) (simplicialNerveEdgeHom s') =
      eHomEquiv SSet.{u} thickenedIntervalPath ≫ s'.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :=
    eHomEquiv_thickeningFunctorHom s' thickenedIntervalPath
  have h3 : ∀ {X Y : SSet.{u}} (f : X ⟶ Y),
      curry ((ρ_ X).hom ≫ f) = eHomEquiv SSet.{u} (C := SSet.{u}) f := by
    intro X Y f
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro _
    apply Functor.HomObj.ext; funext k g; apply ConcreteCategory.hom_ext; intro x
    rfl
  rw [h3, h1]
  exact h2

private theorem bifibrantNerveSpacesIso_hom_edge_aux
    (s : (enrichedNerve KanQuillenBifibrant.{u}) _⦋1⦌) :
    curry ((ρ_ (spaces.vertexEquiv (spaces.{u}.δ 1
        (bifibrantNerveSpacesIso.hom.app (op ⦋1⦌) s))).obj).hom ≫
        (spacesHom (Edge.mk' (bifibrantNerveSpacesIso.hom.app (op ⦋1⦌) s))).hom) =
      eHomEquiv SSet.{u} thickenedIntervalPath ≫ s.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :=
  spacesHom_edge_curry (bifibrantNerveSpacesIso.hom.app (op ⦋1⦌) s)

end SpacesEdgeHelper

open scoped SimplicialSelfEnrichment

/-! ### Section 1: Opposite coherent nerve isomorphism `ν` and realization augmentation `φ` -/

section OppositeAugmentation

variable (T : SmallSimplicialCategory.{u})

/-- The canonical simplicial isomorphism `ν : N(T)ᵒᵖ ≅ N(Tᵒᵖ)` reversing labeled path subsets
via `NativeCoherentOpposite.stdOppositeIso` and `stdOpposite_natural`, reusing
`simplicialNerveOppositeIso`. -/
@[expose] def nerveOppositeIso :
    (simplicialNerveFunctor.obj T).op ≅ simplicialNerveFunctor.obj (OpCat T) :=
  simplicialNerveOppositeIso (ForgetEnrichment SSet.{u} T)

/-- The vertex of `N(T)` corresponding to an object `t : T`. -/
abbrev nerveVertex (t : T) : (simplicialNerveFunctor.obj T) _⦋0⦌ :=
  simplicialNerveVertex (C := ForgetEnrichment SSet.{u} T) (ForgetEnrichment.of SSet.{u} t)

/-- `nerveVertex T t` agrees with `(coherentNerveVertexEquiv T).symm t`. -/
theorem nerveVertex_eq_coherentNerveVertexEquiv_symm (t : T) :
    nerveVertex T t = (coherentNerveVertexEquiv T).symm t := by
  apply (coherentNerveVertexEquiv T).injective
  rw [Equiv.apply_symm_apply]
  exact coherentNerveVertexEquiv_eval (nerveVertex T t)

/-- The edge of `N(T)` corresponding to a degree-zero morphism `g : (x ⟶[SSet.{u}] y) _⦋0⦌`. -/
@[expose] def nerveEdgeOfVertexHom {x y : T} (g : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    (simplicialNerveFunctor.obj T).Edge (nerveVertex T x) (nerveVertex T y) :=
  simplicialNerveEdge (C := ForgetEnrichment SSet.{u} T)
    (X := ForgetEnrichment.of SSet.{u} x) (Y := ForgetEnrichment.of SSet.{u} y)
    (ForgetEnrichment.homOf SSet.{u} ((SSet.unitHomEquiv _).symm g))

/-- The underlying `0`-simplex of `nerveEdgeOfVertexHom T g` is literally `g`. -/
theorem nerveEdgeOfVertexHom_hom {x y : T} (g : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    (ForgetEnrichment.homTo SSet.{u}
      (simplicialNerveEdgeHom (C := ForgetEnrichment SSet.{u} T)
        (nerveEdgeOfVertexHom T g).edge)).app (op ⦋0⦌) PUnit.unit = g := by
  have h := simplicialNerveEdgeHom_ordinaryToSimplicialNerve
    (C := ForgetEnrichment SSet.{u} T)
    (ForgetEnrichment.homOf SSet.{u} ((SSet.unitHomEquiv (x ⟶[SSet.{u}] y)).symm g))
  change (ForgetEnrichment.homTo SSet.{u}
    (simplicialNerveEdgeHom (C := ForgetEnrichment SSet.{u} T)
      ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} T)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ _)))).app (op ⦋0⦌) PUnit.unit = g
  rw [h]
  exact (SSet.unitHomEquiv (x ⟶[SSet.{u}] y)).apply_symm_apply g

/-- On `0`-simplices, `nerveOppositeIso T` sends the opposite of `nerveVertex T t` to
`nerveVertex (OpCat T) (op t)`. -/
theorem nerveOppositeIso_hom_vertex (t : T) :
    (nerveOppositeIso T).hom.app (op ⦋0⦌) (opObjEquiv.symm (nerveVertex T t)) =
      nerveVertex (OpCat T) (op t) := by
  apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} (OpCat T))).injective
  rfl

/-- On the opposite of `nerveEdgeOfVertexHom T g`, `nerveOppositeIso T` evaluates on the
unique non-degenerate path of `SimplicialThickening (ULift (Fin 2))` to `g` as a morphism
`op y ⟶[SSet.{u}] op x` in `OpCat T`. -/
private theorem nerveOppositeIso_hom_opEdge_map {x y : T} (g : (x ⟶[SSet.{u}] y) _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (p : (SimplicialThickening.mk (ULift.up (0 : Fin 2)) ⟶[SSet.{u}]
      SimplicialThickening.mk (ULift.up (1 : Fin 2))).obj n) :
    (((nerveOppositeIso T).hom.app (op ⦋1⦌) (opEdge (nerveEdgeOfVertexHom T g)).edge).map
        ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n p =
      (x ⟶[SSet.{u}] y).map (SimplexCategory.isTerminalZero.op.to n) g := by
  have hpath : ((NativeCoherentOpposite.revForward ⦋1⦌).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n p =
      (eHomEquiv SSet.{u} (C := SimplicialThickening (ULift.{u} (Fin 2)))
        thickenedIntervalPath).app n PUnit.unit := by
    apply nerve.ext_of_isThin (C := SimplicialThickening.Path (ULift.up (0 : Fin 2)) (ULift.up 1))
    funext i
    apply SimplicialThickening.Path.ext
    ext z
    rcases z with ⟨z⟩
    fin_cases z
    · exact ⟨fun _ ↦ ((eHomEquiv SSet.{u} thickenedIntervalPath).app n PUnit.unit |>.obj i).left,
        fun _ ↦ ((((NativeCoherentOpposite.revForward ⦋1⦌).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n p).obj i).left⟩
    · exact ⟨fun _ ↦ ((eHomEquiv SSet.{u} thickenedIntervalPath).app n PUnit.unit |>.obj i).right,
        fun _ ↦ ((((NativeCoherentOpposite.revForward ⦋1⦌).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n p).obj i).right⟩
  have hLHS : (((nerveOppositeIso T).hom.app (op ⦋1⦌) (opEdge (nerveEdgeOfVertexHom T g)).edge).map
        ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n p =
      ((nerveEdgeOfVertexHom T g).edge.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n
        (((NativeCoherentOpposite.revForward ⦋1⦌).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n p) := rfl
  rw [hLHS, hpath]
  have h1 := eHomEquiv_thickeningFunctorHom (C := ForgetEnrichment SSet.{u} T)
    (nerveEdgeOfVertexHom T g).edge thickenedIntervalPath
  have h2 := congrArg (fun f : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y) ↦ f.app n PUnit.unit) h1
  change (ForgetEnrichment.homTo SSet.{u}
      (simplicialNerveEdgeHom (C := ForgetEnrichment SSet.{u} T) (nerveEdgeOfVertexHom T g).edge)).app n
      PUnit.unit =
    ((nerveEdgeOfVertexHom T g).edge.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n
      ((eHomEquiv SSet.{u} thickenedIntervalPath).app n PUnit.unit) at h2
  rw [← h2]
  have h3 := simplicialNerveEdgeHom_ordinaryToSimplicialNerve
    (C := ForgetEnrichment SSet.{u} T)
    (ForgetEnrichment.homOf SSet.{u} ((SSet.unitHomEquiv (x ⟶[SSet.{u}] y)).symm g))
  change (ForgetEnrichment.homTo SSet.{u}
    (simplicialNerveEdgeHom (C := ForgetEnrichment SSet.{u} T)
      ((ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} T)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ _)))).app n PUnit.unit = _
  rw [h3]
  change ((SSet.unitHomEquiv (x ⟶[SSet.{u}] y)).symm g).app n PUnit.unit = _
  have hnat := ((SSet.unitHomEquiv (x ⟶[SSet.{u}] y)).symm g).naturality_apply
    (SimplexCategory.isTerminalZero.op.to n) PUnit.unit
  have h0 : ((SSet.unitHomEquiv (x ⟶[SSet.{u}] y)).symm g).app (op ⦋0⦌) PUnit.unit = g :=
    (SSet.unitHomEquiv (x ⟶[SSet.{u}] y)).apply_symm_apply g
  rw [h0] at hnat
  exact hnat.symm

/-- The geometric augmentation `φ = C[ν] ≫ counit_{O T} : C[N(T)ᵒᵖ] ⟶ Tᵒᵖ`, i.e., the adjoint
of `nerveOppositeIso T` under `coherentRealizationAdjunction`. -/
@[expose] def oppositeRealizationAugmentation :
    coherentRealization.obj (simplicialNerveFunctor.obj T).op ⟶ OpCat T :=
  coherentRealization.map (nerveOppositeIso T).hom ≫
    coherentRealizationAdjunction.counit.app (OpCat T)

/-- The adjoint of `oppositeRealizationAugmentation T` under `coherentRealizationAdjunction` is
literally `(nerveOppositeIso T).hom`. -/
@[simp]
theorem coherentRealizationAdjunction_homEquiv_oppositeRealizationAugmentation :
    coherentRealizationAdjunction.homEquiv (simplicialNerveFunctor.obj T).op (OpCat T)
      (oppositeRealizationAugmentation T) = (nerveOppositeIso T).hom := by
  change coherentRealizationAdjunction.homEquiv (simplicialNerveFunctor.obj T).op (OpCat T)
      ((coherentRealizationAdjunction.homEquiv (simplicialNerveFunctor.obj T).op (OpCat T)).symm
        (nerveOppositeIso T).hom) = _
  exact Equiv.apply_symm_apply _ _

/-- When `T` is locally Kan, `OpCat T` is locally Kan. -/
instance locallyKan_op [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] (x y : OpCat T) :
    (x ⟶[SSet.{u}] y).KanComplex :=
  hT y.unop x.unop

/-- When `T` is locally Kan, `oppositeRealizationAugmentation T` is a Bergner weak equivalence. -/
theorem oppositeRealizationAugmentation_bergnerWeakEquivalence
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] :
    bergnerWeakEquivalences (oppositeRealizationAugmentation T) := by
  obtain ⟨B, -, -, hW, -⟩ := exists_bergnerModelCategory_quillenEquivalence.{u}
  let := B
  rw [← hW]
  have hν : weakEquivalences SmallSimplicialCategory.{u}
      (coherentRealization.map (nerveOppositeIso T).hom) := by
    let : IsIso (coherentRealization.map (nerveOppositeIso T).hom) :=
      Functor.map_isIso coherentRealization (nerveOppositeIso T).hom
    exact (weakEquivalences _).of_isIso _
  have hc : weakEquivalences SmallSimplicialCategory.{u}
      (coherentRealizationAdjunction.counit.app (OpCat T)) := by
    rw [hW]
    exact (bergnerWeakEquivalences_iff _).2 (coherentNerveCounit_isGeometricEquivalence (OpCat T))
  exact (weakEquivalences _).comp_mem _ _ hν hc

/-- When `T` is locally Kan, `oppositeRealizationAugmentation T = C[ν] ≫ counit_{O T}` is an
equivalence of simplicial categories (HTT Definition 1.1.4.4). -/
theorem oppositeRealizationAugmentation_isGeometricEquivalence
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] :
    SimplicialFunctor.IsGeometricEquivalence (oppositeRealizationAugmentation T) :=
  (bergnerWeakEquivalences_iff _).1 (oppositeRealizationAugmentation_bergnerWeakEquivalence T)

end OppositeAugmentation

/-! ### Section 2: Unrestricted enriched prestack comparison `Θ` -/

section PrestackComparison

variable (T : SmallSimplicialCategory.{u})

/-- The literal restriction along `oppositeRealizationAugmentation T` from the coherent nerve of
projectively bifibrant strict enriched diagrams `O T ⟶ SSet` into
`Fun(N(T)ᵒᵖ, N((SSet)°))`. -/
@[expose] def strictPrestackRestriction
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) :
    letI := M.model
    enrichedNerve (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory ⟶
      functorSimplicialSet (SSet.uliftFunctor.{u + 1, u}.obj (simplicialNerveFunctor.obj T).op)
        (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) :=
  projectiveBifibrantRestriction (OpCat T) simplicialEnrichedTensors.{u}
    simplicialEnrichedCotensors.{u} M (⊤ : ObjectProperty SSet.{u})
    (oppositeRealizationAugmentation T)

/-- For locally Kan `T` and every projective model `M` on strict enriched diagrams `O T ⟶ SSet`,
`strictPrestackRestriction T M` is a categorical equivalence (via corrected HTT 4.2.4.4,
`projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient`). -/
theorem strictPrestackRestriction_isCategoricalEquivalence
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) :
    SimplicialMap.IsCategoricalEquivalence (strictPrestackRestriction T M) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  obtain ⟨B, -, hC, hW, -⟩ := exists_bergnerModelCategory_quillenEquivalence.{u}
  let := B
  exact projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient (OpCat T)
    simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u}
    simplicialEnrichedTensors_isModelCompatible M SSet.modelCategoryQuillen.I
    SSet.modelCategoryQuillen.J kanQuillen_I_rlp kanQuillen_J_rlp hC hW
    (oppositeRealizationAugmentation T) (oppositeRealizationAugmentation_bergnerWeakEquivalence T)

/-- **Unrestricted enriched prestack comparison `Θ` on strict enriched diagrams `O T ⟶ SSet`**:
literal restriction along `oppositeRealizationAugmentation T = C[ν] ≫ counit_{O T}`, followed by
the identification `bifibrantNerveSpacesIso` of `N((SSet)°)` with `spaces`. -/
@[expose] def strictPrestackComparison
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) :
    letI := M.model
    enrichedNerve (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory ⟶
      presheaves (simplicialNerveFunctor.obj T) :=
  strictPrestackRestriction T M ≫ (ihom _).map bifibrantNerveSpacesIso.hom

/-- For locally Kan `T`, `strictPrestackComparison T M` is a categorical equivalence
`N(SPr(T)°) ≃ P(N(T))`. -/
theorem strictPrestackComparison_isCategoricalEquivalence
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) :
    SimplicialMap.IsCategoricalEquivalence (strictPrestackComparison T M) :=
  (strictPrestackRestriction_isCategoricalEquivalence T M).comp
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)

/-- Categorical-equivalence membership form of `strictPrestackComparison_isCategoricalEquivalence`. -/
theorem strictPrestackComparison_categoricalEquivalences
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) :
    categoricalEquivalences (strictPrestackComparison T M) :=
  (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    (strictPrestackComparison_isCategoricalEquivalence T M)

/-- Uncurrying `strictPrestackComparison T M` is literally strict enriched evaluation along
`nerveOppositeIso T`, followed by `bifibrantNerveSpacesIso`. -/
theorem uncurry_strictPrestackComparison
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) :
    letI := M.model
    uncurry (strictPrestackComparison T M) =
      (SSet.uliftFunctor.{u + 1, u}.map (nerveOppositeIso T).hom ▷
        enrichedNerve (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory) ≫
      nerveEvaluation (OpCat T) (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u}))
        (bifibrantObjects (⊤ : ObjectProperty SSet.{u}))
        (fun F X ↦ ⟨trivial, ProjectiveModel.bifibrant_evaluation (OpCat T)
          simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M F.obj
          F.property.2.1 F.property.2.2 X⟩) ≫
      bifibrantNerveSpacesIso.hom := by
  let := M.model
  change uncurry (strictPrestackRestriction T M ≫ (ihom _).map bifibrantNerveSpacesIso.hom) = _
  rw [uncurry_natural_right]
  change uncurry (restriction (OpCat T) (bifibrantDiagrams (OpCat T) ⊤) (bifibrantObjects ⊤) _
      (oppositeRealizationAugmentation T)) ≫ bifibrantNerveSpacesIso.hom = _
  rw [uncurry_restriction,
    coherentRealizationAdjunction_homEquiv_oppositeRealizationAugmentation, Category.assoc]

attribute [local instance] simplicialPresheafEnrichedOrdinaryCategory in
/-- **Unrestricted enriched prestack comparison `Θ` on `SimplicialPresheafDiagram T`**:
`strictPrestackComparison T (strictPresheafModel T)` precomposed with the model-nerve isomorphism
`PresheafModels.presheafModelNerveIso T`. -/
@[expose] def prestackComparison :
    letI := SimplicialPresheafDiagram.projectiveModelCategory T
    simplicialNerveFunctor.obj
        (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram T)) ⟶
      presheaves (simplicialNerveFunctor.obj T) :=
  (PresheafModels.presheafModelNerveIso T).hom ≫
    strictPrestackComparison T (PresheafModels.strictPresheafModel T)

attribute [local instance] simplicialPresheafEnrichedOrdinaryCategory in
/-- For locally Kan `T`, `prestackComparison T` is a categorical equivalence
`N(SPr(T)°) ≃ P(N(T))`. -/
theorem prestackComparison_isCategoricalEquivalence
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] :
    SimplicialMap.IsCategoricalEquivalence (prestackComparison T) :=
  (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
    (strictPrestackComparison_isCategoricalEquivalence T (PresheafModels.strictPresheafModel T))

attribute [local instance] simplicialPresheafEnrichedOrdinaryCategory in
/-- Categorical-equivalence membership form of `prestackComparison_isCategoricalEquivalence`. -/
theorem prestackComparison_categoricalEquivalences
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] :
    categoricalEquivalences (prestackComparison T) :=
  (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    (prestackComparison_isCategoricalEquivalence T)

end PrestackComparison

/-! ### Section 3: Exact literal evaluation formulas for `Θ` -/

section LiteralEvaluation

variable (T : SmallSimplicialCategory.{u})

private theorem uncurry_yonedaEquiv_symm_eq {K X : SSet.{u + 1}} (u : ((ihom K).obj X) _⦋0⦌) :
    uncurry (SSet.yonedaEquiv.symm u : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X) =
      CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u + 1}) ≫
        (functionSpaceVertexEquiv K X).symm u := by
  have h := LocalEquivalences.functionSpaceVertexEquiv_symm_app (𝟙 ((ihom K).obj X)) u
  rw [NatTrans.id_app, types_id_apply, uncurry_id_eq_ev] at h
  rw [h, ← Category.assoc]
  have hfst : CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u + 1}) ≫
      CartesianMonoidalCategory.lift (𝟙 K) (SSet.const u) =
      K ◁ (SSet.yonedaEquiv.symm u : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_snd]
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
          (K ⊗ (Δ[0] : SSet.{u + 1})) ⟶ Δ[0]) = CartesianMonoidalCategory.snd K Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [SSet.comp_const, ← hconst, SSet.const_comp, SSet.yonedaEquiv_symm_zero]
      rfl
  rw [hfst, ← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id]

private theorem evalAtVertex_comp_eq {K X Y : SSet.{u + 1}} (f : Y ⟶ (ihom K).obj X)
    (v : K _⦋0⦌) :
    f ≫ evalAtVertex v X = CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Y) ≫ uncurry f := by
  unfold evalAtVertex LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
  rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem spacesHom_eq_of_edge_eq {x y x' y' : spaces.{u} _⦋0⦌}
    (e : spaces.{u}.Edge x y) (e' : spaces.{u}.Edge x' y') (he : e.edge = e'.edge) :
    (spacesHom e).hom =
      eqToHom (congrArg (fun w ↦ (spaces.vertexEquiv w).obj)
        (e.src_eq.symm.trans (he ▸ e'.src_eq))) ≫
      (spacesHom e').hom ≫
      eqToHom (congrArg (fun w ↦ (spaces.vertexEquiv w).obj)
        (e'.tgt_eq.symm.trans (he.symm ▸ e.tgt_eq))) := by
  obtain rfl : x = x' := e.src_eq.symm.trans (he ▸ e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans (he ▸ e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext he
  simp

private theorem bifibrantNerveSpacesIso_hom_edge
    (s : (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋1⦌) :
    (spacesHom (Edge.mk' (bifibrantNerveSpacesIso.hom.app (op ⦋1⦌) s))).hom =
      kanEdgeMap s := by
  have h1 : ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom s) =
      eHomEquiv SSet.{u} thickenedIntervalPath ≫ s.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :=
    eHomEquiv_thickeningFunctorHom s _
  have h2 := bifibrantNerveSpacesIso_hom_edge_aux s
  have hkan : curry ((ρ_ (ForgetEnrichment.to SSet.{u} (s.obj ⟨⟨0⟩⟩)).obj).hom ≫ kanEdgeMap s) =
      ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom s) :=
    (eHomEquiv SSet.{u} (C := SSet.{u})).apply_symm_apply _
  have hc : curry ((ρ_ _).hom ≫
        (spacesHom (Edge.mk' (bifibrantNerveSpacesIso.hom.app (op ⦋1⦌) s))).hom) =
      curry ((ρ_ _).hom ≫ kanEdgeMap s) :=
    h2.trans (h1.symm.trans hkan.symm)
  have hu := congrArg uncurry hc
  rw [uncurry_curry, uncurry_curry] at hu
  exact (cancel_epi (ρ_ _).hom).1 hu

section StrictEvaluation

variable (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})

/-- Vertex of `enrichedNerve (bifibrantDiagrams (OpCat T) ⊤).FullSubcategory` given by a projectively
bifibrant strict diagram `F`. -/
@[expose] def strictBifibrantVertex
    {F : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hc : letI := M.model; IsCofibrant F) (hf : letI := M.model; IsFibrant F) :
    letI := M.model
    (enrichedNerve (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋0⦌ :=
  letI := M.model
  simplicialNerveVertex
    (C := ForgetEnrichment SSet.{u} (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
    (ForgetEnrichment.of SSet.{u} ⟨F, fun _ ↦ trivial, hc, hf⟩)

/-- Edge of `enrichedNerve (bifibrantDiagrams (OpCat T) ⊤).FullSubcategory` given by a morphism
`a : F ⟶ G` between projectively bifibrant strict diagrams. -/
@[expose] def strictBifibrantEdge
    {F G : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcF : letI := M.model; IsCofibrant F) (hfF : letI := M.model; IsFibrant F)
    (hcG : letI := M.model; IsCofibrant G) (hfG : letI := M.model; IsFibrant G)
    (a : F ⟶ G) :
    letI := M.model
    (enrichedNerve (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory).Edge
      (strictBifibrantVertex T M hcF hfF) (strictBifibrantVertex T M hcG hfG) :=
  letI := M.model
  simplicialNerveEdge
    (C := ForgetEnrichment SSet.{u} (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
    (X := ForgetEnrichment.of SSet.{u} ⟨F, fun _ ↦ trivial, hcF, hfF⟩)
    (Y := ForgetEnrichment.of SSet.{u} ⟨G, fun _ ↦ trivial, hcG, hfG⟩)
    (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) a))

/-- Simplex-level evaluation formula for the presheaf `strictPrestackComparison T M (v)`. -/
theorem vertexEquiv_strictPrestackComparison_app
    (v : letI := M.model
      (enrichedNerve (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋0⦌)
    {m : SimplexCategoryᵒᵖ}
    (τ : (SSet.uliftFunctor.{u + 1, u}.obj (simplicialNerveFunctor.obj T).op).obj m) :
    letI := M.model
    (presheaves.vertexEquiv (simplicialNerveFunctor.obj T)
      ((strictPrestackComparison T M).app (op ⦋0⦌) v)).app m τ =
      bifibrantNerveSpacesIso.hom.app m
        (evaluate (OpCat T) (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u}))
          (bifibrantObjects (⊤ : ObjectProperty SSet.{u}))
          (fun F X ↦ ⟨trivial, ProjectiveModel.bifibrant_evaluation (OpCat T)
            simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M F.obj
            F.property.2.1 F.property.2.2 X⟩)
          ((enrichedNerve (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory).map
            (SimplexCategory.const m.unop ⦋0⦌ 0).op v)
          ((nerveOppositeIso T).hom.app m τ.down)) := by
  let := M.model
  let K := SSet.uliftFunctor.{u + 1, u}.obj (simplicialNerveFunctor.obj T).op
  let u : ((ihom K).obj spaces.{u}) _⦋0⦌ :=
    (strictPrestackComparison T M).app (op ⦋0⦌) v
  have h1 : SSet.yonedaEquiv.symm v ≫ strictPrestackComparison T M =
      (SSet.yonedaEquiv.symm u : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj spaces.{u}) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv u).symm
  have h2 : CartesianMonoidalCategory.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
      uncurry (SSet.yonedaEquiv.symm v ≫ strictPrestackComparison T M) =
      (functionSpaceVertexEquiv K spaces.{u}).symm u := by
    rw [h1, uncurry_yonedaEquiv_symm_eq (K := K) (X := spaces.{u}) u, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, Category.id_comp]
  change ((functionSpaceVertexEquiv K spaces.{u}).symm u).app m τ = _
  rw [← h2]
  change (uncurry (SSet.yonedaEquiv.symm v ≫ strictPrestackComparison T M)).app m
    (τ, (stdSimplex.isTerminalObj₀.from K).app m τ) = _
  rw [uncurry_natural_left, uncurry_strictPrestackComparison]
  rfl

/-- **Literal object value of `Θ`**: for any vertex `v` of `N(SPr(T)°)` and any `x : T`, the
underlying simplicial set of `kanValue (Θ v) (nerveVertex T x)` is literally the value of the
strict diagram `v` at `op x`. -/
theorem kanValue_strictPrestackComparison_obj
    (v : letI := M.model
      (enrichedNerve (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋0⦌)
    (x : T) :
    letI := M.model
    (presheaves.kanValue ((strictPrestackComparison T M).app (op ⦋0⦌) v) (nerveVertex T x)).obj =
      (ForgetEnrichment.to SSet.{u} (v.obj ⟨⟨0⟩⟩)).obj.toEnrichedFunctor.obj (op x) := by
  let := M.model
  let hPQ : ∀ (F : (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
      (X : OpCat T), bifibrantObjects (⊤ : ObjectProperty SSet.{u}) (F.obj.toEnrichedFunctor.obj X) :=
    fun F X ↦ ⟨trivial, ProjectiveModel.bifibrant_evaluation (OpCat T)
      simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M F.obj
      F.property.2.1 F.property.2.2 X⟩
  unfold presheaves.kanValue
  rw [vertexEquiv_strictPrestackComparison_app]
  have hv : (nerveOppositeIso T).hom.app (op ⦋0⦌) (opObjEquiv.symm (nerveVertex T x)) =
      nerveVertex (OpCat T) (op x) := nerveOppositeIso_hom_vertex T x
  change ((evaluate (OpCat T) (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u}))
    (bifibrantObjects (⊤ : ObjectProperty SSet.{u})) hPQ _
    ((nerveOppositeIso T).hom.app (op ⦋0⦌) (opObjEquiv.symm (nerveVertex T x)))).obj ⟨⟨0⟩⟩).obj = _
  rw [hv]
  rfl

/-- Specialization of `kanValue_strictPrestackComparison_obj` to `strictBifibrantVertex`. -/
theorem kanValue_strictPrestackComparison_vertex
    {F : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hc : letI := M.model; IsCofibrant F) (hf : letI := M.model; IsFibrant F) (x : T) :
    letI := M.model
    (presheaves.kanValue
      ((strictPrestackComparison T M).app (op ⦋0⦌) (strictBifibrantVertex T M hc hf))
      (nerveVertex T x)).obj = F.toEnrichedFunctor.obj (op x) :=
  kanValue_strictPrestackComparison_obj T M (strictBifibrantVertex T M hc hf) x

/-- **Literal transformation component of `Θ`**: for any morphism `a : F ⟶ G` between projectively
bifibrant strict diagrams and any `x : T`, evaluating `Θ(strictBifibrantEdge a)` at `x` yields
literally `EnrichedFunctorCategory.component a (op x)`. -/
theorem kanValueMap_strictPrestackComparison_hom
    {F G : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcF : letI := M.model; IsCofibrant F) (hfF : letI := M.model; IsFibrant F)
    (hcG : letI := M.model; IsCofibrant G) (hfG : letI := M.model; IsFibrant G)
    (a : F ⟶ G) (x : T) :
    letI := M.model
    (presheaves.kanValueMap
      ((strictBifibrantEdge T M hcF hfF hcG hfG a).map (strictPrestackComparison T M))
      (nerveVertex T x)).hom =
      eqToHom (kanValue_strictPrestackComparison_vertex T M hcF hfF x) ≫
        EnrichedFunctorCategory.component a (op x) ≫
        eqToHom (kanValue_strictPrestackComparison_vertex T M hcG hfG x).symm := by
  let := M.model
  let e := strictBifibrantEdge T M hcF hfF hcG hfG a
  let θ := strictPrestackComparison T M
  let s : (Δ[1] : SSet.{u + 1}) ⟶ _ := SSet.yonedaEquiv.symm e.edge
  let vx : (SSet.uliftFunctor.{u + 1, u}.obj (simplicialNerveFunctor.obj T).op) _⦋0⦌ :=
    printedYonedaEvaluationVertex (nerveVertex T x)
  let β : (simplicialNerveFunctor.obj (OpCat T)) _⦋1⦌ :=
    (nerveOppositeIso T).hom.app (op ⦋1⦌)
      ((simplicialNerveFunctor.obj T).op.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (opObjEquiv.symm (nerveVertex T x)))
  have hβ : β = (simplicialNerveFunctor.obj (OpCat T)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      (nerveVertex (OpCat T) (op x)) := by
    dsimp only [β]
    rw [← nerveOppositeIso_hom_vertex T x]
    exact (NatTrans.naturality_apply (nerveOppositeIso T).hom
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (opObjEquiv.symm (nerveVertex T x))).symm
  let hPQ : ∀ (F : (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
      (X : OpCat T), bifibrantObjects (⊤ : ObjectProperty SSet.{u}) (F.obj.toEnrichedFunctor.obj X) :=
    fun F X ↦ ⟨trivial, ProjectiveModel.bifibrant_evaluation (OpCat T)
      simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M F.obj
      F.property.2.1 F.property.2.2 X⟩
  let evalSimplex : (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋1⦌ :=
    evaluate (OpCat T) (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u}))
      (bifibrantObjects (⊤ : ObjectProperty SSet.{u})) hPQ e.edge
      ((simplicialNerveFunctor.obj (OpCat T)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (nerveVertex (OpCat T) (op x)))
  have hedge : (presheaves.valueEdge (e.map θ) (nerveVertex T x)).edge =
      bifibrantNerveSpacesIso.hom.app (op ⦋1⦌) evalSimplex := by
    let θ' : enrichedNerve (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory ⟶
        (ihom (SSet.uliftFunctor.{u + 1, u}.obj (simplicialNerveFunctor.obj T).op)).obj spaces.{u} := θ
    have hcomp : SSet.yonedaEquiv ((s ≫ θ') ≫ evalAtVertex vx spaces.{u}) =
        (evalAtVertex vx spaces.{u}).app (op ⦋1⦌) (SSet.yonedaEquiv (s ≫ θ')) :=
      SSet.yonedaEquiv_comp _ _
    have hsy : SSet.yonedaEquiv (s ≫ θ') = (e.map θ).edge := by
      rw [SSet.yonedaEquiv_comp]
      exact congrArg (θ.app (op ⦋1⦌)) (Equiv.apply_symm_apply SSet.yonedaEquiv e.edge)
    rw [hsy] at hcomp
    change (evalAtVertex vx spaces.{u}).app (op ⦋1⦌) (e.map θ).edge = _
    rw [← hcomp, evalAtVertex_comp_eq, uncurry_natural_left]
    change SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const vx) (𝟙 _) ≫ _ ◁ s ≫
        uncurry (strictPrestackComparison T M)) = _
    have hpt : SSet.yonedaEquiv
        ((CartesianMonoidalCategory.lift (SSet.const vx) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
          (SSet.uliftFunctor.{u + 1, u}.obj (simplicialNerveFunctor.obj T).op ◁ s)) ≫
          (SSet.uliftFunctor.{u + 1, u}.map (nerveOppositeIso T).hom ▷
            enrichedNerve (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)) =
        (ULift.up β, e.edge) := by
      apply Prod.ext
      · rfl
      · exact Equiv.apply_symm_apply SSet.yonedaEquiv e.edge
    rw [uncurry_strictPrestackComparison]
    simp only [← Category.assoc]
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hpt]
    exact congrArg (bifibrantNerveSpacesIso.hom.app (op ⦋1⦌))
      (congrArg (evaluate (OpCat T) (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u}))
        (bifibrantObjects (⊤ : ObjectProperty SSet.{u})) hPQ e.edge) hβ)
  have hsh := spacesHom_eq_of_edge_eq (presheaves.valueEdge (e.map θ) (nerveVertex T x))
    (Edge.mk' (bifibrantNerveSpacesIso.hom.app (op ⦋1⦌) evalSimplex)) hedge
  rw [presheaves.kanValueMap, hsh, bifibrantNerveSpacesIso_hom_edge]
  have hkan : kanEdgeMap evalSimplex = EnrichedFunctorCategory.component a (op x) := by
    apply (eHomEquiv SSet.{u} (C := SSet.{u})).injective
    have hk : eHomEquiv SSet.{u} (C := SSet.{u}) (kanEdgeMap evalSimplex) =
        ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom evalSimplex) :=
      Equiv.apply_symm_apply _ _
    rw [hk]
    have h1 : ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom evalSimplex) =
        eHomEquiv SSet.{u} thickenedIntervalPath ≫ evalSimplex.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :=
      eHomEquiv_thickeningFunctorHom evalSimplex _
    have h2 : ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom e.edge) =
        eHomEquiv SSet.{u} thickenedIntervalPath ≫ e.edge.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :=
      eHomEquiv_thickeningFunctorHom e.edge _
    have h3 : ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom e.edge) =
        eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) a := by
      let X₀ : ForgetEnrichment SSet.{u}
          (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory :=
        ForgetEnrichment.of SSet.{u} ⟨F, fun _ ↦ trivial, hcF, hfF⟩
      let Y₀ : ForgetEnrichment SSet.{u}
          (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory :=
        ForgetEnrichment.of SSet.{u} ⟨G, fun _ ↦ trivial, hcG, hfG⟩
      have h := simplicialNerveEdgeHom_ordinaryToSimplicialNerve
        (C := ForgetEnrichment SSet.{u}
          (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
        (ForgetEnrichment.homOf SSet.{u} (X := X₀) (Y := Y₀)
          (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) a))
      exact congrArg (ForgetEnrichment.homTo SSet.{u}) h
    rw [h1]
    ext n y
    let px := (eHomEquiv SSet.{u} thickenedIntervalPath.{u}).app n y
    have hEval := evaluate_map_app (OpCat T) (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u}))
      (bifibrantObjects (⊤ : ObjectProperty SSet.{u})) hPQ e.edge
      ((simplicialNerveFunctor.obj (OpCat T)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (nerveVertex (OpCat T) (op x))) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ n px
    change ((evalSimplex.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n px) = _
    rw [hEval]
    have hβmap : (((simplicialNerveFunctor.obj (OpCat T)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (nerveVertex (OpCat T) (op x))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n px =
        (eId SSet.{u} (op x : OpCat T)).app n PUnit.unit := by
      have hmid := (nerveVertex (OpCat T) (op x)).map_id ⟨⟨0⟩⟩
      have hpt : ((SimplicialThickening.functor
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n px =
          (eId SSet.{u} (C := SimplicialThickening (ULift.{u} (Fin 1))) ⟨⟨0⟩⟩).app n PUnit.unit := by
        apply nerve.ext_of_isThin
          (C := SimplicialThickening.Path (ULift.up (0 : Fin 1)) (ULift.up 0))
        funext i
        apply SimplicialThickening.Path.ext
        ext z
        obtain rfl : z = ULift.up (0 : Fin 1) := ULift.ext (Fin.eq_zero z.down)
        exact ⟨fun _ ↦ ((eId SSet.{u} (C := SimplicialThickening (ULift.{u} (Fin 1))) ⟨⟨0⟩⟩).app n
          PUnit.unit |>.obj i).left, fun _ ↦ (((SimplicialThickening.functor
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n px |>.obj i).left⟩
      exact (congrArg (((nerveVertex (OpCat T) (op x)).map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app n) hpt).trans
        (congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit) hmid)
    have hGid : (G.toEnrichedFunctor.map (op x) (op x)).app n
        ((eId SSet.{u} (op x : OpCat T)).app n PUnit.unit) =
        (eId SSet.{u} (G.toEnrichedFunctor.obj (op x))).app n PUnit.unit :=
      congr($(G.toEnrichedFunctor.map_id (op x)).app n PUnit.unit)
    have hcomp_id : ∀ (A B : SSet.{u}) (f : ((ihom A).obj B).obj n),
        compAt f ((eId SSet.{u} B).app n PUnit.unit) = f :=
      fun A B f ↦ congr($(e_comp_id SSet.{u} A B).app n f)
    erw [hβmap, hGid, hcomp_id]
    have h4 : (e.edge.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n px =
        (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) a).app n y := by
      have h23 := h2.symm.trans h3
      exact congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n y) h23
    rw [h4]
    exact congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n y)
      (EnrichedFunctorCategory.diagram_eHomEquiv_π (V := SSet.{u}) a (op x))
  rw [hkan]

/-- **Literal degree-zero restriction action of `Θ`**: for any projectively bifibrant strict
diagram `F` and any degree-zero morphism `g : (x ⟶[SSet.{u}] y) _⦋0⦌` in `T`, restricting
`Θ(F)` along `nerveEdgeOfVertexHom T g` gives `F`'s enriched action along `g`
(`degreeZeroActionMap T ⟨F.toEnrichedFunctor⟩ g`). -/
theorem kanRestriction_strictPrestackComparison_hom
    {F : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hc : letI := M.model; IsCofibrant F) (hf : letI := M.model; IsFibrant F)
    {x y : T} (g : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    letI := M.model
    (presheaves.kanRestriction
      ((strictPrestackComparison T M).app (op ⦋0⦌) (strictBifibrantVertex T M hc hf))
      (nerveEdgeOfVertexHom T g)).hom =
      eqToHom (kanValue_strictPrestackComparison_vertex T M hc hf y) ≫
        degreeZeroActionMap T (⟨F.toEnrichedFunctor⟩ : SimplicialPresheafDiagram T) g ≫
        eqToHom (kanValue_strictPrestackComparison_vertex T M hc hf x).symm := by
  let := M.model
  let v := strictBifibrantVertex T M hc hf
  let α : (enrichedNerve (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋1⦌ :=
    (enrichedNerve (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory).map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v
  let β : (simplicialNerveFunctor.obj (OpCat T)) _⦋1⦌ :=
    (nerveOppositeIso T).hom.app (op ⦋1⦌) (opEdge (nerveEdgeOfVertexHom T g)).edge
  let hPQ : ∀ (F : (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
      (X : OpCat T), bifibrantObjects (⊤ : ObjectProperty SSet.{u}) (F.obj.toEnrichedFunctor.obj X) :=
    fun F X ↦ ⟨trivial, ProjectiveModel.bifibrant_evaluation (OpCat T)
      simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M F.obj
      F.property.2.1 F.property.2.2 X⟩
  let evalSimplex : (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋1⦌ :=
    evaluate (OpCat T) (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u}))
      (bifibrantObjects (⊤ : ObjectProperty SSet.{u})) hPQ α β
  have hedge : (presheaves.restrictionEdge ((strictPrestackComparison T M).app (op ⦋0⦌) v)
      (nerveEdgeOfVertexHom T g)).edge =
      bifibrantNerveSpacesIso.hom.app (op ⦋1⦌) evalSimplex :=
    vertexEquiv_strictPrestackComparison_app T M v (ULift.up (opEdge (nerveEdgeOfVertexHom T g)).edge)
  have hsh := spacesHom_eq_of_edge_eq
    (presheaves.restrictionEdge ((strictPrestackComparison T M).app (op ⦋0⦌) v)
      (nerveEdgeOfVertexHom T g))
    (Edge.mk' (bifibrantNerveSpacesIso.hom.app (op ⦋1⦌) evalSimplex)) hedge
  rw [presheaves.kanRestriction, hsh, bifibrantNerveSpacesIso_hom_edge]
  have hkan : kanEdgeMap evalSimplex =
      degreeZeroActionMap T (⟨F.toEnrichedFunctor⟩ : SimplicialPresheafDiagram T) g := by
    apply (eHomEquiv SSet.{u} (C := SSet.{u})).injective
    have hk : eHomEquiv SSet.{u} (C := SSet.{u}) (kanEdgeMap evalSimplex) =
        ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom evalSimplex) :=
      Equiv.apply_symm_apply _ _
    rw [hk]
    have h1 : ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom evalSimplex) =
        eHomEquiv SSet.{u} thickenedIntervalPath ≫ evalSimplex.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :=
      eHomEquiv_thickeningFunctorHom evalSimplex _
    rw [h1]
    ext n z
    let px := (eHomEquiv SSet.{u} thickenedIntervalPath.{u}).app n z
    have hEval := evaluate_map_app (OpCat T) (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u}))
      (bifibrantObjects (⊤ : ObjectProperty SSet.{u})) hPQ α β ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ n px
    change ((evalSimplex.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n px) = _
    rw [hEval]
    have hα : (α.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n px =
        (eId SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) F).app n PUnit.unit := by
      have hmid := v.map_id ⟨⟨0⟩⟩
      have hpt : ((SimplicialThickening.functor
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n px =
          (eId SSet.{u} (C := SimplicialThickening (ULift.{u} (Fin 1))) ⟨⟨0⟩⟩).app n PUnit.unit := by
        apply nerve.ext_of_isThin
          (C := SimplicialThickening.Path (ULift.up (0 : Fin 1)) (ULift.up 0))
        funext i
        apply SimplicialThickening.Path.ext
        ext w
        obtain rfl : w = ULift.up (0 : Fin 1) := ULift.ext (Fin.eq_zero w.down)
        exact ⟨fun _ ↦ ((eId SSet.{u} (C := SimplicialThickening (ULift.{u} (Fin 1))) ⟨⟨0⟩⟩).app n
          PUnit.unit |>.obj i).left, fun _ ↦ (((SimplicialThickening.functor
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n px |>.obj i).left⟩
      change (v.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app n
        (((SimplicialThickening.functor
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n px) = _
      rw [hpt]
      exact congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit) hmid
    have hdiag : (diagramEnrichedHomProjection F.toEnrichedFunctor F.toEnrichedFunctor (op y)).app n
        ((eId SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) F).app n PUnit.unit) =
        (eId SSet.{u} (C := SSet.{u}) (F.toEnrichedFunctor.obj (op y))).app n PUnit.unit :=
      congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit) (diagram_eId_π F (op y))
    have hβ : (β.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n px =
        (x ⟶[SSet.{u}] y).map (SimplexCategory.isTerminalZero.op.to n) g :=
      nerveOppositeIso_hom_opEdge_map T g n px
    have hcomp_id : ∀ (A B : SSet.{u}) (b : ((ihom A).obj B).obj n),
        compAt ((eId SSet.{u} (C := SSet.{u}) A).app n PUnit.unit) b = b :=
      fun A B b ↦ congr($(e_id_comp SSet.{u} A B).app n b)
    erw [hα, hdiag, hβ, hcomp_id]
    apply Functor.HomObj.ext
    funext k h
    apply ConcreteCategory.hom_ext
    intro w
    have hnat := ((F.toEnrichedFunctor.map (op y) (op x)).naturality_apply h
      ((x ⟶[SSet.{u}] y).map (SimplexCategory.isTerminalZero.op.to n) g)).symm
    have hterm : (x ⟶[SSet.{u}] y).map h
        ((x ⟶[SSet.{u}] y).map (SimplexCategory.isTerminalZero.op.to n) g) =
        (x ⟶[SSet.{u}] y).map (SimplexCategory.isTerminalZero.op.to k) g := by
      rw [← Functor.map_comp_apply]
      exact congrArg (fun u ↦ (x ⟶[SSet.{u}] y).map u g) (Subsingleton.elim _ _)
    erw [hterm] at hnat
    change (((F.toEnrichedFunctor.map (op y) (op x)).app n
        ((x ⟶[SSet.{u}] y).map (SimplexCategory.isTerminalZero.op.to n) g)).app k h) w =
      ((ihom.ev (F.toEnrichedFunctor.obj (op y))).app (F.toEnrichedFunctor.obj (op x))).app k
        ⟨w, (F.toEnrichedFunctor.map (op y) (op x)).app k
          ((x ⟶[SSet.{u}] y).map (SimplexCategory.isTerminalZero.op.to k) g)⟩
    rw [← hnat]
    change (((F.toEnrichedFunctor.map (op y) (op x)).app n
        ((x ⟶[SSet.{u}] y).map (SimplexCategory.isTerminalZero.op.to n) g)).app k h) w =
      (((F.toEnrichedFunctor.map (op y) (op x)).app n
        ((x ⟶[SSet.{u}] y).map (SimplexCategory.isTerminalZero.op.to n) g)).app k (h ≫ 𝟙 k)) w
    rw [Category.comp_id]
  rw [hkan]

end StrictEvaluation

section PresheafDiagramEvaluation

attribute [local instance] simplicialPresheafEnrichedOrdinaryCategory

local instance presheafBifibrantEnrichmentLocal :
    letI := SimplicialPresheafDiagram.projectiveModelCategory T
    EnrichedCategory SSet.{u} (ULift.{u + 1} (BifibrantObject (SimplicialPresheafDiagram T))) :=
  letI := SimplicialPresheafDiagram.projectiveModelCategory T
  uliftEnrichment (BifibrantObject (SimplicialPresheafDiagram T))

/-- Vertex of `simplicialNerveFunctor.obj (bifibrantSimplicialCategory (SimplicialPresheafDiagram T))`
given by a projectively bifibrant `SimplicialPresheafDiagram T`. -/
@[expose] def presheafBifibrantVertex
    {F : SimplicialPresheafDiagram T}
    (hc : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsCofibrant F)
    (hf : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsFibrant F) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory T
    (simplicialNerveFunctor.obj
      (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram T))) _⦋0⦌ :=
  letI := SimplicialPresheafDiagram.projectiveModelCategory T
  simplicialNerveVertex
    (C := ForgetEnrichment SSet.{u + 1}
      (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram T)))
    (ForgetEnrichment.of SSet.{u + 1} (ULift.up ⟨F, hc, hf⟩))

/-- Edge of `simplicialNerveFunctor.obj (bifibrantSimplicialCategory (SimplicialPresheafDiagram T))`
given by a morphism `a : F ⟶ G` between projectively bifibrant `SimplicialPresheafDiagram T`s. -/
@[expose] def presheafBifibrantEdge
    {F G : SimplicialPresheafDiagram T}
    (hcF : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsCofibrant F)
    (hfF : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsFibrant F)
    (hcG : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsCofibrant G)
    (hfG : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsFibrant G)
    (a : F ⟶ G) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory T
    (simplicialNerveFunctor.obj
      (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram T))).Edge
      (presheafBifibrantVertex T hcF hfF) (presheafBifibrantVertex T hcG hfG) :=
  letI := SimplicialPresheafDiagram.projectiveModelCategory T
  simplicialNerveEdge
    (C := ForgetEnrichment SSet.{u + 1}
      (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram T)))
    (X := ForgetEnrichment.of SSet.{u + 1} (ULift.up ⟨F, hcF, hfF⟩))
    (Y := ForgetEnrichment.of SSet.{u + 1} (ULift.up ⟨G, hcG, hfG⟩))
    (ForgetEnrichment.homOf SSet.{u + 1}
      (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
        SSet.uliftFunctor.{u + 1, u}.map
          (eHomEquiv SSet.{u} (C := SimplicialPresheafDiagram T) a)))

/-- `presheafModelNerveIso T` carries `presheafBifibrantVertex` to `strictBifibrantVertex`. -/
theorem presheafModelNerveIso_hom_vertex
    {F : SimplicialPresheafDiagram T}
    (hc : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsCofibrant F)
    (hf : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsFibrant F) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory T
    letI := (PresheafModels.strictPresheafModel T).model
    (PresheafModels.presheafModelNerveIso T).hom.app (op ⦋0⦌)
      (presheafBifibrantVertex T hc hf) =
      strictBifibrantVertex T (PresheafModels.strictPresheafModel T)
        ((PresheafModels.isCofibrant_strictDiagram_iff T F).1 hc)
        ((PresheafModels.isFibrant_strictDiagram_iff T F).1 hf) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory T
  let := (PresheafModels.strictPresheafModel T).model
  apply (simplicialNerveVertexEquiv _).injective
  have hv := simplicialNerveEnrichmentULiftIso_vertex
    (C := ForgetEnrichment SSet.{u} (ULift.{u + 1} (BifibrantObject (SimplicialPresheafDiagram T))))
    (presheafBifibrantVertex T hc hf)
  have hobj : (simplicialNerveEnrichmentULiftIso.{u, u + 1}
      (ForgetEnrichment SSet.{u} (ULift.{u + 1} (BifibrantObject (SimplicialPresheafDiagram T))))).hom.app
        (op ⦋0⦌) (presheafBifibrantVertex T hc hf) =
      simplicialNerveVertex
        (C := ForgetEnrichment SSet.{u} (ULift.{u + 1} (BifibrantObject (SimplicialPresheafDiagram T))))
        (ForgetEnrichment.of SSet.{u} (ULift.up ⟨F, hc, hf⟩)) := by
    apply (simplicialNerveVertexEquiv _).injective
    rw [hv, coherentNerveVertexEquiv_eval]
    rfl
  change simplicialNerveVertexEquiv _
      ((PresheafModels.presheafBifibrantNerveIso T).hom.app (op ⦋0⦌)
        ((simplicialNerveEnrichmentULiftIso.{u, u + 1} _).hom.app (op ⦋0⦌)
          (presheafBifibrantVertex T hc hf))) = _
  rw [hobj]
  rfl

private theorem presheafModelNerveIso_hom_edge_he0
    {F G : SimplicialPresheafDiagram T}
    (hcF : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsCofibrant F)
    (hfF : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsFibrant F)
    (hcG : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsCofibrant G)
    (hfG : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsFibrant G)
    (a : F ⟶ G) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory T
    let e0 := (simplicialNerveEnrichmentULiftIso.{u, u + 1}
      (ForgetEnrichment SSet.{u} (ULift.{u + 1} (BifibrantObject (SimplicialPresheafDiagram T))))).hom.app
        (op ⦋1⦌) (presheafBifibrantEdge T hcF hfF hcG hfG a).edge
    ∃ (h0 : e0.obj ⟨⟨0⟩⟩ = ForgetEnrichment.of SSet.{u} (ULift.up ⟨F, hcF, hfF⟩))
      (h1 : e0.obj ⟨⟨1⟩⟩ = ForgetEnrichment.of SSet.{u} (ULift.up ⟨G, hcG, hfG⟩)),
      ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom e0) ≫
        eqToHom (by rw [h0, h1]; rfl) =
      eHomEquiv SSet.{u} (C := SimplicialPresheafDiagram T) a := by
  let := SimplicialPresheafDiagram.projectiveModelCategory T
  let e0 := (simplicialNerveEnrichmentULiftIso.{u, u + 1}
    (ForgetEnrichment SSet.{u} (ULift.{u + 1} (BifibrantObject (SimplicialPresheafDiagram T))))).hom.app
      (op ⦋1⦌) (presheafBifibrantEdge T hcF hfF hcG hfG a).edge
  have ht := nerveSimplexEquiv_transport
    (ForgetEnrichment SSet.{u} (ULift.{u + 1} (BifibrantObject (SimplicialPresheafDiagram T))))
    (op ⦋1⦌) (presheafBifibrantEdge T hcF hfF hcG hfG a).edge
  have he0_obj0 : e0.obj ⟨⟨0⟩⟩ = ForgetEnrichment.of SSet.{u} (ULift.up ⟨F, hcF, hfF⟩) :=
    congrArg (fun K ↦ K.obj ⟨⟨0⟩⟩) ht
  have he0_obj1 : e0.obj ⟨⟨1⟩⟩ = ForgetEnrichment.of SSet.{u} (ULift.up ⟨G, hcG, hfG⟩) :=
    congrArg (fun K ↦ K.obj ⟨⟨1⟩⟩) ht
  refine ⟨he0_obj0, he0_obj1, ?_⟩
  have h := eHomEquiv_thickeningFunctorHom e0 thickenedIntervalPath
  have h' := eHomEquiv_thickeningFunctorHom
    (C := ForgetEnrichment SSet.{u + 1}
      (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram T)))
    (presheafBifibrantEdge T hcF hfF hcG hfG a).edge thickenedIntervalPath
  let U₁ : ForgetEnrichment SSet.{u + 1}
      (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram T)) :=
    ForgetEnrichment.of SSet.{u + 1} (ULift.up ⟨F, hcF, hfF⟩)
  let U₂ : ForgetEnrichment SSet.{u + 1}
      (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram T)) :=
    ForgetEnrichment.of SSet.{u + 1} (ULift.up ⟨G, hcG, hfG⟩)
  have horig := simplicialNerveEdgeHom_ordinaryToSimplicialNerve
    (C := ForgetEnrichment SSet.{u + 1}
      (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram T)))
    (ForgetEnrichment.homOf SSet.{u + 1} (X := U₁) (Y := U₂)
      (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
        SSet.uliftFunctor.{u + 1, u}.map
          (eHomEquiv SSet.{u} (C := SimplicialPresheafDiagram T) a)))
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟩
  have ha := congrArg
    (fun φ : 𝟙_ SSet.{u + 1} ⟶ SSet.uliftFunctor.{u + 1, u}.obj (F ⟶[SSet.{u}] G) ↦
      (φ.app d PUnit.unit).down)
    (h'.symm.trans (congrArg (ForgetEnrichment.homTo SSet.{u + 1}) horig))
  have hdom : (e0.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] e0.obj ⟨⟨1⟩⟩) = (F ⟶[SSet.{u}] G) := by
    rw [he0_obj0, he0_obj1]; rfl
  have hmap : ((e0.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom hdom).app d
      ((eHomEquiv SSet.{u} thickenedIntervalPath).app d PUnit.unit)) =
      (((presheafBifibrantEdge T hcF hfF hcG hfG a).edge.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d
        ((eHomEquiv SSet.{u + 1} thickenedIntervalPath).app d PUnit.unit)).down := by
    have hpath_eq : ((uliftOrdinalEnrichedFunctor.{u, u + 1} 1).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d
        (ULift.up ((eHomEquiv SSet.{u} thickenedIntervalPath).app d PUnit.unit)) =
        (eHomEquiv SSet.{u + 1} thickenedIntervalPath).app d PUnit.unit := by
      apply nerve.ext_of_isThin
        (C := SimplicialThickening.Path (ULift.up (0 : Fin 2)) (ULift.up 1))
      funext i
      apply SimplicialThickening.Path.ext
      ext z
      rcases z with ⟨z⟩
      fin_cases z
      · exact ⟨fun _ ↦ ((eHomEquiv SSet.{u + 1} thickenedIntervalPath).app d PUnit.unit |>.obj i).left,
          fun _ ↦ (((uliftOrdinalEnrichedFunctor.{u, u + 1} 1).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d
            (ULift.up ((eHomEquiv SSet.{u} thickenedIntervalPath).app d PUnit.unit)) |>.obj i).left⟩
      · exact ⟨fun _ ↦ ((eHomEquiv SSet.{u + 1} thickenedIntervalPath).app d PUnit.unit |>.obj i).right,
          fun _ ↦ (((uliftOrdinalEnrichedFunctor.{u, u + 1} 1).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d
            (ULift.up ((eHomEquiv SSet.{u} thickenedIntervalPath).app d PUnit.unit)) |>.obj i).right⟩
    have haux : ∀ {inst : EnrichedCategory SSet.{u + 1} (SimplicialThickening (ULift.{u} (Fin 2)))}
        {K₁ K₂ : @EnrichedFunctor SSet.{u + 1} _ _ _ inst
          (ForgetEnrichment SSet.{u + 1}
            (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram T))) _}
        (hK : K₁ = K₂) (x y : SimplicialThickening (ULift.{u} (Fin 2)))
        (p : (@EnrichedCategory.Hom SSet.{u + 1} _ _ _ inst x y).obj d),
        (K₁.map x y).app d p = cast (by rw [hK]) ((K₂.map x y).app d p) := by
      rintro inst _ _ rfl _ _ _; rfl
    have htm := haux ht ⟨⟨0⟩⟩ ⟨⟨1⟩⟩
      (ULift.up.{u + 1} ((eHomEquiv SSet.{u} thickenedIntervalPath).app d PUnit.unit))
    have htm_down : (e0.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d
          ((eHomEquiv SSet.{u} thickenedIntervalPath).app d PUnit.unit) =
        cast (congrArg (fun S : SSet.{u} ↦ S.obj d) hdom.symm)
          (((presheafBifibrantEdge T hcF hfF hcG hfG a).edge.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d
            (((uliftOrdinalEnrichedFunctor.{u, u + 1} 1).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d
              (ULift.up ((eHomEquiv SSet.{u} thickenedIntervalPath).app d PUnit.unit)))).down := by
      have hd := congrArg ULift.down htm
      refine hd.trans ?_
      have hcast : ∀ {α β : Type u} (h : α = β) (x : ULift.{u + 1} β),
          (cast (congrArg (ULift.{u + 1} ·) h.symm) x).down = cast h.symm x.down := by
        rintro α _ rfl x; rfl
      exact hcast (congrArg (fun S : SSet.{u} ↦ S.obj d) hdom) _
    rw [hpath_eq] at htm_down
    have heqHom : ∀ {A B : SSet.{u}} (hAB : A = B) (x : A.obj d),
        (eqToHom hAB).app d x = cast (congrArg (fun S : SSet.{u} ↦ S.obj d) hAB) x := by
      rintro A _ rfl x; rfl
    change (eqToHom hdom).app d
      ((e0.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d ((eHomEquiv SSet.{u} thickenedIntervalPath).app d PUnit.unit)) = _
    rw [heqHom, htm_down, cast_cast, cast_eq]
  have hl := congrArg (fun φ : 𝟙_ SSet.{u} ⟶ (e0.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] e0.obj ⟨⟨1⟩⟩) ↦
      (eqToHom hdom).app d (φ.app d PUnit.unit)) h
  exact hl.trans (hmap.trans ha)

private theorem eHomEquiv_comp_homToDiagram {F G : SimplicialPresheafDiagram T} (a : F ⟶ G) :
    eHomEquiv SSet.{u} (C := SimplicialPresheafDiagram T) a ≫
      PresheafModels.homToDiagram F G =
    eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
      ((simplicialPresheafDiagramEquiv T).functor.map a) := by
  let P : SimplicialPresheaf.ParameterizedTransformation F.presheaf G.presheaf (𝟙_ SSet.{u}) :=
    { app := fun y ↦ (ρ_ (F.presheaf.value y)).hom ≫ SimplicialPresheafDiagram.component a y
      naturality := fun y z ↦ by
        rw [← Category.assoc (F.presheaf.action y z ▷ _), MonoidalCategory.rightUnitor_naturality,
          MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
        have htri : (α_ (y ⟶[SSet.{u}] z) (F.presheaf.value z) (𝟙_ SSet.{u})).inv ≫
            (ρ_ ((y ⟶[SSet.{u}] z) ⊗ F.presheaf.value z)).hom =
            (y ⟶[SSet.{u}] z) ◁ (ρ_ (F.presheaf.value z)).hom := by
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨g, w, ⟨⟩⟩; rfl
        rw [← Category.assoc _ (ρ_ _).hom, htri,
          SimplicialPresheaf.Transformation.action_naturality a y z] }
  have hP : SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv P =
      eHomEquiv SSet.{u} (C := SimplicialPresheafDiagram T) a := by
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    apply SimplicialPresheaf.ParameterizedTransformation.ext; funext y
    apply SSet.hom_ext; intro k; apply ConcreteCategory.hom_ext; rintro ⟨w, j⟩
    rw [SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv_app]
    change (SimplicialPresheafDiagram.component a y).app k w =
      ((((SimplicialPresheafDiagram.enrichedUnitHomEquiv F G a).app m PUnit.unit).app y).app k) ⟨w, j⟩
    rfl
  have hrep : (PresheafModels.mappingEval F G).reparameterize
      (eHomEquiv SSet.{u} (C := SimplicialPresheafDiagram T) a) = P := by
    apply SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv.injective
    rw [SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv_reparameterize, hP]
    have hid : SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv
        (PresheafModels.mappingEval F G) = 𝟙 (F.presheaf.enrichedMapping G.presheaf) :=
      Equiv.apply_symm_apply _ _
    exact (congrArg (eHomEquiv SSet.{u} (C := SimplicialPresheafDiagram T) a ≫ ·) hid).trans
      (Category.comp_id _)
  apply HigherToposTheory.EnrichedFunctorCategory.diagramEnrichedHom_ext
  rintro ⟨x⟩
  rw [Category.assoc, PresheafModels.homToDiagram_π]
  erw [EnrichedFunctorCategory.diagram_eHomEquiv_π (V := SSet.{u})
    ((simplicialPresheafDiagramEquiv T).functor.map a) (op x)]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry]
  have hR : uncurry (eHomEquiv SSet.{u} (C := SSet.{u})
      (EnrichedFunctorCategory.component ((simplicialPresheafDiagramEquiv T).functor.map a) (op x))) =
      (ρ_ (F.presheaf.value x)).hom ≫ SimplicialPresheafDiagram.component a x := by
    rw [simplicialPresheafDiagramEquiv_functor_map_component]
    change uncurry (curry ((ρ_ (F.presheaf.value x)).hom ≫ SimplicialPresheafDiagram.component a x)) = _
    exact uncurry_curry _
  rw [hR]
  exact congrArg (fun Q ↦ Q.app x) hrep

/-- `presheafModelNerveIso T` carries `presheafBifibrantEdge` to `strictBifibrantEdge`. -/
theorem presheafModelNerveIso_hom_edge
    {F G : SimplicialPresheafDiagram T}
    (hcF : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsCofibrant F)
    (hfF : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsFibrant F)
    (hcG : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsCofibrant G)
    (hfG : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsFibrant G)
    (a : F ⟶ G) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory T
    letI := (PresheafModels.strictPresheafModel T).model
    (presheafBifibrantEdge T hcF hfF hcG hfG a).map (PresheafModels.presheafModelNerveIso T).hom =
      (strictBifibrantEdge T (PresheafModels.strictPresheafModel T)
        ((PresheafModels.isCofibrant_strictDiagram_iff T F).1 hcF)
        ((PresheafModels.isFibrant_strictDiagram_iff T F).1 hfF)
        ((PresheafModels.isCofibrant_strictDiagram_iff T G).1 hcG)
        ((PresheafModels.isFibrant_strictDiagram_iff T G).1 hfG)
        ((simplicialPresheafDiagramEquiv T).functor.map a)).ofEq
          (presheafModelNerveIso_hom_vertex T hcF hfF).symm
          (presheafModelNerveIso_hom_vertex T hcG hfG).symm := by
  let := SimplicialPresheafDiagram.projectiveModelCategory T
  let := (PresheafModels.strictPresheafModel T).model
  apply Edge.ext
  have h1 : ∀ (s₁ s₂ : (enrichedNerve (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋1⦌),
      (h0 : s₁.obj ⟨⟨0⟩⟩ = s₂.obj ⟨⟨0⟩⟩) → (h1 : s₁.obj ⟨⟨1⟩⟩ = s₂.obj ⟨⟨1⟩⟩) →
      (ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom s₁) ≫ eqToHom (by rw [h0, h1]) =
        ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom s₂)) → s₁ = s₂ := by
    intro s₁ s₂ h0 h1 hm
    have he1 := ordinaryToSimplicialNerve_simplicialNerveEdgeHom s₁
    have he2 := ordinaryToSimplicialNerve_simplicialNerveEdgeHom s₂
    rw [← he1, ← he2]
    congr 1
    have haux : ∀ {A₁ A₂ B₁ B₂ : ForgetEnrichment SSet.{u}
          (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory}
        (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (hA : A₁ = A₂) (hB : B₁ = B₂),
        ForgetEnrichment.homTo SSet.{u} f₁ ≫ eqToHom (by rw [hA, hB]) =
          ForgetEnrichment.homTo SSet.{u} f₂ →
        ComposableArrows.mk₁ f₁ = ComposableArrows.mk₁ f₂ := by
      rintro A₁ _ B₁ _ f₁ f₂ rfl rfl hf
      simp only [eqToHom_refl, Category.comp_id] at hf
      have hf' : f₁ = f₂ :=
        (ForgetEnrichment.homOf_homTo SSet.{u} f₁).symm.trans
          ((congrArg (ForgetEnrichment.homOf SSet.{u}) hf).trans
            (ForgetEnrichment.homOf_homTo SSet.{u} f₂))
      rw [hf']
    exact haux (simplicialNerveEdgeHom s₁) (simplicialNerveEdgeHom s₂) h0 h1 hm
  let e0 := (simplicialNerveEnrichmentULiftIso.{u, u + 1}
    (ForgetEnrichment SSet.{u} (ULift.{u + 1} (BifibrantObject (SimplicialPresheafDiagram T))))).hom.app
      (op ⦋1⦌) (presheafBifibrantEdge T hcF hfF hcG hfG a).edge
  obtain ⟨he0_obj0, he0_obj1, he0⟩ := presheafModelNerveIso_hom_edge_he0 T hcF hfF hcG hfG a
  refine h1 _ _
    (congrArg (PresheafModels.presheafToStrictBifibrant T).obj he0_obj0)
    (congrArg (PresheafModels.presheafToStrictBifibrant T).obj he0_obj1) ?_
  have hLHS : ForgetEnrichment.homTo SSet.{u}
      (simplicialNerveEdgeHom
        (C := ForgetEnrichment SSet.{u}
          (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
        (e0.comp SSet.{u} (PresheafModels.presheafToStrictBifibrant T))) ≫
      eqToHom (by
        change ((PresheafModels.presheafToStrictBifibrant T).obj (e0.obj ⟨⟨0⟩⟩) ⟶[SSet.{u}]
          (PresheafModels.presheafToStrictBifibrant T).obj (e0.obj ⟨⟨1⟩⟩)) = _
        rw [he0_obj0, he0_obj1]
        rfl) =
      eHomEquiv SSet.{u} (C := SimplicialPresheafDiagram T) a ≫
        PresheafModels.homToDiagram F G := by
    have hcomp : ForgetEnrichment.homTo SSet.{u}
        (simplicialNerveEdgeHom
          (C := ForgetEnrichment SSet.{u}
            (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
          (e0.comp SSet.{u} (PresheafModels.presheafToStrictBifibrant T))) =
        ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom e0) ≫
          (PresheafModels.presheafToStrictBifibrant T).map (e0.obj ⟨⟨0⟩⟩) (e0.obj ⟨⟨1⟩⟩) := by
      have h1' := eHomEquiv_thickeningFunctorHom
        (C := ForgetEnrichment SSet.{u}
          (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
        (e0.comp SSet.{u} (PresheafModels.presheafToStrictBifibrant T)) thickenedIntervalPath
      have h2' := eHomEquiv_thickeningFunctorHom e0 thickenedIntervalPath
      exact h1'.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2'.symm))
    have hnat_map : ∀ (U₀ U₁ : ForgetEnrichment SSet.{u}
          (ULift.{u + 1} (BifibrantObject (SimplicialPresheafDiagram T))))
        (h0 : U₀ = ForgetEnrichment.of SSet.{u} (ULift.up ⟨F, hcF, hfF⟩))
        (h1 : U₁ = ForgetEnrichment.of SSet.{u} (ULift.up ⟨G, hcG, hfG⟩)),
        (PresheafModels.presheafToStrictBifibrant T).map U₀ U₁ ≫
          eqToHom (by rw [h0, h1]; rfl) =
        eqToHom (by rw [h0, h1]; rfl) ≫ PresheafModels.homToDiagram F G := by
      rintro _ _ rfl rfl
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      rfl
    rw [hcomp, Category.assoc, hnat_map _ _ he0_obj0 he0_obj1, ← Category.assoc, he0]
  have hRHS : ForgetEnrichment.homTo SSet.{u}
      (simplicialNerveEdgeHom
        (C := ForgetEnrichment SSet.{u}
          (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
        (strictBifibrantEdge T (PresheafModels.strictPresheafModel T)
          ((PresheafModels.isCofibrant_strictDiagram_iff T F).1 hcF)
          ((PresheafModels.isFibrant_strictDiagram_iff T F).1 hfF)
          ((PresheafModels.isCofibrant_strictDiagram_iff T G).1 hcG)
          ((PresheafModels.isFibrant_strictDiagram_iff T G).1 hfG)
          ((simplicialPresheafDiagramEquiv T).functor.map a)).edge) =
      eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
        ((simplicialPresheafDiagramEquiv T).functor.map a) := by
    let X₀ : ForgetEnrichment SSet.{u}
        (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory :=
      ForgetEnrichment.of SSet.{u}
        ⟨PresheafModels.strictDiagram F, fun _ ↦ trivial,
          (PresheafModels.isCofibrant_strictDiagram_iff T F).1 hcF,
          (PresheafModels.isFibrant_strictDiagram_iff T F).1 hfF⟩
    let Y₀ : ForgetEnrichment SSet.{u}
        (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory :=
      ForgetEnrichment.of SSet.{u}
        ⟨PresheafModels.strictDiagram G, fun _ ↦ trivial,
          (PresheafModels.isCofibrant_strictDiagram_iff T G).1 hcG,
          (PresheafModels.isFibrant_strictDiagram_iff T G).1 hfG⟩
    have h := simplicialNerveEdgeHom_ordinaryToSimplicialNerve
      (C := ForgetEnrichment SSet.{u}
        (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
      (ForgetEnrichment.homOf SSet.{u} (X := X₀) (Y := Y₀)
        (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
          ((simplicialPresheafDiagramEquiv T).functor.map a)))
    exact congrArg (ForgetEnrichment.homTo SSet.{u}) h
  change ForgetEnrichment.homTo SSet.{u}
      (simplicialNerveEdgeHom
        (C := ForgetEnrichment SSet.{u}
          (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
        (e0.comp SSet.{u} (PresheafModels.presheafToStrictBifibrant T))) ≫ _ =
    ForgetEnrichment.homTo SSet.{u}
      (simplicialNerveEdgeHom
        (C := ForgetEnrichment SSet.{u}
          (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
        (strictBifibrantEdge T (PresheafModels.strictPresheafModel T)
          ((PresheafModels.isCofibrant_strictDiagram_iff T F).1 hcF)
          ((PresheafModels.isFibrant_strictDiagram_iff T F).1 hfF)
          ((PresheafModels.isCofibrant_strictDiagram_iff T G).1 hcG)
          ((PresheafModels.isFibrant_strictDiagram_iff T G).1 hfG)
          ((simplicialPresheafDiagramEquiv T).functor.map a)).edge)
  rw [hLHS, hRHS]
  exact eHomEquiv_comp_homToDiagram T a

/-- **Literal object value of `prestackComparison T`**: evaluating `Θ(F)` at `nerveVertex T x`
yields literally `F.presheaf.value x`. -/
theorem kanValue_prestackComparison_vertex
    {F : SimplicialPresheafDiagram T}
    (hc : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsCofibrant F)
    (hf : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsFibrant F) (x : T) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory T
    (presheaves.kanValue
      ((prestackComparison T).app (op ⦋0⦌) (presheafBifibrantVertex T hc hf))
      (nerveVertex T x)).obj = F.presheaf.value x := by
  let := SimplicialPresheafDiagram.projectiveModelCategory T
  change (presheaves.kanValue
    ((strictPrestackComparison T (PresheafModels.strictPresheafModel T)).app (op ⦋0⦌)
      ((PresheafModels.presheafModelNerveIso T).hom.app (op ⦋0⦌)
        (presheafBifibrantVertex T hc hf))) (nerveVertex T x)).obj = _
  rw [presheafModelNerveIso_hom_vertex]
  exact kanValue_strictPrestackComparison_vertex T (PresheafModels.strictPresheafModel T)
    ((PresheafModels.isCofibrant_strictDiagram_iff T F).1 hc)
    ((PresheafModels.isFibrant_strictDiagram_iff T F).1 hf) x

/-- **Literal transformation component of `prestackComparison T`**: evaluating `Θ(a)` at `x` yields
literally `SimplicialPresheafDiagram.component a x`. -/
theorem kanValueMap_prestackComparison_hom
    {F G : SimplicialPresheafDiagram T}
    (hcF : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsCofibrant F)
    (hfF : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsFibrant F)
    (hcG : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsCofibrant G)
    (hfG : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsFibrant G)
    (a : F ⟶ G) (x : T) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory T
    (presheaves.kanValueMap
      ((presheafBifibrantEdge T hcF hfF hcG hfG a).map (prestackComparison T))
      (nerveVertex T x)).hom =
      eqToHom (kanValue_prestackComparison_vertex T hcF hfF x) ≫
        SimplicialPresheafDiagram.component a x ≫
        eqToHom (kanValue_prestackComparison_vertex T hcG hfG x).symm := by
  let := SimplicialPresheafDiagram.projectiveModelCategory T
  have he : ((presheafBifibrantEdge T hcF hfF hcG hfG a).map (prestackComparison T)).edge =
      ((strictBifibrantEdge T (PresheafModels.strictPresheafModel T)
        ((PresheafModels.isCofibrant_strictDiagram_iff T F).1 hcF)
        ((PresheafModels.isFibrant_strictDiagram_iff T F).1 hfF)
        ((PresheafModels.isCofibrant_strictDiagram_iff T G).1 hcG)
        ((PresheafModels.isFibrant_strictDiagram_iff T G).1 hfG)
        ((simplicialPresheafDiagramEquiv T).functor.map a)).map
          (strictPrestackComparison T (PresheafModels.strictPresheafModel T))).edge :=
    congrArg ((strictPrestackComparison T (PresheafModels.strictPresheafModel T)).app (op ⦋1⦌))
      (congrArg Edge.edge (presheafModelNerveIso_hom_edge T hcF hfF hcG hfG a))
  have hsh := spacesHom_eq_of_edge_eq
    (presheaves.valueEdge ((presheafBifibrantEdge T hcF hfF hcG hfG a).map (prestackComparison T))
      (nerveVertex T x))
    (presheaves.valueEdge ((strictBifibrantEdge T (PresheafModels.strictPresheafModel T)
      ((PresheafModels.isCofibrant_strictDiagram_iff T F).1 hcF)
      ((PresheafModels.isFibrant_strictDiagram_iff T F).1 hfF)
      ((PresheafModels.isCofibrant_strictDiagram_iff T G).1 hcG)
      ((PresheafModels.isFibrant_strictDiagram_iff T G).1 hfG)
      ((simplicialPresheafDiagramEquiv T).functor.map a)).map
        (strictPrestackComparison T (PresheafModels.strictPresheafModel T)))
      (nerveVertex T x))
    (congrArg ((evalAtVertex (printedYonedaEvaluationVertex (nerveVertex T x)) spaces.{u}).app
      (op ⦋1⦌)) he)
  rw [presheaves.kanValueMap, hsh]
  change _ ≫ (presheaves.kanValueMap _ (nerveVertex T x)).hom ≫ _ = _
  rw [kanValueMap_strictPrestackComparison_hom,
    simplicialPresheafDiagramEquiv_functor_map_component]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- **Literal degree-zero restriction action of `prestackComparison T`**: restricting `Θ(F)` along
`nerveEdgeOfVertexHom T g` gives `degreeZeroActionMap T F g`. -/
theorem kanRestriction_prestackComparison_hom
    {F : SimplicialPresheafDiagram T}
    (hc : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsCofibrant F)
    (hf : letI := SimplicialPresheafDiagram.projectiveModelCategory T; IsFibrant F)
    {x y : T} (g : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory T
    (presheaves.kanRestriction
      ((prestackComparison T).app (op ⦋0⦌) (presheafBifibrantVertex T hc hf))
      (nerveEdgeOfVertexHom T g)).hom =
      eqToHom (kanValue_prestackComparison_vertex T hc hf y) ≫
        degreeZeroActionMap T F g ≫
        eqToHom (kanValue_prestackComparison_vertex T hc hf x).symm := by
  let := SimplicialPresheafDiagram.projectiveModelCategory T
  have hv : (prestackComparison T).app (op ⦋0⦌) (presheafBifibrantVertex T hc hf) =
      (strictPrestackComparison T (PresheafModels.strictPresheafModel T)).app (op ⦋0⦌)
        (strictBifibrantVertex T (PresheafModels.strictPresheafModel T)
          ((PresheafModels.isCofibrant_strictDiagram_iff T F).1 hc)
          ((PresheafModels.isFibrant_strictDiagram_iff T F).1 hf)) := by
    change (strictPrestackComparison T (PresheafModels.strictPresheafModel T)).app (op ⦋0⦌)
      ((PresheafModels.presheafModelNerveIso T).hom.app (op ⦋0⦌)
        (presheafBifibrantVertex T hc hf)) = _
    rw [presheafModelNerveIso_hom_vertex]
  have hsh := spacesHom_eq_of_edge_eq
    (presheaves.restrictionEdge
      ((prestackComparison T).app (op ⦋0⦌) (presheafBifibrantVertex T hc hf))
      (nerveEdgeOfVertexHom T g))
    (presheaves.restrictionEdge
      ((strictPrestackComparison T (PresheafModels.strictPresheafModel T)).app (op ⦋0⦌)
        (strictBifibrantVertex T (PresheafModels.strictPresheafModel T)
          ((PresheafModels.isCofibrant_strictDiagram_iff T F).1 hc)
          ((PresheafModels.isFibrant_strictDiagram_iff T F).1 hf)))
      (nerveEdgeOfVertexHom T g))
    (congrArg (fun U ↦ (presheaves.restrictionEdge U (nerveEdgeOfVertexHom T g)).edge) hv)
  rw [presheaves.kanRestriction, hsh]
  change _ ≫ (presheaves.kanRestriction _ (nerveEdgeOfVertexHom T g)).hom ≫ _ = _
  rw [kanRestriction_strictPrestackComparison_hom]
  change _ ≫ (_ ≫ degreeZeroActionMap T F g ≫ _) ≫ _ = _
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end PresheafDiagramEvaluation

end LiteralEvaluation

/-! ### Section 4: Enriched Yoneda for arbitrary diagrams and canonical `y(t) ⟶ Θ(h_t)` equivalence -/

section CanonicalYoneda

variable (T : SmallSimplicialCategory.{u})

/-- The representable strict enriched diagram `h_t = Hom_T(-, t) : O T ⟶ SSet`. -/
abbrev strictRepresentable (t : T) :
    EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u} :=
  EnrichedModel.EnrichedYoneda.rep (V := SSet.{u}) (X := OpCat T) (op t)

/-- **All-degree enriched Yoneda isomorphism** `(h_t ⟶[SSet.{u}] F) ≅ F(op t)` in `SSet.{u}` for
an arbitrary strict enriched diagram `F : O T ⟶ SSet`, built from `EnrichedModel.EnrichedYoneda`. -/
@[expose] def strictRepresentableHomIso (t : T)
    (F : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) :
    (strictRepresentable T t ⟶[SSet.{u}] F) ≅ F.toEnrichedFunctor.obj (op t) where
  hom := EnrichedModel.EnrichedYoneda.evalHom (V := SSet.{u}) (X := OpCat T) (x := op t) (G := F)
    (𝟙 (strictRepresentable T t ⟶[SSet.{u}] F))
  inv := (diagramEnrichedHomEquiv (strictRepresentable T t).toEnrichedFunctor
    F.toEnrichedFunctor (F.toEnrichedFunctor.obj (op t))).symm
      (EnrichedModel.EnrichedYoneda.yonedaGraded (V := SSet.{u}) (X := OpCat T) (op t) F
        (𝟙 (F.toEnrichedFunctor.obj (op t))))
  hom_inv_id := EnrichedModel.EnrichedYoneda.evalHom_injective (by
    rw [EnrichedModel.EnrichedYoneda.evalHom_precomp]
    have hinv : EnrichedModel.EnrichedYoneda.evalHom (V := SSet.{u}) (X := OpCat T)
        ((diagramEnrichedHomEquiv (strictRepresentable T t).toEnrichedFunctor
          F.toEnrichedFunctor (F.toEnrichedFunctor.obj (op t))).symm
          (EnrichedModel.EnrichedYoneda.yonedaGraded (V := SSet.{u}) (X := OpCat T) (op t) F
            (𝟙 (F.toEnrichedFunctor.obj (op t))))) = 𝟙 (F.toEnrichedFunctor.obj (op t)) := by
      rw [EnrichedModel.EnrichedYoneda.evalHom, Equiv.apply_symm_apply,
        EnrichedModel.EnrichedYoneda.yonedaEval_yonedaGraded]
    rw [hinv, Category.comp_id])
  inv_hom_id := by
    rw [← EnrichedModel.EnrichedYoneda.evalHom_precomp, Category.comp_id,
      EnrichedModel.EnrichedYoneda.evalHom, Equiv.apply_symm_apply,
      EnrichedModel.EnrichedYoneda.yonedaEval_yonedaGraded]

/-- On a `0`-simplex morphism `a : strictRepresentable T t ⟶ F`, `(strictRepresentableHomIso T t F).hom`
evaluates `component a (op t)` at the enriched identity `eId SSet.{u} t`. -/
theorem strictRepresentableHomIso_hom_app_zero (t : T)
    (F : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
    (a : strictRepresentable T t ⟶ F) :
    (strictRepresentableHomIso T t F).hom.app (op ⦋0⦌)
        ((eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) a).app
          (op ⦋0⦌) PUnit.unit) =
      (EnrichedFunctorCategory.component a (op t)).app (op ⦋0⦌)
        ((eId SSet.{u} t).app (op ⦋0⦌) PUnit.unit) := by
  have h1 := EnrichedModel.EnrichedYoneda.evalHom_precomp (V := SSet.{u}) (X := OpCat T)
    (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) a)
    (𝟙 (strictRepresentable T t ⟶[SSet.{u}] F))
  rw [Category.comp_id] at h1
  have h2 := congrArg (fun φ : 𝟙_ SSet.{u} ⟶ F.toEnrichedFunctor.obj (op t) ↦ φ.app (op ⦋0⦌) PUnit.unit) h1
  change (EnrichedModel.EnrichedYoneda.evalHom
      (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) a)).app (op ⦋0⦌) PUnit.unit =
    (strictRepresentableHomIso T t F).hom.app (op ⦋0⦌)
      ((eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) a).app
        (op ⦋0⦌) PUnit.unit) at h2
  rw [← h2, EnrichedModel.EnrichedYoneda.evalHom_eq,
    EnrichedFunctorCategory.diagram_eHomEquiv_π (V := SSet.{u}) a (op t)]
  change (uncurry (eHomEquiv SSet.{u} (C := SSet.{u})
      (EnrichedFunctorCategory.component a (op t)))).app (op ⦋0⦌)
      ⟨(eId SSet.{u} t).app (op ⦋0⦌) PUnit.unit, PUnit.unit⟩ = _
  have hu : uncurry (eHomEquiv SSet.{u} (C := SSet.{u})
      (EnrichedFunctorCategory.component a (op t))) =
      (ρ_ _).hom ≫ EnrichedFunctorCategory.component a (op t) := by
    change uncurry (curry ((ρ_ _).hom ≫ EnrichedFunctorCategory.component a (op t))) = _
    exact uncurry_curry _
  rw [hu]
  rfl

private theorem projectiveModel_cofibrations_eq
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) :
    letI := M.model
    cofibrations (EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) =
      EnrichedFunctorCategory.projectiveCofibrations := by
  let := M.model
  rw [← trivialFibrations_llp, EnrichedFunctorCategory.projectiveCofibrations]
  congr 1
  ext F G p
  change (fibrations _ p ∧ weakEquivalences _ p) ↔ _
  rw [M.fibrations_eq, M.weakEquivalences_eq]
  rfl

/-- Every representable strict diagram `strictRepresentable T t` is projectively cofibrant in
every `ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}`. -/
theorem strictRepresentable_isCofibrant
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) (t : T) :
    letI := M.model
    IsCofibrant (strictRepresentable T t) := by
  let := M.model
  have : IsCofibrant (𝟙_ SSet.{u}) :=
    (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  exact EnrichedModel.EnrichedYoneda.isCofibrant_rep (V := SSet.{u}) (X := OpCat T)
    (projectiveModel_cofibrations_eq T M) (op t)

/-- When `T` is locally Kan, `strictRepresentable T t` is projectively fibrant in every
`ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}`. -/
theorem strictRepresentable_isFibrant
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) (t : T) :
    letI := M.model
    IsFibrant (strictRepresentable T t) := by
  let := M.model
  exact EnrichedModel.EnrichedYoneda.isFibrant_rep (V := SSet.{u}) (X := OpCat T)
    M.fibrations_eq simplicialEnrichedTensors.{u} (op t) (fun y ↦ (isFibrant_iff _).2 (hT y.unop t))

/-- The vertex of `enrichedNerve (bifibrantDiagrams (OpCat T) ⊤).FullSubcategory` given by
`strictRepresentable T t` when `T` is locally Kan. -/
abbrev strictRepresentableVertex
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) (t : T) :
    letI := M.model
    (enrichedNerve (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋0⦌ :=
  strictBifibrantVertex T M (strictRepresentable_isCofibrant T M t)
    (strictRepresentable_isFibrant T M t)

/-- The image of `strictRepresentable T t` under `strictPrestackComparison T M` as a vertex of
`presheaves (simplicialNerveFunctor.obj T)`. -/
@[expose] def strictPrestackRepresentableImage
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) (t : T) :
    (presheaves (simplicialNerveFunctor.obj T)) _⦋0⦌ :=
  letI := M.model
  (strictPrestackComparison T M).app (op ⦋0⦌) (strictRepresentableVertex T M t)

/-- The canonical enriched identity element `id_t` viewed in
`π₀ (kanValue (Θ(h_t)) (nerveVertex T t))`. -/
@[expose] def strictRepresentableIdentityClass
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) (t : T) :
    π₀ (presheaves.kanValue (strictPrestackRepresentableImage T M t) (nerveVertex T t)).obj :=
  letI := M.model
  mapπ₀ (eqToHom (kanValue_strictPrestackComparison_vertex T M
    (strictRepresentable_isCofibrant T M t) (strictRepresentable_isFibrant T M t) t).symm)
    (π₀.mk ((eId SSet.{u} t).app (op ⦋0⦌) PUnit.unit))

/-- Locally Kan `T` has quasicategorical coherent nerve `N(T)`. -/
instance quasicategory_simplicialNerve_of_locallyKan
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] :
    (simplicialNerveFunctor.obj T).Quasicategory :=
  @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} T) _ _ hT

/-- **Canonical enriched Yoneda comparison morphism `y(t) ⟶ Θ(h_t)`** in
`Ho(P(N(T)))`, defined as the unique homotopy class sending `yonedaPoint (nerveVertex T t)` to
`strictRepresentableIdentityClass T M t`. -/
@[expose] def yonedaToStrictPrestackHom
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) (t : T) :
    HomotopyCategory.mk (X := presheaves (simplicialNerveFunctor.obj T))
        (printedYonedaVertex (nerveVertex T t)) ⟶
      HomotopyCategory.mk (strictPrestackRepresentableImage T M t) :=
  (presheaves.yonedaClassEquiv (nerveVertex T t) (strictPrestackRepresentableImage T M t)).symm
    (strictRepresentableIdentityClass T M t)

/-- `yonedaToStrictPrestackHom T M t` maps `yonedaPoint` to `strictRepresentableIdentityClass T M t`. -/
@[simp]
theorem yonedaClass_yonedaToStrictPrestackHom
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) (t : T) :
    presheaves.yonedaClass (yonedaToStrictPrestackHom T M t) =
      strictRepresentableIdentityClass T M t := by
  rw [← presheaves.yonedaClassEquiv_apply, yonedaToStrictPrestackHom, Equiv.apply_symm_apply]

/-- Uniqueness characterizing `yonedaToStrictPrestackHom T M t`. -/
theorem yonedaToStrictPrestackHom_unique
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) (t : T)
    (η : HomotopyCategory.mk (X := presheaves (simplicialNerveFunctor.obj T))
        (printedYonedaVertex (nerveVertex T t)) ⟶
      HomotopyCategory.mk (strictPrestackRepresentableImage T M t))
    (hη : presheaves.yonedaClass η = strictRepresentableIdentityClass T M t) :
    η = yonedaToStrictPrestackHom T M t :=
  (presheaves.yonedaClassEquiv (nerveVertex T t) _).injective
    (hη.trans (yonedaClass_yonedaToStrictPrestackHom T M t).symm)

private theorem isIso_of_coyoneda_bijective {𝒞 : Type*} [Category* 𝒞] {X Y : 𝒞} (f : X ⟶ Y)
    (hf : ∀ Z : 𝒞, Function.Bijective (fun g : Y ⟶ Z ↦ f ≫ g)) : IsIso f := by
  obtain ⟨g, hg⟩ := (hf X).2 (𝟙 X)
  dsimp only at hg
  refine ⟨⟨g, hg, (hf Y).1 ?_⟩⟩
  dsimp only
  rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]

private theorem yonedaToStrictPrestackHom_comp_bijective
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) (t : T)
    {F : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcF : letI := M.model; IsCofibrant F) (hfF : letI := M.model; IsFibrant F) :
    letI := M.model
    Function.Bijective (fun g :
      HomotopyCategory.mk (strictPrestackRepresentableImage T M t) ⟶
        HomotopyCategory.mk ((strictPrestackComparison T M).app (op ⦋0⦌)
          (strictBifibrantVertex T M hcF hfF)) ↦
      yonedaToStrictPrestackHom T M t ≫ g) := by
  let := M.model
  let θ := strictPrestackComparison T M
  let : (mapHomotopyCategory θ).IsEquivalence :=
    (strictPrestackComparison_isCategoricalEquivalence T M).isEquivalence_mapHomotopyCategory
  let E := ForgetEnrichment SSet.{u}
    (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory
  let X₀ : E := ForgetEnrichment.of SSet.{u}
    ⟨strictRepresentable T t, fun _ ↦ trivial,
      strictRepresentable_isCofibrant T M t, strictRepresentable_isFibrant T M t⟩
  let Y₀ : E := ForgetEnrichment.of SSet.{u} ⟨F, fun _ ↦ trivial, hcF, hfF⟩
  let Φ₁ : (HomotopyCategory.mk (strictRepresentableVertex T M t) ⟶
        HomotopyCategory.mk (strictBifibrantVertex T M hcF hfF)) ≃
      (HomotopyCategory.mk (strictPrestackRepresentableImage T M t) ⟶
        HomotopyCategory.mk (θ.app (op ⦋0⦌) (strictBifibrantVertex T M hcF hfF))) :=
    (Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory θ)).homEquiv
  let Φ₂ := presheaves.yonedaClassEquiv (nerveVertex T t)
    (θ.app (op ⦋0⦌) (strictBifibrantVertex T M hcF hfF))
  let Ψ₁ := (Functor.FullyFaithful.ofFullyFaithful (nerveHomotopyCategoryToComponents E)).homEquiv
    (X := HomotopyCategory.mk (strictRepresentableVertex T M t))
    (Y := HomotopyCategory.mk (strictBifibrantVertex T M hcF hfF))
  let hΨdom : ((nerveHomotopyCategoryToComponents E).obj
      (HomotopyCategory.mk (strictRepresentableVertex T M t)) ⟶
      (nerveHomotopyCategoryToComponents E).obj
      (HomotopyCategory.mk (strictBifibrantVertex T M hcF hfF))) =
      π₀ (strictRepresentable T t ⟶[SSet.{u}] F) := rfl
  let Ψ₂ : π₀ (strictRepresentable T t ⟶[SSet.{u}] F) ≃ π₀ (F.toEnrichedFunctor.obj (op t)) :=
    { toFun := mapπ₀ (strictRepresentableHomIso T t F).hom
      invFun := mapπ₀ (strictRepresentableHomIso T t F).inv
      left_inv := fun q ↦ by
        rw [← mapπ₀_comp_apply, Iso.hom_inv_id, mapπ₀_id_apply]
      right_inv := fun q ↦ by
        rw [← mapπ₀_comp_apply, Iso.inv_hom_id, mapπ₀_id_apply] }
  let Ψ₃ : π₀ (F.toEnrichedFunctor.obj (op t)) ≃
      π₀ (presheaves.kanValue (θ.app (op ⦋0⦌) (strictBifibrantVertex T M hcF hfF))
        (nerveVertex T t)).obj :=
    { toFun := mapπ₀ (eqToHom (kanValue_strictPrestackComparison_vertex T M hcF hfF t).symm)
      invFun := mapπ₀ (eqToHom (kanValue_strictPrestackComparison_vertex T M hcF hfF t))
      left_inv := fun q ↦ by
        rw [← mapπ₀_comp_apply, eqToHom_trans, eqToHom_refl, mapπ₀_id_apply]
      right_inv := fun q ↦ by
        rw [← mapπ₀_comp_apply, eqToHom_trans, eqToHom_refl, mapπ₀_id_apply] }
  have htri : ∀ u, Φ₂ (yonedaToStrictPrestackHom T M t ≫ Φ₁ u) = Ψ₃ (Ψ₂ (cast hΨdom (Ψ₁ u))) := by
    intro u
    obtain ⟨f, rfl⟩ := homMk_simplicialNerveEdge_surjective (C := E) X₀ Y₀ u
    let a : strictRepresentable T t ⟶ F :=
      (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})).symm
        (ForgetEnrichment.homTo SSet.{u} f)
    have hf_eq : f = ForgetEnrichment.homOf SSet.{u} (X := X₀) (Y := Y₀)
        (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) a) := by
      refine (ForgetEnrichment.homOf_homTo SSet.{u} f).symm.trans ?_
      exact congrArg (ForgetEnrichment.homOf SSet.{u}) (Equiv.apply_symm_apply _ _).symm
    rw [hf_eq]
    have hΦ₁ : Φ₁ (homMk (strictBifibrantEdge T M (strictRepresentable_isCofibrant T M t)
        (strictRepresentable_isFibrant T M t) hcF hfF a)) =
        homMk ((strictBifibrantEdge T M (strictRepresentable_isCofibrant T M t)
          (strictRepresentable_isFibrant T M t) hcF hfF a).map θ) :=
      mapHomotopyCategory_map_homMk θ _
    change presheaves.yonedaClass (yonedaToStrictPrestackHom T M t ≫
      Φ₁ (homMk (strictBifibrantEdge T M (strictRepresentable_isCofibrant T M t)
        (strictRepresentable_isFibrant T M t) hcF hfF a))) = _
    rw [hΦ₁, presheaves.yonedaClass_comp, yonedaClass_yonedaToStrictPrestackHom]
    dsimp only [strictPrestackRepresentableImage]
    rw [kanValueMap_strictPrestackComparison_hom, strictRepresentableIdentityClass]
    simp only [← mapπ₀_comp_apply, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hΨ₁ : cast hΨdom (Ψ₁ (homMk (strictBifibrantEdge T M (strictRepresentable_isCofibrant T M t)
        (strictRepresentable_isFibrant T M t) hcF hfF a))) =
        π₀.mk ((eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) a).app
          (op ⦋0⦌) PUnit.unit) :=
      nerveHomotopyCategoryToComponents_map_edge (C := E) _
    erw [hΨ₁]
    change mapπ₀ (EnrichedFunctorCategory.component a (op t) ≫
        eqToHom (kanValue_strictPrestackComparison_vertex T M hcF hfF t).symm)
        (π₀.mk ((eId SSet.{u} t).app (op ⦋0⦌) PUnit.unit)) =
      mapπ₀ (eqToHom (kanValue_strictPrestackComparison_vertex T M hcF hfF t).symm)
        (mapπ₀ (strictRepresentableHomIso T t F).hom
          (π₀.mk ((eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) a).app
            (op ⦋0⦌) PUnit.unit)))
    rw [mapπ₀_comp_apply]
    congr 1
    change π₀.mk ((EnrichedFunctorCategory.component a (op t)).app (op ⦋0⦌)
        ((eId SSet.{u} t).app (op ⦋0⦌) PUnit.unit)) =
      π₀.mk ((strictRepresentableHomIso T t F).hom.app (op ⦋0⦌)
        ((eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) a).app
          (op ⦋0⦌) PUnit.unit))
    rw [strictRepresentableHomIso_hom_app_zero]
  have hbij : Function.Bijective (fun u ↦ Φ₂ (yonedaToStrictPrestackHom T M t ≫ Φ₁ u)) := by
    have heq : (fun u ↦ Φ₂ (yonedaToStrictPrestackHom T M t ≫ Φ₁ u)) =
        Ψ₃ ∘ Ψ₂ ∘ (Equiv.cast hΨdom) ∘ Ψ₁ := funext htri
    rw [heq]
    exact Ψ₃.bijective.comp (Ψ₂.bijective.comp ((Equiv.cast hΨdom).bijective.comp Ψ₁.bijective))
  have hbij1 : Function.Bijective (fun u ↦ yonedaToStrictPrestackHom T M t ≫ Φ₁ u) :=
    (Function.Bijective.of_comp_iff' Φ₂.bijective _).1 hbij
  exact (Function.Bijective.of_comp_iff (fun g ↦ yonedaToStrictPrestackHom T M t ≫ g)
    Φ₁.bijective).1 hbij1

private theorem exists_iso_strictPrestackComparison
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    (Z : (presheaves (simplicialNerveFunctor.obj T)).HomotopyCategory) :
    letI := M.model
    ∃ (F : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
      (hcF : IsCofibrant F) (hfF : IsFibrant F),
      Nonempty (HomotopyCategory.mk ((strictPrestackComparison T M).app (op ⦋0⦌)
        (strictBifibrantVertex T M hcF hfF)) ≅ Z) := by
  let := M.model
  have hEq : (mapHomotopyCategory (strictPrestackComparison T M)).IsEquivalence :=
    (strictPrestackComparison_isCategoricalEquivalence T M).isEquivalence_mapHomotopyCategory
  let := hEq
  have hEss : (mapHomotopyCategory (strictPrestackComparison T M)).EssSurj := inferInstance
  obtain ⟨W, ⟨eZ⟩⟩ := hEss.mem_essImage Z
  let E := ForgetEnrichment SSet.{u}
    (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory
  obtain ⟨X, hX⟩ := (simplicialNerveVertexEquiv E).symm.surjective (HomotopyCategory.objEquiv W)
  rcases hFX : ForgetEnrichment.to SSet.{u} X with ⟨F, htop, hcF, hfF⟩
  have hW : HomotopyCategory.mk (strictBifibrantVertex T M hcF hfF) = W := by
    apply HomotopyCategory.objEquiv.injective
    have hX' : X = ForgetEnrichment.of SSet.{u} ⟨F, fun _ ↦ trivial, hcF, hfF⟩ :=
      (ForgetEnrichment.of_to SSet.{u} X).symm.trans (congrArg (ForgetEnrichment.of SSet.{u}) hFX)
    change (simplicialNerveVertexEquiv E).symm
      (ForgetEnrichment.of SSet.{u} ⟨F, fun _ ↦ trivial, hcF, hfF⟩) = HomotopyCategory.objEquiv W
    rw [← hX', hX]
  exact ⟨F, hcF, hfF,
    ⟨eqToIso (mapHomotopyCategory_obj_mk (strictPrestackComparison T M) _).symm ≪≫
      (mapHomotopyCategory (strictPrestackComparison T M)).mapIso (eqToIso hW) ≪≫ eZ⟩⟩

/-- **The canonical Yoneda comparison `y(t) ⟶ Θ(h_t)` is an isomorphism in `Ho(P(N(T)))`**,
proved via `strictPrestackComparison_isCategoricalEquivalence`, `nerveHomotopyCategoryToComponents`,
and the enriched Yoneda isomorphism `strictRepresentableHomIso`. -/
instance isIso_yonedaToStrictPrestackHom
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) (t : T) :
    IsIso (yonedaToStrictPrestackHom T M t) := by
  apply isIso_of_coyoneda_bijective
  intro Z
  let := M.model
  obtain ⟨F, hcF, hfF, ⟨eW⟩⟩ := exists_iso_strictPrestackComparison T M Z
  have hF := yonedaToStrictPrestackHom_comp_bijective T M t hcF hfF
  have hcomp : (fun g : HomotopyCategory.mk (strictPrestackRepresentableImage T M t) ⟶ Z ↦
        yonedaToStrictPrestackHom T M t ≫ g) =
      (fun h ↦ h ≫ eW.hom) ∘
        (fun g ↦ yonedaToStrictPrestackHom T M t ≫ g) ∘
        (fun g ↦ g ≫ eW.inv) := by
    funext g
    simp only [Function.comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hpost₁ : Function.Bijective
      (fun h : HomotopyCategory.mk (printedYonedaVertex (nerveVertex T t)) ⟶
        HomotopyCategory.mk ((strictPrestackComparison T M).app (op ⦋0⦌)
          (strictBifibrantVertex T M hcF hfF)) ↦ h ≫ eW.hom) :=
    ⟨fun a b hab ↦ by
      have h := congrArg (· ≫ eW.inv) hab
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h,
     fun b ↦ ⟨b ≫ eW.inv, by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩⟩
  have hpost₂ : Function.Bijective
      (fun g : HomotopyCategory.mk (strictPrestackRepresentableImage T M t) ⟶ Z ↦ g ≫ eW.inv) :=
    ⟨fun a b hab ↦ by
      have h := congrArg (· ≫ eW.hom) hab
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h,
     fun b ↦ ⟨b ≫ eW.hom, by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩⟩
  rw [hcomp]
  exact hpost₁.comp (hF.comp hpost₂)

/-- An edge in `presheaves (N(T))` representing the canonical isomorphism
`yonedaToStrictPrestackHom T M t`. -/
@[expose] def yonedaToStrictPrestackEdge
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) (t : T) :
    (presheaves (simplicialNerveFunctor.obj T)).Edge
      (printedYonedaVertex (nerveVertex T t))
      (strictPrestackRepresentableImage T M t) :=
  Classical.choose (exists_edge_of_homotopyCategory_hom (yonedaToStrictPrestackHom T M t))

/-- `yonedaToStrictPrestackEdge T M t` represents `yonedaToStrictPrestackHom T M t` in
`Ho(P(N(T)))`. -/
@[simp]
theorem homMk_yonedaToStrictPrestackEdge
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) (t : T) :
    homMk (yonedaToStrictPrestackEdge T M t) = yonedaToStrictPrestackHom T M t :=
  Classical.choose_spec (exists_edge_of_homotopyCategory_hom (yonedaToStrictPrestackHom T M t))

/-- `yonedaToStrictPrestackEdge T M t` is an equivalence edge in `P(N(T))`. -/
theorem isEquivalenceEdge_yonedaToStrictPrestackEdge
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) (t : T) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm (yonedaToStrictPrestackEdge T M t).edge) :=
  isIso_homMk_of_edge_eq (yonedaToStrictPrestackEdge T M t) _
    (Equiv.apply_symm_apply _ _).symm
    (by rw [homMk_yonedaToStrictPrestackEdge]; infer_instance)

/-- The morphism `strictRepresentable T t' ⟶ strictRepresentable T t` induced by a degree-zero
morphism `g : (t' ⟶[SSet.{u}] t) _⦋0⦌` in `T`. -/
@[expose] def strictRepresentableMapOfVertexHom {t' t : T} (g : (t' ⟶[SSet.{u}] t) _⦋0⦌) :
    strictRepresentable T t' ⟶ strictRepresentable T t :=
  (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})).symm
    ((SSet.unitHomEquiv _).symm g ≫
      EnrichedModel.EnrichedYoneda.yonedaMap (V := SSet.{u}) (X := OpCat T) (op t') (op t))

/-- **Naturality of `yonedaToStrictPrestackHom`** in degree-zero morphisms `g : (t' ⟶[SSet.{u}] t) _⦋0⦌`. -/
theorem yonedaToStrictPrestackHom_naturality
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {t' t : T} (g : (t' ⟶[SSet.{u}] t) _⦋0⦌) :
    letI := M.model
    homMk (SiteSheaves.yonedaEdge (nerveEdgeOfVertexHom T g)) ≫ yonedaToStrictPrestackHom T M t =
      yonedaToStrictPrestackHom T M t' ≫
        homMk ((strictBifibrantEdge T M
          (strictRepresentable_isCofibrant T M t') (strictRepresentable_isFibrant T M t')
          (strictRepresentable_isCofibrant T M t) (strictRepresentable_isFibrant T M t)
          (strictRepresentableMapOfVertexHom T g)).map (strictPrestackComparison T M)) := by
  let := M.model
  apply (presheaves.yonedaClassEquiv (nerveVertex T t') _).injective
  simp only [presheaves.yonedaClassEquiv_apply]
  rw [presheaves.yonedaClass_yonedaEdge_comp, presheaves.yonedaClass_comp,
    yonedaClass_yonedaToStrictPrestackHom, yonedaClass_yonedaToStrictPrestackHom]
  dsimp only [strictPrestackRepresentableImage]
  rw [kanRestriction_strictPrestackComparison_hom, kanValueMap_strictPrestackComparison_hom,
    strictRepresentableIdentityClass, strictRepresentableIdentityClass]
  simp only [← mapπ₀_comp_apply, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [mapπ₀_comp_apply, mapπ₀_comp_apply]
  congr 1
  have hL : (degreeZeroActionMap T (⟨(strictRepresentable T t).toEnrichedFunctor⟩ :
      SimplicialPresheafDiagram T) g).app (op ⦋0⦌) ((eId SSet.{u} t).app (op ⦋0⦌) PUnit.unit) = g := by
    have h0 : SimplexCategory.isTerminalZero.op.to (op ⦋0⦌) = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
    have hact : (degreeZeroActionMap T (⟨(strictRepresentable T t).toEnrichedFunctor⟩ :
        SimplicialPresheafDiagram T) g).app (op ⦋0⦌) ((eId SSet.{u} t).app (op ⦋0⦌) PUnit.unit) =
        (eComp SSet.{u} t' t t).app (op ⦋0⦌)
          ⟨(t' ⟶[SSet.{u}] t).map (SimplexCategory.isTerminalZero.op.to (op ⦋0⦌)) g,
            (eId SSet.{u} t).app (op ⦋0⦌) PUnit.unit⟩ := by
      change (uncurry ((strictRepresentable T t).toEnrichedFunctor.map (op t) (op t'))).app (op ⦋0⦌)
          ⟨(eId SSet.{u} t).app (op ⦋0⦌) PUnit.unit,
            (t' ⟶[SSet.{u}] t).map (SimplexCategory.isTerminalZero.op.to (op ⦋0⦌)) g⟩ = _
      have hu : uncurry ((strictRepresentable T t).toEnrichedFunctor.map (op t) (op t')) =
          eComp SSet.{u} (op t : OpCat T) (op t) (op t') := uncurry_curry _
      rw [hu, eComp_op_eq]
      rfl
    have hmap : (t' ⟶[SSet.{u}] t).map (𝟙 (op ⦋0⦌)) g = g :=
      ConcreteCategory.congr_hom ((t' ⟶[SSet.{u}] t).map_id (op ⦋0⦌)) g
    rw [hact, h0, hmap]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} t' t) (op ⦋0⦌)) g
  have hR : (EnrichedFunctorCategory.component (strictRepresentableMapOfVertexHom T g)
      (op t')).app (op ⦋0⦌) ((eId SSet.{u} t').app (op ⦋0⦌) PUnit.unit) = g := by
    rw [← strictRepresentableHomIso_hom_app_zero]
    have h1 := EnrichedModel.EnrichedYoneda.evalHom_precomp (V := SSet.{u}) (X := OpCat T)
      ((SSet.unitHomEquiv (t' ⟶[SSet.{u}] t)).symm g)
      (EnrichedModel.EnrichedYoneda.yonedaMap (V := SSet.{u}) (X := OpCat T) (op t') (op t))
    rw [EnrichedModel.EnrichedYoneda.evalHom_yonedaMap] at h1
    erw [Category.comp_id] at h1
    have h2 : (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
        (strictRepresentableMapOfVertexHom T g)) =
        (SSet.unitHomEquiv (t' ⟶[SSet.{u}] t)).symm g ≫
          EnrichedModel.EnrichedYoneda.yonedaMap (V := SSet.{u}) (X := OpCat T) (op t') (op t) :=
      Equiv.apply_symm_apply _ _
    have h3 := EnrichedModel.EnrichedYoneda.evalHom_precomp (V := SSet.{u}) (X := OpCat T)
      (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
        (strictRepresentableMapOfVertexHom T g))
      (𝟙 (strictRepresentable T t' ⟶[SSet.{u}] strictRepresentable T t))
    rw [Category.comp_id] at h3
    have h3' : (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
          (strictRepresentableMapOfVertexHom T g)) ≫
        (strictRepresentableHomIso T t' (strictRepresentable T t)).hom =
        (SSet.unitHomEquiv (t' ⟶[SSet.{u}] t)).symm g :=
      h3.symm.trans (by rw [h2, h1])
    have h4 := congrArg (fun φ : 𝟙_ SSet.{u} ⟶ (t' ⟶[SSet.{u}] t) ↦ φ.app (op ⦋0⦌) PUnit.unit) h3'
    exact h4.trans ((SSet.unitHomEquiv (t' ⟶[SSet.{u}] t)).apply_symm_apply g)
  exact congrArg π₀.mk (hL.trans hR.symm)

/-! ### Canonical Yoneda comparison for `prestackComparison T` (`SimplicialPresheafDiagram T`) -/

section PresheafDiagramYoneda

attribute [local instance] simplicialPresheafEnrichedOrdinaryCategory

/-- In the projective model on `SimplicialPresheafDiagram T`, every representable diagram
`representableDiagram T t` is cofibrant. -/
theorem presheafRepresentable_isCofibrant (t : T) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory T
    IsCofibrant (representableDiagram T t) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory T
  exact isCofibrant_representableDiagram_of_projectiveModel T
    (projectiveModelCategory_cofibrations T) t

/-- When `T` is locally Kan, `representableDiagram T t` is projectively fibrant in
`SimplicialPresheafDiagram T`. -/
theorem presheafRepresentable_isFibrant
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] (t : T) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory T
    IsFibrant (representableDiagram T t) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory T
  exact (isFibrant_representableDiagram_iff_of_projectiveModel T
    (projectiveModelCategory_fibrations T) t).2 (fun x ↦ hT x t)

/-- The vertex of `simplicialNerveFunctor.obj (bifibrantSimplicialCategory (SimplicialPresheafDiagram T))`
given by `representableDiagram T t` when `T` is locally Kan. -/
abbrev presheafRepresentableVertex
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] (t : T) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory T
    (simplicialNerveFunctor.obj
      (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} (SimplicialPresheafDiagram T))) _⦋0⦌ :=
  presheafBifibrantVertex T (presheafRepresentable_isCofibrant T t)
    (presheafRepresentable_isFibrant T t)

/-- The image of `representableDiagram T t` under `prestackComparison T` as a vertex of
`presheaves (simplicialNerveFunctor.obj T)`. -/
@[expose] def prestackRepresentableImage
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] (t : T) :
    (presheaves (simplicialNerveFunctor.obj T)) _⦋0⦌ :=
  letI := SimplicialPresheafDiagram.projectiveModelCategory T
  (prestackComparison T).app (op ⦋0⦌) (presheafRepresentableVertex T t)

/-- The canonical enriched identity element `id_t` viewed in
`π₀ (kanValue (prestackComparison T (h_t)) (nerveVertex T t))`. -/
@[expose] def presheafRepresentableIdentityClass
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] (t : T) :
    π₀ (presheaves.kanValue (prestackRepresentableImage T t) (nerveVertex T t)).obj :=
  letI := SimplicialPresheafDiagram.projectiveModelCategory T
  mapπ₀ (eqToHom (kanValue_prestackComparison_vertex T
    (presheafRepresentable_isCofibrant T t) (presheafRepresentable_isFibrant T t) t).symm)
    (π₀.mk ((eId SSet.{u} t).app (op ⦋0⦌) PUnit.unit))

/-- **Canonical enriched Yoneda comparison morphism `y(t) ⟶ Θ(h_t)`** for `prestackComparison T`
on `SimplicialPresheafDiagram T`. -/
@[expose] def yonedaToPrestackHom
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] (t : T) :
    HomotopyCategory.mk (X := presheaves (simplicialNerveFunctor.obj T))
        (printedYonedaVertex (nerveVertex T t)) ⟶
      HomotopyCategory.mk (prestackRepresentableImage T t) :=
  (presheaves.yonedaClassEquiv (nerveVertex T t) (prestackRepresentableImage T t)).symm
    (presheafRepresentableIdentityClass T t)

@[simp]
theorem yonedaClass_yonedaToPrestackHom
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] (t : T) :
    presheaves.yonedaClass (yonedaToPrestackHom T t) =
      presheafRepresentableIdentityClass T t := by
  rw [← presheaves.yonedaClassEquiv_apply, yonedaToPrestackHom, Equiv.apply_symm_apply]

theorem yonedaToPrestackHom_unique
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] (t : T)
    (η : HomotopyCategory.mk (X := presheaves (simplicialNerveFunctor.obj T))
        (printedYonedaVertex (nerveVertex T t)) ⟶
      HomotopyCategory.mk (prestackRepresentableImage T t))
    (hη : presheaves.yonedaClass η = presheafRepresentableIdentityClass T t) :
    η = yonedaToPrestackHom T t :=
  (presheaves.yonedaClassEquiv (nerveVertex T t) _).injective
    (hη.trans (yonedaClass_yonedaToPrestackHom T t).symm)

/-- Strict diagram isomorphism identifying `strictRepresentable T t` with
`strictDiagram (representableDiagram T t)`. -/
@[expose] def strictRepresentableIsoStrictDiagram (t : T) :
    strictRepresentable T t ≅
      PresheafModels.strictDiagram (representableDiagram T t) where
  hom := EnrichedFunctorCategory.homOfOrdinaryComponents (fun _ ↦ 𝟙 _) (fun _ _ ↦ by
    erw [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id])
  inv := EnrichedFunctorCategory.homOfOrdinaryComponents (fun _ ↦ 𝟙 _) (fun _ _ ↦ by
    erw [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id])
  hom_inv_id := EnrichedFunctorCategory.ordinaryComponent_ext (fun _ ↦ by
    simp only [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_id,
      EnrichedFunctorCategory.component_homOfOrdinaryComponents, Category.comp_id])
  inv_hom_id := EnrichedFunctorCategory.ordinaryComponent_ext (fun _ ↦ by
    simp only [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_id,
      EnrichedFunctorCategory.component_homOfOrdinaryComponents, Category.comp_id])

@[simp]
theorem strictRepresentableIsoStrictDiagram_hom_component (t : T) (x : OpCat T) :
    EnrichedFunctorCategory.component (strictRepresentableIsoStrictDiagram T t).hom x = 𝟙 _ :=
  EnrichedFunctorCategory.component_homOfOrdinaryComponents (fun _ ↦ 𝟙 _) (fun _ _ ↦ by
    erw [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id]) x

/-- **The canonical Yoneda comparison `y(t) ⟶ Θ(h_t)` for `prestackComparison T` is an
isomorphism in `Ho(P(N(T)))`**. -/
instance isIso_yonedaToPrestackHom
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] (t : T) :
    IsIso (yonedaToPrestackHom T t) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory T
  let := (PresheafModels.strictPresheafModel T).model
  let M := PresheafModels.strictPresheafModel T
  let iso := strictRepresentableIsoStrictDiagram T t
  let hc1 := strictRepresentable_isCofibrant T M t
  let hf1 := strictRepresentable_isFibrant T M t
  let hc2 := (PresheafModels.isCofibrant_strictDiagram_iff T (representableDiagram T t)).1
    (presheafRepresentable_isCofibrant T t)
  let hf2 := (PresheafModels.isFibrant_strictDiagram_iff T (representableDiagram T t)).1
    (presheafRepresentable_isFibrant T t)
  let e_hom := strictBifibrantEdge T M hc1 hf1 hc2 hf2 iso.hom
  let e_inv := strictBifibrantEdge T M hc2 hf2 hc1 hf1 iso.inv
  let X₁ : ForgetEnrichment SSet.{u}
      (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory :=
    ForgetEnrichment.of SSet.{u} ⟨strictRepresentable T t, fun _ ↦ trivial, hc1, hf1⟩
  let X₂ : ForgetEnrichment SSet.{u}
      (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory :=
    ForgetEnrichment.of SSet.{u}
      ⟨PresheafModels.strictDiagram (representableDiagram T t), fun _ ↦ trivial, hc2, hf2⟩
  have hIsoStrict : IsIso (homMk (e_hom.map (strictPrestackComparison T M))) := by
    let : IsIso (homMk e_hom) := by
      refine ⟨⟨homMk e_inv, ?_, ?_⟩⟩
      · have h := homMk_simplicialNerveEdge_comp
          (C := ForgetEnrichment SSet.{u}
            (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
          (X := X₁) (Y := X₂) (Z := X₁)
          (ForgetEnrichment.homOf SSet.{u} (X := X₁) (Y := X₂)
            (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) iso.hom))
          (ForgetEnrichment.homOf SSet.{u} (X := X₂) (Y := X₁)
            (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) iso.inv))
        refine h.trans ?_
        have hid : ForgetEnrichment.homOf SSet.{u} (X := X₁) (Y := X₂)
              (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) iso.hom) ≫
            ForgetEnrichment.homOf SSet.{u} (X := X₂) (Y := X₁)
              (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) iso.inv) =
            𝟙 X₁ := by
          refine (ForgetEnrichment.homOf_homTo SSet.{u} _).symm.trans
            ((congrArg (ForgetEnrichment.homOf SSet.{u}) ?_).trans
              (ForgetEnrichment.homOf_homTo SSet.{u} _))
          have hc : ForgetEnrichment.homTo SSet.{u}
                (ForgetEnrichment.homOf SSet.{u} (X := X₁) (Y := X₂)
                  (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) iso.hom) ≫
                ForgetEnrichment.homOf SSet.{u} (X := X₂) (Y := X₁)
                  (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) iso.inv)) =
              eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
                (iso.hom ≫ iso.inv) := by
            rw [eHomEquiv_comp]
            rfl
          rw [hc, iso.hom_inv_id, eHomEquiv_id]
          rfl
        rw [hid, simplicialNerveEdge_id, HomotopyCategory.homMk_id]
        rfl
      · have h := homMk_simplicialNerveEdge_comp
          (C := ForgetEnrichment SSet.{u}
            (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
          (X := X₂) (Y := X₁) (Z := X₂)
          (ForgetEnrichment.homOf SSet.{u} (X := X₂) (Y := X₁)
            (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) iso.inv))
          (ForgetEnrichment.homOf SSet.{u} (X := X₁) (Y := X₂)
            (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) iso.hom))
        refine h.trans ?_
        have hid : ForgetEnrichment.homOf SSet.{u} (X := X₂) (Y := X₁)
              (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) iso.inv) ≫
            ForgetEnrichment.homOf SSet.{u} (X := X₁) (Y := X₂)
              (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) iso.hom) =
            𝟙 X₂ := by
          refine (ForgetEnrichment.homOf_homTo SSet.{u} _).symm.trans
            ((congrArg (ForgetEnrichment.homOf SSet.{u}) ?_).trans
              (ForgetEnrichment.homOf_homTo SSet.{u} _))
          have hc : ForgetEnrichment.homTo SSet.{u}
                (ForgetEnrichment.homOf SSet.{u} (X := X₂) (Y := X₁)
                  (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) iso.inv) ≫
                ForgetEnrichment.homOf SSet.{u} (X := X₁) (Y := X₂)
                  (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) iso.hom)) =
              eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
                (iso.inv ≫ iso.hom) := by
            rw [eHomEquiv_comp]
            rfl
          rw [hc, iso.inv_hom_id, eHomEquiv_id]
          rfl
        rw [hid, simplicialNerveEdge_id, HomotopyCategory.homMk_id]
        rfl
    have hmap := (mapHomotopyCategory (strictPrestackComparison T M)).map_isIso (homMk e_hom)
    rwa [mapHomotopyCategory_map_homMk] at hmap
  have hEqV : (prestackComparison T).app (op ⦋0⦌) (presheafRepresentableVertex T t) =
      (strictPrestackComparison T M).app (op ⦋0⦌) (strictBifibrantVertex T M hc2 hf2) :=
    congrArg ((strictPrestackComparison T M).app (op ⦋0⦌))
      (presheafModelNerveIso_hom_vertex T (presheafRepresentable_isCofibrant T t)
        (presheafRepresentable_isFibrant T t))
  have hfact : yonedaToPrestackHom T t ≫ eqToHom (congrArg HomotopyCategory.mk hEqV) =
      yonedaToStrictPrestackHom T M t ≫
        homMk (e_hom.map (strictPrestackComparison T M)) := by
    apply (presheaves.yonedaClassEquiv (nerveVertex T t) _).injective
    simp only [presheaves.yonedaClassEquiv_apply]
    rw [presheaves.yonedaClass_comp, yonedaClass_yonedaToStrictPrestackHom,
      kanValueMap_strictPrestackComparison_hom, strictRepresentableIdentityClass]
    have hcomp_eq : presheaves.yonedaClass
        (yonedaToPrestackHom T t ≫ eqToHom (congrArg HomotopyCategory.mk hEqV)) =
        mapπ₀ (eqToHom (congrArg (fun U ↦ (presheaves.kanValue U (nerveVertex T t)).obj) hEqV))
          (presheaves.yonedaClass (yonedaToPrestackHom T t)) := by
      have haux : ∀ {U V : (presheaves (simplicialNerveFunctor.obj T)) _⦋0⦌}
          (hUV : U = V)
          (η : HomotopyCategory.mk (printedYonedaVertex (nerveVertex T t)) ⟶ HomotopyCategory.mk U),
          presheaves.yonedaClass (η ≫ eqToHom (congrArg HomotopyCategory.mk hUV)) =
            mapπ₀ (eqToHom (congrArg (fun W ↦ (presheaves.kanValue W (nerveVertex T t)).obj) hUV))
              (presheaves.yonedaClass η) := by
        intro U V hUV η
        subst hUV
        simp only [eqToHom_refl, Category.comp_id, mapπ₀_id_apply]
      exact haux hEqV (yonedaToPrestackHom T t)
    rw [hcomp_eq, yonedaClass_yonedaToPrestackHom, presheafRepresentableIdentityClass]
    simp only [← mapπ₀_comp_apply, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, eqToHom_trans]
    have hcomp1 : EnrichedFunctorCategory.component iso.hom (op t) = 𝟙 (t ⟶[SSet.{u}] t) :=
      strictRepresentableIsoStrictDiagram_hom_component T t (op t)
    rw [hcomp1]
    erw [Category.id_comp]
  have hcompIso : IsIso (yonedaToPrestackHom T t ≫ eqToHom (congrArg HomotopyCategory.mk hEqV)) := by
    rw [hfact]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right (yonedaToPrestackHom T t)
    (eqToHom (congrArg HomotopyCategory.mk hEqV))

/-- An edge in `presheaves (N(T))` representing `yonedaToPrestackHom T t`. -/
@[expose] def yonedaToPrestackEdge
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] (t : T) :
    (presheaves (simplicialNerveFunctor.obj T)).Edge
      (printedYonedaVertex (nerveVertex T t))
      (prestackRepresentableImage T t) :=
  Classical.choose (exists_edge_of_homotopyCategory_hom (yonedaToPrestackHom T t))

@[simp]
theorem homMk_yonedaToPrestackEdge
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] (t : T) :
    homMk (yonedaToPrestackEdge T t) = yonedaToPrestackHom T t :=
  Classical.choose_spec (exists_edge_of_homotopyCategory_hom (yonedaToPrestackHom T t))

/-- `yonedaToPrestackEdge T t` is an equivalence edge in `P(N(T))`. -/
theorem isEquivalenceEdge_yonedaToPrestackEdge
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] (t : T) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm (yonedaToPrestackEdge T t).edge) :=
  isIso_homMk_of_edge_eq (yonedaToPrestackEdge T t) _
    (Equiv.apply_symm_apply _ _).symm
    (by rw [homMk_yonedaToPrestackEdge]; infer_instance)

/-- The morphism `representableDiagram T t' ⟶ representableDiagram T t` induced by a degree-zero
morphism `g : (t' ⟶[SSet.{u}] t) _⦋0⦌` in `T`. -/
@[expose] def presheafRepresentableMapOfVertexHom {t' t : T} (g : (t' ⟶[SSet.{u}] t) _⦋0⦌) :
    representableDiagram T t' ⟶ representableDiagram T t :=
  fromRepresentablePoint (representableDiagram T t) ((SSet.unitHomEquiv _).symm g)

/-- **Naturality of `yonedaToPrestackHom`** in degree-zero morphisms `g : (t' ⟶[SSet.{u}] t) _⦋0⦌`. -/
theorem yonedaToPrestackHom_naturality
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    {t' t : T} (g : (t' ⟶[SSet.{u}] t) _⦋0⦌) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory T
    homMk (SiteSheaves.yonedaEdge (nerveEdgeOfVertexHom T g)) ≫ yonedaToPrestackHom T t =
      yonedaToPrestackHom T t' ≫
        homMk ((presheafBifibrantEdge T
          (presheafRepresentable_isCofibrant T t') (presheafRepresentable_isFibrant T t')
          (presheafRepresentable_isCofibrant T t) (presheafRepresentable_isFibrant T t)
          (presheafRepresentableMapOfVertexHom T g)).map (prestackComparison T)) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory T
  apply (presheaves.yonedaClassEquiv (nerveVertex T t') _).injective
  simp only [presheaves.yonedaClassEquiv_apply]
  rw [presheaves.yonedaClass_yonedaEdge_comp, presheaves.yonedaClass_comp,
    yonedaClass_yonedaToPrestackHom, yonedaClass_yonedaToPrestackHom]
  dsimp only [prestackRepresentableImage]
  rw [kanRestriction_prestackComparison_hom, kanValueMap_prestackComparison_hom,
    presheafRepresentableIdentityClass, presheafRepresentableIdentityClass]
  simp only [← mapπ₀_comp_apply, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [mapπ₀_comp_apply, mapπ₀_comp_apply]
  congr 1
  have hL : (degreeZeroActionMap T (representableDiagram T t) g).app (op ⦋0⦌)
      ((eId SSet.{u} t).app (op ⦋0⦌) PUnit.unit) = g := by
    change ((representablePresheaf T t).action t' t).app (op ⦋0⦌)
      ⟨(t' ⟶[SSet.{u}] t).map (SimplexCategory.isTerminalZero.op.to (op ⦋0⦌)) g,
        (eId SSet.{u} t).app (op ⦋0⦌) PUnit.unit⟩ = g
    rw [representablePresheaf_action]
    have h0 : SimplexCategory.isTerminalZero.op.to (op ⦋0⦌) = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
    have hmap : (t' ⟶[SSet.{u}] t).map (𝟙 (op ⦋0⦌)) g = g :=
      ConcreteCategory.congr_hom ((t' ⟶[SSet.{u}] t).map_id (op ⦋0⦌)) g
    rw [h0, hmap]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} t' t) (op ⦋0⦌)) g
  have hR : (SimplicialPresheafDiagram.component
      (presheafRepresentableMapOfVertexHom T g) t').app (op ⦋0⦌)
      ((eId SSet.{u} t').app (op ⦋0⦌) PUnit.unit) = g := by
    rw [presheafRepresentableMapOfVertexHom, fromRepresentablePoint_component_app,
      representablePresheaf_action]
    have h0 : ((SSet.unitHomEquiv (t' ⟶[SSet.{u}] t)).symm g).app (op ⦋0⦌) PUnit.unit = g :=
      (SSet.unitHomEquiv (t' ⟶[SSet.{u}] t)).apply_symm_apply g
    erw [h0]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} t' t) (op ⦋0⦌)) g
  exact congrArg π₀.mk (hL.trans hR.symm)

end PresheafDiagramYoneda

end CanonicalYoneda

end

end HigherToposTheory.EnrichedSiteLocalModel
