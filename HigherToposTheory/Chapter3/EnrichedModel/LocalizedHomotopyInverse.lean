module

public import HigherToposTheory.Chapter3.EnrichedModel.CylinderLocalizationEquivalence
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedLocalizationUniversal
public import HigherToposTheory.Chapter1.RetractionCylinderHomotopy

/-!
# Homotopy inverses after localization

The argument of the proof of
[HTT Lemma A.3.6.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=922), April 2017,
printed p. 904, for arbitrary enriched categories over an excellent model category `S`.

Let `I : D ⟶ C` and `Q : C ⟶ D` be enriched functors, with unit-graded transformations
`Q ≫ I ⟶ 1` and `I ≫ Q ⟶ 1`. Let `W_C`, `W_D` be families of morphisms of `C` and `D`, preserved
by `I` and `Q`, which contain the components of the two transformations. If every member of
`W_D` is an equivalence in `D`, then `D ⟶ C ⟶ C[W_C⁻¹]` is a weak equivalence
(`IsExcellentModelCategory.weakEquivalence_comp_toEnrichedLocalization`).

The printed proof uses the cylinder `C ⊗ [1]_S` and Lemma A.3.5.14. Here a transformation
`η : F ⟶ G` of endofunctors of `T` is a functor out of the mapping cylinder `M` of the identity
of `T` (`identityCylinderDesc`). By Lemma A.3.5.6, in the form
`IsExcellentModelCategory.toHoEnrichedCat_map_cylinderRetraction`, a functor out of `M` that
inverts the edges `c ⟶ c` has the same class in `hCat_S` as its restriction to the target
followed by the retraction. Hence `F ≫ L` and `G ≫ L` have the same class in `hCat_S` whenever
`L` inverts the components of `η`
(`IsExcellentModelCategory.toHoEnrichedCat_map_eq_of_gradedNatTrans`).
Then the induced maps `C[W_C⁻¹] ⇄ D[W_D⁻¹]` are mutually inverse in `hCat_S`, because
`C ⟶ C[W_C⁻¹]` is an epimorphism there (Proposition A.3.5.5).

The family inverted in the cylinder must consist of the weak equivalences of the model
category, not only of the equivalences of the enriched category `U_f`; see the correction
in Hub issue 3707. Here the family is arbitrary and only needs to contain the components.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  [SymmetricCategory V] [ModelCategory V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [(weakEquivalences V).IsMonoidal]

/-- A unit-graded transformation `η : F ⟶ G` of endofunctors of `T`, as a functor out of the
mapping cylinder of the identity of `T`: it is `F` on the source, `G` on the target, and `η` on
the canonical edges. -/
def identityCylinderDesc {T : EnrichedCat.{w,u,w} V} (F G : T ⟶ T)
    (η : GradedNatTrans (𝟙_ (Center V)) F ((𝟙 T : T ⟶ T).comp V G)) : cylinder (𝟙 T) ⟶ T :=
  EnrichedMappingCylinder.desc (S := F) (T := G) (𝟙 T) η

omit [(weakEquivalences V).IsMonoidal] in
/-- The canonical edge `c ⟶ c` of the cylinder goes to the component of `η` at `c`. -/
theorem cylinderEdge_identityCylinderDesc {T : EnrichedCat.{w,u,w} V} (F G : T ⟶ T)
    (η : GradedNatTrans (𝟙_ (Center V)) F ((𝟙 T : T ⟶ T).comp V G)) (c : T) :
    cylinderEdge (𝟙 T) c ≫ identityCylinderDesc F G η =
      WalkingArrow.desc (𝟙_ V) (F.obj c) (G.obj c) (η.app c) := by
  refine WalkingArrow.ext (𝟙_ V) rfl rfl ?_
  exact (Category.comp_id _).trans (EnrichedMappingCylinder.bridge_desc (𝟙 T) η c)

/-- Two endofunctors joined by a unit-graded transformation have the same class in `hCat_S`
after composing with any functor `L` which inverts the components of the transformation. -/
theorem IsExcellentModelCategory.toHoEnrichedCat_map_eq_of_gradedNatTrans
    (h : IsExcellentModelCategory V) :
    letI := h.enrichedModel
    ∀ {T A : EnrichedCat.{w,u,w} V} (F G : T ⟶ T)
      (η : GradedNatTrans (𝟙_ (Center V)) F ((𝟙 T : T ⟶ T).comp V G)) (L : T ⟶ A)
      (_ : ∀ c, IsIso (localizedClassifiedEdge
        (WalkingArrow.desc (𝟙_ V) (F.obj c) (G.obj c) (η.app c) ≫ L))),
      (toHoEnrichedCat V).map (F ≫ L) = (toHoEnrichedCat V).map (G ≫ L) := by
  let := h.enrichedModel
  intro T A F G η L hL
  let H := toHoEnrichedCat V
  let k := identityCylinderDesc F G η ≫ L
  have hk := h.toHoEnrichedCat_map_cylinderRetraction (𝟙 T) k fun c ↦ by
    rw [← Category.assoc, cylinderEdge_identityCylinderDesc]
    exact hL c
  let s₀ : T ⟶ cylinder (𝟙 T) := EnrichedMappingCylinder.sourceInclusion (𝟙 T)
  have h₀ : s₀ ≫ cylinderRetraction (𝟙 T) = 𝟙 T :=
    EnrichedMappingCylinder.sourceInclusion_comp_collapse (𝟙 T)
  have h₁ : s₀ ≫ identityCylinderDesc F G η = F :=
    EnrichedMappingCylinder.sourceInclusion_comp_desc (𝟙 T) η
  have h₂ : cylinderSection (𝟙 T) ≫ identityCylinderDesc F G η = G :=
    EnrichedMappingCylinder.targetInclusion_comp_desc (𝟙 T) η
  calc H.map (F ≫ L) = H.map s₀ ≫ H.map k := by
        rw [← H.map_comp, ← Category.assoc, h₁]
    _ = H.map s₀ ≫ H.map (cylinderRetraction (𝟙 T) ≫ cylinderSection (𝟙 T) ≫ k) := by
        rw [hk]
    _ = H.map (G ≫ L) := by
        rw [← H.map_comp, ← Category.assoc, h₀, Category.id_comp, ← Category.assoc, h₂]

/-- **The argument of HTT Lemma A.3.6.17.** Let `I : D ⟶ C` and `Q : C ⟶ D` be enriched
functors, with unit-graded transformations `ηC : Q ≫ I ⟶ 1` and `ηD : I ≫ Q ⟶ 1`, and let
`ψC`, `ψD` be families of morphisms of `C` and `D` which `I` and `Q` preserve and which contain
the components of `ηC` and `ηD`. If every member of `ψD` is an equivalence of `D`, then
`I ≫ (C ⟶ C[W_C⁻¹])` is a weak equivalence.

The composites `Q ≫ I`, `I ≫ Q` and the identities enter as functors `FC`, `FD`, `GC`, `GD`
with the corresponding equations, so that the transformations may be built from other
presentations of these functors. -/
theorem IsExcellentModelCategory.weakEquivalence_comp_toEnrichedLocalization
    (h : IsExcellentModelCategory V) :
    letI := h.enrichedModel
    ∀ {C D E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
      (e : E ⟶ walkingIsomorphism V) (_ : i ≫ e = walkingArrowToIsomorphism V)
      [Cofibration i] [WeakEquivalence e]
      {WC WD : Type w} (ψC : WC → (walkingArrow (𝟙_ V) ⟶ C))
      (ψD : WD → (walkingArrow (𝟙_ V) ⟶ D)) (I : D ⟶ C) (Q : C ⟶ D)
      (rI : WD → WC) (_ : ∀ w, ψC (rI w) = ψD w ≫ I)
      (rQ : WC → WD) (_ : ∀ w, ψD (rQ w) = ψC w ≫ Q)
      (FC GC : C ⟶ C) (_ : Q ≫ I = FC) (_ : GC = 𝟙 C)
      (ηC : GradedNatTrans (𝟙_ (Center V)) FC ((𝟙 C : C ⟶ C).comp V GC))
      (_ : ∀ c, ∃ w, ψC w = WalkingArrow.desc (𝟙_ V) (FC.obj c) (GC.obj c) (ηC.app c))
      (FD GD : D ⟶ D) (_ : I ≫ Q = FD) (_ : GD = 𝟙 D)
      (ηD : GradedNatTrans (𝟙_ (Center V)) FD ((𝟙 D : D ⟶ D).comp V GD))
      (_ : ∀ d, ∃ w, ψD w = WalkingArrow.desc (𝟙_ V) (FD.obj d) (GD.obj d) (ηD.app d))
      (_ : ∀ w, IsIso (localizedClassifiedEdge (ψD w))),
      WeakEquivalence (I ≫ toEnrichedLocalization i ψC) := by
  let := h.enrichedModel
  intro C D E i e he _ _ WC WD ψC ψD I Q rI hI rQ hQ FC GC hFC hGC ηC hηC FD GD hFD hGD ηD hηD
    hD
  have hW := h.enrichedModel_weakEquivalences
  have hProper := h.enrichedModel_isLeftProper
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  have := h.allCofibrant (𝟙_ V)
  obtain ⟨J, A, B, k, _, _, hJ, _⟩ := h.exists_generators
  have : IsCofibrant (walkingArrow.{w} (𝟙_ V)) := isCofibrant_walkingArrow_unit k hJ
    (h.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations k hJ).symm)
  let H := toHoEnrichedCat V
  let LC := toEnrichedLocalization i ψC
  let LD := toEnrichedLocalization i ψD
  let LI : enrichedLocalization i ψD ⟶ enrichedLocalization i ψC :=
    enrichedLocalizationDesc (I ≫ LC) (fun w ↦ enrichedLocalizationCell i ψC (rI w))
      (fun w ↦ by rw [enrichedLocalizationCell_condition, hI, Category.assoc])
  let LQ : enrichedLocalization i ψC ⟶ enrichedLocalization i ψD :=
    enrichedLocalizationDesc (Q ≫ LD) (fun w ↦ enrichedLocalizationCell i ψD (rQ w))
      (fun w ↦ by rw [enrichedLocalizationCell_condition, hQ, Category.assoc])
  have hLI : LD ≫ LI = I ≫ LC := toEnrichedLocalization_desc _ _ _
  have hLQ : LC ≫ LQ = Q ≫ LD := toEnrichedLocalization_desc _ _ _
  have hC : H.map (Q ≫ I ≫ LC) = H.map LC := by
    have := h.toHoEnrichedCat_map_eq_of_gradedNatTrans FC GC ηC LC fun c ↦ by
      obtain ⟨w, hw⟩ := hηC c
      rw [← hw]
      exact isIso_localizedClassifiedEdge_toEnrichedLocalization i ψC hW e he w
    rwa [← hFC, hGC, Category.id_comp, Category.assoc] at this
  have hD' : H.map (I ≫ Q ≫ LD) = H.map LD := by
    have := h.toHoEnrichedCat_map_eq_of_gradedNatTrans FD GD ηD LD fun d ↦ by
      obtain ⟨w, hw⟩ := hηD d
      rw [← hw]
      exact isIso_localizedClassifiedEdge_toEnrichedLocalization i ψD hW e he w
    rwa [← hFD, hGD, Category.id_comp, Category.assoc] at this
  have epiC := epi_toHoEnrichedCat_map_toEnrichedLocalization hW hProper
    h.enrichedModel_enrichedInvertibility i e he ψC
  have epiD := epi_toHoEnrichedCat_map_toEnrichedLocalization hW hProper
    h.enrichedModel_enrichedInvertibility i e he ψD
  have h₁ : H.map (LQ ≫ LI) = 𝟙 _ := by
    refine (cancel_epi (H.map LC)).1 ?_
    rw [← H.map_comp, Category.comp_id, ← Category.assoc, hLQ, Category.assoc, hLI, hC]
  have h₂ : H.map (LI ≫ LQ) = 𝟙 _ := by
    refine (cancel_epi (H.map LD)).1 ?_
    rw [← H.map_comp, Category.comp_id, ← Category.assoc, hLI, Category.assoc, hLQ, hD']
  have : WeakEquivalence LI := weakEquivalence_of_localization_inverse LI LQ h₂ h₁
  have : WeakEquivalence LD :=
    (weakEquivalence_toEnrichedLocalization_iff i ψD hW hProper
      h.enrichedModel_enrichedInvertibility e he).2 hD
  rw [← hLI]
  infer_instance

end

end HigherToposTheory.EnrichedModel
