module

public import HigherToposTheory.Chapter7.SmallEtaleAffineLocalEquivalences
public import HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
public import HigherToposTheory.Chapter6.LocalModelStructure.ConnectivityComparison
import HigherToposTheory.Chapter7.HypercoverLocalizationCylinder

/-! Literal restriction on the chosen local and injective étale model edges. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure HigherToposTheory.HoyoisFullDHI
open HigherToposTheory.StrictHypercoverMapping
open scoped Simplicial
attribute [local instance] HigherToposTheory.kanQuillenModelCategory diagramSimplicialEnrichment

namespace HigherToposTheory.SmallEtaleLimitSite

universe u

variable (X : Scheme.{u})

abbrev hullModels := fixedGlobalSectionsSiteData (topology X)
abbrev affineModels := fixedGlobalSectionsSiteData (smallAffineTopology X)

/-- The chosen injective fibrant replacement on the small affine site. -/
abbrev affineInjectiveReplacement : ((AffineSite X)ᵒᵖ ⥤ SSet.{u}) ⥤
    ((AffineSite X)ᵒᵖ ⥤ SSet.{u}) :=
  letI := (affineModels X).I
  fibrantReplacement (affineModels X).dI

/-- The actual pointwise weak-equivalence unit following affine restriction. -/
abbrev affineInjectiveUnit :
    𝟭 ((AffineSite X)ᵒᵖ ⥤ SSet.{u}) ⟶ affineInjectiveReplacement X :=
  letI := (affineModels X).I
  fibrantReplacementUnit (affineModels X).dI

theorem affineInjectiveReplacement_bifibrant (F : (AffineSite X)ᵒᵖ ⥤ SSet.{u}) :
    BifibrantFor (affineModels X).I ((affineInjectiveReplacement X).obj F) := by
  let := (affineModels X).I
  exact ⟨isCofibrant_of_injectiveCofibrations _ (affineModels X).hIcof _,
    fibrantReplacement_isFibrant (affineModels X).dI F⟩

theorem affineInjectiveUnit_pointwise (F : (AffineSite X)ᵒᵖ ⥤ SSet.{u}) (A : (AffineSite X)ᵒᵖ) :
    simplicialGeometricWeakEquivalences (((affineInjectiveUnit X).app F).app A) := by
  let := (affineModels X).I
  have h := (weakEquivalence_iff _).1 (fibrantReplacementUnit_weakEquivalence (affineModels X).dI F)
  rw [(affineModels X).hIw] at h
  exact (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 h A)

/-- The original edge, restricted literally and then placed in the chosen affine injective model. -/
def restrictAffineInjectiveEdge (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve (hullModels X).I) :
    (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve (affineModels X).I :=
  strictBifibrantArrow _ (affineInjectiveReplacement_bifibrant X _)
    (affineInjectiveReplacement_bifibrant X _)
    ((affineInjectiveReplacement X).map ((restrictAffinePresheaves X).map
      (edgePresheafMap _ s)))

theorem edgePresheafMap_restrictAffineInjectiveEdge
    (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve (hullModels X).I) :
    edgePresheafMap _ (restrictAffineInjectiveEdge X s) =
      (affineInjectiveReplacement X).map ((restrictAffinePresheaves X).map (edgePresheafMap _ s)) :=
  edgePresheafMap_strictBifibrantArrow _ _ _ _

/-- The actual local-equivalence edge predicates agree under completed affine restriction. -/
theorem restrictAffineInjectiveEdge_mem_iff
    (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve (hullModels X).I) :
    restrictAffineInjectiveEdge X s ∈ localEquivalenceEdges (smallAffineTopology X) (affineModels X).I ↔
      s ∈ localEquivalenceEdges (topology X) (hullModels X).I := by
  change IsLocalEquivalence (smallAffineTopology X) (edgePresheafMap _ (restrictAffineInjectiveEdge X s)) ↔
    IsLocalEquivalence (topology X) (edgePresheafMap _ s)
  rw [edgePresheafMap_restrictAffineInjectiveEdge]
  let f := (restrictAffinePresheaves X).map (edgePresheafMap _ s)
  exact (isLocalEquivalence_iff_of_diagramWeakEquivSquare (smallAffineTopology X)
    ((affineInjectiveUnit X).naturality f) (affineInjectiveUnit_pointwise X _)
    (affineInjectiveUnit_pointwise X _)).symm.trans
      (isLocalEquivalence_restrictAffine_iff X _)

/-- Weak equivalences in the two chosen local model structures agree under restriction. -/
theorem weakEquivalence_restrictAffine_iff {F G : (Site X)ᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G) :
    (letI := (affineModels X).M; WeakEquivalence ((restrictAffinePresheaves X).map f)) ↔
      (letI := (hullModels X).M; WeakEquivalence f) := by
  simp only [weakEquivalence_iff, (affineModels X).hMw, (hullModels X).hMw]
  exact isLocalEquivalence_restrictAffine_iff X f

/-- The hypercompletion of the affine étale sheaf category, with its induced topology. -/
abbrev affineHypersheaves : SSet.{u + 1} :=
  Hypersheaves (smallAffineTopology X)

/-- Restrict a hull model edge and take the chosen affine local fibrant replacement. -/
def restrictAffineLocalEdge (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve (hullModels X).M) :
    (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve (affineModels X).M :=
  letI := (affineModels X).M
  let d := (affineModels X).dM
  let hb (P : (AffineSite X)ᵒᵖ ⥤ SSet.{u}) :
      BifibrantFor (affineModels X).M ((fibrantReplacement d).obj P) :=
    ⟨isCofibrant_of_injectiveCofibrations _ (affineModels X).hMcof _,
      fibrantReplacement_isFibrant d P⟩
  strictBifibrantArrow _ (hb _) (hb _)
    ((fibrantReplacement d).map ((restrictAffinePresheaves X).map (edgePresheafMap _ s)))

/-- The strict presheaf morphism underlying the affine local edge is the original restriction
followed by precisely the chosen affine local replacement. -/
theorem edgePresheafMap_restrictAffineLocalEdge
    (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve (hullModels X).M) :
    letI := (affineModels X).M
    edgePresheafMap _ (restrictAffineLocalEdge X s) =
      (fibrantReplacement (affineModels X).dM).map
        ((restrictAffinePresheaves X).map (edgePresheafMap _ s)) := by
  dsimp only [restrictAffineLocalEdge]
  exact edgePresheafMap_strictBifibrantArrow _ _ _ _

/-- The affine local-model restriction edge, viewed in the actual affine hypersheaves. -/
def restrictAffineHypersheafEdge
    (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve (hullModels X).M) :
    (Δ[1] : SSet.{u + 1}) ⟶ affineHypersheaves X :=
  restrictAffineLocalEdge X s ≫ (affineModels X).F

/-- The edge in affine hypersheaves uses the original injective comparison after its two
inclusions. -/
theorem restrictAffineHypersheafEdge_comparison
    (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve (hullModels X).M) :
    restrictAffineHypersheafEdge X s ≫ (hypercompletion (Sheaves (smallAffineTopology X))).ι ≫
        (SiteSheaves.sheavesOnSite (nerveTopology (smallAffineTopology X))).ι =
      restrictAffineLocalEdge X s ≫
        bifibrantNerveInclusion (smallAffineTopology X) (affineModels X).M (affineModels X).I
          (affineModels X).hMcof (affineModels X).hMw (affineModels X).hIcof (affineModels X).hIw ≫
        injectivePresheafComparison _ (affineModels X).I (affineModels X).hIcof (affineModels X).hIw := by
  rw [restrictAffineHypersheafEdge, Category.assoc, (affineModels X).hF]

end HigherToposTheory.SmallEtaleLimitSite
