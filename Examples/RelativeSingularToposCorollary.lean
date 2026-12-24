module

import HigherToposTheory.Chapter7.RelativeSingularToposCorollary
import Mathlib.Topology.UnitInterval

/-!
# Moving example for HTT Corollary 7.1.4.4 over the unit interval

Let `X = I` be the unit interval (compact Hausdorff, hence paracompact Hausdorff) with open `Fσ`
basis `B = paracompactOpens X`. Consider the two open `Fσ` subsets `U = [0, 1)` and `V = (0, 1]`
and their associated spaces `p_U = U × |Δ⁰|` and `p_V = V × |Δ⁰|` over `I`.

1. Both `p_U` and `p_V` are **bifibrant** objects of `Over I` in the Proposition 7.1.2.1 model
   structure (cofibrant via the `0`-boundary generating cofibration `∅ ↪ U × |Δ⁰|`, and fibrant
   by `isFibrant_spacesOverBaseModelCategory`), hence define genuine vertices of
   `N(Top^\circ_{/I}) = spacesOverBaseBifibrantNerve X B`.
2. Both `p_U` and `p_V` are genuinely **non-constant / moving** over `I`:
   - evaluating `singBasisFunctor X` (and `singSheafFunctor X`) on `p_U` yields a sheaf whose
     sections over `[0, 1)` are nonempty, while its sections over `(0, 1]` and over `I` are empty;
   - symmetrically, for `p_V`, sections over `(0, 1]` are nonempty, while sections over `[0, 1)`
     are empty.
3. The images of `p_U` and `p_V` under `singSheafFunctor X` are distinct vertices of `Shv(I)`
   (`singSheafFunctor_separates_left_right`).
4. We also witness the unconditional basis-sheaf equivalence
   `trivialKanFibrations_paracompactSheafBasisRestriction X` and the compatibility
   `singSheafFunctor_comp_restriction X`.
-/

open CategoryTheory Convexity EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace unitInterval
open HigherToposTheory.SpacesOverBaseModel
open HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

namespace HigherToposTheory.Examples.RelativeSingularToposCorollary

set_option backward.isDefEq.respectTransparency false

/-- The unit interval `I` as a `TopCat.{0}` (compact Hausdorff, hence `T2Space` and
`ParacompactSpace`). -/
abbrev ITop : TopCat.{0} := TopCat.of I

/-- The open subset `[0, 1)` of `I`. -/
def leftHalf : Opens ITop :=
  ⟨{x | (x : ℝ) < 1}, isOpen_lt continuous_subtype_val continuous_const⟩

/-- The open subset `(0, 1]` of `I`. -/
def rightHalf : Opens ITop :=
  ⟨{x | 0 < (x : ℝ)}, isOpen_lt continuous_const continuous_subtype_val⟩

/-- `[0, 1)` belongs to the open `Fσ` basis `paracompactOpens ITop`. -/
theorem leftHalf_mem : leftHalf ∈ paracompactOpens ITop := by
  refine mem_paracompactOpenBasis_iff_exists_pos.2 ⟨⟨fun x ↦ σ x, continuous_symm⟩, ?_⟩
  ext x
  change (x : ℝ) < 1 ↔ 0 < 1 - (x : ℝ)
  exact sub_pos.symm

/-- `(0, 1]` belongs to the open `Fσ` basis `paracompactOpens ITop`. -/
theorem rightHalf_mem : rightHalf ∈ paracompactOpens ITop := by
  refine mem_paracompactOpenBasis_iff_exists_pos.2 ⟨⟨fun x ↦ x, continuous_id⟩, ?_⟩
  ext x
  rfl

/-- `[0, 1)` as an element of `paracompactOpens ITop`. -/
def leftOpen : paracompactOpens ITop := ⟨leftHalf, leftHalf_mem⟩

/-- `(0, 1]` as an element of `paracompactOpens ITop`. -/
def rightOpen : paracompactOpens ITop := ⟨rightHalf, rightHalf_mem⟩

/-- `[0, 1)` lifted to `liftedParacompactOpens ITop`. -/
def liftedLeftOpen : liftedParacompactOpens ITop :=
  (liftedParacompactOpensIso ITop).symm leftOpen

/-- `(0, 1]` lifted to `liftedParacompactOpens ITop`. -/
def liftedRightOpen : liftedParacompactOpens ITop :=
  (liftedParacompactOpensIso ITop).symm rightOpen

/-- For every open `U ∈ paracompactOpens ITop`, the `0`-simplex over-domain `U × |Δ⁰|` is
cofibrant in `spacesOverBaseModelCategory ITop (paracompactOpens ITop)`. -/
theorem isCofibrant_simplexOverDomain_zero (U : paracompactOpens ITop) :
    letI := spacesOverBaseModelCategory ITop (paracompactOpens ITop)
    IsCofibrant (simplexOverDomain U.1 0) := by
  let := spacesOverBaseModelCategory ITop (paracompactOpens ITop)
  rw [isCofibrant_iff, cofibration_iff]
  have hEmpty : IsEmpty (U.1 × (boundarySubset 0)) :=
    ⟨fun ⟨_, ⟨_, h⟩⟩ ↦ h⟩
  have hInit : IsInitial (boundaryOverDomain U.1 0) :=
    IsInitial.ofUniqueHom
      (fun q ↦ Over.homMk
        (TopCat.ofHom ⟨fun x ↦ hEmpty.elim x,
          continuous_def.2 fun s _ ↦ by
            rw [show ((fun x ↦ hEmpty.elim x) ⁻¹' s) = ∅ from Set.ext fun x ↦ hEmpty.elim x]
            exact isOpen_empty⟩)
        (by ext x; exact hEmpty.elim x))
      (fun q m ↦ by apply Over.OverMorphism.ext; ext x; exact hEmpty.elim x)
  have hIso : ⊥_ (Over ITop) ≅ boundaryOverDomain U.1 0 :=
    initialIsInitial.uniqueUpToIso hInit
  have hfac : initial.to (simplexOverDomain U.1 0) =
      hIso.hom ≫ boundaryOverInclusion U.1 0 :=
    initialIsInitial.hom_ext _ _
  rw [hfac]
  have hCofGen : cofibrations (Over ITop) (boundaryOverInclusion U.1 0) := by
    rw [← MorphismProperty.llp_eq_of_wfs (cofibrations (Over ITop)) (trivialFibrations (Over ITop)),
      spacesOverBaseModelCategory_trivialFibrations]
    exact MorphismProperty.le_llp_rlp _ _ (MorphismProperty.ofHoms.mk (U, 0))
  exact (cofibrations (Over ITop)).comp_mem _ _
    ((cofibrations (Over ITop)).of_isIso hIso.hom) hCofGen

/-- `U × |Δ⁰|` is bifibrant in `ForgetEnrichment SSet.{0} (Over ITop)` for every
`U ∈ paracompactOpens ITop`. -/
theorem bifibrant_simplexOverDomain_zero (U : paracompactOpens ITop) :
    letI := spacesOverBaseEnrichedOrdinaryCategory ITop
    letI := spacesOverBaseModelCategory ITop (paracompactOpens ITop)
    letI := forgetEnrichmentModelCategory (Over ITop)
    Bifibrant (Over ITop) (simplexOverDomain U.1 0) := by
  let := spacesOverBaseEnrichedOrdinaryCategory ITop
  let := spacesOverBaseModelCategory ITop (paracompactOpens ITop)
  let := forgetEnrichmentModelCategory (Over ITop)
  exact (bifibrant_forgetEnrichment_iff (Over ITop) _).2
    ⟨isCofibrant_simplexOverDomain_zero U,
     isFibrant_spacesOverBaseModelCategory ITop (paracompactOpens ITop) _⟩

/-- The bifibrant object `p_U = [0, 1) × |Δ⁰|` in `BifibrantCategory (Over ITop)`. -/
def leftBifibrant :
    letI := spacesOverBaseEnrichedOrdinaryCategory ITop
    letI := spacesOverBaseModelCategory ITop (paracompactOpens ITop)
    letI := forgetEnrichmentModelCategory (Over ITop)
    BifibrantCategory (Over ITop) :=
  ⟨simplexOverDomain leftHalf 0, bifibrant_simplexOverDomain_zero leftOpen⟩

/-- The bifibrant object `p_V = (0, 1] × |Δ⁰|` in `BifibrantCategory (Over ITop)`. -/
def rightBifibrant :
    letI := spacesOverBaseEnrichedOrdinaryCategory ITop
    letI := spacesOverBaseModelCategory ITop (paracompactOpens ITop)
    letI := forgetEnrichmentModelCategory (Over ITop)
    BifibrantCategory (Over ITop) :=
  ⟨simplexOverDomain rightHalf 0, bifibrant_simplexOverDomain_zero rightOpen⟩

/-- `p_U` as a vertex of `N(Top^\circ_{/I}) = spacesOverBaseBifibrantNerve ITop (paracompactOpens ITop)`. -/
def leftVertex :
    (spacesOverBaseBifibrantNerve ITop (paracompactOpens ITop)) _⦋0⦌ :=
  letI := spacesOverBaseEnrichedOrdinaryCategory ITop
  letI := spacesOverBaseModelCategory ITop (paracompactOpens ITop)
  letI := forgetEnrichmentModelCategory (Over ITop)
  (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (BifibrantCategory (Over ITop)))).symm
    (ForgetEnrichment.of SSet.{0} leftBifibrant)

/-- `p_V` as a vertex of `N(Top^\circ_{/I}) = spacesOverBaseBifibrantNerve ITop (paracompactOpens ITop)`. -/
def rightVertex :
    (spacesOverBaseBifibrantNerve ITop (paracompactOpens ITop)) _⦋0⦌ :=
  letI := spacesOverBaseEnrichedOrdinaryCategory ITop
  letI := spacesOverBaseModelCategory ITop (paracompactOpens ITop)
  letI := forgetEnrichmentModelCategory (Over ITop)
  (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (BifibrantCategory (Over ITop)))).symm
    (ForgetEnrichment.of SSet.{0} rightBifibrant)

/-- Helper: evaluate a basis-sheaf vertex at a basis open `V ∈ liftedParacompactOpens ITop`. -/
def basisSheafSections (F : (paracompactBasisSheaves ITop : SSet.{1}) _⦋0⦌)
    (V : liftedParacompactOpens ITop) : SSet.{0} :=
  (spaces.vertexEquiv
    (((functionSpaceVertexEquiv (nerve (liftedParacompactOpens ITop)ᵒᵖ) spaces.{0}).symm F.1).app
      (op ⦋0⦌) (nerveEquiv.symm (op V)))).obj

/-- Evaluating `singBasisFunctor ITop` on a bifibrant vertex `p` at a basis open `U` recovers
`Sing_I(p, U)` on the nose. -/
theorem basisSheafSections_singBasisFunctor
    (U : paracompactOpens ITop)
    (p : letI := spacesOverBaseEnrichedOrdinaryCategory ITop
         letI := spacesOverBaseModelCategory ITop (paracompactOpens ITop)
         letI := forgetEnrichmentModelCategory (Over ITop)
         BifibrantCategory (Over ITop)) :
    letI := spacesOverBaseEnrichedOrdinaryCategory ITop
    letI := spacesOverBaseModelCategory ITop (paracompactOpens ITop)
    letI := forgetEnrichmentModelCategory (Over ITop)
    basisSheafSections ((singBasisFunctor ITop).app (op ⦋0⦌)
      ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (BifibrantCategory (Over ITop)))).symm
        (ForgetEnrichment.of SSet.{0} p))) ((liftedParacompactOpensIso ITop).symm U) =
      relativeSingularSet p.val U.1 := by
  let := spacesOverBaseEnrichedOrdinaryCategory ITop
  let := spacesOverBaseModelCategory ITop (paracompactOpens ITop)
  let := forgetEnrichmentModelCategory (Over ITop)
  exact singBasisFunctor_vertex_eval ITop U p

/-- **Moving / non-constant witness 1**: the image of `p_U = [0, 1) × |Δ⁰|` under
`singBasisFunctor ITop` has a section over `[0, 1)`. -/
theorem nonempty_leftVertex_at_leftOpen :
    Nonempty ((basisSheafSections ((singBasisFunctor ITop).app (op ⦋0⦌) leftVertex)
      liftedLeftOpen) _⦋0⦌) := by
  let := spacesOverBaseEnrichedOrdinaryCategory ITop
  let := spacesOverBaseModelCategory ITop (paracompactOpens ITop)
  let := forgetEnrichmentModelCategory (Over ITop)
  rw [show leftVertex = (simplicialNerveVertexEquiv _).symm (ForgetEnrichment.of SSet.{0} leftBifibrant) from rfl,
    show liftedLeftOpen = (liftedParacompactOpensIso ITop).symm leftOpen from rfl,
    basisSheafSections_singBasisFunctor leftOpen leftBifibrant]
  exact ⟨⟨ContinuousMap.id _, fun _ ↦ rfl⟩⟩

/-- **Moving / non-constant witness 2**: the image of `p_U = [0, 1) × |Δ⁰|` under
`singBasisFunctor ITop` has NO section over `(0, 1]` (since `1 ∈ (0, 1]` does not lie in `[0, 1)`). -/
theorem isEmpty_leftVertex_at_rightOpen :
    IsEmpty ((basisSheafSections ((singBasisFunctor ITop).app (op ⦋0⦌) leftVertex)
      liftedRightOpen) _⦋0⦌) := by
  let := spacesOverBaseEnrichedOrdinaryCategory ITop
  let := spacesOverBaseModelCategory ITop (paracompactOpens ITop)
  let := forgetEnrichmentModelCategory (Over ITop)
  rw [show leftVertex = (simplicialNerveVertexEquiv _).symm (ForgetEnrichment.of SSet.{0} leftBifibrant) from rfl,
    show liftedRightOpen = (liftedParacompactOpensIso ITop).symm rightOpen from rfl,
    basisSheafSections_singBasisFunctor rightOpen leftBifibrant]
  refine ⟨fun s ↦ ?_⟩
  have h1 : (1 : I) ∈ rightHalf := by change (0 : ℝ) < (1 : ℝ); norm_num
  have hproj := s.2 (⟨1, h1⟩, StdSimplex.single (0 : Fin 1))
  have hlt : ((s.1 (⟨1, h1⟩, StdSimplex.single (0 : Fin 1))).1.1 : ℝ) < 1 :=
    (s.1 (⟨1, h1⟩, StdSimplex.single (0 : Fin 1))).1.2
  have heq : (s.1 (⟨1, h1⟩, StdSimplex.single (0 : Fin 1))).1.1 = 1 := hproj
  rw [heq] at hlt
  exact lt_irrefl (1 : ℝ) hlt

/-- **Moving / non-constant witness 3**: symmetrically, the image of `p_V = (0, 1] × |Δ⁰|` under
`singBasisFunctor ITop` has a section over `(0, 1]` and NO section over `[0, 1)`. -/
theorem rightVertex_sections :
    Nonempty ((basisSheafSections ((singBasisFunctor ITop).app (op ⦋0⦌) rightVertex)
      liftedRightOpen) _⦋0⦌) ∧
    IsEmpty ((basisSheafSections ((singBasisFunctor ITop).app (op ⦋0⦌) rightVertex)
      liftedLeftOpen) _⦋0⦌) := by
  let := spacesOverBaseEnrichedOrdinaryCategory ITop
  let := spacesOverBaseModelCategory ITop (paracompactOpens ITop)
  let := forgetEnrichmentModelCategory (Over ITop)
  rw [show rightVertex = (simplicialNerveVertexEquiv _).symm (ForgetEnrichment.of SSet.{0} rightBifibrant) from rfl,
    show liftedRightOpen = (liftedParacompactOpensIso ITop).symm rightOpen from rfl,
    show liftedLeftOpen = (liftedParacompactOpensIso ITop).symm leftOpen from rfl,
    basisSheafSections_singBasisFunctor rightOpen rightBifibrant,
    basisSheafSections_singBasisFunctor leftOpen rightBifibrant]
  refine ⟨⟨⟨ContinuousMap.id _, fun _ ↦ rfl⟩⟩, ⟨fun s ↦ ?_⟩⟩
  have h0 : (0 : I) ∈ leftHalf := by change (0 : ℝ) < (1 : ℝ); norm_num
  have hproj := s.2 (⟨0, h0⟩, StdSimplex.single (0 : Fin 1))
  have hgt : (0 : ℝ) < ((s.1 (⟨0, h0⟩, StdSimplex.single (0 : Fin 1))).1.1 : ℝ) :=
    (s.1 (⟨0, h0⟩, StdSimplex.single (0 : Fin 1))).1.2
  have heq : (s.1 (⟨0, h0⟩, StdSimplex.single (0 : Fin 1))).1.1 = 0 := hproj
  rw [heq] at hgt
  exact lt_irrefl (0 : ℝ) hgt

/-- **Non-constant separation witness**: `singSheafFunctor ITop` maps `leftVertex` and `rightVertex`
to distinct sheaves in `Shv(ULift I; spaces)`, whose restrictions along the trivial Kan fibration
`paracompactSheafBasisRestriction ITop` recover `singBasisFunctor ITop`. -/
theorem singSheafFunctor_separates_left_right :
    (singSheafFunctor ITop).app (op ⦋0⦌) leftVertex ≠
      (singSheafFunctor ITop).app (op ⦋0⦌) rightVertex := by
  intro hEq
  have hRes := congrArg ((paracompactSheafBasisRestriction ITop).app (op ⦋0⦌)) hEq
  have hComp : ∀ v, (paracompactSheafBasisRestriction ITop).app (op ⦋0⦌)
      ((singSheafFunctor ITop).app (op ⦋0⦌) v) = (singBasisFunctor ITop).app (op ⦋0⦌) v :=
    fun v ↦ congrFun (congrArg
      (fun φ : spacesOverBaseBifibrantNerve ITop (paracompactOpens ITop) ⟶
          (paracompactBasisSheaves ITop : SSet.{1}) ↦ (φ.app (op ⦋0⦌) : _ → _))
      (singSheafFunctor_comp_restriction ITop)) v
  rw [hComp, hComp] at hRes
  obtain ⟨s⟩ := nonempty_leftVertex_at_leftOpen
  rw [hRes] at s
  exact rightVertex_sections.2.elim s

/-- Concrete witness that `paracompactSheafBasisRestriction ITop` is a trivial Kan fibration and
`paracompactBasisSheafExtension ITop` is a categorical equivalence on the unit interval `I`. -/
theorem unitInterval_basisSheafEquivalence :
    trivialKanFibrations (paracompactSheafBasisRestriction ITop) ∧
      SSet.categoricalEquivalences (paracompactBasisSheafExtension ITop) :=
  ⟨trivialKanFibrations_paracompactSheafBasisRestriction ITop,
   categoricalEquivalences_paracompactBasisSheafExtension ITop⟩

end HigherToposTheory.Examples.RelativeSingularToposCorollary
