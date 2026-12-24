module

public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
public import HigherToposTheory.Chapter6.ConnectiveObjects
public import HigherToposTheory.Chapter6.CotopologicalLocalizations
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter7.InfinityToposPoints

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter6.ProductInfinityTopos
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.AdjunctionRestriction
import HigherToposTheory.Chapter7.InfinityToposTruncatedLocality
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationMorphismColimits
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter6.HypercompletionWhitehead
import all HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# The hypercompletion as a localization

HTT Lemmas 6.5.2.10 and 6.5.2.12 and Proposition 6.5.2.13,
[pages 687-688 of the PDF](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=687)
(April 9, 2017, printed pp. 669-670). Let `X` be an ∞-topos and let `X^` be the full subcategory of
hypercomplete objects. The source shows in Proposition 6.5.2.8 that the class of `∞`-connective
morphisms is strongly saturated and of small generation, and concludes that `X^` is an accessible
left exact localization of `X`. **That conclusion is a hypothesis here**: the theorems below are
about a given functor `L : X ⟶ X^` with
`hL : IsAccessibleLeftExactLocalization (hypercompleteObjects X) L`. The module
`HigherToposTheory.Chapter7.HypercompletionExistence` proves Proposition 6.5.2.8. So such a functor
exists for every ∞-topos, and it states the results of the source without the hypothesis.

* `IsAccessibleLeftExactLocalization.isInfinityTopos`: an accessible left exact localization of an
  ∞-topos is an ∞-topos.
* `IsAccessibleLeftExactLocalization.isCotopologicalLocalization_of_isTruncatedObject`: such a
  localization is cotopological if it contains the `0`-truncated objects. So `L` inverts exactly the
  `∞`-connective morphisms, and these are strongly saturated.
* `IsAccessibleLeftExactLocalization.hypercompletion_hypercompletion_eq_top`: `X^` is hypercomplete
  (Lemma 6.5.2.12).
* `IsAccessibleLeftExactLocalization.isFinal_of_isNConnectiveObject_top`: if `L x` is
  `∞`-connective in `X^`, then it is final (Lemma 6.5.2.10).
* `isIso_geometricFunctorsHypercompletionMap`: if the ∞-topos `Y` is hypercomplete, then composition
  with the inclusion is an isomorphism `Fun_*(Y, X^) ≅ Fun_*(Y, X)` (Proposition 6.5.2.13).

Two statements do not need `L`. If `F ⊣ G` is an adjunction of ∞-categories, then the values of `G`
are hypercomplete exactly when `F` inverts the `∞`-connective morphisms
(`IsQuasicategoryLeftAdjoint.forall_mem_hypercompletion_iff`). In a hypercomplete ∞-category every
`∞`-connective object is final (`IsNConnectiveObject.isFinal_of_hypercompletion_eq_top`).

## Proof

The source proves Lemma 6.5.2.10 with truncation functors and deduces Lemma 6.5.2.12 from it, using
the hypercompletions of the slices of `X`. We go the other way and use neither. The `0`-truncated
objects of `X` are hypercomplete, so a morphism of `X^` is an effective epimorphism in `X` if it is
one in `X^`. The inclusion is left exact, so it preserves diagonals, and hence `∞`-connective
morphisms, by induction. An `∞`-connective morphism of `X` between hypercomplete objects is an
equivalence. This is Lemma 6.5.2.12, and Lemma 6.5.2.10 follows from it.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Hypercomplete objects -/

/-- The property of being hypercomplete: `x` is local for the `∞`-connective morphisms. The full
subcategory on these objects is `hypercompletion C`. -/
abbrev hypercompleteObjects (C : SSet.{u}) : ObjectProperty C.HomotopyCategory :=
  fun x ↦ LocalEquivalences.IsLocal (infinityConnectiveEdges C) (HomotopyCategory.objEquiv x)

section Locality

open LocalEquivalences

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} {G : D ⟶ C}

private theorem isIso_preHom_eEdge_iff {a b : C _⦋0⦌} (s : Edge a b) (z : C _⦋0⦌) :
    IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge s)
      (eVertex C z)) ↔
      IsIso (nativePrecomposition z (SSet.yonedaEquiv.symm s.edge)) := by
  have key (f : (Δ[1] : SSet.{u}) ⟶ C) {a b : C _⦋0⦌}
      (ha : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a)
      (hb : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b) (s : Edge a b)
      (hs : s.edge = SSet.yonedaEquiv f) :
      IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge s) (eVertex C z)) ↔
        IsIso (nativePrecomposition z f) := by
    subst ha hb
    obtain rfl : s = edgeOfSimplicialMap f := Edge.ext hs
    exact LocalizationMorphismColimits.isIso_preHom_iff z f
  exact key _ (edgeMap_source s) (edgeMap_target s) s (Equiv.apply_symm_apply _ _).symm

/-- A left adjoint inverts an edge if and only if the values of the right adjoint see the edge as
an equivalence. -/
private theorem isIso_homMk_map_iff_nativePrecomposition (adj : IsQuasicategoryLeftAdjoint F G)
    {a b : C _⦋0⦌} (s : Edge a b) : IsIso (homMk (s.map F)) ↔
      ∀ y : D _⦋0⦌, IsIso (nativePrecomposition (G.app (op ⦋0⦌) y)
        (SSet.yonedaEquiv.symm s.edge)) :=
  (LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint adj s).trans
    (forall_congr' fun _ ↦ isIso_preHom_eEdge_iff s _)

private theorem yonedaEquiv_symm_mem_infinityConnectiveEdges {C : SSet.{u}} {a b : C _⦋0⦌}
    (s : Edge a b) :
    SSet.yonedaEquiv.symm s.edge ∈ infinityConnectiveEdges C ↔ IsNConnective ⊤ s := by
  obtain ⟨e, rfl, rfl⟩ := s
  exact Iff.of_eq (congrArg (fun x ↦ IsNConnective ⊤ (Edge.mk' x)) (Equiv.apply_symm_apply _ _))

/-- Whitehead's theorem in a hypercomplete ∞-category, for an arbitrary edge. -/
private theorem isIso_homMk_of_hypercompletion_eq_top (hC : hypercompletion C = ⊤)
    {a b : C _⦋0⦌} {s : Edge a b} (hs : IsNConnective ⊤ s) : IsIso (homMk s) := by
  have h : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm s.edge)))) :=
    hypercompletion_eq_top_iff.1 hC _ ((yonedaEquiv_symm_mem_infinityConnectiveEdges s).2 hs)
  exact isIso_homMk_of_edge_eq _ s (Equiv.apply_symm_apply _ _) h

/-- The values of a right adjoint are hypercomplete if and only if the left adjoint inverts the
`∞`-connective morphisms. -/
theorem IsQuasicategoryLeftAdjoint.forall_mem_hypercompletion_iff
    (adj : IsQuasicategoryLeftAdjoint F G) :
    (∀ y : D _⦋0⦌, G.app (op ⦋0⦌) y ∈ (hypercompletion C).obj (op ⦋0⦌)) ↔
      ∀ ⦃a b : C _⦋0⦌⦄ (s : Edge a b), IsNConnective ⊤ s → IsIso (homMk (s.map F)) := by
  simp only [mem_hypercompletion_vertex_iff_nativePrecomposition]
  refine ⟨fun h a b s hs ↦ (isIso_homMk_map_iff_nativePrecomposition adj s).2 fun y ↦
    h y _ ((yonedaEquiv_symm_mem_infinityConnectiveEdges s).2 hs), fun h y f hf ↦ ?_⟩
  have := (isIso_homMk_map_iff_nativePrecomposition adj (Edge.mk' (SSet.yonedaEquiv f))).1
    (h _ hf) y
  exact (congrArg (fun g ↦ IsIso (nativePrecomposition _ g)) (Equiv.symm_apply_apply _ f)).mp this

end Locality

/-! ### Localizations which contain the discrete objects -/

section Localization

variable {X : SSet.{u + 1}} [X.Quasicategory] {P : ObjectProperty X.HomotopyCategory}
  {L : X ⟶ (fullSubcategory X P : SSet.{u + 1})}

/-- Let `P` contain the `0`-truncated objects of the ∞-topos `X`. Then a left adjoint of the
inclusion of the full subcategory on `P` inverts no monomorphisms but the equivalences. -/
theorem IsInfinityTopos.reflectsIsoOnMonomorphisms_of_isTruncatedObject
    (hX : IsInfinityTopos.{u, u + 1} X)
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X P).ι)
    (hP : ∀ T : X _⦋0⦌, IsTruncatedObject 0 T → P (HomotopyCategory.mk T)) :
    ReflectsIsoOnMonomorphisms L := by
  let : (fullSubcategory X P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  intro x y s hs hi
  have hC := hX.connectivityAmbient
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  let adj := ordinaryAdjunction η hη
  have heff : IsEffectiveEpimorphism s := by
    refine (hC.isEffectiveEpimorphism_iff_injective s).2 fun T hT φ ψ h ↦ ?_
    let T' : (fullSubcategory X P : SSet.{u + 1}) _⦋0⦌ :=
      ⟨T, (mem_fullSubcategory_obj_zero P T).2 (hP T hT)⟩
    let e (z : X _⦋0⦌) := (adj.homEquiv (HomotopyCategory.mk z) (HomotopyCategory.mk T')).symm
    refine (e y).injective ((cancel_epi (homMk (s.map L))).1 ?_)
    have h' := congrArg (e x) h
    exact (adj.homEquiv_naturality_left_symm (Y := HomotopyCategory.mk T') (homMk s) φ).symm.trans
      (h'.trans (adj.homEquiv_naturality_left_symm (Y := HomotopyCategory.mk T') (homMk s) ψ))
  exact heff.isIso_of_isTruncatedMorphism hC.exists_isInfinityColimit hs (𝟙 _) (Category.id_comp _)

/-- **Localizations containing the discrete objects are cotopological.** An accessible left exact
localization of an ∞-topos is cotopological if it contains all `0`-truncated objects. -/
theorem IsAccessibleLeftExactLocalization.isCotopologicalLocalization_of_isTruncatedObject
    (hL : IsAccessibleLeftExactLocalization P L) (hX : IsInfinityTopos.{u, u + 1} X)
    (hP : ∀ T : X _⦋0⦌, IsTruncatedObject 0 T → P (HomotopyCategory.mk T)) :
    IsCotopologicalLocalization P :=
  ⟨hX, L, hL, hX.reflectsIsoOnMonomorphisms_of_isTruncatedObject hL.adjunction hP⟩

/-! ### Accessible left exact localizations of ∞-topoi -/

/-- Let `F : C ⟶ D` have a fully faithful right adjoint `G`. If `F ≫ G` preserves the colimits of
the diagrams of shape `K`, and these exist in `C`, then `G` preserves them. -/
private theorem isColimitDiagram_comp_of_reflection {C D K : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {F : C ⟶ D} {G : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint F G)
    (hG : SimplicialMap.IsFullyFaithful G)
    (hC : ∀ d : K ⟶ C, ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hFG : ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ F ≫ G))
    {c : simplicialRightCone K ⟶ D} (hc : IsColimitDiagram c) : IsColimitDiagram (c ≫ G) := by
  obtain ⟨b, hb, hbc⟩ := hC ((simplicialRightConeDiagram.app K ≫ c) ≫ G)
  obtain ⟨-, -, -, E, hE, hE₀, -, h, h'⟩ :=
    adj.localizationColimit hG (simplicialRightConeDiagram.app K ≫ c) b hb hbc
  have hbE : AreHomotopic (b ≫ F) (SSet.ι₁ ≫ E) := by
    refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      ((congrArg functionSpaceIsoClass hE₀).symm.trans ?_)
    exact functionSpaceIsoClass_eq_of_cylinder E fun t ↦ (isIso_homMk_iff_nonempty_invStruct _).1
      ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff E).1 hE t)
  refine isColimitDiagram_comp_of_base_eq G (r := SSet.ι₁ ≫ E) h.symm hc h' ?_
  refine (isColimitDiagram_iff_of_areHomotopic (hbE.comp_right G)).1 ?_
  rw [Category.assoc]
  exact hFG b hbc

/-- **An accessible left exact localization of an ∞-topos is an ∞-topos.** This is the transitivity
of accessible left exact localizations, applied to an ∞-category of presheaves of spaces. -/
theorem IsAccessibleLeftExactLocalization.isInfinityTopos
    (hL : IsAccessibleLeftExactLocalization P L) (hX : IsInfinityTopos.{u, u + 1} X) :
    IsInfinityTopos.{u, u + 1} (fullSubcategory X P : SSet.{u + 1}) := by
  let : (fullSubcategory X P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨C, hC, L₀, R₀, hAdj, hR, hlex, κ₀, h₀⟩ := hX
  obtain ⟨κ₁, h₁⟩ := hL.accessible
  let := h₀.sourceQuasicategory
  have hκ : (max κ₀ κ₁).IsRegular := by
    rcases max_choice κ₀ κ₁ with h | h <;> rw [h]
    exacts [h₀.isRegular, h₁.isRegular]
  refine ⟨C, hC, L₀ ≫ L, (fullSubcategory X P).ι ≫ R₀,
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj hL.adjunction,
    (isFullyFaithful_fullSubcategory_ι P).comp hR, IsKappaLeftExact.comp hlex hL.leftExact,
    max κ₀ κ₁, inferInstance, inferInstance, hκ, fun hK d ↦
      h₀.exists_colimit (hK.of_le h₀.isRegular (le_max_left _ _)) d, fun hK c hc ↦ ?_⟩
  have hK₀ := hK.of_le h₀.isRegular (le_max_left _ _)
  have h := isColimitDiagram_comp_of_reflection hAdj hR (h₀.exists_colimit hK₀)
    (h₀.preserves_colimit hK₀) (h₁.preserves_colimit (hK.of_le h₁.isRegular (le_max_right _ _)) _
      (hAdj.isColimitDiagram_comp c hc))
  exact (congrArg IsColimitDiagram (show c ≫ (L₀ ≫ L) ≫ (fullSubcategory X P).ι ≫ R₀ =
    ((c ≫ L₀) ≫ L ≫ (fullSubcategory X P).ι) ≫ R₀ by simp only [Category.assoc])).mpr h

end Localization

/-! ### The hypercompletion -/

section Hypercompletion

variable {X : SSet.{u + 1}} [X.Quasicategory]
  {L : X ⟶ (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1})}

/-- A left adjoint of the inclusion of the hypercomplete objects inverts the `∞`-connective
morphisms. -/
private theorem isIso_homMk_map_of_isNConnective
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X (hypercompleteObjects X)).ι)
    {x y : X _⦋0⦌} {s : Edge x y} (hs : IsNConnective ⊤ s) : IsIso (homMk (s.map L)) :=
  let : (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  hL.forall_mem_hypercompletion_iff.1 (fun y ↦ y.2) s hs

/-- **The hypercompletion is a cotopological localization**, as soon as it is an accessible left
exact localization. -/
theorem IsAccessibleLeftExactLocalization.isCotopologicalLocalization_hypercompleteObjects
    (hL : IsAccessibleLeftExactLocalization (hypercompleteObjects X) L)
    (hX : IsInfinityTopos.{u, u + 1} X) : IsCotopologicalLocalization (hypercompleteObjects X) :=
  hL.isCotopologicalLocalization_of_isTruncatedObject hX fun T hT ↦
    (mem_fullSubcategory_obj_zero _ T).1 (hX.mem_hypercompletion_of_isTruncatedObject hT)

/-- The localization functor to the hypercomplete objects inverts exactly the `∞`-connective
morphisms. -/
theorem IsAccessibleLeftExactLocalization.isIso_homMk_map_iff_isNConnective_top
    (hL : IsAccessibleLeftExactLocalization (hypercompleteObjects X) L)
    (hX : IsInfinityTopos.{u, u + 1} X) {x y : X _⦋0⦌} (s : Edge x y) :
    IsIso (homMk (s.map L)) ↔ IsNConnective ⊤ s :=
  ⟨(hL.isCotopologicalLocalization_iff_isNConnective hX).1
    (hL.isCotopologicalLocalization_hypercompleteObjects hX) s,
    isIso_homMk_map_of_isNConnective hL.adjunction⟩

/-- The `∞`-connective morphisms are the morphisms which all hypercomplete objects see as
equivalences. -/
theorem IsAccessibleLeftExactLocalization.infinityConnectiveEdges_eq_arrowsInvertedBy
    (hL : IsAccessibleLeftExactLocalization (hypercompleteObjects X) L)
    (hX : IsInfinityTopos.{u, u + 1} X) :
    infinityConnectiveEdges X = arrowsInvertedBy (hypercompleteObjects X) := by
  let : (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  refine Set.Subset.antisymm (fun f hf z hz ↦ hz f hf) fun f hf ↦ ?_
  refine (hL.isIso_homMk_map_iff_isNConnective_top hX (Edge.mk' (SSet.yonedaEquiv f))).1
    ((isIso_homMk_map_iff_nativePrecomposition hL.adjunction _).2 fun y ↦ ?_)
  refine (congrArg (fun g ↦ IsIso (LocalEquivalences.nativePrecomposition _ g))
    (Equiv.symm_apply_apply _ f)).mpr ?_
  exact (LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge _ f).2
    (hf _ ((mem_fullSubcategory_obj_zero _ _).1 y.2))

/-- **HTT Proposition 6.5.2.8**, the first half, for a given accessible left exact localization
functor onto the hypercomplete objects: the `∞`-connective morphisms are strongly saturated. -/
theorem IsAccessibleLeftExactLocalization.isStronglySaturated_infinityConnectiveEdges
    (hL : IsAccessibleLeftExactLocalization (hypercompleteObjects X) L)
    (hX : IsInfinityTopos.{u, u + 1} X) :
    LocalEquivalences.IsStronglySaturated.{u + 1, u} (infinityConnectiveEdges X) := by
  rw [hL.infinityConnectiveEdges_eq_arrowsInvertedBy hX]
  refine isStronglySaturated_arrowsInvertedBy (fun {K} _ d ↦ ?_) _
  obtain ⟨C, _, L₀, R₀, hAdj, hR, -⟩ := hX
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  refine IsLocalizationFunctor.hasColimitsOfShape ⟨R₀, hAdj, hR⟩ (fun p ↦ ?_) d
  obtain ⟨c, hc, hcol⟩ := exists_colimitDiagram_functorSpaces (p ≫ e.hom)
  refine ⟨c ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hcol⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv) hc).trans
    ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) e.hom_inv_id).trans (Category.comp_id p))))

/-- If the ∞-topos `X` is hypercomplete, then the full subcategory of hypercomplete objects is an
accessible left exact localization of `X`. -/
theorem IsInfinityTopos.exists_isAccessibleLeftExactLocalization_hypercompleteObjects
    (hX : IsInfinityTopos.{u, u + 1} X) (h : hypercompletion X = ⊤) :
    ∃ L : X ⟶ (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1}),
      IsAccessibleLeftExactLocalization (hypercompleteObjects X) L := by
  let : (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let i : (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1}) ⟶ X :=
    hypercompletionInclusion X
  have : IsIso i := isIso_hypercompletionInclusion_iff.2 (hypercompletion_eq_top_iff.1 h)
  refine ⟨inv i, adjunction_of_iso (asIso i).symm, isLeftExact_of_isIso _, ?_⟩
  obtain ⟨C, _, L₀, R₀, hAdj, hR, -, κ, hκ⟩ := hX
  let := hκ.sourceQuasicategory
  refine ⟨κ, inferInstance, inferInstance, hκ.isRegular, fun hK d ↦
    IsLocalizationFunctor.hasColimitsOfShape ⟨R₀, hAdj, hR⟩ (hκ.exists_colimit hK) d,
    fun _ c hc ↦ ?_⟩
  exact (congrArg IsColimitDiagram (show c ≫ inv i ≫ i = c by simp)).mpr hc

/-- An object which is `∞`-connective in a hypercomplete ∞-category is final. -/
theorem IsNConnectiveObject.isFinal_of_hypercompletion_eq_top {C : SSet.{u}} [C.Quasicategory]
    (hC : hypercompletion C = ⊤) {x : C _⦋0⦌} (hx : IsNConnectiveObject ⊤ x) : IsFinal C x := by
  obtain ⟨t, f, ht, hf⟩ := isNConnectiveObject_iff_exists.1 hx
  have := isIso_homMk_of_hypercompletion_eq_top hC hf
  exact (isTruncatedObject_neg_two_iff_isFinal x).1 ((isTruncatedObject_iff_of_iso
    (asIso (homMk f)) (-2)).2 ((isTruncatedObject_neg_two_iff_isFinal t).2 ht))

private theorem isLeftExact_fullSubcategory_ι {P : ObjectProperty X.HomotopyCategory}
    {L : X ⟶ (fullSubcategory X P : SSet.{u + 1})}
    (hL : IsAccessibleLeftExactLocalization P L) (hX : IsInfinityTopos.{u, u + 1} X) :
    IsLeftExact (fullSubcategory X P).ι := by
  let : (fullSubcategory X P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun J hJ p ↦ ?_)]
  · exact fun J _ p hp ↦ hL.adjunction.isLimitDiagram_comp p hp
  · obtain ⟨q, hq, hlim⟩ := (hL.isInfinityTopos hX).connectivityAmbient.exists_isLimitDiagram J p
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
      (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]

/-- A left exact functor which preserves effective epimorphisms preserves `∞`-connective
morphisms. -/
private theorem isNConnective_top_map_of_isEffectiveEpimorphism {C D : SSet.{u}}
    (hC : ConnectivityAmbient C) (hD : ConnectivityAmbient D) {F : C ⟶ D} (hF : IsLeftExact F)
    (h : ∀ ⦃x y : C _⦋0⦌⦄ (f : Edge x y), IsEffectiveEpimorphism f →
      IsEffectiveEpimorphism (f.map F)) {x y : C _⦋0⦌} {f : Edge x y} (hf : IsNConnective ⊤ f) :
    IsNConnective ⊤ (f.map F) := by
  refine isNConnective_top_iff'.2 fun m ↦ ?_
  induction m generalizing x y with
  | zero => exact (isNConnective_zero_iff _).2 (h f hf.1)
  | succ m ih =>
    obtain ⟨q, κ, hκ, hlim⟩ := exists_diagonal hC f
    exact (isNConnective_map_diagonal hD hC.quasicategory hF hκ hlim m).2
      ⟨h f hf.1, ih (hC.isNConnective_top_diagonal hf hκ hlim)⟩

/-- Let the full subcategory on `P` be an accessible left exact localization of the ∞-topos `X`
which contains the `0`-truncated objects. Then its `∞`-connective morphisms are `∞`-connective
in `X`. -/
theorem IsAccessibleLeftExactLocalization.isNConnective_top_map_ι
    {P : ObjectProperty X.HomotopyCategory} {L : X ⟶ (fullSubcategory X P : SSet.{u + 1})}
    (hL : IsAccessibleLeftExactLocalization P L) (hX : IsInfinityTopos.{u, u + 1} X)
    (hP : ∀ T : X _⦋0⦌, IsTruncatedObject 0 T → P (HomotopyCategory.mk T))
    {x y : (fullSubcategory X P : SSet.{u + 1}) _⦋0⦌} {s : Edge x y} (hs : IsNConnective ⊤ s) :
    IsNConnective ⊤ (s.map (fullSubcategory X P).ι) := by
  let : (fullSubcategory X P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  have hY := (hL.isInfinityTopos hX).connectivityAmbient
  have hX' := hX.connectivityAmbient
  refine isNConnective_top_map_of_isEffectiveEpimorphism hY hX'
    (isLeftExact_fullSubcategory_ι hL hX) (fun a b f hf ↦ ?_) hs
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  refine (hX'.isEffectiveEpimorphism_iff_injective _).2 fun T hT φ ψ h ↦ ?_
  let T' : (fullSubcategory X P : SSet.{u + 1}) _⦋0⦌ :=
    ⟨T, (mem_fullSubcategory_obj_zero P T).2 (hP T hT)⟩
  let I := mapHomotopyCategory (fullSubcategory X P).ι
  obtain ⟨φ', rfl⟩ : ∃ φ' : HomotopyCategory.mk b ⟶ HomotopyCategory.mk T', I.map φ' = φ :=
    ⟨_, ff.map_preimage (X := HomotopyCategory.mk b) (Y := HomotopyCategory.mk T') φ⟩
  obtain ⟨ψ', rfl⟩ : ∃ ψ' : HomotopyCategory.mk b ⟶ HomotopyCategory.mk T', I.map ψ' = ψ :=
    ⟨_, ff.map_preimage (X := HomotopyCategory.mk b) (Y := HomotopyCategory.mk T') ψ⟩
  exact congrArg I.map ((hY.isEffectiveEpimorphism_iff_injective f).1 hf T'
    (IsTruncatedObject.of_fullSubcategory hT) (ff.map_injective
      ((I.map_comp (homMk f) φ').trans (h.trans (I.map_comp (homMk f) ψ').symm))))

/-- **HTT Lemma 6.5.2.12**, for a given left adjoint of the inclusion of the hypercomplete objects:
the hypercompletion of an ∞-topos is hypercomplete. -/
theorem IsAccessibleLeftExactLocalization.hypercompletion_hypercompletion_eq_top
    (hL : IsAccessibleLeftExactLocalization (hypercompleteObjects X) L)
    (hX : IsInfinityTopos.{u, u + 1} X) :
    hypercompletion (hypercompletion X : SSet.{u + 1}) = ⊤ := by
  let : (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  change hypercompletion (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1}) = ⊤
  refine hypercompletion_eq_top_iff.2 fun f hf ↦ ?_
  have hι := hL.isNConnective_top_map_ι hX (fun T hT ↦
    (mem_fullSubcategory_obj_zero _ T).1 (hX.mem_hypercompletion_of_isTruncatedObject hT)) hf
  have hi := isIso_homMk_map_of_isNConnective hL.adjunction hι
  -- The counit is an equivalence because the inclusion is fully faithful.
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL.adjunction
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (hypercompleteObjects X)).ordinary
  let := ff.full
  let := ff.faithful
  exact ((NatIso.isIso_map_iff (asIso (ordinaryAdjunction η hη).counit) _)).1 hi

/-- **HTT Lemma 6.5.2.10**, for a given left adjoint `L` of the inclusion of the hypercomplete
objects: if `L x` is an `∞`-connective object of the hypercompletion, then it is final. -/
theorem IsAccessibleLeftExactLocalization.isFinal_of_isNConnectiveObject_top
    (hL : IsAccessibleLeftExactLocalization (hypercompleteObjects X) L)
    (hX : IsInfinityTopos.{u, u + 1} X) {x : X _⦋0⦌}
    (hx : IsNConnectiveObject ⊤ (L.app (op ⦋0⦌) x)) :
    IsFinal (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1}) (L.app (op ⦋0⦌) x) :=
  let : (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  IsNConnectiveObject.isFinal_of_hypercompletion_eq_top
    (C := (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1}))
    (hL.hypercompletion_hypercompletion_eq_top hX) hx

end Hypercompletion

/-! ### The universal property -/

/-- **HTT Definition 6.3.1.10.** The full subcategory `Fun_*(Y, X)` of `Fun(Y, X)` on the geometric
morphisms, that is, on the functors with a left exact left adjoint. For ∞-topoi see
`mem_geometricFunctors_iff_exists_geometricMorphism`. -/
@[expose] def geometricFunctors (Y X : SSet.{u}) : ((ihom Y).obj X).Subcomplex :=
  fullSubcategory ((ihom Y).obj X) fun p ↦ ∃ F : X ⟶ Y, IsQuasicategoryLeftAdjoint F
    ((functionSpaceVertexEquiv Y X).symm (HomotopyCategory.objEquiv p)) ∧ IsLeftExact F

theorem functionSpaceVertexEquiv_mem_geometricFunctors_iff {Y X : SSet.{u}} (G : Y ⟶ X) :
    functionSpaceVertexEquiv Y X G ∈ (geometricFunctors Y X).obj (op ⦋0⦌) ↔
      ∃ F : X ⟶ Y, IsQuasicategoryLeftAdjoint F G ∧ IsLeftExact F := by
  refine (mem_fullSubcategory_obj_zero _ _).trans (exists_congr fun F ↦ and_congr_left' ?_)
  exact Iff.of_eq (congrArg (IsQuasicategoryLeftAdjoint F) (Equiv.symm_apply_apply _ G))

/-- The objects of `Fun_*(Y, X)` are the pushforward functors of the geometric morphisms from `Y`
to `X`. -/
theorem mem_geometricFunctors_iff_exists_geometricMorphism {Y X : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X) (G : Y ⟶ X) :
    functionSpaceVertexEquiv Y X G ∈ (geometricFunctors Y X).obj (op ⦋0⦌) ↔
      ∃ f : GeometricMorphism.{u, u + 1} Y X, f.pushforward = G := by
  rw [functionSpaceVertexEquiv_mem_geometricFunctors_iff]
  exact ⟨fun ⟨F, h, h'⟩ ↦ ⟨⟨hY, hX, G, F, h, h'⟩, rfl⟩, fun ⟨f, hf⟩ ↦
    ⟨f.inverseImage, hf ▸ f.adjunction, f.leftExact⟩⟩

section UniversalProperty

variable {X : SSet.{u + 1}} [X.Quasicategory]
  {L : X ⟶ (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1})}

omit [X.Quasicategory] in
/-- Composition with the inclusion of the hypercompletion preserves geometric morphisms. -/
private theorem range_geometricFunctors_le
    (hL : IsAccessibleLeftExactLocalization (hypercompleteObjects X) L) (Y : SSet.{u + 1}) :
    Subcomplex.range ((geometricFunctors Y (hypercompletion X : SSet.{u + 1})).ι ≫
      (ihom Y).map (hypercompletionInclusion X)) ≤ geometricFunctors Y X := by
  refine range_le_fullSubcategory_of_vertices _ _ ?_
  rintro ⟨z, hz⟩
  obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv Y _).surjective z
  obtain ⟨F, hF, hF'⟩ := (functionSpaceVertexEquiv_mem_geometricFunctors_iff G).1 hz
  refine ⟨L ≫ F, ?_, IsKappaLeftExact.comp hL.leftExact hF'⟩
  exact (congrArg (IsQuasicategoryLeftAdjoint (L ≫ F)) ((Equiv.symm_apply_eq _).2
    (functionSpaceVertexEquiv_post G (hypercompletionInclusion X)))).mpr
      (isQuasicategoryLeftAdjoint_comp _ _ _ _ hL.adjunction hF)

/-- Composition with the inclusion of the hypercompletion `X^`, as a functor from `Fun_*(Y, X^)` to
`Fun_*(Y, X)`. -/
def geometricFunctorsHypercompletionMap
    (hL : IsAccessibleLeftExactLocalization (hypercompleteObjects X) L) (Y : SSet.{u + 1}) :
    (geometricFunctors Y (hypercompletion X : SSet.{u + 1}) : SSet.{u + 1}) ⟶
      (geometricFunctors Y X : SSet.{u + 1}) :=
  Subcomplex.lift ((geometricFunctors Y (hypercompletion X : SSet.{u + 1})).ι ≫
    (ihom Y).map (hypercompletionInclusion X)) (range_geometricFunctors_le hL Y)

omit [X.Quasicategory] in
@[reassoc]
theorem geometricFunctorsHypercompletionMap_ι
    (hL : IsAccessibleLeftExactLocalization (hypercompleteObjects X) L) (Y : SSet.{u + 1}) :
    geometricFunctorsHypercompletionMap hL Y ≫ (geometricFunctors Y X).ι =
      (geometricFunctors Y (hypercompletion X : SSet.{u + 1})).ι ≫
        (ihom Y).map (hypercompletionInclusion X) :=
  Subcomplex.lift_ι _ _

/-- **HTT Proposition 6.5.2.13**, for a given accessible left exact localization functor onto the
hypercomplete objects. If the ∞-topos `Y` is hypercomplete, then composition with the inclusion
`X^ ⊆ X` is an isomorphism of simplicial sets `Fun_*(Y, X^) ≅ Fun_*(Y, X)`. -/
theorem isIso_geometricFunctorsHypercompletionMap
    (hL : IsAccessibleLeftExactLocalization (hypercompleteObjects X) L)
    (hX : IsInfinityTopos.{u, u + 1} X) {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y)
    (hY' : hypercompletion Y = ⊤) : IsIso (geometricFunctorsHypercompletionMap hL Y) := by
  let := hY.quasicategory_carrier
  let i := hypercompletionInclusion X
  let j := (ihom Y).map i
  let Φ := geometricFunctorsHypercompletionMap hL Y
  have hΦ : Φ ≫ (geometricFunctors Y X).ι = (geometricFunctors Y _).ι ≫ j :=
    geometricFunctorsHypercompletionMap_ι hL Y
  have hj : Mono j := inferInstance
  have hmono : Mono Φ := mono_of_mono_fac hΦ
  have hepi : Epi Φ := by
    refine (NatTrans.epi_iff_epi_app Φ).2 fun d ↦ (epi_iff_surjective _).2 ?_
    rintro ⟨z, hz⟩
    -- A geometric morphism from `Y` to `X` takes values in the hypercomplete objects.
    have hz' : z ∈ (fullVertexImage j).obj d := by
      intro v
      obtain ⟨F, hF, hF'⟩ := hz v
      let G := (functionSpaceVertexEquiv Y X).symm (((ihom Y).obj X).map v.op z)
      have hG : ∀ y : Y _⦋0⦌, G.app (op ⦋0⦌) y ∈ (hypercompletion X).obj (op ⦋0⦌) :=
        hF.forall_mem_hypercompletion_iff.2 fun a b s hs ↦
          isIso_homMk_of_hypercompletion_eq_top hY' (isNConnective_top_map
            hX.connectivityAmbient hY.connectivityAmbient hF hF' hs)
      let G' : Y ⟶ (hypercompletion X : SSet.{u + 1}) := Subcomplex.lift G
        (range_le_fullSubcategory_of_vertices _ G fun y ↦
          (mem_fullSubcategory_obj_zero _ _).1 (hG y))
      refine ⟨functionSpaceVertexEquiv Y _ G', (functionSpaceVertexEquiv_post G' i).trans ?_⟩
      exact (congrArg (functionSpaceVertexEquiv Y X) (Subcomplex.lift_ι _ _)).trans
        (Equiv.apply_symm_apply _ _)
    have hsurj : Function.Surjective ((toFullVertexImage j).app d) := by
      have : IsIso (toFullVertexImage j) :=
        isIso_toFullVertexImage_ihom_fullSubcategory Y (hypercompleteObjects X)
      have : IsIso ((toFullVertexImage j).app d) := NatIso.isIso_app_of_isIso _ d
      exact (epi_iff_surjective _).1 inferInstance
    obtain ⟨z', h⟩ := hsurj ⟨z, hz'⟩
    have h' : j.app d z' = z := (ConcreteCategory.congr_hom
      (congr_app (toFullVertexImage_ι j) d) z').symm.trans (congrArg Subtype.val h)
    refine ⟨⟨z', fun v ↦ ?_⟩, Subtype.ext h'⟩
    obtain ⟨F, hF, hF'⟩ := hz v
    let w := ((ihom Y).obj (hypercompletion X : SSet.{u + 1})).map v.op z'
    let G' := (functionSpaceVertexEquiv Y _).symm w
    have hG' : (functionSpaceVertexEquiv Y X).symm (((ihom Y).obj X).map v.op z) = G' ≫ i := by
      refine (Equiv.symm_apply_eq _).2 (Eq.trans ?_ (functionSpaceVertexEquiv_post G' i))
      rw [Equiv.apply_symm_apply, ← h']
      exact (NatTrans.naturality_apply j v.op z').symm
    have hadj : IsQuasicategoryLeftAdjoint F (G' ≫ i) := hG' ▸ hF
    exact ⟨i ≫ F, hadj.restrict, IsKappaLeftExact.comp (isLeftExact_fullSubcategory_ι hL hX) hF'⟩
  exact isIso_of_mono_of_epi Φ

end UniversalProperty

end

end HigherToposTheory
