module

public import HigherToposTheory.Chapter5.LocalizationLeftAdjoints
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter6.SlicePresentability

import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import all HigherToposTheory.Chapter5.IndKanExtension
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter6.CompactSubobjectStability

/-!
# Accessible localizations and small sets of generating arrows

[HTT, Proposition 5.5.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=491)
(April 9, 2017 version, printed pp. 473-476). Let `L : C ⟶ C` be a localization functor, in the
sense of `IsLocalizationEndofunctor`, and let `S = invertedArrows L` be the class of arrows of `C`
sent by `L` to equivalences.

* Clause (1), `IsLocalizationEndofunctor.isLocal_invertedArrows_iff`: an object is `S`-local
  exactly when it lies in the essential image of `L`.
* Clause (2), `IsLocalizationEndofunctor.isLocalEquivalence_invertedArrows_iff`: the
  `S`-equivalences are exactly the elements of `S`.
  The same holds for the `S₀`-equivalences when `S₀ ⊆ S` has the same local objects
  (`IsLocalizationEndofunctor.isLocalEquivalence_iff_mem_invertedArrows`).
* Clause (3), (ii) ⇔ (iii), `IsLocalizationEndofunctor.exists_isKappaContinuousOfSize_iff`: for
  accessible `C`, the functor `L : C ⟶ C` is accessible exactly when some small subset `S₀ ⊆ S`
  has the property that every `S₀`-local object is `S`-local.

The last equivalence is also stated for an adjunction `L ⊣ G` with `G` fully faithful
(`IsQuasicategoryLeftAdjoint.exists_isKappaContinuousOfSize_comp_iff`) and, in one direction, for a
reflective full subcategory as a small family of arrows with the locality condition of
`LocalizationLeftAdjoints` (`exists_small_family_isLocal_iff_of_reflective`).

Accessibility of `C` is `IsAccessibleQuasicategory`, the compact generation form of HTT Proposition
5.4.2.2 (3), and accessibility of `L` is preservation of small `κ`-filtered colimits for some small
regular `κ`, as in HTT Definition 5.4.2.5. Condition (i) of clause (3), accessibility of the
essential image, is added in `IsLocalizationEndofunctor.isIndAccessible_tfae`
(`Chapter6/LiteralAccessibility`), which states clause (3) with HTT Definition 5.4.2.1.

For (ii) ⇒ (iii) take `κ` such that `C` is `κ`-accessible and `L` preserves `κ`-filtered colimits.
The units `x ⟶ L x` at a small set of generators form `S₀`. For fixed `z`, the arrows inverted by
`Map(-, z)` are closed under colimits, so an `S₀`-local `z` is local for every unit, in particular
for `z ⟶ L z`, which is then an equivalence. For (iii) ⇒ (ii) take `κ` such that all sources and
targets of arrows in `S₀` are `κ`-compact. Then the local objects are closed under `κ`-filtered
colimits, which gives the continuity of `L`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

open LocalEquivalences

noncomputable section

variable {C D : SSet.{u}}

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex
local notation "preHom" => eHomWhiskerRight H
local notation "postHom" => eHomWhiskerLeft H
local notation "ho" => SSet.HomotopyCategory.homMk
local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-- Evaluating a transposed arrow diagram at a vertex. The same computation is private in
`ArrowsInvertedByObjects`. -/
private theorem edgeOfArrowVertex_curry {K : SSet.{u}} (T : (Δ[1] : SSet.{u}) ⊗ K ⟶ C)
    (x : K _⦋0⦌) : edgeOfArrowVertex ((curry T).app (op ⦋0⦌) x) =
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x) ≫ T := by
  unfold edgeOfArrowVertex
  rw [show SSet.yonedaEquiv.symm ((curry T).app (op ⦋0⦌) x) = SSet.const x ≫ curry T by
      rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero],
    uncurry_natural_left, uncurry_curry, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerLeft, SSet.comp_const]

/-! ### Edges seen as equivalences by an object -/

/-- Locality of `z` for an edge, in the enriched homotopy category. -/
private theorem representedEdge_iff [C.Quasicategory] (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C)
    {a b : C _⦋0⦌} (e : Edge a b) (he : SSet.yonedaEquiv f = e.edge) :
    IsEquivalenceEdge (representedEdge z f) ↔ IsIso (preHom (eEdge e) (eVertex C z)) := by
  rw [← isIso_nativePrecomposition_iff_representedEdge,
    isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight]
  have ha : f.app (op ⦋0⦌) (iv 0) = a := by
    have := edgeMap_source e
    rwa [← he, Equiv.symm_apply_apply] at this
  have hb : f.app (op ⦋0⦌) (iv 1) = b := by
    have := edgeMap_target e
    rwa [← he, Equiv.symm_apply_apply] at this
  subst ha hb
  obtain rfl : edgeOfSimplicialMap f = e := Edge.ext he
  exact iff_of_eq (congrArg (fun p ↦ IsIso (preHom (ForgetEnrichment.homOf H p) (eVertex C z)))
    (homotopyEnrichmentEdge_raw f).symm)

private theorem mem_invertedArrows_iff [D.Quasicategory] {L : C ⟶ D} (f : (Δ[1] : SSet.{u}) ⟶ C)
    {a b : C _⦋0⦌} (e : Edge a b) (he : SSet.yonedaEquiv f = e.edge) :
    f ∈ invertedArrows L ↔ IsIso (eEdge (e.map L)) := by
  refine Iff.trans ?_ (isIso_eEdge_iff (e.map L)).symm
  have h : (SSet.yonedaEquiv (f ≫ L)) = (e.map L).edge := by
    rw [SSet.yonedaEquiv_comp, he, Edge.map_edge]
  let e' := Edge.mk' (SSet.yonedaEquiv (f ≫ L))
  exact (isIso_homMk_iff_nonempty_invStruct e').symm.trans
    ⟨isIso_homMk_of_edge_eq e' (e.map L) h, isIso_homMk_of_edge_eq (e.map L) e' h.symm⟩

/-! ### Clauses (1) and (2) -/

section Unit

variable [C.Quasicategory] {L : C ⟶ C}

omit [C.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the unit in the homotopy category. -/
private theorem unit_naturality (η : LocalizationUnit L) {a b : C _⦋0⦌} (e : Edge a b) :
    eEdge e ≫ eEdge (η.app b) = eEdge (η.app a) ≫ eEdge (e.map L) := by
  apply (eHomEquiv H).injective
  refine (EnrichedEquivalence.postcomp H (eEdge e) (eEdge (η.app b))).symm.trans
    (Eq.trans ?_ (EnrichedEquivalence.precomp H (eEdge (η.app a)) (eEdge (e.map L))))
  change homotopyEnrichmentEdge e ≫ _ = homotopyEnrichmentEdge (e.map L) ≫ _
  rw [preHom_naturality, ← homotopyEnrichmentEdge_map]
  exact (Category.assoc _ _ _).symm

omit [C.Quasicategory] in
private theorem preHom_unit_naturality (η : LocalizationUnit L) {a b : C _⦋0⦌} (e : Edge a b)
    (z : C _⦋0⦌) : preHom (eEdge (η.app b)) (eVertex C z) ≫ preHom (eEdge e) (eVertex C z) =
      preHom (eEdge (e.map L)) (eVertex C z) ≫ preHom (eEdge (η.app a)) (eVertex C z) := by
  rw [← eHomWhiskerRight_comp, ← eHomWhiskerRight_comp, unit_naturality]

private theorem unit_mem_invertedArrows {η : LocalizationUnit L} (hη : η.HasInvertibleWhiskerings)
    (x : C _⦋0⦌) : SSet.yonedaEquiv.symm (η.app x).edge ∈ invertedArrows L :=
  (mem_invertedArrows_iff _ (η.app x) (Equiv.apply_symm_apply _ _)).2
    ((isIso_eEdge_iff _).2 (hη x).1)

private theorem isIso_preHom_of_mem {η : LocalizationUnit L} (hη : η.HasInvertibleWhiskerings)
    {a b : C _⦋0⦌} (e : Edge a b) [IsIso (eEdge (e.map L))] {z : C _⦋0⦌}
    (hz : essentialImageProperty L (SSet.HomotopyCategory.mk z)) :
    IsIso (preHom (eEdge e) (eVertex C z)) := by
  have ha := isIso_preHom_of_localizationMorphism _ _ (η.isLocalizationMorphism_app hη a) z hz
  have hb := isIso_preHom_of_localizationMorphism _ _ (η.isLocalizationMorphism_app hη b) z hz
  have := isIso_preHom (eEdge (e.map L)) (eVertex C z)
  exact IsIso.of_isIso_fac_left (preHom_unit_naturality η e z)

/-- If `Map(L z, z) ⟶ Map(z, z)` is an equivalence, then so is the unit `z ⟶ L z`. -/
private theorem mem_essImage_of_isIso_preHom {η : LocalizationUnit L}
    (hη : η.HasInvertibleWhiskerings) (z : C _⦋0⦌)
    [IsIso (preHom (eEdge (η.app z)) (eVertex C z))] :
    essentialImageProperty L (SSet.HomotopyCategory.mk z) := by
  have := isIso_preHom_of_localizationMorphism _ _ (η.isLocalizationMorphism_app hη z)
    (L.app (op ⦋0⦌) z) ⟨SSet.HomotopyCategory.mk z, ⟨Iso.refl _⟩⟩
  have := (isIso_eEdge_iff (η.app z)).1 (isIso_of_preHom (eEdge (η.app z)))
  exact ⟨SSet.HomotopyCategory.mk z, ⟨(asIso (ho (η.app z))).symm⟩⟩

private theorem isLocal_iff_of_unit {η : LocalizationUnit L} (hη : η.HasInvertibleWhiskerings)
    (z : C _⦋0⦌) :
    IsLocal (invertedArrows L) z ↔ essentialImageProperty L (SSet.HomotopyCategory.mk z) := by
  constructor
  · intro hz
    have h₁ := (representedEdge_iff z _ (η.app z) (Equiv.apply_symm_apply _ _)).1
      (hz _ (unit_mem_invertedArrows hη z))
    exact mem_essImage_of_isIso_preHom hη z
  · intro hz f hf
    let e := edgeOfSimplicialMap f
    have := (mem_invertedArrows_iff f e rfl).1 hf
    exact (representedEdge_iff z f e rfl).2 (isIso_preHom_of_mem hη e hz)

/-- **HTT Proposition 5.5.4.2 (1).** For a localization functor `L : C ⟶ C`, the objects local for
the arrows inverted by `L` are those in the essential image of `L`. -/
theorem IsLocalizationEndofunctor.isLocal_invertedArrows_iff (hL : IsLocalizationEndofunctor L)
    (z : C _⦋0⦌) :
    IsLocal (invertedArrows L) z ↔ essentialImageProperty L (SSet.HomotopyCategory.mk z) := by
  obtain ⟨η, hη⟩ := ((localizationUnitCriterion L).out 1 3).1 hL
  exact isLocal_iff_of_unit hη z

/-- **HTT Proposition 5.5.4.2 (2).** For a localization functor `L : C ⟶ C`, every equivalence local
for the arrows inverted by `L` is itself inverted by `L`. The converse holds by definition. -/
theorem IsLocalizationEndofunctor.isLocalEquivalence_invertedArrows_iff
    (hL : IsLocalizationEndofunctor L) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsLocalEquivalence (invertedArrows L) f ↔ f ∈ invertedArrows L := by
  obtain ⟨η, hη⟩ := ((localizationUnitCriterion L).out 1 3).1 hL
  refine ⟨fun hf ↦ ?_, fun hf z hz ↦ hz f hf⟩
  let e := edgeOfSimplicialMap f
  have key (x : C _⦋0⦌) : IsIso (preHom (eEdge (e.map L)) (eVertex C (L.app (op ⦋0⦌) x))) := by
    let z := L.app (op ⦋0⦌) x
    have hz : essentialImageProperty L (SSet.HomotopyCategory.mk z) :=
      ⟨SSet.HomotopyCategory.mk x, ⟨Iso.refl _⟩⟩
    have he := (representedEdge_iff z f e rfl).1 (hf z ((isLocal_iff_of_unit hη z).2 hz))
    have ha := isIso_preHom_of_localizationMorphism _ _
      (η.isLocalizationMorphism_app hη (f.app (op ⦋0⦌) (iv 0))) z hz
    have hb := isIso_preHom_of_localizationMorphism _ _
      (η.isLocalizationMorphism_app hη (f.app (op ⦋0⦌) (iv 1))) z hz
    exact IsIso.of_isIso_fac_right (preHom_unit_naturality η e z).symm
  have := key (f.app (op ⦋0⦌) (iv 0))
  have := key (f.app (op ⦋0⦌) (iv 1))
  exact (mem_invertedArrows_iff f e rfl).2 (isIso_of_preHom (eEdge (e.map L)))

/-- If a set `S₀` of arrows inverted by a localization functor `L` detects the local objects, then
the `S₀`-equivalences are exactly the arrows inverted by `L`. -/
theorem IsLocalizationEndofunctor.isLocalEquivalence_iff_mem_invertedArrows
    (hL : IsLocalizationEndofunctor L) {S₀ : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hS₀ : S₀ ⊆ invertedArrows L) (h : ∀ z, IsLocal S₀ z → IsLocal (invertedArrows L) z)
    (f : (Δ[1] : SSet.{u}) ⟶ C) : IsLocalEquivalence S₀ f ↔ f ∈ invertedArrows L := by
  rw [← hL.isLocalEquivalence_invertedArrows_iff]
  exact ⟨fun hf z hz ↦ hf z fun g hg ↦ hz g (hS₀ hg), fun hf z hz ↦ hf z (h z hz)⟩

/-! ### Accessible localizations are generated by a small set of arrows -/

/-- The unit as a functor to the arrow category. -/
private def unitArrow (η : LocalizationUnit L) : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry ((β_ (Δ[1] : SSet.{u}) C).hom ≫ η.h)

omit [C.Quasicategory] in
private theorem edgeOfArrowVertex_unitArrow (η : LocalizationUnit L) (x : C _⦋0⦌) :
    edgeOfArrowVertex ((unitArrow η).app (op ⦋0⦌) x) = SSet.yonedaEquiv.symm (η.app x).edge := by
  rw [unitArrow, edgeOfArrowVertex_curry, LocalizationUnit.app,
    simplicialHomotopy_component_yoneda, ← Category.assoc]
  congr 1

omit [C.Quasicategory] in
private theorem unitArrow_eval (η : LocalizationUnit L) (i : Fin 2) :
    unitArrow η ≫ evalAtVertex (iv i) C = if i = 0 then 𝟙 C else L := by
  rw [comp_evalAtVertex, unitArrow, uncurry_curry, ← Category.assoc]
  fin_cases i
  · exact η.h₀
  · exact η.h₁

/-- If the units at the values of a `κ`-filtered diagram are inverted by `Map(-, z)`, then so is the
unit at its colimit. -/
private theorem isIso_preHom_unit_apex {η : LocalizationUnit L} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (hL : IsSmallKappaContinuous.{u, v, w} L κ)
    {K : SSet.{u}} [FunctorToTypes.Small.{w} K] (hK : IsKappaFiltered K κ)
    {c : simplicialRightCone K ⟶ C} (hc : IsColimitDiagram c) (z : C _⦋0⦌)
    (h : ∀ k : K _⦋0⦌, IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm
      (η.app ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)).edge))) :
    IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm
      (η.app (c.app (op ⦋0⦌) (simplicialRightConeVertex K))).edge)) := by
  have hval (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      IsColimitDiagram ((c ≫ unitArrow η) ≫ evalAtVertex v C) := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    refine Eq.mpr (congrArg (IsColimitDiagram (K := K))
      ((Category.assoc _ _ _).trans (congrArg (c ≫ ·) (unitArrow_eval η i)))) ?_
    fin_cases i
    · exact Eq.mpr (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)) hc
    · exact hL.preserves_colimit hK c hc
  have hq : IsColimitDiagram (c ≫ unitArrow η) :=
    (isColimitDiagram_functorSimplicialSet_iff _ fun v ↦
      ⟨_, (Category.assoc _ _ _).symm, hval v⟩).2 hval
  have := representedEquivalences_colimit z (fun p ↦ hC.exists_colimit hK p) hq fun k ↦ by
    have := h k
    rw [← edgeOfArrowVertex_unitArrow] at this
    exact this
  rw [← edgeOfArrowVertex_unitArrow]
  exact this

/-- HTT Proposition 5.5.4.2 (3), (ii) ⇒ (iii), at a cardinal `κ` for which `C` is `κ`-accessible and
`L` is `κ`-continuous. The generating arrows are the units at the generators of `C`. -/
private theorem exists_small_generators_of_unit {η : LocalizationUnit L}
    (hη : η.HasInvertibleWhiskerings) {κ : Cardinal.{v}}
    (hC : IsKappaAccessibleQuasicategory.{u, v, w} C κ)
    (hL : IsSmallKappaContinuous.{u, v, w} L κ) :
    ∃ S₀ : Set ((Δ[1] : SSet.{u}) ⟶ C), S₀ ⊆ invertedArrows L ∧ Small.{w} S₀ ∧
      ∀ z, IsLocal S₀ z → IsLocal (invertedArrows L) z := by
  obtain ⟨hCol, B, -, hB, g, -, -, hgen⟩ := hC
  have : Small.{w} (B _⦋0⦌) := hB (op ⦋0⦌)
  let arrow (x : C _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm (η.app x).edge
  have harrow (x : C _⦋0⦌) : SSet.yonedaEquiv (arrow x) = (η.app x).edge :=
    Equiv.apply_symm_apply _ _
  refine ⟨Set.range fun b ↦ arrow (g.app (op ⦋0⦌) b), ?_, small_range _, fun z hz ↦ ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact unit_mem_invertedArrows hη _
  obtain ⟨K, hKs, hK, d, c, hd, hc, ⟨i⟩⟩ := hgen z
  have h₀ := isIso_preHom_unit_apex (η := η) hCol hL hK hc z fun k ↦ by
    rw [hd]
    exact hz _ ⟨d.app (op ⦋0⦌) k, rfl⟩
  have h₁ := (representedEdge_iff z _ (η.app _) (harrow _)).1 h₀
  obtain ⟨(e : Edge (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) z), he⟩ :=
    exists_edge_of_homotopyCategory_hom i.hom
  have he₀ : IsIso (ho e) := he.symm ▸ i.isIso_hom
  have he₁ : IsIso (ho (e.map L)) := (SSet.mapHomotopyCategory L).map_isIso (ho e)
  have h₂ : IsIso (preHom (eEdge e) (eVertex C z)) :=
    @isIso_preHom _ _ _ _ (eEdge e) ((isIso_eEdge_iff e).2 he₀) (eVertex C z)
  have h₃ : IsIso (preHom (eEdge (e.map L)) (eVertex C z)) :=
    @isIso_preHom _ _ _ _ (eEdge (e.map L)) ((isIso_eEdge_iff _).2 he₁) (eVertex C z)
  have : IsIso (preHom (eEdge (η.app z)) (eVertex C z)) :=
    @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ h₂ (IsIso.comp_isIso' h₃ h₁)
      (preHom_unit_naturality η e z)
  exact (isLocal_iff_of_unit hη z).2 (mem_essImage_of_isIso_preHom hη z)

end Unit

/-! ### Local objects and filtered colimits -/

section Closure

/-- Equivalences of spaces are closed under small colimits. -/
private theorem isEquivalenceEdge_apex_spaces {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    {q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}}
    (hq : IsColimitDiagram q) (h : ∀ k : K _⦋0⦌, IsEquivalenceEdge
      (edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    IsEquivalenceEdge (edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K))) :=
  (isLeast_isStronglySaturated_equivalences.{u + 1, u} (C := spaces.{u})
    fun p ↦ exists_colimitDiagram_spaces p).1.colimit inferInstance hq h

private abbrev Lf := SSet.uliftFunctor.{u + 1, u}

private theorem lift_id_const_comp {A B X Y Z : SSet.{v}} (a : B ⟶ X) (b : A ⟶ Y) (m : X ⊗ Y ⟶ Z)
    (y : B _⦋0⦌) :
    CartesianMonoidalCategory.lift (𝟙 A) (SSet.const y) ≫ CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.snd _ _ ≫ a) (CartesianMonoidalCategory.fst _ _ ≫ b) ≫ m =
      b ≫ CartesianMonoidalCategory.lift (SSet.const (a.app (op ⦋0⦌) y)) (𝟙 Y) ≫ m := by
  simp only [← Category.assoc _ _ m]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const, SSet.const_comp]

private theorem lift_const_id_comp {A B X Y Z : SSet.{v}} (a : B ⟶ X) (b : A ⟶ Y) (m : X ⊗ Y ⟶ Z)
    (x : A _⦋0⦌) :
    CartesianMonoidalCategory.lift (SSet.const x) (𝟙 B) ≫ CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.snd _ _ ≫ a) (CartesianMonoidalCategory.fst _ _ ≫ b) ≫ m =
      CartesianMonoidalCategory.lift a (SSet.const (b.app (op ⦋0⦌) x)) ≫ m := by
  simp only [← Category.assoc _ _ m]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]

/-- The mapping spaces from the ends of an edge `f` into the values of a cone. -/
private def edgeTestCone {K : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C)
    (c : simplicialRightCone K ⟶ C) :
    (Δ[1] : SSet.{u + 1}) ⊗ simplicialRightCone (Lf.obj K) ⟶ spaces.{u} :=
  CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.snd _ _ ≫ (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫
        Lf.map (c ≫ (opFunctorCompOpFunctorIso.app C).inv))
      (CartesianMonoidalCategory.fst _ _ ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Lf.map (edgeOp f)) ≫
    Functor.LaxMonoidal.μ Lf C.op.op C.op ≫ printedYonedaMap C.op

/-- At a vertex of the cone the test is precomposition with `f`. -/
private theorem edgeTestCone_edge {K : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C)
    (c : simplicialRightCone K ⟶ C) (y : (simplicialRightCone (Lf.obj K)) _⦋0⦌) :
    edgeOfArrowVertex ((curry (edgeTestCone f c)).app (op ⦋0⦌) y) =
      representedEdge
        (((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ Lf.map c).app (op ⦋0⦌) y).down f := by
  rw [edgeOfArrowVertex_curry]
  unfold representedEdge representedBy printedYonedaEmbedding
  rw [comp_evalAtVertex, uncurry_curry]
  exact (lift_id_const_comp _ _ _ y).trans (Category.assoc _ _ _)

private theorem lift_uliftMap_const_μ {A Z : SSet.{u + 1}} {B' B X Y : SSet.{u}}
    (a : A ⟶ Lf.obj B') (c : B' ⟶ B) (p : B ⟶ X) (y : Y _⦋0⦌) (m : Lf.obj (X ⊗ Y) ⟶ Z) :
    CartesianMonoidalCategory.lift (a ≫ Lf.map (c ≫ p)) (SSet.const (ULift.up y)) ≫
        Functor.LaxMonoidal.μ Lf X Y ≫ m =
      a ≫ Lf.map c ≫ Lf.map (CartesianMonoidalCategory.lift p (SSet.const y)) ≫ m := by
  simp only [← Category.assoc _ _ m]
  congr 1
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  change (Functor.LaxMonoidal.μ Lf X Y).app d ⟨_, _⟩ = _
  rw [liftProduct_apply]
  rfl

private theorem edgeOp_vertex (f : (Δ[1] : SSet.{u}) ⟶ C) (i : Fin 2) :
    ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Lf.map (edgeOp f)).app (op ⦋0⦌) (iv i) =
      ULift.up (opObjEquiv.symm (f.app (op ⦋0⦌) (iv i.rev))) := by
  fin_cases i <;> rfl

/-- At an end of `f` the test is the compactness test of that end. -/
private theorem edgeTestCone_eval {K : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C)
    (c : simplicialRightCone K ⟶ C) (i : Fin 2) :
    curry (edgeTestCone f c) ≫ evalAtVertex (iv i) spaces.{u} =
      compactTestCone (f.app (op ⦋0⦌) (iv i.rev)) c := by
  rw [comp_evalAtVertex, uncurry_curry]
  refine (lift_const_id_comp _ _ _ _).trans ?_
  rw [edgeOp_vertex]
  unfold compactTestCone printedCovariantYonedaRestriction
  exact lift_uliftMap_const_μ _ _ _ _ _

private theorem conePoint_comp {K X : SSet.{v}} (c : simplicialRightCone K ⟶ X) :
    simplicialRightConePoint.app K ≫ c =
      SSet.const (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
  rfl

/-- Let the ends of the edges in `S₀` be `κ`-compact. Then the `S₀`-local objects are closed under
small `κ`-filtered colimits. -/
private theorem isLocal_colimit_of_compact [C.Quasicategory] {κ : Cardinal.{v}}
    {S₀ : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : ∀ f ∈ S₀, ∀ i : Fin 2,
      IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) (iv i)))
    {K : SSet.{u}} [FunctorToTypes.Small.{w} K] (hK : IsKappaFiltered K κ)
    {c : simplicialRightCone K ⟶ C} (hc : IsColimitDiagram c)
    (h : ∀ k : K _⦋0⦌, IsLocal S₀ ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) :
    IsLocal S₀ (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
  intro f hf
  have hsm : FunctorToTypes.Small.{u} (Lf.obj K) :=
    fun d ↦ small_of_injective (f := ULift.down) ULift.down_injective
  have hq : IsColimitDiagram (curry (edgeTestCone f c)) := by
    refine (isColimitDiagram_functorSpaces_iff _).2 fun s ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    exact Eq.mpr (congrArg (IsColimitDiagram (K := Lf.obj K)) (edgeTestCone_eval f c i))
      ((hS f hf i.rev).2 hK c hc)
  have key := isEquivalenceEdge_apex_spaces hq fun k ↦ by
    have hk : (IndAmbient.liftCone.{u, u + 1} c).app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app (Lf.obj K)).app (op ⦋0⦌) k) =
          ULift.up ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k.down) :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (IndAmbient.liftCone_diagram.{u, u + 1} c) (op ⦋0⦌)) k
    refine Eq.mpr (congrArg IsEquivalenceEdge ((edgeTestCone_edge f c _).trans
      (congrArg (fun x ↦ representedEdge (ULift.down x) f) hk))) (h k.down f hf)
  have hv : (IndAmbient.liftCone.{u, u + 1} c).app (op ⦋0⦌)
      (simplicialRightConeVertex (Lf.obj K)) =
        ULift.up (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
    have h₁ := IndAmbient.liftCone_point.{u, u + 1} c
    change simplicialRightConePoint.app (Lf.obj K) ≫ IndAmbient.liftCone.{u, u + 1} c =
      _ ≫ Lf.map (simplicialRightConePoint.app K ≫ c) at h₁
    rw [conePoint_comp, conePoint_comp, IndAmbient.lift_const] at h₁
    exact (SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _))
  exact Eq.mp (congrArg IsEquivalenceEdge ((edgeTestCone_edge f c _).trans
    (congrArg (fun x ↦ representedEdge (ULift.down x) f) hv))) key

/-- HTT Proposition 5.5.4.2 (3), (iii) ⇒ (ii), at a cardinal `κ` for which the ends of the
generating arrows are compact. A colimit in `C` of local objects is local, so it is also the colimit
in the essential image, and the reflector preserves colimits. -/
private theorem isSmallKappaContinuous_of_local [C.Quasicategory] {L : C ⟶ C}
    (hL : IsLocalizationEndofunctor L) {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ)
    {S₀ : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS₀ : S₀ ⊆ invertedArrows L)
    (hS : ∀ f ∈ S₀, ∀ i : Fin 2, IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) (iv i)))
    (hloc : ∀ z, IsLocal S₀ z → IsLocal (invertedArrows L) z) :
    IsSmallKappaContinuous.{u, v, w} L κ where
  domain := hC
  codomain := inferInstance
  preserves_colimit {K} _ hK c hc := by
    let P := essentialImageProperty L
    let q := toEssentialImage L
    let i := (essentialImageSubcategory L).ι
    let : (essentialImageSubcategory L : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    have hadj := ((localizationUnitCriterion L).out 1 2).1 hL
    have hcq : IsColimitDiagram (c ≫ q) := hadj.isColimitDiagram_comp c hc
    obtain ⟨d, hd, hdc⟩ := hC.exists_colimit hK ((simplicialRightConeDiagram.app K ≫ c ≫ q) ≫ i)
    have hP (z : C _⦋0⦌) : IsLocal S₀ z ↔ P (SSet.HomotopyCategory.mk z) :=
      Iff.trans ⟨hloc z, fun h f hf ↦ h f (hS₀ hf)⟩ (hL.isLocal_invertedArrows_iff z)
    have hapex : P (SSet.HomotopyCategory.mk (d.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
      refine (hP _).1 (isLocal_colimit_of_compact hS hK hdc fun k ↦ (hP _).2 ?_)
      rw [hd]
      exact (mem_fullSubcategory_obj_zero P _).1
        ((simplicialRightConeDiagram.app K ≫ c ≫ q).app (op ⦋0⦌) k).2
    obtain ⟨d', hd', hdi⟩ := factor_cone_into_fullSubcategory P _ d hd
      ((mem_fullSubcategory_obj_zero P _).2 (by
        rw [SSet.yonedaEquiv_comp]
        exact hapex))
    have hd'c : IsColimitDiagram d' :=
      isColimitDiagram_of_fullSubcategory_local P d' (hdi.symm ▸ hdc)
    exact Eq.mp (congrArg (IsColimitDiagram (K := K)) ((Category.assoc c q i).trans
      (congrArg (c ≫ ·) (toEssentialImage_ι L))))
        (isColimitDiagram_comp_of_base_eq i hd'.symm hcq hd'c (hdi.symm ▸ hdc))

end Closure

/-! ### Clause (3) -/

section Accessible

/-- Continuity at a regular cardinal passes to larger regular cardinals. -/
private theorem continuous_of_le {F : C ⟶ D} {κ τ : Cardinal.{v}}
    (hF : IsSmallKappaContinuous.{u, v, w} F κ) (hτ : τ.IsRegular) (h : κ ≤ τ) :
    IsSmallKappaContinuous.{u, v, w} F τ where
  domain := hF.domain.of_le hτ h
  codomain := hF.codomain
  preserves_colimit hK := hF.preserves_colimit (hK.of_le hF.domain.isRegular h)

private theorem isSmallKappaContinuous_iff_ofSize {C D : SSet.{v}} {F : C ⟶ D} {κ : Cardinal.{u}} :
    IsSmallKappaContinuous.{v, u, u} F κ ↔ IsKappaContinuousOfSize F κ :=
  ⟨fun h ↦ ⟨h.1.1, h.2, h.1.2, h.1.3, h.3⟩, fun h ↦ ⟨⟨h.1, h.3, h.4⟩, h.2, h.5⟩⟩

variable {C : SSet.{u + 1}} [C.Quasicategory] {L : C ⟶ C}

/-- **HTT Proposition 5.5.4.2 (3), (ii) ⇔ (iii).** Let `C` be an accessible ∞-category and
`L : C ⟶ C` a localization functor. Then `L` preserves small `κ`-filtered colimits for some small
regular cardinal `κ` exactly when there is a small set `S₀` of arrows inverted by `L` such that
every `S₀`-local object is local for all arrows inverted by `L`. -/
theorem IsLocalizationEndofunctor.exists_isKappaContinuousOfSize_iff
    (hL : IsLocalizationEndofunctor L) (hC : IsAccessibleQuasicategory.{u} C) :
    (∃ κ : Cardinal.{u}, IsKappaContinuousOfSize L κ) ↔
      ∃ S₀ : Set ((Δ[1] : SSet.{u + 1}) ⟶ C), S₀ ⊆ invertedArrows L ∧ Small.{u} S₀ ∧
        ∀ z, IsLocal S₀ z → IsLocal (invertedArrows L) z := by
  obtain ⟨-, κ₀, hκ₀⟩ := hC
  constructor
  · rintro ⟨κ₁, hκ₁⟩
    obtain ⟨η, hη⟩ := ((localizationUnitCriterion L).out 1 3).1 hL
    let μ : Cardinal.{u} := max Cardinal.aleph0 (max κ₀ κ₁)
    have hμ : Cardinal.aleph0 ≤ μ := le_max_left _ _
    have hτ : (Order.succ ((2 : Cardinal.{u}) ^ μ)).IsRegular :=
      Cardinal.isRegular_succ (hμ.trans (Cardinal.cantor μ).le)
    exact exists_small_generators_of_unit hη
      (hκ₀.of_hasSharpCardinalBound hτ (hasSharpCardinalBound_succ_two_pow
        ((le_max_left _ _).trans (le_max_right _ _)) hμ))
      (continuous_of_le (isSmallKappaContinuous_iff_ofSize.2 hκ₁) hτ
        (((le_max_right _ _).trans (le_max_right _ _)).trans
          ((Cardinal.cantor μ).le.trans (Order.le_succ _))))
  · rintro ⟨S₀, hS₀, hsm, hloc⟩
    choose r hr hκr hrc using fun p : Shrink.{u} (S₀ × Fin 2) ↦
      hκ₀.exists_compact_rank
        (((equivShrink _).symm p).1.1.app (op ⦋0⦌) (iv ((equivShrink _).symm p).2))
    let κ : Cardinal.{u} := Order.succ (max κ₀ (⨆ p, r p))
    have hκ : κ.IsRegular :=
      Cardinal.isRegular_succ (hκ₀.1.isRegular.aleph0_le.trans (le_max_left _ _))
    refine ⟨κ, isSmallKappaContinuous_iff_ofSize.1 (isSmallKappaContinuous_of_local hL
      (hκ₀.1.of_le hκ ((le_max_left _ _).trans (Order.le_succ _))) hS₀ (fun f hf i ↦ ?_) hloc)⟩
    let p := equivShrink _ ((⟨f, hf⟩, i) : S₀ × Fin 2)
    have h := (hrc p).of_le hκ (((le_ciSup Cardinal.bddAbove_of_small p).trans
      (le_max_right _ _)).trans (Order.le_succ _))
    simpa only [p, Equiv.symm_apply_apply] using h

omit [C.Quasicategory] in
private theorem invertedArrows_comp_of_isFullyFaithful {C D E : SSet.{v}} [D.Quasicategory]
    [E.Quasicategory] (L : C ⟶ D) {G : D ⟶ E} (hG : SimplicialMap.IsFullyFaithful G) :
    invertedArrows (L ≫ G) = invertedArrows L := by
  ext f
  let e := edgeOfSimplicialMap f
  obtain ⟨ff⟩ := hG.ordinary
  rw [mem_invertedArrows_iff f e rfl, mem_invertedArrows_iff f e rfl, isIso_eEdge_iff,
    isIso_eEdge_iff]
  exact ⟨fun h ↦ @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ ff _ _ (ho (e.map L)) h,
    fun h ↦ (SSet.mapHomotopyCategory G).map_isIso (ho (e.map L))⟩

/-- **HTT Proposition 5.5.4.2 (3), (ii) ⇔ (iii), for an adjunction.** Let `L ⊣ G` with `G : D ⟶ C`
fully faithful and `C` accessible. Then `L ≫ G` is accessible exactly when a small set of arrows
inverted by `L` has the essential image of `G` as its local objects. -/
theorem IsQuasicategoryLeftAdjoint.exists_isKappaContinuousOfSize_comp_iff {D : SSet.{u + 1}}
    [D.Quasicategory] {L : C ⟶ D} {G : D ⟶ C} (hadj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G) (hC : IsAccessibleQuasicategory.{u} C) :
    (∃ κ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ G) κ) ↔
      ∃ S₀ : Set ((Δ[1] : SSet.{u + 1}) ⟶ C), S₀ ⊆ invertedArrows L ∧ Small.{u} S₀ ∧
        ∀ z, IsLocal S₀ z ↔ essentialImageProperty G (SSet.HomotopyCategory.mk z) := by
  have hL : IsLocalizationEndofunctor (L ≫ G) := ⟨D, inferInstance, L, G, hadj, hG, .refl _⟩
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L G).1 hadj
  rw [hL.exists_isKappaContinuousOfSize_iff hC, invertedArrows_comp_of_isFullyFaithful L hG]
  have key (z : C _⦋0⦌) : IsLocal (invertedArrows L) z ↔
      essentialImageProperty G (SSet.HomotopyCategory.mk z) := by
    rw [← invertedArrows_comp_of_isFullyFaithful L hG, hL.isLocal_invertedArrows_iff,
      essentialImageProperty_comp_eq_of_adjoint hG η hη]
  refine exists_congr fun S₀ ↦ and_congr_right fun hS ↦ and_congr_right fun _ ↦
    forall_congr' fun z ↦ ?_
  rw [← key]
  exact ⟨fun h ↦ ⟨h, fun hz f hf ↦ hz f (hS hf)⟩, Iff.mp⟩

omit [C.Quasicategory] in
/-- Locality for a family of arrows, tested by precomposition in the enriched homotopy category, is
locality for the set of its members, tested on represented edges. -/
theorem LocalizationLeftAdjoints.isLocal_iff_isLocal_range {C : SSet.{u}} [C.Quasicategory]
    {J : Type v} (S : J → ((Δ[1] : SSet.{u}) ⟶ C)) (z : C _⦋0⦌) :
    LocalizationLeftAdjoints.IsLocal S z ↔ LocalEquivalences.IsLocal (Set.range S) z := by
  unfold LocalEquivalences.IsLocal
  rw [Set.forall_mem_range]
  exact forall_congr' fun j ↦
    (representedEdge_iff z (S j) (Edge.mk' (SSet.yonedaEquiv (S j))) rfl).symm

/-- Let the full subcategory of an accessible ∞-category `C` on the objects satisfying `P` be
reflective, with accessible reflection `C ⟶ C`. Then `P` is locality for a small family of arrows
inverted by the reflector. This is HTT Proposition 5.5.4.2 (1) and (3), (ii) ⇒ (iii). -/
theorem exists_small_family_isLocal_iff_of_reflective (P : ObjectProperty C.HomotopyCategory)
    [P.IsClosedUnderIsomorphisms] {L : C ⟶ (fullSubcategory C P : SSet.{u + 1})}
    (hadj : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι)
    (hC : IsAccessibleQuasicategory.{u} C)
    (hL : ∃ κ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ (fullSubcategory C P).ι) κ) :
    ∃ (J : Type u) (S : J → ((Δ[1] : SSet.{u + 1}) ⟶ C)), (∀ j, S j ∈ invertedArrows L) ∧
      ∀ z, P (SSet.HomotopyCategory.mk z) ↔ LocalizationLeftAdjoints.IsLocal S z := by
  let : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨S₀, hS₀, hsm, h⟩ := (hadj.exists_isKappaContinuousOfSize_comp_iff
    (isFullyFaithful_fullSubcategory_ι P) hC).1 hL
  refine ⟨Shrink.{u} S₀, fun j ↦ ((equivShrink S₀).symm j).1,
    fun j ↦ hS₀ ((equivShrink S₀).symm j).2, fun z ↦ ?_⟩
  have hr : Set.range (fun j : Shrink.{u} S₀ ↦ ((equivShrink S₀).symm j).1) = S₀ :=
    ((equivShrink S₀).symm.surjective.range_comp Subtype.val).trans Subtype.range_val
  rw [LocalizationLeftAdjoints.isLocal_iff_isLocal_range, hr, h]
  refine ⟨fun hz ↦ ⟨SSet.HomotopyCategory.mk ⟨z, (mem_fullSubcategory_obj_zero P z).2 hz⟩,
    ⟨Iso.refl _⟩⟩, ?_⟩
  rintro ⟨y, ⟨e⟩⟩
  obtain ⟨y, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective y
  exact P.prop_of_iso e ((mem_fullSubcategory_obj_zero P _).1 y.2)

end Accessible

end

end HigherToposTheory
