module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesTopologicalLocalization
public import HigherToposTheory.Chapter6.TopologicalLocalizations.SheafClassPullbackStability
public import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
public import HigherToposTheory.Chapter7.ProductPreservingPresheafTruncation

import HigherToposTheory.Chapter5.FactorizationHelpers
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter6.StronglySaturatedPreimageSmallGeneration

/-!
# Grothendieck topologies and topological localizations

[HTT Proposition 6.2.2.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=602)
(April 9, 2017, printed p. 584): for a small ∞-category `C`, Grothendieck topologies on `C`
correspond bijectively to (equivalence classes of) topological localizations of `P(C)`.

The printed proof combines HTT Proposition 6.2.2.7 (every topology gives a topological
localization `Shv(C) ⊆ P(C)`), HTT Lemma 6.2.2.16 (injectivity), and the construction of a
topology from a topological strongly saturated class (surjectivity). The last two are assembled in
`SheafCorrespondence.lean` into `topologyEquivTopologicalClassesOfIsLeftExact`, conditional on left
exactness of sheafification. Here the condition is discharged from HTT Proposition 6.2.2.7
(`isTopologicalReflectiveSubcategory_siteSheaves`), since the class of morphisms inverted by a
topological localization is stable under pullback.

## Main results

- `isLeftExactSheafification`: sheafification `P(C) → Shv(C)` is left exact, for every
  Grothendieck topology.
- `topologyEquivTopologicalClasses`: Grothendieck topologies on `C` correspond bijectively to
  topological strongly saturated classes of morphisms in `P(C)`, via `J ↦ sheafClass J`.
- `topologyEquivTopologicalLocalizations`: Grothendieck topologies on `C` correspond bijectively to
  topological reflective subcategories of `P(C)` closed under equivalences, via
  `J ↦ Shv_J(C)`. A localization of `P(C)` is determined up to equivalence by its essential image,
  a reflective subcategory closed under equivalences, so these are the equivalence classes of
  topological localizations of the printed statement.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories hiding IsPullbackSquare
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open LocalEquivalences

/-! ### Left exactness of sheafification -/

/-- Sheafification is left exact for every Grothendieck topology `J` on a small ∞-category `C`:
the class it inverts is topological by HTT Proposition 6.2.2.7, hence stable under pullback, and
HTT Proposition 6.2.1.1 applies. -/
theorem isLeftExactSheafification {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) : IsLeftExactSheafification J := by
  obtain ⟨L, hL, hW⟩ := isTopologicalReflectiveSubcategory_siteSheaves J
  refine (isLeftExactSheafification_iff_isPullbackStable_sheafClass J).2 ?_
  rw [sheafClass, ← invertedArrows_sheafification_eq_stronglySaturatedClosure J hL]
  exact hW.pullbackStable

/-- The sheaf class `stronglySaturatedClosure (coveringMonos J)` of every Grothendieck topology is a
topological strongly saturated class. -/
theorem isTopologicalStronglySaturated_sheafClass {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    IsTopologicalStronglySaturated.{u + 1, u} (sheafClass J) :=
  isTopologicalStronglySaturated_sheafClass_of_isLeftExact (isLeftExactSheafification J)

/-! ### Topologies and topological strongly saturated classes -/

/-- **HTT Proposition 6.2.2.17**, in terms of strongly saturated classes. For a small ∞-category
`C`, `J ↦ sheafClass J` is a bijection between Grothendieck topologies on `C` and topological
strongly saturated classes of morphisms in `P(C)`, with inverse `W ↦ topologyOfClass W`. -/
@[expose] def topologyEquivTopologicalClasses (C : SSet.{u}) [C.Quasicategory] :
    InfinityGrothendieckTopology C ≃
      {W : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves C) //
        IsTopologicalStronglySaturated.{u + 1, u} W} where
  toFun J := ⟨sheafClass J, isTopologicalStronglySaturated_sheafClass J⟩
  invFun W := topologyOfClass W.2
  left_inv J := topologyOfClass_sheafClass J _
  right_inv W := Subtype.ext (stronglySaturatedClosure_coveringMonos_topologyOfClass W.2)

@[simp]
theorem coe_topologyEquivTopologicalClasses_apply {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    (topologyEquivTopologicalClasses C J : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves C)) =
      sheafClass J :=
  rfl

@[simp]
theorem topologyEquivTopologicalClasses_symm_apply {C : SSet.{u}} [C.Quasicategory]
    (W : {W : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves C) //
      IsTopologicalStronglySaturated.{u + 1, u} W}) :
    (topologyEquivTopologicalClasses C).symm W = topologyOfClass W.2 :=
  rfl

/-! ### Local objects of a reflective subcategory -/

private theorem mem_invertedArrows_iff_isIso {X Y : SSet.{u}} [Y.Quasicategory] {L : X ⟶ Y}
    {f : (Δ[1] : SSet.{u}) ⟶ X} {a x : X _⦋0⦌} {e : Edge a x}
    (he : SSet.yonedaEquiv f = e.edge) :
    f ∈ invertedArrows L ↔ IsIso (homMk (e.map L)) := by
  have h : (Edge.mk' (SSet.yonedaEquiv (f ≫ L))).edge = (e.map L).edge := by
    rw [Edge.mk'_edge, SSet.yonedaEquiv_comp, he, Edge.map_edge]
  exact (isIso_homMk_iff_nonempty_invStruct _).symm.trans
    ⟨isIso_homMk_of_edge_eq _ _ h, isIso_homMk_of_edge_eq _ _ h.symm⟩

/-- Composing with a fully faithful functor does not change the class of inverted morphisms. -/
theorem invertedArrows_comp_eq_of_isFullyFaithful {X Y Z : SSet.{u}} [Y.Quasicategory]
    [Z.Quasicategory] (L : X ⟶ Y) {R : Y ⟶ Z} (hR : SimplicialMap.IsFullyFaithful R) :
    invertedArrows (L ≫ R) = invertedArrows L := by
  ext f
  let e := Edge.mk' (SSet.yonedaEquiv f)
  obtain ⟨hR⟩ := hR.ordinary
  rw [mem_invertedArrows_iff_isIso (e := e) rfl, mem_invertedArrows_iff_isIso (e := e) rfl]
  exact ⟨fun h ↦ @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ hR _ _ (homMk (e.map L)) h,
    fun _ ↦ (SSet.mapHomotopyCategory R).map_isIso (homMk (e.map L))⟩

/-- For a reflective subcategory `P ⊆ X` closed under equivalences, with reflection `L`, the objects
local for the morphisms inverted by `L` are exactly the objects of `P` (HTT Proposition 5.5.4.2). -/
theorem isLocal_invertedArrows_iff_of_leftAdjoint {X : SSet.{u}} [X.Quasicategory]
    {P : ObjectProperty X.HomotopyCategory} [P.IsClosedUnderIsomorphisms]
    {L : X ⟶ (fullSubcategory X P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X P).ι) (z : X _⦋0⦌) :
    IsLocal (invertedArrows L) z ↔ P (SSet.HomotopyCategory.mk z) := by
  rw [← invertedArrows_comp_eq_of_isFullyFaithful L (isFullyFaithful_fullSubcategory_ι P),
    (isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory hL).isLocal_invertedArrows_iff,
    essentialImageProperty_of_leftAdjoint_fullSubcategory hL]

/-- A presheaf is local for the covering monomorphisms of `J` exactly when it is local for the
sheaf class they generate. -/
theorem isLocal_coveringMonos_iff_isLocal_sheafClass {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (z : (presheaves C) _⦋0⦌) :
    IsLocal (coveringMonos J) z ↔ IsLocal (sheafClass J) z :=
  ⟨fun hz f hf ↦ (isLocalEquivalence_coveringMonos_iff_mem_stronglySaturatedClosure J f).2 hf z hz,
    fun hz f hf ↦ hz f (subset_stronglySaturatedClosure _ hf)⟩

/-- The `J`-sheaves are closed under equivalences in `P(C)`. -/
instance isClosedUnderIsomorphisms_siteSheafProperty {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) : (siteSheafProperty J).IsClosedUnderIsomorphisms where
  of_iso := by
    intro X Y e hX
    induction X using SSet.HomotopyCategory.rec with
    | mk x =>
      induction Y using SSet.HomotopyCategory.rec with
      | mk y => exact isLocal_of_iso e hX

/-! ### Topologies and topological localizations -/

/-- The topological localizations of `P(C)`, up to equivalence: the topological reflective
subcategories of `P(C)` closed under equivalences (HTT Definition 6.2.1.4). -/
abbrev TopologicalLocalizationsOfPresheaves (C : SSet.{u}) :=
  {P : ObjectProperty (presheaves C).HomotopyCategory //
    P.IsClosedUnderIsomorphisms ∧ IsTopologicalReflectiveSubcategory.{u + 1, u} P}

/-- **HTT Proposition 6.2.2.17.** For a small ∞-category `C`, `J ↦ Shv_J(C)` is a bijection between
Grothendieck topologies on `C` and topological localizations of `P(C)` up to equivalence, presented
as topological reflective subcategories closed under equivalences. The inverse sends `P` to the
topology `topologyOfClass` of the class of morphisms inverted by a reflection onto `P`. -/
@[expose] def topologyEquivTopologicalLocalizations (C : SSet.{u}) [C.Quasicategory] :
    InfinityGrothendieckTopology C ≃ TopologicalLocalizationsOfPresheaves C where
  toFun J := ⟨siteSheafProperty J, inferInstance, isTopologicalReflectiveSubcategory_siteSheaves J⟩
  invFun P := (topologyEquivTopologicalClasses C).symm
    ⟨invertedArrows (Classical.choose P.2.2), (Classical.choose_spec P.2.2).2⟩
  left_inv J := by
    apply (topologyEquivTopologicalClasses C).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (invertedArrows_sheafification_eq_stronglySaturatedClosure J
      (Classical.choose_spec (isTopologicalReflectiveSubcategory_siteSheaves J)).1)
  right_inv P := by
    obtain ⟨P, hPi, hP⟩ := P
    have hL := Classical.choose_spec hP
    have hJ : sheafClass ((topologyEquivTopologicalClasses C).symm
        ⟨invertedArrows (Classical.choose hP), hL.2⟩) = invertedArrows (Classical.choose hP) :=
      congrArg Subtype.val ((topologyEquivTopologicalClasses C).apply_symm_apply _)
    refine Subtype.ext (funext fun x ↦ propext ?_)
    induction x using SSet.HomotopyCategory.rec with
    | mk z =>
      change IsLocal (coveringMonos _) z ↔ _
      rw [isLocal_coveringMonos_iff_isLocal_sheafClass, hJ,
        isLocal_invertedArrows_iff_of_leftAdjoint hL.1]

@[simp]
theorem coe_topologyEquivTopologicalLocalizations_apply {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    (topologyEquivTopologicalLocalizations C J).1 = siteSheafProperty J :=
  rfl

/-- **HTT Proposition 6.2.2.17**, the injectivity half in terms of sheaves: Grothendieck topologies
with the same topological localization `Shv(C) ⊆ P(C)` coincide. -/
theorem siteSheafProperty_injective {C : SSet.{u}} [C.Quasicategory] :
    Function.Injective (siteSheafProperty (C := C)) := fun _ _ h ↦
  (topologyEquivTopologicalLocalizations C).injective (Subtype.ext h)

/-- **HTT Proposition 6.2.2.17**, the surjectivity half in terms of sheaves: every topological
reflective subcategory of `P(C)` closed under equivalences is `Shv(C)` for some Grothendieck
topology on `C`. -/
theorem exists_siteSheafProperty_eq {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty (presheaves C).HomotopyCategory) [P.IsClosedUnderIsomorphisms]
    (hP : IsTopologicalReflectiveSubcategory.{u + 1, u} P) :
    ∃ J : InfinityGrothendieckTopology C, siteSheafProperty J = P :=
  ⟨(topologyEquivTopologicalLocalizations C).symm ⟨P, inferInstance, hP⟩,
    congrArg Subtype.val ((topologyEquivTopologicalLocalizations C).apply_symm_apply _)⟩

end

end HigherToposTheory
