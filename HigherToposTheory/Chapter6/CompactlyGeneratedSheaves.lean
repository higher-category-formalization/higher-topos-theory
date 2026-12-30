module

public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter7.CoherentGlobalSections

import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.ReflectiveAccessibility
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.FrameSheafTopos
import HigherToposTheory.Chapter7.MonotoneCollage
import HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter7.SheafTopos
import HigherToposTheory.Chapter7.StrictSheavesOfSpace
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Sheaves on a coherent space form a compactly generated ∞-category

[HTT Proposition 6.5.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=701) (printed
p. 683): if `X` is a coherent topological space, then `Shv(X)` is compactly generated, that is,
presentable and generated under filtered colimits by its compact objects (HTT Definition 5.5.7.1).

A space is coherent if its compact open subsets form a basis and are closed under finite
intersections, the empty intersection included. In Mathlib these conditions are
`PrespectralSpace X`, `QuasiSeparatedSpace X` and `CompactSpace X`.

## Proof

Let `P_c = Fun(N(U₀(X))ᵒᵖ, 𝒮)` be the presheaves on the compact open subsets and
`G : Shv(X) ⟶ P_c` the restriction of a sheaf to the compact open subsets.

* `G` is fully faithful, with essential image the presheaves satisfying the conditions of HTT
  Theorem 7.3.5.2 (`isFullyFaithful_coherentSheafRestriction_comp_ι`).
* `G` preserves small filtered colimits (`isSmallKappaContinuous_compactRestriction`). The printed
  proof uses HTT Proposition 5.3.3.3 for this: the conditions of Theorem 7.3.5.2 concern a final
  object and pullback squares, so they are stable under filtered colimits in `P_c`
  (`IsKappaFiltered.isColimitDiagram_sheavesOfSpace_iff`).
* `G` has a left adjoint (`exists_leftAdjoint_compactRestriction`): left Kan extension from
  `U₀(X)` to all open subsets, followed by sheafification. The printed proof obtains this left
  adjoint from HTT Lemmas 5.5.4.17–5.5.4.19 and Proposition 5.5.4.15. We use instead the
  sheafification of `Chapter7/FrameSheafTopos.lean`; here `X` has to be compact, so that every
  open subset lies in a compact open one.
* `P_c` is compactly generated: this is the use of HTT Proposition 5.3.5.12 in the printed proof,
  in the form of HTT Example 5.4.2.7 (`isKappaAccessibleQuasicategory_printedPresheaves`).

So `Shv(X)` is `ω`-accessible by `isKappaAccessibleQuasicategory_of_isQuasicategoryLeftAdjoint`:
the images under the left adjoint of the compact presheaves are compact and generate `Shv(X)`
under filtered colimits. It is locally small and has small colimits (it is an ∞-topos), hence it
is presentable.

Sheaves of spaces in `spaces.{u}` form a simplicial set in the universe `u + 1`, so `X` lives in
`Type (u + 1)` and is assumed to be `u`-small, as elsewhere in the Book
(`isCompactlyGeneratedQuasicategory_sheavesOfSpace`); the form for a coherent space in `Type u` is
`isCompactlyGeneratedQuasicategory_sheavesOfSpace_ulift`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section CompactRestriction

variable (X : Type (u + 1)) [TopologicalSpace X]

/-- The restriction `G : Shv(X) ⟶ Fun(N(U₀(X))ᵒᵖ, 𝒮)` of a sheaf of spaces to the compact open
subsets of `X`. -/
abbrev compactRestriction :
    (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ⟶
      (ihom (nerve (CompactOpen X)ᵒᵖ)).obj spaces.{u} :=
  (sheavesOfSpace X spaces.{u}).ι ≫ (pre (compactOpensInclusion X)).app spaces.{u}

variable {X}

theorem compactRestriction_evalAtVertex (U : CompactOpen X) :
    compactRestriction X ≫ evalAtVertex (posetOpVertex U) spaces.{u} =
      sheafEvaluation spaces.{u} U.1 := by
  have h : (compactOpensInclusion X).app (op ⦋0⦌) (posetOpVertex U) = posetOpVertex U.1 := by
    apply nerveEquiv.injective
    rfl
  rw [Category.assoc, evalAtVertex_pre, h, sheafEvaluation]

/-- The limits needed for HTT Theorem 7.3.5.2 exist in `𝒮`. -/
theorem exists_compactOpenLimit_spaces [Small.{u} (CompactOpen X)]
    (y : (nerve (Opens X)ᵒᵖ) _⦋0⦌)
    (d : rightCommaLink (compactOpenProperty X) y ⟶ spaces.{u}) :
    ∃ c : (simplicialOvercategory d) _⦋0⦌, IsInfinityLimit d c := by
  obtain ⟨U, rfl⟩ := nerveVertex_surjective y
  let Q := fun W : Opens X ↦ IsCompact (W : Set X)
  let e := posetRightCommaIso Q U.unop
  have : Small.{u} (posetSubBelow Q U.unop) :=
    small_of_injective (f := fun W ↦ (⟨W.1, W.2.2⟩ : CompactOpen X)) fun _ _ h ↦
      Subtype.ext (congrArg (fun V : CompactOpen X ↦ V.1) h)
  have : FunctorToTypes.Small.{u} (nerve (posetSubBelow Q U.unop)ᵒᵖ) := small_nerve_op
  have : FunctorToTypes.Small.{u} (rightCommaLink (compactOpenProperty X) (nerveVertex U)) :=
    fun n ↦ small_of_injective (f := e.inv.app n) ((mono_iff_injective _).1 inferInstance)
  obtain ⟨q, hq, _, hlim⟩ := exists_limitDiagram_spaces d
  refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

variable [QuasiSeparatedSpace X] [PrespectralSpace X] [Small.{u} (CompactOpen X)]

/-- The restriction to compact open subsets is fully faithful (HTT Theorem 7.3.5.2). -/
theorem isFullyFaithful_compactRestriction :
    SimplicialMap.IsFullyFaithful (compactRestriction X) :=
  isFullyFaithful_coherentSheafRestriction_comp_ι X spaces.{u} exists_compactOpenLimit_spaces

/-- **The restriction to compact open subsets preserves filtered colimits.** `Shv(X)` has small
filtered colimits, and `G : Shv(X) ⟶ Fun(N(U₀(X))ᵒᵖ, 𝒮)` preserves them. -/
theorem isSmallKappaContinuous_compactRestriction :
    IsSmallKappaContinuous.{u + 1, u, u} (compactRestriction X) Cardinal.aleph0 :=
  { domain :=
      { quasicategory := inferInstance
        isRegular := Cardinal.isRegular_aleph0
        exists_colimit := fun hK p ↦
          let ⟨q, hq, hcolim, _⟩ := hK.exists_colimitDiagram_sheavesOfSpace p
          ⟨q, hq, hcolim⟩ }
    codomain := functorSimplicialSet_quasicategory _ _
    preserves_colimit := fun hK q hq ↦ by
      refine (isColimitDiagram_functorSpaces_iff _).2 fun x ↦ ?_
      obtain ⟨U, rfl⟩ := nerveVertex_surjective x
      change IsColimitDiagram
        (q ≫ compactRestriction X ≫ evalAtVertex (posetOpVertex U.unop) spaces.{u})
      rw [compactRestriction_evalAtVertex U.unop]
      exact (hK.isColimitDiagram_sheavesOfSpace_iff q).1 hq U.unop.1 U.unop.2 }

end CompactRestriction

section LeftAdjoint

variable (X : Type (u + 1)) [TopologicalSpace X]

/-- The inclusion of the compact open subsets into the open subsets, as a monotone map. -/
def compactOpensOrderHom : CompactOpen X →o Opens X :=
  ⟨Subtype.val, fun _ _ h ↦ h⟩

variable [Small.{u} X] [CompactSpace X] [QuasiSeparatedSpace X]

/-- **The restriction to compact open subsets has a left adjoint**, on a compact quasi-separated
space: left Kan extension from the compact open subsets to all open subsets, followed by
sheafification. -/
theorem exists_leftAdjoint_compactRestriction :
    ∃ Λ : (ihom (nerve (CompactOpen X)ᵒᵖ)).obj spaces.{u} ⟶
        (sheavesOfSpace X spaces.{u} : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint Λ (compactRestriction X) := by
  have : Small.{u} (Opens X) :=
    small_of_injective (β := Set X) (f := fun U ↦ (U : Set X)) SetLike.coe_injective
  obtain ⟨E, hE, -⟩ := exists_leftAdjoint_pre_nerveMap_op (compactOpensOrderHom X)
    (fun V ↦ ⟨⊤, (le_top : V ≤ ⊤)⟩) fun V q₁ q₂ h₁ h₂ ↦
      ⟨q₁ ⊓ q₂, inf_le_left, inf_le_right, (le_inf h₁ h₂ : V ≤ q₁.1 ⊓ q₂.1)⟩
  obtain ⟨a, ha, -⟩ := exists_leftAdjoint_latticeSheafObjects_ι (Opens X)
  change ∃ Λ : _ ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}),
    IsQuasicategoryLeftAdjoint Λ ((sheavesOfSpace X spaces.{u}).ι ≫
      (pre (nerveMap (compactOpensOrderHom X).monotone.functor.op)).app spaces.{u})
  rw [sheavesOfSpace, sheafObjects_eq_latticeSheafObjects]
  exact ⟨E ≫ a, isQuasicategoryLeftAdjoint_comp _ _ _ _ hE ha⟩

end LeftAdjoint

section Presheaves

variable (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} (CompactOpen X)]

/-- The presheaves on the compact open subsets, as printed presheaves on a small model. -/
def compactOpenPresheavesIso :
    printedPresheaves (nerve (Shrink.{u} (CompactOpen X))) ≅
      (ihom (nerve (CompactOpen X)ᵒᵖ)).obj spaces.{u} :=
  let e : nerve (CompactOpen X)ᵒᵖ ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Shrink.{u} (CompactOpen X))).op :=
    nerveOpLiftIso (orderIsoShrink (CompactOpen X)) ≪≫ (SSet.uliftFunctor.{u + 1, u}).mapIso
      (nerveOpIso _)
  { hom := (pre e.hom).app spaces.{u}
    inv := (pre e.inv).app spaces.{u}
    hom_inv_id := by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id,
        MonoidalClosed.pre_id, NatTrans.id_app]
    inv_hom_id := by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id,
        MonoidalClosed.pre_id, NatTrans.id_app] }

/-- **HTT Proposition 5.3.5.12, as used in HTT Proposition 6.5.4.4.** The presheaves on the compact
open subsets of `X` are compactly generated: they form an `ω`-accessible ∞-category (HTT Example
5.4.2.7). -/
theorem isKappaAccessibleQuasicategory_compactOpenPresheaves :
    IsKappaAccessibleQuasicategory.{u + 1, u, u}
      ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj spaces.{u}) Cardinal.aleph0 := by
  let : ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  exact isKappaAccessibleQuasicategory_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (compactOpenPresheavesIso X).hom)
    (isKappaAccessibleQuasicategory_printedPresheaves _ Cardinal.isRegular_aleph0)

end Presheaves

/-- **HTT Proposition 6.5.4.4.** Let `X` be a coherent topological space. Then `Shv(X)` is
compactly generated: it is presentable, and generated under filtered colimits by a small family of
compact objects (HTT Definition 5.5.7.1). Here `X` is `u`-small in `Type (u + 1)`. -/
theorem isCompactlyGeneratedQuasicategory_sheavesOfSpace (X : Type (u + 1)) [TopologicalSpace X]
    [Small.{u} X] [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X] :
    IsCompactlyGeneratedQuasicategory.{u, u + 1}
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) := by
  let : ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨Λ, hΛ⟩ := exists_leftAdjoint_compactRestriction X
  have hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u}
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) Cardinal.aleph0 :=
    isKappaAccessibleQuasicategory_of_isQuasicategoryLeftAdjoint hΛ
      isFullyFaithful_compactRestriction isSmallKappaContinuous_compactRestriction
      (isKappaAccessibleQuasicategory_compactOpenPresheaves X)
  exact ⟨⟨⟨locallySmall_of_isKappaAccessible hAcc, ⟨_, hAcc⟩⟩,
    (isInfinityTopos_sheavesOfSpace X).admitsSmallColimits⟩, hAcc⟩

/-- **HTT Proposition 6.5.4.4** for a coherent space `X` in the universe of the spaces of sections.
As elsewhere in the Book, `Shv(X)` is formed on the copy of `X` in the next universe. -/
theorem isCompactlyGeneratedQuasicategory_sheavesOfSpace_ulift (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X] :
    IsCompactlyGeneratedQuasicategory.{u, u + 1}
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) := by
  have h := (Homeomorph.ulift.{u + 1, u} (X := X)).isOpenEmbedding
  have := h.quasiSeparatedSpace
  have := h.prespectralSpace
  exact isCompactlyGeneratedQuasicategory_sheavesOfSpace _

end

end HigherToposTheory
