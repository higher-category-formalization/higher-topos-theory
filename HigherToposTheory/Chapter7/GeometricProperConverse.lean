module

public import HigherToposTheory.Chapter7.ClosedPointSheafBaseChange
public import HigherToposTheory.Chapter7.DirectedOpenSubterminalColimit
public import HigherToposTheory.Chapter7.ProperFilteredColimits
public import HigherToposTheory.Chapter7.ProperTopologicalMaps
public import HigherToposTheory.Chapter7.SpaceSheafSubterminalOpens
public import HigherToposTheory.Chapter7.TopologicalProperConverse

import HigherToposTheory.Chapter6.CechTruncation
import HigherToposTheory.Chapter7.ClosedSubtoposPullbackSheaves
import all HigherToposTheory.Chapter7.SpaceSheafSubterminalOpens

/-!
# The corrected converse of HTT Theorem 7.3.1.16

[HTT Remark 7.3.1.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=773) asserts that a
continuous map `p : X ⟶ Y` is proper as soon as `p_* : Shv(X) ⟶ Shv(Y)` is a proper geometric
morphism. This fails for arbitrary spaces (Hub #3240). `Chapter7/TopologicalProperConverse`
proves the point-set half of a correction: for quasi-sober `X` and T₀ `Y`, the map `p` is
universally closed as soon as the right adjoint `r(U) = Y \ cl p(X \ U)` of inverse image on
opens preserves nonempty directed unions (`FilteredClosedImage`) and satisfies
`r(U ∪ p⁻¹ V) = r(U) ∪ V` (`ClosedFrobenius`).

This file derives both laws from properness of the geometric morphism, with no hypothesis on the
spaces beyond smallness, and concludes the corrected remark.

* Direct image of sheaves takes the subterminal sheaf of an open `U` to that of `r(U)`.
* A proper geometric morphism preserves small filtered colimits (HTT Remark 7.3.1.5). The
  subterminal sheaves of a directed family of opens form a filtered diagram whose colimit is the
  subterminal sheaf of the union. This gives the first law.
* A proper geometric morphism satisfies base change along the closed subspace `Y \ V`. On
  subterminal sheaves this says that `r` commutes with restriction to `Y \ V`, and `U` and
  `U ∪ p⁻¹ V` have the same restriction. This gives the second law.

The argument follows the outlines of Yonoha and u9lyfish on Hub #3240.

## Main results

* `directImage_openClass`: `p_*` on open subterminal classes is `rightAdjointOpens p`.
* `filteredClosedImage_of_isProperGeometricMorphism`,
  `closedFrobenius_of_isProperGeometricMorphism`: the two laws.
* `isUniversallyClosed_of_isProperGeometricMorphism`,
  `isProperMap_of_isProperGeometricMorphism`: the corrected Remark 7.3.1.17.
* `isProperGeometricMorphism_iff_isProperMap`: with Theorem 7.3.1.16, the equivalence for a
  completely regular source and a T₀ target.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace Topology Set
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.DirectedOpenSubterminalColimit
open HigherToposTheory.CompletelyRegularCompactification
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ProperTopologicalMaps
open HigherToposTheory.TopologicalProperMaps
open HigherToposTheory.SpaceSheafSubterminalOpens
open HigherToposTheory.TopologicalProperConverse
open scoped Simplicial

universe u

namespace HigherToposTheory
namespace GeometricProperConverse

noncomputable section

variable {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Direct image on open subterminal classes -/

/-- The right adjoint `r(U) = Y \ cl p(X \ U)` of inverse image on opens, as an open subset. -/
@[expose]
def rightAdjointOpens (p : C(X, Y)) (U : Opens X) : Opens Y :=
  ⟨openRightAdjoint p U, isOpen_openRightAdjoint p U⟩

@[simp]
theorem coe_rightAdjointOpens (p : C(X, Y)) (U : Opens X) :
    (rightAdjointOpens p U : Set Y) = openRightAdjoint p U := rfl

/-- The adjunction between inverse image and `rightAdjointOpens`. -/
theorem le_rightAdjointOpens_iff (p : C(X, Y)) (U : Opens X) (V : Opens Y) :
    V ≤ rightAdjointOpens p U ↔ preimageOpens p V ≤ U :=
  subset_openRightAdjoint_iff p U V.isOpen

theorem rightAdjointOpens_mono (p : C(X, Y)) : Monotone (rightAdjointOpens p) :=
  fun _ _ h ↦ monotone_openRightAdjoint p h

/-- **Direct image of an open subterminal sheaf.** The direct image of the subterminal sheaf of
an open subset `U` of `X` is the subterminal sheaf of the largest open subset of `Y` whose
inverse image lies in `U`. -/
theorem directImage_openClass (p : C(X, Y)) (U : Opens X) :
    directImage p (openClass U) = openClass.{u} (rightAdjointOpens p U) := by
  obtain ⟨W, hW⟩ := (opensOrderIso Y).surjective (directImage p (openClass.{u} U))
  rw [opensOrderIso_apply] at hW
  rw [← hW]
  congr 1
  apply le_antisymm
  · rw [le_rightAdjointOpens_iff, ← openClass_le_iff.{u}, ← inverseImage_openClass,
      inverseImage_gc_directImage p _ _, hW]
  · rw [← openClass_le_iff.{u}, hW, ← inverseImage_gc_directImage p _ _, inverseImage_openClass,
      openClass_le_iff, ← le_rightAdjointOpens_iff]

/-- The direct image of the subterminal sheaf of `U` is equivalent to the subterminal sheaf of
`rightAdjointOpens p U`. -/
theorem nonempty_iso_sheafDirectImage_openSubterminal (p : C(X, Y)) (U : Opens X) :
    Nonempty (HomotopyCategory.mk ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌)
        (openSubterminal U)) ≅ HomotopyCategory.mk (openSubterminal (rightAdjointOpens p U))) :=
  (subterminalClassMk_eq_iff
    (⟨_, isTruncatedObject_directImage p (isTruncatedObject_openSubterminal U)⟩ :
      SubterminalObject (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}))
    ⟨_, isTruncatedObject_openSubterminal _⟩).1 (directImage_openClass p U)

/-! ### Base change along a closed subspace -/

section ClosedBaseChange

variable {X' Y' : Type (u + 1)} [TopologicalSpace X'] [TopologicalSpace Y']
  [Small.{u} X] [Small.{u} X'] [Small.{u} Y] [Small.{u} Y']

/-- **The right adjoint on opens commutes with restriction to a closed subspace.** Consider a
square of continuous maps
```
  X' --i--> X
  |r        |p
  Y' --j--> Y
```
in which `j` is a closed embedding and `i` is the inclusion of the inverse image of `Y'`. If the
geometric morphism of `p` is proper, then `j⁻¹ r_p(U) = r_r(i⁻¹ U)` for every open `U` of `X`.
This is the base change isomorphism `j^* p_* ≃ r_* i^*` on the subterminal sheaf of `U`. -/
theorem comap_rightAdjointOpens_of_isClosedEmbedding
    {p : C(X, Y)} {i : C(X', X)} {j : C(Y', Y)} {r : C(X', Y')}
    (hp : IsProperGeometricMorphism (sheafGeometricMorphism p))
    (hj : IsClosedEmbedding j) (hi : IsInducing i) (hRange : Set.range i = p ⁻¹' Set.range j)
    (hComm : ∀ x, p (i x) = j (r x)) (U : Opens X) :
    (rightAdjointOpens p U).comap j = rightAdjointOpens r (U.comap i) := by
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace X).quasicategory
  let : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace Y).quasicategory
  let : (sheavesOfSpace X' spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace X').quasicategory
  let : (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace Y').quasicategory
  have hAdj := isLeftAdjointableSquare_sheafDirectImage_of_closedEmbedding hp hj hi hRange hComm
  obtain ⟨adjJ⟩ := (sheafPullback_isLeftAdjoint j).nonempty_adjunction
  obtain ⟨adjI⟩ := (sheafPullback_isLeftAdjoint i).nonempty_adjunction
  have hIso := (isLeftAdjointable_iff_isIso_pushPullTransform adjJ adjI _).1 hAdj
  let e := asIso ((pushPullTransform adjJ adjI
    (strictSquareIso (sheafDirectImage_square spaces.{u} hComm)).hom).app
      (HomotopyCategory.mk (openSubterminal.{u} U)))
  obtain ⟨e₁⟩ := nonempty_iso_sheafDirectImage_openSubterminal p U
  obtain ⟨e₂⟩ := ClosedSubtoposPullback.nonempty_iso_sheafPullback_openSubterminal j
    (rightAdjointOpens p U)
  obtain ⟨e₃⟩ := ClosedSubtoposPullback.nonempty_iso_sheafPullback_openSubterminal i U
  obtain ⟨e₄⟩ := nonempty_iso_sheafDirectImage_openSubterminal r (U.comap i)
  have key : Nonempty (HomotopyCategory.mk (openSubterminal.{u} ((rightAdjointOpens p U).comap j)) ≅
      HomotopyCategory.mk (openSubterminal.{u} (rightAdjointOpens r (U.comap i)))) :=
    ⟨e₂.symm ≪≫ (mapHomotopyCategory (sheafPullback j)).mapIso e₁.symm ≪≫ e ≪≫
      (mapHomotopyCategory (sheafDirectImage r spaces.{u})).mapIso e₃ ≪≫ e₄⟩
  exact (opensOrderIso Y').injective ((subterminalClassMk_eq_iff
    (⟨_, isTruncatedObject_openSubterminal _⟩ :
      SubterminalObject (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1}))
    ⟨_, isTruncatedObject_openSubterminal _⟩).2 key)

/-- **The dual Frobenius law.** If the geometric morphism of `p` is proper, then
`r(U ∪ p⁻¹ V) = r(U) ∪ V` for all opens `U` of `X` and `V` of `Y`. -/
theorem rightAdjointOpens_sup_comap {p : C(X, Y)}
    (hp : IsProperGeometricMorphism (sheafGeometricMorphism p)) (U : Opens X) (V : Opens Y) :
    rightAdjointOpens p (U ⊔ V.comap p) = rightAdjointOpens p U ⊔ V := by
  let Z : Set Y := (V : Set Y)ᶜ
  let j : C(Z, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let i : C(p ⁻¹' Z, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(p ⁻¹' Z, Z) := ⟨fun x ↦ ⟨p x.1, x.2⟩, by fun_prop⟩
  have hZ : IsClosed Z := V.isOpen.isClosed_compl
  have h := comap_rightAdjointOpens_of_isClosedEmbedding (i := i) (j := j) (r := r) hp
    hZ.isClosedEmbedding_subtypeVal IsInducing.subtypeVal
    (by change Set.range Subtype.val = p ⁻¹' Set.range Subtype.val
        rw [Subtype.range_coe, Subtype.range_coe]) (fun _ ↦ rfl)
  have hres : (U ⊔ V.comap p).comap i = U.comap i := by
    ext x
    change (x.1 ∈ U ∨ p x.1 ∈ V) ↔ x.1 ∈ U
    exact or_iff_left x.2
  apply le_antisymm
  · intro y hy
    by_cases hyV : y ∈ V
    · exact Or.inr hyV
    · have h1 : (⟨y, hyV⟩ : Z) ∈ (rightAdjointOpens p (U ⊔ V.comap p)).comap j := hy
      rw [h _, hres, ← h U] at h1
      exact Or.inl h1
  · exact sup_le (rightAdjointOpens_mono p le_sup_left)
      ((le_rightAdjointOpens_iff p _ V).2 le_sup_right)

end ClosedBaseChange

/-! ### Directed unions -/

section Directed

variable [Small.{u} X]

/-- **Direct image and directed unions.** If the direct image of sheaves along `p` preserves small
filtered colimits, then `r` preserves the union of every nonempty directed family of open
subsets indexed by a small partially ordered set. -/
theorem rightAdjointOpens_iSup_of_isKappaContinuous {p : C(X, Y)}
    (hp : IsKappaContinuousOfSize (sheafDirectImage p spaces.{u}) Cardinal.aleph0.{u})
    {J : Type u} [PartialOrder J] [IsDirected J (· ≤ ·)] [Nonempty J] (W : J →o Opens X) :
    rightAdjointOpens p (⨆ s, W s) = ⨆ s, rightAdjointOpens p (W s) := by
  refine le_antisymm ?_ (iSup_le fun s ↦ rightAdjointOpens_mono p (le_iSup W s))
  let G := sheafDirectImage p spaces.{u}
  obtain ⟨hK, q, hfilt, hq, hvert, ⟨eF⟩⟩ := exists_isColimitDiagram_openSubterminal_iSup W
  have hq' : IsColimitDiagram (q ≫ G) := hp.preserves_colimit hfilt q hq
  let T := openSubterminal.{u} (⨆ s, rightAdjointOpens p (W s))
  -- The image of the colimit maps to the subterminal sheaf of the union of the images.
  have hApex : Nonempty (SSet.Edge (G.app (op ⦋0⦌) (colimitConeApex q)) T) := by
    refine (nonempty_rightMappingSpace_iff_nonempty_edge _ _).1
      (nonempty_rightMappingSpace_apex_of_isColimitDiagram hq'
        (isTruncatedObject_openSubterminal _) fun k ↦ ?_)
    obtain ⟨⟨s⟩, rfl⟩ := nerveEquiv.symm.surjective k
    refine (nonempty_rightMappingSpace_iff_nonempty_edge _ _).2 ?_
    obtain ⟨e⟩ := hvert s
    obtain ⟨e'⟩ := nonempty_iso_sheafDirectImage_openSubterminal p (W s)
    exact nonempty_edge_trans
      (nonempty_edge_of_nonempty_iso ⟨(mapHomotopyCategory G).mapIso e ≪≫ e'⟩)
      (nonempty_edge_openSubterminal fun V hV ↦ isFinal_sheafValue_openSubterminal
        (hV.trans (le_iSup (fun s ↦ rightAdjointOpens p (W s)) s)))
  obtain ⟨e₁⟩ := nonempty_iso_sheafDirectImage_openSubterminal p (⨆ s, W s)
  have hEdge : Nonempty (SSet.Edge (openSubterminal.{u} (rightAdjointOpens p (⨆ s, W s))) T) :=
    nonempty_edge_trans
      (nonempty_edge_of_nonempty_iso ⟨e₁.symm ≪≫ (mapHomotopyCategory G).mapIso eF.symm⟩) hApex
  exact (openClass_le_iff.{u} _ _).1 ((subterminalClassMk_le_iff
    (⟨_, isTruncatedObject_openSubterminal _⟩ :
      SubterminalObject (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}))
    ⟨_, isTruncatedObject_openSubterminal _⟩).2 hEdge)

/-- If the direct image of sheaves along `p` preserves small filtered colimits, then `p`
satisfies `FilteredClosedImage`: the right adjoint of inverse image on opens preserves nonempty
directed unions. -/
theorem filteredClosedImage_of_isKappaContinuous {p : C(X, Y)}
    (hp : IsKappaContinuousOfSize (sheafDirectImage p spaces.{u}) Cardinal.aleph0.{u}) :
    FilteredClosedImage p := by
  rw [filteredClosedImage_iff_openRightAdjoint_sUnion]
  intro 𝒰 hne hdir hopen
  let J₀ : Type (u + 1) := {U : Opens X // (U : Set X) ∈ 𝒰}
  have : Small.{u} J₀ := small_of_injective (β := Set X) (f := fun U : J₀ ↦ (U.1 : Set X))
    fun _ _ h ↦ Subtype.ext (SetLike.coe_injective h)
  let e : J₀ ≃ Shrink.{u} J₀ := equivShrink.{u} J₀
  let _ : PartialOrder (Shrink.{u} J₀) :=
    PartialOrder.lift (fun s ↦ (e.symm s).1) fun _ _ h ↦ e.symm.injective (Subtype.ext h)
  let W : Shrink.{u} J₀ →o Opens X := ⟨fun s ↦ (e.symm s).1, fun _ _ h ↦ h⟩
  have hW (U : J₀) : W (e U) = U.1 := congrArg Subtype.val (e.symm_apply_apply U)
  have : Nonempty (Shrink.{u} J₀) := by
    obtain ⟨U, hU⟩ := hne
    exact ⟨e ⟨⟨U, hopen U hU⟩, hU⟩⟩
  have : IsDirected (Shrink.{u} J₀) (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨V, hV, ha, hb⟩ := hdir _ (e.symm a).2 _ (e.symm b).2
    let V' : J₀ := ⟨⟨V, hopen V hV⟩, hV⟩
    refine ⟨e V', ?_, ?_⟩
    · change W a ≤ W (e V')
      rw [hW]
      exact ha
    · change W b ≤ W (e V')
      rw [hW]
      exact hb⟩
  have h := congrArg (fun O : Opens Y ↦ (O : Set Y))
    (rightAdjointOpens_iSup_of_isKappaContinuous hp W)
  have hL : ((⨆ s, W s : Opens X) : Set X) = ⋃₀ 𝒰 := by
    ext x
    rw [SetLike.mem_coe, Opens.mem_iSup, Set.mem_sUnion]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨_, (e.symm s).2, hs⟩
    · rintro ⟨U, hU, hx⟩
      refine ⟨e ⟨⟨U, hopen U hU⟩, hU⟩, ?_⟩
      rw [hW]
      exact hx
  have hR : ((⨆ s, rightAdjointOpens p (W s) : Opens Y) : Set Y) =
      ⋃ U ∈ 𝒰, openRightAdjoint p U := by
    ext y
    rw [SetLike.mem_coe, Opens.mem_iSup, Set.mem_iUnion₂]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨_, (e.symm s).2, hs⟩
    · rintro ⟨U, hU, hy⟩
      refine ⟨e ⟨⟨U, hopen U hU⟩, hU⟩, ?_⟩
      rw [hW]
      exact hy
  rw [← hL, ← hR]
  exact h

end Directed

/-! ### The corrected converse -/

section Converse

variable [Small.{u} X] [Small.{u} Y] {p : C(X, Y)}

/-- **Properness gives the filtered law.** If `p_* : Shv(X) ⟶ Shv(Y)` is a proper geometric
morphism, then the right adjoint of inverse image on opens preserves nonempty directed unions.
There is no hypothesis on the spaces. -/
theorem filteredClosedImage_of_isProperGeometricMorphism
    (hp : IsProperGeometricMorphism (sheafGeometricMorphism p)) : FilteredClosedImage p :=
  filteredClosedImage_of_isKappaContinuous
    (ProperFilteredColimits.isKappaContinuousOfSize_of_isProperGeometricMorphism
      (sheafGeometricMorphism p) hp)

/-- **Properness gives the dual Frobenius law.** If `p_* : Shv(X) ⟶ Shv(Y)` is a proper
geometric morphism, then `r(U ∪ p⁻¹ V) = r(U) ∪ V` for all opens. There is no hypothesis on the
spaces. -/
theorem closedFrobenius_of_isProperGeometricMorphism
    (hp : IsProperGeometricMorphism (sheafGeometricMorphism p)) : ClosedFrobenius p :=
  (closedFrobenius_iff_openRightAdjoint_union p).2 fun U hU V hV ↦
    congrArg (fun O : Opens Y ↦ (O : Set Y)) (rightAdjointOpens_sup_comap hp ⟨U, hU⟩ ⟨V, hV⟩)

/-- **HTT Remark 7.3.1.17, corrected (Hub #3240).** Let `p : X ⟶ Y` be a continuous map of small
spaces, with `X` quasi-sober and `Y` a T₀ space. If `p_* : Shv(X) ⟶ Shv(Y)` is a proper geometric
morphism (HTT Definition 7.3.1.4), then `p` is universally closed (HTT Definition 7.3.1.14). The
printed remark has no hypothesis on the spaces and is false in that generality. -/
theorem isUniversallyClosed_of_isProperGeometricMorphism [QuasiSober X] [T0Space Y]
    (hp : IsProperGeometricMorphism (sheafGeometricMorphism p)) :
    IsUniversallyClosed (TopCat.ofHom p) :=
  isUniversallyClosed_of_quasiSober (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom p)
    (filteredClosedImage_of_isProperGeometricMorphism hp)
    (closedFrobenius_of_isProperGeometricMorphism hp)

/-- The corrected Remark 7.3.1.17 for Mathlib's proper maps. -/
theorem isProperMap_of_isProperGeometricMorphism [QuasiSober X] [T0Space Y]
    (hp : IsProperGeometricMorphism (sheafGeometricMorphism p)) : IsProperMap p :=
  (isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1
    (isUniversallyClosed_of_isProperGeometricMorphism hp)

/-- **HTT Theorem 7.3.1.16 with its corrected converse.** For a completely regular small space
`X` and a small T₀ space `Y`, the geometric morphism `p_* : Shv(X) ⟶ Shv(Y)` is proper if and
only if `p` is a proper map. -/
theorem isProperGeometricMorphism_iff_isProperMap [T35Space X] [T0Space Y] :
    IsProperGeometricMorphism (sheafGeometricMorphism p) ↔ IsProperMap p :=
  ⟨isProperMap_of_isProperGeometricMorphism,
    isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space_small⟩

/-- The same equivalence for universally closed maps (HTT Definition 7.3.1.14) and the Book's
completely regular spaces (HTT Definition 7.3.1.12). -/
theorem isProperGeometricMorphism_iff_isUniversallyClosed (hX : IsCompletelyRegular X)
    [T0Space Y] :
    IsProperGeometricMorphism (sheafGeometricMorphism p) ↔
      IsUniversallyClosed (TopCat.ofHom p) := by
  have : T35Space X := isCompletelyRegular_iff_t35Space.1 hX
  exact ⟨isUniversallyClosed_of_isProperGeometricMorphism,
    isProperGeometricMorphism_sheafGeometricMorphism_of_isUniversallyClosed_small hX p⟩

end Converse

end

end GeometricProperConverse
end HigherToposTheory
