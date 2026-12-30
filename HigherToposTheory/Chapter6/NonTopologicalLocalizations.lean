module

public import HigherToposTheory.Chapter6.TopologicalCotopologicalFactorization
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TopologicalClassCorrespondence
public import HigherToposTheory.Chapter7.HypercompletionExistence

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionColimitGeneration
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LeftAdjointUniqueness
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import all HigherToposTheory.Chapter6.HypercompletionLocalization
import all HigherToposTheory.Chapter6.InfinityToposSmallSetLocalization
import all HigherToposTheory.Chapter6.TopologicalCotopologicalFactorization

/-!
# Left exact localizations which are not topological

[HTT Remark 6.1.0.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=548) (April 9, 2017,
printed p. 530) says that every Grothendieck topology on a small ∞-category `C` determines a left
exact localization of `P(C)`, and that not every ∞-topos arises via this construction. This module
proves the general statement behind the second assertion. The presheaf form and an example are in
`HigherToposTheory.Chapter6.NonTopologicalPresheafLocalizations`.

Let `X` be an ∞-topos and let `X'`, the full subcategory on `Q`, be a topological localization of
`X` which is accessible and left exact. The hypercomplete objects of `X'` form a full subcategory
`X''` of `X`, on the property `hypercompleteObjectsOver Q`.

* `IsAccessibleLeftExactLocalization.exists_hypercompleteObjectsOver`: `X''` is an accessible left
  exact localization of `X`. In particular it is an ∞-topos.
* `IsAccessibleLeftExactLocalization.factorization_hypercompleteObjectsOver`:
  `X'' ⊆ X' ⊆ X` is the factorization of HTT Proposition 6.5.2.19.
* `IsAccessibleLeftExactLocalization.isTopological_hypercompleteObjectsOver_iff`:
  `X''` is a topological localization of `X` if and only if `X'` is hypercomplete.

The last statement follows from the uniqueness of the factorization (HTT Remark 6.5.2.20): a
topological localization is its own topological part, so `X'' = X'`.

Two general facts are used and stated separately.

* `IsAccessibleLeftExactLocalization.of_restrict` and
  `IsAccessibleLeftExactLocalization.exists_of_restrict`: an accessible left exact localization of
  an accessible left exact localization of `X` is an accessible left exact localization of `X`.
* `IsAccessibleLeftExactLocalization.eq_top_of_isTopologicalLocalization`: an accessible left exact
  localization of an ∞-topos which is both topological and cotopological is the whole ∞-topos. So
  the hypercomplete objects of an ∞-topos which is not hypercomplete are not a topological
  localization (`IsInfinityTopos.hypercompletion_eq_top_of_isTopologicalReflectiveSubcategory`).
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.LocalEquivalences (IsLocal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X : SSet.{u + 1}} [X.Quasicategory] {P Q : ObjectProperty X.HomotopyCategory}

/-! ### Localizations of a localization -/

section Composition

variable {L : X ⟶ (fullSubcategory X P : SSet.{u + 1})}
  {L₁ : X ⟶ (fullSubcategory X Q : SSet.{u + 1})}
  {L₂ : (fullSubcategory X Q : SSet.{u + 1}) ⟶
    (fullSubcategory (fullSubcategory X Q : SSet.{u + 1}) (restrictObjectProperty P Q) :
      SSet.{u + 1})}

/-- **Accessible localizations compose.** Let `P ≤ Q` be properties of objects of `X`. Suppose that
the full subcategory `X'` on `Q` is an accessible left exact localization of `X` and that the
objects with the property `P` form an accessible left exact localization of `X'`. Then every left
exact left adjoint `L` of the inclusion of the full subcategory on `P` into `X` exhibits it as an
accessible left exact localization of `X`. -/
theorem IsAccessibleLeftExactLocalization.of_restrict
    (hL₁ : IsAccessibleLeftExactLocalization Q L₁)
    (hL₂ : IsAccessibleLeftExactLocalization (restrictObjectProperty P Q) L₂) (h : P ≤ Q)
    (hAdj : IsQuasicategoryLeftAdjoint L (fullSubcategory X P).ι) (hLex : IsLeftExact L) :
    IsAccessibleLeftExactLocalization P L := by
  let X' := (fullSubcategory X Q : SSet.{u + 1})
  let R_P := restrictObjectProperty P Q
  let : (fullSubcategory X P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  let : X'.Quasicategory := fullSubcategory_quasicategory Q
  let : (fullSubcategory X' R_P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory R_P
  obtain ⟨κ₁, hκ₁⟩ := hL₁.accessible
  obtain ⟨κ₂, hκ₂⟩ := hL₂.accessible
  have hκ : (max κ₁ κ₂).IsRegular := by
    rcases max_choice κ₁ κ₂ with h | h <;> rw [h]
    exacts [hκ₁.isRegular, hκ₂.isRegular]
  let e := nestedIso h
  let L' : X ⟶ (fullSubcategory X P : SSet.{u + 1}) := L₁ ≫ L₂ ≫ e.hom
  have hAdj_e : IsQuasicategoryLeftAdjoint e.hom e.inv := isQuasicategoryLeftAdjoint_of_iso e
  have hAdj_L₂e : IsQuasicategoryLeftAdjoint (L₂ ≫ e.hom)
      (e.inv ≫ (fullSubcategory X' R_P).ι) :=
    isQuasicategoryLeftAdjoint_comp L₂ e.hom (fullSubcategory X' R_P).ι e.inv hL₂.adjunction hAdj_e
  have hι : (e.inv ≫ (fullSubcategory X' R_P).ι) ≫ (fullSubcategory X Q).ι =
      (fullSubcategory X P).ι := by
    rw [Category.assoc, ← nestedIso_hom_ι h, Iso.inv_hom_id_assoc]
  have hAdj' : IsQuasicategoryLeftAdjoint L' (fullSubcategory X P).ι := by
    rw [← hι]
    exact isQuasicategoryLeftAdjoint_comp L₁ (L₂ ≫ e.hom) (fullSubcategory X Q).ι
      (e.inv ≫ (fullSubcategory X' R_P).ι) hL₁.adjunction hAdj_L₂e
  -- `L` and `L'` are both left adjoint to the inclusion, hence homotopic.
  have hHom : AreHomotopic (L ≫ (fullSubcategory X P).ι) (L' ≫ (fullSubcategory X P).ι) :=
    (hAdj.areHomotopic_leftAdjoint hAdj').comp_right (fullSubcategory X P).ι
  refine ⟨hAdj, hLex, max κ₁ κ₂, inferInstance, inferInstance, hκ,
    fun hK d ↦ hκ₁.exists_colimit (hK.of_le hκ₁.isRegular (le_max_left _ _)) d,
    fun hK c hc ↦ ?_⟩
  have hK₁ := hK.of_le hκ₁.isRegular (le_max_left _ _)
  have hK₂ := hK.of_le hκ₂.isRegular (le_max_right _ _)
  have hcol' : IsColimitDiagram (c ≫ L' ≫ (fullSubcategory X P).ι) := by
    have heq : c ≫ L' ≫ (fullSubcategory X P).ι =
        ((c ≫ L₁) ≫ L₂ ≫ (fullSubcategory X' R_P).ι) ≫ (fullSubcategory X Q).ι := by
      dsimp only [L', e]
      rw [Category.assoc, Category.assoc, Category.assoc, nestedIso_hom_ι h]
      simp only [Category.assoc]
      rfl
    exact (congrArg IsColimitDiagram heq).mpr
      (hL₁.adjunction.isColimitDiagram_comp_right (isFullyFaithful_fullSubcategory_ι Q)
        (hκ₁.exists_colimit hK₁) (hκ₁.preserves_colimit hK₁) _
        (hκ₂.preserves_colimit hK₂ _ (hL₁.adjunction.isColimitDiagram_comp c hc)))
  exact (isColimitDiagram_iff_of_areHomotopic (hHom.comp_left c)).2 hcol'

/-- **Accessible left exact localizations compose.** In the situation of
`IsAccessibleLeftExactLocalization.of_restrict`, the composite of the two reflectors is an
accessible left exact localization of `X` onto the full subcategory on `P`. -/
theorem IsAccessibleLeftExactLocalization.exists_of_restrict
    (hL₁ : IsAccessibleLeftExactLocalization Q L₁)
    (hL₂ : IsAccessibleLeftExactLocalization (restrictObjectProperty P Q) L₂) (h : P ≤ Q) :
    ∃ L : X ⟶ (fullSubcategory X P : SSet.{u + 1}), IsAccessibleLeftExactLocalization P L := by
  let X' := (fullSubcategory X Q : SSet.{u + 1})
  let R_P := restrictObjectProperty P Q
  let : (fullSubcategory X P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  let : X'.Quasicategory := fullSubcategory_quasicategory Q
  let : (fullSubcategory X' R_P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory R_P
  let e := nestedIso h
  have hAdj_L₂e : IsQuasicategoryLeftAdjoint (L₂ ≫ e.hom)
      (e.inv ≫ (fullSubcategory X' R_P).ι) :=
    isQuasicategoryLeftAdjoint_comp L₂ e.hom (fullSubcategory X' R_P).ι e.inv hL₂.adjunction
      (isQuasicategoryLeftAdjoint_of_iso e)
  have hι : (e.inv ≫ (fullSubcategory X' R_P).ι) ≫ (fullSubcategory X Q).ι =
      (fullSubcategory X P).ι := by
    rw [Category.assoc, ← nestedIso_hom_ι h, Iso.inv_hom_id_assoc]
  refine ⟨L₁ ≫ L₂ ≫ e.hom, hL₁.of_restrict hL₂ h ?_ ?_⟩
  · rw [← hι]
    exact isQuasicategoryLeftAdjoint_comp L₁ (L₂ ≫ e.hom) (fullSubcategory X Q).ι
      (e.inv ≫ (fullSubcategory X' R_P).ι) hL₁.adjunction hAdj_L₂e
  · exact IsKappaLeftExact.comp hL₁.leftExact
      (IsKappaLeftExact.comp hL₂.leftExact (isLeftExact_of_isIso e.hom))

end Composition

/-! ### Topological and cotopological localizations -/

section TopologicalCotopological

variable {L : X ⟶ (fullSubcategory X P : SSet.{u + 1})}

/-- Two left adjoints of the inclusion of a full subcategory invert the same arrows. -/
theorem invertedArrows_eq_of_isQuasicategoryLeftAdjoint
    {L' : X ⟶ (fullSubcategory X P : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X P).ι)
    (hL' : IsQuasicategoryLeftAdjoint L' (fullSubcategory X P).ι) :
    invertedArrows L = invertedArrows L' :=
  Set.ext fun f ↦ (mem_invertedArrows_iff_sees hL f).trans (mem_invertedArrows_iff_sees hL' f).symm

/-- A reflector onto a topological reflective subcategory is a topological localization: the
condition of HTT Definition 6.2.1.4 does not depend on the choice of the left adjoint. -/
theorem IsTopologicalReflectiveSubcategory.isTopologicalLocalization
    (hP : IsTopologicalReflectiveSubcategory.{u + 1, u} P)
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X P).ι) :
    IsTopologicalLocalization.{u + 1, u} L := by
  obtain ⟨L', hL', hW⟩ := hP
  exact ⟨isLocalizationFunctor_of_leftAdjoint_fullSubcategory _ hL,
    invertedArrows_eq_of_isQuasicategoryLeftAdjoint hL hL' ▸ hW⟩

/-- **A topological and cotopological localization is trivial.** Let the full subcategory on `P` be
an accessible left exact localization of the ∞-topos `X`, stable under equivalence. If it is both
topological (HTT Definition 6.2.1.4) and cotopological (HTT Definition 6.5.2.17), then it is all
of `X`. -/
theorem IsAccessibleLeftExactLocalization.eq_top_of_isTopologicalLocalization
    [P.IsClosedUnderIsomorphisms] (hL : IsAccessibleLeftExactLocalization P L)
    (hX : IsInfinityTopos.{u, u + 1} X) (htop : IsTopologicalLocalization.{u + 1, u} L)
    (hcotop : IsCotopologicalLocalization P) : P = ⊤ :=
  (hL.topologicalPart_eq_of_isTopologicalLocalization hX htop).symm.trans
    ((hL.isCotopologicalLocalization_iff_topologicalPart_eq_top hX).1 hcotop)

end TopologicalCotopological

/-! ### The hypercomplete objects of a localization -/

section HypercompleteOver

/-- The arrows of `X` which are `∞`-connective morphisms of the full subcategory on `Q`. -/
@[expose] def infinityConnectiveEdgesOver (Q : ObjectProperty X.HomotopyCategory) :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ X) :=
  { f | ∃ g ∈ infinityConnectiveEdges (fullSubcategory X Q : SSet.{u + 1}),
    g ≫ (fullSubcategory X Q).ι = f }

/-- The objects of `X` which have the property `Q` and are hypercomplete as objects of the full
subcategory `X'` on `Q`: they are local for the `∞`-connective morphisms of `X'`. The full
subcategory of `X` on these objects is `(X')^∧` (`restrictObjectProperty_hypercompleteObjectsOver`).
-/
@[expose] def hypercompleteObjectsOver (Q : ObjectProperty X.HomotopyCategory) :
    ObjectProperty X.HomotopyCategory :=
  Q ⊓ localObjectsFor (infinityConnectiveEdgesOver Q)

omit [X.Quasicategory] in
theorem hypercompleteObjectsOver_le (Q : ObjectProperty X.HomotopyCategory) :
    hypercompleteObjectsOver Q ≤ Q :=
  inf_le_left

instance isClosedUnderIsomorphisms_hypercompleteObjectsOver [Q.IsClosedUnderIsomorphisms] :
    (hypercompleteObjectsOver Q).IsClosedUnderIsomorphisms :=
  ⟨fun i hz ↦ ⟨Q.prop_of_iso i hz.1, fun f hf ↦ Sees.of_iso (hz.2 f hf) i⟩⟩

/-- The objects of the full subcategory `X'` on `Q` which lie in `hypercompleteObjectsOver Q` are
the hypercomplete objects of `X'`. -/
theorem restrictObjectProperty_hypercompleteObjectsOver (Q : ObjectProperty X.HomotopyCategory) :
    restrictObjectProperty (hypercompleteObjectsOver Q) Q =
      hypercompleteObjects (fullSubcategory X Q : SSet.{u + 1}) := by
  let : (fullSubcategory X Q : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory Q
  refine funext fun z ↦ propext ?_
  induction z using HomotopyCategory.rec with
  | mk w =>
    constructor
    · exact fun hz f hf ↦ (sees_ι_iff w f).1 (hz.2 _ ⟨f, hf, rfl⟩)
    · refine fun hz ↦ ⟨(mem_fullSubcategory_obj_zero Q _).1 w.property, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      exact (sees_ι_iff w g).2 (hz g hg)

variable {L₁ : X ⟶ (fullSubcategory X Q : SSet.{u + 1})}

/-- **The hypercompletion of a localization is a localization.** Let the full subcategory `X'` on
`Q` be an accessible left exact localization of the ∞-topos `X`. Then the hypercomplete objects of
`X'` form an accessible left exact localization of `X`. -/
theorem IsAccessibleLeftExactLocalization.exists_hypercompleteObjectsOver
    (hL₁ : IsAccessibleLeftExactLocalization Q L₁) (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ L : X ⟶ (fullSubcategory X (hypercompleteObjectsOver Q) : SSet.{u + 1}),
      IsAccessibleLeftExactLocalization (hypercompleteObjectsOver Q) L := by
  let : (fullSubcategory X Q : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory Q
  have hQ : IsInfinityTopos.{u, u + 1} (fullSubcategory X Q : SSet.{u + 1}) :=
    hL₁.isInfinityTopos hX
  have key : ∀ {S : ObjectProperty (fullSubcategory X Q : SSet.{u + 1}).HomotopyCategory},
      S = hypercompleteObjects (fullSubcategory X Q : SSet.{u + 1}) →
      ∃ M : (fullSubcategory X Q : SSet.{u + 1}) ⟶
          (fullSubcategory (fullSubcategory X Q : SSet.{u + 1}) S : SSet.{u + 1}),
        IsAccessibleLeftExactLocalization S M := by
    rintro S rfl
    exact hQ.exists_accessibleLeftExactLocalization_hypercompletion
  obtain ⟨L₂, hL₂⟩ := key (restrictObjectProperty_hypercompleteObjectsOver Q)
  exact hL₁.exists_of_restrict hL₂ (hypercompleteObjectsOver_le Q)

/-- **The factorization of HTT Proposition 6.5.2.19 for the hypercompletion of a topological
localization.** Let the full subcategory `X'` on `Q` be an accessible left exact localization of the
∞-topos `X` which is topological, and let `X''` be the full subcategory on the hypercomplete objects
of `X'`. Then `X''` is a cotopological localization of the topological localization `X'` of `X`. -/
theorem IsAccessibleLeftExactLocalization.factorization_hypercompleteObjectsOver
    (hL₁ : IsAccessibleLeftExactLocalization Q L₁) (hX : IsInfinityTopos.{u, u + 1} X)
    (htop : IsTopologicalLocalization.{u + 1, u} L₁) :
    IsTopologicalCotopologicalFactorization (hypercompleteObjectsOver Q) Q := by
  let : (fullSubcategory X Q : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory Q
  refine ⟨hypercompleteObjectsOver_le Q, ⟨L₁, hL₁.adjunction, htop⟩, ?_⟩
  rw [restrictObjectProperty_hypercompleteObjectsOver]
  exact (hL₁.isInfinityTopos hX).isCotopologicalLocalization_hypercompleteObjects

/-- If the full subcategory `X'` on `Q` is hypercomplete, then all of its objects are hypercomplete.
-/
theorem hypercompleteObjectsOver_eq_of_hypercompletion_eq_top
    (h : hypercompletion (fullSubcategory X Q : SSet.{u + 1}) = ⊤) :
    hypercompleteObjectsOver Q = Q := by
  refine le_antisymm (hypercompleteObjectsOver_le Q) fun z hz ↦ ⟨hz, ?_⟩
  induction z using HomotopyCategory.rec with
  | mk v =>
    let w : (fullSubcategory X Q : SSet.{u + 1}) _⦋0⦌ :=
      ⟨v, (mem_fullSubcategory_obj_zero Q v).2 hz⟩
    have hw : hypercompleteObjects (fullSubcategory X Q : SSet.{u + 1}) (HomotopyCategory.mk w) :=
      (mem_hypercompletion_vertex_iff w).1 (h ▸ trivial)
    have hw' : restrictObjectProperty (hypercompleteObjectsOver Q) Q (HomotopyCategory.mk w) :=
      (congrFun (restrictObjectProperty_hypercompleteObjectsOver Q) (HomotopyCategory.mk w)).mpr hw
    exact hw'.2

/-- If every object with the property `Q` is hypercomplete in the full subcategory `X'` on `Q`, then
`X'` is hypercomplete. -/
theorem hypercompletion_eq_top_of_hypercompleteObjectsOver_eq
    (h : hypercompleteObjectsOver Q = Q) :
    hypercompletion (fullSubcategory X Q : SSet.{u + 1}) = ⊤ := by
  refine fullSubcategory_eq_top_of_forall fun w ↦ ?_
  have hQ : Q (HomotopyCategory.mk w.val) := (mem_fullSubcategory_obj_zero Q _).1 w.property
  have hw : restrictObjectProperty (hypercompleteObjectsOver Q) Q (HomotopyCategory.mk w) :=
    (show hypercompleteObjectsOver Q (HomotopyCategory.mk w.val) from h.symm ▸ hQ)
  exact (congrFun (restrictObjectProperty_hypercompleteObjectsOver Q) (HomotopyCategory.mk w)).mp hw

/-- **The hypercompletion of a topological localization is topological only if nothing happens.**
Let the full subcategory `X'` on `Q` be an accessible left exact topological localization of the
∞-topos `X`, stable under equivalence. The full subcategory `(X')^∧` of `X` on the hypercomplete
objects of `X'` is a topological localization of `X` if and only if `X'` is hypercomplete. -/
theorem IsAccessibleLeftExactLocalization.isTopological_hypercompleteObjectsOver_iff
    [Q.IsClosedUnderIsomorphisms] (hL₁ : IsAccessibleLeftExactLocalization Q L₁)
    (hX : IsInfinityTopos.{u, u + 1} X) (htop : IsTopologicalLocalization.{u + 1, u} L₁) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (hypercompleteObjectsOver Q) ↔
      hypercompletion (fullSubcategory X Q : SSet.{u + 1}) = ⊤ := by
  constructor
  · intro hP
    obtain ⟨L, hL⟩ := hL₁.exists_hypercompleteObjectsOver hX
    have h₁ := hL.topologicalPart_eq_of_isTopologicalLocalization hX
      (hP.isTopologicalLocalization hL.adjunction)
    have h₂ := (hL₁.factorization_hypercompleteObjectsOver hX
      htop).eq_topologicalPart hX hL.adjunction
    exact hypercompletion_eq_top_of_hypercompleteObjectsOver_eq (h₁.symm.trans h₂.symm)
  · intro h
    rw [hypercompleteObjectsOver_eq_of_hypercompletion_eq_top h]
    exact ⟨L₁, hL₁.adjunction, htop.2⟩

/-- The contrapositive used in applications: if `X'` is not hypercomplete, then `(X')^∧` is not a
topological localization of `X`. -/
theorem IsAccessibleLeftExactLocalization.not_isTopological_hypercompleteObjectsOver
    [Q.IsClosedUnderIsomorphisms] (hL₁ : IsAccessibleLeftExactLocalization Q L₁)
    (hX : IsInfinityTopos.{u, u + 1} X) (htop : IsTopologicalLocalization.{u + 1, u} L₁)
    (hne : hypercompletion (fullSubcategory X Q : SSet.{u + 1}) ≠ ⊤) :
    ¬ IsTopologicalReflectiveSubcategory.{u + 1, u} (hypercompleteObjectsOver Q) := fun h ↦
  hne ((hL₁.isTopological_hypercompleteObjectsOver_iff hX htop).1 h)

end HypercompleteOver

/-! ### The hypercompletion of an ∞-topos -/

/-- **The hypercompletion is not a topological localization.** If the hypercomplete objects of an
∞-topos `X` form a topological localization of `X`, then `X` is hypercomplete. -/
theorem IsInfinityTopos.hypercompletion_eq_top_of_isTopologicalReflectiveSubcategory
    (hX : IsInfinityTopos.{u, u + 1} X)
    (hP : IsTopologicalReflectiveSubcategory.{u + 1, u} (hypercompleteObjects X)) :
    hypercompletion X = ⊤ := by
  obtain ⟨L, hL⟩ := hX.exists_accessibleLeftExactLocalization_hypercompletion
  have : (hypercompleteObjects X).IsClosedUnderIsomorphisms :=
    ⟨fun i hz f hf ↦ Sees.of_iso (hz f hf) i⟩
  have h := hL.eq_top_of_isTopologicalLocalization hX
    (hP.isTopologicalLocalization hL.adjunction) hX.isCotopologicalLocalization_hypercompleteObjects
  exact fullSubcategory_eq_top_of_forall fun v ↦
    (show hypercompleteObjects X (HomotopyCategory.mk v) from h ▸ trivial)

end

end HigherToposTheory
