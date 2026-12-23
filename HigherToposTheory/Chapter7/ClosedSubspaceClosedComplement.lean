module

public import HigherToposTheory.Chapter7.ClosedSubspaceSheaves
public import HigherToposTheory.Chapter7.ClosedSubtoposSubterminals

import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter7.ClosedComplementLocality
import all HigherToposTheory.Chapter7.ClosedSubspaceSheaves
import all HigherToposTheory.Chapter7.ClosedSubtoposSubterminals
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections

/-!
# Sheaves of spaces on a closed subspace and closed complements

[HTT Corollary 7.3.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=779) states that for
an open subset `U` of a topological space `X` and `Y = X ∖ U`, the inclusion of `Y` induces a closed
immersion `Shv(Y) ⟶ Shv(X)` and an equivalence `Shv(Y) ⟶ Shv(X)/U`. We prove the second statement.
Here `Shv(X)/U` is the full subcategory of the sheaves `F` which are trivial on the subterminal
sheaf `s_U` of `U` (`closedComplement (openSubterminal U)`): the mapping space from `G` to `F` is
contractible for every sheaf `G` which admits a morphism to `s_U`
([HTT Lemma 7.3.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=777)).

* `isTrivialOn_openSubterminal_iff`: a sheaf of spaces `F` is trivial on `s_U` if and only if `F(V)`
  is contractible for every open subset `V` of `U`.
* `closedComplement_openSubterminal`: so `Shv(X)/U` is the subcategory `sheavesTrivialOn spaces U`.
* `categoricalEquivalences_lift_sheafDirectImage`, `categoricalEquivalences_sheafDirectImage_compl`:
  the direct image functor is an equivalence from `Shv(Z)` onto `Shv(X)/U`, for a map `f : Z ⟶ X`
  which identifies `Z` with `X ∖ U`, and for the inclusion of the subspace `X ∖ U`.

## Proof

By HTT Lemma 7.3.2.4, `F` is trivial on `s_U` if and only if there is a morphism `s_U ⟶ F` which,
together with the identity of `s_U`, exhibits `s_U` as the product of `s_U` and `F`. This can be
tested on sections. Over an open subset of `U` the condition says that `F(V)` is contractible, and
over the other open subsets it is empty, because `s_U` has no sections there. If all `F(V)` with
`V ⊆ U` are contractible, then the projection from the product of `s_U` and `F` to `s_U` is an
equivalence over every open subset. An inverse followed by the projection to `F` gives the morphism
`s_U ⟶ F`.

## What is not proved

That `f_⋆` is a closed immersion in the sense of
[HTT Definition 7.3.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=778) also requires a
left exact left adjoint of `f_⋆`. This would follow from
[HTT Proposition 7.3.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=776) for `Shv(X)`: the
inclusion of `Shv(X)/U` has a left exact left adjoint.

As elsewhere, `X` lies in `Type (u + 1)` for sheaves with values in `spaces.{u}`. For a space in
`Type u` use its lift.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

open ClosedComplementLocality

/-! ### Products with a final object or with the empty space -/

section Pair

variable {C D : SSet.{v}}

/-- The binary cone on an edge `g : U ⟶ V` is mapped to the binary cone on the image of `g`. -/
theorem originalProductCone_map {U V : C _⦋0⦌} (g : C.Edge U V) (p : C ⟶ D) :
    originalProductCone g ≫ p = originalProductCone (g.map p) := by
  apply pairConePushout.hom_ext
  · refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ p) (pairConePushout.inl_desc _ _ _))).trans
        (Eq.trans ?_ (pairConePushout.inl_desc _ _ _).symm)
    exact (Category.assoc _ _ _).trans (congrArg _ (SSet.const_comp _ _))
  · refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ p) (pairConePushout.inr_desc _ _ _))).trans
        (Eq.trans ?_ (pairConePushout.inr_desc _ _ _).symm)
    refine (Category.assoc _ _ _).trans (congrArg _ (SSet.yonedaEquiv.injective ?_))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl

/-- The image of the binary cone on `g` is a limit cone exactly when the binary cone on the image of
`g` is one. -/
theorem isLimitDiagram_originalProductCone_map_iff {U V : C _⦋0⦌} (g : C.Edge U V)
    (p : C ⟶ D) : IsLimitDiagram (originalProductCone g ≫ p) ↔
      IsLimitDiagram (originalProductCone (g.map p)) :=
  Iff.of_eq (congrArg (IsLimitDiagram (K := pairIndex)) (originalProductCone_map g p))

/-- An object is trivial on a final object if and only if it is final. -/
theorem isTrivialOn_iff_isFinal_of_isFinal [C.Quasicategory] {U V : C _⦋0⦌} (hU : IsFinal C U) :
    IsTrivialOn U V ↔ IsFinal C V := by
  rw [isTrivialOn_iff_rightMappingSpace, ← isTruncatedObject_neg_two_iff_isFinal]
  exact forall_congr' fun W ↦ forall_prop_of_true
    ((nonempty_homotopyHom_iff_nonempty_edge W U).2 (by
      obtain ⟨e, h₁, h₀⟩ := hU.exists_hom W
      exact ⟨SSet.Edge.mk e h₁ h₀⟩))

/-- The vertex of the binary shape with index `b`. -/
private abbrev pairVertex (b : Bool) : pairIndex.{v} _⦋0⦌ := SSet.yonedaEquiv (pairPoint b)

private theorem pairVertex_surjective (x : pairIndex.{v} _⦋0⦌) : ∃ b, pairVertex b = x := by
  obtain ⟨⟨b⟩, y, hy⟩ := Limits.Types.jointly_surjective_of_isColimit
    (Limits.isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
      (Limits.colimit.isColimit (Discrete.functor fun _ : Bool ↦ (Δ[0] : SSet.{v})))) x
  refine ⟨b, Eq.trans ?_ hy⟩
  exact congrArg ((pairPoint b).app (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))

/-- The leg with index `b` of a binary cone, as an edge. -/
private def pairLegEdge (q : simplicialLeftCone pairIndex.{v} ⟶ C) (b : Bool) :
    C.Edge (SSet.yonedaEquiv (simplicialLeftConePoint.app pairIndex ≫ q))
      ((simplicialLeftConeDiagram.app pairIndex ≫ q).app (op ⦋0⦌) (pairVertex b)) :=
  SSet.Edge.mk (SSet.yonedaEquiv (pairLeg b ≫ q))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, pairLeg_src])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, pairLeg_tgt, Category.assoc,
      SSet.yonedaEquiv_comp])

end Pair

/-! ### Trivial sheaves -/

variable {X : Type (u + 1)} [TopologicalSpace X]

private theorem sheafEvaluation_vertex (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (V : Opens X) : (sheafEvaluation spaces.{u} V).app (op ⦋0⦌) F = sheafValue F V :=
  sheafEvaluation_app_vertex F V

/-- The subterminal sheaf of `U` has final sections over the open subsets of `U`. -/
theorem isFinal_sheafValue_openSubterminal {U V : Opens X} (hV : V ≤ U) :
    IsFinal spaces.{u} (sheafValue (openSubterminal U) V) := by
  rw [sheafValue, openSubterminal, sheafDiagram_sheafOfDiagram]
  exact (exists_openSubterminalDiagram U).choose_spec.1 V hV

/-- The subterminal sheaf of `U` has no sections over the other open subsets. -/
theorem isEmpty_sheafSections_openSubterminal {U V : Opens X} (hV : ¬ V ≤ U) :
    IsEmpty ((sheafSections (openSubterminal U) V) _⦋0⦌) :=
  not_nonempty_iff.1 fun h ↦ hV (nonempty_sheafSections_openSubterminal_iff.1 h)

/-- An edge of `spaces` into an empty space is an equivalence. -/
private theorem isIso_homMk_of_isEmpty {x y : spaces.{u} _⦋0⦌} (e : SSet.Edge x y)
    (hy : IsEmpty ((spaces.vertexEquiv y).obj _⦋0⦌)) : IsIso (HomotopyCategory.homMk e) := by
  have hx : IsEmpty ((spaces.vertexEquiv x).obj _⦋0⦌) :=
    not_nonempty_iff.1 fun h ↦ not_nonempty_iff.2 hy (presheaves.spaceNonempty_of_edge e h)
  have h {z : spaces.{u} _⦋0⦌} (hz : IsEmpty ((spaces.vertexEquiv z).obj _⦋0⦌)) :
      IsTruncatedObject (-1) z := by
    let : (spaces.vertexEquiv z).obj.KanComplex := (spaces.vertexEquiv z).property
    rw [← spaces.ofKan_vertexEquiv z]
    exact (isTruncatedObject_spaces_iff (-1) (spaces.vertexEquiv z).obj).2
      (isHomotopyTruncated_of_isEmpty (by decide))
  have hi : LeanFormalizations.Quasicategories.IsInitial spaces.{u} y := by
    rw [← spaces.ofKan_vertexEquiv y]
    refine spaces_initial_of_empty _ (isInitial_of_isEmpty fun n ↦ ⟨fun a ↦ hy.false
      ((spaces.vertexEquiv y).obj.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a)⟩)
  obtain ⟨d, h₁, h₀⟩ := hi.exists_hom x
  have := subterminalHom_subsingleton (h hx) x
  have := subterminalHom_subsingleton (h hy) y
  exact ⟨HomotopyCategory.homMk (SSet.Edge.mk d h₁ h₀), Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩

/-- If `F` has final sections over the open subsets of `U`, then there is a morphism from the
subterminal sheaf of `U` to `F`. -/
theorem nonempty_edge_openSubterminal {U : Opens X}
    {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hF : ∀ V ≤ U, IsFinal spaces.{u} (sheafValue F V)) :
    Nonempty (SSet.Edge (openSubterminal U) F) := by
  -- The product of the two sheaves projects to the first factor by an equivalence.
  let W (b : Bool) : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    bif b then F else openSubterminal U
  let p : pairIndex.{u + 1} ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
    Limits.Sigma.desc fun b ↦ SSet.const (W b)
  have hp (b : Bool) : p.app (op ⦋0⦌) (pairVertex b) = W b := by
    rw [← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.yonedaEquiv (Limits.Sigma.ι_comp_desc _ b)).trans
      (SSet.yonedaEquiv_const _)
  have : FunctorToTypes.Small.{u} pairIndex.{u + 1} := fun _ ↦ inferInstance
  obtain ⟨q, hq, -, hlim⟩ := exists_limitDiagram_sheavesOfSpace_spaces p
  have hq' (b : Bool) : (simplicialLeftConeDiagram.app pairIndex ≫ q).app (op ⦋0⦌)
      (pairVertex b) = W b := hq ▸ hp b
  let e := (pairLegEdge q false).ofEq rfl (hq' false)
  let e' := (pairLegEdge q true).ofEq rfl (hq' true)
  have he : IsIso (HomotopyCategory.homMk e) := by
    refine isIso_homMk_of_fullSubcategory _ _
      ((LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2 fun a ↦ ?_)
    obtain ⟨V, rfl⟩ := nerveVertex_surjective a
    by_cases hV : V.unop ≤ U
    · refine isIso_homMk_of_isFinal ((isTruncatedObject_neg_two_iff_isFinal _).1 ?_)
        (isFinal_sheafValue_openSubterminal hV) _
      refine (hlim V.unop).isTruncatedObject fun v ↦ ?_
      obtain ⟨b, rfl⟩ := pairVertex_surjective v
      change IsTruncatedObject (-2) ((sheafEvaluation spaces.{u} V.unop).app (op ⦋0⦌)
        ((simplicialLeftConeDiagram.app pairIndex ≫ q).app (op ⦋0⦌) (pairVertex b)))
      rw [hq' b, sheafEvaluation_vertex, isTruncatedObject_neg_two_iff_isFinal]
      cases b
      · exact isFinal_sheafValue_openSubterminal hV
      · exact hF _ hV
    · exact isIso_homMk_of_isEmpty _ (isEmpty_sheafSections_openSubterminal hV)
  exact (nonempty_homotopyHom_iff_nonempty_edge _ _).1
    ⟨inv (HomotopyCategory.homMk e) ≫ HomotopyCategory.homMk e'⟩

/-- **Sheaves trivial on an open subset.** A sheaf of spaces `F` is trivial on the subterminal sheaf
of `U` if and only if `F(V)` is contractible for every open subset `V` of `U`. It is not enough that
`F(U)` is contractible. -/
theorem isTrivialOn_openSubterminal_iff (U : Opens X)
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsTrivialOn (openSubterminal U) F ↔ ∀ V ≤ U, IsFinal spaces.{u} (sheafValue F V) := by
  constructor
  · intro h V hV
    obtain ⟨g, hg⟩ := isTrivialOn_iff_exists_originalProductCone.1 h
    have hlim := (isLimitDiagram_sheavesOfSpace_iff_of_finite admitsFiniteColimits_op_spaces _).1
      hg V
    have hV' := isTrivialOn_iff_exists_originalProductCone.2
      ⟨_, (isLimitDiagram_originalProductCone_map_iff g _).1 hlim⟩
    rw [sheafEvaluation_vertex, sheafEvaluation_vertex] at hV'
    exact (isTrivialOn_iff_isFinal_of_isFinal (isFinal_sheafValue_openSubterminal hV)).1 hV'
  · intro h
    obtain ⟨g⟩ := nonempty_edge_openSubterminal h
    refine isTrivialOn_iff_exists_originalProductCone.2 ⟨g,
      (isLimitDiagram_sheavesOfSpace_iff_of_finite admitsFiniteColimits_op_spaces _).2 fun V ↦ ?_⟩
    refine (isLimitDiagram_originalProductCone_map_iff g _).2 ?_
    by_cases hV : V ≤ U
    · refine (isLimitDiagram_originalProductCone_iff _).2 ?_
      change IsTrivialOn _ _
      rw [sheafEvaluation_vertex, sheafEvaluation_vertex]
      exact (isTrivialOn_iff_isFinal_of_isFinal (isFinal_sheafValue_openSubterminal hV)).2 (h V hV)
    · refine isLimitDiagram_of_isEmpty_value _
        (pairVertex false) ?_
      rw [← SSet.yonedaEquiv_comp, (originalProductCone_base_vertex _).1]
      refine (congrArg (fun y ↦ IsEmpty ((spaces.vertexEquiv y).obj _⦋0⦌)) ?_).mpr
        (isEmpty_sheafSections_openSubterminal hV)
      exact (SSet.yonedaEquiv_const _).trans (sheafEvaluation_vertex _ V)

/-- For sheaves of spaces the subcategory `sheavesTrivialOn spaces U` is the closed complement of
the subterminal sheaf of `U`. -/
theorem closedComplement_openSubterminal (U : Opens X) :
    closedComplement (openSubterminal U) = sheavesTrivialOn spaces.{u} U :=
  congrArg (fullSubcategory _) (funext fun F ↦ propext
    (isTrivialOn_openSubterminal_iff U (HomotopyCategory.objEquiv F)))

section Closed

variable {Z : Type (u + 1)} [TopologicalSpace Z] (f : C(Z, X)) (U : Opens X)

/-- The direct image of a sheaf on the closed complement of `U` is trivial on `U`. -/
theorem range_sheafDirectImage_le_closedComplement (hf : IsInducing f)
    (hU : Set.range f = (U : Set X)ᶜ) :
    Subcomplex.range (sheafDirectImage f spaces.{u}) ≤ closedComplement (openSubterminal U) := by
  rw [closedComplement_openSubterminal, ← closedDirectImage_ι f U hf hU]
  rintro n _ ⟨x, rfl⟩
  exact ((closedDirectImage spaces.{u} f U hf hU).app n x).property

/-- **Sheaves on a closed subspace.** Let `U` be an open subset of `X`, and let `f : Z ⟶ X` have the
induced topology and the image `X ∖ U`. The direct image functor `f_⋆ : Shv(Z) ⟶ Shv(X)` is an
equivalence onto the closed complement `Shv(X)/U`. -/
theorem categoricalEquivalences_lift_sheafDirectImage (hf : IsInducing f)
    (hU : Set.range f = (U : Set X)ᶜ) :
    categoricalEquivalences (Subcomplex.lift (sheafDirectImage f spaces.{u})
      (range_sheafDirectImage_le_closedComplement f U hf hU)) := by
  have key {A : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Subcomplex}
      (hA : A = sheavesTrivialOn spaces.{u} U)
      (h : Subcomplex.range (sheafDirectImage f spaces.{u}) ≤ A) :
      categoricalEquivalences (Subcomplex.lift (sheafDirectImage f spaces.{u}) h) := by
    subst hA
    exact categoricalEquivalences_closedDirectImage f U hf hU
  exact key (closedComplement_openSubterminal U) _

end Closed

/-- **HTT Corollary 7.3.2.10, second half.** Let `X` be a topological space, `U` an open subset and
`Y = X ∖ U`. The direct image along the inclusion of `Y` induces an equivalence
`Shv(Y) ⟶ Shv(X)/U`. -/
theorem categoricalEquivalences_sheafDirectImage_compl (U : Opens X) :
    categoricalEquivalences (Subcomplex.lift
      (sheafDirectImage (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(U : Set X)ᶜ, X)) spaces.{u})
      (range_sheafDirectImage_le_closedComplement _ U IsInducing.subtypeVal Subtype.range_coe)) :=
  categoricalEquivalences_lift_sheafDirectImage _ U IsInducing.subtypeVal Subtype.range_coe

end
end HigherToposTheory
