module

public import HigherToposTheory.Chapter7.InfinityToposHypercompleteMorphisms
public import HigherToposTheory.Chapter7.NonHypercompleteNoetherianSpace
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.InitialSourceMonomorphisms

/-!
# Hypercomplete and non-hypercomplete morphisms of one ∞-topos

Let `X` be the ∞-topos of sheaves of spaces on the infinite pseudosphere. It is not hypercomplete.

* Some morphism `f : x ⟶ 1` to a final object is not hypercomplete. So `f` is not `n`-truncated for
  any `n`. By [HTT Remark 6.5.2.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=691), the
  projection `x × u ⟶ u` is not hypercomplete either for any effective epimorphism `u ⟶ 1`, so no
  cover makes `f` hypercomplete.
* The morphism `0 ⟶ 1` from an initial object to a final object is a monomorphism, so it is
  hypercomplete, but it is not an equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal IsInitial exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheoryExamples.HypercompleteMorphisms

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- If `X` is not hypercomplete, then some morphism to a given final object is not hypercomplete. By
cancellation, all morphisms of `X` would otherwise be hypercomplete. -/
theorem exists_not_isHypercompleteMorphism (hX : hypercompletion X ≠ ⊤) {t : X _⦋0⦌}
    (ht : IsFinal X t) : ∃ (x : X _⦋0⦌) (f : Edge x t), ¬ IsHypercompleteMorphism f := by
  by_contra! h
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  refine hX (hypercompletion_eq_top_iff.2 fun g hg ↦ ?_)
  let g' := Edge.mk' (SSet.yonedaEquiv g)
  obtain ⟨b, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk (X.δ 0 _)))
  obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom (homMk g' ≫ homMk b)
  exact isIso_homMk_of_isNConnective_top_of_isHypercompleteMorphism hg
    ((isHypercompleteMorphism_iff_of_homMk_comp_eq (f := g') (g := b) ha.symm (h _ b)).2 (h _ a))

/-- **HTT Remark 6.5.2.22**, applied to a morphism which is not hypercomplete: no base change along
an effective epimorphism is hypercomplete. -/
theorem exists_forall_not_isHypercompleteMorphism_pseudoSphere :
    ∃ (x t : (sheavesOfSpace (ULift.{u + 1} (ULift.{u} PseudoSphere)) spaces.{u} :
        SSet.{u + 1}) _⦋0⦌) (f : Edge x t), IsFinal _ t ∧ ¬ IsHypercompleteMorphism f ∧
      ∀ ⦃p w : (sheavesOfSpace (ULift.{u + 1} (ULift.{u} PseudoSphere)) spaces.{u} :
          SSet.{u + 1}) _⦋0⦌⦄ ⦃f' : Edge p w⦄ ⦃q' : Edge p x⦄ ⦃q : Edge w t⦄
        ⦃s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (sheavesOfSpace (ULift.{u + 1} (ULift.{u} PseudoSphere)) spaces.{u} : SSet.{u + 1})⦄,
        IsEffectiveEpimorphism q → IsPullbackSquare s → IsSquareWithSides s f' q' q f →
          ¬ IsHypercompleteMorphism f' := by
  have hX := isInfinityTopos_sheavesOfSpace (ULift.{u + 1} (ULift.{u} PseudoSphere))
  have := hX.connectivityAmbient.quasicategory
  obtain ⟨t, ht⟩ := hX.connectivityAmbient.exists_isFinal
  obtain ⟨x, f, hf⟩ := exists_not_isHypercompleteMorphism
    hypercompletion_sheavesOfSpace_pseudoSphere_ne_top ht
  exact ⟨x, t, f, ht, hf, fun p w f' q' q s hq hs h ↦
    mt (hX.isHypercompleteMorphism_iff_of_isPullbackSquare hs h hq).1 hf⟩

private theorem edgeMapEndpoints {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y) :
    let q : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm f.edge
    q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
      q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
  dsimp only
  constructor
  · rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, f.src_eq]
  · rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 1),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, f.tgt_eq]

private theorem small_initial : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := by
  let e : (⊥_ SSet.{u + 1}) ⟶ (Functor.const _).obj (PEmpty : Type (u + 1)) := initial.to _
  intro n
  exact small_of_injective (f := fun _ ↦ (PUnit.unit : PUnit.{1}))
    fun x _ _ ↦ (PEmpty.elim (e.app n x) :)

/-- The morphism from an initial object to a final object of an ∞-topos is hypercomplete. If the
∞-topos is not hypercomplete, then this morphism is not an equivalence: otherwise every object is
initial. -/
theorem isHypercompleteMorphism_initial_final (hX : IsInfinityTopos.{u, u + 1} X)
    (hX' : hypercompletion X ≠ ⊤) {o t : X _⦋0⦌} (ho : IsInitial X o) (ht : IsFinal X t)
    (j : Edge o t) : IsHypercompleteMorphism j ∧ ¬ IsIso (homMk j) := by
  have := small_initial.{u}
  have hU := hX.hasSmallUniversalColimits (⊥_ SSet.{u + 1})
  refine ⟨hX.connectivityAmbient.isHypercompleteMorphism_of_isTruncatedMorphism (n := -1)
    (isMonomorphism_of_isInitialSource hU j ho), fun hj ↦ hX' ?_⟩
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  have hinit (z : X _⦋0⦌) : IsInitial X z := by
    obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom
      (ht'.from (HomotopyCategory.mk z) ≫ inv (homMk j))
    obtain ⟨h₀, h₁⟩ := edgeMapEndpoints e
    have h := isInitial_of_edge_to_isInitial hU (SSet.yonedaEquiv.symm e.edge) (h₁.symm ▸ ho)
    rw [h₀] at h
    exact h
  have hinit' (z : X _⦋0⦌) : Nonempty (Limits.IsInitial (HomotopyCategory.mk z)) :=
    ((SimplicialMap.isHInitial_iff_isInitial _).2 (hinit z)).isInitial_homotopyCategory
  refine hypercompletion_eq_top_iff.2 fun g _ ↦ ?_
  obtain ⟨h₀⟩ := hinit' (X.δ 1 (SSet.yonedaEquiv g))
  obtain ⟨h₁⟩ := hinit' (X.δ 0 (SSet.yonedaEquiv g))
  exact isIso_of_isInitial h₀ h₁ (homMk (Edge.mk' (SSet.yonedaEquiv g)))

/-- In the sheaves of spaces on the infinite pseudosphere, `0 ⟶ 1` is a hypercomplete morphism which
is not an equivalence. -/
theorem exists_isHypercompleteMorphism_not_isIso_pseudoSphere :
    ∃ (o t : (sheavesOfSpace (ULift.{u + 1} (ULift.{u} PseudoSphere)) spaces.{u} :
        SSet.{u + 1}) _⦋0⦌) (j : Edge o t), IsInitial _ o ∧ IsFinal _ t ∧
      IsHypercompleteMorphism j ∧ ¬ IsIso (homMk j) := by
  have hX := isInfinityTopos_sheavesOfSpace (ULift.{u + 1} (ULift.{u} PseudoSphere))
  have := hX.connectivityAmbient.quasicategory
  obtain ⟨t, ht⟩ := hX.connectivityAmbient.exists_isFinal
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨o, ho⟩ : ∃ o : (sheavesOfSpace (ULift.{u + 1} (ULift.{u} PseudoSphere)) spaces.{u} :
      SSet.{u + 1}) _⦋0⦌, IsInitial _ o := by
    have := small_initial.{u}
    obtain ⟨k, -, hk⟩ := hX.admitsSmallColimits (K := ⊥_ SSet.{u + 1}) (initial.to _)
    exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial
      (initialIsInitial (C := SSet.{u + 1})) k).1 hk⟩
  obtain ⟨j, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk o))
  exact ⟨o, t, j, ho, ht, isHypercompleteMorphism_initial_final hX
    hypercompletion_sheavesOfSpace_pseudoSphere_ne_top ho ht j⟩

end HigherToposTheoryExamples.HypercompleteMorphisms
