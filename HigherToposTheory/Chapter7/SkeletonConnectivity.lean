module

public import HigherToposTheory.Chapter7.SpacesConnectivity

import LeanFormalizations.Quasicategories.ExInfinityFibrant
import LeanFormalizations.Quasicategories.ExInfinityWeakEquivalence

/-!
# Skeleta and connectivity

Let `X` be a simplicial set. The inclusion of its `n`-skeleton induces an `n`-connective map of
spaces `|sk_n X| ⟶ |X|`. This is the input to
[HTT Example 7.2.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=736) (April 9, 2017,
printed p. 718), where a space is compared with its skeleta.

More generally, let `i : A ⟶ B` be a monomorphism of simplicial sets which is bijective on
simplices of dimension less than `d`. The subdivision of `Δʲ` has dimension `j`. So every map from
it to `B` factors through `A` if `j < d`. In other words, `Ex(i)` has the same property as `i`, and
hence so does `Ex^∞(i)`. This is a map of Kan complexes with the right lifting property against
`∂Δʲ ⟶ Δʲ` for `j < d`, so it is connective in this range
(`isNConnective_spacesEdgeOfHom_of_hasLiftingProperty`). Since `X ⟶ Ex^∞(X)` is a weak homotopy
equivalence, the same holds for the map `|A| ⟶ |B|`. No simplicial approximation theorem is needed.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (exIterate exInfinity exInfinityι exInfinityUnit
  exInfinityIsColimit exInfinityCocone kanComplex_exInfinity
  isIso_toKanHomotopyCategory_map_exInfinityUnit)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- The singular simplicial set of a topological space, as a Kan complex. -/
@[expose] def singularKan : TopCat.{u} ⥤ KanCat.{u} :=
  ObjectProperty.lift _ TopCat.toSSet singularSet_kanComplex

/-! ### The dimension of subdivisions -/

/-- The subdivision of the standard `k`-simplex has dimension at most `k`. -/
private theorem hasDimensionLT_sd (k : ℕ) :
    (SimplexCategory.sd.{u}.obj ⦋k⦌).HasDimensionLT (k + 1) where
  degenerate_eq_top n hn := by
    ext s
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
    by_contra hs
    have hs' : StrictMono s.obj :=
      (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).1 hs
    let c (i : Fin (n + 1)) : ℕ := (s.obj i).finset.card
    have hc : StrictMono c := fun i j hij ↦ Finset.card_lt_card (hs' hij)
    have hpos (i : Fin (n + 1)) : 0 < c i := Finset.card_pos.2 (s.obj i).nonempty
    have hle (i : Fin (n + 1)) : c i ≤ k + 1 := by
      have h (t : Finset (ULift.{u} (Fin (k + 1)))) : t.card ≤ k + 1 :=
        (Finset.card_le_univ t).trans (by simp)
      exact h _
    have := Fintype.card_le_of_injective
      (fun i ↦ (⟨c i - 1, by have := hpos i; have := hle i; omega⟩ : Fin (k + 1)))
      (fun i j hij ↦ hc.injective (by
        have h := Fin.val_eq_of_eq hij
        have := hpos i
        have := hpos j
        dsimp at h
        omega))
    simp at this
    omega

/-! ### Maps which are bijective in low degrees -/

/-- Monomorphisms which are bijective on simplices of dimension less than `d`. -/
private structure IsBijectiveBelow (d : ℕ) {A B : SSet.{u}} (i : A ⟶ B) : Prop where
  mono : Mono i
  surjective : ∀ j < d, Function.Surjective (i.app (op ⦋j⦌))

private theorem IsBijectiveBelow.exists_factor {d : ℕ} {A B : SSet.{u}} {i : A ⟶ B}
    (hi : IsBijectiveBelow d i) {K : SSet.{u}} [K.HasDimensionLT d] (f : K ⟶ B) :
    ∃ g : K ⟶ A, g ≫ i = f := by
  have := hi.mono
  have h : (Subcomplex.range i).preimage f = ⊤ := by
    rw [Subcomplex.eq_top_iff_of_hasDimensionLT _ d]
    intro j hj x _
    exact hi.surjective j hj _
  have h' : Subcomplex.range f ≤ Subcomplex.range i := by
    rintro n _ ⟨x, rfl⟩
    exact (h ▸ Set.mem_univ x : x ∈ ((Subcomplex.range i).preimage f).obj n)
  refine ⟨Subcomplex.lift f h' ≫ inv (Subcomplex.toRange i), ?_⟩
  rw [Category.assoc, (IsIso.inv_comp_eq (Subcomplex.toRange i)).2
    (Subcomplex.toRange_ι i).symm, Subcomplex.lift_ι]

private theorem IsBijectiveBelow.ex_map {d : ℕ} {A B : SSet.{u}} {i : A ⟶ B}
    (hi : IsBijectiveBelow d i) : IsBijectiveBelow d (SSet.ex.map i) where
  mono := by
    have := hi.mono
    exact SSet.ex.map_mono i
  surjective j hj y := by
    have := hasDimensionLT_sd.{u} j
    have : (SimplexCategory.sd.{u}.obj ⦋j⦌).HasDimensionLT d :=
      hasDimensionLT_of_le _ (j + 1) _ hj
    obtain ⟨g, hg⟩ := hi.exists_factor (K := SimplexCategory.sd.{u}.obj ⦋j⦌) (ULift.down y)
    exact ⟨ULift.up g, congrArg ULift.up hg⟩

private theorem IsBijectiveBelow.exIterate_map {d : ℕ} {A B : SSet.{u}} {i : A ⟶ B}
    (hi : IsBijectiveBelow d i) (m : ℕ) : IsBijectiveBelow d ((exIterate m).map i) := by
  induction m with
  | zero => exact hi
  | succ m ih => exact ih.ex_map

private theorem IsBijectiveBelow.exInfinity_map {d : ℕ} {A B : SSet.{u}} {i : A ⟶ B}
    (hi : IsBijectiveBelow d i) : IsBijectiveBelow d (exInfinity.map i) where
  mono := by
    have := hi.mono
    exact exInfinity.map_mono i
  surjective j hj y := by
    obtain ⟨m, x, hx⟩ := Types.jointly_surjective _
      (isColimitOfPreserves ((evaluation _ _).obj (op ⦋j⦌)) (exInfinityIsColimit B)) y
    obtain ⟨z, hz⟩ := (hi.exIterate_map m).surjective j hj x
    refine ⟨((exInfinityι m).app A).app _ z, ?_⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((exInfinityι m).naturality i)
      (op ⦋j⦌)) z).symm.trans ?_
    refine Eq.trans ?_ hx
    exact congrArg (((exInfinityι m).app B).app (op ⦋j⦌)) hz

private theorem IsBijectiveBelow.hasLiftingProperty {d : ℕ} {A B : SSet.{u}} {i : A ⟶ B}
    (hi : IsBijectiveBelow d i) {k : ℕ} (hk : k < d) :
    HasLiftingProperty (SSet.boundary.{u} k).ι i := by
  have := hi.mono
  refine ⟨fun {a g} sq ↦ ?_⟩
  obtain ⟨z, hz⟩ := hi.surjective k hk (SSet.yonedaEquiv g)
  have hzg : SSet.yonedaEquiv.symm z ≫ i = g := by
    rw [SSet.yonedaEquiv_symm_comp, hz, Equiv.symm_apply_apply]
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm z, ?_, hzg⟩
  rw [← cancel_mono i, Category.assoc, hzg, sq.w]

/-! ### Connectivity of realizations -/

/-- **Maps which are bijective in low degrees are connective.** Let `i : A ⟶ B` be a monomorphism of
simplicial sets which is surjective on simplices of dimension less than `d`. Then the map of spaces
`|A| ⟶ |B|` is `n`-connective if all natural numbers `k ≤ n` are less than `d`. -/
theorem isNConnective_singularKan_map_of_surjective {A B : SSet.{u}} (i : A ⟶ B) [Mono i] {d : ℕ}
    (hi : ∀ j < d, Function.Surjective (i.app (op ⦋j⦌))) {n : WithBot (WithTop ℕ)}
    (hn : ∀ k : ℕ, ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ n → k < d) :
    IsNConnective n (spacesEdgeOfHom (singularKan.map (toTop.map i))) := by
  let E : SSet.{u} ⥤ KanCat.{u} := ObjectProperty.lift _ exInfinity kanComplex_exInfinity
  have hE : IsNConnective n (spacesEdgeOfHom (E.map i)) :=
    isNConnective_spacesEdgeOfHom_of_hasLiftingProperty _ n fun k hk ↦
      (IsBijectiveBelow.exInfinity_map ⟨inferInstance, hi⟩).hasLiftingProperty (hn k hk)
  -- Compare `Ex^∞` with the singular simplicial set of the realization.
  let η (S : SSet.{u}) : E.obj S ⟶ singularKan.obj (toTop.obj (exInfinity.obj S)) :=
    ObjectProperty.homMk (sSetTopAdj.unit.app (exInfinity.obj S))
  let θ (S : SSet.{u}) : singularKan.obj (toTop.obj S) ⟶
      singularKan.obj (toTop.obj (exInfinity.obj S)) :=
    singularKan.map (toTop.map (exInfinityUnit.app S))
  have hη (S : SSet.{u}) : simplicialGeometricWeakEquivalences (η S).hom :=
    simplicialGeometricWeakEquivalences_unit _
  have hθ (S : SSet.{u}) : simplicialGeometricWeakEquivalences (θ S).hom :=
    (singular_map_weakEquivalence_iff _).2
      (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _
        (isIso_toKanHomotopyCategory_map_exInfinityUnit S))
  have hE' := (isNConnective_spacesEdgeOfHom_iff_of_weakEquivalences (f := E.map i)
    (g := singularKan.map (toTop.map (exInfinity.map i))) (η A) (η B)
    (ObjectProperty.hom_ext _ (sSetTopAdj.unit.naturality (exInfinity.map i))) (hη A) (hη B) n).1 hE
  refine (isNConnective_spacesEdgeOfHom_iff_of_weakEquivalences (θ A) (θ B) ?_
    (hθ A) (hθ B) n).2 hE'
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun f ↦ singularKan.map (toTop.map f)) (exInfinityUnit.naturality i)

/-- **Skeleta are highly connected.** For every simplicial set `X` the map `|sk X| ⟶ |X|` from the
realization of the subcomplex generated by the simplices of dimension less than `d` is
`n`-connective, if all natural numbers `k ≤ n` are less than `d`. For `d = n + 1` this is the
`n`-skeleton. -/
theorem isNConnective_singularKan_map_skeleton (X : SSet.{u}) {d : ℕ} {n : WithBot (WithTop ℕ)}
    (hn : ∀ k : ℕ, ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ n → k < d) :
    IsNConnective n (spacesEdgeOfHom (singularKan.map (toTop.map (X.skeleton d).ι))) := by
  refine isNConnective_singularKan_map_of_surjective _ (fun j hj x ↦ ?_) hn
  exact ⟨⟨x, X.mem_skeleton x hj⟩, rfl⟩

end

end HigherToposTheory
