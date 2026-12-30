module

public import HigherToposTheory.Chapter6.ColimitCompletion.Construction
public import HigherToposTheory.Chapter6.ColimitCompletion.Statement
public import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
public import HigherToposTheory.Chapter6.UniversalColimits

/-!
# Clause (3) of HTT Lemma 6.3.4.2: one inclusion of the essential image

[HTT Lemma 6.3.4.2 (3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=628), April 9, 2017,
printed p. 610. For an ∞-category `E` admitting `κ`-small colimits, composition with `F`
induces `θ : Fun⁰(D, E) → Fun(C, E)`, which is to be fully faithful with essential image the
functors `f` such that each `f ∘ f̄_a` is a colimit diagram.

* `isColimitDiagram_of_mem_essImage_colimitRestriction`: every functor in the essential image of
  `θ` carries each `f̄_a` to a colimit diagram. This holds for any `F` satisfying clause (2).
* `completionFunctor_spec`: clauses (1), (2) and this inclusion of (3), all for the same
  constructed `F : C → D`.
* `RemainingRestrictionClause`: full faithfulness of `θ` and the converse inclusion of the
  essential image. The converse inclusion is proved for the completion of
  `ColimitCompletion.Construction` in `ColimitCompletion.EssentialImage`
  (`mem_essImage_colimitRestriction_completionFunctor`), and full faithfulness in
  `ColimitCompletion.FullyFaithful` (`isFullyFaithful_colimitRestriction`).
* `smallColimitCompletionStatement_of_remainingRestrictionClause`: these statements imply
  `SmallColimitCompletionStatement`, the statement of HTT Lemma 6.3.4.2 used by the Book.
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (PreservesKappaSmallColimits isKappaSmall_ulift_iff)
open HigherToposTheory.IndAmbient (lift liftCone isColimitDiagram_liftCone_iff)
open scoped Simplicial

universe u w

namespace HigherToposTheory.ColimitCompletion

noncomputable section

variable {C D : SSet.{u}} {κ : Cardinal.{u}} {ι : Type u} {shape : ι → SSet.{u}}
  (cone : ∀ a, simplicialRightCone (shape a) ⟶ C)

/-- **HTT Lemma 6.3.4.2 (3)**, one inclusion of the essential image: if `F` carries each
`f̄_a` to a colimit diagram, then every functor in the essential image of
`θ : Fun⁰(D, E) → Fun(C, E)` carries each `f̄_a` to a colimit diagram. -/
theorem isColimitDiagram_of_mem_essImage_colimitRestriction
    (hshape : ∀ a, HasCardinalLT (shape a).N κ) {F : C ⟶ D}
    (hF : ∀ a, IsColimitDiagram (cone a ≫ F)) {E : SSet.{max u w}} [E.Quasicategory]
    (f : lift.{u, w}.obj C ⟶ E)
    (hf : (mapHomotopyCategory (colimitRestriction (lift.{u, w}.map F) E κ)).essImage
      (HomotopyCategory.mk (functionSpaceVertexEquiv (lift.{u, w}.obj C) E f))) (a : ι) :
    IsColimitDiagram (liftCone.{u, w} (cone a) ≫ f) := by
  obtain ⟨y, ⟨e⟩⟩ := hf
  induction y using HomotopyCategory.rec with
  | mk y =>
    let G := (functionSpaceVertexEquiv (lift.{u, w}.obj D) E).symm y.val
    have hG : PreservesKappaSmallColimits G κ :=
      (mem_kappaColimitFunctors_obj_zero _ _ κ y.val).1 y.property
    have hy : (colimitRestriction (lift.{u, w}.map F) E κ).app (op ⦋0⦌) y =
        functionSpaceVertexEquiv _ E (lift.{u, w}.map F ≫ G) := by
      have hyv : y.val = functionSpaceVertexEquiv _ E G := (Equiv.apply_symm_apply _ _).symm
      change ((pre (lift.{u, w}.map F)).app E).app (op ⦋0⦌) y.val = _
      rw [hyv, functionSpaceVertexEquiv_pre]
    have hH : AreHomotopic (lift.{u, w}.map F ≫ G) f :=
      (areHomotopic_iff_nonempty_iso _ _).2
        ⟨eqToIso (congrArg HomotopyCategory.mk hy.symm) ≪≫ e⟩
    have hFa : IsColimitDiagram (liftCone.{u, w} (cone a) ≫ lift.{u, w}.map F) :=
      (congrArg (fun x ↦ IsColimitDiagram x) (liftCone_comp (cone a) F)).mp
        ((isColimitDiagram_liftCone_iff.{u, w} _).2 (hF a))
    have hGa : IsColimitDiagram ((liftCone.{u, w} (cone a) ≫ lift.{u, w}.map F) ≫ G) :=
      (preservesKappaSmallColimits_iff_isColimitDiagram G κ).1 hG
        ((isKappaSmall_ulift_iff (shape a) κ).2 (hshape a)) _ hFa
    exact (isColimitDiagram_iff_of_areHomotopic (hH.comp_left (liftCone.{u, w} (cone a)))).1
      ((congrArg (fun x ↦ IsColimitDiagram x) (Category.assoc _ _ _)).mp hGa)

/-- Part of **HTT Lemma 6.3.4.2** for the single functor `F = completionFunctor : C → D` of
`ColimitCompletion.Construction`: (1) `D` is small and admits `κ`-small colimits, (2) `F` carries
each `f̄_a` to a colimit diagram, and (3), one inclusion, for every `E` admitting `κ`-small
colimits every functor in the essential image of `θ : Fun⁰(D, E) → Fun(C, E)` carries each `f̄_a`
to a colimit diagram. The whole lemma for this `F` is `colimitCompletion_completionFunctor`
(`ColimitCompletion.FullyFaithful`). -/
theorem completionFunctor_spec [C.Quasicategory] (hκ : κ.IsRegular)
    (hshape : ∀ a, HasCardinalLT (shape a).N κ) :
    IsKappaClosed (smallModel cone hκ hshape) κ ∧
      (∀ a, IsColimitDiagram (cone a ≫ completionFunctor cone hκ hshape)) ∧
      ∀ (E : SSet.{max u w}) (hE : IsKappaClosed E κ),
        let _ : E.Quasicategory := hE.quasicategory
        ∀ f : lift.{u, w}.obj C ⟶ E,
          (mapHomotopyCategory (colimitRestriction
              (lift.{u, w}.map (completionFunctor cone hκ hshape)) E κ)).essImage
            (HomotopyCategory.mk (functionSpaceVertexEquiv (lift.{u, w}.obj C) E f)) →
          ∀ a, IsColimitDiagram (liftCone.{u, w} (cone a) ≫ f) :=
  ⟨isKappaClosed_smallModel cone hκ hshape, isColimitDiagram_completionFunctor cone hκ hshape,
    fun E hE ↦
      let _ : E.Quasicategory := hE.quasicategory
      fun f hf a ↦ isColimitDiagram_of_mem_essImage_colimitRestriction cone hshape
        (isColimitDiagram_completionFunctor cone hκ hshape) f hf a⟩

/-- The statements of HTT Lemma 6.3.4.2 (3) for a functor `F : C → D` and a test category `E`
beyond the inclusion proved in this module: `θ : Fun⁰(D, E) → Fun(C, E)` is fully faithful, and
every functor carrying each `f̄_a` to a colimit diagram is in the essential image of `θ`. -/
def RemainingRestrictionClause (F : C ⟶ D) (E : SSet.{max u w}) [E.Quasicategory]
    (κ : Cardinal.{u}) : Prop :=
  SimplicialMap.IsFullyFaithful (colimitRestriction (lift.{u, w}.map F) E κ) ∧
    ∀ f : lift.{u, w}.obj C ⟶ E, (∀ a, IsColimitDiagram (liftCone.{u, w} (cone a) ≫ f)) →
      (mapHomotopyCategory (colimitRestriction (lift.{u, w}.map F) E κ)).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv (lift.{u, w}.obj C) E f))

/-- The completion of `ColimitCompletion.Construction` satisfies `SmallColimitCompletionStatement`
as soon as it satisfies the remaining parts of clause (3). These are proved in
`ColimitCompletion.EssentialImage` and `ColimitCompletion.FullyFaithful`. -/
theorem smallColimitCompletionStatement_of_remainingRestrictionClause
    (h : ∀ (C : SSet.{u}) [C.Quasicategory] (κ : Cardinal.{u}) (hκ : κ.IsRegular) (ι : Type u)
      (shape : ι → SSet.{u}) (hshape : ∀ a, HasCardinalLT (shape a).N κ)
      (cone : ∀ a, simplicialRightCone (shape a) ⟶ C) (E : SSet.{max u w})
      (hE : IsKappaClosed E κ),
      let _ : E.Quasicategory := hE.quasicategory
      RemainingRestrictionClause.{u, w} cone (completionFunctor cone hκ hshape) E κ) :
    SmallColimitCompletionStatement.{u, w} := by
  intro C _ κ hκ ι shape hshape cone
  refine ⟨_, completionFunctor cone hκ hshape, isKappaClosed_smallModel cone hκ hshape,
    isColimitDiagram_completionFunctor cone hκ hshape, fun E hE ↦ ?_⟩
  let : E.Quasicategory := hE.quasicategory
  obtain ⟨hff, hess⟩ := h C κ hκ ι shape hshape cone E hE
  exact ⟨hff, fun f ↦ ⟨isColimitDiagram_of_mem_essImage_colimitRestriction cone hshape
    (isColimitDiagram_completionFunctor cone hκ hshape) f, hess f⟩⟩

end

end HigherToposTheory.ColimitCompletion
