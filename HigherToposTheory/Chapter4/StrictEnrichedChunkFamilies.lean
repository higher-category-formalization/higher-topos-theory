module

public import HigherToposTheory.Chapter4.StrictEnrichedDiagramSimplicialChunk
import all HigherToposTheory.Chapter4.SimplicialChunk

/-!
# Bifibrant replacement of enriched families in a chunk

The empty fan clauses of a chunk give a pointwise bifibrant family and an
enriched span of pointwise weak equivalences. In the projective diagram
chunk, these are projectively bifibrant slices of the original family.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.SimplicialArrowFactorization

universe s a h j

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] {U : ObjectProperty A}
  {D : Type j} [EnrichedCategory SSet.{s} D]

/-- Bifibrant replacement acts on the entire enriched family. The comparison
maps retain the model classes of the original factorization legs. -/
theorem SimplicialChunk.exists_bifibrantFamily
    (K : SimplicialChunk U) (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
    (F : EnrichedFunctorCategory SSet D A) (hF : ∀ d, U (F.toEnrichedFunctor.obj d)) :
    ∃ (Z G : EnrichedFunctorCategory SSet D A),
      (∀ d, U (Z.toEnrichedFunctor.obj d) ∧ IsCofibrant (Z.toEnrichedFunctor.obj d)) ∧
      (∀ d, U (G.toEnrichedFunctor.obj d) ∧ IsCofibrant (G.toEnrichedFunctor.obj d) ∧
        IsFibrant (G.toEnrichedFunctor.obj d)) ∧
      (∃ p : Z ⟶ F, ∀ d, trivialFibrations A (component p d)) ∧
      (∃ i : Z ⟶ G, ∀ d, trivialCofibrations A (component i d)) := by
  let Y : Fin 0 → EnrichedFunctorCategory SSet D A := Fin.elim0
  let p := K.factorCoproductFamily 0 Y F R (fun l ↦ Fin.elim0 l) hF (fun l ↦ Fin.elim0 l)
  let i := K.factorProductFamily 0 Y p.val.middle T (fun l ↦ Fin.elim0 l)
    p.property (fun l ↦ Fin.elim0 l)
  have hZc (d : D) : IsCofibrant (p.val.middle.toEnrichedFunctor.obj d) := by
    have e := congrArg Arrow.left (familyCoproductMap_arrow R 0 Y F (fun l ↦ Fin.elim0 l) d)
    change ((familyCoproduct R 0 Y).cocone.pt.toEnrichedFunctor.obj d) =
      (∐ fun l ↦ (Y l).toEnrichedFunctor.obj d) at e
    let ht : IsInitial (∐ fun l ↦ (Y l).toEnrichedFunctor.obj d) :=
      IsInitial.ofUniqueHom (fun X ↦ Sigma.desc (fun l ↦ Fin.elim0 l))
        (fun _ _ ↦ Sigma.hom_ext _ _ (fun l ↦ Fin.elim0 l))
    apply (isCofibrant_iff_of_isInitial (component p.val.left d) (e ▸ ht)).2
    exact (cofibration_iff _).2 (p.val.left_mem d)
  refine ⟨p.val.middle, i.val.middle, fun d ↦ ⟨p.property d, hZc d⟩, ?_,
    ⟨p.val.right, p.val.right_mem⟩, ⟨i.val.left, i.val.left_mem⟩⟩
  intro d
  let := hZc d
  let : Cofibration (component i.val.left d) := (cofibration_iff _).2 (i.val.left_mem d).1
  refine ⟨i.property d, isCofibrant_of_cofibration (component i.val.left d), ?_⟩
  have e := congrArg Arrow.right (familyProductMap_arrow T 0 Y p.val.middle (fun l ↦ Fin.elim0 l) d)
  change ((familyProduct T 0 Y).cone.pt.toEnrichedFunctor.obj d) =
    (∏ᶜ fun l ↦ (Y l).toEnrichedFunctor.obj d) at e
  let ht : IsTerminal (∏ᶜ fun l ↦ (Y l).toEnrichedFunctor.obj d) :=
    IsTerminal.ofUniqueHom (fun X ↦ Pi.lift (fun l ↦ Fin.elim0 l))
      (fun _ _ ↦ Pi.hom_ext _ _ (fun l ↦ Fin.elim0 l))
  exact (isFibrant_iff_of_isTerminal (component i.val.right d) (e ▸ ht)).2
    ((fibration_iff _).2 (i.val.right_mem d))

end

end HigherToposTheory.StrictSimplicialDiagrams
