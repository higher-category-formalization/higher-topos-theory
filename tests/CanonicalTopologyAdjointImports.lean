module

import HigherToposTheory.Chapter6.CanonicalTopologyAdjoint

/-!
Import regression test: HTT Lemma 6.2.4.3 and Proposition 6.2.4.6(1) and the statements used in
their proofs are available from the narrow import, and the two results apply together: a right
adjoint into presheaves lands in the sheaves whose initial object the lemma computes.
-/

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory HigherToposTheory.SiteSheaves
open LeanFormalizations.Quasicategories (arrowEndpoint IsInitial)
open scoped Simplicial

example : List Lean.Name :=
  [ ``HigherToposTheory.isColimitDiagram_source_of_pullbackFamily
  , ``HigherToposTheory.isCartesianEdge_apex_of_isColimitDiagram
  , ``HigherToposTheory.SlicePullback.isCartesianEdge_map_apex
  , ``HigherToposTheory.isPullbackSquare_comp_iff_of_cospan
  , ``HigherToposTheory.PreservesPullbacksOver.of_iso
  , ``HigherToposTheory.PreservesPullbacksOver.symm
  , ``HigherToposTheory.PreservesPullbacksOver.of_isColimitDiagram
  , ``HigherToposTheory.PreservesPullbacksOver.isMonomorphism_map
  , ``HigherToposTheory.SiteSheaves.preservesPullbacksOver_of_printedYoneda
  , ``HigherToposTheory.IsQuasicategoryLeftAdjoint.forall_isIso_map_iff_forall_isLocal
  , ``HigherToposTheory.SiteSheaves.isInitial_leftAdjoint_of_bot_mem
  , ``HigherToposTheory.SiteSheaves.isInitial_leftAdjoint_of_isInitial
  , ``HigherToposTheory.SiteSheaves.rightAdjoint_mem_sheavesOnSite
  , ``HigherToposTheory.SiteSheaves.exists_rightAdjoint_factorization
  , ``HigherToposTheory.IsInfinityTopos.isInitial_leftAdjoint_of_isInitial
  , ``HigherToposTheory.IsInfinityTopos.exists_rightAdjoint_factorization
  ]

universe u

example {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {F : presheaves C ⟶ X} {G : X ⟶ presheaves C}
    (adj : IsQuasicategoryLeftAdjoint F G) (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : IsLeftExact (printedYonedaEmbedding C ≫ F)) {c : C _⦋0⦌}
    (hc : IsInitial X (F.app (op ⦋0⦌) (printedYonedaVertex c))) :
    let J := smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf.isPullbackSquare_comp
      hX.smallColimits_universal.1 hX.smallColimits_universal.2
    (∃ G' : X ⟶ (sheavesOnSite J : SSet.{u + 1}), G' ≫ (sheavesOnSite J).ι = G) ∧
      ∀ L : presheaves C ⟶ (sheavesOnSite J : SSet.{u + 1}),
        IsQuasicategoryLeftAdjoint L (sheavesOnSite J).ι →
          IsInitial (sheavesOnSite J : SSet.{u + 1}) (L.app (op ⦋0⦌) (printedYonedaVertex c)) :=
  ⟨hX.exists_rightAdjoint_factorization adj hC hf,
    fun _ hL ↦ hX.isInitial_leftAdjoint_of_isInitial _ hC hf hc hL⟩
