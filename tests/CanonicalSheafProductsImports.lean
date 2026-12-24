module

import HigherToposTheory.Chapter6.CanonicalSheafProducts

/-!
Import regression test: the statement of HTT Lemma 6.2.4.4 and the declarations it uses are
available from the narrow import, and the lemma applies when the family is indexed by a type of the
universe of `C`.
-/

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory HigherToposTheory.SiteSheaves
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

example : List Lean.Name :=
  [ ``HigherToposTheory.SiteSheaves.isLimitDiagram_of_disjoint_covering
  , ``HigherToposTheory.SiteSheaves.smallCanonicalTopology
  , ``HigherToposTheory.SiteSheaves.mem_smallCanonicalTopology_iff
  , ``HigherToposTheory.SiteSheaves.bot_mem_smallCanonicalTopology
  , ``HigherToposTheory.SiteSheaves.isWeaklyContractible_kanValue_of_isInitial
  , ``HigherToposTheory.SiteSheaves.isLimitDiagram_of_isCoproductDiagram_comp
  , ``HigherToposTheory.SiteSheaves.simplicialJoinInr_comp_familyValueCone
  , ``HigherToposTheory.SiteSheaves.isProductDiagram_familyValueCone
  , ``HigherToposTheory.IsInfinityTopos.smallColimits_universal
  , ``HigherToposTheory.IsInfinityTopos.isLimitDiagram_of_isCoproductDiagram_comp
  ]

universe u

example {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (hDis : DisjointCoproductPullback.HasDisjointCoproducts X)
    (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ X)
    (hC : IsCartesianFibration (arrowEndpoint C 1)) (hf : IsLeftExact f)
    (hfull : SimplicialMap.IsFullyFaithful f) {A : Type u} {c : C _⦋0⦌} {x : A → C _⦋0⦌}
    (g : ∀ a, C.Edge (x a) c)
    (hg : IsCoproductDiagram
      (edgeFamilyCone fun a : ULift.{u + 1} A ↦ (uliftEdge (g a.down)).map f))
    {F : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ spaces.{u}}
    (hF : functionSpaceVertexEquiv _ _ F ∈ (sheavesOnSite (smallCanonicalTopology f hC
      hf.isPullbackSquare_comp hX.smallColimits_universal.1
        hX.smallColimits_universal.2)).obj (op ⦋0⦌)) :
    IsProductDiagram (familyValueCone (fun a : ULift.{u + 1} A ↦ g a.down) F) :=
  isProductDiagram_familyValueCone f _ _ _ _ _ hfull hDis hg hF
