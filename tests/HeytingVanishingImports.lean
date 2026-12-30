module

import HigherToposTheory.Chapter7.HeytingVanishing

/-!
Import regression test verifying that `HigherToposTheory.Chapter7.HeytingVanishing`
exports all expected public declarations and exposes its defining predicates/constructions
across modern-`module` boundaries with narrow imports. Run with
`lake env lean -DwarningAsError=true tests/HeytingVanishingImports.lean` after building the Book.
-/

open CategoryTheory Opposite SSet TopologicalSpace HigherToposTheory
open scoped Simplicial

example : List Lean.Name :=
  [ ``HigherToposTheory.IsCocompactClosedIn
  , ``HigherToposTheory.IsCocompactClosedIn.subset
  , ``HigherToposTheory.IsCocompactClosedIn.isOpen_diff
  , ``HigherToposTheory.IsCocompactClosedIn.isCompact_diff
  , ``HigherToposTheory.isCocompactClosedIn_empty
  , ``HigherToposTheory.isCocompactClosedIn_self
  , ``HigherToposTheory.isCocompactClosedIn_univ_iff
  , ``HigherToposTheory.IsCocompactClosedIn.closure_inter_eq
  , ``HigherToposTheory.IsCocompactClosedIn.isCocompactClosed_closure
  , ``HigherToposTheory.IsCocompactClosed.inter_compactOpen
  , ``HigherToposTheory.IsCocompactClosedIn.union
  , ``HigherToposTheory.isCocompactClosedIn_iUnion_of_finite
  , ``HigherToposTheory.IsCocompactClosedIn.isCocompactClosed_closure_diff
  , ``HigherToposTheory.HasHeytingDimLTInt
  , ``HigherToposTheory.hasHeytingDimLTInt_of_nonpos
  , ``HigherToposTheory.hasHeytingDimLTInt_nat_succ
  , ``HigherToposTheory.HasHeytingDimLTInt.mono
  , ``HigherToposTheory.hasHeytingDimLTInt_of_isEmpty
  , ``HigherToposTheory.HasHeytingDimLTInt.of_homeomorph
  , ``HigherToposTheory.HasHeytingDimLTInt.of_cocompactClosed
  , ``HigherToposTheory.HasHeytingDimLTInt.of_cocompactClosed_subset
  , ``HigherToposTheory.HasHeytingDimLTInt.of_finite_iUnion_cocompactClosed
  , ``HigherToposTheory.IsCocompactClosedIn.hasHeytingDimLTInt_closure_diff
  , ``HigherToposTheory.exists_extension_boundary_of_isWeaklyContractible
  , ``HigherToposTheory.nonempty_obj0_of_isWeaklyContractible
  , ``HigherToposTheory.piZero_mk_eq_iff_nonempty_edge
  , ``HigherToposTheory.exists_vertex_sameComponent_of_isHomotopyCartesian
  , ``HigherToposTheory.relFiber
  , ``HigherToposTheory.relFiberMap
  , ``HigherToposTheory.relFiberMap_fst
  , ``HigherToposTheory.relFiberMap_snd
  , ``HigherToposTheory.relFiberMap_id
  , ``HigherToposTheory.relFiberMap_comp
  , ``HigherToposTheory.kanComplex_relFiber
  , ``HigherToposTheory.hasSimplicialHomotopyInverse_relFiberMap
  , ``HigherToposTheory.fibration_relFiberMap
  , ``HigherToposTheory.isWeaklyContractible_relFiber
  , ``HigherToposTheory.isHomotopyCartesian_relFiber
  , ``HigherToposTheory.relFiberVertexEquiv
  , ``HigherToposTheory.exists_relHomotopy_of_relFiber_edge
  , ``HigherToposTheory.IsHeytingKanSheaf
  , ``HigherToposTheory.IsKanConnective
  , ``HigherToposTheory.IsLocallyKanConnective
  , ``HigherToposTheory.IsStronglyConnectiveIn
  , ``HigherToposTheory.IsStronglyConnective
  , ``HigherToposTheory.transportSheaf
  , ``HigherToposTheory.openInclusionMap
  , ``HigherToposTheory.restrictSheaf
  , ``HigherToposTheory.IsHeytingKanSheaf.restrict
  , ``HigherToposTheory.IsStronglyConnectiveIn.restrict
  , ``HigherToposTheory.isStronglyConnective_iff_in_top
  , ``HigherToposTheory.IsHeytingKanSheaf.transport
  , ``HigherToposTheory.IsStronglyConnectiveIn.isLocallyKanConnective
  , ``HigherToposTheory.IsLocallyKanConnective.isStronglyConnectiveIn_sub
  , ``HigherToposTheory.IsLocallyKanConnective.isStronglyConnective_sub
  , ``HigherToposTheory.constantSheafOnSingleton
  , ``HigherToposTheory.sierpinskiTwo_strongConnectivity_depends_on_ambient
  , ``HigherToposTheory.IsStronglyConnectiveIn.extend_mono_finite
  , ``HigherToposTheory.fiberSheaf
  , ``HigherToposTheory.fiberSheaf_isHeytingKanSheaf
  , ``HigherToposTheory.IsStronglyConnectiveIn.fiberSheaf_sub
  , ``HigherToposTheory.SatisfiesVanishingRel
  , ``HigherToposTheory.SatisfiesVanishingAbs
  , ``HigherToposTheory.isStronglyConnectiveIn_tfae
  , ``HigherToposTheory.SatisfiesGlobalVanishingRel
  , ``HigherToposTheory.SatisfiesGlobalVanishingAbs
  , ``HigherToposTheory.isStronglyConnective_tfae
  , ``HigherToposTheory.pushforwardSheaf
  , ``HigherToposTheory.IsHeytingKanSheaf.pushforward
  , ``HigherToposTheory.pushforwardSheaf_isStronglyConnective
  , ``HigherToposTheory.isKanConnective_globalSections
  , ``HigherToposTheory.mapπ₀_globalSections_surjective_of_locallyConnective
  , ``HigherToposTheory.nonempty_globalSections_of_locallyConnective
  ]

/-! ### Modern-`module` unfolding checks (`@[expose]`) -/

example {X : Type*} [TopologicalSpace X] (U K : Set X) :
    IsCocompactClosedIn U K ↔ K ⊆ U ∧ IsOpen (U \ K) ∧ IsCompact (U \ K) :=
  Iff.rfl

example {X : Type*} [TopologicalSpace X] (d : ℤ) :
    HasHeytingDimLTInt X d ↔
      HasHeytingDimLE X (if 0 < d then (((d - 1).toNat : ℕ) : Ordinal) else ⊥) :=
  Iff.rfl

example (S : SSet.{0}) (k : ℤ) :
    IsKanConnective S k ↔
      ∀ (m : ℕ), (m : ℤ) ≤ k → ∀ (ζ : (∂Δ[m] : SSet.{0}) ⟶ S),
        ∃ (η : (Δ[m] : SSet.{0}) ⟶ S), (boundary m).ι ≫ η = ζ :=
  Iff.rfl

example {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y} (hπ : Continuous π)
    (F : (Opens X)ᵒᵖ ⥤ SSet.{0}) (U : Opens Y) :
    (pushforwardSheaf hπ F).obj (op U) = F.obj (op (Opens.comap (⟨π, hπ⟩ : C(X, Y)) U)) :=
  rfl

example {X : Type*} [TopologicalSpace X] {V : HigherToposTheory.CompactOpens X}
    (F : (Opens V)ᵒᵖ ⥤ SSet.{0}) {m : ℕ} (η : (∂Δ[m] : SSet.{0}) ⟶ F.obj (op ⊤))
    (U : Opens V) :
    (fiberSheaf F η).obj (op U) =
      relFiber (boundary m).ι (η ≫ F.map (homOfLE le_top : U ⟶ ⊤).op) :=
  rfl
