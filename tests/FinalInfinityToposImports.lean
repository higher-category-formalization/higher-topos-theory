import HigherToposTheory.Chapter6.FinalInfinityTopos

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal IsInitial leftMappingSpace)
open scoped Simplicial

namespace HigherToposTheory.FinalInfinityToposImports

/-- Complete public export inventory of `HigherToposTheory.Chapter6.FinalInfinityTopos`
(HTT Proposition 6.3.4.1). -/
def exportedDeclarations : List Lean.Name :=
  [ ``HigherToposTheory.funInverseImages_eq_inverseImageFunctors
  , ``HigherToposTheory.funInverseImagesIsoInverseImageFunctors
  , ``HigherToposTheory.funInverseImagesIsoInverseImageFunctors_hom_ι
  , ``HigherToposTheory.funInverseImagesIsoInverseImageFunctors_inv_ι
  , ``HigherToposTheory.IsInfinityTopos.exists_isFinal
  , ``HigherToposTheory.IsInfinityTopos.exists_isInverseImageFunctor_from_spaces_at
  , ``HigherToposTheory.IsInfinityTopos.exists_isInverseImageFunctor_from_spaces
  , ``HigherToposTheory.IsInfinityTopos.isLeftExact_from_spaces_iff_isFinal
  , ``HigherToposTheory.IsInfinityTopos.isInverseImageFunctor_from_spaces_iff
  , ``HigherToposTheory.IsInfinityTopos.nonempty_geometricMorphism_to_spaces
  , ``HigherToposTheory.IsInfinityTopos.exists_isGeometricMorphism_to_spaces
  , ``HigherToposTheory.IsInfinityTopos.areHomotopic_of_isInverseImageFunctor_from_spaces
  , ``HigherToposTheory.areHomotopic_inverseImage_to_spaces
  , ``HigherToposTheory.areHomotopic_pushforward_to_spaces
  , ``HigherToposTheory.IsInfinityTopos.areHomotopic_of_isGeometricMorphism_to_spaces
  , ``HigherToposTheory.IsInfinityTopos.nonempty_funInverseImages_spaces
  , ``HigherToposTheory.IsInfinityTopos.kanComplex_funInverseImages_spaces
  , ``HigherToposTheory.IsInfinityTopos.trivialKanFibrations_terminal_from_funInverseImages_spaces
  , ``HigherToposTheory.IsInfinityTopos.trivialKanFibrations_toPoint_funInverseImages_spaces
  , ``HigherToposTheory.IsInfinityTopos.categoricalEquivalences_toPoint_funInverseImages_spaces
  , ``HigherToposTheory.IsInfinityTopos.isWeaklyContractible_funInverseImages_spaces
  , ``HigherToposTheory.IsInfinityTopos.kanComplex_inverseImageFunctors_spaces
  , ``HigherToposTheory.IsInfinityTopos.trivialKanFibrations_terminal_from_inverseImageFunctors_spaces
  , ``HigherToposTheory.funInverseImagesToFinalObjects
  , ``HigherToposTheory.funInverseImagesToFinalObjects_ι
  , ``HigherToposTheory.categoricalEquivalences_funInverseImagesToFinalObjects
  , ``HigherToposTheory.hasSimplicialHomotopyInverse_funInverseImagesToFinalObjects
  , ``HigherToposTheory.IsInfinityTopos.nonempty_funGeometricMorphisms_spaces
  , ``HigherToposTheory.IsInfinityTopos.kanComplex_funGeometricMorphisms_spaces
  , ``HigherToposTheory.IsInfinityTopos.trivialKanFibrations_terminal_from_funGeometricMorphisms_spaces
  , ``HigherToposTheory.IsInfinityTopos.trivialKanFibrations_toPoint_funGeometricMorphisms_spaces
  , ``HigherToposTheory.IsInfinityTopos.categoricalEquivalences_toPoint_funGeometricMorphisms_spaces
  , ``HigherToposTheory.IsInfinityTopos.isWeaklyContractible_funGeometricMorphisms_spaces
  , ``HigherToposTheory.IsInfinityTopos.kanComplex_closedComplementGeometricMorphisms_spaces
  , ``HigherToposTheory.IsInfinityTopos.trivialKanFibrations_terminal_from_closedComplementGeometricMorphisms_spaces
  , ``HigherToposTheory.rTopSubcategory
  , ``HigherToposTheory.rTopSimplicial
  , ``HigherToposTheory.range_nerve_rTopInclusion
  , ``HigherToposTheory.rTopNerveIso
  , ``HigherToposTheory.rTopNerveIso_hom_ι
  , ``HigherToposTheory.rTopHomIso
  , ``HigherToposTheory.kanComplex_rTopSimplicial_hom
  , ``HigherToposTheory.spacesRTopVertex
  , ``HigherToposTheory.isHFinal_spaces_rTop
  , ``HigherToposTheory.isFinal_spaces_rTop
  , ``HigherToposTheory.trivialKanFibrations_terminal_from_rightMappingSpace_rTop_spaces
  , ``HigherToposTheory.spacesLTopVertex
  , ``HigherToposTheory.isHInitial_spaces_LTop
  , ``HigherToposTheory.isInitial_spaces_LTop
  , ``HigherToposTheory.trivialKanFibrations_terminal_from_leftMappingSpace_LTop_spaces ]

theorem exportedDeclarations_length : exportedDeclarations.length = 50 := rfl

/-! ### `@[expose]` unfolding check across the narrow module boundary -/

example :
    spacesRTopVertex.{0} = ProperGeometricMorphisms.toposVertex isInfinityTopos_spaces.{0} :=
  rfl

/-! ### Multi-step downstream derivations using only the narrow public import -/

/-- **Multi-step derivation 1 (postcomposition uniqueness to `spaces`).**
Given any geometric morphism `p : X ⟶ Y` between ∞-topoi and *any* two geometric morphisms
`q : Y ⟶ spaces.{u}` and `r : X ⟶ spaces.{u}` (with `q` and `r` guaranteed to exist by
`nonempty_geometricMorphism_to_spaces`), the composite `p.comp q` has pushforward homotopic to
`r.pushforward` and inverse image homotopic to `r.inverseImage`, and its vertex in
`funInverseImages.{u, u + 1} spaces.{u} X` maps under `funInverseImagesToFinalObjects` to a
strongly final object of `X`. -/
example {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    ∃ (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
      (r : GeometricMorphism.{u, u + 1} X spaces.{u}),
      AreHomotopic (p.comp q).pushforward r.pushforward ∧
      AreHomotopic (p.comp q).inverseImage r.inverseImage ∧
      IsFinal X
        (((funInverseImagesToFinalObjects p.sourceTopos).app (op ⦋0⦌)
          (p.comp q).inverseImageVertex).val) := by
  obtain ⟨q⟩ := p.targetTopos.nonempty_geometricMorphism_to_spaces
  obtain ⟨r⟩ := p.sourceTopos.nonempty_geometricMorphism_to_spaces
  let vFinal :=
    (funInverseImagesToFinalObjects p.sourceTopos).app (op ⦋0⦌) (p.comp q).inverseImageVertex
  have hFin : IsFinal X vFinal.val :=
    (stronglyFinal_iff_isFinal _).1 ((mem_fullSubcategory_obj_zero _ vFinal.val).1 vFinal.property)
  exact ⟨q, r, areHomotopic_pushforward_to_spaces (p.comp q) r,
    areHomotopic_inverseImage_to_spaces (p.comp q) r, hFin⟩

/-- **Multi-step derivation 2 (unique homotopy-category morphisms in `RTop` and `LTop`).**
For every ∞-topos `X : SSet.{u + 1}`, finality of `spacesRTopVertex.{u}` in `rTop.{u}` and
initiality of `spacesLTopVertex.{u}` in `LTop.{u}` yield terminal/initial objects in the ordinary
homotopy categories of `rTop.{u}` and `LTop.{u}`, hence unique morphisms from `X` to `spaces.{u}`
in `(rTop.{u}).HomotopyCategory` and from `spaces.{u}` to `X` in `(LTop.{u}).HomotopyCategory`,
together with boundary-lifting right/left mapping spaces. -/
example {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    let xR : (ProperGeometricMorphisms.rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
      ProperGeometricMorphisms.toposVertex hX
    let xL : (LTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
      ⟨catInfinity.vertexEquiv.{u + 1}.symm (ProperGeometricMorphisms.toSmallQuasicategory hX),
        (mem_LTop_vertex_iff _).2 (by rw [Equiv.apply_symm_apply]; exact hX)⟩
    Nonempty (Unique (HomotopyCategory.mk xR ⟶ HomotopyCategory.mk spacesRTopVertex.{u})) ∧
    Nonempty (Unique (HomotopyCategory.mk spacesLTopVertex.{u} ⟶ HomotopyCategory.mk xL)) ∧
    trivialKanFibrations (terminal.from (rightMappingSpace xR spacesRTopVertex.{u})) ∧
    trivialKanFibrations (terminal.from (leftMappingSpace spacesLTopVertex.{u} xL)) := by
  intro xR xL
  obtain ⟨hTermR⟩ := isHFinal_spaces_rTop.{u}.isTerminal_homotopyCategory
  obtain ⟨hInitL⟩ := isHInitial_spaces_LTop.{u}.isInitial_homotopyCategory
  exact ⟨⟨{ default := hTermR.from (HomotopyCategory.mk xR)
            uniq := fun _ ↦ hTermR.hom_ext _ _ }⟩,
    ⟨{ default := hInitL.to (HomotopyCategory.mk xL)
       uniq := fun _ ↦ hInitL.hom_ext _ _ }⟩,
    trivialKanFibrations_terminal_from_rightMappingSpace_rTop_spaces xR,
    trivialKanFibrations_terminal_from_leftMappingSpace_LTop_spaces xL⟩

end HigherToposTheory.FinalInfinityToposImports
