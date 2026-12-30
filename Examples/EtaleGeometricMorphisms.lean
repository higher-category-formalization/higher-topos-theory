module

import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter6.EtaleGeometricMorphisms
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter7.OpenSubsetSlices
import HigherToposTheory.Chapter7.SheafTopos

/-!
# Restriction to an open subset, and a functor which is not étale

Let `U` be an open subset of a topological space `Y`. The restriction `Shv(Y) ⟶ Shv(U)` is an étale
inverse image, because `Shv(U)` is the slice of `Shv(Y)` over a subterminal sheaf. So its left
adjoint, the extension by the empty space, is conservative.

The second example shows that conservativity cannot be omitted from the criterion. The functor
`Δ[1] ⟶ Δ[0]` is left adjoint to the inclusion of the vertex `1`. Every square in `Δ[0]` is a
pullback square, so the adjuncts of pullback squares are pullback squares. But `Δ[1] ⟶ Δ[0]` is not
conservative, and the inclusion of the vertex `1` is not an étale inverse image.
-/

open CategoryTheory Limits HigherToposTheory MonoidalCategory MonoidalClosed Opposite SSet
  TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.EtaleGeometricMorphisms

noncomputable section

/-! ### Open subsets -/

variable {Y : Type (u + 1)} [TopologicalSpace Y] [Small.{u} Y]

/-- The restriction of sheaves of spaces to an open subset. -/
abbrev restriction (U : Opens Y) : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) ⟶
    (sheavesOfSpace U spaces.{u} : SSet.{u + 1}) :=
  sheafOpenRestriction (j := ⟨((↑) : U → Y), continuous_subtype_val⟩) U.isOpenEmbedding' spaces.{u}

/-- The restriction to an open subset is an étale inverse image. -/
theorem isEtaleInverseImage_restriction (U : Opens Y) : IsEtaleInverseImage (restriction U) := by
  have hY := isInfinityTopos_sheavesOfSpace Y
  have := hY.quasicategory_ambient
  have := (isInfinityTopos_sheavesOfSpace U).quasicategory_ambient
  let c : (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) :=
    SSet.const (openSubterminal U)
  have : (simplicialOvercategory c).Quasicategory := quasicategory_simplicialOvercategory c
  obtain ⟨g, -, hg, -⟩ := hY.exists_rightAdjoints_slice (openSubterminal U)
  have hE := categoricalEquivalences_slice_openSubterminal U
  obtain ⟨e, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse
    (simplicialOvercategoryProjection c ≫ restriction U)).1 hE
  have h₁' := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁
  refine ⟨c, e, (categoricalEquivalences_iff_exists_inverse e).2
    ⟨_, h₂, h₁⟩, hg.of_areHomotopic_right ?_⟩
  have h₃ := (areHomotopic_slicePullback_openSubterminal U hg).comp_right e
  have h₄ := h₁'.comp_left g
  rw [Category.comp_id] at h₄
  simp only [Category.assoc] at h₃ h₄
  exact h₄.symm.trans h₃

/-- The restriction to an open subset has a conservative left adjoint. -/
theorem exists_conservative_leftAdjoint (U : Opens Y) :
    ∃ f, IsQuasicategoryLeftAdjoint f (restriction U) ∧
      (mapHomotopyCategory f).ReflectsIsomorphisms := by
  have := (isInfinityTopos_sheavesOfSpace Y).quasicategory_ambient
  have := (isInfinityTopos_sheavesOfSpace U).quasicategory_ambient
  obtain ⟨f, hf⟩ := (isEtaleInverseImage_restriction U).exists_leftAdjoint
  exact ⟨f, hf, (isEtaleInverseImage_restriction U).reflectsIsomorphisms hf⟩

/-! ### Conservativity cannot be omitted -/

/-- The functor from `Δ[1]` to the point. -/
abbrev collapse : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

/-- The inclusion of the vertex `1`. -/
abbrev top : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)

private theorem isoNerve_vertex_one :
    (stdSimplex.isoNerve.{u} 1).hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      nerveEquiv.symm (ULift.up 1) :=
  ComposableArrows.ext₀ rfl

private theorem isFinal_top : IsFinal (Δ[1] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 1) := by
  have h := (isFinal_nerve_iff_nonempty_isTerminal (ULift.up 1 : ULift.{u} (Fin 2))).2
    ⟨IsTerminal.ofUniqueHom (fun a ↦ homOfLE (ULift.up_le.2 (Fin.le_last a.down)))
      fun _ _ ↦ Subsingleton.elim _ _⟩
  have := h.map_iso (stdSimplex.isoNerve 1).symm
  rwa [← isoNerve_vertex_one, Iso.symm_hom, Iso.hom_inv_id_app_apply] at this

/-- The vertex `1` is right adjoint to the functor to the point. -/
theorem collapse_leftAdjoint_top : IsQuasicategoryLeftAdjoint collapse.{u} top := by
  have hp : IsCocartesianFibration collapse.{u} := fibrationClasses_converses_fail.2.2.2.1.1
  refine isQuasicategoryLeftAdjoint_of_fiberFinalSection hp top
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun x hx ↦ ?_
  let c : (Δ[0] : SSet.{u}) ⟶ Δ[0] := SSet.const x
  have : IsIso c := isIso_of_isTerminal stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀ c
  let i := asIso (pullback.fst collapse.{u} c)
  have h := isFinal_top.{u}.map_iso i.symm
  have hv : i.hom.app (op ⦋0⦌) (strictFiberVertex collapse.{u} (top.app (op ⦋0⦌) x) hx) =
      stdSimplex.obj₀Equiv.symm 1 := strictFiberVertex_fst _ _ _
  rw [← hv] at h
  rwa [Iso.symm_hom, Iso.hom_inv_id_app_apply] at h

/-- Every square in the point is a pullback square. -/
theorem adjunctSquaresPreservePullbacks_top
    (η : AdjunctionUnitTransformation collapse.{u} top) : η.AdjunctSquaresPreservePullbacks := by
  intro w d σ τ _ _
  rw [← isCartesianEdge_arrowTarget_iff_isPullbackSquare]
  have : IsIso (arrowEndpoint (Δ[0] : SSet.{u}) 1) :=
    isIso_of_isTerminal (stdSimplex.isTerminalObj₀.isTerminalObj (ihom Δ[1]))
      stdSimplex.isTerminalObj₀ _
  exact isCartesianEdge_of_isIso _ _

/-- The functor to the point is not conservative. -/
theorem not_reflectsIsomorphisms_collapse :
    ¬ (mapHomotopyCategory collapse.{u}).ReflectsIsomorphisms := by
  intro h
  obtain ⟨e, h₁, h₀⟩ := isFinal_top.{u}.exists_hom (stdSimplex.obj₀Equiv.symm 0)
  let a : Edge (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) := Edge.mk e h₁ h₀
  have : IsIso ((mapHomotopyCategory collapse.{u}).map (homMk a)) :=
    (isCartesianEdge_iff_isIso_homMk_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀
      (a.map collapse)).1 (isCartesianEdge_of_isIso _ _)
  have : IsIso (homMk a) := h.reflects (homMk a)
  obtain ⟨b, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (inv (homMk a))
  have hb := stdSimplex.monotone_apply b.edge (Fin.zero_le 1)
  have hb₁ := congrArg stdSimplex.obj₀Equiv b.src_eq
  have hb₀ := congrArg stdSimplex.obj₀Equiv b.tgt_eq
  exact absurd ((hb₁.symm.le.trans hb).trans hb₀.le) (by decide : ¬ (1 : Fin 2) ≤ 0)

/-- The inclusion of the vertex `1` satisfies the push-pull formula, but it is not an étale inverse
image. -/
theorem not_isEtaleInverseImage_top : ¬ IsEtaleInverseImage top.{u} :=
  fun h ↦ not_reflectsIsomorphisms_collapse (h.reflectsIsomorphisms collapse_leftAdjoint_top)

end

end HigherToposTheory.Examples.EtaleGeometricMorphisms
