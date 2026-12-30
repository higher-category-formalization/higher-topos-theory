module

public import HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison
public import HigherToposTheory.Chapter7.CompactOpenImageCollage
public import HigherToposTheory.Chapter7.CompactOpenInverseImageUnit
public import HigherToposTheory.Chapter7.SheafInverseImageCompositeUnit
public import HigherToposTheory.Chapter7.SpectralValuativeCellLike
public import HigherToposTheory.Chapter7.TopologicalProperMaps

import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter7.PosetConeCofinality
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.CompactOpenInverseImageUnit
import all HigherToposTheory.Chapter7.CompactOpenPullbackReadback
import all HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# Dimension-free non-quasi-compact taut spectral valuative full faithfulness (toward HTT Remark 7.3.6.13)

This module formalizes the dimension-free, non-quasi-compact full faithfulness of the sheaf
inverse-image functor `p^* : Shv(Y; 𝒮) ⟶ Shv(X; 𝒮)` toward
[HTT Remark 7.3.6.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=804)
(April 9, 2017, printed p. 786, PDF p. 804), tracked on Hub `#5382` and `#4087` (Part of `#580`).

Unlike the earlier finite-dimensional qcqs proof in `SpectralValuativeCellLike.lean` (which uses
HTT Corollary 7.3.6.5 and stalk detection under `HasCoveringDimLE`), the proof here directly
shows that the unit `η : B ⟶ p_* p^* B` is an equivalence on every target open `O ⊆ Y` without
assuming:
- finite covering dimension on `Y` or on any open chart quotient,
- enough points or stalk detection in `Shv(Y; 𝒮)`,
- hypercompleteness of `Shv(X; 𝒮)` or `Shv(Y; 𝒮)`, or
- global quasi-compactness (`CompactSpace X`) of the source `X`.

## Main results

1. **Compact-open image cofinality (`Section 1`)**:
   - `compactOpensInPreimage p O` (`I_O`), `compactSubsetsInOpen O` (`J_O`), and
     `compactOpenImageInOpen p O : I_O →o J_O` (`U ↦ p(U)`).
   - `isCofinal_op_compactOpenImageInOpen`: for a surjection `p : X ⟶ Y` from a
     `PrespectralSpace X` whose preimages of compact subsets are compact, `g^op : N(I_O^op)^op ⟶
     N(J_O^op)^op` is cofinal (`PosetConeCofinality.isCofinal_op_nerveMap_op_of_directedOn`).
   - `isLimitDiagram_compactOpenImageCollage_iff`: changing the limit cone at an open `O` along
     `compactOpenImageCollageMap p : compactOpenImageCollage p →o CompactOrOpen Y`.
2. **Limit-cone transformation apex criterion (`Section 2`)**:
   - `isIso_apex_of_isLimitDiagram`: dual to `ColimitTransformations.isIso_apex_of_isColimitDiagram`,
     a natural transformation (`SSet.Homotopy`) between two limit cones in a quasicategory whose
     base components are equivalences has an equivalence at the cone apex.
3. **Dimension-free non-qc full faithfulness of `p^*` (`Section 3`)**:
   - `isLimitDiagram_preimageCollage_compactOpens`: for any sheaf `B` on locally compact Hausdorff
     `Y` and open `O`, the mixed preimage-collage cone from `B(O)` to the presheaf inverse-image
     values on `U ∈ I_O` is limiting (via `SheafKSheafEquivalence`,
     `areHomotopic_compactOpenImageCollage_of_restrict_eq`, and compact-open image cofinality).
   - `isLimitDiagram_sheafPullback_compactOpens`: for any sheaf `F` on `[QuasiSeparatedSpace X]
     [PrespectralSpace X]`, the collapsed cone from `F(p⁻¹ O)` to `{F(U) | U ∈ I_O}` is limiting
     by compact-open right Kan extension (`CoherentSpaceSheaves.isSheaf_iff_rightKanExtension_and_isCompactOpenSheaf`).
   - `isIso_compositeSheafInverseImageAdjunction_unit_of_compactPreimage`: composing the
     monotone-collage collapse homotopy with the sheafification unit homotopy yields a natural
     transformation of limit cones that is pointwise invertible on the compact-open base
     (`isIso_preimageSheafification_unit`), hence invertible at the apex `O` for every open `O`;
     `PointwiseIsomorphisms.isIso_iff` and `SheafInverseImageCompositeUnit` then show the sheaf
     adjunction unit is an isomorphism.
   - `isFullyFaithful_sheafPullback_of_compactPreimage` and
     `hasFullyFaithfulInverseImage_of_compactPreimage`: `p^* = sheafPullback p.hom` is fully
     faithful whenever `[QuasiSeparatedSpace X] [PrespectralSpace X] [T2Space Y]
     [LocallyCompactSpace Y]`, preimages of compact subsets under `p` are compact, and `p` admits
     a (not necessarily continuous) fiberwise generic-point section `η : Y → X` (`η (p x) ⤳ x`,
     `p (η y) = y`).
4. **Locally spectral valuative taut and dimension-free spectral corollaries (`Section 4`)**:
   - `ULift` / `Type u` wrappers for compact preimages, `IsProperMap`, `IsClosedMap` with compact
     fibers, and `TopologicalProperMaps.IsUniversallyClosed` (`isToposCellLikeMap_of_isProperMap_genericSection`).
   - Locally spectral open-cover adapters (`prespectralSpace_of_open_spectral_cover`,
     `t0Space_of_open_spectral_cover`, `quasiSober_of_open_spectral_cover`) and
     `isFullyFaithful_sheafPullback_tautLocallySpectralValuative` /
     `isToposCellLikeMap_tautLocallySpectralValuative` for non-qc taut locally spectral valuative
     spaces.
   - Unconditional dimension-free cell-likeness for every `SpectralSpace T` with
     `GenerizationsChain T` (`isFullyFaithful_sheafPullback_spectralValuativeQuotient`,
     `isToposCellLike_spectralValuativeQuotient`,
     `isToposCellLike_of_separating_surjective_t2_dimensionFree`), dropping the finite covering
     dimension hypothesis from `SpectralValuativeCellLike`.

## Attribution

- The dimension-free, non-quasi-compact unit proof via cofinality of `g : I_O → J_O`, mixed
  preimage-collage limit cones, monotone-collage collapse, sheafification unit on compact opens,
  and pointwise isomorphism reflection follows the source-level proof by `Yonoha` on Hub `#4087`
  (`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4087#issuecomment-8165738991`).
- The non-qc taut locally spectral valuative topological framework (compact preimages of compact
  sets, locally spectral sober/$T_0$ descent from spectral open charts) follows `Yonoha` on Hub
  `#4087`
  (`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4087#issuecomment-8030113901`,
  citing Achinger–Lara–Youcis, *Geometric arcs and fundamental groups of rigid spaces*,
  Defs. 2.2.1–2.2.2 and Prop. 2.3.2, and Scholze, *Perfectoid Spaces*, Thms. 2.21 and 2.24 as
  mathematical context for rigid-analytic applications).

## Scope boundary

This module proves **HTT Remark 7.3.6.13 (partial)**: full faithfulness of `p^*` for taut locally
spectral valuative maps without dimension or quasi-compactness hypotheses, together with the
resulting unconditional dimension-free `IsToposCellLike IsProperGeometricMorphism` theorem for
compact spectral valuative spaces (combining with `SpectralValuativeCellLike.isProperGeometricMorphism_spectralValuativeQuotient`).
Non-quasi-compact topos properness (`IsProperGeometricMorphism`) and the rigid-analytic
adic/Berkovich site comparisons are not proved here; `docs/ledger.csv` row `7.3.6.13` remains
`planned`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite
  SSet TopCat TopologicalSpace Topology
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (arrowEndpoint quasicategory_op)
open HigherToposTheory.CompactOrOpen
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.KSheafLocality
open HigherToposTheory.MonotoneCollage
open HigherToposTheory.FullInclusionKanExtension
open HigherToposTheory.SliceClassification
open HigherToposTheory.SpectralQuotientSheafDescent
open HigherToposTheory.SpectralValuativeQuotient
open HigherToposTheory.SpectralValuativeCellLike
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.TopologicalProperMaps
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.TautSpectralValuativeFullFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Cofinality of `g : I_O → J_O` (`U ↦ p(U)`) -/

section CompactOpenImageCofinality

variable {X Y : TopCat.{u}} (p : X ⟶ Y)

/-- The poset `I_O` of compact open subsets `U ⊆ p⁻¹ O` of the source space. -/
abbrev compactOpensInPreimage (O : Opens Y) : Type u :=
  {U : CompactOpen X // U.1 ≤ preimageOpens p.hom O}

/-- The poset `J_O` of compact subsets `K ⊆ O` of the target space. -/
abbrev compactSubsetsInOpen (O : Opens Y) : Type u :=
  {K : CompactSubsets Y // K.1 ⊆ (O : Set Y)}

/-- The monotone map `g : I_O → J_O`, `U ↦ p(U)`. -/
@[expose] def compactOpenImageInOpen (O : Opens Y) :
    compactOpensInPreimage p O →o compactSubsetsInOpen O where
  toFun U := ⟨imageCompactOpens p U.1, Set.image_subset_iff.2 U.2⟩
  monotone' _ _ h := Set.image_mono h

/-- Every compact subset `K ⊆ O` is covered by the image `p(U)` of a compact open
`U ⊆ p⁻¹ O` when `X` is prespectral, `p` is surjective, and `p⁻¹ K` is compact. -/
theorem exists_compactOpen_between_preimage [PrespectralSpace X]
    (hp_compact : ∀ K : Set Y, IsCompact K → IsCompact (p ⁻¹' K))
    (hsurj : Function.Surjective p) (O : Opens Y) {K : Set Y} (hK : IsCompact K)
    (hKO : K ⊆ (O : Set Y)) :
    ∃ U : CompactOpen X, U.1 ≤ preimageOpens p.hom O ∧ K ⊆ p '' (U.1 : Set X) := by
  have hpreK : IsCompact (p ⁻¹' K) := hp_compact K hK
  have hpreO : IsOpen (p ⁻¹' (O : Set Y)) := O.isOpen.preimage p.hom.continuous
  have hsub : p ⁻¹' K ⊆ p ⁻¹' (O : Set Y) := Set.preimage_mono hKO
  obtain ⟨V, hVc, hVo, hKV, hVO⟩ :=
    PrespectralSpace.exists_isCompact_and_isOpen_between hpreK hpreO hsub
  refine ⟨⟨⟨V, hVo⟩, hVc⟩, hVO, fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨x, hKV hy, rfl⟩

/-- **Finality of `g : I_O → J_O` (`U ↦ p(U)`).** For every open `O ⊆ Y`, the opposite nerve map
`N(I_O^op)^op ⟶ N(J_O^op)^op` is cofinal (`IsCofinal`), so limits over `J_O^op` can be computed
over `I_O^op` (`PosetConeCofinality.isCofinal_op_nerveMap_op_of_directedOn`). -/
theorem isCofinal_op_compactOpenImageInOpen [PrespectralSpace X]
    (hp_compact : ∀ K : Set Y, IsCompact K → IsCompact (p ⁻¹' K))
    (hsurj : Function.Surjective p) (O : Opens Y) :
    IsCofinal (SSet.opFunctor.map (nerveMap (compactOpenImageInOpen p O).monotone.functor.op)) := by
  refine isCofinal_op_nerveMap_op_of_directedOn (compactOpenImageInOpen p O).monotone fun K ↦ ?_
  obtain ⟨U, hUO, hKU⟩ :=
    exists_compactOpen_between_preimage p hp_compact hsurj O K.1.2 K.2
  refine ⟨⟨⟨U, hUO⟩, hKU⟩, Or.inl ?_⟩
  rintro U₁ hU₁ U₂ hU₂
  let U₁₂ : CompactOpen X := ⟨U₁.1.1 ⊔ U₂.1.1, U₁.1.2.union U₂.1.2⟩
  have hU₁₂O : U₁₂.1 ≤ preimageOpens p.hom O := sup_le U₁.2 U₂.2
  have hKU₁₂ : K ≤ compactOpenImageInOpen p O ⟨U₁₂, hU₁₂O⟩ :=
    hU₁.trans (Set.image_mono (Set.subset_union_left : (U₁.1.1 : Set X) ⊆ (U₁₂.1 : Set X)))
  exact ⟨⟨U₁₂, hU₁₂O⟩, hKU₁₂,
    show U₁.1.1 ≤ U₁₂.1 from le_sup_left,
    show U₂.1.1 ≤ U₁₂.1 from le_sup_right⟩

/-- Predicate picking out the source compact-open vertices inside `compactOpenImageCollage p`. -/
@[expose] def IsCompactImageCollageCompact (a : compactOpenImageCollage p) : Prop :=
  ∃ U : CompactOpen X, compactOpenImageCollageCompact p U = a

/-- **Limit-cone change along `compactOpenImageCollageMap p`.** Pulling back a target
`CompactOrOpen Y` diagram along `compactOpenImageCollageMap p` preserves and reflects the
limiting property of the cone at any open `O` over compact opens `U ⊆ p⁻¹ O` vs compact subsets
`K ⊆ O`. -/
theorem isLimitDiagram_compactOpenImageCollage_iff [PrespectralSpace X]
    (hp_compact : ∀ K : Set Y, IsCompact K → IsCompact (p ⁻¹' K))
    (hsurj : Function.Surjective p) {C : SSet.{u}} [C.Quasicategory]
    (H : nerve (CompactOrOpen Y)ᵒᵖ ⟶ C) (O : Opens Y) :
    IsLimitDiagram
        (posetCone (IsCompactImageCollageCompact p) (compactOpenImageCollageOpen p O) ≫
          nerveMap (compactOpenImageCollageMap p).monotone.functor.op ≫ H) ↔
      IsLimitDiagram
        (posetCone (fun S : CompactOrOpen Y ↦ IsCompact S.1) (fromOpen O) ≫ H) := by
  let f := compactOpenImageCollageMap p
  refine isLimitDiagram_posetCone_comp_iff f H (fun a _ ha ↦ ?_) fun b hb hbc ↦ ?_
  · obtain ⟨U, rfl⟩ := ha
    exact U.2.image p.hom.continuous
  · obtain ⟨U, hUO, hbU⟩ := exists_compactOpen_between_preimage p hp_compact hsurj O hbc hb
    have hUle : compactOpenImageCollageCompact p U ≤ compactOpenImageCollageOpen p O :=
      target_le_source.2 hUO
    refine ⟨⟨compactOpenImageCollageCompact p U, hUle, ⟨U, rfl⟩, hbU⟩, Or.inl ?_⟩
    rintro a₁ ⟨h₁O, ⟨U₁, rfl⟩, h₁b⟩ a₂ ⟨h₂O, ⟨U₂, rfl⟩, h₂b⟩
    let U₁₂ : CompactOpen X := ⟨U₁.1 ⊔ U₂.1, U₁.2.union U₂.2⟩
    have hU₁₂O : compactOpenImageCollageCompact p U₁₂ ≤ compactOpenImageCollageOpen p O :=
      target_le_source.2 (sup_le (target_le_source.1 h₁O) (target_le_source.1 h₂O))
    have hb₁₂ : b ≤ f (compactOpenImageCollageCompact p U₁₂) :=
      h₁b.trans (Set.image_mono (Set.subset_union_left : (U₁.1 : Set X) ⊆ (U₁₂.1 : Set X)))
    exact ⟨compactOpenImageCollageCompact p U₁₂, ⟨hU₁₂O, ⟨U₁₂, rfl⟩, hb₁₂⟩,
      target_le_target.2 le_sup_left, target_le_target.2 le_sup_right⟩

end CompactOpenImageCofinality

/-! ### Section 2: Limit-cone transformation apex isomorphism -/

section LimitConeTransformation

private def oppositeCylinder {A B : SSet.{u}} (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) :
    A.op ⊗ (Δ[1] : SSet.{u}) ⟶ B.op where
  app d := TypeCat.ofHom fun z ↦ opObjEquiv.symm (H.app d
    (opObjEquiv z.1, opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app d z.2)))
  naturality d₁ d₂ f := by
    ext z
    have hnatI := ConcreteCategory.congr_hom ((stdSimplex.opIso ⦋1⦌).inv.naturality f) z.2
    have hnatI' : opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app d₂ ((Δ[1] : SSet.{u}).map f z.2)) =
        (Δ[1] : SSet.{u}).map (SimplexCategory.rev.map f.unop).op
          (opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app d₁ z.2)) :=
      congrArg opObjEquiv hnatI
    let p : (A ⊗ (Δ[1] : SSet.{u})).obj d₁ :=
      (opObjEquiv z.1, opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app d₁ z.2))
    have hnatH := ConcreteCategory.congr_hom (H.naturality (SimplexCategory.rev.map f.unop).op) p
    change opObjEquiv.symm (H.app d₂ (A.map (SimplexCategory.rev.map f.unop).op (opObjEquiv z.1),
      opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app d₂ ((Δ[1] : SSet.{u}).map f z.2)))) =
      opObjEquiv.symm (B.map (SimplexCategory.rev.map f.unop).op (H.app d₁ p))
    rw [hnatI']
    exact congrArg opObjEquiv.symm hnatH

private theorem ι₀_oppositeCylinder {A B : SSet.{u}} (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) :
    SSet.ι₀ ≫ oppositeCylinder H = opFunctor.map (SSet.ι₁ ≫ H) := by
  ext ⟨⟨n⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro x
  change opObjEquiv.symm (H.app (op ⦋n⦌) (opObjEquiv x,
      opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋n⦌)
        ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : A.op ⟶ Δ[1]).app (op ⦋n⦌) x)))) =
    opObjEquiv.symm (H.app (op ⦋n⦌) (opObjEquiv x,
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : A ⟶ Δ[1]).app (op ⦋n⦌)
        (opObjEquiv x)))
  congr 2

private theorem ι₁_oppositeCylinder {A B : SSet.{u}} (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) :
    SSet.ι₁ ≫ oppositeCylinder H = opFunctor.map (SSet.ι₀ ≫ H) := by
  ext ⟨⟨n⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro x
  change opObjEquiv.symm (H.app (op ⦋n⦌) (opObjEquiv x,
      opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋n⦌)
        ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : A.op ⟶ Δ[1]).app (op ⦋n⦌) x)))) =
    opObjEquiv.symm (H.app (op ⦋n⦌) (opObjEquiv x,
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : A ⟶ Δ[1]).app (op ⦋n⦌)
        (opObjEquiv x)))
  congr 2

private theorem isIso_opEdge_of_isIso {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (e : X.Edge x y) (he : IsIso (homMk e)) :
    let _ : X.op.Quasicategory := quasicategory_op
    IsIso (homMk (opEdge e)) := by
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 he
  refine (isIso_homMk_iff_nonempty_invStruct (opEdge e)).2 ⟨⟨opEdge I.inv, ?_, ?_⟩⟩
  · simpa only [opEdge_id] using opTriangle I.invHomId
  · simpa only [opEdge_id] using opTriangle I.homInvId

private theorem isIso_of_isIso_opEdge {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (e : X.Edge x y)
    (h : let _ : X.op.Quasicategory := quasicategory_op; IsIso (homMk (opEdge e))) :
    IsIso (homMk e) := by
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct (opEdge e)).1 h
  let invE : Edge y x := Edge.mk (opObjEquiv I.inv.edge)
    (by simp [δ_opObjEquiv, I.inv.tgt_eq]) (by simp [δ_opObjEquiv, I.inv.src_eq])
  have hInv : opEdge invE = I.inv := Edge.ext (Equiv.symm_apply_apply _ _)
  refine (isIso_homMk_iff_nonempty_invStruct e).2 ⟨⟨invE, ?_, ?_⟩⟩
  · exact unopTriangle (by simpa only [hInv, opEdge_id] using I.invHomId)
  · exact unopTriangle (by simpa only [hInv, opEdge_id] using I.homInvId)

private theorem arrowVertexEdge_curry_braid {A C : SSet.{u}}
    (G : A ⊗ (Δ[1] : SSet.{u}) ⟶ C) (a : A _⦋0⦌) :
    (arrowVertexEdge ((curry ((β_ (Δ[1] : SSet.{u}) A).hom ≫ G)).app (op ⦋0⦌) a)).edge =
      SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ G) := by
  let α : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry ((β_ (Δ[1] : SSet.{u}) A).hom ≫ G)
  change SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
      uncurry (SSet.yonedaEquiv.symm (α.app (op ⦋0⦌) a))) = _
  have hv : SSet.yonedaEquiv.symm (α.app (op ⦋0⦌) a) = SSet.const a ≫ α := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  rw [hv, uncurry_natural_left, ← Category.assoc, lift_whiskerLeft, SSet.comp_const]
  dsimp only [α]
  rw [uncurry_curry, ← Category.assoc]
  congr 1

private theorem op_homEdge_eq {A B : SSet.{u}} {f g : A ⟶ B} (H : SSet.Homotopy f g)
    (a : A _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const (opObjEquiv.symm a)) (𝟙 (Δ[1] : SSet.{u})) ≫
        oppositeCylinder H.h) =
      (opEdge (homEdge H a)).edge := by
  have h1 : (homEdge H a).edge =
      SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h) := by
    have := congrArg SSet.yonedaEquiv (homEdge_yoneda H a)
    rwa [Equiv.apply_symm_apply] at this
  rw [opEdge_edge, h1]
  change opObjEquiv.symm (H.h.app (op ⦋1⦌)
    (opObjEquiv ((SSet.const (opObjEquiv.symm a) : (Δ[1] : SSet.{u}) ⟶ A.op).app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))),
     opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) =
    opObjEquiv.symm (H.h.app (op ⦋1⦌)
      ((SSet.const a : (Δ[1] : SSet.{u}) ⟶ A).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
       stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
  congr 2
  apply Prod.ext
  · rfl
  · apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl

private def oppositeConeCylinder {K C : SSet.{u}} {c₀ c₁ : simplicialLeftCone K ⟶ C}
    (H : SSet.Homotopy c₀ c₁) : simplicialRightCone K.op ⊗ (Δ[1] : SSet.{u}) ⟶ C.op :=
  ((simplicialLeftConeOpIso K).inv ▷ (Δ[1] : SSet.{u})) ≫ oppositeCylinder H.h

private def oppositeConeArrow {K C : SSet.{u}} {c₀ c₁ : simplicialLeftCone K ⟶ C}
    (H : SSet.Homotopy c₀ c₁) : simplicialRightCone K.op ⟶ (ihom (Δ[1] : SSet.{u})).obj C.op :=
  curry ((β_ (Δ[1] : SSet.{u}) (simplicialRightCone K.op)).hom ≫ oppositeConeCylinder H)

private theorem oppositeConeArrow_endpoint_zero {K C : SSet.{u}}
    {c₀ c₁ : simplicialLeftCone K ⟶ C} (H : SSet.Homotopy c₀ c₁) :
    oppositeConeArrow H ≫ arrowEndpoint C.op 0 = oppositeLimitConeDiagram c₁ := by
  have h := LeanFormalizations.Quasicategories.curry_arrowEndpoint 0
    ((β_ (Δ[1] : SSet.{u}) (simplicialRightCone K.op)).hom ≫ oppositeConeCylinder H)
  change oppositeConeArrow H ≫ arrowEndpoint C.op 0 = _ at h
  rw [h, ← Category.assoc]
  have hι : LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (simplicialRightCone K.op) ≫
      (β_ (Δ[1] : SSet.{u}) (simplicialRightCone K.op)).hom = SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [SSet.ι₀, LeanFormalizations.Quasicategories.leftCylinderEndpoint]
  rw [hι]
  dsimp only [oppositeConeCylinder, oppositeLimitConeDiagram]
  rw [SSet.ι₀_comp_assoc, ι₀_oppositeCylinder, H.h₁]

private theorem oppositeConeArrow_endpoint_one {K C : SSet.{u}}
    {c₀ c₁ : simplicialLeftCone K ⟶ C} (H : SSet.Homotopy c₀ c₁) :
    oppositeConeArrow H ≫ arrowEndpoint C.op 1 = oppositeLimitConeDiagram c₀ := by
  have h := LeanFormalizations.Quasicategories.curry_arrowEndpoint 1
    ((β_ (Δ[1] : SSet.{u}) (simplicialRightCone K.op)).hom ≫ oppositeConeCylinder H)
  change oppositeConeArrow H ≫ arrowEndpoint C.op 1 = _ at h
  rw [h, ← Category.assoc]
  have hι : LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (simplicialRightCone K.op) ≫
      (β_ (Δ[1] : SSet.{u}) (simplicialRightCone K.op)).hom = SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [SSet.ι₁, LeanFormalizations.Quasicategories.leftCylinderEndpoint]
  rw [hι]
  dsimp only [oppositeConeCylinder, oppositeLimitConeDiagram]
  rw [SSet.ι₁_comp_assoc, ι₁_oppositeCylinder, H.h₀]

private theorem oppositeConeArrow_base_edge {K C : SSet.{u}} {c₀ c₁ : simplicialLeftCone K ⟶ C}
    (H : SSet.Homotopy c₀ c₁) (kOp : K.op _⦋0⦌) :
    (arrowVertexEdge ((simplicialJoinInl K.op Δ[0] ≫ oppositeConeArrow H).app (op ⦋0⦌) kOp)).edge =
      (opEdge (homEdge H ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) (opObjEquiv kOp)))).edge := by
  let k : K _⦋0⦌ := opObjEquiv kOp
  have hinv : (simplicialLeftConeOpIso K).inv.app (op ⦋0⦌)
        ((simplicialJoinInl K.op Δ[0]).app (op ⦋0⦌) kOp) =
      opObjEquiv.symm ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k) := by
    have hs := ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialLeftConeOpIso_inv_diagram K) (op ⦋0⦌)) kOp
    exact hs.trans rfl
  change (arrowVertexEdge ((oppositeConeArrow H).app (op ⦋0⦌)
    ((simplicialJoinInl K.op Δ[0]).app (op ⦋0⦌) kOp))).edge = _
  rw [oppositeConeArrow, arrowVertexEdge_curry_braid]
  dsimp only [oppositeConeCylinder]
  rw [← Category.assoc]
  have hLift : lift (SSet.const ((simplicialJoinInl K.op Δ[0]).app (op ⦋0⦌) kOp))
        (𝟙 (Δ[1] : SSet.{u})) ≫ ((simplicialLeftConeOpIso K).inv ▷ (Δ[1] : SSet.{u})) =
      lift (SSet.const (opObjEquiv.symm ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k)))
        (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_whiskerRight, lift_fst, SSet.const_comp]
      exact congrArg SSet.const hinv
    · simp
  rw [hLift, op_homEdge_eq]
  rfl

private theorem simplicialLeftConeOpIso_inv_point (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoinInr K.op (Δ[0] : SSet.{u}) ≫
        (simplicialLeftConeOpIso K).inv =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
        opFunctor.map
          (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) K) := by
  rw [Iso.comp_inv_eq]
  change LeanFormalizations.Quasicategories.simplicialJoinInr K.op (Δ[0] : SSet.{u}) =
    (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
    opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) K) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 K.op ×ₘ (stdSimplex.opIso.{u} ⦋0⦌).hom)
  rw [← Category.assoc (opFunctor.map _),
    LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private theorem oppositeConeArrow_apex_edge {K C : SSet.{u}} {c₀ c₁ : simplicialLeftCone K ⟶ C}
    (H : SSet.Homotopy c₀ c₁) :
    (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInr K.op Δ[0] ≫ oppositeConeArrow H))).edge =
      (opEdge (homEdge H (simplicialLeftConeVertex K))).edge := by
  let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
  let w : (simplicialRightCone K.op) _⦋0⦌ := (simplicialJoinInr K.op Δ[0]).app (op ⦋0⦌) v₀
  have hApexInv : (simplicialLeftConeOpIso K).inv.app (op ⦋0⦌) w =
      opObjEquiv.symm (simplicialLeftConeVertex K) := by
    have hs := ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialLeftConeOpIso_inv_point K) (op ⦋0⦌)) v₀
    refine hs.trans ?_
    have hv0 : ((stdSimplex.opIso.{u} ⦋0⦌).inv.app (op ⦋0⦌) v₀) = opObjEquiv.symm v₀ := by
      apply opObjEquiv.injective
      apply stdSimplex.ext
      intro i
      exact Fin.ext (by omega)
    change (opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) K)).app (op ⦋0⦌)
      ((stdSimplex.opIso.{u} ⦋0⦌).inv.app (op ⦋0⦌) v₀) = _
    rw [hv0]
    rfl
  have h1 : (arrowVertexEdge (SSet.yonedaEquiv
        (simplicialJoinInr K.op Δ[0] ≫ oppositeConeArrow H))).edge =
      (arrowVertexEdge ((oppositeConeArrow H).app (op ⦋0⦌) w)).edge :=
    congrArg (fun u ↦ (arrowVertexEdge u).edge)
      ((SSet.yonedaEquiv_comp (simplicialJoinInr K.op Δ[0]) (oppositeConeArrow H)).trans rfl)
  have h2 : (arrowVertexEdge ((oppositeConeArrow H).app (op ⦋0⦌) w)).edge =
      SSet.yonedaEquiv (lift (SSet.const w) (𝟙 (Δ[1] : SSet.{u})) ≫ oppositeConeCylinder H) :=
    arrowVertexEdge_curry_braid (oppositeConeCylinder H) w
  have hLift : lift (SSet.const w) (𝟙 (Δ[1] : SSet.{u})) ≫
        ((simplicialLeftConeOpIso K).inv ▷ (Δ[1] : SSet.{u})) =
      lift (SSet.const (opObjEquiv.symm (simplicialLeftConeVertex K)))
        (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_whiskerRight, lift_fst, SSet.const_comp]
      exact congrArg SSet.const hApexInv
    · simp
  refine h1.trans (h2.trans ?_)
  dsimp only [oppositeConeCylinder]
  rw [← Category.assoc, hLift, op_homEdge_eq]

/-- **Uniqueness of limits along a natural transformation.** Let `H : SSet.Homotopy c₀ c₁` be a
natural transformation between two limit cones `c₀ c₁ : simplicialLeftCone K ⟶ C` in a
quasicategory `C`. If the component of `H` at every base vertex of `K` is an equivalence, then its
component at the cone apex `simplicialLeftConeVertex K` is an equivalence. -/
theorem isIso_apex_of_isLimitDiagram {K C : SSet.{u}} [C.Quasicategory]
    {c₀ c₁ : simplicialLeftCone K ⟶ C} (H : SSet.Homotopy c₀ c₁)
    (h₀ : IsLimitDiagram c₀) (h₁ : IsLimitDiagram c₁)
    (hBase : ∀ k : K _⦋0⦌,
      IsIso (homMk (homEdge H ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k)))) :
    IsIso (homMk (homEdge H (simplicialLeftConeVertex K))) := by
  let : C.op.Quasicategory := quasicategory_op
  have hApexOp := isIso_apex_of_isColimitDiagram (oppositeConeArrow H)
    ((oppositeConeArrow_endpoint_zero H).symm ▸ (isLimitDiagram_iff_isColimitDiagram_opposite c₁).1 h₁)
    ((oppositeConeArrow_endpoint_one H).symm ▸ (isLimitDiagram_iff_isColimitDiagram_opposite c₀).1 h₀)
    (fun kOp ↦ isIso_homMk_of_edge_eq _ _ (oppositeConeArrow_base_edge H kOp).symm
      (isIso_opEdge_of_isIso _ (hBase (opObjEquiv kOp))))
  exact isIso_of_isIso_opEdge (homEdge H (simplicialLeftConeVertex K))
    (isIso_homMk_of_edge_eq _ _ (oppositeConeArrow_apex_edge H) hApexOp)

end LimitConeTransformation

/-! ### Section 3: Dimension-free, non-quasi-compact full faithfulness of `p^*` -/

section DimensionFreeFullFaithfulness

variable {X Y : TopCat.{u + 1}} [Small.{u} X] [Small.{u} Y] (p : X ⟶ Y)

/-- Predicate selecting the compact-open target vertices inside the full preimage collage
`MonotoneCollage (preimageOpens p.hom)`. -/
@[expose] def IsPreimageCollageCompactOpen (a : MonotoneCollage (preimageOpens p.hom)) : Prop :=
  ∃ U : CompactOpen X, target U.1 = a

/-- The pointwise preimage-collage diagram `G : N(MonotoneCollage (p⁻¹))ᵒᵖ ⟶ 𝒮` associated to a
target sheaf `B`. -/
abbrev preimageCollageDiagram (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    nerve (MonotoneCollage (preimageOpens p.hom))ᵒᵖ ⟶ spaces.{u} :=
  (functionSpaceVertexEquiv _ spaces.{u}).symm ((preimageCollageExtension p).app (op ⦋0⦌) B.val)

private theorem exists_compactOrOpenExtension_homotopic [T2Space Y] [LocallyCompactSpace Y]
    (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ H : nerve (CompactOrOpen Y)ᵒᵖ ⟶ spaces.{u},
      IsPointwiseRightKan (posetObjProp fun S : CompactOrOpen Y ↦ IsCompact S.1) H ∧
      AreHomotopic
        (nerveMap (compactOpenImageCollageInclusion p).monotone.functor.op ≫
          preimageCollageDiagram p B)
        (nerveMap (compactOpenImageCollageMap p).monotone.functor.op ≫ H) := by
  let y := (sheafExtension Y spaces.{u} hasLeftExactFilteredColimits_spaces).app (op ⦋0⦌) B
  have hyRestr : (restrictionToSheaves Y spaces.{u}).app (op ⦋0⦌) y = B := by
    change ((sheafExtension Y spaces.{u} hasLeftExactFilteredColimits_spaces ≫
      restrictionToSheaves Y spaces.{u}).app (op ⦋0⦌)) B = B
    rw [sheafExtension_restrictionToSheaves]
    rfl
  obtain ⟨H, hH⟩ := (functionSpaceVertexEquiv _ spaces.{u}).surjective y.1
  have hHmem : functionSpaceVertexEquiv _ spaces.{u} H ∈
      (compactOrOpenSheaves Y spaces.{u}).obj (op ⦋0⦌) := hH ▸ y.2
  have hHU : sheafDiagram B = iU Y ≫ H := by
    rw [← hyRestr, sheafDiagram, Equiv.symm_apply_eq]
    change ((MonoidalClosed.pre (iU Y)).app spaces.{u}).app (op ⦋0⦌) y.val = _
    rw [← hH, functionSpaceVertexEquiv_pre]
  have hHL : IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen Y ↦ IsOpen S.1) H :=
    ((mem_compactOrOpenSheaves_iff_isSheaf H).1 hHmem).2
  have hHR : IsPointwiseRightKan (posetObjProp fun S : CompactOrOpen Y ↦ IsCompact S.1) H :=
    ((mem_compactOrOpenSheaves_iff_isKSheaf hasLeftExactFilteredColimits_spaces H).1 hHmem).2
  let G := preimageCollageDiagram p B
  have hG : IsPointwiseLeftKan (posetObjProp (IsSource (preimageOpens p.hom))) G :=
    (isPointwiseLeftKan_posetObjProp_iff _ _).2 fun U _ ↦
      isColimitDiagram_preimageCollageExtension p B.val U
  have hSrc : nerveMap (sourceOrderHom (preimageOpens p.hom)).monotone.functor.op ≫ G =
      sheafDiagram B := by
    apply (functionSpaceVertexEquiv _ spaces.{u}).injective
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    change ((preimageCollageExtension p ≫
      (MonoidalClosed.pre
        (nerveMap (sourceOrderHom (preimageOpens p.hom)).monotone.functor.op)).app
          spaces.{u}).app (op ⦋0⦌) B.val) = _
    rw [preimageCollageExtension_comp_source p]
    exact (Equiv.apply_symm_apply _ _).symm
  refine ⟨H, hHR, areHomotopic_compactOpenImageCollage_of_restrict_eq p hG hHL ?_⟩
  dsimp only
  apply (cancel_epi (compactOpenImageCollageSourceIso p).hom).1
  simp only [← Category.assoc, compactOpenImageCollageSourceIso_hom_ι]
  change nerveMap (sourceOrderHom (preimageOpens p.hom)).monotone.functor.op ≫ G = iU Y ≫ H
  exact hSrc.trans hHU

/-- **Mixed preimage-collage limit cone.** For a target sheaf `B` on locally compact Hausdorff `Y`
and any open `O ⊆ Y`, the cone from `B(O)` to the presheaf inverse-image values on compact opens
`U ⊆ p⁻¹ O` is a limit diagram in `spaces.{u}`, whenever `X` is prespectral, `p` is surjective,
and preimages of compact subsets under `p` are compact. -/
theorem isLimitDiagram_preimageCollage_compactOpens [PrespectralSpace X]
    [T2Space Y] [LocallyCompactSpace Y]
    (hp_compact : ∀ K : Set Y, IsCompact K → IsCompact (p ⁻¹' K))
    (hsurj : Function.Surjective p)
    (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) (O : Opens Y) :
    IsLimitDiagram
      (posetCone (IsPreimageCollageCompactOpen p) (MonotoneCollage.source O) ≫
        preimageCollageDiagram p B) := by
  obtain ⟨H, hHR, hHom⟩ := exists_compactOrOpenExtension_homotopic p B
  have hLimH : IsLimitDiagram
      (posetCone (fun S : CompactOrOpen Y ↦ IsCompact S.1) (fromOpen O) ≫ H) := by
    by_cases hOc : IsCompact (O : Set Y)
    · exact isLimitDiagram_posetCone_of_prop H hOc
    · exact (isPointwiseRightKan_posetObjProp_iff _ H).1 hHR (fromOpen O) hOc
  have hLimMap : IsLimitDiagram
      (posetCone (IsCompactImageCollageCompact p) (compactOpenImageCollageOpen p O) ≫
        nerveMap (compactOpenImageCollageMap p).monotone.functor.op ≫ H) :=
    (isLimitDiagram_compactOpenImageCollage_iff p hp_compact hsurj H O).2 hLimH
  have hLimIncl : IsLimitDiagram
      (posetCone (IsCompactImageCollageCompact p) (compactOpenImageCollageOpen p O) ≫
        nerveMap (compactOpenImageCollageInclusion p).monotone.functor.op ≫
        preimageCollageDiagram p B) :=
    (isLimitDiagram_iff_of_areHomotopic
      (hHom.comp_left
        (posetCone (IsCompactImageCollageCompact p) (compactOpenImageCollageOpen p O)))).2 hLimMap
  have hEmb := isLimitDiagram_posetCone_comp_iff_of_embedding
    (compactOpenImageCollageInclusion p) (fun h ↦ h) (preimageCollageDiagram p B)
    (Q := IsCompactImageCollageCompact p) (Q' := IsPreimageCollageCompactOpen p)
    (u := compactOpenImageCollageOpen p O)
    (fun a _ ↦ ⟨fun ⟨U, hU⟩ ↦ ⟨U, congrArg Subtype.val hU⟩, fun ⟨U, hU⟩ ↦ ⟨U, Subtype.ext hU⟩⟩)
    (fun b _ ⟨U, hU⟩ ↦ ⟨compactOpenImageCollageCompact p U, hU⟩)
  exact hEmb.1 hLimIncl

omit [Small.{u} X] [Small.{u} Y] in
/-- **Target sheaf compact-open right Kan limit cone.** For any sheaf `F` on a locally coherent
space `X` (`[QuasiSeparatedSpace X] [PrespectralSpace X]`) and any open `O ⊆ Y`, the collapsed
cone from `F(p⁻¹ O)` to `{F(U) | U ∈ I_O}` is a limit diagram in `spaces.{u}`. -/
theorem isLimitDiagram_sheafPullback_compactOpens [QuasiSeparatedSpace X] [PrespectralSpace X]
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (O : Opens Y) :
    IsLimitDiagram
      (posetCone (IsPreimageCollageCompactOpen p) (MonotoneCollage.source O) ≫
        collapseNerve (preimageOpens p.hom) ≫ sheafDiagram F) := by
  have hSheaf : IsSheaf (sheafDiagram F) := by
    rw [← mem_sheavesOfSpace_vertex, sheafDiagram, Equiv.apply_symm_apply]
    exact F.property
  have hRKan := (isSheaf_iff_rightKanExtension_and_isCompactOpenSheaf (sheafDiagram F)).1 hSheaf |>.1
  have hLimX : IsLimitDiagram
      (posetCone (fun U : Opens X ↦ IsCompact (U : Set X)) (preimageOpens p.hom O) ≫
        sheafDiagram F) := by
    rw [← isLimitDiagram_inducedRightCommaCone_iff_posetCone]
    exact (isPointwiseRightKanExtension_iff.1 hRKan).2 (posetOpVertex (preimageOpens p.hom O))
  refine (isLimitDiagram_posetCone_comp_iff (collapseOrderHom (preimageOpens p.hom))
    (sheafDiagram F) (fun a _ ha ↦ ?_) (fun U hUO hUc ↦ ?_)).2 hLimX
  · obtain ⟨U, rfl⟩ := ha
    exact U.2
  · let U' : CompactOpen X := ⟨U, hUc⟩
    have hUle : target (f := preimageOpens p.hom) U ≤ MonotoneCollage.source O :=
      target_le_source.2 hUO
    refine ⟨⟨target U, hUle, ⟨U', rfl⟩, le_rfl⟩, Or.inr ?_⟩
    rintro a₁ ⟨_, ⟨V₁, rfl⟩, hUV₁⟩ a₂ ⟨_, ⟨V₂, rfl⟩, hUV₂⟩
    exact ⟨target U, ⟨hUle, ⟨U', rfl⟩, le_rfl⟩,
      target_le_target.2 hUV₁, target_le_target.2 hUV₂⟩

/-- **Invertibility of the composite sheaf inverse-image unit** without stalk detection, finite
covering dimension, or global quasi-compactness. -/
theorem isIso_compositeSheafInverseImageAdjunction_unit_of_compactPreimage
    [QuasiSeparatedSpace X] [PrespectralSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (hp_compact : ∀ K : Set Y, IsCompact K → IsCompact (p ⁻¹' K))
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y)
    (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsIso ((compositeSheafInverseImageAdjunction p).unit.app (HomotopyCategory.mk B)) := by
  have hsurj : Function.Surjective p := fun y ↦ ⟨η y, hη y⟩
  let R := collapseNerve (preimageOpens p.hom)
  let F := (compositeSheafInverseImage p).app (op ⦋0⦌) B
  let ξ := (prescribedPresheafInverseImageAdjunction p).unit.app
    ((hoSheafInclusion Y).obj (HomotopyCategory.mk B))
  obtain ⟨e, he, H, hH⟩ := exists_sheafificationHomotopy p B
  -- Show the presheaf-level composite unit is an isomorphism by reflecting on all open vertices.
  have hPresheafUnit : IsIso (ξ ≫ (hoPreimage p).map (shUnit p B)) := by
    let : ((ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff
      (P := nerve (Opens Y)ᵒᵖ) (Q := spaces.{u}) (ξ ≫ (hoPreimage p).map (shUnit p B))).2 fun x ↦ ?_
    obtain ⟨Oop, rfl⟩ := nerveVertex_surjective x
    let O : Opens Y := Oop.unop
    -- Compose the collapse homotopy and sheafification homotopy on the cone at `O`.
    let c := posetCone (IsPreimageCollageCompactOpen p) (MonotoneCollage.source O)
    let H₁ := homotopyPrecomp c (collapseHomotopy p B)
    let H₂ := homotopyPrecomp c (homotopyPrecomp R H)
    obtain ⟨H₃, h₃⟩ := exists_homotopy_comp H₁ H₂
    have hLim₀ : IsLimitDiagram (c ≫ preimageCollageDiagram p B) :=
      isLimitDiagram_preimageCollage_compactOpens p hp_compact hsurj B O
    have hLim₁ : IsLimitDiagram (c ≫ R ≫ sheafDiagram F) :=
      isLimitDiagram_sheafPullback_compactOpens p F O
    have hBaseIso : ∀ k : (nerve (posetSubBelow (IsPreimageCollageCompactOpen p) (source O))ᵒᵖ) _⦋0⦌,
        IsIso (homMk (homEdge H₃ ((simplicialLeftConeDiagram.app _).app (op ⦋0⦌) k))) := by
      intro k
      rw [← h₃, homEdge_homotopyPrecomp, homEdge_homotopyPrecomp, homEdge_homotopyPrecomp]
      have hk : c.app (op ⦋0⦌) ((simplicialLeftConeDiagram.app _).app (op ⦋0⦌) k) =
          posetOpVertex (k.obj 0).unop.1 := by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (posetCone_inr (IsPreimageCollageCompactOpen p) (source O)) (op ⦋0⦌)) k
        exact h.trans (ComposableArrows.ext₀ rfl)
      obtain ⟨W, hW⟩ : ∃ W : CompactOpen X, target W.1 = (k.obj 0).unop.1 := (k.obj 0).unop.2.2
      have hkW : c.app (op ⦋0⦌) ((simplicialLeftConeDiagram.app _).app (op ⦋0⦌) k) =
          posetOpVertex (target (f := preimageOpens p.hom) W.1) :=
        hk.trans (congrArg posetOpVertex hW.symm)
      let pointwise (a : (nerve (MonotoneCollage (preimageOpens p.hom))ᵒᵖ) _⦋0⦌) : Prop :=
        IsIso (homMk (homEdge (collapseHomotopy p B) a) ≫ homMk (homEdge H (R.app (op ⦋0⦌) a)))
      change pointwise (c.app (op ⦋0⦌) ((simplicialLeftConeDiagram.app _).app (op ⦋0⦌) k))
      rw [hkW]
      exact isIso_readback_apex p η hg hη B e he H hH W
    have hApexIso : IsIso (homMk (homEdge H₃ (simplicialLeftConeVertex _))) :=
      isIso_apex_of_isLimitDiagram H₃ hLim₀ hLim₁ hBaseIso
    rw [← h₃, homEdge_homotopyPrecomp, homEdge_homotopyPrecomp, homEdge_homotopyPrecomp] at hApexIso
    have hApexC : c.app (op ⦋0⦌) (simplicialLeftConeVertex _) =
        posetOpVertex (source (f := preimageOpens p.hom) O) := by
      have h := congrArg SSet.yonedaEquiv
        (posetCone_inl (IsPreimageCollageCompactOpen p) (source O))
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact h
    let pointwise (a : (nerve (MonotoneCollage (preimageOpens p.hom))ᵒᵖ) _⦋0⦌) : Prop :=
      IsIso (homMk (homEdge (collapseHomotopy p B) a) ≫ homMk (homEdge H (R.app (op ⦋0⦌) a)))
    have hSourceIso :
        IsIso (homMk (homEdge (collapseHomotopy p B) (posetOpVertex (source O))) ≫
          homMk (homEdge H (posetOpVertex (preimageOpens p.hom O)))) := by
      change pointwise (c.app (op ⦋0⦌) (simplicialLeftConeVertex _)) at hApexIso
      rw [hApexC] at hApexIso
      exact hApexIso
    -- Match the apex composite with evaluation of `ξ ≫ (hoPreimage p).map shU` at `posetOpVertex O`.
    have hηEval :
        (mapHomotopyCategory (evalAtVertex (posetOpVertex O) spaces.{u})).map ξ =
          homMk (((prescribedPresheafInverseImageUnit p).component B.val).map
            (evalAtVertex (posetOpVertex O) spaces.{u})) := by
      change (mapHomotopyCategory _).map
        ((prescribedPresheafInverseImageAdjunction p).unit.app (HomotopyCategory.mk B.val)) = _
      rw [prescribedPresheafInverseImageAdjunction_unit, SSet.mapHomotopyCategory_map_homMk]
    have hEval : prePreimage p ≫ evalAtVertex (posetOpVertex O) spaces.{u} =
        evalAtVertex (posetOpVertex (preimageOpens p.hom O)) spaces.{u} := by
      unfold prePreimage
      rw [evalAtVertex_pre]
      rfl
    have hEdgeH :
        (homEdge H (posetOpVertex (preimageOpens p.hom O))).edge =
          ((e.map (prePreimage p)).map (evalAtVertex (posetOpVertex O) spaces.{u})).edge :=
      (hH (posetOpVertex (preimageOpens p.hom O))).trans
        (congrArg (fun k ↦ k.app (op ⦋1⦌) e.edge) hEval).symm
    have hCompEq :
        (mapHomotopyCategory (evalAtVertex (posetOpVertex O) spaces.{u})).map
          (ξ ≫ (hoPreimage p).map (shUnit p B)) =
        homMk (((prescribedPresheafInverseImageUnit p).component B.val).map
          (evalAtVertex (posetOpVertex O) spaces.{u})) ≫
        homMk ((e.map (prePreimage p)).map (evalAtVertex (posetOpVertex O) spaces.{u})) := by
      rw [Functor.map_comp, hηEval]
      dsimp only [hoPreimage]
      rw [← he, SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
    change IsIso ((mapHomotopyCategory (evalAtVertex (posetOpVertex O) spaces.{u})).map
      (ξ ≫ (hoPreimage p).map (shUnit p B)))
    rw [hCompEq]
    exact isIso_homMk_comp_of_edge_eq _ _ _ _
      (collapseHomotopy_source p B O).symm hEdgeH.symm hSourceIso
  -- Transport across `map_compositeSheafInverseImageAdjunction_unit` and reflect along `hoSheafInclusion Y`.
  have hInclIso :
      IsIso ((hoSheafInclusion Y).map
        ((compositeSheafInverseImageAdjunction p).unit.app (HomotopyCategory.mk B))) := by
    rw [map_compositeSheafInverseImageAdjunction_unit p (HomotopyCategory.mk B)]
    change IsIso (ξ ≫ (hoPreimage p).map (shUnit p B) ≫ _)
    rw [← Category.assoc]
    infer_instance
  let hff := (isFullyFaithful_fullSubcategory_ι (sheafObjects Y spaces.{u})).ordinary.some
  let : (hoSheafInclusion Y).ReflectsIsomorphisms := hff.reflectsIsomorphisms
  exact isIso_of_reflects_iso _ (hoSheafInclusion Y)

/-- **Dimension-free non-quasi-compact full faithfulness of `p^*` (HTT Remark 7.3.6.13, partial).**
Let `X, Y : TopCat.{u + 1}` be `u`-small spaces with `[QuasiSeparatedSpace X] [PrespectralSpace X]`
and `[T2Space Y] [LocallyCompactSpace Y]` (no `CompactSpace X`, no `HasCoveringDimLE Y n`, no
hypercompleteness, no stalk detection). If `p : X ⟶ Y` has compact preimages of compact sets and
admits a (not necessarily continuous) fiberwise generic-point section `η : Y → X` (`η (p x) ⤳ x`,
`p (η y) = y`), then `p^* = sheafPullback p.hom : Shv(Y; 𝒮) ⟶ Shv(X; 𝒮)` is fully faithful. -/
theorem isFullyFaithful_sheafPullback_of_compactPreimage
    [QuasiSeparatedSpace X] [PrespectralSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (hp_compact : ∀ K : Set Y, IsCompact K → IsCompact (p ⁻¹' K))
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y) :
    SimplicialMap.IsFullyFaithful (sheafPullback p.hom) := by
  let : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨adj⟩ := (sheafPullback_isLeftAdjoint p.hom).nonempty_adjunction
  refine (sheafPullback_isLeftAdjoint p.hom).isFullyFaithful_iff_isIso_unit adj |>.2 fun B ↦ ?_
  induction B using HomotopyCategory.rec with | mk B =>
  have hComp : IsIso ((compositeSheafInverseImageAdjunction p).unit.app (HomotopyCategory.mk B)) :=
    isIso_compositeSheafInverseImageAdjunction_unit_of_compactPreimage p hp_compact η hg hη B
  have hTrans := Adjunction.unit_leftAdjointUniq_hom_app
    (compositeSheafInverseImageAdjunction p) adj (HomotopyCategory.mk B)
  rw [← hTrans]
  infer_instance

/-- Geometric-morphism wrapper for `isFullyFaithful_sheafPullback_of_compactPreimage`. -/
theorem hasFullyFaithfulInverseImage_of_compactPreimage
    [QuasiSeparatedSpace X] [PrespectralSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (hp_compact : ∀ K : Set Y, IsCompact K → IsCompact (p ⁻¹' K))
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y) :
    HasFullyFaithfulInverseImage (sheafGeometricMorphism p.hom) :=
  isFullyFaithful_sheafPullback_of_compactPreimage p hp_compact η hg hη

end DimensionFreeFullFaithfulness

/-! ### Section 4: `Type u` / `ULift` wrappers, taut locally spectral spaces, and dimension-free spectral cell-likeness -/

section ULiftAndValuativeCorollaries

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- `Type u` / `ULift` form of `isFullyFaithful_sheafPullback_of_compactPreimage`. -/
theorem isFullyFaithful_sheafPullback_ulift_of_compactPreimage
    [QuasiSeparatedSpace X] [PrespectralSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (p : C(X, Y)) (hp_compact : ∀ K : Set Y, IsCompact K → IsCompact (p ⁻¹' K))
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y) :
    SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)) := by
  have : QuasiSeparatedSpace (ULift.{u + 1} X) := Homeomorph.ulift.isOpenEmbedding.quasiSeparatedSpace
  have : PrespectralSpace (ULift.{u + 1} X) := Homeomorph.ulift.isOpenEmbedding.prespectralSpace
  have : T2Space (ULift.{u + 1} Y) := Homeomorph.ulift.symm.t2Space
  have : LocallyCompactSpace (ULift.{u + 1} Y) := Homeomorph.ulift.isOpenEmbedding.locallyCompactSpace
  let q : TopCat.of (ULift.{u + 1} X) ⟶ TopCat.of (ULift.{u + 1} Y) :=
    nativeMap (uliftContinuousMap.{u, u + 1} p)
  have hq_compact : ∀ K : Set (ULift.{u + 1} Y), IsCompact K → IsCompact (q ⁻¹' K) := by
    intro K hK
    have hK' : IsCompact (ULift.down '' K) := hK.image continuous_uliftDown
    have hpre : IsCompact (p ⁻¹' (ULift.down '' K)) := hp_compact _ hK'
    have hEq : q ⁻¹' K = ULift.up '' (p ⁻¹' (ULift.down '' K)) := by
      ext ⟨x⟩
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hx
        exact ⟨x, ⟨⟨p x⟩, hx, rfl⟩, rfl⟩
      · rintro ⟨x', ⟨⟨y⟩, hyK, hy⟩, hxx'⟩
        have h1 : x' = x := congrArg ULift.down hxx'
        subst h1
        have h2 : y = p x' := hy
        subst h2
        exact hyK
    rw [hEq]
    exact hpre.image continuous_uliftUp
  exact isFullyFaithful_sheafPullback_of_compactPreimage q hq_compact (ULift.map η)
    (fun x ↦ (hg x.down).map Homeomorph.ulift.symm.continuous)
    (fun y ↦ ULift.ext (hη y.down))

/-- **Proper-map form of dimension-free full faithfulness.** Every topologically proper map
`p : C(X, Y)` from a locally coherent (`QuasiSeparatedSpace`, `PrespectralSpace`, not necessarily
compact) space `X` to a locally compact Hausdorff space `Y` admitting a (not necessarily
continuous) generic-point section `η` induces a fully faithful sheaf inverse image `p^*`. -/
theorem isFullyFaithful_sheafPullback_ulift_of_isProperMap
    [QuasiSeparatedSpace X] [PrespectralSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (p : C(X, Y)) (hp : IsProperMap p)
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y) :
    SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)) :=
  isFullyFaithful_sheafPullback_ulift_of_compactPreimage p (fun _ hK ↦ hp.isCompact_preimage hK)
    η hg hη

/-- Topological cell-like map (`IsToposCellLikeMap`) consequence of
`isFullyFaithful_sheafPullback_ulift_of_isProperMap`. -/
theorem isToposCellLikeMap_of_isProperMap_genericSection
    [QuasiSeparatedSpace X] [PrespectralSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (p : C(X, Y)) (hp : IsProperMap p)
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y) :
    IsToposCellLikeMap p :=
  ⟨hp, isFullyFaithful_sheafPullback_ulift_of_isProperMap p hp η hg hη⟩

/-- Closed-map with compact fibers form (HTT Remark 7.3.1.15). -/
theorem isFullyFaithful_sheafPullback_ulift_of_isClosedMap_compactFibers
    [QuasiSeparatedSpace X] [PrespectralSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (p : C(X, Y)) (hc : IsClosedMap p) (hfib : ∀ y : Y, IsCompact (p ⁻¹' {y}))
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y) :
    SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)) :=
  isFullyFaithful_sheafPullback_ulift_of_isProperMap p
    (isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨p.continuous, hc, hfib⟩) η hg hη

/-- Universally-closed form (`TopologicalProperMaps.IsUniversallyClosed`). -/
theorem isFullyFaithful_sheafPullback_ulift_of_isUniversallyClosed
    [QuasiSeparatedSpace X] [PrespectralSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (p : C(X, Y)) (hp : IsUniversallyClosed (nativeMap p))
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y) :
    SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)) :=
  isFullyFaithful_sheafPullback_ulift_of_isProperMap p
    ((isUniversallyClosed_iff_isProperMap (nativeMap p)).1 hp) η hg hη

/-! #### Locally spectral open-cover adapters -/

section LocallySpectral

variable {T : Type u} [TopologicalSpace T]

/-- A topological space covered by open `SpectralSpace` charts is a `PrespectralSpace`. -/
theorem prespectralSpace_of_open_spectral_cover {ι : Type v} (U : ι → Opens T)
    (hCov : (⋃ i, (U i : Set T)) = Set.univ) (hSpec : ∀ i, SpectralSpace (U i)) :
    PrespectralSpace T := by
  refine ⟨TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) ?_⟩
  intro x W hx hW
  have hxCov : x ∈ ⋃ i, (U i : Set T) := by rw [hCov]; trivial
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxCov
  let _ := hSpec i
  obtain ⟨V, ⟨hVo, hVc⟩, hxV, hVW⟩ :=
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open
      (show (⟨x, hxi⟩ : U i) ∈ (Subtype.val ⁻¹' W : Set (U i)) from hx)
      (hW.preimage continuous_subtype_val)
  refine ⟨Subtype.val '' V,
    ⟨(U i).isOpen.isOpenMap_subtype_val V hVo, hVc.image continuous_subtype_val⟩,
    ⟨⟨x, hxi⟩, hxV, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hVW hy

/-- A topological space covered by open `SpectralSpace` charts is a `T0Space`. -/
theorem t0Space_of_open_spectral_cover {ι : Type v} (U : ι → Opens T)
    (hCov : (⋃ i, (U i : Set T)) = Set.univ) (hSpec : ∀ i, SpectralSpace (U i)) :
    T0Space T := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  have hxCov : x ∈ ⋃ i, (U i : Set T) := by rw [hCov]; trivial
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxCov
  have hyi : y ∈ U i := (inseparable_iff_forall_isOpen.mp hxy _ (U i).isOpen).1 hxi
  let _ := hSpec i
  have hSub : Inseparable (⟨x, hxi⟩ : U i) ⟨y, hyi⟩ :=
    (IsInducing.subtypeVal.inseparable_iff).1 hxy
  exact congrArg Subtype.val hSub.eq

/-- A topological space covered by open `SpectralSpace` charts is `QuasiSober`. -/
theorem quasiSober_of_open_spectral_cover {ι : Type v} (U : ι → Opens T)
    (hCov : (⋃ i, (U i : Set T)) = Set.univ) (hSpec : ∀ i, SpectralSpace (U i)) :
    QuasiSober T := by
  refine ⟨fun {Z} hZirred hZclosed ↦ ?_⟩
  obtain ⟨x, hxZ⟩ := hZirred.nonempty
  have hxCov : x ∈ ⋃ i, (U i : Set T) := by rw [hCov]; trivial
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxCov
  let _ := hSpec i
  let Z' : Set (U i) := Subtype.val ⁻¹' Z
  have hZ'closed : IsClosed Z' := hZclosed.preimage continuous_subtype_val
  have hZ'irred : IsIrreducible Z' := by
    refine ⟨⟨⟨x, hxi⟩, hxZ⟩, ?_⟩
    rintro V₁ V₂ hV₁ hV₂ ⟨a, haZ, ha₁⟩ ⟨b, hbZ, hb₂⟩
    have hO₁ : IsOpen (Subtype.val '' V₁ : Set T) := (U i).isOpen.isOpenMap_subtype_val V₁ hV₁
    have hO₂ : IsOpen (Subtype.val '' V₂ : Set T) := (U i).isOpen.isOpenMap_subtype_val V₂ hV₂
    obtain ⟨z, hzZ, ⟨a', ha', rfl⟩, ⟨b', hb', hab⟩⟩ :=
      hZirred.2 _ _ hO₁ hO₂ ⟨a.1, haZ, ⟨a, ha₁, rfl⟩⟩ ⟨b.1, hbZ, ⟨b, hb₂, rfl⟩⟩
    have hEq : a' = b' := Subtype.ext hab.symm
    exact ⟨a', hzZ, ha', hEq ▸ hb'⟩
  obtain ⟨g, hg⟩ := QuasiSober.sober hZ'irred hZ'closed
  refine ⟨g.1, ?_⟩
  apply Set.Subset.antisymm
  · refine hZclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ?_)
    have hgZ' : g ∈ Z' := by
      rw [← hg]
      exact subset_closure (Set.mem_singleton g)
    exact hgZ'
  · intro y hyZ
    rw [mem_closure_iff]
    intro W hWo hyW
    have hMeet := hZirred.2 W (U i : Set T) hWo (U i).isOpen ⟨y, hyZ, hyW⟩ ⟨x, hxZ, hxi⟩
    obtain ⟨z, hzZ, hzW, hzi⟩ := hMeet
    have hzcl : (⟨z, hzi⟩ : U i) ∈ closure ({g} : Set (U i)) := by
      rw [hg]
      exact hzZ
    rw [mem_closure_iff] at hzcl
    obtain ⟨w, hwW, hwg⟩ := hzcl (Subtype.val ⁻¹' W) (hWo.preimage continuous_subtype_val) hzW
    have hEq : w = g := Set.mem_singleton_iff.mp hwg
    exact ⟨g.1, hEq ▸ hwW, Set.mem_singleton g.1⟩

/-- **Non-quasi-compact taut locally spectral valuative full faithfulness (HTT Remark 7.3.6.13,
partial).** Let `T : Type u` be a quasi-separated locally spectral space (covered by open
`SpectralSpace` charts `U i`, without assuming `CompactSpace T` or finite covering dimension)
whose generizations form chains (`GenerizationsChain T`). Suppose its separated quotient
`B = Space _ L` is locally compact Hausdorff and `projMap _ L : C(T, B)` is topologically proper
(the tautness consequences of Achinger–Lara–Youcis, Prop. 2.3.2). Then `p^*` is fully faithful
and `projMap _ L` satisfies `IsToposCellLikeMap`. -/
theorem isToposCellLikeMap_tautLocallySpectralValuative [QuasiSeparatedSpace T]
    {ι : Type v} (U : ι → Opens T) (hCov : (⋃ i, (U i : Set T)) = Set.univ)
    (hSpec : ∀ i, SpectralSpace (U i)) (L : GenerizationsChain T)
    (hT2 : T2Space (Space (@genericExists_of_quasiSober T _
      (quasiSober_of_open_spectral_cover U hCov hSpec)) L))
    (hLC : LocallyCompactSpace (Space (@genericExists_of_quasiSober T _
      (quasiSober_of_open_spectral_cover U hCov hSpec)) L))
    (hProper : IsProperMap (projMap (@genericExists_of_quasiSober T _
      (quasiSober_of_open_spectral_cover U hCov hSpec)) L)) :
    IsToposCellLikeMap (projMap (@genericExists_of_quasiSober T _
      (quasiSober_of_open_spectral_cover U hCov hSpec)) L) := by
  have : PrespectralSpace T := prespectralSpace_of_open_spectral_cover U hCov hSpec
  have : T0Space T := t0Space_of_open_spectral_cover U hCov hSpec
  let H := @genericExists_of_quasiSober T _ (quasiSober_of_open_spectral_cover U hCov hSpec)
  exact isToposCellLikeMap_of_isProperMap_genericSection (projMap H L) hProper
    (genericOf H L) (fun x ↦ fiber_generic H L _ x rfl) (proj_genericOf H L)

/-- Full-faithfulness projection of `isToposCellLikeMap_tautLocallySpectralValuative`. -/
theorem isFullyFaithful_sheafPullback_tautLocallySpectralValuative [QuasiSeparatedSpace T]
    {ι : Type v} (U : ι → Opens T) (hCov : (⋃ i, (U i : Set T)) = Set.univ)
    (hSpec : ∀ i, SpectralSpace (U i)) (L : GenerizationsChain T)
    (hT2 : T2Space (Space (@genericExists_of_quasiSober T _
      (quasiSober_of_open_spectral_cover U hCov hSpec)) L))
    (hLC : LocallyCompactSpace (Space (@genericExists_of_quasiSober T _
      (quasiSober_of_open_spectral_cover U hCov hSpec)) L))
    (hProper : IsProperMap (projMap (@genericExists_of_quasiSober T _
      (quasiSober_of_open_spectral_cover U hCov hSpec)) L)) :
    SimplicialMap.IsFullyFaithful
      (sheafPullback (uliftContinuousMap.{u, u + 1} (projMap (@genericExists_of_quasiSober T _
        (quasiSober_of_open_spectral_cover U hCov hSpec)) L))) :=
  (isToposCellLikeMap_tautLocallySpectralValuative U hCov hSpec L hT2 hLC hProper).2

end LocallySpectral

/-! #### Unconditional dimension-free spectral valuative cell-likeness -/

section DimensionFreeSpectralValuative

variable {T : Type u} [TopologicalSpace T] [SpectralSpace T] (L : GenerizationsChain T)

/-- **Unconditional dimension-free full faithfulness for every spectral valuative space.**
Drops the `HasCoveringDimLE` hypothesis from `SpectralValuativeCellLike`. -/
theorem isFullyFaithful_sheafPullback_spectralValuativeQuotient :
    SimplicialMap.IsFullyFaithful
      (sheafPullback
        (uliftContinuousMap.{u, u + 1} (projMap (genericExists_of_quasiSober (X := T)) L))) := by
  have hCT := spectral_quotient_compact_t2 (X := T) L
  have : CompactSpace (Space (genericExists_of_quasiSober (X := T)) L) := hCT.1
  have : T2Space (Space (genericExists_of_quasiSober (X := T)) L) := hCT.2
  let H := genericExists_of_quasiSober (X := T)
  exact isFullyFaithful_sheafPullback_ulift_of_isProperMap (projMap H L)
    (projMap H L).continuous.isProperMap
    (genericOf H L) (fun x ↦ fiber_generic H L _ x rfl) (proj_genericOf H L)

/-- **Unconditional dimension-free cell-like quotient theorem for every spectral valuative space
(HTT Remark 7.3.6.13, partial).** Every spectral space `T : Type u` whose generizations form a
chain induces a cell-like geometric morphism `p_* : Shv(ULift T) ⟶ Shv(ULift [T])`
(`IsToposCellLike IsProperGeometricMorphism`), with no covering-dimension hypothesis on `[T]` and
no hypercompleteness hypothesis on `Shv(T)`. -/
theorem isToposCellLike_spectralValuativeQuotient :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism
        (uliftContinuousMap.{u, u + 1} (projMap (genericExists_of_quasiSober (X := T)) L))) :=
  ⟨isProperGeometricMorphism_spectralValuativeQuotient L,
    isFullyFaithful_sheafPullback_spectralValuativeQuotient L⟩

/-- **Dimension-free separating surjective Hausdorff target corollary.**
Drops `HasCoveringDimLE` from `SpectralValuativeCellLike.isToposCellLike_of_separating_surjective_t2`. -/
theorem isToposCellLike_of_separating_surjective_t2_dimensionFree
    {B : Type u} [TopologicalSpace B] [T2Space B] (q : C(T, B))
    (hsurj : Function.Surjective q)
    (hsep : ∀ a b : T, q a = q b →
      proj (genericExists_of_quasiSober (X := T)) L a =
        proj (genericExists_of_quasiSober (X := T)) L b) :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} q)) := by
  let H := genericExists_of_quasiSober (X := T)
  let e : Space H L ≃ₜ B := homeomorphOfSeparatingSurjective H L q hsurj hsep
  have : CompactSpace B := e.compactSpace
  have hProper : IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} q)) :=
    isProperGeometricMorphism_of_coherent_to_locallyCompact_t2 q
  let η : B → T := fun b ↦ genericOf H L (e.symm b)
  have hη : ∀ b : B, q (η b) = b := fun b ↦ by
    change q (genericOf H L (e.symm b)) = b
    rw [← homeomorphOfSeparatingSurjective_proj H L q hsurj hsep (genericOf H L (e.symm b)),
      proj_genericOf H L (e.symm b)]
    exact e.apply_symm_apply b
  have hg : ∀ x : T, η (q x) ⤳ x := fun x ↦ by
    change genericOf H L (e.symm (q x)) ⤳ x
    have hq : e.symm (q x) = proj H L x := by
      rw [← homeomorphOfSeparatingSurjective_proj H L q hsurj hsep x]
      exact e.symm_apply_apply _
    rw [hq]
    exact fiber_generic H L _ x rfl
  exact ⟨hProper, isFullyFaithful_sheafPullback_ulift_of_isProperMap q q.continuous.isProperMap
    η hg hη⟩

end DimensionFreeSpectralValuative

end ULiftAndValuativeCorollaries

end

end HigherToposTheory.TautSpectralValuativeFullFaithfulness
