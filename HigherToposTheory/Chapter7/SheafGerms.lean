module

public import HigherToposTheory.Chapter7.SheafStalks

import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter5.StrictArrowDiagrams
import HigherToposTheory.Chapter7.RelativeLocalFillers
import all HigherToposTheory.Chapter7.SheafStalks

/-!
# Germs of sheaves along a subset

Let `Y` be a subset of a topological space `X`. The *germ* of a sheaf of spaces `F` along `Y` is the
colimit `colim_{Y ⊆ U} F(U)` in the `∞`-category `spaces`, over the open neighbourhoods `U` of `Y`
ordered by reverse inclusion. This generalizes the stalks of `SheafStalks` (the case `Y = {x}`).

[HTT Corollary 7.1.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=726) says that for a
closed subset `Y` of a paracompact space `X` with inclusion `i`, the restriction morphism
`F ⟶ i_* i^* F` is an equivalence on germs along `Y`. On the open neighbourhoods `U` of `Y` the
sheaf `i_* i^* F` takes the constant value `(i^* F)(Y)`, so its germ along `Y` is `(i^* F)(Y)` and
the map of germs is the printed map `α_F : colim_{Y ⊆ U} F(U) ⟶ (i^* F)(Y)`.

## Main definitions and results

- `openNbhdsNerve Y`: the inclusion of the open neighbourhoods of `Y` into all open subsets.
- `IsGermTransformation f Y Q`: `Q` is a transformation of colimit cones over the open
  neighbourhoods of `Y` which is given by `f : F ⟶ G` on the diagrams.
- `IsGermEquivalence f Y`: `f` induces an equivalence `colim_{Y ⊆ U} F(U) ⟶ colim_{Y ⊆ U} G(U)`.
- `exists_isGermTransformation`, `IsGermTransformation.isGermEquivalence_iff`: germ transformations
  exist, and any one of them decides whether `f` is an equivalence on germs.
- `isGermEquivalence_of_forall_exists`, `isGermEquivalence_of_isIso`: if `F(W) ⟶ G(W)` is an
  equivalence for arbitrarily small open neighbourhoods `W` of `Y`, then `f` is an equivalence on
  germs along `Y`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

section Definition

variable {X : Type v} [TopologicalSpace X] {C : SSet.{v}}
  {F G : (sheavesOfSpace X C : SSet.{v}) _⦋0⦌}

/-- The inclusion of the open neighbourhoods of a subset `Y` into all open subsets, as a functor
of opposite categories. -/
@[expose] def openNbhdsInclusion (Y : Set X) : {V : Opens X // Y ⊆ V}ᵒᵖ ⥤ (Opens X)ᵒᵖ :=
  (Subtype.mono_coe (fun V : Opens X ↦ Y ⊆ V)).functor.op

/-- The open neighbourhoods of a subset, ordered by reverse inclusion, are filtered. -/
instance isFiltered_openNbhds (Y : Set X) : CategoryTheory.IsFiltered {V : Opens X // Y ⊆ V}ᵒᵖ := by
  have : Nonempty {V : Opens X // Y ⊆ V} := ⟨⟨⊤, fun _ _ ↦ trivial⟩⟩
  have : IsCodirectedOrder {V : Opens X // Y ⊆ V} :=
    ⟨fun V W ↦ ⟨⟨V.1 ⊓ W.1, fun _ hy ↦ ⟨V.2 hy, W.2 hy⟩⟩, inf_le_left (b := W.1),
      inf_le_right (a := V.1)⟩⟩
  have := isCofiltered_of_directed_ge_nonempty {V : Opens X // Y ⊆ V}
  infer_instance

/-- The inclusion of the open neighbourhoods of a subset `Y` into the open subsets of `X`, on
nerves. -/
@[expose] def openNbhdsNerve (Y : Set X) : nerve {V : Opens X // Y ⊆ V}ᵒᵖ ⟶ nerve (Opens X)ᵒᵖ :=
  nerveMap (openNbhdsInclusion Y)

/-- Let `f : F ⟶ G` be a morphism of sheaves and `Y` a subset. This says that `Q` is a
transformation from a colimit cone of `V ↦ F(V)` to a colimit cone of `V ↦ G(V)`, for the open
neighbourhoods `V` of `Y` ordered by reverse inclusion, which is given by `f` on these diagrams. The
edge of `Q` at the cone point is the map `colim_{Y ⊆ V} F(V) ⟶ colim_{Y ⊆ V} G(V)` of germs. -/
structure IsGermTransformation (f : Edge F G) (Y : Set X)
    (Q : simplicialRightCone (nerve {V : Opens X // Y ⊆ V}ᵒᵖ) ⊗ (Δ[1] : SSet.{v}) ⟶ C) :
    Prop where
  /-- On the open neighbourhoods of `Y` the transformation is given by `f`. -/
  base : simplicialRightConeDiagram.app (nerve {V : Opens X // Y ⊆ V}ᵒᵖ) ▷ Δ[1] ≫ Q =
    openNbhdsNerve Y ▷ Δ[1] ≫ sheafTransformation f
  /-- The source of the transformation is a colimit cone. -/
  isColimitDiagram_zero : IsColimitDiagram (ι₀ ≫ Q)
  /-- The target of the transformation is a colimit cone. -/
  isColimitDiagram_one : IsColimitDiagram (ι₁ ≫ Q)

/-- The morphism `f : F ⟶ G` is an equivalence on germs along `Y`: the map
`colim_{Y ⊆ V} F(V) ⟶ colim_{Y ⊆ V} G(V)` induced by `f` is an equivalence. The condition is on all
choices of the colimits and of the induced map. For sheaves of spaces they exist
(`exists_isGermTransformation`) and one choice decides
(`IsGermTransformation.isGermEquivalence_iff`). -/
@[expose] def IsGermEquivalence (f : Edge F G) (Y : Set X) : Prop :=
  ∀ Q, IsGermTransformation f Y Q →
    IsEquivalenceEdge (transformationEdge Q (simplicialRightConeVertex _))

/-- The source of a germ transformation is a cone on `V ↦ F(V)`. -/
theorem IsGermTransformation.base_zero {f : Edge F G} {Y : Set X} {Q}
    (hQ : IsGermTransformation f Y Q) :
    simplicialRightConeDiagram.app _ ≫ ι₀ ≫ Q = openNbhdsNerve Y ≫ sheafDiagram F := by
  rw [← ι₀_sheafTransformation f]
  exact congrArg (ι₀ ≫ ·) hQ.base

/-- The target of a germ transformation is a cone on `V ↦ G(V)`. -/
theorem IsGermTransformation.base_one {f : Edge F G} {Y : Set X} {Q}
    (hQ : IsGermTransformation f Y Q) :
    simplicialRightConeDiagram.app _ ≫ ι₁ ≫ Q = openNbhdsNerve Y ≫ sheafDiagram G := by
  rw [← ι₁_sheafTransformation f]
  exact congrArg (ι₁ ≫ ·) hQ.base

end Definition

variable {X : Type u} [TopologicalSpace X]
  {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}

/-- The open neighbourhoods of a subset of the universe lift of `X`. -/
private def nbhdsOrderIso (Y : Set (ULift.{u + 1} X)) :
    {V : Opens (ULift.{u + 1} X) // Y ⊆ V} ≃o {V : Opens X // ULift.up ⁻¹' Y ⊆ V} where
  toFun V := ⟨(Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V.1, fun _ hx ↦ V.2 hx⟩
  invFun V := ⟨(Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.symm V.1, fun y hy ↦
    V.2 (show ULift.up y.down ∈ Y from hy)⟩
  left_inv V :=
    Subtype.ext ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.symm_apply_apply V.1)
  right_inv V :=
    Subtype.ext ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.apply_symm_apply V.1)
  map_rel_iff' := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.le_iff_le

/-- The poset of open neighbourhoods of a subset is small, although it lives in the next
universe. -/
private theorem small_nbhds (Y : Set (ULift.{u + 1} X)) :
    FunctorToTypes.Small.{u} (nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ) := fun n ↦
  have : Small.{u}
      ((SSet.uliftFunctor.{u + 1, u}.obj (nerve {V : Opens X // ULift.up ⁻¹' Y ⊆ V}ᵒᵖ)).obj n) :=
    inferInstanceAs (Small.{u} (ULift.{u + 1} _))
  small_of_injective (((nerveOpLiftIso (nbhdsOrderIso Y)).app n).toEquiv.injective)

section Strict

variable (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex)

/-- The transformation of colimit cones over the open neighbourhoods of `Y` given by the colimits of
`K(-, 0)` and `K(-, 1)` in simplicial sets. -/
private def strictGermCone (Y : Set (ULift.{u + 1} X)) :
    simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ) ⊗
      (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  simplicialRightConeFunctor.map (nerveOpLiftIso (nbhdsOrderIso Y)).hom ▷ Δ[1] ≫
    strictKanArrowCone ((openNbhdsInclusion (ULift.up ⁻¹' Y)).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K)
      fun _ ↦ hK _

private theorem strictGermCone_base (Y : Set (ULift.{u + 1} X)) :
    simplicialRightConeDiagram.app (nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ) ▷ Δ[1] ≫
      strictGermCone K hK Y = openNbhdsNerve Y ▷ Δ[1] ≫ strictTransformation K hK := by
  rw [strictGermCone, ← Category.assoc, ← comp_whiskerRight,
    ← simplicialRightConeDiagram.naturality, comp_whiskerRight, Category.assoc,
    strictKanArrowCone_base, ← strictKanArrowDiagram_restrict, strictTransformation,
    ← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight]
  rfl

private theorem isColimitDiagram_ι₀_strictGermCone (Y : Set (ULift.{u + 1} X)) :
    IsColimitDiagram (ι₀ ≫ strictGermCone K hK Y) := by
  have h := ((isCofinal_of_isIso (nerveOpLiftIso (nbhdsOrderIso Y)).hom).isColimitDiagram_reindex_iff
    _).2 (isColimitDiagram_ι₀_strictKanArrowCone
      ((openNbhdsInclusion (ULift.up ⁻¹' Y)).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K) fun _ ↦ hK _)
  exact h

private theorem isColimitDiagram_ι₁_strictGermCone (Y : Set (ULift.{u + 1} X)) :
    IsColimitDiagram (ι₁ ≫ strictGermCone K hK Y) := by
  have h := ((isCofinal_of_isIso (nerveOpLiftIso (nbhdsOrderIso Y)).hom).isColimitDiagram_reindex_iff
    _).2 (isColimitDiagram_ι₁_strictKanArrowCone
      ((openNbhdsInclusion (ULift.up ⁻¹' Y)).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K) fun _ ↦ hK _)
  exact h

private theorem isEquivalenceEdge_strictGermCone_iff (Y : Set (ULift.{u + 1} X)) :
    IsEquivalenceEdge (transformationEdge (strictGermCone K hK Y) (simplicialRightConeVertex _)) ↔
      simplicialGeometricWeakEquivalences (colimMap (Functor.whiskerLeft
        (openNbhdsInclusion (ULift.up ⁻¹' Y)) (prodIntervalTransformation K))) := by
  let K' := (openNbhdsInclusion (ULift.up ⁻¹' Y)).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K
  have h : transformationEdge (strictGermCone K hK Y) (simplicialRightConeVertex _) =
      lift (SSet.const (simplicialRightConeVertex _)) (𝟙 _) ≫
        strictKanArrowCone K' fun _ ↦ hK _ := by
    rw [transformationEdge, strictGermCone, ← Category.assoc, lift_whiskerRight, SSet.const_comp,
      simplicialRightConeVertex_map]
  rw [h, lift_apex_strictKanArrowCone]
  exact isEquivalenceEdge_spacesEdgeOfHom_iff _

end Strict

/-- **Maps of germs exist.** For a morphism `f` of sheaves of spaces and a subset `Y` there is a
transformation of colimit cones as in `IsGermTransformation`. -/
theorem exists_isGermTransformation (f : Edge F G) (Y : Set (ULift.{u + 1} X)) :
    ∃ Q, IsGermTransformation f Y Q := by
  obtain ⟨K, hK, h⟩ := exists_strictTransformation_areHomotopic f
  have h' := (h.symm.comp_left (openNbhdsNerve Y ▷ (Δ[1] : SSet.{u + 1})))
  rw [← strictGermCone_base] at h'
  have := mono_whiskerRight_rightConeDiagram (nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ)
  obtain ⟨Q, hQ, hQ'⟩ := exists_homotopic_extension _ _ h'
  exact ⟨Q, hQ, (isColimitDiagram_iff_of_areHomotopic (hQ'.comp_left _)).1
    (isColimitDiagram_ι₀_strictGermCone K hK Y),
      (isColimitDiagram_iff_of_areHomotopic (hQ'.comp_left _)).1
        (isColimitDiagram_ι₁_strictGermCone K hK Y)⟩

/-- Whether `f` is an equivalence on germs along `Y` can be decided on one choice of the germs and
of the induced map. -/
theorem IsGermTransformation.isGermEquivalence_iff {f : Edge F G} {Y : Set (ULift.{u + 1} X)} {Q}
    (hQ : IsGermTransformation f Y Q) : IsGermEquivalence f Y ↔
      IsEquivalenceEdge (transformationEdge Q (simplicialRightConeVertex _)) := by
  have := small_nbhds Y
  exact ⟨fun h ↦ h Q hQ, fun h Q' hQ' ↦
    (isEquivalenceEdge_transformationEdge_iff_of_isColimitDiagram
      (hQ.base.trans hQ'.base.symm ▸ AreHomotopic.refl _) hQ.2 hQ.3 hQ'.2 hQ'.3).1 h⟩

/-- Equivalences on germs in a strict model. -/
private theorem isGermEquivalence_iff_strict
    (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex)
    {f : Edge F G} (h : AreHomotopic (sheafTransformation f) (strictTransformation K hK))
    (Y : Set (ULift.{u + 1} X)) :
    IsGermEquivalence f Y ↔ simplicialGeometricWeakEquivalences (colimMap
      (Functor.whiskerLeft (openNbhdsInclusion (ULift.up ⁻¹' Y)) (prodIntervalTransformation K))) := by
  have := small_nbhds Y
  obtain ⟨Q, hQ⟩ := exists_isGermTransformation f Y
  refine (hQ.isGermEquivalence_iff.trans ?_).trans (isEquivalenceEdge_strictGermCone_iff K hK Y)
  refine isEquivalenceEdge_transformationEdge_iff_of_isColimitDiagram ?_ hQ.2 hQ.3
    (isColimitDiagram_ι₀_strictGermCone K hK Y) (isColimitDiagram_ι₁_strictGermCone K hK Y)
  rw [hQ.base, strictGermCone_base]
  exact h.comp_left _

/-- **Germs are local.** If `F(W) ⟶ G(W)` is an equivalence for arbitrarily small open
neighbourhoods `W` of `Y`, then `f` is an equivalence on germs along `Y`. -/
theorem isGermEquivalence_of_forall_exists {f : Edge F G} {Y : Set (ULift.{u + 1} X)}
    (hf : ∀ V : Opens (ULift.{u + 1} X), Y ⊆ V →
      ∃ W ≤ V, Y ⊆ W ∧ IsIso (homMk (sheafValueMap f W))) : IsGermEquivalence f Y := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  obtain ⟨K, hK, h⟩ := exists_strictTransformation_areHomotopic f
  refine (isGermEquivalence_iff_strict K hK h Y).2
    (weakEquivalence_colimMap_of_cofinal _ fun V ↦ ?_)
  obtain ⟨W, hW, hYW, hfW⟩ := hf (φ.symm V.unop.1) fun y hy ↦
    V.unop.2 (show ULift.up y.down ∈ Y from hy)
  let W' : {V : Opens X // ULift.up ⁻¹' Y ⊆ V} := ⟨φ W, fun _ hx ↦ hYW hx⟩
  exact ⟨op W', (homOfLE (φ.le_symm_apply.1 hW) : W' ⟶ V.unop).op,
    (isIso_homMk_sheafValueMap_iff_strict K hK h W).1 hfW⟩

/-- An equivalence of sheaves is an equivalence on germs along every subset. No condition on `X`
is needed. -/
theorem isGermEquivalence_of_isIso {f : Edge F G} (hf : IsIso (homMk f))
    (Y : Set (ULift.{u + 1} X)) : IsGermEquivalence f Y :=
  isGermEquivalence_of_forall_exists fun V hY ↦
    ⟨V, le_rfl, hY, isIso_homMk_iff_forall_isIso_sheafValueMap.1 hf V⟩

/-- An open subset `Y` is its own smallest open neighbourhood, so `f` is an equivalence on germs
along `Y` as soon as `F(Y) ⟶ G(Y)` is an equivalence. -/
theorem isGermEquivalence_of_isOpen {f : Edge F G} {Y : Opens (ULift.{u + 1} X)}
    (hf : IsIso (homMk (sheafValueMap f Y))) : IsGermEquivalence f (Y : Set (ULift.{u + 1} X)) :=
  isGermEquivalence_of_forall_exists fun _ hY ↦ ⟨Y, hY, le_rfl, hf⟩

end

end HigherToposTheory
