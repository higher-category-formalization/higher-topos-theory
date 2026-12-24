module

public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter7.ClosedBaseChange
public import HigherToposTheory.Chapter7.CoveringDimension
public import HigherToposTheory.Chapter7.InverseImageSheaves
public import HigherToposTheory.Chapter7.ProperDirectImage
public import HigherToposTheory.Chapter7.SheafStalks

import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.LeftAdjointSpaces
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.ClosedSubspaceSheaves
import HigherToposTheory.Chapter7.DirectImageStalks
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.StalkwiseEquivalences
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Proper maps with fibres of trivial shape

Let `p : X ⟶ Y` be a proper map of locally compact Hausdorff spaces. We compare full faithfulness of
the inverse image `p^* : Shv(Y) ⟶ Shv(X)` of sheaves of spaces with the shape of the fibres of `p`.
This is a form for topological spaces of [HTT Corollary
7.3.6.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=800) on cell-like maps.

* `HasTrivialSheafShape X`: the constant sheaf functor `𝒮 ⟶ Shv(X)` is fully faithful. Equivalent
  forms are `hasTrivialSheafShape_iff_isIso_unit` (`K ⟶ Γ(X, K)` is an equivalence for every space
  `K`) and `hasTrivialSheafShape_iff_areHomotopic`.
* `hasTrivialSheafShape_preimage_of_isFullyFaithful`: if `p^*` is fully faithful, then the fibres
  have trivial shape. No condition on the dimension of `Y` is needed.
* `isFullyFaithful_sheafPullback_iff_forall_hasTrivialSheafShape`: if `Y` is moreover paracompact of
  finite covering dimension, then the converse holds as well. The converse only uses that `Shv(Y)`
  is hypercomplete, see `isFullyFaithful_sheafPullback_of_hasTrivialSheafShape_fibre`.
* `isFullyFaithful_sheafPullback_fst`: the case of a projection `Y × K ⟶ Y`.
* `isIso_map_sheafPullback_iff_isStalkEquivalence`: the inverse image to a point is the stalk.
* `surjective_of_isFullyFaithful_sheafPullback`: if `p^*` is fully faithful, then `p` is surjective.
* `isIso_unit_map_sheafEvaluation`: if `p^*` is fully faithful, then `Γ(V, F) ⟶ Γ(p⁻¹ V, p^* F)` is
  an equivalence (Vietoris–Begle).
* `isIso_shapeMap_of_isFullyFaithful`: in this case the map `Γ(Y, K) ⟶ Γ(X, K)` is an equivalence
  for every space `K`, so `p` induces an equivalence of shapes. In particular the two shapes are
  homotopic functors (`areHomotopic_shape_of_isFullyFaithful`).

## Proof

By proper base change, the stalk at `y` of the unit `F ⟶ p_* p^* F` is the unit `K ⟶ Γ(X_y, K)` for
the stalk `K` of `F` at `y` (`isIso_map_unit_app_iff_of_isIso_pushPullTransform`). If `p^*` is fully
faithful, we take for `F` the skyscraper sheaf at `y` with value `K`. Conversely, equivalences of
sheaves on `Y` are detected on stalks if `Shv(Y)` is hypercomplete.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace Topology
open HigherToposTheory.CompactOrOpen (sheavesToKSheaves)
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.KSheafLocality
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

namespace HigherToposTheory

noncomputable section

/-! ### Units and left adjointable squares of categories -/

section Categories

variable {C' : Type u₁} [Category.{v₁} C'] {D' : Type u₂} [Category.{v₂} D']
  {C : Type u₃} [Category.{v₃} C] {D : Type u₄} [Category.{v₄} D]

/-- **Base change for units.** Consider a square of categories
```
C' --q'_*--> D'
|             |
p'_*          p_*
v             v
C  --q_*---> D
```
which commutes up to an isomorphism `η`, and suppose that all four functors have left adjoints. If
the push-pull transformation `q^* p_* ⟶ p'_* q'^*` is an isomorphism, then `q^*` sends the unit
`F ⟶ p_* p^* F` to an isomorphism if and only if the unit `K ⟶ p'_* p'^* K` is an isomorphism for
`K = q^* F`. -/
theorem isIso_map_unit_app_iff_of_isIso_pushPullTransform {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D}
    {q : C ⥤ D} {qL : D ⥤ C} {q'L : D' ⥤ C'} {pL : D ⥤ D'} {p'L : C ⥤ C'} (adjq : qL ⊣ q)
    (adjq' : q'L ⊣ q') (adjp : pL ⊣ p) (adjp' : p'L ⊣ p') (η : q' ⋙ p ≅ p' ⋙ q)
    [IsIso (pushPullTransform adjq adjq' η.hom)] (F : D) :
    IsIso (qL.map (adjp.unit.app F)) ↔ IsIso (adjp'.unit.app (qL.obj F)) := by
  let θ : pL ⋙ q'L ≅ qL ⋙ p'L :=
    ((adjp.comp adjq').ofNatIsoRight η).leftAdjointUniq (adjq.comp adjp')
  have key : qL.map (adjp.unit.app F) ≫ (pushPullTransform adjq adjq' η.hom).app (pL.obj F) ≫
      p'.map (θ.hom.app F) = adjp'.unit.app (qL.obj F) := by
    apply (adjq.homEquiv _ _).injective
    have h₁ := adj_homEquiv_pushPullTransform adjq adjq' η.hom (pL.obj F)
    have h₂ : ((adjp.comp adjq').ofNatIsoRight η).unit.app F ≫
        (p' ⋙ q).map (θ.hom.app F) = (adjq.comp adjp').unit.app F :=
      Adjunction.unit_leftAdjointUniq_hom_app _ _ F
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    refine (congrArg (fun t ↦ adjp.unit.app F ≫ t ≫ q.map (p'.map (θ.hom.app F))) h₁).trans
      (Eq.trans ?_ (adjq.homEquiv_unit (X := F) (f := adjp'.unit.app (qL.obj F))).symm)
    simpa using h₂
  rw [← key]
  exact (isIso_comp_right_iff _ _).symm

end Categories

/-! ### Trivial shape -/

section TrivialShape

variable (X : Type (u + 1)) [TopologicalSpace X]

/-- **Trivial shape.** The ∞-topos `Shv(X)` has trivial shape if the global sections
`Γ : Shv(X) ⟶ 𝒮` have a left exact and fully faithful left adjoint, the constant sheaf functor.
Equivalently, `K ⟶ Γ(X, K)` is an equivalence for every constant sheaf `K`, see
`hasTrivialSheafShape_iff_isIso_unit`. For sheaves of spaces on a topological space this is the form
of the condition in [HTT Remark
7.1.6.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733). HTT Definition 7.1.6.11 asks
that the shape `K ↦ Γ(X, K)` is equivalent to the identity functor of `𝒮`. The two conditions are
equivalent by `hasTrivialSheafShape_iff_areHomotopic`. -/
@[expose] def HasTrivialSheafShape : Prop :=
  ∃ c : spaces.{u} ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}),
    IsQuasicategoryLeftAdjoint c (sheafGlobalSections X spaces.{u}) ∧ IsLeftExact c ∧
      SimplicialMap.IsFullyFaithful c

/-- A left adjoint is fully faithful if some left adjoint of the same functor is. -/
theorem isFullyFaithful_of_common_rightAdjoint {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f f' : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g)
    (h' : IsQuasicategoryLeftAdjoint f' g) (hf : SimplicialMap.IsFullyFaithful f) :
    SimplicialMap.IsFullyFaithful f' := by
  obtain ⟨adj⟩ := h.nonempty_adjunction
  obtain ⟨adj'⟩ := h'.nonempty_adjunction
  obtain ⟨ff⟩ := hf.ordinary
  exact h'.isFullyFaithful_iff_nonempty_fullyFaithful.2 ⟨ff.ofIso (adj.leftAdjointUniq adj')⟩

variable [Small.{u} X]

/-- `Shv(X)` has trivial shape if and only if the constant sheaf functor is fully faithful. -/
theorem hasTrivialSheafShape_iff_isFullyFaithful :
    HasTrivialSheafShape X ↔ SimplicialMap.IsFullyFaithful (constantSheafFunctor X) :=
  ⟨fun ⟨_, hc, _, hff⟩ ↦
      isFullyFaithful_of_common_rightAdjoint hc (constantSheafFunctor_isLeftAdjoint X) hff,
    fun h ↦ ⟨_, constantSheafFunctor_isLeftAdjoint X, isLeftExact_constantSheafFunctor X, h⟩⟩

variable {X} in
/-- **Trivial shape and global sections of constant sheaves.** `Shv(X)` has trivial shape if and
only if `K ⟶ Γ(X, K)` is an equivalence for every space `K`, where `K` also denotes the constant
sheaf and the map is the unit of the adjunction. -/
theorem hasTrivialSheafShape_iff_isIso_unit
    (η : AdjunctionUnitTransformation (constantSheafFunctor X) (sheafGlobalSections X spaces.{u}))
    (hη : η.IsUnit) :
    HasTrivialSheafShape X ↔ ∀ K : spaces.{u} _⦋0⦌, IsIso (homMk (η.component K)) :=
  (hasTrivialSheafShape_iff_isFullyFaithful X).trans (η.isFullyFaithful_iff_isIso_component hη)

/-- Let `e` be an equivalence of ∞-categories and let `f` and `f'` be left adjoint to `g` and to
`g ≫ e`. Then `f` is fully faithful if and only if `f'` is. -/
theorem isFullyFaithful_iff_of_rightAdjoint_comp {C C₁ D : SSet.{u}} [C.Quasicategory]
    [C₁.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C} {e : C ⟶ C₁} {f' : C₁ ⟶ D}
    (he : SimplicialMap.IsCategoricalEquivalence e) (h : IsQuasicategoryLeftAdjoint f g)
    (h' : IsQuasicategoryLeftAdjoint f' (g ≫ e)) :
    SimplicialMap.IsFullyFaithful f ↔ SimplicialMap.IsFullyFaithful f' := by
  obtain ⟨t, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1 he.categoricalEquivalences
  have h₁ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁
  have h₂ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂
  have ht : SimplicialMap.IsCategoricalEquivalence t :=
    .of_categoricalEquivalences _ ((categoricalEquivalences_iff_exists_inverse _).2
      ⟨_, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩)
  have heff := ((SimplicialMap.isGeometricEquivalence_iff e).1 he).1
  have htff := ((SimplicialMap.isGeometricEquivalence_iff t).1 ht).1
  have hte := isQuasicategoryLeftAdjoint_comp _ _ _ _
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁) h
  have het := (isQuasicategoryLeftAdjoint_comp _ _ _ _
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂) h').of_areHomotopic_right (g' := g) (by
      have := h₁.comp_left g
      rwa [Category.comp_id, ← Category.assoc] at this)
  exact ⟨fun hf ↦ isFullyFaithful_of_common_rightAdjoint hte h' (htff.comp hf),
    fun hf ↦ isFullyFaithful_of_common_rightAdjoint het h (heff.comp hf)⟩

/-- `Shv(X)` has trivial shape if and only if its shape `K ↦ Γ(X, K)` is homotopic to the identity
functor of `𝒮`, as in [HTT Definition
7.1.6.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733). -/
theorem hasTrivialSheafShape_iff_areHomotopic :
    HasTrivialSheafShape X ↔
      AreHomotopic (constantSheafFunctor X ≫ sheafGlobalSections X spaces.{u}) (𝟙 _) :=
  (hasTrivialSheafShape_iff_isFullyFaithful X).trans
    (constantSheafFunctor_isLeftAdjoint X).isFullyFaithful_iff_areHomotopic_id

variable {X} in
omit [Small.{u} X] in
private theorem isFinal_globalSections_of_isEmpty [IsEmpty X]
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsFinal spaces.{u} ((sheafGlobalSections X spaces.{u}).app (op ⦋0⦌) F) := by
  have h : (sheafGlobalSections X spaces.{u}).app (op ⦋0⦌) F = sheafValue F ⊤ := by
    refine Eq.trans ?_ (evalAtVertex_functionSpaceVertexEquiv (sheafDiagram F) (posetOpVertex ⊤))
    rw [sheafDiagram, Equiv.apply_symm_apply]
    rfl
  have h' : (⊤ : Opens X) = ⊥ := Opens.ext (Set.eq_empty_of_isEmpty _)
  rw [h, h']
  exact (isSheaf_sheafDiagram F).isFinal_bot

variable {X} in
/-- A space of trivial shape is nonempty. -/
theorem HasTrivialSheafShape.nonempty (h : HasTrivialSheafShape X) : Nonempty X := by
  by_contra hX
  rw [not_nonempty_iff] at hX
  obtain ⟨e⟩ := ((hasTrivialSheafShape_iff_areHomotopic X).1 h).nonempty_mapHomotopyCategory_iso
  let K : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan PEmpty.{u + 1})
  let K' := (constantSheafFunctor X ≫ sheafGlobalSections X spaces.{u}).app (op ⦋0⦌) K
  let a : HomotopyCategory.mk K' ⟶ HomotopyCategory.mk K :=
    e.hom.app (HomotopyCategory.mk K) ≫
      eqToHom (congrArg (fun G ↦ G.toFunctor.obj (HomotopyCategory.mk K)) (hoFunctor.map_id _))
  obtain ⟨f, -⟩ := exists_edge_of_homotopyCategory_hom a
  have f : Edge K' K := f
  obtain ⟨g⟩ := (nonempty_edge_onePointSpace_iff K').2
    (nonempty_vertex_of_isFinal_spaces (isFinal_globalSections_of_isEmpty _))
  obtain ⟨k⟩ := (nonempty_edge_onePointSpace_iff K).1 ⟨g.comp f⟩
  exact k.elim

variable {X} in
/-- `Shv(X)` has trivial shape if and only if the inverse image functor `q^* : Shv(∗) ⟶ Shv(X)` is
fully faithful, for the map `q` from `X` to a space `∗` with one point. -/
theorem hasTrivialSheafShape_iff_isFullyFaithful_sheafPullback {T : Type (u + 1)}
    [TopologicalSpace T] [Small.{u} T] [Subsingleton T] [Nonempty T] (q : C(X, T)) :
    HasTrivialSheafShape X ↔ SimplicialMap.IsFullyFaithful (sheafPullback q) := by
  rw [hasTrivialSheafShape_iff_isFullyFaithful]
  refine (isFullyFaithful_iff_of_rightAdjoint_comp
    isCategoricalEquivalence_sheafGlobalSections (sheafPullback_isLeftAdjoint q) ?_).symm
  rw [sheafDirectImage_sheafGlobalSections]
  exact constantSheafFunctor_isLeftAdjoint X

end TrivialShape

/-! ### Consequences of full faithfulness -/

section Consequences

variable {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y] [Small.{u} X] [Small.{u} Y]
  {p : C(X, Y)}

/-- The sections of `p_* p^* F` over `V` are the sections of `p^* F` over the preimage of `V`. -/
theorem sheafPullback_sheafDirectImage_sheafEvaluation (V : Opens Y) :
    (sheafPullback p ≫ sheafDirectImage p spaces.{u}) ≫ sheafEvaluation spaces.{u} V =
      sheafPullback p ≫ sheafEvaluation spaces.{u} (preimageOpens p V) := by
  rw [Category.assoc, sheafDirectImage_sheafEvaluation]

/-- **The Vietoris–Begle theorem for sheaves of spaces.** Suppose that `p^* : Shv(Y) ⟶ Shv(X)` is
fully faithful. Then for every sheaf `F` on `Y` and every open subset `V` of `Y` the map
`Γ(V, F) ⟶ Γ(p⁻¹ V, p^* F)` induced by the unit `η` is an equivalence. For its target see
`sheafPullback_sheafDirectImage_sheafEvaluation`. -/
theorem isIso_unit_map_sheafEvaluation (h : SimplicialMap.IsFullyFaithful (sheafPullback p))
    (η : AdjunctionUnitTransformation (sheafPullback p) (sheafDirectImage p spaces.{u}))
    (hη : η.IsUnit) (F : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) (V : Opens Y) :
    IsIso (homMk ((η.component F).map (sheafEvaluation spaces.{u} V))) := by
  have := (η.isFullyFaithful_iff_isIso_component hη).1 h F
  exact inferInstanceAs (IsIso
    ((mapHomotopyCategory (sheafEvaluation spaces.{u} V)).map (homMk (η.component F))))

/-- **Sections of inverse images.** If `p^*` is fully faithful, then the functors
`F ↦ Γ(p⁻¹ V, p^* F)` and `F ↦ Γ(V, F)` are homotopic. -/
theorem areHomotopic_sheafPullback_sheafEvaluation
    (h : SimplicialMap.IsFullyFaithful (sheafPullback p)) (V : Opens Y) :
    AreHomotopic (sheafPullback p ≫ sheafEvaluation spaces.{u} (preimageOpens p V))
      (sheafEvaluation spaces.{u} V) := by
  have := ((sheafPullback_isLeftAdjoint p).areHomotopic_id_of_isFullyFaithful h).comp_right
    (sheafEvaluation spaces.{u} V)
  rwa [sheafPullback_sheafDirectImage_sheafEvaluation, Category.id_comp] at this

/-- The inverse image of a constant sheaf is constant. -/
theorem areHomotopic_constantSheafFunctor_sheafPullback (p : C(X, Y)) :
    AreHomotopic (constantSheafFunctor Y ≫ sheafPullback p) (constantSheafFunctor X) := by
  have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ (constantSheafFunctor_isLeftAdjoint Y)
    (sheafPullback_isLeftAdjoint p)
  rw [sheafDirectImage_sheafGlobalSections] at h
  exact h.areHomotopic_of_commonRightAdjoint (constantSheafFunctor_isLeftAdjoint X)

/-- **The map of shapes.** If `p^* : Shv(Y) ⟶ Shv(X)` is fully faithful, then `p` induces an
equivalence of shapes: for every space `K` the map `Γ(Y, K) ⟶ Γ(Y, p_* p^* K) = Γ(X, p^* K)` on the
global sections of the constant sheaf `K`, induced by the unit `η`, is an equivalence. The sheaf
`p^* K` is the constant sheaf on `X`, see `areHomotopic_constantSheafFunctor_sheafPullback`. This is
the case of topological spaces of [HTT Remark
7.3.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=799). -/
theorem isIso_shapeMap_of_isFullyFaithful (h : SimplicialMap.IsFullyFaithful (sheafPullback p))
    (η : AdjunctionUnitTransformation (sheafPullback p) (sheafDirectImage p spaces.{u}))
    (hη : η.IsUnit) (K : spaces.{u} _⦋0⦌) :
    IsIso (homMk ((η.component ((constantSheafFunctor Y).app (op ⦋0⦌) K)).map
      (sheafGlobalSections Y spaces.{u}))) :=
  isIso_unit_map_sheafEvaluation h η hη _ ⊤

/-- **Invariance of the shape.** If `p^* : Shv(Y) ⟶ Shv(X)` is fully faithful, then `X` and `Y` have
the same shape: the functors `K ↦ Γ(X, K)` and `K ↦ Γ(Y, K)`, with values the global sections of
constant sheaves, are homotopic. That the map induced by `p` is an equivalence is
`isIso_shapeMap_of_isFullyFaithful`. -/
theorem areHomotopic_shape_of_isFullyFaithful
    (h : SimplicialMap.IsFullyFaithful (sheafPullback p)) :
    AreHomotopic (constantSheafFunctor X ≫ sheafGlobalSections X spaces.{u})
      (constantSheafFunctor Y ≫ sheafGlobalSections Y spaces.{u}) := by
  have h₁ := (areHomotopic_constantSheafFunctor_sheafPullback p).comp_right
    (sheafGlobalSections X spaces.{u})
  have h₂ := (areHomotopic_sheafPullback_sheafEvaluation h ⊤).comp_left (constantSheafFunctor Y)
  rw [← Category.assoc] at h₂
  exact h₁.symm.trans h₂

/-- If `p^* : Shv(Y) ⟶ Shv(X)` is fully faithful, then `X` has trivial shape if and only if `Y`
does. -/
theorem hasTrivialSheafShape_iff_of_isFullyFaithful
    (h : SimplicialMap.IsFullyFaithful (sheafPullback p)) :
    HasTrivialSheafShape X ↔ HasTrivialSheafShape Y := by
  rw [hasTrivialSheafShape_iff_areHomotopic, hasTrivialSheafShape_iff_areHomotopic]
  have h' := areHomotopic_shape_of_isFullyFaithful h
  exact ⟨h'.symm.trans, h'.trans⟩

end Consequences

/-! ### The unit on the fibres -/

section Fibre

variable {Y : Type (u + 1)} [TopologicalSpace Y] [Small.{u} Y] [T2Space Y] [LocallyCompactSpace Y]

/-- The inclusion of a point, as a map from the one-point space. -/
private def pointMap (y : Y) : C(PUnit.{u + 2}, Y) := ⟨fun _ ↦ y, continuous_const⟩

omit [Small.{u} Y] [LocallyCompactSpace Y] in
private theorem pointMap_isClosedEmbedding (y : Y) : IsClosedEmbedding (pointMap y) :=
  (pointMap y).continuous.isClosedEmbedding fun _ _ _ ↦ rfl

/-- The restriction to a point `y`, with values in sheaves on a point. -/
private abbrev restrictPoint (y : Y) : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) ⟶
    (sheavesOfSpace PUnit.{u + 2} spaces.{u} : SSet.{u + 1}) :=
  sheafInverseImage.{u + 1, u} hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
    (pointMap_isClosedEmbedding y).injective

/-- Let `i` be the inclusion of a point `y`. The restriction of `f` along `i` is an equivalence
if and only if `f` is an equivalence on stalks at `y`. -/
private theorem isIso_map_sheafInverseImage_iff {T : Type (u + 1)} [TopologicalSpace T]
    [Small.{u} T] [Subsingleton T] [CompactSpace T] {i : C(T, Y)} (hi : Function.Injective i)
    {F G : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G) {y : Y} (t : T)
    (ht : i t = y) :
    IsIso (homMk (f.map (sheafInverseImage.{u + 1, u} hasLeftExactFilteredColimits_spaces
      admitsSmallLimits_spaces hi))) ↔ IsStalkEquivalence f y := by
  let r := sheafInverseImage.{u + 1, u} hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces hi
  let k := sheavesToKSheaves Y spaces.{u} hasLeftExactFilteredColimits_spaces ≫
    kSheafEvaluation spaces.{u} (pointCompact y)
  have : Nonempty T := ⟨t⟩
  have hk : r ≫ sheafGlobalSections _ spaces.{u} = k := by
    dsimp only [r]
    rw [sheafInverseImage_sheafGlobalSections]
    refine congrArg (fun K ↦ sheavesToKSheaves Y spaces.{u} hasLeftExactFilteredColimits_spaces ≫
      kSheafEvaluation spaces.{u} K) (Subtype.ext (Set.ext fun z ↦ ⟨?_, ?_⟩))
    · rintro ⟨w, -, rfl⟩
      exact (congrArg i (Subsingleton.elim w t)).trans ht
    · rintro rfl
      exact ⟨t, trivial, ht⟩
  have h₁ : IsIso (homMk (f.map r)) ↔ IsIso (homMk (f.map k)) := by
    obtain ⟨ff⟩ := ((SimplicialMap.isGeometricEquivalence_iff _).1
      (isCategoricalEquivalence_sheafGlobalSections (X := T))).1.ordinary
    rw [← hk]
    let e := f.map r
    let Γ := mapHomotopyCategory (sheafGlobalSections T spaces.{u})
    change IsIso (homMk e) ↔ IsIso (Γ.map (homMk e))
    exact ⟨fun h ↦ inferInstance, fun h ↦ ff.isIso_of_isIso_map (homMk e)⟩
  have hsmall : FunctorToTypes.Small.{u} (nerve {V : Opens Y // y ∈ V}ᵒᵖ) := by
    have : Small.{u} (Opens Y) :=
      small_of_injective (β := Set Y) (f := fun U ↦ (U : Set Y)) SetLike.coe_injective
    exact small_nerve_op
  obtain ⟨Q, hQ, h⟩ := exists_isStalkTransformation_kSheafEvaluation
    hasLeftExactFilteredColimits_spaces f y
  have key : IsIso (homMk (f.map k)) ↔
      IsEquivalenceEdge (transformationEdge Q (simplicialRightConeVertex _)) := by
    rw [h]
    exact ⟨isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm,
      isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _)⟩
  exact h₁.trans (key.trans
    ⟨fun h Q' hQ' ↦ (isEquivalenceEdge_transformationEdge_iff_of_isColimitDiagram
      (hQ.base.trans hQ'.base.symm ▸ AreHomotopic.refl _) hQ.2 hQ.3 hQ'.2 hQ'.3).1 h,
      fun h ↦ h Q hQ⟩)

/-- **The inverse image to a point is the stalk.** Let `i : T ⟶ Y` be a map from a space `T` with
one point `t`. Then `i^* f` is an equivalence if and only if `f` is an equivalence on stalks at
`i(t)`. -/
theorem isIso_map_sheafPullback_iff_isStalkEquivalence {T : Type (u + 1)} [TopologicalSpace T]
    [Small.{u} T] [Subsingleton T] (i : C(T, Y))
    {F G : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G) (t : T) :
    IsIso (homMk (f.map (sheafPullback i))) ↔ IsStalkEquivalence f (i t) := by
  have hi : IsClosedEmbedding i :=
    i.continuous.isClosedEmbedding (Function.injective_of_subsingleton i)
  have h := (sheafPullback_isLeftAdjoint i).areHomotopic_of_commonRightAdjoint
    (sheafInverseImage_isLeftAdjoint.{u + 1, u} hasLeftExactFilteredColimits_spaces
      admitsSmallLimits_spaces hi)
  exact (h.isIso_homMk_map_iff f).trans (isIso_map_sheafInverseImage_iff hi.injective f t rfl)

variable {X W : Type (u + 1)} [TopologicalSpace X] [Small.{u} X] [T2Space X] [LocallyCompactSpace X]
  [TopologicalSpace W] [Small.{u} W] [T2Space W] [CompactSpace W] {p : C(X, Y)} {j : C(W, X)}
  {y : Y}

/-- Let `W` be the fibre of `p` over `y`, and let `q` be the map from `W` to a point. The unit
`F ⟶ p_* p^* F` is an equivalence at `y` if and only if the unit `K ⟶ q_* q^* K` is an equivalence
for the stalk `K` of `F` at `y`. -/
private theorem isIso_map_unit_iff_fibre (hp : IsProperMap p) (hj : Function.Injective j)
    (hW : Set.range j = p ⁻¹' {y}) (q : C(W, PUnit.{u + 2}))
    (adjp : mapHomotopyCategory (sheafPullback p) ⊣
      mapHomotopyCategory (sheafDirectImage p spaces.{u}))
    (adjq : mapHomotopyCategory (sheafPullback q) ⊣
      mapHomotopyCategory (sheafDirectImage q spaces.{u}))
    (F : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    IsIso ((mapHomotopyCategory (restrictPoint y)).map (adjp.unit.app F)) ↔
      IsIso (adjq.unit.app ((mapHomotopyCategory (restrictPoint y)).obj F)) := by
  have hi := pointMap_isClosedEmbedding y
  have hi' : IsClosedEmbedding j := j.continuous.isClosedEmbedding hj
  have hq : IsProperMap q := q.continuous.isProperMap
  have hsq : ∀ w, p (j w) = pointMap y (q w) := fun w ↦
    (hW.subset (Set.mem_range_self w) : p (j w) ∈ ({y} : Set Y))
  obtain ⟨adj⟩ := (sheafInverseImage_isLeftAdjoint.{u + 1, u} hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces hi).nonempty_adjunction
  obtain ⟨adj'⟩ := (sheafInverseImage_isLeftAdjoint.{u + 1, u} hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces hi').nonempty_adjunction
  have h := isLeftAdjointableSquare_sheafDirectImage.{u + 1, u} hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces hp hq hi hi' hsq fun x z hx ↦ by
      obtain ⟨w, hw⟩ := hW.superset (show x ∈ p ⁻¹' {y} from hx)
      exact ⟨w, hw, rfl⟩
  have := (isLeftAdjointable_iff_isIso_pushPullTransform adj adj'
    (strictSquareIso (sheafDirectImage_square spaces.{u} hsq))).1 h
  exact isIso_map_unit_app_iff_of_isIso_pushPullTransform adj adj' adjp adjq
    (strictSquareIso (sheafDirectImage_square spaces.{u} hsq)) F

/-- **The fibres of a map with fully faithful inverse image.** Let `p : X ⟶ Y` be a proper map of
locally compact Hausdorff spaces, and suppose that `p^* : Shv(Y) ⟶ Shv(X)` is fully faithful. Then
every fibre `W` of `p` has trivial shape. No condition on the dimension of `Y` is needed. -/
theorem hasTrivialSheafShape_fibre_of_isFullyFaithful (hp : IsProperMap p)
    (h : SimplicialMap.IsFullyFaithful (sheafPullback p)) (hj : Function.Injective j)
    (hW : Set.range j = p ⁻¹' {y}) : HasTrivialSheafShape W := by
  let q : C(W, PUnit.{u + 2}) := ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  have hq := sheafPullback_isLeftAdjoint q
  obtain ⟨adjp⟩ := (sheafPullback_isLeftAdjoint p).nonempty_adjunction
  obtain ⟨adjq⟩ := hq.nonempty_adjunction
  refine (hasTrivialSheafShape_iff_isFullyFaithful_sheafPullback q).2
    ((hq.isFullyFaithful_iff_isIso_unit adjq).2 fun K ↦ ?_)
  have hunit := ((sheafPullback_isLeftAdjoint p).isFullyFaithful_iff_isIso_unit adjp).1 h
  obtain ⟨e⟩ := (areHomotopic_sheafDirectImage_sheafInverseImage.{u + 1, u}
    hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
    (pointMap_isClosedEmbedding y)).nonempty_mapHomotopyCategory_iso
  let i : (mapHomotopyCategory (restrictPoint y)).obj
      ((mapHomotopyCategory (sheafDirectImage (pointMap y) spaces.{u})).obj K) ≅ K := by
    have h₁ := congrArg (fun G ↦ G.toFunctor.obj K)
      (hoFunctor.map_comp (sheafDirectImage (pointMap y) spaces.{u}) (restrictPoint y))
    have h₂ := congrArg (fun G ↦ G.toFunctor.obj K)
      (hoFunctor.map_id (sheavesOfSpace PUnit.{u + 2} spaces.{u} : SSet.{u + 1}))
    exact eqToIso h₁.symm ≪≫ e.app K ≪≫ eqToIso h₂
  have h₁ := (isIso_map_unit_iff_fibre hp hj hW q adjp adjq
    ((mapHomotopyCategory (sheafDirectImage (pointMap y) spaces.{u})).obj K)).1 (by
      have := hunit ((mapHomotopyCategory (sheafDirectImage (pointMap y) spaces.{u})).obj K)
      infer_instance)
  exact (NatTrans.isIso_app_iff_of_iso adjq.unit i).1 h₁

/-- **Maps with fibres of trivial shape.** Let `p : X ⟶ Y` be a proper map of locally compact
Hausdorff spaces such that `Shv(Y)` is hypercomplete. If all fibres of `p` have trivial shape, then
`p^* : Shv(Y) ⟶ Shv(X)` is fully faithful. -/
theorem isFullyFaithful_sheafPullback_of_hasTrivialSheafShape_fibre
    (hY : hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) = ⊤) (hp : IsProperMap p)
    {W : Y → Type (u + 1)} [∀ y, TopologicalSpace (W y)] [∀ y, Small.{u} (W y)]
    [∀ y, T2Space (W y)] [∀ y, CompactSpace (W y)] {j : ∀ y, C(W y, X)}
    (hj : ∀ y, Function.Injective (j y)) (hW : ∀ y, Set.range (j y) = p ⁻¹' {y})
    (h : ∀ y, HasTrivialSheafShape (W y)) : SimplicialMap.IsFullyFaithful (sheafPullback p) := by
  obtain ⟨adjp⟩ := (sheafPullback_isLeftAdjoint p).nonempty_adjunction
  refine ((sheafPullback_isLeftAdjoint p).isFullyFaithful_iff_isIso_unit adjp).2 fun F ↦ ?_
  induction F using HomotopyCategory.rec with | mk F => ?_
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom (adjp.unit.app (HomotopyCategory.mk F))
  rw [← hf]
  have he : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm f.edge))).edge = f.edge :=
    Equiv.apply_symm_apply _ _
  refine isIso_homMk_of_edge_eq _ _ he (hypercompletion_eq_top_iff.1 hY
    (SSet.yonedaEquiv.symm f.edge) ((isNConnective_iff_of_edge_eq he _).2
      (isNConnective_top_iff_forall_isStalkEquivalence.2 fun y ↦ ?_)))
  let q : C(W y, PUnit.{u + 2}) := ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  obtain ⟨adjq⟩ := (sheafPullback_isLeftAdjoint q).nonempty_adjunction
  have hq := ((sheafPullback_isLeftAdjoint q).isFullyFaithful_iff_isIso_unit adjq).1
    ((hasTrivialSheafShape_iff_isFullyFaithful_sheafPullback q).1 (h y))
  have h' := (isIso_map_unit_iff_fibre hp (hj y) (hW y) q adjp adjq (HomotopyCategory.mk F)).2
    (hq _)
  rw [← hf] at h'
  exact (isIso_map_sheafInverseImage_iff (pointMap_isClosedEmbedding y).injective f PUnit.unit
    rfl).1 h'

end Fibre

/-! ### Spaces of finite covering dimension -/

section FiniteDimension

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  [LocallyCompactSpace Y] {p : C(X, Y)}

private def fibreInclusion (p : C(X, Y)) (y : Y) :
    C(ULift.{u + 1} (p ⁻¹' {y}), ULift.{u + 1} X) :=
  uliftContinuousMap ⟨Subtype.val, continuous_subtype_val⟩

omit [T2Space X] [T2Space Y] [LocallyCompactSpace Y] in
private theorem range_fibreInclusion (p : C(X, Y)) (y : ULift.{u + 1} Y) :
    Set.range (fibreInclusion p y.down) = uliftContinuousMap.{u, u + 1} p ⁻¹' {y} := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ULift.down_injective w.down.2
  · intro hx
    exact ⟨⟨⟨x.down, congrArg ULift.down hx⟩⟩, rfl⟩

omit [T2Space X] [T2Space Y] [LocallyCompactSpace Y] in
private theorem injective_fibreInclusion (p : C(X, Y)) (y : Y) :
    Function.Injective (fibreInclusion p y) := fun _ _ h ↦
  ULift.down_injective (Subtype.val_injective (congrArg ULift.down h))

/-- Let `p : X ⟶ Y` be a proper map of Hausdorff spaces with `Y` locally compact. If
`p^* : Shv(Y) ⟶ Shv(X)` is fully faithful, then every fibre of `p` has trivial shape. No condition
on the dimension of `Y` is needed. As elsewhere in the Book, `Shv(X)` is formed on the copy of `X`
in the next universe. -/
theorem hasTrivialSheafShape_preimage_of_isFullyFaithful (hp : IsProperMap p)
    (h : SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p))) (y : Y) :
    HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y})) := by
  have := locallyCompactSpace_of_isProperMap hp
  have : CompactSpace (p ⁻¹' {y}) := isCompact_iff_compactSpace.1
    (hp.isCompact_preimage isCompact_singleton)
  exact hasTrivialSheafShape_fibre_of_isFullyFaithful (isProperMap_uliftContinuousMap hp) h
    (injective_fibreInclusion p y) (range_fibreInclusion p ⟨y⟩)

/-- A proper map `p` with fully faithful `p^*` is surjective. For example, `p^*` is not fully
faithful if `p` is the inclusion of a proper closed subset. -/
theorem surjective_of_isFullyFaithful_sheafPullback (hp : IsProperMap p)
    (h : SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p))) :
    Function.Surjective p := fun y ↦
  have ⟨⟨x⟩⟩ := (hasTrivialSheafShape_preimage_of_isFullyFaithful hp h y).nonempty
  ⟨x.1, x.2⟩

/-- **Maps with fibres of trivial shape.** Let `p : X ⟶ Y` be a proper map of Hausdorff spaces, with
`Y` locally compact, paracompact and of finite covering dimension. Then `p^* : Shv(Y) ⟶ Shv(X)` is
fully faithful if and only if every fibre of `p` has trivial shape. Compare [HTT Corollary
7.3.6.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=800). -/
theorem isFullyFaithful_sheafPullback_iff_forall_hasTrivialSheafShape [ParacompactSpace Y] {n : ℕ}
    (hY : HasCoveringDimLE Y n) (hp : IsProperMap p) :
    SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)) ↔
      ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y})) := by
  refine ⟨hasTrivialSheafShape_preimage_of_isFullyFaithful hp, fun h ↦ ?_⟩
  have := locallyCompactSpace_of_isProperMap hp
  have (y : Y) : CompactSpace (p ⁻¹' {y}) := isCompact_iff_compactSpace.1
    (hp.isCompact_preimage isCompact_singleton)
  exact isFullyFaithful_sheafPullback_of_hasTrivialSheafShape_fibre
    hY.hypercompletion_eq_top_of_paracompactSpace (isProperMap_uliftContinuousMap hp)
    (W := fun y ↦ ULift.{u + 1} (p ⁻¹' {y.down})) (j := fun y ↦ fibreInclusion p y.down)
    (fun y ↦ injective_fibreInclusion p y.down) (range_fibreInclusion p) fun y ↦ h y.down

omit [T2Space X] in
/-- **Homotopy invariance.** Let `Y` be a locally compact and paracompact Hausdorff space of finite
covering dimension, and let `K` be a compact Hausdorff space of trivial shape, for example the unit
interval. Then the inverse image along the projection `Y × K ⟶ Y` is fully faithful. -/
theorem isFullyFaithful_sheafPullback_fst [ParacompactSpace Y] {n : ℕ} (hY : HasCoveringDimLE Y n)
    {K : Type u} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (hK : HasTrivialSheafShape (ULift.{u + 1} K)) :
    SimplicialMap.IsFullyFaithful
      (sheafPullback (uliftContinuousMap.{u, u + 1} (.fst : C(Y × K, Y)))) := by
  refine isFullyFaithful_sheafPullback_of_hasTrivialSheafShape_fibre
    hY.hypercompletion_eq_top_of_paracompactSpace (isProperMap_uliftContinuousMap
      (p := (.fst : C(Y × K, Y))) isProperMap_fst_of_compactSpace) (W := fun _ ↦ ULift.{u + 1} K)
    (j := fun y ↦ uliftContinuousMap ⟨fun k ↦ (y.down, k), by fun_prop⟩) (fun y a b h ↦ ?_)
    (fun y ↦ ?_) fun _ ↦ hK
  · exact ULift.down_injective (congrArg (fun z ↦ z.down.2) h)
  · ext z
    constructor
    · rintro ⟨w, rfl⟩
      rfl
    · intro hz
      exact ⟨⟨z.down.2⟩, ULift.down_injective (Prod.ext (congrArg ULift.down hz).symm rfl)⟩

end FiniteDimension

end

end HigherToposTheory
