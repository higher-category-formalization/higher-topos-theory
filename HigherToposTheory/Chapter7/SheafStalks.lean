module

public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.PresheafSequentialColimits
public import HigherToposTheory.Chapter7.CoveringDimension
public import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections

import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.StrictArrowDiagrams
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.LocalCoveringDimension
import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import HigherToposTheory.Chapter7.RelativeLocalFillers
import HigherToposTheory.Chapter7.StrictSheafPresentations
import LeanFormalizations.Quasicategories.ArrowHomotopySmothering
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import all HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter5.SiftedColimitProducts
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback
import all HigherToposTheory.Chapter7.SheafPullbackSections

/-!
# Stalks detect equivalences of sheaves of spaces

Let `X` be a paracompact Hausdorff space of finite covering dimension, for example a metrizable
space of finite covering dimension. We show that a morphism `f : F ⟶ G` of sheaves of spaces on `X`
is an equivalence if and only if, for every point `x`, the induced map of stalks
`colim F(V) ⟶ colim G(V)` is an equivalence of spaces. The colimits are taken in the
infinity-category `spaces` over the open neighbourhoods `V` of `x`, ordered by reverse inclusion.

## Stalks

A morphism `f` is a transformation of diagrams `N(Opens X)ᵒᵖ × Δ[1] ⟶ spaces`
(`sheafTransformation f`). We restrict it to the open neighbourhoods of `x` and extend it to a
transformation between colimit cones (`IsStalkTransformation f x`). The edge at the cone point is
the map of stalks, and `f` is an equivalence on stalks at `x` if this edge is an equivalence for
every such extension (`IsStalkEquivalence f x`). Extensions exist (`exists_isStalkTransformation`),
and it is enough to consider one of them (`IsStalkTransformation.isStalkEquivalence_iff`).

## Relation to the book

An `∞`-topos has enough points if equivalences are detected by the inverse image functors of its
points ([HTT Remark 6.5.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=703)).
[HTT Corollary 7.2.1.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=742) says that `Shv(X)`
has enough points if it is locally of homotopy dimension `≤ n` for some integer `n`, and its proof
only uses the points of `Shv(X)` given by the points of `X`. For a paracompact Hausdorff space of
covering dimension `≤ n` the hypothesis holds by
[HTT Theorem 7.2.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=757), applied to the open
`Fσ` subsets. So the result here is the case of the corollary for these spaces, with stalks written
as colimits. The general corollary is proved in `Chapter7/EnoughPointsSheaves.lean`. The geometric
morphisms given by the points of `X`, and the comparison of their inverse image functors with the
colimits, are in `Chapter7/StalkwiseEquivalences.lean`.

The book shows that a morphism which is an equivalence on stalks is `∞`-connective, by induction
along diagonals, and uses that `Shv(X)` is hypercomplete. The proof below is direct.

A condition on the dimension is needed. If equivalences are detected on stalks, then `Shv(X)` is
hypercomplete ([HTT §6.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=704)), which fails
for the Hilbert cube.

## Proof

The transformation of `f` is equivalent to one given by a map of strict simplicial presheaves
(`exists_strictKanArrowDiagram_areHomotopic`). These presheaves are strict sheaves, and the map of
stalks is computed by the filtered colimits of simplicial sets. So `weakEquivalence_app_of_stalks`
applies to the sections over open subsets which are paracompact, normal and of finite covering
dimension. If `X` is paracompact Hausdorff, such open subsets suffice
(`isIso_homMk_of_forall_paracompactSpace`).

## Main results

- `isIso_homMk_sheafValueMap_of_isStalkEquivalence`: if `f` is an equivalence on stalks at the
  points of an open subset `U` which is paracompact, normal and of finite covering dimension, then
  `F(U) ⟶ G(U)` is an equivalence.
- `HasCoveringDimLE.isIso_homMk_iff_forall_isStalkEquivalence`: the theorem for paracompact
  Hausdorff spaces of finite covering dimension.
- `isIso_homMk_iff_forall_isStalkEquivalence`: the same if all open subsets of `X` are paracompact
  and normal of finite covering dimension.
- `HasCoveringDimLE.isIso_homMk_of_isBasis`: on such a space equivalences are detected on every
  basis of the topology.
- `isStalkEquivalence_of_isIso`: one implication, for every space.
- `isStalkEquivalence_of_forall_exists`: equivalences on small open subsets give equivalences on
  stalks.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.ArrowHomotopyComparison
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Transformations of cones -/

/-- Two edges of an infinity-category which are equivalent as diagrams on `Δ[1]` are equivalences at
the same time. -/
theorem isEquivalenceEdge_iff_of_areHomotopic {C : SSet.{u}} [C.Quasicategory]
    {f g : (Δ[1] : SSet.{u}) ⟶ C} (h : AreHomotopic f g) :
    IsEquivalenceEdge f ↔ IsEquivalenceEdge g := by
  let F := ArrowHomotopyComparison.comparison C
  let e := Edge.mk' (SSet.yonedaEquiv f)
  let e' := Edge.mk' (SSet.yonedaEquiv g)
  have hv {k : (Δ[1] : SSet.{u}) ⟶ C} : arrowVertexOfEdge (Edge.mk' (SSet.yonedaEquiv k)) =
      SSet.functionSpaceVertexEquiv _ C k :=
    (arrowVertexOfEdge_eq _).trans (congrArg (SSet.functionSpaceVertexEquiv _ C)
      (Equiv.symm_apply_apply SSet.yonedaEquiv k))
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, ← hv, ← hv] at h
  obtain ⟨i⟩ := h
  have key := (MorphismProperty.isomorphisms C.HomotopyCategory).arrow_mk_iso_iff (F.mapIso i)
  have hiso {x y : C _⦋0⦌} (a : Edge x y) :
      IsIso (homMk (evaluatedEdge (arrowVertexOfEdge a))) ↔ IsIso (homMk a) := by
    rw [homMk_evaluatedEdge_arrowVertexOfEdge, isIso_comp_left_iff, isIso_comp_right_iff]
  exact (hiso e).symm.trans (key.trans (hiso e'))

/-- The value of a transformation `Q` of diagrams on `K` at a vertex `v`: the restriction of `Q` to
`{v} × Δ[1]`. -/
@[expose] def transformationEdge {K C : SSet.{u}} (Q : K ⊗ Δ[1] ⟶ C) (v : K _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  lift (SSet.const v) (𝟙 Δ[1]) ≫ Q

/-- The base of a cylinder over a right cone is a subobject. -/
private theorem mono_whiskerRight_rightConeDiagram (K : SSet.{u}) :
    Mono (simplicialRightConeDiagram.app K ▷ (Δ[1] : SSet.{u})) :=
  have : Mono (simplicialRightConeDiagram.app K) := mono_inl K (Δ[0] : SSet.{u})
  (tensorRight (Δ[1] : SSet.{u})).map_mono (simplicialRightConeDiagram.app K)

/-- **Maps of colimits are determined up to equivalence.** Let `Q` and `Q'` be transformations
between colimit cones of spaces. If their restrictions to the bases of the cones are equivalent,
then the edges at the cone points are equivalences at the same time. -/
theorem isEquivalenceEdge_transformationEdge_iff_of_isColimitDiagram {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] {Q Q' : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (h : AreHomotopic (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q)
      (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q'))
    (h₀ : IsColimitDiagram (ι₀ ≫ Q)) (h₁ : IsColimitDiagram (ι₁ ≫ Q))
    (h₀' : IsColimitDiagram (ι₀ ≫ Q')) (h₁' : IsColimitDiagram (ι₁ ≫ Q')) :
    IsEquivalenceEdge (transformationEdge Q (simplicialRightConeVertex K)) ↔
      IsEquivalenceEdge (transformationEdge Q' (simplicialRightConeVertex K)) := by
  have := mono_whiskerRight_rightConeDiagram K
  obtain ⟨R, hR, hQR⟩ := exists_homotopic_extension
    (simplicialRightConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1})) Q h
  refine (isEquivalenceEdge_iff_of_areHomotopic (hQR.comp_left _)).trans ?_
  replace h₀ := (isColimitDiagram_iff_of_areHomotopic (hQR.comp_left _)).1 h₀
  replace h₁ := (isColimitDiagram_iff_of_areHomotopic (hQR.comp_left _)).1 h₁
  -- Both transformations are cones in the category of arrows.
  let T (S : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
      simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    curry ((β_ Δ[1] (simplicialRightCone K)).hom ≫ S)
  have hT (S : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
      (hS₀ : IsColimitDiagram (ι₀ ≫ S)) (hS₁ : IsColimitDiagram (ι₁ ≫ S)) :
      IsColimitDiagram (T S) := by
    refine (isColimitDiagram_functorSpaces_iff _).2 fun i ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    have h : T S ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) spaces.{u} =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ S := by
      refine (comp_evalAtVertex _ _).trans ?_
      rw [uncurry_curry, ← Category.assoc, lift_braiding_hom]
    fin_cases i
    · exact h ▸ hS₀
    · exact h ▸ hS₁
  have hbase :
      simplicialRightConeDiagram.app K ≫ T R = simplicialRightConeDiagram.app K ≫ T Q' := by
    refine (curry_natural_left _ _).symm.trans
      (Eq.trans (congrArg curry ?_) (curry_natural_left _ _))
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
    exact congrArg (_ ≫ ·) hR
  have hapex (S : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
      SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ T S) = SSet.functionSpaceVertexEquiv _ _
        (transformationEdge S (simplicialRightConeVertex K)) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply uncurry_injective
    refine Eq.trans ?_ (uncurry_functionSpaceVertex _).symm
    rw [uncurry_natural_left, uncurry_curry, transformationEdge, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ S) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, braiding_hom_fst, whiskerLeft_snd, Category.assoc, lift_fst,
        SSet.comp_const]
      have h : simplicialRightConePoint.app K = SSet.const (simplicialRightConeVertex K) :=
        SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
      exact (congrArg (snd _ _ ≫ ·) h).trans (SSet.comp_const _ _)
    · rw [Category.assoc, braiding_hom_snd, whiskerLeft_fst, Category.assoc, lift_snd,
        Category.comp_id]
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨i⟩ := colimit_apices_iso hbase (hT R h₀ h₁) (hT Q' h₀' h₁')
  rw [hapex, hapex] at i
  refine isEquivalenceEdge_iff_of_areHomotopic ?_
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨i⟩

/-! ### Edges of functor categories -/

section Edges

variable {K C : SSet.{v}} {F G : ((ihom K).obj C) _⦋0⦌} (e : Edge F G)

/-- The transpose of an edge of `Fun(K, C)`, a transformation of diagrams. -/
private abbrev edgeTransformation : K ⊗ (Δ[1] : SSet.{v}) ⟶ C :=
  uncurry (SSet.yonedaEquiv.symm e.edge)

private theorem uncurry_vertex (F : ((ihom K).obj C) _⦋0⦌) :
    uncurry (SSet.yonedaEquiv.symm F) =
      fst K (Δ[0] : SSet.{v}) ≫ (functionSpaceVertexEquiv K C).symm F := by
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv K C).surjective F
  rw [Equiv.symm_apply_apply]
  exact uncurry_functionSpaceVertex F

private theorem ι₀_edgeTransformation :
    ι₀ ≫ edgeTransformation e = (functionSpaceVertexEquiv K C).symm F := by
  have h : (ι₀ : K ⟶ K ⊗ (Δ[1] : SSet.{v})) =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ (_ ◁ stdSimplex.δ (1 : Fin 2)) := by
    rw [lift_whiskerLeft, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rfl
  rw [edgeTransformation, h, Category.assoc, ← uncurry_natural_left, e.δ_one_yonedaEquiv_symm,
    uncurry_vertex, lift_fst_assoc, Category.id_comp]

private theorem ι₁_edgeTransformation :
    ι₁ ≫ edgeTransformation e = (functionSpaceVertexEquiv K C).symm G := by
  have h : (ι₁ : K ⟶ K ⊗ (Δ[1] : SSet.{v})) =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ (_ ◁ stdSimplex.δ (0 : Fin 2)) := by
    rw [lift_whiskerLeft, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rfl
  rw [edgeTransformation, h, Category.assoc, ← uncurry_natural_left, e.δ_zero_yonedaEquiv_symm,
    uncurry_vertex, lift_fst_assoc, Category.id_comp]

end Edges

/-! ### Stalks -/

section Definition

variable {X : Type v} [TopologicalSpace X] {C : SSet.{v}}
  {F G : (sheavesOfSpace X C : SSet.{v}) _⦋0⦌}

/-- A morphism `f : F ⟶ G` of sheaves as a transformation of diagrams on the open subsets of `X`. -/
@[expose] def sheafTransformation (f : Edge F G) : nerve (Opens X)ᵒᵖ ⊗ (Δ[1] : SSet.{v}) ⟶ C :=
  uncurry (SSet.yonedaEquiv.symm f.edge ≫ (sheavesOfSpace X C).ι)

/-- The inclusion of the open neighbourhoods of `x` into the open subsets of `X`, on nerves. -/
@[expose] def openNhdsNerve (x : X) : nerve {V : Opens X // x ∈ V}ᵒᵖ ⟶ nerve (Opens X)ᵒᵖ :=
  nerveMap (Subtype.mono_coe (x ∈ · : Opens X → Prop)).functor.op

/-- Let `f : F ⟶ G` be a morphism of sheaves and `x` a point. This says that `Q` is a transformation
from a colimit cone of `V ↦ F(V)` to a colimit cone of `V ↦ G(V)`, for the open neighbourhoods `V`
of `x` ordered by reverse inclusion, which is given by `f` on these diagrams. The edge of `Q` at the
cone point is the map `colim F(V) ⟶ colim G(V)` of stalks. -/
structure IsStalkTransformation (f : Edge F G) (x : X)
    (Q : simplicialRightCone (nerve {V : Opens X // x ∈ V}ᵒᵖ) ⊗ (Δ[1] : SSet.{v}) ⟶ C) : Prop where
  /-- On the open neighbourhoods of `x` the transformation is given by `f`. -/
  base : simplicialRightConeDiagram.app (nerve {V : Opens X // x ∈ V}ᵒᵖ) ▷ Δ[1] ≫ Q =
    openNhdsNerve x ▷ Δ[1] ≫ sheafTransformation f
  /-- The source of the transformation is a colimit cone. -/
  isColimitDiagram_zero : IsColimitDiagram (ι₀ ≫ Q)
  /-- The target of the transformation is a colimit cone. -/
  isColimitDiagram_one : IsColimitDiagram (ι₁ ≫ Q)

/-- The morphism `f : F ⟶ G` is an equivalence on stalks at `x`: the map `colim F(V) ⟶ colim G(V)`
induced by `f`, over the open neighbourhoods `V` of `x`, is an equivalence. The condition is on all
choices of the colimits and of the induced map. For sheaves of spaces they exist
(`exists_isStalkTransformation`) and one choice decides
(`IsStalkTransformation.isStalkEquivalence_iff`). -/
@[expose] def IsStalkEquivalence (f : Edge F G) (x : X) : Prop :=
  ∀ Q, IsStalkTransformation f x Q →
    IsEquivalenceEdge (transformationEdge Q (simplicialRightConeVertex _))

private theorem sheafTransformation_eq (f : Edge F G) :
    sheafTransformation f = edgeTransformation (f.map (sheavesOfSpace X C).ι) := by
  rw [sheafTransformation, edgeTransformation, Edge.map_edge, SSet.yonedaEquiv_symm_comp]

/-- The source of `sheafTransformation f` is the diagram of `F`. -/
theorem ι₀_sheafTransformation (f : Edge F G) : ι₀ ≫ sheafTransformation f = sheafDiagram F := by
  rw [sheafTransformation_eq, ι₀_edgeTransformation]
  rfl

/-- The target of `sheafTransformation f` is the diagram of `G`. -/
theorem ι₁_sheafTransformation (f : Edge F G) : ι₁ ≫ sheafTransformation f = sheafDiagram G := by
  rw [sheafTransformation_eq, ι₁_edgeTransformation]
  rfl

/-- The value of `sheafTransformation f` at `V` is the map `F(V) ⟶ G(V)`. -/
theorem transformationEdge_sheafTransformation (f : Edge F G) (V : Opens X) :
    transformationEdge (sheafTransformation f) (posetOpVertex V) =
      SSet.yonedaEquiv.symm (sheafValueMap f V).edge := by
  rw [transformationEdge, sheafTransformation]
  refine (comp_evalAtVertex _ _).symm.trans ?_
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
  rfl

/-- The source of a stalk transformation is a cone on `V ↦ F(V)`. -/
theorem IsStalkTransformation.base_zero {f : Edge F G} {x : X} {Q}
    (hQ : IsStalkTransformation f x Q) :
    simplicialRightConeDiagram.app _ ≫ ι₀ ≫ Q = openNhdsNerve x ≫ sheafDiagram F := by
  rw [← ι₀_sheafTransformation f]
  exact congrArg (ι₀ ≫ ·) hQ.base

/-- The target of a stalk transformation is a cone on `V ↦ G(V)`. -/
theorem IsStalkTransformation.base_one {f : Edge F G} {x : X} {Q}
    (hQ : IsStalkTransformation f x Q) :
    simplicialRightConeDiagram.app _ ≫ ι₁ ≫ Q = openNhdsNerve x ≫ sheafDiagram G := by
  rw [← ι₁_sheafTransformation f]
  exact congrArg (ι₁ ≫ ·) hQ.base

end Definition

/-! ### Strict models -/

/-- The edge of a map of Kan complexes is an equivalence exactly when the map is a weak
equivalence. -/
private theorem isEquivalenceEdge_spacesEdgeOfHom_iff {A B : KanCat.{u}} (f : A ⟶ B) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge) ↔
      simplicialGeometricWeakEquivalences f.hom := by
  have := A.property
  have := B.property
  have h : IsEquivalenceEdge (SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge) ↔
      IsIso (homMk (spacesEdgeOfHom f)) :=
    ⟨isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _),
      isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm⟩
  rw [h, simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    isIso_toKanHomotopyCategory_map_iff_of_kan, ← isTruncatedKanMap_neg_two_iff,
    ← isTruncatedMorphism_spacesEdge_iff, isTruncatedMorphism_neg_two_iff_isIso,
    spacesEdge_eq_spacesEdgeOfHom]
  rfl

variable {X : Type u} [TopologicalSpace X]
  {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}

/-- The open neighbourhoods of a point of the universe lift of `X`. -/
private def nhdsOrderIso (x : ULift.{u + 1} X) :
    {V : Opens (ULift.{u + 1} X) // x ∈ V} ≃o {V : Opens X // x.down ∈ V} where
  toFun V := ⟨(Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V.1, V.2⟩
  invFun V := ⟨(Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.symm V.1, V.2⟩
  left_inv V :=
    Subtype.ext ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.symm_apply_apply V.1)
  right_inv V :=
    Subtype.ext ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.apply_symm_apply V.1)
  map_rel_iff' := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.le_iff_le

/-- The poset of open neighbourhoods is small, although it lives in the next universe. -/
private theorem small_nhds (x : ULift.{u + 1} X) :
    FunctorToTypes.Small.{u} (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V}ᵒᵖ) := fun n ↦
  have : Small.{u}
      ((SSet.uliftFunctor.{u + 1, u}.obj (nerve {V : Opens X // x.down ∈ V}ᵒᵖ)).obj n) :=
    inferInstanceAs (Small.{u} (ULift.{u + 1} _))
  small_of_injective (((nerveOpLiftIso (nhdsOrderIso x)).app n).toEquiv.injective)

variable (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex)

/-- The transformation of diagrams of spaces given by a functor `K` on `(Opens X)ᵒᵖ × [1]` whose
values are Kan complexes, that is, by a map `K(-, 0) ⟶ K(-, 1)` of presheaves of Kan complexes. -/
private def strictTransformation :
    nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  (nerveOpLiftIso (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr).hom ▷ Δ[1] ≫
    strictKanArrowDiagram K hK

private theorem ι₀_strictTransformation : ι₀ ≫ strictTransformation K hK =
    strictPresheafDiagramOfSpace (prodIntervalIncl _ 0 ⋙ K) fun _ ↦ hK _ := by
  rw [strictTransformation, SSet.ι₀_comp_assoc, ι₀_strictKanArrowDiagram]
  rfl

private theorem ι₁_strictTransformation : ι₁ ≫ strictTransformation K hK =
    strictPresheafDiagramOfSpace (prodIntervalIncl _ 1 ⋙ K) fun _ ↦ hK _ := by
  rw [strictTransformation, SSet.ι₁_comp_assoc, ι₁_strictKanArrowDiagram]
  rfl

private theorem transformationEdge_strictTransformation (V : Opens (ULift.{u + 1} X)) :
    transformationEdge (strictTransformation K hK) (posetOpVertex V) =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom ((strictKanDiagram K hK).map (prodIntervalArrow
        (op ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V))))).edge := by
  rw [← lift_vertex_strictKanArrowDiagram, transformationEdge, strictTransformation,
    ← Category.assoc, lift_whiskerRight, SSet.const_comp]
  rfl

/-- The transformation of colimit cones over the open neighbourhoods of `x` given by the colimits of
`K(-, 0)` and `K(-, 1)` in simplicial sets. -/
private def strictStalkCone (x : ULift.{u + 1} X) :
    simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V}ᵒᵖ) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      spaces.{u} :=
  simplicialRightConeFunctor.map (nerveOpLiftIso (nhdsOrderIso x)).hom ▷ Δ[1] ≫
    strictKanArrowCone ((openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K) fun _ ↦ hK _

private theorem strictStalkCone_base (x : ULift.{u + 1} X) :
    simplicialRightConeDiagram.app (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V}ᵒᵖ) ▷ Δ[1] ≫
      strictStalkCone K hK x = openNhdsNerve x ▷ Δ[1] ≫ strictTransformation K hK := by
  rw [strictStalkCone, ← Category.assoc, ← comp_whiskerRight,
    ← simplicialRightConeDiagram.naturality, comp_whiskerRight, Category.assoc,
    strictKanArrowCone_base, ← strictKanArrowDiagram_restrict, strictTransformation,
    ← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight]
  rfl

private theorem isColimitDiagram_ι₀_strictStalkCone (x : ULift.{u + 1} X) :
    IsColimitDiagram (ι₀ ≫ strictStalkCone K hK x) := by
  have h := ((isCofinal_of_isIso (nerveOpLiftIso (nhdsOrderIso x)).hom).isColimitDiagram_reindex_iff
    _).2 (isColimitDiagram_ι₀_strictKanArrowCone
      ((openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K) fun _ ↦ hK _)
  exact h

private theorem isColimitDiagram_ι₁_strictStalkCone (x : ULift.{u + 1} X) :
    IsColimitDiagram (ι₁ ≫ strictStalkCone K hK x) := by
  have h := ((isCofinal_of_isIso (nerveOpLiftIso (nhdsOrderIso x)).hom).isColimitDiagram_reindex_iff
    _).2 (isColimitDiagram_ι₁_strictKanArrowCone
      ((openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K) fun _ ↦ hK _)
  exact h

private theorem isEquivalenceEdge_strictStalkCone_iff (x : ULift.{u + 1} X) :
    IsEquivalenceEdge (transformationEdge (strictStalkCone K hK x) (simplicialRightConeVertex _)) ↔
      simplicialGeometricWeakEquivalences (colimMap (Functor.whiskerLeft (openNhdsInclusion x.down)
        (prodIntervalTransformation K))) := by
  let K' := (openNhdsInclusion x.down).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K
  have h : transformationEdge (strictStalkCone K hK x) (simplicialRightConeVertex _) =
      lift (SSet.const (simplicialRightConeVertex _)) (𝟙 _) ≫
        strictKanArrowCone K' fun _ ↦ hK _ := by
    rw [transformationEdge, strictStalkCone, ← Category.assoc, lift_whiskerRight, SSet.const_comp,
      simplicialRightConeVertex_map]
  rw [h, lift_apex_strictKanArrowCone]
  exact isEquivalenceEdge_spacesEdgeOfHom_iff _

/-- Every morphism of sheaves of spaces has a strict model. -/
private theorem exists_strictTransformation_areHomotopic (f : Edge F G) :
    ∃ (K : (Opens X)ᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex),
      AreHomotopic (sheafTransformation f) (strictTransformation K hK) := by
  let e := nerveOpLiftIso (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  obtain ⟨K, hK, h⟩ := exists_strictKanArrowDiagram_areHomotopic (e.inv ▷ _ ≫ sheafTransformation f)
  refine ⟨K, hK, ?_⟩
  have h' := h.comp_left (e.hom ▷ (Δ[1] : SSet.{u + 1}))
  rwa [← Category.assoc, ← comp_whiskerRight, e.hom_inv_id, id_whiskerRight, Category.id_comp] at h'

/-! ### Stalkwise equivalences -/

/-- **Maps of stalks exist.** For a morphism `f` of sheaves of spaces and a point `x` there is a
transformation of colimit cones as in `IsStalkTransformation`. -/
theorem exists_isStalkTransformation (f : Edge F G) (x : ULift.{u + 1} X) :
    ∃ Q, IsStalkTransformation f x Q := by
  obtain ⟨K, hK, h⟩ := exists_strictTransformation_areHomotopic f
  have h' := (h.symm.comp_left (openNhdsNerve x ▷ (Δ[1] : SSet.{u + 1})))
  rw [← strictStalkCone_base] at h'
  have := mono_whiskerRight_rightConeDiagram (nerve {V : Opens (ULift.{u + 1} X) // x ∈ V}ᵒᵖ)
  obtain ⟨Q, hQ, hQ'⟩ := exists_homotopic_extension _ _ h'
  exact ⟨Q, hQ, (isColimitDiagram_iff_of_areHomotopic (hQ'.comp_left _)).1
    (isColimitDiagram_ι₀_strictStalkCone K hK x),
      (isColimitDiagram_iff_of_areHomotopic (hQ'.comp_left _)).1
        (isColimitDiagram_ι₁_strictStalkCone K hK x)⟩

/-- Whether `f` is an equivalence on stalks at `x` can be decided on one choice of the stalks and of
the induced map. -/
theorem IsStalkTransformation.isStalkEquivalence_iff {f : Edge F G} {x : ULift.{u + 1} X} {Q}
    (hQ : IsStalkTransformation f x Q) : IsStalkEquivalence f x ↔
      IsEquivalenceEdge (transformationEdge Q (simplicialRightConeVertex _)) := by
  have := small_nhds x
  exact ⟨fun h ↦ h Q hQ, fun h Q' hQ' ↦
    (isEquivalenceEdge_transformationEdge_iff_of_isColimitDiagram
      (hQ.base.trans hQ'.base.symm ▸ AreHomotopic.refl _) hQ.2 hQ.3 hQ'.2 hQ'.3).1 h⟩

/-- Equivalences on stalks in a strict model. -/
private theorem isStalkEquivalence_iff_strict {f : Edge F G}
    (h : AreHomotopic (sheafTransformation f) (strictTransformation K hK)) (x : ULift.{u + 1} X) :
    IsStalkEquivalence f x ↔ simplicialGeometricWeakEquivalences (colimMap
      (Functor.whiskerLeft (openNhdsInclusion x.down) (prodIntervalTransformation K))) := by
  have := small_nhds x
  obtain ⟨Q, hQ⟩ := exists_isStalkTransformation f x
  refine (hQ.isStalkEquivalence_iff.trans ?_).trans (isEquivalenceEdge_strictStalkCone_iff K hK x)
  refine isEquivalenceEdge_transformationEdge_iff_of_isColimitDiagram ?_ hQ.2 hQ.3
    (isColimitDiagram_ι₀_strictStalkCone K hK x) (isColimitDiagram_ι₁_strictStalkCone K hK x)
  rw [hQ.base, strictStalkCone_base]
  exact h.comp_left _

/-- Equivalences on sections in a strict model. -/
private theorem isIso_homMk_sheafValueMap_iff_strict {f : Edge F G}
    (h : AreHomotopic (sheafTransformation f) (strictTransformation K hK))
    (V : Opens (ULift.{u + 1} X)) :
    IsIso (homMk (sheafValueMap f V)) ↔ simplicialGeometricWeakEquivalences
      ((prodIntervalTransformation K).app
        (op ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V))) := by
  have h₁ := isEquivalenceEdge_iff_of_areHomotopic (h.comp_left
    (lift (SSet.const (posetOpVertex V)) (𝟙 (Δ[1] : SSet.{u + 1}))))
  change IsEquivalenceEdge (transformationEdge _ _) ↔
    IsEquivalenceEdge (transformationEdge _ _) at h₁
  rw [transformationEdge_sheafTransformation, transformationEdge_strictTransformation,
    isEquivalenceEdge_spacesEdgeOfHom_iff] at h₁
  exact Iff.trans ⟨isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm,
    isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _)⟩ h₁

/-- **Stalks are local.** If `F(W) ⟶ G(W)` is an equivalence for arbitrarily small open
neighbourhoods `W` of `x`, then `f` is an equivalence on stalks at `x`. -/
theorem isStalkEquivalence_of_forall_exists {f : Edge F G} {x : ULift.{u + 1} X}
    (hf : ∀ V : Opens (ULift.{u + 1} X), x ∈ V →
      ∃ W ≤ V, x ∈ W ∧ IsIso (homMk (sheafValueMap f W))) : IsStalkEquivalence f x := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  obtain ⟨K, hK, h⟩ := exists_strictTransformation_areHomotopic f
  refine (isStalkEquivalence_iff_strict K hK h x).2
    (weakEquivalence_colimMap_of_cofinal _ fun V ↦ ?_)
  obtain ⟨W, hW, hxW, hfW⟩ := hf (φ.symm V.unop.1) V.unop.2
  let W' : {V : Opens X // x.down ∈ V} := ⟨φ W, hxW⟩
  exact ⟨op W', (homOfLE (φ.le_symm_apply.1 hW) : W' ⟶ V.unop).op,
    (isIso_homMk_sheafValueMap_iff_strict K hK h W).1 hfW⟩

/-- An equivalence of sheaves is an equivalence on all stalks. No condition on `X` is needed. -/
theorem isStalkEquivalence_of_isIso {f : Edge F G} (hf : IsIso (homMk f)) (x : ULift.{u + 1} X) :
    IsStalkEquivalence f x :=
  isStalkEquivalence_of_forall_exists fun V hx ↦
    ⟨V, le_rfl, hx, isIso_homMk_iff_forall_isIso_sheafValueMap.1 hf V⟩

/-- **Stalks detect equivalences on sections.** Let `f : F ⟶ G` be a morphism of sheaves of spaces
on `X`, and let `U` be an open subset which is paracompact and normal and has finite covering
dimension. If `f` is an equivalence on stalks at every point of `U`, then `F(U) ⟶ G(U)` is an
equivalence. Nothing is assumed for the other open subsets of `X`. -/
theorem isIso_homMk_sheafValueMap_of_isStalkEquivalence {f : Edge F G} (U : Opens (ULift.{u + 1} X))
    [NormalSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)]
    [ParacompactSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)] {n : ℕ}
    (hU : HasCoveringDimLE ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U) n)
    (hf : ∀ x ∈ U, IsStalkEquivalence f x) : IsIso (homMk (sheafValueMap f U)) := by
  obtain ⟨K, hK, h⟩ := exists_strictTransformation_areHomotopic f
  have h₀ := h.comp_left ι₀
  have h₁ := h.comp_left ι₁
  rw [ι₀_sheafTransformation, ι₀_strictTransformation] at h₀
  rw [ι₁_sheafTransformation, ι₁_strictTransformation] at h₁
  refine (isIso_homMk_sheafValueMap_iff_strict K hK h U).2 (weakEquivalence_app_of_stalks _
    (fun _ ↦ hK _) (fun _ ↦ hK _)
    ((isSimplicialPresheafSheaf_iff_isSheaf _ _ _).2
      ((isSheaf_iff_of_areHomotopic h₀).1 (isSheaf_sheafDiagram F)))
    ((isSimplicialPresheafSheaf_iff_isSheaf _ _ _).2
      ((isSheaf_iff_of_areHomotopic h₁).1 (isSheaf_sheafDiagram G))) hU fun x hx ↦ ?_)
  exact (isStalkEquivalence_iff_strict K hK h (ULift.up x)).1 (hf _ hx)

/-- **Stalks detect equivalences.** Let `X` be a paracompact Hausdorff space of finite covering
dimension. A morphism of sheaves of spaces on `X` is an equivalence if and only if it is an
equivalence on stalks at every point. See
[HTT Corollary 7.2.1.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=742). -/
theorem HasCoveringDimLE.isIso_homMk_iff_forall_isStalkEquivalence [T2Space X] [ParacompactSpace X]
    {n : ℕ} (hX : HasCoveringDimLE X n) {f : Edge F G} :
    IsIso (homMk f) ↔ ∀ x, IsStalkEquivalence f x :=
  ⟨isStalkEquivalence_of_isIso, fun h ↦ isIso_homMk_of_forall_paracompactSpace fun V _ ↦
    isIso_homMk_sheafValueMap_of_isStalkEquivalence V (hX.of_isOpen
      ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V).isOpen) fun x _ ↦ h x⟩

/-- **Equivalences are detected on every basis.** Let `X` be a paracompact Hausdorff space of finite
covering dimension and `B` a basis of the topology. If `F(V) ⟶ G(V)` is an equivalence for every `V`
in `B`, then `F ⟶ G` is an equivalence. In contrast to `isIso_homMk_of_forall_mem_basis` the basis
need not be closed under intersections. Without a condition on `X` this fails. In
[HTT Counterexample 6.5.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=704), on the
Hilbert cube, the sheaf has values in `k`-modules, and one passes to the underlying spaces. -/
theorem HasCoveringDimLE.isIso_homMk_of_isBasis [T2Space X] [ParacompactSpace X] {n : ℕ}
    (hX : HasCoveringDimLE X n) {f : Edge F G} {B : Set (Opens (ULift.{u + 1} X))}
    (hB : Opens.IsBasis B) (hf : ∀ V ∈ B, IsIso (homMk (sheafValueMap f V))) : IsIso (homMk f) :=
  hX.isIso_homMk_iff_forall_isStalkEquivalence.2 fun _ ↦
    isStalkEquivalence_of_forall_exists fun _ hV ↦
      have ⟨W, hW, hxW, hWV⟩ := Opens.isBasis_iff_nbhd.1 hB hV
      ⟨W, hWV, hxW, hf W hW⟩

/-- **Stalks detect equivalences**, for a space, not necessarily Hausdorff, all of whose open
subsets are paracompact and normal of finite covering dimension. The dimensions need not have a
common bound. This is relevant only if `X` is not Hausdorff, since otherwise the dimension of `X` is
a common bound (`HasCoveringDimLE.opens`). Without a common bound
[HTT Corollary 7.2.1.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=742) does not apply
directly. -/
theorem isIso_homMk_iff_forall_isStalkEquivalence [∀ U : Opens X, NormalSpace U]
    [∀ U : Opens X, ParacompactSpace U] (hX : ∀ U : Opens X, ∃ n : ℕ, HasCoveringDimLE U n)
    {f : Edge F G} : IsIso (homMk f) ↔ ∀ x, IsStalkEquivalence f x :=
  ⟨isStalkEquivalence_of_isIso, fun h ↦ isIso_homMk_iff_forall_isIso_sheafValueMap.2 fun U ↦
    have ⟨_, hn⟩ := hX ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)
    isIso_homMk_sheafValueMap_of_isStalkEquivalence U hn fun x _ ↦ h x⟩

end

end HigherToposTheory
