module

public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter7.DirectImageSheaves
public import HigherToposTheory.Chapter7.SheafTopos

import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter7.AdjunctionRestriction
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.LeftExactReflections
import HigherToposTheory.Chapter7.MonotoneCollage
import HigherToposTheory.Chapter7.ReflectiveTopos
import HigherToposTheory.Chapter7.SheafLimits
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter7.EvaluationAtTop
import all HigherToposTheory.Chapter7.FrameSheafTopos
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import all HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# The geometric morphism of a continuous map

Let `p : Y ⟶ X` be a continuous map of small topological spaces. We show that the direct image
`p_* : Shv(Y) ⟶ Shv(X)` of sheaves of spaces is the direct image of a geometric morphism: it has a
left exact left adjoint `p^*` (`exists_inverseImage_sheavesOfSpace`,
`geometricMorphismOfContinuousMap`). The global sections functor from sheaves to `spaces` has a left
exact left adjoint too (`exists_leftAdjoint_sheafEvaluation_top`).

It follows that `p_*` preserves hypercomplete objects, because `p^*` preserves `∞`-connective
morphisms (`GeometricMorphism.mem_hypercompletion_pushforward`,
`mem_hypercompletion_sheafDirectImage`).

## Construction

Sheaves on `Y` are equivalent to the objects of a left exact reflective subcategory `W` of the
presheaves on the lower sets of open subsets of `Y`, by restriction along `U ↦ {V | V ≤ U}`
(`Chapter7/FrameSheafTopos.lean`). So up to this equivalence `p_*` is the inclusion of `W` followed
by the restriction along the monotone map `U ↦ {V | V ≤ p⁻¹(U)}`. Both have left exact left
adjoints; for the second see `Chapter7/MonotoneCollage.lean`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open HigherToposTheory.LocalizationLeftAdjoints HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.MonotoneCollage
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Direct images of hypercomplete objects -/

set_option backward.isDefEq.respectTransparency false in
open LocalEquivalences in
private theorem isEquivalenceEdge_representedEdge_iff {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) (z : C _⦋0⦌) :
    IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e.edge)) ↔
      IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
        (SimplicialMap.homotopyEnrichmentVertex C z)) := by
  let f := SSet.yonedaEquiv.symm e.edge
  have step {a' b' : C _⦋0⦌} (e' : Edge a' b')
      (ha : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a')
      (hb : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b')
      (he' : (edgeOfSimplicialMap f).edge = e'.edge) :
      IsEquivalenceEdge (representedEdge z f) ↔ IsIso (homotopyHomPrecompose
        (homotopyEnrichmentEdge e') (SimplicialMap.homotopyEnrichmentVertex C z)) := by
    subst a' b'
    rw [← Edge.ext he', homotopyEnrichmentEdge_raw,
      ← isIso_nativePrecomposition_iff_representedEdge]
    exact isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight z f
  exact step e (edgeMap_source e) (edgeMap_target e) (Equiv.apply_symm_apply _ _)

private theorem mem_infinityConnectiveEdges {C : SSet.{u}} {a b : C _⦋0⦌} {e : Edge a b}
    (he : IsNConnective ⊤ e) :
    SSet.yonedaEquiv.symm e.edge ∈ infinityConnectiveEdges C := by
  change IsNConnective ⊤ (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)))
  rw [Equiv.apply_symm_apply]
  obtain ⟨e, rfl, rfl⟩ := e
  exact he

/-- An object equivalent to a hypercomplete object is hypercomplete. -/
theorem mem_hypercompletion_of_iso {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hx : x ∈ (hypercompletion C).obj (op ⦋0⦌)) : y ∈ (hypercompletion C).obj (op ⦋0⦌) := by
  rw [mem_hypercompletion_vertex_iff] at hx ⊢
  intro j hj
  let e := Edge.mk' (SSet.yonedaEquiv j)
  have hj' : SSet.yonedaEquiv.symm e.edge = j := Equiv.symm_apply_apply _ j
  have h₁ : IsIso (eHomWhiskerRight _ (eEdge e) (eVertex C x)) :=
    (isEquivalenceEdge_representedEdge_iff e x).1 (hj'.symm ▸ hx j hj)
  exact hj' ▸ (isEquivalenceEdge_representedEdge_iff e y).2
    (isIso_preHom_of_targetIso _ (enrichedVertexIso i))

/-- An object equivalent to a final object is final. -/
theorem isFinal_of_iso {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hx : LeanFormalizations.Quasicategories.IsFinal C x) :
    LeanFormalizations.Quasicategories.IsFinal C y := by
  have h := (SimplicialMap.isHFinal_iff_isFinal x).2 hx
  refine (SimplicialMap.isHFinal_iff_isFinal y).1 fun d ↦ ?_
  have h' := isIso_postHom (ForgetEnrichment.of _ d) (enrichedVertexIso i).hom
  exact ⟨(h d).some.ofIso (@asIso _ _ _ _ _ h')⟩

/-- Fully faithful functors reflect final objects. -/
theorem isFinal_of_isFullyFaithful {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {i : D ⟶ C}
    (hi : SimplicialMap.IsFullyFaithful i) {x : D _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsFinal C (i.app (op ⦋0⦌) x)) :
    LeanFormalizations.Quasicategories.IsFinal D x := by
  have h := (SimplicialMap.isHFinal_iff_isFinal _).2 hx
  refine (SimplicialMap.isHFinal_iff_isFinal x).1 ((SimplicialMap.isHFinal_iff
    toSimplicialGeometricHomotopyCategory x).2 fun d ↦ ?_)
  have h' := isIso_hMap_of_fullyFaithful i hi d x
  exact ⟨(h (SimplicialMap.homotopyEnrichmentVertex C (i.app (op ⦋0⦌) d))).some.ofIso
    (@asIso _ _ _ _ _ h').symm⟩

/-- Final objects are hypercomplete. -/
theorem mem_hypercompletion_of_isFinal {C : SSet.{u}} [C.Quasicategory] {t : C _⦋0⦌}
    (ht : LeanFormalizations.Quasicategories.IsFinal C t) :
    t ∈ (hypercompletion C).obj (op ⦋0⦌) := by
  rw [mem_hypercompletion_vertex_iff]
  intro j _
  have h := (SimplicialMap.isHFinal_iff_isFinal t).2 ht
  exact Eq.mp (congrArg (fun j ↦ IsEquivalenceEdge (LocalEquivalences.representedEdge t j))
    (Equiv.symm_apply_apply _ j))
    ((isEquivalenceEdge_representedEdge_iff (Edge.mk' (SSet.yonedaEquiv j)) t).2
      (isIso_of_isTerminal (h _).some (h _).some _))

/-- An `∞`-connective morphism with a hypercomplete target is a localization with respect to the
hypercomplete objects. -/
theorem IsNConnective.isLocalizationMorphism_hypercompletion {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} {e : Edge a b} (he : IsNConnective ⊤ e)
    (hb : b ∈ (hypercompletion C).obj (op ⦋0⦌)) :
    IsLocalizationMorphism (fun x ↦ LocalEquivalences.IsLocal (infinityConnectiveEdges C)
      (HomotopyCategory.objEquiv x)) (SSet.yonedaEquiv.symm e.edge) :=
  (isLocalizationMorphism_iff_isIso_precompose_edge _ e).2 ⟨(mem_hypercompletion_vertex_iff b).1 hb,
    fun z hz ↦ (isEquivalenceEdge_representedEdge_iff e z).1
      (hz _ (mem_infinityConnectiveEdges he))⟩

/-- **The direct image of a geometric morphism preserves hypercomplete objects**, because the
inverse image preserves `∞`-connective morphisms. -/
theorem GeometricMorphism.mem_hypercompletion_pushforward {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X Y) {E : X _⦋0⦌}
    (hE : E ∈ (hypercompletion X).obj (op ⦋0⦌)) :
    f.pushforward.app (op ⦋0⦌) E ∈ (hypercompletion Y).obj (op ⦋0⦌) := by
  have hX := f.sourceTopos.connectivityAmbient
  have hY := f.targetTopos.connectivityAmbient
  let := hX.quasicategory
  let := hY.quasicategory
  rw [mem_hypercompletion_vertex_iff] at hE ⊢
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 f.adjunction
  intro j hj
  let e := Edge.mk' (SSet.yonedaEquiv j)
  have he : IsNConnective ⊤ (e.map f.inverseImage) :=
    isNConnective_top_map hY hX f.adjunction f.leftExact hj
  have h := (isEquivalenceEdge_representedEdge_iff _ E).1 (hE _ (mem_infinityConnectiveEdges he))
  have h₁ (y : Y _⦋0⦌) := η.isIso_geometricHomMap hη y E
  have h₃ := unitHom_precomp η e E
  refine Eq.mp (congrArg (fun j ↦ IsEquivalenceEdge (LocalEquivalences.representedEdge _ j))
    (Equiv.symm_apply_apply _ j)) ((isEquivalenceEdge_representedEdge_iff e _).2 ?_)
  have h₄ := h₁ (Y.δ 1 (SSet.yonedaEquiv j))
  have h₅ := h₁ (Y.δ 0 (SSet.yonedaEquiv j))
  refine (isIso_comp_left_iff (η.geometricHomMap _ E) _).1 ?_
  exact h₃ ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ h h₄

/-! ### Sheafification of presheaves on lower sets -/

private theorem exists_leftAdjoint_lowerSets (P : Type (u + 1)) [Order.Frame P] [Small.{u} P] :
    ∃ (L : (ihom (nerve (LowerSet P)ᵒᵖ)).obj spaces.{u} ⟶
        (fullSubcategory _ (latticeSheafObjects P spaces.{u}) : SSet.{u + 1}))
      (N : (fullSubcategory _ (latticeSheafObjects P spaces.{u}) : SSet.{u + 1}) ⟶
        (ihom (nerve (LowerSet P)ᵒᵖ)).obj spaces.{u}),
      IsQuasicategoryLeftAdjoint L N ∧ IsLeftExact L ∧
        N ≫ (pre (nerveMap (principalLowerSet P).monotone.functor.op)).app spaces.{u} =
          (fullSubcategory _ (latticeSheafObjects P spaces.{u})).ι := by
  let : ((ihom (nerve (LowerSet P)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve Pᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (fullSubcategory _ (latticeSheafObjects P spaces.{u}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (fullSubcategory _ (fun x ↦ ∀ b, bothObjects P b x) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨η, hη⟩ := exists_isLeftExactReflection_forall_bothObjects P
  obtain ⟨L, hL, hlex, -⟩ := hη.exists_leftAdjoint
    (admitsFiniteLimits_functor _ _ admitsFiniteColimits_op_spaces)
  obtain ⟨s, hs, hsι⟩ : ∃ s : (fullSubcategory _ (fun x ↦ ∀ b, bothObjects P b x) : SSet.{u + 1}) ⟶
      (fullSubcategory _ (latticeSheafObjects P spaces.{u}) : SSet.{u + 1}),
      trivialKanFibrations s ∧ s ≫ (fullSubcategory _ (latticeSheafObjects P spaces.{u})).ι =
        (fullSubcategory _ _).ι ≫
          (pre (nerveMap (principalLowerSet P).monotone.functor.op)).app spaces.{u} := by
    let : FunctorToTypes.Small.{u} (nerve (LowerSet P)ᵒᵖ) := small_nerve_op
    let s := fullSubcategoryPre (C := spaces.{u}) (P := fun x ↦ ∀ b, bothObjects P b x)
      (Q := latticeSheafObjects P spaces.{u}) (nerveMap (principalLowerSet P).monotone.functor.op)
      fun F hF ↦ (mem_fullSubcategory_obj_zero _ _).2
        ((forall_bothObjects_iff P F).1 ((mem_fullSubcategory_obj_zero _ _).1 hF)).2
    exact ⟨s, trivialKanFibrations_restriction_of_isPointwiseRightKan (principalIso P)
      (principalIso_hom_ι P) (forall_bothObjects_iff P)
      (fun F₀ _ x ↦ exists_limit_rightCommaLink _ x _) (fullSubcategoryPre_ι _ _),
      fullSubcategoryPre_ι _ _⟩
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialKanFibrations hs
  have hs' : SimplicialMap.IsCategoricalEquivalence s :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences s).2
      (categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms]))
  refine ⟨L ≫ s, σ ≫ (fullSubcategory _ _).ι, isQuasicategoryLeftAdjoint_comp _ _ _ _ hL
    (isQuasicategoryLeftAdjoint_trivial_section hs σ hσ),
    IsKappaLeftExact.comp hlex (isLeftExact_of_isCategoricalEquivalence hs'), ?_⟩
  rw [Category.assoc, ← hsι, ← Category.assoc, hσ, Category.id_comp]

/-! ### The inverse image -/

variable {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y]

/-- The sheafification of presheaves on the lower sets of open subsets. -/
private theorem exists_sheafification_lowerSets (Y : Type (u + 1)) [TopologicalSpace Y]
    [Small.{u} Y] :
    ∃ (L : (ihom (nerve (LowerSet (Opens Y))ᵒᵖ)).obj spaces.{u} ⟶
        (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}))
      (N : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) ⟶
        (ihom (nerve (LowerSet (Opens Y))ᵒᵖ)).obj spaces.{u}),
      IsQuasicategoryLeftAdjoint L N ∧ IsLeftExact L ∧
        N ≫ (pre (nerveMap (principalLowerSet (Opens Y)).monotone.functor.op)).app spaces.{u} =
          (sheavesOfSpace Y spaces.{u}).ι := by
  have : Small.{u} (Opens Y) :=
    small_of_injective (β := Set Y) (f := fun U ↦ (U : Set Y)) SetLike.coe_injective
  rw [sheavesOfSpace, sheafObjects_eq_latticeSheafObjects Y spaces.{u}]
  exact exists_leftAdjoint_lowerSets (Opens Y)

/-- **The inverse image of sheaves of spaces.** The direct image along a continuous map `p` of small
topological spaces has a left exact left adjoint. -/
theorem exists_inverseImage_sheavesOfSpace [Small.{u} X] [Small.{u} Y] (p : C(Y, X)) :
    ∃ L : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ⟶
        (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (sheafDirectImage p spaces.{u}) ∧ IsLeftExact L := by
  have : Small.{u} (Opens X) :=
    small_of_injective (β := Set X) (f := fun U ↦ (U : Set X)) SetLike.coe_injective
  have : Small.{u} (Opens Y) :=
    small_of_injective (β := Set Y) (f := fun U ↦ (U : Set Y)) SetLike.coe_injective
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (LowerSet (Opens Y))ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let q := principalLowerSet (Opens Y)
  let m : Opens X →o LowerSet (Opens Y) := q.comp (preimageOpens p)
  obtain ⟨L, N, hLN, hL, hN⟩ := exists_sheafification_lowerSets Y
  obtain ⟨E, hE, hlex, -, -⟩ := exists_leftAdjoint_collage m
    (fun S ↦ ⟨⊤, fun V _ ↦ (le_top : V ≤ ⊤)⟩)
    fun S U V hU hV ↦ ⟨U ⊓ V, inf_le_left, inf_le_right, fun _ hW ↦
      le_inf (α := Opens Y) (hU hW) (hV hW)⟩
  have hadj := isQuasicategoryLeftAdjoint_comp _ _ _ _ hE hLN
  have h : N ≫ (pre (nerveMap m.monotone.functor.op)).app spaces.{u} =
      sheafDirectImage p spaces.{u} ≫ (sheavesOfSpace X spaces.{u}).ι := by
    have hm : nerveMap m.monotone.functor.op =
        nerveMap (preimageOpens p).monotone.functor.op ≫ nerveMap q.monotone.functor.op := rfl
    rw [sheafDirectImage_ι, hm, MonoidalClosed.pre_map, NatTrans.comp_app, ← Category.assoc, hN]
  rw [h] at hadj
  exact ⟨_, hadj.restrict, IsKappaLeftExact.comp
    (isLeftExact_sheavesOfSpace_ι X admitsFiniteColimits_op_spaces) (IsKappaLeftExact.comp hlex hL)⟩

/-- **The constant sheaf functor.** The global sections of sheaves of spaces on a small topological
space, as a functor to `spaces`, have a left exact left adjoint. -/
theorem exists_leftAdjoint_sheafEvaluation_top [Small.{u} Y] :
    ∃ L : spaces.{u} ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (sheafEvaluation spaces.{u} (⊤ : Opens Y)) ∧ IsLeftExact L := by
  have : Small.{u} (Opens Y) :=
    small_of_injective (β := Set Y) (f := fun U ↦ (U : Set Y)) SetLike.coe_injective
  let Q := PUnit.{u + 2}
  let : ((ihom (nerve Qᵒᵖ)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (LowerSet (Opens Y))ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let q := principalLowerSet (Opens Y)
  let m : Q →o LowerSet (Opens Y) := ⟨fun _ ↦ q ⊤, fun _ _ _ ↦ le_rfl⟩
  obtain ⟨L, N, hLN, hL, hN⟩ := exists_sheafification_lowerSets Y
  obtain ⟨E, hE, hlex, -, -⟩ := exists_leftAdjoint_collage m
    (fun S ↦ ⟨PUnit.unit, fun V _ ↦ (le_top : V ≤ ⊤)⟩)
    fun S _ _ hU _ ↦ ⟨PUnit.unit, le_rfl, le_rfl, hU⟩
  let v : (nerve Qᵒᵖ) _⦋0⦌ := posetOpVertex PUnit.unit
  have : ∀ d, Subsingleton ((nerve Qᵒᵖ).obj d) := fun d ↦
    ⟨fun x y ↦ ComposableArrows.ext
      (fun _ ↦ Opposite.unop_injective (Subsingleton.elim (α := PUnit.{u + 2}) _ _))
      fun _ _ ↦ Subsingleton.elim _ _⟩
  have : IsIso (evalAtVertex v spaces.{u}) := isIso_evalAtVertex_of_subsingleton v
  let e := asIso (evalAtVertex v spaces.{u})
  have hadj := isQuasicategoryLeftAdjoint_comp _ _ _ _
    (isQuasicategoryLeftAdjoint_trivial_section (trivialKanFibrations.of_isIso e.inv) e.hom
      e.hom_inv_id) (isQuasicategoryLeftAdjoint_comp _ _ _ _ hE hLN)
  have h : (N ≫ (pre (nerveMap m.monotone.functor.op)).app spaces.{u}) ≫ e.hom =
      sheafEvaluation spaces.{u} (⊤ : Opens Y) := by
    have hv : (nerveMap m.monotone.functor.op).app (op ⦋0⦌) v =
        (nerveMap q.monotone.functor.op).app (op ⦋0⦌) (posetOpVertex ⊤) := ComposableArrows.ext₀ rfl
    rw [sheafEvaluation, ← hN, asIso_hom, Category.assoc, Category.assoc, evalAtVertex_pre,
      evalAtVertex_pre, hv]
  rw [h] at hadj
  exact ⟨_, hadj, IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)) (IsKappaLeftExact.comp hlex hL)⟩

/-- **The geometric morphism `p_* : Shv(Y) ⟶ Shv(X)`** of a continuous map `p : Y ⟶ X` of small
topological spaces. -/
@[expose] def geometricMorphismOfContinuousMap [Small.{u} X] [Small.{u} Y] (p : C(Y, X)) :
    GeometricMorphism.{u, u + 1} (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) where
  sourceTopos := isInfinityTopos_sheavesOfSpace Y
  targetTopos := isInfinityTopos_sheavesOfSpace X
  pushforward := sheafDirectImage p spaces.{u}
  inverseImage := (exists_inverseImage_sheavesOfSpace p).choose
  adjunction := (exists_inverseImage_sheavesOfSpace p).choose_spec.1
  leftExact := (exists_inverseImage_sheavesOfSpace p).choose_spec.2

@[simp]
theorem geometricMorphismOfContinuousMap_pushforward [Small.{u} X] [Small.{u} Y] (p : C(Y, X)) :
    (geometricMorphismOfContinuousMap p).pushforward = sheafDirectImage p spaces.{u} := rfl

/-- The direct image along a continuous map preserves hypercomplete sheaves of spaces. -/
theorem mem_hypercompletion_sheafDirectImage [Small.{u} X] [Small.{u} Y] (p : C(Y, X))
    {E : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hE : E ∈ (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})).obj (op ⦋0⦌)) :
    (sheafDirectImage p spaces.{u}).app (op ⦋0⦌) E ∈
      (hypercompletion (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).obj (op ⦋0⦌) :=
  (geometricMorphismOfContinuousMap p).mem_hypercompletion_pushforward hE

end

end HigherToposTheory
