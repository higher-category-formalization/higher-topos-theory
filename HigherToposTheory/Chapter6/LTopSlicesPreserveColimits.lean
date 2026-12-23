module

public import HigherToposTheory.Chapter6.LTopSliceFunctor
public import HigherToposTheory.Chapter6.OvercategoryLifts
public import HigherToposTheory.Chapter6.ClassifierFiberEquivalences
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresheafRightAdjoints
import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import HigherToposTheory.Chapter6.ConservativeLimitLegs
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.LTopLimitReflection
import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter6.UniversalColimitsClassifier
import HigherToposTheory.Chapter6.UniversalColimitsUnconditional
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter6.ConservativeLimitLegs
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# The slices of an ∞-topos as a functor to `(LTopᵒᵖ)_{/X}`

This file proves HTT Proposition 6.3.5.14. Let `X` be an ∞-topos.

* `IsSliceFunctor` says that a functor `X ⟶ (LTopᵒᵖ)_{/X}` is the functor `V ↦ X_{/V}` of HTT Remark
  6.3.5.10: it classifies the Cartesian fibration `Fun(Δ¹, X) ⟶ X`, and the structure morphism of
  `X_{/V}` is the inverse image functor `X ⟶ X_{/V}`.
* `IsInfinityTopos.exists_isSliceFunctor`: such a functor exists.
* `IsSliceFunctor.preservesSmallColimits`: every such functor preserves small colimits.

The projection `(LTopᵒᵖ)_{/X} ⟶ LTopᵒᵖ` detects colimits, and so does the inclusion of `LTopᵒᵖ` in
`Cat∞ᵒᵖ`. The composite functor `X ⟶ Cat∞ᵒᵖ` classifies the Cartesian fibration, so it preserves
small colimits by HTT Theorem 6.1.3.9. The structure morphisms come from a final object `t` of `X`:
the classifying functor sends `V ⟶ t` to the pullback functor `X_{/t} ⟶ X_{/V}`, and `X_{/t}` is
equivalent to `X`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private def opOpComparison {C : SSet.{v}} (A : C.Subcomplex) :
    (A.op : SSet.{v}).op ⟶ (A : SSet.{v}) :=
  Subcomplex.lift (opFunctor.map A.op.ι ≫ (opFunctorCompOpFunctorIso.app C).hom) (by
    rintro ⟨n⟩ _ ⟨x, rfl⟩
    exact (opObjEquiv x).property)

private theorem isIso_opOpComparison {C : SSet.{v}} (A : C.Subcomplex) :
    IsIso (opOpComparison A) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((opOpComparison A).app n) := by
    rw [isIso_iff_bijective]
    refine ⟨fun x y h ↦ ?_, fun x ↦ ⟨opObjEquiv.symm ⟨opObjEquiv.symm x.val, x.property⟩, rfl⟩⟩
    exact opObjEquiv.injective (Subtype.ext (opObjEquiv.injective (congrArg Subtype.val h)))
  exact NatIso.isIso_of_isIso_app _

private theorem quasicategory_of_isIso {C D : SSet.{v}} [C.Quasicategory] (f : C ⟶ D) [IsIso f] :
    D.Quasicategory where
  hornFilling' _ _ σ₀ h₀ hₙ := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h₀ hₙ (σ₀ ≫ inv f)
    exact ⟨σ ≫ f, by rw [← Category.assoc, ← hσ, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]⟩

/-- `LTopᵒᵖ` is an ∞-category. -/
theorem quasicategory_LTopOp : (LTop.{u}.op : SSet.{u + 2}).Quasicategory := by
  have := isIso_opOpComparison LTop.{u}
  have : (LTop.{u}.op : SSet.{u + 2}).op.Quasicategory :=
    quasicategory_of_isIso (inv (opOpComparison LTop.{u}))
  have : (LTop.{u}.op : SSet.{u + 2}).op.op.Quasicategory := quasicategory_op
  exact @quasicategory_of_isIso _ _ this
    (opFunctorCompOpFunctorIso.app (LTop.{u}.op : SSet.{u + 2})).hom inferInstance

/-- A cone in `LTopᵒᵖ` is a colimit cone if its image in `Cat∞ᵒᵖ` is one. -/
theorem isColimitDiagram_LTopOp_of_isColimitDiagram {K : SSet.{u + 2}}
    (q : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u}.op : SSet.{u + 2}))
    (h : IsColimitDiagram (q ≫ LTop.{u}.op.ι)) : IsColimitDiagram q := by
  have := quasicategory_LTopOp.{u}
  have : (LTop.{u}.op : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have : (catInfinity.{u + 1}.op : SSet.{u + 2}).Quasicategory := quasicategory_op
  have : (catInfinity.{u + 1}.op : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have := isIso_opOpComparison LTop.{u}
  have h' := (isColimitDiagram_iff_isLimitDiagram_opposite _).1 h
  rw [isColimitDiagram_iff_isLimitDiagram_opposite,
    ← isLimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (opOpComparison LTop.{u}))]
  apply isLimitDiagram_LTop_of_isLimitDiagram_catInfinity
  have : ((opFunctor ⋙ opFunctor).obj catInfinity.{u + 1}).Quasicategory :=
    ‹catInfinity.{u + 1}.op.op.Quasicategory›
  have : ((𝟭 SSet).obj catInfinity.{u + 1}).Quasicategory :=
    inferInstanceAs catInfinity.{u + 1}.Quasicategory
  have h'' := (isLimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso
      (opFunctorCompOpFunctorIso.app catInfinity.{u + 1}).hom) _).2 h'
  have he : (oppositeCoconeDiagram q ≫ opOpComparison LTop.{u}) ≫ LTop.{u}.ι =
      oppositeCoconeDiagram (q ≫ LTop.{u}.op.ι) ≫
        (opFunctorCompOpFunctorIso.app catInfinity.{u + 1}).hom := by
    rw [oppositeCoconeDiagram_postcomp, Category.assoc, Category.assoc]
    rfl
  exact he ▸ h''

/-- Let the functor `χ' : T ⟶ LTopᵒᵖ` have the composite `χ` with `LTopᵒᵖ ⊆ Cat∞ᵒᵖ`, and let `G` be
a lift of `χ'` to `(LTopᵒᵖ)_{/y}`. If `χ` preserves small colimits, then so does `G`. -/
theorem preservesSmallColimits_of_lift {T : SSet.{u + 2}}
    {χ : T ⟶ ambientOppositeCatInfinity.{u + 1}} (h : PresheafAmbient.PreservesSmallColimits.{u} χ)
    {y : (LTop.{u}.op : SSet.{u + 2}) _⦋0⦌}
    (G : T ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ LTop.{u}.op))
    (hG : (G ≫ simplicialOvercategoryProjection (SSet.const y)) ≫ LTop.{u}.op.ι ≫
      catInfinity.oppositeIso.{u + 1}.hom = χ) :
    PresheafAmbient.PreservesSmallColimits.{u} G := by
  intro K _ q hq
  have := quasicategory_LTopOp.{u}
  have : catInfinity.{u + 1}.op.Quasicategory := quasicategory_op
  have : ambientOppositeCatInfinity.{u + 1}.Quasicategory :=
    inferInstance
  have h₁ := h q hq
  apply isColimitDiagram_of_isColimitDiagram_comp_projection
  apply isColimitDiagram_LTopOp_of_isColimitDiagram
  rw [← isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso catInfinity.oppositeIso.{u + 1}.hom)]
  subst hG
  exact h₁

/-! ### Objects and morphisms of `LTopᵒᵖ` -/

open LeftExactInfinityCategories

/-- The ∞-topos that an object of `LTopᵒᵖ` is. -/
abbrev LTopOpObject (y : (LTop.{u}.op : SSet.{u + 2}) _⦋0⦌) : SSet.{u + 1} :=
  (catInfinity.vertexEquiv (opObjEquiv y.1)).1

/-- The inverse image functor `z ⟶ y` of a morphism `y ⟶ z` of `LTopᵒᵖ`. -/
@[expose] def LTopOpFunctor {y z : (LTop.{u}.op : SSet.{u + 2}) _⦋0⦌} (c : Edge y z) :
    LTopOpObject z ⟶ LTopOpObject y :=
  edgeFunctor (edgeOfOpEdge (c.map LTop.{u}.op.ι))

/-- An ∞-topos `X`, as an object of `LTopᵒᵖ`. -/
def toposVertex {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    (LTop.{u}.op : SSet.{u + 2}) _⦋0⦌ :=
  ⟨opObjEquiv.symm (catInfinity.vertexEquiv.symm ⟨X, hX.quasicategory_ambient⟩), by
    change opObjEquiv (opObjEquiv.symm _) ∈ LTop.{u}.obj (op ⦋0⦌)
    rw [Equiv.apply_symm_apply, mem_LTop_vertex_iff]
    exact (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ IsInfinityTopos.{u, u + 1} C.1)
      (catInfinity.vertexEquiv.apply_symm_apply _)).mpr hX⟩

/-- The ∞-topos that `toposVertex hX` is, is `X`. -/
theorem LTopOpObject_toposVertex {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    LTopOpObject (toposVertex hX) = X := by
  dsimp only [LTopOpObject, toposVertex]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Every functor that is a morphism of `LTop` is the inverse image functor of a morphism of
`LTopᵒᵖ`. -/
private theorem exists_edge_LTopOpFunctor_eq {y z : (LTop.{u}.op : SSet.{u + 2}) _⦋0⦌}
    (f : LTopOpObject z ⟶ LTopOpObject y) (hf : IsLTopMorphism.{u} f) :
    ∃ c : Edge y z, LTopOpFunctor c = f := by
  obtain ⟨e, he, -⟩ := exists_edge_edgeFunctor_eq (x := opObjEquiv z.1) (y := opObjEquiv y.1) f
  have hmem : e.edge ∈ LTop.{u}.obj (op ⦋1⦌) :=
    edge_mem_LTop e z.2 y.2 (by rw [he]; exact hf)
  have hδ (i : Fin 2) : opObjEquiv (catInfinity.{u + 1}.op.δ i.rev (opObjEquiv.symm e.edge)) =
      catInfinity.{u + 1}.δ i e.edge :=
    (δ_opObjEquiv (Y := catInfinity.{u + 1}) (opObjEquiv.symm e.edge) i).symm
  let c : Edge y z := Edge.mk ⟨opObjEquiv.symm e.edge, hmem⟩
    (Subtype.ext (opObjEquiv.injective ((hδ 0).trans e.tgt_eq)))
    (Subtype.ext (opObjEquiv.injective ((hδ 1).trans e.src_eq)))
  refine ⟨c, ?_⟩
  have hc : edgeOfOpEdge (c.map LTop.{u}.op.ι) = e := Edge.ext rfl
  exact (congrArg edgeFunctor hc).trans he

private theorem δ_opObjEquiv_two {Y : SSet.{v}} (τ : Y.op _⦋2⦌) (i : Fin 3) :
    Y.δ i (opObjEquiv τ) = opObjEquiv (Y.op.δ i.rev τ) := by
  change Y.map (SimplexCategory.δ i).op (opObjEquiv τ) =
    opObjEquiv (Y.op.map (SimplexCategory.δ i.rev).op τ)
  rw [SSet.op_map, Equiv.apply_symm_apply, Quiver.Hom.unop_op, SimplexCategory.rev_map_δ,
    Fin.rev_rev]

/-- Composition of morphisms of `LTopᵒᵖ` and of their inverse image functors. -/
private theorem areHomotopic_LTopOpFunctor {x y z : (LTop.{u}.op : SSet.{u + 2}) _⦋0⦌}
    (a : Edge x y) (b : Edge y z) (c : Edge x z)
    (h : haveI := quasicategory_LTopOp.{u}; homMk a ≫ homMk b = homMk c) :
    AreHomotopic (LTopOpFunctor c) (LTopOpFunctor b ≫ LTopOpFunctor a) := by
  have := quasicategory_LTopOp.{u}
  obtain ⟨s⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
  let σ : catInfinity.{u + 1} _⦋2⦌ := opObjEquiv s.simplex.1
  have hδ (i : Fin 3) : catInfinity.{u + 1}.δ i σ =
      opObjEquiv (((LTop.{u}.op : SSet.{u + 2}).δ i.rev s.simplex).1) :=
    δ_opObjEquiv_two (Y := catInfinity.{u + 1}) s.simplex.1 i
  exact areHomotopic_edgeFunctor_of_compStruct (Edge.CompStruct.mk σ
    ((hδ 2).trans (congrArg (fun τ ↦ opObjEquiv τ.1) s.d₀))
    ((hδ 0).trans (congrArg (fun τ ↦ opObjEquiv τ.1) s.d₂))
    ((hδ 1).trans (congrArg (fun τ ↦ opObjEquiv τ.1) s.d₁)))

/-! ### The slices of an ∞-topos -/

open EtaleSliceFibration (isCartesianFibration_targetEval
  exists_leftAdjoint_slicewiseEquivalence_slicePullback exists_etaleEquivalence_sliceOverFinal
  categoricalEquivalences_targetEvalFiber_comparison)

/-- The inverse image functor of a morphism `U ⟶ t` in terms of slices. -/
private theorem exists_slice_factorization {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ (LTop.{u}.op : SSet.{u + 2})}
    {w : ∀ s : X _⦋0⦌, pullback (arrowEndpoint X 1) (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
      LTopOpObject (χ.app (op ⦋0⦌) (ULift.up s))}
    (hw : ∀ s, categoricalEquivalences (w s))
    (h : ∀ (e : (Δ[1] : SSet.{u + 1}) ⟶ X)
      (g : pullback (arrowEndpoint X 1) (edgeEndpointPoint e 1) ⟶
        pullback (arrowEndpoint X 1) (edgeEndpointPoint e 0)),
      (IntervalCorrespondence.ofEdge (arrowEndpoint X 1) e).IsAssociatedRight g →
        ∀ a : Edge (X := (SSet.uliftFunctor.{u + 2, u + 1}).obj X) (ULift.up (edgeVertex e 0))
          (ULift.up (edgeVertex e 1)), a.edge = ULift.up (SSet.yonedaEquiv e) →
          AreHomotopic (g ≫ w (edgeVertex e 0)) (w (edgeVertex e 1) ≫ LTopOpFunctor (a.map χ)))
    {U t : X _⦋0⦌}
    (a : Edge (X := (SSet.uliftFunctor.{u + 2, u + 1}).obj X) (ULift.up U) (ULift.up t))
    {σ : X ⟶ simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hσ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection (SSet.const t)) σ) :
    ∃ (r : X ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (w' : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
        LTopOpObject (χ.app (op ⦋0⦌) (ULift.up U))),
      IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection (SSet.const U)) r ∧
        categoricalEquivalences w' ∧
        AreHomotopic ((σ ≫ overcategoryToFixedTargetArrowFiber (SSet.const t) ≫ w t) ≫
          LTopOpFunctor (a.map χ)) (r ≫ w') := by
  have := hX.quasicategory_ambient
  have hC := isCartesianFibration_targetEval hX
  obtain ⟨e, rfl, rfl, ha⟩ := exists_eq_uliftEdge a
  have (C : SmallQuasicategory.{u + 1}) : C.1.Quasicategory := C.2
  obtain ⟨g, hg⟩ := exists_slicePullbackFunctor hC e
  obtain ⟨g', hg'⟩ := (IntervalCorrespondence.ofEdge (arrowEndpoint X 1) e).exists_isAssociatedRight
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ e) hC)
  obtain ⟨f, hf, -, hf'⟩ := exists_leftAdjoint_slicewiseEquivalence_slicePullback hX e hg
  refine ⟨σ ≫ g, overcategoryToFixedTargetArrowFiber _ ≫ w _,
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ hf hσ).of_areHomotopic_left hf',
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_targetEvalFiber_comparison hX _) (hw _), ?_⟩
  have h₁ := areHomotopic_slicePullback_arrowPullback hC e g hg g' hg'
  have h₂ := h e g' hg' a ha
  have h₃ := (h₁.comp_right (w (edgeVertex e 0))).comp_left σ
  have h₄ := h₂.comp_left (σ ≫ overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e 1))
  simp only [Category.assoc] at h₃ h₄ ⊢
  exact h₄.symm.trans h₃.symm

/-- A functor `G : X ⟶ (LTopᵒᵖ)_{/X}` for an ∞-topos `X`, defined on the lift of `X` to a larger
universe, is a *slice functor* if it is the functor `V ↦ X_{/V}` of HTT Proposition 6.3.5.14:

* the composite of `G` with `(LTopᵒᵖ)_{/X} ⟶ LTopᵒᵖ ⊆ Cat∞ᵒᵖ` classifies the Cartesian fibration
  `Fun(Δ¹, X) ⟶ X`, `(U ⟶ V) ↦ V`;
* for every object `V` of `X` there is an equivalence `w` of `X_{/V}` with the ∞-topos `G(V)` such
  that the structure functor `X ⟶ G(V)` is homotopic to the composite of `w` with a right adjoint of
  the projection `X_{/V} ⟶ X`.

The equivalences `w` are part of the claim. The proof chooses them by means of the classification of
the Cartesian fibration, since the fibers of the fibration are equivalent, not equal, to the values
of a classifying functor. -/
structure IsSliceFunctor {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (G : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ simplicialOvercategory
      (SSet.const (toposVertex hX) : (Δ[0] : SSet.{u + 2}) ⟶ LTop.{u}.op)) : Prop where
  classifies : ClassifiesCartesianFibration (arrowEndpoint X 1)
    ((G ≫ simplicialOvercategoryProjection (SSet.const (toposVertex hX))) ≫ LTop.{u}.op.ι ≫
      catInfinity.oppositeIso.{u + 1}.hom)
  exists_equivalence : ∀ V : X _⦋0⦌,
    ∃ (r : X ⟶ simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (w : simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
        LTopOpObject ((simplicialOvercategoryProjection (SSet.const (toposVertex hX))).app
          (op ⦋0⦌) (G.app (op ⦋0⦌) (ULift.up V)))),
      IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection (SSet.const V)) r ∧
        categoricalEquivalences w ∧
        AreHomotopic (eqToHom (LTopOpObject_toposVertex hX).symm ≫
          LTopOpFunctor (overStructureEdge (G.app (op ⦋0⦌) (ULift.up V)))) (r ≫ w)

/-- Every functor `χ` that classifies the Cartesian fibration `Fun(Δ¹, X) ⟶ X` of an ∞-topos `X`
comes from a slice functor `X ⟶ (LTopᵒᵖ)_{/X}`. -/
theorem IsInfinityTopos.exists_isSliceFunctor_of_classifies {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    {χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ ambientOppositeCatInfinity.{u + 1}}
    (hχ : ClassifiesCartesianFibration (arrowEndpoint X 1) χ) :
    ∃ G : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ simplicialOvercategory
        (SSet.const (toposVertex hX) : (Δ[0] : SSet.{u + 2}) ⟶ LTop.{u}.op),
      IsSliceFunctor hX G ∧
        (G ≫ simplicialOvercategoryProjection (SSet.const (toposVertex hX))) ≫ LTop.{u}.op.ι ≫
          catInfinity.oppositeIso.{u + 1}.hom = χ := by
  have := hX.quasicategory_ambient
  have := quasicategory_LTopOp.{u}
  have (C : SmallQuasicategory.{u + 1}) : C.1.Quasicategory := C.2
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).Quasicategory :=
    (quasicategory_ulift_iff X).2 ‹_›
  obtain ⟨χ', hχ'⟩ := hX.factorsThroughLTopOp hχ
  obtain ⟨t, ht⟩ := hX.connectivityAmbient.exists_isFinal
  obtain ⟨φ, -, -, hφ, hσ, -⟩ := exists_etaleEquivalence_sliceOverFinal hX ht
  have hψ : ClassifiesCartesianFibration (arrowEndpoint X 1)
      ((χ' ≫ LTop.{u}.op.ι) ≫ catInfinity.oppositeIso.{u + 1}.hom) := by
    rw [Category.assoc, hχ']
    exact hχ
  obtain ⟨w, hw, h⟩ := hψ.exists_fiberEquivalences_op
  let f : X ⟶ LTopOpObject (χ'.app (op ⦋0⦌) (ULift.up t)) :=
    φ.inverseImage ≫ overcategoryToFixedTargetArrowFiber (SSet.const t) ≫ w t
  have hf : categoricalEquivalences f :=
    categoricalEquivalences.comp_mem _ _ hφ (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_targetEvalFiber_comparison hX t) (hw t))
  obtain ⟨e, he⟩ := exists_edge_LTopOpFunctor_eq
    (y := χ'.app (op ⦋0⦌) (ULift.up t)) (z := toposVertex hX)
    (eqToHom (LTopOpObject_toposVertex hX) ≫ f)
    (isLTopMorphism_of_categoricalEquivalence (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso _) hf))
  obtain ⟨G, hG, hs⟩ := exists_lift_simplicialOvercategory χ' (isFinal_uliftFunctor ht) e
  refine ⟨G, ⟨by rwa [hG, hχ'], fun V ↦ ?_⟩, by rw [hG, hχ']⟩
  obtain ⟨a, c, hc, hac⟩ := hs (ULift.up V)
  obtain ⟨r, w', hr, hw', hrw⟩ := exists_slice_factorization hX (χ := χ') hw h a hσ
  have hcomp := areHomotopic_LTopOpFunctor (a.map χ') e c hac
  rw [he] at hcomp
  have hcomp' := hcomp.comp_left (eqToHom (LTopOpObject_toposVertex hX).symm)
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hcomp'
  subst hG
  have hcE : c = overStructureEdge (G.app (op ⦋0⦌) (ULift.up V)) := Edge.ext hc
  subst hcE
  exact ⟨r, w', hr, hw', hcomp'.trans hrw⟩

/-- **HTT Proposition 6.3.5.14**, the functor. For an ∞-topos `X` there is a slice functor
`X ⟶ (LTopᵒᵖ)_{/X}`, `V ↦ X_{/V}`. -/
theorem IsInfinityTopos.exists_isSliceFunctor {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ G : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ simplicialOvercategory
        (SSet.const (toposVertex hX) : (Δ[0] : SSet.{u + 2}) ⟶ LTop.{u}.op),
      IsSliceFunctor hX G := by
  obtain ⟨χ, hχ⟩ := exists_classifiesCartesianFibration (isCartesianFibration_targetEval hX)
  obtain ⟨G, hG, -⟩ := hX.exists_isSliceFunctor_of_classifies hχ
  exact ⟨G, hG⟩

/-- **HTT Proposition 6.3.5.14.** Let `X` be an ∞-topos. The functor `X ⟶ (LTopᵒᵖ)_{/X}` that sends
`V` to the slice `X_{/V}` preserves small colimits. -/
theorem IsSliceFunctor.preservesSmallColimits {X : SSet.{u + 1}}
    {hX : IsInfinityTopos.{u, u + 1} X}
    {G : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ simplicialOvercategory
      (SSet.const (toposVertex hX) : (Δ[0] : SSet.{u + 2}) ⟶ LTop.{u}.op)}
    (hG : IsSliceFunctor hX G) :
    PresheafAmbient.PreservesSmallColimits.{u, u + 2} G :=
  have : X.Quasicategory := hX.quasicategory_ambient
  preservesSmallColimits_of_lift
    (hG.classifies.preservesSmallColimits_of_descent.{u, u + 1} hX.admitsSmallColimits
      fun _ _ _ h₁ h₂ ↦ hX.isColimitDiagram_iff_isCartesianTransformation h₁ h₂) G rfl

end

end HigherToposTheory
