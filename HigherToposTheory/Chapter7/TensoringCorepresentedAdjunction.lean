module

public import HigherToposTheory.Chapter5.SmallProjectiveObjects
public import HigherToposTheory.Chapter7.ToposSpaceTensoring

import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentCartesianProduct
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjointFunctorPairings
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.Presheaves
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter6.InfinityToposSmallSetLocalization
import all HigherToposTheory.Chapter6.LeftFibrationUniqueness
import all HigherToposTheory.Chapter7.ToposSpaceTensoring

/-!
# The tensoring left adjoint of a corepresented functor (HTT Lemma 7.3.3.7)

Formalization of **HTT Lemma 7.3.3.7** (Lurie, *Higher Topos Theory*, April 9, 2017,
[PDF p. 784](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=784), printed p. 766).

Let `X` be an ∞-topos, let `p : X ⟶ S` be a geometric morphism with inverse image `p^*`, and let `⊗`
be a space tensoring for `p^*` (HTT Notation 7.3.3.6, `ToposSpaceTensoring.IsTensoringCone`). Let
`g : X ⟶ S` be a functor corepresented by an object `x ∈ X`, let `C` be a small simplicial set and
let `G : P(C; X) ⟶ P(C)` be composition with `g`. Then the functor
`F = x̲ ⊗_C id_{P(C)} : P(C) ⟶ P(C; X)`, where `x̲` is the constant presheaf with value `x`, is left
adjoint to `G` (`isQuasicategoryLeftAdjoint_presheavesTensorLeft`).

## Proof

The printed proof reduces to `C = Δ⁰` and uses that both functors are computed pointwise; here
`F` is literally the postcomposition with `F₀ = x ⊗ - : S ⟶ X`
(`tensorLeft_presheavesTensoring_constPresheafWith`), and postcomposition preserves adjunctions.

For `C = Δ⁰` the book obtains a right adjoint from the adjoint functor theorem (Corollary 5.5.2.9).
Here the right adjoint `G₀` comes from HTT Corollary 5.2.6.5 instead, applied to `F₀` read as a
colimit-preserving functor on `P(Δ⁰) ≅ S`. As in the book, it remains to identify `G₀` with `g`.
For any adjunction `f ⊣ G₀`, the functor `Map(f(c), -)` is `Map(c, G₀(-))`
(`IsQuasicategoryLeftAdjoint.areHomotopic_printedCovariantYonedaRestriction`). For `c = *` the
functor `Map_S(*, -)` is the identity of `S`
(`areHomotopic_printedCovariantYonedaRestriction_point`), so `G₀` is corepresented by
`F₀(*) = x ⊗ * ≃ x`. Two functors corepresented by equivalent objects are equivalent, so `g ≃ G₀`
and `F₀ ⊣ g`.

As a by-product, the identity of `S` is corepresented by the one-point space
(`isCorepresentedInSmallSpaces_id`).

## Differences from the book

`C` may be any simplicial set in the original universe. The statement holds for every space
tensoring cone of every geometric morphism `p : X ⟶ S`, not only for a chosen one.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal leftFibrations)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification (IsHoProduct)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Covariant Yoneda functors -/

/-- The covariant functor `Map_K(x, -)` is the presheaf on `Kᵒᵖ` represented by `x`, restricted
along `K ≅ (Kᵒᵖ)ᵒᵖ`. -/
theorem printedCovariantYonedaRestriction_eq_map_printedYonedaPresheaf {K : SSet.{u}}
    (x : K _⦋0⦌) :
    printedCovariantYonedaRestriction x =
      (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctorCompOpFunctorIso.app K).inv ≫
        printedYonedaPresheaf (SSet.opObjEquiv.symm x : K.op _⦋0⦌) := by
  rw [printedYonedaPresheaf_eq_mappingSpaceDiagram, map_mappingSpaceDiagram, SSet.comp_const]
  erw [Category.comp_id]
  unfold printedCovariantYonedaRestriction
  rw [printedYonedaMap_eq_mappingSpaceDiagram, map_mappingSpaceDiagram]
  exact congrArg₂ mappingSpaceDiagram (CartesianMonoidalCategory.lift_fst _ _)
    (CartesianMonoidalCategory.lift_snd _ _)

/-- **Corepresentability through an adjunction.** If `f : C ⟶ D` is left adjoint to `g`, then for
every object `c` the functor `Map_D(f(c), -)` is `Map_C(c, g(-))`. -/
theorem IsQuasicategoryLeftAdjoint.areHomotopic_printedCovariantYonedaRestriction
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) (c : C _⦋0⦌) :
    AreHomotopic (printedCovariantYonedaRestriction (f.app (Opposite.op ⦋0⦌) c))
      ((SSet.uliftFunctor.{u + 1, u}).map g ≫ printedCovariantYonedaRestriction c) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : D.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have h₂ := h.op.areHomotopic_printedYonedaPresheaf (SSet.opObjEquiv.symm c : C.op _⦋0⦌)
  have hc : (opFunctor.map f).app (Opposite.op ⦋0⦌) (SSet.opObjEquiv.symm c) =
      SSet.opObjEquiv.symm (f.app (Opposite.op ⦋0⦌) c) := rfl
  rw [hc] at h₂
  have hnat : (SSet.opFunctorCompOpFunctorIso.app D).inv ≫ opFunctor.map (opFunctor.map g) =
      g ≫ (SSet.opFunctorCompOpFunctorIso.app C).inv :=
    (SSet.opFunctorCompOpFunctorIso.inv.naturality g).symm
  rw [printedCovariantYonedaRestriction_eq_map_printedYonedaPresheaf,
    printedCovariantYonedaRestriction_eq_map_printedYonedaPresheaf]
  refine (h₂.symm.comp_left (L.map (SSet.opFunctorCompOpFunctorIso.app D).inv)).trans ?_
  rw [← Category.assoc, ← L.map_comp, hnat, L.map_comp, Category.assoc]
  exact AreHomotopic.refl _

/-- The one-point space, as a vertex of `spaces`. -/
abbrev pointSpace : spaces.{u} _⦋0⦌ := spaces.ofKan onePointSpace.{u}

private theorem onePointSpaceVertex_eq_const :
    onePointSpaceVertex.{u} = SSet.const pointSpace.{u} :=
  (spaces.yonedaEquiv_symm_ofKan onePointSpace).symm

/-- **The functor `Map_S(*, -)` is the identity of `S`.** The covariant Yoneda functor of the
one-point space is the inclusion of the small spaces in the large ones. -/
theorem areHomotopic_printedCovariantYonedaRestriction_point :
    AreHomotopic (printedCovariantYonedaRestriction pointSpace.{u})
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (𝟙 spaces.{u}) ≫ spacesValueUniverseLift.{u}) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  apply areHomotopic_of_leftFibrationCovariantZigzag
  refine Relation.EqvGen.trans _ _ _
    (printedCovariantYonedaRestriction_pointUnder_zigzag pointSpace.{u}) ?_
  let e₁ : Over.mk (simplicialUndercategoryProjection
      (SSet.const (ULift.up pointSpace.{u}) : (Δ[0] : SSet.{u + 2}) ⟶ U.obj spaces.{u})) ≅
      (Over.post U).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const pointSpace.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))) :=
    (Over.isoMk (liftedPointUnderIso' pointSpace.{u})
      (liftedPointUnderIso'_projection pointSpace.{u})).symm
  have hpt : Over.mk (simplicialUndercategoryProjection
      (SSet.const pointSpace.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) =
      Over.mk pointedSpacesProjection.{u} := by
    rw [pointedSpacesProjection, onePointSpaceVertex_eq_const]
  let e₂ := (Over.post U).mapIso (eqToIso hpt ≪≫ ((Over.pullbackId).app _).symm)
  let e₃ := pointedSpacesValueUniverseLiftPullbackIso.{u} (𝟙 spaces.{u})
  refine LeftFibrationCovariantZigzag.of_iso (e₁ ≪≫ e₂ ≪≫ e₃) ?_
  exact leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    leftFibrations_pointedSpacesProjection

/-- The identity of `S` is corepresented by the one-point space. -/
theorem isCorepresentedInSmallSpaces_id :
    IsCorepresentedInSmallSpaces pointSpace.{u} (𝟙 spaces.{u}) :=
  areHomotopic_printedCovariantYonedaRestriction_point.symm

end

namespace ToposSpaceTensoring

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Every object `x` of an ∞-topos corepresents a functor to small spaces, so the hypothesis of
HTT Lemma 7.3.3.7 can always be met. -/
theorem _root_.HigherToposTheory.IsInfinityTopos.exists_isCorepresentedInSmallSpaces
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (x : X _⦋0⦌) :
    ∃ g : X ⟶ spaces.{u}, IsCorepresentedInSmallSpaces x g := by
  have := hX.quasicategory_ambient
  exact (exists_isCorepresentedInSmallSpaces_iff x).2 fun y ↦ hX.isLocallySmallQuasicategory x y

/-! ### The case `C = Δ⁰` -/

private theorem binaryProducts_of_geometricMorphism {X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X spaces.{u}) (d : binaryProductShape.{u + 1} ⟶ X) :
    ∃ c' : simplicialLeftCone binaryProductShape.{u + 1} ⟶ X,
      simplicialLeftConeDiagram.app binaryProductShape.{u + 1} ≫ c' = d ∧ IsLimitDiagram c' := by
  obtain ⟨c', hc'⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
    p.sourceTopos.admitsFiniteColimits_op binaryProductShape.{u + 1} d
  exact ⟨(simplicialOvercategoryVertexEquiv d c').val,
    (simplicialOvercategoryVertexEquiv d c').property,
    (isInfinityLimit_iff_isLimitDiagram d c').1 hc'⟩

private theorem isIso_of_isHoProduct_of_isTerminal {C : SSet.{u}} {x a b : C _⦋0⦌}
    {pr₁ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk a}
    {pr₂ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk b} (h : IsHoProduct pr₁ pr₂)
    (hb : IsTerminal (HomotopyCategory.mk b)) : IsIso pr₁ := by
  obtain ⟨s, hs⟩ := (h a).2 (𝟙 _, hb.from _)
  have hs₁ : s ≫ pr₁ = 𝟙 _ := congrArg Prod.fst hs
  refine ⟨s, ?_, hs₁⟩
  apply (h x).1
  refine Prod.ext ?_ (hb.hom_ext _ _)
  change (pr₁ ≫ s) ≫ pr₁ = 𝟙 _ ≫ pr₁
  rw [Category.assoc, hs₁, Category.comp_id, Category.id_comp]

/-- `x ⊗ * ≃ x`: the tensor of an object with the one-point space is the object itself. -/
theorem IsTensoringCone.nonempty_iso_tensorLeft_point {X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X spaces.{u})
    {c : simplicialLeftCone binaryProductShape.{u + 1} ⟶
      functorSimplicialSet (X ⊗ spaces.{u}) X}
    (hc : IsTensoringCone p.inverseImage c) (x : X _⦋0⦌) :
    Nonempty (HomotopyCategory.mk ((tensorLeft (tensoringFunctor c) x).app (op ⦋0⦌) pointSpace.{u})
      ≅ HomotopyCategory.mk x) := by
  have := p.sourceTopos.quasicategory_ambient
  have hFin : IsFinal X (p.inverseImage.app (op ⦋0⦌) pointSpace.{u}) :=
    p.leftExact.isFinal_image isFinal_onePointSpace
  obtain ⟨hT⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin).isTerminal_homotopyCategory
  have hprod := hc.isHoProduct_eval (binaryProducts_of_geometricMorphism p) x pointSpace.{u}
  have := isIso_of_isHoProduct_of_isTerminal hprod hT
  have hEq : (tensorLeft (tensoringFunctor c) x).app (op ⦋0⦌) pointSpace.{u} =
      (tensoringFunctor c).app (op ⦋0⦌) (x, pointSpace.{u}) := by
    change (tensoringFunctor c).app (op ⦋0⦌)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x, pointSpace.{u}) = _
    rw [SimplexCategory.const_eq_id, op_id, X.map_id_apply]
  rw [hEq]
  exact ⟨asIso (homMk (leftProjectionEdge hc x pointSpace.{u}))⟩

/-- **HTT Lemma 7.3.3.7 for `C = Δ⁰`.** Let `p : X ⟶ S` be a geometric morphism, `⊗` a space
tensoring for `p^*`, and `g : X ⟶ S` a functor corepresented by `x ∈ X`. Then `x ⊗ - : S ⟶ X` is
left adjoint to `g`. -/
theorem isQuasicategoryLeftAdjoint_tensorLeft {X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X spaces.{u})
    {c : simplicialLeftCone binaryProductShape.{u + 1} ⟶
      functorSimplicialSet (X ⊗ spaces.{u}) X}
    (hc : IsTensoringCone p.inverseImage c) {x : X _⦋0⦌} {g : X ⟶ spaces.{u}}
    (hg : IsCorepresentedInSmallSpaces x g) :
    IsQuasicategoryLeftAdjoint (tensorLeft (tensoringFunctor c) x) g := by
  have := p.sourceTopos.quasicategory_ambient
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let F₀ := tensorLeft (tensoringFunctor c) x
  let e : printedPresheaves (Δ[0] : SSet.{u}) ≅ spaces.{u} := presheaves.pointIso.{u}
  have : (printedPresheaves (Δ[0] : SSet.{u})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let F' : printedPresheaves (Δ[0] : SSet.{u}) ⟶ X := e.hom ≫ F₀
  have hF' : PresheafUniversalProperty.PreservesSmallColimits F' := by
    intro K _ q hq
    rw [← Category.assoc]
    exact preservesSmallColimits_tensorLeft_geometricMorphism p hc x (q ≫ e.hom)
      ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) q).2 hq)
  have hLocal := p.sourceTopos.isLocallySmallQuasicategory
  obtain ⟨hAdj', -⟩ := presheafColimitAdjunction_locallySmallYonedaEmbedding hLocal F' hF'
  let G₀ := (locallySmallYonedaEmbedding X hLocal ≫
    (MonoidalClosed.pre (opFunctor.map (printedYonedaEmbedding (Δ[0] : SSet.{u}) ≫ F'))).app
      spaces.{u}) ≫ e.hom
  have hAdj₀ : IsQuasicategoryLeftAdjoint F₀ G₀ := by
    have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso e.symm)
      hAdj'
    simpa only [F', Iso.symm_hom, Iso.symm_inv, Iso.inv_hom_id_assoc] using h
  refine hAdj₀.of_areHomotopic_right ?_
  have : (U.obj spaces.{u}).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff spaces.{u}).2 inferInstance
  apply AreHomotopic.of_uliftFunctor_map
  apply AreHomotopic.of_comp_isFullyFaithful spacesValueUniverseLift_isFullyFaithful
  obtain ⟨i⟩ := hc.nonempty_iso_tensorLeft_point p x
  have h₁ := hAdj₀.areHomotopic_printedCovariantYonedaRestriction pointSpace.{u}
  have h₂ := areHomotopic_printedCovariantYonedaRestriction_point.{u}.comp_left (U.map G₀)
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h₂
  exact h₂.symm.trans (h₁.symm.trans
    ((areHomotopic_printedCovariantYonedaRestriction_of_iso i).trans hg.symm))

/-! ### Presheaves -/

/-- The constant presheaf `x̲ ∈ P(C; X)` with value `x`. -/
@[expose] def constPresheafWith (C : SSet.{u}) {X : SSet.{u + 1}} (x : X _⦋0⦌) :
    (presheavesWith.{u + 1, u} X C) _⦋0⦌ :=
  (functorSimplicialSetVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj C.op) X).symm (SSet.const x)

private theorem ihom_map_const {A S X : SSet.{u + 1}} (x : X _⦋0⦌) :
    (ihom A).map (SSet.const x : S ⟶ X) =
      (SSet.const ((functorSimplicialSetVertexEquiv A X).symm (SSet.const x)) :
        (ihom A).obj S ⟶ (ihom A).obj X) := by
  let v : ((ihom A).obj X) _⦋0⦌ := (functorSimplicialSetVertexEquiv A X).symm (SSet.const x)
  have hv : (SSet.const v : (ihom A).obj S ⟶ (ihom A).obj X) =
      stdSimplex.isTerminalObj₀.from _ ≫ (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _) :=
    (SSet.comp_const _ _).symm
  change _ = (SSet.const v : (ihom A).obj S ⟶ (ihom A).obj X)
  rw [hv]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_const_functorVertex, uncurry_eq,
    ihom.ev_naturality, SSet.comp_const, SSet.comp_const, SSet.comp_const]

/-- `F = x̲ ⊗_C -` is the postcomposition with `x ⊗ -`. -/
theorem tensorLeft_presheavesTensoring_constPresheafWith (C : SSet.{u}) {X : SSet.{u + 1}}
    (t : X ⊗ spaces.{u} ⟶ X) (x : X _⦋0⦌) :
    tensorLeft (presheavesTensoring C t) (constPresheafWith C x) =
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map (tensorLeft t x) := by
  let A := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  change lift (SSet.const (constPresheafWith C x)) (𝟙 _) ≫
      (ihomProdIso A X spaces.{u}).hom ≫ (ihom A).map t =
    (ihom A).map (lift (SSet.const x) (𝟙 spaces.{u}) ≫ t)
  rw [Functor.map_comp, ← Category.assoc]
  congr 1
  rw [← Iso.eq_comp_inv]
  apply CartesianMonoidalCategory.hom_ext
  · change _ = (ihom A).map (lift (SSet.const x) (𝟙 spaces.{u})) ≫
      lift ((ihom A).map (fst X spaces.{u})) ((ihom A).map (snd X spaces.{u})) ≫ fst _ _
    rw [lift_fst, lift_fst, ← Functor.map_comp, lift_fst, ihom_map_const]
    rfl
  · change _ = (ihom A).map (lift (SSet.const x) (𝟙 spaces.{u})) ≫
      lift ((ihom A).map (fst X spaces.{u})) ((ihom A).map (snd X spaces.{u})) ≫ snd _ _
    rw [lift_snd, lift_snd, ← Functor.map_comp, lift_snd, CategoryTheory.Functor.map_id]

/-- **HTT Lemma 7.3.3.7.** Let `X` be an ∞-topos with a geometric morphism `p : X ⟶ S` and a space
tensoring `⊗` for `p^*` (Notation 7.3.3.6). Let `g : X ⟶ S` be corepresented by `x ∈ X`, let `C` be
a small simplicial set, and let `G : P(C; X) ⟶ P(C)` be composition with `g`. Then
`F = x̲ ⊗_C id_{P(C)}` is left adjoint to `G`. -/
theorem isQuasicategoryLeftAdjoint_presheavesTensorLeft (C : SSet.{u}) {X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X spaces.{u})
    {c : simplicialLeftCone binaryProductShape.{u + 1} ⟶
      functorSimplicialSet (X ⊗ spaces.{u}) X}
    (hc : IsTensoringCone p.inverseImage c) {x : X _⦋0⦌} {g : X ⟶ spaces.{u}}
    (hg : IsCorepresentedInSmallSpaces x g) :
    IsQuasicategoryLeftAdjoint
      (tensorLeft (presheavesTensoring C (tensoringFunctor c)) (constPresheafWith C x))
      ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map g) := by
  have := p.sourceTopos.quasicategory_ambient
  rw [tensorLeft_presheavesTensoring_constPresheafWith]
  exact WeakExponentialLimit.isQuasicategoryLeftAdjoint_ihom
    (isQuasicategoryLeftAdjoint_tensorLeft p hc hg) _

end

end ToposSpaceTensoring

end HigherToposTheory
