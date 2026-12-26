module

public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter4.LimitConeMorphisms
public import HigherToposTheory.Chapter4.LimitSectionCriterion
public import HigherToposTheory.Chapter5.FixedShapeLimitCompletion
public import HigherToposTheory.Chapter6.FilteredRTopLimits

import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.HomotopicCones
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Cofiltered slice-limit receiver in `RTop` (Hub #4352, HTT Remark 7.1.6.15)

This module provides the disjoint `RTop` cofiltered limit receiver used in the construction of the
local-systems right adjoint `Pro(𝒮) ⟶ RTop` of
[HTT Remark 7.1.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734)
(April 9, 2017, printed p. 716).

Given a small cofiltered indexing simplicial set `I : SSet.{u}` (meaning `I.op` is a small filtered
∞-category, matching `CofilteredProSpacePresentation.filteredOpposite`) and any supplied coherent
diagram `D : I↑ ⟶ RTop` (in particular, the composition of a cofiltered space diagram
`I↑ ⟶ 𝒮` with a supplied coherent representable-slice functor `𝒮↑ ⟶ RTop`, or the dual of a
filtered `LTop`-valued diagram via `LTop ≃ RTopᵒᵖ`), we apply
`FilteredRTopLimits.rTop_admitsFilteredLimits_and_preservesFilteredLimits` (HTT Theorem 6.3.3.1) to:

* lift the cofiltered index variance cleanly to `SSet.{u + 2}` (both in one step
  `(SSet.uliftFunctor.{u + 2, u}).obj I` and in two steps through `SSet.{u + 1}`, matching
  `spaces.{u} : SSet.{u + 1}`);
* construct an actual literal limit cone `cone : K◁ ⟶ RTop` with explicit limit ∞-topos apex
  `apex : RTop _⦋0⦌`, preserved by the inclusion `RTop ↪ Ĉat∞`;
* identify coherent maps and mapping spaces into `apex` via:
  - the trivial Kan fibrations `RTop_{/cone} ⟶ RTop_{/D}` and `RTop_{/cone} ⟶ RTop_{/apex}`,
  - the zig-zag of trivial Kan fibrations (hence simplicial homotopy equivalences of Kan complexes)
    `Map_{RTop}(X, apex) ←~ RTop_{/cone} ×_{RTop} {X} ~→ RTop_{/D} ×_{RTop} {X}`,
  - explicit cone factorization `Δ¹ ⋆ K ⟶ RTop` with a contractible Kan space of factorizations,
  - the representable section-space homotopy equivalence
    `sectionSpace (RTop_{X/} ⟶ RTop) cone ~→ sectionSpace (RTop_{X/} ⟶ RTop) D`;
* construct the coherent fixed-shape limit completion functor and limit functor
  `Fun(K, RTop) ⟶ RTop` from `exists_fixedShapeLimitCompletion`, establish strict existence and
  uniqueness of lifted cone morphisms in the homotopy category of cones, derive canonical
  functoriality in natural transformations of diagrams, invariance under homotopic diagrams and
  homotopic slice functors, and comparison / coinitial invariance under index reindexing `u : J ⟶ K`;
* package the disjoint receiver `CofilteredSpaceDiagram` + `SuppliedRepresentableSliceFunctor` ↦
  `receiveCofilteredSliceLimit` for downstream assembly of HTT Remark 7.1.6.15.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Small cofiltered index variance and universe lifting -/

/-- A universe lift of a simplicial set in `SSet.{u}` is `u`-small. -/
instance small_uliftFunctor_obj (I : SSet.{u}) :
    FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{v, u}).obj I) :=
  fun _ ↦ small_of_injective ULift.down_injective

/-- The two-step universe lift `SSet.{u} → SSet.{u + 1} → SSet.{u + 2}` is `u`-small. -/
instance small_uliftFunctor_twoStep (I : SSet.{u}) :
    FunctorToTypes.Small.{u}
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj I)) :=
  fun _ ↦ small_of_injective (ULift.down_injective.comp ULift.down_injective)

/-- The simplicial opposite of a `u`-small simplicial set is `u`-small. -/
instance small_op {K : SSet.{v}} [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} K.op :=
  fun n ↦ hK (op (SimplexCategory.rev.obj n.unop))

/-- Natural isomorphism identifying the two-step universe lift `u → u + 1 → u + 2` with the direct
lift `u → u + 2`. -/
def uliftTwoStepIso (I : SSet.{u}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj I) ≅
      (SSet.uliftFunctor.{u + 2, u}).obj I :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := ↾fun x ↦ ULift.up x.down.down
        inv := ↾fun x ↦ ULift.up (ULift.up x.down)
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (by intros; rfl)

/-- Naturality of `uliftTwoStepIso` on simplicial maps. -/
theorem uliftTwoStepIso_hom_naturality {I J : SSet.{u}} (f : I ⟶ J) :
    (SSet.uliftFunctor.{u + 2, u + 1}).map ((SSet.uliftFunctor.{u + 1, u}).map f) ≫
        (uliftTwoStepIso J).hom =
      (uliftTwoStepIso I).hom ≫ (SSet.uliftFunctor.{u + 2, u}).map f := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- Lifting a small filtered ∞-category to a higher universe preserves `IsFiltered`. -/
theorem isFiltered_uliftFunctor_obj {C : SSet.{u}} (hC : IsKappaFiltered C Cardinal.aleph0.{u}) :
    IsFiltered ((SSet.uliftFunctor.{u + 2, u}).obj C) := by
  have h1 : IsKappaFiltered C (Cardinal.lift.{u + 2, u} Cardinal.aleph0.{u}) :=
    (isKappaFiltered_lift_iff C Cardinal.aleph0.{u}).2 hC
  rw [Cardinal.lift_aleph0.{u + 2, u}] at h1
  change IsKappaFiltered _ Cardinal.aleph0.{u + 2}
  rw [isKappaFiltered_iff_shared] at h1 ⊢
  exact (LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff.{u, u + 2} C
    Cardinal.aleph0.{u + 2}).2 h1

/-- If `I : SSet.{u}` has small filtered opposite, then the opposite of its lift to `SSet.{u + 2}`
is filtered. -/
theorem isFiltered_op_ulift {I : SSet.{u}} (hI : IsKappaFiltered I.op Cardinal.aleph0.{u}) :
    IsFiltered ((SSet.uliftFunctor.{u + 2, u}).obj I).op :=
  (isKappaFiltered_iff_of_iso (uliftOpIso.{u, u + 2} I) _).2 (isFiltered_uliftFunctor_obj hI)

/-- If `I : SSet.{u}` has small filtered opposite, then the opposite of its two-step lift
`SSet.{u} → SSet.{u + 1} → SSet.{u + 2}` is filtered. -/
theorem isFiltered_op_ulift_twoStep {I : SSet.{u}}
    (hI : IsKappaFiltered I.op Cardinal.aleph0.{u}) :
    IsFiltered
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj I)).op :=
  (isKappaFiltered_iff_of_iso (opFunctor.mapIso (uliftTwoStepIso I)) _).2 (isFiltered_op_ulift hI)

/-! ### Section 2: Cofiltered limits in `RTop` and preservation in `Ĉat∞` -/

/-- An isomorphism of simplicial sets is cofinal. -/
private theorem isCofinal_of_isIso {X Y : SSet.{v}} (f : X ⟶ Y) [IsIso f] : IsCofinal f :=
  isCofinal_of_isCategoricalEquivalence
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).2
      (SSet.categoricalEquivalences.of_isIso f))

/-- **Cofiltered limits in `RTop` and preservation in `Ĉat∞` (direct cofiltered variance).**
For every `u`-small cofiltered simplicial set `K : SSet.{u + 2}` (meaning `IsFiltered K.op`),
every diagram `D : K ⟶ RTop` admits a literal limit cone `q₀ : K◁ ⟶ RTop` which is also a limit
diagram in `Ĉat∞`, and the inclusion `RTop ↪ Ĉat∞` preserves all limit diagrams of shape `K`. -/
theorem rTop_admitsCofilteredLimits_and_preservesCofilteredLimits
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (hK : IsFiltered K.op) :
    (∀ D : K ⟶ (rTop.{u} : SSet.{u + 2}),
      ∃ q₀ : simplicialLeftCone K ⟶ (rTop.{u} : SSet.{u + 2}),
        simplicialLeftConeDiagram.app K ≫ q₀ = D ∧
          IsLimitDiagram q₀ ∧ IsLimitDiagram (q₀ ≫ rTop.{u}.ι)) ∧
      ∀ q' : simplicialLeftCone K ⟶ (rTop.{u} : SSet.{u + 2}),
        IsLimitDiagram q' → IsLimitDiagram (q' ≫ rTop.{u}.ι) := by
  have hOp := FilteredRTopLimits.rTop_admitsFilteredLimits_and_preservesFilteredLimits hK
  exact FilteredRTopLimits.rTop_admitsLimit_and_preservesLimit_of_op_cofinal
    (t := (opFunctorCompOpFunctorIso.app K).hom)
    (isCofinal_of_isIso _) hOp

/-- **Cofiltered limits in `RTop` for a small index `I : SSet.{u}` with filtered opposite.** -/
theorem rTop_admitsCofilteredLimits_of_smallIndex
    {I : SSet.{u}} (hI : IsKappaFiltered I.op Cardinal.aleph0.{u}) :
    let K := (SSet.uliftFunctor.{u + 2, u}).obj I
    (∀ D : K ⟶ (rTop.{u} : SSet.{u + 2}),
      ∃ q₀ : simplicialLeftCone K ⟶ (rTop.{u} : SSet.{u + 2}),
        simplicialLeftConeDiagram.app K ≫ q₀ = D ∧
          IsLimitDiagram q₀ ∧ IsLimitDiagram (q₀ ≫ rTop.{u}.ι)) ∧
      ∀ q' : simplicialLeftCone K ⟶ (rTop.{u} : SSet.{u + 2}),
        IsLimitDiagram q' → IsLimitDiagram (q' ≫ rTop.{u}.ι) :=
  rTop_admitsCofilteredLimits_and_preservesCofilteredLimits (isFiltered_op_ulift hI)

/-- Dualize an `LTop`-valued diagram `D_L : C ⟶ LTop.{u}` into an `RTop`-valued diagram
`C.op ⟶ rTop.{u}` via `lTopToRTopOp : LTop.{u} ⟶ (rTop.{u}).op` (HTT Corollary 6.3.1.8). -/
def dualizeLTopDiagram {C : SSet.{u + 2}} (D_L : C ⟶ (LTop.{u} : SSet.{u + 2})) :
    C.op ⟶ (rTop.{u} : SSet.{u + 2}) :=
  opFunctor.map (D_L ≫ lTopToRTopOp.{u}) ≫ (opFunctorCompOpFunctorIso.app (rTop.{u} : SSet.{u + 2})).hom

/-- Every small filtered `LTop`-valued diagram `D_L : C ⟶ LTop.{u}` dualizes to a cofiltered
`RTop`-valued diagram `C.op ⟶ rTop.{u}` admitting a literal limit cone in `RTop` preserved by
`RTop ↪ Ĉat∞`. -/
theorem rTop_admitsCofilteredLimits_of_lTopDiagram
    {C : SSet.{u + 2}} [FunctorToTypes.Small.{u} C] (hC : IsFiltered C)
    (D_L : C ⟶ (LTop.{u} : SSet.{u + 2})) :
    ∃ q₀ : simplicialLeftCone C.op ⟶ (rTop.{u} : SSet.{u + 2}),
      simplicialLeftConeDiagram.app C.op ≫ q₀ = dualizeLTopDiagram D_L ∧
        IsLimitDiagram q₀ ∧ IsLimitDiagram (q₀ ≫ rTop.{u}.ι) :=
  (FilteredRTopLimits.rTop_admitsFilteredLimits_and_preservesFilteredLimits hC).1
    (dualizeLTopDiagram D_L)

/-! ### Section 3: Packaged literal cofiltered limit cones in `RTop` and universal properties -/

/-- A packaged literal limit cone in `RTop` over a diagram `D : K ⟶ RTop`, together with the
preservation witness that it is also a limit diagram in `Ĉat∞`. -/
structure CofilteredRTopLimitCone {K : SSet.{u + 2}} (D : K ⟶ (rTop.{u} : SSet.{u + 2})) where
  /-- The actual limit cone `K◁ ⟶ RTop`. -/
  cone : simplicialLeftCone K ⟶ (rTop.{u} : SSet.{u + 2})
  /-- The cone strictly extends the diagram `D`. -/
  cone_base : simplicialLeftConeDiagram.app K ≫ cone = D
  /-- The cone is a limit diagram in `RTop`. -/
  isLimitInRTop : IsLimitDiagram cone
  /-- The cone is preserved by the inclusion `RTop ↪ Ĉat∞`. -/
  isLimitInCatInfinity : IsLimitDiagram (cone ≫ rTop.{u}.ι)

namespace CofilteredRTopLimitCone

variable {K : SSet.{u + 2}} {D : K ⟶ (rTop.{u} : SSet.{u + 2})}

/-- The explicit limit apex object in `RTop`. -/
def apex (L : CofilteredRTopLimitCone D) : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ L.cone)

/-- Transport a `CofilteredRTopLimitCone` along an equality of base diagrams. -/
def cast {D₁ D₂ : K ⟶ (rTop.{u} : SSet.{u + 2})} (h : D₁ = D₂)
    (L : CofilteredRTopLimitCone D₁) : CofilteredRTopLimitCone D₂ where
  cone := L.cone
  cone_base := L.cone_base.trans h
  isLimitInRTop := L.isLimitInRTop
  isLimitInCatInfinity := L.isLimitInCatInfinity

/-- Transporting along a base equality preserves the apex strictly. -/
theorem cast_apex {D₁ D₂ : K ⟶ (rTop.{u} : SSet.{u + 2})} (h : D₁ = D₂)
    (L : CofilteredRTopLimitCone D₁) : (L.cast h).apex = L.apex := by
  dsimp only [cast, apex]

/-- The apex agrees with evaluating `cone` at `simplicialLeftConeVertex K`. -/
theorem apex_eq_app (L : CofilteredRTopLimitCone D) :
    L.apex = L.cone.app (op ⦋0⦌) (simplicialLeftConeVertex K) := by
  rw [apex, simplicialLeftConeVertex, SSet.yonedaEquiv_comp]

/-- Restricting the cone to the cone point gives the constant map at `L.apex`. -/
theorem cone_point (L : CofilteredRTopLimitCone D) :
    simplicialLeftConePoint.app K ≫ L.cone = SSet.const L.apex := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  rfl

/-- The underlying `∞`-category of the limit apex is an `∞`-topos. -/
theorem apex_isInfinityTopos (L : CofilteredRTopLimitCone D) :
    IsInfinityTopos.{u, u + 1} (vertexCarrier L.apex.1) :=
  isInfinityTopos_of_mem_rTop L.apex

/-- The limit cone viewed as a vertex of the overcategory `RTop_{/D}`. -/
def coneVertex (L : CofilteredRTopLimitCone D) : (simplicialOvercategory D) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv D).symm ⟨L.cone, L.cone_base⟩

/-- As a vertex of `RTop_{/D}`, the limit cone is strongly final. -/
theorem isFinal_coneVertex (L : CofilteredRTopLimitCone D) :
    LeanFormalizations.Quasicategories.IsFinal (simplicialOvercategory D) L.coneVertex := by
  obtain ⟨cone, hbase, hlim, _⟩ := L
  subst hbase
  exact hlim

/-- The projection leg `L.apex ⟶ D(k)` in `RTop` at any stage `k : K _⦋0⦌`. -/
def leg (L : CofilteredRTopLimitCone D) (k : K _⦋0⦌) :
    Edge L.apex (D.app (op ⦋0⦌) k) := by
  refine Edge.mk (SSet.yonedaEquiv (simplicialLeftConeLeg k ≫ L.cone)) ?_ ?_
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, simplicialLeftConeLeg_source]
    rfl
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, simplicialLeftConeLeg_target,
      Category.assoc, L.cone_base, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

/-- **Universal property (overcategory restriction to base).**
The restriction `RTop_{/L.cone} ⟶ RTop_{/D}` is a trivial Kan fibration. -/
theorem trivialKanFibrations_overcategoryRestrict_to_base (L : CofilteredRTopLimitCone D) :
    trivialKanFibrations
      (simplicialOvercategoryRestrict (p := L.cone) (r := D)
        (simplicialLeftConeDiagram.app K) L.cone_base) := by
  obtain ⟨cone, hbase, hlim, _⟩ := L
  subst hbase
  exact (HigherToposTheory.Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict
    cone).1 hlim

/-- **Universal property (overcategory restriction to apex).**
The restriction `RTop_{/L.cone} ⟶ RTop_{/L.apex}` is a trivial Kan fibration. -/
theorem trivialKanFibrations_overcategoryRestrict_to_apex (L : CofilteredRTopLimitCone D) :
    trivialKanFibrations
      (simplicialOvercategoryRestrict (p := L.cone) (r := SSet.const L.apex)
        (simplicialLeftConePoint.app K) L.cone_point) :=
  HigherToposTheory.Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (simplicialLeftConePoint.app K) (leftAnodyneExtensions_simplicialJoinInl_point K) L.cone_point

/-- Pulling back a trivial Kan fibration of overcategories along a vertex gives a trivial Kan
fibration of strict overcategory fibers. -/
private theorem isPullback_fiberRestrict {A B C : SSet.{v}} {p : B ⟶ C} {r : A ⟶ C}
    (i : A ⟶ B) (hi : i ≫ p = r) (x : (Δ[0] : SSet.{v}) ⟶ C) :
    IsPullback (pullback.fst (simplicialOvercategoryProjection p) x)
      (simplicialOvercategoryFiberRestrict i hi x)
      (simplicialOvercategoryRestrict i hi)
      (pullback.fst (simplicialOvercategoryProjection r) x) := by
  refine IsPullback.of_bot ?_ (simplicialOvercategoryFiberRestrict_fst i hi x).symm
    (IsPullback.of_hasPullback _ _)
  rw [simplicialOvercategoryFiberRestrict_snd, simplicialOvercategoryRestrict_projection]
  exact IsPullback.of_hasPullback _ _

/-- **Universal property (mapping-space zig-zag of trivial Kan fibrations).**
For every ∞-topos `X : RTop _⦋0⦌`, the strict fiber `RTop_{/L.cone} ×_{RTop} {X}` fits into a
zig-zag of trivial Kan fibrations (hence simplicial homotopy equivalences of Kan complexes)
identifying the mapping space `Map_{RTop}(X, L.apex)` with the space of cones
`RTop_{/D} ×_{RTop} {X}` from `X` into `D`. -/
theorem trivialKanFibrations_mappingSpace_zigzag (L : CofilteredRTopLimitCone D)
    (X : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    trivialKanFibrations
        (simplicialOvercategoryFiberRestrict (p := L.cone) (r := D)
          (simplicialLeftConeDiagram.app K) L.cone_base (SSet.const X)) ∧
      trivialKanFibrations
        (simplicialOvercategoryFiberRestrict (p := L.cone) (r := SSet.const L.apex)
          (simplicialLeftConePoint.app K) L.cone_point (SSet.const X)) := by
  constructor
  · have htriv := L.trivialKanFibrations_overcategoryRestrict_to_base
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv ⊢
    exact (monomorphisms SSet.{u + 2}).rlp.of_isPullback
      (isPullback_fiberRestrict (simplicialLeftConeDiagram.app K) L.cone_base (SSet.const X))
      htriv
  · have htriv := L.trivialKanFibrations_overcategoryRestrict_to_apex
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv ⊢
    exact (monomorphisms SSet.{u + 2}).rlp.of_isPullback
      (isPullback_fiberRestrict (simplicialLeftConePoint.app K) L.cone_point (SSet.const X))
      htriv

/-- **Universal property (mapping-space zig-zag of simplicial homotopy equivalences).**
Both legs of the zig-zag between `Map_{RTop}(X, L.apex)` and the space of cones
`RTop_{/D} ×_{RTop} {X}` have simplicial homotopy inverses. -/
theorem hasSimplicialHomotopyInverse_mappingSpace_zigzag (L : CofilteredRTopLimitCone D)
    (X : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    HasSimplicialHomotopyInverse
        (simplicialOvercategoryFiberRestrict (p := L.cone) (r := D)
          (simplicialLeftConeDiagram.app K) L.cone_base (SSet.const X)) ∧
      HasSimplicialHomotopyInverse
        (simplicialOvercategoryFiberRestrict (p := L.cone) (r := SSet.const L.apex)
          (simplicialLeftConePoint.app K) L.cone_point (SSet.const X)) := by
  obtain ⟨hBase, hApex⟩ := L.trivialKanFibrations_mappingSpace_zigzag X
  let : (simplicialOvercategoryFiber L.cone (SSet.const X)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber L.cone (SSet.const X)
  let : (simplicialOvercategoryFiber D (SSet.const X)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber D (SSet.const X)
  let : (rightMappingSpace X L.apex).KanComplex := rightMappingSpace_kanComplex X L.apex
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hBase hApex
  exact ⟨hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hBase,
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hApex⟩

/-- **Universal property (explicit cone factorization in `RTop`).**
Every cone `c : K◁ ⟶ RTop` extending `D` factors through `L.cone` via a 1-simplex in `RTop_{/D}`,
represented as a literal map `F : Δ[1] ⋆ K ⟶ RTop` restricting to `c` on `δ₁`, to `L.cone` on
`δ₀`, to `D` on `K`, and to a geometric morphism `apex(c) ⟶ L.apex` on `Δ[1]`. -/
theorem exists_coneFactorization (L : CofilteredRTopLimitCone D)
    (c : simplicialLeftCone K ⟶ (rTop.{u} : SSet.{u + 2}))
    (hc : simplicialLeftConeDiagram.app K ≫ c = D) :
    ∃ F : simplicialJoin (Δ[1] : SSet.{u + 2}) K ⟶ (rTop.{u} : SSet.{u + 2}),
      simplicialJoinInr (Δ[1] : SSet.{u + 2}) K ≫ F = D ∧
      simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ F = c ∧
      simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ F = L.cone := by
  let cVert : (simplicialOvercategory D) _⦋0⦌ := (simplicialOvercategoryVertexEquiv D).symm ⟨c, hc⟩
  let : (simplicialOvercategory D).Quasicategory := quasicategory_simplicialOvercategory D
  obtain ⟨e, hsrc, htgt⟩ := L.isFinal_coneVertex.exists_hom cVert
  let m : (Δ[1] : SSet.{u + 2}) ⟶ simplicialOvercategory D := SSet.yonedaEquiv.symm e
  let F := (simplicialOvercategoryHomEquiv D Δ[1] m).val
  refine ⟨F, (simplicialOvercategoryHomEquiv D Δ[1] m).property, ?_, ?_⟩
  · have hδ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ m = SSet.yonedaEquiv.symm cVert := by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hsrc]
    rw [← simplicialOvercategoryHomEquiv_naturality, hδ1,
      ← simplicialOvercategoryVertexEquiv_apply, Equiv.apply_symm_apply]
  · have hδ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ m = SSet.yonedaEquiv.symm L.coneVertex := by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, htgt]
    rw [← simplicialOvercategoryHomEquiv_naturality, hδ0,
      ← simplicialOvercategoryVertexEquiv_apply, coneVertex, Equiv.apply_symm_apply]

/-- **Universal property (contractibility of the space of cone factorizations).**
For every cone `c` over `D`, the mapping space `Map_{RTop_{/D}}(c, L.cone)` of factorizations of
`c` through `L.cone` is a contractible Kan complex. -/
theorem trivialKanFibrations_factorizationSpace (L : CofilteredRTopLimitCone D)
    (c : (simplicialOvercategory D) _⦋0⦌) :
    trivialKanFibrations (terminal.from (rightMappingSpace c L.coneVertex)) := by
  let : (simplicialOvercategory D).Quasicategory := quasicategory_simplicialOvercategory D
  exact (trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace
    L.coneVertex).1
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection L.coneVertex).1
      L.isFinal_coneVertex) c

/-- **Universal property (coherent lifting of arbitrary probe families of cones).**
Any `T`-parameterized coherent family of cones `f : T ⟶ RTop_{/D}` lifts to `RTop_{/L.cone}` and
hence projects to a coherent family of geometric morphisms `T ⟶ RTop_{/L.apex}`. -/
theorem exists_coherentConeFamilyFactorization (L : CofilteredRTopLimitCone D) {T : SSet.{u + 2}}
    (f : T ⟶ simplicialOvercategory D) :
    ∃ g : T ⟶ simplicialOvercategory L.cone,
      g ≫ simplicialOvercategoryRestrict (p := L.cone) (r := D)
        (simplicialLeftConeDiagram.app K) L.cone_base = f := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    L.trivialKanFibrations_overcategoryRestrict_to_base
  exact ⟨f ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩

/-- **Universal property (representable section-space equivalence).**
For every ∞-topos `X : RTop _⦋0⦌`, restricting sections of the representable left fibration
`RTop_{X/} ⟶ RTop` along `K ↪ K◁` is a simplicial homotopy equivalence of Kan complexes. -/
theorem hasSimplicialHomotopyInverse_representableSectionRestriction
    (L : CofilteredRTopLimitCone D) (X : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K)
        (simplicialUndercategoryProjection (SSet.const X : (Δ[0] : SSet.{u + 2}) ⟶ _))
        L.cone) :=
  (isLimitDiagram_iff_representableSectionRestriction L.cone).1 L.isLimitInRTop X

/-- **Uniqueness of limit cones and limit apexes.**
Any two cofiltered limit cones over homotopic diagrams in `RTop` are homotopic as cones, and their
apexes are isomorphic in the homotopy category of `RTop`. -/
theorem areHomotopic_of_areHomotopic_base {D₁ D₂ : K ⟶ (rTop.{u} : SSet.{u + 2})}
    (L₁ : CofilteredRTopLimitCone D₁) (L₂ : CofilteredRTopLimitCone D₂)
    (h : AreHomotopic D₁ D₂) :
    AreHomotopic L₁.cone L₂.cone :=
  L₁.isLimitInRTop.areHomotopic L₂.isLimitInRTop (by rwa [L₁.cone_base, L₂.cone_base])

/-- Evaluating `diagramEvaluation (simplicialLeftConePoint.app K)` on the vertex of a limit cone
recovers its apex. -/
private theorem diagramEvaluation_cone_apex (L : CofilteredRTopLimitCone D) :
    (diagramEvaluation (simplicialLeftConePoint.app K) (rTop.{u} : SSet.{u + 2})).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplicialLeftCone K) (rTop.{u} : SSet.{u + 2}) L.cone) =
      L.apex := by
  have h := congrArg SSet.yonedaEquiv
    (diagramEvaluation_vertex (simplicialLeftConePoint.app K) L.cone)
  rwa [Equiv.apply_symm_apply] at h

/-- Two limit cones over homotopic diagrams in `RTop` have isomorphic apexes in `hRTop`. -/
theorem nonempty_iso_apex_of_areHomotopic_base {D₁ D₂ : K ⟶ (rTop.{u} : SSet.{u + 2})}
    (L₁ : CofilteredRTopLimitCone D₁) (L₂ : CofilteredRTopLimitCone D₂)
    (h : AreHomotopic D₁ D₂) :
    Nonempty (HomotopyCategory.mk L₁.apex ≅ HomotopyCategory.mk L₂.apex) := by
  let ev := diagramEvaluation (simplicialLeftConePoint.app K) (rTop.{u} : SSet.{u + 2})
  have hcone : AreHomotopic L₁.cone L₂.cone := L₁.areHomotopic_of_areHomotopic_base L₂ h
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hcone
  obtain ⟨e⟩ := hcone
  have hobj : ∀ {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (L : CofilteredRTopLimitCone D),
      (mapHomotopyCategory ev).obj
        (HomotopyCategory.mk (functionSpaceVertexEquiv (simplicialLeftCone K) _ L.cone)) =
      HomotopyCategory.mk L.apex :=
    fun L ↦ congrArg HomotopyCategory.mk (diagramEvaluation_cone_apex L)
  exact ⟨eqToIso (hobj L₁).symm ≪≫ (mapHomotopyCategory ev).mapIso e ≪≫ eqToIso (hobj L₂)⟩

end CofilteredRTopLimitCone

/-- Construct a packaged literal cofiltered limit cone in `RTop` for any `u`-small cofiltered
diagram `D : K ⟶ RTop`, applying `FilteredRTopLimits.rTop_admitsFilteredLimits_and_preservesFilteredLimits`. -/
def cofilteredRTopLimitCone {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (hK : IsFiltered K.op) (D : K ⟶ (rTop.{u} : SSet.{u + 2})) :
    CofilteredRTopLimitCone D :=
  let h := (rTop_admitsCofilteredLimits_and_preservesCofilteredLimits hK).1 D
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩

/-! ### Section 4: Coherent fixed-shape limit functor, naturality, and index reindexing -/

/-- **Coherent fixed-shape limit completion on `Fun(K, RTop)`.**
For every `u`-small cofiltered index `K : SSet.{u + 2}`, literal cone restriction
`Fun(K◁, RTop) ⟶ Fun(K, RTop)` admits a fully faithful right adjoint `s` which is a strict
section, lands in limit cones (all preserved by `RTop ↪ Ĉat∞`), and restricts to a categorical
equivalence onto the full subcategory of limit cones whose restriction to `Fun(K, RTop)` is a
trivial Kan fibration. -/
theorem exists_cofilteredRTopLimitCompletion {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (hK : IsFiltered K.op) :
    let X := (ihom (simplicialJoin (Δ[0] : SSet.{u + 2}) K)).obj (rTop.{u} : SSet.{u + 2})
    let P := limitConeObjects K (rTop.{u} : SSet.{u + 2})
    let r := (pre (simplicialJoinInr (Δ[0] : SSet.{u + 2}) K)).app (rTop.{u} : SSet.{u + 2})
    ∃ (s : (ihom K).obj (rTop.{u} : SSet.{u + 2}) ⟶ X)
      (q : (ihom K).obj (rTop.{u} : SSet.{u + 2}) ⟶ (fullSubcategory X P : SSet.{u + 2})),
      q ≫ (fullSubcategory X P).ι = s ∧
      s ≫ r = 𝟙 _ ∧
      IsQuasicategoryLeftAdjoint r s ∧
      SimplicialMap.IsFullyFaithful s ∧
      SimplicialMap.IsCategoricalEquivalence q ∧
      trivialKanFibrations (limitConeRestriction K (rTop.{u} : SSet.{u + 2})) ∧
      essentialImageProperty s = P ∧
      IsQuasicategoryLeftAdjoint (r ≫ q) (fullSubcategory X P).ι := by
  refine exists_fixedShapeLimitCompletion (K := K) (C := (rTop.{u} : SSet.{u + 2})) fun D ↦ ?_
  obtain ⟨q₀, hbase, hlim, _⟩ :=
    (rTop_admitsCofilteredLimits_and_preservesCofilteredLimits hK).1 D
  exact ⟨q₀, hbase, hlim⟩

/-- A chosen coherent limit-cone completion functor `Fun(K, RTop) ⟶ Fun(K◁, RTop)` for a `u`-small
cofiltered shape `K`. -/
def cofilteredRTopLimitCompletion {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (hK : IsFiltered K.op) :
    (ihom K).obj (rTop.{u} : SSet.{u + 2}) ⟶
      (ihom (simplicialJoin (Δ[0] : SSet.{u + 2}) K)).obj (rTop.{u} : SSet.{u + 2}) :=
  (exists_cofilteredRTopLimitCompletion hK).choose

/-- `cofilteredRTopLimitCompletion` is a strict section of base restriction. -/
theorem cofilteredRTopLimitCompletion_section {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (hK : IsFiltered K.op) :
    cofilteredRTopLimitCompletion hK ≫
        (pre (simplicialJoinInr (Δ[0] : SSet.{u + 2}) K)).app (rTop.{u} : SSet.{u + 2}) =
      𝟙 _ :=
  (exists_cofilteredRTopLimitCompletion hK).choose_spec.choose_spec.2.1

/-- `cofilteredRTopLimitCompletion` is right adjoint to base restriction. -/
theorem isQuasicategoryLeftAdjoint_cofilteredRTopLimitCompletion
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (hK : IsFiltered K.op) :
    IsQuasicategoryLeftAdjoint
      ((pre (simplicialJoinInr (Δ[0] : SSet.{u + 2}) K)).app (rTop.{u} : SSet.{u + 2}))
      (cofilteredRTopLimitCompletion hK) :=
  (exists_cofilteredRTopLimitCompletion hK).choose_spec.choose_spec.2.2.1

/-- `cofilteredRTopLimitCompletion` is fully faithful. -/
theorem isFullyFaithful_cofilteredRTopLimitCompletion
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (hK : IsFiltered K.op) :
    SimplicialMap.IsFullyFaithful (cofilteredRTopLimitCompletion hK) :=
  (exists_cofilteredRTopLimitCompletion hK).choose_spec.choose_spec.2.2.2.1

/-- Restriction from the full subcategory of limit cones of shape `K` in `RTop` to diagrams is a
trivial Kan fibration. -/
theorem trivialKanFibrations_limitConeRestriction_rTop
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (hK : IsFiltered K.op) :
    trivialKanFibrations (limitConeRestriction K (rTop.{u} : SSet.{u + 2})) :=
  (exists_cofilteredRTopLimitCompletion hK).choose_spec.choose_spec.2.2.2.2.2.1

/-- The coherent cofiltered limit functor `Fun(K, RTop) ⟶ RTop` obtained by evaluating
`cofilteredRTopLimitCompletion` at the cone apex. -/
def cofilteredRTopLimitFunctor {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (hK : IsFiltered K.op) :
    (ihom K).obj (rTop.{u} : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
  cofilteredRTopLimitCompletion hK ≫
    diagramEvaluation (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K) (rTop.{u} : SSet.{u + 2})

/-- At every diagram `D : K ⟶ RTop`, the coherent limit completion produces a literal limit cone
in `RTop` which is also a limit in `Ĉat∞`, whose apex is the value of
`cofilteredRTopLimitFunctor` on `D`. -/
def cofilteredRTopLimitConeOfCompletion {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (hK : IsFiltered K.op) (D : K ⟶ (rTop.{u} : SSet.{u + 2})) :
    CofilteredRTopLimitCone D := by
  let s := cofilteredRTopLimitCompletion hK
  let v := s.app (op ⦋0⦌) (functionSpaceVertexEquiv K _ D)
  let c : simplicialLeftCone K ⟶ (rTop.{u} : SSet.{u + 2}) :=
    (functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 2}) K) _).symm v
  have hbase : simplicialLeftConeDiagram.app K ≫ c = D := by
    apply (functionSpaceVertexEquiv K _).injective
    change functionSpaceVertexEquiv K _ (simplicialJoinInr (Δ[0] : SSet.{u + 2}) K ≫ c) = _
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    change (s ≫ (pre (simplicialJoinInr (Δ[0] : SSet.{u + 2}) K)).app _).app (op ⦋0⦌)
      (functionSpaceVertexEquiv K _ D) = _
    rw [cofilteredRTopLimitCompletion_section hK]
    rfl
  have hlim : IsLimitDiagram c := by
    obtain ⟨q, hq, _, _, _, _, _, hIm, _⟩ :=
      (exists_cofilteredRTopLimitCompletion hK).choose_spec
    have hmem : essentialImageProperty s (HomotopyCategory.mk v) :=
      ⟨HomotopyCategory.mk (functionSpaceVertexEquiv K _ D), ⟨Iso.refl _⟩⟩
    dsimp only [s, cofilteredRTopLimitCompletion] at hmem
    rw [hIm] at hmem
    exact hmem
  have hlimCat : IsLimitDiagram (c ≫ rTop.{u}.ι) :=
    (rTop_admitsCofilteredLimits_and_preservesCofilteredLimits hK).2 c hlim
  exact ⟨c, hbase, hlim, hlimCat⟩

/-- The apex of `cofilteredRTopLimitConeOfCompletion hK D` is strictly the value of the coherent
limit functor `cofilteredRTopLimitFunctor hK` at `D`. -/
theorem cofilteredRTopLimitFunctor_vertex {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (hK : IsFiltered K.op) (D : K ⟶ (rTop.{u} : SSet.{u + 2})) :
    (cofilteredRTopLimitFunctor hK).app (op ⦋0⦌) (functionSpaceVertexEquiv K _ D) =
      (cofilteredRTopLimitConeOfCompletion hK D).apex := by
  let s := cofilteredRTopLimitCompletion hK
  let v := s.app (op ⦋0⦌) (functionSpaceVertexEquiv K _ D)
  let c := (functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 2}) K) _).symm v
  change (diagramEvaluation (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K) _).app (op ⦋0⦌) v =
    SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ c)
  have hv : functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 2}) K) _ c = v :=
    Equiv.apply_symm_apply _ _
  rw [← hv]
  have h := congrArg SSet.yonedaEquiv
    (diagramEvaluation_vertex (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K) c)
  rwa [Equiv.apply_symm_apply] at h

/-- **Strict existence and uniqueness of lifted cone morphisms in `hFun(K◁, RTop)`.**
For any `u`-small cofiltered shape `K`, any two limit cones `L₀` over `D₀` and `L₁` over `D₁`,
and any morphism `m : diagramHomotopyObject D₀ ⟶ diagramHomotopyObject D₁` in the homotopy
category of diagrams `Fun(K, RTop)`, there is a unique morphism
`k : diagramHomotopyObject L₀.cone ⟶ diagramHomotopyObject L₁.cone` in `hFun(K◁, RTop)` whose
restriction to `K` is `m` (up to the canonical base-restriction identification). -/
theorem existsUnique_coneHom_of_diagramHom {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (hK : IsFiltered K.op) {D₀ D₁ : K ⟶ (rTop.{u} : SSet.{u + 2})}
    (L₀ : CofilteredRTopLimitCone D₀) (L₁ : CofilteredRTopLimitCone D₁)
    (m : diagramHomotopyObject D₀ ⟶ diagramHomotopyObject D₁) :
    let R := SSet.mapHomotopyCategory
      ((pre (simplicialJoinInr (Δ[0] : SSet.{u + 2}) K)).app (rTop.{u} : SSet.{u + 2}))
    let e₀ : R.obj (diagramHomotopyObject L₀.cone) = diagramHomotopyObject D₀ :=
      (diagramHomotopyObject_restriction (simplicialJoinInr (Δ[0] : SSet.{u + 2}) K) L₀.cone).trans
        (congrArg diagramHomotopyObject L₀.cone_base)
    let e₁ : R.obj (diagramHomotopyObject L₁.cone) = diagramHomotopyObject D₁ :=
      (diagramHomotopyObject_restriction (simplicialJoinInr (Δ[0] : SSet.{u + 2}) K) L₁.cone).trans
        (congrArg diagramHomotopyObject L₁.cone_base)
    ∃! k : diagramHomotopyObject L₀.cone ⟶ diagramHomotopyObject L₁.cone,
      R.map k = eqToHom e₀ ≫ m ≫ eqToHom e₁.symm := by
  intro R e₀ e₁
  obtain ⟨k, hk⟩ := exists_limitConeHom_lift L₀.cone L₁.cone L₁.isLimitInRTop
    (eqToHom e₀ ≫ m ≫ eqToHom e₁.symm)
  have hkR : R.map k = eqToHom e₀ ≫ m ≫ eqToHom e₁.symm := hk
  refine ⟨k, hkR, fun k' hk' ↦ ?_⟩
  let X := (ihom (simplicialJoin (Δ[0] : SSet.{u + 2}) K)).obj (rTop.{u} : SSet.{u + 2})
  let P := limitConeObjects K (rTop.{u} : SSet.{u + 2})
  let : X.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj (rTop.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (fullSubcategory X P : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory P
  let x₀ : (fullSubcategory X P : SSet.{u + 2}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 2}) K) _ L₀.cone,
      (mem_fullSubcategory_obj_zero P _).2 (by
        change IsLimitDiagram
          ((functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 2}) K) _).symm
            (functionSpaceVertexEquiv _ _ L₀.cone))
        rw [Equiv.symm_apply_apply]
        exact L₀.isLimitInRTop)⟩
  let x₁ : (fullSubcategory X P : SSet.{u + 2}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 2}) K) _ L₁.cone,
      (mem_fullSubcategory_obj_zero P _).2 (by
        change IsLimitDiagram
          ((functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 2}) K) _).symm
            (functionSpaceVertexEquiv _ _ L₁.cone))
        rw [Equiv.symm_apply_apply]
        exact L₁.isLimitInRTop)⟩
  have hIff : (mapHomotopyCategory (fullSubcategory X P).ι).FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι P).ordinary.some
  have hTriv := trivialKanFibrations_limitConeRestriction_rTop hK
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  have hEqv : SimplicialMap.IsCategoricalEquivalence
      (limitConeRestriction K (rTop.{u} : SSet.{u + 2})) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalence_of_rlp_monomorphisms hTriv)
  let : (mapHomotopyCategory (limitConeRestriction K (rTop.{u} : SSet.{u + 2}))).IsEquivalence :=
    hEqv.isEquivalence_mapHomotopyCategory
  let kX : (mapHomotopyCategory (fullSubcategory X P).ι).obj (HomotopyCategory.mk x₀) ⟶
      (mapHomotopyCategory (fullSubcategory X P).ι).obj (HomotopyCategory.mk x₁) := k
  let k'X : (mapHomotopyCategory (fullSubcategory X P).ι).obj (HomotopyCategory.mk x₀) ⟶
      (mapHomotopyCategory (fullSubcategory X P).ι).obj (HomotopyCategory.mk x₁) := k'
  let a : HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk x₁ := hIff.preimage kX
  let b : HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk x₁ := hIff.preimage k'X
  have ha : (mapHomotopyCategory (fullSubcategory X P).ι).map a = kX := hIff.map_preimage kX
  have hb : (mapHomotopyCategory (fullSubcategory X P).ι).map b = k'X := hIff.map_preimage k'X
  have hComp : mapHomotopyCategory (limitConeRestriction K (rTop.{u} : SSet.{u + 2})) =
      mapHomotopyCategory (fullSubcategory X P).ι ⋙ R := by
    rw [limitConeRestriction]
    exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)
  have hMap (u : HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk x₁) :
      (mapHomotopyCategory (limitConeRestriction K (rTop.{u} : SSet.{u + 2}))).map u =
        eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk x₀)) hComp) ≫
          R.map ((mapHomotopyCategory (fullSubcategory X P).ι).map u) ≫
          eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk x₁)) hComp).symm := by
    generalize hF : mapHomotopyCategory (limitConeRestriction K (rTop.{u} : SSet.{u + 2})) = F at hComp
    subst hComp
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hab : (mapHomotopyCategory (limitConeRestriction K (rTop.{u} : SSet.{u + 2}))).map a =
      (mapHomotopyCategory (limitConeRestriction K (rTop.{u} : SSet.{u + 2}))).map b := by
    rw [hMap a, hMap b, ha, hb]
    change eqToHom _ ≫ R.map k ≫ eqToHom _ = eqToHom _ ≫ R.map k' ≫ eqToHom _
    rw [hkR, hk']
  have hab' : a = b :=
    (mapHomotopyCategory (limitConeRestriction K (rTop.{u} : SSet.{u + 2}))).map_injective hab
  change k'X = kX
  rw [← ha, ← hb, hab']

/-- Helper identifying the evaluated object of `diagramEvaluation` on a limit cone. -/
private theorem mapHomotopyCategory_diagramEvaluation_cone
    {K : SSet.{u + 2}} {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (L : CofilteredRTopLimitCone D) :
    (mapHomotopyCategory
        (diagramEvaluation (simplicialLeftConePoint.app K) (rTop.{u} : SSet.{u + 2}))).obj
      (diagramHomotopyObject L.cone) = HomotopyCategory.mk L.apex :=
  congrArg HomotopyCategory.mk (CofilteredRTopLimitCone.diagramEvaluation_cone_apex L)

/-- The canonical morphism `L₀.apex ⟶ L₁.apex` in `hRTop` induced by a diagram morphism
`m : diagramHomotopyObject D₀ ⟶ diagramHomotopyObject D₁` in `hFun(K, RTop)`. -/
def inducedApexHom {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (hK : IsFiltered K.op)
    {D₀ D₁ : K ⟶ (rTop.{u} : SSet.{u + 2})}
    (L₀ : CofilteredRTopLimitCone D₀) (L₁ : CofilteredRTopLimitCone D₁)
    (m : diagramHomotopyObject D₀ ⟶ diagramHomotopyObject D₁) :
    HomotopyCategory.mk L₀.apex ⟶ HomotopyCategory.mk L₁.apex :=
  eqToHom (mapHomotopyCategory_diagramEvaluation_cone L₀).symm ≫
    (mapHomotopyCategory
      (diagramEvaluation (simplicialLeftConePoint.app K) (rTop.{u} : SSet.{u + 2}))).map
      (existsUnique_coneHom_of_diagramHom hK L₀ L₁ m).choose ≫
    eqToHom (mapHomotopyCategory_diagramEvaluation_cone L₁)

/-- `inducedApexHom` sends the identity diagram morphism to the identity on the limit apex. -/
theorem inducedApexHom_id {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (hK : IsFiltered K.op)
    {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (L : CofilteredRTopLimitCone D) :
    inducedApexHom hK L L (𝟙 (diagramHomotopyObject D)) = 𝟙 (HomotopyCategory.mk L.apex) := by
  have huniq := (existsUnique_coneHom_of_diagramHom hK L L (𝟙 (diagramHomotopyObject D))).choose_spec.2
    (𝟙 (diagramHomotopyObject L.cone)) (by
      change (SSet.mapHomotopyCategory _).map (𝟙 _) = _
      rw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
      rfl)
  dsimp only [inducedApexHom]
  rw [← huniq, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- `inducedApexHom` respects composition of diagram morphisms in `hFun(K, RTop)`. -/
theorem inducedApexHom_comp {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (hK : IsFiltered K.op)
    {D₀ D₁ D₂ : K ⟶ (rTop.{u} : SSet.{u + 2})}
    (L₀ : CofilteredRTopLimitCone D₀) (L₁ : CofilteredRTopLimitCone D₁)
    (L₂ : CofilteredRTopLimitCone D₂)
    (m₀ : diagramHomotopyObject D₀ ⟶ diagramHomotopyObject D₁)
    (m₁ : diagramHomotopyObject D₁ ⟶ diagramHomotopyObject D₂) :
    inducedApexHom hK L₀ L₂ (m₀ ≫ m₁) =
      inducedApexHom hK L₀ L₁ m₀ ≫ inducedApexHom hK L₁ L₂ m₁ := by
  let k₀ := (existsUnique_coneHom_of_diagramHom hK L₀ L₁ m₀).choose
  let k₁ := (existsUnique_coneHom_of_diagramHom hK L₁ L₂ m₁).choose
  have hk₀ := (existsUnique_coneHom_of_diagramHom hK L₀ L₁ m₀).choose_spec.1
  have hk₁ := (existsUnique_coneHom_of_diagramHom hK L₁ L₂ m₁).choose_spec.1
  have hcomp : (existsUnique_coneHom_of_diagramHom hK L₀ L₂ (m₀ ≫ m₁)).choose = k₀ ≫ k₁ := by
    refine ((existsUnique_coneHom_of_diagramHom hK L₀ L₂ (m₀ ≫ m₁)).choose_spec.2
      (k₀ ≫ k₁) ?_).symm
    change (SSet.mapHomotopyCategory _).map (k₀ ≫ k₁) = _
    rw [Functor.map_comp, hk₀, hk₁]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  dsimp only [inducedApexHom]
  rw [hcomp, Functor.map_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

/-- An isomorphism of diagrams in `hFun(K, RTop)` induces an isomorphism of limit apexes in
`hRTop`. -/
theorem isIso_inducedApexHom_of_isIso {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (hK : IsFiltered K.op) {D₀ D₁ : K ⟶ (rTop.{u} : SSet.{u + 2})}
    (L₀ : CofilteredRTopLimitCone D₀) (L₁ : CofilteredRTopLimitCone D₁)
    (m : diagramHomotopyObject D₀ ⟶ diagramHomotopyObject D₁) [IsIso m] :
    IsIso (inducedApexHom hK L₀ L₁ m) :=
  ⟨inducedApexHom hK L₁ L₀ (inv m),
    by rw [← inducedApexHom_comp, IsIso.hom_inv_id, inducedApexHom_id],
    by rw [← inducedApexHom_comp, IsIso.inv_hom_id, inducedApexHom_id]⟩

/-! ### Section 5: Precomposition / index reindexing and coinitial invariance -/

/-- Reindexing a cone `c : K◁ ⟶ RTop` along a map of indices `u : J ⟶ K` produces a cone over
`u ≫ D` with the same apex. -/
def reindexCone {J K : SSet.{u + 2}} (u : J ⟶ K)
    (c : simplicialLeftCone K ⟶ (rTop.{u} : SSet.{u + 2})) :
    simplicialLeftCone J ⟶ (rTop.{u} : SSet.{u + 2}) :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ u) ≫ c

/-- Reindexing a cone along `u : J ⟶ K` restricts on `J` to `u ≫ D`. -/
theorem reindexCone_base {J K : SSet.{u + 2}} (u : J ⟶ K)
    {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (L : CofilteredRTopLimitCone D) :
    simplicialLeftConeDiagram.app J ≫ reindexCone u L.cone = u ≫ D := by
  dsimp only [reindexCone]
  change simplicialJoinInr (Δ[0] : SSet.{u + 2}) J ≫
    (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ u) ≫ L.cone) = _
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  exact congrArg (u ≫ ·) L.cone_base

/-- Reindexing a cone along `u : J ⟶ K` preserves its cone apex strictly. -/
theorem reindexCone_point {J K : SSet.{u + 2}} (u : J ⟶ K)
    {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (L : CofilteredRTopLimitCone D) :
    simplicialLeftConePoint.app J ≫ reindexCone u L.cone = SSet.const L.apex := by
  dsimp only [reindexCone]
  change simplicialJoinInl (Δ[0] : SSet.{u + 2}) J ≫
    (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ u) ≫ L.cone) = _
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  exact L.cone_point

/-- **Canonical comparison morphism under index precomposition `u : J ⟶ K`.**
Factoring the reindexed cone `reindexCone u L.cone` through any limit cone `L'` over `u ≫ D`
yields a literal cone factorization `Δ[1] ⋆ J ⟶ RTop` and a geometric morphism edge
`L.apex ⟶ L'.apex` in `RTop`. -/
theorem exists_reindexingComparison {J K : SSet.{u + 2}} (u : J ⟶ K)
    {D : K ⟶ (rTop.{u} : SSet.{u + 2})}
    (L : CofilteredRTopLimitCone D) (L' : CofilteredRTopLimitCone (u ≫ D)) :
    ∃ (F : simplicialJoin (Δ[1] : SSet.{u + 2}) J ⟶ (rTop.{u} : SSet.{u + 2}))
      (e : Edge L.apex L'.apex),
      simplicialJoinInr (Δ[1] : SSet.{u + 2}) J ≫ F = u ≫ D ∧
      simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 J) ≫ F =
        reindexCone u L.cone ∧
      simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 J) ≫ F = L'.cone ∧
      SSet.yonedaEquiv (simplicialJoinInl (Δ[1] : SSet.{u + 2}) J ≫ F) = e.edge := by
  obtain ⟨F, hbase, h1, h0⟩ := L'.exists_coneFactorization (reindexCone u L.cone) (reindexCone_base u L)
  have hsrc : (rTop.{u} : SSet.{u + 2}).δ 1
      (SSet.yonedaEquiv (simplicialJoinInl (Δ[1] : SSet.{u + 2}) J ≫ F)) = L.apex := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      show SSet.stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 2}) J =
        simplicialJoinInl (Δ[0] : SSet.{u + 2}) J ≫
          simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 J) from
        (simplicialJoinInl_naturality _ _).symm,
      Category.assoc, h1]
    change SSet.yonedaEquiv (simplicialLeftConePoint.app J ≫ reindexCone u L.cone) = L.apex
    rw [reindexCone_point, SSet.yonedaEquiv_const]
  have htgt : (rTop.{u} : SSet.{u + 2}).δ 0
      (SSet.yonedaEquiv (simplicialJoinInl (Δ[1] : SSet.{u + 2}) J ≫ F)) = L'.apex := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      show SSet.stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 2}) J =
        simplicialJoinInl (Δ[0] : SSet.{u + 2}) J ≫
          simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 J) from
        (simplicialJoinInl_naturality _ _).symm,
      Category.assoc, h0]
    exact rfl
  exact ⟨F, Edge.mk _ hsrc htgt, hbase, h1, h0, rfl⟩

/-- **Coinitial (opposite-cofinal) invariance of cofiltered limit cones in `RTop`.**
If `opFunctor.map u : J.op ⟶ K.op` is cofinal, reindexing a cofiltered limit cone `L` along `u`
produces a limit cone over `u ≫ D` in both `RTop` and `Ĉat∞`, with the exact same apex `L.apex`. -/
def reindexCofilteredRTopLimitCone {J K : SSet.{u + 2}} (u : J ⟶ K)
    (hu : IsCofinal (opFunctor.map u)) {D : K ⟶ (rTop.{u} : SSet.{u + 2})}
    (L : CofilteredRTopLimitCone D) :
    CofilteredRTopLimitCone (u ≫ D) where
  cone := reindexCone u L.cone
  cone_base := reindexCone_base u L
  isLimitInRTop := (isLimitDiagram_restrict_iff_of_op_cofinal hu L.cone).1 L.isLimitInRTop
  isLimitInCatInfinity := by
    have h := (isLimitDiagram_restrict_iff_of_op_cofinal hu (L.cone ≫ rTop.{u}.ι)).1
      L.isLimitInCatInfinity
    have heq : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ u) ≫ (L.cone ≫ rTop.{u}.ι) =
        reindexCone u L.cone ≫ rTop.{u}.ι := by
      dsimp only [reindexCone]
      rw [Category.assoc]
    rwa [heq] at h

/-- When `u.op` is cofinal, the limit apex over `D` is isomorphic in `hRTop` to any limit apex over
`u ≫ D`. -/
theorem nonempty_iso_apex_of_op_cofinal {J K : SSet.{u + 2}} (u : J ⟶ K)
    (hu : IsCofinal (opFunctor.map u)) {D : K ⟶ (rTop.{u} : SSet.{u + 2})}
    (L : CofilteredRTopLimitCone D) (L' : CofilteredRTopLimitCone (u ≫ D)) :
    Nonempty (HomotopyCategory.mk L.apex ≅ HomotopyCategory.mk L'.apex) := by
  let Lre := reindexCofilteredRTopLimitCone u hu L
  have hapex : Lre.apex = L.apex := by
    rw [CofilteredRTopLimitCone.apex]
    change SSet.yonedaEquiv (simplicialLeftConePoint.app J ≫ reindexCone u L.cone) = L.apex
    rw [reindexCone_point, SSet.yonedaEquiv_const]
  rw [← hapex]
  exact Lre.nonempty_iso_apex_of_areHomotopic_base L' (AreHomotopic.refl _)

/-! ### Section 6: Disjoint Hub #4352 receiver package -/

/-- The cofiltered space-diagram data extracted from a pro-space presentation (matching the fields
of `CofilteredProSpacePresentation` without duplicating its construction). -/
structure CofilteredSpaceDiagram where
  /-- The small cofiltered indexing simplicial set. -/
  index : SSet.{u}
  /-- The opposite of the index is a small filtered ∞-category. -/
  filteredOpposite : IsKappaFiltered index.op Cardinal.aleph0.{u}
  /-- The cofiltered diagram of actual spaces. -/
  diagram : (SSet.uliftFunctor.{u + 1, u}).obj index ⟶ spaces.{u}

/-- A supplied coherent representable-slice functor `𝒮↑ ⟶ RTop` (owned by the sibling
representable-slice scope and received as an explicit interface here). -/
structure SuppliedRepresentableSliceFunctor where
  /-- The coherent representable-slice functor into `RTop`. -/
  toRTop : (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u} ⟶ (rTop.{u} : SSet.{u + 2})

namespace SuppliedRepresentableSliceFunctor

/-- Build a `SuppliedRepresentableSliceFunctor` from an `LTop`-variance representable-slice
functor `(𝒮↑)ᵒᵖ ⟶ LTop` via `lTopToRTopOp : LTop ⟶ RTopᵒᵖ` (HTT Corollary 6.3.1.8). -/
def ofLTop
    (toLTop : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}).op ⟶ (LTop.{u} : SSet.{u + 2})) :
    SuppliedRepresentableSliceFunctor.{u} where
  toRTop :=
    (opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u})).inv ≫
      dualizeLTopDiagram toLTop

end SuppliedRepresentableSliceFunctor

namespace CofilteredSpaceDiagram

/-- The lifted indexing shape
`(SSet.uliftFunctor.{u + 2, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj P.index)` in the
ambient universe `SSet.{u + 2}` of `RTop`. -/
abbrev liftedIndex (P : CofilteredSpaceDiagram.{u}) : SSet.{u + 2} :=
  (SSet.uliftFunctor.{u + 2, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj P.index)

/-- The lifted index is `u`-small. -/
instance small_liftedIndex (P : CofilteredSpaceDiagram.{u}) :
    FunctorToTypes.Small.{u} P.liftedIndex :=
  small_uliftFunctor_twoStep P.index

/-- The opposite of the lifted index is filtered. -/
theorem isFiltered_liftedIndex_op (P : CofilteredSpaceDiagram.{u}) :
    IsFiltered P.liftedIndex.op :=
  isFiltered_op_ulift_twoStep P.filteredOpposite

/-- The induced cofiltered diagram `P.liftedIndex ⟶ RTop` obtained by lifting `P.diagram` and
composing with a supplied coherent representable-slice functor `S`. -/
@[expose] def inducedRTopDiagram (P : CofilteredSpaceDiagram.{u})
    (S : SuppliedRepresentableSliceFunctor.{u}) :
    P.liftedIndex ⟶ (rTop.{u} : SSet.{u + 2}) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map P.diagram ≫ S.toRTop

/-- Unfolding and factorization equality for `CofilteredSpaceDiagram.inducedRTopDiagram`. -/
@[simp] theorem inducedRTopDiagram_eq (P : CofilteredSpaceDiagram.{u})
    (S : SuppliedRepresentableSliceFunctor.{u}) :
    P.inducedRTopDiagram S =
      (SSet.uliftFunctor.{u + 2, u + 1}).map P.diagram ≫ S.toRTop :=
  rfl

end CofilteredSpaceDiagram

/-- **The disjoint `RTop` cofiltered slice-limit receiver (Hub #4352, HTT Remark 7.1.6.15).**
Given a cofiltered space diagram `P` (from a pro-space presentation) and a supplied coherent
representable-slice functor `S : 𝒮↑ ⟶ RTop`, returns an actual literal cofiltered limit cone in
`RTop` extending `P.inducedRTopDiagram S`, together with preservation in `Ĉat∞` and all universal
factorization / mapping-space properties of `CofilteredRTopLimitCone`. -/
def receiveCofilteredSliceLimit (P : CofilteredSpaceDiagram.{u})
    (S : SuppliedRepresentableSliceFunctor.{u}) :
    CofilteredRTopLimitCone (P.inducedRTopDiagram S) :=
  cofilteredRTopLimitCone P.isFiltered_liftedIndex_op (P.inducedRTopDiagram S)

/-- **Homotopy invariance in the supplied representable-slice functor.**
Homotopic representable-slice functors yield homotopic cofiltered slice-limit cones and isomorphic
limit ∞-topoi in `hRTop`. -/
theorem receiveCofilteredSliceLimit_iso_of_areHomotopic_sliceFunctor
    (P : CofilteredSpaceDiagram.{u}) {S₁ S₂ : SuppliedRepresentableSliceFunctor.{u}}
    (hS : AreHomotopic S₁.toRTop S₂.toRTop) :
    AreHomotopic (receiveCofilteredSliceLimit P S₁).cone (receiveCofilteredSliceLimit P S₂).cone ∧
      Nonempty (HomotopyCategory.mk (receiveCofilteredSliceLimit P S₁).apex ≅
        HomotopyCategory.mk (receiveCofilteredSliceLimit P S₂).apex) := by
  have hD : AreHomotopic (P.inducedRTopDiagram S₁) (P.inducedRTopDiagram S₂) :=
    hS.comp_left ((SSet.uliftFunctor.{u + 2, u + 1}).map P.diagram)
  exact ⟨(receiveCofilteredSliceLimit P S₁).areHomotopic_of_areHomotopic_base
      (receiveCofilteredSliceLimit P S₂) hD,
    (receiveCofilteredSliceLimit P S₁).nonempty_iso_apex_of_areHomotopic_base
      (receiveCofilteredSliceLimit P S₂) hD⟩

/-- **Homotopy invariance in the cofiltered space diagram.**
Homotopic cofiltered space diagrams on the same index yield homotopic cofiltered slice-limit cones
and isomorphic limit ∞-topoi in `hRTop`. -/
theorem receiveCofilteredSliceLimit_iso_of_areHomotopic_diagram
    {I : SSet.{u}} (hI : IsKappaFiltered I.op Cardinal.aleph0.{u})
    {d₁ d₂ : (SSet.uliftFunctor.{u + 1, u}).obj I ⟶ spaces.{u}}
    (hd : AreHomotopic d₁ d₂) (S : SuppliedRepresentableSliceFunctor.{u}) :
    let P₁ : CofilteredSpaceDiagram.{u} := ⟨I, hI, d₁⟩
    let P₂ : CofilteredSpaceDiagram.{u} := ⟨I, hI, d₂⟩
    AreHomotopic (receiveCofilteredSliceLimit P₁ S).cone (receiveCofilteredSliceLimit P₂ S).cone ∧
      Nonempty (HomotopyCategory.mk (receiveCofilteredSliceLimit P₁ S).apex ≅
        HomotopyCategory.mk (receiveCofilteredSliceLimit P₂ S).apex) := by
  intro P₁ P₂
  have hD : AreHomotopic (P₁.inducedRTopDiagram S) (P₂.inducedRTopDiagram S) :=
    (hd.uliftFunctor_map.{u + 1, u + 2}).comp_right S.toRTop
  exact ⟨(receiveCofilteredSliceLimit P₁ S).areHomotopic_of_areHomotopic_base
      (receiveCofilteredSliceLimit P₂ S) hD,
    (receiveCofilteredSliceLimit P₁ S).nonempty_iso_apex_of_areHomotopic_base
      (receiveCofilteredSliceLimit P₂ S) hD⟩

/-- Lifting a cofinal map across `SSet.uliftFunctor` (commuting with `opFunctor`) preserves
cofinality of the opposite. -/
theorem isCofinal_op_uliftTwoStep {I J : SSet.{u}} (u : I ⟶ J)
    (hu : IsCofinal (opFunctor.map u)) :
    IsCofinal (opFunctor.map
      ((SSet.uliftFunctor.{u + 2, u + 1}).map ((SSet.uliftFunctor.{u + 1, u}).map u))) := by
  let L1 := SSet.uliftFunctor.{u + 1, u}
  let L2 := SSet.uliftFunctor.{u + 2, u + 1}
  have h1 : IsCofinal (L1.map (opFunctor.map u)) := (isCofinal_cofinalLift_iff _).2 hu
  have h2 : IsCofinal (L2.map (L1.map (opFunctor.map u))) := (isCofinal_cofinalLift_iff _).2 h1
  let e (X : SSet.{u}) : (L2.obj (L1.obj X)).op ≅ L2.obj (L1.obj X.op) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)
  have hnat : opFunctor.map (L2.map (L1.map u)) =
      (e I).hom ≫ L2.map (L1.map (opFunctor.map u)) ≫ (e J).inv := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  rw [hnat]
  exact (isCofinal_of_isIso (e I).hom).comp (h2.comp (isCofinal_of_isIso (e J).inv))

/-- **Coinitial reindexing invariance for the slice-limit receiver.**
Given a map `u : P₁.index ⟶ P₂.index` in `SSet.{u}` whose opposite `u.op` is cofinal and which
strictly commutes with the space diagrams (`u↑ ≫ P₂.diagram = P₁.diagram`), the received limit
∞-topoi of `P₂` and `P₁` are isomorphic in `hRTop`. -/
theorem receiveCofilteredSliceLimit_iso_of_op_cofinal
    {P₁ P₂ : CofilteredSpaceDiagram.{u}} (u : P₁.index ⟶ P₂.index)
    (hu : IsCofinal (opFunctor.map u))
    (hcomm : (SSet.uliftFunctor.{u + 1, u}).map u ≫ P₂.diagram = P₁.diagram)
    (S : SuppliedRepresentableSliceFunctor.{u}) :
    Nonempty (HomotopyCategory.mk (receiveCofilteredSliceLimit P₂ S).apex ≅
      HomotopyCategory.mk (receiveCofilteredSliceLimit P₁ S).apex) := by
  let uL : P₁.liftedIndex ⟶ P₂.liftedIndex :=
    (SSet.uliftFunctor.{u + 2, u + 1}).map ((SSet.uliftFunctor.{u + 1, u}).map u)
  have hdiag : P₁.inducedRTopDiagram S = uL ≫ P₂.inducedRTopDiagram S := by
    dsimp only [uL, CofilteredSpaceDiagram.inducedRTopDiagram]
    rw [← Category.assoc, ← Functor.map_comp, hcomm]
  let L₁' : CofilteredRTopLimitCone (uL ≫ P₂.inducedRTopDiagram S) :=
    (receiveCofilteredSliceLimit P₁ S).cast hdiag
  rw [← (receiveCofilteredSliceLimit P₁ S).cast_apex hdiag]
  exact nonempty_iso_apex_of_op_cofinal uL (isCofinal_op_uliftTwoStep u hu)
    (receiveCofilteredSliceLimit P₂ S) L₁'

end

end HigherToposTheory.ToposShape
