module

public import HigherToposTheory.Chapter2.ContravariantModelCategory
public import HigherToposTheory.Chapter2.SimplicialPresheafChangeOfBaseEquivalence

import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentFirstFiberComparison
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter3.MarkedStraighteningCofibrations
import HigherToposTheory.Chapter2.CoherentUnstraighteningRightFibration
import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import HigherToposTheory.Chapter2.RightMappingQuillenEquivalence
import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import HigherToposTheory.Chapter4.FirstFiberWeakEquivalence
import HigherToposTheory.Chapter4.ContravariantRightFibrationRecognition
import HigherToposTheory.Chapter1.GeometricKanComparison
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.LiftingProperties.Over

/-!
# Straightening and unstraightening as a Quillen equivalence

This module formalizes
[HTT Theorem 2.2.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=92)
(April 9, 2017, printed p. 74): for every simplicial set `S`, small simplicial category `C`,
and simplicial functor `φ : C[S] ⟶ Cᵒᵖ` (or equivalently `φ : C[S] ⟶ B` targeting simplicial
presheaves on `B`), the straightening–unstraightening adjunction
`(St_φ, Un_φ)` is a Quillen adjunction between the contravariant model structure on
`Over S` and the projective Kan–Quillen model structure on simplicial diagrams. Whenever
`φ` is an equivalence of simplicial categories (`SimplicialFunctor.IsGeometricEquivalence φ`),
`(St_φ, Un_φ)` is a Quillen equivalence.

## Proof outline
1. **Preservation of cofibrations** (`coherentStraightening_preservesCofibrations`): for any
   `φ`, `Un_φ` sends componentwise trivial Kan fibrations to maps lifting on the right against
   all monomorphisms over `S` (`MarkedStraighteningCofibrations.unstraightening_lift`).
2. **Preservation of contravariant weak equivalences at `φ = 𝟙 C[S]`**
   (`coherentStraightening_identity_preservesWeakEquivalences`): a contravariant equivalence
   `f : P ⟶ Q` over `S` induces a categorical equivalence of simplicial relative cones
   (`isCategoricalEquivalence_relativeRightConeMap_of_contravariantHEquivalence`), hence a
   geometric weak equivalence on every coherent hom space; under the natural isomorphism
   `coherentRelativeConeIdentityIso`, this identifies `(St_{𝟙 C[S]}).map f` as a projective
   weak equivalence.
3. **Quillen adjunction for arbitrary `φ`** (`isQuillenAdjunction_coherentStraightening`):
   follows from `φ = 𝟙 C[S]` and `SimplicialPresheafDiagram.isQuillenAdjunction_extendAdjunction`
   via `coherentStraighteningTargetChange (𝟙 _) φ`.
4. **Quillen equivalence at `φ = 𝟙 C[S]`** (`coherentStraightening_identity_weakEquivalenceCriterion`):
   checked directly via `IsQuillenAdjunction.WeakEquivalenceCriterion` using right-anodyne
   factorization, HTT Corollary 2.2.3.13 (`contravariantHEquivalences_iff_rightFibrationPointwiseEquivalence`),
   `coherentFirstFiberComparison_mate`, HTT Proposition 2.2.3.15
   (`simplicialGeometricWeakEquivalences_coherentFirstFiberComparison`), and HTT Proposition
   2.2.2.9 / Corollary 2.2.2.10 (`RightMappingQuillenEquivalence` / `RightMappingGeometricCounit`).
5. **Quillen equivalence for arbitrary geometric equivalences `φ`**
   (`isQuillenEquivalence_coherentStraightening`): combines the identity case with the
   simplicial change-of-base Quillen equivalence of HTT Proposition A.3.3.8
   (`SimplicialPresheafDiagram.extendAdjunction_weakEquivalenceCriterion`).
6. **Covariant form** (`exists_straighteningQuillenEquivalence`): transports along the
   canonical equivalence `covariantDiagramEquiv C` to the literal printed statement on
   `Over S ⇄ SimplicialDiagramCategory C`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory HomotopicalAlgebra
open MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map homMap homMap_comp realizedHomMap)
open scoped Simplicial SSet.modelCategoryQuillen SimplicialSelfEnrichment

universe u

namespace HigherToposTheory

noncomputable section

/-! ## Step 1: Preservation of cofibrations for arbitrary `φ` -/

section Cofibrations

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)

set_option backward.isDefEq.respectTransparency false in
private theorem coherentStraightening_map_lifts {P Q : Over S} (i : P ⟶ Q) [Mono i.left]
    {F G : SimplicialPresheafDiagram B} (p : F ⟶ G)
    (hp : SimplicialPresheafDiagram.projectiveTrivialFibrations B p) :
    HasLiftingProperty ((coherentStraighteningFunctor φ).map i) p := by
  apply ((coherentStraighteningAdjunction φ).hasLiftingProperty_iff i p).2
  let U := coherentUnstraighteningFunctor φ
  let : HasLiftingProperty i.left (U.map p).left :=
    hasLiftingProperty_left_of_forall_over i.left (U.map p)
      (fun a ↦ unstraightening_lift φ p hp _ a)
  exact HasLiftingProperty.over i (U.map p)

/-- Coherent straightening sends every contravariant cofibration (monomorphism over `S`)
to a projective cofibration of simplicial presheaves. -/
theorem coherentStraightening_preservesCofibrations {P Q : Over S} (i : P ⟶ Q)
    (hi : contravariantCofibrations S i) :
    SimplicialPresheafDiagram.projectiveCofibrations B ((coherentStraighteningFunctor φ).map i) := by
  let : Mono i.left := (contravariantCofibrations_iff i).1 hi
  intro F G p hp
  exact coherentStraightening_map_lifts φ i p hp

end Cofibrations

/-! ## Step 2: Preservation of contravariant weak equivalences at `φ = 𝟙 C[S]` -/

section IdentityWeakEquivalences

variable {S : SSet.{u}}

private abbrev idLabel (S : SSet.{u}) :
    coherentRealization.obj S ⟶ coherentRealization.obj S :=
  𝟙 (coherentRealization.obj S)

private theorem coherentUnstraighteningLabel_id_surjective (S : SSet.{u}) :
    Function.Surjective (coherentUnstraighteningLabel (idLabel S)) := by
  intro x
  let s : S _⦋0⦌ := (coherentRealizationObjectsIso.app S).hom x
  refine ⟨s, ?_⟩
  change (coherentRealizationObjectsIso.app S).inv ((coherentRealizationObjectsIso.app S).hom x) = x
  exact congrFun (congrArg (fun f : _ ⟶ _ ↦ (f : _ → _)) (coherentRealizationObjectsIso.app S).hom_inv_id) x

set_option backward.isDefEq.respectTransparency false in
private theorem coherentRelativeConeIdentityIso_naturality {P Q : Over S} (f : P ⟶ Q) :
    coherentRelativeConeMap f.left f.w (idLabel S) ≫ (coherentRelativeConeIdentityIso Q.hom).hom =
      (coherentRelativeConeIdentityIso P.hom).hom ≫
        coherentRealization.map (Straightening.relativeRightConeMap f.left f.w) := by
  let : PreservesColimits coherentRealization.{u} :=
    coherentRealizationAdjunction.leftAdjoint_preservesColimits
  apply pushout.hom_ext
  · change (pushout.inl _ _ ≫ coherentRelativeConeMap f.left f.w (idLabel S)) ≫
        (coherentRelativeConeIdentityIso Q.hom).hom =
      (pushout.inl _ _ ≫ (coherentRelativeConeIdentityIso P.hom).hom) ≫
        coherentRealization.map (Straightening.relativeRightConeMap f.left f.w)
    rw [coherentRelativeConeMap_coneLeg, Category.assoc,
      coherentRelativeConeIdentityIso_joinLeg, coherentRelativeConeIdentityIso_joinLeg,
      ← coherentRealization.map_comp, ← coherentRealization.map_comp]
    exact congrArg coherentRealization.map (Straightening.cone_map f.left f.w).symm
  · change (coherentRelativeConeBase P.hom (idLabel S) ≫
        coherentRelativeConeMap f.left f.w (idLabel S)) ≫
        (coherentRelativeConeIdentityIso Q.hom).hom =
      (coherentRelativeConeBase P.hom (idLabel S) ≫ (coherentRelativeConeIdentityIso P.hom).hom) ≫
        coherentRealization.map (Straightening.relativeRightConeMap f.left f.w)
    rw [coherentRelativeConeMap_base, coherentRelativeConeIdentityIso_base,
      coherentRelativeConeIdentityIso_base, ← coherentRealization.map_comp]
    exact congrArg coherentRealization.map (Straightening.base_map f.left f.w).symm

set_option backward.isDefEq.respectTransparency false in
/-- At the identity labeling functor `φ = 𝟙 C[S]`, coherent straightening sends every
contravariant weak equivalence over `S` to a projective weak equivalence. -/
theorem coherentStraightening_identity_preservesWeakEquivalences {P Q : Over S}
    (f : P ⟶ Q) (hf : contravariantHEquivalences S f) :
    SimplicialPresheafDiagram.projectiveWeakEquivalences (coherentRealization.obj S)
      ((coherentStraighteningFunctor (𝟙 (coherentRealization.obj S))).map f) := by
  intro x
  obtain ⟨s, rfl⟩ := coherentUnstraighteningLabel_id_surjective S x
  let C := Straightening.relativeRightConeMap f.left f.w
  have hC : SimplicialMap.IsCategoricalEquivalence C :=
    isCategoricalEquivalence_relativeRightConeMap_of_contravariantHEquivalence f hf
  have hFF := ((SimplicialMap.isGeometricEquivalence_iff C).1 hC).1
  let eP := coherentRelativeConeIdentityIso P.hom
  let eQ := coherentRelativeConeIdentityIso Q.hom
  let jP := homMap eP.hom (coherentRelativeConeIdentityIso_label P.hom s)
    (coherentRelativeConeIdentityIso_apex P.hom)
  let jQ := homMap eQ.hom (coherentRelativeConeIdentityIso_label Q.hom s)
    (coherentRelativeConeIdentityIso_apex Q.hom)
  have hjP : IsIso jP := CoherentWeight.isIso_homMap_iso eP _ _
  have hjQ : IsIso jQ := CoherentWeight.isIso_homMap_iso eQ _ _
  have hC_lbl : C.app (op ⦋0⦌) (simplicialRelativeRightConeLabel P.hom s) =
      simplicialRelativeRightConeLabel Q.hom s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Straightening.base_map f.left f.w) (op ⦋0⦌)) s
  have hC_apex : C.app (op ⦋0⦌) (simplicialRelativeRightConeApex P.hom) =
      simplicialRelativeRightConeApex Q.hom := by
    change C.app (op ⦋0⦌) (SSet.yonedaEquiv
        (LeanFormalizations.Quasicategories.simplicialJoinInr P.left Δ[0] ≫
          Straightening.cone P.hom)) =
      SSet.yonedaEquiv
        (LeanFormalizations.Quasicategories.simplicialJoinInr Q.left Δ[0] ≫
          Straightening.cone Q.hom)
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Straightening.cone_map f.left f.w,
      ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.id_comp]
  have hreal_lbl : (coherentRealization.map C).obj (vertex coherentRealization coherentRealizationObjectsIso
      (simplicialRelativeRightConeLabel P.hom s)) =
      vertex coherentRealization coherentRealizationObjectsIso
        (simplicialRelativeRightConeLabel Q.hom s) :=
    (vertex_map coherentRealization coherentRealizationObjectsIso C _).trans
      (congrArg (vertex coherentRealization coherentRealizationObjectsIso) hC_lbl)
  have hreal_apex : (coherentRealization.map C).obj (vertex coherentRealization coherentRealizationObjectsIso
      (simplicialRelativeRightConeApex P.hom)) =
      vertex coherentRealization coherentRealizationObjectsIso
        (simplicialRelativeRightConeApex Q.hom) :=
    (vertex_map coherentRealization coherentRealizationObjectsIso C _).trans
      (congrArg (vertex coherentRealization coherentRealizationObjectsIso) hC_apex)
  have hR_we : simplicialGeometricWeakEquivalences
      (realizedHomMap coherentRealization coherentRealizationObjectsIso C hC_lbl hC_apex) := by
    apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    simp only [realizedHomMap, homMap, Functor.map_comp, isIso_comp_right_iff]
    exact (SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory
      (coherentRealization.map C)).1 hFF _ _
  have hsq : SimplicialPresheafDiagram.component
        ((coherentStraighteningFunctor (idLabel S)).map f)
        (coherentUnstraighteningLabel (idLabel S) s) ≫ jQ =
      jP ≫ realizedHomMap coherentRealization coherentRealizationObjectsIso C hC_lbl hC_apex := by
    rw [coherentStraighteningFunctor_map_component]
    have hnat := coherentRelativeConeIdentityIso_naturality f
    let H := coherentRelativeConeMap f.left f.w (idLabel S) ≫ eQ.hom
    have hbase : (coherentRelativeConeMap f.left f.w (idLabel S)).obj
        ((coherentRelativeConeBase P.hom (idLabel S)).obj
          (coherentUnstraighteningLabel (idLabel S) s)) =
        (coherentRelativeConeBase Q.hom (idLabel S)).obj
          (coherentUnstraighteningLabel (idLabel S) s) :=
      congrArg (fun k : coherentRealization.obj S ⟶ coherentRelativeCone Q.hom (idLabel S) ↦
        k.obj (coherentUnstraighteningLabel (idLabel S) s))
        (coherentRelativeConeMap_base f.left f.w (idLabel S))
    have hsrc : H.obj ((coherentRelativeConeBase P.hom (idLabel S)).obj
        (coherentUnstraighteningLabel (idLabel S) s)) =
        vertex coherentRealization coherentRealizationObjectsIso
          (simplicialRelativeRightConeLabel Q.hom s) := by
      change eQ.hom.obj ((coherentRelativeConeMap f.left f.w (idLabel S)).obj
        ((coherentRelativeConeBase P.hom (idLabel S)).obj
          (coherentUnstraighteningLabel (idLabel S) s))) = _
      rw [hbase]
      exact coherentRelativeConeIdentityIso_label Q.hom s
    have htgt : H.obj (coherentRelativeConeApex P.hom (idLabel S)) =
        vertex coherentRealization coherentRealizationObjectsIso
          (simplicialRelativeRightConeApex Q.hom) := by
      change eQ.hom.obj ((coherentRelativeConeMap f.left f.w (idLabel S)).obj
        (coherentRelativeConeApex P.hom (idLabel S))) = _
      rw [coherentRelativeConeMap_apex (idLabel S) f.left f.w]
      exact coherentRelativeConeIdentityIso_apex Q.hom
    have hlhs := homMap_comp (F := coherentRelativeConeMap f.left f.w (idLabel S)) (G := eQ.hom)
      (H := H) rfl
      (congrArg (fun k : _ ⟶ coherentRelativeCone Q.hom (idLabel S) ↦
        k.obj (coherentUnstraighteningLabel (idLabel S) s))
        (coherentRelativeConeMap_base f.left f.w (idLabel S)))
      (coherentRelativeConeMap_apex (idLabel S) f.left f.w)
      (coherentRelativeConeIdentityIso_label Q.hom s)
      (coherentRelativeConeIdentityIso_apex Q.hom) hsrc htgt
    have hrhs := homMap_comp (F := eP.hom) (G := coherentRealization.map C) (H := H)
      hnat.symm
      (coherentRelativeConeIdentityIso_label P.hom s)
      (coherentRelativeConeIdentityIso_apex P.hom)
      hreal_lbl hreal_apex hsrc htgt
    exact hlhs.trans hrhs.symm
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  apply W.of_postcomp _ jQ (W.of_isIso jQ)
  rw [hsq]
  exact W.comp_mem _ _ (W.of_isIso jP) hR_we

end IdentityWeakEquivalences

/-! ## Step 3: Quillen adjunction for arbitrary `φ` (HTT Theorem 2.2.1.2, Part 1) -/

section QuillenAdjunction

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}

private def straighteningTargetChangeFromId (φ : coherentRealization.obj S ⟶ B) :
    coherentStraighteningFunctor φ ≅
      coherentStraighteningFunctor (idLabel S) ⋙ SimplicialPresheafDiagram.extend φ :=
  eqToIso (congrArg coherentStraighteningFunctor (Category.id_comp φ).symm) ≪≫
    coherentStraighteningTargetChange (idLabel S) φ

/-- **HTT Theorem 2.2.1.2 (Part 1, presheaf form).**
For any simplicial set `S`, small simplicial category `B`, and simplicial functor
`φ : C[S] ⟶ B`, straightening and unstraightening form a Quillen adjunction between
the contravariant model structure on `Over S` and the projective Kan–Quillen model
structure on `SimplicialPresheafDiagram B`. -/
theorem isQuillenAdjunction_coherentStraightening (φ : coherentRealization.obj S ⟶ B)
    [ModelCategory (Over S)] [ModelCategory (SimplicialPresheafDiagram B)]
    (hCS : cofibrations (Over S) = contravariantCofibrations S)
    (hWS : weakEquivalences (Over S) = contravariantHEquivalences S)
    (hCB : cofibrations (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveCofibrations B)
    (hWB : weakEquivalences (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveWeakEquivalences B)
    (hFB : fibrations (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveFibrations B) :
    IsQuillenAdjunction (coherentStraighteningAdjunction φ) where
  map_cofibration _ _ i hi :=
    hCB.symm ▸ coherentStraightening_preservesCofibrations φ i (hCS ▸ hi)
  map_trivialCofibration P Q i hi := by
    obtain ⟨M₀, hC₀, hW₀, hF₀⟩ :=
      SimplicialPresheafDiagram.exists_projectiveModelCategory (coherentRealization.obj S)
    let := M₀
    have qExt := SimplicialPresheafDiagram.isQuillenAdjunction_extendAdjunction φ
      hW₀ hF₀ hWB hFB
    have hi₀ : trivialCofibrations (SimplicialPresheafDiagram (coherentRealization.obj S))
        ((coherentStraighteningFunctor (idLabel S)).map i) :=
      ⟨hC₀.symm ▸ coherentStraightening_preservesCofibrations (idLabel S) i (hCS ▸ hi.1),
        hW₀.symm ▸ coherentStraightening_identity_preservesWeakEquivalences i (hWS ▸ hi.2)⟩
    have hext := qExt.map_trivialCofibration _ hi₀
    let e := straighteningTargetChangeFromId φ
    have hArrow : Arrow.mk ((coherentStraighteningFunctor φ).map i) ≅
        Arrow.mk ((SimplicialPresheafDiagram.extend φ).map
          ((coherentStraighteningFunctor (idLabel S)).map i)) :=
      Arrow.isoMk (e.app P) (e.app Q) (e.hom.naturality i).symm
    exact ((trivialCofibrations (SimplicialPresheafDiagram B)).arrow_mk_iso_iff hArrow).2 hext

end QuillenAdjunction

/-! ## Step 4: Quillen equivalence at `φ = 𝟙 C[S]` and for arbitrary equivalences `φ` -/

section QuillenEquivalence

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}

private theorem coherentFirstFiberMap_eq_vertexFiberMap' {P Q : Over S} (f : P ⟶ Q)
    (s : S _⦋0⦌) :
    vertexFiberMap P.hom Q.hom f.left f.w (SSet.const s) = coherentFirstFiberMap s f := by
  apply pullback.hom_ext
  · rw [vertexFiberMap, pullback.lift_fst, firstFiberMap_fst]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem hasSimplicialHomotopyInverse_iff_geometric_of_kan {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    HasSimplicialHomotopyInverse f ↔ simplicialGeometricWeakEquivalences f :=
  ⟨simplicialGeometricWeakEquivalences_of_homotopyInverse, fun hf ↦
    (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf)⟩

private theorem coherentRightMappingAdjunction_symm_geometric_iff {X Y : SSet.{u}}
    [Y.KanComplex] (f : X ⟶ (rightMappingSingular coherentRealizationObjectsIso).obj Y) :
    simplicialGeometricWeakEquivalences f ↔
      simplicialGeometricWeakEquivalences
        ((coherentRightMappingAdjunction.homEquiv X Y).symm f) := by
  rw [Adjunction.homEquiv_counit]
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hcounit : W (coherentRightMappingAdjunction.counit.app Y) :=
    coherentRightMappingCounit_geometricWeakEquivalence Y
  refine (geometricWeakEquivalence_rightMappingRealization_map_iff f).symm.trans ?_
  exact ⟨fun hf ↦ W.comp_mem _ _ hf hcounit,
    fun hfc ↦ W.of_postcomp _ _ hcounit hfc⟩

set_option backward.isDefEq.respectTransparency false in
/-- Weak-equivalence criterion for `(St_{𝟙 C[S]}, Un_{𝟙 C[S]})`. -/
theorem coherentStraightening_identity_weakEquivalenceCriterion
    [ModelCategory (Over S)]
    [ModelCategory (SimplicialPresheafDiagram (coherentRealization.obj S))]
    (hCS : cofibrations (Over S) = contravariantCofibrations S)
    (hWS : weakEquivalences (Over S) = contravariantHEquivalences S)
    (hCB : cofibrations (SimplicialPresheafDiagram (coherentRealization.obj S)) =
      SimplicialPresheafDiagram.projectiveCofibrations (coherentRealization.obj S))
    (hWB : weakEquivalences (SimplicialPresheafDiagram (coherentRealization.obj S)) =
      SimplicialPresheafDiagram.projectiveWeakEquivalences (coherentRealization.obj S))
    (hFB : fibrations (SimplicialPresheafDiagram (coherentRealization.obj S)) =
      SimplicialPresheafDiagram.projectiveFibrations (coherentRealization.obj S)) :
    (isQuillenAdjunction_coherentStraightening (𝟙 (coherentRealization.obj S))
      hCS hWS hCB hWB hFB).WeakEquivalenceCriterion := by
  intro P F _ hF f
  let : ∀ x, (F.presheaf.value x).KanComplex :=
    (SimplicialPresheafDiagram.isFibrant_iff_kanComplex (coherentRealization.obj S) hFB F).1 hF
  let φ := idLabel S
  let L := coherentStraighteningFunctor φ
  let U := (coherentUnstraighteningFunctor φ).obj F
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  rw [weakEquivalence_iff, hWS, weakEquivalence_iff, hWB]
  -- Factor `f.left` into right anodyne `i : P ⟶ P'` + right fibration `g : P' ⟶ U`.
  let A := factorizationData rightAnodyneExtensions rightFibrations f.left
  let p := A.p ≫ U.hom
  let P' := Over.mk p
  let i : P ⟶ P' := Over.homMk A.i (by
    change A.i ≫ A.p ≫ U.hom = P.hom
    rw [← Category.assoc, A.fac, f.w])
  let g : P' ⟶ U := Over.homMk A.p rfl
  have he : i ≫ g = f := Over.OverMorphism.ext A.fac
  have hi : contravariantHEquivalences S i :=
    contravariantHEquivalences_of_isRightAnodyne i
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 A.hi)
  have hU : rightFibrations U.hom := (isRightFibration_iff_rightFibrations _).1
    (coherentUnstraighteningFunctor_isRightFibration φ F)
  have hp : rightFibrations p := rightFibrations.comp_mem _ _ A.hp hU
  have hLi : SimplicialPresheafDiagram.projectiveWeakEquivalences _ (L.map i) :=
    coherentStraightening_identity_preservesWeakEquivalences i hi
  let α := ((coherentStraighteningAdjunction φ).homEquiv P F).symm f
  let β := ((coherentStraighteningAdjunction φ).homEquiv P' F).symm g
  have hαβ : L.map i ≫ β = α := by
    rw [← (coherentStraighteningAdjunction φ).homEquiv_naturality_left_symm i g, he]
  have hfg : contravariantHEquivalences S f ↔ contravariantHEquivalences S g :=
    ⟨fun hf ↦ contravariantHEquivalences_of_precomp hi (he.symm ▸ hf),
      fun hg ↦ he ▸ contravariantHEquivalences_of_comp hi hg⟩
  have hαβ_iff : SimplicialPresheafDiagram.projectiveWeakEquivalences _ β ↔
      SimplicialPresheafDiagram.projectiveWeakEquivalences _ α := by
    refine forall_congr' fun x ↦ ?_
    have hcomp := congrArg (fun t ↦ SimplicialPresheafDiagram.component t x) hαβ
    rw [SimplicialPresheafDiagram.component_comp] at hcomp
    rw [← hcomp]
    exact ⟨fun hβ ↦ W.comp_mem _ _ (hLi x) hβ, fun h ↦ W.of_precomp _ _ (hLi x) h⟩
  rw [hfg, ← hαβ_iff, contravariantHEquivalences_iff_rightFibrationPointwiseEquivalence g hp hU]
  -- Compare `RightFibrationPointwiseEquivalence g` with `projectiveWeakEquivalences _ β`.
  have hpointwise : RightFibrationPointwiseEquivalence g ↔
      ∀ s : S _⦋0⦌, W (SimplicialPresheafDiagram.component β (coherentUnstraighteningLabel φ s)) := by
    constructor
    · intro hg s
      have hfib : HasSimplicialHomotopyInverse (coherentFirstFiberMap s g) := by
        rw [← coherentFirstFiberMap_eq_vertexFiberMap']
        exact hg (SSet.const s)
      have hfib_we : W (coherentFirstFiberMap s g) :=
        simplicialGeometricWeakEquivalences_of_homotopyInverse hfib
      let iso := coherentUnstraighteningFunctorFiberIso φ F s
      have hfib_iso : W (coherentFirstFiberMap s g ≫ iso.hom) :=
        W.comp_mem _ _ hfib_we (W.of_isIso iso.hom)
      have hmate := (coherentRightMappingAdjunction_symm_geometric_iff
        (coherentFirstFiberMap s g ≫ iso.hom)).1 hfib_iso
      rw [coherentFirstFiberComparison_mate p φ s F g] at hmate
      have hfirst : W (coherentFirstFiberComparison p φ s) :=
        simplicialGeometricWeakEquivalences_coherentFirstFiberComparison p hp s
      exact W.of_precomp _ _ hfirst hmate
    · intro hβ v
      let s : S _⦋0⦌ := SSet.yonedaEquiv v
      have hv : v = SSet.const s := SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const s).symm
      rw [hv, coherentFirstFiberMap_eq_vertexFiberMap']
      let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
      let : (pullback P'.hom (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).KanComplex :=
        kanComplex_pullback_of_rightFibrations _ hp _
      let : (pullback U.hom (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).KanComplex :=
        kanComplex_pullback_of_rightFibrations _ hU _
      apply (hasSimplicialHomotopyInverse_iff_geometric_of_kan (coherentFirstFiberMap s g)).2
      let iso := coherentUnstraighteningFunctorFiberIso φ F s
      apply W.of_postcomp _ iso.hom (W.of_isIso iso.hom)
      apply (coherentRightMappingAdjunction_symm_geometric_iff
        (coherentFirstFiberMap s g ≫ iso.hom)).2
      rw [coherentFirstFiberComparison_mate p φ s F g]
      have hfirst : W (coherentFirstFiberComparison p φ s) :=
        simplicialGeometricWeakEquivalences_coherentFirstFiberComparison p hp s
      exact W.comp_mem _ _ hfirst (hβ s)
  rw [hpointwise]
  refine ⟨fun h x ↦ ?_, fun h s ↦ h (coherentUnstraighteningLabel φ s)⟩
  obtain ⟨s, rfl⟩ := coherentUnstraighteningLabel_id_surjective S x
  exact h s

/-- **HTT Theorem 2.2.1.2 (Part 2, weak-equivalence criterion, presheaf form).**
If `φ : C[S] ⟶ B` is a geometric equivalence of small simplicial categories, then
`coherentStraighteningAdjunction φ` satisfies `WeakEquivalenceCriterion`. -/
theorem coherentStraightening_weakEquivalenceCriterion (φ : coherentRealization.obj S ⟶ B)
    (hφ : SimplicialFunctor.IsGeometricEquivalence φ)
    [ModelCategory (Over S)] [ModelCategory (SimplicialPresheafDiagram B)]
    (hCS : cofibrations (Over S) = contravariantCofibrations S)
    (hWS : weakEquivalences (Over S) = contravariantHEquivalences S)
    (hCB : cofibrations (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveCofibrations B)
    (hWB : weakEquivalences (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveWeakEquivalences B)
    (hFB : fibrations (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveFibrations B) :
    (isQuillenAdjunction_coherentStraightening φ hCS hWS hCB hWB hFB).WeakEquivalenceCriterion := by
  obtain ⟨M₀, hC₀, hW₀, hF₀⟩ :=
    SimplicialPresheafDiagram.exists_projectiveModelCategory (coherentRealization.obj S)
  let := M₀
  let q₁ := isQuillenAdjunction_coherentStraightening (idLabel S) hCS hWS hC₀ hW₀ hF₀
  let q₂ := SimplicialPresheafDiagram.isQuillenAdjunction_extendAdjunction φ hW₀ hF₀ hWB hFB
  let qφ := isQuillenAdjunction_coherentStraightening φ hCS hWS hCB hWB hFB
  have h₁ : q₁.WeakEquivalenceCriterion :=
    coherentStraightening_identity_weakEquivalenceCriterion hCS hWS hC₀ hW₀ hF₀
  have h₂ : q₂.WeakEquivalenceCriterion :=
    SimplicialPresheafDiagram.extendAdjunction_weakEquivalenceCriterion φ hφ
      hC₀ hW₀ hF₀ hCB hWB hFB
  have hcomp : (q₁.comp q₂).WeakEquivalenceCriterion :=
    IsQuillenAdjunction.weakEquivalenceCriterion_comp q₁ q₂ h₁ h₂
  let adjComp := (coherentStraighteningAdjunction (idLabel S)).comp
    (SimplicialPresheafDiagram.extendAdjunction φ)
  let adjφ' := adjComp.ofNatIsoLeft (straighteningTargetChangeFromId φ).symm
  let eR : SimplicialPresheafDiagram.restrict φ ⋙ coherentUnstraighteningFunctor (idLabel S) ≅
      coherentUnstraighteningFunctor φ :=
    Adjunction.rightAdjointUniq adjφ' (coherentStraighteningAdjunction φ)
  exact (IsQuillenAdjunction.weakEquivalenceCriterion_of_natIsoRight (q₁.comp q₂) qφ eR).1 hcomp

/-- **HTT Theorem 2.2.1.2 (presheaf form, arbitrary model witnesses).**
If `φ : C[S] ⟶ B` is a geometric equivalence of small simplicial categories, then the
straightening–unstraightening adjunction `coherentStraighteningAdjunction φ` is a
Quillen equivalence between the contravariant model structure on `Over S` and the
projective Kan–Quillen model structure on `SimplicialPresheafDiagram B`. -/
theorem isQuillenEquivalence_coherentStraightening (φ : coherentRealization.obj S ⟶ B)
    (hφ : SimplicialFunctor.IsGeometricEquivalence φ)
    [ModelCategory (Over S)] [ModelCategory (SimplicialPresheafDiagram B)]
    (hCS : cofibrations (Over S) = contravariantCofibrations S)
    (hWS : weakEquivalences (Over S) = contravariantHEquivalences S)
    (hCB : cofibrations (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveCofibrations B)
    (hWB : weakEquivalences (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveWeakEquivalences B)
    (hFB : fibrations (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveFibrations B) :
    let q := isQuillenAdjunction_coherentStraightening φ hCS hWS hCB hWB hFB
    q.leftDerived.IsEquivalence ∧ q.rightDerived.IsEquivalence := by
  let q := isQuillenAdjunction_coherentStraightening φ hCS hWS hCB hWB hFB
  have h := q.left_isEquivalence_iff_criterion.2
    (coherentStraightening_weakEquivalenceCriterion φ hφ hCS hWS hCB hWB hFB)
  exact ⟨h, q.left_isEquivalence_iff_right.1 h⟩

/-- **HTT Theorem 2.2.1.2 (presheaf form, full statement).**
For any simplicial set `S`, small simplicial category `B`, and simplicial functor
`φ : C[S] ⟶ B`, there exist the contravariant model structure on `Over S` and the
projective Kan–Quillen model structure on `SimplicialPresheafDiagram B` such that
`(coherentStraighteningFunctor φ, coherentUnstraighteningFunctor φ)` is a Quillen
adjunction, and whenever `φ` is an equivalence of simplicial categories it is a Quillen
equivalence. -/
theorem exists_coherentStraighteningQuillenEquivalence (S : SSet.{u})
    (B : SmallSimplicialCategory.{u}) (φ : coherentRealization.obj S ⟶ B) :
    ∃ (MS : ModelCategory (Over S)) (MB : ModelCategory (SimplicialPresheafDiagram B)),
      letI := MS
      letI := MB
      cofibrations (Over S) = contravariantCofibrations S ∧
      weakEquivalences (Over S) = contravariantHEquivalences S ∧
      fibrations (Over S) = contravariantHFibrations S ∧
      cofibrations (SimplicialPresheafDiagram B) =
        SimplicialPresheafDiagram.projectiveCofibrations B ∧
      weakEquivalences (SimplicialPresheafDiagram B) =
        SimplicialPresheafDiagram.projectiveWeakEquivalences B ∧
      fibrations (SimplicialPresheafDiagram B) =
        SimplicialPresheafDiagram.projectiveFibrations B ∧
      ∃ q : IsQuillenAdjunction (coherentStraighteningAdjunction φ),
        SimplicialFunctor.IsGeometricEquivalence φ →
          q.leftDerived.IsEquivalence ∧ q.rightDerived.IsEquivalence := by
  obtain ⟨MS, hCS, hWS, hFS⟩ := exists_contravariantModelCategory S
  obtain ⟨MB, hCB, hWB, hFB⟩ := SimplicialPresheafDiagram.exists_projectiveModelCategory B
  let := MS
  let := MB
  let q := isQuillenAdjunction_coherentStraightening φ hCS hWS hCB hWB hFB
  refine ⟨MS, MB, hCS, hWS, hFS, hCB, hWB, hFB, q, fun hφ ↦ ?_⟩
  exact isQuillenEquivalence_coherentStraightening φ hφ hCS hWS hCB hWB hFB

end QuillenEquivalence

/-! ## Step 5: Covariant printed form of HTT Theorem 2.2.1.2 (`Over S ⇄ Set_Δ^C`) -/

section CovariantPrintedForm

variable {S : SSet.{u}} {C : SmallSimplicialCategory.{u}}

/-- The straightening functor `St_φ : (Set_Δ)_{/S} ⥤ Set_Δ^C` in the literal covariant
notation of HTT Theorem 2.2.1.2 for a simplicial functor `φ : C[S] ⟶ Cᵒᵖ`. -/
def covariantStraighteningFunctor
    (φ : coherentRealization.obj S ⟶ EnrichedCat.of SSet.{u} Cᵒᵖ) :
    Over S ⥤ SimplicialDiagramCategory C :=
  coherentStraighteningFunctor φ ⋙ (covariantDiagramEquiv C).functor

/-- The unstraightening functor `Un_φ : Set_Δ^C ⥤ (Set_Δ)_{/S}` in the literal covariant
notation of HTT Theorem 2.2.1.2 for a simplicial functor `φ : C[S] ⟶ Cᵒᵖ`. -/
def covariantUnstraighteningFunctor
    (φ : coherentRealization.obj S ⟶ EnrichedCat.of SSet.{u} Cᵒᵖ) :
    SimplicialDiagramCategory C ⥤ Over S :=
  (covariantDiagramEquiv C).inverse ⋙ coherentUnstraighteningFunctor φ

/-- The straightening–unstraightening adjunction `St_φ ⊣ Un_φ` between `Over S` and
`SimplicialDiagramCategory C`. -/
def covariantStraighteningAdjunction
    (φ : coherentRealization.obj S ⟶ EnrichedCat.of SSet.{u} Cᵒᵖ) :
    covariantStraighteningFunctor φ ⊣ covariantUnstraighteningFunctor φ :=
  (coherentStraighteningAdjunction φ).comp (covariantDiagramEquiv C).toAdjunction

set_option backward.isDefEq.respectTransparency false in
private theorem isQuillenAdjunction_covariantDiagramEquiv (C : SmallSimplicialCategory.{u})
    [ModelCategory (SimplicialPresheafDiagram (EnrichedCat.of SSet.{u} Cᵒᵖ))]
    [ModelCategory (SimplicialDiagramCategory C)]
    (hWB : weakEquivalences (SimplicialPresheafDiagram (EnrichedCat.of SSet.{u} Cᵒᵖ)) =
      SimplicialPresheafDiagram.projectiveWeakEquivalences (EnrichedCat.of SSet.{u} Cᵒᵖ))
    (hFB : fibrations (SimplicialPresheafDiagram (EnrichedCat.of SSet.{u} Cᵒᵖ)) =
      SimplicialPresheafDiagram.projectiveFibrations (EnrichedCat.of SSet.{u} Cᵒᵖ))
    (hWC : weakEquivalences (SimplicialDiagramCategory C) =
      letI := kanQuillenModelCategory.{u}; EnrichedFunctorCategory.diagramWeakEquivalences)
    (hFC : fibrations (SimplicialDiagramCategory C) =
      letI := kanQuillenModelCategory.{u}; EnrichedFunctorCategory.projectiveFibrations) :
    IsQuillenAdjunction (covariantDiagramEquiv C).toAdjunction := by
  let E := covariantDiagramEquiv C
  have hR_we : ∀ {F G : SimplicialDiagramCategory C} (p : F ⟶ G),
      weakEquivalences _ p → weakEquivalences _ (E.inverse.map p) := by
    intro F G p hp
    rw [hWC] at hp
    rw [hWB]
    intro x
    have hcomp := covariantDiagramEquiv_functor_map_component C (E.inverse.map p) x.unop
    have hiso := (simplicialGeometricWeakEquivalences.{u}).arrow_mk_iso_iff
      ((EnrichedFunctorCategory.evaluation x.unop).mapArrow.mapIso
        (Arrow.isoOfNatIso E.counitIso (Arrow.mk p)))
    have hinv : simplicialGeometricWeakEquivalences
        (EnrichedFunctorCategory.component (E.functor.map (E.inverse.map p)) x.unop) :=
      hiso.2 (hp x.unop)
    exact hcomp.symm ▸ hinv
  have hR_fib : ∀ {F G : SimplicialDiagramCategory C} (p : F ⟶ G),
      fibrations _ p → fibrations _ (E.inverse.map p) := by
    intro F G p hp
    rw [hFC] at hp
    rw [hFB]
    intro x
    have hcomp := covariantDiagramEquiv_functor_map_component C (E.inverse.map p) x.unop
    have hpx : SSet.modelCategoryQuillen.J.rlp (EnrichedFunctorCategory.component p x.unop) := by
      let := kanQuillenModelCategory.{u}
      exact SSet.modelCategoryQuillen.fibrations_eq ▸ hp x.unop
    have hiso := SSet.modelCategoryQuillen.J.rlp.arrow_mk_iso_iff
      ((EnrichedFunctorCategory.evaluation x.unop).mapArrow.mapIso
        (Arrow.isoOfNatIso E.counitIso (Arrow.mk p)))
    exact hcomp.symm ▸ hiso.2 hpx
  refine ⟨fun _ _ f hf ↦ ?_, fun _ _ f hf ↦ ?_⟩
  · rw [← trivialFibrations_llp] at hf ⊢
    intro X Y p hp
    exact (E.toAdjunction.hasLiftingProperty_iff f p).2
      (hf (E.inverse.map p) ⟨hR_fib p hp.1, hR_we p hp.2⟩)
  · rw [← fibrations_llp] at hf ⊢
    intro X Y p hp
    exact (E.toAdjunction.hasLiftingProperty_iff f p).2
      (hf (E.inverse.map p) (hR_fib p hp))

set_option backward.isDefEq.respectTransparency false in
private theorem weakEquivalenceCriterion_covariantDiagramEquiv (C : SmallSimplicialCategory.{u})
    [ModelCategory (SimplicialPresheafDiagram (EnrichedCat.of SSet.{u} Cᵒᵖ))]
    [ModelCategory (SimplicialDiagramCategory C)]
    (hWB : weakEquivalences (SimplicialPresheafDiagram (EnrichedCat.of SSet.{u} Cᵒᵖ)) =
      SimplicialPresheafDiagram.projectiveWeakEquivalences (EnrichedCat.of SSet.{u} Cᵒᵖ))
    (hFB : fibrations (SimplicialPresheafDiagram (EnrichedCat.of SSet.{u} Cᵒᵖ)) =
      SimplicialPresheafDiagram.projectiveFibrations (EnrichedCat.of SSet.{u} Cᵒᵖ))
    (hWC : weakEquivalences (SimplicialDiagramCategory C) =
      letI := kanQuillenModelCategory.{u}; EnrichedFunctorCategory.diagramWeakEquivalences)
    (hFC : fibrations (SimplicialDiagramCategory C) =
      letI := kanQuillenModelCategory.{u}; EnrichedFunctorCategory.projectiveFibrations) :
    (isQuillenAdjunction_covariantDiagramEquiv C hWB hFB hWC hFC).WeakEquivalenceCriterion := by
  let E := covariantDiagramEquiv C
  intro F G _ _ f
  rw [weakEquivalence_iff, hWB, weakEquivalence_iff, hWC]
  have hcomp_eq : ∀ x : C,
      EnrichedFunctorCategory.component ((E.toAdjunction.homEquiv F G).symm f) x =
        SimplicialPresheafDiagram.component f (op x) ≫
          EnrichedFunctorCategory.component (E.counitIso.hom.app G) x := by
    intro x
    rw [Adjunction.homEquiv_counit]
    change EnrichedFunctorCategory.component (E.functor.map f ≫ E.counitIso.hom.app G) x = _
    rw [EnrichedFunctorCategory.component_comp, covariantDiagramEquiv_functor_map_component]
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  constructor
  · intro hf x
    change W (EnrichedFunctorCategory.component ((E.toAdjunction.homEquiv F G).symm f) x)
    rw [hcomp_eq x]
    have hiso : IsIso (EnrichedFunctorCategory.component (E.counitIso.hom.app G) x) :=
      (EnrichedFunctorCategory.evaluation x).map_isIso (E.counitIso.hom.app G)
    exact W.comp_mem _ _ (hf (op x)) (W.of_isIso _)
  · intro hg x
    have hx : W (EnrichedFunctorCategory.component ((E.toAdjunction.homEquiv F G).symm f) x.unop) :=
      hg x.unop
    rw [hcomp_eq x.unop] at hx
    have hiso : IsIso (EnrichedFunctorCategory.component (E.counitIso.hom.app G) x.unop) :=
      (EnrichedFunctorCategory.evaluation x.unop).map_isIso (E.counitIso.hom.app G)
    exact W.of_postcomp _ _ (W.of_isIso _) hx

/-- **HTT Theorem 2.2.1.2 (printed covariant form, full statement).**
Let `S` be a simplicial set, `C` a small simplicial category, and `φ : C[S] ⟶ Cᵒᵖ` a
simplicial functor. There exist the contravariant model structure on `Over S` and the
projective Kan–Quillen model structure on `SimplicialDiagramCategory C` (simplicial
functors `C ⟶ SSet`) such that the straightening–unstraightening adjunction
`covariantStraighteningAdjunction φ : St_φ ⊣ Un_φ` is a Quillen adjunction, and if
`φ` is an equivalence of simplicial categories (`SimplicialFunctor.IsGeometricEquivalence φ`),
then `(St_φ, Un_φ)` is a Quillen equivalence. -/
theorem exists_straighteningQuillenEquivalence (S : SSet.{u})
    (C : SmallSimplicialCategory.{u})
    (φ : coherentRealization.obj S ⟶ EnrichedCat.of SSet.{u} Cᵒᵖ) :
    letI := kanQuillenModelCategory.{u}
    ∃ (MS : ModelCategory (Over S)) (MC : ModelCategory (SimplicialDiagramCategory C)),
      letI := MS
      letI := MC
      cofibrations (Over S) = contravariantCofibrations S ∧
      weakEquivalences (Over S) = contravariantHEquivalences S ∧
      fibrations (Over S) = contravariantHFibrations S ∧
      cofibrations (SimplicialDiagramCategory C) =
        EnrichedFunctorCategory.projectiveCofibrations ∧
      weakEquivalences (SimplicialDiagramCategory C) =
        EnrichedFunctorCategory.diagramWeakEquivalences ∧
      fibrations (SimplicialDiagramCategory C) =
        EnrichedFunctorCategory.projectiveFibrations ∧
      ∃ q : IsQuillenAdjunction (covariantStraighteningAdjunction φ),
        SimplicialFunctor.IsGeometricEquivalence φ →
          q.leftDerived.IsEquivalence ∧ q.rightDerived.IsEquivalence := by
  let := kanQuillenModelCategory.{u}
  obtain ⟨MS, hCS, hWS, hFS⟩ := exists_contravariantModelCategory S
  obtain ⟨MB, hCB, hWB, hFB⟩ :=
    SimplicialPresheafDiagram.exists_projectiveModelCategory (EnrichedCat.of SSet.{u} Cᵒᵖ)
  obtain ⟨MC, _, hCC, hWC, hFC, _, _⟩ := exists_simplicialDiagramProjectiveModel C
  let := MS
  let := MB
  let := MC
  let q₁ := isQuillenAdjunction_coherentStraightening φ hCS hWS hCB hWB hFB
  let q₂ := isQuillenAdjunction_covariantDiagramEquiv C hWB hFB hWC hFC
  let q := q₁.comp q₂
  refine ⟨MS, MC, hCS, hWS, hFS, hCC, hWC, hFC, q, fun hφ ↦ ?_⟩
  have h₁ := coherentStraightening_weakEquivalenceCriterion φ hφ hCS hWS hCB hWB hFB
  have h₂ := weakEquivalenceCriterion_covariantDiagramEquiv C hWB hFB hWC hFC
  have hcrit := IsQuillenAdjunction.weakEquivalenceCriterion_comp q₁ q₂ h₁ h₂
  have hL := q.left_isEquivalence_iff_criterion.2 hcrit
  exact ⟨hL, q.left_isEquivalence_iff_right.1 hL⟩

end CovariantPrintedForm

end

end HigherToposTheory
