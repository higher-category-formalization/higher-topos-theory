module

import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter7.AbelianSheafCohomology
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import LeanFormalizations.Quasicategories.ArrowHomotopySmothering
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Topology.KrullDimension
import all HigherToposTheory.Chapter6.DiscretePresheaves
import all HigherToposTheory.Chapter7.EilenbergMacLaneObjects

/-!
# Examples for HTT 7.2.2.13–7.2.2.16 and 7.2.2.18 (`AbelianSheafCohomology`)

Concrete positive witnesses and negative controls exercising the exported theorems of
`HigherToposTheory.Chapter7.AbelianSheafCohomology` on actual Book `∞`-topoi:

1. **Non-trivial degree-`0` abelian sheaf cohomology `H^0(𝒮; ℤ/2)` (HTT 7.2.2.14 & 7.2.2.16):**
   Evaluating `abelianCohomologyCommGrpFunctor` on the abelian group object `ℤ/2` in `Disc(𝒮)`
   yields a nontrivial commutative group in `CommGrpCat` with two distinct elements, naturally
   identified with `cohomologyZeroFunctor` via `nonempty_abelianCohomologySetFunctor_zero_iso`.
2. **Degree-`2` abelian Eilenberg–MacLane object `K(ℤ/2, 2)`, loop compatibility, and vanishing
   `H^2(𝒮; ℤ/2) = 0` (HTT 7.2.2.12–7.2.2.14):**
   `abelianEMObject isInfinityTopos_spaces 2 A` is a degree-`2` Eilenberg–MacLane object whose
   loop `Ω K(ℤ/2, 2)` is isomorphic in `h(EM_1(𝒮))` to `K(ℤ/2, 1)` (by
   `areHomotopic_abelianClassifyingMap_loop_succ`), and whose cohomology group `H^2(𝒮; ℤ/2)` is
   trivial (witnessing `HasAbelianCohomologicalDimensionLE spaces ... 0`).
3. **Nonabelian degree-`1` cohomology `H^1(𝒮; S_3)` and negative control separating `B S_3` from
   abelian Eilenberg–MacLane objects (HTT 7.2.2.15 & 7.2.2.18):**
   Applying `nonabelianCohomologyOneFunctor` to `S_3 = Equiv.Perm (Fin 3)` in `Grp (Disc 𝒮)`
   produces a pointed set whose distinguished point agrees with the Eilenberg–MacLane basepoint
   (`nonabelianCohomologyOneFunctor_point_eq_basepoint`). Moreover, the classifying object
   `K(S_3, 1) : EM_1(𝒮)` is a genuine degree-`1` Eilenberg–MacLane object (admitted by
   `HasStrongCohomologicalDimLE`), yet `¬ IsAbelianEilenbergMacLaneObject 1` holds because `S_3` is
   nonabelian — showing that abelian cohomological dimension strictly excludes nonabelian degree-`1`
   coefficients.
4. **Exact cohomological dimension `0` of `spaces.{0}` and failure of `≤ -1` (HTT 7.2.2.18):**
   `spaces.{0}` satisfies `HasAbelianCohomologicalDimensionLE ... 0` and fails
   `HasAbelianCohomologicalDimensionLE ... ⊥`, agreeing with both mounted predicates via
   `hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE` and
   `hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimLE`.
5. **Non-spaces `∞`-topoi — Grothendieck vanishing for `Shv(Spec ℤ)` and `Shv(Spec ℚ⟦X⟧)`:**
   Transferring `HasCohomologicalDimensionLE` along the unconditional bridge establishes literal
   `HasAbelianCohomologicalDimensionLE` with bound `1` on `Shv(Spec ℤ)` and bound `0` on
   `Shv(Spec ℚ⟦X⟧)`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonObj Opposite SSet
open HigherToposTheory HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.CohomologyProductFunctoriality
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open scoped Simplicial PowerSeries

namespace HigherToposTheory.Examples.AbelianSheafCohomology

noncomputable section

/-! ### Setup for `spaces.{0}` -/

private abbrev Disc : Type 1 := discreteObjectsCategory spaces.{0}

private theorem spacesAmbient : ConnectivityAmbient spaces.{0} :=
  isInfinityTopos_spaces.connectivityAmbient

private instance : HasFiniteProducts Disc :=
  spacesAmbient.hasFiniteProducts_discreteObjectsCategory

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  BraidedCategory.ofCartesianMonoidalCategory

private abbrev ptObj : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace.{0}

private theorem isFinal_ptObj : IsFinal spaces.{0} ptObj :=
  isFinal_onePointSpace.{0}

private def components : Disc ⥤ Type 0 := discreteSpacesπ₀

private instance : components.IsEquivalence :=
  inferInstanceAs discreteSpacesπ₀.{0}.IsEquivalence

private instance : components.Braided := .ofChosenFiniteProducts _

private def discOfType : Type 0 ⥤ Disc := components.inv

private instance : discOfType.IsEquivalence :=
  inferInstanceAs components.inv.IsEquivalence

private instance : discOfType.Braided := .ofChosenFiniteProducts _

/-- Transport an ordinary group `G : Type 0` to a group object of `Disc(𝒮)`. -/
private def discGrp (G : Type 0) [Group G] : Grp Disc :=
  discOfType.mapGrp.obj (GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of G))

/-- Transport an ordinary abelian group `A : Type 0` to a commutative group object of `Disc(𝒮)`. -/
private def discCommGrp (A : Type 0) [CommGroup A] : CommGrp Disc :=
  discOfType.mapCommGrp.obj (CommGrpTypeEquivalenceCommGrp.inverse.obj (CommGrpCat.of A))

/-- Underlying discrete group functor `Grp (Disc 𝒮) ⥤ GrpCat.{0}`. -/
private def groupOfDiscrete : Grp Disc ⥤ GrpCat.{0} :=
  components.mapGrp ⋙ GrpTypeEquivalenceGrp.functor

/-! ### Example 1: Non-trivial `H^0(𝒮; ℤ/2)` via `abelianCohomologyCommGrpFunctor` -/

example :
    let A := discCommGrp (Multiplicative (ZMod 2))
    let H := (abelianCohomologyCommGrpFunctor isInfinityTopos_spaces ptObj 0).obj A
    ∃ x y : H, x ≠ y := by
  let := spacesAmbient.quasicategory
  let A := discCommGrp (Multiplicative (ZMod 2))
  obtain ⟨eZero⟩ := nonempty_abelianCohomologySetFunctor_zero_iso isInfinityTopos_spaces ptObj
  -- Evaluate the degree-0 isomorphism at `A`.
  let eA : abelianCohomologySet isInfinityTopos_spaces ptObj 0 A ≃
      (CohomologyProductFunctoriality.cohomologyZeroFunctor ptObj).obj A.X :=
    (eZero.app A).toEquiv
  -- `components.obj A.X ≅ Multiplicative (ZMod 2)` in `Type 0`.
  have hcomp : components.obj A.X ≅ Multiplicative (ZMod 2) :=
    (components.asEquivalence.counitIso.app (Multiplicative (ZMod 2)))
  -- Global sections of `A.X` in `spaces.{0}` match `components.obj A.X` (since `ptObj` is final).
  let eHom : (CohomologyProductFunctoriality.cohomologyZeroFunctor ptObj).obj A.X ≃
      (HomotopyCategory.mk ptObj ⟶ (discreteObjectsInclusion spaces.{0}).obj A.X) :=
    ((piZeroMappingFunctorIso ptObj _ _ _).app A.X).toEquiv
  -- `A.X` is isomorphic in `Disc` to `HomotopyCategory.mk ⟨spaces.ofKan (discreteKan (ZMod 2)), ...⟩`.
  have hCard : Nontrivial (components.obj A.X) := by
    refine ⟨⟨hcomp.inv (Multiplicative.ofAdd (0 : ZMod 2)),
      hcomp.inv (Multiplicative.ofAdd (1 : ZMod 2)), ?_⟩⟩
    intro h
    have h01 : Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd (1 : ZMod 2) := by
      have := congrArg hcomp.hom h
      simpa using this
    exact (by decide : (0 : ZMod 2) ≠ 1) (Multiplicative.ofAdd.injective h01)
  obtain ⟨u, v, huv⟩ := exists_pair_ne (components.obj A.X)
  -- `components` is an equivalence `Disc ≌ Type 0` sending terminal object to `PUnit` (singleton).
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) components := inferInstance
  let hTerm : IsTerminal (components.obj (𝟙_ Disc)) :=
    IsTerminal.isTerminalObj components (𝟙_ Disc) isTerminalTensorUnit
  let eTerm : components.obj (𝟙_ Disc) ≃ PUnit :=
    (hTerm.uniqueUpToIso Limits.Types.isTerminalPUnit).toEquiv
  let fu : components.obj (𝟙_ Disc) ⟶ components.obj A.X := TypeCat.ofHom (fun _ ↦ u)
  let fv : components.obj (𝟙_ Disc) ⟶ components.obj A.X := TypeCat.ofHom (fun _ ↦ v)
  have hfuv : fu ≠ fv := fun h ↦ huv (ConcreteCategory.congr_hom h (eTerm.symm PUnit.unit))
  let gu : 𝟙_ Disc ⟶ A.X := components.preimage fu
  let gv : 𝟙_ Disc ⟶ A.X := components.preimage fv
  have hguv : gu ≠ gv := fun h ↦ hfuv (by
    rw [← components.map_preimage fu, ← components.map_preimage fv]
    exact congrArg components.map h)
  obtain ⟨hFull⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 spaces.{0})).ordinary
  have : PreservesFiniteProducts (discreteObjectsInclusion spaces.{0}) :=
    preservesFiniteProducts_discreteObjectsInclusion spacesAmbient.admitsFiniteColimits_op
  have : PreservesLimit (Functor.empty.{0} Disc) (discreteObjectsInclusion spaces.{0}) :=
    preservesLimit_of_iso_diagram (discreteObjectsInclusion spaces.{0})
      (Functor.emptyExt (Functor.empty.{0} Disc) (Functor.empty.{0} Disc))
  let hTermI : IsTerminal ((discreteObjectsInclusion spaces.{0}).obj (𝟙_ Disc)) :=
    IsTerminal.isTerminalObj (discreteObjectsInclusion spaces.{0}) (𝟙_ Disc) isTerminalTensorUnit
  let eT : HomotopyCategory.mk ptObj ≅ (discreteObjectsInclusion spaces.{0}).obj (𝟙_ Disc) :=
    (ToposCohomologyGroups.isTerminalOfIsFinal isFinal_ptObj).uniqueUpToIso hTermI
  let hu' : HomotopyCategory.mk ptObj ⟶ (discreteObjectsInclusion spaces.{0}).obj A.X :=
    eT.hom ≫ (discreteObjectsInclusion spaces.{0}).map gu
  let hv' : HomotopyCategory.mk ptObj ⟶ (discreteObjectsInclusion spaces.{0}).obj A.X :=
    eT.hom ≫ (discreteObjectsInclusion spaces.{0}).map gv
  have huv' : hu' ≠ hv' := fun h ↦ hguv (hFull.map_injective ((cancel_epi eT.hom).1 h))
  refine ⟨eA.symm (eHom.symm hu'), eA.symm (eHom.symm hv'), ?_⟩
  intro h
  exact huv' (eHom.symm.injective (eA.symm.injective h))

/-! ### Example 2: Degree-`2` Eilenberg–MacLane object `K(ℤ/2, 2)`, loop compatibility, and vanishing -/

example :
    let A := discCommGrp (Multiplicative (ZMod 2))
    letI := spacesAmbient.quasicategory
    letI : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects spaces.{0} 1
    IsEilenbergMacLaneObject 2 (abelianEMObject isInfinityTopos_spaces 2 A).val ∧
      Nonempty (HomotopyCategory.mk
          ((eilenbergMacLaneLoop spacesAmbient 1).app (op ⦋0⦌)
            (abelianEMObject isInfinityTopos_spaces 2 A)) ≅
        HomotopyCategory.mk (abelianEMObject isInfinityTopos_spaces 1 A)) ∧
      Subsingleton (abelianCohomologySet isInfinityTopos_spaces ptObj 2 A) := by
  let A := discCommGrp (Multiplicative (ZMod 2))
  let := spacesAmbient.quasicategory
  let : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects spaces.{0} 1
  obtain ⟨eLoop⟩ :=
    (areHomotopic_abelianClassifyingMap_loop_succ isInfinityTopos_spaces 0).nonempty_mapHomotopyCategory_iso
  refine ⟨isEilenbergMacLaneObject_abelianEMObject isInfinityTopos_spaces 2 A,
    ⟨eLoop.app (HomotopyCategory.mk (nerveVertex A))⟩, ?_⟩
  exact hasAbelianCohomologicalDimensionLE_zero_spaces isFinal_ptObj 2 (by decide) A

/-! ### Example 3: Nonabelian `H^1(𝒮; S_3)` and negative control `¬ IsAbelianEilenbergMacLaneObject 1` -/

/-- `K(S_3, 1)` is a degree-`1` Eilenberg–MacLane object of `spaces.{0}` whose nonabelian `H^1`
basepoint agrees with the Eilenberg–MacLane pointing, yet it is **not** an abelian
Eilenberg–MacLane object (not a loop object of any degree-`2` Eilenberg–MacLane object). -/
example :
    let G := discGrp (Equiv.Perm (Fin 3))
    let K₁ := eilenbergMacLaneOneInverse isInfinityTopos_spaces
    let p := K₁.app (op ⦋0⦌) (nerveVertex G)
    let pG := (K₁ ≫ (eilenbergMacLaneObjects spaces.{0} 1).ι).app (op ⦋0⦌) (nerveVertex G)
    let sG := (arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) pG
    letI := spacesAmbient.quasicategory
    have hsG : IsFinal spaces.{0} sG :=
      (isEilenbergMacLaneObject_iff.1 (mem_eilenbergMacLaneObjects_iff.1 p.2)).1
    let eFinal : HomotopyCategory.mk ptObj ≅ HomotopyCategory.mk sG :=
      ((SimplicialMap.isHFinal_iff_isFinal ptObj).2 isFinal_ptObj).isTerminal_homotopyCategory.some.uniqueUpToIso
        ((SimplicialMap.isHFinal_iff_isFinal sG).2 hsG).isTerminal_homotopyCategory.some
    IsEilenbergMacLaneObject 1 p.val ∧
      rightMappingComponentsEquiv ptObj (classifyingTargetObj K₁ G)
          ((nonabelianCohomologyOneFunctor isInfinityTopos_spaces ptObj).obj G).point =
        eFinal.hom ≫ SSet.HomotopyCategory.homMk
          (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge pG) ∧
      ¬ IsAbelianEilenbergMacLaneObject 1 p.val := by
  let G := discGrp (Equiv.Perm (Fin 3))
  let K₁ := eilenbergMacLaneOneInverse isInfinityTopos_spaces
  let p := K₁.app (op ⦋0⦌) (nerveVertex G)
  let := spacesAmbient.quasicategory
  let : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects spaces.{0} 1
  refine ⟨mem_eilenbergMacLaneObjects_iff.1 p.2,
    nonabelianCohomologyOneFunctor_point_eq_basepoint isInfinityTopos_spaces isFinal_ptObj G, ?_⟩
  intro hAb
  -- If `p` were abelian, then `∃ p₂ : EM_2(𝒮)` with `IsLoopObject p₂ (emTarget p)`.
  -- Wait: by `exists_abelianEMTarget_iso_of_isAbelianEilenbergMacLaneObject`, even better:
  -- unpack `p₂` directly so `emTarget p` is a loop object of `p₂`, hence `p ≅ Ω p₂`?
  -- Even cleaner: `p` is in `EM_1(𝒮)` and `p₂` is in `EM_2(𝒮)`, so `emTarget p ≅ abelianEMTarget 1 A`
  -- for some `A : CommGrp Disc` — and since `ptObj` is final and `spaces.{0}` has homotopy dim `≤ 0`,
  -- any two basepoints on `emTarget p` are homotopic!
  obtain ⟨A, ⟨eTgt⟩⟩ :=
    exists_abelianEMTarget_iso_of_isAbelianEilenbergMacLaneObject isInfinityTopos_spaces 1 hAb
  -- Any two basepoints `1 ⟶ emTarget p` are homotopic in `spaces` (since `H^1(𝒮; p)` is subsingleton).
  have hSub : Subsingleton (HomotopyCategory.mk ptObj ⟶
      HomotopyCategory.mk (ToposCohomologyGroups.emTarget p.val)) :=
    (hasHomotopyDimensionLE_zero_spaces isFinal_ptObj).nonempty_unique_of_isEilenbergMacLaneObject
      spacesAmbient isFinal_ptObj (k := 1) (by decide) (mem_eilenbergMacLaneObjects_iff.1 p.2)
      |>.some.instSubsingleton
  -- Therefore `p` and `abelianEMObject isInfinityTopos_spaces 1 A` have isomorphic targets with
  -- intertwining basepoints, hence are isomorphic in `h(EM_1(𝒮))` via `exists_arrowHom`!
  let q := abelianEMObject isInfinityTopos_spaces 1 A
  have hpSrc : IsFinal spaces.{0} (ToposCohomologyGroups.emSource p.val) :=
    (isEilenbergMacLaneObject_iff.1 (mem_eilenbergMacLaneObjects_iff.1 p.2)).1
  have hqSrc : IsFinal spaces.{0} (ToposCohomologyGroups.emSource q.val) :=
    (isEilenbergMacLaneObject_iff.1 (mem_eilenbergMacLaneObjects_iff.1 q.2)).1
  let eSrc : HomotopyCategory.mk (ToposCohomologyGroups.emSource p.val) ≅
      HomotopyCategory.mk (ToposCohomologyGroups.emSource q.val) :=
    (ToposCohomologyGroups.isTerminalOfIsFinal hpSrc).uniqueUpToIso
      (ToposCohomologyGroups.isTerminalOfIsFinal hqSrc)
  have hSq : eSrc.hom ≫ SSet.HomotopyCategory.homMk (evaluatedEdge q.val) =
      SSet.HomotopyCategory.homMk (evaluatedEdge p.val) ≫ eTgt.hom := by
    have hSubSrc : Subsingleton (HomotopyCategory.mk (ToposCohomologyGroups.emSource p.val) ⟶
        HomotopyCategory.mk (ToposCohomologyGroups.emTarget q.val)) := by
      let ePt := (ToposCohomologyGroups.isTerminalOfIsFinal hpSrc).uniqueUpToIso
        (ToposCohomologyGroups.isTerminalOfIsFinal isFinal_ptObj)
      exact (Iso.homCongr ePt eTgt.symm).subsingleton
    exact hSubSrc.elim _ _
  have hFullArr := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison_full spaces.{0}
  obtain ⟨φ, hφ⟩ := (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison spaces.{0}).map_surjective
    (X := HomotopyCategory.mk p.val) (Y := HomotopyCategory.mk q.val)
    (Arrow.homMk eSrc.hom eTgt.hom hSq)
  have hMapIso : IsIso ((LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison spaces.{0}).map φ) := by
    rw [hφ]
    let eArr : (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison spaces.{0}).obj
          (HomotopyCategory.mk p.val) ≅
        (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison spaces.{0}).obj
          (HomotopyCategory.mk q.val) :=
      Arrow.isoMk eSrc eTgt hSq
    exact inferInstanceAs (IsIso eArr.hom)
  have hRefl := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison_reflectsIsomorphisms spaces.{0}
  have hPhiIso : IsIso φ := @Functor.ReflectsIsomorphisms.reflects _ _ _ _ _ hRefl _ _ φ hMapIso
  obtain ⟨hFullEM'⟩ := (isFullyFaithful_fullSubcategory_ι (C := ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}))
    (fun r ↦ IsEilenbergMacLaneObject 1 (HomotopyCategory.objEquiv r))).ordinary
  let eEM : HomotopyCategory.mk p ≅ HomotopyCategory.mk q :=
    hFullEM'.preimageIso (X := HomotopyCategory.mk p) (Y := HomotopyCategory.mk q)
      (@asIso _ _ _ _ φ hPhiIso)
  -- Apply `eilenbergMacLaneOneToGrp` and the nerve counit to deduce `G ≅ CommGrp.forget₂Grp.obj A`!
  let E : (nerve (Grp Disc)).HomotopyCategory ⥤ Grp Disc :=
    (nerveAdjunction.counit.app (Cat.of (Grp Disc))).toFunctor
  have hcounit (H : Grp Disc) : E.obj (HomotopyCategory.mk (nerveVertex H)) = H := by
    have h0 := congrArg nerveEquiv (ConcreteCategory.congr_hom
      (congr_app (nerveAdjunction.right_triangle_components (Cat.of (Grp Disc))) (op ⦋0⦌))
      (nerveVertex H))
    exact (congrArg E.obj (nerveAdjunction_unit_vertex (C := nerve (Grp Disc))
      (nerveVertex H))).symm.trans h0
  let F₁ : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}).HomotopyCategory ⥤ Grp Disc :=
    mapHomotopyCategory (eilenbergMacLaneOneToGrp spacesAmbient) ⋙ E
  obtain ⟨eInv⟩ :=
    (areHomotopic_eilenbergMacLaneOneInverse_comp isInfinityTopos_spaces).nonempty_mapHomotopyCategory_iso
  have hMapComp :
      mapHomotopyCategory (K₁ ≫ eilenbergMacLaneOneToGrp spacesAmbient) =
        mapHomotopyCategory K₁ ⋙ mapHomotopyCategory (eilenbergMacLaneOneToGrp spacesAmbient) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  have hMapId : mapHomotopyCategory (𝟙 (nerve (Grp Disc))) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
  let eInv' : mapHomotopyCategory K₁ ⋙ mapHomotopyCategory (eilenbergMacLaneOneToGrp spacesAmbient) ≅
      𝟭 (nerve (Grp Disc)).HomotopyCategory :=
    eqToIso hMapComp.symm ≪≫ eInv ≪≫ eqToIso hMapId
  let hIsoG : G ≅ F₁.obj (HomotopyCategory.mk p) :=
    (eqToIso (hcounit G)).symm ≪≫ (E.mapIso (eInv'.app (HomotopyCategory.mk (nerveVertex G)))).symm
  have hqEq : K₁.app (op ⦋0⦌) (nerveVertex ((CommGrp.forget₂Grp Disc).obj A)) = q := by
    change K₁.app (op ⦋0⦌) ((nerveMap (CommGrp.forget₂Grp Disc)).app (op ⦋0⦌) (nerveVertex A)) = _
    rw [nerveMap_app_nerveVertex]
    rfl
  let hIsoA : F₁.obj (HomotopyCategory.mk q) ≅ (CommGrp.forget₂Grp Disc).obj A :=
    F₁.mapIso (eqToIso (congrArg HomotopyCategory.mk hqEq.symm)) ≪≫
      E.mapIso (eInv'.app (HomotopyCategory.mk (nerveVertex ((CommGrp.forget₂Grp Disc).obj A)))) ≪≫
      eqToIso (hcounit ((CommGrp.forget₂Grp Disc).obj A))
  let hGA : G ≅ (CommGrp.forget₂Grp Disc).obj A := hIsoG ≪≫ F₁.mapIso eEM ≪≫ hIsoA
  -- `groupOfDiscrete.obj G ≅ Equiv.Perm (Fin 3)` whereas `groupOfDiscrete.obj A.toGrp` is abelian!
  let S3G : Grp (Type 0) := GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (Equiv.Perm (Fin 3)))
  let cIso : discOfType ⋙ components ≅ 𝟭 (Type 0) := components.asEquivalence.counitIso
  let eCompDisc : components.mapGrp.obj (discOfType.mapGrp.obj S3G) ≅ S3G :=
    Grp.mkIso (cIso.app S3G.X)
      (by
        change Functor.LaxMonoidal.ε components ≫
            components.map (Functor.LaxMonoidal.ε discOfType ≫ discOfType.map (MonObj.one (X := S3G.X))) ≫
            cIso.hom.app S3G.X = MonObj.one (X := S3G.X)
        have hnat : (discOfType ⋙ components).map (MonObj.one (X := S3G.X)) ≫ cIso.hom.app S3G.X =
            cIso.hom.app (𝟙_ (Type 0)) ≫ MonObj.one (X := S3G.X) :=
          cIso.hom.naturality (MonObj.one (X := S3G.X))
        rw [Functor.map_comp, Category.assoc]
        erw [hnat]
        have hε : Functor.LaxMonoidal.ε components ≫
            components.map (Functor.LaxMonoidal.ε discOfType) ≫ cIso.hom.app (𝟙_ (Type 0)) =
            𝟙 (𝟙_ (Type 0)) :=
          isTerminalTensorUnit.hom_ext _ _
        rw [← Category.assoc, ← Category.assoc]
        calc
          ((Functor.LaxMonoidal.ε components ≫ components.map (Functor.LaxMonoidal.ε discOfType)) ≫
              cIso.hom.app (𝟙_ (Type 0))) ≫ MonObj.one (X := S3G.X)
            = (Functor.LaxMonoidal.ε components ≫
                components.map (Functor.LaxMonoidal.ε discOfType) ≫ cIso.hom.app (𝟙_ (Type 0))) ≫
                MonObj.one (X := S3G.X) := by simp only [Category.assoc]
          _ = MonObj.one (X := S3G.X) := by rw [hε, Category.id_comp])
      (by
        change Functor.LaxMonoidal.μ components (discOfType.obj S3G.X) (discOfType.obj S3G.X) ≫
            components.map (Functor.LaxMonoidal.μ discOfType S3G.X S3G.X ≫
              discOfType.map (MonObj.mul (X := S3G.X))) ≫ cIso.hom.app S3G.X =
            (cIso.hom.app S3G.X ⊗ₘ cIso.hom.app S3G.X) ≫ MonObj.mul (X := S3G.X)
        have hnat : (discOfType ⋙ components).map (MonObj.mul (X := S3G.X)) ≫ cIso.hom.app S3G.X =
            cIso.hom.app (S3G.X ⊗ S3G.X) ≫ MonObj.mul (X := S3G.X) :=
          cIso.hom.naturality (MonObj.mul (X := S3G.X))
        rw [Functor.map_comp, Category.assoc]
        erw [hnat]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · have hfst : components.map (discOfType.map (fst S3G.X S3G.X)) ≫ cIso.hom.app S3G.X =
              cIso.hom.app (S3G.X ⊗ S3G.X) ≫ fst S3G.X S3G.X :=
            cIso.hom.naturality (fst S3G.X S3G.X)
          rw [Category.assoc, Category.assoc, ← hfst,
            ← Category.assoc (components.map _), ← Functor.map_comp, Functor.Monoidal.μ_fst,
            ← Category.assoc, Functor.Monoidal.μ_fst]
          rfl
        · have hsnd : components.map (discOfType.map (snd S3G.X S3G.X)) ≫ cIso.hom.app S3G.X =
              cIso.hom.app (S3G.X ⊗ S3G.X) ≫ snd S3G.X S3G.X :=
            cIso.hom.naturality (snd S3G.X S3G.X)
          rw [Category.assoc, Category.assoc, ← hsnd,
            ← Category.assoc (components.map _), ← Functor.map_comp, Functor.Monoidal.μ_snd,
            ← Category.assoc, Functor.Monoidal.μ_snd]
          rfl)
  let eS3 : groupOfDiscrete.obj G ≅ GrpCat.of (Equiv.Perm (Fin 3)) :=
    GrpTypeEquivalenceGrp.functor.mapIso eCompDisc ≪≫
      grpTypeEquivalenceGrp.{0}.counitIso.app (GrpCat.of (Equiv.Perm (Fin 3)))
  let eComm : GrpCat.of (Equiv.Perm (Fin 3)) ≅ groupOfDiscrete.obj ((CommGrp.forget₂Grp Disc).obj A) :=
    eS3.symm ≪≫ groupOfDiscrete.mapIso hGA
  let φS3 : Equiv.Perm (Fin 3) ≃* groupOfDiscrete.obj ((CommGrp.forget₂Grp Disc).obj A) :=
    eComm.groupIsoToMulEquiv
  have hAbMul (a b : groupOfDiscrete.obj ((CommGrp.forget₂Grp Disc).obj A)) : a * b = b * a :=
    congr($(IsCommMonObj.mul_comm (components.mapCommGrp.obj A).X) (b, a))
  have hSwap : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) =
      Equiv.swap 1 2 * Equiv.swap 0 1 :=
    φS3.injective (by rw [map_mul, map_mul]; exact hAbMul _ _)
  exact absurd hSwap (by decide)

/-! ### Example 4: Exact cohomological dimension `0` of `spaces.{0}` and three-way bridge -/

example :
    HasAbelianCohomologicalDimensionLE spaces.{0} isInfinityTopos_spaces ptObj
      ((0 : ℕ) : WithBot ℕ) ∧
    ¬ HasAbelianCohomologicalDimensionLE spaces.{0} isInfinityTopos_spaces ptObj ⊥ ∧
    (HasAbelianCohomologicalDimensionLE spaces.{0} isInfinityTopos_spaces ptObj
        ((0 : ℕ) : WithBot ℕ) ↔
      HasCohomologicalDimensionLE spaces.{0} ptObj ((0 : ℕ) : WithBot ℕ)) ∧
    (HasAbelianCohomologicalDimensionLE spaces.{0} isInfinityTopos_spaces ptObj
        ((0 : ℕ) : WithBot ℕ) ↔
      ToposCohomologyGroups.HasCohomologicalDimLE spaces.{0} isInfinityTopos_spaces ptObj
        ((0 : ℕ) : WithBot ℕ)) :=
  ⟨hasAbelianCohomologicalDimensionLE_zero_spaces isFinal_ptObj,
    not_hasAbelianCohomologicalDimensionLE_bot_spaces isFinal_ptObj,
    hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimensionLE isInfinityTopos_spaces _,
    hasAbelianCohomologicalDimensionLE_iff_hasCohomologicalDimLE isInfinityTopos_spaces _⟩

/-! ### Example 5: Non-spaces `∞`-topoi — `Shv(Spec ℤ)` and `Shv(Spec ℚ⟦X⟧)` -/

/-- Literal printed HTT Definition 7.2.2.18 for `Shv(Spec ℤ)`: cohomological dimension `≤ 1`. -/
example :
    let X : SSet.{1} := sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ)) spaces.{0}
    let hX := isInfinityTopos_sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ))
    letI : HasFiniteProducts (discreteObjectsCategory X) :=
      hX.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory
    letI : CartesianMonoidalCategory (discreteObjectsCategory X) :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : BraidedCategory (discreteObjectsCategory X) :=
      BraidedCategory.ofCartesianMonoidalCategory
    ∃ t, IsFinal X t ∧ HasAbelianCohomologicalDimensionLE X hX t (1 : ℕ) := by
  let X : SSet.{1} := sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ)) spaces.{0}
  let hX := isInfinityTopos_sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ))
  let : HasFiniteProducts (discreteObjectsCategory X) :=
    hX.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory
  let : CartesianMonoidalCategory (discreteObjectsCategory X) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory (discreteObjectsCategory X) :=
    BraidedCategory.ofCartesianMonoidalCategory
  obtain ⟨⟨t, ht⟩, _⟩ := hasCohomologicalDimensionLE_sheavesOfSpace_of_noetherianSpace
    (PrimeSpectrum ℤ) (n := (1 : ℕ)) (by
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      exact Ring.krullDimLE_iff.1 (inferInstance : Ring.KrullDimLE 1 ℤ))
  refine ⟨t, ht, ?_⟩
  exact hasAbelianCohomologicalDimensionLE_sheavesOfSpace_of_noetherianSpace
    (PrimeSpectrum ℤ) (n := (1 : ℕ)) (by
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      exact Ring.krullDimLE_iff.1 (inferInstance : Ring.KrullDimLE 1 ℤ)) t ht

/-- Literal printed HTT Definition 7.2.2.18 for `Shv(Spec ℚ⟦X⟧)`: cohomological dimension `≤ 0`. -/
example :
    let X : SSet.{1} := sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ⟦X⟧)) spaces.{0}
    let hX := isInfinityTopos_sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ⟦X⟧))
    letI : HasFiniteProducts (discreteObjectsCategory X) :=
      hX.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory
    letI : CartesianMonoidalCategory (discreteObjectsCategory X) :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : BraidedCategory (discreteObjectsCategory X) :=
      BraidedCategory.ofCartesianMonoidalCategory
    ∃ t, IsFinal X t ∧ HasAbelianCohomologicalDimensionLE X hX t 0 := by
  let X : SSet.{1} := sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ⟦X⟧)) spaces.{0}
  let hX := isInfinityTopos_sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ⟦X⟧))
  let : HasFiniteProducts (discreteObjectsCategory X) :=
    hX.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory
  let : CartesianMonoidalCategory (discreteObjectsCategory X) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory (discreteObjectsCategory X) :=
    BraidedCategory.ofCartesianMonoidalCategory
  obtain ⟨-, ⟨t, ht⟩, h, -⟩ :=
    homotopyDimension_and_heytingDim_primeSpectrum_of_isDiscreteValuationRing ℚ⟦X⟧
  exact ⟨t, ht, hasAbelianCohomologicalDimensionLE_of_hasHomotopyDimensionLE hX ht (h t ht).1⟩

end

end HigherToposTheory.Examples.AbelianSheafCohomology
