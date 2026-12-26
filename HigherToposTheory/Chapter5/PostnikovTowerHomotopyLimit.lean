module

public import HigherToposTheory.Chapter3.BicartesianDualClassification
public import HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter5.PresentableTruncationTowerFibration
public import HigherToposTheory.Chapter7.PostnikovTowerConvergence
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import all HigherToposTheory.Chapter5.TruncationTowerFibration
import all HigherToposTheory.Chapter7.PostnikovTowerConvergence
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter3.CartesianEquivalenceBaseIso
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Homotopy-limit convergence reformulation of Postnikov towers (`HTT Remark 5.5.6.24`)

This module completes the final sentence of
[HTT Remark 5.5.6.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=516)
(April 9, 2017, printed pp. 498–499, PDF pp. 516–517) on top of
`HigherToposTheory.Chapter5.TruncationTowerFibration`,
`HigherToposTheory.Chapter5.PresentableTruncationTowerFibration`,
`HigherToposTheory.Chapter5.PresentableFibrationClassifiers` (HTT Definition 3.3.2.2 /
Theorem 3.3.2.5), and `HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison`
(HTT Proposition 3.3.3.1).

## Main results

Let `C : SSet.{v}` be an ∞-category (for a presentable ∞-category, `v = max (u + 1) w`, so
`proj C : total C ⟶ N(ℤ_{≥ 0}^∞)^op` is unconditionally a coCartesian fibration by
`isCocartesianFibration_proj_of_isPresentableQuasicategory`), and let
`χ : (SSet.uliftFunctor.{v + 1, v}).obj Index.{v} ⟶ catInfinity.{v}` classify `proj C` as a
coCartesian fibration (`ClassifiesCocartesianFibration (proj C) χ`).

* `uliftTowerIndexIso` and `towerOfClassifier χ : Index.{v + 1} ⟶ catInfinity.{v}`: reindex `χ`
  along the canonical universe-lift isomorphism `Index.{v}↑ ≅ Index.{v + 1}` so that
  `towerOfClassifier χ` is a tower in `catInfinity.{v}` whose cone
  `towerCone (towerOfClassifier χ) : Δ⁰ ⋆ N(ℤ_{≥ 0})^op ⟶ catInfinity.{v}` represents the
  truncation tower `C → ⋯ → τ≤2 C → τ≤1 C → τ≤0 C`.
* `exists_classifier_topFiber_equivalence`, `exists_classifier_natFiber_equivalence`,
  `areEquivalentFunctors_classifier_topToNat`, and `areEquivalentFunctors_classifier_natToNat`:
  verify that `χ` sends `∞` to `C`, each `n : ℕ` to `τ≤n C`, and the edges `∞ → n` and `m → n`
  (`n ≤ m`) to the `n`-truncation pushforward functors `τ≤n`.
* `hasConvergentPostnikovTowers_iff_isLimitTower_of_classifiesCocartesianFibration` and
  `hasConvergentPostnikovTowers_iff_isLimitDiagram_of_classifiesCocartesianFibration`:
  **HTT Remark 5.5.6.24 (final sentence, via Proposition 3.3.3.1)**: Postnikov towers in `C` are
  convergent (`PostnikovTowers.HasConvergentPostnikovTowers C`) if and only if
  `towerOfClassifier χ` is a limit tower in `catInfinity.{v}`
  (`IsLimitTower (towerOfClassifier χ)`).
* `exists_truncationTowerClassifier_of_isPresentableQuasicategory`,
  `exists_truncationTowerClassifier_of_isInfinityTopos`, and
  `exists_truncationTowerClassifier_of_reflectiveTruncations`: unconditional existence of a
  classifying functor `χ` for `proj C` together with the convergence-versus-homotopy-limit
  equivalence for every presentable ∞-category, every ∞-topos, and more generally every
  quasicategory with reflective truncation subcategories `τ≤n C`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (opEdgeMap opEdgeMap_comp yonedaEquiv_opEdgeMap sectionSpace sectionSpaceHomEquiv
    sectionSpaceHomEquiv_comp_parameter)
open HigherToposTheory.PointwiseKanExtension
  (strictSectionVertexEquiv strictSectionVertexEquiv_parameter sectionSpaceParameterFamily
    sectionSpaceParameterFamily_eq)
open scoped Simplicial

universe u v w

namespace HigherToposTheory.TruncationTowerFibration

noncomputable section

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-! ### Section 1: Universe-lift identifications for the tower and pretower indices -/

/-- Canonical simplicial isomorphism `(N(ℤ_{≥ 0}))↑ ≅ N(ℤ_{≥ 0})` raising the universe of the
pretower nerve by one step. -/
def uliftPretowerNerveIso :
    (SSet.uliftFunctor.{v + 1, v}).obj PretowerNerve.{v} ≅ PretowerNerve.{v + 1} :=
  let liftF : PostnikovTowers.pretowerPoset.{v} ⥤ PostnikovTowers.pretowerPoset.{v + 1} :=
    { obj := fun x ↦ ULift.up x.down
      map := fun f ↦ homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom f))) }
  let unliftF : PostnikovTowers.pretowerPoset.{v + 1} ⥤ PostnikovTowers.pretowerPoset.{v} :=
    { obj := fun x ↦ ULift.up x.down
      map := fun f ↦ homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom f))) }
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun c ↦ c.down ⋙ liftF
      invFun := fun c ↦ ULift.up (c ⋙ unliftF)
      left_inv := fun c ↦ by
        apply ULift.ext
        apply nerve.ext_of_isThin
        funext k
        rfl
      right_inv := fun c ↦ by
        apply nerve.ext_of_isThin
        funext k
        rfl })
    (fun _ ↦ by
      ext c k
      rfl)

/-- Canonical simplicial isomorphism `(N(ℤ_{≥ 0}^∞))↑ ≅ N(ℤ_{≥ 0}^∞)` raising the universe of the
tower nerve by one step. -/
def uliftPostnikovNerveIso :
    (SSet.uliftFunctor.{v + 1, v}).obj postnikovNerve.{v} ≅ postnikovNerve.{v + 1} :=
  let liftF : ExtendedNat.{v} ⥤ ExtendedNat.{v + 1} :=
    { obj := fun x ↦ match x with
        | none => none
        | some k => some (ULift.up k.down)
      map := fun {x y} f ↦ by
        have h : x ≤ y := leOfHom f
        cases x with
        | none =>
          cases y with
          | none => exact homOfLE le_rfl
          | some k => exact absurd (top_le_iff.1 h) WithTop.coe_ne_top
        | some j =>
          cases y with
          | none => exact homOfLE le_top
          | some k =>
            exact homOfLE (WithTop.coe_le_coe.2
              (ULift.up_le.2 (ULift.up_le.1 (WithTop.coe_le_coe.1 h)))) }
  let unliftF : ExtendedNat.{v + 1} ⥤ ExtendedNat.{v} :=
    { obj := fun x ↦ match x with
        | none => none
        | some k => some (ULift.up k.down)
      map := fun {x y} f ↦ by
        have h : x ≤ y := leOfHom f
        cases x with
        | none =>
          cases y with
          | none => exact homOfLE le_rfl
          | some k => exact absurd (top_le_iff.1 h) WithTop.coe_ne_top
        | some j =>
          cases y with
          | none => exact homOfLE le_top
          | some k =>
            exact homOfLE (WithTop.coe_le_coe.2
              (ULift.up_le.2 (ULift.up_le.1 (WithTop.coe_le_coe.1 h)))) }
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun c ↦ c.down ⋙ liftF
      invFun := fun c ↦ ULift.up (c ⋙ unliftF)
      left_inv := fun c ↦ by
        apply ULift.ext
        apply nerve.ext_of_isThin
        funext k
        change unliftF.obj (liftF.obj (c.down.obj k)) = c.down.obj k
        cases c.down.obj k <;> rfl
      right_inv := fun c ↦ by
        apply nerve.ext_of_isThin
        funext k
        change liftF.obj (unliftF.obj (c.obj k)) = c.obj k
        cases c.obj k <;> rfl })
    (fun _ ↦ by
      ext c k
      rfl)

theorem uliftPostnikovNerveIso_pretowerNerveInclusion :
    (SSet.uliftFunctor.{v + 1, v}).map pretowerNerveInclusion.{v} ≫ uliftPostnikovNerveIso.{v}.hom =
      uliftPretowerNerveIso.{v}.hom ≫ pretowerNerveInclusion.{v + 1} := by
  ext n c k
  rfl

/-- Canonical simplicial isomorphism `(N(ℤ_{≥ 0})^op)↑ ≅ N(ℤ_{≥ 0})^op` raising the universe of
the pretower index by one step. -/
def uliftPretowerIndexIso :
    (SSet.uliftFunctor.{v + 1, v}).obj PretowerIndex.{v} ≅ PretowerIndex.{v + 1} :=
  opFunctor.mapIso uliftPretowerNerveIso.{v}

/-- Canonical simplicial isomorphism `(N(ℤ_{≥ 0}^∞)^op)↑ ≅ N(ℤ_{≥ 0}^∞)^op` raising the universe
of the tower index by one step. -/
def uliftTowerIndexIso :
    (SSet.uliftFunctor.{v + 1, v}).obj Index.{v} ≅ Index.{v + 1} :=
  opFunctor.mapIso uliftPostnikovNerveIso.{v}

theorem uliftTowerIndexIso_pretowerInclusion :
    (SSet.uliftFunctor.{v + 1, v}).map pretowerInclusion.{v} ≫ uliftTowerIndexIso.{v}.hom =
      uliftPretowerIndexIso.{v}.hom ≫ pretowerInclusion.{v + 1} := by
  change opFunctor.map ((SSet.uliftFunctor.{v + 1, v}).map pretowerNerveInclusion.{v}) ≫
      opFunctor.map uliftPostnikovNerveIso.{v}.hom =
    opFunctor.map uliftPretowerNerveIso.{v}.hom ≫ opFunctor.map pretowerNerveInclusion.{v + 1}
  rw [← Functor.map_comp, ← Functor.map_comp, uliftPostnikovNerveIso_pretowerNerveInclusion]

theorem uliftTowerIndexIso_inv_topVertex :
    uliftTowerIndexIso.{v}.inv.app (op ⦋0⦌) postnikovTopVertex.{v + 1} =
      ULift.up postnikovTopVertex.{v} := by
  apply ULift.ext
  apply opObjEquiv.injective
  apply nerve.ext_of_isThin
  funext k
  change (uliftPostnikovNerveIso.{v}.inv.app (op ⦋0⦌)
    (ComposableArrows.mk₀ (⊤ : ExtendedNat.{v + 1}))).down.obj k = _
  dsimp [uliftPostnikovNerveIso]
  rfl

theorem uliftTowerIndexIso_inv_natVertex (n : ℕ) :
    uliftTowerIndexIso.{v}.inv.app (op ⦋0⦌) (postnikovNatVertex.{v + 1} n) =
      ULift.up (postnikovNatVertex.{v} n) := by
  apply ULift.ext
  apply opObjEquiv.injective
  apply nerve.ext_of_isThin
  funext k
  change (uliftPostnikovNerveIso.{v}.inv.app (op ⦋0⦌)
    (ComposableArrows.mk₀ ((ULift.up n : ULift.{v + 1} ℕ) : ExtendedNat.{v + 1}))).down.obj k = _
  dsimp [uliftPostnikovNerveIso]
  rfl

/-- The tower `N(ℤ_{≥ 0}^∞)^op ⟶ Cat∞` in `SSet.{v + 1}` presented by a classifying functor
`χ : (N(ℤ_{≥ 0}^∞)^op)↑ ⟶ Cat∞` of `proj C`. -/
@[expose] def towerOfClassifier
    (χ : (SSet.uliftFunctor.{v + 1, v}).obj Index.{v} ⟶ catInfinity.{v}) :
    Index.{v + 1} ⟶ catInfinity.{v} :=
  uliftTowerIndexIso.{v}.inv ≫ χ

/-! ### Section 2: Fiber and truncation-pushforward identifications of the classifier -/

/-- If `χ` classifies `proj C`, then its value at `∞` is categorically equivalent to `C`. -/
theorem exists_classifier_topFiber_equivalence {C : SSet.{v}} [C.Quasicategory]
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj Index.{v} ⟶ catInfinity.{v}}
    (hχ : ClassifiesCocartesianFibration (proj C) χ) :
    ∃ F : (catInfinity.vertexEquiv
        ((towerOfClassifier χ).app (op ⦋0⦌) postnikovTopVertex.{v + 1})).1 ⟶ C,
      SimplicialMap.IsCategoricalEquivalence F := by
  have hval : (towerOfClassifier χ).app (op ⦋0⦌) postnikovTopVertex.{v + 1} =
      χ.app (op ⦋0⦌) (ULift.up postnikovTopVertex.{v}) := by
    change χ.app (op ⦋0⦌) (uliftTowerIndexIso.{v}.inv.app (op ⦋0⦌) postnikovTopVertex.{v + 1}) = _
    rw [uliftTowerIndexIso_inv_topVertex]
  rw [hval]
  obtain ⟨F, hF⟩ := hχ.exists_fiber_equivalence postnikovTopVertex.{v}
  exact ⟨F ≫ (topFiberIso C).hom, hF.comp (.of_isIso (topFiberIso C).hom)⟩

/-- If `χ` classifies `proj C`, then for every `n : ℕ`, its value at `n` is categorically
equivalent to `τ≤n C`. -/
theorem exists_classifier_natFiber_equivalence {C : SSet.{v}} [C.Quasicategory]
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj Index.{v} ⟶ catInfinity.{v}}
    (hχ : ClassifiesCocartesianFibration (proj C) χ) (n : ℕ) :
    ∃ F : (catInfinity.vertexEquiv
        ((towerOfClassifier χ).app (op ⦋0⦌) (postnikovNatVertex.{v + 1} n))).1 ⟶
        (truncatedObjects (n : ℤ) C : SSet.{v}),
      SimplicialMap.IsCategoricalEquivalence F := by
  have hval : (towerOfClassifier χ).app (op ⦋0⦌) (postnikovNatVertex.{v + 1} n) =
      χ.app (op ⦋0⦌) (ULift.up (postnikovNatVertex.{v} n)) := by
    change χ.app (op ⦋0⦌)
      (uliftTowerIndexIso.{v}.inv.app (op ⦋0⦌) (postnikovNatVertex.{v + 1} n)) = _
    rw [uliftTowerIndexIso_inv_natVertex]
  rw [hval]
  obtain ⟨F, hF⟩ := hχ.exists_fiber_equivalence (postnikovNatVertex.{v} n)
  exact ⟨F ≫ (natFiberIso C n).hom, hF.comp (.of_isIso (natFiberIso C n).hom)⟩

private theorem isAssociatedLeft_of_iso_endpoints {A B A' B' : SSet.{v}}
    (M : IntervalCorrespondence A B) (M' : IntervalCorrespondence A' B')
    (φ : M.total ≅ M'.total) (hProj : φ.hom ≫ M'.projection = M.projection)
    (eA : A ≅ A') (eB : B ≅ B')
    (hSrc : eA.hom ≫ M'.sourceInclusion = M.sourceInclusion ≫ φ.hom)
    (hTgt : eB.hom ≫ M'.targetInclusion = M.targetInclusion ≫ φ.hom)
    {f : A ⟶ B} (hf : M.IsAssociatedLeft f) :
    M'.IsAssociatedLeft (eA.inv ≫ f ≫ eB.hom) := by
  have hProj' : φ.inv ≫ M.projection = M'.projection := by rw [Iso.inv_comp_eq, hProj]
  obtain ⟨F, hF⟩ := hf
  have hface (i : Fin 2) :
      IntervalCorrespondence.intervalFace A' i ≫ (eA.inv ▷ (Δ[1] : SSet.{v})) =
        eA.inv ≫ IntervalCorrespondence.intervalFace A i := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalFace]
    · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
  have hedge (x : A' _⦋0⦌) :
      IntervalCorrespondence.intervalEdge x ≫ (eA.inv ▷ (Δ[1] : SSet.{v})) =
        IntervalCorrespondence.intervalEdge (eA.inv.app (op ⦋0⦌) x) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
    · simp [IntervalCorrespondence.intervalEdge]
  refine ⟨⟨(eA.inv ▷ (Δ[1] : SSet.{v})) ≫ F.hom ≫ φ.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
  · rw [Category.assoc, Category.assoc, hProj, F.over, whiskerRight_snd]
  · rw [← Category.assoc, hface, Category.assoc, ← Category.assoc _ F.hom, F.atSource,
      ← hSrc, Iso.inv_hom_id_assoc]
  · rw [← Category.assoc, hface, Category.assoc, ← Category.assoc _ F.hom, F.atTarget,
      Category.assoc, ← hTgt, ← Category.assoc, ← Category.assoc]
    simp only [Category.assoc]
  · rw [← Category.assoc, hedge, ← Category.assoc]
    have pb : IsPullback (opFunctor.map φ.inv) (opFunctor.map M'.projection)
        (opFunctor.map M.projection) (𝟙 _) :=
      letI : opFunctor.{v}.IsEquivalence := opEquivalence.isEquivalence_functor
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, ← Functor.map_comp, hProj']⟩
    change IsCartesianEdge (opFunctor.map M'.projection)
      (opEdgeMap ((IntervalCorrespondence.intervalEdge (eA.inv.app (op ⦋0⦌) x) ≫ F.hom) ≫ φ.hom))
    rw [opEdgeMap_comp]
    apply isCartesianEdge_of_isPullback pb
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
    exact hF (eA.inv.app (op ⦋0⦌) x)

set_option backward.isDefEq.respectTransparency false in
/-- If `χ` classifies `proj C` and `L : C ⟶ τ≤n C` is an `n`-truncation reflector (left adjoint
to `τ≤n C ↪ C`), then the functor that `χ` assigns to the edge `∞ → n` is equivalent to `L`. -/
theorem areEquivalentFunctors_classifier_topToNat {C : SSet.{v}} [C.Quasicategory]
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj Index.{v} ⟶ catInfinity.{v}}
    (hχ : ClassifiesCocartesianFibration (proj C) χ) (n : ℕ)
    {L : C ⟶ (truncatedObjects (n : ℤ) C : SSet.{v})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects (n : ℤ) C).ι)
    {D E : SmallQuasicategory.{v}} {F : D.1 ⟶ E.1}
    (hF : classifierEdge χ (postnikovTopToNatEdge.{v} n) = catInfinityEdgeOf F) :
    AreEquivalentFunctors L F := by
  let e := postnikovTopToNatEdge.{v} n
  let M := topToNatCorrespondence C n
  let M' := IntervalCorrespondence.ofEdge (proj C) e
  have hM : M.IsAssociatedLeft L := (isAssociatedLeft_topToNatCorrespondence_iff n L).2 hL
  have hIso0 : IsIso M.source := inferInstance
  have hIso1 : IsIso M.target := inferInstance
  have hIso0' : IsIso M'.source := (SimplicialCorrespondence.edgeEndpointFiberIso (proj C) e 0).isIso_inv
  have hIso1' : IsIso M'.target := (SimplicialCorrespondence.edgeEndpointFiberIso (proj C) e 1).isIso_inv
  let eA : C ≅ pullback (proj C) (edgeEndpointPoint e 0) :=
    @asIso _ _ _ _ M.source hIso0 ≪≫ (@asIso _ _ _ _ M'.source hIso0').symm
  let eB : (truncatedObjects (n : ℤ) C : SSet.{v}) ≅ pullback (proj C) (edgeEndpointPoint e 1) :=
    @asIso _ _ _ _ M.target hIso1 ≪≫ (@asIso _ _ _ _ M'.target hIso1').symm
  have hSrc : eA.hom ≫ M'.sourceInclusion = M.sourceInclusion ≫ (Iso.refl M.total).hom := by
    change (M.source ≫ @inv _ _ _ _ M'.source hIso0') ≫ M'.source ≫ pullback.fst M.projection _ =
      M.source ≫ pullback.fst M.projection _ ≫ 𝟙 _
    rw [Category.assoc, @IsIso.inv_hom_id_assoc _ _ _ _ M'.source hIso0', Category.comp_id]
  have hTgt : eB.hom ≫ M'.targetInclusion = M.targetInclusion ≫ (Iso.refl M.total).hom := by
    change (M.target ≫ @inv _ _ _ _ M'.target hIso1') ≫ M'.target ≫ pullback.fst M.projection _ =
      M.target ≫ pullback.fst M.projection _ ≫ 𝟙 _
    rw [Category.assoc, @IsIso.inv_hom_id_assoc _ _ _ _ M'.target hIso1', Category.comp_id]
  have hM' : M'.IsAssociatedLeft (eA.inv ≫ L ≫ eB.hom) :=
    isAssociatedLeft_of_iso_endpoints M M' (Iso.refl M.total) (Category.id_comp _) eA eB
      hSrc hTgt hM
  have hp : InnerFibration (proj C) := innerFibration_proj
  let : (pullback (proj C) (edgeEndpointPoint e 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ _)
  let : (pullback (proj C) (edgeEndpointPoint e 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ _)
  let : (truncatedObjects (n : ℤ) C : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  have hEq := hχ.areEquivalentFunctors e hM' hF
  exact (AreEquivalentFunctors.of_iso eA eB (by simp)).trans hEq

set_option backward.isDefEq.respectTransparency false in
/-- If `χ` classifies `proj C` and `L : C ⟶ τ≤n C` is an `n`-truncation reflector, then for
`n ≤ m` the functor that `χ` assigns to the edge `m → n` is equivalent to the restriction
`τ≤n : τ≤m C ⟶ τ≤n C`. -/
theorem areEquivalentFunctors_classifier_natToNat {C : SSet.{v}} [C.Quasicategory]
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj Index.{v} ⟶ catInfinity.{v}}
    (hχ : ClassifiesCocartesianFibration (proj C) χ) {n m : ℕ} (hnm : n ≤ m)
    {L : C ⟶ (truncatedObjects (n : ℤ) C : SSet.{v})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects (n : ℤ) C).ι)
    {D E : SmallQuasicategory.{v}} {F : D.1 ⟶ E.1}
    (hF : classifierEdge χ (postnikovNatToNatEdge.{v} hnm) = catInfinityEdgeOf F) :
    AreEquivalentFunctors ((truncatedObjects (m : ℤ) C).ι ≫ L) F := by
  let e := postnikovNatToNatEdge.{v} hnm
  let M := natToNatCorrespondence C hnm
  let M' := IntervalCorrespondence.ofEdge (proj C) e
  have hM : M.IsAssociatedLeft ((truncatedObjects (m : ℤ) C).ι ≫ L) :=
    isAssociatedLeft_natToNatCorrespondence_of_truncation hnm hL
  have hIso0 : IsIso M.source := inferInstance
  have hIso1 : IsIso M.target := inferInstance
  have hIso0' : IsIso M'.source := (SimplicialCorrespondence.edgeEndpointFiberIso (proj C) e 0).isIso_inv
  have hIso1' : IsIso M'.target := (SimplicialCorrespondence.edgeEndpointFiberIso (proj C) e 1).isIso_inv
  let eA : (truncatedObjects (m : ℤ) C : SSet.{v}) ≅ pullback (proj C) (edgeEndpointPoint e 0) :=
    @asIso _ _ _ _ M.source hIso0 ≪≫ (@asIso _ _ _ _ M'.source hIso0').symm
  let eB : (truncatedObjects (n : ℤ) C : SSet.{v}) ≅ pullback (proj C) (edgeEndpointPoint e 1) :=
    @asIso _ _ _ _ M.target hIso1 ≪≫ (@asIso _ _ _ _ M'.target hIso1').symm
  have hSrc : eA.hom ≫ M'.sourceInclusion = M.sourceInclusion ≫ (Iso.refl M.total).hom := by
    change (M.source ≫ @inv _ _ _ _ M'.source hIso0') ≫ M'.source ≫ pullback.fst M.projection _ =
      M.source ≫ pullback.fst M.projection _ ≫ 𝟙 _
    rw [Category.assoc, @IsIso.inv_hom_id_assoc _ _ _ _ M'.source hIso0', Category.comp_id]
  have hTgt : eB.hom ≫ M'.targetInclusion = M.targetInclusion ≫ (Iso.refl M.total).hom := by
    change (M.target ≫ @inv _ _ _ _ M'.target hIso1') ≫ M'.target ≫ pullback.fst M.projection _ =
      M.target ≫ pullback.fst M.projection _ ≫ 𝟙 _
    rw [Category.assoc, @IsIso.inv_hom_id_assoc _ _ _ _ M'.target hIso1', Category.comp_id]
  have hM' : M'.IsAssociatedLeft (eA.inv ≫ ((truncatedObjects (m : ℤ) C).ι ≫ L) ≫ eB.hom) :=
    isAssociatedLeft_of_iso_endpoints M M' (Iso.refl M.total) (Category.id_comp _) eA eB
      hSrc hTgt hM
  have hp : InnerFibration (proj C) := innerFibration_proj
  let : (pullback (proj C) (edgeEndpointPoint e 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ _)
  let : (pullback (proj C) (edgeEndpointPoint e 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ _)
  let : (truncatedObjects (m : ℤ) C : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects (n : ℤ) C : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  have hEq := hχ.areEquivalentFunctors e hM' hF
  exact (AreEquivalentFunctors.of_iso eA eB (by simp)).trans hEq

/-! ### Section 3: Comparing coCartesian section restriction with opposite Cartesian sections -/

private theorem opEdgeMap_unopEdge {X : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ X.op) :
    opEdgeMap (MarkedSSet.unopEdge e) = e := by
  apply SSet.yonedaEquiv.injective
  dsimp only [opEdgeMap]
  rw [yonedaEquiv_opEdgeMap, MarkedSSet.yonedaEquiv_unopEdge, Equiv.symm_apply_apply]

private def opProdIso (A B : SSet.{v}) :
    (A ⊗ B).op ≅ A.op ⊗ B.op :=
  letI : opFunctor.{v}.IsEquivalence := opEquivalence.isEquivalence_functor
  prodComparisonIso opFunctor A B

@[reassoc (attr := simp)]
private theorem opProdIso_hom_fst (A B : SSet.{v}) :
    (opProdIso A B).hom ≫ fst A.op B.op = opFunctor.map (fst A B) := by
  simp [opProdIso, prodComparisonIso_hom]

@[reassoc (attr := simp)]
private theorem opProdIso_hom_snd (A B : SSet.{v}) :
    (opProdIso A B).hom ≫ snd A.op B.op = opFunctor.map (snd A B) := by
  simp [opProdIso, prodComparisonIso_hom]

private def opSwapProdIso (K S : SSet.{v}) :
    (S ⊗ K.op).op ≅ K ⊗ S.op :=
  opProdIso S K.op ≪≫ β_ S.op K.op.op ≪≫
    tensorIso (SSet.opFunctorCompOpFunctorIso.app K) (Iso.refl S.op)

@[reassoc (attr := simp)]
private theorem opSwapProdIso_hom_fst (K S : SSet.{v}) :
    (opSwapProdIso K S).hom ≫ fst K S.op =
      opFunctor.map (snd S K.op) ≫ (SSet.opFunctorCompOpFunctorIso.app K).hom := by
  simp [opSwapProdIso]

@[reassoc (attr := simp)]
private theorem opSwapProdIso_hom_snd (K S : SSet.{v}) :
    (opSwapProdIso K S).hom ≫ snd K S.op = opFunctor.map (fst S K.op) := by
  simp [opSwapProdIso]

private theorem opSwapProdIso_naturality {K L S T : SSet.{v}} (f : K ⟶ L) (g : S ⟶ T) :
    opFunctor.map (g ⊗ₘ opFunctor.map f) ≫ (opSwapProdIso L T).hom =
      (opSwapProdIso K S).hom ≫ (f ⊗ₘ opFunctor.map g) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, opSwapProdIso_hom_fst, Category.assoc, tensorHom_fst,
      opSwapProdIso_hom_fst_assoc, ← Functor.map_comp_assoc, tensorHom_snd,
      Functor.map_comp, Category.assoc]
    rfl
  · rw [Category.assoc, opSwapProdIso_hom_snd, Category.assoc, tensorHom_snd,
      opSwapProdIso_hom_snd_assoc, ← Functor.map_comp, tensorHom_fst, Functor.map_comp]

private theorem opEdgeMap_const_comp_doubleOp {K : SSet.{v}} (v : K _⦋0⦌) :
    opEdgeMap (SSet.const (opObjEquiv.symm v) : (Δ[1] : SSet.{v}) ⟶ K.op) ≫
      (SSet.opFunctorCompOpFunctorIso.app K).hom = SSet.const v := by
  have h1 : (SSet.const (opObjEquiv.symm v) : (Δ[1] : SSet.{v}) ⟶ K.op) =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm (opObjEquiv.symm v) := rfl
  rw [h1, opEdgeMap, Functor.map_comp, Category.assoc, Category.assoc]
  have h0 : ((stdSimplex.opIso ⦋0⦌).inv ≫
      opFunctor.map (SSet.yonedaEquiv.symm (opObjEquiv.symm v)) ≫
      (SSet.opFunctorCompOpFunctorIso.app K).hom) = SSet.yonedaEquiv.symm v := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      SSet.opFunctor_map]
    have hu : opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋0⦌).inv) =
        SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) :=
      stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
    rw [hu]
    change (SSet.opFunctorCompOpFunctorIso.app K).hom.app (op ⦋0⦌)
      (opObjEquiv.symm (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (opObjEquiv.symm v)))) = v
    rw [Equiv.apply_symm_apply]
    rfl
  calc
    (stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        opFunctor.map (SSet.yonedaEquiv.symm (opObjEquiv.symm v)) ≫
        (SSet.opFunctorCompOpFunctorIso.app K).hom
      = ((stdSimplex.opIso ⦋1⦌).inv ≫
          opFunctor.map (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          (stdSimplex.opIso ⦋0⦌).hom) ≫
        ((stdSimplex.opIso ⦋0⦌).inv ≫
          opFunctor.map (SSet.yonedaEquiv.symm (opObjEquiv.symm v)) ≫
          (SSet.opFunctorCompOpFunctorIso.app K).hom) := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm v := by
        rw [h0, stdSimplex.isTerminalObj₀.hom_ext
          ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
            (stdSimplex.opIso ⦋0⦌).hom) (stdSimplex.isTerminalObj₀.from Δ[1])]
    _ = SSet.const v := rfl

private theorem opEdgeMap_comp_opSwapProdIso {K S : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ K ⊗ S.op)
    (v : K _⦋0⦌) (hv : SSet.const v = e ≫ fst K S.op) :
    opEdgeMap (lift (MarkedSSet.unopEdge (e ≫ snd K S.op)) (SSet.const (opObjEquiv.symm v))) ≫
      (opSwapProdIso K S).hom = e := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, opSwapProdIso_hom_fst, ← Category.assoc, ← opEdgeMap_comp,
      CartesianMonoidalCategory.lift_snd, ← hv]
    exact opEdgeMap_const_comp_doubleOp v
  · rw [Category.assoc, opSwapProdIso_hom_snd, ← opEdgeMap_comp,
      CartesianMonoidalCategory.lift_fst]
    exact opEdgeMap_unopEdge (e ≫ snd K S.op)

private theorem op_tri_inv_hom (A : SSet.{v}) :
    opFunctor.map (SSet.opFunctorCompOpFunctorIso.app A).inv ≫
      (SSet.opFunctorCompOpFunctorIso.app A.op).hom = 𝟙 A.op := by
  ext d x
  rfl

private def cocartesianSectionsOpToFlatMapOver {X S : SSet.{v}} (p : X ⟶ S)
    (hpOp : IsCartesianFibration (opFunctor.map p)) :
    (cocartesianSections p : SSet.{v}).op ⟶
      (MarkedSSet.flatMapOver
        (MarkedSSet.sharpDiagram (𝟙 S.op))
        (MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) hpOp) (opFunctor.map p)) : SSet.{v}) :=
  let K := (cocartesianSections p : SSet.{v}).op
  let Ssharp := MarkedSSet.sharpDiagram (𝟙 S.op)
  let Xnat := MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) hpOp) (opFunctor.map p)
  let u : K.op ⟶ (cocartesianSections p : SSet.{v}) :=
    (SSet.opFunctorCompOpFunctorIso.app (cocartesianSections p : SSet.{v})).hom
  let F : S ⊗ K.op ⟶ X :=
    (sectionSpaceHomEquiv p (𝟙 S) K.op (u ≫ (cocartesianSections p).ι)).val
  let G : K ⊗ S.op ⟶ X.op := (opSwapProdIso K S).inv ≫ opFunctor.map F
  (MarkedSSet.flatMapOverEquiv K Ssharp Xnat).symm
    ⟨{ hom := G
       map_mem := by
         intro e he
         change IsCartesianEdge (opFunctor.map p) (e ≫ G)
         rcases he.1 with ⟨v, hv⟩
         let eSS : (Δ[1] : SSet.{v}) ⟶ K ⊗ S.op := e
         have hv' : SSet.const v = eSS ≫ fst K S.op := hv
         let vOp : K.op _⦋0⦌ := opObjEquiv.symm v
         let eS : (Δ[1] : SSet.{v}) ⟶ S := MarkedSSet.unopEdge (eSS ≫ snd K S.op)
         have heq : opEdgeMap (lift eS (SSet.const vOp)) ≫ (opSwapProdIso K S).hom = eSS :=
           opEdgeMap_comp_opSwapProdIso eSS v hv'
         have hsec : IsCocartesianEdge p
             (eS ≫ (strictSectionVertexEquiv p (𝟙 S)
               ((u ≫ (cocartesianSections p).ι).app (op ⦋0⦌) vOp)).val) :=
           (mem_cocartesianSections_vertex p _).1 (u.app (op ⦋0⦌) vOp).property eS
         have hval : eS ≫ (strictSectionVertexEquiv p (𝟙 S)
             ((u ≫ (cocartesianSections p).ι).app (op ⦋0⦌) vOp)).val =
             lift eS (SSet.const vOp) ≫ F := by
           rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq,
             ← Category.assoc, ← Category.assoc]
           congr 1
         have hcart : IsCartesianEdge (opFunctor.map p)
             (opEdgeMap (lift eS (SSet.const vOp)) ≫ opFunctor.map F) := by
           rw [← opEdgeMap_comp, ← hval]
           exact hsec
         have hG : eSS ≫ G = opEdgeMap (lift eS (SSet.const vOp)) ≫ opFunctor.map F := by
           dsimp only [G]
           rw [← heq, Category.assoc, Iso.hom_inv_id_assoc]
         exact hG ▸ hcart },
     by
       apply MarkedSSet.Hom.ext
       change ((opSwapProdIso K S).inv ≫ opFunctor.map F) ≫ opFunctor.map p = snd K S.op ≫ 𝟙 S.op
       rw [Category.assoc, ← Functor.map_comp,
         (sectionSpaceHomEquiv p (𝟙 S) K.op _).property, Category.comp_id,
         ← opSwapProdIso_hom_snd K S, Iso.inv_hom_id_assoc, Category.comp_id]⟩

private def cocartesianSectionsOpFromFlatMapOver {X S : SSet.{v}} (p : X ⟶ S)
    (hpOp : IsCartesianFibration (opFunctor.map p)) :
    (MarkedSSet.flatMapOver
        (MarkedSSet.sharpDiagram (𝟙 S.op))
        (MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) hpOp) (opFunctor.map p)) : SSet.{v}) ⟶
      (cocartesianSections p : SSet.{v}).op :=
  let Ssharp := MarkedSSet.sharpDiagram (𝟙 S.op)
  let Xnat := MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) hpOp) (opFunctor.map p)
  let M := (MarkedSSet.flatMapOver Ssharp Xnat : SSet.{v})
  let G : M ⊗ S.op ⟶ X.op := (MarkedSSet.flatMapOverEquiv M Ssharp Xnat (𝟙 M)).1.hom
  have hG : G ≫ opFunctor.map p = snd M S.op ≫ 𝟙 S.op :=
    congrArg MarkedSSet.Hom.hom (MarkedSSet.flatMapOverEquiv M Ssharp Xnat (𝟙 M)).2
  let F : S ⊗ M.op ⟶ X :=
    (SSet.opFunctorCompOpFunctorIso.app (S ⊗ M.op)).inv ≫
      opFunctor.map ((opSwapProdIso M S).hom ≫ G) ≫
      (SSet.opFunctorCompOpFunctorIso.app X).hom
  have hFp : F ≫ p = fst S M.op ≫ 𝟙 S := by
    dsimp only [F]
    have hNatP : opFunctor.map (opFunctor.map p) ≫ (SSet.opFunctorCompOpFunctorIso.app S).hom =
        (SSet.opFunctorCompOpFunctorIso.app X).hom ≫ p :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality p
    have hNatFst : opFunctor.map (opFunctor.map (fst S M.op)) ≫
        (SSet.opFunctorCompOpFunctorIso.app S).hom =
        (SSet.opFunctorCompOpFunctorIso.app (S ⊗ M.op)).hom ≫ fst S M.op :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality (fst S M.op)
    rw [Category.assoc, Category.assoc, ← hNatP,
      ← Category.assoc (opFunctor.map _), ← Functor.map_comp, Category.assoc, hG,
      Category.comp_id, opSwapProdIso_hom_snd, hNatFst,
      Iso.inv_hom_id_assoc, Category.comp_id]
  let s : M.op ⟶ sectionSpace p (𝟙 S) := (sectionSpaceHomEquiv p (𝟙 S) M.op).symm ⟨F, hFp⟩
  let s' : M.op ⟶ (cocartesianSections p : SSet.{v}) :=
    Subcomplex.lift s (range_le_fullSubcategory_of_vertices _ _ fun v e ↦ by
      let v₀ : M _⦋0⦌ := opObjEquiv v
      have hm := (MarkedSSet.flatMapOverEquiv M Ssharp Xnat (𝟙 M)).1.map_mem
        (e := lift (SSet.const v₀) (opEdgeMap e)) ⟨⟨v₀, by simp⟩, trivial⟩
      change IsCartesianEdge (opFunctor.map p) (lift (SSet.const v₀) (opEdgeMap e) ≫ G) at hm
      have hval : opEdgeMap (e ≫ (strictSectionVertexEquiv p (𝟙 S) (s.app (op ⦋0⦌) v)).val) =
          lift (SSet.const v₀) (opEdgeMap e) ≫ G := by
        rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq]
        dsimp only [s]
        rw [Equiv.apply_symm_apply]
        have hlift : e ≫ lift (SSet.const v) (𝟙 S) ≫ (β_ M.op S).hom ≫ F =
            lift e (SSet.const v) ≫ F := by
          rw [← Category.assoc, ← Category.assoc]
          congr 1
        rw [hlift]
        dsimp only [F]
        have hcomp : opEdgeMap (lift e (SSet.const v) ≫
            (SSet.opFunctorCompOpFunctorIso.app (S ⊗ M.op)).inv ≫
            opFunctor.map ((opSwapProdIso M S).hom ≫ G) ≫
            (SSet.opFunctorCompOpFunctorIso.app X).hom) =
            opEdgeMap (lift e (SSet.const v)) ≫ (opSwapProdIso M S).hom ≫ G := by
          rw [opEdgeMap_comp]
          have hNat : opFunctor.map (opFunctor.map ((opSwapProdIso M S).hom ≫ G)) ≫
              (SSet.opFunctorCompOpFunctorIso.app X.op).hom =
              (SSet.opFunctorCompOpFunctorIso.app (S ⊗ M.op).op).hom ≫
                (opSwapProdIso M S).hom ≫ G :=
            SSet.opFunctorCompOpFunctorIso.hom.naturality ((opSwapProdIso M S).hom ≫ G)
          have hOpInv : opFunctor.map ((SSet.opFunctorCompOpFunctorIso.app (S ⊗ M.op)).inv ≫
              opFunctor.map ((opSwapProdIso M S).hom ≫ G) ≫
              (SSet.opFunctorCompOpFunctorIso.app X).hom) =
              (opSwapProdIso M S).hom ≫ G := by
            rw [Functor.map_comp, Functor.map_comp]
            have hX : opFunctor.map (SSet.opFunctorCompOpFunctorIso.app X).hom =
                (SSet.opFunctorCompOpFunctorIso.app X.op).hom := by
              ext d x; rfl
            rw [hX, hNat, ← Category.assoc, op_tri_inv_hom]
            exact Category.id_comp _
          rw [hOpInv]
        rw [hcomp, ← Category.assoc]
        congr 1
      change IsCartesianEdge (opFunctor.map p) _
      exact hval.symm ▸ hm)
  (SSet.opEquivalence.toAdjunction.homEquiv M (cocartesianSections p : SSet.{v})) s'

set_option backward.isDefEq.respectTransparency false in
private def cocartesianSectionsOpIsoFlatMapOver {X S : SSet.{v}} (p : X ⟶ S)
    (hpOp : IsCartesianFibration (opFunctor.map p)) :
    (cocartesianSections p : SSet.{v}).op ≅
      (MarkedSSet.flatMapOver
        (MarkedSSet.sharpDiagram (𝟙 S.op))
        (MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) hpOp) (opFunctor.map p)) : SSet.{v}) where
  hom := cocartesianSectionsOpToFlatMapOver p hpOp
  inv := cocartesianSectionsOpFromFlatMapOver p hpOp
  hom_inv_id := by
    let K := (cocartesianSections p : SSet.{v}).op
    let Ssharp := MarkedSSet.sharpDiagram (𝟙 S.op)
    let Xnat := MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) hpOp) (opFunctor.map p)
    let M := (MarkedSSet.flatMapOver Ssharp Xnat : SSet.{v})
    apply (SSet.opEquivalence.toAdjunction.homEquiv K (cocartesianSections p : SSet.{v})).symm.injective
    apply (cancel_mono (cocartesianSections p).ι).1
    apply (sectionSpaceHomEquiv p (𝟙 S) K.op).injective
    apply Subtype.ext
    have hAdj := SSet.opEquivalence.toAdjunction.homEquiv_naturality_left_symm
      (cocartesianSectionsOpToFlatMapOver p hpOp) (cocartesianSectionsOpFromFlatMapOver p hpOp)
    have hAdjId : (SSet.opEquivalence.toAdjunction.homEquiv K (cocartesianSections p : SSet.{v})).symm
        (𝟙 K) = (SSet.opFunctorCompOpFunctorIso.app (cocartesianSections p : SSet.{v})).hom := rfl
    change (sectionSpaceHomEquiv p (𝟙 S) K.op
        ((SSet.opEquivalence.toAdjunction.homEquiv K (cocartesianSections p : SSet.{v})).symm
          (cocartesianSectionsOpToFlatMapOver p hpOp ≫
            cocartesianSectionsOpFromFlatMapOver p hpOp) ≫
          (cocartesianSections p).ι)).val = _
    rw [hAdj, hAdjId, Category.assoc, sectionSpaceHomEquiv_comp_parameter]
    dsimp only [cocartesianSectionsOpFromFlatMapOver]
    rw [Equiv.symm_apply_apply, Subcomplex.lift_ι]
    change (S ◁ opFunctor.map (cocartesianSectionsOpToFlatMapOver p hpOp)) ≫
        (sectionSpaceHomEquiv p (𝟙 S) M.op ((sectionSpaceHomEquiv p (𝟙 S) M.op).symm _)).val = _
    rw [Equiv.apply_symm_apply]
    dsimp only
    let G := (MarkedSSet.flatMapOverEquiv M Ssharp Xnat (𝟙 M)).1.hom
    let hTo := cocartesianSectionsOpToFlatMapOver p hpOp
    have h1 : (hTo ▷ S.op) ≫ G =
        (MarkedSSet.flatMapOverEquiv K Ssharp Xnat hTo).1.hom := by
      have h := congrArg MarkedSSet.Hom.hom
        (MarkedSSet.flatMapOverEquiv_comp_parameter Ssharp Xnat hTo (𝟙 M))
      rw [Category.comp_id] at h
      exact h.symm
    have hToSpec : (MarkedSSet.flatMapOverEquiv K Ssharp Xnat hTo).1.hom =
        (opSwapProdIso K S).inv ≫
          opFunctor.map (sectionSpaceHomEquiv p (𝟙 S) K.op
            ((SSet.opFunctorCompOpFunctorIso.app _).hom ≫ (cocartesianSections p).ι)).val := by
      dsimp only [hTo, cocartesianSectionsOpToFlatMapOver]
      rw [Equiv.apply_symm_apply]
    have hNat1 : (S ◁ opFunctor.map hTo) ≫ (SSet.opFunctorCompOpFunctorIso.app (S ⊗ M.op)).inv =
        (SSet.opFunctorCompOpFunctorIso.app (S ⊗ K.op)).inv ≫
          opFunctor.map (opFunctor.map (S ◁ opFunctor.map hTo)) :=
      (SSet.opFunctorCompOpFunctorIso.inv.naturality (S ◁ opFunctor.map hTo)).symm
    rw [← Category.assoc, hNat1, Category.assoc, ← Functor.map_comp_assoc]
    have hNat2 : opFunctor.map (S ◁ opFunctor.map hTo) ≫ (opSwapProdIso M S).hom =
        (opSwapProdIso K S).hom ≫ (hTo ▷ S.op) := by
      have h := opSwapProdIso_naturality hTo (𝟙 S)
      simp only [id_tensorHom] at h
      exact h
    rw [← Category.assoc _ (opSwapProdIso M S).hom G, hNat2, Category.assoc, h1, hToSpec,
      Iso.hom_inv_id_assoc]
    have hNatF : opFunctor.map (opFunctor.map (sectionSpaceHomEquiv p (𝟙 S) K.op
          ((SSet.opFunctorCompOpFunctorIso.app _).hom ≫ (cocartesianSections p).ι)).val) ≫
        (SSet.opFunctorCompOpFunctorIso.app X).hom =
        (SSet.opFunctorCompOpFunctorIso.app (S ⊗ K.op)).hom ≫
          (sectionSpaceHomEquiv p (𝟙 S) K.op
            ((SSet.opFunctorCompOpFunctorIso.app _).hom ≫ (cocartesianSections p).ι)).val :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality _
    rw [hNatF, Iso.inv_hom_id_assoc]
  inv_hom_id := by
    let K := (cocartesianSections p : SSet.{v}).op
    let Ssharp := MarkedSSet.sharpDiagram (𝟙 S.op)
    let Xnat := MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) hpOp) (opFunctor.map p)
    let M := (MarkedSSet.flatMapOver Ssharp Xnat : SSet.{v})
    apply (MarkedSSet.flatMapOverEquiv M Ssharp Xnat).injective
    apply Subtype.ext
    apply MarkedSSet.Hom.ext
    let hFrom := cocartesianSectionsOpFromFlatMapOver p hpOp
    let hTo := cocartesianSectionsOpToFlatMapOver p hpOp
    have h1 := congrArg MarkedSSet.Hom.hom
      (MarkedSSet.flatMapOverEquiv_comp_parameter Ssharp Xnat hFrom hTo)
    change (MarkedSSet.flatMapOverEquiv M Ssharp Xnat (hFrom ≫ hTo)).1.hom = _
    rw [h1]
    have hToSpec : (MarkedSSet.flatMapOverEquiv K Ssharp Xnat hTo).1.hom =
        (opSwapProdIso K S).inv ≫
          opFunctor.map (sectionSpaceHomEquiv p (𝟙 S) K.op
            ((SSet.opFunctorCompOpFunctorIso.app _).hom ≫ (cocartesianSections p).ι)).val := by
      dsimp only [hTo, cocartesianSectionsOpToFlatMapOver]
      rw [Equiv.apply_symm_apply]
    change (hFrom ▷ S.op) ≫ (MarkedSSet.flatMapOverEquiv K Ssharp Xnat hTo).1.hom = _
    rw [hToSpec]
    have hNat : (hFrom ▷ S.op) ≫ (opSwapProdIso K S).inv =
        (opSwapProdIso M S).inv ≫ opFunctor.map (S ◁ opFunctor.map hFrom) := by
      apply (cancel_mono (opSwapProdIso K S).hom).1
      have h := opSwapProdIso_naturality hFrom (𝟙 S)
      simp only [id_tensorHom] at h
      rw [CategoryTheory.Functor.map_id, tensorHom_id] at h
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hNat, Category.assoc, ← Functor.map_comp,
      ← sectionSpaceHomEquiv_comp_parameter]
    have hFromSpec : opFunctor.map hFrom ≫
        (SSet.opFunctorCompOpFunctorIso.app (cocartesianSections p : SSet.{v})).hom =
        (SSet.opEquivalence.toAdjunction.homEquiv M (cocartesianSections p : SSet.{v})).symm hFrom := rfl
    rw [← Category.assoc, hFromSpec]
    dsimp only [hFrom, cocartesianSectionsOpFromFlatMapOver]
    rw [Equiv.symm_apply_apply, Subcomplex.lift_ι, Equiv.apply_symm_apply]
    dsimp only
    have hX : opFunctor.map (SSet.opFunctorCompOpFunctorIso.app X).hom =
        (SSet.opFunctorCompOpFunctorIso.app X.op).hom := by
      ext d x; rfl
    have hNatG : opFunctor.map (opFunctor.map ((opSwapProdIso M S).hom ≫
          (MarkedSSet.flatMapOverEquiv M Ssharp Xnat (𝟙 M)).1.hom)) ≫
        (SSet.opFunctorCompOpFunctorIso.app X.op).hom =
        (SSet.opFunctorCompOpFunctorIso.app (S ⊗ M.op).op).hom ≫
          (opSwapProdIso M S).hom ≫ (MarkedSSet.flatMapOverEquiv M Ssharp Xnat (𝟙 M)).1.hom :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality _
    rw [Functor.map_comp, Functor.map_comp, hX, hNatG,
      ← Category.assoc (opFunctor.map (SSet.opFunctorCompOpFunctorIso.app _).inv),
      op_tri_inv_hom]
    have hId : 𝟙 (S ⊗ M.op).op ≫ (opSwapProdIso M S).hom ≫
        (MarkedSSet.flatMapOverEquiv M Ssharp Xnat (𝟙 M)).1.hom =
        (opSwapProdIso M S).hom ≫ (MarkedSSet.flatMapOverEquiv M Ssharp Xnat (𝟙 M)).1.hom :=
      Category.id_comp _
    rw [hId, Iso.inv_hom_id_assoc]

private def cocartesianSectionsPullbackOpToFlatMapOver {X S S' : SSet.{v}} (p : X ⟶ S)
    (i : S' ⟶ S) (hpOp : IsCartesianFibration (opFunctor.map p)) :
    (cocartesianSections (pullback.snd p i) : SSet.{v}).op ⟶
      (MarkedSSet.flatMapOver
        (MarkedSSet.sharpDiagram (opFunctor.map i))
        (MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) hpOp) (opFunctor.map p)) : SSet.{v}) :=
  let p' := pullback.snd p i
  let K := (cocartesianSections p' : SSet.{v}).op
  let S'sharp := MarkedSSet.sharpDiagram (opFunctor.map i)
  let Xnat := MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) hpOp) (opFunctor.map p)
  let u : K.op ⟶ (cocartesianSections p' : SSet.{v}) :=
    (SSet.opFunctorCompOpFunctorIso.app (cocartesianSections p' : SSet.{v})).hom
  let F : S' ⊗ K.op ⟶ X :=
    (sectionSpaceHomEquiv p' (𝟙 S') K.op (u ≫ (cocartesianSections p').ι)).val ≫ pullback.fst p i
  let G : K ⊗ S'.op ⟶ X.op := (opSwapProdIso K S').inv ≫ opFunctor.map F
  (MarkedSSet.flatMapOverEquiv K S'sharp Xnat).symm
    ⟨{ hom := G
       map_mem := by
         intro e he
         change IsCartesianEdge (opFunctor.map p) (e ≫ G)
         rcases he.1 with ⟨v, hv⟩
         let eSS : (Δ[1] : SSet.{v}) ⟶ K ⊗ S'.op := e
         have hv' : SSet.const v = eSS ≫ fst K S'.op := hv
         let vOp : K.op _⦋0⦌ := opObjEquiv.symm v
         let eS' : (Δ[1] : SSet.{v}) ⟶ S' := MarkedSSet.unopEdge (eSS ≫ snd K S'.op)
         have heq : opEdgeMap (lift eS' (SSet.const vOp)) ≫ (opSwapProdIso K S').hom = eSS :=
           opEdgeMap_comp_opSwapProdIso eSS v hv'
         have hsec : IsCocartesianEdge p'
             (eS' ≫ (strictSectionVertexEquiv p' (𝟙 S')
               ((u ≫ (cocartesianSections p').ι).app (op ⦋0⦌) vOp)).val) :=
           (mem_cocartesianSections_vertex p' _).1 (u.app (op ⦋0⦌) vOp).property eS'
         have hpb : IsPullback (opFunctor.map (pullback.fst p i)) (opFunctor.map p')
             (opFunctor.map p) (opFunctor.map i) :=
           letI : opFunctor.{v}.IsEquivalence := opEquivalence.isEquivalence_functor
           (IsPullback.of_hasPullback p i).map opFunctor
         have hcart0 : IsCartesianEdge (opFunctor.map p)
             (opEdgeMap (eS' ≫ (strictSectionVertexEquiv p' (𝟙 S')
               ((u ≫ (cocartesianSections p').ι).app (op ⦋0⦌) vOp)).val) ≫
               opFunctor.map (pullback.fst p i)) :=
           (hpOp.isCartesianEdge_iff_of_isPullback hpb _).1 hsec
         have hval : (eS' ≫ (strictSectionVertexEquiv p' (𝟙 S')
             ((u ≫ (cocartesianSections p').ι).app (op ⦋0⦌) vOp)).val) ≫ pullback.fst p i =
             lift eS' (SSet.const vOp) ≫ F := by
           rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq]
           dsimp only [F]
           rw [Category.assoc, Category.assoc, Category.assoc (β_ K.op S').hom,
             ← Category.assoc (lift (SSet.const vOp) (𝟙 S')), ← Category.assoc eS']
           congr 1
         have hcart : IsCartesianEdge (opFunctor.map p)
             (opEdgeMap (lift eS' (SSet.const vOp)) ≫ opFunctor.map F) := by
           rw [← opEdgeMap_comp, ← hval, opEdgeMap_comp]
           exact hcart0
         have hG : eSS ≫ G = opEdgeMap (lift eS' (SSet.const vOp)) ≫ opFunctor.map F := by
           dsimp only [G]
           rw [← heq, Category.assoc, Iso.hom_inv_id_assoc]
         exact hG ▸ hcart },
     by
       apply MarkedSSet.Hom.ext
       change ((opSwapProdIso K S').inv ≫ opFunctor.map F) ≫ opFunctor.map p =
         snd K S'.op ≫ opFunctor.map i
       dsimp only [F]
       rw [Category.assoc, ← Functor.map_comp, Category.assoc, pullback.condition,
         ← Category.assoc _ p', (sectionSpaceHomEquiv p' (𝟙 S') K.op _).property,
         Category.comp_id, Functor.map_comp, ← Category.assoc, ← opSwapProdIso_hom_snd K S',
         Iso.inv_hom_id_assoc]⟩

private def cocartesianSectionsPullbackOpFromFlatMapOver {X S S' : SSet.{v}} (p : X ⟶ S)
    (i : S' ⟶ S) (hpOp : IsCartesianFibration (opFunctor.map p)) :
    (MarkedSSet.flatMapOver
        (MarkedSSet.sharpDiagram (opFunctor.map i))
        (MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) hpOp) (opFunctor.map p)) : SSet.{v}) ⟶
      (cocartesianSections (pullback.snd p i) : SSet.{v}).op :=
  let p' := pullback.snd p i
  let S'sharp := MarkedSSet.sharpDiagram (opFunctor.map i)
  let Xnat := MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) hpOp) (opFunctor.map p)
  let M := (MarkedSSet.flatMapOver S'sharp Xnat : SSet.{v})
  let G : M ⊗ S'.op ⟶ X.op := (MarkedSSet.flatMapOverEquiv M S'sharp Xnat (𝟙 M)).1.hom
  have hG : G ≫ opFunctor.map p = snd M S'.op ≫ opFunctor.map i :=
    congrArg MarkedSSet.Hom.hom (MarkedSSet.flatMapOverEquiv M S'sharp Xnat (𝟙 M)).2
  let F : S' ⊗ M.op ⟶ X :=
    (SSet.opFunctorCompOpFunctorIso.app (S' ⊗ M.op)).inv ≫
      opFunctor.map ((opSwapProdIso M S').hom ≫ G) ≫
      (SSet.opFunctorCompOpFunctorIso.app X).hom
  have hFp : F ≫ p = fst S' M.op ≫ i := by
    dsimp only [F]
    have hNatP : opFunctor.map (opFunctor.map p) ≫ (SSet.opFunctorCompOpFunctorIso.app S).hom =
        (SSet.opFunctorCompOpFunctorIso.app X).hom ≫ p :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality p
    have hNatFst : opFunctor.map (opFunctor.map (fst S' M.op ≫ i)) ≫
        (SSet.opFunctorCompOpFunctorIso.app S).hom =
        (SSet.opFunctorCompOpFunctorIso.app (S' ⊗ M.op)).hom ≫ fst S' M.op ≫ i :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality (fst S' M.op ≫ i)
    rw [Category.assoc, Category.assoc, ← hNatP,
      ← Category.assoc (opFunctor.map _), ← Functor.map_comp, Category.assoc, hG,
      opSwapProdIso_hom_snd_assoc, ← Functor.map_comp, hNatFst,
      Iso.inv_hom_id_assoc]
  let F' : S' ⊗ M.op ⟶ pullback p i := pullback.lift F (fst S' M.op) hFp
  let s : M.op ⟶ sectionSpace p' (𝟙 S') :=
    (sectionSpaceHomEquiv p' (𝟙 S') M.op).symm ⟨F', by
      change F' ≫ pullback.snd p i = fst S' M.op ≫ 𝟙 S'
      rw [pullback.lift_snd, Category.comp_id]⟩
  let s' : M.op ⟶ (cocartesianSections p' : SSet.{v}) :=
    Subcomplex.lift s (range_le_fullSubcategory_of_vertices _ _ fun v e ↦ by
      let v₀ : M _⦋0⦌ := opObjEquiv v
      have hm := (MarkedSSet.flatMapOverEquiv M S'sharp Xnat (𝟙 M)).1.map_mem
        (e := lift (SSet.const v₀) (opEdgeMap e)) ⟨⟨v₀, by simp⟩, trivial⟩
      change IsCartesianEdge (opFunctor.map p) (lift (SSet.const v₀) (opEdgeMap e) ≫ G) at hm
      have hpb : IsPullback (opFunctor.map (pullback.fst p i)) (opFunctor.map p')
          (opFunctor.map p) (opFunctor.map i) :=
        letI : opFunctor.{v}.IsEquivalence := opEquivalence.isEquivalence_functor
        (IsPullback.of_hasPullback p i).map opFunctor
      have hval : opEdgeMap (e ≫ (strictSectionVertexEquiv p' (𝟙 S') (s.app (op ⦋0⦌) v)).val) ≫
          opFunctor.map (pullback.fst p i) = lift (SSet.const v₀) (opEdgeMap e) ≫ G := by
        rw [← opEdgeMap_comp, strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq]
        dsimp only [s]
        rw [Equiv.apply_symm_apply]
        have hlift : (e ≫ lift (SSet.const v) (𝟙 S') ≫ (β_ M.op S').hom ≫ F') ≫
            pullback.fst p i = lift e (SSet.const v) ≫ F := by
          rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_fst,
            ← Category.assoc, ← Category.assoc]
          congr 1
        rw [hlift]
        dsimp only [F]
        have hcomp : opEdgeMap (lift e (SSet.const v) ≫
            (SSet.opFunctorCompOpFunctorIso.app (S' ⊗ M.op)).inv ≫
            opFunctor.map ((opSwapProdIso M S').hom ≫ G) ≫
            (SSet.opFunctorCompOpFunctorIso.app X).hom) =
            opEdgeMap (lift e (SSet.const v)) ≫ (opSwapProdIso M S').hom ≫ G := by
          rw [opEdgeMap_comp]
          have hNat : opFunctor.map (opFunctor.map ((opSwapProdIso M S').hom ≫ G)) ≫
              (SSet.opFunctorCompOpFunctorIso.app X.op).hom =
              (SSet.opFunctorCompOpFunctorIso.app (S' ⊗ M.op).op).hom ≫
                (opSwapProdIso M S').hom ≫ G :=
            SSet.opFunctorCompOpFunctorIso.hom.naturality ((opSwapProdIso M S').hom ≫ G)
          have hOpInv : opFunctor.map ((SSet.opFunctorCompOpFunctorIso.app (S' ⊗ M.op)).inv ≫
              opFunctor.map ((opSwapProdIso M S').hom ≫ G) ≫
              (SSet.opFunctorCompOpFunctorIso.app X).hom) =
              (opSwapProdIso M S').hom ≫ G := by
            rw [Functor.map_comp, Functor.map_comp]
            have hX : opFunctor.map (SSet.opFunctorCompOpFunctorIso.app X).hom =
                (SSet.opFunctorCompOpFunctorIso.app X.op).hom := by
              ext d x; rfl
            rw [hX, hNat, ← Category.assoc, op_tri_inv_hom]
            exact Category.id_comp _
          rw [hOpInv]
        rw [hcomp, ← Category.assoc]
        congr 1
      exact (hpOp.isCartesianEdge_iff_of_isPullback hpb _).2 (hval.symm ▸ hm))
  (SSet.opEquivalence.toAdjunction.homEquiv M (cocartesianSections p' : SSet.{v})) s'

set_option backward.isDefEq.respectTransparency false in
private def cocartesianSectionsPullbackOpIsoFlatMapOver {X S S' : SSet.{v}} (p : X ⟶ S)
    (i : S' ⟶ S) (hpOp : IsCartesianFibration (opFunctor.map p)) :
    (cocartesianSections (pullback.snd p i) : SSet.{v}).op ≅
      (MarkedSSet.flatMapOver
        (MarkedSSet.sharpDiagram (opFunctor.map i))
        (MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) hpOp) (opFunctor.map p)) : SSet.{v}) where
  hom := cocartesianSectionsPullbackOpToFlatMapOver p i hpOp
  inv := cocartesianSectionsPullbackOpFromFlatMapOver p i hpOp
  hom_inv_id := by
    let p' := pullback.snd p i
    let K := (cocartesianSections p' : SSet.{v}).op
    let S'sharp := MarkedSSet.sharpDiagram (opFunctor.map i)
    let Xnat := MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) hpOp) (opFunctor.map p)
    let M := (MarkedSSet.flatMapOver S'sharp Xnat : SSet.{v})
    apply (SSet.opEquivalence.toAdjunction.homEquiv K (cocartesianSections p' : SSet.{v})).symm.injective
    apply (cancel_mono (cocartesianSections p').ι).1
    apply (sectionSpaceHomEquiv p' (𝟙 S') K.op).injective
    apply Subtype.ext
    have hAdj := SSet.opEquivalence.toAdjunction.homEquiv_naturality_left_symm
      (cocartesianSectionsPullbackOpToFlatMapOver p i hpOp)
      (cocartesianSectionsPullbackOpFromFlatMapOver p i hpOp)
    change (sectionSpaceHomEquiv p' (𝟙 S') K.op
        ((SSet.opEquivalence.toAdjunction.homEquiv K (cocartesianSections p' : SSet.{v})).symm
          (cocartesianSectionsPullbackOpToFlatMapOver p i hpOp ≫
            cocartesianSectionsPullbackOpFromFlatMapOver p i hpOp) ≫
          (cocartesianSections p').ι)).val = _
    rw [hAdj, Category.assoc, sectionSpaceHomEquiv_comp_parameter]
    dsimp only [cocartesianSectionsPullbackOpFromFlatMapOver]
    rw [Equiv.symm_apply_apply, Subcomplex.lift_ι]
    change (S' ◁ opFunctor.map (cocartesianSectionsPullbackOpToFlatMapOver p i hpOp)) ≫
        (sectionSpaceHomEquiv p' (𝟙 S') M.op ((sectionSpaceHomEquiv p' (𝟙 S') M.op).symm _)).val = _
    rw [Equiv.apply_symm_apply]
    dsimp only
    let G := (MarkedSSet.flatMapOverEquiv M S'sharp Xnat (𝟙 M)).1.hom
    let hTo := cocartesianSectionsPullbackOpToFlatMapOver p i hpOp
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      have h1 : (hTo ▷ S'.op) ≫ G =
          (MarkedSSet.flatMapOverEquiv K S'sharp Xnat hTo).1.hom := by
        have h := congrArg MarkedSSet.Hom.hom
          (MarkedSSet.flatMapOverEquiv_comp_parameter S'sharp Xnat hTo (𝟙 M))
        rw [Category.comp_id] at h
        exact h.symm
      have hToSpec : (MarkedSSet.flatMapOverEquiv K S'sharp Xnat hTo).1.hom =
          (opSwapProdIso K S').inv ≫
            opFunctor.map ((sectionSpaceHomEquiv p' (𝟙 S') K.op
              ((SSet.opFunctorCompOpFunctorIso.app _).hom ≫ (cocartesianSections p').ι)).val ≫
              pullback.fst p i) := by
        dsimp only [hTo, cocartesianSectionsPullbackOpToFlatMapOver]
        rw [Equiv.apply_symm_apply]
      have hNat1 : (S' ◁ opFunctor.map hTo) ≫ (SSet.opFunctorCompOpFunctorIso.app (S' ⊗ M.op)).inv =
          (SSet.opFunctorCompOpFunctorIso.app (S' ⊗ K.op)).inv ≫
            opFunctor.map (opFunctor.map (S' ◁ opFunctor.map hTo)) :=
        (SSet.opFunctorCompOpFunctorIso.inv.naturality (S' ◁ opFunctor.map hTo)).symm
      rw [← Category.assoc, hNat1, Category.assoc, ← Functor.map_comp_assoc]
      have hNat2 : opFunctor.map (S' ◁ opFunctor.map hTo) ≫ (opSwapProdIso M S').hom =
          (opSwapProdIso K S').hom ≫ (hTo ▷ S'.op) := by
        have h := opSwapProdIso_naturality hTo (𝟙 S')
        simp only [id_tensorHom] at h
        exact h
      rw [← Category.assoc _ (opSwapProdIso M S').hom G, hNat2, Category.assoc, h1, hToSpec,
        Iso.hom_inv_id_assoc]
      have hNatF : opFunctor.map (opFunctor.map ((sectionSpaceHomEquiv p' (𝟙 S') K.op
            ((SSet.opFunctorCompOpFunctorIso.app _).hom ≫ (cocartesianSections p').ι)).val ≫
            pullback.fst p i)) ≫
          (SSet.opFunctorCompOpFunctorIso.app X).hom =
          (SSet.opFunctorCompOpFunctorIso.app (S' ⊗ K.op)).hom ≫
            ((sectionSpaceHomEquiv p' (𝟙 S') K.op
              ((SSet.opFunctorCompOpFunctorIso.app _).hom ≫ (cocartesianSections p').ι)).val ≫
              pullback.fst p i) :=
        SSet.opFunctorCompOpFunctorIso.hom.naturality _
      rw [hNatF, Iso.inv_hom_id_assoc]
      rfl
    · rw [Category.assoc, pullback.lift_snd, CartesianMonoidalCategory.whiskerLeft_fst]
      simpa using ((sectionSpaceHomEquiv p' (𝟙 S') K.op _).property).symm
  inv_hom_id := by
    let p' := pullback.snd p i
    let K := (cocartesianSections p' : SSet.{v}).op
    let S'sharp := MarkedSSet.sharpDiagram (opFunctor.map i)
    let Xnat := MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) hpOp) (opFunctor.map p)
    let M := (MarkedSSet.flatMapOver S'sharp Xnat : SSet.{v})
    apply (MarkedSSet.flatMapOverEquiv M S'sharp Xnat).injective
    apply Subtype.ext
    apply MarkedSSet.Hom.ext
    let hFrom := cocartesianSectionsPullbackOpFromFlatMapOver p i hpOp
    let hTo := cocartesianSectionsPullbackOpToFlatMapOver p i hpOp
    have h1 := congrArg MarkedSSet.Hom.hom
      (MarkedSSet.flatMapOverEquiv_comp_parameter S'sharp Xnat hFrom hTo)
    change (MarkedSSet.flatMapOverEquiv M S'sharp Xnat (hFrom ≫ hTo)).1.hom = _
    rw [h1]
    have hToSpec : (MarkedSSet.flatMapOverEquiv K S'sharp Xnat hTo).1.hom =
        (opSwapProdIso K S').inv ≫
          opFunctor.map ((sectionSpaceHomEquiv p' (𝟙 S') K.op
            ((SSet.opFunctorCompOpFunctorIso.app _).hom ≫ (cocartesianSections p').ι)).val ≫
            pullback.fst p i) := by
      dsimp only [hTo, cocartesianSectionsPullbackOpToFlatMapOver]
      rw [Equiv.apply_symm_apply]
    change (hFrom ▷ S'.op) ≫ (MarkedSSet.flatMapOverEquiv K S'sharp Xnat hTo).1.hom = _
    rw [hToSpec]
    have hNat : (hFrom ▷ S'.op) ≫ (opSwapProdIso K S').inv =
        (opSwapProdIso M S').inv ≫ opFunctor.map (S' ◁ opFunctor.map hFrom) := by
      apply (cancel_mono (opSwapProdIso K S').hom).1
      have h := opSwapProdIso_naturality hFrom (𝟙 S')
      simp only [id_tensorHom] at h
      rw [CategoryTheory.Functor.map_id, tensorHom_id] at h
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hNat, Category.assoc, ← Functor.map_comp, ← Category.assoc,
      ← sectionSpaceHomEquiv_comp_parameter]
    have hFromSpec : opFunctor.map hFrom ≫
        (SSet.opFunctorCompOpFunctorIso.app (cocartesianSections p' : SSet.{v})).hom =
        (SSet.opEquivalence.toAdjunction.homEquiv M (cocartesianSections p' : SSet.{v})).symm hFrom := rfl
    rw [← Category.assoc, hFromSpec]
    dsimp only [hFrom, cocartesianSectionsPullbackOpFromFlatMapOver]
    rw [Equiv.symm_apply_apply, Subcomplex.lift_ι, Equiv.apply_symm_apply]
    dsimp only
    have hX : opFunctor.map (SSet.opFunctorCompOpFunctorIso.app X).hom =
        (SSet.opFunctorCompOpFunctorIso.app X.op).hom := by
      ext d x; rfl
    have hNatG : opFunctor.map (opFunctor.map ((opSwapProdIso M S').hom ≫
          (MarkedSSet.flatMapOverEquiv M S'sharp Xnat (𝟙 M)).1.hom)) ≫
        (SSet.opFunctorCompOpFunctorIso.app X.op).hom =
        (SSet.opFunctorCompOpFunctorIso.app (S' ⊗ M.op).op).hom ≫
          (opSwapProdIso M S').hom ≫ (MarkedSSet.flatMapOverEquiv M S'sharp Xnat (𝟙 M)).1.hom :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality _
    rw [pullback.lift_fst, Functor.map_comp, Functor.map_comp, hX, hNatG,
      ← Category.assoc (opFunctor.map (SSet.opFunctorCompOpFunctorIso.app _).inv),
      op_tri_inv_hom]
    have hId : 𝟙 (S' ⊗ M.op).op ≫ (opSwapProdIso M S').hom ≫
        (MarkedSSet.flatMapOverEquiv M S'sharp Xnat (𝟙 M)).1.hom =
        (opSwapProdIso M S').hom ≫ (MarkedSSet.flatMapOverEquiv M S'sharp Xnat (𝟙 M)).1.hom :=
      Category.id_comp _
    rw [hId, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem cocartesianSectionsToPretower_op_comm_flatMapOver {C : SSet.{v}} [C.Quasicategory]
    (hpOp : IsCartesianFibration (opFunctor.map (proj C))) :
    let iOp := opFunctor.map pretowerInclusion.{v}
    let Xnat := MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map (proj C)) hpOp)
      (opFunctor.map (proj C))
    opFunctor.map (cocartesianSectionsToPretower C) ≫
        (cocartesianSectionsPullbackOpIsoFlatMapOver (proj C) pretowerInclusion.{v} hpOp).hom =
      (cocartesianSectionsOpIsoFlatMapOver (proj C) hpOp).hom ≫
        MarkedSSet.flatMapOverPrecomp (MarkedSSet.sharpDiagramRestriction iOp (𝟙 _)) Xnat := by
  intro iOp Xnat
  let K := (cocartesianSections (proj C) : SSet.{v}).op
  let K' := (cocartesianSections (pretowerProj C) : SSet.{v}).op
  apply (MarkedSSet.flatMapOverEquiv K (MarkedSSet.sharpDiagram iOp) Xnat).injective
  apply Subtype.ext
  apply MarkedSSet.Hom.ext
  have hL := congrArg MarkedSSet.Hom.hom
    (MarkedSSet.flatMapOverEquiv_comp_parameter (MarkedSSet.sharpDiagram iOp) Xnat
      (opFunctor.map (cocartesianSectionsToPretower C))
      (cocartesianSectionsPullbackOpToFlatMapOver (proj C) pretowerInclusion.{v} hpOp))
  have hR := congrArg MarkedSSet.Hom.hom
    (MarkedSSet.flatMapOverEquiv_comp_precomp
      (MarkedSSet.sharpDiagramRestriction iOp (𝟙 _)) Xnat
      (cocartesianSectionsOpToFlatMapOver (proj C) hpOp))
  change (MarkedSSet.flatMapOverEquiv K (MarkedSSet.sharpDiagram iOp) Xnat
      (opFunctor.map (cocartesianSectionsToPretower C) ≫
        cocartesianSectionsPullbackOpToFlatMapOver (proj C) pretowerInclusion.{v} hpOp)).1.hom =
    (MarkedSSet.flatMapOverEquiv K (MarkedSSet.sharpDiagram (iOp ≫ 𝟙 _)) Xnat
      (cocartesianSectionsOpToFlatMapOver (proj C) hpOp ≫
        MarkedSSet.flatMapOverPrecomp (MarkedSSet.sharpDiagramRestriction iOp (𝟙 _)) Xnat)).1.hom
  rw [hL, hR]
  dsimp only [cocartesianSectionsPullbackOpToFlatMapOver, cocartesianSectionsOpToFlatMapOver]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  dsimp only
  have hNatL : (opFunctor.map (cocartesianSectionsToPretower C) ▷ PretowerIndex.{v}.op) ≫
      (opSwapProdIso K' PretowerIndex.{v}).inv =
      (opSwapProdIso K PretowerIndex.{v}).inv ≫
        opFunctor.map (PretowerIndex.{v} ◁
          opFunctor.map (opFunctor.map (cocartesianSectionsToPretower C))) := by
    apply (cancel_mono (opSwapProdIso K' PretowerIndex.{v}).hom).1
    have h := opSwapProdIso_naturality (opFunctor.map (cocartesianSectionsToPretower C))
      (𝟙 PretowerIndex.{v})
    simp only [id_tensorHom] at h
    rw [CategoryTheory.Functor.map_id, tensorHom_id] at h
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h, Iso.inv_hom_id_assoc]
  have hNatR : (K ◁ iOp) ≫ (opSwapProdIso K Index.{v}).inv =
      (opSwapProdIso K PretowerIndex.{v}).inv ≫ opFunctor.map (pretowerInclusion.{v} ▷ K.op) := by
    apply (cancel_mono (opSwapProdIso K Index.{v}).hom).1
    have h := opSwapProdIso_naturality (𝟙 K) pretowerInclusion.{v}
    simp only [id_tensorHom] at h
    rw [CategoryTheory.Functor.map_id, tensorHom_id] at h
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h, Iso.inv_hom_id_assoc]
  change (opFunctor.map (cocartesianSectionsToPretower C) ▷ PretowerIndex.{v}.op) ≫
      ((opSwapProdIso K' PretowerIndex.{v}).inv ≫ _) =
    (K ◁ iOp) ≫ ((opSwapProdIso K Index.{v}).inv ≫ _)
  rw [← Category.assoc, hNatL, Category.assoc, ← Functor.map_comp,
    ← Category.assoc (K ◁ iOp), hNatR, Category.assoc, ← Functor.map_comp]
  congr 1
  apply congrArg opFunctor.map
  have hNatSec : opFunctor.map (opFunctor.map (cocartesianSectionsToPretower C)) ≫
      (SSet.opFunctorCompOpFunctorIso.app (cocartesianSections (pretowerProj C) : SSet.{v})).hom =
      (SSet.opFunctorCompOpFunctorIso.app (cocartesianSections (proj C) : SSet.{v})).hom ≫
        cocartesianSectionsToPretower C :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality (cocartesianSectionsToPretower C)
  rw [← Category.assoc, ← sectionSpaceHomEquiv_comp_parameter, ← Category.assoc,
    hNatSec, Category.assoc, sectionSpaceHomEquiv_comp_parameter, Category.assoc]
  have hFst : (sectionSpaceHomEquiv (pretowerProj C) (𝟙 PretowerIndex.{v})
        (cocartesianSections (proj C) : SSet.{v})
        (cocartesianSectionsToPretower C ≫ (cocartesianSections (pretowerProj C)).ι)).val ≫
      pullback.fst (proj C) pretowerInclusion.{v} =
      (pretowerInclusion.{v} ▷ (cocartesianSections (proj C) : SSet.{v})) ≫
        (sectionSpaceHomEquiv (proj C) (𝟙 Index.{v}) (cocartesianSections (proj C) : SSet.{v})
          (cocartesianSections (proj C)).ι).val := by
    unfold cocartesianSectionsToPretower
    rw [Subcomplex.lift_ι, Equiv.apply_symm_apply]
    exact pullback.lift_fst _ _ _
  dsimp only [Functor.id_obj]
  have hPar : (sectionSpaceHomEquiv (proj C) (𝟙 Index.{v})
      (cocartesianSections (proj C) : SSet.{v}).op.op
      ((SSet.opFunctorCompOpFunctorIso.app (cocartesianSections (proj C) : SSet.{v})).hom ≫
        (cocartesianSections (proj C)).ι)).val =
      (Index.{v} ◁ (SSet.opFunctorCompOpFunctorIso.app (cocartesianSections (proj C) : SSet.{v})).hom) ≫
        (sectionSpaceHomEquiv (proj C) (𝟙 Index.{v}) (cocartesianSections (proj C) : SSet.{v})
          (cocartesianSections (proj C)).ι).val :=
    sectionSpaceHomEquiv_comp_parameter (proj C) (𝟙 Index.{v}) (cocartesianSections (proj C)).ι
      (SSet.opFunctorCompOpFunctorIso.app (cocartesianSections (proj C) : SSet.{v})).hom
  rw [hFst, hPar, ← Category.assoc, ← Category.assoc]
  congr 1

/-! ### Section 4: Main homotopy-limit convergence theorem via HTT Proposition 3.3.3.1 -/

/-- The base isomorphism identifying `simplicialRightCone N(ℤ_{≥ 0})` (in `SSet.{v + 1}`) with
`(N(ℤ_{≥ 0}^∞)^op)^op↑`. -/
private def rightConeToOpTowerIso :
    simplicialRightCone PretowerNerve.{v + 1} ≅
      (SSet.uliftFunctor.{v + 1, v}).obj Index.{v}.op :=
  EndpointChain.topFlagRightConeChart (ULift.{v + 1} ℕ) ≪≫
    (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{v + 1}).symm ≪≫
    opFunctor.mapIso uliftTowerIndexIso.{v}.symm

/-- The corresponding isomorphism on the pretower base `N(ℤ_{≥ 0}) ≅ (N(ℤ_{≥ 0})^op)^op↑`. -/
private def pretowerNerveToOpPretowerIso :
    PretowerNerve.{v + 1} ≅
      (SSet.uliftFunctor.{v + 1, v}).obj PretowerIndex.{v}.op :=
  (SSet.opFunctorCompOpFunctorIso.app PretowerNerve.{v + 1}).symm ≪≫
    opFunctor.mapIso uliftPretowerIndexIso.{v}.symm

set_option backward.isDefEq.respectTransparency false in
private theorem rightConeToOpTowerIso_diagram :
    simplicialRightConeDiagram.app PretowerNerve.{v + 1} ≫ rightConeToOpTowerIso.{v}.hom =
      pretowerNerveToOpPretowerIso.{v}.hom ≫
        (SSet.uliftFunctor.{v + 1, v}).map (opFunctor.map pretowerInclusion.{v}) := by
  dsimp only [rightConeToOpTowerIso, pretowerNerveToOpPretowerIso]
  change simplicialRightConeDiagram.app PretowerNerve.{v + 1} ≫
      (EndpointChain.topFlagRightConeChart (ULift.{v + 1} ℕ)).hom ≫
      (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{v + 1}).inv ≫
      opFunctor.map uliftTowerIndexIso.{v}.inv =
    ((SSet.opFunctorCompOpFunctorIso.app PretowerNerve.{v + 1}).inv ≫
      opFunctor.map uliftPretowerIndexIso.{v}.inv) ≫
      opFunctor.map ((SSet.uliftFunctor.{v + 1, v}).map pretowerInclusion.{v})
  rw [← Category.assoc, ← Category.assoc, EndpointChain.topFlagRightConeChart_base]
  have h1 : nerveMap ((show Monotone (fun x : ULift.{v + 1} ℕ ↦ (x : WithTop (ULift.{v + 1} ℕ)))
      from fun _ _ h ↦ WithTop.coe_le_coe.2 h).functor) = pretowerNerveInclusion.{v + 1} := rfl
  rw [h1]
  have hnat : pretowerNerveInclusion.{v + 1} ≫
      (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{v + 1}).inv =
      (SSet.opFunctorCompOpFunctorIso.app PretowerNerve.{v + 1}).inv ≫
        opFunctor.map pretowerInclusion.{v + 1} :=
    SSet.opFunctorCompOpFunctorIso.inv.naturality pretowerNerveInclusion.{v + 1}
  rw [hnat, Category.assoc, Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeCoconeDiagram_classifier_eq
    (χ : (SSet.uliftFunctor.{v + 1, v}).obj Index.{v} ⟶ catInfinity.{v}) :
    let pbar : simplicialRightCone PretowerNerve.{v + 1} ⟶ catInfinity.{v}.op :=
      rightConeToOpTowerIso.{v}.hom ≫ opFunctor.map (χ ≫ catInfinityOpposite)
    oppositeCoconeDiagram pbar ≫ (SSet.opFunctorCompOpFunctorIso.app catInfinity.{v}).hom =
      towerCone (towerOfClassifier χ) ≫ catInfinityOpposite := by
  intro pbar
  have hRight : rightConeToOpTowerIso.{v}.hom =
      (EndpointChain.topFlagRightConeChart (ULift.{v + 1} ℕ)).hom ≫
        (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{v + 1}).inv ≫
        opFunctor.map uliftTowerIndexIso.{v}.inv := rfl
  have hLeft : towerCone (towerOfClassifier χ) =
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso
          PretowerNerve.{v + 1} ⦋0⦌).inv ≫
        opFunctor.map (EndpointChain.topFlagRightConeChart (ULift.{v + 1} ℕ)).hom ≫
        uliftTowerIndexIso.{v}.inv ≫ χ := by
    change ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso
          PretowerNerve.{v + 1} ⦋0⦌).inv ≫
        opFunctor.map (EndpointChain.topFlagRightConeChart (ULift.{v + 1} ℕ)).hom) ≫
      uliftTowerIndexIso.{v}.inv ≫ χ = _
    rw [Category.assoc]
  rw [hLeft]
  dsimp only [pbar, oppositeCoconeDiagram]
  rw [hRight]
  simp only [Functor.map_comp, Category.assoc]
  congr 2

private def pullbackBaseIsoOver {S T : SSet.{v + 1}} (e : S ≅ T)
    (b : T ⟶ ambientOppositeCatInfinity.{v})
    (b' : S ⟶ ambientOppositeCatInfinity.{v}) (hb : e.hom ≫ b = b') :
    (Over.map (MarkedSSet.sharp.map e.inv)).obj
        ((Over.pullback (MarkedSSet.sharp.map b)).obj ambientMarkedUniversalProjection.{v}) ≅
      (Over.pullback (MarkedSSet.sharp.map b')).obj ambientMarkedUniversalProjection.{v} := by
  let q := ambientMarkedUniversalProjection.{v}.hom
  let pb1 := IsPullback.of_hasPullback q (MarkedSSet.sharp.map b)
  have h1 : IsPullback (pullback.fst q (MarkedSSet.sharp.map b))
      (pullback.snd q (MarkedSSet.sharp.map b) ≫ MarkedSSet.sharp.map e.inv)
      q (MarkedSSet.sharp.map b') := by
    refine pb1.of_iso (Iso.refl _) (Iso.refl _) (MarkedSSet.sharp.mapIso e.symm) (Iso.refl _)
      (by simp) (by simp) (by simp) ?_
    change MarkedSSet.sharp.map b ≫ 𝟙 _ =
      MarkedSSet.sharp.map e.inv ≫ MarkedSSet.sharp.map b'
    rw [Category.comp_id, ← Functor.map_comp, ← hb, Iso.inv_hom_id_assoc]
  exact Over.isoMk (h1.isoPullback) (h1.isoPullback_hom_snd)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark 5.5.6.24 (homotopy-limit convergence reformulation, via Proposition 3.3.3.1)**:
for any ∞-category `C` and any functor `χ` classifying the truncation tower coCartesian fibration
`proj C : E ⟶ N(ℤ_{≥ 0}^∞)^op`, Postnikov towers in `C` are convergent if and only if the
classified tower `towerOfClassifier χ : N(ℤ_{≥ 0}^∞)^op ⟶ Cat∞` is a limit tower in `Cat∞`
(i.e. exhibits `C` as the homotopy limit of `⋯ → τ≤2 C → τ≤1 C → τ≤0 C`). -/
theorem hasConvergentPostnikovTowers_iff_isLimitTower_of_classifiesCocartesianFibration
    {C : SSet.{v}} [C.Quasicategory]
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj Index.{v} ⟶ catInfinity.{v}}
    (hχ : ClassifiesCocartesianFibration (proj C) χ) :
    PostnikovTowers.HasConvergentPostnikovTowers C ↔
      IsLimitTower (towerOfClassifier χ) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let pOp : (total C).op ⟶ Index.{v}.op := opFunctor.map (proj C)
  have hp : IsCocartesianFibration (proj C) := hχ.1
  have hpOp : IsCartesianFibration pOp := hp
  have hpOpL : IsCartesianFibration (L.map pOp) := isCartesianFibration_uliftFunctor_map hpOp
  let eBase := rightConeToOpTowerIso.{v}
  let ePre := pretowerNerveToOpPretowerIso.{v}
  let pBase : L.obj (total C).op ⟶ simplicialRightCone PretowerNerve.{v + 1} :=
    L.map pOp ≫ eBase.inv
  have hpBase : IsCartesianFibration pBase :=
    isCartesianFibration_comp hpOpL (isCartesianFibration_of_isIso eBase.inv)
  let Z : MarkedSSetOver (simplicialRightCone PretowerNerve.{v + 1}) :=
    MarkedSSetOver.mk (MarkedSSet.natural pBase hpBase) pBase
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := MarkedSSet.rlp_markedAnodyne_naturalHom hpBase
  let pbar : simplicialRightCone PretowerNerve.{v + 1} ⟶ catInfinity.{v}.op :=
    eBase.hom ≫ opFunctor.map (χ ≫ catInfinityOpposite)
  -- Step 1: Z is classified by pbar in the sense of CartesianFibrationClassifiedBy.
  have hClass : CartesianFibrationClassifiedBy Z pbar := by
    obtain ⟨-, hpL', e1, he1⟩ :=
      BicartesianDualClassification.classifiesCartesianFibration_iff_isCartesianClassifiedBy.1 hχ.2
    have hZeq : (Over.map (MarkedSSet.sharp.map eBase.inv)).obj
        (MarkedSSetOver.mk (MarkedSSet.natural (L.map pOp) hpL') (L.map pOp)) = Z :=
      MarkedSSet.map_baseIso_natural eBase.symm hpL' hpBase rfl
    let e2 := (Over.map (MarkedSSet.sharp.map eBase.inv)).map e1
    have he2 : MarkedSSet.IsCartesianEquivalence e2 :=
      (MarkedSSet.isCartesianEquivalence_map_baseIso_iff eBase.symm e1).2 he1
    let isoPb := pullbackBaseIsoOver eBase (oppositeClassifier χ)
      (pbar ≫ catInfinity.oppositeIso.hom) (by
        dsimp only [pbar, oppositeClassifier]
        rw [Category.assoc])
    let f : Z ⟶ cartesianClassifierPullback pbar :=
      eqToHom hZeq.symm ≫ e2 ≫ isoPb.hom
    have hf : MarkedSSet.IsCartesianEquivalence f := by
      let W := MarkedSSet.cartesianEquivalences (simplicialRightCone PretowerNerve.{v + 1})
      exact W.comp_mem _ _ (MarkedSSet.isCartesianEquivalence_of_isIso (eqToHom hZeq.symm))
        (W.comp_mem _ _ he2 (MarkedSSet.isCartesianEquivalence_of_isIso isoPb.hom))
    exact cartesianFibrationClassifiedBy_of_isCartesianEquivalence f hf
  -- Step 2: Apply HTT Proposition 3.3.3.1 to (pbar, Z).
  have h3331 := isLimitDiagram_opposite_iff_cartesianSectionPullbackRestriction pbar Z hZ hClass
  -- Step 3: Identify LHS of 3.3.3.1 with IsLimitTower (towerOfClassifier χ).
  have hLHS : IsLimitDiagram (oppositeCoconeDiagram pbar) ↔ IsLimitTower (towerOfClassifier χ) := by
    let : catInfinity.{v}.op.Quasicategory := quasicategory_op
    let : catInfinity.{v}.op.op.Quasicategory := quasicategory_op
    have h1 : IsLimitDiagram (oppositeCoconeDiagram pbar) ↔
        IsLimitDiagram (oppositeCoconeDiagram pbar ≫
          (SSet.opFunctorCompOpFunctorIso.app catInfinity.{v}).hom) :=
      (isLimitDiagram_comp_iff_of_categoricalEquivalences
        (C := catInfinity.{v}.op.op) (D := catInfinity.{v})
        (categoricalEquivalences.of_isIso (SSet.opFunctorCompOpFunctorIso.app catInfinity.{v}).hom)
        (oppositeCoconeDiagram pbar)).symm
    have h2 : IsLimitDiagram (towerCone (towerOfClassifier χ) ≫ catInfinityOpposite) ↔
        IsLimitTower (towerOfClassifier χ) :=
      isLimitDiagram_comp_iff_of_categoricalEquivalences
        (C := catInfinity.{v}) (D := catInfinity.{v})
        catInfinityOpposite_equivalence.{v}
        (towerCone (towerOfClassifier χ))
    rw [h1, oppositeCoconeDiagram_classifier_eq χ, h2]
  -- Step 4: Identify RHS of 3.3.3.1 with HasConvergentPostnikovTowers C.
  have hRHS : categoricalEquivalences
      (MarkedSSet.markedSectionRestriction
        (simplicialRightConeDiagram.app PretowerNerve.{v + 1}) Z).hom ↔
      PostnikovTowers.HasConvergentPostnikovTowers C := by
    rw [MarkedSSet.categoricalEquivalences_markedSectionRestriction_iff]
    let iOp := opFunctor.map pretowerInclusion.{v}
    let iCone := simplicialRightConeDiagram.app PretowerNerve.{v + 1}
    let Z0 := MarkedSSetOver.mk (MarkedSSet.natural (L.map pOp) hpOpL) (L.map pOp)
    -- Step 4a: Base change along eBase.symm from Z to Z0.
    have hBase : categoricalEquivalences
        (MarkedSSet.flatMapOverPrecomp (MarkedSSet.sharpDiagramRestriction iCone (𝟙 _)) Z) ↔
        categoricalEquivalences
          (MarkedSSet.flatMapOverPrecomp (MarkedSSet.sharpDiagramRestriction iCone eBase.hom) Z0) := by
      have hZ0 : (Over.map (MarkedSSet.sharp.map eBase.symm.hom)).obj Z0 = Z :=
        MarkedSSet.map_baseIso_natural eBase.symm hpOpL hpBase rfl
      let Z' := (Over.map (MarkedSSet.sharp.map eBase.symm.hom)).obj Z0
      let f0 : MarkedSSet.sharpDiagram (iCone ≫ eBase.hom) ⟶ MarkedSSet.sharpDiagram eBase.hom :=
        MarkedSSet.sharpDiagramRestriction iCone eBase.hom
      let eDom : (Over.map (MarkedSSet.sharp.map eBase.symm.hom)).obj
          (MarkedSSet.sharpDiagram (iCone ≫ eBase.hom)) ≅
          MarkedSSet.sharpDiagram (iCone ≫ 𝟙 _) :=
        Over.isoMk (Iso.refl _) (by
          change 𝟙 _ ≫ MarkedSSet.sharp.map (iCone ≫ 𝟙 _) =
            MarkedSSet.sharp.map (iCone ≫ eBase.hom) ≫ MarkedSSet.sharp.map eBase.inv
          rw [Category.id_comp, Category.comp_id, ← Functor.map_comp, Category.assoc,
            Iso.hom_inv_id, Category.comp_id])
      let eCod : (Over.map (MarkedSSet.sharp.map eBase.symm.hom)).obj
          (MarkedSSet.sharpDiagram eBase.hom) ≅
          MarkedSSet.sharpDiagram (𝟙 _) :=
        Over.isoMk (Iso.refl _) (by
          change 𝟙 _ ≫ MarkedSSet.sharp.map (𝟙 _) =
            MarkedSSet.sharp.map eBase.hom ≫ MarkedSSet.sharp.map eBase.inv
          rw [Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id])
      have hMapEq : (Over.map (MarkedSSet.sharp.map eBase.symm.hom)).map f0 =
          eDom.hom ≫ MarkedSSet.sharpDiagramRestriction iCone (𝟙 _) ≫ eCod.inv := by
        apply Over.OverMorphism.ext
        change MarkedSSet.sharp.map iCone = 𝟙 _ ≫ MarkedSSet.sharp.map iCone ≫ 𝟙 _
        simp
      have hSq := MarkedSSet.flatMapOverBaseIso_naturality eBase.symm f0 Z0
      have hIff1 : categoricalEquivalences
          (MarkedSSet.flatMapOverPrecomp ((Over.map (MarkedSSet.sharp.map eBase.symm.hom)).map f0) Z') ↔
          categoricalEquivalences (MarkedSSet.flatMapOverPrecomp f0 Z0) := by
        constructor
        · intro h
          have h' : categoricalEquivalences
              ((MarkedSSet.flatMapOverBaseIso eBase.symm _ Z0).hom ≫
                MarkedSSet.flatMapOverPrecomp ((Over.map (MarkedSSet.sharp.map eBase.symm.hom)).map f0) Z') :=
            categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) h
          rw [hSq] at h'
          exact categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences.of_isIso _) h'
        · intro h
          have h' : categoricalEquivalences
              (MarkedSSet.flatMapOverPrecomp f0 Z0 ≫
                (MarkedSSet.flatMapOverBaseIso eBase.symm _ Z0).hom) :=
            categoricalEquivalences.comp_mem _ _ h (categoricalEquivalences.of_isIso _)
          rw [← hSq] at h'
          exact categoricalEquivalences.of_precomp _ _ (categoricalEquivalences.of_isIso _) h'
      have hIff1' : categoricalEquivalences
          (MarkedSSet.flatMapOverPrecomp ((Over.map (MarkedSSet.sharp.map eBase.symm.hom)).map f0) Z) ↔
          categoricalEquivalences (MarkedSSet.flatMapOverPrecomp f0 Z0) :=
        hZ0 ▸ hIff1
      have hIff2 : categoricalEquivalences
          (MarkedSSet.flatMapOverPrecomp ((Over.map (MarkedSSet.sharp.map eBase.symm.hom)).map f0) Z) ↔
          categoricalEquivalences
            (MarkedSSet.flatMapOverPrecomp (MarkedSSet.sharpDiagramRestriction iCone (𝟙 _)) Z) := by
        have hc {A B D : MarkedSSetOver (simplicialRightCone PretowerNerve.{v + 1})}
            (u : A ⟶ B) (w : B ⟶ D) :
            MarkedSSet.flatMapOverPrecomp (u ≫ w) Z =
              MarkedSSet.flatMapOverPrecomp w Z ≫ MarkedSSet.flatMapOverPrecomp u Z :=
          congrArg MarkedSSet.Hom.hom (MarkedSSet.markedMapOverPrecomp_comp u w Z)
        have hIso {A B : MarkedSSetOver (simplicialRightCone PretowerNerve.{v + 1})}
            (e : A ≅ B) : IsIso (MarkedSSet.flatMapOverPrecomp e.hom Z) :=
          ⟨⟨MarkedSSet.flatMapOverPrecomp e.inv Z,
            by rw [← hc, e.inv_hom_id]; exact congrArg MarkedSSet.Hom.hom (MarkedSSet.markedMapOverPrecomp_id B Z),
            by rw [← hc, e.hom_inv_id]; exact congrArg MarkedSSet.Hom.hom (MarkedSSet.markedMapOverPrecomp_id A Z)⟩⟩
        have : IsIso (MarkedSSet.flatMapOverPrecomp eDom.hom Z) := hIso eDom
        have : IsIso (MarkedSSet.flatMapOverPrecomp eCod.inv Z) := hIso eCod.symm
        rw [hMapEq, hc, hc, Category.assoc]
        refine (categoricalEquivalences.cancel_left_of_respectsIso
          (MarkedSSet.flatMapOverPrecomp eCod.inv Z) _).trans ?_
        exact categoricalEquivalences.cancel_right_of_respectsIso _
          (MarkedSSet.flatMapOverPrecomp eDom.hom Z)
      exact hIff2.symm.trans hIff1'
    -- Step 4b: Descend universe lift via MarkedSSet.uliftFlatSectionRestrictionIso.
    have hUlift : categoricalEquivalences
        (MarkedSSet.flatMapOverPrecomp (MarkedSSet.sharpDiagramRestriction iCone eBase.hom) Z0) ↔
        categoricalEquivalences (MarkedSSet.flatMapOverPrecomp
          (MarkedSSet.sharpDiagramRestriction iOp (𝟙 _))
          (MarkedSSetOver.mk (MarkedSSet.natural pOp hpOp) pOp)) := by
      have hi : L.map iOp ≫ eBase.inv = ePre.inv ≫ iCone := by
        rw [Iso.comp_inv_eq, Category.assoc, rightConeToOpTowerIso_diagram, Iso.inv_hom_id_assoc]
      let arrIso := MarkedSSet.uliftFlatSectionRestrictionIso.{v, v + 1} pOp hpOp (𝟙 Index.{v}.op)
        ePre.symm eBase.symm eBase.hom (by simp) iOp iCone hi
      have hArr := (categoricalEquivalences.arrow_mk_iso_iff arrIso).symm
      exact hArr.trans (categoricalEquivalences_uliftFunctor_map_iff _)
    -- Step 4c: Match with opFunctor.map (cocartesianSectionsToPretower C) and drop op.
    have hOp : categoricalEquivalences (MarkedSSet.flatMapOverPrecomp
          (MarkedSSet.sharpDiagramRestriction iOp (𝟙 _))
          (MarkedSSetOver.mk (MarkedSSet.natural pOp hpOp) pOp)) ↔
        categoricalEquivalences (cocartesianSectionsToPretower C) := by
      have hsq := cocartesianSectionsToPretower_op_comm_flatMapOver (C := C) hpOp
      let arrIso : Arrow.mk (opFunctor.map (cocartesianSectionsToPretower C)) ≅
          Arrow.mk (MarkedSSet.flatMapOverPrecomp
            (MarkedSSet.sharpDiagramRestriction iOp (𝟙 _))
            (MarkedSSetOver.mk (MarkedSSet.natural pOp hpOp) pOp)) :=
        Arrow.isoMk (cocartesianSectionsOpIsoFlatMapOver (proj C) hpOp)
          (cocartesianSectionsPullbackOpIsoFlatMapOver (proj C) pretowerInclusion.{v} hpOp)
          hsq.symm
      exact (categoricalEquivalences.arrow_mk_iso_iff arrIso).symm.trans
        (categoricalEquivalences_op_iff (cocartesianSectionsToPretower C))
    exact hBase.trans (hUlift.trans (hOp.trans
      (hasConvergentPostnikovTowers_iff_categoricalEquivalences_cocartesianSectionsToPretower C).symm))
  exact hRHS.symm.trans (h3331.symm.trans hLHS)

/-- Equivalent cone-level formulation of
`hasConvergentPostnikovTowers_iff_isLimitTower_of_classifiesCocartesianFibration`:
Postnikov towers in `C` converge if and only if `towerCone (towerOfClassifier χ)` is a limit
diagram in `catInfinity.{v}`. -/
theorem hasConvergentPostnikovTowers_iff_isLimitDiagram_of_classifiesCocartesianFibration
    {C : SSet.{v}} [C.Quasicategory]
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj Index.{v} ⟶ catInfinity.{v}}
    (hχ : ClassifiesCocartesianFibration (proj C) χ) :
    PostnikovTowers.HasConvergentPostnikovTowers C ↔
      IsLimitDiagram (towerCone (towerOfClassifier χ)) :=
  hasConvergentPostnikovTowers_iff_isLimitTower_of_classifiesCocartesianFibration hχ

/-- **HTT Remark 5.5.6.24 (general reflective-truncation form)**: whenever every truncation
subcategory `τ≤n C ⊆ C` (`n : ℕ`) is reflective, `proj C` admits a classifying functor
`χ : (N(ℤ_{≥ 0}^∞)^op)↑ ⟶ Cat∞` (unique up to homotopy), and Postnikov towers in `C` converge if
and only if `towerOfClassifier χ` is a limit tower in `Cat∞`. -/
theorem exists_truncationTowerClassifier_of_reflectiveTruncations
    {C : SSet.{v}} [C.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) C)) :
    ∃ χ : (SSet.uliftFunctor.{v + 1, v}).obj Index.{v} ⟶ catInfinity.{v},
      ClassifiesCocartesianFibration (proj C) χ ∧
        (PostnikovTowers.HasConvergentPostnikovTowers C ↔
          IsLimitTower (towerOfClassifier χ)) := by
  obtain ⟨χ, hχ⟩ := exists_classifiesCocartesianFibration (isCocartesianFibration_proj hTrunc)
  exact ⟨χ, hχ, hasConvergentPostnikovTowers_iff_isLimitTower_of_classifiesCocartesianFibration hχ⟩

/-- **HTT Remark 5.5.6.24 (unconditional presentable ∞-category form)**: for every presentable
∞-category `C`, the truncation tower coCartesian fibration `proj C : E ⟶ N(ℤ_{≥ 0}^∞)^op` admits
a classifying functor `χ : (N(ℤ_{≥ 0}^∞)^op)↑ ⟶ Cat∞`, and Postnikov towers in `C` converge if
and only if `towerOfClassifier χ` exhibits `C` as the homotopy limit in `Cat∞` of the sequence
`⋯ → τ≤2 C → τ≤1 C → τ≤0 C`. -/
theorem exists_truncationTowerClassifier_of_isPresentableQuasicategory
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    ∃ χ : (SSet.uliftFunctor.{max (u + 1) w + 1, max (u + 1) w}).obj Index.{max (u + 1) w} ⟶
        catInfinity.{max (u + 1) w},
      ClassifiesCocartesianFibration (proj C) χ ∧
        (PostnikovTowers.HasConvergentPostnikovTowers C ↔
          IsLimitTower (towerOfClassifier χ)) := by
  obtain ⟨χ, hχ⟩ := exists_classifiesCocartesianFibration
    (isCocartesianFibration_proj_of_isPresentableQuasicategory hC)
  exact ⟨χ, hχ, hasConvergentPostnikovTowers_iff_isLimitTower_of_classifiesCocartesianFibration hχ⟩

/-- **HTT Remark 5.5.6.24 (∞-topos specialization)**: for every ∞-topos `C`, `proj C` admits a
classifying functor `χ`, and Postnikov towers in `C` converge if and only if
`towerOfClassifier χ` is a limit tower in `Cat∞`. -/
theorem exists_truncationTowerClassifier_of_isInfinityTopos
    {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsInfinityTopos.{u, u + 1} C) :
    ∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj Index.{u + 1} ⟶ catInfinity.{u + 1},
      ClassifiesCocartesianFibration (proj C) χ ∧
        (PostnikovTowers.HasConvergentPostnikovTowers C ↔
          IsLimitTower (towerOfClassifier χ)) := by
  obtain ⟨χ, hχ⟩ := exists_classifiesCocartesianFibration
    (isCocartesianFibration_proj_of_isInfinityTopos hC)
  exact ⟨χ, hχ, hasConvergentPostnikovTowers_iff_isLimitTower_of_classifiesCocartesianFibration hχ⟩

end

end HigherToposTheory.TruncationTowerFibration
