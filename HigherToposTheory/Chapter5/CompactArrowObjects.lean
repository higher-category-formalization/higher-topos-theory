module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import LeanFormalizations.Quasicategories.CylinderMappingFiber

import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter3.LeftFibrationCotensor
import HigherToposTheory.Chapter3.RelativeNerveQuillen
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.StrictFilteredRightCones
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter5.FilteredHomotopyPullbackColimits
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.SimplicialJoinDegreewise
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import all HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all HigherToposTheory.Chapter5.CompactLeftFibrationBaseChange
import all LeanFormalizations.Quasicategories.BasedKanMappingLoops
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Compact objects in arrow quasicategories

[HTT Lemma 5.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=415),
April 2017, printed pp. 397–398.

If `C` admits small `κ`-filtered colimits and `f : C₀ → C₁` is a morphism in `C`
whose source and target are `κ`-compact, then `f` is a `κ`-compact object of
`Fun(Δ¹, C)`.

Following Lurie's proof, we express the undercategory `Fun(Δ¹, C)_{f/}` as a
strict pullback over `Fun(Δ¹, C)` of three `κ`-compact left fibrations with a
left-fibration leg, and show that `κ`-compact left fibrations are closed under
covariant homotopy pullbacks (and in particular strict pullbacks along a left
fibration) via cofinal reduction to a filtered poset and the relative-nerve
comparison with `FilteredHomotopyPullbackColimits`.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Cardinal CategoryTheory.Join CategoryTheory.Prod Simplicial
  SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Filtered colimits and endpoint evaluations in functor quasicategories -/

/-- If `C` admits small `κ`-filtered colimits, then so does `Fun(S, C)` for any
simplicial set `S` in the same universe, computed pointwise by vertex evaluation. -/
theorem hasSmallKappaFilteredColimits_functorSimplicialSet (S : SSet.{u}) {C : SSet.{u}}
    {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    HasSmallKappaFilteredColimits.{u, v, w} (functorSimplicialSet S C) κ where
  quasicategory := by
    let : C.Quasicategory := hC.quasicategory
    exact functorSimplicialSet_quasicategory S C
  isRegular := hC.isRegular
  exists_colimit {K} _ hK p := by
    let : C.Quasicategory := hC.quasicategory
    exact exists_colimitDiagram_functorSimplicialSet p
      (fun s ↦ hC.exists_colimit hK (p ≫ evalAtVertex s C))

/-- Evaluation at any vertex `s` of `S` is `κ`-continuous whenever `C` admits
small `κ`-filtered colimits. -/
theorem isSmallKappaContinuous_evalAtVertex {S C : SSet.{u}} (s : S _⦋0⦌)
    {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    IsSmallKappaContinuous.{u, v, w} (evalAtVertex s C : functorSimplicialSet S C ⟶ C) κ where
  domain := hasSmallKappaFilteredColimits_functorSimplicialSet S hC
  codomain := hC.quasicategory
  preserves_colimit {K} _ hK c hc := by
    let : C.Quasicategory := hC.quasicategory
    exact (isColimitDiagram_functorSimplicialSet_iff c
      (fun t ↦ hC.exists_colimit hK
        ((simplicialRightConeDiagram.app K ≫ c) ≫ evalAtVertex t C))).1 hc s

/-- The endpoint map `arrowEndpoint C i` agrees with `evalAtVertex` at the
corresponding vertex of `Δ[1]`. -/
theorem arrowEndpoint_eq_evalAtVertex (C : SSet.{u}) (i : Fin 2) :
    arrowEndpoint C i =
      evalAtVertex (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) C :=
  rfl

/-- Both endpoint evaluations `Fun(Δ¹, C) ⟶ C` are `κ`-continuous whenever `C`
admits small `κ`-filtered colimits. -/
theorem isSmallKappaContinuous_arrowEndpoint (C : SSet.{u}) (i : Fin 2)
    {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    IsSmallKappaContinuous.{u, v, w} (arrowEndpoint C i) κ := by
  rw [arrowEndpoint_eq_evalAtVertex]
  exact isSmallKappaContinuous_evalAtVertex _ hC

/-! ### Homotopy pullback stability of `κ`-compact left fibrations -/

section PullbackStability

private abbrev restrictionGeometric {S T : SSet.{u}} (i : T ⟶ S) (P : Over S) : Prop :=
  simplicialGeometricWeakEquivalences ((Over.mapPullbackAdj i).counit.app P).left

private theorem isCardinalFiltered_aleph0_of_poset {J : Type u} [PartialOrder J]
    (h : ∀ U : Set J, HasCardinalLT U Cardinal.aleph0.{u} → ∃ b : J, ∀ a ∈ U, a ≤ b) :
    letI : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
    IsCardinalFiltered J Cardinal.aleph0.{u} := by
  let : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  refine ⟨fun {K} _ F hF ↦ ?_⟩
  have hs := (hasCardinalLT_of_hasCardinalLT_arrow hF).of_surjective
    (Set.rangeFactorization F.obj) Set.rangeFactorization_surjective
  obtain ⟨b, hb⟩ := h (Set.range F.obj) hs
  exact ⟨Cocone.mk b
    { app := fun j ↦ homOfLE (hb _ ⟨j, rfl⟩)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩

/-- The strict isomorphism between `WithTerminal J` and `OrdinaryRightCone J`
as categories, matching the inclusions and apices. -/
private def withTerminalToOrdinaryRightCone (J : Type u) [SmallCategory J] :
    WithTerminal J ⥤ OrdinaryRightCone J :=
  WithTerminal.liftToTerminal (OrdinaryRightCone.incl J) (OrdinaryRightCone.apexIsTerminal J)

set_option backward.isDefEq.respectTransparency false in
private def ordinaryRightConeToWithTerminal (J : Type u) [SmallCategory J] :
    OrdinaryRightCone J ⥤ WithTerminal J where
  obj x := match x with
    | .left j => WithTerminal.of j
    | .right _ => WithTerminal.star
  map {X Y} :=
    match X, Y with
    | .left _, .left _ => fun f ↦
      WithTerminal.incl.map ((Join.inclLeftFullyFaithful J (ULift.{u} (Fin 1))).preimage f)
    | .left a, .right _ => fun _ ↦ WithTerminal.homFrom a
    | .right _, .left _ => fun f ↦ PEmpty.elim f
    | .right _, .right _ => fun _ ↦ 𝟙 WithTerminal.star
  map_id X := by
    cases X with
    | left j =>
      change WithTerminal.incl.map ((Join.inclLeftFullyFaithful J (ULift.{u} (Fin 1))).preimage
        (𝟙 ((Join.inclLeft J (ULift.{u} (Fin 1))).obj j))) = 𝟙 (WithTerminal.incl.obj j)
      rw [Functor.FullyFaithful.preimage_id, WithTerminal.incl.map_id]
    | right _ => rfl
  map_comp {X Y Z} f g := by
    cases X <;> cases Y <;> cases Z
    · change WithTerminal.incl.map ((Join.inclLeftFullyFaithful J (ULift.{u} (Fin 1))).preimage
        (f ≫ g)) = _
      rw [Functor.FullyFaithful.preimage_comp, WithTerminal.incl.map_comp]
    · exact WithTerminal.starTerminal.hom_ext _ _
    · exact PEmpty.elim g
    · exact WithTerminal.starTerminal.hom_ext _ _
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact WithTerminal.starTerminal.hom_ext _ _

private theorem nerveMap_comp_eq {C D E : Type u} [SmallCategory C] [SmallCategory D]
    [SmallCategory E] (F : C ⥤ D) (G : D ⥤ E) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := by
  ext d : 2
  rfl

private theorem nerveMap_id_eq (C : Type u) [SmallCategory C] :
    nerveMap (𝟭 C) = 𝟙 (nerve C) := by
  ext d : 2
  rfl

set_option backward.isDefEq.respectTransparency false in
private def nerveWithTerminalIso (J : Type u) [SmallCategory J] :
    nerve (WithTerminal J) ≅ simplicialRightCone (nerve J) :=
  let iso : nerve (WithTerminal J) ≅ nerve (OrdinaryRightCone J) :=
    { hom := nerveMap (withTerminalToOrdinaryRightCone J)
      inv := nerveMap (ordinaryRightConeToWithTerminal J)
      hom_inv_id := by
        rw [nerveMap_comp_eq]
        have h : withTerminalToOrdinaryRightCone J ⋙ ordinaryRightConeToWithTerminal J =
            𝟭 (WithTerminal J) := by
          refine CategoryTheory.Functor.ext (fun X ↦ by cases X <;> rfl) (fun X Y f ↦ ?_)
          cases X <;> cases Y
          · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
            change WithTerminal.incl.map
              ((Join.inclLeftFullyFaithful J (ULift.{u} (Fin 1))).preimage
                ((Join.inclLeft J (ULift.{u} (Fin 1))).map (WithTerminal.down f))) = f
            rw [Functor.FullyFaithful.preimage_map]
            rfl
          · exact WithTerminal.starTerminal.hom_ext _ _
          · exact PEmpty.elim f
          · exact WithTerminal.starTerminal.hom_ext _ _
        exact (congrArg (fun F : WithTerminal J ⥤ WithTerminal J ↦ nerveMap F) h).trans
          (nerveMap_id_eq _)
      inv_hom_id := by
        rw [nerveMap_comp_eq]
        have h : ordinaryRightConeToWithTerminal J ⋙ withTerminalToOrdinaryRightCone J =
            𝟭 (OrdinaryRightCone J) := by
          refine CategoryTheory.Functor.ext (fun X ↦ by
            cases X with
            | left _ => rfl
            | right a => exact congrArg Join.right (Subsingleton.elim (ULift.up 0) a))
            (fun X Y f ↦ ?_)
          cases X <;> cases Y
          · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
            change (Join.inclLeft J (ULift.{u} (Fin 1))).map
              ((Join.inclLeftFullyFaithful J (ULift.{u} (Fin 1))).preimage f) = f
            exact (Join.inclLeftFullyFaithful J (ULift.{u} (Fin 1))).map_preimage f
          · exact (OrdinaryRightCone.apexIsTerminal J).hom_ext _ _
          · exact PEmpty.elim f
          · exact (OrdinaryRightCone.apexIsTerminal J).hom_ext _ _
        exact (congrArg (fun F : OrdinaryRightCone J ⥤ OrdinaryRightCone J ↦ nerveMap F) h).trans
          (nerveMap_id_eq _) }
  iso ≪≫ OrdinaryRightCone.nerveIso J

private theorem nerveWithTerminalIso_hom_base (J : Type u) [SmallCategory J] :
    nerveMap (WithTerminal.incl (C := J)) ≫ (nerveWithTerminalIso J).hom =
      simplicialRightConeDiagram.app (nerve J) := by
  dsimp only [nerveWithTerminalIso, Iso.trans_hom]
  rw [← Category.assoc, nerveMap_comp_eq]
  have h : WithTerminal.incl ⋙ withTerminalToOrdinaryRightCone J = OrdinaryRightCone.incl J :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl)
  rw [congrArg (fun F : J ⥤ OrdinaryRightCone J ↦ nerveMap F) h]
  exact OrdinaryRightCone.nerveIso_hom_base J

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionGeometric_overMapIso {B S T : SSet.{u}} (e : B ≅ S)
    (i : T ⟶ B) (P : Over S) :
    restrictionGeometric i ((Over.map e.inv).obj P) ↔ restrictionGeometric (i ≫ e.hom) P := by
  let hP : IsPullback (𝟙 P.left) (P.hom ≫ e.inv) P.hom e.hom :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  let h := (IsPullback.of_hasPullback (P.hom ≫ e.inv) i).paste_horiz hP
  have h' : IsPullback (pullback.fst (P.hom ≫ e.inv) i)
      (pullback.snd (P.hom ≫ e.inv) i) P.hom (i ≫ e.hom) := by
    simpa only [Category.comp_id] using h
  change simplicialGeometricWeakEquivalences (pullback.fst (P.hom ≫ e.inv) i) ↔
    simplicialGeometricWeakEquivalences (pullback.fst P.hom (i ≫ e.hom))
  rw [← h'.isoPullback_hom_fst, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

set_option backward.isDefEq.respectTransparency false in
private theorem compactLeftFibrationTestCone_reindex {J K S : SSet.{u}} (i : J ⟶ K)
    (P : Over S) (c : simplicialRightCone K ⟶ S) :
    compactLeftFibrationTestCone P (simplicialRightConeFunctor.map i ≫ c) =
      simplicialRightConeFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map i) ≫
        compactLeftFibrationTestCone P c := by
  let L := SSet.uliftFunctor.{u + 1, u}
  have h : L.map (simplicialRightConeFunctor.map i) ≫ (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).hom =
      (uliftJoinStdIso.{u, u + 1} J ⦋0⦌).hom ≫ simplicialRightConeFunctor.map (L.map i) := by
    change L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (i ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ _ =
      _ ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (L.map i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))
    simp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom]
    have hj := uliftJoinIso_naturality.{u, u + 1} i (𝟙 (Δ[0] : SSet.{u}))
    rw [← Category.assoc,
      show L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (i ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ (uliftJoinIso K Δ[0]).hom = _ from hj,
      Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    apply congrArg ((uliftJoinIso.{u, u + 1} J Δ[0]).hom ≫ ·)
    apply congrArg LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    change (L.map i ≫ 𝟙 _ ×ₘ L.map (𝟙 (Δ[0] : SSet.{u})) ≫ (uliftStdIso ⦋0⦌).hom) =
      (𝟙 _ ≫ L.map i ×ₘ (uliftStdIso ⦋0⦌).hom ≫ 𝟙 _)
    rw [Category.comp_id, Category.id_comp, Category.comp_id,
      show L.map (𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ from L.map_id _, Category.id_comp]
  let e := uliftJoinStdIso.{u, u + 1} J ⦋0⦌
  let e' := uliftJoinStdIso.{u, u + 1} K ⦋0⦌
  have hinv : e.inv ≫ L.map (simplicialRightConeFunctor.map i) =
      simplicialRightConeFunctor.map (L.map i) ≫ e'.inv := by
    apply (cancel_mono e'.hom).1
    rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [compactLeftFibrationTestCone, Functor.map_comp, Category.assoc]
  exact congrArg (· ≫ L.map c ≫ smallLeftFibrationDiagram P.hom) hinv

private theorem restrictionGeometric_reindex_iff {J K S : SSet.{u}}
    {i : J ⟶ K} (hi : IsCofinal i) (P : Over S) (hP : leftFibrations P.hom)
    (c : simplicialRightCone K ⟶ S) :
    restrictionGeometric (simplicialRightConeDiagram.app K) ((Over.pullback c).obj P) ↔
      restrictionGeometric (simplicialRightConeDiagram.app J)
        ((Over.pullback (simplicialRightConeFunctor.map i ≫ c)).obj P) := by
  have hi' : IsCofinal ((SSet.uliftFunctor.{u + 1, u}).map i) :=
    (isCofinal_cofinalLift_iff i).2 hi
  change simplicialGeometricWeakEquivalences
      (pullback.fst ((Over.pullback c).obj P).hom (simplicialRightConeDiagram.app K)) ↔
    simplicialGeometricWeakEquivalences
      (pullback.fst ((Over.pullback (simplicialRightConeFunctor.map i ≫ c)).obj P).hom
        (simplicialRightConeDiagram.app J))
  rw [← compactTestCone_iff_geometric P hP c,
    ← compactTestCone_iff_geometric P hP (simplicialRightConeFunctor.map i ≫ c),
    compactLeftFibrationTestCone_reindex]
  exact (hi'.isColimitDiagram_reindex_iff (compactLeftFibrationTestCone P c)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_restrict_relativeNerve_iff_withTerminal {J : Type u} [SmallCategory J]
    [CategoryTheory.IsFiltered J] (F : WithTerminal J ⥤ SSet.{u})
    (hF : ∀ j, (F.obj j).KanComplex) :
    restrictionGeometric (nerveMap (WithTerminal.incl (C := J))) (relativeNerveFunctor.obj F) ↔
      simplicialGeometricWeakEquivalences (withTerminalComparison F) := by
  let B := WithTerminal.incl (C := J)
  let c := withTerminalCocone F
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let e := (isPullback_relativeNerveReindex B F).isoPullback
  let i := pullback.fst (relativeNerveProjection F) (nerveMap B)
  let v := RelativeNerve.terminalEvaluation F WithTerminal.starTerminal
  have he : e.hom ≫ i = relativeNerveReindex B F :=
    (isPullback_relativeNerveReindex B F).isoPullback_hom_fst
  have hv : W v := simplicialGeometricWeakEquivalences_relativeNerve_terminalEvaluation F hF _
  have hcomp : relativeNerveReindex B F ≫ v = relativeNerveCoconeMap c.ι := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rcases d with ⟨⟨n⟩⟩
    change _ = (relativeNerveCoconeMap c.ι).app (op ⦋n⦌) x
    erw [relativeNerveCoconeMap_app]
    rfl
  have hcol := simplicialGeometricWeakEquivalences_relativeNerveCoconeMap_of_isColimit
    (colimit.isColimit (B ⋙ F))
  change W i ↔ W (withTerminalComparison F)
  calc
    W i ↔ W (e.hom ≫ i) := (W.cancel_left_of_respectsIso e.hom i).symm
    _ ↔ W ((e.hom ≫ i) ≫ v) := (W.postcomp_iff _ _ hv).symm
    _ ↔ W (relativeNerveCoconeMap (colimit.cocone (B ⋙ F)).ι ≫ withTerminalComparison F) := by
      rw [he, hcomp, withTerminalComparison, relativeNerveCoconeMap_colimit_desc]
    _ ↔ W (withTerminalComparison F) := W.precomp_iff _ _ hcol

/-- For any left fibration `X` over `N(WithTerminal J)` (with `J` filtered),
the geometric restriction test agrees with `withTerminalComparison` on
`RelativeNerve.leftAdjointFunctor.obj X`. -/
private theorem restrictionGeometric_iff_withTerminalComparison_leftAdjoint
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    (X : Over (nerve (WithTerminal J))) (hX : leftFibrations X.hom) :
    restrictionGeometric (nerveMap (WithTerminal.incl (C := J))) X ↔
      simplicialGeometricWeakEquivalences
        (withTerminalComparison (RelativeNerve.leftAdjointFunctor.obj X)) := by
  let L := RelativeNerve.leftAdjointFunctor (C := WithTerminal J)
  let K := filteredColimitKanReplacement.{u}
  let η := filteredColimitKanReplacementUnit.{u}
  let F := L.obj X ⋙ K
  let u : L.obj X ⟶ F := Functor.whiskerLeft (L.obj X) η
  have hF (c : WithTerminal J) : (F.obj c).KanComplex :=
    kanComplex_filteredColimitKanReplacement _
  have hu (c : WithTerminal J) : simplicialGeometricWeakEquivalences (u.app c) :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (anodyneExtensions_filteredColimitKanReplacementUnit _)
  let m : X ⟶ relativeNerveFunctor.obj F := (RelativeNerve.adjunction.homEquiv X F) u
  have hm : covariantHEquivalences (nerve (WithTerminal J)) m :=
    (RelativeNerve.covariantHEquivalences_iff_geometric_mate hF m).2 (by
      simpa only [m, Equiv.symm_apply_apply] using hu)
  have hQ : leftFibrations (relativeNerveFunctor.obj F).hom :=
    leftFibrations_relativeNerveProjection F hF
  have hz : LeftFibrationCovariantZigzag X (relativeNerveFunctor.obj F) :=
    Relation.EqvGen.rel _ _ ⟨hX, hQ, m, hm⟩
  have h1 : restrictionGeometric (nerveMap (WithTerminal.incl (C := J))) X ↔
      restrictionGeometric (nerveMap (WithTerminal.incl (C := J))) (relativeNerveFunctor.obj F) :=
    hz.geometric_restriction_iff (nerveMap (WithTerminal.incl (C := J)))
  exact h1.trans ((geometric_restrict_relativeNerve_iff_withTerminal F hF).trans
    (withTerminalComparison_weakEquivalence_iff u hu).symm)

/-- Pulling back a covariant homotopy pullback square of left fibrations preserves
fiberwise homotopy Cartesianness. -/
private theorem kanFiber_isHomotopyCartesian_of_covariant
    {S : SSet.{u}} {P A B Z : Over S} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}
    (hSq : IsCovariantHomotopyCartesian a b f g)
    (hP : leftFibrations P.hom) (hA : leftFibrations A.hom)
    (hB : leftFibrations B.hom) (hZ : leftFibrations Z.hom)
    (v : (Δ[0] : SSet.{u}) ⟶ S) :
    IsHomotopyCartesian ((kanFiber v).map a) ((kanFiber v).map b)
      ((kanFiber v).map f) ((kanFiber v).map g) := by
  obtain ⟨sq, R, hR, _, hgap⟩ := hSq
  exact (covariantGap_iff_kanFiberSquare sq hP hA hB hZ R hR).1 hgap v

/-- A strict pullback square of left fibrations with a left-fibration leg is
homotopy Cartesian on every vertex fiber. -/
private theorem kanFiber_isHomotopyCartesian_of_isPullback
    {S : SSet.{u}} {P A B Z : Over S} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}
    (hpb : IsPullback a b f g) (hf : leftFibrations f.left)
    (hP : leftFibrations P.hom) (hA : leftFibrations A.hom)
    (hB : leftFibrations B.hom) (hZ : leftFibrations Z.hom)
    (v : (Δ[0] : SSet.{u}) ⟶ S) :
    IsHomotopyCartesian ((kanFiber v).map a) ((kanFiber v).map b)
      ((kanFiber v).map f) ((kanFiber v).map g) := by
  let F := kanFiber v
  let : (F.obj P).KanComplex := kanComplex_kanFiber v P hP
  let : (F.obj A).KanComplex := kanComplex_kanFiber v A hA
  let : (F.obj B).KanComplex := kanComplex_kanFiber v B hB
  let : (F.obj Z).KanComplex := kanComplex_kanFiber v Z hZ
  let : Fibration (F.map f) :=
    fibration_of_leftFibrations_of_kanComplex (F.map f)
      (leftFibrations.of_isPullback (overPullbackMap_isPullback v f).flip hf)
  have hpbF : IsPullback (F.map a) (F.map b) (F.map f) (F.map g) := by
    let : (Over.pullback v).IsRightAdjoint := (Over.mapPullbackAdj v).isRightAdjoint
    let : (Over.forget (Δ[0] : SSet.{u})).IsEquivalence :=
      (Over.equivalenceOfIsTerminal stdSimplex.isTerminalObj₀).isEquivalence_functor
    exact hpb.map F
  apply (isHomotopyCartesian_iff_of_fibration hpbF.toCommSq).2
  have he : pullback.lift (F.map a) (F.map b) hpbF.w = hpbF.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hpbF.isoPullback_hom_fst]
    · rw [pullback.lift_snd, hpbF.isoPullback_hom_snd]
  rw [he]
  exact hasSimplicialHomotopyInverse_of_isIso _

set_option backward.isDefEq.respectTransparency false in
/-- If a commutative square of left fibrations over `N(C)` is homotopy Cartesian on
every vertex fiber, its image under `RelativeNerve.leftAdjointFunctor` is a
projective Kan homotopy pullback. -/
private theorem isProjectiveKanHomotopyPullback_leftAdjoint
    {C : Type u} [SmallCategory C] {P A B Z : Over (nerve C)}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z} (sq : CommSq a b f g)
    (hP : leftFibrations P.hom) (hA : leftFibrations A.hom)
    (hB : leftFibrations B.hom) (hZ : leftFibrations Z.hom)
    (hFib : ∀ c : C, IsHomotopyCartesian ((kanFiber (nervePoint c)).map a)
      ((kanFiber (nervePoint c)).map b) ((kanFiber (nervePoint c)).map f)
      ((kanFiber (nervePoint c)).map g)) :
    IsProjectiveKanHomotopyPullback (sq.map (RelativeNerve.leftAdjointFunctor (C := C))) := by
  let L := RelativeNerve.leftAdjointFunctor (C := C)
  obtain ⟨D, _⟩ := KanDiagramCospanReplacement.exists_anodyne (L.map f) (L.map g)
  refine ⟨D, fun c ↦ ?_⟩
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let F := kanFiber (nervePoint c)
  let σ (X : Over (nerve C)) : F.obj X ⟶ (L.obj X).obj c :=
    RelativeNerve.strictFiberToLeftAdjointValue X c
  have hσ (X : Over (nerve C)) (hX : leftFibrations X.hom) : W (σ X) :=
    RelativeNerve.simplicialGeometricWeakEquivalences_strictFiberToLeftAdjointValue X c hX
  let : (F.obj P).KanComplex := kanComplex_kanFiber (nervePoint c) P hP
  let : (F.obj A).KanComplex := kanComplex_kanFiber (nervePoint c) A hA
  let : (F.obj B).KanComplex := kanComplex_kanFiber (nervePoint c) B hB
  let : (F.obj Z).KanComplex := kanComplex_kanFiber (nervePoint c) Z hZ
  let : (D.left.obj c).KanComplex := D.kan_left c
  let : (D.right.obj c).KanComplex := D.kan_right c
  let : (D.base.obj c).KanComplex := D.kan_base c
  let : Fibration (D.leftLeg.app c) := D.fibration_left c
  let : Fibration (pullback.snd (D.leftLeg.app c) (D.rightLeg.app c)) :=
    kanFibration_pullback_snd (D.leftLeg.app c) (D.rightLeg.app c)
  let : (pullback (D.leftLeg.app c) (D.rightLeg.app c)).KanComplex :=
    isFibrant_of_fibration (pullback.snd (D.leftLeg.app c) (D.rightLeg.app c))
  let u : F.obj A ⟶ D.left.obj c := σ A ≫ D.leftUnit.app c
  let v : F.obj B ⟶ D.right.obj c := σ B ≫ D.rightUnit.app c
  let t : F.obj Z ⟶ D.base.obj c := σ Z ≫ D.baseUnit.app c
  have hu : u ≫ D.leftLeg.app c = F.map f ≫ t := by
    dsimp only [u, t]
    rw [Category.assoc, ← NatTrans.comp_app, D.left_comm, NatTrans.comp_app,
      ← Category.assoc, ← RelativeNerve.strictFiberToLeftAdjointValue_naturality, Category.assoc]
    rfl
  have hv : v ≫ D.rightLeg.app c = F.map g ≫ t := by
    dsimp only [v, t]
    rw [Category.assoc, ← NatTrans.comp_app, D.right_comm, NatTrans.comp_app,
      ← Category.assoc, ← RelativeNerve.strictFiberToLeftAdjointValue_naturality, Category.assoc]
    rfl
  have hKanEquiv {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] {m : X ⟶ Y} (hm : W m) :
      HasSimplicialHomotopyInverse m :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan m).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map m).1 hm)
  have hgap : HasSimplicialHomotopyInverse
      (pullback.lift (f := D.leftLeg.app c) (g := D.rightLeg.app c)
        (F.map a ≫ u) (F.map b ≫ v) (by
          simp only [Category.assoc, hu, hv]
          rw [← Category.assoc, ← F.map_comp, sq.w, F.map_comp, Category.assoc])) :=
    (isHomotopyCartesian_iff_of_kanCospan (sq.map F) u v t hu hv
      (hKanEquiv (W.comp_mem _ _ (hσ A hA) (D.weak_left c)))
      (hKanEquiv (W.comp_mem _ _ (hσ B hB) (D.weak_right c)))
      (hKanEquiv (W.comp_mem _ _ (hσ Z hZ) (D.weak_base c)))).1 (hFib c)
  have hgapW : W (pullback.lift (f := D.leftLeg.app c) (g := D.rightLeg.app c)
      (F.map a ≫ u) (F.map b ≫ v) _) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hgap)
  let pb := (IsPullback.of_hasPullback D.leftLeg D.rightLeg).map ((evaluation C SSet.{u}).obj c)
  have hcomp : σ P ≫ (D.gap (sq.map L)).app c ≫ pb.isoPullback.hom =
      pullback.lift (f := D.leftLeg.app c) (g := D.rightLeg.app c)
        (F.map a ≫ u) (F.map b ≫ v) (by
          simp only [Category.assoc, hu, hv]
          rw [← Category.assoc, ← F.map_comp, sq.w, F.map_comp, Category.assoc]) := by
    apply pullback.hom_ext
    · change (σ P ≫ (D.gap (sq.map L)).app c ≫ pb.isoPullback.hom) ≫
          pullback.fst (D.leftLeg.app c) (D.rightLeg.app c) =
        pullback.lift (f := D.leftLeg.app c) (g := D.rightLeg.app c)
          (F.map a ≫ u) (F.map b ≫ v) _ ≫ pullback.fst (D.leftLeg.app c) (D.rightLeg.app c)
      rw [pullback.lift_fst, Category.assoc, Category.assoc]
      have hfst : pb.isoPullback.hom ≫ pullback.fst (D.leftLeg.app c) (D.rightLeg.app c) =
          (pullback.fst D.leftLeg D.rightLeg).app c := pb.isoPullback_hom_fst
      rw [hfst, ← NatTrans.comp_app,
        show D.gap (sq.map L) ≫ pullback.fst D.leftLeg D.rightLeg = L.map a ≫ D.leftUnit from
          pullback.lift_fst _ _ _,
        NatTrans.comp_app, ← Category.assoc,
        ← RelativeNerve.strictFiberToLeftAdjointValue_naturality, Category.assoc]
      rfl
    · change (σ P ≫ (D.gap (sq.map L)).app c ≫ pb.isoPullback.hom) ≫
          pullback.snd (D.leftLeg.app c) (D.rightLeg.app c) =
        pullback.lift (f := D.leftLeg.app c) (g := D.rightLeg.app c)
          (F.map a ≫ u) (F.map b ≫ v) _ ≫ pullback.snd (D.leftLeg.app c) (D.rightLeg.app c)
      rw [pullback.lift_snd, Category.assoc, Category.assoc]
      have hsnd : pb.isoPullback.hom ≫ pullback.snd (D.leftLeg.app c) (D.rightLeg.app c) =
          (pullback.snd D.leftLeg D.rightLeg).app c := pb.isoPullback_hom_snd
      rw [hsnd, ← NatTrans.comp_app,
        show D.gap (sq.map L) ≫ pullback.snd D.leftLeg D.rightLeg = L.map b ≫ D.rightUnit from
          pullback.lift_snd _ _ _,
        NatTrans.comp_app, ← Category.assoc,
        ← RelativeNerve.strictFiberToLeftAdjointValue_naturality, Category.assoc]
      rfl
  apply (W.cancel_right_of_respectsIso _ pb.isoPullback.hom).1
  exact W.of_precomp (σ P) _ (hσ P hP) (hcomp.symm ▸ hgapW)

set_option backward.isDefEq.respectTransparency false in
/-- Core fiberwise stability theorem for `κ`-compact left fibrations:
a commutative square of left fibrations over `S` that is homotopy Cartesian on
every vertex fiber preserves `κ`-compactness. -/
private theorem isKappaCompactLeftFibration_of_fiberwiseHomotopyCartesian
    {S : SSet.{u}} {κ : Cardinal.{v}} {P A B Z : Over S}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z} (sq : CommSq a b f g)
    (hP : leftFibrations P.hom)
    (hA : IsKappaCompactLeftFibration.{u, v, w} κ A)
    (hB : IsKappaCompactLeftFibration.{u, v, w} κ B)
    (hZ : IsKappaCompactLeftFibration.{u, v, w} κ Z)
    (hFib : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      IsHomotopyCartesian ((kanFiber v).map a) ((kanFiber v).map b)
        ((kanFiber v).map f) ((kanFiber v).map g)) :
    IsKappaCompactLeftFibration.{u, v, w} κ P := by
  refine (isKappaCompactLeftFibration_iff_geometric hP).2 ⟨hA.1, fun {K} _ hK c hc ↦ ?_⟩
  have hK₀ : HigherToposTheory.IsKappaFiltered K Cardinal.aleph0.{u} := by
    have hLift : HigherToposTheory.IsKappaFiltered K (Cardinal.lift.{u} κ) :=
      (isKappaFiltered_lift_iff K κ).2 hK
    have hle : Cardinal.lift.{v} Cardinal.aleph0.{u} ≤ Cardinal.lift.{u} κ := by
      simpa only [Cardinal.lift_aleph0] using hA.1.isRegular.lift.aleph0_le
    exact (isKappaFiltered_lift_iff K Cardinal.aleph0.{u}).1
      (hLift.of_le Cardinal.isRegular_aleph0.lift hle)
  let : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  obtain ⟨J, hJ, i, hposet, hi⟩ := exists_cofinal_filteredPoset hK₀
  let : IsCardinalFiltered J Cardinal.aleph0.{u} := isCardinalFiltered_aleph0_of_poset hposet
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
  let d := simplicialRightConeFunctor.map i ≫ c
  let e := nerveWithTerminalIso J
  let U : Over S ⥤ Over (nerve (WithTerminal J)) := Over.pullback d ⋙ Over.map e.inv
  have hU_left {Q : Over S} (hQ : leftFibrations Q.hom) : leftFibrations (U.obj Q).hom :=
    leftFibrations.comp_mem _ _ (leftFibrations_pullbackObject d Q hQ) (leftFibrations.of_isIso e.inv)
  have hU_test {Q : Over S} (hQ : leftFibrations Q.hom) :
      restrictionGeometric (simplicialRightConeDiagram.app K) ((Over.pullback c).obj Q) ↔
        simplicialGeometricWeakEquivalences
          (withTerminalComparison (RelativeNerve.leftAdjointFunctor.obj (U.obj Q))) := by
    rw [restrictionGeometric_reindex_iff hi Q hQ c,
      ← restrictionGeometric_iff_withTerminalComparison_leftAdjoint (U.obj Q) (hU_left hQ)]
    exact (Iff.of_eq (congrArg (fun k ↦ restrictionGeometric k ((Over.pullback d).obj Q))
      (nerveWithTerminalIso_hom_base J).symm)).trans
      (restrictionGeometric_overMapIso e (nerveMap (WithTerminal.incl (C := J)))
        ((Over.pullback d).obj Q)).symm
  apply (hU_test hP).2
  have hA' := (hU_test hA.2.1).1 (((isKappaCompactLeftFibration_iff_geometric hA.2.1).1 hA).2 hK c hc)
  have hB' := (hU_test hB.2.1).1 (((isKappaCompactLeftFibration_iff_geometric hB.2.1).1 hB).2 hK c hc)
  have hZ' := (hU_test hZ.2.1).1 (((isKappaCompactLeftFibration_iff_geometric hZ.2.1).1 hZ).2 hK c hc)
  have hFibU (x : WithTerminal J) :
      IsHomotopyCartesian ((kanFiber (nervePoint x)).map (U.map a))
        ((kanFiber (nervePoint x)).map (U.map b))
        ((kanFiber (nervePoint x)).map (U.map f))
        ((kanFiber (nervePoint x)).map (U.map g)) := by
    let v : (Δ[0] : SSet.{u}) ⟶ S := nervePoint x ≫ e.hom ≫ d
    let F₁ := kanFiber (nervePoint x)
    let F₂ := kanFiber v
    let compIso : U ⋙ F₁ ≅ F₂ :=
      let α : Over.map e.inv ⋙ Over.pullback (nervePoint x) ≅
          Over.pullback (nervePoint x ≫ e.hom) :=
        NatIso.ofComponents (fun Q ↦ by
          have hpb₁ : IsPullback (pullback.fst (Q.hom ≫ e.inv) (nervePoint x))
              (pullback.snd (Q.hom ≫ e.inv) (nervePoint x)) Q.hom (nervePoint x ≫ e.hom) := by
            have h := (IsPullback.of_hasPullback (Q.hom ≫ e.inv) (nervePoint x)).paste_horiz
              (IsPullback.of_horiz_isIso (show CommSq (𝟙 Q.left) (Q.hom ≫ e.inv) Q.hom e.hom from
                ⟨by simp⟩))
            simpa only [Category.comp_id] using h
          exact Over.isoMk hpb₁.isoPullback hpb₁.isoPullback_hom_snd) (fun {Q₁ Q₂} m ↦ by
            apply Over.OverMorphism.ext
            apply pullback.hom_ext
            · simp [Category.assoc, IsPullback.isoPullback_hom_fst_assoc, Over.pullback_map_left]
            · simp [Category.assoc, Over.pullback_map_left])
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerLeft (Over.pullback d) (Functor.isoWhiskerRight α (Over.forget _)) ≪≫
        Functor.isoWhiskerRight ((Over.pullbackComp (nervePoint x ≫ e.hom) d).symm) (Over.forget _)
    let : (F₁.obj (U.obj P)).KanComplex := kanComplex_kanFiber _ _ (hU_left hP)
    let : (F₁.obj (U.obj A)).KanComplex := kanComplex_kanFiber _ _ (hU_left hA.2.1)
    let : (F₁.obj (U.obj B)).KanComplex := kanComplex_kanFiber _ _ (hU_left hB.2.1)
    let : (F₁.obj (U.obj Z)).KanComplex := kanComplex_kanFiber _ _ (hU_left hZ.2.1)
    let : (F₂.obj P).KanComplex := kanComplex_kanFiber _ _ hP
    let : (F₂.obj A).KanComplex := kanComplex_kanFiber _ _ hA.2.1
    let : (F₂.obj B).KanComplex := kanComplex_kanFiber _ _ hB.2.1
    let : (F₂.obj Z).KanComplex := kanComplex_kanFiber _ _ hZ.2.1
    obtain ⟨R⟩ := KanFibrationReplacement.nonempty (F₂.map f)
    let : R.obj.KanComplex := R.kanComplex_obj
    have hR := (isHomotopyCartesian_iff_forall (sq.map F₂)).1 (hFib v) R
    apply (isHomotopyCartesian_iff_of_kanCospan ((sq.map U).map F₁)
      ((compIso.hom.app A) ≫ R.i) (compIso.hom.app B) (compIso.hom.app Z)
      (by rw [Category.assoc, R.fac, ← compIso.hom.naturality]; rfl)
      (by rw [← compIso.hom.naturality]; rfl)
      ((hasSimplicialHomotopyInverse_comp_iff_left _ _ R.hasSimplicialHomotopyInverse).2
        (hasSimplicialHomotopyInverse_of_isIso _))
      (hasSimplicialHomotopyInverse_of_isIso _)
      (hasSimplicialHomotopyInverse_of_isIso _)).2
    have hw_gap : ((F₁.map (U.map a)) ≫ compIso.hom.app A ≫ R.i) ≫ R.p =
        ((F₁.map (U.map b)) ≫ compIso.hom.app B) ≫ F₂.map g := by
      rw [Category.assoc, Category.assoc, R.fac]
      change (U ⋙ F₁).map a ≫ compIso.hom.app A ≫ F₂.map f =
        (U ⋙ F₁).map b ≫ compIso.hom.app B ≫ F₂.map g
      rw [← Category.assoc, compIso.hom.naturality, ← Category.assoc, compIso.hom.naturality,
        Category.assoc, Category.assoc, ← F₂.map_comp, ← F₂.map_comp, sq.w]
    have hgap_eq : pullback.lift (f := R.p) (g := F₂.map g)
        ((F₁.map (U.map a)) ≫ compIso.hom.app A ≫ R.i)
        ((F₁.map (U.map b)) ≫ compIso.hom.app B) hw_gap =
        compIso.hom.app P ≫ R.gap (sq.map F₂) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, R.gap_fst, ← Category.assoc,
          show F₁.map (U.map a) ≫ compIso.hom.app A = compIso.hom.app P ≫ F₂.map a from
            compIso.hom.naturality a, Category.assoc]
      · rw [pullback.lift_snd, Category.assoc, R.gap_snd]
        exact compIso.hom.naturality b
    rw [hgap_eq]
    let : (pullback R.p (F₂.map g)).KanComplex := kanComplex_pullback_of_fibration R.p (F₂.map g)
    exact (hasSimplicialHomotopyInverse_comp_iff_right _ _
      (hasSimplicialHomotopyInverse_of_isIso _)).2 hR
  exact withTerminalComparison_weakEquivalence_of_homotopyPullback
    ((sq.map U).map RelativeNerve.leftAdjointFunctor)
    (isProjectiveKanHomotopyPullback_leftAdjoint (sq.map U)
      (hU_left hP) (hU_left hA.2.1) (hU_left hB.2.1) (hU_left hZ.2.1) hFibU)
    hA' hB' hZ'

/-- Stability of `κ`-compact left fibrations under covariant homotopy pullbacks
(the homotopy-pullback clause of HTT Lemma 5.3.4.8(3)). -/
theorem IsKappaCompactLeftFibration.of_isCovariantHomotopyCartesian
    {S : SSet.{u}} {κ : Cardinal.{v}} {P A B Z : Over S}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}
    (hSq : IsCovariantHomotopyCartesian a b f g)
    (hP : leftFibrations P.hom)
    (hA : IsKappaCompactLeftFibration.{u, v, w} κ A)
    (hB : IsKappaCompactLeftFibration.{u, v, w} κ B)
    (hZ : IsKappaCompactLeftFibration.{u, v, w} κ Z) :
    IsKappaCompactLeftFibration.{u, v, w} κ P := by
  have ⟨sq, _⟩ := hSq
  exact isKappaCompactLeftFibration_of_fiberwiseHomotopyCartesian sq hP hA hB hZ
    (fun v ↦ kanFiber_isHomotopyCartesian_of_covariant hSq hP hA.2.1 hB.2.1 hZ.2.1 v)

/-- A strict pullback of `κ`-compact left fibrations along a left fibration is
again a `κ`-compact left fibration. -/
theorem IsKappaCompactLeftFibration.of_isPullback
    {S : SSet.{u}} {κ : Cardinal.{v}} {P A B Z : Over S}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}
    (hpb : IsPullback a b f g) (hf : leftFibrations f.left)
    (hA : IsKappaCompactLeftFibration.{u, v, w} κ A)
    (hB : IsKappaCompactLeftFibration.{u, v, w} κ B)
    (hZ : IsKappaCompactLeftFibration.{u, v, w} κ Z) :
    IsKappaCompactLeftFibration.{u, v, w} κ P := by
  have hP : leftFibrations P.hom := by
    have hb : leftFibrations b.left :=
      leftFibrations.of_isPullback (hpb.map (Over.forget S)) hf
    rw [← Over.w b]
    exact leftFibrations.comp_mem _ _ hb hB.2.1
  exact isKappaCompactLeftFibration_of_fiberwiseHomotopyCartesian hpb.toCommSq hP hA hB hZ
    (fun v ↦ kanFiber_isHomotopyCartesian_of_isPullback hpb hf hP hA.2.1 hB.2.1 hZ.2.1 v)

end PullbackStability

/-! ### Pushout decomposition of `Δ[1] × (Δ[0] ⋆ T)` and pullback for `Fun(Δ¹, C)_{f/}` -/

section ArrowUndercategoryPullback

open CartesianMonoidalCategory (fst snd lift)

private abbrev toPt (X : SSet.{u}) : X ⟶ (Δ[0] : SSet.{u}) :=
  stdSimplex.isTerminalObj₀.from X

private abbrev lqJoin (X Y : SSet.{u}) : SSet.{u} :=
  LeanFormalizations.Quasicategories.simplicialJoin X Y

private abbrev lqJoinMap {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    lqJoin X Y ⟶ lqJoin X' Y' :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ g)

private abbrev lqInl (X Y : SSet.{u}) : X ⟶ lqJoin X Y :=
  LeanFormalizations.Quasicategories.simplicialJoinInl X Y

private abbrev lqInr (X Y : SSet.{u}) : Y ⟶ lqJoin X Y :=
  LeanFormalizations.Quasicategories.simplicialJoinInr X Y

private abbrev arrowJoinJ1 (T : SSet.{u}) :
    lqJoin (Δ[0] : SSet.{u}) T ⟶ lqJoin (Δ[1] : SSet.{u}) T :=
  lqJoinMap (stdSimplex.δ (1 : Fin 2)) (𝟙 T)

private abbrev arrowJoinJ2 (T : SSet.{u}) :
    lqJoin (Δ[0] : SSet.{u}) T ⟶ lqJoin (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T) :=
  lqJoinMap (𝟙 (Δ[0] : SSet.{u})) (leftCylinderEndpoint 1 T)

private abbrev arrowJoinK1Fst (T : SSet.{u}) :
    lqJoin (Δ[1] : SSet.{u}) T ⟶ (Δ[1] : SSet.{u}) :=
  lqJoinMap (𝟙 (Δ[1] : SSet.{u})) (toPt T) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2)

private abbrev arrowJoinK1Snd (T : SSet.{u}) :
    lqJoin (Δ[1] : SSet.{u}) T ⟶ lqJoin (Δ[0] : SSet.{u}) T :=
  lqJoinMap (toPt (Δ[1] : SSet.{u})) (𝟙 T)

private abbrev arrowJoinK1 (T : SSet.{u}) :
    lqJoin (Δ[1] : SSet.{u}) T ⟶ (Δ[1] : SSet.{u}) ⊗ lqJoin (Δ[0] : SSet.{u}) T :=
  lift (arrowJoinK1Fst T) (arrowJoinK1Snd T)

private abbrev arrowJoinK2Fst (T : SSet.{u}) :
    lqJoin (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T) ⟶ (Δ[1] : SSet.{u}) :=
  lqJoinMap (𝟙 (Δ[0] : SSet.{u})) (fst (Δ[1] : SSet.{u}) T) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2)

private abbrev arrowJoinK2Snd (T : SSet.{u}) :
    lqJoin (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T) ⟶ lqJoin (Δ[0] : SSet.{u}) T :=
  lqJoinMap (𝟙 (Δ[0] : SSet.{u})) (snd (Δ[1] : SSet.{u}) T)

private abbrev arrowJoinK2 (T : SSet.{u}) :
    lqJoin (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T) ⟶
      (Δ[1] : SSet.{u}) ⊗ lqJoin (Δ[0] : SSet.{u}) T :=
  lift (arrowJoinK2Fst T) (arrowJoinK2Snd T)

private theorem arrowJoinK1Fst_inl (T : SSet.{u}) :
    lqInl (Δ[1] : SSet.{u}) T ≫ arrowJoinK1Fst T = 𝟙 (Δ[1] : SSet.{u}) := by
  dsimp only [arrowJoinK1Fst, lqInl, lqJoinMap]
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
    Category.id_comp, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  change stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
    stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 _
  rw [← stdSimplex.map_comp]
  have h : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
    decide
  rw [h, CategoryTheory.Functor.map_id]

private theorem arrowJoinK1Fst_inr (T : SSet.{u}) :
    lqInr (Δ[1] : SSet.{u}) T ≫ arrowJoinK1Fst T =
      toPt T ≫ stdSimplex.δ (0 : Fin 2) := by
  dsimp only [arrowJoinK1Fst, lqInr, lqJoinMap]
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
    Category.assoc, ← Category.assoc _ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom,
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  change toPt T ≫ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫
    stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = _
  rw [← stdSimplex.map_comp]
  have h : AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.δ (0 : Fin 2) := by decide
  rw [h]
  rfl

private theorem arrowJoinK2Fst_inl (T : SSet.{u}) :
    lqInl (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T) ≫ arrowJoinK2Fst T =
      stdSimplex.δ (1 : Fin 2) := by
  dsimp only [arrowJoinK2Fst, lqInl, lqJoinMap]
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
    Category.id_comp, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  change stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫
    stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = _
  rw [← stdSimplex.map_comp]
  have h : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌ ≫ SimplexCategory.σ (0 : Fin 2) =
      SimplexCategory.δ (1 : Fin 2) := by decide
  rw [h]
  rfl

private theorem arrowJoinK2Fst_inr (T : SSet.{u}) :
    lqInr (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T) ≫ arrowJoinK2Fst T =
      fst (Δ[1] : SSet.{u}) T := by
  dsimp only [arrowJoinK2Fst, lqInr, lqJoinMap]
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
    Category.assoc, ← Category.assoc _ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom,
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  change fst Δ[1] T ≫ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
    stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = _
  rw [← stdSimplex.map_comp]
  have h : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
    decide
  rw [h, CategoryTheory.Functor.map_id, Category.comp_id]

private theorem arrowJoinK1_inl (T : SSet.{u}) :
    lqInl (Δ[1] : SSet.{u}) T ≫ arrowJoinK1 T =
      lift (𝟙 (Δ[1] : SSet.{u})) (toPt (Δ[1] : SSet.{u})) ≫
        ((Δ[1] : SSet.{u}) ◁ lqInl (Δ[0] : SSet.{u}) T) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [arrowJoinK1, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerLeft_fst, arrowJoinK1Fst_inl]
  · simp only [arrowJoinK1, arrowJoinK1Snd, lqInl, lqJoinMap, Category.assoc,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      CartesianMonoidalCategory.lift_snd_assoc]

private theorem arrowJoinK1_inr (T : SSet.{u}) :
    lqInr (Δ[1] : SSet.{u}) T ≫ arrowJoinK1 T =
      leftCylinderEndpoint 1 T ≫ ((Δ[1] : SSet.{u}) ◁ lqInr (Δ[0] : SSet.{u}) T) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [arrowJoinK1, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerLeft_fst, arrowJoinK1Fst_inr]
    rw [leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst, stdSimplex.δ_zero_eq_const]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  · simp only [arrowJoinK1, arrowJoinK1Snd, lqInr, lqJoinMap, Category.assoc,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
      leftCylinderEndpoint, CartesianMonoidalCategory.lift_snd_assoc]

private theorem arrowJoinK2_inl (T : SSet.{u}) :
    lqInl (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T) ≫ arrowJoinK2 T =
      lift (stdSimplex.δ (1 : Fin 2)) (𝟙 (Δ[0] : SSet.{u})) ≫
        ((Δ[1] : SSet.{u}) ◁ lqInl (Δ[0] : SSet.{u}) T) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [arrowJoinK2, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerLeft_fst, arrowJoinK2Fst_inl]
  · simp only [arrowJoinK2, arrowJoinK2Snd, lqInl, lqJoinMap, Category.assoc,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
      CartesianMonoidalCategory.lift_snd_assoc]

private theorem arrowJoinK2_inr (T : SSet.{u}) :
    lqInr (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T) ≫ arrowJoinK2 T =
      (Δ[1] : SSet.{u}) ◁ lqInr (Δ[0] : SSet.{u}) T := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [arrowJoinK2, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerLeft_fst, arrowJoinK2Fst_inr]
  · simp only [arrowJoinK2, arrowJoinK2Snd, lqInr, lqJoinMap, Category.assoc,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]

private theorem arrowJoinJ1_K1Fst (T : SSet.{u}) :
    arrowJoinJ1 T ≫ arrowJoinK1Fst T = simplicialJoinColor (Δ[0] : SSet.{u}) T := by
  dsimp only [arrowJoinJ1, arrowJoinK1Fst, lqJoinMap]
  rw [simplicialJoinColor_eq,
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 Δ[0])]
  rw [← Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp]
  have hprod : ((stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 T) ≫ (𝟙 (Δ[1] : SSet.{u}) ×ₘ toPt T)) =
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ toPt T) ≫ (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    simp [CategoryTheory.prod_comp]
  rw [hprod, LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp,
    Category.assoc,
    ← Category.assoc _ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom]
  have hnat : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2))
          (𝟙 ⦋0⦌)) := by
    simpa only [CategoryTheory.Functor.map_id, CosimplicialObject.δ] using
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
        (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
  rw [hnat, Category.assoc]
  change _ ≫ _ ≫ stdSimplex.map _ ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = _
  rw [← stdSimplex.map_comp]
  have hid : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) ≫
      SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by decide
  rw [hid, CategoryTheory.Functor.map_id, Category.comp_id]

private theorem arrowJoinJ2_K2Fst (T : SSet.{u}) :
    arrowJoinJ2 T ≫ arrowJoinK2Fst T = simplicialJoinColor (Δ[0] : SSet.{u}) T := by
  dsimp only [arrowJoinJ2, arrowJoinK2Fst, lqJoinMap]
  rw [simplicialJoinColor_eq,
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 Δ[0])]
  rw [← Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp]
  have h1 : leftCylinderEndpoint 1 T ≫ fst (Δ[1] : SSet.{u}) T =
      toPt T ≫ stdSimplex.δ (0 : Fin 2) := by
    rw [leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst, stdSimplex.δ_zero_eq_const]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  have hprod : ((𝟙 (Δ[0] : SSet.{u}) ×ₘ leftCylinderEndpoint 1 T) ≫
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ fst (Δ[1] : SSet.{u}) T)) =
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ toPt T) ≫ (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
    simp [CategoryTheory.prod_comp, h1]
  rw [hprod, LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp,
    Category.assoc,
    ← Category.assoc _ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom]
  have hnat : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
          (SimplexCategory.δ (0 : Fin 2))) := by
    simpa only [CategoryTheory.Functor.map_id, CosimplicialObject.δ] using
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
        (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
  rw [hnat, Category.assoc]
  change _ ≫ _ ≫ stdSimplex.map _ ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = _
  rw [← stdSimplex.map_comp]
  have hid : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) ≫
      SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by decide
  rw [hid, CategoryTheory.Functor.map_id, Category.comp_id]

private theorem arrowJoinJ1_K1Snd (T : SSet.{u}) :
    arrowJoinJ1 T ≫ arrowJoinK1Snd T = 𝟙 (lqJoin (Δ[0] : SSet.{u}) T) := by
  dsimp only [arrowJoinJ1, arrowJoinK1Snd, lqJoinMap]
  rw [← LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp]
  have h : (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 T) ≫ (toPt (Δ[1] : SSet.{u}) ×ₘ 𝟙 T) = 𝟙 _ := by
    rw [CategoryTheory.prod_comp, Category.comp_id,
      stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (1 : Fin 2) ≫ toPt Δ[1]) (𝟙 Δ[0])]
    rfl
  rw [h, LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id]

private theorem arrowJoinJ2_K2Snd (T : SSet.{u}) :
    arrowJoinJ2 T ≫ arrowJoinK2Snd T = 𝟙 (lqJoin (Δ[0] : SSet.{u}) T) := by
  dsimp only [arrowJoinJ2, arrowJoinK2Snd, lqJoinMap]
  rw [← LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp]
  have h : (𝟙 (Δ[0] : SSet.{u}) ×ₘ leftCylinderEndpoint 1 T) ≫
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ snd (Δ[1] : SSet.{u}) T) = 𝟙 _ := by
    rw [CategoryTheory.prod_comp, Category.comp_id, leftCylinderEndpoint,
      CartesianMonoidalCategory.lift_snd]
    rfl
  rw [h, LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id]

private theorem arrowJoin_commSq (T : SSet.{u}) :
    CommSq (arrowJoinJ1 T) (arrowJoinJ2 T) (arrowJoinK1 T) (arrowJoinK2 T) where
  w := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [arrowJoinK1, arrowJoinK2, Category.assoc, CartesianMonoidalCategory.lift_fst,
        arrowJoinJ1_K1Fst, arrowJoinJ2_K2Fst]
    · simp only [arrowJoinK1, arrowJoinK2, Category.assoc, CartesianMonoidalCategory.lift_snd,
        arrowJoinJ1_K1Snd, arrowJoinJ2_K2Snd]

private theorem arrowJoinK1_naturality {T T' : SSet.{u}} (g : T ⟶ T') :
    lqJoinMap (𝟙 (Δ[1] : SSet.{u})) g ≫ arrowJoinK1 T' =
      arrowJoinK1 T ≫ ((Δ[1] : SSet.{u}) ◁ lqJoinMap (𝟙 (Δ[0] : SSet.{u})) g) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [arrowJoinK1, arrowJoinK1Fst, lqJoinMap, Category.assoc,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.whiskerLeft_fst]
    rw [← Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp]
    congr 2
  · simp only [arrowJoinK1, arrowJoinK1Snd, lqJoinMap, Category.assoc,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd_assoc]
    rw [← LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp,
      ← LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp]
    congr 1

private theorem arrowJoinK2_naturality {T T' : SSet.{u}} (g : T ⟶ T') :
    lqJoinMap (𝟙 (Δ[0] : SSet.{u})) ((Δ[1] : SSet.{u}) ◁ g) ≫ arrowJoinK2 T' =
      arrowJoinK2 T ≫ ((Δ[1] : SSet.{u}) ◁ lqJoinMap (𝟙 (Δ[0] : SSet.{u})) g) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [arrowJoinK2, arrowJoinK2Fst, lqJoinMap, Category.assoc,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.whiskerLeft_fst]
    rw [← Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp]
    congr 2
  · simp only [arrowJoinK2, arrowJoinK2Snd, lqJoinMap, Category.assoc,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd_assoc]
    rw [← LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp,
      ← LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp]
    congr 1

private theorem arrowJoinK1_mono (T : SSet.{u}) : Mono (arrowJoinK1 T) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  obtain ⟨⟨m⟩⟩ := d
  rw [mono_iff_injective]
  intro x₁ x₂ hx
  apply SSet.yonedaEquiv.symm.injective
  let u₁ : (Δ[m] : SSet.{u}) ⟶ lqJoin Δ[1] T := SSet.yonedaEquiv.symm x₁
  let u₂ : (Δ[m] : SSet.{u}) ⟶ lqJoin Δ[1] T := SSet.yonedaEquiv.symm x₂
  have hu : u₁ ≫ arrowJoinK1 T = u₂ ≫ arrowJoinK1 T := by
    apply SSet.yonedaEquiv.injective
    simpa only [u₁, u₂, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hx
  have hu₁ : u₁ ≫ arrowJoinK1Fst T = u₂ ≫ arrowJoinK1Fst T := by
    simpa only [Category.assoc, arrowJoinK1, CartesianMonoidalCategory.lift_fst] using
      congrArg (· ≫ fst (Δ[1] : SSet.{u}) (lqJoin Δ[0] T)) hu
  have hu₂ : u₁ ≫ arrowJoinK1Snd T = u₂ ≫ arrowJoinK1Snd T := by
    simpa only [Category.assoc, arrowJoinK1, CartesianMonoidalCategory.lift_snd] using
      congrArg (· ≫ snd (Δ[1] : SSet.{u}) (lqJoin Δ[0] T)) hu
  have hcol : u₁ ≫ color Δ[1] T = u₂ ≫ color Δ[1] T := by
    have hc : arrowJoinK1Snd T ≫ color Δ[0] T = color Δ[1] T :=
      simplicialJoinColor_naturality (toPt Δ[1]) (𝟙 T)
    rw [← hc, ← Category.assoc, ← Category.assoc, hu₂]
  revert hu₁ hu₂
  refine sameColor_induction (fun k a b ↦
    a ≫ arrowJoinK1Fst T = b ≫ arrowJoinK1Fst T →
    a ≫ arrowJoinK1Snd T = b ≫ arrowJoinK1Snd T → a = b) ?_ ?_ ?_ u₁ u₂ hcol
  · intro k a b h1 _
    rw [Category.assoc, Category.assoc, arrowJoinK1Fst_inl, Category.comp_id, Category.comp_id] at h1
    rw [h1]
  · intro k a b _ h2
    dsimp only [arrowJoinK1Snd, lqJoinMap] at h2
    rw [Category.assoc, Category.assoc,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp] at h2
    have := mono_inr (Δ[0] : SSet.{u}) T
    rw [(cancel_mono (lqInr Δ[0] T)).1 h2]
  · intro p q a a' b b' h1 h2
    have ha : a = a' := by
      have h := congrArg (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌) ≫ ·) h1
      rw [← Category.assoc _ (splice a b), ← Category.assoc _ (splice a' b'),
        splice_left, splice_left, Category.assoc, Category.assoc,
        arrowJoinK1Fst_inl, Category.comp_id, Category.comp_id] at h
      exact h
    have hb : b = b' := by
      have h := congrArg (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌) ≫ ·) h2
      dsimp only [arrowJoinK1Snd, lqJoinMap] at h
      rw [← Category.assoc _ (splice a b), ← Category.assoc _ (splice a' b'),
        splice_right, splice_right, Category.assoc, Category.assoc,
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp] at h
      have := mono_inr (Δ[0] : SSet.{u}) T
      exact (cancel_mono (lqInr Δ[0] T)).1 h
    rw [ha, hb]

private theorem arrowJoinK2_mono (T : SSet.{u}) : Mono (arrowJoinK2 T) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  obtain ⟨⟨m⟩⟩ := d
  rw [mono_iff_injective]
  intro x₁ x₂ hx
  apply SSet.yonedaEquiv.symm.injective
  let v₁ : (Δ[m] : SSet.{u}) ⟶ lqJoin Δ[0] (Δ[1] ⊗ T) := SSet.yonedaEquiv.symm x₁
  let v₂ : (Δ[m] : SSet.{u}) ⟶ lqJoin Δ[0] (Δ[1] ⊗ T) := SSet.yonedaEquiv.symm x₂
  have hv : v₁ ≫ arrowJoinK2 T = v₂ ≫ arrowJoinK2 T := by
    apply SSet.yonedaEquiv.injective
    simpa only [v₁, v₂, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hx
  have hv₁ : v₁ ≫ arrowJoinK2Fst T = v₂ ≫ arrowJoinK2Fst T := by
    simpa only [Category.assoc, arrowJoinK2, CartesianMonoidalCategory.lift_fst] using
      congrArg (· ≫ fst (Δ[1] : SSet.{u}) (lqJoin Δ[0] T)) hv
  have hv₂ : v₁ ≫ arrowJoinK2Snd T = v₂ ≫ arrowJoinK2Snd T := by
    simpa only [Category.assoc, arrowJoinK2, CartesianMonoidalCategory.lift_snd] using
      congrArg (· ≫ snd (Δ[1] : SSet.{u}) (lqJoin Δ[0] T)) hv
  have hcol : v₁ ≫ color Δ[0] (Δ[1] ⊗ T) = v₂ ≫ color Δ[0] (Δ[1] ⊗ T) := by
    have hc : arrowJoinK2Snd T ≫ color Δ[0] T = color Δ[0] (Δ[1] ⊗ T) :=
      simplicialJoinColor_naturality (𝟙 Δ[0]) (snd Δ[1] T)
    rw [← hc, ← Category.assoc, ← Category.assoc, hv₂]
  revert hv₁ hv₂
  refine sameColor_induction (fun k a b ↦
    a ≫ arrowJoinK2Fst T = b ≫ arrowJoinK2Fst T →
    a ≫ arrowJoinK2Snd T = b ≫ arrowJoinK2Snd T → a = b) ?_ ?_ ?_ v₁ v₂ hcol
  · intro k a b _ _
    rw [stdSimplex.isTerminalObj₀.hom_ext a b]
  · intro k a b h1 h2
    rw [Category.assoc, Category.assoc, arrowJoinK2Fst_inr] at h1
    dsimp only [arrowJoinK2Snd, lqJoinMap] at h2
    rw [Category.assoc, Category.assoc,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      ← Category.assoc, ← Category.assoc] at h2
    have := mono_inr (Δ[0] : SSet.{u}) T
    have h2' := (cancel_mono (lqInr Δ[0] T)).1 h2
    rw [CartesianMonoidalCategory.hom_ext a b h1 h2']
  · intro p q a a' b b' h1 h2
    have ha : a = a' := stdSimplex.isTerminalObj₀.hom_ext a a'
    have hb₁ : b ≫ fst Δ[1] T = b' ≫ fst Δ[1] T := by
      have h := congrArg (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌) ≫ ·) h1
      rw [← Category.assoc _ (splice a b), ← Category.assoc _ (splice a' b'),
        splice_right, splice_right, Category.assoc, Category.assoc, arrowJoinK2Fst_inr] at h
      exact h
    have hb₂ : b ≫ snd Δ[1] T = b' ≫ snd Δ[1] T := by
      have h := congrArg (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌) ≫ ·) h2
      dsimp only [arrowJoinK2Snd, lqJoinMap] at h
      rw [← Category.assoc _ (splice a b), ← Category.assoc _ (splice a' b'),
        splice_right, splice_right, Category.assoc, Category.assoc,
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        ← Category.assoc, ← Category.assoc] at h
      have := mono_inr (Δ[0] : SSet.{u}) T
      exact (cancel_mono (lqInr Δ[0] T)).1 h
    rw [ha, CartesianMonoidalCategory.hom_ext b b' hb₁ hb₂]

/-- Every simplex of `Δ[1] ⊗ (Δ[0] ⋆ T)` factors through `arrowJoinK1 T` or `arrowJoinK2 T`. -/
private theorem arrowJoin_cover {T : SSet.{u}} {m : ℕ}
    (w : (Δ[m] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ lqJoin (Δ[0] : SSet.{u}) T) :
    (∃ u : (Δ[m] : SSet.{u}) ⟶ lqJoin (Δ[1] : SSet.{u}) T, u ≫ arrowJoinK1 T = w) ∨
      (∃ v : (Δ[m] : SSet.{u}) ⟶ lqJoin (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T),
        v ≫ arrowJoinK2 T = w) := by
  let α : (Δ[m] : SSet.{u}) ⟶ Δ[1] := w ≫ fst Δ[1] (lqJoin Δ[0] T)
  let σ : (Δ[m] : SSet.{u}) ⟶ lqJoin Δ[0] T := w ≫ snd Δ[1] (lqJoin Δ[0] T)
  have hw : lift α σ = w := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [α, σ]
  rw [← hw]
  suffices ∀ α' : (Δ[m] : SSet.{u}) ⟶ Δ[1],
      (∃ u, u ≫ arrowJoinK1 T = lift α' σ) ∨ (∃ v, v ≫ arrowJoinK2 T = lift α' σ) from this α
  refine sameColor_induction (fun k s _ ↦ ∀ α' : (Δ[k] : SSet.{u}) ⟶ Δ[1],
    (∃ u, u ≫ arrowJoinK1 T = lift α' s) ∨ (∃ v, v ≫ arrowJoinK2 T = lift α' s))
    ?_ ?_ ?_ σ σ rfl
  · intro k x _ α'
    left
    refine ⟨α' ≫ lqInl Δ[1] T, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, arrowJoinK1, CartesianMonoidalCategory.lift_fst,
        arrowJoinK1Fst_inl, Category.comp_id, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, Category.assoc, arrowJoinK1, CartesianMonoidalCategory.lift_snd,
        arrowJoinK1Snd, lqInl, lqJoinMap,
        LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (α' ≫ toPt Δ[1]) x, CartesianMonoidalCategory.lift_snd]
  · intro k y _ α'
    right
    refine ⟨lift α' y ≫ lqInr Δ[0] (Δ[1] ⊗ T), ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, arrowJoinK2, CartesianMonoidalCategory.lift_fst,
        arrowJoinK2Fst_inr, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, Category.assoc, arrowJoinK2, CartesianMonoidalCategory.lift_snd,
        arrowJoinK2Snd, lqInr, lqJoinMap,
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]
  · intro p q x _ y _ α'
    let φ : ⦋p + q + 1⦌ ⟶ ⦋1⦌ := stdSimplex.preimage α'
    have hφ : stdSimplex.map φ = α' := stdSimplex.map_preimage α'
    let cutIdx : Fin (⦋p + q + 1⦌.len + 1) := ⟨p, by change p < p + q + 1 + 1; omega⟩
    by_cases hp : φ.toOrderHom cutIdx = 0
    · right
      let β : (Δ[q] : SSet.{u}) ⟶ Δ[1] :=
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌) ≫ α'
      refine ⟨splice x (lift β y), ?_⟩
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, arrowJoinK2, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst]
        have hcomp : (LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).hom ≫
            (splice x (lift β y) ≫ arrowJoinK2Fst T) =
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).hom ≫ α' := by
          apply simplicialJoinStd_hom_ext
          · rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
              ← Category.assoc _ (LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).hom,
              LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
              ← Category.assoc, splice_left, Category.assoc, arrowJoinK2Fst_inl]
            rw [← hφ, ← stdSimplex.map_comp, ← stdSimplex.map_preimage x]
            change stdSimplex.map (stdSimplex.preimage x) ≫
                stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) =
              stdSimplex.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌ ≫ φ)
            rw [← stdSimplex.map_comp]
            congr 1
            ext i : 3
            have hi : (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom i ≤ cutIdx := by
              rw [AugmentedSimplexCategory.inl'_eval, Fin.le_iff_val_le_val]
              exact Nat.le_of_lt_succ i.isLt
            have hle := φ.toOrderHom.monotone hi
            rw [hp] at hle
            have hrhs : φ.toOrderHom ((AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom i) = 0 :=
              Fin.le_zero_iff.mp hle
            change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
              ((stdSimplex.preimage x).toOrderHom i) =
              φ.toOrderHom ((AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom i)
            have h0 : (stdSimplex.preimage x).toOrderHom i = 0 :=
              Fin.ext (Nat.lt_one_iff.mp ((stdSimplex.preimage x).toOrderHom i).isLt)
            rw [hrhs, h0]
            rfl
          · rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
              ← Category.assoc _ (LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).hom,
              LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
              ← Category.assoc, splice_right, Category.assoc, arrowJoinK2Fst_inr,
              CartesianMonoidalCategory.lift_fst]
        exact (cancel_epi (LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).hom).1 hcomp
      · rw [Category.assoc, arrowJoinK2, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd]
        dsimp only [splice, arrowJoinK2Snd, lqJoinMap]
        rw [Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp]
        congr 2
    · left
      have hp1 : φ.toOrderHom cutIdx = 1 := by
        rcases Fin.eq_zero_or_eq_succ (φ.toOrderHom cutIdx) with h | ⟨j, hj⟩
        · exact absurd h hp
        · rw [hj, Subsingleton.elim j 0]
          rfl
      let γ : (Δ[p] : SSet.{u}) ⟶ Δ[1] :=
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌) ≫ α'
      refine ⟨splice γ y, ?_⟩
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, arrowJoinK1, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst]
        have hcomp : (LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).hom ≫
            (splice γ y ≫ arrowJoinK1Fst T) =
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).hom ≫ α' := by
          apply simplicialJoinStd_hom_ext
          · rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
              ← Category.assoc _ (LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).hom,
              LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
              ← Category.assoc, splice_left, Category.assoc, arrowJoinK1Fst_inl, Category.comp_id]
          · rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
              ← Category.assoc _ (LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).hom,
              LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
              ← Category.assoc, splice_right, Category.assoc, arrowJoinK1Fst_inr]
            rw [← hφ, ← stdSimplex.map_comp, ← Category.assoc,
              ← stdSimplex.map_preimage (y ≫ toPt T)]
            change stdSimplex.map (stdSimplex.preimage (y ≫ toPt T)) ≫
              stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) =
              stdSimplex.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌ ≫ φ)
            rw [← stdSimplex.map_comp]
            congr 1
            ext j : 3
            have hj : cutIdx ≤ (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom j := by
              rw [AugmentedSimplexCategory.inr'_eval, Fin.le_iff_val_le_val]
              change p ≤ p + 1 + j.val
              omega
            have hge := φ.toOrderHom.monotone hj
            rw [hp1] at hge
            have hrhs : φ.toOrderHom ((AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom j) = 1 :=
              le_antisymm (Fin.le_last _) hge
            change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
              ((stdSimplex.preimage (y ≫ toPt T)).toOrderHom j) =
              φ.toOrderHom ((AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom j)
            have h0 : (stdSimplex.preimage (y ≫ toPt T)).toOrderHom j = 0 :=
              Fin.ext (Nat.lt_one_iff.mp ((stdSimplex.preimage (y ≫ toPt T)).toOrderHom j).isLt)
            rw [hrhs, h0]
            rfl
        exact (cancel_epi (LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).hom).1 hcomp
      · rw [Category.assoc, arrowJoinK1, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd]
        dsimp only [splice, arrowJoinK1Snd, lqJoinMap]
        rw [Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp]
        congr 2
        rw [CategoryTheory.prod_comp, Category.comp_id,
          stdSimplex.isTerminalObj₀.hom_ext (γ ≫ toPt Δ[1]) x]

/-- Overlap condition for the pushout square: whenever `u ≫ k₁ = v ≫ k₂`, the
common shadow `z = u ≫ k₁.2 = v ≫ k₂.2` lifts both `u` and `v`. -/
private theorem arrowJoin_overlap {T : SSet.{u}} {m : ℕ}
    {u : (Δ[m] : SSet.{u}) ⟶ lqJoin (Δ[1] : SSet.{u}) T}
    {v : (Δ[m] : SSet.{u}) ⟶ lqJoin (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T)}
    (h : u ≫ arrowJoinK1 T = v ≫ arrowJoinK2 T) :
    ∃ z : (Δ[m] : SSet.{u}) ⟶ lqJoin (Δ[0] : SSet.{u}) T,
      z ≫ arrowJoinJ1 T = u ∧ z ≫ arrowJoinJ2 T = v := by
  let z : (Δ[m] : SSet.{u}) ⟶ lqJoin Δ[0] T := u ≫ arrowJoinK1Snd T
  have hz : z = v ≫ arrowJoinK2Snd T := by
    simpa only [z, Category.assoc, arrowJoinK1, arrowJoinK2, CartesianMonoidalCategory.lift_snd] using
      congrArg (· ≫ snd (Δ[1] : SSet.{u}) (lqJoin Δ[0] T)) h
  have hf : u ≫ arrowJoinK1Fst T = v ≫ arrowJoinK2Fst T := by
    simpa only [Category.assoc, arrowJoinK1, arrowJoinK2, CartesianMonoidalCategory.lift_fst] using
      congrArg (· ≫ fst (Δ[1] : SSet.{u}) (lqJoin Δ[0] T)) h
  have hcol : z ≫ simplicialJoinColor Δ[0] T = u ≫ arrowJoinK1Fst T := by
    have h₁ : u ≫ arrowJoinK1Snd T ≫ color Δ[0] T = u ≫ color Δ[1] T :=
      congrArg (u ≫ ·) (simplicialJoinColor_naturality (toPt Δ[1]) (𝟙 T))
    have h₂ : v ≫ arrowJoinK2Snd T ≫ color Δ[0] T = v ≫ color Δ[0] (Δ[1] ⊗ T) :=
      congrArg (v ≫ ·) (simplicialJoinColor_naturality (𝟙 Δ[0]) (snd Δ[1] T))
    have hc : u ≫ color Δ[1] T = v ≫ color Δ[0] (Δ[1] ⊗ T) := by
      rw [← h₁, ← h₂, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ color Δ[0] T) hz
    let a := stdSimplex.preimage (z ≫ simplicialJoinColor Δ[0] T)
    let b := stdSimplex.preimage (u ≫ arrowJoinK1Fst T)
    have ha : stdSimplex.map a = z ≫ simplicialJoinColor Δ[0] T := stdSimplex.map_preimage _
    have hb : stdSimplex.map b = u ≫ arrowJoinK1Fst T := stdSimplex.map_preimage _
    rw [← ha, ← hb]
    congr 1
    ext i : 3
    let pt : (Δ[0] : SSet.{u}) ⟶ Δ[m] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)
    have hpt_a : pt ≫ z ≫ simplicialJoinColor Δ[0] T =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (a.toOrderHom i)) := by
      rw [← ha, ← stdSimplex.map_comp]
      rfl
    have hpt_b : pt ≫ u ≫ arrowJoinK1Fst T =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (b.toOrderHom i)) := by
      rw [← hb, ← stdSimplex.map_comp]
      rfl
    have hpt_u : pt ≫ u ≫ color Δ[1] T = pt ≫ z ≫ simplicialJoinColor Δ[0] T := by
      rw [← h₁, Category.assoc]
      rfl
    have hpt_v : pt ≫ v ≫ color Δ[0] (Δ[1] ⊗ T) = pt ≫ z ≫ simplicialJoinColor Δ[0] T := by
      rw [← hc, hpt_u]
    rcases Fin.eq_zero_or_eq_succ (a.toOrderHom i) with hi | ⟨j, hj⟩
    · have h0 : pt ≫ v ≫ color Δ[0] (Δ[1] ⊗ T) = endpoint Δ[0] 0 := by
        rw [hpt_v, hpt_a, hi]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
      obtain ⟨w, hw⟩ := pure_left (pt ≫ v) (by simpa only [Category.assoc] using h0)
      have hvb : pt ≫ u ≫ arrowJoinK1Fst T =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
        rw [hf, ← Category.assoc, hw, Category.assoc, arrowJoinK2Fst_inl,
          stdSimplex.isTerminalObj₀.hom_ext w (𝟙 Δ[0]), Category.id_comp]
        exact congrArg stdSimplex.map (by decide)
      have eq := stdSimplex.map_injective (hpt_b.symm.trans hvb)
      exact hi.trans (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) eq).symm
    · have hi : a.toOrderHom i = 1 := hj.trans (by rw [Subsingleton.elim j 0]; rfl)
      have h1 : pt ≫ u ≫ color Δ[1] T = endpoint Δ[0] 1 := by
        rw [hpt_u, hpt_a, hi]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
      obtain ⟨w, hw⟩ := pure_right (pt ≫ u) (by simpa only [Category.assoc] using h1)
      have hub : pt ≫ u ≫ arrowJoinK1Fst T =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
        rw [← Category.assoc, hw, Category.assoc, arrowJoinK1Fst_inr, ← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (w ≫ toPt T) (𝟙 Δ[0]), Category.id_comp]
        exact congrArg stdSimplex.map (by decide)
      have eq := stdSimplex.map_injective (hpt_b.symm.trans hub)
      exact hi.trans (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) eq).symm
  have hzk1 : (z ≫ arrowJoinJ1 T) ≫ arrowJoinK1 T = u ≫ arrowJoinK1 T := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, arrowJoinK1, CartesianMonoidalCategory.lift_fst,
        arrowJoinJ1_K1Fst, hcol]
    · simp only [Category.assoc, arrowJoinK1, CartesianMonoidalCategory.lift_snd,
        arrowJoinJ1_K1Snd, Category.comp_id, z]
  have hzk2 : (z ≫ arrowJoinJ2 T) ≫ arrowJoinK2 T = v ≫ arrowJoinK2 T := by
    rw [Category.assoc, ← (arrowJoin_commSq T).w, ← Category.assoc, hzk1, h]
  have := arrowJoinK1_mono T
  have := arrowJoinK2_mono T
  exact ⟨z, (cancel_mono (arrowJoinK1 T)).1 hzk1, (cancel_mono (arrowJoinK2 T)).1 hzk2⟩

private def arrowJoinPushoutVal {T : SSet.{u}}
    (s : PushoutCocone (arrowJoinJ1 T) (arrowJoinJ2 T)) (d : SimplexCategory)
    (w : stdSimplex.obj d ⟶ (Δ[1] : SSet.{u}) ⊗ lqJoin (Δ[0] : SSet.{u}) T) :
    s.pt.obj (op d) := by
  classical
  exact if h1 : ∃ u : stdSimplex.obj d ⟶ lqJoin (Δ[1] : SSet.{u}) T, u ≫ arrowJoinK1 T = w then
    SSet.yonedaEquiv (Classical.choose h1 ≫ s.inl)
  else
    SSet.yonedaEquiv
      (Classical.choose ((arrowJoin_cover (m := d.len) w).resolve_left h1) ≫ s.inr)

private theorem arrowJoinPushoutVal_left {T : SSet.{u}}
    (s : PushoutCocone (arrowJoinJ1 T) (arrowJoinJ2 T)) {d : SimplexCategory}
    (u : stdSimplex.obj d ⟶ lqJoin (Δ[1] : SSet.{u}) T) :
    arrowJoinPushoutVal s d (u ≫ arrowJoinK1 T) = SSet.yonedaEquiv (u ≫ s.inl) := by
  classical
  have h : ∃ u' : stdSimplex.obj d ⟶ lqJoin (Δ[1] : SSet.{u}) T,
      u' ≫ arrowJoinK1 T = u ≫ arrowJoinK1 T := ⟨u, rfl⟩
  unfold arrowJoinPushoutVal
  rw [dite_eq_left h]
  have := arrowJoinK1_mono T
  have heq : Classical.choose h = u := (cancel_mono (arrowJoinK1 T)).1 (Classical.choose_spec h)
  rw [heq]

private theorem arrowJoinPushoutVal_right {T : SSet.{u}}
    (s : PushoutCocone (arrowJoinJ1 T) (arrowJoinJ2 T)) {d : SimplexCategory}
    (v : stdSimplex.obj d ⟶ lqJoin (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T)) :
    arrowJoinPushoutVal s d (v ≫ arrowJoinK2 T) = SSet.yonedaEquiv (v ≫ s.inr) := by
  classical
  unfold arrowJoinPushoutVal
  by_cases h1 : ∃ u : stdSimplex.obj d ⟶ lqJoin (Δ[1] : SSet.{u}) T,
      u ≫ arrowJoinK1 T = v ≫ arrowJoinK2 T
  · rw [dite_eq_left h1]
    obtain ⟨z, hz₁, hz₂⟩ := arrowJoin_overlap (m := d.len) (Classical.choose_spec h1)
    rw [← hz₁, Category.assoc, s.condition, ← Category.assoc, hz₂]
  · rw [dite_eq_right h1]
    have := arrowJoinK2_mono T
    have h2 := (arrowJoin_cover (m := d.len) (v ≫ arrowJoinK2 T)).resolve_left h1
    have heq : Classical.choose h2 = v := (cancel_mono (arrowJoinK2 T)).1 (Classical.choose_spec h2)
    rw [heq]

private theorem arrowJoinPushoutVal_naturality {T : SSet.{u}}
    (s : PushoutCocone (arrowJoinJ1 T) (arrowJoinJ2 T)) {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e)
    (x : ((Δ[1] : SSet.{u}) ⊗ lqJoin (Δ[0] : SSet.{u}) T).obj d) :
    arrowJoinPushoutVal s e.unop
      (SSet.yonedaEquiv.symm (((Δ[1] : SSet.{u}) ⊗ lqJoin (Δ[0] : SSet.{u}) T).map f x)) =
    s.pt.map f (arrowJoinPushoutVal s d.unop (SSet.yonedaEquiv.symm x)) := by
  obtain ⟨⟨m⟩⟩ := d
  obtain ⟨⟨k⟩⟩ := e
  change arrowJoinPushoutVal s ⦋k⦌
      (SSet.yonedaEquiv.symm (((Δ[1] : SSet.{u}) ⊗ lqJoin (Δ[0] : SSet.{u}) T).map f.unop.op x)) =
    s.pt.map f.unop.op (arrowJoinPushoutVal s ⦋m⦌ (SSet.yonedaEquiv.symm x))
  rw [← SSet.yonedaEquiv_symm_naturality_left]
  generalize SSet.yonedaEquiv.symm x = w
  rcases arrowJoin_cover (m := m) w with ⟨u, rfl⟩ | ⟨v, rfl⟩
  · rw [← Category.assoc, arrowJoinPushoutVal_left, arrowJoinPushoutVal_left,
      Category.assoc, SSet.yonedaEquiv_naturality]
  · rw [← Category.assoc, arrowJoinPushoutVal_right, arrowJoinPushoutVal_right,
      Category.assoc, SSet.yonedaEquiv_naturality]

private def arrowJoinPushoutDesc {T : SSet.{u}}
    (s : PushoutCocone (arrowJoinJ1 T) (arrowJoinJ2 T)) :
    (Δ[1] : SSet.{u}) ⊗ lqJoin (Δ[0] : SSet.{u}) T ⟶ s.pt where
  app d := ↾fun x ↦ arrowJoinPushoutVal s d.unop (SSet.yonedaEquiv.symm x)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact arrowJoinPushoutVal_naturality s f x

/-- For every simplicial set `T`, `Δ[1] ⊗ (Δ[0] ⋆ T)` is the strict pushout of
`Δ[1] ⋆ T` and `Δ[0] ⋆ (Δ[1] ⊗ T)` along `Δ[0] ⋆ T`. -/
private theorem isPushout_arrowJoin (T : SSet.{u}) :
    IsPushout (arrowJoinJ1 T) (arrowJoinJ2 T) (arrowJoinK1 T) (arrowJoinK2 T) := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (arrowJoin_commSq T).w
    arrowJoinPushoutDesc (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_))
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    let u : stdSimplex.obj d.unop ⟶ lqJoin Δ[1] T := SSet.yonedaEquiv.symm x
    have hw : SSet.yonedaEquiv.symm ((arrowJoinK1 T).app d x) = u ≫ arrowJoinK1 T := by
      simp only [u, SSet.yonedaEquiv_symm_comp]
    show arrowJoinPushoutVal s d.unop (SSet.yonedaEquiv.symm ((arrowJoinK1 T).app d x)) =
      s.inl.app d x
    rw [hw, arrowJoinPushoutVal_left, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    let v : stdSimplex.obj d.unop ⟶ lqJoin Δ[0] (Δ[1] ⊗ T) := SSet.yonedaEquiv.symm x
    have hw : SSet.yonedaEquiv.symm ((arrowJoinK2 T).app d x) = v ≫ arrowJoinK2 T := by
      simp only [v, SSet.yonedaEquiv_symm_comp]
    show arrowJoinPushoutVal s d.unop (SSet.yonedaEquiv.symm ((arrowJoinK2 T).app d x)) =
      s.inr.app d x
    rw [hw, arrowJoinPushoutVal_right, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    let w : stdSimplex.obj d.unop ⟶ _ := SSet.yonedaEquiv.symm x
    show m.app d x = arrowJoinPushoutVal s d.unop w
    have hmx : m.app d x = SSet.yonedaEquiv (w ≫ m) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hmx]
    rcases arrowJoin_cover (m := d.unop.len) w with ⟨u, hu⟩ | ⟨v, hv⟩
    · rw [← hu, arrowJoinPushoutVal_left, Category.assoc, hm₁]
    · rw [← hv, arrowJoinPushoutVal_right, Category.assoc, hm₂]

/-- For `f : Fun(Δ¹, C)_0`, its uncurried vertex map `Δ[1] ⊗ Δ[0] ⟶ C` equals
`fst Δ[1] Δ[0] ≫ functorSimplicialSetVertexEquiv Δ[1] C f`. -/
private theorem uncurry_const_arrowVertex {C : SSet.{u}}
    (f : (functorSimplicialSet (Δ[1] : SSet.{u}) C) _⦋0⦌) :
    uncurry (SSet.const f : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) =
      fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        functorSimplicialSetVertexEquiv (Δ[1] : SSet.{u}) C f := by
  have hconst : (SSet.const f : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) =
      SSet.yonedaEquiv.symm f := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const (X := (ihom (Δ[1] : SSet.{u})).obj C) f).trans
      (Equiv.apply_symm_apply SSet.yonedaEquiv f).symm
  rw [hconst]
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  let iso : (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) ≅ (Δ[1] : SSet.{u}) :=
    (Iso.refl (Δ[1] : SSet.{u}) ⊗ᵢ e) ≪≫ ρ_ (Δ[1] : SSet.{u})
  have hiso : iso.hom = fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) := by
    change ((𝟙 (Δ[1] : SSet.{u})) ⊗ₘ e.hom) ≫ (ρ_ (Δ[1] : SSet.{u})).hom = fst _ _
    simp [CartesianMonoidalCategory.rightUnitor_hom]
  have hdef : functorSimplicialSetVertexEquiv (Δ[1] : SSet.{u}) C f =
      iso.inv ≫ uncurry (SSet.yonedaEquiv.symm f) := rfl
  rw [hdef, ← hiso, Iso.hom_inv_id_assoc]
  rfl

/-- Endpoint evaluation of a vertex `f` of `Fun(Δ¹, C)` matches restricting the
corresponding morphism `Δ[1] ⟶ C` along the matching face map. -/
private theorem const_arrowEndpoint_eq_delta_comp {C : SSet.{u}}
    (f : (functorSimplicialSet (Δ[1] : SSet.{u}) C) _⦋0⦌) (i : Fin 2) :
    (SSet.const ((arrowEndpoint C i).app (op ⦋0⦌) f) : (Δ[0] : SSet.{u}) ⟶ C) =
      (if i = 0 then stdSimplex.δ (1 : Fin 2) else stdSimplex.δ (0 : Fin 2)) ≫
        functorSimplicialSetVertexEquiv (Δ[1] : SSet.{u}) C f := by
  have h1 : (SSet.const ((arrowEndpoint C i).app (op ⦋0⦌) f) : (Δ[0] : SSet.{u}) ⟶ C) =
      (SSet.const f : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) ≫ arrowEndpoint C i :=
    (SSet.const_comp f (arrowEndpoint C i)).symm
  rw [h1, ← curry_uncurry (SSet.const f : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C),
    curry_arrowEndpoint, uncurry_const_arrowVertex, ← Category.assoc]
  congr 1
  fin_cases i
  · simp only [Fin.isValue, leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst]
    rw [stdSimplex.δ_one_eq_const]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
  · simp only [Fin.isValue, leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst]
    rw [stdSimplex.δ_zero_eq_const]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl

/-- The source-evaluation gap `Fun(Δ¹, E) ⟶ E ×_S Fun(Δ¹, S)` is a trivial Kan
fibration whenever `p : E ⟶ S` is a left fibration. -/
private def arrowSourceGap {E S : SSet.{u}} (p : E ⟶ S) :
    Over.mk ((ihom (Δ[1] : SSet.{u})).map p) ⟶
      (Over.pullback (arrowEndpoint S 0)).obj (Over.mk p) :=
  Over.homMk (pullback.lift (arrowEndpoint E 0) ((ihom (Δ[1] : SSet.{u})).map p)
    (arrowEndpoint_postcomp 0 p).symm) (pullback.lift_snd ..)

set_option backward.isDefEq.respectTransparency false in
private theorem trivialKanFibrations_arrowSourceGap {E S : SSet.{u}} (p : E ⟶ S)
    (hp : leftFibrations p) : trivialKanFibrations (arrowSourceGap p).left := by
  let i := stdSimplex.δ.{u} (1 : Fin 2)
  let P := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  have h := rlp_monomorphisms_internalHomComparison_of_leftAnodyne
    leftAnodyneExtensions_initialEndpoint hp P
  let sq : IsPullback (P.fst ≫ pointCotensorNatIso.hom.app E) P.snd p
      (arrowEndpoint S 0) := P.isPullback.of_iso (Iso.refl _) (pointCotensorNatIso.app E)
    (Iso.refl _) (pointCotensorNatIso.app S) (by simp) (by simp)
    (pointCotensorNatIso.hom.naturality p) (by
      change (pre i).app S ≫ pointCotensorNatIso.hom.app S = 𝟙 _ ≫ _
      rw [Category.id_comp]
      exact (sourceEndpoint_eq_pre S).symm)
  let e := sq.isoPullback
  have eq : P.π ≫ e.hom = (arrowSourceGap p).left := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, P.π_fst_assoc]
      erw [pullback.lift_fst]
      exact (sourceEndpoint_eq_pre E).symm
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd]
      change P.π ≫ P.snd ≫ 𝟙 _ = _
      rw [Category.comp_id, P.π_snd]
      erw [pullback.lift_snd]
      rfl
  rw [← eq]
  change SSet.modelCategoryQuillen.I.rlp _
  rw [← SSet.rlp_monomorphisms]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ h (rlp_of_isIso _ _)

private theorem trivialKanFibrations_simplicialUndercategoryChange_rightAnodyne
    {A B C : SSet.{u}} [C.Quasicategory] (k : A ⟶ B) (hk : IsRightAnodyne k)
    (p : B ⟶ C) {r : A ⟶ C} (h : k ≫ p ≫ 𝟙 C = r) :
    trivialKanFibrations (simplicialUndercategoryChange p k (𝟙 C) h) := by
  subst h
  simpa only [Category.comp_id] using
    trivialKanFibrations_simplicialUndercategoryRestrict k hk p

private theorem isLeftFibration_simplicialUndercategoryChange_mono
    {A B C : SSet.{u}} [C.Quasicategory] (k : A ⟶ B) [Mono k]
    (p : B ⟶ C) {r : A ⟶ C} (h : k ≫ p ≫ 𝟙 C = r) :
    IsLeftFibration (simplicialUndercategoryChange p k (𝟙 C) h) := by
  subst h
  simpa only [Category.comp_id] using
    isLeftFibration_simplicialUndercategoryRestrict k p

/-! Bridge wrappers expressing the join-product pushout directly in terms of
`HigherToposTheory.simplicialJoin` so `exists_arrowUndercategoryPullback` never
mixes the two `rfl`-equal join presentations. -/

private abbrev httArrowJoinJ1 (T : SSet.{u}) :
    simplicialJoin (Δ[0] : SSet.{u}) T ⟶ simplicialJoin (Δ[1] : SSet.{u}) T :=
  simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 T)

private abbrev httArrowJoinJ2 (T : SSet.{u}) :
    simplicialJoin (Δ[0] : SSet.{u}) T ⟶ simplicialJoin (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T) :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ leftCylinderEndpoint 1 T)

private abbrev httArrowJoinK1 (T : SSet.{u}) :
    simplicialJoin (Δ[1] : SSet.{u}) T ⟶
      (Δ[1] : SSet.{u}) ⊗ simplicialJoin (Δ[0] : SSet.{u}) T :=
  arrowJoinK1 T

private abbrev httArrowJoinK2 (T : SSet.{u}) :
    simplicialJoin (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T) ⟶
      (Δ[1] : SSet.{u}) ⊗ simplicialJoin (Δ[0] : SSet.{u}) T :=
  arrowJoinK2 T

private theorem httArrowJoinK1_inl (T : SSet.{u}) :
    simplicialJoinInl (Δ[1] : SSet.{u}) T ≫ httArrowJoinK1 T =
      lift (𝟙 (Δ[1] : SSet.{u})) (toPt (Δ[1] : SSet.{u})) ≫
        ((Δ[1] : SSet.{u}) ◁ simplicialJoinInl (Δ[0] : SSet.{u}) T) :=
  arrowJoinK1_inl T

private theorem httArrowJoinK1_inr (T : SSet.{u}) :
    simplicialJoinInr (Δ[1] : SSet.{u}) T ≫ httArrowJoinK1 T =
      leftCylinderEndpoint 1 T ≫ ((Δ[1] : SSet.{u}) ◁ simplicialJoinInr (Δ[0] : SSet.{u}) T) :=
  arrowJoinK1_inr T

private theorem httArrowJoinK2_inl (T : SSet.{u}) :
    simplicialJoinInl (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T) ≫ httArrowJoinK2 T =
      lift (stdSimplex.δ (1 : Fin 2)) (𝟙 (Δ[0] : SSet.{u})) ≫
        ((Δ[1] : SSet.{u}) ◁ simplicialJoinInl (Δ[0] : SSet.{u}) T) :=
  arrowJoinK2_inl T

private theorem httArrowJoinK2_inr (T : SSet.{u}) :
    simplicialJoinInr (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T) ≫ httArrowJoinK2 T =
      (Δ[1] : SSet.{u}) ◁ simplicialJoinInr (Δ[0] : SSet.{u}) T :=
  arrowJoinK2_inr T

private theorem httArrowJoin_commSq (T : SSet.{u}) :
    CommSq (httArrowJoinJ1 T) (httArrowJoinJ2 T) (httArrowJoinK1 T) (httArrowJoinK2 T) :=
  arrowJoin_commSq T

private theorem httArrowJoinK1_naturality {T T' : SSet.{u}} (g : T ⟶ T') :
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ g) ≫ httArrowJoinK1 T' =
      httArrowJoinK1 T ≫
        ((Δ[1] : SSet.{u}) ◁ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g)) :=
  arrowJoinK1_naturality g

private theorem httArrowJoinK2_naturality {T T' : SSet.{u}} (g : T ⟶ T') :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ((Δ[1] : SSet.{u}) ◁ g)) ≫ httArrowJoinK2 T' =
      httArrowJoinK2 T ≫
        ((Δ[1] : SSet.{u}) ◁ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g)) :=
  arrowJoinK2_naturality g

private theorem isPushout_httArrowJoin (T : SSet.{u}) :
    IsPushout (httArrowJoinJ1 T) (httArrowJoinJ2 T) (httArrowJoinK1 T) (httArrowJoinK2 T) :=
  isPushout_arrowJoin T

/-- The strict pullback square of left fibrations over `Fun(Δ¹, C)` from the
proof of HTT Lemma 5.3.4.9:
`Fun(Δ¹, C)_{f/} ≅ (Fun(Δ¹, C) ×_{ev₁} C_{f/}) ×_{Fun(Δ¹, C) ×_{ev₁} C_{C₀/}} Fun(Δ¹, C_{C₀/})`. -/
private theorem exists_arrowUndercategoryPullback {C : SSet.{u}}
    (f : (functorSimplicialSet (Δ[1] : SSet.{u}) C) _⦋0⦌) :
    let A := (ihom (Δ[1] : SSet.{u})).obj C
    let fm : (Δ[1] : SSet.{u}) ⟶ C := functorSimplicialSetVertexEquiv (Δ[1] : SSet.{u}) C f
    let c₀ : C _⦋0⦌ := (arrowEndpoint C 0).app (op ⦋0⦌) f
    let P : Over A := Over.mk (simplicialUndercategoryProjection (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A))
    let X : Over A := (Over.pullback (arrowEndpoint C 1)).obj
      (Over.mk (simplicialUndercategoryProjection fm))
    let Y : Over A := Over.mk ((ihom (Δ[1] : SSet.{u})).map
      (simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C)))
    let Z : Over A := (Over.pullback (arrowEndpoint C 1)).obj
      (Over.mk (simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C)))
    ∃ (t : P ⟶ X) (l : P ⟶ Y) (r : X ⟶ Z) (b : Y ⟶ Z),
      IsPullback t l r b ∧
      r = (Over.pullback (arrowEndpoint C 1)).map
        (Over.homMk (simplicialUndercategoryChange fm (stdSimplex.δ (1 : Fin 2)) (𝟙 C)
          (by rw [Category.comp_id]; exact (const_arrowEndpoint_eq_delta_comp f 0).symm))
          (by
            change simplicialUndercategoryChange fm (stdSimplex.δ (1 : Fin 2)) (𝟙 C) _ ≫
              simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C) =
              simplicialUndercategoryProjection fm
            rw [simplicialUndercategoryChange_projection, Category.comp_id])) := by
  intro A fm c₀ P X Y Z
  have hc₀ : stdSimplex.δ (1 : Fin 2) ≫ fm ≫ 𝟙 C = SSet.const c₀ := by
    rw [Category.comp_id]
    exact (const_arrowEndpoint_eq_delta_comp f 0).symm
  let rBase : Over.mk (simplicialUndercategoryProjection fm) ⟶
      Over.mk (simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C)) :=
    Over.homMk (simplicialUndercategoryChange fm (stdSimplex.δ (1 : Fin 2)) (𝟙 C) hc₀)
      (by
        change simplicialUndercategoryChange fm (stdSimplex.δ (1 : Fin 2)) (𝟙 C) hc₀ ≫
          simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C) =
          simplicialUndercategoryProjection fm
        rw [simplicialUndercategoryChange_projection, Category.comp_id])
  let r : X ⟶ Z := (Over.pullback (arrowEndpoint C 1)).map rBase
  let b : Y ⟶ Z :=
    Over.homMk (pullback.lift
      (arrowEndpoint (simplicialUndercategory (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C)) 1)
      Y.hom (arrowEndpoint_postcomp 1 _).symm) (pullback.lift_snd ..)
  let αP : (Δ[1] : SSet.{u}) ⊗ simplicialJoin (Δ[0] : SSet.{u}) P.left ⟶ C :=
    uncurry (simplicialUndercategoryHomEquiv (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A) P.left
      (𝟙 P.left)).val
  have hαP_inl : ((Δ[1] : SSet.{u}) ◁ simplicialJoinInl (Δ[0] : SSet.{u}) P.left) ≫ αP =
      fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ fm := by
    dsimp only [αP]
    rw [← uncurry_natural_left, (simplicialUndercategoryHomEquiv _ _ _).property]
    exact uncurry_const_arrowVertex f
  have hαP_inr : ((Δ[1] : SSet.{u}) ◁ simplicialJoinInr (Δ[0] : SSet.{u}) P.left) ≫ αP =
      uncurry P.hom := by
    dsimp only [αP]
    rw [← uncurry_natural_left, ← simplicialUndercategoryProjection_homEquiv, Category.id_comp]
    rfl
  let tFst : P.left ⟶ simplicialUndercategory fm :=
    (simplicialUndercategoryHomEquiv fm P.left).symm ⟨httArrowJoinK1 P.left ≫ αP, by
      rw [← Category.assoc, httArrowJoinK1_inl, Category.assoc, hαP_inl, ← Category.assoc,
        CartesianMonoidalCategory.lift_fst, Category.id_comp]⟩
  have htFst_proj : tFst ≫ simplicialUndercategoryProjection fm = P.hom ≫ arrowEndpoint C 1 := by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, ← Category.assoc,
      httArrowJoinK1_inr, Category.assoc, hαP_inr,
      ← curry_arrowEndpoint 1 (uncurry P.hom), curry_uncurry]
  let t : P ⟶ X := Over.homMk (pullback.lift tFst P.hom htFst_proj) (pullback.lift_snd ..)
  let lUncurry : (Δ[1] : SSet.{u}) ⊗ P.left ⟶
      simplicialUndercategory (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C) :=
    (simplicialUndercategoryHomEquiv (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C) _).symm
      ⟨httArrowJoinK2 P.left ≫ αP, by
        rw [← Category.assoc, httArrowJoinK2_inl, Category.assoc, hαP_inl, ← Category.assoc,
          CartesianMonoidalCategory.lift_fst, ← Category.comp_id fm, hc₀]⟩
  have hl_proj : curry lUncurry ≫ Y.hom = P.hom := by
    apply (ihom.adjunction (Δ[1] : SSet.{u})).homEquiv _ _ |>.symm.injective
    change uncurry (curry lUncurry ≫ (ihom (Δ[1] : SSet.{u})).map
      (simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C))) = uncurry P.hom
    rw [uncurry_natural_right, uncurry_curry, simplicialUndercategoryProjection_homEquiv,
      Equiv.apply_symm_apply, ← Category.assoc, httArrowJoinK2_inr, hαP_inr]
  let l : P ⟶ Y := Over.homMk (curry lUncurry) hl_proj
  have hcomm : t ≫ r = l ≫ b := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [Over.comp_left, t, r, l, b, Over.homMk_left, Over.pullback_map_left,
        Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, rBase]
      apply (simplicialUndercategoryHomEquiv (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C) P.left).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change, Category.comp_id,
        Equiv.apply_symm_apply, curry_arrowEndpoint 1 lUncurry,
        simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply,
        ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ αP) (httArrowJoin_commSq P.left).w
    · exact (t ≫ r).w.trans (l ≫ b).w.symm
  have htFst_comp : ∀ {T : SSet.{u}} (m : T ⟶ P.left),
      (simplicialUndercategoryHomEquiv fm T (m ≫ tFst)).val =
        httArrowJoinK1 T ≫
          uncurry (simplicialUndercategoryHomEquiv (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A) T m).val := by
    intro T m
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply,
      ← Category.assoc, httArrowJoinK1_naturality, Category.assoc]
    dsimp only [αP]
    rw [← uncurry_natural_left, ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id]
  have hl_comp : ∀ {T : SSet.{u}} (m : T ⟶ P.left),
      (simplicialUndercategoryHomEquiv (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C)
        ((Δ[1] : SSet.{u}) ⊗ T) (uncurry (m ≫ curry lUncurry))).val =
        httArrowJoinK2 T ≫
          uncurry (simplicialUndercategoryHomEquiv (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A) T m).val := by
    intro T m
    rw [uncurry_natural_left, uncurry_curry, simplicialUndercategoryHomEquiv_naturality,
      Equiv.apply_symm_apply, ← Category.assoc, httArrowJoinK2_naturality, Category.assoc]
    dsimp only [αP]
    rw [← uncurry_natural_left, ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id]
  have hs_data : ∀ (s : PullbackCone r.left b.left),
      let T := s.pt
      let uFst : T ⟶ simplicialUndercategory fm :=
        s.fst ≫ pullback.fst (Over.mk (simplicialUndercategoryProjection fm)).hom (arrowEndpoint C 1)
      let uExt : simplicialJoin (Δ[1] : SSet.{u}) T ⟶ C :=
        (simplicialUndercategoryHomEquiv fm T uFst).val
      let vExt : simplicialJoin (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T) ⟶ C :=
        (simplicialUndercategoryHomEquiv (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C) _
          (uncurry s.snd)).val
      httArrowJoinJ1 T ≫ uExt = httArrowJoinJ2 T ≫ vExt := by
    intro s T uFst uExt vExt
    have hfst := congrArg (· ≫ pullback.fst
      (Over.mk (simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C))).hom
      (arrowEndpoint C 1)) s.condition
    simp only [Category.assoc, r, b, Over.homMk_left, Over.pullback_map_left, pullback.lift_fst] at hfst
    have hfst' : uFst ≫ rBase.left = s.snd ≫
        arrowEndpoint (simplicialUndercategory (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C)) 1 := by
      simpa only [uFst, Category.assoc] using hfst
    have he := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv
      (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C) T k).val) hfst'
    simp only [rBase, Over.homMk_left] at he
    rw [simplicialUndercategoryHomEquiv_change, Category.comp_id] at he
    rw [← curry_uncurry s.snd, curry_arrowEndpoint,
      simplicialUndercategoryHomEquiv_naturality (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C)
        (leftCylinderEndpoint 1 T) (uncurry s.snd)] at he
    exact he
  let liftCone : ∀ (s : PullbackCone r.left b.left), s.pt ⟶ P.left := fun s ↦
    let T := s.pt
    let uFst : T ⟶ simplicialUndercategory fm :=
      s.fst ≫ pullback.fst (Over.mk (simplicialUndercategoryProjection fm)).hom (arrowEndpoint C 1)
    let uExt : simplicialJoin (Δ[1] : SSet.{u}) T ⟶ C :=
      (simplicialUndercategoryHomEquiv fm T uFst).val
    let vExt : simplicialJoin (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ T) ⟶ C :=
      (simplicialUndercategoryHomEquiv (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C) _
        (uncurry s.snd)).val
    let αExt : (Δ[1] : SSet.{u}) ⊗ simplicialJoin (Δ[0] : SSet.{u}) T ⟶ C :=
      (isPushout_httArrowJoin T).isColimit.desc (PushoutCocone.mk uExt vExt (hs_data s))
    have hα₁ : httArrowJoinK1 T ≫ αExt = uExt :=
      (isPushout_httArrowJoin T).isColimit.fac (PushoutCocone.mk uExt vExt (hs_data s))
        WalkingSpan.left
    have hα_inl : simplicialJoinInl (Δ[0] : SSet.{u}) T ≫ curry αExt =
        (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A) := by
      apply (ihom.adjunction (Δ[1] : SSet.{u})).homEquiv _ _ |>.symm.injective
      change uncurry (simplicialJoinInl (Δ[0] : SSet.{u}) T ≫ curry αExt) =
        uncurry (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A)
      rw [uncurry_natural_left, uncurry_curry, uncurry_const_arrowVertex]
      let iso : (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) ≅ (Δ[1] : SSet.{u}) :=
        { hom := fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u})
          inv := lift (𝟙 (Δ[1] : SSet.{u})) (toPt (Δ[1] : SSet.{u}))
          hom_inv_id := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          inv_hom_id := by simp }
      have hinv : iso.inv ≫ ((Δ[1] : SSet.{u}) ◁ simplicialJoinInl Δ[0] T) ≫ αExt = fm := by
        change lift (𝟙 Δ[1]) (toPt Δ[1]) ≫
          ((Δ[1] : SSet.{u}) ◁ simplicialJoinInl Δ[0] T) ≫ αExt = fm
        rw [← Category.assoc, ← httArrowJoinK1_inl, Category.assoc, hα₁]
        exact (simplicialUndercategoryHomEquiv fm T uFst).property
      calc ((Δ[1] : SSet.{u}) ◁ simplicialJoinInl Δ[0] T) ≫ αExt
          = 𝟙 _ ≫ ((Δ[1] : SSet.{u}) ◁ simplicialJoinInl Δ[0] T) ≫ αExt := (Category.id_comp _).symm
        _ = (iso.hom ≫ iso.inv) ≫ ((Δ[1] : SSet.{u}) ◁ simplicialJoinInl Δ[0] T) ≫ αExt := by
            rw [iso.hom_inv_id]
        _ = iso.hom ≫ iso.inv ≫ ((Δ[1] : SSet.{u}) ◁ simplicialJoinInl Δ[0] T) ≫ αExt :=
            Category.assoc _ _ _
        _ = fst Δ[1] Δ[0] ≫ fm := by rw [hinv]
    (simplicialUndercategoryHomEquiv (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A) T).symm
      ⟨curry αExt, hα_inl⟩
  have hlift_val : ∀ (s : PullbackCone r.left b.left),
      uncurry (simplicialUndercategoryHomEquiv (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A) s.pt
        (liftCone s)).val =
      (isPushout_httArrowJoin s.pt).isColimit.desc
        (PushoutCocone.mk
          (simplicialUndercategoryHomEquiv fm s.pt
            (s.fst ≫ pullback.fst (Over.mk (simplicialUndercategoryProjection fm)).hom
              (arrowEndpoint C 1))).val
          (simplicialUndercategoryHomEquiv (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C) _
            (uncurry s.snd)).val
          (hs_data s)) := by
    intro s
    dsimp only [liftCone]
    rw [Equiv.apply_symm_apply]
    exact uncurry_curry _
  refine ⟨t, l, r, b, ?_, rfl⟩
  apply IsPullback.of_isLimit (c := PullbackCone.mk t l hcomm)
  refine Limits.isLimitOfReflects (Over.forget A) ?_
  refine (PullbackCone.isLimitMapConeEquiv (PullbackCone.mk t l hcomm)
    (CategoryTheory.Over.forget A)).symm ?_
  refine PullbackCone.IsLimit.mk (congrArg Over.Hom.left hcomm) liftCone
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_)
  · have hs_proj : s.fst ≫ X.hom = s.snd ≫ Y.hom := by
      have hsnd := congrArg (· ≫ pullback.snd
        (Over.mk (simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C))).hom
        (arrowEndpoint C 1)) s.condition
      simpa only [Category.assoc, r, b, Over.homMk_left, Over.pullback_map_left, pullback.lift_snd,
        Over.pullback_obj_hom, X, Y] using hsnd
    apply pullback.hom_ext
    · simp only [t, Over.homMk_left, Category.assoc, pullback.lift_fst]
      apply (simplicialUndercategoryHomEquiv fm s.pt).injective
      apply Subtype.ext
      rw [htFst_comp, hlift_val]
      exact (isPushout_httArrowJoin s.pt).isColimit.fac _ WalkingSpan.left
    · simp only [t, Over.homMk_left, Category.assoc, pullback.lift_snd]
      change liftCone s ≫ P.hom = s.fst ≫ X.hom
      rw [hs_proj]
      apply (ihom.adjunction (Δ[1] : SSet.{u})).homEquiv _ _ |>.symm.injective
      have hproj : liftCone s ≫ P.hom =
          simplicialJoinInr (Δ[0] : SSet.{u}) s.pt ≫
            (simplicialUndercategoryHomEquiv (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A) s.pt
              (liftCone s)).val :=
        simplicialUndercategoryProjection_homEquiv (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A)
          (liftCone s)
      change uncurry (liftCone s ≫ P.hom) =
        uncurry (s.snd ≫ (ihom Δ[1]).map (simplicialUndercategoryProjection (SSet.const c₀)))
      rw [hproj, uncurry_natural_left, hlift_val, uncurry_natural_right,
        simplicialUndercategoryProjection_homEquiv, ← httArrowJoinK2_inr]
      exact (Category.assoc _ _ _).trans (congrArg (simplicialJoinInr _ _ ≫ ·)
        ((isPushout_httArrowJoin s.pt).isColimit.fac _ WalkingSpan.right))
  · apply (ihom.adjunction (Δ[1] : SSet.{u})).homEquiv _ _ |>.symm.injective
    change uncurry (liftCone s ≫ curry lUncurry) = uncurry s.snd
    apply (simplicialUndercategoryHomEquiv (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C) _).injective
    apply Subtype.ext
    rw [hl_comp, hlift_val]
    exact (isPushout_httArrowJoin s.pt).isColimit.fac _ WalkingSpan.right
  · apply (simplicialUndercategoryHomEquiv (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A) s.pt).injective
    apply Subtype.ext
    apply (ihom.adjunction (Δ[1] : SSet.{u})).homEquiv _ _ |>.symm.injective
    change uncurry (simplicialUndercategoryHomEquiv (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A) s.pt
        (m : s.pt ⟶ simplicialUndercategory (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A))).val =
      uncurry (simplicialUndercategoryHomEquiv (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A) s.pt
        (liftCone s)).val
    rw [hlift_val]
    apply (isPushout_httArrowJoin s.pt).isColimit.uniq (PushoutCocone.mk _ _ (hs_data s))
    have h1 : m ≫ tFst = s.fst ≫
        pullback.fst (Over.mk (simplicialUndercategoryProjection fm)).hom (arrowEndpoint C 1) := by
      have h := congrArg (· ≫ pullback.fst
        (Over.mk (simplicialUndercategoryProjection fm)).hom (arrowEndpoint C 1)) hm₁
      simpa only [t, Over.homMk_left, Category.assoc, pullback.lift_fst] using h
    have hl1 : httArrowJoinK1 s.pt ≫
          uncurry (simplicialUndercategoryHomEquiv (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A) s.pt
            (m : s.pt ⟶ simplicialUndercategory (SSet.const f : (Δ[0] : SSet.{u}) ⟶ A))).val =
        (simplicialUndercategoryHomEquiv fm s.pt
          (s.fst ≫ pullback.fst (Over.mk (simplicialUndercategoryProjection fm)).hom
            (arrowEndpoint C 1))).val := by
      rw [← htFst_comp m, h1]
    rintro (_ | _ | _)
    · change (httArrowJoinJ1 s.pt ≫ httArrowJoinK1 s.pt) ≫ _ = httArrowJoinJ1 s.pt ≫ _
      rw [Category.assoc, hl1]
    · exact hl1
    · change httArrowJoinK2 s.pt ≫ _ = _
      have h2 : uncurry (m ≫ curry lUncurry) = uncurry s.snd := congrArg uncurry hm₂
      rw [← hl_comp m, h2]
      rfl

end ArrowUndercategoryPullback

/-! ### HTT Lemma 5.3.4.9 -/

/-- **HTT Lemma 5.3.4.9** (vertex form). Let `κ` be a regular cardinal, let `C`
be an `∞`-category admitting small `κ`-filtered colimits, and let `f` be an
object of `Fun(Δ¹, C)` whose source and target vertices are `κ`-compact in `C`.
Then `f` is a `κ`-compact object of `Fun(Δ¹, C)`. -/
theorem isKappaCompactObject_arrow_of_endpoints {C : SSet.{u}} {κ : Cardinal.{v}}
    (f : (functorSimplicialSet (Δ[1] : SSet.{u}) C) _⦋0⦌)
    (h0 : IsKappaCompactObject.{u, v, w} κ ((arrowEndpoint C 0).app (op ⦋0⦌) f))
    (h1 : IsKappaCompactObject.{u, v, w} κ ((arrowEndpoint C 1).app (op ⦋0⦌) f)) :
    IsKappaCompactObject.{u, v, w} κ f := by
  let hC : HasSmallKappaFilteredColimits.{u, v, w} C κ := h0.1
  let : C.Quasicategory := hC.quasicategory
  let A := functorSimplicialSet (Δ[1] : SSet.{u}) C
  let fm : (Δ[1] : SSet.{u}) ⟶ C := functorSimplicialSetVertexEquiv (Δ[1] : SSet.{u}) C f
  let c₀ : C _⦋0⦌ := (arrowEndpoint C 0).app (op ⦋0⦌) f
  let c₁ : C _⦋0⦌ := (arrowEndpoint C 1).app (op ⦋0⦌) f
  have hc₀_lf : IsKappaCompactLeftFibration.{u, v, w} κ
      (Over.mk (simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C))) :=
    (isKappaCompactObject_iff_isKappaCompactLeftFibration c₀).1 h0
  have hc₁_lf : IsKappaCompactLeftFibration.{u, v, w} κ
      (Over.mk (simplicialUndercategoryProjection (SSet.const c₁ : (Δ[0] : SSet.{u}) ⟶ C))) :=
    (isKappaCompactObject_iff_isKappaCompactLeftFibration c₁).1 h1
  have hev0 : IsSmallKappaContinuous.{u, v, w} (arrowEndpoint C 0) κ :=
    isSmallKappaContinuous_arrowEndpoint C 0 hC
  have hev1 : IsSmallKappaContinuous.{u, v, w} (arrowEndpoint C 1) κ :=
    isSmallKappaContinuous_arrowEndpoint C 1 hC
  -- `Z = Fun(Δ¹, C) ×_{ev₁} C_{c₀/}` is `κ`-compact by Lemma 5.3.4.8(2).
  have hZ : IsKappaCompactLeftFibration.{u, v, w} κ
      ((Over.pullback (arrowEndpoint C 1)).obj
        (Over.mk (simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C)))) :=
    hc₀_lf.baseChange hev1
  -- `C_{fm/} → C_{c₁/}` is a trivial Kan fibration, hence a covariant equivalence,
  -- so `C_{fm/}` and its base change `X = Fun(Δ¹, C) ×_{ev₁} C_{fm/}` are `κ`-compact.
  have hfm_lf : IsKappaCompactLeftFibration.{u, v, w} κ
      (Over.mk (simplicialUndercategoryProjection fm)) := by
    have hc₁_eq : stdSimplex.δ (0 : Fin 2) ≫ fm ≫ 𝟙 C = SSet.const c₁ := by
      rw [Category.comp_id]
      exact (const_arrowEndpoint_eq_delta_comp f 1).symm
    let q : Over.mk (simplicialUndercategoryProjection fm) ⟶
        Over.mk (simplicialUndercategoryProjection (SSet.const c₁ : (Δ[0] : SSet.{u}) ⟶ C)) :=
      Over.homMk (simplicialUndercategoryChange fm (stdSimplex.δ (0 : Fin 2)) (𝟙 C) hc₁_eq)
        (by
          change simplicialUndercategoryChange fm (stdSimplex.δ (0 : Fin 2)) (𝟙 C) hc₁_eq ≫
            simplicialUndercategoryProjection (SSet.const c₁ : (Δ[0] : SSet.{u}) ⟶ C) =
            simplicialUndercategoryProjection fm
          rw [simplicialUndercategoryChange_projection, Category.comp_id])
    have hq_triv : trivialKanFibrations q.left :=
      trivialKanFibrations_simplicialUndercategoryChange_rightAnodyne (stdSimplex.δ (0 : Fin 2))
        ((isRightAnodyne_iff_rightAnodyneExtensions _).2 rightAnodyneExtensions_terminalEndpoint)
        fm hc₁_eq
    have hq_cov : covariantHEquivalences C q :=
      covariantHEquivalences_of_rlp_monomorphisms q
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hq_triv)
    have hl_fm : leftFibrations (simplicialUndercategoryProjection fm) :=
      (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection fm)
    have hz : LeftFibrationCovariantZigzag
        (Over.mk (simplicialUndercategoryProjection fm))
        (Over.mk (simplicialUndercategoryProjection (SSet.const c₁ : (Δ[0] : SSet.{u}) ⟶ C))) :=
      Relation.EqvGen.rel _ _ ⟨hl_fm, hc₁_lf.2.1, q, hq_cov⟩
    exact (hz.isKappaCompactLeftFibration_iff hl_fm hc₁_lf.2.1).2 hc₁_lf
  have hX : IsKappaCompactLeftFibration.{u, v, w} κ
      ((Over.pullback (arrowEndpoint C 1)).obj
        (Over.mk (simplicialUndercategoryProjection fm))) :=
    hfm_lf.baseChange hev1
  -- `Y = Fun(Δ¹, C_{c₀/}) → Fun(Δ¹, C) ×_{ev₀} C_{c₀/}` is a trivial Kan fibration,
  -- hence a covariant equivalence, so `Y` is `κ`-compact.
  have hY : IsKappaCompactLeftFibration.{u, v, w} κ
      (Over.mk ((ihom (Δ[1] : SSet.{u})).map
        (simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C)))) := by
    have hY₀ : IsKappaCompactLeftFibration.{u, v, w} κ
        ((Over.pullback (arrowEndpoint C 0)).obj
          (Over.mk (simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C)))) :=
      hc₀_lf.baseChange hev0
    let gap := arrowSourceGap (simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C))
    have hgap_triv : trivialKanFibrations gap.left :=
      trivialKanFibrations_arrowSourceGap _ hc₀_lf.2.1
    have hgap_cov : covariantHEquivalences A gap :=
      covariantHEquivalences_of_rlp_monomorphisms gap
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hgap_triv)
    have hl_Y : leftFibrations ((ihom (Δ[1] : SSet.{u})).map
        (simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C))) :=
      leftFibrations_ihom_map Δ[1] hc₀_lf.2.1
    have hz : LeftFibrationCovariantZigzag
        (Over.mk ((ihom (Δ[1] : SSet.{u})).map
          (simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C))))
        ((Over.pullback (arrowEndpoint C 0)).obj
          (Over.mk (simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C)))) :=
      Relation.EqvGen.rel _ _ ⟨hl_Y, hY₀.2.1, gap, hgap_cov⟩
    exact (hz.isKappaCompactLeftFibration_iff hl_Y hY₀.2.1).2 hY₀
  -- Assemble via the strict pullback square and left-fibration leg `r`.
  obtain ⟨t, l, r, b, hpb, hr⟩ := exists_arrowUndercategoryPullback f
  have hr_left : leftFibrations r.left := by
    rw [hr]
    have hres : leftFibrations (Over.homMk
        (simplicialUndercategoryChange fm (stdSimplex.δ (1 : Fin 2)) (𝟙 C)
          (by rw [Category.comp_id]; exact (const_arrowEndpoint_eq_delta_comp f 0).symm))
        (by
          change simplicialUndercategoryChange fm (stdSimplex.δ (1 : Fin 2)) (𝟙 C) _ ≫
            simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C) =
            simplicialUndercategoryProjection fm
          rw [simplicialUndercategoryChange_projection, Category.comp_id]) :
        Over.mk (simplicialUndercategoryProjection fm) ⟶
          Over.mk (simplicialUndercategoryProjection (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ C))).left :=
      (isLeftFibration_iff_leftFibrations _).1
        (isLeftFibration_simplicialUndercategoryChange_mono (stdSimplex.δ (1 : Fin 2)) fm _)
    exact leftFibrations.of_isPullback (overPullbackMap_isPullback (arrowEndpoint C 1) _).flip hres
  exact (isKappaCompactObject_iff_isKappaCompactLeftFibration f).2
    (IsKappaCompactLeftFibration.of_isPullback hpb hr_left hX hY hZ)

/-- **HTT Lemma 5.3.4.9** (morphism form). A morphism `f : Δ[1] ⟶ C` between
`κ`-compact objects of an `∞`-category admitting small `κ`-filtered colimits
corresponds to a `κ`-compact object of `Fun(Δ¹, C)`. -/
theorem isKappaCompactObject_functorSimplicialSet_stdSimplexOne {C : SSet.{u}}
    {κ : Cardinal.{v}} (f : (Δ[1] : SSet.{u}) ⟶ C)
    (h0 : IsKappaCompactObject.{u, v, w} κ (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)))
    (h1 : IsKappaCompactObject.{u, v, w} κ (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f))) :
    IsKappaCompactObject.{u, v, w} κ
      ((functorSimplicialSetVertexEquiv (Δ[1] : SSet.{u}) C).symm f) := by
  let v := (functorSimplicialSetVertexEquiv (Δ[1] : SSet.{u}) C).symm f
  have hv0 : (arrowEndpoint C 0).app (op ⦋0⦌) v =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f) := by
    have h := congrArg SSet.yonedaEquiv (const_arrowEndpoint_eq_delta_comp v 0)
    simpa only [v, SSet.yonedaEquiv_const, Equiv.apply_symm_apply, ↓reduceIte] using h
  have hv1 : (arrowEndpoint C 1).app (op ⦋0⦌) v =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) := by
    have h := congrArg SSet.yonedaEquiv (const_arrowEndpoint_eq_delta_comp v 1)
    simpa only [v, SSet.yonedaEquiv_const, Equiv.apply_symm_apply, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ↓reduceIte] using h
  exact isKappaCompactObject_arrow_of_endpoints v (hv0 ▸ h0) (hv1 ▸ h1)

end

end HigherToposTheory
