module

public import HigherToposTheory.Chapter3.RelativeNerveStraighteningMate
public import HigherToposTheory.Chapter3.RelativeNerveStraighteningFormula
public import HigherToposTheory.Chapter3.MarkedRelativeNerveQuillenEquivalence
public import HigherToposTheory.Chapter3.OrdinaryOppositeMarkedEquivalence
import HigherToposTheory.Chapter1.QuillenAdjunctionMates
import all HigherToposTheory.Chapter3.MarkedRelativeNerveUnstraightening
import HigherToposTheory.Chapter3.CartesianModelOppositeKanBase
import HigherToposTheory.Chapter3.CartesianMaximalMarkingLocalization
import HigherToposTheory.Chapter3.ContravariantKanSliceComparison
import HigherToposTheory.Chapter3.MarkedAnodyneLocalization
import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
import HigherToposTheory.Chapter3.MarkedStraighteningCofibrations

/-!
# Straightening and the left adjoint of the relative nerve

[HTT Remark 3.2.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=213)
(April 9, 2017, printed p. 195) and
[HTT Lemma 3.2.5.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=219)
(April 9, 2017, printed pp. 201-202).

Let `C` be a small category and let `φ` be the counit from the coherent realization of `N(C)ᵒᵖ` to
`Cᵒᵖ`. The opposed unstraightening functor `F ↦ (Un⁺_φ(Fᵒᵖ))ᵒᵖ` (`unstraighteningDiagram`) is
right adjoint to `straighteningDiagram` via `straighteningDiagramAdjunction`, and is a right
Quillen functor from the projective model structure on `C ⥤ MarkedSSet` to the coCartesian model
structure on `MarkedSSetOver (nerve C)` (`isQuillenAdjunction_straighteningDiagram`,
`exists_straighteningDiagramQuillenAdjunction`). The natural comparison
`relativeNerveToUnstraighteningDiagram` from the marked relative nerve to `unstraighteningDiagram`
over `N(C)` is a coCartesian equivalence at every projectively fibrant diagram.

For every marked simplicial set `X` over `N(C)`, the comparison
`α⁺_C(X) : St⁺_φ(Xᵒᵖ) ⟶ 𝔉⁺_X(C)ᵒᵖ` is a Cartesian equivalence at each object of `C`. For every
simplicial set `X` over `N(C)`, the comparison `α_C(X) : St_φ(Xᵒᵖ) ⟶ 𝔉_X(C)ᵒᵖ` is a weak homotopy
equivalence at each object of `C`.

The book reduces the marked statement to simplices. Here it is deduced from the right adjoints.
Both left adjoints are left Quillen, the relative nerve is a right Quillen equivalence
(Proposition 3.2.5.18), and the transposed comparison is a Cartesian equivalence at fibrant
diagrams (Corollary 3.2.5.20). None of these inputs uses Lemma 3.2.5.17. The unmarked statement
follows by giving `X` the maximal marking, since a Cartesian equivalence over a point is a weak
homotopy equivalence of underlying simplicial sets.

The comparisons are the mates `relativeNerveStraighteningComparison` and
`markedRelativeNerveStraighteningComparison`. The first sends a chain to its smallest element, as
Remark 3.2.5.10 asks, by `straighteningSimplexValue_comparison`, and
`eq_relativeNerveStraighteningComparison` shows that this determines it. The second has the first
as its underlying map by `markedRelativeNerveStraighteningComparison_app_hom`.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

variable {C : Type u} [SmallCategory C]

private theorem component_comp {B : SmallSimplicialCategory.{u}}
    {F G H : MarkedSimplicialPresheafDiagram B} (a : F ⟶ G) (b : G ⟶ H) (x : B) :
    MarkedSimplicialPresheafDiagram.component (a ≫ b) x =
      MarkedSimplicialPresheafDiagram.component a x ≫
        MarkedSimplicialPresheafDiagram.component b x := by
  apply MarkedSSet.hom_ext
  rw [MarkedSSet.comp_hom, MarkedSimplicialPresheafDiagram.component_hom,
    MarkedSimplicialPresheafDiagram.component_hom, MarkedSimplicialPresheafDiagram.component_hom]
  exact SimplicialPresheafDiagram.component_comp a.hom b.hom x

private theorem component_id {B : SmallSimplicialCategory.{u}}
    (F : MarkedSimplicialPresheafDiagram B) (x : B) :
    MarkedSimplicialPresheafDiagram.component (𝟙 F) x = 𝟙 _ := by
  apply MarkedSSet.hom_ext
  rw [MarkedSimplicialPresheafDiagram.component_hom]
  exact SimplicialPresheafDiagram.component_id F.diagram x

private theorem absoluteCartesianEquivalences_component_of_isIso {B : SmallSimplicialCategory.{u}}
    {F G : MarkedSimplicialPresheafDiagram B} (a : F ⟶ G) [IsIso a] (x : B) :
    MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component a x) := by
  have : IsIso (MarkedSimplicialPresheafDiagram.component a x) :=
    ⟨MarkedSimplicialPresheafDiagram.component (inv a) x, by
      rw [← component_comp, IsIso.hom_inv_id, component_id], by
      rw [← component_comp, IsIso.inv_hom_id, component_id]⟩
  exact MarkedSSet.isCartesianEquivalence_of_isIso (MarkedSSet.overPointFunctor.map _)

section Transport

local notation "φ" => ordinaryOppositeAugmentation C
local notation "O" => MarkedSSet.oppositeOver (nerve C)
local notation "St" => coherentMarkedStraighteningFunctor (ordinaryOppositeAugmentation C)
local notation "Un" => coherentMarkedUnstraighteningFunctor (ordinaryOppositeAugmentation C)
local notation "E" => ordinaryOppositeMarkedPresheafFunctor C

attribute [local instance] MarkedSSet.oppositeOver_isEquivalence

/-- Marked straightening, read as a functor to the diagrams on `C`:
`X ↦ (St⁺_φ(Xᵒᵖ))ᵒᵖ`. -/
abbrev straighteningDiagram : MarkedSSetOver (nerve C) ⥤ (C ⥤ MarkedSSet.{u}) :=
  O ⋙ St ⋙ (E).inv

/-- **HTT Remark 3.2.5.1.** Marked unstraightening of the objectwise opposite, read over the
original nerve of `C`: `F ↦ (Un⁺_φ(Fᵒᵖ))ᵒᵖ`. -/
abbrev unstraighteningDiagram : (C ⥤ MarkedSSet.{u}) ⥤ MarkedSSetOver (nerve C) :=
  (E ⋙ Un) ⋙ (O).inv

/-- The adjunction between `straighteningDiagram` and the opposed marked unstraightening functor
`unstraighteningDiagram` (`F ↦ (Un⁺_φ(Fᵒᵖ))ᵒᵖ`). -/
abbrev straighteningDiagramAdjunction :
    straighteningDiagram (C := C) ⊣ unstraighteningDiagram :=
  (O).asEquivalence.toAdjunction.comp
    ((coherentMarkedStraighteningAdjunction φ).comp (E).asEquivalence.symm.toAdjunction)

/-- Taking the opposite over `N(C)` of `unstraighteningDiagram` recovers marked coherent
unstraightening of the objectwise opposite diagram `F ↦ Un⁺_φ(Fᵒᵖ)` over `N(C)ᵒᵖ`. -/
@[expose] def unstraighteningDiagramOppositeIso :
    unstraighteningDiagram (C := C) ⋙ MarkedSSet.oppositeOver (nerve C) ≅
      ordinaryOppositeMarkedPresheafFunctor C ⋙
        coherentMarkedUnstraighteningFunctor (ordinaryOppositeAugmentation C) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (O).asEquivalence.counitIso ≪≫
    Functor.rightUnitor _

/-- For any marked diagram `F : C ⥤ MarkedSSet`, the total marked simplicial set of
`unstraighteningDiagram.obj F` is canonically isomorphic to `(Un⁺_φ(Fᵒᵖ))ᵒᵖ`. -/
@[expose] def unstraighteningDiagramLeftIso (F : C ⥤ MarkedSSet.{u}) :
    (unstraighteningDiagram.obj F).left ≅
      ((coherentMarkedUnstraighteningFunctor (ordinaryOppositeAugmentation C)).obj
        ((ordinaryOppositeMarkedPresheafFunctor C).obj F)).left.op :=
  (MarkedSSet.opOpIso _).symm ≪≫
    MarkedSSet.oppositeFunctor.mapIso
      ((Over.forget _).mapIso (unstraighteningDiagramOppositeIso.app F))

private abbrev diagramAdjunction : (E).inv ⊣ E := (E).asEquivalence.symm.toAdjunction

private abbrev baseAdjunction : O ⊣ (O).inv := (O).asEquivalence.toAdjunction

private theorem cofibrations_opposite {X Y : MarkedSSet.{u}} (i : X ⟶ Y)
    (hi : MarkedSSet.cofibrations i) :
    MarkedSSet.cofibrations (MarkedSSet.oppositeFunctor.map i) := by
  have : Mono i.hom := (MarkedSSet.cofibrations_iff _).1 hi
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  exact (MarkedSSet.cofibrations_iff _).2 (inferInstanceAs (Mono (SSet.opFunctor.map i.hom)))

private theorem projectiveTrivialFibrations_opposite {F G : C ⥤ MarkedSSet.{u}} (p : F ⟶ G)
    (hp : ∀ c, MarkedSSet.cofibrations.rlp (p.app c)) :
    MarkedSimplicialPresheafDiagram.projectiveTrivialFibrations _ ((E).map p) := by
  intro x
  change MarkedSSet.cofibrations.rlp (MarkedSimplicialPresheafDiagram.component
    ((E).map p) (op (show Cᵒᵖ from x).unop))
  rw [component_ordinaryOppositeMarkedPresheafFunctor_map]
  intro A B i hi
  exact (MarkedSSet.hasLiftingProperty_oppositeFunctor_map_iff _ _).1
    (hp _ _ (cofibrations_opposite i hi))

private theorem projectiveFibrations_opposite {F G : C ⥤ MarkedSSet.{u}} (p : F ⟶ G)
    (hp : ∀ c, (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences).rlp (p.app c)) :
    MarkedSimplicialPresheafDiagram.projectiveFibrations _ ((E).map p) := by
  intro x
  change (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp
    (MarkedSimplicialPresheafDiagram.component ((E).map p) (op (show Cᵒᵖ from x).unop))
  rw [component_ordinaryOppositeMarkedPresheafFunctor_map]
  intro A B i hi
  exact (MarkedSSet.hasLiftingProperty_oppositeFunctor_map_iff _ _).1
    (hp _ _ ⟨cofibrations_opposite i hi.2,
      (MarkedSSet.absoluteCartesianEquivalences_iff_opposite i).2 hi.1⟩)

section Model

variable [ModelCategory (MarkedSSetOver (nerve C))] [ModelCategory (C ⥤ MarkedSSet.{u})]
  (hC : cofibrations (MarkedSSetOver (nerve C)) = MarkedSSet.cofibrationsOver (nerve C))
  (hW : weakEquivalences (MarkedSSetOver (nerve C)) = MarkedSSet.cocartesianEquivalences (nerve C))
  (hPC : cofibrations (C ⥤ MarkedSSet.{u}) =
    ((MarkedSSet.cofibrations.rlp).functorCategory C).llp)
  (hPF : fibrations (C ⥤ MarkedSSet.{u}) =
    (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences).rlp.functorCategory C)

include hC hW hPC hPF in
/-- **HTT Remark 3.2.5.1.** The adjunction of marked straightening and opposed unstraightening for
the counit of `C` is Quillen for any model structures with the coCartesian classes over `N(C)` and
the projective classes on `C ⥤ MarkedSSet`. In particular, `F ↦ (Un⁺_φ(Fᵒᵖ))ᵒᵖ` is right Quillen. -/
theorem isQuillenAdjunction_straighteningDiagram :
    IsQuillenAdjunction (straighteningDiagramAdjunction (C := C)) := by
  have hcof {X Y : MarkedSSetOver (nerve C)} (f : X ⟶ Y)
      (hf : cofibrations (MarkedSSetOver (nerve C)) f) :
      cofibrations (C ⥤ MarkedSSet.{u}) (straighteningDiagram.map f) := by
    rw [hC] at hf
    rw [hPC]
    intro F G p hp
    apply (diagramAdjunction.hasLiftingProperty_iff ((St).map ((O).map f)) p).2
    exact coherentMarkedStraightening_map_projectiveCofibration φ ((O).map f)
      (cofibrations_opposite f.left hf) _ (projectiveTrivialFibrations_opposite p hp)
  have hle := MarkedSSet.cartesianEquivalences_le_of_markedAnodyne
    ((weakEquivalences (C ⥤ MarkedSSet.{u})).inverseImage (St ⋙ (E).inv)) (fun X Y f hf ↦ by
      have h : trivialCofibrations (C ⥤ MarkedSSet.{u}) ((St ⋙ (E).inv).map f) := by
        rw [← fibrations_llp, hPF]
        intro F G p hp
        apply (diagramAdjunction.hasLiftingProperty_iff ((St).map f) p).2
        exact coherentMarkedStraightening_map_projectiveTrivialCofibration φ f hf _
          (projectiveFibrations_opposite p hp)
      exact h.2)
  refine ⟨fun X Y f hf ↦ hcof f hf, fun X Y f hf ↦ ⟨hcof f hf.1, ?_⟩⟩
  have hf' := hf.2
  rw [hW] at hf'
  exact hle ((O).map f) hf'

end Model

/-- **HTT Remark 3.2.5.1.** For every small category `C`, the coCartesian model structure on
`MarkedSSetOver (nerve C)` and the projective model structure on `C ⥤ MarkedSSet` exist and make
`straighteningDiagramAdjunction` a Quillen adjunction. In particular, the opposed unstraightening
functor `unstraighteningDiagram` (`F ↦ (Un⁺_φ(Fᵒᵖ))ᵒᵖ`) is a right Quillen functor from the
projective model structure to the coCartesian model structure. -/
theorem exists_straighteningDiagramQuillenAdjunction (C : Type u) [SmallCategory C] :
    ∃ (M : ModelCategory (MarkedSSetOver (nerve C)))
      (P : ModelCategory (C ⥤ MarkedSSet.{u})), letI := M; letI := P
      HomotopicalAlgebra.cofibrations (MarkedSSetOver (nerve C)) =
        MarkedSSet.cofibrationsOver (nerve C) ∧
      weakEquivalences (MarkedSSetOver (nerve C)) =
        MarkedSSet.cocartesianEquivalences (nerve C) ∧
      fibrations (MarkedSSetOver (nerve C)) =
        (MarkedSSet.cofibrationsOver (nerve C) ⊓
          MarkedSSet.cocartesianEquivalences (nerve C)).rlp ∧
      HomotopicalAlgebra.cofibrations (C ⥤ MarkedSSet.{u}) =
        ((MarkedSSet.cofibrations.rlp).functorCategory C).llp ∧
      weakEquivalences (C ⥤ MarkedSSet.{u}) =
        MarkedSSet.absoluteCartesianEquivalences.functorCategory C ∧
      fibrations (C ⥤ MarkedSSet.{u}) =
        (MarkedSSet.cofibrations ⊓
          MarkedSSet.absoluteCartesianEquivalences).rlp.functorCategory C ∧
      IsQuillenAdjunction (straighteningDiagramAdjunction (C := C)) := by
  obtain ⟨M, hmC, hmW, hmF, -⟩ := MarkedSSet.exists_cocartesianModelCategory (nerve C)
  obtain ⟨P, hpC, hpW, hpF, -⟩ := exists_markedProjectiveDiagramModel C
  let : ModelCategory (MarkedSSetOver (nerve C)) := M
  let : ModelCategory (C ⥤ MarkedSSet.{u}) := P
  exact ⟨M, P, hmC, hmW, hmF, hpC, hpW, hpF,
    isQuillenAdjunction_straighteningDiagram hmC hmW hpC hpF⟩

/-- The comparison of Corollary 3.2.5.20 as a natural transformation from the marked relative nerve
to the opposed unstraightening functor `unstraighteningDiagram` over the original nerve `N(C)`. -/
@[expose] def relativeNerveToUnstraighteningDiagram :
    markedRelativeNerveFunctor (C := C) ⟶ unstraighteningDiagram where
  app F := (O).asEquivalence.toAdjunction.homEquiv _ _
    (markedRelativeNerveToCoherentUnstraightening F)
  naturality F G η := by
    have hn := (markedRelativeNerveToCoherentUnstraighteningNat C).naturality η
    exact ((baseAdjunction (C := C)).homEquiv_naturality_left _ _).symm.trans
      ((congrArg (baseAdjunction.homEquiv _ _) hn).trans
        ((baseAdjunction (C := C)).homEquiv_naturality_right _ _))

/-- Applying `MarkedSSet.oppositeOver (nerve C)` to `relativeNerveToUnstraighteningDiagram.app F`
and composing with `unstraighteningDiagramOppositeIso` recovers the marked relative-nerve
comparison `markedRelativeNerveToCoherentUnstraightening F` over `N(C)ᵒᵖ`. -/
theorem oppositeOver_map_relativeNerveToUnstraighteningDiagram (F : C ⥤ MarkedSSet.{u}) :
    (MarkedSSet.oppositeOver (nerve C)).map (relativeNerveToUnstraighteningDiagram.app F) ≫
        (unstraighteningDiagramOppositeIso.app F).hom =
      markedRelativeNerveToCoherentUnstraightening F := by
  change (O).map (baseAdjunction.homEquiv _ _ (markedRelativeNerveToCoherentUnstraightening F)) ≫
      (𝟙 _ ≫ (O).asEquivalence.counit.app _ ≫ 𝟙 _) = _
  rw [Category.id_comp, Category.comp_id]
  exact (Adjunction.homEquiv_counit _ _ _ _).symm.trans (Equiv.symm_apply_apply _ _)

/-- At any diagram of naturally marked quasicategories, the comparison
`relativeNerveToUnstraighteningDiagram.app F` over `N(C)` is a coCartesian equivalence. -/
theorem relativeNerveToUnstraighteningDiagram_cocartesianEquivalence
    (F : C ⥤ MarkedSSet.{u}) (hQ : ∀ c, (F.obj c).obj.Quasicategory)
    (hM : ∀ c (e : (Δ[1] : SSet.{u}) ⟶ (F.obj c).obj),
      e ∈ (F.obj c).marked ↔ Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    MarkedSSet.cocartesianEquivalences (nerve C)
      (relativeNerveToUnstraighteningDiagram.app F) := by
  change MarkedSSet.cartesianEquivalences _ ((O).map _)
  have h : (O).map (relativeNerveToUnstraighteningDiagram.app F) ≫
      baseAdjunction.counit.app _ = markedRelativeNerveToCoherentUnstraightening F :=
    (Adjunction.homEquiv_counit _ _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  exact (MarkedSSet.cartesianEquivalences _).of_postcomp _ (baseAdjunction.counit.app _)
    (MarkedSSet.isCartesianEquivalence_of_isIso _) (h.symm ▸
      isCartesianEquivalence_markedRelativeNerveToCoherentUnstraightening F hQ hM)

private theorem isCofibrant_markedSliceObject [ModelCategory (MarkedSSetOver (nerve C))]
    (hC : cofibrations (MarkedSSetOver (nerve C)) = MarkedSSet.cofibrationsOver (nerve C))
    (X : MarkedSSetOver (nerve C)) : IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff, hC]
  apply (MarkedSSet.cofibrations_iff _).2
  let : PreservesColimits MarkedSSet.forget.{u} :=
    MarkedSSet.sharpAdjunction.leftAdjoint_preservesColimits
  let F : MarkedSSetOver (nerve C) ⥤ SSet.{u} := Over.forget _ ⋙ MarkedSSet.forget
  change Mono (F.map (initial.to X))
  have h : F.map (initial.to X) = (PreservesInitial.iso F).hom ≫ initial.to (F.obj X) :=
    (isColimitOfHasInitialOfPreservesColimit F).hom_ext _ _
  rw [h]
  infer_instance

private theorem markedValues_of_isFibrant [ModelCategory (C ⥤ MarkedSSet.{u})]
    (hF : fibrations (C ⥤ MarkedSSet.{u}) =
      (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences).rlp.functorCategory C)
    (F : C ⥤ MarkedSSet.{u}) [IsFibrant F] :
    (∀ c, (F.obj c).obj.Quasicategory) ∧
      ∀ c (e : (Δ[1] : SSet.{u}) ⟶ (F.obj c).obj),
        e ∈ (F.obj c).marked ↔ Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  obtain ⟨M, _, _, hA, hFib, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  have h (c : C) := by
    letI : ModelCategory MarkedSSet.{u} := M
    have ht : IsTerminal ((⊤_ (C ⥤ MarkedSSet.{u})).obj c) :=
      terminalIsTerminal.isTerminalObj ((evaluation C MarkedSSet.{u}).obj c) _
    have hp := mem_fibrations (terminal.from F)
    rw [hF] at hp
    exact (hFib (F.obj c)).1 ((isFibrant_iff_of_isTerminal ((terminal.from F).app c) ht).2
      ((fibration_iff _).2 (hA ▸ hp c)))
  exact ⟨fun c ↦ (h c).1, fun c ↦ (h c).2⟩

/-- For any projective model structure on `C ⥤ MarkedSSet` and any projectively fibrant diagram
`F`, the comparison `relativeNerveToUnstraighteningDiagram.app F` over `N(C)` is a coCartesian
equivalence. -/
theorem relativeNerveToUnstraighteningDiagram_cocartesianEquivalence_of_isFibrant
    [ModelCategory (C ⥤ MarkedSSet.{u})]
    (hPF : fibrations (C ⥤ MarkedSSet.{u}) =
      (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences).rlp.functorCategory C)
    (F : C ⥤ MarkedSSet.{u}) [IsFibrant F] :
    MarkedSSet.cocartesianEquivalences (nerve C)
      (relativeNerveToUnstraighteningDiagram.app F) := by
  obtain ⟨hQ, hM⟩ := markedValues_of_isFibrant hPF F
  exact relativeNerveToUnstraighteningDiagram_cocartesianEquivalence F hQ hM

/-- **HTT Lemma 3.2.5.17 (2).** For every marked simplicial set `X` over `N(C)` and every object
`c`, the map `α⁺_C(X)` is a Cartesian equivalence at `c`. -/
theorem absoluteCartesianEquivalences_markedRelativeNerveStraighteningComparison
    (X : MarkedSSetOver (nerve C)) (c : C) :
    MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
      ((markedRelativeNerveStraighteningComparison C).app X) (op c)) := by
  obtain ⟨M, P, hC, hW, -, hPC, hPW, hPF, h', hη, hε⟩ :=
    exists_markedRelativeNerveQuillenEquivalence C
  let : ModelCategory (MarkedSSetOver (nerve C)) := M
  let : ModelCategory (C ⥤ MarkedSSet.{u}) := P
  have h := isQuillenAdjunction_straighteningDiagram hC hW hPC hPF
  have hc : h'.WeakEquivalenceCriterion :=
    h'.left_isEquivalence_iff_criterion.1 h'.derivedAdjunction.toEquivalence.isEquivalence_functor
  let α := (markedRelativeNerveStraighteningComparison C).app X
  let a : straighteningDiagram.obj X ⟶ markedLeftAdjointFunctor.obj X :=
    (diagramAdjunction.homEquiv _ _).symm α
  have : IsCofibrant X := isCofibrant_markedSliceObject hC X
  have ha : WeakEquivalence a := by
    refine h.weakEquivalence_of_homEquiv_eq_unit_comp h' relativeNerveToUnstraighteningDiagram
      (fun F hF ↦ ?_) hc X a ?_
    · rw [weakEquivalence_iff, hW]
      obtain ⟨hQ, hM⟩ := markedValues_of_isFibrant hPF F
      exact relativeNerveToUnstraighteningDiagram_cocartesianEquivalence F hQ hM
    · have hs : (diagramAdjunction.homEquiv ((St).obj ((O).obj X))
          (markedLeftAdjointFunctor.obj X)) a = α := Equiv.apply_symm_apply _ _
      have hu : (coherentMarkedStraighteningAdjunction φ).homEquiv _ _ α =
          (O).map (markedAdjunction.unit.app X) ≫
            markedRelativeNerveToCoherentUnstraightening (markedLeftAdjointFunctor.obj X) :=
        Equiv.apply_symm_apply _ _
      have e : straighteningDiagramAdjunction.homEquiv X (markedLeftAdjointFunctor.obj X) a =
          baseAdjunction.homEquiv _ _ ((coherentMarkedStraighteningAdjunction φ).homEquiv _ _
            (diagramAdjunction.homEquiv ((St).obj ((O).obj X))
              (markedLeftAdjointFunctor.obj X) a)) := by
        rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
        rfl
      exact e.trans ((congrArg (fun k ↦ baseAdjunction.homEquiv _ _
        ((coherentMarkedStraighteningAdjunction φ).homEquiv _ _ k)) hs).trans
          ((congrArg (baseAdjunction.homEquiv _ _) hu).trans
            ((baseAdjunction (C := C)).homEquiv_naturality_left _ _)))
  rw [weakEquivalence_iff, hPW] at ha
  have hα : α = diagramAdjunction.unit.app ((St).obj ((O).obj X)) ≫ (E).map a :=
    (Equiv.apply_symm_apply (diagramAdjunction.homEquiv _ _) α).symm.trans
      (Adjunction.homEquiv_unit _ _ _ _)
  change MarkedSSet.absoluteCartesianEquivalences
    (MarkedSimplicialPresheafDiagram.component α (op c))
  have hcomp : MarkedSimplicialPresheafDiagram.component α (op c) =
      MarkedSimplicialPresheafDiagram.component
          (diagramAdjunction.unit.app ((St).obj ((O).obj X))) (op c) ≫
        MarkedSSet.oppositeFunctor.map (a.app c) :=
    (congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k (op c)) hα).trans
      ((component_comp _ _ _).trans (congrArg (_ ≫ ·)
        (component_ordinaryOppositeMarkedPresheafFunctor_map a c)))
  rw [hcomp]
  exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _
    (absoluteCartesianEquivalences_component_of_isIso _ _)
    ((MarkedSSet.absoluteCartesianEquivalences_iff_opposite _).2 (ha c))

/-- An absolute Cartesian equivalence is a weak homotopy equivalence of underlying simplicial
sets. -/
theorem simplicialGeometricWeakEquivalences_of_absoluteCartesianEquivalences
    {X Y : MarkedSSet.{u}} (f : X ⟶ Y) (hf : MarkedSSet.absoluteCartesianEquivalences f) :
    simplicialGeometricWeakEquivalences f.hom :=
  simplicialGeometricWeakEquivalences_of_contravariantHEquivalences
    ((MarkedSSet.forgetOver _).map (MarkedSSet.overPointFunctor.map f))
    ((MarkedSSet.maximalMarkingEquivalences_iff_contravariant _).1
      (MarkedSSet.maximalMarkingEquivalences_of_isCartesianEquivalence hf))

/-- **HTT Lemma 3.2.5.17 (1).** For every simplicial set `X` over `N(C)` and every object `c`,
the map `α_C(X)` is a weak homotopy equivalence at `c`. -/
theorem simplicialGeometricWeakEquivalences_relativeNerveStraighteningComparison
    (X : Over (nerve C)) (c : C) :
    simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component
      ((relativeNerveStraighteningComparison C).app X) (op c)) := by
  let M : MarkedSSetOver (nerve C) := (MarkedSSet.sharpOver (nerve C)).obj X
  have h := simplicialGeometricWeakEquivalences_of_absoluteCartesianEquivalences _
    (absoluteCartesianEquivalences_markedRelativeNerveStraighteningComparison M c)
  have e := (MarkedSimplicialPresheafDiagram.component_hom
    ((markedRelativeNerveStraighteningComparison C).app M) (op c)).trans
      (congrArg (fun k ↦ SimplicialPresheafDiagram.component k (op c))
        (markedRelativeNerveStraighteningComparison_app_hom M))
  exact e ▸ h

end Transport

end

end HigherToposTheory.RelativeNerve
