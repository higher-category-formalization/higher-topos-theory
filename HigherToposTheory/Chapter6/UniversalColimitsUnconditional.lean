module

public import HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter3.MarkedStraighteningQuillenEquivalence
import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
import HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import HigherToposTheory.Chapter3.MarkedCartesianMaps
import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentPresheafCorrespondence
import all HigherToposTheory.Chapter6.UniversalColimitsClassification
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import all LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Unconditional HTT Proposition 6.1.1.4 via marked straightening (HTT 3.2.0.1)

This module discharges the classifying-functor existence hypothesis of
`HigherToposTheory.Chapter6.UniversalColimitsClassification` using the original
marked straightening/unstraightening Quillen equivalence of
[HTT Theorem 3.2.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=187)
(`exists_originalMarkedStraighteningIdentityLabelEquivalence`):

1. **`exists_classifiesCartesianFibration`** (HTT Theorem 3.2.0.1 / Remark 3.3.2.3):
   every Cartesian fibration `p : E ⟶ S` in `SSet.{v}` admits a classifying functor
   `χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v}` in the sense of
   HTT Definition 3.3.2.2 (`ClassifiesCartesianFibration p χ`).
   The proof takes a projectively fibrant replacement `η : St⁺_{𝟙}(E♮) ⟶ F` in
   `MarkedSimplicialPresheafDiagram (coherentRealization.obj S)`, uses the identity-label Quillen
   equivalence to obtain a marked Cartesian equivalence `E♮ ⟶ Un⁺_{𝟙}(F)`, lifts the naturally
   marked quasicategory-valued diagram `F` to a simplicial functor
   `Φ : coherentYonedaLift (coherentRealization.obj S) ⟶ ambientOppositeQuasicategories.{v}` whose
   restriction of `ambientMarkedEvaluation.{v}` recovers the lifted action of `F`, and identifies
   the lifted unstraightening `(Over.post L).obj (Un_{𝟙}(F.diagram))` with the strict pullback of
   `ambientUniversalProjection.{v}` along the adjoint classifying map `χ`.
2. **`presentable_and_universalColimits_iff_classified_by_prLOp`** and
   **`presentable_and_universalColimits_iff_classified_by_largePrLOp`**
   ([HTT Proposition 6.1.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=551),
   April 9, 2017, printed p. 533, PDF p. 551):
   unconditional equivalence between `(IsPresentableQuasicategory X ∧ HasSmallUniversalColimits X)`
   and existence of a classifying functor `χ` for `arrowEndpoint X 1 : O_X ⟶ X` factoring through
   `prLOp` / `largePrLOp`.
-/

public section

open CategoryTheory BraidedCategory CartesianMonoidalCategory EnrichedCategory
  HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Cartesian edge reflection and natural marking under universe lift -/

private instance : PreservesFiniteLimits (SSet.uliftFunctor.{v + 1, v}) := by
  unfold SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance

private theorem isCartesianEdge_of_uliftFunctor_map {E S : SSet.{v}} {p : E ⟶ S}
    {e : (Δ[1] : SSet.{v}) ⟶ E}
    (he : IsCartesianEdge ((SSet.uliftFunctor.{v + 1, v}).map p)
      ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e)) :
    IsCartesianEdge p e := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{v, v + 1}
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn p e).2
  intro n f g sq hLast
  let eH := uliftHornIso.{v, v + 1} (0 + n + 2) (Fin.last (0 + n + 2))
  let eS := uliftStdIso.{v, v + 1} ⦋0 + n + 2⦌
  let f' : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{v + 1}) ⟶ L.obj E := eH.inv ≫ L.map f
  let g' : (Δ[0 + n + 2] : SSet.{v + 1}) ⟶ L.obj S := eS.inv ≫ L.map g
  have hsq' : CommSq f' (horn.{v + 1} (0 + n + 2) (Fin.last (0 + n + 2))).ι (L.map p) g' := ⟨by
    dsimp only [f', g']
    rw [Category.assoc, ← L.map_comp, sq.w, L.map_comp]
    apply (cancel_epi eH.hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, uliftHornIso_ι (0 + n + 2) (Fin.last (0 + n + 2)),
      Category.assoc, Iso.hom_inv_id_assoc]⟩
  have hLast' : lastOuterHornFinalEdge.{v + 1} n ≫ f' =
      (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map e := by
    have hEdgeCompat : L.map (lastOuterHornFinalEdge.{v} n) ≫ eH.hom =
        (uliftStdIso.{v, v + 1} ⦋1⦌).hom ≫ lastOuterHornFinalEdge.{v + 1} n := by
      apply (cancel_mono (horn.{v + 1} (0 + n + 2) (Fin.last (0 + n + 2))).ι).1
      rw [Category.assoc, uliftHornIso_ι (0 + n + 2) (Fin.last (0 + n + 2)), ← Category.assoc]
      dsimp only [L]
      rw [← Functor.map_comp, lastOuterHornFinalEdge_comp_inclusion, Category.assoc,
        lastOuterHornFinalEdge_comp_inclusion]
      exact uliftStdIso_natural.{v} _
    have hEdgeInv : lastOuterHornFinalEdge.{v + 1} n ≫ eH.inv =
        (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map (lastOuterHornFinalEdge.{v} n) := by
      rw [Iso.comp_inv_eq, Category.assoc, hEdgeCompat, Iso.inv_hom_id_assoc]
    dsimp only [f']
    rw [← Category.assoc, hEdgeInv, Category.assoc, ← L.map_comp, hLast]
  obtain ⟨⟨l'⟩⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn (L.map p) _).1 he) n hsq' hLast'
  let l₀ : (Δ[0 + n + 2] : SSet.{v}) ⟶ E := ff.preimage (eS.hom ≫ l'.l)
  refine CommSq.HasLift.mk' ⟨l₀, ?_, ?_⟩
  · apply ff.map_injective
    change L.map ((horn.{v} (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ l₀) = L.map f
    rw [L.map_comp, ff.map_preimage, ← Category.assoc, ← uliftHornIso_ι (0 + n + 2) (Fin.last (0 + n + 2)),
      Category.assoc, l'.fac_left]
    dsimp only [f']
    rw [Iso.hom_inv_id_assoc]
  · apply ff.map_injective
    change L.map (l₀ ≫ p) = L.map g
    rw [L.map_comp, ff.map_preimage, Category.assoc, l'.fac_right]
    dsimp only [g']
    rw [Iso.hom_inv_id_assoc]

private theorem isCartesianEdge_uliftFunctor_map_iff {E S : SSet.{v}} {p : E ⟶ S}
    {e : (Δ[1] : SSet.{v}) ⟶ E} :
    IsCartesianEdge ((SSet.uliftFunctor.{v + 1, v}).map p)
      ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e) ↔
      IsCartesianEdge p e :=
  ⟨isCartesianEdge_of_uliftFunctor_map, isCartesianEdge_uliftFunctor_map⟩

private theorem mem_ambientMarkedValue_iff (C : SmallQuasicategory.{v})
    (e : (Δ[1] : SSet.{v}) ⟶ C.1) :
    (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e ∈
        (ambientMarkedValue (op C)).marked ↔
      Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let : C.1.Quasicategory := C.2
  let : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let p₀ : C.1 ⟶ (Δ[0] : SSet.{v}) := stdSimplex.isTerminalObj₀.from C.1
  let p₁ : L.obj C.1 ⟶ (Δ[0] : SSet.{v + 1}) := stdSimplex.isTerminalObj₀.from (L.obj C.1)
  have hpEq : p₁ = L.map p₀ ≫ (uliftStdIso.{v, v + 1} ⦋0⦌).hom :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hPb : IsPullback (𝟙 (L.obj C.1)) (L.map p₀) p₁ (uliftStdIso.{v, v + 1} ⦋0⦌).hom := by
    apply IsPullback.of_horiz_isIso
    refine ⟨?_⟩
    rw [Category.id_comp, hpEq]
  have hPb' : IsPullback (𝟙 (L.obj C.1)) p₁ (L.map p₀) (uliftStdIso.{v, v + 1} ⦋0⦌).inv := by
    apply IsPullback.of_horiz_isIso
    refine ⟨?_⟩
    rw [Category.id_comp, hpEq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hCartIff : IsCartesianEdge p₁ ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map e) ↔
      IsCartesianEdge (L.map p₀) ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map e) := by
    constructor
    · intro h
      exact isCartesianEdge_of_isPullback hPb _ (by rwa [Category.comp_id])
    · intro h
      exact isCartesianEdge_of_isPullback hPb' _ (by rwa [Category.comp_id])
  let a := Edge.mk' (SSet.yonedaEquiv e)
  have ha : SSet.yonedaEquiv.symm a.edge = e := SSet.yonedaEquiv.symm_apply_apply e
  change IsCartesianEdge p₁ ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map e) ↔ Nonempty a.InvStruct
  rw [hCartIff, isCartesianEdge_uliftFunctor_map_iff]
  conv_lhs => rw [← ha]
  rw [isCartesianEdge_iff_isIso_homMk_of_isTerminal p₀ stdSimplex.isTerminalObj₀ a]
  exact isIso_homMk_iff_nonempty_invStruct a

/-! ### Section 2: Ambient simplicial functor from a projectively fibrant marked diagram -/

section FibrantDiagram

variable {B : SmallSimplicialCategory.{v}} (F : MarkedSimplicialPresheafDiagram B)
  (hQ : ∀ b : B, (F.value b).obj.Quasicategory)
  (hM : ∀ (b : B) (e : (Δ[1] : SSet.{v}) ⟶ (F.value b).obj),
    e ∈ (F.value b).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct)

attribute [local instance] coherentYonedaLiftObjectEnrichment

private abbrev smallQ (b : B) : SmallQuasicategory.{v} := ⟨(F.value b).obj, hQ b⟩

private abbrev liftedAction (x y : coherentYonedaLift B) :
    (x ⟶[SSet.{v + 1}] y) ⊗ (ambientMarkedValue (op (smallQ F hQ y.down))).obj ⟶
      (ambientMarkedValue (op (smallQ F hQ x.down))).obj :=
  Functor.LaxMonoidal.μ (SSet.uliftFunctor.{v + 1, v}) _ _ ≫
    (SSet.uliftFunctor.{v + 1, v}).map (F.diagram.presheaf.action x.down y.down)

set_option backward.isDefEq.respectTransparency false in
private def liftedMarkedAction (x y : coherentYonedaLift B) :
    MarkedSSet.sharp.obj (x ⟶[SSet.{v + 1}] y) ⊗
        ambientMarkedValue (op (smallQ F hQ y.down)) ⟶
      ambientMarkedValue (op (smallQ F hQ x.down)) where
  hom := liftedAction F hQ x y
  map_mem {e} he := by
    let L := SSet.uliftFunctor.{v + 1, v}
    let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{v, v + 1}
    let e1 := uliftStdIso.{v, v + 1} ⦋1⦌
    let g' : (Δ[1] : SSet.{v + 1}) ⟶ (x ⟶[SSet.{v + 1}] y) := e ≫ fst _ _
    let a' : (Δ[1] : SSet.{v + 1}) ⟶ (ambientMarkedValue (op (smallQ F hQ y.down))).obj := e ≫ snd _ _
    have ha' : a' ∈ (ambientMarkedValue (op (smallQ F hQ y.down))).marked := he.2
    let g : (Δ[1] : SSet.{v}) ⟶ (x.down ⟶[SSet.{v}] y.down) := ff.preimage (e1.hom ≫ g')
    let a : (Δ[1] : SSet.{v}) ⟶ (F.value y.down).obj := ff.preimage (e1.hom ≫ a')
    have hgEq : e1.inv ≫ L.map g = g' := by
      dsimp only [g]; rw [ff.map_preimage, Iso.inv_hom_id_assoc]
    have haEq : e1.inv ≫ L.map a = a' := by
      dsimp only [a]; rw [ff.map_preimage, Iso.inv_hom_id_assoc]
    have haMem : a ∈ (F.value y.down).marked :=
      (hM y.down a).2 ((mem_ambientMarkedValue_iff (smallQ F hQ y.down) a).1 (haEq.symm ▸ ha'))
    have hTrans : F.diagram.presheaf.translateSimplex g a ∈ (F.value x.down).marked :=
      F.action_mem g haMem
    have hTransLift : e1.inv ≫ L.map (F.diagram.presheaf.translateSimplex g a) ∈
        (ambientMarkedValue (op (smallQ F hQ x.down))).marked :=
      (mem_ambientMarkedValue_iff (smallQ F hQ x.down) _).2 ((hM x.down _).1 hTrans)
    have hEqEdge : e ≫ liftedAction F hQ x y =
        e1.inv ≫ L.map (F.diagram.presheaf.translateSimplex g a) := by
      rw [SimplicialPresheaf.translateSimplex_eq, L.map_comp, ← Category.assoc]
      dsimp only [liftedAction]
      rw [← Category.assoc]
      congr 1
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t
      have h1 := uliftTensor_app'.{v} d (g'.app d t) (a'.app d t)
      change (Functor.LaxMonoidal.μ L _ _).app d ⟨g'.app d t, a'.app d t⟩ = _
      rw [h1]
      apply ULift.ext
      apply Prod.ext
      · have hgApp := ConcreteCategory.congr_hom (NatTrans.congr_app hgEq d) t
        change (L.map g).app d (e1.inv.app d t) = g'.app d t at hgApp
        exact congrArg ULift.down hgApp.symm
      · have haApp := ConcreteCategory.congr_hom (NatTrans.congr_app haEq d) t
        change (L.map a).app d (e1.inv.app d t) = a'.app d t at haApp
        exact congrArg ULift.down haApp.symm
    exact hEqEdge.symm ▸ hTransLift

private abbrev ambientMapOfFibrant (x y : coherentYonedaLift B) :
    (x ⟶[SSet.{v + 1}] y) ⟶
      (op (smallQ F hQ x.down) ⟶[SSet.{v + 1}] op (smallQ F hQ y.down)) :=
  (MarkedSSet.sharpMapEquiv (x ⟶[SSet.{v + 1}] y)
    (ambientMarkedValue (op (smallQ F hQ y.down)))
    (ambientMarkedValue (op (smallQ F hQ x.down)))).symm
    (liftedMarkedAction F hQ hM x y)

set_option backward.isDefEq.respectTransparency false in
private theorem ambientMapOfFibrant_eval (x y : coherentYonedaLift B) :
    ambientMapOfFibrant F hQ hM x y ▷ (ambientMarkedValue (op (smallQ F hQ y.down))).obj ≫
        eval (op (smallQ F hQ x.down)) (op (smallQ F hQ y.down)) =
      liftedAction F hQ x y := by
  let H := (x ⟶[SSet.{v + 1}] y)
  let Y := ambientMarkedValue (op (smallQ F hQ y.down))
  let X := ambientMarkedValue (op (smallQ F hQ x.down))
  rw [eval_eq, braiding_naturality_left_assoc, ← uncurry_natural_left]
  have hι : ambientMapOfFibrant F hQ hM x y ≫ J (op (smallQ F hQ x.down)) (op (smallQ F hQ y.down)) =
      curry ((β_ Y.obj H).hom ≫ liftedAction F hQ x y) := by
    change ((MarkedSSet.sharpMapEquiv H Y X).symm (liftedMarkedAction F hQ hM x y) ≫
      (MarkedSSet.sharpMap Y X).ι) ≫ (MarkedSSet.ihomSubcomplex Y X).ι = _
    rfl
  rw [hι, uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem liftedAction_id (x : coherentYonedaLift B) :
    (λ_ (ambientMarkedValue (op (smallQ F hQ x.down))).obj).inv ≫
        eId SSet.{v + 1} x ▷ (ambientMarkedValue (op (smallQ F hQ x.down))).obj ≫
        liftedAction F hQ x x =
      𝟙 _ := by
  let L := SSet.uliftFunctor.{v + 1, v}
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
  change (L.map (F.diagram.presheaf.action x.down x.down)).app d
    ((Functor.LaxMonoidal.μ L _ _).app d
      ⟨(eId SSet.{v + 1} x).app d PUnit.unit, z⟩) = z
  rw [uliftTensor_app']
  apply ULift.ext
  have hid := ConcreteCategory.congr_hom (NatTrans.congr_app (F.diagram.presheaf.action_id x.down) d) z.down
  exact hid

set_option backward.isDefEq.respectTransparency false in
private theorem liftedAction_comp (x y z : coherentYonedaLift B) :
    (α_ (x ⟶[SSet.{v + 1}] y) (y ⟶[SSet.{v + 1}] z)
          (ambientMarkedValue (op (smallQ F hQ z.down))).obj).inv ≫
        eComp SSet.{v + 1} x y z ▷ (ambientMarkedValue (op (smallQ F hQ z.down))).obj ≫
        liftedAction F hQ x z =
      (x ⟶[SSet.{v + 1}] y) ◁ liftedAction F hQ y z ≫ liftedAction F hQ x y := by
  let L := SSet.uliftFunctor.{v + 1, v}
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨f, g, w⟩
  change (L.map (F.diagram.presheaf.action x.down z.down)).app d
      ((Functor.LaxMonoidal.μ L _ _).app d
        ⟨(eComp SSet.{v + 1} x y z).app d ⟨f, g⟩, w⟩) =
    (L.map (F.diagram.presheaf.action x.down y.down)).app d
      ((Functor.LaxMonoidal.μ L _ _).app d
        ⟨f, (L.map (F.diagram.presheaf.action y.down z.down)).app d
          ((Functor.LaxMonoidal.μ L _ _).app d ⟨g, w⟩)⟩)
  rw [uliftTensor_app', uliftTensor_app', uliftTensor_app']
  have hcomp_hom : (eComp SSet.{v + 1} x y z).app d ⟨f, g⟩ =
      ULift.up ((eComp SSet.{v} x.down y.down z.down).app d ⟨f.down, g.down⟩) := by
    change (L.map (eComp SSet.{v} x.down y.down z.down)).app d
      ((Functor.LaxMonoidal.μ L _ _).app d ⟨f, g⟩) = _
    rw [uliftTensor_app']
    rfl
  rw [hcomp_hom]
  apply ULift.ext
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (F.diagram.presheaf.action_comp x.down y.down z.down) d) ⟨f.down, g.down, w.down⟩

set_option backward.isDefEq.respectTransparency false in
/-- The simplicial functor from the universe-lifted base category into
`ambientOppositeQuasicategories.{v}` classifying a projectively fibrant marked diagram `F`. -/
private def ambientLabelOfFibrant :
    coherentYonedaLift B ⟶ ambientOppositeQuasicategories.{v} where
  obj x := op (smallQ F hQ x.down)
  map x y := ambientMapOfFibrant F hQ hM x y
  map_id x := by
    apply eval_faithful
    rw [comp_whiskerRight, Category.assoc, ambientMapOfFibrant_eval]
    apply (cancel_epi (λ_ (ambientMarkedValue (op (smallQ F hQ x.down))).obj).inv).1
    exact (liftedAction_id F hQ x).trans (eval_id (op (smallQ F hQ x.down))).symm
  map_comp x y z := by
    apply eval_faithful
    apply (cancel_epi (α_ (x ⟶[SSet.{v + 1}] y) (y ⟶[SSet.{v + 1}] z)
      (ambientMarkedValue (op (smallQ F hQ z.down))).obj).inv).1
    simp only [comp_whiskerRight, Category.assoc, ambientMapOfFibrant_eval]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g, w⟩
    let f' := (ambientMapOfFibrant F hQ hM x y).app d f
    let g' := (ambientMapOfFibrant F hQ hM y z).app d g
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (liftedAction_comp F hQ x y z) d) ⟨f, g, w⟩
    have h₂ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (eval_comp (op (smallQ F hQ x.down)) (op (smallQ F hQ y.down))
        (op (smallQ F hQ z.down))) d) ⟨f', g', w⟩
    have hf (u : (ambientMarkedValue (op (smallQ F hQ y.down))).obj.obj d) := ConcreteCategory.congr_hom
      (NatTrans.congr_app (ambientMapOfFibrant_eval F hQ hM x y) d) ⟨f, u⟩
    have hg := ConcreteCategory.congr_hom
      (NatTrans.congr_app (ambientMapOfFibrant_eval F hQ hM y z) d) ⟨g, w⟩
    exact h₁.trans ((hf _).symm.trans ((congrArg
      (fun u ↦ (eval (op (smallQ F hQ x.down)) (op (smallQ F hQ y.down))).app d ⟨f', u⟩) hg.symm).trans h₂.symm))

set_option backward.isDefEq.respectTransparency false in
private theorem restrict_ambientMarkedEvaluation_action_of_fibrant (x y : coherentYonedaLift B) :
    ((SimplicialPresheafDiagram.restrict (ambientLabelOfFibrant F hQ hM)).obj
      ambientMarkedEvaluation.{v}.diagram).presheaf.action x y = liftedAction F hQ x y := by
  let Φ := ambientLabelOfFibrant F hQ hM
  have h := SimplicialPresheafDiagram.restrictValueIso_action Φ ambientMarkedEvaluation.{v}.diagram x y
  change _ ≫ 𝟙 _ = (Φ.map x y ⊗ₘ 𝟙 _) ≫
    ambientMarkedEvaluation.{v}.diagram.presheaf.action (Φ.obj x) (Φ.obj y) at h
  have ha : ambientMarkedEvaluation.{v}.diagram.presheaf.action (Φ.obj x) (Φ.obj y) =
      eval (Φ.obj x) (Φ.obj y) :=
    SimplicialPresheaf.ofAction_action (fun z ↦ (ambientMarkedValue z).obj) eval eval_id eval_comp
      (Φ.obj x) (Φ.obj y)
  refine (Category.comp_id _).symm.trans (h.trans ?_)
  rw [tensorHom_id]
  exact (congrArg (_ ≫ ·) ha).trans (ambientMapOfFibrant_eval F hQ hM x y)

/-! ### Section 3: Correspondence lift isomorphism and pullback of `ambientUniversalProjection` -/

private abbrev restrictedPresheaf : SimplicialPresheaf (coherentYonedaLift B) :=
  ((SimplicialPresheafDiagram.restrict (ambientLabelOfFibrant F hQ hM)).obj
    ambientMarkedEvaluation.{v}.diagram).presheaf

private def uliftBotIso :
    (SSet.uliftFunctor.{v + 1, v}).obj ((⊥ : (𝟙_ SSet.{v}).Subcomplex) : SSet.{v}) ≅
      ((⊥ : (𝟙_ SSet.{v + 1}).Subcomplex) : SSet.{v + 1}) where
  hom := { app := fun _ ↦ ↾fun x ↦ x.down.property.elim
           naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro x; exact x.down.property.elim }
  inv := { app := fun _ ↦ ↾fun x ↦ x.property.elim
           naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro x; exact x.property.elim }
  hom_inv_id := by apply SSet.hom_ext; intro _; apply ConcreteCategory.hom_ext; intro x; exact x.down.property.elim
  inv_hom_id := by apply SSet.hom_ext; intro _; apply ConcreteCategory.hom_ext; intro x; exact x.property.elim

private def uliftUnitIso :
    (SSet.uliftFunctor.{v + 1, v}).obj (𝟙_ SSet.{v}) ≅ (𝟙_ SSet.{v + 1}) where
  hom := toUnit _
  inv := { app := fun _ ↦ ↾fun _ ↦ ULift.up PUnit.unit
           naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
  hom_inv_id := by apply SSet.hom_ext; intro _; apply ConcreteCategory.hom_ext; intro x; cases x; rfl
  inv_hom_id := by apply SSet.hom_ext; intro _; apply ConcreteCategory.hom_ext; intro _; rfl

set_option backward.isDefEq.respectTransparency false in
private def correspondenceLiftHom :
    coherentYonedaLift (SimplicialPresheaf.Correspondence.asSCat F.diagram.presheaf) ⟶
      SimplicialPresheaf.Correspondence.asSCat (restrictedPresheaf F hQ hM) where
  obj x := match x.down with
    | .some b => .some (ULift.up b)
    | .none => .none
  map x y := match x, y with
    | ⟨.some a⟩, ⟨.some b⟩ => 𝟙 ((SSet.uliftFunctor.{v + 1, v}).obj (a ⟶[SSet.{v}] b))
    | ⟨.some a⟩, ⟨.none⟩ => 𝟙 ((SSet.uliftFunctor.{v + 1, v}).obj (F.diagram.presheaf.value a))
    | ⟨.none⟩, ⟨.some _⟩ => uliftBotIso.{v}.hom
    | ⟨.none⟩, ⟨.none⟩ => uliftUnitIso.{v}.hom
  map_id x := by
    rcases x with ⟨x⟩
    cases x with
    | some a => exact Category.comp_id _
    | none => exact (isTerminalTensorUnit (C := SSet.{v + 1})).hom_ext _ _
  map_comp x y z := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    cases x <;> cases y <;> cases z
    case some.some.some a b c =>
      let a' : coherentYonedaLift B := ULift.up a
      let b' : coherentYonedaLift B := ULift.up b
      let c' : coherentYonedaLift B := ULift.up c
      change eComp SSet.{v + 1} a' b' c' ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{v + 1} a' b' c'
      rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    case some.some.none a b =>
      change liftedAction F hQ (ULift.up a) (ULift.up b) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ (restrictedPresheaf F hQ hM).action (ULift.up a) (ULift.up b)
      rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
      exact (restrict_ambientMarkedEvaluation_action_of_fibrant F hQ hM (ULift.up a) (ULift.up b)).symm
    case some.none.none a =>
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨w, u⟩
      change (SSet.uliftFunctor.{v + 1, v}.map (fst _ _)).app d
        ((Functor.LaxMonoidal.μ (SSet.uliftFunctor.{v + 1, v}) _ _).app d ⟨w, u⟩) = w
      rw [uliftTensor_app']
      rfl
    case none.none.none =>
      exact (isTerminalTensorUnit (C := SSet.{v + 1})).hom_ext _ _
    all_goals
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨w, u⟩
    all_goals first
      | exact w.down.property.elim
      | exact u.down.property.elim

set_option backward.isDefEq.respectTransparency false in
private def correspondenceLiftInv :
    SimplicialPresheaf.Correspondence.asSCat (restrictedPresheaf F hQ hM) ⟶
      coherentYonedaLift (SimplicialPresheaf.Correspondence.asSCat F.diagram.presheaf) where
  obj x := match x with
    | .some a => ULift.up (.some a.down)
    | .none => ULift.up .none
  map x y := match x, y with
    | .some a, .some b => 𝟙 ((SSet.uliftFunctor.{v + 1, v}).obj (a.down ⟶[SSet.{v}] b.down))
    | .some a, .none => 𝟙 ((SSet.uliftFunctor.{v + 1, v}).obj (F.diagram.presheaf.value a.down))
    | .none, .some _ => uliftBotIso.{v}.inv
    | .none, .none => uliftUnitIso.{v}.inv
  map_id x := by
    cases x with
    | some a => exact Category.comp_id _
    | none =>
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro u
      change uliftUnitIso.{v}.inv.app d PUnit.unit =
        ((SSet.uliftFunctor.{v + 1, v}).map (𝟙 _)).app d (ULift.up PUnit.unit)
      rfl
  map_comp x y z := by
    cases x <;> cases y <;> cases z
    case some.some.some a b c =>
      change eComp SSet.{v + 1} a b c ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{v + 1} a b c
      rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    case some.some.none a b =>
      change (restrictedPresheaf F hQ hM).action a b ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ liftedAction F hQ a b
      rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
      exact restrict_ambientMarkedEvaluation_action_of_fibrant F hQ hM a b
    case some.none.none a =>
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨w, u⟩
      change w = ((SSet.uliftFunctor.{v + 1, v}).map (fst _ _)).app d
        ((Functor.LaxMonoidal.μ (SSet.uliftFunctor.{v + 1, v}) _ _).app d ⟨w, uliftUnitIso.{v}.inv.app d u⟩)
      rw [uliftTensor_app']
      rfl
    case none.none.none =>
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨w, u⟩
      change ULift.up PUnit.unit = ((SSet.uliftFunctor.{v + 1, v}).map (fst _ _)).app d
        ((Functor.LaxMonoidal.μ (SSet.uliftFunctor.{v + 1, v}) _ _).app d
          ⟨uliftUnitIso.{v}.inv.app d w, uliftUnitIso.{v}.inv.app d u⟩)
      rw [uliftTensor_app']
      rfl
    all_goals
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨w, u⟩
    all_goals first
      | exact w.property.elim
      | exact u.property.elim

set_option backward.isDefEq.respectTransparency false in
private def correspondenceLiftIso :
    coherentYonedaLift (SimplicialPresheaf.Correspondence.asSCat F.diagram.presheaf) ≅
      SimplicialPresheaf.Correspondence.asSCat (restrictedPresheaf F hQ hM) where
  hom := correspondenceLiftHom F hQ hM
  inv := correspondenceLiftInv F hQ hM
  hom_inv_id := by
    apply EnrichedFunctor.ext SSet.{v + 1} (fun x ↦ by rcases x with ⟨x⟩; cases x <;> rfl)
    intro x y
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    cases x <;> cases y
    case none.none =>
      change (uliftUnitIso.{v}.hom ≫ uliftUnitIso.{v}.inv) ≫ 𝟙 _ = 𝟙 _
      rw [uliftUnitIso.hom_inv_id, Category.id_comp]
    case none.some b =>
      change (uliftBotIso.{v}.hom ≫ uliftBotIso.{v}.inv) ≫ 𝟙 _ = 𝟙 _
      rw [uliftBotIso.hom_inv_id, Category.id_comp]
    case some.none a =>
      change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
      simp
    case some.some a b =>
      change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
      simp
  inv_hom_id := by
    apply EnrichedFunctor.ext SSet.{v + 1} (fun x ↦ by cases x <;> rfl)
    intro x y
    cases x <;> cases y
    case none.none =>
      change (uliftUnitIso.{v}.inv ≫ uliftUnitIso.{v}.hom) ≫ 𝟙 _ = 𝟙 _
      rw [uliftUnitIso.inv_hom_id, Category.id_comp]
    case none.some b =>
      change (uliftBotIso.{v}.inv ≫ uliftBotIso.{v}.hom) ≫ 𝟙 _ = 𝟙 _
      rw [uliftBotIso.inv_hom_id, Category.id_comp]
    case some.none a =>
      change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
      simp
    case some.some a b =>
      change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
      simp

set_option backward.isDefEq.respectTransparency false in
private theorem liftMap_inclusion_comp_correspondenceLiftIso :
    liftMap (SimplicialPresheaf.Correspondence.inclusion F.diagram.presheaf) ≫
        (correspondenceLiftIso F hQ hM).hom =
      SimplicialPresheaf.Correspondence.inclusion (restrictedPresheaf F hQ hM) := by
  apply EnrichedFunctor.ext SSet.{v + 1} (fun _ ↦ rfl)
  intro x y
  change ((SSet.uliftFunctor.{v + 1, v}).map (𝟙 (x.down ⟶[SSet.{v}] y.down)) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private def liftedUnstraighteningToAmbientPullbackIso {S : SSet.{v}}
    (φ : coherentRealization.obj S ⟶ B) :
    let L := SSet.uliftFunctor.{v + 1, v}
    let Φ := ambientLabelOfFibrant F hQ hM
    let χ : L.obj S ⟶ ambientOppositeCatInfinity.{v} :=
      coherentRealizationAdjunction.homEquiv (L.obj S) ambientOppositeQuasicategories.{v}
        (liftLabel φ ≫ Φ)
    (Over.post L).obj ((coherentUnstraighteningFunctor φ).obj F.diagram) ≅
      Over.mk (pullback.snd ambientUniversalProjection.{v}.hom χ) := by
  intro L Φ χ
  let P := F.diagram.presheaf
  let R := restrictedPresheaf F hQ hM
  let iP := SimplicialPresheaf.Correspondence.inclusion P
  let iR := SimplicialPresheaf.Correspondence.inclusion R
  let eCat := correspondenceLiftIso F hQ hM
  let eNerve : simplicialNerveFunctor.obj (coherentYonedaLift (SimplicialPresheaf.Correspondence.asSCat P)) ≅
      simplicialNerveFunctor.obj (SimplicialPresheaf.Correspondence.asSCat R) :=
    simplicialNerveFunctor.mapIso eCat
  let p₁ := coherentUnstraighteningNervePoint (D := coherentYonedaLift (SimplicialPresheaf.Correspondence.asSCat P))
    (coherentYonedaLiftObject (SimplicialPresheaf.Correspondence.apex P))
  let p₂ := coherentUnstraighteningNervePoint (D := SimplicialPresheaf.Correspondence.asSCat R)
    (SimplicialPresheaf.Correspondence.apex R)
  have hpMap : p₁ ≫ eNerve.hom = p₂ := by
    rw [SSet.const_comp]
    apply congrArg SSet.const
    apply (coherentNerveVertexEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change (coherentNerveVertexEquiv _
      ((simplicialNerveFunctor.map eCat.hom).app (op ⦋0⦌)
        ((coherentNerveVertexEquiv _).symm (coherentYonedaLiftObject (SimplicialPresheaf.Correspondence.apex P))))) = _
    rw [coherentNerveVertexEquiv_eval]
    change eCat.hom.obj (((coherentNerveVertexEquiv _).symm _).obj ⟨⟨0⟩⟩) = _
    have h0 : ((coherentNerveVertexEquiv _).symm
        (coherentYonedaLiftObject (B := SimplicialPresheaf.Correspondence.asSCat P)
          (SimplicialPresheaf.Correspondence.apex P))).obj ⟨⟨0⟩⟩ =
        coherentYonedaLiftObject (B := SimplicialPresheaf.Correspondence.asSCat P)
          (SimplicialPresheaf.Correspondence.apex P) := by
      rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]
    rw [h0]
    rfl
  let k : simplicialOvercategory p₁ ≅ simplicialOvercategory p₂ :=
    simplicialOvercategoryIsoShared _ ≪≫ ambientOvercategoryIso eNerve _ _ hpMap ≪≫
      (simplicialOvercategoryIsoShared _).symm
  have hk : k.hom ≫ simplicialOvercategoryProjection p₂ =
      simplicialOvercategoryProjection p₁ ≫ eNerve.hom := by
    have h := (simplicialOvercategoryIsoShared p₂).inv_comp_eq.2
      (simplicialOvercategoryIsoShared_projection p₂).symm
    dsimp only [k, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, h, ambientOvercategoryIso_hom _ _ _ hpMap,
      Category.assoc, leftJoinExtensions_transport_projection, leftJoinExtensionsPostcomp_projection,
      ← Category.assoc, simplicialOvercategoryIsoShared_projection]
    exact hpMap
  let g₁ := coherentRealizationAdjunction.homEquiv (L.obj S) _ (liftLabel (φ ≫ iP))
  let g₂ := coherentRealizationAdjunction.homEquiv (L.obj S) _ (liftLabel φ ≫ iR)
  have hgMap : g₁ ≫ eNerve.hom = g₂ := by
    dsimp only [g₁, g₂, liftLabel, eNerve]
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      CategoryTheory.Functor.map_comp, Category.assoc]
    have hNat : L.map (simplicialNerveFunctor.map iP) ≫
        (coherentYonedaLiftNerveIso (SimplicialPresheaf.Correspondence.asSCat P)).hom =
        (coherentYonedaLiftNerveIso B).hom ≫ simplicialNerveFunctor.map (liftMap iP) :=
      coherentYonedaLiftNerveIso_naturality iP
    calc
      L.map ((coherentRealizationAdjunction.homEquiv S B) φ) ≫
          (L.map (simplicialNerveFunctor.map iP) ≫
            (coherentYonedaLiftNerveIso (SimplicialPresheaf.Correspondence.asSCat P)).hom) ≫
            simplicialNerveFunctor.map eCat.hom
        = L.map ((coherentRealizationAdjunction.homEquiv S B) φ) ≫
            ((coherentYonedaLiftNerveIso B).hom ≫ simplicialNerveFunctor.map (liftMap iP)) ≫
            simplicialNerveFunctor.map eCat.hom := by rw [hNat]
      _ = (L.map ((coherentRealizationAdjunction.homEquiv S B) φ) ≫
            (coherentYonedaLiftNerveIso B).hom) ≫
            simplicialNerveFunctor.map (liftMap iP ≫ eCat.hom) := by
            rw [CategoryTheory.Functor.map_comp]; simp only [Category.assoc]
      _ = _ := by
            rw [liftMap_inclusion_comp_correspondenceLiftIso F hQ hM]
  let sqCat := (IsPullback.of_hasPullback (simplicialOvercategoryProjection p₁) g₁).of_iso
    (Iso.refl _) k (Iso.refl _) eNerve
    (Category.id_comp _).symm (Category.id_comp _).symm
    hk.symm (hgMap.trans (Category.id_comp _).symm)
  let isoCat : coherentUnstraightening (liftLabel (φ ≫ iP))
        (coherentYonedaLiftObject (SimplicialPresheaf.Correspondence.apex P)) ≅
      (coherentUnstraighteningFunctor (liftLabel φ)).obj
        ((SimplicialPresheafDiagram.restrict Φ).obj ambientMarkedEvaluation.{v}.diagram) :=
    Over.isoMk sqCat.isoPullback sqCat.isoPullback_hom_snd
  let isoLift : (Over.post L).obj ((coherentUnstraighteningFunctor φ).obj F.diagram) ≅
      (coherentUnstraighteningFunctor (liftLabel φ)).obj
        ((SimplicialPresheafDiagram.restrict Φ).obj ambientMarkedEvaluation.{v}.diagram) :=
    liftCoherentUnstraighteningIso (φ ≫ iP) (SimplicialPresheaf.Correspondence.apex P) ≪≫ isoCat
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{v}
  have hχ : coherentRealization.map χ ≫ ψ = liftLabel φ ≫ Φ :=
    (coherentRealizationAdjunction.homEquiv_counit _ _ χ).symm.trans
      ((coherentRealizationAdjunction.homEquiv _ _).symm_apply_apply _)
  let isoMarked := (coherentMarkedUnstraighteningPullbackIso χ Φ (liftLabel φ) ψ hχ).app
    ambientMarkedEvaluation.{v}
  let pbF := (IsPullback.of_hasPullback ambientMarkedUniversalProjection.{v}.hom
    (MarkedSSet.sharp.map χ)).map MarkedSSet.forget
  let isoPb : Over.mk (pullback.snd ambientUniversalProjection.{v}.hom χ) ≅
      (MarkedSSet.forgetOver (L.obj S)).obj
        ((Over.pullback (MarkedSSet.sharp.map χ)).obj ambientMarkedUniversalProjection.{v}) :=
    (Over.isoMk pbF.isoPullback pbF.isoPullback_hom_snd).symm
  let isoAmbient : Over.mk (pullback.snd ambientUniversalProjection.{v}.hom χ) ≅
      (coherentUnstraighteningFunctor (liftLabel φ)).obj
        ((SimplicialPresheafDiagram.restrict Φ).obj ambientMarkedEvaluation.{v}.diagram) :=
    isoPb ≪≫ (MarkedSSet.forgetOver (L.obj S)).mapIso isoMarked
  exact isoLift ≪≫ isoAmbient.symm

end FibrantDiagram

/-! ### Section 4: Unconditional classifying functors (HTT 3.2.0.1 / 3.3.2.3) and HTT 6.1.1.4 -/

private theorem markedValues_of_projectiveFibrant {B : SmallSimplicialCategory.{v}}
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hPF : fibrations (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.projectiveFibrations B)
    (F : MarkedSimplicialPresheafDiagram B) [IsFibrant F] :
    (∀ b : B, (F.value b).obj.Quasicategory) ∧
      ∀ (b : B) (e : (Δ[1] : SSet.{v}) ⟶ (F.value b).obj),
        e ∈ (F.value b).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  obtain ⟨M, _, _, hFA, hFib, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{v}
  let eT : ⊤_ (MarkedSimplicialPresheafDiagram B) ≅
      constMarkedDiagram B (MarkedSSet.sharp.obj (Δ[0] : SSet.{v})) :=
    terminalIsTerminal.uniqueUpToIso (isTerminalConstSharpPoint B)
  have hpTerm : fibrations (MarkedSimplicialPresheafDiagram B) (toTerminalMarkedDiagram F) := by
    have hEq : toTerminalMarkedDiagram F = terminal.from F ≫ eT.hom :=
      (isTerminalConstSharpPoint B).hom_ext _ _
    rw [hEq]
    exact (fibrations _).comp_mem _ _ (mem_fibrations (terminal.from F))
      (MorphismProperty.of_isIso _ eT.hom)
  rw [hPF] at hpTerm
  have hEach (b : B) : (F.value b).obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{v}) ⟶ (F.value b).obj,
        e ∈ (F.value b).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
    let : ModelCategory MarkedSSet.{v} := M
    have hcomp := hpTerm b
    rw [toTerminalMarkedDiagram_component] at hcomp
    let eS : MarkedSSet.sharp.obj (Δ[0] : SSet.{v}) ≅ ⊤_ MarkedSSet.{v} :=
      MarkedSSet.isTerminalSharpPoint.uniqueUpToIso terminalIsTerminal
    have htf : terminal.from (F.value b) =
        MarkedSSet.isTerminalSharpPoint.from (F.value b) ≫ eS.hom :=
      terminal.hom_ext _ _
    have hFibrB : fibrations MarkedSSet.{v} (terminal.from (F.value b)) := by
      rw [hFA, htf]
      intro X Y i ⟨hiC, hiW⟩
      have : HasLiftingProperty i (MarkedSSet.isTerminalSharpPoint.from (F.value b)) :=
        hcomp i ⟨hiW, hiC⟩
      infer_instance
    exact (hFib (F.value b)).1 ((isFibrant_iff (F.value b)).2 ((fibration_iff _).2 hFibrB))
  exact ⟨fun b ↦ (hEach b).1, fun b ↦ (hEach b).2⟩

private theorem rlp_markedAnodyne_unstraightening_of_projectiveFibrant {S : SSet.{v}}
    {B : SmallSimplicialCategory.{v}} (φ : coherentRealization.obj S ⟶ B)
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hPF : fibrations (MarkedSimplicialPresheafDiagram B) =
      MarkedSimplicialPresheafDiagram.projectiveFibrations B)
    (F : MarkedSimplicialPresheafDiagram B) [IsFibrant F] :
    MarkedSSet.markedAnodyne.rlp ((coherentMarkedUnstraighteningFunctor φ).obj F).hom := by
  let T := constMarkedDiagram B (MarkedSSet.sharp.obj (Δ[0] : SSet.{v}))
  let p := toTerminalMarkedDiagram F
  let eTT : ⊤_ (MarkedSimplicialPresheafDiagram B) ≅ T :=
    terminalIsTerminal.uniqueUpToIso (isTerminalConstSharpPoint B)
  have hp : MarkedSimplicialPresheafDiagram.projectiveFibrations B p := by
    rw [← hPF]
    have hEq : p = terminal.from F ≫ eTT.hom := (isTerminalConstSharpPoint B).hom_ext _ _
    rw [hEq]
    exact (fibrations _).comp_mem _ _ (mem_fibrations (terminal.from F))
      (MorphismProperty.of_isIso _ eTT.hom)
  let U := coherentMarkedUnstraighteningFunctor φ
  let hAdj := coherentMarkedStraighteningAdjunction φ
  have hT : IsTerminal (U.obj T) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ hAdj.homEquiv X T ((isTerminalConstSharpPoint B).from _))
      (fun X f ↦ by
        apply (hAdj.homEquiv X T).symm.injective
        rw [Equiv.symm_apply_apply]
        exact (isTerminalConstSharpPoint B).hom_ext _ _)
  have hS : IsTerminal (Over.mk (𝟙 (MarkedSSet.sharp.obj S))) := Over.mkIdTerminal
  let eT : U.obj T ≅ Over.mk (𝟙 (MarkedSSet.sharp.obj S)) := hT.uniqueUpToIso hS
  intro A C i hi
  constructor
  intro a b sq
  let i' : Over.mk (i ≫ b) ⟶ Over.mk b := Over.homMk i rfl
  have hTriv := coherentMarkedStraightening_map_projectiveTrivialCofibration φ i' hi
  have hL : HasLiftingProperty i' (U.map p) :=
    (hAdj.hasLiftingProperty_iff i' p).1 (hTriv p hp)
  have hLe : HasLiftingProperty i' (U.map p ≫ eT.hom) := inferInstance
  let a' : Over.mk (i ≫ b) ⟶ U.obj F := Over.homMk a sq.w
  let b' : Over.mk b ⟶ Over.mk (𝟙 (MarkedSSet.sharp.obj S)) := Over.homMk b (Category.comp_id b)
  have hsq : CommSq a' i' (U.map p ≫ eT.hom) b' := ⟨hS.hom_ext _ _⟩
  let _ := hLe
  exact CommSq.HasLift.mk'
    ⟨hsq.lift.left, congrArg Over.Hom.left hsq.fac_left, Over.w hsq.lift⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Theorem 3.2.0.1 / Remark 3.3.2.3 (existence of classifying functors).** Every Cartesian
fibration `p : E ⟶ S` admits a classifying functor
`χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v}` in the sense of
HTT Definition 3.3.2.2 (`ClassifiesCartesianFibration`). -/
theorem exists_classifiesCartesianFibration {E S : SSet.{v}} {p : E ⟶ S}
    (hp : IsCartesianFibration p) :
    ∃ χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v},
      ClassifiesCartesianFibration p χ := by
  let B := coherentRealization.obj S
  let L := SSet.uliftFunctor.{v + 1, v}
  obtain ⟨slice, projective, quillen, _, hSW, hAllCof, _, _, hPF, _, hCrit⟩ :=
    exists_originalMarkedStraighteningIdentityLabelEquivalence.{v}
  let : ModelCategory (MarkedSSetOver S) := slice S
  let : ModelCategory (MarkedSimplicialPresheafDiagram B) := projective B
  let M : MarkedSSetOver S := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
  let : IsCofibrant M := hAllCof S M
  -- Projectively fibrant replacement of `St⁺_{𝟙 B}(E♮)`
  let fac := factorizationData (trivialCofibrations (MarkedSimplicialPresheafDiagram B))
    (fibrations (MarkedSimplicialPresheafDiagram B))
    (terminal.from ((coherentMarkedStraighteningFunctor (𝟙 B)).obj M))
  let F : MarkedSimplicialPresheafDiagram B := fac.Z
  let η : (coherentMarkedStraighteningFunctor (𝟙 B)).obj M ⟶ F := fac.i
  have hη : WeakEquivalence η := ((mem_trivialCofibrations_iff η).1 fac.hi).2
  have hF : IsFibrant F := by
    rw [isFibrant_iff, fibration_iff]
    have hTerm : terminal.from F = fac.p := terminal.hom_ext _ _
    rw [hTerm]
    exact fac.hp
  obtain ⟨hQ, hM⟩ := markedValues_of_projectiveFibrant (hPF B) F
  -- Adjoint comparison `u : E♮ ⟶ Un⁺_{𝟙 B}(F)` is a Cartesian equivalence by HTT 3.2.0.1
  let u : M ⟶ (coherentMarkedUnstraighteningFunctor (𝟙 B)).obj F :=
    (coherentMarkedStraighteningAdjunction (𝟙 B)).homEquiv M F η
  have huW : WeakEquivalence u := by
    apply (hCrit S M F u).2
    dsimp only [u]
    rw [Equiv.symm_apply_apply]
    exact hη
  have huCartEq : MarkedSSet.IsCartesianEquivalence u := by
    have h := (weakEquivalence_iff u).1 huW
    rw [hSW S] at h
    exact h
  -- `Un⁺_{𝟙 B}(F)` is a naturally marked Cartesian fibration
  have hUnRlp := rlp_markedAnodyne_unstraightening_of_projectiveFibrant (𝟙 B) (hPF B) F
  obtain ⟨hq, hUnMark⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1 hUnRlp
  let q : ((coherentUnstraighteningFunctor (𝟙 B)).obj F.diagram).left ⟶ S :=
    ((coherentUnstraighteningFunctor (𝟙 B)).obj F.diagram).hom
  have hq' : IsCartesianFibration q := hq
  let u₀ : E ⟶ ((coherentUnstraighteningFunctor (𝟙 B)).obj F.diagram).left := u.left.hom
  have hu₀_over : u₀ ≫ q = p := congrArg MarkedSSet.Hom.hom (Over.w u)
  have hu₀_cart : ∀ e : (Δ[1] : SSet.{v}) ⟶ E,
      IsCartesianEdge p e → IsCartesianEdge q (e ≫ u₀) := by
    intro e he
    have hm : e ≫ u₀ ∈ ((coherentMarkedUnstraighteningFunctor (𝟙 B)).obj F).left.marked :=
      u.left.map_mem he
    change e ≫ u₀ ∈ (MarkedSSet.natural q hq').marked
    have hEqMark : ((coherentMarkedUnstraighteningFunctor (𝟙 B)).obj F).left.marked =
        (MarkedSSet.natural q hq').marked := by
      have h : ∀ A B : MarkedSSet.{v}, A = B →
          (hobj : A.obj = B.obj) → ∀ a : (Δ[1] : SSet.{v}) ⟶ A.obj,
            a ∈ A.marked → a ≫ eqToHom hobj ∈ B.marked := by
        rintro A _ rfl _ a ha; simpa only [eqToHom_refl, Category.comp_id] using ha
      ext a
      constructor
      · intro ha
        simpa only [eqToHom_refl, Category.comp_id] using h _ _ hUnMark rfl a ha
      · intro ha
        simpa only [eqToHom_refl, Category.comp_id] using h _ _ hUnMark.symm rfl a ha
    exact hEqMark ▸ hm
  -- Extract categorical equivalence on underlying simplicial sets via HTT 3.3.1.5
  let eNat : ((coherentMarkedUnstraighteningFunctor (𝟙 B)).obj F) ≅
      MarkedSSetOver.mk (MarkedSSet.natural q hq') q :=
    Over.isoMk (eqToIso hUnMark) (by
      apply MarkedSSet.hom_ext
      have hu : (eqToHom hUnMark).hom = 𝟙 _ := by
        change MarkedSSet.forget.map (eqToHom hUnMark) = _
        rw [eqToHom_map]
        rfl
      change (eqToHom hUnMark).hom ≫ q = q
      rw [hu, Category.id_comp])
  have huNatEq : MarkedSSet.IsCartesianEquivalence
      ((MarkedSSet.naturalOverHomEquiv hp hq').symm ⟨Over.homMk u₀ hu₀_over, hu₀_cart⟩) := by
    have hEq : ((MarkedSSet.naturalOverHomEquiv hp hq').symm ⟨Over.homMk u₀ hu₀_over, hu₀_cart⟩) =
        u ≫ eNat.hom := by
      apply Over.OverMorphism.ext
      apply MarkedSSet.hom_ext
      have hu : (eqToHom hUnMark).hom = 𝟙 _ := by
        change MarkedSSet.forget.map (eqToHom hUnMark) = _
        rw [eqToHom_map]
        rfl
      change u₀ = u₀ ≫ (eqToHom hUnMark).hom
      rw [hu]
      exact (Category.comp_id u₀).symm
    rw [hEq]
    exact (MarkedSSet.cartesianEquivalences S).comp_mem u eNat.hom huCartEq
      (MarkedSSet.isCartesianEquivalence_of_isIso eNat.hom)
  have hu₀_cat : SimplicialMap.IsCategoricalEquivalence u₀ :=
    ((cartesianFibrationEquivalence_tfae hp hq' u₀ hu₀_over hu₀_cart).out 3 1).1 huNatEq
  -- Lift to `SSet.{v + 1}` and compose with the pullback isomorphism for `ambientUniversalProjection`
  let Φ := ambientLabelOfFibrant F hQ hM
  let χ : L.obj S ⟶ ambientOppositeCatInfinity.{v} :=
    coherentRealizationAdjunction.homEquiv (L.obj S) ambientOppositeQuasicategories.{v}
      (liftLabel (𝟙 B) ≫ Φ)
  let isoPb : Over.mk (L.map q) ≅ Over.mk (pullback.snd ambientUniversalProjection.{v}.hom χ) :=
    liftedUnstraighteningToAmbientPullbackIso F hQ hM (𝟙 B)
  let f : L.obj E ⟶ pullback ambientUniversalProjection.{v}.hom χ :=
    L.map u₀ ≫ isoPb.hom.left
  refine ⟨χ, hp, f, ?_, ?_, ?_⟩
  · dsimp only [f]
    rw [Category.assoc]
    have hw : isoPb.hom.left ≫ pullback.snd ambientUniversalProjection.{v}.hom χ = L.map q :=
      Over.w isoPb.hom
    rw [hw, ← L.map_comp, hu₀_over]
  · intro e he
    let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{v, v + 1}
    let e1 := uliftStdIso.{v, v + 1} ⦋1⦌
    let e₀ : (Δ[1] : SSet.{v}) ⟶ E := ff.preimage (e1.hom ≫ e)
    have heEq : e1.inv ≫ L.map e₀ = e := by
      dsimp only [e₀]; rw [ff.map_preimage, Iso.inv_hom_id_assoc]
    have he₀ : IsCartesianEdge p e₀ :=
      isCartesianEdge_of_uliftFunctor_map (heEq.symm ▸ he)
    have he₀u : IsCartesianEdge (L.map q) (e ≫ L.map u₀) := by
      have h : e ≫ L.map u₀ = e1.inv ≫ L.map (e₀ ≫ u₀) := by
        rw [← heEq, Category.assoc, ← L.map_comp]
      rw [h]
      exact isCartesianEdge_uliftFunctor_map (hu₀_cart e₀ he₀)
    dsimp only [f]
    rw [← Category.assoc]
    exact MarkedSSet.isCartesianEdge_iso_hom isoPb (e ≫ L.map u₀) he₀u
  · apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    exact SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_uliftFunctor_map hu₀_cat.categoricalEquivalences)
      (SSet.categoricalEquivalences.of_isIso isoPb.hom.left)

/-- For any quasicategory `X` admitting finite limits (`AdmitsFiniteColimits X.op`), the Cartesian
fibration `arrowEndpoint X 1 : O_X ⟶ X` admits a classifying functor into
`ambientOppositeCatInfinity`. -/
theorem exists_classifiesCartesianFibration_arrowTarget {X : SSet.{v}} [X.Quasicategory]
    (hFinLim : AdmitsFiniteColimits X.op) :
    ∃ χ : (SSet.uliftFunctor.{v + 1, v}).obj X ⟶ ambientOppositeCatInfinity.{v},
      ClassifiesCartesianFibration (arrowEndpoint X 1) χ :=
  exists_classifiesCartesianFibration
    (isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op hFinLim)

/-- **HTT Proposition 6.1.1.4 (unconditional, arbitrary ambient universe).** Let `X` be an
∞-category which admits finite limits (`AdmitsFiniteColimits X.op`). The following are equivalent:
1. `X` is `u`-presentable and `u`-small colimits in `X` are universal.
2. The Cartesian fibration `arrowEndpoint X 1 : O_X ⟶ X` is classified by a functor
   `χ : X↑ ⟶ ambientOppositeCatInfinity.{max u v}` factoring through `prLOp.{u, v}`. -/
theorem presentable_and_universalColimits_iff_classified_by_prLOp
    {X : SSet.{max u v}} [X.Quasicategory] (hFinLim : AdmitsFiniteColimits X.op) :
    (IsPresentableQuasicategory.{u, max u v} X ∧ HasSmallUniversalColimits.{max u v, u} X) ↔
      ∃ χ : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶
          ambientOppositeCatInfinity.{max u v},
        ClassifiesCartesianFibration (arrowEndpoint X 1) χ ∧ FactorsThroughPrLOp.{u, v} χ :=
  presentable_and_universalColimits_iff_exists_classifying_prLOp.{u, v} hFinLim
    (exists_classifiesCartesianFibration_arrowTarget hFinLim)

/-- **HTT Proposition 6.1.1.4 (unconditional, canonical large specialization `X : SSet.{u + 1}`,
`largePrLOp.{u} ⊆ ambientOppositeCatInfinity.{u + 1} ≅ largeCatInfinity.{u}.op`).** Let `X` be a
large ∞-category admitting finite limits. Then `X` is `u`-presentable with universal `u`-small
colimits if and only if `arrowEndpoint X 1 : O_X ⟶ X` is classified by a functor factoring through
`largePrLOp.{u}`. -/
theorem presentable_and_universalColimits_iff_classified_by_largePrLOp
    {X : SSet.{u + 1}} [X.Quasicategory] (hFinLim : AdmitsFiniteColimits X.op) :
    (IsPresentableQuasicategory.{u, u + 1} X ∧ HasSmallUniversalColimits.{u + 1, u} X) ↔
      ∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ ambientOppositeCatInfinity.{u + 1},
        ClassifiesCartesianFibration (arrowEndpoint X 1) χ ∧ FactorsThroughPrLOp.{u, u + 1} χ :=
  presentable_and_universalColimits_iff_classified_by_prLOp.{u, u + 1} hFinLim

end

end HigherToposTheory
