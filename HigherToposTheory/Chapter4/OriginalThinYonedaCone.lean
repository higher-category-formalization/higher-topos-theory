module

import all HigherToposTheory.Chapter4.OriginalThinConeRecognition
import all HigherToposTheory.Chapter4.StrictEnrichedConeNerve
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeRepresentableYoneda
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalReplacementSupport
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalPairTransfer
import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralDiagramEvaluation

/-!
# The Yoneda image of the original opposite thin cocone

Take the opposite of the supplied coherent nerve cocone, lift its shape,
and apply the native covariant representables in the literal coefficient
support. The apex and the restriction are computed on that cone map.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory.StrictSimplicialDiagrams
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.StrictEnrichedCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

universe u

local instance (priority := 2000) :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (priority := 2000) :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {I C : Type u} [SmallCategory I] [SimplicialCategory I]
  [SmallCategory C] [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C}
  (c : StrictEnrichedCocone F)
  (hK : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)

local notation "Opp" => NativeCoherentOpposite.O (EnrichedCat.of SSet C)
local notation "Coefficients" =>
  StrictSimplicialDiagrams.coefficientSupport (EnrichedCat.of SSet C)
private abbrev L : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1,u}

private def supportedCovariantYoneda :
    EnrichedFunctor SSet.{u} Cᵒᵖ (Coefficients).FullSubcategory where
  obj x := ⟨(SimplicialPresheaf.nativeYoneda Opp).obj x, covariantRepresentableProperty hK x.unop⟩
  map := (SimplicialPresheaf.nativeYoneda Opp).map
  map_id := (SimplicialPresheaf.nativeYoneda Opp).map_id
  map_comp := (SimplicialPresheaf.nativeYoneda Opp).map_comp

private def liftedNerveMap {D : Type u} [SmallCategory D] [SimplicialCategory D]
    {A : Type (u + 1)} [Category.{u} A] [SimplicialCategory A] (g : EnrichedFunctor SSet.{u} D A) :
    L.obj (SimplicialNerve D) ⟶ enrichedNerve A where
  app _ := ↾fun s ↦ s.down.comp SSet.{u} g
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun s ↦
    EnrichedFunctor.comp_assoc (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap) s.down g

private theorem liftedNerveMap_comp {D E : Type u} [SmallCategory D] [SimplicialCategory D]
    [SmallCategory E] [SimplicialCategory E] {A : Type (u + 1)} [Category.{u} A] [SimplicialCategory A]
    (f : EnrichedFunctor SSet.{u} D E) (g : EnrichedFunctor SSet.{u} E A) :
    L.map (SimplicialNerve.map f) ≫ liftedNerveMap g = liftedNerveMap (f.comp SSet.{u} g) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact (EnrichedFunctor.comp_assoc s.down f g).symm

/-- The actual transported opposite cone in the coherent nerve of the
literal coefficient support, on the lifted original opposite index. -/
def originalThinYonedaCone :
    simplicialLeftCone (L.obj (SimplicialNerve I).op) ⟶ enrichedNerve (Coefficients).FullSubcategory :=
  (uliftStdJoinIso.{u, u + 1} ⦋0⦌ (SimplicialNerve I).op).inv ≫
    L.map (oppositeCoconeDiagram c.nerve ≫ (simplicialNerveOppositeIso C).hom) ≫
      liftedNerveMap (supportedCovariantYoneda hK)

/-- The base is the nerve of the original opposite diagram of covariant
representables, along the exact original nerve-opposite comparison. -/
theorem originalThinYonedaCone_base :
    simplicialLeftConeDiagram.app (L.obj (SimplicialNerve I).op) ≫ c.originalThinYonedaCone hK =
      L.map (simplicialNerveOppositeIso I).hom ≫
        liftedNerveMap ((StrictEnrichedCone.oppositeDiagram F).comp SSet.{u} (supportedCovariantYoneda hK)) := by
  let K := (SimplicialNerve I).op
  let e := uliftStdJoinIso.{u, u + 1} ⦋0⦌ K
  have h : simplicialLeftConeDiagram.app (L.obj K) ≫ e.inv =
      L.map (simplicialLeftConeDiagram.app K) := by
    change LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] (L.obj K) ≫ e.inv =
      L.map (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K)
    rw [← uliftStdJoinIso_inr.{u, u + 1} ⦋0⦌ K, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hsmall : simplicialLeftConeDiagram.app K ≫ oppositeCoconeDiagram c.nerve ≫
      (simplicialNerveOppositeIso C).hom =
      (simplicialNerveOppositeIso I).hom ≫ SimplicialNerve.map (StrictEnrichedCone.oppositeDiagram F) := by
    change simplicialJoinInr Δ[0] K ≫ oppositeCoconeDiagram c.nerve ≫
      (simplicialNerveOppositeIso C).hom = _
    rw [oppositeCoconeDiagram_restrict_assoc]
    change opFunctor.map (simplicialRightConeDiagram.app (SimplicialNerve I) ≫ c.nerve) ≫
      (simplicialNerveOppositeIso C).hom = _
    rw [c.nerve_base]
    exact StrictEnrichedCone.oppositeNerve_naturality F
  unfold originalThinYonedaCone
  rw [← Category.assoc, h, ← Functor.map_comp_assoc, hsmall, Functor.map_comp,
    Category.assoc, liftedNerveMap_comp]


/-- The apex is the supported Yoneda image of exactly the original apex
object, read in the opposite enrichment. -/
theorem originalThinYonedaCone_apex :
    simplicialLeftConePoint.app (L.obj (SimplicialNerve I).op) ≫ c.originalThinYonedaCone hK =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        L.map (SSet.yonedaEquiv.symm ((simplicialNerveVertexEquiv Cᵒᵖ).symm (op c.pt))) ≫
          liftedNerveMap (supportedCovariantYoneda hK) := by
  let N := SimplicialNerve I
  let e := oppositeUnderJoinSimplexIso N ⦋0⦌
  let l := uliftStdJoinIso.{u, u + 1} ⦋0⦌ N.op
  let p := uliftStdIso.{u, u + 1} ⦋0⦌
  have ha : simplicialLeftConePoint.app N.op ≫ e.inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (simplicialRightConePoint.app N) := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    have hp := oppositeUnderJoinSimplexIso_free N ⦋0⦌
    change SSet.opFunctor.map (simplicialRightConePoint.app N) ≫ e.hom =
      (stdSimplex.opIso ⦋0⦌).hom ≫ simplicialLeftConePoint.app N.op at hp
    rw [hp, Iso.inv_hom_id_assoc]
  have hsmall : simplicialLeftConePoint.app N.op ≫
      oppositeCoconeDiagram c.nerve ≫ (simplicialNerveOppositeIso C).hom =
      SSet.yonedaEquiv.symm ((simplicialNerveVertexEquiv Cᵒᵖ).symm (op c.pt)) := by
    change simplicialLeftConePoint.app N.op ≫
      (e.inv ≫ SSet.opFunctor.map c.nerve) ≫ (simplicialNerveOppositeIso C).hom = _
    rw [← Category.assoc, ← Category.assoc, ha, Category.assoc (stdSimplex.opIso ⦋0⦌).inv,
      ← Functor.map_comp, c.nerve_apex, Category.assoc]
    apply SSet.yonedaEquiv.injective
    apply (simplicialNerveVertexEquiv Cᵒᵖ).injective
    rfl
  have hlarge : simplicialLeftConePoint.app (L.obj N.op) ≫ l.inv =
      p.inv ≫ L.map (simplicialLeftConePoint.app N.op) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    have hl := uliftStdJoinIso_inl.{u, u + 1} ⦋0⦌ N.op
    change L.map (simplicialLeftConePoint.app N.op) ≫ l.hom =
      p.hom ≫ simplicialLeftConePoint.app (L.obj N.op) at hl
    rw [hl, Iso.inv_hom_id_assoc]
  unfold originalThinYonedaCone
  rw [← Category.assoc, hlarge]
  simp only [Category.assoc, ← Functor.map_comp_assoc]
  rw [hsmall]


private abbrev leftConeCylinder (K : SSet.{u + 1}) :
    K ⊗ Δ[1] ⟶ simplicialLeftCone K :=
  lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (fst K Δ[1])) (snd K Δ[1]) ≫
    fatJoinCylinderComparison (Δ[0] : SSet.{u + 1}) K

/-- The arrow determined by the transported original thin Yoneda cone. Its
uncurried form is the left-cone cylinder followed by that very cone. -/
def originalThinYonedaConeArrow :
    (Δ[1] : SSet.{u + 1}) ⟶
      functorSimplicialSet (L.obj (SimplicialNerve I).op) (enrichedNerve (Coefficients).FullSubcategory) :=
  curry (leftConeCylinder _ ≫ c.originalThinYonedaCone hK)

end

end HigherToposTheory.StrictEnrichedCocone
