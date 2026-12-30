module

public import HigherToposTheory.Chapter3.MarkedPresheafComponentReflection
public import HigherToposTheory.Chapter3.MarkedRelativeCellComparison
import all HigherToposTheory.Chapter3.MarkedPresheafProjectiveModel
import all HigherToposTheory.Chapter3.MarkedPresheafFullyFaithfulExtension
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter1.SmallObjectPreservation
import Mathlib.CategoryTheory.MorphismProperty.RetractArgument

public section

open CategoryTheory CategoryTheory.EnrichedCategory CategoryTheory.SmallObject HomotopicalAlgebra
  Limits MorphismProperty MonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)

/-- The original restriction preserves all objectwise marked trivial fibrations. -/
theorem projectiveTrivialFibrations_restrict {F G : MarkedSimplicialPresheafDiagram D} (p : F ⟶ G)
    (hp : projectiveTrivialFibrations D p) : projectiveTrivialFibrations B ((restrict i).map p) := by
  intro b
  let e := restrictionValueNatIso i b
  let a : Arrow.mk (component ((restrict i).map p) b) ≅ Arrow.mk (component p (i.obj b)) :=
    Arrow.isoMk (e.app F) (e.app G) (e.hom.naturality p).symm
  exact (MarkedSSet.cofibrations.rlp.arrow_mk_iso_iff a).2 (hp (i.obj b))

/-- The original left extension preserves projective cofibrations. -/
theorem projectiveCofibrations_extend {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G)
    (hf : projectiveCofibrations B f) : projectiveCofibrations D ((extend i).map f) := by
  intro X Y p hp
  exact ((extendAdjunction i).hasLiftingProperty_iff f p).2
    (hf _ (projectiveTrivialFibrations_restrict i p hp))

variable [IsLocallyPresentable.{u} MarkedSSet.{u}]
  [absoluteCartesianEquivalences.{u}.IsStableUnderRetracts]

local notation "C" => MarkedSimplicialPresheafDiagram B

set_option maxHeartbeats 1200000 in
/-- Homwise absolute weak equivalence of the label functor makes the actual
extension unit projectively weak on every diagram projectively cofibrant
from an initial object. -/
theorem projectiveWeakEquivalences_extendUnit_of_initialCofibration
    (I : MorphismProperty MarkedSSet.{u}) [IsSmall.{u} I]
    (hI : I.rlp = MarkedSSet.cofibrations.rlp)
    (hi : ∀ x y : B, absoluteCartesianEquivalences (sharp.map (i.map x y)))
    {A F : C} (hA : IsInitial A) (hF : projectiveCofibrations B (hA.to F)) :
    projectiveWeakEquivalences B ((extendAdjunction i).unit.app F) := by
  let : IsLocallyPresentable.{u} C := isLocallyPresentable_of_markedValues
  let J := markedEvaluationGenerators B I
  let : IsSmall.{u} J := isSmall_ofHoms _
  have hJ : J.rlp = projectiveTrivialFibrations B := by
    change (markedEvaluationGenerators B I).rlp = _
    rw [markedEvaluationGenerators_rlp, hI]
    rfl
  let sources : J.toSet → C := fun q ↦ q.1.left
  obtain ⟨κ, hκ, hSmall⟩ := (ObjectProperty.ofObj sources).le_isCardinalPresentable
  let : Fact κ.IsRegular := hκ
  let : OrderBot κ.ord.ToType := cardinalIterationOrderBot (κ := κ)
  let : J.IsCardinalForSmallObjectArgument κ :=
    isCardinalForSmallObjectArgument J κ (fun q ↦ hSmall _ (ObjectProperty.ofObj.mk q))
  let f := hA.to F
  let c := relativeCellComplexιObj J κ f
  let p := πObj J κ f
  let : HasLiftingProperty f p := hF _ (hJ ▸ rlp_πObj J κ f)
  let r := (RetractArrow.ofLeftLiftingProperty (ιObj_πObj J κ f)).right
  intro b
  let P := overPointFunctor.{u}
  let : P.IsEquivalence := (show (Over.equivalenceOfIsTerminal isTerminalSharpPoint).inverse.IsEquivalence
    from inferInstance)
  let L := (𝟭 C) ⋙ (evaluate b ⋙ P)
  let R := (extend i ⋙ restrict i) ⋙ (evaluate b ⋙ P)
  let e := restrictionValueNatIso i b
  let R' := extend i ⋙ evaluate (i.obj b) ⋙ P
  let ar := Functor.whiskerRight (extendAdjunction i).unit (evaluate b ⋙ P)
  let : PreservesColimits (evaluate b) := (cofreeMarkedEvaluationAdjunction b).leftAdjoint_preservesColimits
  let : PreservesColimits (evaluate (i.obj b)) :=
    (cofreeMarkedEvaluationAdjunction (i.obj b)).leftAdjoint_preservesColimits
  let : PreservesColimits (extend i) := (extendAdjunction i).leftAdjoint_preservesColimits
  let pR : R ≅ R' := (Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft (extend i)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e P)
  let : PreservesColimits R := preservesColimits_of_natIso pR.symm
  let : PreservesFiniteColimits L := inferInstanceAs (PreservesFiniteColimits ((𝟭 C) ⋙ (evaluate b ⋙ P)))
  let : PreservesFiniteColimits R := preservesFiniteColimits_of_natIso pR.symm
  let a0 : IsCartesianEquivalence (ar.app A) := by
    let : IsIso (ar.app A) := isIso_of_isInitial (hA.isInitialObj L) (hA.isInitialObj R) _
    exact isCartesianEquivalence_of_isIso _
  have hL {X Y : C} (g : X ⟶ Y) (hg : projectiveCofibrations B g) : cofibrationsOver _ (L.map g) :=
    cofibrations_evaluate b g hg
  have hR {X Y : C} (g : X ⟶ Y) (hg : projectiveCofibrations B g) : cofibrationsOver _ (R.map g) := by
    let E := evaluate (i.obj b)
    let G₀ := (extend i).map g
    let k := (extend i ⋙ restrict i ⋙ evaluate b).map g
    let j : Arrow.mk k ≅ Arrow.mk (E.map G₀) :=
      Arrow.isoMk (e.app _) (e.app _) ((e.hom.naturality G₀).symm)
    exact (MarkedSSet.cofibrations.arrow_mk_iso_iff j).2
      (cofibrations_evaluate _ _ (projectiveCofibrations_extend i g hg))
  have hGen (q : J.toSet) : projectiveCofibrations B (J.homFamily q) := by
    change (projectiveTrivialFibrations B).llp (J.homFamily q)
    rw [← hJ]
    exact le_llp_rlp J _ q.prop
  have hGood₀ (q : J.toSet) : IsCartesianEquivalence (ar.app q.val.left) := by
    rcases q with ⟨⟨U, V, m⟩, h⟩
    change markedEvaluationGenerators B I m at h
    rcases h with ⟨⟨x, g⟩⟩
    exact projectiveWeakEquivalences_extendUnit_free i hi x g.val.left b
  have hGood₁ (q : J.toSet) : IsCartesianEquivalence (ar.app q.val.right) := by
    rcases q with ⟨⟨U, V, m⟩, h⟩
    change markedEvaluationGenerators B I m at h
    rcases h with ⟨⟨x, g⟩⟩
    exact projectiveWeakEquivalences_extendUnit_free i hi x g.val.right b
  have ht := isCartesianEquivalence_natTrans_of_relativeCellComplex ar hL hR hGen hGood₀ hGood₁ c a0
  let T₀ := evaluate b
  let T₁ := (extend i ⋙ restrict i) ⋙ evaluate b
  let t := Functor.whiskerRight (extendAdjunction i).unit T₀
  have htr : RetractArrow (t.app F) (t.app (obj J κ f)) :=
    { i := Arrow.homMk (T₀.map r.i) (T₁.map r.i) (t.naturality r.i)
      r := Arrow.homMk (T₀.map r.r) (T₁.map r.r) (t.naturality r.r)
      retract := by
        apply Arrow.hom_ext
        · change T₀.map r.i ≫ T₀.map r.r = 𝟙 _
          rw [← T₀.map_comp, r.retract, T₀.map_id]
        · change T₁.map r.i ≫ T₁.map r.r = 𝟙 _
          rw [← T₁.map_comp, r.retract, T₁.map_id] }
  exact absoluteCartesianEquivalences.of_retract htr ht

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
