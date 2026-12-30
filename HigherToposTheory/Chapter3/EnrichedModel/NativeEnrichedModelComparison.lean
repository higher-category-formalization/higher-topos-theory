module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLiftWeakEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.FilteredEnrichedWeakEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelStructure

/-! # Comparison of the generated and native enriched weak equivalences -/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

universe w v u u' j k

namespace HigherToposTheory.EnrichedModel.SharedSmallCore

section

attribute [local instance] enrichedCategory

variable {S : Type u} {T : Type u'} [Category.{w} S] [Category.{max w v} T]
  [MonoidalCategory S] [MonoidalCategory T] [ModelCategory S] [ModelCategory T]
  [(weakEquivalences S).IsMonoidal] [(weakEquivalences T).IsMonoidal]
  [(weakEquivalences T).IsStableUnderFilteredColimits.{max w v, max w v}]
  [HasColimitsOfSize.{max w v, max w v} T]
  [∀ X : T, PreservesColimitsOfSize.{max w v, max w v} (tensorLeft X)]
  [∀ X : T, PreservesColimitsOfSize.{max w v, max w v} (tensorRight X)]
  [IsLocallyPresentable.{w} (EnrichedCat.{w, u, w} S)]
  [HasColimitsOfSize.{max w v, max w v} (EnrichedCat.{max w v, u', max w v} T)]
  [ModelCategory (EnrichedCat.{w, u, w} S)]
  {F : S ⥤ T} [F.Monoidal] (core : SharedSmallCore (changeBaseLift.{w, v} F))

/-- Generated weak equivalences are native enriched weak equivalences when the
base comparison preserves weak equivalences and the source enriched model has
its native weak class. The conclusion uses no model structure on the target
enriched categories other than the generated one. -/
theorem imageModelStructure_weakEquivalences_le_enrichedWeakEquivalences
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : core.rank ≤ κ)
    (G : Bool → MorphismProperty (EnrichedCat.{w, u, w} S))
    (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.left κ)
    (hright : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.right κ)
    (hI : (G true).rlp = trivialFibrations (EnrichedCat.{w, u, w} S))
    (hJ : (G false).rlp = fibrations (EnrichedCat.{w, u, w} S))
    (hF : ∀ {X Y : S} (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (F.map f))
    (hSource : weakEquivalences (EnrichedCat.{w, u, w} S) = enrichedWeakEquivalences S) :
    letI := core.imageModelStructure κ hκ G hG hleft hright hI hJ
    weakEquivalences (EnrichedCat.{max w v, u', max w v} T) ≤ enrichedWeakEquivalences T := by
  let := core.imageModelStructure κ hκ G hG hleft hright hI hJ
  intro X Y f hf
  obtain ⟨K, _, _, ⟨p⟩⟩ :=
    core.imageWeakEquivalences_filteredPresentation κ hκ G hG hleft hright hI hJ
      (f := Arrow.mk f) hf
  have hStage (a : K) : enrichedWeakEquivalences T (p.diag.obj a).hom := by
    obtain ⟨g, hg, ⟨iso⟩⟩ := p.prop_diag_obj a
    exact ((enrichedWeakEquivalences T).arrow_iso_iff iso).1
      (enrichedWeakEquivalences_changeBaseLift F hF (hSource ▸ hg))
  exact ((enrichedWeakEquivalences_stableUnderFilteredColimits (V := T)).isStableUnderColimitsOfShape K).condition _ _
    (Arrow.leftFunc.mapCocone p.cocone) (Arrow.rightFunc.mapCocone p.cocone)
    (isColimitOfPreserves Arrow.leftFunc p.isColimit)
    (isColimitOfPreserves Arrow.rightFunc p.isColimit)
    (Functor.whiskerLeft p.diag Arrow.leftToRight) hStage _ (fun a ↦ (p.cocone.ι.app a).w)

end

end HigherToposTheory.EnrichedModel.SharedSmallCore

namespace HigherToposTheory

section ModelComparison

variable {J : Type j} [Category.{k} J] {M : Type u} [Category.{w} M]

/-- An injectively fibrant diagram stays injectively fibrant on shrinking the
class of trivial cofibrations in its codomain. -/
theorem isInjectivelyFibrant_of_trivialCofibrations_le
    (original revised : ModelCategory M)
    (h : (letI := revised; trivialCofibrations M) ≤ (letI := original; trivialCofibrations M))
    {P : J ⥤ M} (hP : letI := original; IsInjectivelyFibrant P) :
    letI := revised; IsInjectivelyFibrant P := by
  let sourceTerminal := (letI := original; Functor.isTerminalConst J (terminalIsTerminal (C := M)))
  let := revised
  let targetTerminal := Functor.isTerminalConst J (terminalIsTerminal (C := M))
  let e := sourceTerminal.uniqueUpToIso targetTerminal
  have hSource : injectiveFibrations J M (sourceTerminal.from P) := by
    apply (injectiveFibrations_iff _).2
    intro X Y i hi hw
    have hMem (a : J) : (letI := original; trivialCofibrations M) (i.app a) :=
      h _ ⟨(cofibration_iff _).1 ((injectiveCofibrations_iff i).1 hi a),
        (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff i).1 hw a)⟩
    let := original
    exact (injectiveFibrations_iff _).1 hP i
      ((injectiveCofibrations_iff i).2 (fun a ↦ (cofibration_iff _).2 (hMem a).1))
      ((diagramWeakEquivalences_iff i).2 (fun a ↦ (weakEquivalence_iff _).2 (hMem a).2))
  change injectiveFibrations J M (targetTerminal.from P)
  rw [targetTerminal.hom_ext (targetTerminal.from P) (sourceTerminal.from P ≫ e.hom)]
  let L := injectiveCofibrations J M ⊓ diagramWeakEquivalences J M
  exact L.rlp.comp_mem _ _ hSource (L.rlp.of_isIso e.hom)

/-- A weak replacement witnesses the same homotopy limit after a model change
if the new model admits more weak equivalences and the replacement remains
injectively fibrant. -/
theorem isHomotopyLimit_of_injectiveFibrancyComparison
    (original revised : ModelCategory M) [HasLimitsOfShape J M]
    (hW : (letI := original; weakEquivalences M) ≤ (letI := revised; weakEquivalences M))
    (hF : ∀ {Q : J ⥤ M}, (letI := original; IsInjectivelyFibrant Q) →
      (letI := revised; IsInjectivelyFibrant Q))
    {P : J ⥤ M} {c : Cone P} (hc : letI := original; IsHomotopyLimit c) :
    letI := revised; IsHomotopyLimit c := by
  let := original
  obtain ⟨R, hR⟩ := hc
  let Q := R.diagram
  let r : P ⟶ Q := R.hom
  have hComponent (a : J) : weakEquivalences M (r.app a) :=
    (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff R.hom).1 R.weakEquivalence a)
  have hComparison : weakEquivalences M (limit.lift Q ((Cone.postcompose r).obj c)) :=
    (weakEquivalence_iff _).1 hR
  have hFibrant : IsInjectivelyFibrant Q := R.fibrant
  let := revised
  let T : InjectiveFibrantReplacement P :=
    { diagram := Q
      hom := r
      weakEquivalence := (diagramWeakEquivalences_iff _).2 (fun a ↦
        (weakEquivalence_iff _).2 (hW _ (hComponent a)))
      fibrant := hF hFibrant }
  exact ⟨T, (weakEquivalence_iff _).2 (hW _ hComparison)⟩

/-- A weak replacement witnesses the same homotopy limit after a model change
if the new model admits more weak equivalences and fewer trivial cofibrations. -/
theorem isHomotopyLimit_of_modelComparison
    (original revised : ModelCategory M) [HasLimitsOfShape J M]
    (hW : (letI := original; weakEquivalences M) ≤ (letI := revised; weakEquivalences M))
    (hC : (letI := revised; trivialCofibrations M) ≤ (letI := original; trivialCofibrations M))
    {P : J ⥤ M} {c : Cone P} (hc : letI := original; IsHomotopyLimit c) :
    letI := revised; IsHomotopyLimit c :=
  isHomotopyLimit_of_injectiveFibrancyComparison original revised hW
    (fun hQ ↦ isInjectivelyFibrant_of_trivialCofibrations_le original revised hC hQ) hc

end ModelComparison

end HigherToposTheory
