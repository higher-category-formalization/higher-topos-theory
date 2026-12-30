module

import HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.FilteredContractible
import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-! A split triangle with distinct vertices in the walking isomorphism. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory HigherToposTheory.RelativeHomotopyBoundary
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.RelativeHomotopyNativeBoundary

noncomputable section

private theorem colimit_of_isTerminal {K T : SSet.{2}} (hT : IsTerminal T)
    (c : simplicialRightCone K ⟶ T) : IsColimitDiagram c := by
  let d := simplicialRightConeDiagram.app K ≫ c
  change LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory d) _
  refine LeanFormalizations.Quasicategories.isInitial_iff_boundary.2 fun n f _ ↦
    ⟨(simplicialUndercategoryHomEquiv d _).symm ⟨hT.from _, hT.hom_ext _ _⟩, ?_⟩
  exact (simplicialUndercategoryHomEquiv d _).injective (Subtype.ext (hT.hom_ext _ _))

private abbrev point : SSet.{2} := Δ[0]

private instance : point.KanComplex :=
  LeanFormalizations.Quasicategories.kanComplex_standardPoint

private theorem point_presentable : IsIndPresentableQuasicategory.{0, 2} point := by
  let R : ObjectProperty point.HomotopyCategory := fun _ ↦ True
  let Q := fullSubcategory point R
  let : FunctorToTypes.Small.{0} point := fun _ ↦ small_of_injective stdSimplex.objEquiv.injective
  have hQ : Q = ⊤ := top_le_iff.mp fun _ _ _ ↦ fun _ ↦ trivial
  let e : (Q : SSet.{2}) ≅ point :=
    eqToIso (congrArg (fun S : point.Subcomplex ↦ (S : SSet.{2})) hQ) ≪≫ Subcomplex.topIso point
  have hcol : PresheafAmbient.AdmitsSmallColimits.{0, 2} point := fun d ↦
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
      colimit_of_isTerminal stdSimplex.isTerminalObj₀ _⟩
  refine ⟨⟨Cardinal.aleph0, Cardinal.isRegular_aleph0, ?_⟩, hcol⟩
  apply ((isKappaAccessibleQuasicategory_tfae_in_ambient.{0, 0, 2} point
    Cardinal.isRegular_aleph0).out 3 1).1
  refine ⟨fun {_} [_] _ d ↦ hcol d, R, ⟨point, inferInstance, inferInstance, e.inv,
    categoricalEquivalences.of_isIso _⟩, ?_, ?_⟩
  · intro x K _ hK c _
    let L := SSet.uliftFunctor.{3, 2}
    have hT : IsTerminal (L.obj point) :=
      stdSimplex.isTerminalObj₀.ofIso (LeanFormalizations.Quasicategories.uliftStdIso.{2, 3} ⦋0⦌).symm
    let z := SSet.yonedaEquiv (liftCorepresentingPoint (𝟙 point))
    have he : liftCorepresentingCone c = SSet.const z := hT.hom_ext _ _
    let f := corepresentingSpaces (SSet.const x.val)
    have hf : liftCorepresentingCone c ≫ f = SSet.const (f.app (op ⦋0⦌) z) :=
      (congrArg (· ≫ f) he).trans (SSet.const_comp z f)
    exact hf.symm ▸ isColimitDiagram_const_of_isWeaklyContractible
      ((isWeaklyContractible_ulift_iff.{2, 3} K).2 hK.isWeaklyContractible) _
  · intro S _ _ h y
    exact h ⟨y, fun _ ↦ trivial⟩

private abbrev J : SSet.{2} := coherentIso
private abbrev toPoint : J ⟶ point := stdSimplex.isTerminalObj₀.from J

private theorem walkingIso_vertices_ne : coherentIso.x₀.{2} ≠ coherentIso.x₁ := by
  intro h
  exact Bool.false_ne_true (congrArg (fun x ↦ WalkingIso.equivBool (nerveEquiv x)) h)

private theorem walkingIsoPresentable : IsIndPresentableQuasicategory.{0, 2} coherentIso.{2} := by
  have hi := coherentIso.categoricalEquivalence_sourceInclusion.{2}
  have hp : categoricalEquivalences toPoint := by
    apply categoricalEquivalences.of_precomp _ _ hi
    rw [stdSimplex.isTerminalObj₀.hom_ext
      (coherentIso.sourceInclusion ≫ toPoint) (𝟙 point)]
    exact categoricalEquivalences.id_mem _
  obtain ⟨⟨κ, hκ, A, hA, e, he⟩, _⟩ := point_presentable
  refine ⟨⟨κ, hκ, A, hA, e ≫ coherentIso.sourceInclusion,
    categoricalEquivalences.comp_mem _ _ he hi⟩, fun {K} [_] d ↦ ?_⟩
  let j := simplicialRightConeDiagram.app K
  have hj : Mono j := mono_rightConeInclusion K
  let : HasLiftingProperty j (terminal.from J) := coherentIso.rlp_terminal_from j hj
  let sq : CommSq d j (terminal.from J) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left, (isColimitDiagram_comp_iff_of_categoricalEquivalences hp sq.lift).1
    (colimit_of_isTerminal stdSimplex.isTerminalObj₀ _)⟩

attribute [local instance] quasicategory_simplicialOvercategory

example :
    coherentIso.x₀.{2} ≠ coherentIso.x₁ ∧
    ∃ (τ : SphereTruncation (overcategoryVertex coherentIso.inv.{2}) 1)
      (P : BoundarySourceProduct (triangleEdgeInSlice coherentIso.homInvId.{2}) τ)
      (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice coherentIso.homInvId.{2})) 0)
      (t : (boundarySlice (triangleEdgeInSlice coherentIso.homInvId.{2})) _⦋0⦌)
      (η : Edge (overcategoryVertex P.evaluation) t),
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm η.edge) ∧
      let Q := triangleBoundaryProjection coherentIso.homInvId.{2}
      ∃ (ht : IsTruncatedObject 0 (Q.app (op ⦋0⦌) t))
        (hv : IsTruncatedObject 0 (Q.app (op ⦋0⦌) υ.object))
        (δ : Edge (discreteVertex ht) (discreteVertex hv))
        (e : Edge (Q.app (op ⦋0⦌) t) (Q.app (op ⦋0⦌) υ.object))
        (l : Edge (Q.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) (Q.app (op ⦋0⦌) υ.object)),
        Nonempty δ.InvStruct ∧
        (δ.map (truncatedObjects 0 (pointSlice coherentIso coherentIso.x₀)).ι).edge = e.edge ∧
        Nonempty (Edge.CompStruct (triangleBoundaryEdge coherentIso.homInvId 0 τ P υ)
          (υ.unit.map Q) l) ∧
        Nonempty (Edge.CompStruct (η.map Q) e l) := by
  refine ⟨walkingIso_vertices_ne, ?_⟩
  let s := triangleEdgeInSlice coherentIso.homInvId.{2}
  have hD := isPresentable_pointSlice walkingIsoPresentable coherentIso.x₀
  have hB := isPresentable_pointSlice hD (overcategoryVertex coherentIso.inv.{2})
  have hE := isPresentable_pointSlice hB (overcategoryVertex s)
  obtain ⟨τ⟩ := exists_sphereTruncation hD (overcategoryVertex coherentIso.inv.{2}) 1
  obtain ⟨P⟩ := exists_evaluatedProduct hB (overcategoryVertex τ.evaluation) (overcategoryVertex s)
  obtain ⟨υ⟩ := exists_sphereTruncation hB (overcategoryVertex s) 0
  obtain ⟨t, η, hη⟩ := exists_zeroTruncationUnit hE (overcategoryVertex P.evaluation)
  obtain ⟨ht, hv, δ, e, he, hi, l, h₁, h₂⟩ :=
    exists_splitTriangleBoundaryInverse walkingIsoPresentable coherentIso.homInvId 0 τ P υ η hη
  exact ⟨τ, P, υ, t, η, hη, ht, hv, δ, e, l, hi, he, h₁, h₂⟩

end

end HigherToposTheory.Examples.RelativeHomotopyNativeBoundary
