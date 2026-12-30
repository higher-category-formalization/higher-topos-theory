module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.PosetIndex
public import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
import LeanFormalizations.Quasicategories.OvercategoryRightFibration

/-!
# Coherent evaluation for HTT Proposition A.3.6.15

Take the original evaluation into the slice with tip `X`. Lift the inverse
of the product comparison in the diagram category to that slice. The
result defines a section of the actual twisted arrow mapping-space family.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {B C : SSet.{u}}

/-- A diagram as a vertex of the corresponding functor quasicategory. -/
abbrev diagramVertex (F : B ⟶ C) : ((ihom B).obj C) _⦋0⦌ :=
  functionSpaceVertexEquiv B C F

/-- The slice for a specified evaluation target. -/
abbrev PointSlice (x : C _⦋0⦌) :=
  leftJoinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)

/-- The source of a map into the specified evaluation target. -/
abbrev sliceSource (x : C _⦋0⦌) : PointSlice x ⟶ C :=
  leftJoinExtensionsProjection (SSet.const x)

/-- The slice diagram of a supplied evaluation cocone. -/
def evaluationSlice (x : C _⦋0⦌) (e : simplicialJoin B (Δ[0] : SSet.{u}) ⟶ C)
    (he : simplicialJoinInr B Δ[0] ≫ e = SSet.const x) : B ⟶ PointSlice x :=
  (simplicialJoinUnderRightAdjunction Δ[0]).homEquiv B (Under.mk (SSet.const x))
    (Under.homMk e he)

theorem evaluationSlice_source (x : C _⦋0⦌) (e : simplicialJoin B (Δ[0] : SSet.{u}) ⟶ C)
    (he : simplicialJoinInr B Δ[0] ≫ e = SSet.const x) :
    evaluationSlice x e he ≫ sliceSource x = simplicialJoinInl B Δ[0] ≫ e :=
  simplicialJoinUnderRight_homEquiv_projection
    (p := Under.mk (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) (U := B) (Under.homMk e he)

/-- The inverse of the original product comparison, lifted with the supplied
evaluation as its terminal vertex. The lift records the original diagram
simultaneously at every simplex. -/
structure EvaluationTransport {T P : B ⟶ C} (x : C _⦋0⦌)
    (p : ((ihom B).obj C).Edge (diagramVertex P) (diagramVertex T))
    (e : B ⟶ PointSlice x) where
  evaluation : B ⟶ PointSlice x
  source : evaluation ≫ sliceSource x = T
  inverse : ((ihom B).obj C).Edge (diagramVertex T) (diagramVertex P)
  leftInverse : homMk p ≫ homMk inverse = 𝟙 _
  rightInverse : homMk inverse ≫ homMk p = 𝟙 _
  lift : ((ihom B).obj (PointSlice x)).Edge (diagramVertex evaluation) (diagramVertex e)
  projects : SSet.yonedaEquiv.symm lift.edge ≫ (ihom B).map (sliceSource x) =
    SSet.yonedaEquiv.symm inverse.edge

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise product equivalences suffice to transport the original evaluation
as a coherent diagram of arrows with fixed target. -/
theorem exists_evaluationTransport [C.Quasicategory] {T P : B ⟶ C}
    (x : C _⦋0⦌) (p : ((ihom B).obj C).Edge (diagramVertex P) (diagramVertex T))
    (e : B ⟶ PointSlice x) (he : e ≫ sliceSource x = P)
    (hp : ∀ a, IsIso (homMk (p.map (PointwiseIsomorphisms.evaluation B C a)))) :
    Nonempty (EvaluationTransport x p e) := by
  let π := (ihom B).map (sliceSource x)
  let h : IsIso (homMk p) := (PointwiseIsomorphisms.isIso_homMk_iff p).2 hp
  obtain ⟨q, hq⟩ := exists_edge_of_homotopyCategory_hom (inv (homMk p))
  change ((ihom B).obj C).Edge (diagramVertex T) (diagramVertex P) at q
  let r : (Δ[1] : SSet.{u}) ⟶ (ihom B).obj C := SSet.yonedaEquiv.symm q.edge
  let v : (Δ[0] : SSet.{u}) ⟶ (ihom B).obj (PointSlice x) :=
    SSet.yonedaEquiv.symm (diagramVertex e)
  have hv : v ≫ π = stdSimplex.δ 0 ≫ r := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, functionSpaceVertexEquiv_post, he]
    exact q.tgt_eq.symm
  have hπ : rightFibrations π :=
    rightFibrations_ihom_map B (rightFibrations_leftJoinExtensionsProjection _)
  let sq : CommSq v (stdSimplex.δ 0) π r := ⟨hv⟩
  let hornInclusion := (horn 1 (1 : Fin 2) : (Δ[1] : SSet.{u}).Subcomplex).ι
  have hl : HasLiftingProperty (stdSimplex.δ (0 : Fin 2)) π :=
    (HasLiftingProperty.iff_of_arrow_iso_left
      (Arrow.isoMk' _ hornInclusion terminalHornIso (Iso.refl _) (by
        simpa only [Iso.refl_hom, Category.comp_id] using terminalHornIso_hom_ι)) π).2
      (hπ hornInclusion (rightHornInclusions.intro 1 (by decide)))
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  let sourceVertex := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ l.l)
  let s := (functionSpaceVertexEquiv B (PointSlice x)).symm sourceVertex
  have hs : diagramVertex s = sourceVertex := Equiv.apply_symm_apply _ _
  have hsp : s ≫ sliceSource x = T := by
    apply (functionSpaceVertexEquiv B C).injective
    rw [← functionSpaceVertexEquiv_post]
    change π.app (op ⦋0⦌) (diagramVertex s) = diagramVertex T
    rw [hs]
    change π.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ l.l)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, l.fac_right]
    exact q.src_eq
  refine ⟨⟨s, hsp, q, ?_, ?_, ⟨SSet.yonedaEquiv l.l, ?_, ?_⟩, ?_⟩⟩
  · exact (congrArg (fun k ↦ homMk p ≫ k) hq).trans (IsIso.hom_inv_id _)
  · exact (congrArg (fun k ↦ k ≫ homMk p) hq).trans (IsIso.inv_hom_id _)
  · change ((ihom B).obj (PointSlice x)).δ 1 (SSet.yonedaEquiv l.l) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact hs.symm
  · change ((ihom B).obj (PointSlice x)).δ 0 (SSet.yonedaEquiv l.l) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, l.fac_left, Equiv.apply_symm_apply]
  · change SSet.yonedaEquiv.symm (SSet.yonedaEquiv l.l) ≫ π = r
    rw [Equiv.symm_apply_apply]
    exact l.fac_right

/-- A section with this base computes the end over the opposite of the supplied
right-fibration indexing simplicial set. -/
abbrev MappingEnd (F : B ⟶ C) (G : B ⟶ C.op) :=
  sectionSpace (twistedArrowProjection C) (prod.lift F G)

/-- A literal lifted diagram determines a point of the literal section space. -/
@[expose] def mappingEndPoint {F : B ⟶ C} {G : B ⟶ C.op} (s : B ⟶ twistedArrow C)
    (hF : s ≫ twistedArrowSource C = F) (hG : s ≫ twistedArrowTarget C = G) :
    (Δ[0] : SSet.{u}) ⟶ MappingEnd F G :=
  (sectionSpaceHomEquiv (twistedArrowProjection C) (prod.lift F G) Δ[0]).symm
    ⟨fst B Δ[0] ≫ s, by
      rw [Category.assoc]
      congr 1
      apply prod.hom_ext
      · rw [Category.assoc, twistedArrowProjection_fst, hF, prod.lift_fst]
      · rw [Category.assoc, twistedArrowProjection_snd, hG, prod.lift_snd]⟩

/-- The original evaluation, pulled back to the exact twisted-arrow index. -/
def evaluationEnd {A : Type u} [PartialOrder A] {T : nerve (Index A) ⟶ C}
    (x : C _⦋0⦌) (s : nerve (Index A) ⟶ PointSlice x) (hs : s ≫ sliceSource x = T) :
    (Δ[0] : SSet.{u}) ⟶ MappingEnd ((twistedIndexIso A).hom ≫ T)
      (SSet.const (opObjEquiv.symm x)) :=
  mappingEndPoint ((twistedIndexIso A).hom ≫ s ≫ pointOvercategoryToTwistedArrow x)
    (by rw [Category.assoc, Category.assoc, pointOvercategoryToTwistedArrow_source, hs])
    (by rw [Category.assoc, Category.assoc, pointOvercategoryToTwistedArrow_target,
      SSet.comp_const, SSet.comp_const])

/-- The mapping-space end for transformations from the original `Z` to the
contravariant exponential diagram. The two variables are the actual source
and target of the original twisted arrows. -/
abbrev comparisonEnd {K : SSet.{u}} (Z E : K ⟶ C) :=
  MappingEnd (twistedArrowSource K ≫ Z) (twistedArrowTarget K ≫ opFunctor.map E)

end

end HigherToposTheory.WeakExponentialLimit
