module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.LimitTransport
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.SectionSpacePostcomposition

/-!
# Comparison with the exponential diagram

The proof uses the mapping-space end in
[Gepner–Haugseng–Nikolaus, Proposition 5.1](https://arxiv.org/pdf/1501.02161#page=16). The mate lives over the very same twisted-arrow index as
the evaluation. Readback is required to preserve the edge at every
identity arrow.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {B C K : SSet.{u}}

/-- The actual mapping-space family over the right-fibration index. -/
abbrev MappingFamily (F : B ⟶ C) (G : B ⟶ C.op) :=
  pullback (twistedArrowProjection C) (prod.lift F G)

/-- The coherent mate on mapping spaces is over the unchanged right-fibration
index. A section is thereby sent to a section. -/
structure EndMate (F F' : B ⟶ C) (G G' : B ⟶ C.op) where
  map : MappingFamily F G ⟶ MappingFamily F' G'
  over : map ≫ pullback.snd _ _ = pullback.snd _ _
  equivalence : HasSimplicialHomotopyInverse map

/-- Apply the coherent mate on the actual end, by taking sections over the identity. -/
def EndMate.onEnds {F F' : B ⟶ C} {G G' : B ⟶ C.op} (m : EndMate F F' G G') :
    MappingEnd F G ⟶ MappingEnd F' G' :=
  let p := twistedArrowProjection C
  let g := prod.lift F G
  let g' := prod.lift F' G'
  sectionSpaceBaseChange p g (𝟙 B) g (Category.id_comp g) ≫
    sectionSpacePostcompose (pullback.snd p g) (pullback.snd p g') m.map m.over (𝟙 B) ≫
    inv (sectionSpaceBaseChange p g' (𝟙 B) g' (Category.id_comp g'))

/-- Evaluate a point of an end over a specific vertex of the right-fibration index. -/
def MappingEnd.edgeAt {F : B ⟶ C} {G : B ⟶ C.op}
    (t : (Δ[0] : SSet.{u}) ⟶ MappingEnd F G) (b : B _⦋0⦌) : C _⦋1⦌ :=
  let f := (sectionSpaceHomEquiv (twistedArrowProjection C) (prod.lift F G) Δ[0] t).val
  f.app (op ⦋0⦌) (b, stdSimplex.obj₀Equiv.symm 0)

/-- Evaluation reads the actual edge in the original lift. -/
theorem mappingEndPoint_edgeAt {F : B ⟶ C} {G : B ⟶ C.op} (s : B ⟶ twistedArrow C)
    (hF : s ≫ twistedArrowSource C = F) (hG : s ≫ twistedArrowTarget C = G)
    (b : B _⦋0⦌) :
    MappingEnd.edgeAt (mappingEndPoint s hF hG) b = s.app (op ⦋0⦌) b := by
  unfold MappingEnd.edgeAt mappingEndPoint
  rw [Equiv.apply_symm_apply]
  rfl

/-- The simplicial space of natural transformations with the two given endpoints. -/
abbrev NaturalTransformations (Z E : K ⟶ C) :=
  cylinderMappingFiber (diagramVertex Z) (diagramVertex E)

/-- The direction of GHN Proposition 5.1 needed here, together with its
evaluation at each identity arrow. -/
structure EndReadback (Z E : K ⟶ C) where
  read : comparisonEnd Z E ⟶ NaturalTransformations Z E
  equivalence : HasSimplicialHomotopyInverse read
  atIdentity : ∀ (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) (a : K _⦋0⦌),
    (((cylinderMappingFiberVertexEquiv (diagramVertex Z) (diagramVertex E))
      (SSet.yonedaEquiv (s ≫ read))).map (PointwiseIsomorphisms.evaluation K C a)).edge =
        MappingEnd.edgeAt s (SSet.Edge.id a).edge

/-- The natural transformation read from the specified point of the end. -/
def EndReadback.comparison {Z E : K ⟶ C} (r : EndReadback Z E)
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E) :=
  (cylinderMappingFiberVertexEquiv (diagramVertex Z) (diagramVertex E))
    (SSet.yonedaEquiv (s ≫ r.read))

/-- Diagonal equivalences on the end give a natural equivalence of the
original diagrams. -/
theorem EndReadback.comparison_isIso [C.Quasicategory] {Z E : K ⟶ C} (r : EndReadback Z E)
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
    (hd : ∀ (a : K _⦋0⦌) {x y : C _⦋0⦌} (f : C.Edge x y),
      f.edge = MappingEnd.edgeAt s (SSet.Edge.id a).edge → IsIso (homMk f)) :
    IsIso (homMk (r.comparison s)) := by
  apply (PointwiseIsomorphisms.isIso_homMk_iff _).2
  intro a
  exact hd a _ (r.atIdentity s a)

/-- Conditional quasicategory conclusion of A.3.6.15. The limit is on the
original cone, obtained by restricting the full natural comparison. -/
theorem isLimitDiagram_of_endComparison [C.Quasicategory] {K J : SSet.{u}}
    {Z E : K ⟶ C} (i : simplicialJoin (Δ[0] : SSet.{u}) J ⟶ K)
    (r : EndReadback Z E) (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
    (hd : ∀ (a : K _⦋0⦌) {x y : C _⦋0⦌} (f : C.Edge x y),
      f.edge = MappingEnd.edgeAt s (SSet.Edge.id a).edge → IsIso (homMk f))
    (hE : IsLimitDiagram (i ≫ E)) : IsLimitDiagram (i ≫ Z) := by
  let h := r.comparison_isIso s hd
  have he : functionSpaceIsoClass Z = functionSpaceIsoClass E :=
    Quotient.sound ⟨asIso (homMk (r.comparison s))⟩
  have hCone : functionSpaceIsoClass (i ≫ Z) = functionSpaceIsoClass (i ≫ E) := by
    rw [← pre_functionSpaceIsoClass i Z, ← pre_functionSpaceIsoClass i E, he]
  exact (isLimitDiagram_iff_of_coneEquivalence (i ≫ Z) (i ≫ E) hCone).2 hE

end

end HigherToposTheory.WeakExponentialLimit
