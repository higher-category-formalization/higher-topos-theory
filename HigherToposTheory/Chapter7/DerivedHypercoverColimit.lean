module

public import HigherToposTheory.Chapter7.CoherentHypercoverIndex
public import HigherToposTheory.Chapter7.EnrichedSimplicialPresheafColimit
public import HigherToposTheory.Chapter1.EnrichedExponentialComparison
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import LeanFormalizations.Quasicategories.EnrichedJoinTransport
import all HigherToposTheory.Chapter7.EnrichedSimplicialPresheafColimit
import all HigherToposTheory.Chapter7.HypercoverExInfinity
public import HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import all HigherToposTheory.Chapter1.CWSpacesModelEquivalence

/-!
# The derived colimit on the coherent hypercover index

This constructs the diagram of spaces associated to the enriched colimit in Hoyois,
*Higher Galois Theory*, §5, for the original hypercovers over a fixed representable.
The enriched diagram uses the original fixed-augmentation refinements.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.DerivedHypercoverColimit

open LeanFormalizations.Quasicategories
open HypercoverColimit HypercoverExInfinity HypercoverIndex CoherentHypercoverIndex

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {A : ObjectClass J X}

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

section ClosedEnrichment

-- The mounted colimit uses the generic closed self-enrichment. KanCat uses Mathlib's
-- simplicial-set enrichment, with the same internal hom and compared operations below.
local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

/-- The enriched colimit restricted to the original hypercovers. -/
def strictColimit : EnrichedFunctor SSet.{u} (Index A) SSet.{u} :=
  (forgetAugmentation (A := A)).comp SSet.{u} enrichedColimit

/-- The exponential comparison for Ex∞, with its fibrant values regarded as Kan complexes. -/
def kanCompletion : EnrichedFunctor SSet.{u} (Completed.{u} SSet.{u}) KanCat.{u} where
  obj A := ⟨exInfinity.obj A, kanComplex_exInfinity A⟩
  map := (enrichedFunctorOfExpComparison exInfinity).map
  map_id A := by
    refine ((enrichedFunctorOfExpComparison exInfinity).map_id A).trans ?_
    exact (CWSpacesModelEquivalence.eId_sSet_eq_monoidalClosed_id (exInfinity.obj A)).symm
  map_comp A B D := by
    refine ((enrichedFunctorOfExpComparison exInfinity).map_comp A B D).trans ?_
    exact congrArg (_ ≫ ·)
      (CWSpacesModelEquivalence.eComp_sSet_eq_monoidalClosed_comp
        (exInfinity.obj A) (exInfinity.obj B) (exInfinity.obj D)).symm

/-- The completed simplicial diagram sends a hypercover to Ex∞ of its levelwise colimit. -/
def toKan : EnrichedFunctor SSet.{u} (KanIndex A) KanCat.{u} :=
  EnrichedFunctor.comp _ (enrichedFunctorTransport exInfinity strictColimit) kanCompletion

end ClosedEnrichment

theorem toKan_obj (a : Index A) :
    (toKan.obj (complete a)).obj = exInfinity.obj (colimit a.obj.left) :=
  rfl

/-- Each completed family maps by Ex∞ of the literal inclusion and colimit, followed by the
internal hom comparison. -/
theorem toKan_map (a b : Index A) :
    toKan.map (complete a) (complete b) =
      project a b ≫ exInfinity.map (colimitMappingMap a.obj.left b.obj.left) ≫
        enrichedExpComparison exInfinity (colimit a.obj.left) (colimit b.obj.left) := by
  change exInfinity.map (inclusion a b ≫ colimitMappingMap a.obj.left b.obj.left) ≫
    enrichedExpComparison exInfinity (colimit a.obj.left) (colimit b.obj.left) = _
  rw [Functor.map_comp, Category.assoc]


private theorem colimitPoint {U V : Cᵒᵖ ⥤ SSet.{u}} (f : U ⟶ V) :
    eHomEquiv SSet.{u} f ≫ colimitMappingMap U V = curry' (colimMap f) := by
  apply (cancel_mono (colimitMappingIso U (colimit V)).inv).mp
  apply (pointEquiv _).injective
  rw [Category.assoc, colimitMappingMap, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [pointEquiv_comp, pointEquiv_comp]
  have h : pointEquiv _ (curry' (colimMap f)) =
      SSet.yonedaEquiv (curry (fst (colimit U) (Δ[0] : SSet.{u}) ≫ colimMap f)) := by
    change SSet.yonedaEquiv (_ ≫ curry' (colimMap f)) = SSet.yonedaEquiv _
    apply congrArg SSet.yonedaEquiv
    apply uncurry_injective
    rw [uncurry_natural_left, curry', uncurry_curry, uncurry_curry, ← Category.assoc]
    congr 1
  rw [h, colimitMappingIso_inv_vertex]
  rw [colimConstAdj.homEquiv_unit]
  apply NatTrans.ext
  funext j
  rw [simplicialPresheafMappingVertexEquiv_apply, NatTrans.comp_app, NatTrans.comp_app]
  change (fst (U.obj j) (Δ[0] : SSet.{u}) ≫ f.app j) ≫ colimit.ι V j =
    fst (U.obj j) (Δ[0] : SSet.{u}) ≫ colimit.ι U j ≫ colimMap f
  rw [Category.assoc, ι_colimMap]

/-- The literal Kan-stage arrow induced by the underlying map of the original refinement. -/
def refinementMap {a b : Index A} (r : a ⟶ b) :
    toKan.obj (complete a) ⟶ toKan.obj (complete b) :=
  ObjectProperty.homMk (exInfinity.map (colimMap r.hom.left))

private theorem kanPoint {A B : KanCat.{u}} (f : A ⟶ B) :
    eHomEquiv SSet.{u} f = curry' f.hom := by
  apply uncurry_injective
  rw [curry', uncurry_curry]
  ext n x
  rfl

/-- The enriched diagram maps the point of the original refinement to the point of its
ordinary Ex∞ colimit map. -/
theorem toKan_refinementPoint {a b : Index A} (r : a ⟶ b) :
    eHomEquiv SSet.{u} (C := KanIndex A) (X := complete a) (Y := complete b) r ≫
      toKan.map (complete a) (complete b) =
        eHomEquiv SSet.{u} (refinementMap r) := by
  rw [completedPoint, kanPoint, toKan_map]
  have h : eHomEquiv SSet.{u} r ≫ inclusion a b = eHomEquiv SSet.{u} r.hom.left := by
    apply (pointEquiv _).injective
    rw [pointEquiv_comp]
    exact vertexEquiv_inclusion r
  let p := eHomEquiv SSet.{u} r
  let k := inclusion a b ≫ colimitMappingMap a.obj.left b.obj.left
  let cmp := enrichedExpComparison exInfinity (colimit a.obj.left) (colimit b.obj.left)
  have hcol : p ≫ k = curry' (colimMap r.hom.left) := by
    change eHomEquiv SSet.{u} r ≫ inclusion a b ≫
      colimitMappingMap a.obj.left b.obj.left = _
    rw [← Category.assoc, h, colimitPoint]
  change (p ≫ exInfinityUnit.app _) ≫
    (project a b ≫ exInfinity.map (colimitMappingMap a.obj.left b.obj.left) ≫ cmp) =
      curry' (exInfinity.map (colimMap r.hom.left))
  rw [← Category.assoc (project a b), ← Functor.map_comp]
  change (p ≫ exInfinityUnit.app _) ≫ exInfinity.map k ≫ cmp = _
  calc
    _ = (p ≫ k) ≫ exInfinityUnit.app _ ≫ cmp := by
      simp only [Category.assoc]
      exact congrArg (p ≫ ·) (exInfinityUnit.naturality_assoc k cmp).symm
    _ = _ := by
      rw [hcol]
      refine (exInfinityUnit.naturality_assoc (curry' (colimMap r.hom.left)) cmp).trans ?_
      rw [unitAtTerminal]
      exact enrichedExpComparison_curry' exInfinity _

/-- The degree-zero image of the original refinement is its ordinary Kan-stage arrow. -/
theorem toKan_refinementVertex {a b : Index A} (r : a ⟶ b) :
    (toKan.map (complete a) (complete b)).app (op ⦋0⦌) (completedVertex a b r) =
      pointEquiv _ (eHomEquiv SSet.{u} (refinementMap r)) := by
  have h : pointEquiv _ (eHomEquiv SSet.{u} (C := KanIndex A)
      (X := complete a) (Y := complete b) r) = completedVertex a b r := by
    rw [completedPoint, pointEquiv_comp]
    rfl
  rw [← h, ← pointEquiv_comp, toKan_refinementPoint]

/-- The actual coherent diagram in the Book's quasicategory of spaces. -/
def toSpaces : SimplicialNerve (KanIndex A) ⟶ spaces.{u} :=
  SimplicialNerve.map toKan

/-- On the vertex of a hypercover the diagram takes the Kan stage of its colimit. -/
theorem toSpaces_vertex (a : Index A) :
    toSpaces.app (op ⦋0⦌) ((simplicialNerveVertexEquiv (KanIndex A)).symm (complete a)) =
      spaces.ofKan (toKan.obj (complete a)) := by
  apply spaces.vertexEquiv.injective
  rfl

/-- The original strict refinement as an edge of the completed simplicial nerve. -/
def refinementSimplex {a b : Index A} (r : a ⟶ b) :
    (SimplicialNerve (KanIndex A)) _⦋1⦌ :=
  (ordinaryToSimplicialNerve (KanIndex A)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (show complete a ⟶ complete b from r))

/-- In the actual simplicial nerve, a strict refinement maps to the edge of the same
Kan-stage arrow. -/
theorem toSpaces_refinement {a b : Index A} (r : a ⟶ b) :
    toSpaces.app (op ⦋1⦌) (refinementSimplex r) =
      (spacesEdgeOfHom (refinementMap r)).edge := by
  let s : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (KanIndex A) := refinementSimplex r
  change s.comp SSet.{u} toKan = _
  rw [← ordinaryToSimplicialNerve_simplicialNerveEdgeHom (s.comp SSet.{u} toKan)]
  congr 2
  apply (eHomEquiv SSet.{u}).injective
  change eHomEquiv SSet.{u} (thickeningFunctorHom (s.comp SSet.{u} toKan)
    thickenedIntervalPath) = _
  rw [eHomEquiv_thickeningFunctorHom]
  change _ ≫ s.map _ _ ≫ _ = _
  erw [← Category.assoc, ← eHomEquiv_thickeningFunctorHom]
  have hs : simplicialNerveEdgeHom s = (show complete a ⟶ complete b from r) :=
    simplicialNerveEdgeHom_ordinaryToSimplicialNerve _
  exact (congrArg (fun f : complete a ⟶ complete b ↦
    eHomEquiv SSet.{u} f ≫ toKan.map (complete a) (complete b)) hs).trans
      (toKan_refinementPoint r)

end

end HigherToposTheory.DerivedHypercoverColimit
