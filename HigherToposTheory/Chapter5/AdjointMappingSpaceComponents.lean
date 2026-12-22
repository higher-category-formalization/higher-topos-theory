module

public import HigherToposTheory.Chapter5.TwoVariableHomEdges
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.TwoVariableHomEdges

/-!
# The unit of an adjunction on Kan mapping spaces

Let `η` be a unit transformation for `f : C ⟶ D` and `g : D ⟶ C`. The enriched Yoneda map of
HTT §5.1.3 uses the simplicial categories `realizationSingularCategory`, whose mapping spaces are
Kan complexes. For `x` in `C` and `y` in `D` we consider the map
`Map_D(f x, y) ⟶ Map_C(g (f x), g y) ⟶ Map_C(x, g y)`
between these mapping spaces: apply `g`, then precompose with a vertex that represents the edge
`η x`. If `η` is a unit, this is a weak homotopy equivalence
(`isIso_unitMappingSpaceMap`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map homMap homMap_comp
  realizedHomMap)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "R" => coherentRealization
local notation "rv" => coherentRealizationObjectsIso
local notation "RS" => realizationSingularCategory
local notation "N" => simplicialNerveFunctor
local notation "O" => NativeCoherentOpposite.O

/-- The enriched unit from the coherent realization to its realization–singular category. -/
abbrev realizationSingularUnit (A : SSet.{u}) : (R).obj A ⟶ RS A :=
  cgEnrichmentAdjunction.unit.app ((R).obj A)

/-- The action of a simplicial map on realization–singular categories. -/
abbrev realizationSingularFunctor {A B : SSet.{u}} (f : A ⟶ B) : RS A ⟶ RS B :=
  cgSingularEnrichmentFunctor.map (topologicalCoherentRealization.map f)

theorem realizationSingularUnit_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    realizationSingularUnit A ≫ realizationSingularFunctor f =
      (R).map f ≫ realizationSingularUnit B :=
  (cgEnrichmentAdjunction.unit.naturality ((R).map f)).symm

theorem isIso_realizationSingularUnit_map (A : SSet.{u}) (x y : (R).obj A) :
    IsIso ((Q).map ((realizationSingularUnit A).map x y)) :=
  Localization.inverts Q simplicialGeometricWeakEquivalences _
    (cgGeometricRealization_unit_weakEquivalence (x ⟶[SSet.{u}] y))

/-- In the enriched homotopy category, precomposition with a vertex of a mapping space is
precomposition with its homotopy class. -/
theorem map_precomposeVertex_eq {B : SmallSimplicialCategory.{u}} {a b : B}
    (v : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)) (c : B) :
    (Q).map (precomposeVertex v c) =
      homotopyHomPrecompose (C := simplicialGeometricHomotopyEnrichment B) (a := a) (b := b)
        (Functor.LaxMonoidal.ε Q ≫ (Q).map v) c := by
  change _ = (λ_ _).inv ≫ (Functor.LaxMonoidal.ε Q ≫ (Q).map v) ▷ _ ≫
    Functor.LaxMonoidal.μ Q _ _ ≫ (Q).map (eComp SSet.{u} a b c)
  rw [precomposeVertex, Functor.map_comp, Functor.map_comp, comp_whiskerRight, Category.assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.left_unitality_inv_assoc]

/-- Precomposition with a vertex is natural for simplicial functors. -/
theorem map_precomposeVertex {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B) {a b : A}
    (v : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)) (c : A) :
    precomposeVertex v c ≫ F.map a c =
      F.map b c ≫ precomposeVertex (v ≫ F.map a b) (F.obj c) := by
  rw [precomposeVertex, precomposeVertex, Category.assoc, Category.assoc, F.map_comp,
    comp_whiskerRight, Category.assoc, leftUnitor_inv_naturality_assoc,
    tensorHom_def'_assoc, ← whisker_exchange_assoc]

/-- The forward point of the mapping space of the realized interval. -/
def realizedIntervalPoint : 𝟙_ SSet.{u} ⟶
    (vertex R rv (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) ⟶[SSet.{u}]
      vertex R rv (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)) :=
  (isTerminal_coherentIntervalHom (0 : Fin 2) 1 (by decide)).from _

/-- The point of the mapping space of the coherent realization given by an edge. -/
def realizedEdgePoint {A : SSet.{u}} {x y : A _⦋0⦌} (e : Edge x y) :
    𝟙_ SSet.{u} ⟶ (vertex R rv x ⟶[SSet.{u}] vertex R rv y) :=
  realizedIntervalPoint ≫ realizedHomMap R rv (SSet.yonedaEquiv.symm e.edge)
    (edgeMap_source e) (edgeMap_target e)

theorem homotopyEnrichmentEdge_eq_realizedEdgePoint {A : SSet.{u}} {x y : A _⦋0⦌}
    (e : Edge x y) :
    homotopyEnrichmentEdge e = Functor.LaxMonoidal.ε Q ≫ (Q).map (realizedEdgePoint e) := by
  have h : Functor.LaxMonoidal.ε Q ≫ (Q).map realizedIntervalPoint = hIntervalPoint :=
    (isTerminalLocalizedObj Q simplicialGeometricWeakEquivalences
      (isTerminal_coherentIntervalHom (0 : Fin 2) 1 (by decide))).hom_ext _ _
  rw [realizedEdgePoint, Functor.map_comp, reassoc_of% h]
  rfl

/-- The point of the Kan mapping space of the realization–singular category given by an edge. -/
def singularEdgePoint {A : SSet.{u}} {x y : A _⦋0⦌} (e : Edge x y) :
    𝟙_ SSet.{u} ⟶ (printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject y) :=
  realizedEdgePoint e ≫ (realizationSingularUnit A).map (vertex R rv x) (vertex R rv y)

theorem realizationSingularFunctor_obj {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (realizationSingularFunctor f).obj (printedYonedaObject x) =
      printedYonedaObject (f.app (op ⦋0⦌) x) :=
  vertex_map R rv f x

variable {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g)

/-- The map `Map_D(f x, y) ⟶ Map_C(g (f x), g y) ⟶ Map_C(x, g y)` of Kan mapping spaces. -/
def unitMappingSpaceMap (x : C _⦋0⦌) (y : D _⦋0⦌) :
    (printedYonedaObject (f.app (op ⦋0⦌) x) ⟶[SSet.{u}] printedYonedaObject y) ⟶
      (printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject (g.app (op ⦋0⦌) y)) :=
  homMap (realizationSingularFunctor g) (realizationSingularFunctor_obj g _)
      (realizationSingularFunctor_obj g y) ≫
    precomposeVertex (singularEdgePoint (η.component x)) _

/-- The unit of an adjunction induces weak homotopy equivalences of Kan mapping spaces. -/
theorem isIso_unitMappingSpaceMap [C.Quasicategory] [D.Quasicategory] (hη : η.IsUnit)
    (x : C _⦋0⦌) (y : D _⦋0⦌) : IsIso ((Q).map (unitMappingSpaceMap η x y)) := by
  let a := vertex R rv (f.app (op ⦋0⦌) x)
  let b := vertex R rv y
  have hu := isIso_realizationSingularUnit_map D a b
  have hu' := isIso_realizationSingularUnit_map C (vertex R rv x) (vertex R rv (g.app (op ⦋0⦌) y))
  have hg := η.isIso_geometricHomMap hη x y
  have hnat : (realizationSingularUnit D).map a b ≫ homMap (realizationSingularFunctor g)
      (realizationSingularFunctor_obj g _) (realizationSingularFunctor_obj g y) =
      realizedHomMap R rv g (x := f.app (op ⦋0⦌) x) (y := y) rfl rfl ≫
        (realizationSingularUnit C).map _ _ := by
    have h := homMap_comp (realizationSingularUnit_naturality g) (a := a) (b := b) rfl rfl
      (realizationSingularFunctor_obj g _) (realizationSingularFunctor_obj g y)
      (realizationSingularFunctor_obj g _) (realizationSingularFunctor_obj g y)
    have h' := homMap_comp (F := (R).map g) (G := realizationSingularUnit C) rfl (a := a) (b := b)
      (vertex_map R rv g _) (vertex_map R rv g y) rfl rfl
      (realizationSingularFunctor_obj g _) (realizationSingularFunctor_obj g y)
    have e := h.trans h'.symm
    simp only [homMap, eqToHom_refl, Category.comp_id] at e
    exact e
  have key : (Q).map ((realizationSingularUnit D).map a b) ≫ (Q).map (unitMappingSpaceMap η x y) =
      η.geometricHomMap x y ≫ (Q).map ((realizationSingularUnit C).map (vertex R rv x)
        (vertex R rv (g.app (op ⦋0⦌) y))) := by
    rw [AdjunctionUnitTransformation.geometricHomMap_eq,
      homotopyEnrichmentEdge_eq_realizedEdgePoint]
    refine Eq.trans ?_ (congrArg (· ≫ _) (congrArg (homotopyHomMap g rfl rfl ≫ ·)
      (map_precomposeVertex_eq (realizedEdgePoint (η.component x))
        (vertex R rv (g.app (op ⦋0⦌) y)))))
    refine ((Q).map_comp _ _).symm.trans (Eq.trans (congrArg (Q).map ?_)
      (((Q).map_comp _ _).trans (congrArg (· ≫ _) ((Q).map_comp _ _))))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans
      ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)))
    exact (map_precomposeVertex (realizationSingularUnit C) (realizedEdgePoint (η.component x))
      (vertex R rv (g.app (op ⦋0⦌) y))).symm
  refine @IsIso.of_isIso_comp_left _ _ _ _ _ ((Q).map ((realizationSingularUnit D).map a b)) _ hu ?_
  exact (congrArg (fun m ↦ IsIso m) key).mpr (IsIso.comp_isIso' hg hu')

end

end HigherToposTheory
