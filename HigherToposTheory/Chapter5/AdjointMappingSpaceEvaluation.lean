module

public import HigherToposTheory.Chapter5.AdjointMappingSpaceComponents
import all HigherToposTheory.Chapter5.AdjointMappingSpaceComponents
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty

/-! The existing realization–singular comparison square for an adjunction
unit, with its action under the ordinary one-point model recorded explicitly. -/

public noncomputable section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp vertex vertex_map realizedHomMap)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory

universe u

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "R" => coherentRealization
local notation "rv" => coherentRealizationObjectsIso

variable {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}

/-- The realization–singular unit transports the actual mapping-space
comparison to the enriched map of the same unit transformation. -/
theorem unitMappingSpaceMap_geometricHomMap
    (η : AdjunctionUnitTransformation f g) (x : C _⦋0⦌) (y : D _⦋0⦌) :
    (Q).map ((realizationSingularUnit D).map (vertex R rv (f.app (op ⦋0⦌) x)) (vertex R rv y)) ≫
      (Q).map (unitMappingSpaceMap η x y) =
        η.geometricHomMap x y ≫ (Q).map ((realizationSingularUnit C).map
          (vertex R rv x) (vertex R rv (g.app (op ⦋0⦌) y))) := by
  let a := vertex R rv (f.app (op ⦋0⦌) x)
  let b := vertex R rv y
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

/-- The invertible realization–singular comparison at the given mapping
space. -/
def singularMappingSpaceIso {A : SSet.{u}} (a b : A _⦋0⦌) :
    (Q).obj (vertex R rv a ⟶[SSet.{u}] vertex R rv b) ≅
      (Q).obj (printedYonedaObject a ⟶[SSet.{u}] printedYonedaObject b) :=
  @asIso _ _ _ _ ((Q).map ((realizationSingularUnit A).map (vertex R rv a) (vertex R rv b)))
    (isIso_realizationSingularUnit_map A _ _)

theorem singularMappingSpaceIso_hom {A : SSet.{u}} (a b : A _⦋0⦌) :
    (singularMappingSpaceIso a b).hom =
      (Q).map ((realizationSingularUnit A).map (vertex R rv a) (vertex R rv b)) := by
  unfold singularMappingSpaceIso
  rfl

/-- The one-point model for a realized Kan mapping space, transported along
the realization–singular unit. -/
def singularMappingPointEquiv {A : SSet.{u}} (a b : A _⦋0⦌) :
    (𝟙_ H ⟶ (Q).obj (printedYonedaObject a ⟶[SSet.{u}] printedYonedaObject b)) ≃
      (HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :=
  let t := singularMappingSpaceIso a b
  { toFun := fun p ↦ pointOrdinary a b (p ≫ t.inv)
    invFun := fun m ↦ (pointOrdinary a b).symm m ≫ t.hom
    left_inv := by intro p; simp [Category.assoc]
    right_inv := by intro m; simp [Category.assoc] }

set_option backward.isDefEq.respectTransparency false in
/-- On the transported one-point models the actual unit mapping-space map
acts by applying the right functor and composing with the specified unit. -/
theorem unitMappingSpaceMap_point
    (η : AdjunctionUnitTransformation f g) (x : C _⦋0⦌) (y : D _⦋0⦌)
    (m : HomotopyCategory.mk (f.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk y) :
    singularMappingPointEquiv x (g.app (op ⦋0⦌) y)
        ((singularMappingPointEquiv (f.app (op ⦋0⦌) x) y).symm m ≫
          (Q).map (unitMappingSpaceMap η x y)) =
      homMk (η.component x) ≫ (mapHomotopyCategory g).map m := by
  let a := f.app (op ⦋0⦌) x
  let b := g.app (op ⦋0⦌) y
  let p := (pointOrdinary a y).symm m
  let s := singularMappingSpaceIso a y
  let t := singularMappingSpaceIso x b
  have h : s.hom ≫ (Q).map (unitMappingSpaceMap η x y) = η.geometricHomMap x y ≫ t.hom :=
    unitMappingSpaceMap_geometricHomMap η x y
  have hp : ((p ≫ s.hom) ≫ (Q).map (unitMappingSpaceMap η x y)) ≫ t.inv =
      p ≫ η.geometricHomMap x y := calc
    _ = p ≫ (s.hom ≫ (Q).map (unitMappingSpaceMap η x y)) ≫ t.inv := by simp only [Category.assoc]
    _ = p ≫ (η.geometricHomMap x y ≫ t.hom) ≫ t.inv := congrArg (fun k ↦ p ≫ k ≫ t.inv) h
    _ = _ := by
      simp only [Category.assoc, t.hom_inv_id]
      exact congrArg (p ≫ ·) (Category.comp_id (η.geometricHomMap x y))
  change pointOrdinary x b (((p ≫ s.hom) ≫ (Q).map (unitMappingSpaceMap η x y)) ≫ t.inv) = _
  rw [hp, AdjunctionUnitTransformation.geometricHomMap_eq, ← Category.assoc, pointOrdinary_precompose,
    pointOrdinary_map, pointOrdinary_edge]
  exact congrArg (fun k ↦ homMk (η.component x) ≫ (mapHomotopyCategory g).map k)
    ((pointOrdinary a y).apply_symm_apply m)

end HigherToposTheory
