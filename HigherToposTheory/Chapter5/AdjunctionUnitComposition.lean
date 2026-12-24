module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion

import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# Composite units

[HTT Proposition 5.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=360) (April 2017,
printed p. 342) composes adjunctions. In terms of units
([HTT Proposition 5.2.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=361)): let `η` be a
unit for `f : C ⟶ D` and `g : D ⟶ C`, and let `η'` be a unit for `f' : D ⟶ E` and `g' : E ⟶ D`.
The composite of `η` with the whiskered transformation `g ∘ η' ∘ f`,
```
  id_C ⟶ g ∘ f ⟶ g ∘ g' ∘ f' ∘ f,
```
is a unit for `f ≫ f'` and `g' ≫ g`. At a pair of objects, the comparison map of the composite
is the comparison map of `η'` at `(f x, z)` followed by the comparison map of `η` at `(x, g' z)`.

## Main results

- `AdjunctionUnitTransformation.IsUnit.comp`: every transformation whose components are the
  composites `η_x ≫ g(η'_{f x})` in the homotopy category is a unit.
- `AdjunctionUnitTransformation.whiskered`: the whiskered transformation `g ∘ η' ∘ f`.
- `AdjunctionUnitTransformation.ofEqRight`: a unit for `f` and `g` as a unit for `f` and `g'`
  along an equality `g = g'`, as needed when two composites of right adjoints agree.
- `AdjunctionUnitTransformation.exists_comp`: such a composite transformation exists.
- `AdjunctionUnitTransformation.IsUnit.exists_comp`: the unit form of HTT Proposition 5.2.2.6.

The restriction of a unit to full subcategories is
`AdjunctionUnitTransformation.exists_restrict_fullSubcategories` and
`AdjunctionUnitTransformation.IsUnit.restrict_fullSubcategories`.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "preHom" => eHomWhiskerRight SimplicialGeometricHomotopyCategory
local notation "ho" => SSet.HomotopyCategory.homMk

variable {C D E : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C} {f' : D ⟶ E} {g' : E ⟶ D}

/-- A transformation from the identity to `f ≫ g`, regarded as a transformation to `f ≫ g'` along
an equality `g = g'`. The cylinder is unchanged. -/
@[expose]
def AdjunctionUnitTransformation.ofEqRight {g₁ : D ⟶ C} (η : AdjunctionUnitTransformation f g)
    (h : g = g₁) : AdjunctionUnitTransformation f g₁ where
  h := η.h
  h₀ := η.h₀
  h₁ := η.h₁.trans (congrArg (f ≫ ·) h)
  rel := ((SSet.Subcomplex.isInitialBot (X := C)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

@[simp]
theorem AdjunctionUnitTransformation.ofEqRight_h {g₁ : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (h : g = g₁) : (η.ofEqRight h).h = η.h :=
  rfl

/-- A unit transported along an equality of right functors is a unit. -/
theorem AdjunctionUnitTransformation.IsUnit.ofEqRight [C.Quasicategory] {g₁ : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} (hη : η.IsUnit) (h : g = g₁) :
    (η.ofEqRight h).IsUnit := by
  subst h
  exact hη

/-- The whiskered transformation `g ∘ η' ∘ f` from `f ≫ g` to `(f ≫ f') ≫ (g' ≫ g)`. Its cylinder
is the cylinder of `η'` restricted along `f` and composed with `g`. -/
@[expose]
def AdjunctionUnitTransformation.whiskered (η' : AdjunctionUnitTransformation f' g') (f : C ⟶ D)
    (g : D ⟶ C) : SSet.Homotopy (f ≫ g) ((f ≫ f') ≫ (g' ≫ g)) where
  h := (f ▷ (Δ[1] : SSet.{u}) ≫ η'.h) ≫ g
  h₀ := by
    change SSet.ι₀ ≫ _ = f ≫ g
    rw [← Category.assoc, ← Category.assoc, SSet.ι₀_comp, Category.assoc f SSet.ι₀ η'.h,
      η'.h₀, Category.comp_id]
  h₁ := by
    change SSet.ι₁ ≫ _ = (f ≫ f') ≫ (g' ≫ g)
    rw [← Category.assoc, ← Category.assoc, SSet.ι₁_comp, Category.assoc f SSet.ι₁ η'.h,
      η'.h₁]
    simp only [Category.assoc]
  rel := ((SSet.Subcomplex.isInitialBot (X := C)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

/-- The cylinder of the whiskered transformation. -/
theorem AdjunctionUnitTransformation.whiskered_h (η' : AdjunctionUnitTransformation f' g')
    (f : C ⟶ D) (g : D ⟶ C) : (η'.whiskered f g).h = (f ▷ (Δ[1] : SSet.{u}) ≫ η'.h) ≫ g :=
  rfl

/-- The component of `g ∘ η' ∘ f` at `x` is the image under `g` of the component of `η'` at
`f x`. -/
theorem AdjunctionUnitTransformation.whiskered_component (η' : AdjunctionUnitTransformation f' g')
    (f : C ⟶ D) (g : D ⟶ C) (x : C _⦋0⦌) :
    (Edge.ofSimplicialObjectHomotopy (η'.whiskered f g).toSimplicialObjectHomotopy x).edge =
      ((η'.component (f.app (op ⦋0⦌) x)).map g).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    AdjunctionUnitTransformation.component_yoneda]
  change vertexEvaluation x ((f ▷ (Δ[1] : SSet.{u}) ≫ η'.h) ≫ g) =
    vertexEvaluation (f.app (op ⦋0⦌) x) η'.h ≫ g
  rw [vertexEvaluation_postcomp, vertexEvaluation_whiskerRight]

/-- A composite of the transformation `η` with the whiskered transformation `g ∘ η' ∘ f` exists.
Its components are the composites `η_x ≫ g(η'_{f x})` in the homotopy category of `C`. -/
theorem AdjunctionUnitTransformation.exists_comp [C.Quasicategory]
    (η : AdjunctionUnitTransformation f g) (η' : AdjunctionUnitTransformation f' g') :
    ∃ θ : AdjunctionUnitTransformation (f ≫ f') (g' ≫ g), ∀ x : C _⦋0⦌,
      ho (η.component x) ≫ ho ((η'.component (f.app (op ⦋0⦌) x)).map g) =
        ho (θ.component x) := by
  obtain ⟨θ, hθ⟩ := exists_comp_homotopies η (η'.whiskered f g)
  refine ⟨θ, fun x ↦ ?_⟩
  obtain ⟨t⟩ := hθ x
  refine Eq.trans ?_ (HomotopyCategory.homMk_comp_homMk t)
  exact congrArg (ho (η.component x) ≫ ·)
    (congrArg ho (Edge.ext (η'.whiskered_component f g x))).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Composite units.** Let `η` be a unit for `f` and `g`, and let `η'` be a unit for `f'` and
`g'`. Every transformation `θ` from the identity to `(f ≫ f') ≫ (g' ≫ g)` whose components are
the composites `η_x ≫ g(η'_{f x})` in the homotopy category is a unit for `f ≫ f'` and `g' ≫ g`. -/
theorem AdjunctionUnitTransformation.IsUnit.comp [C.Quasicategory] [D.Quasicategory]
    [E.Quasicategory] {η : AdjunctionUnitTransformation f g}
    {η' : AdjunctionUnitTransformation f' g'} (hη : η.IsUnit) (hη' : η'.IsUnit)
    (θ : AdjunctionUnitTransformation (f ≫ f') (g' ≫ g))
    (hθ : ∀ x : C _⦋0⦌, ho (η.component x) ≫ ho ((η'.component (f.app (op ⦋0⦌) x)).map g) =
      ho (θ.component x)) :
    θ.IsUnit := by
  refine θ.isUnit_iff_isIso_geometricHomMap.2 fun x z ↦ ?_
  have := η'.isIso_geometricHomMap hη' (f.app (op ⦋0⦌) x) z
  have := η.isIso_geometricHomMap hη x (g'.app (op ⦋0⦌) z)
  have hc : eEdge (θ.component x) =
      eEdge (η.component x) ≫ eEdge ((η'.component (f.app (op ⦋0⦌) x)).map g) := by
    rw [eEdge_eq, eEdge_eq, eEdge_eq, ← hθ x]
    simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  have he : θ.geometricHomMap x z =
      η'.geometricHomMap (f.app (op ⦋0⦌) x) z ≫ η.geometricHomMap x (g'.app (op ⦋0⦌) z) := by
    let a := f'.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)
    let b := g'.app (op ⦋0⦌) z
    let e := η'.component (f.app (op ⦋0⦌) x)
    have hm := homotopyHomMap_comp g' g (g' ≫ g) rfl (x := a) (y := z) rfl rfl rfl rfl rfl rfl
    have hp := preHom_map g e b
    have hc' : preHom (eEdge (θ.component x)) (eVertex C (g.app (op ⦋0⦌) b)) =
        preHom (eEdge (e.map g)) (eVertex C (g.app (op ⦋0⦌) b)) ≫
          preHom (eEdge (η.component x)) (eVertex C (g.app (op ⦋0⦌) b)) := by
      rw [hc, eHomWhiskerRight_comp]
    calc θ.geometricHomMap x z
        = homotopyHomMap (g' ≫ g) (x := a) (y := z) rfl rfl ≫
            preHom (eEdge (θ.component x)) (eVertex C (g.app (op ⦋0⦌) b)) := rfl
      _ = (homotopyHomMap g' (x := a) (y := z) rfl rfl ≫
            homotopyHomMap g (x := g'.app (op ⦋0⦌) a) (y := b) rfl rfl) ≫
            (preHom (eEdge (e.map g)) (eVertex C (g.app (op ⦋0⦌) b)) ≫
              preHom (eEdge (η.component x)) (eVertex C (g.app (op ⦋0⦌) b))) := by
        rw [hc', hm]
      _ = homotopyHomMap g' (x := a) (y := z) rfl rfl ≫
            ((homotopyHomMap g (x := g'.app (op ⦋0⦌) a) (y := b) rfl rfl ≫
              preHom (eEdge (e.map g)) (eVertex C (g.app (op ⦋0⦌) b))) ≫
                preHom (eEdge (η.component x)) (eVertex C (g.app (op ⦋0⦌) b))) := by
        simp only [Category.assoc]
      _ = homotopyHomMap g' (x := a) (y := z) rfl rfl ≫
            ((preHom (eEdge e) (eVertex D b) ≫
              homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := b) rfl rfl) ≫
                preHom (eEdge (η.component x)) (eVertex C (g.app (op ⦋0⦌) b))) :=
        congrArg (fun t ↦ homotopyHomMap g' (x := a) (y := z) rfl rfl ≫
          (t ≫ preHom (eEdge (η.component x)) (eVertex C (g.app (op ⦋0⦌) b)))) hp.symm
      _ = (homotopyHomMap g' (x := a) (y := z) rfl rfl ≫ preHom (eEdge e) (eVertex D b)) ≫
            (homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := b) rfl rfl ≫
              preHom (eEdge (η.component x)) (eVertex C (g.app (op ⦋0⦌) b))) := by
        simp only [Category.assoc]
      _ = _ := rfl
  rw [he]
  infer_instance

/-- **HTT Proposition 5.2.2.6, with units.** Let `η` be a unit for `f` and `g`, and let `η'` be a
unit for `f'` and `g'`. Then there is a unit `θ` for `f ≫ f'` and `g' ≫ g` whose components are
the composites `η_x ≫ g(η'_{f x})` in the homotopy category. -/
theorem AdjunctionUnitTransformation.IsUnit.exists_comp [C.Quasicategory] [D.Quasicategory]
    [E.Quasicategory] {η : AdjunctionUnitTransformation f g}
    {η' : AdjunctionUnitTransformation f' g'} (hη : η.IsUnit) (hη' : η'.IsUnit) :
    ∃ θ : AdjunctionUnitTransformation (f ≫ f') (g' ≫ g), θ.IsUnit ∧ ∀ x : C _⦋0⦌,
      ho (η.component x) ≫ ho ((η'.component (f.app (op ⦋0⦌) x)).map g) =
        ho (θ.component x) := by
  obtain ⟨θ, hθ⟩ := η.exists_comp η'
  exact ⟨θ, hη.comp hη' θ hθ, hθ⟩

end

end HigherToposTheory
