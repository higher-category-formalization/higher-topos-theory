module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion

import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# Adjunctions between full subcategories

Let `f : C ⟶ D` be left adjoint to `g : D ⟶ C`. Let `V ⊆ C` and `W ⊆ D` be full subcategories
with `f(V) ⊆ W` and `g(W) ⊆ V`. Then the restriction `V ⟶ W` of `f` is left adjoint to the
restriction `W ⟶ V` of `g`:
```
  V ---f'--> W          Map_W(f' x, y) = Map_D(f x, y) ≃ Map_C(x, g y) = Map_V(x, g' y).
  |          |
  C ---f---> D
```
The unit is the restriction of the original unit. If `g` is fully faithful, then so is its
restriction.

## Main results

- `AdjunctionUnitTransformation.exists_restrict_fullSubcategories`: a transformation from the
  identity to `f ≫ g` restricts to the full subcategories.
- `AdjunctionUnitTransformation.IsUnit.restrict_fullSubcategories`: every restriction of a unit
  is a unit.
- `IsQuasicategoryLeftAdjoint.restrict_fullSubcategories`: the restricted functors are adjoint. For example, this applies to the subcategories of truncated objects, as used in
[HTT Theorem 6.4.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=658).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem intervalEdge_whiskerRight_ι {A C : SSet.{u}} (i : A ⟶ C) (x : A _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ i ▷ (Δ[1] : SSet.{u}) =
      IntervalCorrespondence.intervalEdge (i.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  · simp [IntervalCorrespondence.intervalEdge]

/-- A functor is fully faithful if its composite with a fully faithful functor is. -/
private theorem isFullyFaithful_of_comp_isFullyFaithful {A B C : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] [C.Quasicategory] {f : A ⟶ B} {g : B ⟶ C}
    (hg : SimplicialMap.IsFullyFaithful g) (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
    at hg hfg ⊢
  intro x y
  have h₁ := hg (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  have h₂ := hfg x y
  rw [rightMappingSpaceMap_comp] at h₂
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) y))
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (SSet.categoricalEquivalences.of_postcomp _ _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 h₁)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 h₂))

/-- The restriction of a fully faithful functor to full subcategories is fully faithful. -/
theorem isFullyFaithful_restrict_fullSubcategories {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {g : D ⟶ C} (hg : SimplicialMap.IsFullyFaithful g)
    {V : ObjectProperty C.HomotopyCategory} {W : ObjectProperty D.HomotopyCategory}
    {g' : (fullSubcategory D W : SSet.{u}) ⟶ (fullSubcategory C V : SSet.{u})}
    (h : g' ≫ (fullSubcategory C V).ι = (fullSubcategory D W).ι ≫ g) :
    SimplicialMap.IsFullyFaithful g' := by
  let : (fullSubcategory C V : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (fullSubcategory D W : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  apply isFullyFaithful_of_comp_isFullyFaithful (isFullyFaithful_fullSubcategory_ι V)
  rw [h]
  exact (isFullyFaithful_fullSubcategory_ι W).comp hg

/-- **The restricted unit.** Let `η` be a natural transformation from the identity to `f ≫ g`.
If `f` and `g` restrict to functors `f'` and `g'` between full subcategories `V` and `W`, then `η`
restricts to a natural transformation from the identity to `f' ≫ g'`: its composite with the
inclusion of `V` is the restriction of `η` to `V`. -/
theorem AdjunctionUnitTransformation.exists_restrict_fullSubcategories {C D : SSet.{u}}
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g)
    {V : ObjectProperty C.HomotopyCategory} {W : ObjectProperty D.HomotopyCategory}
    {f' : (fullSubcategory C V : SSet.{u}) ⟶ (fullSubcategory D W : SSet.{u})}
    {g' : (fullSubcategory D W : SSet.{u}) ⟶ (fullSubcategory C V : SSet.{u})}
    (hf : f' ≫ (fullSubcategory D W).ι = (fullSubcategory C V).ι ≫ f)
    (hg : g' ≫ (fullSubcategory C V).ι = (fullSubcategory D W).ι ≫ g) :
    ∃ θ : AdjunctionUnitTransformation f' g',
      θ.h ≫ (fullSubcategory C V).ι = (fullSubcategory C V).ι ▷ Δ[1] ≫ η.h := by
  let i := (fullSubcategory C V).ι
  let K : (fullSubcategory C V : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C := i ▷ Δ[1] ≫ η.h
  have hK₀ : SSet.ι₀ ≫ K = i := by
    have h : SSet.ι₀ ≫ K = i ≫ SSet.ι₀ ≫ η.h := rfl
    rw [h, η.h₀, Category.comp_id]
  have hK₁ : SSet.ι₁ ≫ K = (f' ≫ g') ≫ i := by
    have h : SSet.ι₁ ≫ K = i ≫ SSet.ι₁ ≫ η.h := rfl
    rw [h, η.h₁, Category.assoc, hg, ← Category.assoc, ← Category.assoc, hf]
  -- The unit of the original adjunction takes values in the full subcategory.
  have hK : Subcomplex.range K ≤ fullSubcategory C V := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨x, k⟩
    obtain ⟨t, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective k
    fin_cases t
    · have hx := congrArg (fun h : (fullSubcategory C V : SSet.{u}) ⟶ C ↦ h.app (op ⦋0⦌) x) hK₀
      change K.app (op ⦋0⦌) (x, SSet.stdSimplex.obj₀Equiv.symm 0) = x.val at hx
      exact hx.symm ▸ (mem_fullSubcategory_obj_zero _ _).1 x.property
    · have hx := congrArg (fun h : (fullSubcategory C V : SSet.{u}) ⟶ C ↦ h.app (op ⦋0⦌) x) hK₁
      change K.app (op ⦋0⦌) (x, SSet.stdSimplex.obj₀Equiv.symm 1) =
        ((f' ≫ g').app (op ⦋0⦌) x).val at hx
      exact hx.symm ▸ (mem_fullSubcategory_obj_zero _ _).1 ((f' ≫ g').app (op ⦋0⦌) x).property
  exact ⟨simplicialHomotopyOfCylinder (Subcomplex.lift K hK)
    ((cancel_mono i).1 (by rw [Category.assoc, Subcomplex.lift_ι, hK₀, Category.id_comp]))
    ((cancel_mono i).1 (by rw [Category.assoc, Subcomplex.lift_ι, hK₁])),
    Subcomplex.lift_ι K hK⟩

/-- The components of a restricted unit are the components of the original unit. -/
theorem AdjunctionUnitTransformation.component_map_of_restrict_fullSubcategories {C D : SSet.{u}}
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g)
    {V : ObjectProperty C.HomotopyCategory} {W : ObjectProperty D.HomotopyCategory}
    {f' : (fullSubcategory C V : SSet.{u}) ⟶ (fullSubcategory D W : SSet.{u})}
    {g' : (fullSubcategory D W : SSet.{u}) ⟶ (fullSubcategory C V : SSet.{u})}
    (θ : AdjunctionUnitTransformation f' g')
    (hθ : θ.h ≫ (fullSubcategory C V).ι = (fullSubcategory C V).ι ▷ Δ[1] ≫ η.h)
    (x : (fullSubcategory C V : SSet.{u}) _⦋0⦌) :
    ((θ.component x).map (fullSubcategory C V).ι).edge =
      (η.component ((fullSubcategory C V).ι.app (op ⦋0⦌) x)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, AdjunctionUnitTransformation.component_yoneda,
    AdjunctionUnitTransformation.component_yoneda]
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hθ)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ η.h) (intervalEdge_whiskerRight_ι (fullSubcategory C V).ι x))

/-- **The restricted unit is a unit.** Let `η` be the unit of an adjunction between `f` and `g`,
and let `f'` and `g'` be restrictions of `f` and `g` to full subcategories `V` and `W`. Then
every restriction `θ` of `η` is the unit of an adjunction between `f'` and `g'`. -/
theorem AdjunctionUnitTransformation.IsUnit.restrict_fullSubcategories {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} (hη : η.IsUnit)
    {V : ObjectProperty C.HomotopyCategory} {W : ObjectProperty D.HomotopyCategory}
    {f' : (fullSubcategory C V : SSet.{u}) ⟶ (fullSubcategory D W : SSet.{u})}
    {g' : (fullSubcategory D W : SSet.{u}) ⟶ (fullSubcategory C V : SSet.{u})}
    (hf : f' ≫ (fullSubcategory D W).ι = (fullSubcategory C V).ι ≫ f)
    (hg : g' ≫ (fullSubcategory C V).ι = (fullSubcategory D W).ι ≫ g)
    (θ : AdjunctionUnitTransformation f' g')
    (hθ : θ.h ≫ (fullSubcategory C V).ι = (fullSubcategory C V).ι ▷ Δ[1] ≫ η.h) :
    θ.IsUnit := by
  let : (fullSubcategory C V : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (fullSubcategory D W : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let i := (fullSubcategory C V).ι
  let j := (fullSubcategory D W).ι
  -- The two restrictions are the corestrictions of `i ≫ f` and `j ≫ g`.
  have hf' : Subcomplex.range (i ≫ f) ≤ fullSubcategory D W := by
    rw [← hf]
    exact range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (mem_fullSubcategory_obj_zero _ _).1 (f'.app (op ⦋0⦌) x).property
  have hg' : Subcomplex.range (j ≫ g) ≤ fullSubcategory C V := by
    rw [← hg]
    exact range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (mem_fullSubcategory_obj_zero _ _).1 (g'.app (op ⦋0⦌) x).property
  obtain rfl : f' = Subcomplex.lift (i ≫ f) hf' :=
    (cancel_mono j).1 (hf.trans (Subcomplex.lift_ι _ _).symm)
  obtain rfl : g' = Subcomplex.lift (j ≫ g) hg' :=
    (cancel_mono i).1 (hg.trans (Subcomplex.lift_ι _ _).symm)
  let f' := Subcomplex.lift (i ≫ f) hf'
  let g' := Subcomplex.lift (j ≫ g) hg'
  refine θ.isUnit_iff_isIso_geometricHomMap.2 fun x y ↦ ?_
  have h := η.isUnit_iff_isIso_geometricHomMap.1 hη (i.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
  have hcomp : (θ.component x).map i = η.component (i.app (op ⦋0⦌) x) :=
    Edge.ext (AdjunctionUnitTransformation.component_map_of_restrict_fullSubcategories η θ hθ x)
  have hi := isIso_hMap_of_fullyFaithful i (isFullyFaithful_fullSubcategory_ι _) x
    (g'.app (op ⦋0⦌) y)
  have hj := isIso_hMap_of_fullyFaithful j (isFullyFaithful_fullSubcategory_ι _)
    (f'.app (op ⦋0⦌) x) y
  -- The two unit comparisons agree under the inclusions of the full subcategories.
  have key : θ.geometricHomMap x y ≫
      homotopyHomMap i (x := x) (y := g'.app (op ⦋0⦌) y) rfl rfl =
        homotopyHomMap j (x := f'.app (op ⦋0⦌) x) (y := y) rfl rfl ≫
          η.geometricHomMap (i.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y) := by
    rw [AdjunctionUnitTransformation.geometricHomMap,
      AdjunctionUnitTransformation.geometricHomMap, Category.assoc]
    refine (congrArg (_ ≫ ·) (preHom_map i (θ.component x) (g'.app (op ⦋0⦌) y))).trans ?_
    rw [hcomp]
    have h₁ := homotopyHomMap_comp g' i (j ≫ g) hg
      (x := f'.app (op ⦋0⦌) x) (y := y) rfl rfl rfl rfl rfl rfl
    have h₂ := homotopyHomMap_comp j g (j ≫ g) rfl
      (x := f'.app (op ⦋0⦌) x) (y := y) rfl rfl rfl rfl rfl rfl
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h₁.trans h₂.symm)).trans
      (Category.assoc _ _ _))
  refine (isIso_comp_right_iff _ (homotopyHomMap i (x := x) (y := g'.app (op ⦋0⦌) y) rfl rfl)).1 ?_
  rw [key]
  exact (isIso_comp_left_iff _ _).2 h

/-- **Restriction of an adjunction to full subcategories.** Let `f` be left adjoint to `g`. If `f`
restricts to a functor `f'` between full subcategories `V` and `W`, and `g` restricts to a functor
`g'` from `W` to `V`, then `f'` is left adjoint to `g'`. -/
theorem IsQuasicategoryLeftAdjoint.restrict_fullSubcategories {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint f g)
    {V : ObjectProperty C.HomotopyCategory} {W : ObjectProperty D.HomotopyCategory}
    {f' : (fullSubcategory C V : SSet.{u}) ⟶ (fullSubcategory D W : SSet.{u})}
    {g' : (fullSubcategory D W : SSet.{u}) ⟶ (fullSubcategory C V : SSet.{u})}
    (hf : f' ≫ (fullSubcategory D W).ι = (fullSubcategory C V).ι ≫ f)
    (hg : g' ≫ (fullSubcategory C V).ι = (fullSubcategory D W).ι ≫ g) :
    IsQuasicategoryLeftAdjoint f' g' := by
  let : (fullSubcategory C V : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (fullSubcategory D W : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 adj
  obtain ⟨θ, hθ⟩ := η.exists_restrict_fullSubcategories hf hg
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨θ, hη.restrict_fullSubcategories hf hg θ hθ⟩

end

end HigherToposTheory
