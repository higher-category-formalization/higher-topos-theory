module

public import HigherToposTheory.Chapter4.SpacesCompositionPrisms
public import HigherToposTheory.Chapter6.SphereFamilyEvaluation
import all HigherToposTheory.Chapter6.SphereFamilyEvaluation
import all HigherToposTheory.Chapter4.SpacesCompositionPrisms

/-!
# Spaces over a space and the homotopy groups of spaces of maps

Let `X` be a Kan complex, regarded as an object of the ∞-category `spaces`.

- `spaceOver f`: a map `f : A ⟶ X` of Kan complexes as an object of the slice over `X`.
- `spaceOverEdge z g w`: the morphism `f ⟶ g` of the slice given by a map `z` with `z ≫ g = f`.
- `mapHomotopyGroupHom n f`: the homomorphism from `πₙ₊₁(Fun(A, X), f)` to the homotopy group of the
  space of maps from `A` to `X` in the ∞-category `spaces`. It is bijective
  (`bijective_mapHomotopyGroupHom`).
- `homMk_spaceOverEdge_comp_sphereEvaluationHom`: under these homomorphisms and
  `sphereEvaluationHom`, composition with `z` in the slice is precomposition with `z` on the
  function complexes.

The function complexes are lifted to the universe of `spaces`.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A map `f : A ⟶ X` of Kan complexes, as an object of the slice of the ∞-category of spaces over
`X`. -/
abbrev spaceOver {A X : KanCat.{u}} (f : A ⟶ X) :
    (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌ :=
  overcategoryVertex (spacesEdgeOfHom f)

/-- The morphism of the slice over `X` given by a strictly commutative triangle `z ≫ g = f`. -/
def spaceOverEdge {A B X : KanCat.{u}} (z : A ⟶ B) (g : B ⟶ X) {f : A ⟶ X} (w : z ≫ g = f) :
    Edge (spaceOver f) (spaceOver g) :=
  (show ∃ e : Edge (spaceOver f) (spaceOver g), sliceTotalSimplex (SSet.yonedaEquiv.symm e.edge) =
      SSet.yonedaEquiv.symm (spacesTriangleOfHom z g).simplex by
    subst w
    exact exists_edge_sliceTotalSimplex_eq (spacesTriangleOfHom z g)).choose

/-- The triangle of `spaces` below the morphism `spaceOverEdge z g w` is the strict triangle. -/
theorem sliceTotalSimplex_spaceOverEdge {A B X : KanCat.{u}} (z : A ⟶ B) (g : B ⟶ X) {f : A ⟶ X}
    (w : z ≫ g = f) : sliceTotalSimplex (SSet.yonedaEquiv.symm (spaceOverEdge z g w).edge) =
      SSet.yonedaEquiv.symm (spacesTriangleOfHom z g).simplex :=
  (show ∃ e : Edge (spaceOver f) (spaceOver g), sliceTotalSimplex (SSet.yonedaEquiv.symm e.edge) =
      SSet.yonedaEquiv.symm (spacesTriangleOfHom z g).simplex by
    subst w
    exact exists_edge_sliceTotalSimplex_eq (spacesTriangleOfHom z g)).choose_spec

private theorem whiskerLeft_δ {B : SSet.{u}} (i j : Fin 2)
    (h : stdSimplex.δ.{u} i = SSet.const (stdSimplex.obj₀Equiv.symm j)) :
    (B ◁ stdSimplex.δ i : B ⊗ (Δ[0] : SSet.{u}) ⟶ B ⊗ Δ[1]) =
      fst _ _ ≫ lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, lift_snd, SSet.comp_const, whiskerLeft_snd, h, SSet.comp_const]

private theorem spacesMapFamily_zero (A X : KanCat.{u}) :
    (_ ◁ stdSimplex.δ 1) ≫ spacesMapFamily A X = SSet.const (spaces.ofKan A) := by
  rw [whiskerLeft_δ 1 0 stdSimplex.δ_one_eq_const, Category.assoc]
  exact (congrArg (fst _ _ ≫ ·) (cylinderFamilyPrism_zero _)).trans (SSet.comp_const _ _)

private theorem spacesMapFamily_one (A X : KanCat.{u}) :
    (_ ◁ stdSimplex.δ 0) ≫ spacesMapFamily A X = SSet.const (spaces.ofKan X) := by
  rw [whiskerLeft_δ 0 1 stdSimplex.δ_zero_eq_const, Category.assoc]
  exact (congrArg (fst _ _ ≫ ·) (cylinderFamilyPrism_one _)).trans (SSet.comp_const _ _)

/-- The family of all maps `A ⟶ X` is a family of objects of the slice over `X` through `f`. -/
theorem isSliceFamily_spacesMapFamily {A X : KanCat.{u}} (f : A ⟶ X) :
    IsSliceFamily (SSet.yonedaEquiv.symm (spaceOver f)) (mapPoint f) (spacesMapFamily A X) where
  base := by
    refine (spacesMapFamily_zero A X).trans ?_
    rw [SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_overcategoryVertex,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  cone := by
    exact (congrArg (fun k ↦ (_ ◁ k) ≫ _) stdSimplex.δ_zero_eq_const.symm).trans
      (spacesMapFamily_one A X)
  point := by rw [sliceTotalSimplex_overcategoryVertex, lift_const_mapPoint_spacesMapFamily]

/-- The family of the triangles of `z` with all maps `B ⟶ X` is a family of morphisms of the slice
over `X` through `spaceOverEdge z g w`. -/
theorem isSliceFamily_spacesPrecompFamily {A B X : KanCat.{u}} (z : A ⟶ B) (g : B ⟶ X)
    {f : A ⟶ X} (w : z ≫ g = f) :
    IsSliceFamily (SSet.yonedaEquiv.symm (spaceOverEdge z g w).edge) (mapPoint g)
      (spacesPrecompFamily z X) where
  base := by
    refine (spacesPrecompFamily_first z X).trans ?_
    rw [← δ_last_comp_sliceTotalSimplex, sliceTotalSimplex_spaceOverEdge]
    exact congrArg (snd _ _ ≫ ·) ((stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      (congrArg _ (spacesTriangleOfHom z g).d₂)).symm
  cone := by
    have h : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (1 + 1))) :
        (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) = stdSimplex.δ 0 ≫ stdSimplex.δ 0 := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]
      rfl
    rw [h, MonoidalCategory.whiskerLeft_comp, Category.assoc, spacesPrecompFamily_second]
    exact spacesMapFamily_one B X
  point := by rw [sliceTotalSimplex_spaceOverEdge, lift_const_spacesPrecompFamily]

/-! ### The homotopy groups of spaces of maps -/

variable {A B X : KanCat.{u}} {n : ℕ}

/-- The homotopy groups of the space of maps `A ⟶ X` at `f`, in the universe of `spaces`. -/
abbrev mapHomotopyGroup (n : ℕ) (f : A ⟶ X) : Type (u + 1) :=
  SimplicialHomotopyGroup ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom A.obj).obj X.obj)) n
    (mapPoint f)

instance : (SSet.uliftFunctor.{u + 1, u}.obj ((ihom A.obj).obj X.obj)).KanComplex := by
  have : ((ihom A.obj).obj X.obj).KanComplex := KanCat.kanComplex_sHom A X
  infer_instance

/-- The homotopy group of the space of maps `A ⟶ X` at `f` is the homotopy group of the space of
morphisms from `A` to `X` in the ∞-category of spaces. -/
def mapHomotopyGroupHom (n : ℕ) (f : A ⟶ X) : mapHomotopyGroup (n + 1) f →*
    SimplicialHomotopyGroup (sliceObjectMaps (spaceOver f)) (n + 1)
      (sliceObjectPoint (spaceOver f)) :=
  (isSliceFamily_spacesMapFamily f).homotopyGroupHom

/-- The homotopy groups of `Fun(A, X)` are those of the space of morphisms from `A` to `X` in the
∞-category of spaces. -/
theorem bijective_mapHomotopyGroupHom (f : A ⟶ X) :
    Function.Bijective (mapHomotopyGroupHom n f) := by
  refine (isSliceFamily_spacesMapFamily f).bijective_homotopyGroupHom fun y hy ↦ ?_
  have : ((ihom A.obj).obj X.obj).KanComplex := KanCat.kanComplex_sHom A X
  have := rightMappingSpace_kanComplex (spaces.ofKan A) (spaces.ofKan X)
  have := LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex (spaces.ofKan A)
    (spaces.ofKan X)
  have h₁ := SimplicialHomotopyGroup.map_bijective_of_hasSimplicialHomotopyInverse (n := n)
    (x := mapPoint f) (spacesInternalHomToRightMapping_homotopyInverse A X) _ rfl
  have h₂ := SimplicialHomotopyGroup.map_bijective_of_hasSimplicialHomotopyInverse (n := n)
    (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion (spaces.ofKan A)
      (spaces.ofKan X)) y hy
  convert h₂.comp h₁ using 1
  funext a
  exact SimplicialHomotopyGroup.map_comp _ _ _ _ _ _ _

/-- Precomposition on the points of spaces of maps. -/
theorem mapPrecomp_mapPoint (z : A ⟶ B) (g : B ⟶ X) {f : A ⟶ X} (w : z ≫ g = f) :
    (mapPrecomp z X).app (op ⦋0⦌) (mapPoint g) = mapPoint f := by
  subst w
  apply ULift.ext
  change ((MonoidalClosed.pre z.hom).app X.obj).app (op ⦋0⦌) (SSet.yonedaEquiv _) =
    SSet.yonedaEquiv _
  rw [← SSet.yonedaEquiv_comp, MonoidalClosed.curry_pre_app, whiskerRight_fst_assoc]
  rfl

private theorem homotopyGroupHom_congr {C B : SSet.{u}} [C.Quasicategory] [B.KanComplex]
    {x : C _⦋0⦌}
    {d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} {b : B _⦋0⦌}
    {Φ Φ' : B ⊗ Δ[1] ⟶ C} (hΦ : Φ = Φ') (h : IsSliceFamily (SSet.yonedaEquiv.symm d) b Φ)
    (h' : IsSliceFamily (SSet.yonedaEquiv.symm d) b Φ') (a : SimplicialHomotopyGroup B (n + 1) b) :
    h.homotopyGroupHom a = h'.homotopyGroupHom a := by
  subst hΦ
  rfl

/-- **Naturality in the source.** Composition with the morphism over `X` given by `z : A ⟶ B` is
precomposition with `z` on the homotopy groups of the spaces of maps to `X`. -/
theorem homMk_spaceOverEdge_comp_sphereEvaluationHom
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (spaces.ofKan X)) (hlim : IsLimitDiagram q)
    (z : A ⟶ B) (g : B ⟶ X) {f : A ⟶ X} (w : z ≫ g = f) (a : mapHomotopyGroup (n + 1) g) :
    homMk (spaceOverEdge z g w) ≫ sphereEvaluationHom (spaceOver g) hq hlim
        (mapHomotopyGroupHom n g a) =
      sphereEvaluationHom (spaceOver f) hq hlim (mapHomotopyGroupHom n f
        (SimplicialHomotopyGroup.map (mapPrecomp z X) _ (mapPrecomp_mapPoint z g w) a)) := by
  have h₀ : IsSliceFamily (SSet.yonedaEquiv.symm (spaceOver g)) (mapPoint g)
      ((_ ◁ stdSimplex.δ 0) ≫ spacesPrecompFamily z X) := by
    rw [spacesPrecompFamily_second]
    exact isSliceFamily_spacesMapFamily g
  have h₁ : IsSliceFamily (SSet.yonedaEquiv.symm (spaceOver f)) (mapPoint g)
      ((_ ◁ stdSimplex.δ 1) ≫ spacesPrecompFamily z X) := by
    rw [spacesPrecompFamily_long]
    exact (isSliceFamily_spacesMapFamily f).precomp _ (mapPrecomp_mapPoint z g w)
  have h := homMk_comp_sphereEvaluationHom_homotopyGroupHom hq hlim (spaceOverEdge z g w)
    (isSliceFamily_spacesPrecompFamily z g w) h₀ h₁ a
  rw [mapHomotopyGroupHom, mapHomotopyGroupHom, ← IsSliceFamily.homotopyGroupHom_precomp]
  rw [homotopyGroupHom_congr (spacesPrecompFamily_second z X) h₀ (isSliceFamily_spacesMapFamily g),
    homotopyGroupHom_congr (spacesPrecompFamily_long z X) h₁
      ((isSliceFamily_spacesMapFamily f).precomp _ (mapPrecomp_mapPoint z g w))] at h
  exact h

end

end HigherToposTheory
