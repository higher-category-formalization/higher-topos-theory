module

public import HigherToposTheory.Chapter1.CoherentRealization
public import HigherToposTheory.Chapter2.RightMappingSpaces
public import LeanFormalizations.Quasicategories.RightMappingComparison

/-!
# The map from Q-realized right mapping spaces

HTT §2.2.2 and the map in Proposition 2.2.4.1 (April 9, 2017,
printed pp. 76 and 88, PDF pp. 94 and 106). The Book's strict fiber
and the shared slice represent the same fixed-leg join probes. This
identifies the inputs to the comparison, including ambient change.
Keima Akasaka's [shared construction](https://github.com/higher-category-formalization/lean-formalizations/blob/4b705cc53fbc54097a383a3d16ab191866d7d42d/LeanFormalizations/Quasicategories/RightMappingComparison.lean)
then specializes to coherent realization and its vertex identification.
The enriched functor categories and object functors agree definitionally. The weak equivalence is a separate assertion.
-/

public section

open CategoryTheory Opposite LeanFormalizations
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory
noncomputable section

variable {X Y T U : SSet.{u}}

/-- Both fixed legs of a Book right mapping probe are constant maps. -/
def rightMappingSpaceHomEquiv (T : SSet.{u}) (x y : X _⦋0⦌) :
    (T ⟶ rightMappingSpace x y) ≃
      { a : simplicialJoin T (Δ[0] : SSet.{u}) ⟶ X //
        simplicialJoinInl T Δ[0] ≫ a = SSet.const x ∧
        simplicialJoinInr T Δ[0] ≫ a = SSet.const y } :=
  (simplicialOvercategoryFiberHomEquiv (SSet.const y) (SSet.const x) T).trans
    ((Equiv.refl _).subtypeEquiv (fun a ↦ by simp only [Equiv.refl_apply, SSet.comp_const]))

/-- The join extension of a probe of a Book right mapping space is that of the strict
fiber it is defined as. -/
theorem rightMappingSpaceHomEquiv_val {x y : C _⦋0⦌} (f : T ⟶ rightMappingSpace x y) :
    (rightMappingSpaceHomEquiv T x y f).val =
      (simplicialOvercategoryFiberHomEquiv (SSet.const y) (SSet.const x) T f).val := by
  simp only [rightMappingSpaceHomEquiv, Equiv.trans_apply]
  rfl

/-- Ambient postcomposition on the actual Book pullback. -/
def rightMappingSpaceMap (f : X ⟶ Y) (x y : X _⦋0⦌) :
    rightMappingSpace x y ⟶ rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) :=
  (rightMappingSpaceHomEquiv _ (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).symm
    (let a := rightMappingSpaceHomEquiv _ x y (𝟙 _)
     ⟨a.val ≫ f, by rw [← Category.assoc, a.property.1, SSet.const_comp],
       by rw [← Category.assoc, a.property.2, SSet.const_comp]⟩)

theorem rightMappingSpaceHomEquiv_naturality (x y : X _⦋0⦌) (k : U ⟶ T)
    (g : T ⟶ rightMappingSpace x y) :
    (rightMappingSpaceHomEquiv U x y (k ≫ g)).val =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (rightMappingSpaceHomEquiv T x y g).val :=
  simplicialOvercategoryFiberHomEquiv_naturality _ _ k g

theorem rightMappingSpaceMap_homEquiv (f : X ⟶ Y) (x y : X _⦋0⦌)
    (g : T ⟶ rightMappingSpace x y) :
    (rightMappingSpaceHomEquiv T (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
      (g ≫ rightMappingSpaceMap f x y)).val = (rightMappingSpaceHomEquiv T x y g).val ≫ f := by
  have h := rightMappingSpaceHomEquiv_naturality x y g (𝟙 _)
  rw [Category.comp_id] at h
  rw [rightMappingSpaceHomEquiv_naturality, rightMappingSpaceMap, Equiv.apply_symm_apply]
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun a ↦ a ≫ f) h.symm)

private def sharedProbe (T : SSet.{u}) (x y : X _⦋0⦌) :
    (T ⟶ rightMappingSpace x y) ≃ (T ⟶ Quasicategories.rightMappingSpace x y) :=
  (rightMappingSpaceHomEquiv T x y).trans (Quasicategories.rightMappingSpaceHomEquiv T x y).symm

private theorem sharedProbe_val (x y : X _⦋0⦌) (g : T ⟶ rightMappingSpace x y) :
    (Quasicategories.rightMappingSpaceHomEquiv T x y (sharedProbe T x y g)).val =
      (rightMappingSpaceHomEquiv T x y g).val :=
  congrArg Subtype.val ((Quasicategories.rightMappingSpaceHomEquiv T x y).apply_symm_apply
    (rightMappingSpaceHomEquiv T x y g))

private theorem sharedProbe_comp (x y : X _⦋0⦌) (k : U ⟶ T) (g : T ⟶ rightMappingSpace x y) :
    sharedProbe U x y (k ≫ g) = k ≫ sharedProbe T x y g := by
  apply (Quasicategories.rightMappingSpaceHomEquiv U x y).injective
  apply Subtype.ext
  rw [Quasicategories.rightMappingSpaceHomEquiv_naturality]
  rw [sharedProbe_val, sharedProbe_val]
  exact rightMappingSpaceHomEquiv_naturality x y k g

/-- The isomorphism induced by the two representations of fixed-leg probes. -/
def rightMappingSpaceIso (x y : X _⦋0⦌) :
    rightMappingSpace x y ≅ Quasicategories.rightMappingSpace x y where
  hom := sharedProbe _ x y (𝟙 _)
  inv := (sharedProbe _ x y).symm (𝟙 _)
  hom_inv_id := by
    apply (sharedProbe _ x y).injective
    rw [sharedProbe_comp, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by rw [← sharedProbe_comp, Category.comp_id, Equiv.apply_symm_apply]

theorem rightMappingSpaceIso_probe (x y : X _⦋0⦌) (g : T ⟶ rightMappingSpace x y) :
    (Quasicategories.rightMappingSpaceHomEquiv T x y (g ≫ (rightMappingSpaceIso x y).hom)).val =
      (rightMappingSpaceHomEquiv T x y g).val := by
  change (Quasicategories.rightMappingSpaceHomEquiv T x y (g ≫ sharedProbe _ x y (𝟙 _))).val = _
  rw [← sharedProbe_comp, Category.comp_id, sharedProbe_val]

theorem rightMappingSpaceIso_naturality (f : X ⟶ Y) (x y : X _⦋0⦌) :
    rightMappingSpaceMap f x y ≫ (rightMappingSpaceIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom =
      (rightMappingSpaceIso x y).hom ≫ Quasicategories.rightMappingSpaceMap f x y := by
  apply (Quasicategories.rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [rightMappingSpaceIso_probe, Quasicategories.rightMappingSpaceMap_homEquiv,
    ← Category.id_comp (rightMappingSpaceMap f x y), rightMappingSpaceMap_homEquiv,
    ← Category.id_comp (rightMappingSpaceIso x y).hom, rightMappingSpaceIso_probe]
  rfl

/-- Realization weighted by the Hom from the collapsed block to the tip in each J. -/
abbrev rightMappingRealization : SSet.{u} ⥤ SSet.{u} :=
  Quasicategories.rightMappingRealization coherentRealization coherentRealizationObjectsIso

/-- The marked map from the cone with collapsed first block and retained tip. -/
abbrev rightMappingMarkedMap {d : SimplexCategory} (x y : X _⦋0⦌)
    (a : SSet.stdSimplex.obj d ⟶ rightMappingSpace x y) : Quasicategories.rightMappingWeight.obj d ⟶ X :=
  Quasicategories.rightMappingMarkedMap x y (a ≫ (rightMappingSpaceIso x y).hom)

theorem rightMappingMarkedMap_source {d : SimplexCategory} (x y : X _⦋0⦌)
    (a : SSet.stdSimplex.obj d ⟶ rightMappingSpace x y) :
    (rightMappingMarkedMap x y a).app (op ⦋0⦌) (source d) = x :=
  Quasicategories.rightMappingMarkedMap_source x y _

theorem rightMappingMarkedMap_target {d : SimplexCategory} (x y : X _⦋0⦌)
    (a : SSet.stdSimplex.obj d ⟶ rightMappingSpace x y) :
    (rightMappingMarkedMap x y a).app (op ⦋0⦌) (target d) = y :=
  Quasicategories.rightMappingMarkedMap_target x y _

theorem rightMappingMarkedMap_restrict {c d : SimplexCategory} (x y : X _⦋0⦌)
    (k : c ⟶ d) (a : SSet.stdSimplex.obj d ⟶ rightMappingSpace x y) :
    rightMappingMarkedMap x y (SSet.stdSimplex.map k ≫ a) =
      Quasicategories.rightMappingWeight.map k ≫ rightMappingMarkedMap x y a := by
  unfold rightMappingMarkedMap
  rw [Category.assoc]
  exact Quasicategories.rightMappingSpaceConeEquiv_pre x y (SSet.stdSimplex.map k) _

/-- The natural map of HTT Proposition 2.2.4.1 for the Book's strict fiber. -/
def rightMappingComparison (x y : X _⦋0⦌) :
    rightMappingRealization.obj (rightMappingSpace x y) ⟶
      realizedHom coherentRealization coherentRealizationObjectsIso x y :=
  rightMappingRealization.map (rightMappingSpaceIso x y).hom ≫
    Quasicategories.rightMappingComparison coherentRealization coherentRealizationObjectsIso x y

/-- The strict Book comparison is the shared comparison after realization of
the canonical strict right mapping-space isomorphism. -/
theorem rightMappingComparison_eq_shared (x y : X _⦋0⦌) :
    rightMappingComparison x y =
      rightMappingRealization.map (rightMappingSpaceIso x y).hom ≫
        Quasicategories.rightMappingComparison coherentRealization coherentRealizationObjectsIso x y := by
  simp only [rightMappingComparison]

/-- Each generator acts by the enriched functor induced by its marked map,
transporting both endpoint labels along the Book vertex isomorphism. -/
theorem rightMappingComparison_generator {d : SimplexCategory} (x y : X _⦋0⦌)
    (a : SSet.stdSimplex.obj d ⟶ rightMappingSpace x y) :
    (Quasicategories.rightMappingRealizationStdSimplexIso
      coherentRealization coherentRealizationObjectsIso).inv.app d ≫
        rightMappingRealization.map a ≫ rightMappingComparison x y =
    realizedHomMap coherentRealization coherentRealizationObjectsIso (rightMappingMarkedMap x y a)
      (rightMappingMarkedMap_source x y a) (rightMappingMarkedMap_target x y a) := by
  rw [rightMappingComparison, ← Functor.map_comp_assoc]
  have h := Quasicategories.rightMappingComparison_generator coherentRealization
    coherentRealizationObjectsIso x y (SSet.yonedaEquiv (a ≫ (rightMappingSpaceIso x y).hom))
  let b := SSet.yonedaEquiv.symm (SSet.yonedaEquiv (a ≫ (rightMappingSpaceIso x y).hom))
  change _ = realizedHomMap coherentRealization coherentRealizationObjectsIso
    (Quasicategories.rightMappingMarkedMap x y b)
    (Quasicategories.rightMappingMarkedMap_source x y b)
    (Quasicategories.rightMappingMarkedMap_target x y b) at h
  simp only [b, Equiv.symm_apply_apply] at h
  exact h

/-- Ambient change is the actual map on enriched Homs, with no fibrancy hypothesis. -/
theorem rightMappingComparison_naturality (f : X ⟶ Y) (x y : X _⦋0⦌) :
    rightMappingRealization.map (rightMappingSpaceMap f x y) ≫
      rightMappingComparison (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) =
    rightMappingComparison x y ≫ realizedHomMap coherentRealization
      coherentRealizationObjectsIso f (x := x) (y := y) rfl rfl := by
  rw [rightMappingComparison, rightMappingComparison, ← Functor.map_comp_assoc,
    rightMappingSpaceIso_naturality, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun g ↦ rightMappingRealization.map (rightMappingSpaceIso x y).hom ≫ g)
    (Quasicategories.rightMappingComparison_naturality
      coherentRealization coherentRealizationObjectsIso f x y)

end
end HigherToposTheory
