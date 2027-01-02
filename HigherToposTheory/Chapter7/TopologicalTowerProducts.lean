module

public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.CompactOpen
public import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Topological direct limits and products

[HTT Remark 7.1.5.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=728).
The colimit cocone of an increasing sequence of subspaces is characterized
by its union and its final topology. Compact-open currying preserves this
colimit after product with a locally compact space.
-/

public section

open CategoryTheory Convexity Limits MonoidalCategory Set Topology
open scoped Simplicial

universe u v

namespace HigherToposTheory.TopologicalTowerProducts

variable {X : Type u} [TopologicalSpace X]

noncomputable section

/-- The diagram of the original subspaces, with the specified inclusions. -/
@[expose]
def subsetTower (A : ℕ → Set X) (hA : Monotone A) : ℕ ⥤ TopCat.{u} where
  obj n := TopCat.of (A n)
  map f := TopCat.ofHom ⟨Set.inclusion (hA (leOfHom f)), continuous_inclusion _⟩
  map_id _ := TopCat.ext fun _ ↦ Subtype.ext rfl
  map_comp _ _ := TopCat.ext fun _ ↦ Subtype.ext rfl

/-- The inclusion cocone into the original ambient space. -/
@[expose]
def subsetTowerCocone (A : ℕ → Set X) (hA : Monotone A) : Cocone (subsetTower A hA) where
  pt := TopCat.of X
  ι :=
    { app := fun _ ↦ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      naturality := fun {_ _} _ ↦ TopCat.ext fun _ ↦ rfl }

@[simp]
theorem subsetTowerCocone_ι_apply (A : ℕ → Set X) (hA : Monotone A) (n : ℕ) (x : A n) :
    (subsetTowerCocone A hA).ι.app n x = (x : X) :=
  rfl

private def isColimit_forget_subsetTowerCocone (A : ℕ → Set X) (hA : Monotone A)
    (hUnion : (⋃ n, A n) = univ) :
    IsColimit ((forget TopCat).mapCocone (subsetTowerCocone A hA)) := by
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    change X at x
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hUnion.symm ▸ mem_univ x)
    exact ⟨n, ⟨x, hn⟩, rfl⟩
  · intro n x y hxy
    change ↥(A n) at x y
    change (x : X) = (y : X) at hxy
    have h : x = y := Subtype.ext hxy
    subst y
    exact ⟨n, 𝟙 n, rfl⟩

/-- The union and final-topology hypotheses characterize the colimit of the
original topological inclusions. -/
theorem subsetTowerCocone_isColimit_iff (A : ℕ → Set X) (hA : Monotone A) :
    Nonempty (IsColimit (subsetTowerCocone A hA)) ↔
      (⋃ n, A n) = univ ∧
        ∀ U : Set X, IsOpen U ↔ ∀ n, IsOpen (Subtype.val ⁻¹' U : Set (A n)) := by
  constructor
  · rintro ⟨hc⟩
    refine ⟨eq_univ_of_forall fun x ↦ ?_, fun U ↦ TopCat.isOpen_iff_of_isColimit _ hc U⟩
    obtain ⟨n, a, ha⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget TopCat) hc) x
    change ↥(A n) at a
    change (a : X) = x at ha
    exact mem_iUnion.2 ⟨n, ha ▸ a.property⟩
  · rintro ⟨hCover, hOpen⟩
    apply (TopCat.nonempty_isColimit_iff_eq_coinduced _
      (isColimit_forget_subsetTowerCocone A hA hCover)).2
    apply TopologicalSpace.ext
    funext U
    apply propext
    rw [isOpen_iSup_iff]
    exact (hOpen U).trans (forall_congr' fun n ↦ isOpen_coinduced.symm)

private def compactOpen (Y : TopCat.{u}) : TopCat.{u} ⥤ TopCat.{u} where
  obj Z := TopCat.of C(Y, Z)
  map f := TopCat.ofHom ⟨ContinuousMap.comp f.hom, ContinuousMap.continuous_postcomp _⟩
  map_id _ := TopCat.ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
  map_comp _ _ := TopCat.ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl

private def tensoringRightAdjunction (Y : TopCat.{u}) [LocallyCompactSpace Y] :
    (tensoringRight TopCat.{u}).obj Y ⊣ compactOpen Y :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Z ↦
        { toFun := fun f ↦ TopCat.ofHom f.hom.curry
          invFun := fun f ↦ TopCat.ofHom f.hom.uncurry
          left_inv := fun f ↦ TopCat.ext fun ⟨_, _⟩ ↦ rfl
          right_inv := fun f ↦ TopCat.ext fun x ↦ ContinuousMap.ext fun _ ↦ rfl }
      homEquiv_naturality_left_symm := by
        intros
        apply TopCat.ext
        rintro ⟨_, _⟩
        rfl
      homEquiv_naturality_right := by
        intros
        apply TopCat.ext
        intro x
        exact ContinuousMap.ext fun _ ↦ rfl }

/-- Product on the right by a locally compact space preserves the supplied
cocone with its original product legs. -/
def isColimit_productCocone (Y : TopCat.{u}) [LocallyCompactSpace Y]
    {J : Type v} [Category J] {F : J ⥤ TopCat.{u}} (c : Cocone F) (hc : IsColimit c) :
    IsColimit (((tensoringRight TopCat.{u}).obj Y).mapCocone c) := by
  letI := (tensoringRightAdjunction Y).isLeftAdjoint
  exact isColimitOfPreserves _ hc

/-- **HTT Remark 7.1.5.9.** The original subset tower still has a colimit
after multiplication on the right by a locally compact space. -/
theorem subsetTowerCocone_product_isColimit (A : ℕ → Set X) (hA : Monotone A)
    (hCover : (⋃ n, A n) = univ)
    (hOpen : ∀ U : Set X, IsOpen U ↔ ∀ n, IsOpen (Subtype.val ⁻¹' U : Set (A n)))
    (Y : TopCat.{u}) [LocallyCompactSpace Y] :
    Nonempty (IsColimit (((tensoringRight TopCat.{u}).obj Y).mapCocone
      (subsetTowerCocone A hA))) :=
  (subsetTowerCocone_isColimit_iff A hA).2 ⟨hCover, hOpen⟩ |>.map
    (isColimit_productCocone Y (subsetTowerCocone A hA))

/-- The stage legs of the product cocone are the original inclusions times
the identity on the fixed factor. -/
@[simp]
theorem subsetTowerCocone_product_ι_apply (A : ℕ → Set X) (hA : Monotone A)
    (Y : TopCat.{u}) (n : ℕ) (a : A n) (y : Y) :
    ((((tensoringRight TopCat.{u}).obj Y).mapCocone (subsetTowerCocone A hA)).ι.app n) (a, y) =
      ((a : X), y) :=
  rfl

/-- Taking the product of the original inclusion tower with any topological
standard simplex gives a colimit cocone. -/
theorem subsetTowerCocone_productSimplex_isColimit (A : ℕ → Set X) (hA : Monotone A)
    (hCover : (⋃ n, A n) = univ)
    (hOpen : ∀ U : Set X, IsOpen U ↔ ∀ n, IsOpen (Subtype.val ⁻¹' U : Set (A n)))
    (n : SimplexCategory) :
    Nonempty (IsColimit (((tensoringRight TopCat.{u}).obj (SimplexCategory.toTop.{u}.obj n)).mapCocone
      (subsetTowerCocone A hA))) := by
  have : LocallyCompactSpace (StdSimplex ℝ (Fin (n.len + 1))) :=
    (StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin (n.len + 1))).locallyCompactSpace
  have hLift : IsClosedEmbedding
      (ULift.down : ULift.{u} (StdSimplex ℝ (Fin (n.len + 1))) → StdSimplex ℝ (Fin (n.len + 1))) :=
    IsClosedEmbedding.uliftDown
  have : LocallyCompactSpace (SimplexCategory.toTop.{u}.obj n) := hLift.locallyCompactSpace
  exact subsetTowerCocone_product_isColimit A hA hCover hOpen (SimplexCategory.toTop.{u}.obj n)

end

end HigherToposTheory.TopologicalTowerProducts
