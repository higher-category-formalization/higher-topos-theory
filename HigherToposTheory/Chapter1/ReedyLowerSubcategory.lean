module

public import HigherToposTheory.Chapter1.ReedyCategory
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Factorization in a lower Reedy subcategory

The two classes of a Reedy category restrict to any full subcategory closed under the strict
Reedy step. A stage of a good filtration is such a subcategory, as in
[HTT Remark A.2.9.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=855).
-/

public section

namespace HigherToposTheory

open CategoryTheory

universe u v w

variable {J : Type u} [Category.{v} J]

private theorem uniqueLiftFromFullSubcategory {P : ObjectProperty J}
    {A B X Y : P.FullSubcategory} (i : A ⟶ B) (p : X ⟶ Y)
    (h : HasUniqueLiftingProperty i.hom p.hom) : HasUniqueLiftingProperty i p := by
  apply hasUniqueLiftingProperty_iff.mpr
  intro f g sq
  obtain ⟨d, hd, unique⟩ := hasUniqueLiftingProperty_iff.mp h (sq.map P.ι)
  refine ⟨ObjectProperty.homMk d, ⟨P.ι.map_injective hd.1, P.ι.map_injective hd.2⟩, ?_⟩
  intro e he
  exact P.ι.map_injective (unique e.hom
    ⟨P.ι.congr_map he.1, P.ι.congr_map he.2⟩)

private theorem uniqueLift_of_leftFactor {A B M X Y : J}
    {i : A ⟶ B} {l : A ⟶ M} {r : M ⟶ B} {s : B ⟶ M} {p : X ⟶ Y}
    (fac : l ≫ r = i) (left : i ≫ s = l) (section_eq : s ≫ r = 𝟙 B)
    (lift : HasUniqueLiftingProperty l p) : HasUniqueLiftingProperty i p := by
  apply hasUniqueLiftingProperty_iff.mpr
  intro f g sq
  have factorSq : CommSq f l p (r ≫ g) := ⟨by rw [← Category.assoc, fac, sq.w]⟩
  obtain ⟨d, hd, unique⟩ := hasUniqueLiftingProperty_iff.mp lift factorSq
  refine ⟨s ≫ d, ⟨by rw [← Category.assoc, left, hd.1], ?_⟩, ?_⟩
  · rw [Category.assoc, hd.2, ← Category.assoc, section_eq, Category.id_comp]
  · intro e he
    have he' : r ≫ e = d := unique _
      ⟨by rw [← Category.assoc, fac, he.1], by rw [Category.assoc, he.2]⟩
    rw [← he', ← Category.assoc, section_eq, Category.id_comp]

private theorem uniqueLift_of_rightFactor {A B M X Y : J}
    {i : A ⟶ B} {l : X ⟶ M} {r : M ⟶ Y} {s : M ⟶ X} {p : X ⟶ Y}
    (fac : l ≫ r = p) (right : s ≫ p = r) (retraction_eq : l ≫ s = 𝟙 X)
    (lift : HasUniqueLiftingProperty i r) : HasUniqueLiftingProperty i p := by
  apply hasUniqueLiftingProperty_iff.mpr
  intro f g sq
  have factorSq : CommSq (f ≫ l) i r g := ⟨by rw [Category.assoc, fac, sq.w]⟩
  obtain ⟨d, hd, unique⟩ := hasUniqueLiftingProperty_iff.mp lift factorSq
  refine ⟨d ≫ s, ⟨?_, by rw [Category.assoc, right, hd.2]⟩, ?_⟩
  · rw [← Category.assoc, hd.1, Category.assoc, retraction_eq, Category.comp_id]
  · intro e he
    have he' : e ≫ l = d := unique _
      ⟨by rw [← Category.assoc, he.1], by rw [Category.assoc, fac, he.2]⟩
    rw [← he', Category.assoc, retraction_eq, Category.comp_id]

namespace ReedyCategory

variable (R : ReedyCategory J) (P : ObjectProperty J)
variable (lower : ∀ ⦃X Y : J⦄, reedyStep R.left R.right X Y → P Y → P X)

include lower in
/-- Every distinguished factorization into an object of a lower full subcategory has its
original middle object in that subcategory. -/
theorem factorizationMiddle_mem {X Y : J} {f : X ⟶ Y}
    (d : R.left.MapFactorizationData R.right f) (hY : P Y) : P d.Z := by
  by_cases h : d.Z = Y
  · simpa only [h] using hY
  · exact lower (reedyStep_iff.mpr ⟨h, Or.inl ⟨d.p, d.hp⟩⟩) hY

/-- The original factorization, regarded as a factorization in the lower full subcategory.
Its middle object and both factor maps have their original images under the inclusion. -/
@[expose, simps! Z_obj i_hom p_hom]
def restrictFactorizationData {X Y : P.FullSubcategory} {f : X ⟶ Y}
    (d : R.left.MapFactorizationData R.right f.hom) :
    (R.left.inverseImage P.ι).MapFactorizationData (R.right.inverseImage P.ι) f where
  Z := ⟨d.Z, R.factorizationMiddle_mem P lower d Y.property⟩
  i := ObjectProperty.homMk d.i
  p := ObjectProperty.homMk d.p
  fac := P.ι.map_injective d.fac
  hi := d.hi
  hp := d.hp

include lower in
/-- The original left and right classes of a Reedy category restrict to an orthogonal
factorization system on every full subcategory closed under strict Reedy steps. -/
theorem orthogonalFactorizationSystem_fullSubcategory :
    IsOrthogonalFactorizationSystem (R.left.inverseImage P.ι) (R.right.inverseImage P.ι) where
  hasFactorization := ⟨fun f ↦ by
    obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData f.hom
    exact ⟨R.restrictFactorizationData P lower d⟩⟩
  left_iff {A B} i := by
    refine ⟨fun hi _ _ p hp ↦ uniqueLiftFromFullSubcategory i p
      ((R.factorizationSystem.left_iff i.hom).mp hi p.hom hp), ?_⟩
    intro lifts
    obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData i.hom
    let localData := R.restrictFactorizationData P lower d
    have sq : CommSq localData.i i localData.p (𝟙 B) := ⟨by rw [Category.comp_id, localData.fac]⟩
    obtain ⟨s, hs, _⟩ := hasUniqueLiftingProperty_iff.mp (lifts localData.p localData.hp) sq
    apply (R.factorizationSystem.left_iff i.hom).mpr
    intro X Y p hp
    exact uniqueLift_of_leftFactor d.fac (P.ι.congr_map hs.1) (P.ι.congr_map hs.2)
      ((R.factorizationSystem.left_iff d.i).mp d.hi p hp)
  right_iff {X Y} p := by
    refine ⟨fun hp _ _ i hi ↦ uniqueLiftFromFullSubcategory i p
      ((R.factorizationSystem.right_iff p.hom).mp hp i.hom hi), ?_⟩
    intro lifts
    obtain ⟨d⟩ := R.factorizationSystem.hasFactorization.nonempty_mapFactorizationData p.hom
    let localData := R.restrictFactorizationData P lower d
    have sq : CommSq (𝟙 X) localData.i p localData.p := ⟨by rw [Category.id_comp, localData.fac]⟩
    obtain ⟨s, hs, _⟩ := hasUniqueLiftingProperty_iff.mp (lifts localData.i localData.hi) sq
    apply (R.factorizationSystem.right_iff p.hom).mpr
    intro A B i hi
    exact uniqueLift_of_rightFactor d.fac (P.ι.congr_map hs.2) (P.ι.congr_map hs.1)
      ((R.factorizationSystem.right_iff d.p).mp d.hp i hi)

/-- A sublevel cut of a stage function increasing on strict Reedy steps inherits the original
factorization classes, in particular at every stage of a good filtration. -/
theorem orthogonalFactorizationSystem_sublevel {α : Type w} [Preorder α]
    (stage : J → α) (increases : ∀ ⦃X Y : J⦄, reedyStep R.left R.right X Y → stage X < stage Y)
    (β : α) :
    let Q : ObjectProperty J := fun X ↦ stage X ≤ β
    IsOrthogonalFactorizationSystem (R.left.inverseImage Q.ι) (R.right.inverseImage Q.ι) :=
  R.orthogonalFactorizationSystem_fullSubcategory _ (fun {_ _} h hY ↦ (increases h).le.trans hY)

end ReedyCategory

end HigherToposTheory
