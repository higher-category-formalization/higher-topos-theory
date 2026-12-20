module

import HigherToposTheory.Chapter1.ReedyLowerSubcategory
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

/-! A cut retains the two nonidentity factors of the diagonal in a four-object square. -/

namespace HigherToposTheory.Examples.ReedyLowerSubcategory

open CategoryTheory

@[ext] private structure Grid where
  horizontal : Fin 2
  vertical : Fin 2

private def Grid.coordinates (X : Grid) : Fin 2 × Fin 2 := (X.1, X.2)

local instance : PartialOrder Grid :=
  PartialOrder.lift Grid.coordinates
    (fun _ _ h ↦ Grid.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

local instance : DecidableRel (α := Grid) (· ≤ ·) :=
  fun X Y ↦ inferInstanceAs (Decidable (X.coordinates ≤ Y.coordinates))

private def leftMaps : MorphismProperty Grid := fun X Y _ ↦ X.2 = Y.2
private def rightMaps : MorphismProperty Grid := fun X Y _ ↦ X.1 = Y.1

private def gridFactor {X Y : Grid} (f : X ⟶ Y) :
    leftMaps.MapFactorizationData rightMaps f where
  Z := ⟨Y.1, X.2⟩
  i := homOfLE ⟨(leOfHom f).1, le_rfl⟩
  p := homOfLE ⟨le_rfl, (leOfHom f).2⟩
  fac := Subsingleton.elim _ _
  hi := rfl
  hp := rfl

private theorem gridLift {A B X Y : Grid} {i : A ⟶ B} {p : X ⟶ Y}
    (hi : leftMaps i) (hp : rightMaps p) : HasUniqueLiftingProperty i p := by
  apply hasUniqueLiftingProperty_iff.mpr
  intro f g _
  change A.2 = B.2 at hi
  change X.1 = Y.1 at hp
  have first : B.1 ≤ X.1 := hp.symm ▸ (leOfHom g).1
  have second : B.2 ≤ X.2 := hi ▸ (leOfHom f).2
  exact ⟨homOfLE ⟨first, second⟩, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun _ _ ↦ Subsingleton.elim _ _⟩

private theorem gridFactorization : IsOrthogonalFactorizationSystem leftMaps rightMaps where
  hasFactorization := ⟨fun f ↦ ⟨gridFactor f⟩⟩
  left_iff i := by
    refine ⟨fun hi _ _ p hp ↦ gridLift hi hp, ?_⟩
    intro lifts
    let d := gridFactor i
    have sq : CommSq d.i i d.p (𝟙 _) := ⟨by rw [Category.comp_id, d.fac]⟩
    obtain ⟨s, _, _⟩ := hasUniqueLiftingProperty_iff.mp (lifts d.p d.hp) sq
    exact le_antisymm (leOfHom i).2 (leOfHom s).2
  right_iff p := by
    refine ⟨fun hp _ _ i hi ↦ gridLift hi hp, ?_⟩
    intro lifts
    let d := gridFactor p
    have sq : CommSq (𝟙 _) d.i p d.p := ⟨by rw [Category.id_comp, d.fac]⟩
    obtain ⟨s, _, _⟩ := hasUniqueLiftingProperty_iff.mp (lifts d.i d.hi) sq
    exact le_antisymm (leOfHom p).1 (leOfHom s).1

private def stage (X : Grid) : ℕ := 2 * X.2.val + (1 - X.1.val)

private theorem stage_increases {X Y : Grid} (h : reedyStep leftMaps rightMaps X Y) :
    stage X < stage Y := by
  obtain ⟨hne, ⟨f, hf⟩ | ⟨g, hg⟩⟩ := reedyStep_iff.mp h
  · change X.1 = Y.1 at hf
    have hlt : X.2 < Y.2 :=
      lt_of_le_of_ne (leOfHom f).2 (fun hEq ↦ hne (Grid.ext hf hEq))
    have coordinates : X.2.val < Y.2.val := hlt
    unfold stage
    rw [hf]
    omega
  · change Y.2 = X.2 at hg
    have hlt : Y.1 < X.1 :=
      lt_of_le_of_ne (leOfHom g).1 (fun hEq ↦ hne (Grid.ext hEq.symm hg.symm))
    have coordinates : Y.1.val < X.1.val := hlt
    have hx : X.1.val < 2 := X.1.isLt
    unfold stage
    rw [hg]
    omega

private def grid : ReedyCategory Grid where
  left := leftMaps
  right := rightMaps
  factorizationSystem := gridFactorization
  iso_eqToHom f := ⟨le_antisymm (leOfHom f) (leOfHom (inv f)), Subsingleton.elim _ _⟩
  wellFounded_step := Subrelation.wf (fun h ↦ stage_increases h) (measure stage).wf

private def cut : ObjectProperty Grid := fun X ↦ stage X ≤ 2

private theorem cut_lower : ∀ ⦃X Y : Grid⦄,
    reedyStep grid.left grid.right X Y → cut Y → cut X :=
  fun {_ _} step bound ↦ (stage_increases step).le.trans bound

private def first : cut.FullSubcategory := ⟨⟨0, 0⟩, by change stage ⟨0, 0⟩ ≤ 2; decide⟩
private def last : cut.FullSubcategory := ⟨⟨1, 1⟩, by change stage ⟨1, 1⟩ ≤ 2; decide⟩
private def horizontal : (⟨0, 0⟩ : Grid) ⟶ ⟨1, 0⟩ := homOfLE (by decide)
private def vertical : (⟨1, 0⟩ : Grid) ⟶ ⟨1, 1⟩ := homOfLE (by decide)
private def diagonal : first ⟶ last := ObjectProperty.homMk (horizontal ≫ vertical)

private def restricted :=
  grid.restrictFactorizationData cut cut_lower (gridFactor diagonal.hom)

/-- The cut excludes the other corner and retains both original factors at the included corner. -/
example : ¬ cut ⟨0, 1⟩ ∧ restricted.Z.obj = ⟨1, 0⟩ ∧
    restricted.i.hom = horizontal ∧ restricted.p.hom = vertical ∧
    restricted.i ≫ restricted.p = diagonal :=
  ⟨by change ¬ stage ⟨0, 1⟩ ≤ 2; decide, rfl, Subsingleton.elim _ _, Subsingleton.elim _ _, restricted.fac⟩

/-- The two nonidentity factors retain their distinguished classes in the cut. -/
example : (grid.left.inverseImage cut.ι) restricted.i ∧
    ¬ (grid.right.inverseImage cut.ι) restricted.i ∧
    (grid.right.inverseImage cut.ι) restricted.p ∧
    ¬ (grid.left.inverseImage cut.ι) restricted.p :=
  ⟨restricted.hi, by change (0 : Fin 2) ≠ 1; decide, restricted.hp,
    by change (0 : Fin 2) ≠ 1; decide⟩

end HigherToposTheory.Examples.ReedyLowerSubcategory
