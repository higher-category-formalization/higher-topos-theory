module

public import HigherToposTheory.Chapter1.ReedyModelStructure
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Finite shift chains as a Reedy category

A chain of height `n` is the set `{0, …, n}` with the endomorphism that takes
`k` to `k - 1`. A map commuting with the shift is specified by the image
of the top label, bounded by both heights. This map factors through the chain of its
image height, first by a quotient and then by an inclusion.
-/

public section

open CategoryTheory

namespace HigherToposTheory

/-- Chains of height at most `n`, with the shift toward zero. -/
@[ext] structure FiniteShiftChain (n : ℕ) where
  height : Fin (n + 1)

namespace FiniteShiftChain

variable {n : ℕ}

/-- A map of shift chains is determined by the height of its image. -/
@[ext] structure Hom (x y : FiniteShiftChain n) where
  value : ℕ
  le_source : value ≤ x.height.val
  le_target : value ≤ y.height.val

instance : SmallCategory (FiniteShiftChain n) where
  Hom := Hom
  id x := ⟨x.height.val, le_rfl, le_rfl⟩
  comp {x y z} f g := by
    have hf := f.le_source
    have hf' := f.le_target
    have hg := g.le_source
    have hg' := g.le_target
    exact ⟨f.value + g.value - y.height.val, by omega, by omega⟩
  id_comp {x _} f := Hom.ext (Nat.add_sub_cancel_left x.height.val f.value)
  comp_id {_ y} f := Hom.ext (Nat.add_sub_cancel f.value y.height.val)
  assoc {x y z w} f g h := by
    apply Hom.ext
    change f.value + g.value - y.height.val + h.value - z.height.val =
      f.value + (g.value + h.value - z.height.val) - y.height.val
    have hf := f.le_target
    have hh := h.le_source
    omega

/-- The largest shift chain in the category. -/
@[expose] def top (n : ℕ) : FiniteShiftChain n := ⟨Fin.last n⟩

/-- The canonical inclusion of the endomorphism monoid of the top chain. -/
abbrev topInclusion (n : ℕ) :
    (ObjectProperty.ofObj (fun _ : Unit ↦ top n)).FullSubcategory ⥤ FiniteShiftChain n :=
  (ObjectProperty.ofObj (fun _ : Unit ↦ top n)).ι

variable {x y z : FiniteShiftChain n}

@[simp] theorem id_value (x : FiniteShiftChain n) : (𝟙 x : x ⟶ x).value = x.height.val := rfl

@[simp] theorem comp_value (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).value = f.value + g.value - y.height.val := rfl

/-- A shift-chain map sends each label to the corresponding label at or below
its image height, truncating at zero. -/
@[expose] def pointMap (f : x ⟶ y) (k : Fin (x.height.val + 1)) : Fin (y.height.val + 1) :=
  ⟨f.value + k.val - x.height.val, by
    have hf := f.le_target
    have hk := k.isLt
    omega⟩

/-- The ordinary functor of labels in a shift chain. -/
@[expose] def points (n : ℕ) : FiniteShiftChain n ⥤ Type where
  obj x := Fin (x.height.val + 1)
  map f := TypeCat.ofHom (pointMap f)
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro k
    exact Fin.ext (Nat.add_sub_cancel_left _ _)
  map_comp {x y z} f g := by
    apply ConcreteCategory.hom_ext
    intro k
    apply Fin.ext
    change f.value + g.value - y.height.val + k.val - x.height.val =
      g.value + (f.value + k.val - x.height.val) - y.height.val
    have hg := g.le_source
    have hk := k.isLt
    omega

private theorem height_ext (h : x.height.val = y.height.val) : x = y :=
  FiniteShiftChain.ext (Fin.ext h)

private def leftMaps : MorphismProperty (FiniteShiftChain n) := fun _ y f ↦ f.value = y.height.val
private def rightMaps : MorphismProperty (FiniteShiftChain n) := fun x _ f ↦ f.value = x.height.val

private def factor (f : x ⟶ y) : leftMaps.MapFactorizationData rightMaps f where
  Z := ⟨⟨f.value, f.le_source.trans_lt x.height.isLt⟩⟩
  i := ⟨f.value, f.le_source, le_rfl⟩
  p := ⟨f.value, le_rfl, f.le_target⟩
  fac := Hom.ext (Nat.add_sub_cancel _ _)
  hi := rfl
  hp := rfl

private theorem uniqueLift {a b x y : FiniteShiftChain n} {i : a ⟶ b} {p : x ⟶ y}
    (hi : leftMaps i) (hp : rightMaps p) : HasUniqueLiftingProperty i p := by
  refine hasUniqueLiftingProperty_iff.mpr fun {f g} sq ↦ ?_
  change i.value = b.height.val at hi
  change p.value = x.height.val at hp
  have h : f.value = g.value := by
    simpa only [comp_value, hi, hp, Nat.add_sub_cancel, Nat.add_sub_cancel_left] using
      congrArg Hom.value sq.w
  let l : b ⟶ x := ⟨f.value, h ▸ g.le_source, f.le_target⟩
  refine ⟨l, ⟨Hom.ext ?_, Hom.ext ?_⟩, fun m hm ↦ Hom.ext ?_⟩
  · simp only [comp_value, hi, Nat.add_sub_cancel_left, l]
  · simpa only [comp_value, hp, Nat.add_sub_cancel, l] using h
  · simpa only [comp_value, hi, Nat.add_sub_cancel_left, l] using congrArg Hom.value hm.1

private theorem shiftFactorizationSystem : IsOrthogonalFactorizationSystem
    (leftMaps (n := n)) rightMaps where
  hasFactorization := ⟨fun f ↦ ⟨factor f⟩⟩
  left_iff f := by
    refine ⟨fun hi {_ _} _ hp ↦ uniqueLift hi hp, fun h ↦ ?_⟩
    let d := factor f
    let sq : CommSq d.i f d.p (𝟙 _) := ⟨by rw [d.fac, Category.comp_id]⟩
    obtain ⟨l, hl, _⟩ := hasUniqueLiftingProperty_iff.mp (h d.p d.hp) sq
    have w := congrArg Hom.value hl.2
    change l.value + f.value - f.value = _ at w
    rw [Nat.add_sub_cancel, id_value] at w
    change f.value = _
    exact le_antisymm f.le_target (w ▸ l.le_target)
  right_iff f := by
    refine ⟨fun hp {_ _} _ hi ↦ uniqueLift hi hp, fun h ↦ ?_⟩
    let d := factor f
    let sq : CommSq (𝟙 _) d.i f d.p := ⟨by rw [d.fac, Category.id_comp]⟩
    obtain ⟨l, hl, _⟩ := hasUniqueLiftingProperty_iff.mp (h d.i d.hi) sq
    have w := congrArg Hom.value hl.1
    change f.value + l.value - f.value = _ at w
    rw [Nat.add_sub_cancel_left, id_value] at w
    change f.value = _
    exact le_antisymm f.le_source (w ▸ l.le_source)

private theorem iso_eq_id (f : x ⟶ y) [IsIso f] :
    ∃ h : x = y, f = eqToHom h := by
  have hx := congrArg Hom.value (IsIso.hom_inv_id f)
  have hy := congrArg Hom.value (IsIso.inv_hom_id f)
  rw [comp_value, id_value] at hx hy
  have hf := f.le_source
  have hg := f.le_target
  have hi := (inv f).le_source
  have hj := (inv f).le_target
  have he : x.height.val = y.height.val := by omega
  obtain rfl := height_ext he
  exact ⟨rfl, Hom.ext (by rw [eqToHom_refl, id_value]; omega)⟩

/-- The quotient and inclusion maps of finite shift chains give a Reedy
structure graded by the height of the chain. -/
def reedy (n : ℕ) : ReedyCategory (FiniteShiftChain n) where
  left := leftMaps
  right := rightMaps
  factorizationSystem := shiftFactorizationSystem
  iso_eqToHom f := iso_eq_id f
  wellFounded_step := Subrelation.wf (r := InvImage (· < ·) (fun x : FiniteShiftChain n ↦ x.height.val))
    (fun {x y} h ↦ by
      rcases reedyStep_iff.mp h with ⟨hne, ⟨f, hR⟩ | ⟨f, hL⟩⟩
      · change f.value = x.height.val at hR
        change x.height.val < y.height.val
        exact lt_of_le_of_ne (hR ▸ f.le_target) (fun e ↦ hne (height_ext e))
      · change f.value = x.height.val at hL
        change x.height.val < y.height.val
        exact lt_of_le_of_ne (hL ▸ f.le_source) (fun e ↦ hne (height_ext e)))
    (InvImage.wf _ wellFounded_lt)

theorem reedy_hasTrivialEndomorphisms (n : ℕ) : (reedy n).HasTrivialEndomorphisms where
  left_eq_id _ h := Hom.ext h
  right_eq_id _ h := Hom.ext h

end FiniteShiftChain

end HigherToposTheory
