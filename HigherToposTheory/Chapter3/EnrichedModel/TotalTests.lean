module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Types.Filtered

@[expose] public section

/-!
# Total sets of tests with variable endpoints

Adapted from Book PR #925 at 2fa40f528e26efbab08d5cd132950b6fff91c231,
`HigherToposTheory/Chapter2/JoyalBergnerSmallGeneration.lean` (TotalTests).
The statements are independent of the base of enrichment.
-/

open CategoryTheory Limits ConcreteCategory

universe u v w

namespace HigherToposTheory.EnrichedModel

noncomputable section

section TotalTests

variable {C : Type v} [Category.{w} C] {B : C ⥤ Type u}

abbrev TestPair (T : B.Elements ⥤ Type u) (X : C) :=
  Σ b : B.obj X, T.obj (B.elementsMk X b)

abbrev elementMap {X Y : C} (f : X ⟶ Y) (b : B.obj X) :
    B.elementsMk X b ⟶ B.elementsMk Y (B.map f b) :=
  Functor.Elements.homMk f rfl

theorem pack_map (T : B.Elements ⥤ Type u) {X Y : C}
    (f : X ⟶ Y) {a : B.obj X} {b : B.obj Y} (e : B.map f a = b)
    (z : T.obj (B.elementsMk X a)) :
    (⟨B.map f a, T.map (elementMap f a) z⟩ : TestPair T Y) =
      ⟨b, T.map (Functor.Elements.homMk f e : B.elementsMk X a ⟶ B.elementsMk Y b) z⟩ := by
  subst b
  rfl

/-- The total set of a type-valued test with a variable base point. -/
def total (T : B.Elements ⥤ Type u) : C ⥤ Type u where
  obj X := TestPair T X
  map f := ↾fun p ↦ ⟨B.map f p.1, T.map (elementMap f p.1) p.2⟩
  map_id X := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b, z⟩
    have e : B.map (𝟙 X) b = b := by simp
    exact (pack_map T (𝟙 X) e z).trans
      (congrArg (Sigma.mk b) (by
        change T.map (𝟙 (B.elementsMk X b)) z = z
        simp))
  map_comp {X Y Z} f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b, z⟩
    have e : B.map (f ≫ g) b = B.map g (B.map f b) := by simp
    exact (pack_map T (f ≫ g) e z).trans
      (congrArg (Sigma.mk (B.map g (B.map f b)))
        (congr_hom (T.map_comp (elementMap f b) (elementMap g (B.map f b))) z))

def totalMap {T S : B.Elements ⥤ Type u} (η : T ⟶ S) : total T ⟶ total S where
  app X := ↾fun p ↦ ⟨p.1, η.app _ p.2⟩
  naturality X Y f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b, z⟩
    exact congrArg (fun t ↦ (⟨B.map f b, t⟩ : TestPair S Y))
      (congr_hom (η.naturality (elementMap f b)) z)

theorem totalMap_surjective_iff {T S : B.Elements ⥤ Type u} (η : T ⟶ S) (X : C) :
    Function.Surjective ((totalMap η).app X) ↔
      ∀ b : B.obj X, Function.Surjective (η.app (B.elementsMk X b)) := by
  constructor
  · intro h b y
    obtain ⟨⟨a, x⟩, e⟩ := h ⟨b, y⟩
    change Sigma.mk a (η.app (B.elementsMk X a) x) = (⟨b, y⟩ : TestPair S X) at e
    obtain rfl := congrArg Sigma.fst e
    exact ⟨x, eq_of_heq (Sigma.mk.inj_iff.mp e).2⟩
  · intro h ⟨b, y⟩
    obtain ⟨x, rfl⟩ := h b y
    exact ⟨⟨b, x⟩, rfl⟩

variable {J : Type u} [SmallCategory J] {D : J ⥤ C} (c : Cocone D)
  {i : J} (b : B.obj (D.obj i))

abbrev carried (j : Under i) := B.map (D.map j.hom) b

def pointedTail : Under i ⥤ B.Elements where
  obj j := B.elementsMk (D.obj j.right) (carried b j)
  map {j k} f := Functor.Elements.homMk (D.map f.right) (by
    change B.map (D.map f.right) (B.map (D.map j.hom) b) = B.map (D.map k.hom) b
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, Under.w])
  map_id _ := Functor.Elements.hom_ext (D.map_id _)
  map_comp _ _ := Functor.Elements.hom_ext (D.map_comp _ _)

def pointedTailCocone : Cocone (pointedTail (D := D) b) where
  pt := B.elementsMk c.pt (B.map (c.ι.app i) b)
  ι.app j := Functor.Elements.homMk (c.ι.app j.right) (by
    change B.map (c.ι.app j.right) (B.map (D.map j.hom) b) = B.map (c.ι.app i) b
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, c.w])
  ι.naturality j k f := Functor.Elements.hom_ext (by
    change D.map f.right ≫ c.ι.app k.right = c.ι.app j.right ≫ 𝟙 _
    rw [Category.comp_id, c.w])

theorem total_image (T : B.Elements ⥤ Type u) (j : Under i)
    (z : T.obj ((pointedTail b).obj j)) :
    (total T).map (c.ι.app j.right) ⟨carried b j, z⟩ =
      ⟨B.map (c.ι.app i) b, T.map ((pointedTailCocone c b).ι.app j) z⟩ := by
  exact pack_map T (c.ι.app j.right) ((pointedTailCocone c b).ι.app j).map_val z

theorem total_image_along (T : B.Elements ⥤ Type u) {j k : Under i}
    (f : j ⟶ k) (z : T.obj ((pointedTail b).obj j)) :
    (total T).map (D.map f.right) ⟨carried b j, z⟩ =
      ⟨carried b k, T.map ((pointedTail b).map f) z⟩ :=
  pack_map T (D.map f.right) ((pointedTail b).map f).map_val z

set_option backward.isDefEq.respectTransparency false in
def isColimit_total [IsFiltered J] (T : B.Elements ⥤ Type u)
    (hB : IsColimit (B.mapCocone c))
    (hT : ∀ (i : J) (b : B.obj (D.obj i)), IsColimit (T.mapCocone (pointedTailCocone c b))) :
    IsColimit ((total T).mapCocone c) := by
  apply Types.FilteredColimit.isColimitOf'
  · rintro ⟨b', y⟩
    obtain ⟨i, b, rfl⟩ := Types.jointly_surjective_of_isColimit hB b'
    obtain ⟨j, z, rfl⟩ := Types.jointly_surjective_of_isColimit (hT i b) y
    exact ⟨j.right, ⟨carried b j, z⟩, (total_image c b T j z).symm⟩
  · have samePoint (i : J) (b : B.obj (D.obj i))
        (x y : T.obj (B.elementsMk (D.obj i) b))
        (h : (total T).map (c.ι.app i) ⟨b, x⟩ = (total T).map (c.ι.app i) ⟨b, y⟩) :
        ∃ (k : J) (f : i ⟶ k),
          (total T).map (D.map f) ⟨b, x⟩ = (total T).map (D.map f) ⟨b, y⟩ := by
      let j := Under.mk (𝟙 i)
      let m : B.elementsMk (D.obj i) b ⟶ (pointedTail b).obj j :=
        Functor.Elements.homMk (𝟙 (D.obj i)) (by
          change B.map (𝟙 _) b = B.map (D.map (𝟙 i)) b
          rw [D.map_id])
      have hm (z : T.obj (B.elementsMk (D.obj i) b)) :
          (⟨b, z⟩ : TestPair T (D.obj i)) = ⟨carried b j, T.map m z⟩ := by
        exact (congr_hom ((total T).map_id (D.obj i)) ⟨b, z⟩).symm.trans
          (pack_map T _ m.map_val z)
      rw [hm x, hm y] at h
      have h' := (total_image c b T j (T.map m x)).symm.trans
        (h.trans (total_image c b T j (T.map m y)))
      obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' (hT i b) _ _).1
        (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
      refine ⟨k.right, f.right, ?_⟩
      rw [hm x, hm y]
      exact (total_image_along b T f (T.map m x)).trans
        ((congrArg (Sigma.mk (carried b k)) hf).trans
          (total_image_along b T f (T.map m y)).symm)
    rintro i ⟨a, x⟩ ⟨b, y⟩ h
    obtain ⟨k, f, e⟩ := (Types.FilteredColimit.isColimit_eq_iff' hB a b).1 (congrArg Sigma.fst h)
    have hk (p : TestPair T (D.obj i)) :
        (total T).map (c.ι.app k) ((total T).map (D.map f) p) =
        (total T).map (c.ι.app i) p :=
      congr_hom (((total T).map_comp _ _).symm.trans (congrArg (total T).map (c.w f))) p
    have h' : (total T).map (c.ι.app k) ((total T).map (D.map f) ⟨a, x⟩) =
        (total T).map (c.ι.app k) ((total T).map (D.map f) ⟨b, y⟩) :=
      (hk _).trans (h.trans (hk _).symm)
    let z := T.map (Functor.Elements.homMk (D.map f) e :
      B.elementsMk (D.obj i) a ⟶ B.elementsMk (D.obj k) (B.map (D.map f) b)) x
    have hz : (total T).map (D.map f) ⟨a, x⟩ = ⟨B.map (D.map f) b, z⟩ :=
      pack_map T _ e x
    rw [hz] at h'
    obtain ⟨l, g, hg⟩ := samePoint k _ z (T.map (elementMap (D.map f) b) y) h'
    refine ⟨l, f ≫ g, ?_⟩
    change (total T).map (D.map (f ≫ g)) ⟨a, x⟩ =
      (total T).map (D.map (f ≫ g)) ⟨b, y⟩
    rw [D.map_comp, (total T).map_comp]
    change (total T).map (D.map g) ((total T).map (D.map f) ⟨a, x⟩) =
      (total T).map (D.map g) ((total T).map (D.map f) ⟨b, y⟩)
    rw [hz]
    exact hg

end TotalTests

end

end HigherToposTheory.EnrichedModel
