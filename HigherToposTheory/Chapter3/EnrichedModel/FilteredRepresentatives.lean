module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Types.Filtered

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HigherToposTheory.EnrichedModel.FilteredRepresentatives

universe w
variable {J : Type w} [SmallCategory J] [IsFiltered J]
  (F : J ⥤ Type w)

omit [IsFiltered J] in
theorem leg_map {i j : J} (f : i ⟶ j) (a : F.obj i) :
    colimit.ι F j (F.map f a) = colimit.ι F i a :=
  ConcreteCategory.congr_hom (colimit.w F f) a

private theorem eventually_equal_finset {I : Type w} {j : J} (a b : I → F.obj j)
    (s : Finset I) (h : ∀ t ∈ s, colimit.ι F j (a t) = colimit.ι F j (b t)) :
    ∃ (k : J) (f : j ⟶ k), ∀ t ∈ s, F.map f (a t) = F.map f (b t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨j, 𝟙 j, by simp⟩
  | @insert t s ht ih =>
    obtain ⟨k, f, hf⟩ := ih (fun l hl ↦ h l (Finset.mem_insert_of_mem hl))
    have e : colimit.ι F k (F.map f (a t)) = colimit.ι F k (F.map f (b t)) := by
      rw [leg_map, leg_map]
      exact h t (Finset.mem_insert_self _ _)
    obtain ⟨m, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      (colimit.isColimit F) _ _).mp e
    refine ⟨m, f ≫ g, fun l hl ↦ ?_⟩
    simp only [Functor.map_comp, ConcreteCategory.comp_apply]
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact hg
    · rw [hf l hl]

/-- Finite tuples that agree in the object colimit agree at a common stage. -/
theorem joint_refinement {I : Type w} [Finite I] {i j : J} (a : I → F.obj i) (b : I → F.obj j)
    (h : ∀ t, colimit.ι F i (a t) = colimit.ι F j (b t)) :
    ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k), ∀ t, F.map f (a t) = F.map g (b t) := by
  classical
  let := Fintype.ofFinite I
  let f := IsFiltered.leftToMax i j
  let g := IsFiltered.rightToMax i j
  obtain ⟨k, r, hr⟩ := eventually_equal_finset F (fun t ↦ F.map f (a t))
    (fun t ↦ F.map g (b t)) Finset.univ (fun t _ ↦ by rw [leg_map, leg_map, h])
  exact ⟨k, f ≫ r, g ≫ r, fun t ↦ by
    simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using hr t (Finset.mem_univ _)⟩

/-- All coordinates of a finite tuple in the colimit lift simultaneously. -/
theorem exists_tuple {I : Type w} [Finite I] (x : I → colimit F) :
    ∃ (j : J) (a : I → F.obj j), ∀ t, colimit.ι F j (a t) = x t := by
  classical
  let := Fintype.ofFinite I
  have h (t : I) : ∃ (i : J) (a : F.obj i), colimit.ι F i a = x t :=
    Types.jointly_surjective_of_isColimit (colimit.isColimit F) (x t)
  choose i a ha using h
  obtain ⟨j, hj⟩ := IsFiltered.sup_objs_exists (Finset.univ.image i)
  let f (t : I) : i t ⟶ j := (hj (Finset.mem_image_of_mem i (Finset.mem_univ t))).some
  exact ⟨j, fun t ↦ F.map (f t) (a t), fun t ↦ (leg_map F (f t) (a t)).trans (ha t)⟩

variable {I : Type w}

/-- The fiber of the stagewise tuple functor over a fixed colimit tuple. -/
def tupleFiber (x : I → colimit F) : J ⥤ Type w where
  obj j := { a : I → F.obj j // ∀ t, colimit.ι F j (a t) = x t }
  map f := ↾fun a ↦ ⟨fun t ↦ F.map f (a.val t), fun t ↦ (leg_map F f _).trans (a.property t)⟩
  map_id j := by
    ext a t
    simp
  map_comp f g := by
    ext a t
    simp

abbrev Index (x : I → colimit F) := (tupleFiber F x).Elements

variable {F} {x : I → colimit F}

/-- A representative tuple at a specified stage, with its equality to the colimit tuple. -/
def rep (j : J) (a : I → F.obj j) (ha : ∀ t, colimit.ι F j (a t) = x t) : Index F x :=
  Functor.elementsMk _ j ⟨a, ha⟩

def homMk {a b : Index F x} (f : a.obj ⟶ b.obj)
    (hf : ∀ t, F.map f (a.val.val t) = b.val.val t) : a ⟶ b :=
  Functor.Elements.homMk f (Subtype.ext (funext hf))

instance [Finite I] : IsFiltered (Index F x) where
  nonempty := by
    obtain ⟨j, a, ha⟩ := exists_tuple F x
    exact ⟨rep j a ha⟩
  cocone_objs a b := by
    obtain ⟨k, f, g, h⟩ := joint_refinement F a.val.val b.val.val
      (fun t ↦ (a.val.property t).trans (b.val.property t).symm)
    let c := rep k (fun t ↦ F.map f (a.val.val t))
      (fun t ↦ (leg_map F f _).trans (a.val.property t))
    exact ⟨c, homMk f (fun _ ↦ rfl), homMk g (fun t ↦ (h t).symm), trivial⟩
  cocone_maps {a b} f g := by
    obtain ⟨k, r, hr⟩ := IsFilteredOrEmpty.cocone_maps f.hom g.hom
    let c := rep k (fun t ↦ F.map r (b.val.val t))
      (fun t ↦ (leg_map F r _).trans (b.val.property t))
    exact ⟨c, homMk r (fun _ ↦ rfl), Functor.Elements.hom_ext hr⟩

/-- Propagating one representative along all outgoing arrows is cofinal among
all representatives of a finite tuple. No object map is required to be injective. -/
def tail (a : Index F x) : Under a.obj ⥤ Index F x where
  obj f := rep f.right (fun t ↦ F.map f.hom (a.val.val t))
    (fun t ↦ (leg_map F f.hom _).trans (a.val.property t))
  map f := homMk f.right (fun t ↦ by
    change F.map f.right (F.map _ (a.val.val t)) = F.map _ (a.val.val t)
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, Under.w])
  map_id _ := Functor.Elements.hom_ext rfl
  map_comp _ _ := Functor.Elements.hom_ext rfl

theorem tail_final [Finite I] (a : Index F x) : (tail a).Final := by
  apply Functor.final_of_exists_of_isFiltered
  · intro b
    obtain ⟨k, f, g, h⟩ := joint_refinement F a.val.val b.val.val
      (fun t ↦ (a.val.property t).trans (b.val.property t).symm)
    exact ⟨Under.mk f, ⟨homMk g (fun t ↦ (h t).symm)⟩⟩
  · intro b c f g
    obtain ⟨k, r, hr⟩ := IsFilteredOrEmpty.cocone_maps f.hom g.hom
    exact ⟨Under.mk (c.hom ≫ r), Under.homMk r rfl, Functor.Elements.hom_ext hr⟩

variable {K : Type w}

/-- Forget any selection of coordinates. The induced functor is final for finite tuples. -/
def restrict (r : K → I) : Index F x ⥤ Index F (x ∘ r) where
  obj a := rep a.obj (a.val.val ∘ r) (fun t ↦ a.val.property (r t))
  map f := homMk f.hom (fun t ↦ congrArg (fun a : (tupleFiber F x).obj _ ↦ a.val (r t)) f.map_val)
  map_id _ := Functor.Elements.hom_ext rfl
  map_comp _ _ := Functor.Elements.hom_ext rfl

instance [Finite I] [Finite K] (r : K → I) : (restrict (F := F) (x := x) r).Final := by
  let a : Index F x := IsFiltered.nonempty.some
  have : (tail a).Final := tail_final a
  have h : tail a ⋙ restrict r = tail ((restrict r).obj a) := rfl
  have : (tail a ⋙ restrict r).Final := by
    rw [h]
    exact tail_final ((restrict r).obj a)
  exact Functor.final_of_final_comp (tail a) (restrict r)

end HigherToposTheory.EnrichedModel.FilteredRepresentatives
