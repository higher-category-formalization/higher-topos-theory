module

public import HigherToposTheory.Chapter5.AllShapesCocompletion

/-! Direct image on lower sets for the fixed-universe all-shapes construction.
A class lies in the image precisely when it is below the image of some original
vertex belonging to the given lower set. -/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.AllShapes

variable {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]

/-- The downward closure of the image, computed on actual input vertices. -/
noncomputable def lowerImage (f : C ⟶ D) : LowerSet (ReachabilityPoset C) →o LowerSet (ReachabilityPoset D) where
  toFun U :=
    ⟨{z | ∃ x : C _⦋0⦌, reachabilityClass C x ∈ U ∧ z ≤ reachabilityClass D (f.app (op ⦋0⦌) x)},
      fun _ _ h ⟨x, hx, hz⟩ ↦ ⟨x, hx, h.trans hz⟩⟩
  monotone' := fun _ _ h _ ⟨x, hx, hz⟩ ↦ ⟨x, h hx, hz⟩

theorem mem_lowerImage (f : C ⟶ D) (U : LowerSet (ReachabilityPoset C)) (z : ReachabilityPoset D) :
    z ∈ lowerImage f U ↔ ∃ x : C _⦋0⦌, reachabilityClass C x ∈ U ∧
      z ≤ reachabilityClass D (f.app (op ⦋0⦌) x) := Iff.rfl

@[simp] theorem lowerImage_principal (f : C ⟶ D) (x : C _⦋0⦌) :
    lowerImage f (LowerSet.Iic (reachabilityClass C x)) =
      LowerSet.Iic (reachabilityClass D (f.app (op ⦋0⦌) x)) := by
  ext z
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨e⟩ := (reachabilityClass_le_iff C y x).1 hy
    exact hz.trans ((reachabilityClass_le_iff D _ _).2 ⟨e.map f⟩)
  · exact fun hz ↦ ⟨x, LowerSet.mem_Iic_iff.2 le_rfl, hz⟩

@[simp] theorem lowerImage_id (U : LowerSet (ReachabilityPoset C)) :
    lowerImage (𝟙 C) U = U := by
  ext z
  constructor
  · exact fun ⟨_, hx, hz⟩ ↦ U.lower hz hx
  · intro hz
    obtain ⟨x, rfl⟩ := reachabilityClass_surjective C z
    exact ⟨x, hz, le_rfl⟩

@[simp] theorem lowerImage_comp (f : C ⟶ D) (g : D ⟶ E) (U : LowerSet (ReachabilityPoset C)) :
    lowerImage (f ≫ g) U = lowerImage g (lowerImage f U) := by
  ext z
  constructor
  · exact fun ⟨x, hx, hz⟩ ↦ ⟨f.app (op ⦋0⦌) x, ⟨x, hx, le_rfl⟩, hz⟩
  · rintro ⟨y, ⟨x, hx, hy⟩, hz⟩
    obtain ⟨e⟩ := (reachabilityClass_le_iff D y _).1 hy
    exact ⟨x, hx, hz.trans ((reachabilityClass_le_iff E _ _).2 ⟨e.map g⟩)⟩

theorem lowerImage_sSup (f : C ⟶ D) (S : Set (LowerSet (ReachabilityPoset C))) :
    lowerImage f (sSup S) = sSup (lowerImage f '' S) := by
  ext z
  constructor
  · rintro ⟨x, hx, hz⟩
    obtain ⟨U, hU, hx⟩ := LowerSet.mem_sSup_iff.1 hx
    exact LowerSet.mem_sSup_iff.2 ⟨_, ⟨U, hU, rfl⟩, ⟨x, hx, hz⟩⟩
  · intro hz
    obtain ⟨_, ⟨U, hU, rfl⟩, x, hx, hzx⟩ := LowerSet.mem_sSup_iff.1 hz
    exact ⟨x, LowerSet.mem_sSup_iff.2 ⟨U, hU, hx⟩, hzx⟩

/-- The map between the specified completed models induced by a simplicial map. -/
noncomputable def lowerSetCompletionMap (f : C ⟶ D) : lowerSetCompletion C ⟶ lowerSetCompletion D :=
  nerveMap (lowerImage f).monotone.functor

theorem lowerSetCompletionMap_preserves (f : C ⟶ D) :
    PreservesColimitsIndexedBy (⊤ : ObjectProperty SSet.{u}) (lowerSetCompletionMap f) := by
  apply (preservesAllColimits_nerve_iff_map_sSup _).2
  change ∀ s, posetNerveOrderHom (nerveMap (lowerImage f).monotone.functor) (sSup s) = _
  rw [posetNerveOrderHom_nerveMap]
  exact lowerImage_sSup f

@[simp] theorem lowerSetCompletionMap_id (C : SSet.{u}) [C.Quasicategory] :
    lowerSetCompletionMap (𝟙 C) = 𝟙 (lowerSetCompletion C) :=
  nerve_poset_hom_ext fun x ↦ nerveEquiv.injective (lowerImage_id (nerveEquiv x))

theorem lowerSetCompletionMap_comp (f : C ⟶ D) (g : D ⟶ E) :
    lowerSetCompletionMap (f ≫ g) = lowerSetCompletionMap f ≫ lowerSetCompletionMap g :=
  nerve_poset_hom_ext fun x ↦ nerveEquiv.injective (lowerImage_comp f g (nerveEquiv x))

/-- The principal-lower-set unit is strictly natural on the original maps. -/
@[reassoc] theorem lowerSetUnit_naturality (f : C ⟶ D) :
    lowerSetUnit C ≫ lowerSetCompletionMap f = f ≫ lowerSetUnit D := by
  apply nerve_poset_hom_ext
  intro x
  apply nerveEquiv.injective
  change lowerImage f (nerveEquiv ((lowerSetUnit C).app (op ⦋0⦌) x)) =
    nerveEquiv ((lowerSetUnit D).app (op ⦋0⦌) (f.app (op ⦋0⦌) x))
  rw [lowerSetUnit_vertex, lowerSetUnit_vertex, lowerImage_principal]

end HigherToposTheory.AllShapes
