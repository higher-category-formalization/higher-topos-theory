module

import HigherToposTheory.Chapter7.SpectralQuotientSheafDescent
import Mathlib.Topology.Sheaves.SheafOfFunctions

/-!
# Overconvergent and non-overconvergent sheaves on two Sierpiński spaces

Witnesses for `HigherToposTheory.Chapter7.SpectralQuotientSheafDescent`.

The source is the disjoint union `Bool × Prop` of two Sierpiński spaces, and the map is the
projection `Prod.fst` onto the discrete space `Bool`. It is a continuous closed surjection of
a finite (hence spectral) space onto a Hausdorff space, and `(b, True)` generizes every
point of the fibre over `b`. So the general theorems apply to it.

For an open `W`, the sheaf `indicatorSheaf W` has a single section over each open contained
in `W` and none over other opens. Its stalk at `x` is a point if `x ∈ W` and empty
otherwise.

1. **Positive test with different fibres.** For `W = {false} × Prop`, the stalks are points
   over `false` and empty over `true`. The specialization maps are bijective, so the counit
   is an isomorphism and the sheaf is an inverse image from `Bool`.
2. **Negative test.** For the proper open `W = {(false, True)}` of the fibre over `false`,
   the stalk at the generic point `(false, True)` is a point but the stalk at the closed
   point `(false, False)` is empty. The specialization map between them is not surjective,
   the counit is not an isomorphism, and the sheaf is not an inverse image from `Bool`.
   Over `true` its specialization map is bijective, so the failure is local to one fibre.
-/

open CategoryTheory TopologicalSpace Topology
open HigherToposTheory.SpectralQuotientSheafDescent

namespace SpectralQuotientSheafDescentExamples

noncomputable section

/-! ### Sheaves represented by opens -/

/-- The sheaf with one section over each open contained in `W` and no section over the other
opens: the sheaf of sections of the inclusion of `W`. -/
abbrev indicatorSheaf {X : TopCat.{0}} (W : Set X) : X.Sheaf (Type) :=
  ⟨TopCat.presheafToTypes X fun x ↦ PLift (x ∈ W), TopCat.Presheaf.toTypes_isSheaf _ _⟩

theorem indicatorSheaf_stalk_subsingleton {X : TopCat.{0}} (W : Set X) (x : X) :
    Subsingleton ((indicatorSheaf W).presheaf.stalk x) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨U, hU, s, rfl⟩ := (indicatorSheaf W).presheaf.exists_germ_eq a
  obtain ⟨V, hV, t, rfl⟩ := (indicatorSheaf W).presheaf.exists_germ_eq b
  refine (indicatorSheaf W).presheaf.germ_ext (U ⊓ V) ⟨hU, hV⟩
    (homOfLE inf_le_left) (homOfLE inf_le_right) ?_
  funext y
  exact Subsingleton.elim _ _

theorem indicatorSheaf_stalk_nonempty_iff {X : TopCat.{0}} (W : Opens X) (x : X) :
    Nonempty ((indicatorSheaf (W : Set X)).presheaf.stalk x) ↔ x ∈ W := by
  constructor
  · rintro ⟨a⟩
    obtain ⟨U, hU, s, -⟩ := (indicatorSheaf (W : Set X)).presheaf.exists_germ_eq a
    exact (s ⟨x, hU⟩).down
  · intro hx
    exact ⟨(indicatorSheaf (W : Set X)).presheaf.germ W x hx fun y ↦ ⟨y.2⟩⟩

private theorem bijective_iff_nonempty_iff {α β : Type} [Subsingleton α] [Subsingleton β]
    (f : α → β) : Function.Bijective f ↔ (Nonempty α ↔ Nonempty β) := by
  refine ⟨fun h ↦ ⟨fun ⟨a⟩ ↦ ⟨f a⟩, fun ⟨b⟩ ↦ ⟨(h.2 b).choose⟩⟩, fun h ↦ ?_⟩
  refine ⟨fun a b _ ↦ Subsingleton.elim a b, fun b ↦ ?_⟩
  obtain ⟨a⟩ := h.2 ⟨b⟩
  exact ⟨a, Subsingleton.elim _ _⟩

/-- A specialization map of `indicatorSheaf W` is bijective exactly when both points lie in
`W` or both lie outside it. -/
theorem indicatorSheaf_stalkSpecializes_bijective_iff {X : TopCat.{0}} (W : Opens X)
    {x y : X} (h : x ⤳ y) :
    Function.Bijective ((indicatorSheaf (W : Set X)).presheaf.stalkSpecializes h) ↔
      (y ∈ W ↔ x ∈ W) := by
  have := indicatorSheaf_stalk_subsingleton (W : Set X) x
  have := indicatorSheaf_stalk_subsingleton (W : Set X) y
  rw [bijective_iff_nonempty_iff, indicatorSheaf_stalk_nonempty_iff,
    indicatorSheaf_stalk_nonempty_iff]

/-! ### Two Sierpiński spaces over `Bool` -/

/-- Two Sierpiński spaces, indexed by `Bool`. -/
abbrev Source : TopCat.{0} := TopCat.of (Bool × Prop)

/-- The discrete two-point space. -/
abbrev Target : TopCat.{0} := TopCat.of Bool

/-- The projection onto the index. -/
abbrev proj : Source ⟶ Target := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The generic point `(b, True)` of the fibre over `b`. -/
abbrev generic (b : Target) : Source := ((b : Bool), True)

theorem proj_generic (b : Target) : proj (generic b) = b := rfl

theorem generic_specializes (x : Source) : generic (proj x) ⤳ x := by
  obtain ⟨b, q⟩ := x
  refine Specializes.prod specializes_rfl ?_
  by_cases h : q
  · rw [eq_true h]
  · rw [eq_false h, specializes_iff_nhds, nhds_false]
    exact le_top

theorem proj_isClosedMap : IsClosedMap proj := fun _ _ ↦ isClosed_discrete _

instance : CompactSpace Source := inferInstanceAs (CompactSpace (Bool × Prop))

instance : QuasiSeparatedSpace Source := ⟨fun _ _ _ _ _ _ ↦ (Set.toFinite _).isCompact⟩

instance : PrespectralSpace Source := PrespectralSpace.of_isTopologicalBasis
  TopologicalSpace.isTopologicalBasis_opens fun _ _ ↦ (Set.toFinite _).isCompact

instance : T2Space Target := inferInstanceAs (T2Space Bool)

/-- Overconvergence of `indicatorSheaf W` along `proj`: membership in `W` depends only on
the fibre. -/
theorem overconvergent_indicatorSheaf_iff (W : Opens Source) :
    Overconvergent proj generic generic_specializes (indicatorSheaf (W : Set Source)) ↔
      ∀ x : Source, (x ∈ W ↔ generic (proj x) ∈ W) := by
  rw [overconvergent_iff_bijective]
  exact forall_congr' fun x ↦ indicatorSheaf_stalkSpecializes_bijective_iff W _

/-- The unit of the actual adjunction is an isomorphism at the sheaf on `Bool` represented
by the point `false`. -/
example : IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction Type proj).unit.app
    (indicatorSheaf ({false} : Set Target))) :=
  unit_isIso proj generic generic_specializes proj_generic proj_isClosedMap _

/-! ### 1. Positive test: the sheaf represented by the fibre over `false` -/

/-- The fibre over `false`. -/
def falseFibre : Opens Source :=
  ⟨{x | x.1 = false}, (isOpen_discrete {false}).preimage continuous_fst⟩

theorem falseFibre_overconvergent :
    Overconvergent proj generic generic_specializes (indicatorSheaf (falseFibre : Set Source)) :=
  (overconvergent_indicatorSheaf_iff _).2 fun _ ↦ Iff.rfl

/-- The stalks over the two points of `Bool` differ: points over `false`, empty over
`true`. -/
example :
    Nonempty ((indicatorSheaf (falseFibre : Set Source)).presheaf.stalk (false, False)) ∧
      IsEmpty ((indicatorSheaf (falseFibre : Set Source)).presheaf.stalk (true, False)) := by
  refine ⟨(indicatorSheaf_stalk_nonempty_iff falseFibre _).2 rfl, ?_⟩
  rw [← not_nonempty_iff, indicatorSheaf_stalk_nonempty_iff]
  exact fun h ↦ Bool.noConfusion (h : true = false)

/-- The counit of the actual adjunction is an isomorphism at this sheaf. -/
example : IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction Type proj).counit.app
    (indicatorSheaf (falseFibre : Set Source))) :=
  (counit_isIso_iff proj generic generic_specializes proj_generic proj_isClosedMap _).2
    falseFibre_overconvergent

/-- The sheaf is an inverse image of a sheaf on `Bool`. -/
example : (TopCat.Sheaf.pullback Type proj).essImage
    (indicatorSheaf (falseFibre : Set Source)) :=
  (mem_essImage_pullback_iff proj generic generic_specializes proj_generic
    proj_isClosedMap _).2 falseFibre_overconvergent

/-! ### 2. Negative test: a proper open of the fibre over `false` -/

/-- The open point `(false, True)`, the generic point of the fibre over `false`. -/
def genericPoint : Opens Source :=
  ⟨{(false, True)}, by
    have : ({(false, True)} : Set (Bool × Prop)) = {false} ×ˢ {True} := by simp
    rw [this]
    exact (isOpen_discrete _).prod isOpen_singleton_true⟩

/-- The stalk at the generic point `(false, True)` is a point, and the stalk at the closed
point `(false, False)` is empty. -/
example :
    Nonempty ((indicatorSheaf (genericPoint : Set Source)).presheaf.stalk (false, True)) ∧
      IsEmpty ((indicatorSheaf (genericPoint : Set Source)).presheaf.stalk (false, False)) := by
  refine ⟨(indicatorSheaf_stalk_nonempty_iff genericPoint _).2 rfl, ?_⟩
  rw [← not_nonempty_iff, indicatorSheaf_stalk_nonempty_iff]
  intro h
  exact (congrArg Prod.snd (h : ((false, False) : Bool × Prop) = (false, True))).mpr trivial

/-- The specialization map from the closed point to the generic point is not surjective. -/
theorem genericPoint_stalkSpecializes_not_surjective :
    ¬ Function.Surjective ((indicatorSheaf (genericPoint : Set Source)).presheaf.stalkSpecializes
      (generic_specializes (false, False))) := by
  intro h
  obtain ⟨a⟩ := (indicatorSheaf_stalk_nonempty_iff genericPoint (false, True)).2 rfl
  obtain ⟨b, -⟩ := h a
  have hb := (indicatorSheaf_stalk_nonempty_iff genericPoint (false, False)).1 ⟨b⟩
  exact (congrArg Prod.snd (hb : ((false, False) : Bool × Prop) = (false, True))).mpr trivial

/-- Control: over `true` the specialization map of the same sheaf is bijective (both stalks
are empty), so the failure is confined to the fibre over `false`. -/
theorem genericPoint_stalkSpecializes_true_bijective :
    Function.Bijective ((indicatorSheaf (genericPoint : Set Source)).presheaf.stalkSpecializes
      (generic_specializes (true, False))) := by
  rw [indicatorSheaf_stalkSpecializes_bijective_iff]
  constructor <;> intro h <;>
    exact Bool.noConfusion (congrArg Prod.fst (h : _ = ((false, True) : Bool × Prop)))

/-- The counit of the actual adjunction is not an isomorphism at this sheaf. -/
theorem genericPoint_counit_not_isIso :
    ¬ IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction Type proj).counit.app
      (indicatorSheaf (genericPoint : Set Source))) := by
  rw [counit_isIso_iff_bijective proj generic generic_specializes proj_generic proj_isClosedMap]
  exact fun h ↦ genericPoint_stalkSpecializes_not_surjective (h (false, False)).2

/-- The sheaf is not an inverse image of a sheaf on `Bool`. -/
example : ¬ (TopCat.Sheaf.pullback Type proj).essImage
    (indicatorSheaf (genericPoint : Set Source)) := by
  rw [mem_essImage_pullback_iff proj generic generic_specializes proj_generic proj_isClosedMap,
    overconvergent_iff_bijective]
  exact fun h ↦ genericPoint_stalkSpecializes_not_surjective (h (false, False)).2

end

end SpectralQuotientSheafDescentExamples
