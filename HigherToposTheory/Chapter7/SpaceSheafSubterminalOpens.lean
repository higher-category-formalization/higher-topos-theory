module

public import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
public import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
public import HigherToposTheory.Chapter7.ClosedComplementSubtopos
public import HigherToposTheory.Chapter7.DirectImageSheaves
public import HigherToposTheory.Chapter7.SubterminalTowerDescent

import all HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams

/-!
# Subterminal sheaves of spaces and open subsets

The subterminal objects of the Book's actual sheaf quasicategory are classified by
open subsets. This supplies the subterminal part of the restriction comparison in
[HTT Proposition 7.1.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=728).
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherToposTheory
namespace SpaceSheafSubterminalOpens

noncomputable section

variable {X : Type (u + 1)} [TopologicalSpace X]

open ClosedComplementSubtopos

/-- The union of all opens on which the sheaf has a section. -/
def sectionSupport (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) : Opens X :=
  sSup {V | Nonempty ((sheafSections F V) _⦋0⦌)}

/-- A subterminal sheaf has contractible sections over every open in its support.
The proof uses the actual covering-sieve limit condition, including an empty cover. -/
theorem isFinal_sheafValue_of_le_support {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (hF : IsTruncatedObject (-1) F)
    {U : Opens X} (hU : U ≤ sectionSupport F) : IsFinal spaces.{u} (sheafValue F U) := by
  let S : Set (Opens X) := {V | V ≤ U ∧ Nonempty ((sheafSections F V) _⦋0⦌)}
  have hS : IsCoveringSieve U S := by
    refine ⟨fun V W h hV ↦ ⟨h.trans hV.1, nonempty_sheafSections_mono F h hV.2⟩,
      fun V hV ↦ hV.1, fun x hx ↦ ?_⟩
    obtain ⟨V, hV, hxV⟩ := Opens.mem_sSup.1 (hU hx)
    exact Set.mem_iUnion₂.2 ⟨V ⊓ U, ⟨inf_le_right, nonempty_sheafSections_mono F inf_le_left hV⟩,
      hxV, hx⟩
  have hlim := isSheaf_sheafDiagram F U S hS
  have h := hlim.isTruncatedObject (k := -2) fun v ↦ by
    let V := (nerveEquiv v).unop
    have hv : (nerveMap (posetSubBelowIncl (· ∈ S) U)).app (op ⦋0⦌) v =
        posetOpVertex V.1 := ComposableArrows.ext₀ rfl
    have he : (simplicialJoinInr _ _ ≫ posetCone (· ∈ S) U ≫ sheafDiagram F).app (op ⦋0⦌) v =
        sheafValue F V.1 := by
      rw [posetCone_inr_assoc]
      exact congrArg ((sheafDiagram F).app (op ⦋0⦌)) hv
    rw [he]
    exact (isTruncatedObject_neg_two_iff_isFinal _).2
      (isFinal_of_isTruncatedObject_neg_one (isTruncatedObject_sheafValue hF V.1) V.2.2.2)
  rw [posetCone_inl_assoc, SSet.const_comp, SSet.yonedaEquiv_const] at h
  exact (isTruncatedObject_neg_two_iff_isFinal _).1 h

/-- The lower set of opens admitting a section of a subterminal sheaf is principal. -/
theorem nonempty_sheafSections_iff_le_support {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (hF : IsTruncatedObject (-1) F)
    (U : Opens X) : Nonempty ((sheafSections F U) _⦋0⦌) ↔ U ≤ sectionSupport F :=
  ⟨fun h ↦ le_sSup h, fun h ↦ nonempty_vertex_of_isFinal_spaces
    (isFinal_sheafValue_of_le_support hF h)⟩

/-- Every actual subterminal sheaf is equivalent to the open subterminal of its support. -/
theorem nonempty_iso_openSubterminal {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (hF : IsTruncatedObject (-1) F) :
    Nonempty (HomotopyCategory.mk (openSubterminal (sectionSupport F)) ≅ HomotopyCategory.mk F) := by
  obtain ⟨e⟩ := nonempty_edge_openSubterminal (fun _ h ↦ isFinal_sheafValue_of_le_support hF h)
  have he : IsIso (HomotopyCategory.homMk e) := by
    apply isIso_homMk_iff_forall_isIso_sheafValueMap.2
    intro V
    by_cases hV : V ≤ sectionSupport F
    · exact isIso_homMk_of_isFinal (isFinal_sheafValue_openSubterminal hV)
        (isFinal_sheafValue_of_le_support hF hV) _
    · exact isIso_homMk_of_isEmpty _ (not_nonempty_iff.1 fun h ↦ hV (le_sSup h))
  exact ⟨asIso (HomotopyCategory.homMk e)⟩

/-- The class of the actual open subterminal in the Book's poset of subterminal objects. -/
def openClass (U : Opens X) : SubterminalClass (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
  subterminalClassMk ⟨openSubterminal U, isTruncatedObject_openSubterminal U⟩

/-- The order on open subterminal classes is precisely inclusion of opens. -/
theorem openClass_le_iff (U V : Opens X) : openClass U ≤ openClass V ↔ U ≤ V := by
  rw [openClass, openClass, subterminalClassMk_le_iff]
  refine ⟨fun ⟨e⟩ ↦ nonempty_sheafSections_openSubterminal_iff.1
    (nonempty_sheafSections_of_edge e U (nonempty_sheafSections_openSubterminal_iff.2 le_rfl)),
    fun h ↦ nonempty_edge_openSubterminal fun _ hW ↦ isFinal_sheafValue_openSubterminal (hW.trans h)⟩

/-- The classification identifies the actual Book `Sub(1)` poset with the lattice of opens. -/
@[expose]
def opensOrderIso (X : Type (u + 1)) [TopologicalSpace X] :
    Opens X ≃o SubterminalClass (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) where
  toEquiv := Equiv.ofBijective openClass ⟨fun _ _ h ↦
    le_antisymm ((openClass_le_iff _ _).1 h.le) ((openClass_le_iff _ _).1 h.ge), by
    intro c
    induction c using Quotient.inductionOn with
    | _ F => exact ⟨sectionSupport F.val,
        (subterminalClassMk_eq_iff _ _).2 (nonempty_iso_openSubterminal F.property)⟩⟩
  map_rel_iff' := openClass_le_iff _ _


variable {Y : Type (u + 1)} [TopologicalSpace Y]

/-- Direct image of an actual subterminal sheaf of spaces remains subterminal. -/
theorem isTruncatedObject_directImage (p : C(X, Y))
    {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hF : IsTruncatedObject (-1) F) :
    IsTruncatedObject (-1) ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) F) := by
  let G := (sheafDirectImage p spaces.{u}).app (op ⦋0⦌) F
  have hG : IsTruncatedObject (-1) (functionSpaceVertexEquiv _ _ (sheafDiagram G)) := by
    apply isTruncatedObject_functionSpace_of_forall
    intro v
    obtain ⟨V, rfl⟩ : ∃ V : Opens Y, posetOpVertex V = v :=
      ⟨(nerveEquiv v).unop, ComposableArrows.ext₀ rfl⟩
    change IsTruncatedObject (-1) (sheafValue G V)
    rw [sheafValue_sheafDirectImage]
    exact isTruncatedObject_sheafValue hF _
  apply IsTruncatedObject.of_fullSubcategory
  rw [sheafDiagram, Equiv.apply_symm_apply] at hG
  exact hG

/-- The inverse image on subterminal classes, expressed using their classification by opens. -/
@[expose]
def inverseImage (p : C(X, Y)) :
    SubterminalClass (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) →o
      SubterminalClass (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) where
  toFun c := opensOrderIso X (preimageOpens p ((opensOrderIso Y).symm c))
  monotone' := (opensOrderIso X).monotone.comp
    ((preimageOpens p).monotone.comp (opensOrderIso Y).symm.monotone)

@[simp]
theorem opensOrderIso_apply (U : Opens X) : opensOrderIso X U = openClass U := rfl

@[simp]
theorem inverseImage_openClass (p : C(X, Y)) (U : Opens Y) :
    inverseImage p (openClass U) = openClass (preimageOpens p U) := by
  change opensOrderIso X (preimageOpens p ((opensOrderIso Y).symm (opensOrderIso Y U))) = _
  rw [OrderIso.symm_apply_apply]
  rfl

/-- Direct image on the existing quotient of subterminal vertices uses the Book's
actual direct image functor of sheaves of spaces. -/
def directImage (p : C(X, Y)) :
    SubterminalClass (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) →
      SubterminalClass (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) :=
  Quotient.lift (fun F : SubterminalObject (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ↦
    subterminalClassMk ⟨_, isTruncatedObject_directImage p F.property⟩) (by
    rintro F G ⟨e⟩
    exact (subterminalClassMk_eq_iff _ _).2
      ⟨(mapHomotopyCategory (sheafDirectImage p spaces.{u})).mapIso e⟩)

/-- The inverse-image order map is left adjoint to the actual direct image on subterminal
classes. In particular it is the inverse image on `Sub(1)` whenever the full sheaf inverse
image exists and preserves subterminal objects. -/
theorem inverseImage_gc_directImage (p : C(X, Y)) :
    GaloisConnection (inverseImage p) (directImage p) := by
  intro c d
  obtain ⟨U, rfl⟩ := (opensOrderIso Y).surjective c
  obtain ⟨V, rfl⟩ := (opensOrderIso X).surjective d
  rw [opensOrderIso_apply, opensOrderIso_apply, inverseImage_openClass, openClass_le_iff]
  change preimageOpens p U ≤ V ↔ openClass U ≤ subterminalClassMk
    (⟨_, isTruncatedObject_directImage p (isTruncatedObject_openSubterminal V)⟩ :
      SubterminalObject (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}))
  rw [openClass, subterminalClassMk_le_iff]
  constructor
  · intro h
    apply nonempty_edge_openSubterminal
    intro W hW
    rw [sheafValue_sheafDirectImage]
    exact isFinal_sheafValue_openSubterminal ((preimageOpens p).monotone hW |>.trans h)
  · rintro ⟨e⟩
    have h := nonempty_sheafSections_of_edge e U (nonempty_sheafSections_openSubterminal_iff.2 le_rfl)
    rw [sheafSections, sheafValue_sheafDirectImage] at h
    exact nonempty_sheafSections_openSubterminal_iff.1 h


section Tower

open Set CategoryTheory.Limits TopologicalTowerProducts.Subterminal

variable (A : ℕ → Set X) (hA : Monotone A)

/-- Stagewise classes of actual subterminal sheaves, compatible under the inverse image
left adjoint to direct image on subterminal classes. -/
abbrev CompatibleClasses :=
  {f : ∀ n, SubterminalClass (sheavesOfSpace (A n) spaces.{u} : SSet.{u + 1}) //
    ∀ n m (h : n ≤ m), inverseImage ⟨Set.inclusion (hA h), continuous_inclusion _⟩ (f m) = f n}

/-- Identifying each stage subterminal with its open identifies the compatible-family posets. -/
@[expose]
def familyOrderIso : Family A hA ≃o CompatibleClasses A hA where
  toFun f := ⟨fun n ↦ opensOrderIso (A n) (f.val n), fun n m h ↦ by
    change inverseImage ⟨Set.inclusion (hA h), continuous_inclusion _⟩
      (openClass (f.val m)) = openClass (f.val n)
    rw [inverseImage_openClass]
    exact congrArg openClass (family_comap_eq A hA f n m h)⟩
  invFun f := ⟨fun n ↦ (opensOrderIso (A n)).symm (f.val n), fun n m h ↦ by
    have he := f.property n m h
    change opensOrderIso (A n) (preimageOpens ⟨Set.inclusion (hA h), continuous_inclusion _⟩
      ((opensOrderIso (A m)).symm (f.val m))) = f.val n at he
    have he' := congrArg (opensOrderIso (A n)).symm he
    rw [OrderIso.symm_apply_apply] at he'
    exact Set.ext_iff.1 (congrArg SetLike.coe he')⟩
  left_inv f := Subtype.ext (funext fun n ↦ OrderIso.symm_apply_apply _ _)
  right_inv f := Subtype.ext (funext fun n ↦ OrderIso.apply_symm_apply _ _)
  map_rel_iff' := by
    intro f g
    exact ⟨fun h n ↦ (opensOrderIso (A n)).le_iff_le.1 (h n),
      fun h n ↦ (opensOrderIso (A n)).monotone (h n)⟩

/-- The restriction on actual subterminal classes, along the stage inclusions. -/
@[expose]
def restrictClasses (c : SubterminalClass (sheavesOfSpace X spaces.{u} : SSet.{u + 1})) :
    CompatibleClasses A hA :=
  familyOrderIso A hA (restriction A hA ((opensOrderIso X).symm c))

@[simp]
theorem restrictClasses_apply (c : SubterminalClass (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
    (n : ℕ) : (restrictClasses A hA c).val n =
    inverseImage ⟨Subtype.val, continuous_subtype_val⟩ c := by
  change opensOrderIso (A n) ((restriction A hA ((opensOrderIso X).symm c)).val n) =
    opensOrderIso (A n) (preimageOpens ⟨Subtype.val, continuous_subtype_val⟩ ((opensOrderIso X).symm c))
  rw [restriction_apply]
  rfl

/-- The actual subterminal restriction is bijective precisely when the original
Book subset tower cocone is a colimit, if the stages cover the ambient space. -/
theorem restrictClasses_bijective_iff_book_colimit (hc : (⋃ n, A n) = univ) :
    Function.Bijective (restrictClasses A hA) ↔ Nonempty (IsColimit (TopologicalTowerProducts.subsetTowerCocone A hA)) := by
  rw [← restrict_bijective_iff_book_colimit A hA hc]
  constructor
  · intro h
    have he : restriction A hA = (familyOrderIso A hA).symm ∘ restrictClasses A hA ∘ opensOrderIso X := by
      funext U
      change restriction A hA U = (familyOrderIso A hA).symm
        (familyOrderIso A hA (restriction A hA ((opensOrderIso X).symm (opensOrderIso X U))))
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    rw [he]
    exact (familyOrderIso A hA).symm.bijective.comp (h.comp (opensOrderIso X).bijective)
  · intro h
    exact (familyOrderIso A hA).bijective.comp (h.comp (opensOrderIso X).symm.bijective)

/-- The restriction map is an order isomorphism exactly when the covering tower has
its final topology, equivalently when the original Book cocone is a colimit. -/
theorem exists_restrictClassesOrderIso_iff_book_colimit (hc : (⋃ n, A n) = univ) :
    (∃ e : SubterminalClass (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ≃o CompatibleClasses A hA,
      ∀ c, e c = restrictClasses A hA c) ↔ Nonempty (IsColimit (TopologicalTowerProducts.subsetTowerCocone A hA)) := by
  constructor
  · rintro ⟨e, he⟩
    apply (restrictClasses_bijective_iff_book_colimit A hA hc).1
    rw [← funext he]
    exact e.bijective
  · intro h
    obtain ⟨e, he⟩ := (exists_restrictionOrderIso_iff_book_colimit A hA hc).2 h
    refine ⟨((opensOrderIso X).symm.trans e).trans (familyOrderIso A hA), ?_⟩
    intro c
    change familyOrderIso A hA (e ((opensOrderIso X).symm c)) = _
    rw [he]
    rfl

end Tower

end
end SpaceSheafSubterminalOpens
end HigherToposTheory
