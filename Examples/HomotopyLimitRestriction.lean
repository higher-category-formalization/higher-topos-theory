module

import HigherToposTheory.Chapter1.HomotopyLimitRestriction
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Presentable.Type

/-!
The inclusion of the first vertex of the walking arrow is a proper lower
retract. The original diagram collapses the two booleans to one point, and
the supplied map to the limit exchanges the two booleans at the first leg.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra HigherToposTheory

namespace HigherToposTheoryExamples

noncomputable section

private abbrev Sets := Type

private local instance : ModelCategory Sets := trivialModelStructure Sets

private def emptyToPoint : PEmpty ⟶ Unit := ↾PEmpty.elim
private def collapse : Bool ⟶ Unit := ↾fun _ ↦ ()

private def generator (b : Bool) : Arrow Sets :=
  if b then Arrow.mk collapse else Arrow.mk emptyToPoint

private def generators : MorphismProperty Sets := ofHoms (fun b : Bool ↦ (generator b).hom)

private local instance : IsSmall.{0} generators := isSmall_ofHoms _

private theorem generators_rlp : generators.rlp = trivialFibrations Sets := by
  change generators.rlp = ⊤ ⊓ isomorphisms Sets
  rw [top_inf_eq]
  ext X Y p
  constructor
  · intro hp
    apply (isIso_iff_bijective p).2
    constructor
    · intro x y h
      have : HasLiftingProperty collapse p := hp _ (show generators collapse from ⟨true⟩)
      let sq : CommSq (↾fun b : Bool ↦ if b then y else x) collapse p (↾fun _ ↦ p x) :=
        ⟨by ext b; cases b <;> simp [h]⟩
      have hx := ConcreteCategory.congr_hom sq.fac_left false
      have hy := ConcreteCategory.congr_hom sq.fac_left true
      exact hx.symm.trans hy
    · intro y
      have : HasLiftingProperty emptyToPoint p := hp _ (show generators emptyToPoint from ⟨false⟩)
      let sq : CommSq (↾PEmpty.elim) emptyToPoint p (↾fun _ ↦ y) := by
        refine ⟨?_⟩
        ext x
        exact x.elim
      exact ⟨sq.lift (), ConcreteCategory.congr_hom sq.fac_right ()⟩
  · intro hp
    have : IsIso p := hp
    intro _ _ f _
    infer_instance

private def trivialGenerators : MorphismProperty Sets :=
  ofHoms (fun _ : Unit ↦ 𝟙 (Unit : Sets))

private local instance : IsSmall.{0} trivialGenerators := isSmall_ofHoms _

private theorem trivialGenerators_rlp : trivialGenerators.rlp = fibrations Sets := by
  ext X Y p
  constructor
  · intro _
    trivial
  · intro _ _ _ _ h
    rcases h with ⟨⟨⟩⟩
    infer_instance

private abbrev inclusion : Fin 1 ↪o Fin 2 := Fin.castLEOrderEmb (by decide)
private abbrev retraction : Fin 2 →o Fin 1 := OrderHom.const _ 0

private theorem retraction_left (j : Fin 1) : retraction (inclusion j) = j :=
  Subsingleton.elim _ _

private theorem retraction_lower (j : Fin 2) : inclusion (retraction j) ≤ j :=
  Fin.zero_le j

private abbrev diagram : Fin 2 ⥤ Sets := ComposableArrows.mk₁ collapse

private def flip : Bool ⟶ Bool := ↾Bool.not

private theorem flip_isIso : IsIso flip :=
  (isIso_iff_bijective flip).2
    ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [flip],
      fun b ↦ ⟨!b, by cases b <;> rfl⟩⟩

private def initialZero : IsInitial (0 : Fin 2) :=
  IsInitial.ofUniqueHom (fun j ↦ homOfLE (Fin.zero_le j)) (fun _ _ ↦ Subsingleton.elim _ _)

private def originalMap : Bool ⟶ limit diagram :=
  letI := isIso_π_of_isInitial initialZero diagram
  flip ≫ inv (limit.π diagram 0)

/-- The counit moves the omitted vertex. The original arrow is noninvertible,
and the original and restricted maps both send false to true on the retained
Boolean leg. Both cones exhibit homotopy limits in the trivial model on sets. -/
example :
    inclusion (retraction 1) < (1 : Fin 2) ∧
    ¬ IsIso (diagram.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) ∧
    (originalMap ≫ limit.π diagram 0) false = true ∧
    ((originalMap ≫ limit.pre diagram inclusion.monotone.functor) ≫
      limit.π (inclusion.monotone.functor ⋙ diagram) 0) false = true ∧
    IsHomotopyLimit ((limit.cone diagram).extend originalMap) ∧
    IsHomotopyLimit ((limit.cone (inclusion.monotone.functor ⋙ diagram)).extend
      (originalMap ≫ limit.pre diagram inclusion.monotone.functor)) := by
  have := isIso_π_of_isInitial initialZero diagram
  have hleg : (originalMap ≫ limit.π diagram 0) false = true := by
    change ((flip ≫ inv (limit.π diagram 0)) ≫ limit.π diagram 0) false = true
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rfl
  have hcollapse : ¬ IsIso (diagram.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) := by
    change ¬ IsIso collapse
    intro h
    exact Bool.false_ne_true ((isIso_iff_bijective collapse).1 h |>.1 rfl)
  have hOriginal : IsHomotopyLimit ((limit.cone diagram).extend originalMap) := by
    let T : InjectiveFibrantReplacement diagram :=
      { diagram := diagram
        hom := 𝟙 _
        weakEquivalence := fun j ↦ by
          change IsIso (𝟙 (diagram.obj j))
          infer_instance
        fibrant := by
          intro X Y f hf
          have : IsIso f := (NatTrans.isIso_iff_isIso_app f).2 fun j ↦ hf.2 j
          infer_instance }
    refine ⟨T, ?_⟩
    have hcomp : T.comparison ((limit.cone diagram).extend originalMap) = originalMap := by
      apply limit.hom_ext
      intro j
      simp [T, InjectiveFibrantReplacement.comparison]
    rw [hcomp]
    have := flip_isIso
    exact (trivialModelStructure_weakEquivalence_iff Sets _).2
      (inferInstanceAs (IsIso (flip ≫ inv (limit.π diagram 0))))
  refine ⟨by decide, hcollapse, hleg, ?_, hOriginal, ?_⟩
  · rw [Category.assoc, limit.pre_π]
    exact hleg
  · exact (isHomotopyLimit_limitMap_iff_of_lowerRetraction inclusion retraction
      generators_rlp trivialGenerators_rlp retraction_left retraction_lower originalMap).1 hOriginal

end

end HigherToposTheoryExamples
