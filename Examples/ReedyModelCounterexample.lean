module

import HigherToposTheory.Chapter1.ModelCategoryAxioms
import HigherToposTheory.Chapter1.ReedyCategory
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Logic.Function.Iterate

/-!
# A lifting obstruction to the printed Reedy model structure

[HTT A.2.9.19, April 2017](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=859).
On the one-object category of the additive monoid of natural numbers, the generator
acts on a two-element set by transposition. The map to the terminal diagram satisfies
the printed matching condition. An equivariant section would give a fixed point.
-/

namespace HigherToposTheory.Examples

open CategoryTheory Limits HomotopicalAlgebra
open CategoryTheory.Functor (isTerminalConst isInitialConst whiskerLeft)

namespace ReedyModelCounterexample

private abbrev J := SingleObj (Multiplicative ℕ)
private abbrev star : J := SingleObj.star _
private abbrev generator : star ⟶ star := Multiplicative.ofAdd 1

private theorem eqToHom_toAdd {a b : J} (h : a = b) :
    Multiplicative.toAdd (eqToHom h : a ⟶ b) = 0 := by
  cases h
  rfl

private def reedy : ReedyCategory J where
  left := ⊤
  right := MorphismProperty.isomorphisms J
  factorizationSystem := IsOrthogonalFactorizationSystem.top_isomorphisms
  iso_eqToHom {a b} f h := by
    have eq := IsIso.hom_inv_id f
    change Multiplicative.toAdd (inv f : Multiplicative ℕ) + Multiplicative.toAdd f = 0 at eq
    let h : a = b := Subsingleton.elim _ _
    exact ⟨h, (Nat.add_eq_zero_iff.mp eq).2.trans (eqToHom_toAdd h).symm⟩
  wellFounded_step := ⟨fun a ↦ ⟨a, fun b h ↦ ((reedyStep_iff.mp h).1 (Subsingleton.elim b a)).elim⟩⟩

private abbrev Diagram := J ⥤ Type

private def action : Diagram where
  obj _ := Bool
  map f := ↾(Bool.not^[Multiplicative.toAdd f])
  map_id _ := rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro b
    exact Function.iterate_add_apply Bool.not (Multiplicative.toAdd g) (Multiplicative.toAdd f) b

private def terminalDiagram : Diagram := (Functor.const J).obj PUnit
private def emptyDiagram : Diagram := (Functor.const J).obj PEmpty

private def terminalDiagramIsTerminal : IsTerminal terminalDiagram :=
  isTerminalConst J Types.isTerminalPUnit

private noncomputable def emptyDiagramIsInitial : IsInitial emptyDiagram :=
  isInitialConst J Types.isInitialPEmpty

private def toTerminal : action ⟶ terminalDiagram := terminalDiagramIsTerminal.from _
private noncomputable def emptyToTerminal : emptyDiagram ⟶ terminalDiagram :=
  emptyDiagramIsInitial.to _

private theorem obstructionSquare :
    CommSq (emptyDiagramIsInitial.to action) emptyToTerminal toTerminal (𝟙 terminalDiagram) :=
  ⟨terminalDiagramIsTerminal.hom_ext _ _⟩

private theorem obstructionSquare_noLift : ¬ obstructionSquare.HasLift := by
  intro h
  let diagonal := obstructionSquare.lift
  have fixed := types_congr_hom (diagonal.naturality generator) PUnit.unit
  change diagonal.app star PUnit.unit = !(diagonal.app star PUnit.unit) at fixed
  cases he : diagonal.app star PUnit.unit <;> simp [he] at fixed

private theorem noLiftingProperty : ¬ HasLiftingProperty emptyToTerminal toTerminal :=
  fun h ↦ obstructionSquare_noLift (h.sq_hasLift obstructionSquare)

section SetModel

local instance : CategoryWithCofibrations (Type) := ⟨MorphismProperty.monomorphisms _⟩
local instance : CategoryWithFibrations (Type) := ⟨MorphismProperty.epimorphisms _⟩
local instance : CategoryWithWeakEquivalences (Type) := ⟨⊤⟩

private theorem liftInjectionSurjection {A B X Y : Type} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : Function.Injective i) (hp : Function.Surjective p) : HasLiftingProperty i p := by
  classical
  refine ⟨fun {f g} sq ↦ ?_⟩
  let d (b : B) : X :=
    if h : ∃ a, i a = b then f h.choose else (hp (g b)).choose
  refine CommSq.HasLift.mk' ⟨↾d, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro a
    change d (i a) = f a
    have h : ∃ a', i a' = i a := ⟨a, rfl⟩
    rw [show d (i a) = f h.choose from dite_eq_left h, hi h.choose_spec]
  · apply ConcreteCategory.hom_ext
    intro b
    change p (d b) = g b
    by_cases h : ∃ a, i a = b
    · rw [show d b = f h.choose from dite_eq_left h]
      exact (types_congr_hom sq.w h.choose).trans (congrArg g h.choose_spec)
    · rw [show d b = (hp (g b)).choose from dite_eq_right h]
      exact (hp (g b)).choose_spec

private theorem setFactorization :
    (cofibrations Type).HasFactorization (fibrations Type) := by
  refine ⟨fun {A B} f ↦ ⟨⟨A ⊕ B, ↾Sum.inl, ↾(Sum.elim f id), rfl, ?_, ?_⟩⟩⟩
  · exact (mono_iff_injective _).2 Sum.inl_injective
  · exact (epi_iff_surjective _).2 (fun b ↦ ⟨Sum.inr b, rfl⟩)

private theorem setAxioms : ModelCategoryAxioms.{0, 1, 0, 0} Type where
  hasLimits := inferInstance
  hasColimits := inferInstance
  twoOutOfThree := inferInstanceAs (⊤ : MorphismProperty Type).HasTwoOutOfThreeProperty
  cofibrationsRetracts :=
    inferInstanceAs (MorphismProperty.monomorphisms Type).IsStableUnderRetracts
  fibrationsRetracts := inferInstanceAs (MorphismProperty.epimorphisms Type).IsStableUnderRetracts
  weakEquivalencesRetracts := ⟨by intros; trivial⟩
  liftCofibration i p hi hp :=
    liftInjectionSurjection i p ((mono_iff_injective _).1 hi) ((epi_iff_surjective _).1 hp.1)
  liftTrivialCofibration i p hi hp :=
    liftInjectionSurjection i p ((mono_iff_injective _).1 hi.1) ((epi_iff_surjective _).1 hp)
  factorCofibration := by
    change (cofibrations Type).HasFactorization (fibrations Type ⊓ ⊤)
    simpa only [inf_top_eq] using setFactorization
  factorTrivialCofibration := by
    change (cofibrations Type ⊓ ⊤).HasFactorization (fibrations Type)
    simpa only [inf_top_eq] using setFactorization

@[instance_reducible]
private def setModel : ModelCategory Type := setAxioms.toModelCategory

/-- Both weak factorization systems of the Set model have the same two classes. -/
private theorem setWeakFactorizationSystem :
    (cofibrations Type).IsWeakFactorizationSystem (fibrations Type) := by
  let _ := setModel
  have h : (trivialCofibrations Type).IsWeakFactorizationSystem (fibrations Type) := inferInstance
  change ((cofibrations Type) ⊓ ⊤).IsWeakFactorizationSystem (fibrations Type) at h
  simpa only [inf_top_eq] using h

private def latching : ObjectProperty (Over star) :=
  fun a ↦ reedy.right a.hom ∧ ∀ h : a.left = star, a.hom ≠ eqToHom h

private instance : IsEmpty latching.FullSubcategory := by
  refine ⟨fun a ↦ ?_⟩
  have : IsIso a.obj.hom := a.property.1
  obtain ⟨h, e⟩ := reedy.iso_eqToHom a.obj.hom
  exact a.property.2 h e

private theorem latching_eq_endpoint :
    latching = fun a ↦ reedy.right a.hom ∧ a.left ≠ star := by
  funext a
  apply propext
  exact ⟨fun h ↦ isEmptyElim (⟨a, h⟩ : latching.FullSubcategory),
    fun h ↦ (h.2 (Subsingleton.elim _ _)).elim⟩

private abbrev latchingIndex := latching.ι ⋙ Over.forget star

private def latchingCocone (F : Diagram) : Cocone (latchingIndex ⋙ F) where
  pt := F.obj star
  ι := { app j := F.map j.obj.hom
         naturality j := isEmptyElim j }

private noncomputable def latchingMap (F : Diagram) : colimit (latchingIndex ⋙ F) ⟶ F.obj star :=
  colimit.desc _ (latchingCocone F)

private noncomputable def relativeLatchingMap {F G : Diagram} (f : F ⟶ G) :
    pushout (latchingMap F) (colimMap (whiskerLeft latchingIndex f)) ⟶ G.obj star :=
  pushout.desc (f.app star) (latchingMap G) (by
    apply colimit.hom_ext
    intro j
    exact isEmptyElim j)

private theorem relativeLatching_mono_iff {F G : Diagram} (f : F ⟶ G) :
    Mono (relativeLatchingMap f) ↔ Mono (f.app star) := by
  have h (D : Diagram) : IsInitial (colimit (latchingIndex ⋙ D)) :=
    (isColimitEquivIsInitialOfIsEmpty _ (colimit.cocone _)).toFun (colimit.isColimit _)
  let e := (h F).uniqueUpToIso (h G)
  have he : colimMap (whiskerLeft latchingIndex f) = e.hom := (h F).hom_ext _ _
  have : IsIso (colimMap (whiskerLeft latchingIndex f)) := he ▸ e.isIso_hom
  let inl := pushout.inl (latchingMap F) (colimMap (whiskerLeft latchingIndex f))
  have : IsIso inl := inferInstance
  have fac : inl ≫ relativeLatchingMap f = f.app star := pushout.inl_desc _ _ _
  rw [← fac]
  exact (mono_comp_iff_of_isIso inl _).symm

/-- Matching objects indexed by the nonidentity outgoing left arrows. -/
private def matchingByArrow : ObjectProperty (Under star) :=
  fun a ↦ reedy.left a.hom ∧ ∀ h : star = a.right, a.hom ≠ eqToHom h

/-- Matching objects indexed by outgoing left arrows with a distinct endpoint. -/
private def matchingByEndpoint : ObjectProperty (Under star) :=
  fun a ↦ reedy.left a.hom ∧ a.right ≠ star

private instance : IsEmpty matchingByEndpoint.FullSubcategory :=
  ⟨fun a ↦ a.property.2 (Subsingleton.elim _ _)⟩

private def firstPositive : matchingByArrow.FullSubcategory :=
  ⟨Under.mk generator, trivial, fun h e ↦ Nat.one_ne_zero (e.trans (eqToHom_toAdd h))⟩

private def firstPositiveIsInitial : IsInitial firstPositive := by
  let arrow (a : matchingByArrow.FullSubcategory) : ℕ := Multiplicative.toAdd a.obj.hom
  have pos (a : matchingByArrow.FullSubcategory) : 0 < arrow a := by
    have h : star = a.obj.right := Subsingleton.elim _ _
    exact Nat.pos_of_ne_zero (fun z ↦ a.property.2 h (z.trans (eqToHom_toAdd h).symm))
  have delta (a : matchingByArrow.FullSubcategory) : arrow a - 1 + 1 = arrow a :=
    Nat.sub_add_cancel (pos a)
  let leg (a : matchingByArrow.FullSubcategory) : firstPositive ⟶ a :=
    ObjectProperty.homMk (Under.homMk (Multiplicative.ofAdd (arrow a - 1)) (delta a))
  apply IsInitial.ofUniqueHom leg
  intro a f
  apply ObjectProperty.hom_ext
  apply Under.UnderMorphism.ext
  have h : Multiplicative.toAdd f.hom.right + 1 = arrow a := Under.w f.hom
  exact Nat.add_right_cancel (h.trans (delta a).symm)

private abbrev matchingIndex (Q : ObjectProperty (Under star)) := Q.ι ⋙ Under.forget star

private abbrev matchingCone (Q : ObjectProperty (Under star)) (F : Diagram) :
    Cone (matchingIndex Q ⋙ F) where
  pt := F.obj star
  π :=
    { app j := F.map j.obj.hom
      naturality i j f := by
        change 𝟙 _ ≫ F.map j.obj.hom = F.map i.obj.hom ≫ F.map f.hom.right
        rw [Category.id_comp, ← F.map_comp, Under.w] }

private noncomputable def matchingMap (Q : ObjectProperty (Under star)) (F : Diagram) :
    F.obj star ⟶ limit (matchingIndex Q ⋙ F) :=
  limit.lift _ (matchingCone Q F)

private noncomputable def relativeMatchingMap (Q : ObjectProperty (Under star))
    {F G : Diagram} (f : F ⟶ G) :
    F.obj star ⟶ pullback (matchingMap Q G) (limMap (whiskerLeft (matchingIndex Q) f)) :=
  pullback.lift (f.app star) (matchingMap Q F) (by
    apply limit.hom_ext
    intro j
    rw [Category.assoc, Category.assoc, limMap_π, ← Category.assoc (matchingMap Q F)]
    unfold matchingMap
    rw [limit.lift_π, limit.lift_π]
    exact (f.naturality j.obj.hom).symm)

private theorem terminalMatching_isIso (Q : ObjectProperty (Under star)) :
    IsIso (matchingMap Q terminalDiagram) := by
  let t : IsTerminal (terminalDiagram.obj star) := Types.isTerminalPUnit
  refine ⟨⟨t.from _, t.hom_ext _ _, ?_⟩⟩
  exact limit.hom_ext (fun j ↦ Types.isTerminalPUnit.hom_ext _ _)

private theorem relativeMatching_epi_iff (Q : ObjectProperty (Under star)) :
    Epi (relativeMatchingMap Q toTerminal) ↔ Epi (matchingMap Q action) := by
  have := terminalMatching_isIso Q
  let snd := pullback.snd (matchingMap Q terminalDiagram)
    (limMap (whiskerLeft (matchingIndex Q) toTerminal))
  have : IsIso snd := inferInstance
  have fac : relativeMatchingMap Q toTerminal ≫ snd = matchingMap Q action :=
    pullback.lift_snd _ _ _
  rw [← fac]
  exact (epi_comp_iff_of_isIso _ snd).symm

private theorem matchingByArrow_epi : Epi (relativeMatchingMap matchingByArrow toTerminal) := by
  apply (relativeMatching_epi_iff _).2
  let π : limit (matchingIndex matchingByArrow ⋙ action) ⟶ Bool :=
    limit.π _ firstPositive
  have : IsIso π := isIso_π_of_isInitial firstPositiveIsInitial _
  have fac : matchingMap matchingByArrow action ≫ π = ↾Bool.not :=
    limit.lift_π _ firstPositive
  apply (epi_comp_iff_of_isIso _ π).1
  rw [fac]
  exact (epi_iff_surjective _).2 (fun b ↦ ⟨!b, Bool.not_not b⟩)

private theorem matchingByEndpoint_epi :
    Epi (relativeMatchingMap matchingByEndpoint toTerminal) := by
  apply (relativeMatching_epi_iff _).2
  apply (epi_iff_surjective _).2
  have h := (isLimitEquivIsTerminalOfIsEmpty _ (limit.cone _)).toFun
    (limit.isLimit (matchingIndex matchingByEndpoint ⋙ action))
  let unique := (Types.isTerminalEquivUnique _).toFun h
  exact fun b ↦ ⟨false, (unique.uniq _).trans (unique.uniq b).symm⟩

private theorem emptyToTerminal_objectwiseMono :
    (cofibrations Type).functorCategory J emptyToTerminal := by
  intro j
  exact (mono_iff_injective _).2 (fun (x : PEmpty) ↦ x.elim)

private theorem emptyToTerminal_printedC :
    cofibrations Type (relativeLatchingMap emptyToTerminal) :=
  (relativeLatching_mono_iff _).2 (emptyToTerminal_objectwiseMono star)

private theorem emptyToTerminal_printedW :
    (weakEquivalences Type).functorCategory J emptyToTerminal :=
  fun _ ↦ trivial

/-- For either reading of the matching category, no model structure can satisfy the
printed conditions (C), (F), and (W). Checking the relative conditions at the sole
object suffices. The contradiction uses the trivial-cofibration lifting axiom. -/
theorem impossible_printedModelCategory (Q : ObjectProperty (Under star))
    (reading : Q = matchingByArrow ∨ Q = matchingByEndpoint) :
    ¬ ∃ M : ModelCategory Diagram, letI := M
      (∀ {X Y : Diagram} (f : X ⟶ Y),
        Cofibration f ↔ cofibrations Type (relativeLatchingMap f)) ∧
      (∀ {X Y : Diagram} (f : X ⟶ Y),
        Fibration f ↔ fibrations Type (relativeMatchingMap Q f)) ∧
      (∀ {X Y : Diagram} (f : X ⟶ Y),
        WeakEquivalence f ↔ (weakEquivalences Type).functorCategory J f) := by
  have hF : Epi (relativeMatchingMap Q toTerminal) := by
    rcases reading with rfl | rfl
    · exact matchingByArrow_epi
    · exact matchingByEndpoint_epi
  rintro ⟨M, C, F, W⟩
  let _ := M
  have := (C emptyToTerminal).2 emptyToTerminal_printedC
  have := (W emptyToTerminal).2 emptyToTerminal_printedW
  have := (F toTerminal).2 hF
  exact noLiftingProperty (ModelCategory.cm4a emptyToTerminal toTerminal)

/-- Condition (F) holds on both readings, while the right lifting criterion for an
injective fibration in A.2.9.22(ii) fails. The distinguished left class is all of J. -/
theorem not_injective_fibration :
    Epi (relativeMatchingMap matchingByArrow toTerminal) ∧
    Epi (relativeMatchingMap matchingByEndpoint toTerminal) ∧
    ¬ ((trivialCofibrations Type).functorCategory J).rlp toTerminal :=
  ⟨matchingByArrow_epi, matchingByEndpoint_epi,
    fun h ↦ noLiftingProperty (h emptyToTerminal
      (fun j ↦ ⟨emptyToTerminal_objectwiseMono j, emptyToTerminal_printedW j⟩))⟩

end SetModel

end ReedyModelCounterexample

end HigherToposTheory.Examples
