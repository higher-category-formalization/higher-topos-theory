module

import all Examples.ModelStructureChange
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter5.SimplicialQuillenEquivalenceChains

/-!
Three simplicial model structures in which every morphism is a weak equivalence are joined by a
chain of simplicial Quillen equivalences: the walking arrow with all morphisms as cofibrations, the
same category with only the isomorphisms as cofibrations, and the category `false ⟶ true` with all
morphisms as cofibrations. The first step points backwards. The middle category is the source of
both left adjoints and has an object which is not cofibrant, so HTT Corollary A.3.1.12 does not
apply to either step.

The walking arrow with only the isomorphisms as weak equivalences is not joined to these categories
by any chain, since its underlying ∞-category has two objects which are not equivalent.
-/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits
open MonoidalCategory Opposite SSet
open HigherToposTheory.ModelStructureChange
open HigherToposTheory.SplitUniverseQuillen (BifibrantCategory Bifibrant)
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false

private local instance : ModelCategory (Underlying (Fin 2)) := allFibrant _
private local instance : ModelCategory (Underlying Bool) := allCofibrant _

private theorem boolModel : IsSimplicialModelCategory.{0} (Underlying Bool) :=
  ⟨tensorCotensor (P := Bool), fun _ _ _ _ _ _ _ _ ↦ ⟨trivial⟩,
    fun _ _ _ _ _ _ _ _ _ ↦ ⟨trivial, trivial⟩⟩

/-- The walking arrow, all morphisms are cofibrations and weak equivalences. -/
private abbrev manyCat : SimplicialModelCat.{0, 0} := ⟨WithModel Arrow₂ many, manyModel⟩

/-- The walking arrow, all morphisms are fibrations and weak equivalences. -/
private abbrev fewCat : SimplicialModelCat.{0, 0} := ⟨Arrow₂, fewModel⟩

/-- The category `false ⟶ true`, all morphisms are cofibrations and weak equivalences. -/
private abbrev boolCat : SimplicialModelCat.{0, 0} := ⟨Disc Bool, boolModel⟩

/-- The walking arrow, all morphisms are cofibrations and fibrations. -/
private abbrev trivialCat : SimplicialModelCat.{0, 0} where
  carrier := Arrow₂
  model := trivialModelStructure _
  isSimplicial := latticeModel (P := Fin 2)

private theorem few_many : fewCat.IsQuillenEquivalentTo manyCat :=
  ⟨_, _, _, isQuillenAdjunction (C := Arrow₂) (I := many) (fun _ _ _ _ ↦ trivial) rfl,
    ⟨ModelStructureChange.enrichedAdjunction Arrow₂ many⟩,
    isEquivalence_leftDerived (C := Arrow₂) (I := many) (fun _ _ _ _ ↦ trivial) rfl⟩

private theorem few_bool : fewCat.IsQuillenEquivalentTo boolCat :=
  ⟨left, right, ordinaryAdj, quillen, ⟨_root_.enrichedAdjunction⟩,
    quillen.left_isEquivalence_iff_criterion.2 fun _ _ _ _ _ ↦
      ⟨fun _ ↦ ⟨trivial⟩, fun _ ↦ ⟨trivial⟩⟩⟩

private theorem many_bool : manyCat.IsJoinedTo boolCat :=
  .trans _ fewCat _ (.symm _ _ few_many.isJoinedTo) few_bool.isJoinedTo

/-- Corollary A.3.1.12 does not apply to a left adjoint with source `fewCat`. -/
example : ¬ ∀ x : Underlying (Fin 2), IsCofibrant x := by
  intro h
  have h₁ : (1 : Fin 2) = 0 := eq_zero ⟨(1 : Fin 2), h _, ⟨trivial⟩⟩
  exact absurd h₁ (by decide)

private theorem bool_eq_true (y : BifibrantCategory (Disc Bool)) :
    (show Bool from y.val) = true := by
  let b : Underlying Bool := y.val
  have h : IsIso (terminal.from b) := y.property.2.1
  have h₁ : under (⊤_ (Underlying Bool)) ≤ under b :=
    leOfHom ((original Bool).map (inv (terminal.from b)))
  have h₂ : true ≤ under (⊤_ (Underlying Bool)) :=
    leOfHom ((original Bool).map (terminal.from ((originalInverse Bool).obj true)))
  exact le_antisymm le_top (h₂.trans h₁)

/-- The chain gives an equivalence, which sends the object `1` to the object `true`. -/
example : ∃ f : manyCat.bifibrantNerve ⟶ boolCat.bifibrantNerve, categoricalEquivalences f ∧
    ∀ x, (show Bool from (simplicialNerveVertexEquiv _ (f.app (op ⦋0⦌) x)).val) = true := by
  obtain ⟨f, hf⟩ := many_bool.exists_categoricalEquivalence
  exact ⟨f, hf, fun x ↦ bool_eq_true _⟩

/-- The weak equivalences matter: no chain joins `fewCat` to `trivialCat`. -/
example : ¬ fewCat.IsJoinedTo trivialCat := by
  intro h
  obtain ⟨f, hf⟩ := h.exists_categoricalEquivalence
  have hE : (mapHomotopyCategory f).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).2
      hf).isEquivalence_mapHomotopyCategory
  -- All vertices of the source are equal, so all objects of the target are isomorphic.
  have hs (a b : fewCat.bifibrantNerve _⦋0⦌) : a = b :=
    (simplicialNerveVertexEquiv _).injective
      (Subtype.ext ((eq_zero _).trans (eq_zero _).symm))
  have hi (a b : trivialCat.bifibrantNerve.HomotopyCategory) : Nonempty (a ≅ b) := by
    let F := mapHomotopyCategory f
    have h : F.objPreimage a = F.objPreimage b := HomotopyCategory.objEquiv.injective (hs _ _)
    exact ⟨(F.objObjPreimageIso a).symm ≪≫ eqToIso (congrArg F.obj h) ≪≫ F.objObjPreimageIso b⟩
  let : ModelCategory (Underlying (Fin 2)) := trivialModelStructure _
  let v (i : Fin 2) : trivialCat.bifibrantNerve.HomotopyCategory := HomotopyCategory.mk
    ((simplicialNerveVertexEquiv _).symm
      (bifibrantObject (P := Fin 2) ((originalInverse (Fin 2)).obj i)))
  obtain ⟨e⟩ := hi (v 0) (v 1)
  have h₁ : (0 : Fin 2) = 1 := eq_of_localized_iso (P := Fin 2)
    (x := (originalInverse (Fin 2)).obj 0) (y := (originalInverse (Fin 2)).obj 1)
    ((bifibrantNerveToLocalization (C := Disc (Fin 2)) (latticeModel (P := Fin 2))).mapIso e)
  exact absurd h₁ (by decide)
