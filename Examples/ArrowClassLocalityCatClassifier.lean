module

public import HigherToposTheory.Chapter6.ArrowClassLocalityCatClassifier
public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.PresheafPresentability
public import HigherToposTheory.Chapter6.SpacesUniversalColimits

/-!
# Examples for HTT Lemma 6.1.3.7: The `Cat_∞` classifier and three-way equivalence

Concrete positive and negative witnesses in the non-trivial presentable ∞-category `spaces.{0}`
(which admits universal small colimits and contains non-equivalent objects `∅` and `Δ⁰`):

1. **All morphisms (`Set.univ`)**: local, so HTT Lemma 6.1.3.7 yields both a small-colimit-preserving
   `catInfinity.{1}.op`-classifier and a small-limit-preserving `catInfinity.{1}`-classifier for
   `O_{spaces} ⟶ spaces`, as well as a small-colimit-preserving `spaces.{1}.op`-classifier for the
   core right fibration.
2. **Equivalences (`equivalenceArrows spaces.{0}`)**: strictly smaller than `Set.univ` (witnessed
   by the non-equivalence `∅ ⟶ *` in `spaces.{0}`), yet still local, so HTT Lemma 6.1.3.7 yields
   small-colimit-preserving `catInfinity.{1}.op`-classifiers and small-limit-preserving
   `catInfinity.{1}`-classifiers for `O_{spaces}^{eq} ⟶ spaces`.
3. **Non-example (`∅`)**: the empty class of morphisms in `spaces.{0}` is vacuously pullback-stable
   and its Cartesian fibration `O_{spaces}^∅ ⟶ spaces` admits a `catInfinity.{1}.op`-classifier,
   but it fails stability under empty coproducts (`id_∅ ∉ ∅`). Hence by HTT Lemma 6.1.3.7, no
   `catInfinity.{1}.op`-classifier of `O_{spaces}^∅ ⟶ spaces` preserves small colimits, no
   `catInfinity.{1}`-classifier preserves small limits, and `arrowClassPresheaf ∅` does not
   preserve small limits.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.BicartesianDualClassification
open HigherToposTheory.LocalMorphismClasses (equivalenceArrows isLocalMorphismClass_univ_spaces)
open scoped Simplicial

namespace HigherToposTheory.Examples.ArrowClassLocalityCatClassifier

noncomputable section

private theorem presentable_spaces : IsPresentableQuasicategory.{0, 1} spaces.{0} :=
  isPresentableQuasicategory_spaces.{0}

private theorem universal_spaces : HasSmallUniversalColimits.{1, 0} spaces.{0} :=
  fun K _ ↦ @spaces_hasSmallUniversalColimits_original.{0} K _

private theorem local_equivalences :
    LocalMorphismClasses.IsLocalMorphismClass.{1, 0} (equivalenceArrows spaces.{0}) :=
  LocalMorphismClasses.isLocalMorphismClass_equivalenceArrows spaces.{0}

private theorem empty_pullbackStable :
    IsPullbackStableArrowClass (∅ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0})) :=
  fun _ _ h ↦ h.elim

set_option backward.isDefEq.respectTransparency false in
private theorem empty_not_coproductStable :
    ¬ LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass.{1, 0}
      (∅ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0})) := by
  intro ⟨hCoprod, _⟩
  let K : SSet.{1} := nerve (Discrete PEmpty.{2})
  have hEmptyK (d : SimplexCategoryᵒᵖ) : IsEmpty (K.obj d) :=
    ⟨fun s ↦ (s.obj 0).as.elim⟩
  have hK : FunctorToTypes.Small.{0} K := fun d ↦
    let : IsEmpty (K.obj d) := hEmptyK d
    ⟨⟨PEmpty.{1}, ⟨Equiv.equivOfIsEmpty _ _⟩⟩⟩
  have hSmallI : Small.{0} PEmpty.{2} := ⟨⟨PEmpty.{1}, ⟨Equiv.equivOfIsEmpty _ _⟩⟩⟩
  let d : K ⟶ spaces.{0} :=
    SSet.const (spaces.vertexEquiv.symm (discreteKan PUnit.{1}))
  obtain ⟨q, -, hq⟩ := @presentable_spaces.2 K hK d
  let constArrow : spaces.{0} ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
    MonoidalClosed.curry (snd (Δ[1] : SSet.{1}) spaces.{0})
  have hEnd (j : Fin 2) : constArrow ≫ LeanFormalizations.Quasicategories.arrowEndpoint spaces.{0} j =
      𝟙 spaces.{0} := by
    rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
    exact CartesianMonoidalCategory.lift_snd _ _
  let α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} := q ≫ constArrow
  have h0 : IsColimitDiagram (α ≫ LeanFormalizations.Quasicategories.arrowEndpoint spaces.{0} 0) := by
    change IsColimitDiagram ((q ≫ constArrow) ≫ _)
    rwa [Category.assoc, hEnd 0, Category.comp_id]
  have h1 : IsColimitDiagram (α ≫ LeanFormalizations.Quasicategories.arrowEndpoint spaces.{0} 1) := by
    change IsColimitDiagram ((q ≫ constArrow) ≫ _)
    rwa [Category.assoc, hEnd 1, Category.comp_id]
  exact @hCoprod PEmpty.{2} hSmallI α h0 h1 (fun i ↦ i.elim)

private theorem exists_hom_of_spacesHomotopyHom {x y : spaces.{0}.HomotopyCategory}
    (φ : x ⟶ y) :
    Nonempty ((spaces.vertexEquiv (HomotopyCategory.objEquiv x)).obj ⟶
      (spaces.vertexEquiv (HomotopyCategory.objEquiv y)).obj) := by
  induction φ using SSet.HomotopyCategory.hom_rec with
  | @homMk x₀ y₀ e =>
    exact ⟨(spacesHom e).hom⟩
  | @comp x₀ y₀ z₀ f g hf hg =>
    exact ⟨hf.some ≫ hg.some⟩

/-- `equivalenceArrows spaces.{0}` is strictly smaller than `Set.univ`: the unique map `∅ ⟶ *`
between discrete Kan complexes is not an equivalence in `spaces.{0}`. -/
theorem equivalenceArrows_spaces_ne_univ :
    equivalenceArrows spaces.{0} ≠ Set.univ := by
  intro hEq
  let E : KanCat.{0} := discreteKan PEmpty.{1}
  let P : KanCat.{0} := discreteKan PUnit.{1}
  let f : E ⟶ P := discreteKanFunctor.map (TypeCat.ofHom fun x : PEmpty.{1} ↦ x.elim)
  let e := spacesEdgeOfHom f
  let arr : (Δ[1] : SSet.{1}) ⟶ spaces.{0} := SSet.yonedaEquiv.symm e.edge
  have hMem : arr ∈ equivalenceArrows spaces.{0} := by
    rw [hEq]; trivial
  have hIso : IsIso (HomotopyCategory.homMk (Edge.mk' e.edge)) := by
    change IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)))) at hMem
    rwa [Equiv.apply_symm_apply] at hMem
  have ⟨g⟩ := exists_hom_of_spacesHomotopyHom (inv (HomotopyCategory.homMk (Edge.mk' e.edge)))
  have hSrc : HomotopyCategory.objEquiv
      (HomotopyCategory.mk (spaces.{0}.δ (0 : Fin 2) e.edge)) = spaces.vertexEquiv.symm P :=
    e.tgt_eq
  have hTgt : HomotopyCategory.objEquiv
      (HomotopyCategory.mk (spaces.{0}.δ (1 : Fin 2) e.edge)) = spaces.vertexEquiv.symm E :=
    e.src_eq
  have hP : (spaces.vertexEquiv (HomotopyCategory.objEquiv
      (HomotopyCategory.mk (spaces.{0}.δ (0 : Fin 2) e.edge)))).obj = P.obj := by
    rw [hSrc, Equiv.apply_symm_apply]
  have hE : (spaces.vertexEquiv (HomotopyCategory.objEquiv
      (HomotopyCategory.mk (spaces.{0}.δ (1 : Fin 2) e.edge)))).obj = E.obj := by
    rw [hTgt, Equiv.apply_symm_apply]
  let g' : P.obj ⟶ E.obj := eqToHom hP.symm ≫ g ≫ eqToHom hE
  exact (g'.app (op ⦋0⦌) PUnit.unit).elim

/-- **Positive moving witness 1 (`Set.univ` in `spaces.{0}`):** the class of all morphisms is
local, so HTT Lemma 6.1.3.7 supplies both a small-colimit-preserving `catInfinity.{1}.op`-classifier
and a small-limit-preserving `catInfinity.{1}`-classifier for `O_{spaces} ⟶ spaces`. -/
theorem spaces_univ_catClassifier_preservesLimits :
    (∃ f : (SSet.uliftFunctor.{2, 1}).obj spaces.{0} ⟶ catInfinity.{1}.op,
        ClassifiesAsCartesian
            (arrowClassTarget (Set.univ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0}))) f ∧
          PresheafAmbient.PreservesSmallColimits.{0, 2} f) ∧
      (∃ F : (SSet.uliftFunctor.{2, 1}).obj spaces.{0}.op ⟶ catInfinity.{1},
        ClassifiesAsCartesian
            (arrowClassTarget (Set.univ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0})))
            (catClassifierOfOpposite (X := (SSet.uliftFunctor.{2, 1}).obj spaces.{0}) F) ∧
          PreservesSmallLimits.{0, 2} F) := by
  have hp := arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits universal_spaces
  have h3 := (LocalMorphismClasses.isLocalMorphismClass_iff_coproductAndPushoutDescent
    hp presentable_spaces.2 universal_spaces Set.univ).1 isLocalMorphismClass_univ_spaces.{0}
  exact ⟨((arrowClassLocality_tfae_of_isPresentable presentable_spaces universal_spaces
      isLocalMorphismClass_univ_spaces.{0}.1).out 1 3).2 h3.2,
    ((arrowClassLocality_limit_tfae.{0, 1} presentable_spaces.2 universal_spaces
      isLocalMorphismClass_univ_spaces.{0}.1).out 1 3).2 h3.2⟩

/-- **Positive moving witness 2 (`equivalenceArrows spaces.{0}`):** a strictly proper local class
(`equivalenceArrows spaces.{0} ≠ Set.univ`) whose Cartesian fibration `O_{spaces}^{eq} ⟶ spaces`
likewise admits both a small-colimit-preserving `catInfinity.{1}.op`-classifier and a
small-limit-preserving `catInfinity.{1}`-classifier. -/
theorem spaces_equivalences_catClassifier_preservesLimits :
    equivalenceArrows spaces.{0} ≠ Set.univ ∧
      (∃ f : (SSet.uliftFunctor.{2, 1}).obj spaces.{0} ⟶ catInfinity.{1}.op,
        ClassifiesAsCartesian (arrowClassTarget (equivalenceArrows spaces.{0})) f ∧
          PresheafAmbient.PreservesSmallColimits.{0, 2} f) ∧
      (∃ F : (SSet.uliftFunctor.{2, 1}).obj spaces.{0}.op ⟶ catInfinity.{1},
        ClassifiesAsCartesian (arrowClassTarget (equivalenceArrows spaces.{0}))
            (catClassifierOfOpposite (X := (SSet.uliftFunctor.{2, 1}).obj spaces.{0}) F) ∧
          PreservesSmallLimits.{0, 2} F) := by
  have hp := arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits universal_spaces
  have h3 := (LocalMorphismClasses.isLocalMorphismClass_iff_coproductAndPushoutDescent
    hp presentable_spaces.2 universal_spaces (equivalenceArrows spaces.{0})).1 local_equivalences
  exact ⟨equivalenceArrows_spaces_ne_univ,
    ((arrowClassLocality_tfae_of_isPresentable presentable_spaces universal_spaces
      local_equivalences.1).out 1 3).2 h3.2,
    ((arrowClassLocality_limit_tfae.{0, 1} presentable_spaces.2 universal_spaces
      local_equivalences.1).out 1 3).2 h3.2⟩

/-- **Negative witness (`∅` in `spaces.{0}`):** the empty class of morphisms is pullback-stable and
its Cartesian fibration `O_{spaces}^∅ ⟶ spaces` admits a `catInfinity.{1}.op`-classifier, but no
classifier of `O_{spaces}^∅ ⟶ spaces` preserves small colimits (or limits in the opposite variance),
and `arrowClassPresheaf ∅` fails to preserve small limits. -/
theorem spaces_empty_catClassifier_not_preservesLimits :
    (∃ f : (SSet.uliftFunctor.{2, 1}).obj spaces.{0} ⟶ catInfinity.{1}.op,
        ClassifiesAsCartesian
          (arrowClassTarget (∅ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0}))) f) ∧
      ¬ (∃ f : (SSet.uliftFunctor.{2, 1}).obj spaces.{0} ⟶ catInfinity.{1}.op,
        ClassifiesAsCartesian
            (arrowClassTarget (∅ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0}))) f ∧
          PresheafAmbient.PreservesSmallColimits.{0, 2} f) ∧
      ¬ (∃ F : (SSet.uliftFunctor.{2, 1}).obj spaces.{0}.op ⟶ catInfinity.{1},
        ClassifiesAsCartesian
            (arrowClassTarget (∅ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0})))
            (catClassifierOfOpposite (X := (SSet.uliftFunctor.{2, 1}).obj spaces.{0}) F) ∧
          PreservesSmallLimits.{0, 2} F) ∧
      ¬ PreservesSmallLimits.{0, 2}
          (arrowClassPresheaf (∅ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0}))) := by
  have hp := arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits universal_spaces
  have hPull := isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp
  have hpS := isCartesianFibration_arrowClassTarget empty_pullbackStable hPull
  refine ⟨exists_classifiesAsCartesian hpS, ?_, ?_, ?_⟩
  · intro h1
    exact empty_not_coproductStable
      (((arrowClassLocality_tfae_of_isPresentable presentable_spaces universal_spaces
        empty_pullbackStable).out 1 3).1 h1)
  · intro h1
    exact empty_not_coproductStable
      (((arrowClassLocality_limit_tfae.{0, 1} presentable_spaces.2 universal_spaces
        empty_pullbackStable).out 1 3).1 h1)
  · intro h2
    have h23 := (arrowClassLocality_limit_tfae.{0, 1} presentable_spaces.2 universal_spaces
      empty_pullbackStable).out 2 3
    exact empty_not_coproductStable (h23.1 h2)

end

end HigherToposTheory.Examples.ArrowClassLocalityCatClassifier
