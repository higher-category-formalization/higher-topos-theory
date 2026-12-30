import HigherToposTheory.Chapter6.PresentableDiagramOvercategories
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresheafPresentability

/-!
# The overcategory of a nonconstant diagram of spaces

The diagram `p : Δ[1] ⟶ spaces` is the inclusion of a two-element set into a three-element set.
A diagram in `spaces_{/p}` is the family of inclusions of the empty set into a singleton, over the
inclusions of `p`. By HTT Proposition 5.5.3.10, `spaces_{/p}` is presentable. The colimit of the
diagram in `spaces_{/p}` lies over a colimit in `spaces`, and its image in the fat overcategory
`spaces^{/p}` is again a colimit.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

namespace HigherToposTheory.Examples.PresentableDiagramOvercategories

noncomputable section

private abbrev I : SSet.{1} := Δ[1]
private abbrev vertex (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private instance : FunctorToTypes.Small.{0} I := fun _ ↦
  small_of_injective stdSimplex.objEquiv.injective

/-- The chain `∅ ⊆ {0} ⊆ {0, 1} ⊆ {0, 1, 2}`. -/
private def finiteChain : ULift.{1} (Fin 4) ⥤ Type where
  obj n := Fin n.down.val
  map f := ↾Fin.castLE (leOfHom f : _)
  map_id _ := rfl
  map_comp _ _ := rfl

private def finiteChainNerve : nerve (ULift.{1} (Fin 4)) ⟶ nerve (Type 0) where
  app _ := ↾fun c ↦ c ⋙ finiteChain
  naturality _ _ _ := rfl

private def joined : simplicialJoin I I ⟶ spaces.{0} :=
  (simplicialJoinStdIso 1 1).hom ≫ (stdSimplex.isoNerve 3).hom ≫ finiteChainNerve ≫
    discreteSpaces

/-- The diagram `{0, 1} ⊆ {0, 1, 2}` in `spaces`. -/
private def p : I ⟶ spaces.{0} := simplicialJoinInr I I ≫ joined

/-- The diagram `∅ ⊆ {0}` in `spaces_{/p}`. -/
private def diagram : I ⟶ simplicialOvercategory p :=
  (simplicialOvercategoryHomEquiv p I).symm ⟨joined, rfl⟩

private theorem projection :
    diagram ≫ simplicialOvercategoryProjection p = simplicialJoinInl I I ≫ joined := by
  rw [simplicialOvercategoryProjection_homEquiv, diagram, Equiv.apply_symm_apply]

private theorem fixedVertex (i : Fin 2) : p.app (op ⦋0⦌) (vertex i) =
    spaces.ofKan (discreteKan (Fin (i.val + 2))) := by
  rw [p, joined, ← Category.assoc, simplicialJoinStdIso_inr]
  change discreteSpaces.app (op ⦋0⦌) (nerveEquiv.symm (Fin (2 + i.val))) = _
  rw [discreteSpaces_vertex, Nat.add_comm]

private theorem projectedVertex (i : Fin 2) :
    (diagram ≫ simplicialOvercategoryProjection p).app (op ⦋0⦌) (vertex i) =
      spaces.ofKan (discreteKan (Fin i.val)) := by
  rw [projection, joined, ← Category.assoc, simplicialJoinStdIso_inl]
  exact discreteSpaces_vertex (Fin i.val)

private theorem discreteFiniteSpace_injective :
    Function.Injective (fun n : ℕ ↦ spaces.ofKan (discreteKan (Fin n))) := by
  intro a b h
  have hKan := congrArg spaces.vertexEquiv h
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hKan
  have hFin : Fin a = Fin b := congrArg (fun X : KanCat.{0} ↦ X.obj.obj (op ⦋0⦌)) hKan
  simpa only [Fintype.card_fin] using Fintype.card_congr (Equiv.cast hFin)

/-- The diagram `p` is not constant, `spaces_{/p}` is presentable, and the nonconstant diagram
`∅ ⊆ {0}` in `spaces_{/p}` has a colimit lying over a colimit in `spaces`, whose image in the fat
overcategory `spaces^{/p}` is also a colimit. -/
example : p.app (op ⦋0⦌) (vertex 0) ≠ p.app (op ⦋0⦌) (vertex 1) ∧
    IsPresentableQuasicategory.{0, 1} (simplicialOvercategory p) ∧
    ∃ c : simplicialRightCone I ⟶ simplicialOvercategory p,
      simplicialRightConeDiagram.app I ≫ c = diagram ∧ IsColimitDiagram c ∧
      IsColimitDiagram (c ≫ simplicialOvercategoryProjection p) ∧
      IsColimitDiagram (c ≫ fatOvercategoryComparison p) ∧
      ((simplicialRightConeDiagram.app I ≫ c) ≫ simplicialOvercategoryProjection p).app
          (op ⦋0⦌) (vertex 0) ≠
        ((simplicialRightConeDiagram.app I ≫ c) ≫ simplicialOvercategoryProjection p).app
          (op ⦋0⦌) (vertex 1) := by
  have hSpaces := isPresentableQuasicategory_spaces.{0}
  obtain ⟨c, hc, hColim, hProjection⟩ :=
    exists_isColimitDiagram_simplicialOvercategory hSpaces.2 p diagram
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : (fatOvercategory p).Quasicategory := quasicategory_fatOvercategory p
  refine ⟨?_, hSpaces.simplicialOvercategory_of_small p, c, hc, hColim, hProjection,
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences_fatOvercategoryComparison p) c).2 hColim, ?_⟩
  · rw [fixedVertex, fixedVertex]
    exact fun h ↦ (by decide : (2 : ℕ) ≠ 3) (discreteFiniteSpace_injective h)
  · rw [hc, projectedVertex, projectedVertex]
    exact fun h ↦ (by decide : (0 : ℕ) ≠ 1) (discreteFiniteSpace_injective h)

/-- The same overcategory is presentable with accessibility in the sense of HTT Definition 5.4.2.1.
-/
example : IsIndAccessible.{0} (simplicialOvercategory p) ∧
    AdmitsSmallColimits.{0, 1} (simplicialOvercategory p) :=
  isIndAccessible_and_admitsSmallColimits_simplicialOvercategory
    isIndAccessible_and_admitsSmallColimits_spaces p

end

end HigherToposTheory.Examples.PresentableDiagramOvercategories
