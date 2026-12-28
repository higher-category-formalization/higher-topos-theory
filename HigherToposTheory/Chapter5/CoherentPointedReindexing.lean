module

public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import HigherToposTheory.Chapter5.KappaCofinalUndercategories
public import HigherToposTheory.Chapter2.CartesianFiberSequences
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-! Prepending a chosen point on the actual coherent undercategory. -/

@[expose] public section

open CategoryTheory Limits SSet
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

namespace HigherToposTheory.CoherentPointedReindexing

universe u

noncomputable section

variable {I : SSet.{u + 1}} (F : I ⟶ spaces.{u})
  (v : (Δ[0] : SSet.{u + 1}) ⟶ I)

/-- The chosen point, as the join edge from the Book's one-point space to the value at `v`. -/
structure Basepoint where
  edge : simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ spaces.{u}
  source : simplicialJoinInl _ _ ≫ edge = onePointSpaceVertex
  target : simplicialJoinInr _ _ ≫ edge = v ≫ F

variable {F v} (p : Basepoint F v)

abbrev forgetSource : simplicialUndercategory p.edge ⟶ simplicialUndercategory (v ≫ F) :=
  simplicialUndercategoryJoinRightRestrict p.edge p.target

abbrev retainSource : simplicialUndercategory p.edge ⟶
    simplicialUndercategory (onePointSpaceVertex.{u}) :=
  simplicialUndercategoryChange p.edge (simplicialJoinInl _ _) (𝟙 _)
    (by simpa only [Category.comp_id] using p.source)

/-- A lift retains the whole join with the chosen edge, including its compositional triangles. -/
structure Lift where
  map : simplicialUndercategory v ⟶ simplicialUndercategory p.edge
  over : map ≫ forgetSource p = simplicialUndercategoryPostcomp v F

theorem forgetSource_trivialKanFibration :
    trivialKanFibrations (forgetSource p) :=
  trivialKanFibrations_simplicialUndercategoryJoinRightRestrict _ p.target
    (isWeaklyContractible_stdSimplex ⦋0⦌)

/-- Lift postcomposition along `F` through the trivial Kan fibration of undercategories. -/
def lift : Lift p :=
  let h := exists_section_of_trivialKanFibrations (forgetSource_trivialKanFibration p)
  ⟨simplicialUndercategoryPostcomp v F ≫ h.choose,
    by rw [Category.assoc, h.choose_spec, Category.comp_id]⟩

def pointedDiagram (l : Lift p := lift p) :
    simplicialUndercategory v ⟶ simplicialUndercategory (onePointSpaceVertex.{u}) :=
  l.map ≫ retainSource p

theorem pointedDiagram_projection (l : Lift p) :
    pointedDiagram p l ≫ pointedSpacesProjection = simplicialUndercategoryProjection v ≫ F := by
  unfold pointedDiagram
  rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id]
  have h := congrArg (· ≫ simplicialUndercategoryProjection (v ≫ F)) l.over
  rw [Category.assoc, simplicialUndercategoryChange_projection,
    simplicialUndercategoryChange_projection, Category.comp_id] at h
  exact h

/-- A compatible lift at one actual refinement can be kept exactly in the global lift. -/
theorem exists_lift_at (r : (Δ[0] : SSet.{u + 1}) ⟶ simplicialUndercategory v)
    (t : (Δ[0] : SSet.{u + 1}) ⟶ simplicialUndercategory p.edge)
    (ht : t ≫ forgetSource p = r ≫ simplicialUndercategoryPostcomp v F) :
    ∃ l : Lift p, r ≫ l.map = t := by
  let : Mono r := stdSimplex.isTerminalObj₀.mono_from r
  have hf : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (forgetSource p) := by
    rw [SSet.rlp_monomorphisms]
    exact forgetSource_trivialKanFibration p
  have := hf _ (MorphismProperty.monomorphisms.infer_property r)
  let sq : CommSq t r (forgetSource p) (simplicialUndercategoryPostcomp v F) := ⟨ht⟩
  exact ⟨⟨sq.lift, sq.fac_right⟩, sq.fac_left⟩

/-- Restrict a joined family to the source of the prefixed edge. -/
theorem pointedDiagram_readback (l : Lift p) {K : SSet.{u + 1}}
    (r : K ⟶ simplicialUndercategory v) :
    (simplicialUndercategoryHomEquiv onePointSpaceVertex K (r ≫ pointedDiagram p l)).val =
      simplicialJoinBifunctor.map (simplicialJoinInl _ _ ×ₘ 𝟙 K) ≫
        (simplicialUndercategoryHomEquiv p.edge K (r ≫ l.map)).val := by
  rw [pointedDiagram, ← Category.assoc, retainSource, simplicialUndercategoryHomEquiv_change,
    Category.comp_id]

/-- The other restriction of the same joined family is exactly the original coefficient family. -/
theorem lifted_refinement_readback (l : Lift p) {K : SSet.{u + 1}}
    (r : K ⟶ simplicialUndercategory v) :
    simplicialJoinBifunctor.map (simplicialJoinInr _ _ ×ₘ 𝟙 K) ≫
        (simplicialUndercategoryHomEquiv p.edge K (r ≫ l.map)).val =
      (simplicialUndercategoryHomEquiv v K r).val ≫ F := by
  have h : (r ≫ l.map) ≫ forgetSource p = r ≫ simplicialUndercategoryPostcomp v F := by
    rw [Category.assoc, l.over]
  have hr := congrArg (fun t ↦ (simplicialUndercategoryHomEquiv (v ≫ F) K t).val) h
  rw [simplicialUndercategoryHomEquiv_postcomp, forgetSource,
    simplicialUndercategoryHomEquiv_change, Category.comp_id] at hr
  exact hr

end

end HigherToposTheory.CoherentPointedReindexing
