module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter6.GeometricPresheafFactorization
import HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

namespace GeometricPresheafFactorizationExamples

open HigherToposTheory.GeometricPresheafFactorization

noncomputable section

private abbrev point := (Δ[0] : SSet.{0})
private abbrev interval := (Δ[1] : SSet.{0})

private def finiteSets : ULift.{1} (Fin 2) ⥤ Type where
  obj n := Fin n.down.val
  map f := ↾Fin.castLE (leOfHom f : _)
  map_id _ := rfl
  map_comp _ _ := rfl

private def finiteNerve : nerve (ULift.{1} (Fin 2)) ⟶ nerve (Type 0) where
  app _ := ↾fun c ↦ c ⋙ finiteSets
  naturality _ _ _ := rfl

/-- A presheaf on the walking arrow whose value changes between the two ends. -/
private def diagram : (SSet.uliftFunctor.{1,0}).obj interval.op ⟶ spaces.{0} :=
  (SSet.uliftFunctor.{1,0}).map (stdSimplex.opIso.{0} ⦋1⦌).hom ≫
    (LeanFormalizations.Quasicategories.uliftStdIso.{0,1} ⦋1⦌).hom ≫ (stdSimplex.isoNerve.{1} 1).hom ≫
    finiteNerve ≫ discreteSpaces

private abbrev source : point ⟶ interval := stdSimplex.δ (1 : Fin 2)
private abbrev target : point ⟶ interval := stdSimplex.δ (0 : Fin 2)

private theorem discrete_empty_ne_point :
    spaces.ofKan (discreteKan (Fin 0)) ≠ spaces.ofKan (discreteKan (Fin 1)) := by
  intro h
  have hK := congrArg spaces.vertexEquiv h
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hK
  have hFin := congrArg (fun X : KanCat.{0} ↦ X.obj.obj (Opposite.op ⦋0⦌)) hK
  exact Fin.elim0 (cast hFin.symm (0 : Fin 1))

/-- Literal restriction sends the same nonconstant presheaf to distinct
presheaves at the two ends of the walking arrow. -/
private theorem restrictions_move :
    let p : (PresheafAmbient.presheaves.{0,1} interval) _⦋0⦌ :=
      ULift.up (functionSpaceVertexEquiv _ _ diagram)
    (restrict.{0,1} source).app (Opposite.op ⦋0⦌) p ≠
      (restrict.{0,1} target).app (Opposite.op ⦋0⦌) p := by
  dsimp only
  rw [restrict_vertex, restrict_vertex]
  intro h
  have hd := (functionSpaceVertexEquiv _ _).injective (ULift.up_injective h)
  let a : ((SSet.uliftFunctor.{1,0}).obj point.op) _⦋0⦌ :=
    ULift.up (SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))
  have he := ConcreteCategory.congr_hom (congr_app hd (Opposite.op ⦋0⦌)) a
  apply discrete_empty_ne_point
  change discreteSpaces.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (Fin 1)) =
    discreteSpaces.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (Fin 0)) at he
  rw [discreteSpaces_vertex, discreteSpaces_vertex] at he
  exact he.symm

private def presheafQuasicategory (C : SSet.{0}) : SmallQuasicategory.{1} :=
  ⟨PresheafAmbient.presheaves.{0,1} C,
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
      (quasicategory_ihom _ _)⟩

/-- The comparison triangle retains the specified restriction as its long
edge. Replacing it by restriction at the other end changes that edge. -/
example :
    let A := presheafQuasicategory interval
    let B := presheafQuasicategory point
    ∃ σ : (Δ[2] : SSet.{2}) ⟶ catInfinity.{1},
      stdSimplex.δ (1 : Fin 3) ≫ σ =
        ((catInfinity.edgeEquiv A B).symm (restrict.{0,1} source)).val ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ ≠
        ((catInfinity.edgeEquiv A B).symm (restrict.{0,1} target)).val := by
  let A := presheafQuasicategory interval
  let B := presheafQuasicategory point
  let g : A.val ⟶ B.val := restrict.{0,1} source
  have hid : 𝟙 A.val ≫ g = g := Category.id_comp g
  have h : AreHomotopic (𝟙 A.val ≫ g) g := hid.symm ▸ AreHomotopic.refl g
  obtain ⟨σ, _, _, hσ⟩ := exists_catInfinity_comparisonTriangle (A := A) (B := A) (C := B) (𝟙 _) g g h
  refine ⟨σ, hσ, fun hwrong ↦ ?_⟩
  have hg : g = restrict.{0,1} target :=
    (catInfinity.edgeEquiv A B).symm.injective (Subtype.ext (hσ.symm.trans hwrong))
  exact restrictions_move (congrArg (fun f : A.val ⟶ B.val ↦
    f.app (Opposite.op ⦋0⦌) (ULift.up (functionSpaceVertexEquiv _ _ diagram))) hg)

/-- At the fixed nonconstant presheaf, the actual unit induces the comparison
into the source restriction, whose endpoint differs from the target restriction. -/
example :
    let p : (PresheafAmbient.presheaves.{0,1} interval) _⦋0⦌ :=
      ULift.up (functionSpaceVertexEquiv _ _ diagram)
    (restrict.{0,1} source).app (Opposite.op ⦋0⦌) p ≠
      (restrict.{0,1} target).app (Opposite.op ⦋0⦌) p ∧
    ∃ η : AdjunctionUnitTransformation (restrictionLeftKan.{0,1} source) (restrict.{0,1} source),
      ∀ x, IsIso (η.geometricHomMap x p) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (restrictionLeftKan_isLeftAdjoint.{0,1} source)
  exact ⟨restrictions_move, η, fun x ↦ η.isIso_geometricHomMap hη x _⟩


/-- The two mates are equivalences even though the restrictions of the
nonconstant target presheaf distinguish the two chosen site maps. -/
example :
    let p : (PresheafAmbient.presheaves.{0,1} interval) _⦋0⦌ :=
      ULift.up (functionSpaceVertexEquiv _ _ diagram)
    (restrict.{0,1} source).app (Opposite.op ⦋0⦌) p ≠
      (restrict.{0,1} target).app (Opposite.op ⦋0⦌) p ∧
        HasInvertibleYonedaRestrictionMate.{0,1} source ∧
          HasInvertibleYonedaRestrictionMate.{0,1} target :=
  ⟨restrictions_move, hasInvertibleYonedaRestrictionMate source,
    hasInvertibleYonedaRestrictionMate target⟩

end

end GeometricPresheafFactorizationExamples
