module

import HigherToposTheory.Chapter1.SimplicialCategoryFilteredColimits
import HigherToposTheory.Chapter1.CoherentRealization

open CategoryTheory Limits Opposite
open scoped Simplicial

open HigherToposTheory HigherToposTheory.SimplicialCategoryFilteredColimits
open LeanFormalizations.Quasicategories.RightMappingComparison

noncomputable section

attribute [local instance] enrichedFunctorCategory

private def initialFaces : ℕ ⥤ SimplexCategory where
  obj n := ⦋n⦌
  map f := SimplexCategory.Hom.mk
    (Fin.castLEOrderEmb (Nat.succ_le_succ (leOfHom f))).toOrderHom
  map_id _ := by
    apply SimplexCategory.Hom.ext'
    ext i
    rfl
  map_comp _ _ := by
    apply SimplexCategory.Hom.ext'
    ext i
    rfl

private abbrev stages : ℕ ⥤ SCat.{0} :=
  initialFaces ⋙ SSet.stdSimplex ⋙ coherentRealization

private theorem stages_injective : InjectiveOnObjects stages := by
  unfold InjectiveOnObjects
  intro n m f x y h
  let g := SSet.stdSimplex.{0}.map (initialFaces.map f)
  have hg : Function.Injective (g.app (op ⦋0⦌)) := by
    intro a b e
    obtain ⟨a, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective a
    obtain ⟨b, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b
    change ((SSet.stdSimplex.map (initialFaces.map f)).app _)
        (SSet.stdSimplex.objEquiv.symm a) =
      ((SSet.stdSimplex.map (initialFaces.map f)).app _) (SSet.stdSimplex.objEquiv.symm b) at e
    rw [← SSet.stdSimplex.objEquiv_symm_comp, ← SSet.stdSimplex.objEquiv_symm_comp] at e
    have e' := SSet.stdSimplex.objEquiv.symm.injective e
    congr 1
    apply SimplexCategory.Hom.ext'
    ext i
    exact congrArg Fin.val ((Fin.castLEOrderEmb (Nat.succ_le_succ (leOfHom f))).injective
      (congrArg (fun u : ⦋0⦌ ⟶ ⦋m⦌ ↦ u.toOrderHom i) e'))
  obtain ⟨a, rfl⟩ := coherentRealization_vertex_surjective _ x
  obtain ⟨b, rfl⟩ := coherentRealization_vertex_surjective _ y
  change (coherentRealization.map g).obj (vertex coherentRealization coherentRealizationObjectsIso a) =
    (coherentRealization.map g).obj (vertex coherentRealization coherentRealizationObjectsIso b) at h
  erw [vertex_map coherentRealization coherentRealizationObjectsIso g a,
    vertex_map coherentRealization coherentRealizationObjectsIso g b] at h
  exact congrArg (vertex coherentRealization coherentRealizationObjectsIso)
    (hg ((injective_of_mono (coherentRealizationObjectsIso.inv.app _) h)))

private abbrev arrowEndpoint (i : Fin 2) : stages.obj 1 :=
  vertex coherentRealization coherentRealizationObjectsIso (SSet.stdSimplex.obj₀Equiv.symm i)

/-- The endpoints of the original walking arrow remain distinct in the increasing
sequence of realized standard simplices, and the Hom between them has the tail
of the actual enriched Hom diagram as its colimit. -/
example :
    objι stages 1 (arrowEndpoint 0) ≠ objι stages 1 (arrowEndpoint 1) ∧
    Nonempty (IsColimit (tailHomCocone stages stages_injective
      (filteredCocone stages stages_injective) (arrowEndpoint 0) (arrowEndpoint 1))) := by
  constructor
  · intro h
    have e := injective_objι stages stages_injective 1 h
    have e' := injective_of_mono (coherentRealizationObjectsIso.inv.app (SSet.stdSimplex.obj ⦋1⦌)) e
    exact (by decide : (0 : Fin 2) ≠ 1) (SSet.stdSimplex.obj₀Equiv.symm.injective e')
  · exact ⟨isColimitTailHomCocone stages stages_injective _
      (isColimitFilteredCocone stages stages_injective) _ _⟩

/-- Use an index with incomparable stages. The diagram includes each realized
standard simplex as an initial face when either coordinate grows. -/
private def sumStage : ℕ × ℕ ⥤ ℕ where
  obj p := p.1 + p.2
  map f := homOfLE (Nat.add_le_add (leOfHom f.1) (leOfHom f.2))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private abbrev grid : ℕ × ℕ ⥤ SCat.{0} := sumStage ⋙ stages

private theorem grid_injective : InjectiveOnObjects grid := by
  intro i j f
  exact stages_injective (sumStage.map f)

example :
    Nonempty (IsColimit (tailHomCocone grid grid_injective
      (filteredCocone grid grid_injective) (n := (1, 0)) (arrowEndpoint 0) (arrowEndpoint 1))) :=
  ⟨isColimitTailHomCocone grid grid_injective _
    (isColimitFilteredCocone grid grid_injective) _ _⟩
