module

public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# The edges of the unit of a reflective subcategory

Let `L` be left adjoint to the inclusion of a full subcategory of an ∞-category `X`. The unit is a
transformation from the identity of `X` to `L`, given by a cylinder `X × Δ¹ ⟶ X`. Its edge at an
object `x` is a morphism from `x` to its reflection. We record the two properties used to extend
functors along `L`: the objects of the subcategory see this edge as an equivalence, and `L` carries
it to an equivalence.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

local notation "ho" => SSet.HomotopyCategory.homMk
local notation "preHom" => eHomWhiskerRight SimplicialGeometricHomotopyCategory

set_option backward.isDefEq.respectTransparency false

/-- The unit of a reflective subcategory, as a cylinder. Its edges are inverted by the objects of
the subcategory and by the reflector. -/
theorem IsQuasicategoryLeftAdjoint.exists_unitCylinder {X : SSet.{u}} [X.Quasicategory]
    {P : ObjectProperty X.HomotopyCategory} {L : X ⟶ (fullSubcategory X P : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X P).ι) :
    ∃ H : X ⊗ (Δ[1] : SSet.{u}) ⟶ X, ι₀ ≫ H = 𝟙 X ∧ ι₁ ≫ H = L ≫ (fullSubcategory X P).ι ∧
      ∀ x : X _⦋0⦌, lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H ∈ arrowsInvertedBy P ∧
        IsEquivalenceEdge ((lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H) ≫ L) := by
  let : (fullSubcategory X P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let i := (fullSubcategory X P).ι
  have hi : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
  have hu := (unit_iff_isIso_preHom hi η).1 hη
  refine ⟨η.h, η.h₀, η.h₁, fun x ↦ ?_⟩
  have he : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ η.h =
      SSet.yonedaEquiv.symm (η.component x).edge := (η.component_yoneda x).symm
  rw [he]
  constructor
  · refine ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P _).1
      ((isLocalizationMorphism_iff_isIso_precompose_edge P (η.component x)).2
        ⟨?_, fun z hz ↦ ?_⟩)).2
    · exact (mem_fullSubcategory_obj_zero P _).1 (L.app (op ⦋0⦌) x).property
    · exact hu x ⟨z, (mem_fullSubcategory_obj_zero P _).2 hz⟩
  · let lx := (L ≫ i).app (op ⦋0⦌) x
    have h₁ : IsIso (preHom (eEdge (LocalizationUnit.app η x))
        (eVertex X ((L ≫ i).app (op ⦋0⦌) ((L ≫ i).app (op ⦋0⦌) x)))) :=
      hu x (L.app (op ⦋0⦌) lx)
    have h₂ : IsIso (ho (LocalizationUnit.app η lx)) := isIso_unit_at hi η hη (L.app (op ⦋0⦌) x)
    have h₃ : IsIso (eEdge ((LocalizationUnit.app η x).map (L ≫ i))) := by
      rw [← whiskerings_eq_of_universalUnit]
      exact (isIso_eEdge_iff _).2 h₂
    have h₄ : IsIso ((mapHomotopyCategory i).map (ho ((η.component x).map L))) :=
      (isIso_eEdge_iff _).1 h₃
    obtain ⟨ff⟩ := hi.ordinary
    have := ff.reflectsIsomorphisms
    have h₅ := isIso_of_reflects_iso (ho ((η.component x).map L)) (mapHomotopyCategory i)
    refine isIso_homMk_of_edge_eq _ _ ?_ h₅
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

end

end HigherToposTheory
