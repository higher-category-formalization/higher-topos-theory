module

public import HigherToposTheory.Chapter3.MarkedTriangleRestrictions
public import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
public import HigherToposTheory.Chapter3.MarkedStraighteningCofibrations
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpParameter
import all HigherToposTheory.Chapter3.MarkedStraighteningParameterSimplex
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private def markedFlatToSharpPointIso : flat.obj (Δ[0] : SSet.{u}) ≅ sharp.obj Δ[0] where
  hom := flatToSharp.app _
  inv :=
    { hom := 𝟙 _
      map_mem := fun {e} _ ↦ by
        have he : e ≫ 𝟙 _ = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [he]
        exact (flat.obj (Δ[0] : SSet.{u})).const_mem _ }
  hom_inv_id := MarkedSSet.hom_ext (Category.id_comp _)
  inv_hom_id := MarkedSSet.hom_ext (Category.id_comp _)

private def sharpActualTensorIso (K L : SSet.{u}) : sharp.obj (K ⊗ L) ≅ sharp.obj K ⊗ sharp.obj L where
  hom := ⟨𝟙 _, fun _ ↦ ⟨trivial, trivial⟩⟩
  inv := ⟨𝟙 _, fun _ ↦ trivial⟩
  hom_inv_id := MarkedSSet.hom_ext (Category.id_comp _)
  inv_hom_id := MarkedSSet.hom_ext (Category.id_comp _)

private def sharpTensorPointIso (K : SSet.{u}) : sharp.obj K ≅ sharp.obj K ⊗ sharp.obj Δ[0] where
  hom := lift (𝟙 _) (isTerminalSharpPoint.from _)
  inv := fst _ _
  hom_inv_id := lift_fst _ _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
    · exact isTerminalSharpPoint.hom_ext _ _

private theorem markedAnodyne_sharpFinalVertex :
    markedAnodyne (sharp.map (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
  let d := (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
  let i := (flatHomEquiv _ (sharp.obj Δ[1])).symm d
  let e := markedFlatToSharpPointIso.{u}
  have w : e.hom ≫ sharp.map d = i ≫ 𝟙 _ := by
    apply MarkedSSet.hom_ext
    exact (Category.id_comp d).trans (Category.comp_id d).symm
  let s : Arrow.mk i ≅ Arrow.mk (sharp.map d) := Arrow.isoMk e (Iso.refl _) w
  exact (markedAnodyne.arrow_mk_iso_iff s).1 markedAnodyne_terminalVertexToSharpEdge

private theorem markedAnodyne_sharpParameterEndpoint (K : SSet.{u}) :
    markedAnodyne (sharp.map (ι₁ : K ⟶ K ⊗ Δ[1])) := by
  let A := sharp.obj K
  let d := (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
  let i := A ◁ sharp.map d
  let e := sharpTensorPointIso K
  let p := sharpActualTensorIso K (Δ[1] : SSet.{u})
  have w : e.hom ≫ i = sharp.map (ι₁ : K ⟶ K ⊗ Δ[1]) ≫ p.hom := by
    apply MarkedSSet.hom_ext
    change lift (𝟙 K) (isTerminalSharpPoint.from A).hom ≫ K ◁ d = ι₁ ≫ 𝟙 _
    rw [Category.comp_id, lift_whiskerLeft]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, ι₁_fst]
    · rw [lift_snd, ι₁_snd]
      change (isTerminalSharpPoint.from A).hom ≫ stdSimplex.δ (0 : Fin 2) = _
      rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  let s : Arrow.mk (sharp.map (ι₁ : K ⟶ K ⊗ Δ[1])) ≅ Arrow.mk i := Arrow.isoMk e p w
  exact (markedAnodyne.arrow_mk_iso_iff s).2 (markedAnodyne_whiskerLeft markedAnodyne_sharpFinalVertex A)

variable {S : SSet.{u}}

private abbrev markedSharpSliceParameter (X : MarkedSSetOver S) :=
  sharp ⋙ markedAttachmentProductByParameter X

private theorem cartesianEquivalence_markedSharpSliceProjection (K : SSet.{u}) (X : MarkedSSetOver S) :
    IsCartesianEquivalence ((markedSharpSliceParameter X).map (fst K Δ[1])) := by
  let T := markedSharpSliceParameter X
  let i := T.map (ι₁ : K ⟶ K ⊗ Δ[1])
  let q := T.map (fst K Δ[1])
  have hi : markedAnodyne i.left := markedAnodyne_whiskerRight (markedAnodyne_sharpParameterEndpoint K) X.left
  have he : IsCartesianEquivalence i := isCartesianEquivalence_of_markedAnodyne i hi
  have hq : i ≫ q = 𝟙 _ := (T.map_comp _ _).symm.trans ((T.congr_map (ι₁_fst K)).trans (T.map_id K))
  exact (cartesianEquivalences S).of_precomp i q he (hq.symm ▸ (cartesianEquivalences S).id_mem _)

end
end HigherToposTheory
