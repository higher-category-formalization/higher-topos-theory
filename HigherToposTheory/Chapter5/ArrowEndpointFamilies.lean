module

public import HigherToposTheory.Chapter5.ArrowTriangleFamilies
public import HigherToposTheory.Chapter5.CorepresentingCylinderFamily
public import HigherToposTheory.Chapter5.CompactDiagramShapes
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C T : SSet.{u}}

/-- The point cotensor identification recovers the actual evaluation of
a varying arrow at an endpoint. -/
theorem arrowEndCotensor_comp_pointCotensor (C : SSet.{u}) (i : Fin 2) :
    arrowEndCotensor C i ≫ pointCotensorNatIso.hom.app C = arrowEndpoint C i := by
  let A : SSet.{u} := Δ[1]
  let B : SSet.{u} := Δ[0]
  let D := (ihom A).obj C
  let d : B ⟶ A := stdSimplex.δ i.rev
  let z : D ⟶ B := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
  let w : D ⟶ B ⊗ D := lift z (𝟙 D)
  have hd : d = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    fin_cases i
    · exact stdSimplex.δ_one_eq_const
    · exact stdSimplex.δ_zero_eq_const
  have h₀ : w ≫ (d ▷ D) = leftCylinderEndpoint i D := by
    rw [hd]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [w, z, leftCylinderEndpoint, A, B, SSet.comp_const]
  have h₁ : w ≫ B ◁ (pre d).app C =
      (pre d).app C ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [w, z, SSet.comp_const, A, B]
  rw [pointCotensorNatIso_hom_app]
  change (pre d).app C ≫ lift _ (𝟙 _) ≫ (ihom.ev B).app C = _
  rw [← Category.assoc, ← h₁, Category.assoc, id_tensor_pre_app_comp_ev, ← Category.assoc, h₀]
  rfl

/-- Evaluation of the original arrow is the prescribed original endpoint
of the map represented by that arrow. -/
theorem diagramPoint_arrowEndpoint (p : (Δ[1] : SSet.{u}) ⟶ C) (i : Fin 2) :
    diagramPoint p ≫ arrowEndpoint C i = stdSimplex.δ i.rev ≫ p := by
  rw [← arrowEndCotensor_comp_pointCotensor]
  exact diagramPoint_eval p (stdSimplex.δ i.rev)

private def arrowEndpointFamiliesIsoAux
    (a b : T ⟶ (ihom (Δ[0] : SSet.{u})).obj C) (x : C _⦋0⦌) (c : T ⟶ C)
    (ha : a ≫ pointCotensorNatIso.hom.app C = SSet.const x)
    (hb : b ≫ pointCotensorNatIso.hom.app C = c) :
    (corepresentingCylinderFamily x c).left ≅ (arrowEndpointFamily a b).left := by
  let P := (ihom (Δ[0] : SSet.{u})).obj C
  let F := corepresentingCylinderFamily x c
  let e := pointCotensorNatIso.app C
  let E := MonoidalCategory.tensorIso e e
  let p := fixedSourceArrowsTarget x
  let l := lift (arrowEndCotensor C 0) (arrowEndCotensor C 1)
  let r := lift a b
  let h := (IsPullback.of_hasPullback p c).paste_horiz (isPullback_fixedSourceArrowsTarget x)
  have h₀ : c ≫ lift (SSet.const x : C ⟶ C) (𝟙 C) = lift (SSet.const x : T ⟶ C) c := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  have h₁ : l ≫ E.hom = arrowEndpoints C := by
    change lift _ _ ≫ (e.hom ⊗ₘ e.hom) = _
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc]
      change arrowEndCotensor C 0 ≫ pointCotensorNatIso.hom.app C = arrowEndpoints C ≫ fst C C
      exact (arrowEndCotensor_comp_pointCotensor C 0).trans (lift_fst _ _).symm
    · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc]
      change arrowEndCotensor C 1 ≫ pointCotensorNatIso.hom.app C = arrowEndpoints C ≫ snd C C
      exact (arrowEndCotensor_comp_pointCotensor C 1).trans (lift_snd _ _).symm
  have h₂ : r ≫ E.hom = lift (SSet.const x : T ⟶ C) c := by
    change lift _ _ ≫ (e.hom ⊗ₘ e.hom) = _
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc]
      change a ≫ pointCotensorNatIso.hom.app C = lift (SSet.const x) c ≫ fst C C
      exact ha.trans (lift_fst _ _).symm
    · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc]
      change b ≫ pointCotensorNatIso.hom.app C = lift (SSet.const x) c ≫ snd C C
      exact hb.trans (lift_snd _ _).symm
  have h₃ : arrowEndpoints C ≫ E.inv = l :=
    (congrArg (· ≫ E.inv) h₁.symm).trans (Category.assoc _ _ _ |>.trans
      (E.hom_inv_id ▸ Category.comp_id l))
  have h₄ : (c ≫ lift (SSet.const x) (𝟙 C)) ≫ E.inv = r :=
    (congrArg (· ≫ E.inv) (h₀.trans h₂.symm)).trans (Category.assoc _ _ _ |>.trans
      (E.hom_inv_id ▸ Category.comp_id r))
  have h' : IsPullback (pullback.fst p c ≫ fixedSourceArrowsInclusion x) (pullback.snd p c) l r :=
    h.of_iso (Iso.refl F.left) (Iso.refl _) (Iso.refl T) E.symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (h₃.trans (Category.id_comp _).symm)
      (h₄.trans (Category.id_comp _).symm)
  exact h'.isoPullback

/-- Families of arrows with these prescribed endpoints are the actual
point-cylinder family when the source is constant. -/
def arrowEndpointFamilyCylinderIso
    (a b : T ⟶ (ihom (Δ[0] : SSet.{u})).obj C) (x : C _⦋0⦌) (c : T ⟶ C)
    (ha : a ≫ pointCotensorNatIso.hom.app C = SSet.const x)
    (hb : b ≫ pointCotensorNatIso.hom.app C = c) :
    corepresentingCylinderFamily x c ≅ arrowEndpointFamily a b := by
  refine Over.isoMk (arrowEndpointFamiliesIsoAux a b x c ha hb) ?_
  unfold arrowEndpointFamiliesIsoAux
  exact IsPullback.isoPullback_hom_snd _

end

end HigherToposTheory
