module

public import HigherToposTheory.Chapter7.WielandRelCylinder
public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# Relative homotopies into the degree-zero Eilenberg–MacLane complex

For the degree-zero factors of the Wieland tower, the cocycle equation on
each vertical edge of the cylinder forces its two endpoint values to agree.
-/

@[expose] public section

open CategoryTheory Simplicial SSet MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

private lemma zeroCocycle_faces_eq {G : Type} [AddCommGroup G] (c : (cocycles G 0 : SSet) _⦋1⦌) :
    (cocycles G 0 : SSet).δ 1 c = (cocycles G 0 : SSet).δ 0 c := by
  have h := congrFun ((mem_cocycles_iff c.val).mp c.property) (𝟙 _)
  simp [cobdry, Fin.sum_univ_two, ← sub_eq_add_neg] at h
  apply Subtype.ext
  apply Subtype.ext
  funext α
  change c.val.val (α ≫ SimplexCategory.δ 1) = c.val.val (α ≫ SimplexCategory.δ 0)
  rw [Subsingleton.elim α (𝟙 _), Category.id_comp, Category.id_comp]
  exact (sub_eq_zero.mp h).symm

/-- A relative homotopy into `EM 0` exists exactly when the two maps coincide. -/
theorem relCylinder_em_zero_iff {X : SSet.{0}} (A : X.Subcomplex) (f g : X ⟶ EM 0) :
    RelCylinder A f g ↔ f = g := by
  constructor
  · rintro ⟨H, rfl, rfl, -⟩
    have hv (x : X _⦋0⦌) : (ι₀ ≫ H).app _ x = (ι₁ ≫ H).app _ x := by
      let e : (X ⊗ Δ[1]) _⦋1⦌ := ⟨X.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _)⟩
      have h := zeroCocycle_faces_eq (H.app _ e)
      rw [← δ_naturality_apply, ← δ_naturality_apply] at h
      have h₀ : (X ⊗ Δ[1]).δ 1 e = ι₀.app _ x :=
        Prod.ext (δ_comp_σ_succ_apply 0 x) (by ext i; fin_cases i; rfl)
      have h₁ : (X ⊗ Δ[1]).δ 0 e = ι₁.app _ x :=
        Prod.ext (δ_comp_σ_self_apply 0 x) (by ext i; fin_cases i; rfl)
      rw [h₀, h₁] at h
      exact h
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    funext α
    have h := hv (X.map α.op x)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at h
    simpa using congrArg (fun c : (EM 0) _⦋0⦌ ↦ c.val.val (𝟙 _)) h
  · rintro rfl
    exact RelCylinder.refl A f

end HigherToposTheory.WielandTower
