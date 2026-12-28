module

public import HigherToposTheory.Chapter7.WielandOpComplex
public import HigherToposTheory.Chapter7.WielandOpTensor

/-! # Postcomposition on the complex of natural four-output operations -/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Swap
noncomputable section

variable (e : outputs ⟶ outputs)

private def atSimplex (m : SimplexCategory) : T m ⟶ T m := e.app m

private def post (k : ℕ) : Raw k →ₗ[ZMod 2] Raw k where
  toFun z m i := z m i ≫ (atSimplex e m).f (k+i)
  map_add' z w := by
    funext m i
    simp only [Pi.add_apply, Preadditive.add_comp]
  map_smul' a z := by
    funext m i
    simp only [Pi.smul_apply, Linear.smul_comp, RingHom.id_apply]

private def component (k : ℕ) : Obj k ⟶ Obj k :=
  ModuleCat.ofHom ((post e k).restrict (p := ops k) (q := ops k) (by
    rintro z ⟨hz, cz⟩
    constructor
    · intro m l f i
      have h : (Tmap f).f (k+i) ≫ (atSimplex e l).f (k+i) =
          (atSimplex e m).f (k+i) ≫ (Tmap f).f (k+i) :=
        HomologicalComplex.congr_hom (e.naturality f) (k+i)
      simp only [post, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Category.assoc, hz f i, Category.assoc, h, Category.assoc]
    · intro h m i
      simp only [post, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Category.assoc, (atSimplex e m).comm, ← Category.assoc, cz h m i, Category.assoc]))

private theorem bd_post (k : ℕ) (z : Raw (k+1)) :
    bd (post e (k+1) z) = post e k (bd z) := by
  funext m i
  simp only [bd, post, LinearMap.coe_mk, AddHom.coe_mk, Preadditive.add_comp,
    Category.assoc, (atSimplex e m).comm]
  congr 1
  cases i with
  | zero => simp only [lower, zero_comp]
  | succ i =>
    simp only [lower, Category.assoc,
      HomologicalComplex.XIsoOfEq_hom_naturality]

/-- Postcompose each natural operation with a natural endomorphism of its outputs. -/
def act : complex ⟶ complex :=
  ChainComplex.ofHom (fun k => component e k) fun k => by
    rw [complex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact bd_post e k z.val

theorem act_val (k : ℕ) (z : Obj k) (m : SimplexCategory) (i : ℕ) :
    ((act e).f k z).val m i = z.val m i ≫ (e.app m).f (k+i) := by
  unfold act
  rfl

end
end HigherToposTheory.WielandTower.FourOp.Swap
