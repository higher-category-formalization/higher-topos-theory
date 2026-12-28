module
public import Mathlib.Algebra.Field.ZMod
public import HigherToposTheory.Chapter7.WielandFourCutBase
public import HigherToposTheory.Chapter7.WielandPermutationExt
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Products of dual forms separate the summands of a tensor complex
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet HomologicalComplex MonoidalCategory
open scoped Simplicial TensorProduct
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis Swap
noncomputable section

variable (X Y : Target) {N p q : ℕ}

def bidegreeProj (_h : p + q = N) : (X ⊗ Y).X N ⟶ X.X p ⊗ Y.X q :=
  mapBifunctorDesc (K₁ := X) (K₂ := Y) (F := F) (c := c) (j := N)
    fun i j _ => if e : i = p ∧ j = q then
      eqToHom (show X.X i ⊗ Y.X j = X.X p ⊗ Y.X q by rw [e.1, e.2])
    else 0

theorem incl_proj (h : p + q = N) {i j : ℕ} (a : i + j = N) :
    ιTensorObj X Y i j N a ≫ bidegreeProj X Y h =
      if e : i = p ∧ j = q then
        eqToHom (show X.X i ⊗ Y.X j = X.X p ⊗ Y.X q by rw [e.1, e.2])
      else 0 := by
  unfold bidegreeProj
  apply ι_mapBifunctorDesc

def bidegreeEval (h : p + q = N) (f : X.X p →ₗ[ZMod 2] ZMod 2)
    (g : Y.X q →ₗ[ZMod 2] ZMod 2) : (X ⊗ Y).X N →ₗ[ZMod 2] ZMod 2 :=
  (TensorProduct.lift (f.smulRight g)).comp (bidegreeProj X Y h).hom

theorem eval_incl (h : p + q = N) (f : X.X p →ₗ[ZMod 2] ZMod 2)
    (g : Y.X q →ₗ[ZMod 2] ZMod 2) (x : X.X p) (y : Y.X q) :
    bidegreeEval X Y h f g (ιTensorObj X Y p q N h (x ⊗ₜ[ZMod 2] y)) = f x * g y := by
  have e : ιTensorObj X Y p q N h ≫ bidegreeProj X Y h = 𝟙 _ := by
    rw [incl_proj, dite_eq_left ⟨rfl, rfl⟩]; rfl
  exact congrArg (TensorProduct.lift (f.smulRight g))
    (ConcreteCategory.congr_hom e (x ⊗ₜ[ZMod 2] y))

theorem eval_other (h : p + q = N) (f : X.X p →ₗ[ZMod 2] ZMod 2)
    (g : Y.X q →ₗ[ZMod 2] ZMod 2) {i j : ℕ} (a : i + j = N) (ne : i ≠ p)
    (x : X.X i) (y : Y.X j) :
    bidegreeEval X Y h f g (ιTensorObj X Y i j N a (x ⊗ₜ[ZMod 2] y)) = 0 := by
  have e : ιTensorObj X Y i j N a ≫ bidegreeProj X Y h = 0 := by
    rw [incl_proj, dite_eq_right (fun t => ne t.1)]
  exact (congrArg (TensorProduct.lift (f.smulRight g))
    (ConcreteCategory.congr_hom e (x ⊗ₜ[ZMod 2] y))).trans (map_zero _)

private theorem proj_ext (u v : (X ⊗ Y).X N)
    (h : ∀ p q (a : p + q = N), bidegreeProj X Y a u = bidegreeProj X Y a v) :
    u = v := by
  let d (i : Fin (N+1)) := show i.val + (N-i.val) = N by omega
  let t (i : Fin (N+1)) :=
    (bidegreeProj X Y (d i) ≫ ιTensorObj X Y i.val (N-i.val) N (d i)).hom
  have split : ModuleCat.ofHom (∑ i, t i) = 𝟙 ((X ⊗ Y).X N) := by
    apply pairExt (X := X) (Y := Y)
    intro j k e x y
    change (∑ i, t i) _ = _
    rw [LinearMap.sum_apply, Finset.sum_eq_single (⟨j, by omega⟩ : Fin (N+1))]
    · have aux : ∀ (p q : ℕ) (a : p + q = N), p = j → q = k →
          ιTensorObj X Y j k N e ≫ (bidegreeProj X Y a ≫ ιTensorObj X Y p q N a) =
            ιTensorObj X Y j k N e := by
        rintro _ _ a rfl rfl
        rw [← Category.assoc, incl_proj, dite_eq_left ⟨rfl, rfl⟩, eqToHom_refl, Category.id_comp]
      exact ConcreteCategory.congr_hom (aux j (N-j) (by omega) rfl (by omega)) _
    · intro i _ hi
      have ne : j ≠ i.val := fun he => hi (Fin.ext he.symm)
      have z : ιTensorObj X Y j k N e ≫
          (bidegreeProj X Y (d i) ≫ ιTensorObj X Y i.val (N-i.val) N (d i)) = 0 := by
        rw [← Category.assoc, incl_proj, dite_eq_right (fun a => ne a.1), zero_comp]
      exact ConcreteCategory.congr_hom z _
    · simp
  suffices eq : (∑ i, t i) u = (∑ i, t i) v by
    exact (ConcreteCategory.congr_hom split u).symm.trans
      (eq.trans (ConcreteCategory.congr_hom split v))
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (ιTensorObj X Y i.val (N-i.val) N (d i)) (h _ _ (d i))

theorem bidegree_ext {u v : (X ⊗ Y).X N}
    (h : ∀ p q (a : p + q = N) (f : X.X p →ₗ[ZMod 2] ZMod 2)
      (g : Y.X q →ₗ[ZMod 2] ZMod 2),
      bidegreeEval X Y a f g u = bidegreeEval X Y a f g v) : u = v := by
  apply proj_ext X Y u v
  intro p q a
  let b := Module.Free.chooseBasis (ZMod 2) (X.X p)
  let d := Module.Free.chooseBasis (ZMod 2) (Y.X q)
  apply (b.tensorProduct d).ext_elem_iff.mpr
  rintro ⟨i, j⟩
  have coord : (b.tensorProduct d).coord (i,j) =
      TensorProduct.lift ((b.coord i).smulRight (d.coord j)) := by
    apply TensorProduct.ext'
    intro x y
    change (b.tensorProduct d).repr (x ⊗ₜ[ZMod 2] y) (i,j) = b.repr x i * d.repr y j
    rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  change (b.tensorProduct d).coord (i,j) _ = (b.tensorProduct d).coord (i,j) _
  rw [coord]
  exact h p q a (b.coord i) (d.coord j)
end
end HigherToposTheory.WielandTower.FourOp.Specialize
