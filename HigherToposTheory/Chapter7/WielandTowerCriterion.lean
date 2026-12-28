module

public import HigherToposTheory.Chapter7.WielandTowerStage
public import HigherToposTheory.Chapter7.WielandTowerPointClasses
public import HigherToposTheory.Chapter7.WielandTowerPointed
public import HigherToposTheory.Chapter7.WielandTowerClasses

/-!
# A pointed tower criterion for the Sullivan argument

We use the obstruction diagram on p. 186 of
[Strom, Theorem 19](https://www.impan.pl/shop/en/publication/transaction/download/product/88690#page=16)
on actual pointed simplicial homotopy classes. Compactness replaces the final
derived-limit argument here under the stronger, explicit hypothesis of finite
sets of simplices in each degree. The construction of the tower and its
comparison with a completion are separate questions.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

universe u

variable {F : ℕᵒᵖ ⥤ SSet.{u}} (c : Cone F) {X : SSet.{u}}
    (x : X _⦋0⦌) (y : c.pt _⦋0⦌)

/-- Pointed homotopy classes at a stage, based at the projected vertex. -/
abbrev Stage (s : ℕ) := PClass x ((c.π.app (op s)).app _ y)

/-- The transition on pointed classes is induced by the actual tower map. -/
def down (s : ℕ) : Stage c x y (s + 1) → Stage c x y s :=
  pushClass (F.map (homOfLE (Nat.le_succ s)).op) (by
    exact congr($(c.w (homOfLE (Nat.le_succ s)).op).app _ y))

private theorem coherent (f : X ⟶ c.pt) (hf : f.app _ x = y) (s : ℕ) :
    down c x y s (RelativeMorphism.ofSimplex₀ (f ≫ c.π.app (op (s+1))) x
      ((c.π.app (op (s+1))).app _ y) (congrArg (fun z => (c.π.app (op (s+1))).app _ z) hf)).homotopyClass =
    (RelativeMorphism.ofSimplex₀ (f ≫ c.π.app (op s)) x
      ((c.π.app (op s)).app _ y) (congrArg (fun z => (c.π.app (op s)).app _ z) hf)).homotopyClass := by
  unfold down
  rw [pushClass_mk]
  apply congrArg RelativeMorphism.homotopyClass
  apply RelativeMorphism.ext
  simp only [RelativeMorphism.ofSimplex₀_map, Category.assoc, c.w]

/-- Under the stage comparison and exactness of the obstruction diagram, every
pointed map into the limit is nullhomotopic relative to the basepoint. -/
theorem nullhomotopy_of_obstruction_diagram (hc : IsLimit c)
    (hfin : ∀ j k, Finite ((F.obj j).obj k)) [∀ j, (F.obj j).KanComplex]
    {M : UnstableModule} (R : Resolution M) {D : ℕ}
    (hM : ∀ k, D < k → Subsingleton (M.grade k)) (t : ℕ)
    (α : ∀ s, (R.P s).Hom (positivePolynomialTensor (single (s + t))) → Stage c x y s)
    (β : ∀ s, Stage c x y s → (R.P (s + 1)).Hom (positivePolynomialTensor (single (s + t))))
    (hα₀ : Function.Surjective (α 0))
    (hα : ∀ s z, down c x y s z = RelativeMorphism.const.homotopyClass → ∃ a, α (s + 1) a = z)
    (hβ : ∀ s z k a, (β s (down c x y s z)).map k a = 0)
    (hβα : ∀ s a k v, (β s (α s a)).map k v = a.map k ((R.d s).map k v))
    (hz : ∀ a : (R.P 0).Hom (positivePolynomialTensor (single (0 + t))),
      (∀ k v, a.map k v = 0) → α 0 a = RelativeMorphism.const.homotopyClass)
    (hd : ∀ s (b : (R.P s).Hom (positivePolynomialTensor (single (s + 1 + t))))
      (a : (R.P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t)))),
      (∀ k v, b.map k ((R.d s).map k v) = a.map k v) →
        α (s + 1) a = RelativeMorphism.const.homotopyClass)
    (f : X ⟶ c.pt) (hf : f.app _ x = y) :
    Nonempty ((RelativeMorphism.ofSimplex₀ f x y hf).Homotopy RelativeMorphism.const) := by
  let classes : ∀ s, Stage c x y s := fun s =>
    (RelativeMorphism.ofSimplex₀ (f ≫ c.π.app (op s)) x
      ((c.π.app (op s)).app _ y) (congrArg (fun z => (c.π.app (op s)).app _ z) hf)).homotopyClass
  have h := stage_eq R hM t (fun _ => RelativeMorphism.const.homotopyClass) classes
    (down c x y) (coherent c x y f hf) α β hα₀ hα hβ hβα hz hd
  apply pointed_nullhomotopy_of_stages hc hfin x y f hf
  intro s
  exact homotopy_of_class_eq _ _ (h s)

end HigherToposTheory.WielandTower
