module
public import HigherToposTheory.Chapter7.WielandSpecializeBase
public import HigherToposTheory.Chapter7.WielandPermutationAction
public import HigherToposTheory.Chapter7.WielandPrimitiveTransfer
public import HigherToposTheory.Chapter7.WielandLiftBase
public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Binary and nested cup diagonals

Each cut contributes its two faces to the tensor product. The two inner
cuts can be flipped independently. Flipping the outer cut exchanges the
faces before applying the inner cuts.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet HomologicalComplex MonoidalCategory
open scoped Simplicial TensorProduct
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis SimplicialSteenrod
noncomputable section

def cut {A : Type} [AddCommMonoid A] {p q N k : ℕ} {m : SimplexCategory}
    (hN : p+q = N+k) (β : ⦋N⦌ ⟶ m) (f : (⦋p⦌ ⟶ m) → (⦋q⦌ ⟶ m) → A) : A :=
  ∑ I : Finset (Fin (N+1)),
    if h : I.card = k+1 ∧ (evenFaceSet I).card = p+1 then
      f (faceOfFinset (evenFaceSet I) h.2 ≫ β)
        (faceOfFinset (oddFaceSet I) (card_oddFaceSet_of_card_evenFaceSet hN h.1 h.2) ≫ β)
    else 0

theorem scalar {p q N k : ℕ} {m : SimplexCategory}
    (h : p+q = N+k) (β : ⦋N⦌ ⟶ m)
    (u : (⦋p⦌ ⟶ m) → ZMod 2) (v : (⦋q⦌ ⟶ m) → ZMod 2) :
    cut h β (fun l r => u l * v r) = cupKFun h u v β := rfl

def allCuts {A : Type} [AddCommMonoid A] {N : ℕ} {m : SimplexCategory}
    (k : ℕ) (β : ⦋N⦌ ⟶ m)
    (f : ∀ p q : ℕ, p+q = N+k → (⦋p⦌ ⟶ m) → (⦋q⦌ ⟶ m) → A) : A :=
  ∑ p ∈ Finset.range (N+1), ∑ q ∈ Finset.range (N+1),
    if h : p+q = N+k then cut h β (f p q h) else 0

def leaf {p : ℕ} {m : SimplexCategory} (l : ⦋p⦌ ⟶ m) : (K.obj m).X p :=
  (Primitive.gen p ≫ (K.map l).f p) (1 : ZMod 2)

def joinCut {X : Target} {p q d : ℕ} (h : p+q = d)
    (u : X.X p) (v : X.X q) : (X ⊗ X).X d :=
  ιTensorObj X X p q d h (u ⊗ₜ[ZMod 2] v)

def innerCut {N : ℕ} {m : SimplexCategory} (s : ℕ) (x : ZMod 2)
    (β : ⦋N⦌ ⟶ m) : (K.obj m ⊗ K.obj m).X (N+s) :=
  allCuts s β fun _ _ h l r =>
    if x = 0 then joinCut (X := K.obj m) h (leaf l) (leaf r)
    else joinCut (X := K.obj m) ((Nat.add_comm _ _).trans h) (leaf r) (leaf l)

def fourCut {N n : ℕ} {m : SimplexCategory} (k s t : ℕ)
    (hn : k+(s+t) = n) (z x y : ZMod 2) (β : ⦋N⦌ ⟶ m) : (T m).X (n+N) :=
  allCuts k β fun p q h l r =>
    if z = 0 then joinCut (X := K.obj m ⊗ K.obj m) (p := p+s) (q := q+t)
      (by omega) (innerCut s x l) (innerCut t y r)
    else joinCut (X := K.obj m ⊗ K.obj m) (p := q+s) (q := p+t)
      (by omega) (innerCut s x r) (innerCut t y l)
end
end HigherToposTheory.WielandTower.FourOp.Specialize
