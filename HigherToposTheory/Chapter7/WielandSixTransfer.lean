module

public import HigherToposTheory.Chapter7.WielandSixVertex
public import HigherToposTheory.Chapter7.WielandSixClosed
public import HigherToposTheory.Chapter7.WielandWeightedFaces

/-!
# Transfer the six-face equation to natural operations
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis
noncomputable section
variable {n j : ℕ} {m : SimplexCategory}

theorem sixMap {M V : Type} [AddCommGroup M] [AddCommGroup V]
    (f : M →+ V) (v : ∀ k s t : ℕ, k+(s+t)=n → ZMod 2 → ZMod 2 → ZMod 2 → M)
    (k s t : ℕ) (h : k+(s+t)=n+1) (z x y : ZMod 2) :
    f (six v k s t h z x y) =
    six (n := n) (fun a b c e u v' w => f (v a b c e u v' w)) k s t h z x y := by
  unfold six
  rw [map_add, map_add f (if _ : s = 0 then _ else _)]
  congr 1
  · split <;> simp
  · congr 1 <;> split <;> simp

theorem rawSix (law : SixSucc) (k s t : ℕ) (h : k+(s+t)=n+1) (z x y : ZMod 2) :
    bd (fourFamily k s t h z x y) = six (n := n) fourFamily k s t h z x y := by
  funext m j
  apply leaf_ext
  intro β
  have ev : six (n := n) fourFamily k s t h z x y m j (leaf β) =
      cutFaces k s t h z x y β := by
    let f : Raw n →+ (T m).X (n+j) := ⟨⟨fun a => a m j (leaf β), rfl⟩, fun _ _ => rfl⟩
    change f (six fourFamily k s t h z x y) = _
    rw [sixMap]
    change six (n := n) (fun a b c e u v w => fourFamily a b c e u v w m j (leaf β)) k s t h z x y = _
    simp only [fourFamily_leaf, cutFaces]
  rw [ev]
  cases j with
  | zero =>
    simp only [bd, lower, add_zero, ModuleCat.comp_apply, fourFamily_leaf]
    exact sixVertex k s t h z x y β
  | succ j =>
    have add (a b : (K.obj m).X (j+1) ⟶ (T m).X (n+(j+1))) :
        (a + b) (leaf β) = a (leaf β) + b (leaf β) := rfl
    simp only [bd, lower, add, ModuleCat.comp_apply, fourFamily_leaf,
      leaf_boundary, map_sum]
    simpa only [map_sum] using law n k s t h z x y m j β

open ShuffleWeight.Sum

abbrev BaseClosed : Prop := ∀ z x y : ZMod 2, Closed (fourFamily 0 0 0 (n := 0) rfl z x y)

def cutNested (hc : BaseClosed) : Nested complex := fun n k s t h z x y =>
  ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (Obj n)
    ⟨fourFamily k s t h z x y, four_natural k s t h z x y, by
      intro hn
      obtain ⟨rfl,rfl,rfl,rfl⟩ : k = 0 ∧ s = 0 ∧ t = 0 ∧ n = 0 := by omega
      exact hc z x y rfl⟩)

def evalOne (n : ℕ) : (R ⟶ complex.X n) →+ Raw n :=
  ⟨⟨fun u => (show Obj n from u (1 : ZMod 2)).val, rfl⟩, fun _ _ => rfl⟩

theorem evalCut (hc : BaseClosed) (k s t : ℕ) (h : k+(s+t)=n) (z x y : ZMod 2) :
    evalOne n (cutNested hc n k s t h z x y) = fourFamily k s t h z x y := by
  change (1 : ZMod 2) • fourFamily k s t h z x y = _
  rw [one_smul]

theorem sixToFaces (D : Nested complex)
    (e : ∀ n k s t h z x y, D (n+1) k s t h z x y ≫ complex.d (n+1) n =
      six (D n) k s t h z x y) : Faces D := by
  intro n k s t h z x y
  rw [e]
  unfold six left right grid
  congr 1
  · by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, dite_true]
    · simp only [hk, ↓reduceIte, dite_false, dite_eq_left (show k-1+(s+t)=n by omega)]
  · congr 1
    · by_cases hs : s = 0
      · simp only [hs, ↓reduceIte, dite_true]
      · simp only [hs, ↓reduceIte, dite_false, dite_eq_left (show k+(s-1+t)=n by omega)]
    · by_cases ht : t = 0
      · simp only [ht, ↓reduceIte, dite_true]
      · simp only [ht, ↓reduceIte, dite_false, dite_eq_left (show k+(s+(t-1))=n by omega)]

theorem nestedFaces (hc : BaseClosed) (law : SixSucc) : Faces (cutNested hc) := by
  apply sixToFaces
  intro n k s t h z x y
  have inj : Function.Injective (evalOne n) := by
    intro f g he
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact Subtype.ext he
  apply inj
  rw [sixMap, complex_d]
  change bd (evalOne (n+1) (cutNested hc (n+1) k s t h z x y)) = _
  simp only [evalCut, rawSix law]

def fourNested : Nested complex := cutNested four_closed

theorem fourFaces (law : SixSucc) : Faces fourNested :=
  nestedFaces four_closed law

theorem fourSupport (k s t : ℕ) (h : k+(s+t)=n+1) (z x y : ZMod 2) (m : SimplexCategory) :
    evalOne (n+1) (fourNested (n+1) k s t h z x y) m 0 = 0 := by
  rw [fourNested, evalCut]
  apply leaf_ext
  intro β
  rw [fourFamily_leaf, vertexCutHigh]
  rfl

end

end HigherToposTheory.WielandTower.FourOp.Specialize
