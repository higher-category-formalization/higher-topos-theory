module

public import HigherToposTheory.Chapter7.WielandReaderIdentical
public import HigherToposTheory.Chapter7.WielandToggleExtension
import HigherToposTheory.Chapter7.WielandWeightedExtension
import HigherToposTheory.Chapter7.WielandExchangeShuffle
import HigherToposTheory.Chapter7.WielandExchangeCycle

/-!
# Comparing the two shuffle rows on normalized cycles

Evaluating the shuffle prism against a closed invariant functional leaves only
the boundary of the input. For four copies of one normalized cocycle, the same
prism therefore compares the two weighted cut sums on every finite cycle.
-/

@[expose] public section

namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis CategoryTheory CategoryTheory.Limits SSet
open ShuffleWeight.Sum
noncomputable section
variable {n i p : ℕ} {m : SimplexCategory}

/-- Evaluate an operation in input degree `i` against an output functional. -/
def readout (w : (T m).X (n+i) ⟶ R) :
    complex.X n ⟶ ModuleCat.of (ZMod 2) ((K.obj m).X i ⟶ R) :=
  show Obj n ⟶ _ from ModuleCat.ofHom {
    toFun := fun z => z.val m i ≫ w
    map_add' := by intros; simp only [Submodule.coe_add, Pi.add_apply, Preadditive.add_comp]
    map_smul' := by
      intros
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, Linear.smul_comp, RingHom.id_apply] }

/-- An invariant functional gives a translation-invariant evaluation of an equivariant map. -/
theorem readoutInv (F : C ⟶ complex) (he : ∀ g, Exchange.N (L g) ≫ F = F ≫ rho g)
    (w : (T m).X (n+i) ⟶ R) (hw : ∀ g, (output g m).f (n+i) ≫ w = w) :
    ∀ g, (Exchange.N (L g)).f n ≫ F.f n ≫ readout w = F.f n ≫ readout w := by
    intro g
    have e := HomologicalComplex.congr_hom (he g) n
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at e
    rw [← Category.assoc, e, Category.assoc]
    congr 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change ((rho g).f n z).val m i ≫ w = z.val m i ≫ w
    erw [rho, Swap.act_val, Category.assoc]
    change z.val m i ≫ (output g m).f (n+i) ≫ w = _
    rw [hw]

/-- One operation witnesses the exchange formula for every closed invariant functional. -/
theorem pairPrism (B : Nested complex) (hf : Faces B) (ha : Diagonal B rho)
    (hb : Flip B rho) (hp : p ≤ n) :
    ∃ z : Obj (n+1), ∀ (m : SimplexCategory) (i : ℕ) (w : (T m).X (n+i) ⟶ R),
      (∀ g, (output g m).f (n+i) ≫ w = w) →
      (T m).d (n+1+i) (n+i) ≫ w = 0 →
      (prescribed B n p (1 : ZMod 2)).val m i ≫ w =
        lower z.val m i ≫ w + (prescribed B n (n-p) (1 : ZMod 2)).val m i ≫ w := by
  obtain ⟨F, he, hv⟩ := ShuffleWeight.Sum.extension B hf ha hb
  refine ⟨(filler n p ≫ F.f (n+1)) (1 : ZMod 2), ?_⟩
  intro m i w hw hd
  have inv := readoutInv F he w hw
  have h := shuffle_exchange n p hp _ _ inv
  rw [Preadditive.add_comp, ← Category.assoc, hv, ← Category.assoc, Category.assoc (filler n p),
      ← F.comm, ← Category.assoc, ← Category.assoc, hv, complex_d] at h
  have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : ZMod 2)
  change (prescribed B n p (1 : ZMod 2)).val m i ≫ w =
    (diff n ((filler n p ≫ F.f (n+1)) (1 : ZMod 2))).val m i ≫ w +
      (prescribed B n (n-p) (1 : ZMod 2)).val m i ≫ w at eq
  erw [diff_val, bd, Preadditive.add_comp, Category.assoc, hd, comp_zero, zero_add] at eq
  exact eq

/-- The boundary term of the exchange formula vanishes on cycles. -/
theorem pairCycle (B : Nested complex) (hf : Faces B) (ha : Diagonal B rho)
    (hb : Flip B rho) (hp : p ≤ n) (w : (T m).X (n+i) ⟶ R)
    (hw : ∀ g, (output g m).f (n+i) ≫ w = w)
    (hd : (T m).d (n+1+i) (n+i) ≫ w = 0)
    {V : ModuleCat.{0} (ZMod 2)} (x : V ⟶ (K.obj m).X i)
    (hx : x ≫ (K.obj m).d i (i-1) = 0) :
    x ≫ (prescribed B n p (1 : ZMod 2)).val m i ≫ w =
      x ≫ (prescribed B n (n-p) (1 : ZMod 2)).val m i ≫ w := by
  obtain ⟨z, h⟩ := pairPrism B hf ha hb hp
  have hz : x ≫ lower z.val m i = 0 := by
    cases i with
    | zero => rw [lower, comp_zero]
    | succ j =>
      change x ≫ (K.obj m).d (j+1) j = 0 at hx
      rw [lower, ← Category.assoc, hx, zero_comp]
  rw [h m i w hw hd, Preadditive.comp_add, ← Category.assoc x, hz, zero_comp, zero_add]

/-- Reading either prescribed shuffle against a closed invariant functional gives a cocycle. -/
theorem pairClosed (B : Nested complex) (hf : Faces B) (ha : Diagonal B rho)
    (hb : Flip B rho) (p : ℕ) (w : (T m).X (n+i) ⟶ R)
    (hw : ∀ g, (output g m).f (n+i) ≫ w = w)
    (hd : (T m).d (n+1+i) (n+i) ≫ w = 0) :
    (K.obj m).d (i+1) i ≫ (prescribed B n p (1 : ZMod 2)).val m i ≫ w = 0 := by
  obtain ⟨F, he, hv⟩ := ShuffleWeight.Sum.extension B hf ha hb
  cases n with
  | zero =>
    let z : Obj 0 := prescribed B 0 p (1 : ZMod 2)
    change (K.obj m).d (i+1) i ≫ z.val m i ≫ w = 0
    rw [← Category.assoc, ← z.property.2 rfl m i, Category.assoc]
    rw [show 0+1+i = 0+(i+1) by omega] at hd
    rw [hd, comp_zero]
  | succ k =>
    have aux (v : (T m).X (k+(i+1)) ⟶ R)
        (hv' : ∀ g, (output g m).f (k+(i+1)) ≫ v = v)
        (hd' : (T m).d (k+1+(i+1)) (k+(i+1)) ≫ v = 0) :
        lower (prescribed B (k+1) p (1 : ZMod 2)).val m (i+1) ≫ v = 0 := by
      have h := image_cycle k p _ _ (readoutInv F he v hv')
      rw [Category.assoc, ← Category.assoc (C.d _ _), ← F.comm, ← Category.assoc,
          ← Category.assoc, hv, complex_d, zero_comp] at h
      have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : ZMod 2)
      change (diff k (prescribed B (k+1) p (1 : ZMod 2))).val m (i+1) ≫ v = 0 at eq
      erw [diff_val, bd, Preadditive.add_comp, Category.assoc, hd', comp_zero, zero_add] at eq
      exact eq
    have trans (j l : ℕ) (e : k+1+i = j) (f : k+1+1+i = l)
        (h : ∀ v : (T m).X j ⟶ R, (∀ g, (output g m).f j ≫ v = v) →
          (T m).d l j ≫ v = 0 →
          (K.obj m).d (i+1) i ≫ (prescribed B (k+1) p (1 : ZMod 2)).val m i ≫
            ((T m).XIsoOfEq e).hom ≫ v = 0) :
        (K.obj m).d (i+1) i ≫ (prescribed B (k+1) p (1 : ZMod 2)).val m i ≫ w = 0 := by
      subst j l
      simpa using h w hw hd
    apply trans (k+(i+1)) (k+1+(i+1)) (by omega) (by omega)
    intro v a b
    simpa only [lower, Category.assoc] using aux v a b

open MonoidalCategory HomologicalComplex
open scoped TensorProduct
open Swap

/-- The tensor square of a degreewise closed reader is closed. -/
theorem twiceClosed {X : Target} (u : Reader X) (hu : ∀ j, X.d (j+1) j ≫ u j = 0)
    (j : ℕ) : (X ⊗ X).d (j+1) j ≫ twice u j = 0 := by
  change (X.mapBifunctor X Swap.F Swap.c).d (j+1) j ≫ twice u j = 0
  apply mapBifunctor.hom_ext (K₁ := X) (K₂ := X) (F := Swap.F) (c := Swap.c)
  intro a b e
  change a+b=j+1 at e
  rw [← Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add,
    mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, Preadditive.add_comp, comp_zero]
  apply add_eq_zero_iff_eq_neg.mpr
  rw [neg_eq_zero.mpr (show mapBifunctor.d₂ X X Swap.F Swap.c a b j ≫ twice u j = 0 by
    cases b with
    | zero =>
      rw [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by change ¬ _ + 1 = (0 : ℕ); omega), zero_comp]
    | succ b =>
      have h : a+b=j := by omega
      rw [mapBifunctor.d₂_eq _ _ _ _ _ (show Swap.c.Rel (b+1) b from rfl) _ h,
          Units.smul_def, Preadditive.zsmul_comp, Category.assoc]
      suffices z : (X.X a ◁ X.d (b+1) b) ≫ ιTensorObj X X a b j h ≫ twice u j = 0 from
        (congrArg (fun f => _ • f) z).trans (smul_zero _)
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      change twice u j (joinCut h x (X.d (b+1) b y)) = (0 : ZMod 2)
      rw [twice_join, show (u b (X.d (b+1) b y) : ZMod 2) = 0 from
        ConcreteCategory.congr_hom (hu b) y, mul_zero])]
  cases a with
  | zero =>
    rw [mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by change ¬ _ + 1 = (0 : ℕ); omega), zero_comp]
  | succ a =>
    have h : a+b=j := by omega
    rw [mapBifunctor.d₁_eq _ _ _ _ (show Swap.c.Rel (a+1) a from rfl) _ _ h,
        Units.smul_def, Preadditive.zsmul_comp, Category.assoc]
    suffices z : (X.d (a+1) a ▷ X.X b) ≫ ιTensorObj X X a b j h ≫ twice u j = 0 from
      (congrArg (fun f => _ • f) z).trans (smul_zero _)
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change twice u j (joinCut h (X.d (a+1) a x) y) = (0 : ZMod 2)
    rw [twice_join, show (u a (X.d (a+1) a x) : ZMod 2) = 0 from
      ConcreteCategory.congr_hom (hu a) x, zero_mul]

variable {d : ℕ}

/-- Evaluate all four factors using the same cochain concentrated in degree `d`. -/
def fourth (u : (K.obj m).X d ⟶ Exchange.R) : Reader (T m) :=
  twice (twice (inDegree (X := K.obj m) u))

/-- Four copies of a cocycle annihilate the tensor differential. -/
theorem fourthClosed (u : (K.obj m).X d ⟶ Exchange.R)
    (hu : (K.obj m).d (d+1) d ≫ u = 0) (n i : ℕ) :
    (T m).d (n+1+i) (n+i) ≫ fourth u (n+i) = 0 := by
  rw [show n+1+i = n+i+1 by omega]
  apply twiceClosed
  apply twiceClosed
  intro j
  by_cases e : j = d
  · subst j
    rw [inDegree_self, hu]
  · simp only [inDegree, dite_eq_right e, comp_zero]

/-- The two prescriptions agree on cycles when evaluated against four copies of a cocycle. -/
theorem OnCuts.fixedCycle {B : Nested complex} (h : OnCuts B) (hf : Faces B)
    (hp : p ≤ n) (u : (K.obj m).X d ⟶ Exchange.R)
    (hu : (K.obj m).d (d+1) d ≫ u = 0)
    {V : ModuleCat.{0} (ZMod 2)} (x : V ⟶ (K.obj m).X i)
    (hx : x ≫ (K.obj m).d i (i-1) = 0) :
    x ≫ (prescribed B n p (1 : ZMod 2)).val m i ≫ fourth u (n+i) =
      x ≫ (prescribed B n (n-p) (1 : ZMod 2)).val m i ≫ fourth u (n+i) :=
  pairCycle B hf h.diagonal h.flip hp _ (fun g => twice_invariant _ g _)
    (fourthClosed u hu n i) x hx

/-- The fourfold evaluation of a prescribed shuffle is closed. -/
theorem OnCuts.fixedClosed {B : Nested complex} (h : OnCuts B) (hf : Faces B)
    (n p i : ℕ) (u : (K.obj m).X d ⟶ Exchange.R)
    (hu : (K.obj m).d (d+1) d ≫ u = 0) :
    (K.obj m).d (i+1) i ≫ (prescribed B n p (1 : ZMod 2)).val m i ≫ fourth u (n+i) = 0 :=
  pairClosed B hf h.diagonal h.flip p _ (fun g => twice_invariant _ g _)
    (fourthClosed u hu n i)

open scoped Simplicial

/-- Sum the weighted nested cut evaluations of a simplex for the ordered pair `(p, q)`. -/
def rowValue (u : (K.obj m).X d ⟶ Exchange.R) (β : ⦋i⦌ ⟶ m) (p q : ℕ) : ZMod 2 :=
  ∑ s ∈ Finset.range (p+1), ∑ t ∈ Finset.range (p+1),
    weightedCell p q (cutValue (inDegree (X := K.obj m) u) β p q) s t

/-- Exchanging the two row indices preserves the sum over a finite normalized cycle. -/
theorem OnCuts.fixedRows {B : Nested complex} (h : OnCuts B) (hf : Faces B)
    (p q : ℕ) (u : (K.obj m).X d ⟶ Exchange.R)
    (hu : (K.obj m).d (d+1) d ≫ u = 0)
    {J : Type} (s : Finset J) (β : J → (⦋i⦌ ⟶ m))
    (hx : (K.obj m).d i (i-1) (∑ j ∈ s, leaf (β j)) = 0) :
    ∑ j ∈ s, rowValue u (β j) p q = ∑ j ∈ s, rowValue u (β j) q p := by
  let x : Exchange.R ⟶ (K.obj m).X i :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ (∑ j ∈ s, leaf (β j)))
  have hx' : x ≫ (K.obj m).d i (i-1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (K.obj m).d i (i-1) ((a : ZMod 2) • ∑ j ∈ s, leaf (β j)) = 0
    rw [map_smul, hx, smul_zero]
  have eval (a b : ℕ) :
      ∑ j ∈ s, rowValue u (β j) a b =
        (x ≫ (prescribed B (a+b) a (1 : ZMod 2)).val m i ≫ fourth u (a+b+i)) (1 : ZMod 2) := by
    change _ = fourth u (a+b+i)
      ((prescribed B (a+b) a (1 : ZMod 2)).val m i ((1 : ZMod 2) • ∑ j ∈ s, leaf (β j)))
    rw [one_smul, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ =>
      (h.identical_cells (inDegree (X := K.obj m) u) (β j) a b).symm
  rw [eval, eval, Nat.add_comm q p]
  have eq := h.fixedCycle hf (show p ≤ p+q by omega) u hu x hx'
  rw [show p+q-p=q by omega] at eq
  exact ConcreteCategory.congr_hom eq (1 : ZMod 2)

/-- One natural primitive works simultaneously for all normalized input cocycles. -/
theorem OnCuts.fixedPrism {B : Nested complex} (h : OnCuts B) (hf : Faces B) (hp : p ≤ n) :
    ∃ z : Obj (n+1), ∀ (m : SimplexCategory) (i d : ℕ) (u : (K.obj m).X d ⟶ Exchange.R),
      (K.obj m).d (d+1) d ≫ u = 0 →
      (prescribed B n p (1 : ZMod 2)).val m (i+1) ≫ fourth u (n+(i+1)) =
        (K.obj m).d (i+1) i ≫ z.val m i ≫
          ((T m).XIsoOfEq (show n+1+i = n+(i+1) by omega)).hom ≫ fourth u (n+(i+1)) +
        (prescribed B n (n-p) (1 : ZMod 2)).val m (i+1) ≫ fourth u (n+(i+1)) := by
  obtain ⟨z, hz⟩ := pairPrism B hf h.diagonal h.flip hp
  refine ⟨z, ?_⟩
  intro m i d u hu
  simpa only [lower, Category.assoc] using
    hz m (i+1) (fourth u (n+(i+1))) (fun g => twice_invariant _ g _) (fourthClosed u hu n (i+1))

end

end HigherToposTheory.WielandTower.FourOp.Specialize
