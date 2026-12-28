module

public import HigherToposTheory.Chapter7.WielandSupportedProduct
public import HigherToposTheory.Chapter7.WielandZeroGenerator
import HigherToposTheory.Chapter7.WielandSupportedContraction
import HigherToposTheory.Chapter7.WielandSupportedImage
import HigherToposTheory.Chapter7.WielandSingleCoordinate

/-!
# Support of the first projection

In the tower for HTT Warning 7.2.2.31 every visible zero generator is
a relation. Contract their projections simultaneously before pulling back
arbitrary pointed classes. Below a positive shift the product still has
degree-zero factors, which are retained.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane

variable (M : UnstableModule) (t : ℕ)
local notation "d" => (fun i : Σ k, M.grade k => Sigma.fst i)
local notation "D" => (fun i : Σ k, M.grade k => Sigma.fst i - t)
local notation "y" => gemPoint D
local notation "P" => (fun i : Σ k, M.grade k => Sigma.fst i < t ∨ Sigma.snd i ≠ 0)

/-- The first projection has the same pullback image as its restriction to
nonzero generators and the coordinates below the shift. -/
theorem projection_support (hy : (pointedSquares y).Adem)
    (A : (freeCover M).Hom (shiftedModule (pointedSquares y) t hy))
    (ha : ReadsPoint y d t (𝟙 _) rfl A)
    {X : SSet.{0}} {x : X _⦋0⦌} (hx : (pointedSquares x).Adem) (p : PMap x y)
    (hk : ∀ k a, (shiftedPullback p t hx hy).map k (A.map k a) = 0 ↔
      (coverMap M).map k a = 0) :
    ∀ n, LinearMap.range (pointPullLinear p n) =
      LinearMap.range (pointPullLinear (p.comp (gemRestrict D P) (by simp)) n) := by
  apply supported_image p _ (gemRestrict D P) (gemExtend D P) rfl
  have hp : p.map.app _ x = y := by
    simpa using p.map_eq_of_mem x (Subcomplex.mem_ofSimplex_obj x)
  apply supported_contraction x D P _ _ hp
  · intro i hi
    change ((p.map ≫ (gemRestrict D P).map) ≫ (gemExtend D P).map) ≫ _ = _
    rw [Category.assoc, gemExtend_projection_of_mem D P i hi, Category.assoc,
      gemRestrict_projection]
  · intro i hi
    rw [Category.assoc, gemExtend_projection_of_not_mem D P i hi, comp_const]
  · rintro ⟨k, a⟩ h
    have h₁ : t ≤ k := le_of_not_gt (fun e => h (Or.inl e))
    have h₂ : a = 0 := Classical.byContradiction (fun e => h (Or.inr e))
    subst a
    exact zero_generator M t hy A ha hx p hk k h₁

/-- For an unshifted input with one nonzero homogeneous element, the entire
projection image is detected by a single Eilenberg–MacLane coordinate. -/
theorem projection_single (hy : (pointedSquares (gemPoint d)).Adem)
    (A : (freeCover M).Hom (shiftedModule (pointedSquares (gemPoint d)) 0 hy))
    (ha : ReadsPoint (gemPoint d) d 0 (𝟙 _) rfl A)
    {X : SSet.{0}} {x : X _⦋0⦌} (hx : (pointedSquares x).Adem) (p : PMap x (gemPoint d))
    (hk : ∀ k a, (shiftedPullback p 0 hx hy).map k (A.map k a) = 0 ↔
      (coverMap M).map k a = 0)
    (i : Σ k, M.grade k) (hi : i.2 ≠ 0) (hu : ∀ j : Σ k, M.grade k, j.2 ≠ 0 → j = i) :
    ∀ n, LinearMap.range (pointPullLinear p n) =
      LinearMap.range (pointPullLinear (p.comp
        (RelativeMorphism.ofSimplex₀ (gemProjection d i) (gemPoint d) _ rfl) (by simp)) n) := by
  let Q := fun j : Σ k, M.grade k => j.1 < 0 ∨ j.2 ≠ 0
  let a : Subtype Q := ⟨i, Or.inr hi⟩
  have h (b : Subtype Q) : b = a :=
    Subtype.ext (hu b.val (b.property.resolve_left (Nat.not_lt_zero _)))
  intro n
  refine (projection_support M 0 hy A ha hx p hk n).trans ?_
  let g : PMap x (gemPoint (fun b : Subtype Q => d b.val)) := p.comp (gemRestrict d Q) (by simp)
  refine (single_coordinate_image (fun b : Subtype Q => d b.val) a h g n).trans ?_
  have e : (g.comp
      (RelativeMorphism.ofSimplex₀ (gemProjection (fun b : Subtype Q => d b.val) a) (gemPoint _) _ rfl)
      (by simp; rfl) : PMap x (zeroVertex (ZMod 2) (d i))) =
      (p.comp (RelativeMorphism.ofSimplex₀ (gemProjection d i) (gemPoint d) _ rfl)
        (by simp; rfl) : PMap x (zeroVertex (ZMod 2) (d i))) := by
    apply RelativeMorphism.ext
    change (p.map ≫ (gemRestrict d Q).map) ≫ gemProjection (fun b : Subtype Q => d b.val) a = _
    rw [Category.assoc, gemRestrict_projection]
    rfl
  exact congrArg (fun u : PMap x (zeroVertex (ZMod 2) (d i)) =>
    LinearMap.range (pointPullLinear u n)) e

end HigherToposTheory.WielandTower
