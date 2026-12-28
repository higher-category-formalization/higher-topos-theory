module

public import HigherToposTheory.Chapter7.WielandSingleSquareZero
public import HigherToposTheory.Chapter7.WielandUnaryGenerated
import HigherToposTheory.Chapter7.WielandUnaryClosure
import HigherToposTheory.Chapter7.WielandCupRelative
import HigherToposTheory.Chapter7.WielandCupDiagonal
import HigherToposTheory.Chapter7.WielandCupAnnihilation

/-!
# Higher unary operations vanish on a square-annihilated class

In the single-coordinate reduction for HTT Warning 7.2.2.31, all positive
squares of the restricted coordinate vanish. The only possibly nonzero
value of a generated class is then the coordinate itself. In particular
the cup of two such values vanishes by the top square identity.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}

private theorem unary_cup (hn : 0 < n) (u : PointH x n)
    (hu : ∀ j, 0 < j → pointSqLinear x j n u = 0)
    {p q : ℕ} (f : X ⟶ EM p) (g : X ⟶ EM q)
    (hf : f.app _ x = zeroVertex (ZMod 2) p) (hg : g.app _ x = zeroVertex (ZMod 2) q)
    (hc : (cupKCocycles f g).app _ x = zeroVertex (ZMod 2) (p + q))
    (a : pointRep x f hf = 0 ∨ ∃ h : n = p, pointRep x f hf = cast (congrArg (PointH x) h) u)
    (b : pointRep x g hg = 0 ∨ ∃ h : n = q, pointRep x g hg = cast (congrArg (PointH x) h) u) :
    pointRep x (cupKCocycles f g) hc = 0 := by
  apply (pointRep_eq_zero_iff x _ hc).mpr
  rcases a with ha | ⟨rfl, ha⟩
  · have h := cup_relative ((pointRep_eq_zero_iff x f hf).mp ha)
      (RelCylinder.refl (.ofSimplex x) g)
    rwa [cup_zero_left] at h
  rcases b with hb | ⟨rfl, hb⟩
  · have h := cup_relative (RelCylinder.refl (.ofSimplex x) f)
      ((pointRep_eq_zero_iff x g hg).mp hb)
    rwa [cup_zero_right] at h
  have hfg := pointRep_rel_of_eq x g f hg hf (hb.trans ha.symm)
  have h := cup_relative (RelCylinder.refl (.ofSimplex x) f) hfg
  have hd := cup_point x f f hf hf
  have he := (RelCylinder.iff_homotopy (RelativeMorphism.ofSimplex₀ _ x _ hc)
    (RelativeMorphism.ofSimplex₀ _ x _ hd)).mp h
  obtain ⟨H⟩ := he
  apply (pointRep_eq_zero_iff x _ hc).mp
  refine H.eq.trans ?_
  change pointRep x (cupKCocycles f f) hd = 0
  rw [cup_diagonal x f hf hd, ha]
  exact hu _ hn

/-- The image of a generated operation is zero or the input class itself. -/
theorem UnaryGenerated.pull (c : PMap x (zeroVertex (ZMod 2) n)) (hn : 0 < n)
    (hu : ∀ j, 0 < j → pointSqLinear x j n c.homotopyClass = 0)
    {k : ℕ} {a : PointH (zeroVertex (ZMod 2) n) k} (ha : UnaryGenerated n k a) :
    pointPullLinear c k a = 0 ∨
      ∃ h : n = k, pointPullLinear c k a = cast (congrArg (PointH x) h) c.homotopyClass := by
  induction ha with
  | fundamental =>
    right
    refine ⟨rfl, ?_⟩
    change (c.comp (RelativeMorphism.ofSimplex₀ (𝟙 (EM n)) _ _ rfl) (by simp)).homotopyClass =
      c.homotopyClass
    exact congrArg RelativeMorphism.homotopyClass (RelativeMorphism.ext (Category.comp_id _))
  | zero => exact Or.inl (map_zero _)
  | add _ _ ih₁ ih₂ =>
    rw [map_add]
    exact unary_add x _ _ _ ih₁ ih₂
  | @square k a i _ ih =>
    have he : pointPullLinear c (k+i) (pointSqLinear _ i k a) =
        pointSqLinear x i k (pointPullLinear c k a) := (pointedPullHom c).comm_sq i k a
    rw [he]
    exact unary_square x _ hu _ ih i
  | @cup p q f g hf hg hc _ _ ih₁ ih₂ =>
    have h : c.map.app _ x = zeroVertex (ZMod 2) n := by
      simpa using c.map_eq_of_mem x (Subcomplex.mem_ofSimplex_obj x)
    have hf' := (congrArg (f.app _) h).trans hf
    have hg' := (congrArg (g.app _) h).trans hg
    left
    change pointRep x (c.map ≫ cupKCocycles f g)
      ((congrArg ((cupKCocycles f g).app _) h).trans hc) = 0
    apply (pointRep_eq_zero_iff _ _ _).mpr
    rw [precomp_cup]
    exact (pointRep_eq_zero_iff _ _ _).mp
      (unary_cup hn _ hu (c.map ≫ f) (c.map ≫ g) hf' hg'
        (cup_point x _ _ hf' hg') ih₁ ih₂)

/-- Higher-degree vanishing requires generation only in the tested degrees. -/
theorem unary_higher_zero (c : PMap x (zeroVertex (ZMod 2) n)) (hn : 0 < n)
    (hu : ∀ j, 0 < j → pointSqLinear x j n c.homotopyClass = 0)
    (hgen : ∀ k, n < k → ∀ a, UnaryGenerated n k a) :
    ∀ k, n < k → ∀ a, pointPullLinear c k a = 0 := by
  intro k hk a
  exact ((hgen k hk a).pull c hn hu).resolve_right fun ⟨e, _⟩ => (ne_of_lt hk) e

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
variable (M : UnstableModule)
local notation "d" => (fun i : Σ k, M.grade k => Sigma.fst i)

/-- Application to the unique nonzero coordinate of the first projection. -/
theorem projection_higher_zero (hy : (pointedSquares (gemPoint d)).Adem)
    (A : (freeCover M).Hom (shiftedModule (pointedSquares (gemPoint d)) 0 hy))
    (ha : ReadsPoint (gemPoint d) d 0 (𝟙 _) rfl A)
    {X : SSet.{0}} {x : X _⦋0⦌} (hx : (pointedSquares x).Adem) (p : PMap x (gemPoint d))
    (hk : ∀ k a, (shiftedPullback p 0 hx hy).map k (A.map k a) = 0 ↔
      (coverMap M).map k a = 0)
    (i : Σ k, M.grade k) (hi : i.2 ≠ 0) (hu : ∀ j : Σ k, M.grade k, j.2 ≠ 0 → j = i)
    (hn : 0 < i.1) (hgen : ∀ k, i.1 < k → ∀ a, UnaryGenerated i.1 k a) :
    ∀ k, i.1 < k → ∀ a, pointPullLinear
      (p.comp (RelativeMorphism.ofSimplex₀ (gemProjection d i) (gemPoint d) _ rfl)
        (by simp)) k a = 0 :=
  unary_higher_zero _ hn (positive_square_zero M hy A ha hx p hk i hi hu) hgen

end HigherToposTheory.WielandTower
