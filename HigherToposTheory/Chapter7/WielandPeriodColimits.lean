module

public import HigherToposTheory.Chapter7.WielandPeriodFamilies
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import HigherToposTheory.Chapter7.WielandLoopSpacePresheaf

/-!
# Colimits of pointed classes in the Wieland tower

In HTT Warning 7.2.2.31 (April 2017, printed p. 737), the zero-translation
tower gives maps on the fibers of evaluation at zero. We compute the
ordinary filtered colimits of their components and homotopy groups
as types. Identifying these with the invariants of a colimit in spaces
requires a separate comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped Topology

universe u

namespace HigherToposTheory.WielandProfiniteSite

variable {p m n : ℕ} [Fact p.Prime]

/-- Forgetting the basepoint gives the restriction of the original presheaf
along the zero-translation projection. -/
theorem basedPeriodRestriction_val (K : TopCat.{0}) {x : K} (h : n ≤ m)
    (f : basedPeriodLoops p n x) :
    (basedPeriodRestriction p x h f).val = (show C(wielandCircle p m, K) from
      (circleLoopPresheafTop p K).map (proj h).op f.val) := by
  ext z
  change f.val (circleProjection h z) =
    f.val ((wielandCircleFunctor p).map (proj h) z)
  rw [wielandCircleFunctor_map_proj]

variable {K : Type u} [TopologicalSpace K]

/-- Components of the actual based mapping spaces, with period restrictions. -/
def periodComponents (p : ℕ) [Fact p.Prime] (x : K) : ℕ ⥤ Type u where
  obj n := ZerothHomotopy (basedPeriodLoops p n x)
  map f := TypeCat.ofHom (zerothHomotopyMap (basedPeriodRestriction p x (leOfHom f)))
  map_id n := by
    ext a
    change zerothHomotopyMap (basedPeriodRestriction p x (le_refl n)) a = a
    rw [basedPeriodRestriction_refl, zerothHomotopyMap_id]
  map_comp f g := by
    ext a
    exact congrFun ((congrArg zerothHomotopyMap
      (basedPeriodRestriction_comp (p := p) (x := x) (leOfHom f) (leOfHom g))).symm.trans
      (zerothHomotopyMap_comp _ _)) a

/-- The system of positive homotopy groups at the constant loops, viewed
as types. Each transition is the underlying function of the induced map. -/
def periodHomotopyGroups (p : ℕ) [Fact p.Prime] (x : K) (j : ℕ) : ℕ ⥤ Type u where
  obj n := π_ (j + 1) _ (constantPeriodLoop p n x)
  map {n m} f := TypeCat.ofHom (homotopyGroupMap (basedPeriodRestriction p x (leOfHom f))
    (constantPeriodLoop p n x) j)
  map_id n := by
    ext a
    induction a using Quotient.inductionOn with
    | _ b =>
      exact congrArg (fun c : GenLoop (Fin (j + 1)) _ (constantPeriodLoop p n x) ↦
        (⟦c⟧ : π_ (j + 1) _ _)) (GenLoop.ext _ _ (fun t ↦
          ContinuousMap.congr_fun (basedPeriodRestriction_refl (p := p) (x := x)) (b t)))
  map_comp {n m l} f g := by
    ext a
    induction a using Quotient.inductionOn with
    | _ b =>
      exact congrArg (fun c : GenLoop (Fin (j + 1)) _ (constantPeriodLoop p l x) ↦
        (⟦c⟧ : π_ (j + 1) _ _)) (GenLoop.ext _ _ (fun t ↦
          (ContinuousMap.congr_fun (basedPeriodRestriction_comp (p := p) (x := x)
            (leOfHom f) (leOfHom g)) (b t)).symm))

private theorem subsingleton_colimit_of_eventually_eq (F : ℕ ⥤ Type u)
    (pt : ∀ n, F.obj n) (hpt : ∀ n m (e : n ⟶ m), F.map e (pt n) = pt m)
    (kill : ∀ n (a : F.obj n), ∃ k : ℕ, F.map (homOfLE (Nat.le_add_right n k)) a = pt (n + k)) :
    Subsingleton (colimit F) := by
  have hc (n) (a : F.obj n) : colimit.ι F n a = colimit.ι F 0 (pt 0) := by
    obtain ⟨k, hk⟩ := kill n a
    have hw (i) (e : i ⟶ n + k) (b : F.obj i) :
        colimit.ι F (n + k) (F.map e b) = colimit.ι F i b :=
      ConcreteCategory.congr_hom (colimit.w F e) b
    rw [← hw n (homOfLE (Nat.le_add_right n k)), hk,
      ← hw 0 (homOfLE (Nat.zero_le _)), hpt]
  constructor
  intro a b
  obtain ⟨i, x, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit F) a
  obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit F) b
  exact (hc i x).trans (hc j y).symm

variable {x : K}

/-- The ordinary filtered colimit of the components of the evaluation
fibers is a singleton when every fundamental group element has p-power order. -/
theorem subsingleton_colimit_periodComponents
    (ht : ∀ γ : π_ 1 K x, ∃ k : ℕ, γ ^ (p ^ k) = 1) :
    Subsingleton (colimit (periodComponents p x)) :=
  subsingleton_colimit_of_eventually_eq _ (fun n ↦ ZerothHomotopy.mk (constantPeriodLoop p n x))
    (fun _ _ _ ↦ rfl) (fun _ a ↦ basedPeriodRestriction_eventually_constant_component ht a)

/-- In degree `j+1`, the ordinary filtered colimit of the pointed homotopy
classes is a singleton under the torsion hypothesis in degree `j+2` of `K`. -/
theorem subsingleton_colimit_periodHomotopyGroups {j : ℕ}
    (ht : ∀ γ : π_ (j + 2) K x, ∃ k : ℕ, γ ^ (p ^ k) = 1) :
    Subsingleton (colimit (periodHomotopyGroups p x j)) :=
  subsingleton_colimit_of_eventually_eq _ (fun n ↦ (1 : π_ (j + 1) _ (constantPeriodLoop p n x)))
    (fun _ _ _ ↦ rfl) (fun _ a ↦ basedPeriodRestriction_eventually_one ht a)

end HigherToposTheory.WielandProfiniteSite
