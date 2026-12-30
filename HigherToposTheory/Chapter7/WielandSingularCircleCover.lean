module

public import HigherToposTheory.Chapter1.SingularCoveringLifts
public import HigherToposTheory.Chapter7.WielandCircleDeckKernel

/-!
# Singular covering maps in Wieland's example

The actual circle diagram of HTT Warning 7.2.2.31 has genuine singular
covering maps. Each canonical period reduction induces a degreewise surjective
Kan fibration, with unique lifts after choosing the value at a simplex point.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandProfiniteSite

variable (p : ℕ) [Fact p.Prime]

/-- The singular complexes of the original covariant circle diagram. -/
def wielandSingularCircleFunctor : WielandObj p ⥤ SSet.{0} :=
  wielandCircleFunctor p ⋙ TopCat.toSSet

/-- Every original site morphism induces an actual Kan fibration after taking singular complexes. -/
theorem wielandSingularCircleFunctor_map_fibration {X Y : WielandObj p} (f : X ⟶ Y) :
    Fibration ((wielandSingularCircleFunctor p).map f) :=
  singularMap_fibration_of_covering _ (wielandCircleFunctor_map_isCoveringMap f)

/-- Every canonical circle period reduction is degreewise surjective on actual singular simplices. -/
theorem wielandSingularCircleFunctor_proj_surjective {m n : ℕ} (h : n ≤ m)
    (k : SimplexCategoryᵒᵖ) :
    Function.Surjective (((wielandSingularCircleFunctor p).map (proj h)).app k) := by
  apply singularMap_surjective_of_covering _ (wielandCircleFunctor_map_isCoveringMap (proj h))
  intro x
  obtain ⟨y, hy⟩ := circleProjection_surjective (p := p) h x
  exact ⟨y, (wielandCircleFunctor_map_proj h y).trans hy⟩

/-- A specified point over a point of a singular simplex determines its unique
lift in the actual original circle diagram. -/
theorem wielandSingularCircleFunctor_proj_existsUnique_lift {m n : ℕ} (h : n ≤ m)
    {k : ℕ} (f : (wielandSingularCircleFunctor p).obj ⟨n⟩ _⦋k⦌)
    (z : Convexity.StdSimplex ℝ (Fin (k + 1))) (e : wielandCircle p m)
    (he : circleProjection h e = ((wielandCircleFunctor p).obj ⟨n⟩).toSSetObjEquiv _ f z) :
    ∃! g : (wielandSingularCircleFunctor p).obj ⟨m⟩ _⦋k⦌,
      ((wielandCircleFunctor p).obj ⟨m⟩).toSSetObjEquiv _ g z = e ∧
      ((wielandSingularCircleFunctor p).map (proj h)).app _ g = f := by
  apply existsUnique_singularSimplex_lift _ (wielandCircleFunctor_map_isCoveringMap (proj h))
  exact (wielandCircleFunctor_map_proj h e).trans he

/-- In every singular degree the original finite kernel acts simply transitively
on each fiber. The unique translation is already determined by the simplex's
value at any chosen point, by uniqueness of continuous covering lifts. -/
theorem wielandSingularCircleFunctor_proj_eq_iff_existsUnique_translation {m n : ℕ}
    (h : n ≤ m) (k : ℕ)
    (f g : (wielandSingularCircleFunctor p).obj ⟨m⟩ _⦋k⦌) :
    ((wielandSingularCircleFunctor p).map (proj h)).app _ f =
      ((wielandSingularCircleFunctor p).map (proj h)).app _ g ↔
    ∃! a : (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n))).toAddMonoidHom.ker,
      ((wielandSingularCircleFunctor p).map (translate m a.val)).app _ f = g := by
  let E := (wielandCircleFunctor p).obj ⟨m⟩
  let T := (wielandCircleFunctor p).obj ⟨n⟩
  let v : Convexity.StdSimplex ℝ (Fin (k + 1)) := Convexity.StdSimplex.single 0
  let P := ((wielandSingularCircleFunctor p).map (proj h)).app (op ⦋k⦌)
  have hP (s : (wielandSingularCircleFunctor p).obj ⟨m⟩ _⦋k⦌) :
      T.toSSetObjEquiv _ (P s) v = circleProjection h (E.toSSetObjEquiv _ s v) := by
    change (wielandCircleFunctor p).map (proj h) (E.toSSetObjEquiv _ s v) = _
    exact wielandCircleFunctor_map_proj _ _
  have ht (a : ZMod (p ^ m)) : E.toSSetObjEquiv _
      (((wielandSingularCircleFunctor p).map (translate m a)).app _ f) v =
        (show wielandCircle p m from E.toSSetObjEquiv _ f v) + circleTranslation m a := by
    let x : wielandCircle p m := E.toSSetObjEquiv _ f v
    change circleProjection (by rfl : m ≤ m) x + circleTranslation m ((translate m a).toFun 0) =
      x + circleTranslation m a
    rw [circleProjection_refl, translate_zero_apply]
  have hfix (a : (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n))).toAddMonoidHom.ker) :
      P (((wielandSingularCircleFunctor p).map (translate m a.val)).app _ f) = P f := by
    have ha := congrArg (fun b => (wielandSingularCircleFunctor p).map b)
      (translate_comp_proj_eq_proj h a.property)
    rw [Functor.map_comp] at ha
    exact congrArg (fun b : (wielandSingularCircleFunctor p).obj ⟨m⟩ ⟶
      (wielandSingularCircleFunctor p).obj ⟨n⟩ => b.app (op ⦋k⦌) f) ha
  constructor
  · intro he
    have hpoints : circleProjection h (E.toSSetObjEquiv _ f v) =
        circleProjection h (E.toSSetObjEquiv _ g v) := by
      rw [← hP f, ← hP g, he]
    obtain ⟨a, ha, hu⟩ := (circleProjection_eq_iff_exists_unique_kernelTranslation h
      (E.toSSetObjEquiv _ f v) (E.toSSetObjEquiv _ g v)).1 hpoints
    obtain ⟨s, hs, hsu⟩ := wielandSingularCircleFunctor_proj_existsUnique_lift p h
      (P g) v (E.toSSetObjEquiv _ g v) (hP g).symm
    have hgs : g = s := hsu g ⟨rfl, rfl⟩
    refine ⟨a, ?_, ?_⟩
    · refine (hsu _ ⟨?_, (hfix a).trans he⟩).trans hgs.symm
      rw [ht, ha]
    · intro b hb
      apply hu b
      rw [← ht, hb]
  · rintro ⟨a, ha, _⟩
    exact (hfix a).symm.trans (congrArg P ha)

end HigherToposTheory.WielandProfiniteSite
