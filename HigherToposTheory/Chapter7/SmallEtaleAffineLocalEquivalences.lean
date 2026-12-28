module

public import HigherToposTheory.Chapter7.SmallEtaleAffineRestriction
public import HigherToposTheory.Chapter6.LocalModelStructure.TopologicalLifting

/-! Local equivalences are detected by literal affine restriction on the arbitrary-scheme site. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite SSet
open HigherToposTheory.LocalModelStructure
open scoped TopCat

namespace HigherToposTheory.SmallEtaleLimitSite

universe u

variable (X : Scheme.{u})

/-- Restriction of strict simplicial presheaves to the chosen affine charts. -/
def restrictAffinePresheaves : ((Site X)ᵒᵖ ⥤ SSet.{u}) ⥤ ((AffineSite X)ᵒᵖ ⥤ SSet.{u}) :=
  (Functor.whiskeringLeft _ _ _).obj (smallAffineInclusion X).op

set_option backward.isDefEq.respectTransparency false in
/-- Restriction preserves and detects the original local weak equivalences on the two sites. -/
theorem isLocalEquivalence_restrictAffine_iff {F G : (Site X)ᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G) :
    IsLocalEquivalence (smallAffineTopology X) ((restrictAffinePresheaves X).map f) ↔
      IsLocalEquivalence (topology X) f := by
  rw [isLocalEquivalence_iff_sieve, isLocalEquivalence_iff_sieve]
  let j := smallAffineInclusion X
  constructor
  · intro hf U n a b hab
    apply (topology X).transitive (j.is_cover_of_isCoverDense (topology X) U)
    rintro V g ⟨⟨A, t, k, rfl⟩⟩
    rw [Sieve.pullback_comp]
    apply (topology X).pullback_stable
    have hsq :
        TopCat.diskBoundaryInclusion n ≫ (b ≫ toTop.map (G.map k.op)) =
          (a ≫ toTop.map (F.map k.op)) ≫ toTop.map (f.app (op (j.obj A))) := by
      rw [← Category.assoc, hab, Category.assoc, ← toTop.map_comp, ← f.naturality k.op,
        toTop.map_comp, ← Category.assoc]
    have hA := hf A n (a ≫ toTop.map (F.map k.op)) (b ≫ toTop.map (G.map k.op)) hsq
    have heq : diskRelLiftSieve ((restrictAffinePresheaves X).map f)
        (a ≫ toTop.map (F.map k.op)) (b ≫ toTop.map (G.map k.op)) =
        ((diskRelLiftSieve f a b).pullback k).functorPullback j := by
      ext B h
      change HasTopologicalDiskRelLift (toTop.map (f.app (op (j.obj B))))
          ((a ≫ toTop.map (F.map k.op)) ≫ toTop.map (F.map (j.map h).op))
          ((b ≫ toTop.map (G.map k.op)) ≫ toTop.map (G.map (j.map h).op)) ↔
        HasTopologicalDiskRelLift (toTop.map (f.app (op (j.obj B))))
          (a ≫ toTop.map (F.map (j.map h ≫ k).op))
          (b ≫ toTop.map (G.map (j.map h ≫ k).op))
      simp only [op_comp, Functor.map_comp, Category.assoc]
    rw [heq] at hA
    exact (topology X).superset_covering ((Sieve.functorPushforward_le_iff_le_functorPullback j _ _).2 le_rfl)
      ((Functor.functorPushforward_mem_iff (G := j) (J := smallAffineTopology X) (K := topology X)).mpr hA)
  · intro hf A n a b hab
    exact j.cover_lift (smallAffineTopology X) (topology X) (hf (j.obj A) n a b hab)

end HigherToposTheory.SmallEtaleLimitSite
