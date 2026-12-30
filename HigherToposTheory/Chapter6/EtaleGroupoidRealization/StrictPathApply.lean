module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexPaste
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictWitness
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictTransfer
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.MateInvariance
import all HigherToposTheory.Chapter6.LTopPushouts
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms
import all HigherToposTheory.Chapter7.ToposSquareCoherence

/-!
HTT 6.3.5.13 (b″), p. 625. Terminal shift as in Keima Akasaka's
Hub #4060 comment 8021263839. Read each source triangle of the apex
comparison on the strict slice square, retaining its original diagonal.
-/

open CategoryTheory Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial
universe u
namespace HigherToposTheory.ShiftSection
open EtaleTransition ProperGeometricMorphisms ToposSquareCoherence CoherentNerveBoundaryFillers

set_option backward.isDefEq.respectTransparency false

variable {X Y M D : LTopStrict.{u}}
  {g : X.val.1 ⟶ Y.val.1} {i : X.val.1 ⟶ M.val.1}
  {r : Y.val.1 ⟶ D.val.1} {k : M.val.1 ⟶ D.val.1}
  (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i)
  (hr : IsInverseImageFunctor r) (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k)

/-- The constant path formula before cancelling the common diagonal. -/
private theorem strictTriangle_lTopSquare {x y z : Tops.{u} _⦋0⦌}
    {a : Edge x y} {b : Edge y z} {d : Edge x z}
    (c : Edge.CompStruct a b d) (A : Δ[2] ⟶ Sq)
    (hc : c.simplex = SSet.yonedaEquiv (A ≫ lTopSquare hg hi hr hk w)) :
    StrictTriangleIso (legIso c) := by
  have hval : SSet.yonedaEquiv.symm c.simplex.1 =
      A ≫ lTopSquare hg hi hr hk w ≫ LTop.{u}.ι := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, hc, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hconst : ∃ v, coherentNerveTrianglePath (SSet.yonedaEquiv.symm c.simplex.1) =
      SSet.const v := by
    rw [hval]
    exact coherentNerveTrianglePath_lTopSquare hg hi hr hk w A
  obtain ⟨h, hiso⟩ := natIsoOfTwoSimplex_of_constant_path
    (C₀ := catInfinity.vertexEquiv x.1) (C₁ := catInfinity.vertexEquiv y.1)
    (C₂ := catInfinity.vertexEquiv z.1)
    (f := edgeInverseImage a) (g := edgeInverseImage b) (h := edgeInverseImage d)
    (SSet.yonedaEquiv.symm c.simplex.1)
    (by
      dsimp only [edgeInverseImage]
      rw [Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact (congrArg Subtype.val c.d₂).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
    (by
      dsimp only [edgeInverseImage]
      rw [Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact (congrArg Subtype.val c.d₀).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
    (by
      dsimp only [edgeInverseImage]
      rw [Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact (congrArg Subtype.val c.d₁).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
    hconst
  exact ⟨h.symm, congrArg Iso.symm hiso⟩

variable {t : Sq ⟶ Tops.{u}} (z : ApexPasting (lTopSquare hg hi hr hk w) t)
  (hm : IsLeftAdjointableSquare (p' := g) (q' := i) (p := k) (q := r)
    (eqToIso (strictComm w)))

include hm in
private theorem strictPaths_lTopSquare :
    StrictPath z.right ∧ StrictPath z.left ∧
    ∃ w' : edgeInverseImage z.left.start ≫ edgeInverseImage z.cmp.left.first =
        edgeInverseImage z.right.start ≫ edgeInverseImage z.cmp.right.first,
      IsLeftAdjointableSquare (strictSquareIso w') := by
  obtain ⟨w', heq, hiff⟩ := strictLegIso_lTopSquare_eq_strictComm hg hi hr hk w
    z.right.src z.left.src z.right.src_eq z.left.src_eq
  refine ⟨strictTriangle_lTopSquare hg hi hr hk w z.right.src _ z.right.src_eq,
    strictTriangle_lTopSquare hg hi hr hk w z.left.src _ z.left.src_eq, w', ?_⟩
  rw [heq] at hiff
  exact hiff.2 hm

include hm in
private theorem compareApexMate_lTopSquare
    (lawP : ApexFaceLaw z.right horn₂₀.ι₀₂) (lawQ : ApexFaceLaw z.left horn₂₀.ι₀₁) :
    IsLeftAdjointableSquare (legIso z.right.dst ≪≫ (legIso z.left.dst).symm) := by
  obtain ⟨hp, hq, w', ha⟩ := strictPaths_lTopSquare hg hi hr hk w z hm
  exact (compareApexMate z lawP lawQ hp hq w').mp ha

end HigherToposTheory.ShiftSection
