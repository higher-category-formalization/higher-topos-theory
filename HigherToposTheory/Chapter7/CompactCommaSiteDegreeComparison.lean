module

public import HigherToposTheory.Chapter7.CompactCommaSiteIndex
public import HigherToposTheory.Chapter7.RelativeDegreeCoreSiteChange
public import HigherToposTheory.Chapter7.CompactCommaRepresentedSiteFamily
import all HigherToposTheory.Chapter7.CompactArrowCommaDegrees
import all HigherToposTheory.Chapter6.CartesianSectionDescent
import HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter3.MarkedInternalHom

/-!
# Degree cores of the compact comma on the opposite site

The two Cartesian classifiers differ by opposition on their values. Compare
their representable tests over the whole base, reversing the test simplex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

open MarkedSSet in
set_option backward.isDefEq.respectTransparency false in
private def coefficientCoreIso {E B : SSet.{v}} {p : E ⟶ B} (hp : IsCartesianFibration p)
    (K : SSet.{v}) :
    Over.mk (coefficientProjection K (MarkedSSetOver.mk (natural p hp) p)) ≅
      Over.mk (relativeDiagramCoreBase p K) := by
  let Z := MarkedSSetOver.mk (natural p hp) p
  let W := coefficientCotensor K Z
  have hW : markedAnodyne.rlp W.hom := rlp_coefficientCotensor K Z (rlp_markedAnodyne_naturalHom hp)
  have hm := ((rlp_markedAnodyne_toSharp_iff W.left W.hom.hom).1 hW).2
  have hCore : markedCore W.left = cartesianEdgeSubcomplex W.hom.hom := by
    ext n σ
    change (∀ θ : ⦋1⦌ ⟶ n.unop, SSet.yonedaEquiv.symm (W.left.obj.map θ.op σ) ∈ W.left.marked) ↔
      ∀ a : Δ[1] ⟶ stdSimplex.obj n.unop, IsCartesianEdge W.hom.hom (a ≫ SSet.yonedaEquiv.symm σ)
    constructor
    · intro h a
      obtain ⟨θ, rfl⟩ := stdSimplex.map_surjective a
      rw [SSet.yonedaEquiv_symm_naturality_left]
      exact (hm _).1 (h θ)
    · intro h θ
      rw [hm, ← SSet.yonedaEquiv_symm_naturality_left]
      exact h _
  let : PreservesLimits MarkedSSet.forget.{v} := flatAdjunction.rightAdjoint_preservesLimits
  let g := (ihom (flat.obj K)).map Z.hom
  let c := curry (snd (flat.obj K) (sharp.obj B))
  let e := MarkedSSet.forget.mapIso (ihomFlatIso K Z.left)
  let e' := MarkedSSet.forget.mapIso (ihomFlatIso K (sharp.obj B))
  have h : IsPullback ((pullback.fst g c).hom ≫ e.hom) W.hom.hom
      ((ihom K).map p) (curry (snd K B)) := by
    refine ((IsPullback.of_hasPullback g c).map MarkedSSet.forget).of_iso
      (Iso.refl _) e (Iso.refl _) e' ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.id_comp]; rfl
    · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
    · exact ihom_map_hom_ι (flat.obj K) Z.hom
    · rw [Iso.refl_hom, Category.id_comp]
      have hc : c = curryHom (snd (flat.obj K) (sharp.obj B)) := by
        unfold c curry
        rw [ihom_adjunction_homEquiv]
        rfl
      rw [hc]
      change (curryHom (snd (flat.obj K) (sharp.obj B))).hom ≫
        (ihomSubcomplex (flat.obj K) (sharp.obj B)).ι = _
      rw [curryHom_hom_ι]
      exact congrArg (fun t : K ⊗ B ⟶ B ↦ curry t) (MarkedSSet.snd_hom _ _)
  refine Over.isoMk (g := Over.mk ((cartesianEdgeSubcomplex W.hom.hom).ι ≫ W.hom.hom))
    (Subcomplex.eqToIso hCore) ?_ ≪≫
    cartesianCoreSliceIso (Over.isoMk h.isoPullback h.isoPullback_hom_snd)
  change (Subcomplex.eqToIso hCore).hom ≫ (cartesianEdgeSubcomplex W.hom.hom).ι ≫ W.hom.hom =
    (markedCore W.left).ι ≫ W.hom.hom
  rw [← Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]

set_option backward.isDefEq.respectTransparency false in
private theorem classifierTest_equivalent {E B : SSet.{u+1}} {p : E ⟶ B}
    {a : B ⟶ catInfinity.{u}.op}
    (hp : ClassifiesLargeCartesianFibration p (a ≫ catInfinity.oppositeIso.hom))
    (C : SmallQuasicategory.{u}) {K : SSet.{u+1}} (e : catInfinity.lift C ≅ K) :
    CartesianFibrationsEquivalent (classifierCoefficientOver a C).hom (relativeDiagramCoreBase p K) := by
  let Z := MarkedSSetOver.mk (MarkedSSet.natural p hp.1) p
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := MarkedSSet.rlp_markedAnodyne_naturalHom hp.1
  have hcl := CartesianSectionDescent.cartesianFibrationClassifiedBy_natural hp.1 a hp.2
  obtain ⟨m, hm⟩ := cartesianClassifierCoefficientProvider a Z hZ hcl C
  let : catInfinity.{u}.op.Quasicategory := quasicategory_op
  have hs : rightFibrations (classifierCoefficientOver a C).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have ht := MarkedSSet.rightFibrations_coefficientProjection (catInfinity.lift C) Z hZ
  have he := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence m hs ht).1 hm
  have hc := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    ((isRightFibration_iff_rightFibrations _).2 ht)).2
  let i := coefficientCoreIso hp.1 (catInfinity.lift C) ≪≫ (relativeDiagramCores hp.1).mapIso e.symm.op
  exact CartesianFibrationsEquivalent.trans (q := MarkedSSet.coefficientProjection (catInfinity.lift C) Z)
    ⟨m.left, m.w, fun _ _ ↦ hc _, he⟩ (.of_iso ((Over.forget B).mapIso i) i.hom.w)

end
end HigherToposTheory
