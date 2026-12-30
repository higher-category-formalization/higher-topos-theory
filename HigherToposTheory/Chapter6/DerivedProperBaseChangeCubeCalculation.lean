module

public import HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalCochains
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.Embedding.Extend

import HigherToposTheory.Chapter5.CubeSimplexOrientation
import all HigherToposTheory.Chapter5.DiskAttachmentHomology
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalSingular
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalCochains
import all HigherToposTheory.Chapter6.HypercompleteProperBaseChangeStageSheaves
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Opposite

/-!
# The cohomology of the finite free cube and its boundary

Use the strict cube-to-simplex comparison and the relative singular disk
orientation. The nondegenerate relative chains of the standard simplex and its
boundary consist of its identity simplex in the top degree.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape TopologicalSpace Opposite
open scoped Simplicial unitInterval

namespace HigherToposTheory.DerivedProperBaseChange

open ProperBaseChangeCounterexample

private def cubePairLift (d : ℕ) :
    TopPair.toSSetPair.obj (cubeSingularPair d) ≅ CubeSimplexOrientation.singularCubePair.{0} d := by
  let e : Arrow.mk (cubeSingularPair d).map ≅ CubeSimplexOrientation.cubePair.{0} d :=
    Arrow.isoMk (TopCat.isoOfHomeo Homeomorph.ulift.symm)
      (TopCat.isoOfHomeo Homeomorph.ulift.symm) (by ext; rfl)
  let f := TopCat.toSSet.mapArrow.mapIso e
  exact MorphismProperty.Arrow.isoMk (Arrow.leftFunc.mapIso f) (Arrow.rightFunc.mapIso f)
    (Arrow.w f.hom)

private def cubeHomologyOrientation (d : ℕ) :
    integralCoefficient ≅ (TopPair.toSSetPair.obj (cubeSingularPair d)).homology integralCoefficient d :=
  CubeSimplexOrientation.cubeTopHomologyIso d integralCoefficient ≪≫
    (SSetPair.homologyFunctor integralCoefficient d).mapIso (cubePairLift d).symm

private theorem isZero_cubeHomology (d k : ℕ) (hk : k ≠ d) :
    IsZero ((TopPair.toSSetPair.obj (cubeSingularPair d)).homology integralCoefficient k) := by
  let F := SSetPair.homologyFunctor integralCoefficient k
  refine IsZero.of_iso
    (RelativeDiskAttachment.zeroHomology (R := integralCoefficient)
      (RelativeDiskAttachment.isEmpty_diskNewSimplex (n := d) k hk)) ?_
  exact F.mapIso (cubePairLift d ≪≫ CubeSimplexOrientation.singularCubeToSimplexPairIso d) ≪≫
    ((relativeSimplicialHomologyIsoSingularHomology integralCoefficient k).app
      (simplexDiskPair d)).symm

/-- In degree equal to its dimension the actual cube pair has one copy of
the integers, using the dual of the standard simplex orientation. -/
def cubeSingularCohomologyIso (d : ℕ) :
    (relativeSingularCochains (cubeSingularPair d)).homology d ≅ AddCommGrpCat.of ℤ :=
  relativeSingularCohomologyIso (cubeSingularPair d) d (cubeHomologyOrientation d)
    (isZero_cubeHomology d)

/-- The relative integral cohomology of the compact free cube vanishes
outside its dimension, including the case of an empty boundary in dimension zero. -/
theorem isZero_cubeSingularCohomology (d k : ℕ) (hk : k ≠ d) :
    IsZero ((relativeSingularCochains (cubeSingularPair d)).homology k) :=
  isZero_relativeSingularCohomology_of_concentrated (cubeSingularPair d) d
    (cubeHomologyOrientation d) (isZero_cubeHomology d) k hk

/-- An interior-prefix stage box has integral relative cohomology in the
number of free coordinates. -/
def stageBoxInteriorSingularCohomologyIso {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → BasicUnitInterval)
    (h : ∀ i, (0 : unitInterval) ∉ (J i).set ∧ (1 : unitInterval) ∉ (J i).set) :
    (relativeSingularCochains (stageBoxPair hm J)).homology (n + 1 - m) ≅ AddCommGrpCat.of ℤ :=
  (stageBoxSingularCohomologyIso hm J (n + 1 - m)).symm ≪≫
    eqToIso (congrArg (fun P ↦ (relativeSingularCochains P).homology (n + 1 - m))
      (stageSlicePair_eq_cube hm J h)) ≪≫ cubeSingularCohomologyIso (n + 1 - m)

/-- An interior-prefix stage box has no cohomology in any other degree. -/
theorem isZero_stageBoxInteriorSingularCohomology {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → BasicUnitInterval)
    (h : ∀ i, (0 : unitInterval) ∉ (J i).set ∧ (1 : unitInterval) ∉ (J i).set)
    (k : ℕ) (hk : k ≠ n + 1 - m) :
    IsZero ((relativeSingularCochains (stageBoxPair hm J)).homology k) := by
  apply IsZero.of_iso _ (stageBoxSingularCohomologyIso hm J k).symm
  rw [stageSlicePair_eq_cube hm J h]
  exact isZero_cubeSingularCohomology (n + 1 - m) k hk

/-- Integral singular cochains in the integer grading with the original
shift by the dimension of stage `n`. -/
abbrev shiftedRelativeSingularCochains (n : ℕ) (P : TopPair.{0}) :
    CochainComplex AddCommGrpCat.{0} ℤ :=
  ((relativeSingularCochains P).extend embeddingUpNat)⟦(n : ℤ) + 1⟧

private def shiftedRelativeSingularHomologyIso (n : ℕ) (P : TopPair.{0})
    (d : ℤ) (k : ℕ) (h : (n : ℤ) + 1 + d = (k : ℤ)) :
    (shiftedRelativeSingularCochains n P).homology d ≅ (relativeSingularCochains P).homology k :=
  (CochainComplex.ShiftSequence.shiftIso AddCommGrpCat ((n : ℤ) + 1) d (k : ℤ) h).app
      ((relativeSingularCochains P).extend embeddingUpNat) ≪≫
    (relativeSingularCochains P).extendHomologyIso embeddingUpNat (j := k) rfl

private theorem isZero_shiftedRelativeSingularHomology (n : ℕ) (P : TopPair.{0}) (d : ℤ)
    (h : ∀ k : ℕ, (n : ℤ) + 1 + d = (k : ℤ) → IsZero ((relativeSingularCochains P).homology k)) :
    IsZero ((shiftedRelativeSingularCochains n P).homology d) := by
  by_cases hn : 0 ≤ (n : ℤ) + 1 + d
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn
    exact (h k hk).of_iso (shiftedRelativeSingularHomologyIso n P d k hk)
  · let K := relativeSingularCochains P
    let j : ℤ := (n : ℤ) + 1 + d
    have hn' (k : ℕ) : embeddingUpNat.f k ≠ j := by
      change (k : ℤ) ≠ (n : ℤ) + 1 + d
      omega
    have hz := (K.extend_exactAt embeddingUpNat j hn').isZero_homology
    exact hz.of_iso
      ((CochainComplex.ShiftSequence.shiftIso AddCommGrpCat ((n : ℤ) + 1) d j rfl).app
        (K.extend embeddingUpNat))

/-- The whole cube of the original stage contributes its oriented integral
cohomology in degree zero after the stage shift. -/
def shiftedCubeSingularCohomologyIso (n : ℕ) :
    (shiftedRelativeSingularCochains n (cubeSingularPair (n + 1))).homology 0 ≅
      AddCommGrpCat.of ℤ :=
  shiftedRelativeSingularHomologyIso n _ 0 (n + 1) (by simp) ≪≫ cubeSingularCohomologyIso (n + 1)

/-- All other integer degrees of the shifted whole cube vanish. -/
theorem isZero_shiftedCubeSingularCohomology (n : ℕ) (d : ℤ) (hd : d ≠ 0) :
    IsZero ((shiftedRelativeSingularCochains n (cubeSingularPair (n + 1))).homology d) :=
  isZero_shiftedRelativeSingularHomology n _ d fun k hk ↦
    isZero_cubeSingularCohomology (n + 1) k (by omega)

/-- Controlling an interior prefix of length `m` places the single group in
degree `-m` in the original stage shift. -/
def shiftedStageBoxInteriorSingularCohomologyIso {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → BasicUnitInterval)
    (h : ∀ i, (0 : unitInterval) ∉ (J i).set ∧ (1 : unitInterval) ∉ (J i).set) :
    (shiftedRelativeSingularCochains n (stageBoxPair hm J)).homology (-(m : ℤ)) ≅
      AddCommGrpCat.of ℤ :=
  shiftedRelativeSingularHomologyIso n _ (-(m : ℤ)) (n + 1 - m) (by omega) ≪≫
    stageBoxInteriorSingularCohomologyIso hm J h

/-- The shifted interior-prefix complex vanishes in the complementary
integer degrees. -/
theorem isZero_shiftedStageBoxInteriorSingularCohomology {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → BasicUnitInterval)
    (h : ∀ i, (0 : unitInterval) ∉ (J i).set ∧ (1 : unitInterval) ∉ (J i).set)
    (d : ℤ) (hd : d ≠ -(m : ℤ)) :
    IsZero ((shiftedRelativeSingularCochains n (stageBoxPair hm J)).homology d) :=
  isZero_shiftedRelativeSingularHomology n _ d fun k hk ↦
    isZero_stageBoxInteriorSingularCohomology hm J h k (by omega)

/-- An endpoint in a controlled interval gives acyclicity in the shifted
integer grading as well. -/
theorem shiftedStageBoxSingularCochains_acyclic {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → BasicUnitInterval)
    (h : ∃ i, (0 : unitInterval) ∈ (J i).set ∨ (1 : unitInterval) ∈ (J i).set) :
    (shiftedRelativeSingularCochains n (stageBoxPair hm J)).Acyclic := by
  intro d
  apply (exactAt_iff_isZero_homology _ _).mpr
  exact isZero_shiftedRelativeSingularHomology n _ d fun k _ ↦
    ((stageBoxSingularCochains_acyclic hm J h) k).isZero_homology

/-- Opens of the cubical stage carry the pairs given by their intersections
with the original boundary. -/
def cubeOpenPairFunctor (d : ℕ) : Opens (UnitCube d) ⥤ TopPair.{0} where
  obj U := TopPair.ofSubset (X := TopCat.of U) (Subtype.val ⁻¹' unitCubeBoundary d)
  map i := subsetPairMap
    ⟨fun x ↦ ⟨x.val, leOfHom i x.property⟩, continuous_subtype_val.subtype_mk _⟩
    (fun _ h ↦ h)
  map_id _ := MorphismProperty.Arrow.Hom.ext
    (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl))
    (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl))
  map_comp _ _ := MorphismProperty.Arrow.Hom.ext
    (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl))
    (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl))

private def shiftedRelativeSingularCochainFunctor (n : ℕ) :
    TopPair.{0}ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{0} ℤ :=
  (TopPair.toSSetPair ⋙ (SSetPair.chainComplexFunctor AddCommGrpCat.{0}).obj integralCoefficient).op ⋙
    opFunctor _ (down ℕ) ⋙
    (preadditiveYoneda.obj integralCoefficient).mapHomologicalComplex (up ℕ) ⋙
    embeddingUpNat.extendFunctor _ ⋙ shiftFunctor _ ((n : ℤ) + 1)

/-- Pullback along inclusions of opens gives the shifted cochain presheaf
on the actual finite stage. -/
def shiftedCubeSingularCochainPresheaf (n : ℕ) :
    (Opens (UnitCube (n + 1)))ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{0} ℤ :=
  (cubeOpenPairFunctor (n + 1)).op ⋙ shiftedRelativeSingularCochainFunctor n

private def cubeTopOpenPairIso (d : ℕ) :
    (cubeOpenPairFunctor d).obj ⊤ ≅ cubeSingularPair d where
  hom := subsetPairMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h ↦ h)
  inv := subsetPairMap ⟨fun x ↦ ⟨x, trivial⟩, continuous_id.subtype_mk _⟩ (fun _ h ↦ h)
  hom_inv_id := MorphismProperty.Arrow.Hom.ext
    (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl))
    (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl))
  inv_hom_id := MorphismProperty.Arrow.Hom.ext
    (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl))
    (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl))

/-- The presheaf value on the top open is the shifted full cube pair
complex via the inclusion of the top open. -/
def shiftedCubeSingularCochainPresheafTopIso (n : ℕ) :
    (shiftedCubeSingularCochainPresheaf n).obj (op ⊤) ≅
      shiftedRelativeSingularCochains n (cubeSingularPair (n + 1)) :=
  (shiftedRelativeSingularCochainFunctor n).mapIso (cubeTopOpenPairIso (n + 1)).symm.op

/-- The open-box value of the presheaf is the shifted relative singular
cochain complex of the actual box pair. -/
theorem shiftedCubeSingularCochainPresheaf_obj_box {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → BasicUnitInterval) :
    (shiftedCubeSingularCochainPresheaf n).obj (op (cubeOpenBox hm J)) =
      shiftedRelativeSingularCochains n (stageBoxPair hm J) := by
  unfold shiftedCubeSingularCochainPresheaf shiftedRelativeSingularCochainFunctor
    shiftedRelativeSingularCochains relativeSingularCochains
  rfl

/-- Restricting between the original reciprocal strips gives the identity on
a retained stage after identifying both preimages with the whole cube. -/
theorem shiftedCubeSingularCochainPresheaf_restrict {n N M : ℕ}
    (hNM : N ≤ M) (hMn : M ≤ n) :
    let U := Opens.comap (cubicalStage n) (heightStrip (1 / (N + 1 : ℝ)))
    let V := Opens.comap (cubicalStage n) (heightStrip (1 / (M + 1 : ℝ)))
    let hU : U = ⊤ := by
      simp only [U, cubicalStage_preimage_reciprocal_strip, hNM.trans hMn, ite_true]
    let hV : V = ⊤ := by
      simp only [V, cubicalStage_preimage_reciprocal_strip, hMn, ite_true]
    let hVU : V ≤ U := fun _ hx ↦ reciprocalStrip_antitone hNM hx
    (shiftedCubeSingularCochainPresheaf n).map (eqToHom (congrArg op hU.symm) ≫
      (homOfLE hVU).op ≫ eqToHom (congrArg op hV)) =
        𝟙 ((shiftedCubeSingularCochainPresheaf n).obj (op ⊤)) :=
  cubicalStage_restrict_reciprocal_strip hNM hMn (shiftedCubeSingularCochainPresheaf n)

/-- The presheaf value on the stage preimage of a surviving ambient box
is the shifted complex of the literal stage box. -/
theorem shiftedCubeSingularCochainPresheaf_obj_boxStrip {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → BasicUnitInterval) {ε : ℝ} (hε : stageHeight n < ε) :
    (shiftedCubeSingularCochainPresheaf n).obj
      (op (Opens.comap (cubicalStage n) (boxStrip J ε))) =
      shiftedRelativeSingularCochains n (stageBoxPair hm J) := by
  rw [cubicalStage_preimage_box J ε hm, ite_eq_left hε]
  exact shiftedCubeSingularCochainPresheaf_obj_box hm J

private theorem shiftedCubeSingularCochainPresheaf_obj_bot (n : ℕ) :
    IsZero ((shiftedCubeSingularCochainPresheaf n).obj (op ⊥)) := by
  let P := (cubeOpenPairFunctor (n + 1)).obj ⊥
  have hempty (x : P.fst) : False := x.property
  let f : P.fst ⟶ P.snd := TopCat.ofHom
    ⟨fun x ↦ (hempty x).elim, continuous_def.mpr fun _ _ ↦
      isOpen_iff_mem_nhds.mpr fun x _ ↦ (hempty x).elim⟩
  have : IsIso P.map := ⟨f, TopCat.hom_ext (ContinuousMap.ext fun x ↦ (hempty x.val).elim),
    TopCat.hom_ext (ContinuousMap.ext fun x ↦ (hempty x).elim)⟩
  have : IsIso (TopPair.toSSetPair.obj P).hom :=
    inferInstanceAs (IsIso (TopCat.toSSet.map P.map))
  have hz := (TopPair.toSSetPair.obj P).isZero_chainComplex integralCoefficient
  have hd : IsZero (relativeSingularCochains P) :=
    dualFunctor.map_isZero ((opFunctor _ _).map_isZero hz.op)
  have he := (embeddingUpNat.extendFunctor AddCommGrpCat.{0}).map_isZero hd
  exact (shiftFunctor (CochainComplex AddCommGrpCat.{0} ℤ) ((n : ℤ) + 1)).map_isZero he

/-- A discarded stage contributes the zero singular cochain complex on
the actual reciprocal strip preimage. -/
theorem isZero_shiftedCubeSingularCochainPresheaf_discarded {n N : ℕ} (h : n < N) :
    IsZero ((shiftedCubeSingularCochainPresheaf n).obj
      (op (Opens.comap (cubicalStage n) (heightStrip (1 / (N + 1 : ℝ)))))) := by
  rw [cubicalStage_preimage_reciprocal_strip, ite_eq_right (not_le_of_gt h)]
  exact shiftedCubeSingularCochainPresheaf_obj_bot n

end HigherToposTheory.DerivedProperBaseChange
