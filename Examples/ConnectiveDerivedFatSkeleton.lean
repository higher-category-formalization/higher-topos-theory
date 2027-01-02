module

import HigherToposTheory.Chapter5.ConnectiveDerivedFatSkeleton
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Examples for the constructive fat-skeleton / eventual-constant cone route

Discriminating witnesses and negative controls for
`HigherToposTheory.Chapter5.ConnectiveDerivedFatSkeleton` (toward HTT Example 5.5.8.21,
Hub #4077 / #5469):

1. **Moving fat-skeleton filtration** (`vertexOne_not_mem_stageZero`,
   `vertexOne_mem_stageOne`, `fatSkeletonSubcomplex_zero_ne_one`):
   the `0`-simplex `⦋1⦌ₛ` of `SemiSimplexIndex.{0}` lies in `fatSkeletonSubcomplex 1` but not
   in `fatSkeletonSubcomplex 0`, separating stages `0` and `1`; `isPushout_fatSkeletonStep 0`,
   `isPullback_fatSkeletonDiagramStep 0 Δ[1]`, and `isColimit_fatSkeletonFiltration` witness
   the pushout/pullback steps and exhaustion colimit.
2. **Good truncation `goodTruncGE` positive & negative controls**
   (`quasiIso_goodTruncGEι_intShiftOne`, `not_quasiIso_goodTruncGEι_intZero`):
   - On `ℤ[1]` (`H_0 = 0`), `goodTruncGE 1 (ℤ[1])` vanishes strictly in degree `0` and
     `goodTruncGEι 1 (ℤ[1])` is a quasi-isomorphism.
   - Negative control: on `ℤ[0]` (`H_0 ≅ ℤ ≠ 0`), `goodTruncGEι 1 (ℤ[0])` is NOT a
     quasi-isomorphism.
3. **Growing constructive cone tower (`ConeTowerData`) & projective preservation**
   (`growingIntTower`, `growingIntTower_stageZero_X_one_isZero`,
   `growingIntTower_stageOne_X_one_not_isZero`):
   starting from `ℤ[0]` and attaching `ℤ[n]` at stage `n` via `0` yields a non-constant cone
   tower where `(stage 0).X 1` is zero while `(stage 1).X 1` is non-zero (retaining a `ℤ`
   summand), with unconditional colimit `isColimitConeTower`, homology stabilization
   `quasiIsoAt_coneTower_cocone_ι`, and preservation under `preadditiveCoyoneda.obj (op ℤ)`
   (`preadditiveCoyoneda_preserves_stabilizingTower_quasiIso`).
4. **Signed-tail mapping cone & heart-retraction controls**
   (`quasiIso_degreeZeroHomologyAugmentation_intZero`,
   `not_quasiIso_degreeZeroHomologyAugmentation_intShiftOne`,
   `no_retract_intShiftOne_degreeZeroStalk`):
   - `homotopyCofiberSignedTailIso` identifies `ℤ[1]` with the literal mapping cone of its
     signed tail `signedTailAttaching (ℤ[1])`.
   - `degreeZeroHomologyAugmentation (ℤ[0])` is a quasi-isomorphism.
   - Negative control: `degreeZeroHomologyAugmentation (ℤ[1])` is NOT a quasi-isomorphism,
     and `ℤ[1]` admits no homology retraction into any degree-zero stalk `M[0]`.
5. **Bisimplicial abelian diagonal adjunction & weak-equivalence witness**:
   `abDiagonalAdjunction.{0}`, `forgetAbCotensorDiagramIso`, and
   `simplicialGeometricWeakEquivalences_forget_abConstToCotensor` instantiated on the
   nontrivial simplicial abelian group `reducedSphereCopower 1 (AddCommGrpCat.of ℤ)`.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology
open HigherToposTheory.ConnectiveDerivedFatSkeleton
open HigherToposTheory.ConnectiveDerivedProjectiveStalks
open scoped Simplicial

namespace HigherToposTheory.Examples.ConnectiveDerivedFatSkeleton

/-! ### 1. Moving fat-skeleton filtration -/

/-- The `0`-simplex of `SemiSimplexIndex.{0}` picking out the object `⦋1⦌ₛ`. -/
def vertexOne : HigherToposTheory.SemiSimplexCoskeletal.SemiSimplexIndex.{0} _⦋0⦌ :=
  (Functor.const (Fin 1)).obj (op (AsSmall.up.obj ⦋1⦌ₛ))

theorem vertexOne_not_mem_stageZero :
    vertexOne ∉ (fatSkeletonSubcomplex.{0} 0).obj (op ⦋0⦌) := by
  intro h
  have h0 : (AsSmall.down.obj (vertexOne.obj 0).unop).len ≤ 0 := h 0
  exact (by decide : ¬ (1 ≤ 0)) h0

theorem vertexOne_mem_stageOne :
    vertexOne ∈ (fatSkeletonSubcomplex.{0} 1).obj (op ⦋0⦌) := by
  intro i
  exact le_rfl

/-- Strict separation of fat-skeleton stages `0` and `1`. -/
theorem fatSkeletonSubcomplex_zero_ne_one :
    fatSkeletonSubcomplex.{0} 0 ≠ fatSkeletonSubcomplex.{0} 1 := by
  intro h
  have hmem : vertexOne ∈ (fatSkeletonSubcomplex.{0} 0).obj (op ⦋0⦌) := by
    rw [h]
    exact vertexOne_mem_stageOne
  exact vertexOne_not_mem_stageZero hmem

example :
    IsPushout
      (fatSkeletonBoundaryMap.{0} 0)
      (simplicialLeftConeDiagram.app (ProperFaceIndex.{0} 0))
      (SSet.Subcomplex.homOfLE (fatSkeletonSubcomplex_mono (Nat.le_succ 0)))
      (fatSkeletonConeMap.{0} 0) :=
  isPushout_fatSkeletonStep.{0} 0

example :
    IsPullback
      ((MonoidalClosed.pre (SSet.Subcomplex.homOfLE
        (fatSkeletonSubcomplex_mono.{0} (Nat.le_succ 0)))).app (Δ[1] : SSet.{0}))
      ((MonoidalClosed.pre (fatSkeletonConeMap.{0} 0)).app (Δ[1] : SSet.{0}))
      ((MonoidalClosed.pre (fatSkeletonBoundaryMap.{0} 0)).app (Δ[1] : SSet.{0}))
      ((MonoidalClosed.pre (simplicialLeftConeDiagram.app
        (ProperFaceIndex.{0} 0))).app (Δ[1] : SSet.{0})) :=
  isPullback_fatSkeletonDiagramStep.{0} 0 (Δ[1] : SSet.{0})

example : IsColimit fatSkeletonCocone.{0} :=
  isColimit_fatSkeletonFiltration.{0}

/-! ### 2. Good truncation `goodTruncGE` positive and negative controls -/

/-- The stalk chain complex `ℤ[n]` in `ChainComplex AddCommGrpCat.{0} ℕ`. -/
noncomputable abbrev intStalk (n : ℕ) : ChainComplex AddCommGrpCat.{0} ℕ :=
  (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n).obj (AddCommGrpCat.of ℤ)

private theorem not_isZero_int : ¬ IsZero (AddCommGrpCat.of ℤ) := by
  intro hz
  have h10 : (1 : ℤ) = 0 := by
    have h := congrArg (fun f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => f.hom 1)
      (hz.eq_of_src (𝟙 (AddCommGrpCat.of ℤ)) 0)
    exact h
  exact one_ne_zero h10

private theorem not_isZero_homology_intStalk (n : ℕ) :
    ¬ IsZero ((intStalk n).homology n) := by
  intro hz
  exact not_isZero_int
    (hz.of_iso (HomologicalComplex.singleObjHomologySelfIso
      (ComplexShape.down ℕ) n (AddCommGrpCat.of ℤ)).symm)

/-- Positive control: `goodTruncGE 1 (ℤ[1])` vanishes strictly in degree `0` and its canonical
inclusion `goodTruncGEι 1 (ℤ[1])` is a quasi-isomorphism. -/
example : IsZero ((goodTruncGE 1 (intStalk 1)).X 0) :=
  goodTruncGE_isZero_of_lt 1 (intStalk 1) (by decide)

theorem quasiIso_goodTruncGEι_intShiftOne :
    QuasiIso (goodTruncGEι 1 (intStalk 1)) := by
  rw [goodTruncGEι_quasiIso_iff]
  intro d hd
  have hd0 : d = 0 := by omega
  subst hd0
  exact ShortComplex.exact_of_isZero_X₂ _
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 1 (AddCommGrpCat.of ℤ) 0
      (by decide))

/-- Negative control: `goodTruncGEι 1 (ℤ[0])` is NOT a quasi-isomorphism because
`H_0(ℤ[0]) ≅ ℤ ≠ 0`. -/
theorem not_quasiIso_goodTruncGEι_intZero :
    ¬ QuasiIso (goodTruncGEι 1 (intStalk 0)) := by
  intro hq
  have hex : (intStalk 0).ExactAt 0 := (goodTruncGEι_quasiIso_iff 1 (intStalk 0)).1 hq 0 (by decide)
  exact not_isZero_homology_intStalk 0
    ((HomologicalComplex.exactAt_iff_isZero_homology (intStalk 0) 0).1 hex)

/-! ### 3. Growing constructive cone tower and projective preservation -/

/-- A genuinely moving `ConeTowerData AddCommGrpCat.{0}` starting from `ℤ[0]` and attaching
`ℤ[n]` at stage `n` via the zero chain map. -/
noncomputable def growingIntTower : ConeTowerData AddCommGrpCat.{0} where
  base := intStalk 0
  step n _ :=
    ⟨intStalk n,
      ⟨fun d hd => HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) n
        (AddCommGrpCat.of ℤ) d (Nat.ne_of_lt hd)⟩,
      0⟩

/-- Stage `0` vanishes in degree `1`. -/
theorem growingIntTower_stageZero_X_one_isZero :
    IsZero ((growingIntTower.stage 0).X 1) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 (AddCommGrpCat.of ℤ) 1
    (by decide)

/-- Stage `1` is non-zero in degree `1` (it acquires a split `ℤ` summand from the attached
`ℤ[0]` shifted into degree `1`), showing the cone tower genuinely grows. -/
theorem growingIntTower_stageOne_X_one_not_isZero :
    ¬ IsZero ((growingIntTower.stage 1).X 1) := by
  intro hz
  let hrel : (ComplexShape.down ℕ).Rel 1 0 := rfl
  let i : (intStalk 0).X 0 ⟶ (growingIntTower.stage 1).X 1 :=
    HomologicalComplex.homotopyCofiber.inlX (growingIntTower.attachingMap 0) 0 1 hrel
  let p : (growingIntTower.stage 1).X 1 ⟶ (intStalk 0).X 0 :=
    (HomologicalComplex.homotopyCofiber.XIsoBiprod (growingIntTower.attachingMap 0) 1 0 hrel).hom ≫
      biprod.fst
  have hip : i ≫ p = 𝟙 ((intStalk 0).X 0) :=
    (HomologicalComplex.homotopyCofiber.inlX_XIsoBiprod_hom_assoc _ 0 1 hrel biprod.fst).trans
      biprod.inl_fst
  have hz0 : IsZero ((intStalk 0).X 0) := by
    rw [IsZero.iff_id_eq_zero, ← hip]
    have hzero : p = 0 := hz.eq_of_src p 0
    rw [hzero, comp_zero]
  exact not_isZero_int
    (hz0.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (AddCommGrpCat.of ℤ)).symm)

noncomputable example : IsColimit growingIntTower.toStabilizingTower.cocone :=
  growingIntTower.isColimitConeTower

example : QuasiIsoAt (growingIntTower.toStabilizingTower.cocone.ι.app 2) 1 :=
  growingIntTower.quasiIsoAt_coneTower_cocone_ι 1 2 le_rfl

/-- `ℤ` is projective in `AddCommGrpCat.{0}`. -/
instance projective_int : Projective (AddCommGrpCat.of ℤ) where
  factors {E X} f e _ := by
    obtain ⟨b, hb⟩ := (AddCommGrpCat.epi_iff_surjective e).1 inferInstance (f.hom 1)
    refine ⟨AddCommGrpCat.ofHom (zmultiplesHom E b), ?_⟩
    ext
    simpa [zmultiplesHom] using hb

/-- Positive control: `preadditiveCoyoneda.obj (op ℤ)` preserves both the eventual-constant
colimit cocone of `growingIntTower` and quasi-isomorphisms on its colimit. -/
example :
    let F := preadditiveCoyoneda.obj (op (AddCommGrpCat.of ℤ))
    Nonempty (IsColimit ((F.mapHomologicalComplex (ComplexShape.down ℕ)).mapCocone
        growingIntTower.toStabilizingTower.cocone)) ∧
      QuasiIso ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (growingIntTower.toStabilizingTower.isColimitCocone.desc
          ({ pt := growingIntTower.toStabilizingTower.cocone.pt
             ι := 𝟙 _ ≫ growingIntTower.toStabilizingTower.cocone.ι } :
            Cocone growingIntTower.toStabilizingTower.diagram))) :=
  StabilizingChainTower.preadditiveCoyoneda_preserves_stabilizingTower_quasiIso
    (AddCommGrpCat.of ℤ) (𝟙 growingIntTower.toStabilizingTower.diagram) (fun _ => inferInstance)

/-! ### 4. Signed-tail mapping cone and heart-retraction controls -/

noncomputable example :
    HomologicalComplex.homotopyCofiber (signedTailAttaching (intStalk 1)) ≅ intStalk 1 :=
  homotopyCofiberSignedTailIso (intStalk 1)

example :
    HomologicalComplex.homotopyCofiber.inr (signedTailAttaching (intStalk 1)) ≫
        (homotopyCofiberSignedTailIso (intStalk 1)).hom =
      degreeZeroStalkInclusion (intStalk 1) :=
  homotopyCofiberSignedTailIso_inr (intStalk 1)

/-- Positive control: `degreeZeroHomologyAugmentation (ℤ[0])` is a quasi-isomorphism. -/
theorem quasiIso_degreeZeroHomologyAugmentation_intZero :
    QuasiIso (degreeZeroHomologyAugmentation (intStalk 0)) := by
  rw [quasiIso_degreeZeroHomologyAugmentation_iff]
  intro n
  exact (HomologicalComplex.exactAt_iff_isZero_homology (intStalk 0) (n + 1)).1
    (ShortComplex.exact_of_isZero_X₂ _
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 (AddCommGrpCat.of ℤ) (n + 1)
        (Nat.succ_ne_zero n)))

/-- Negative control: `degreeZeroHomologyAugmentation (ℤ[1])` is NOT a quasi-isomorphism. -/
theorem not_quasiIso_degreeZeroHomologyAugmentation_intShiftOne :
    ¬ QuasiIso (degreeZeroHomologyAugmentation (intStalk 1)) := by
  intro hq
  exact not_isZero_homology_intStalk 1
    ((quasiIso_degreeZeroHomologyAugmentation_iff (intStalk 1)).1 hq 0)

/-- Negative control: `ℤ[1]` cannot be a homology retract of any degree-zero stalk `M[0]`. -/
theorem no_retract_intShiftOne_degreeZeroStalk (M : AddCommGrpCat.{0}) :
    IsEmpty (∀ n : ℕ, Retract ((intStalk 1).homology (n + 1))
      (((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) 0).obj M).homology
        (n + 1))) :=
  ⟨fun hRet => not_isZero_homology_intStalk 1
    (isZero_homology_succ_of_retract_degreeZeroStalk (intStalk 1) M hRet 0)⟩

/-! ### 5. Bisimplicial abelian diagonal adjunction and weak-equivalence witness -/

noncomputable example : abDiagonal.{0} ⊣ abCotensorDiagram.{0} :=
  abDiagonalAdjunction.{0}

example :
    abDiagonal.{0} ⋙ forgetSimplicialAb.{0} =
      forgetAbBisimplicial.{0} ⋙ BisimplicialDiagonal.diagonal.{0} :=
  forget_abDiagonal.{0}

noncomputable example :
    forgetAbBisimplicial.{0}.obj
        (abCotensorDiagram.{0}.obj (reducedSphereCopower 1 (AddCommGrpCat.of ℤ))) ≅
      BisimplicialDiagonal.cotensorDiagram.{0}.obj
        (forgetSimplicialAb.{0}.obj (reducedSphereCopower 1 (AddCommGrpCat.of ℤ))) :=
  forgetAbCotensorDiagramIso (reducedSphereCopower 1 (AddCommGrpCat.of ℤ))

example :
    (forgetSimplicialAb.{0}.obj (reducedSphereCopower 1 (AddCommGrpCat.of ℤ))).KanComplex :=
  kanComplex_forgetSimplicialAb (reducedSphereCopower 1 (AddCommGrpCat.of ℤ))

example :
    simplicialGeometricWeakEquivalences
      (forgetSimplicialAb.{0}.map
        ((abConstToCotensor.{0}.app (reducedSphereCopower 1 (AddCommGrpCat.of ℤ))).app (op ⦋1⦌))) :=
  simplicialGeometricWeakEquivalences_forget_abConstToCotensor
    (reducedSphereCopower 1 (AddCommGrpCat.of ℤ)) (op ⦋1⦌)

end HigherToposTheory.Examples.ConnectiveDerivedFatSkeleton
