module

public import HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients

import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter6.ArrowsOfRightFibrations
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.LTopSubcategory
import HigherToposTheory.Chapter7.PointedObjects
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CylinderMappingFiber
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.LastOuterHornFilling
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout

/-!
# Universal section comparison for `lTopMarkedFibration`

This module compares the fiberwise pointed-arrow coefficient right fibration
`lTopArrowInitialProj : lTopArrowInitialSub ⟶ (LTop.{u}).op` (spanned by arrows `x ⟶ o` in the
fibers of `lTopMarkedFibration` whose target `o` is initial in its fiber) with the universal
overcategory right fibration `(Z_E)_{/ u₀} ⟶ Z_E`, where `u₀` is an initial vertex in the fiber
of `Z_E = lTopMarkedFibration.left.obj` over `𝒮ᵒᵖ ∈ (LTop.{u}).op`.

Main exports:
* `coefficientCotensorPointIso`, `coefficientProjectionPointIso`: canonical strict isomorphisms
  identifying `Coeff_0(Z)` with `MarkedSSet.markedCore Z.left` over the base `S`.
* `lTopUniversalInitialVertex`, `lTopOverInitialMarked`, `rlp_lTopOverInitialMarked`: the
  pullback-marked overcategory `(Z_E)_{/ u₀}` over `(LTop.{u}).op`.
* `lTopArrowInitialSub`, `lTopArrowInitialProj`, `lTopArrowInitialEvalZero`: the right fibration
  of fiberwise arrows ending at a fiberwise-initial object, together with evaluation at `0 ∈ Δ¹`.
* `rightFibrationZigzag_arrowInitialPullback_overInitial`: for any section `σ` of
  `Coeff_0(lTopMarkedFibration) ⟶ (LTop.{u}).op` with underlying section `σ_E : (LTop.{u}).op ⟶ Z_E`,
  there is a `RightFibrationZigzag` over `(LTop.{u}).op` connecting
  `pullback lTopArrowInitialEvalZero.left σ.left` to
  `pullback (simplicialOvercategoryProjection (const u₀)) σ_E`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp arrowEndpoints
  cylinderMappingFiber cylinderMappingFiber_kanComplex
  HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
  IsFinal IsInitial kanComplex_pullback_of_rightFibrations opEdgeMap
  pointCotensorNatIso pointCotensorNatIso_hom_app quasicategory_ulift_iff rightFibrations)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

/-! ### Section 1: Point-coefficient isomorphism `Coeff_0(Z) ≅ markedCore Z.left` -/

private def toFlatPoint (X : MarkedSSet.{v}) : X ⟶ MarkedSSet.flat.obj (Δ[0] : SSet.{v}) where
  hom := stdSimplex.isTerminalObj₀.from X.obj
  map_mem {_e} _ := ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private theorem toFlatPoint_unique {X : MarkedSSet.{v}}
    (f : X ⟶ MarkedSSet.flat.obj (Δ[0] : SSet.{v})) : f = toFlatPoint X := by
  apply MarkedSSet.Hom.ext
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Natural isomorphism `ihom (Δ[0]^♭) M ≅ M` in `MarkedSSet`. -/
private def flatPointIhomIso (M : MarkedSSet.{v}) :
    (ihom (MarkedSSet.flat.obj (Δ[0] : SSet.{v}))).obj M ≅ M where
  hom := lift (toFlatPoint _) (𝟙 _) ≫ (ihom.ev (MarkedSSet.flat.obj (Δ[0] : SSet.{v}))).app M
  inv := curry (snd (MarkedSSet.flat.obj (Δ[0] : SSet.{v})) M)
  hom_inv_id := by
    let U := MarkedSSet.flat.obj (Δ[0] : SSet.{v})
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_id_eq_ev, whiskerLeft_snd]
    have hEq : snd U ((ihom U).obj M) ≫ lift (toFlatPoint ((ihom U).obj M)) (𝟙 _) =
        𝟙 (U ⊗ (ihom U).obj M) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact (toFlatPoint_unique _).trans (toFlatPoint_unique _).symm
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
    calc
      snd U ((ihom U).obj M) ≫
          lift (toFlatPoint ((ihom U).obj M)) (𝟙 _) ≫ (ihom.ev U).app M
        = (snd U ((ihom U).obj M) ≫ lift (toFlatPoint ((ihom U).obj M)) (𝟙 _)) ≫
            (ihom.ev U).app M := (Category.assoc _ _ _).symm
      _ = 𝟙 _ ≫ (ihom.ev U).app M := congrArg (· ≫ (ihom.ev U).app M) hEq
      _ = (ihom.ev U).app M := Category.id_comp _
  inv_hom_id := by
    let U := MarkedSSet.flat.obj (Δ[0] : SSet.{v})
    change curry (snd U M) ≫ lift (toFlatPoint ((ihom U).obj M)) (𝟙 _) ≫ (ihom.ev U).app M = 𝟙 M
    rw [← Category.assoc]
    have hLift : curry (snd U M) ≫ lift (toFlatPoint ((ihom U).obj M)) (𝟙 _) =
        lift (toFlatPoint M) (𝟙 M) ≫ (U ◁ curry (snd U M)) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact (toFlatPoint_unique _).trans (toFlatPoint_unique _).symm
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
          lift_snd_assoc, Category.id_comp]
    rw [hLift, Category.assoc]
    have hEv : U ◁ curry (snd U M) ≫ (ihom.ev U).app M = snd U M := by
      rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    rw [hEv]
    exact lift_snd (toFlatPoint M) (𝟙 M)

private theorem flatPointIhomIso_natural {M N : MarkedSSet.{v}} (f : M ⟶ N) :
    (ihom (MarkedSSet.flat.obj (Δ[0] : SSet.{v}))).map f ≫ (flatPointIhomIso N).hom =
      (flatPointIhomIso M).hom ≫ f := by
  let U := MarkedSSet.flat.obj (Δ[0] : SSet.{v})
  change (ihom U).map f ≫ (lift (toFlatPoint _) (𝟙 _) ≫ (ihom.ev U).app N) =
    (lift (toFlatPoint _) (𝟙 _) ≫ (ihom.ev U).app M) ≫ f
  rw [← Category.assoc]
  have h1 : (ihom U).map f ≫ lift (toFlatPoint _) (𝟙 _) =
      lift (toFlatPoint _) (𝟙 _) ≫ (U ◁ (ihom U).map f) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact (toFlatPoint_unique _).trans (toFlatPoint_unique _).symm
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
        lift_snd_assoc, Category.id_comp]
  rw [h1, Category.assoc, Category.assoc]
  exact congrArg (lift (toFlatPoint _) (𝟙 _) ≫ ·) ((ihom.ev U).naturality f)

/-- Canonical isomorphism `MarkedSSet.coefficientCotensor Δ[0] Z ≅ Z` in `MarkedSSetOver S`. -/
def coefficientCotensorPointIso {S : SSet.{v}} (Z : MarkedSSetOver S) :
    MarkedSSet.coefficientCotensor (Δ[0] : SSet.{v}) Z ≅ Z := by
  let U := MarkedSSet.flat.obj (Δ[0] : SSet.{v})
  let p := MarkedSSet.coefficientCotensor (Δ[0] : SSet.{v}) Z
  have hInvHom : curry (snd U (MarkedSSet.sharp.obj S)) ≫
      (flatPointIhomIso (MarkedSSet.sharp.obj S)).hom = 𝟙 (MarkedSSet.sharp.obj S) :=
    (flatPointIhomIso (MarkedSSet.sharp.obj S)).inv_hom_id
  let homL : p.left ⟶ Z.left :=
    pullback.fst ((ihom U).map Z.hom) (curry (snd U (MarkedSSet.sharp.obj S))) ≫
      (flatPointIhomIso Z.left).hom
  let invL : Z.left ⟶ p.left :=
    pullback.lift ((flatPointIhomIso Z.left).inv) Z.hom (by
      apply (cancel_mono (flatPointIhomIso (MarkedSSet.sharp.obj S)).hom).1
      rw [Category.assoc, Category.assoc, hInvHom, Category.comp_id,
        flatPointIhomIso_natural, Iso.inv_hom_id_assoc])
  refine Over.isoMk { hom := homL, inv := invL, hom_inv_id := ?_, inv_hom_id := ?_ } ?_
  · apply pullback.hom_ext
    · dsimp only [homL, invL]
      rw [Category.assoc, pullback.lift_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        Category.id_comp]
    · dsimp only [homL, invL]
      rw [Category.assoc, pullback.lift_snd, Category.assoc, ← flatPointIhomIso_natural,
        pullback.condition_assoc, hInvHom, Category.comp_id, Category.id_comp]
  · dsimp only [homL, invL]
    rw [pullback.lift_fst_assoc, Iso.inv_hom_id]
  · change homL ≫ Z.hom = p.hom
    dsimp only [homL]
    rw [Category.assoc, ← flatPointIhomIso_natural, pullback.condition_assoc, hInvHom,
      Category.comp_id]
    rfl

theorem coefficientCotensorPointIso_natural {S : SSet.{v}} {Z W : MarkedSSetOver S} (f : Z ⟶ W) :
    (coefficientCotensorPost (Δ[0] : SSet.{v}) f) ≫ (coefficientCotensorPointIso W).hom =
      (coefficientCotensorPointIso Z).hom ≫ f := by
  apply Over.OverMorphism.ext
  change (coefficientCotensorPost (Δ[0] : SSet.{v}) f).left ≫
      pullback.fst _ _ ≫ (flatPointIhomIso W.left).hom =
    (pullback.fst _ _ ≫ (flatPointIhomIso Z.left).hom) ≫ f.left
  rw [← Category.assoc, coefficientCotensorPost_left_fst, Category.assoc,
    flatPointIhomIso_natural, Category.assoc]

/-- Canonical isomorphism `Coeff_0(Z) ≅ MarkedSSet.markedCore Z.left` over `S`. -/
def coefficientProjectionPointIso {S : SSet.{v}} (Z : MarkedSSetOver S) :
    Over.mk (MarkedSSet.coefficientProjection (Δ[0] : SSet.{v}) Z) ≅
      Over.mk ((MarkedSSet.markedCore Z.left).ι ≫ Z.hom.hom) := by
  let e := coefficientCotensorPointIso Z
  refine Over.isoMk (MarkedSSet.markedCoreFunctor.mapIso ((Over.forget _).mapIso e)) ?_
  change MarkedSSet.markedCoreMap e.hom.left ≫ (MarkedSSet.markedCore Z.left).ι ≫ Z.hom.hom =
    MarkedSSet.coefficientProjection (Δ[0] : SSet.{v}) Z
  rw [← Category.assoc, MarkedSSet.markedCoreMap_ι, Category.assoc,
    ← MarkedSSet.comp_hom, Over.w e.hom]

theorem coefficientProjectionPointIso_natural {S : SSet.{v}} {Z W : MarkedSSetOver S} (f : Z ⟶ W) :
    coefficientProjectionPost (Δ[0] : SSet.{v}) f ≫ (coefficientProjectionPointIso W).hom =
      (coefficientProjectionPointIso Z).hom ≫
        Over.homMk (U := Over.mk ((MarkedSSet.markedCore Z.left).ι ≫ Z.hom.hom))
          (V := Over.mk ((MarkedSSet.markedCore W.left).ι ≫ W.hom.hom))
          (MarkedSSet.markedCoreMap f.left) (by
            change MarkedSSet.markedCoreMap f.left ≫ (MarkedSSet.markedCore W.left).ι ≫ W.hom.hom =
              (MarkedSSet.markedCore Z.left).ι ≫ Z.hom.hom
            rw [← Category.assoc, MarkedSSet.markedCoreMap_ι, Category.assoc,
              ← MarkedSSet.comp_hom, Over.w f]) := by
  apply Over.OverMorphism.ext
  apply (cancel_mono (MarkedSSet.markedCore W.left).ι).1
  change (coefficientProjectionPost (Δ[0] : SSet.{v}) f).left ≫
      MarkedSSet.markedCoreMap (coefficientCotensorPointIso W).hom.left ≫ (MarkedSSet.markedCore W.left).ι =
    MarkedSSet.markedCoreMap (coefficientCotensorPointIso Z).hom.left ≫
      MarkedSSet.markedCoreMap f.left ≫ (MarkedSSet.markedCore W.left).ι
  rw [MarkedSSet.markedCoreMap_ι, ← Category.assoc, coefficientProjectionPost_left_ι,
    Category.assoc, MarkedSSet.markedCoreMap_ι, MarkedSSet.markedCoreMap_ι_assoc]
  congr 1
  exact congrArg MarkedSSet.Hom.hom (congrArg Over.Hom.left (coefficientCotensorPointIso_natural f))

theorem coefficientProjectionPointIso_hom_left_comp_ι {S : SSet.{v}} (Z : MarkedSSetOver S) :
    (coefficientProjectionPointIso Z).hom.left ≫ (MarkedSSet.markedCore Z.left).ι =
      (MarkedSSet.markedCore _).ι ≫
        (pullback.fst ((ihom (MarkedSSet.flat.obj (Δ[0] : SSet.{v}))).map Z.hom)
          (curry (snd (MarkedSSet.flat.obj (Δ[0] : SSet.{v})) (MarkedSSet.sharp.obj S)))).hom ≫
        (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj (Δ[0] : SSet.{v})) Z.left).ι ≫
        pointCotensorNatIso.hom.app Z.left.obj := by
  change MarkedSSet.markedCoreMap (coefficientCotensorPointIso Z).hom.left ≫
      (MarkedSSet.markedCore Z.left).ι = _
  rw [MarkedSSet.markedCoreMap_ι]
  congr 1
  change (pullback.fst ((ihom (MarkedSSet.flat.obj (Δ[0] : SSet.{v}))).map Z.hom)
      (curry (snd (MarkedSSet.flat.obj (Δ[0] : SSet.{v})) (MarkedSSet.sharp.obj S)))).hom ≫
      (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        ((ihom.ev (MarkedSSet.flat.obj (Δ[0] : SSet.{v}))).app Z.left).hom) = _
  congr 1
  have hEv : ((ihom.ev (MarkedSSet.flat.obj (Δ[0] : SSet.{v}))).app Z.left).hom =
      ((Δ[0] : SSet.{v}) ◁ (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj (Δ[0] : SSet.{v})) Z.left).ι) ≫
        (ihom.ev (Δ[0] : SSet.{v})).app Z.left.obj := by
    change MarkedSSet.tensorHomUnderlying (MarkedSSet.uncurryHom (𝟙 _)) = _
    rw [MarkedSSet.tensorHomUnderlying_uncurryHom, MarkedSSet.id_hom, Category.id_comp]
    rfl
  have hLift : lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
      ((Δ[0] : SSet.{v}) ◁ (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj (Δ[0] : SSet.{v})) Z.left).ι) =
      (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj (Δ[0] : SSet.{v})) Z.left).ι ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  rw [hEv, pointCotensorNatIso_hom_app]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (ihom.ev (Δ[0] : SSet.{v})).app Z.left.obj) hLift).trans
      (Category.assoc _ _ _))

/-! ### Section 2: General finality & right-fibration helpers -/

private theorem kanComplex_of_iso {A B : SSet.{v}} [A.KanComplex] (e : A ≅ B) : B.KanComplex := by
  change HomotopicalAlgebra.Fibration (terminal.from B)
  rw [show terminal.from B = e.inv ≫ terminal.from A from terminalIsTerminal.hom_ext _ _]
  infer_instance

private theorem hasSimplicialHomotopyInverse_of_isIso_v {K L : SSet.{v}} [K.KanComplex] [L.KanComplex]
    (f : K ⟶ L) [IsIso f] : HasSimplicialHomotopyInverse f :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).1
    (SSet.categoricalEquivalences.of_isIso f)

private theorem hasSimplicialHomotopyInverse_comp_v {K L M : SSet.{v}}
    [K.KanComplex] [L.KanComplex] [M.KanComplex] {f : K ⟶ L} {g : L ⟶ M}
    (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (SSet.categoricalEquivalences.comp_mem _ _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hf)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hg))

private theorem hasSimplicialHomotopyInverse_of_comp_left_v {K L M : SSet.{v}}
    [K.KanComplex] [L.KanComplex] [M.KanComplex] {f : K ⟶ L} {g : L ⟶ M}
    (hf : HasSimplicialHomotopyInverse f) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse g :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (SSet.categoricalEquivalences.of_precomp _ _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hf)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hfg))

private theorem hasSimplicialHomotopyInverse_of_comp_right_v {K L M : SSet.{v}}
    [K.KanComplex] [L.KanComplex] [M.KanComplex] {f : K ⟶ L} {g : L ⟶ M}
    (hg : HasSimplicialHomotopyInverse g) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse f :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (SSet.categoricalEquivalences.of_postcomp _ _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hg)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hfg))

private theorem isFinal_iff_of_iso_homotopy {C : SSet.{v}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    IsFinal C x ↔ IsFinal C y := by
  rw [← SimplicialMap.isHFinal_iff_isFinal, ← SimplicialMap.isHFinal_iff_isFinal]
  exact SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e

private theorem isInitial_iff_of_iso_homotopy {C : SSet.{v}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    IsInitial C x ↔ IsInitial C y := by
  rw [← SimplicialMap.isHInitial_iff_isInitial, ← SimplicialMap.isHInitial_iff_isInitial]
  exact SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e

private theorem isFinal_of_categoricalEquivalences {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : SSet.categoricalEquivalences F) {x : C _⦋0⦌} (hx : IsFinal C x) :
    IsFinal D (F.app (op ⦋0⦌) x) :=
  (SimplicialMap.isHFinal_iff_isFinal _).1
    ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F hF) x).2
      ((SimplicialMap.isHFinal_iff_isFinal x).2 hx))

private theorem isInitial_of_categoricalEquivalences {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : SSet.categoricalEquivalences F) {x : C _⦋0⦌} (hx : IsInitial C x) :
    IsInitial D (F.app (op ⦋0⦌) x) :=
  (SimplicialMap.isHInitial_iff_isInitial _).1
    ((SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F hF) x).2
      ((SimplicialMap.isHInitial_iff_isInitial x).2 hx))

private theorem isInitial_iff_of_areHomotopic_obj {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {F G : C ⟶ D} (h : AreHomotopic F G) (x : C _⦋0⦌) :
    IsInitial D (F.app (op ⦋0⦌) x) ↔ IsInitial D (G.app (op ⦋0⦌) x) := by
  obtain ⟨H, hH⟩ := h.exists_homotopy
  have hIso : IsIso (HomotopyCategory.homMk
      (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x)) := hH x
  exact isInitial_iff_of_iso_homotopy
    (asIso (HomotopyCategory.homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x)))

private theorem isFinal_of_isFinal_of_isFinal_iff {C : SSet.{v}} [C.Quasicategory]
    {x y : C _⦋0⦌} (hx : IsFinal C x) (hy : IsFinal C y) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  obtain ⟨tx⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
  obtain ⟨ty⟩ := ((SimplicialMap.isHFinal_iff_isFinal y).2 hy).isTerminal_homotopyCategory
  exact ⟨tx.uniqueUpToIso ty⟩

private theorem isInitial_of_isInitial_of_isInitial_iff {C : SSet.{v}} [C.Quasicategory]
    {x y : C _⦋0⦌} (hx : IsInitial C x) (hy : IsInitial C y) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  obtain ⟨tx⟩ := ((SimplicialMap.isHInitial_iff_isInitial x).2 hx).isInitial_homotopyCategory
  obtain ⟨ty⟩ := ((SimplicialMap.isHInitial_iff_isInitial y).2 hy).isInitial_homotopyCategory
  exact ⟨tx.uniqueUpToIso ty⟩

/-! ### Section 3: The universal initial vertex `u₀` and pullback-marked overcategory `Z'_{u₀}` -/

private theorem exists_lTopUniversalInitialVertex :
    ∃ u₀ : lTopMarkedFibration.{u}.left.obj _⦋0⦌,
      lTopMarkedFibration.{u}.hom.hom.app (op ⦋0⦌) u₀ =
        lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u} ∧
      ∀ (v : (pullback lTopMarkedFibration.{u}.hom.hom
          (SSet.const (X := (Δ[0] : SSet.{u + 2}))
            (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}))) _⦋0⦌),
        (pullback.fst lTopMarkedFibration.{u}.hom.hom
          (SSet.const (X := (Δ[0] : SSet.{u + 2}))
            (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}))).app (op ⦋0⦌) v = u₀ →
        IsInitial (pullback lTopMarkedFibration.{u}.hom.hom
          (SSet.const (X := (Δ[0] : SSet.{u + 2}))
            (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}))) v := by
  let S := (LTop.{u} : SSet.{u + 2}).op
  let s₀ : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})
  let F := pullback lTopMarkedFibration.{u}.hom.hom s₀
  have hCart := isCartesianFibration_lTopMarkedFibration.{u}
  have : InnerFibration lTopMarkedFibration.{u}.hom.hom := hCart.innerFibration
  have : F.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ s₀)
  have : F.op.Quasicategory := quasicategory_op
  let gId : (Δ[1] : SSet.{u + 2}) ⟶ S := SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})
  have hEdgeCart : IsCartesianFibration (pullback.snd lTopMarkedFibration.{u}.hom.hom gId) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ gId) hCart
  obtain ⟨gStar, hgStar⟩ :=
    (IntervalCorrespondence.ofEdge lTopMarkedFibration.{u}.hom.hom gId).exists_isAssociatedRight hEdgeCart
  obtain ⟨C, _, _, hC, _, _, hEq⟩ := areEquivalentFunctors_op_associatedRight_lTopMarkedFibration gId hgStar
  have : C.1.Quasicategory := hC.quasicategory
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C.1).Quasicategory :=
    (quasicategory_ulift_iff _).2 hC.quasicategory
  obtain ⟨tC, htC⟩ := hC.connectivityAmbient.exists_isFinal
  have htU : IsFinal ((SSet.uliftFunctor.{u + 2, u + 1}).obj C.1) (ULift.up tC) :=
    (isFinal_ulift_iff (x := tC)).2 htC
  obtain ⟨a, _, ha, _, _⟩ := hEq
  have hEnd1 : edgeEndpointPoint gId 1 = s₀ := by
    rw [edgeEndpointPoint_one]
    exact SSet.comp_const _ _
  let eFib : F.op ≅ (pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint gId 1)).op :=
    SSet.opFunctor.mapIso (eqToIso (congrArg (fun t ↦ pullback lTopMarkedFibration.{u}.hom.hom t) hEnd1.symm))
  have : (pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint gId 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  have : (pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint gId 1)).op.Quasicategory :=
    quasicategory_op
  let eqToC : F.op ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj C.1 := eFib.hom ≫ a
  have hEqC : SSet.categoricalEquivalences eqToC :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) ha
  obtain ⟨invC, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse eqToC).1 hEqC
  have hInvC : SSet.categoricalEquivalences invC :=
    (categoricalEquivalences_iff_exists_inverse invC).2 ⟨eqToC, h2, h1⟩
  let v₀ : F _⦋0⦌ := SSet.opObjEquiv (invC.app (op ⦋0⦌) (ULift.up tC))
  have hv₀ : IsInitial F v₀ := by
    rw [isInitial_iff_isFinal_op, Equiv.symm_apply_apply]
    exact isFinal_of_categoricalEquivalences hInvC htU
  let u₀ : lTopMarkedFibration.{u}.left.obj _⦋0⦌ := (pullback.fst _ s₀).app (op ⦋0⦌) v₀
  refine ⟨u₀, ?_, ?_⟩
  · have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := lTopMarkedFibration.{u}.hom.hom) (g := s₀)) (op ⦋0⦌)) v₀
    simpa [u₀, s₀] using hc
  · intro v hv
    have hEqV : v = v₀ := by
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, SSet.const_comp, SSet.const_comp, hv]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rwa [hEqV]

/-- The chosen universal initial vertex `u₀` in the fiber of `lTopMarkedFibration` over `𝒮ᵒᵖ`. -/
def lTopUniversalInitialVertex : lTopMarkedFibration.{u}.left.obj _⦋0⦌ :=
  exists_lTopUniversalInitialVertex.{u}.choose

theorem lTopUniversalInitialVertex_proj :
    lTopMarkedFibration.{u}.hom.hom.app (op ⦋0⦌) lTopUniversalInitialVertex.{u} =
      lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u} :=
  exists_lTopUniversalInitialVertex.{u}.choose_spec.1

theorem isInitial_lTopUniversalInitialVertex
    (v : (pullback lTopMarkedFibration.{u}.hom.hom
      (SSet.const (X := (Δ[0] : SSet.{u + 2}))
        (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}))) _⦋0⦌)
    (hv : (pullback.fst lTopMarkedFibration.{u}.hom.hom
      (SSet.const (X := (Δ[0] : SSet.{u + 2}))
        (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}))).app (op ⦋0⦌) v =
      lTopUniversalInitialVertex.{u}) :
    IsInitial (pullback lTopMarkedFibration.{u}.hom.hom
      (SSet.const (X := (Δ[0] : SSet.{u + 2}))
        (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}))) v :=
  exists_lTopUniversalInitialVertex.{u}.choose_spec.2 v hv

/-- The overcategory projection `(Z_E)_{/ u₀} ⟶ Z_E` for `Z_E = lTopMarkedFibration.left.obj`. -/
abbrev lTopOverInitialProj :
    simplicialOvercategory (SSet.const lTopUniversalInitialVertex.{u} :
      (Δ[0] : SSet.{u + 2}) ⟶ lTopMarkedFibration.{u}.left.obj) ⟶
    lTopMarkedFibration.{u}.left.obj :=
  simplicialOvercategoryProjection (SSet.const lTopUniversalInitialVertex.{u})

/-- The pullback-marked simplicial set `(Z_E)_{/ u₀}` where an edge is marked iff its image
in `Z_E` is marked (i.e. `lTopMarkedFibration`-Cartesian). -/
abbrev lTopOverInitialMarkedObj : MarkedSSet.{u + 2} where
  obj := simplicialOvercategory (SSet.const (X := (Δ[0] : SSet.{u + 2})) lTopUniversalInitialVertex.{u})
  marked := { e | e ≫ lTopOverInitialProj.{u} ∈ lTopMarkedFibration.{u}.left.marked }
  const_mem := fun x ↦ by
    change SSet.const x ≫ lTopOverInitialProj.{u} ∈ lTopMarkedFibration.{u}.left.marked
    rw [SSet.const_comp]
    exact lTopMarkedFibration.{u}.left.const_mem _

/-- The pullback-marked overcategory `(Z_E)_{/ u₀}` over `(LTop.{u}).op`. -/
abbrev lTopOverInitialMarked : MarkedSSetOver (LTop.{u} : SSet.{u + 2}).op :=
  Over.mk (Y := lTopOverInitialMarkedObj.{u})
    ({ hom := lTopOverInitialProj.{u} ≫ lTopMarkedFibration.{u}.hom.hom
       map_mem := fun _ ↦ trivial } :
      lTopOverInitialMarkedObj.{u} ⟶ MarkedSSet.sharp.obj (LTop.{u} : SSet.{u + 2}).op)

/-- The strict marked morphism `lTopOverInitialMarked ⟶ lTopMarkedFibration` over `(LTop.{u}).op`. -/
@[expose] def lTopOverInitialMap : lTopOverInitialMarked.{u} ⟶ lTopMarkedFibration.{u} :=
  Over.homMk
    { hom := lTopOverInitialProj.{u}
      map_mem := fun h ↦ h }
    (by apply MarkedSSet.Hom.ext; rfl)

theorem rlp_lTopOverInitialMarked :
    MarkedSSet.markedAnodyne.rlp lTopOverInitialMarked.{u}.hom := by
  let Z := lTopMarkedFibration.{u}
  let S := (LTop.{u} : SSet.{u + 2}).op
  let uPt : (Δ[0] : SSet.{u + 2}) ⟶ Z.left.obj := SSet.const lTopUniversalInitialVertex.{u}
  have hZ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff Z.left Z.hom.hom).1 rlp_lTopMarkedFibration.{u}
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : S.Quasicategory := quasicategory_op
  have hPostCart : IsCartesianFibration (simplicialOvercategoryPostcomp uPt Z.hom.hom) :=
    hZ.1.isCartesianFibration_simplicialOvercategoryPostcomp uPt
  have hRF_S : IsRightFibration (simplicialOvercategoryProjection (uPt ≫ Z.hom.hom)) :=
    isRightFibration_simplicialOvercategoryProjection (uPt ≫ Z.hom.hom)
  have hCompEq : lTopOverInitialProj.{u} ≫ Z.hom.hom =
      simplicialOvercategoryPostcomp uPt Z.hom.hom ≫
        simplicialOvercategoryProjection (uPt ≫ Z.hom.hom) :=
    (simplicialOvercategoryPostcomp_projection uPt Z.hom.hom).symm
  have hCartComp : IsCartesianFibration (lTopOverInitialProj.{u} ≫ Z.hom.hom) := by
    rw [hCompEq]
    exact isCartesianFibration_comp hPostCart hRF_S.isCartesianFibration
  have hHomEq : lTopOverInitialMarked.{u}.hom =
      (MarkedSSet.sharpHomEquiv lTopOverInitialMarkedObj.{u} S).symm (lTopOverInitialProj.{u} ≫ Z.hom.hom) :=
    MarkedSSet.Hom.ext rfl
  rw [hHomEq]
  refine (MarkedSSet.rlp_markedAnodyne_toSharp_iff lTopOverInitialMarkedObj.{u}
    (lTopOverInitialProj.{u} ≫ Z.hom.hom)).2 ⟨hCartComp, fun e ↦ ?_⟩
  change e ≫ lTopOverInitialProj.{u} ∈ Z.left.marked ↔
    IsCartesianEdge (lTopOverInitialProj.{u} ≫ Z.hom.hom) e
  rw [hZ.2, ← hZ.1.isCartesianEdge_simplicialOvercategoryPostcomp_iff uPt e, hCompEq]
  have : InnerFibration (simplicialOvercategoryPostcomp uPt Z.hom.hom) := hPostCart.innerFibration
  have hRFEdge : IsCartesianEdge (simplicialOvercategoryProjection (uPt ≫ Z.hom.hom))
      (e ≫ simplicialOvercategoryPostcomp uPt Z.hom.hom) :=
    (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hRF_S |>.2 _
  exact ⟨fun h ↦ isCartesianEdge_comp _ _ _ h hRFEdge,
    fun h ↦ isCartesianEdge_of_isCartesianEdge_comp _ _ _ hRFEdge h⟩

/-- `MarkedSSet.markedCore lTopOverInitialMarked.left` is strictly the pullback of
`lTopOverInitialProj` along `(MarkedSSet.markedCore lTopMarkedFibration.left).ι`. -/
theorem isPullback_markedCoreMap_lTopOverInitial :
    IsPullback
      (MarkedSSet.markedCoreMap lTopOverInitialMap.{u}.left)
      (MarkedSSet.markedCore lTopOverInitialMarked.{u}.left).ι
      (MarkedSSet.markedCore lTopMarkedFibration.{u}.left).ι
      lTopOverInitialProj.{u} := by
  refine ⟨⟨MarkedSSet.markedCoreMap_ι lTopOverInitialMap.{u}.left⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ Subcomplex.lift s.snd (by
      rintro ⟨d⟩ _ ⟨σ, rfl⟩ α
      have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op d)) σ
      change SSet.yonedaEquiv.symm ((simplicialOvercategory _).map α.op (s.snd.app (op d) σ)) ≫
        lTopOverInitialProj.{u} ∈ lTopMarkedFibration.{u}.left.marked
      rw [SSet.yonedaEquiv_symm_comp, NatTrans.naturality_apply lTopOverInitialProj.{u} α.op (s.snd.app (op d) σ)]
      have hEq : lTopOverInitialProj.{u}.app (op d) (s.snd.app (op d) σ) =
          (MarkedSSet.markedCore lTopMarkedFibration.{u}.left).ι.app (op d) (s.fst.app (op d) σ) :=
        hcond.symm
      rw [hEq]
      exact (s.fst.app (op d) σ).property α))
    (fun s ↦ by
      apply (cancel_mono (MarkedSSet.markedCore lTopMarkedFibration.{u}.left).ι).1
      rw [Category.assoc, MarkedSSet.markedCoreMap_ι, Subcomplex.lift_ι_assoc]
      exact s.condition.symm)
    (fun s ↦ Subcomplex.lift_ι _ _)
    (fun s m _ h2 ↦ by
      apply (cancel_mono (MarkedSSet.markedCore lTopOverInitialMarked.{u}.left).ι).1
      rw [Subcomplex.lift_ι]; exact h2)⟩⟩

/-! ### Section 4: Fiberwise finality in `Z'_{u₀}` and the arrow-endpoint right fibrations -/

/-- The vertex predicate on `Coeff_1(lTopMarkedFibration)` selecting fiberwise arrows `x ⟶ o`
whose target `o = f(1)` is initial in the fiber `Z_s`. -/
@[expose] def isArrowInitialCoeffVertex
    (v : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
      lTopMarkedFibration.{u}).left : SSet.{u + 2}) _⦋0⦌) : Prop :=
  IsInitial
    (pullback lTopMarkedFibration.{u}.hom.hom
      (SSet.const (X := (Δ[0] : SSet.{u + 2}))
        ((MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) lTopMarkedFibration.{u}).app (op ⦋0⦌) v)))
    ((coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))

/-- The subcomplex `Coeff_1^{init}(lTopMarkedFibration)` of fiberwise arrows ending at a
fiberwise-initial object. -/
abbrev lTopArrowInitialSub :
    (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
      lTopMarkedFibration.{u}).left : SSet.{u + 2}).Subcomplex :=
  vertexSubcomplex _ isArrowInitialCoeffVertex.{u}

/-- The projection `lTopArrowInitialSub ⟶ (LTop.{u}).op`. -/
abbrev lTopArrowInitialProj :
    (lTopArrowInitialSub.{u} : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op :=
  lTopArrowInitialSub.{u}.ι ≫
    MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) lTopMarkedFibration.{u}

/-- Evaluation at `0 ∈ Δ¹` (`stdSimplex.δ 1 : Δ⁰ ⟶ Δ¹`), as a morphism in `Over (LTop.{u}).op`. -/
@[expose] def lTopArrowInitialEvalZero :
    Over.mk lTopArrowInitialProj.{u} ⟶
      Over.mk (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u}) :=
  Over.homMk (lTopArrowInitialSub.{u}.ι ≫
      (coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) lTopMarkedFibration.{u}).left)
    (by
      change (lTopArrowInitialSub.{u}.ι ≫ _) ≫ _ = lTopArrowInitialSub.{u}.ι ≫ _
      rw [Category.assoc]
      exact congrArg (lTopArrowInitialSub.{u}.ι ≫ ·)
        (Over.w (coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) lTopMarkedFibration.{u})))

private theorem isArrowInitialCoeffVertex_of_edge
    (e : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
      lTopMarkedFibration.{u}).left : SSet.{u + 2}) _⦋1⦌)
    (he : isArrowInitialCoeffVertex.{u}
      ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
        lTopMarkedFibration.{u}).left : SSet.{u + 2}).δ 0 e)) :
    isArrowInitialCoeffVertex.{u}
      ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
        lTopMarkedFibration.{u}).left : SSet.{u + 2}).δ 1 e) := by
  let Z := lTopMarkedFibration.{u}
  let S := (LTop.{u} : SSet.{u + 2}).op
  let p := MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z
  let M : SSet.{u + 2} := MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2}) Z).left
  let g := SSet.yonedaEquiv.symm e ≫ p
  have hCart := isCartesianFibration_lTopMarkedFibration.{u}
  have : InnerFibration Z.hom.hom := hCart.innerFibration
  have hQ (t : (Δ[0] : SSet.{u + 2}) ⟶ S) : (pullback Z.hom.hom t).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Z.hom.hom t)
  have := hQ (edgeEndpointPoint g 0)
  have := hQ (edgeEndpointPoint g 1)
  have := hQ (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) (M.δ 0 e)))
  have := hQ (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) (M.δ 1 e)))
  have : (pullback Z.hom.hom (edgeEndpointPoint g 0)).op.Quasicategory := quasicategory_op
  have : (pullback Z.hom.hom (edgeEndpointPoint g 1)).op.Quasicategory := quasicategory_op
  have hEdgeCart : IsCartesianFibration (pullback.snd Z.hom.hom g) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ g) hCart
  obtain ⟨gStar, hgStar⟩ := (IntervalCorrespondence.ofEdge Z.hom.hom g).exists_isAssociatedRight hEdgeCart
  have hHom := areHomotopic_of_coefficientEdge rlp_lTopMarkedFibration.{u} e hgStar
  have hLex : IsLeftExact (SSet.opFunctor.map gStar) :=
    (isInverseImage_op_associatedRight_lTopMarkedFibration g hgStar).2
  let i0 := eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) (edgeEndpointPoint_eq_const_δ p e 0))
  let i1 := eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) (edgeEndpointPoint_eq_const_δ p e 1))
  have hInit0 : IsInitial (pullback Z.hom.hom (edgeEndpointPoint g 1))
      ((coefficientVertexFunctor rlp_lTopMarkedFibration.{u} (M.δ 0 e) ≫ i0.hom).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1)) :=
    isInitial_of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso i0.hom) he
  have hInitG : IsInitial (pullback Z.hom.hom (edgeEndpointPoint g 0))
      (gStar.app (op ⦋0⦌) ((coefficientVertexFunctor rlp_lTopMarkedFibration.{u} (M.δ 0 e) ≫ i0.hom).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1))) := by
    rw [isInitial_iff_isFinal_op] at hInit0 ⊢
    exact SliceClassification.isFinal_app_of_isLeftExact hLex hInit0
  have hInit1 : IsInitial (pullback Z.hom.hom (edgeEndpointPoint g 0))
      ((coefficientVertexFunctor rlp_lTopMarkedFibration.{u} (M.δ 1 e) ≫ i1.hom).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1)) :=
    (isInitial_iff_of_areHomotopic_obj hHom (stdSimplex.obj₀Equiv.symm 1)).2 hInitG
  have hBack := isInitial_of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso i1.inv) hInit1
  have hCancel : (i1.inv.app (op ⦋0⦌) ((coefficientVertexFunctor rlp_lTopMarkedFibration.{u} (M.δ 1 e) ≫
      i1.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) =
      (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} (M.δ 1 e)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app i1.hom_inv_id (op ⦋0⦌))
      ((coefficientVertexFunctor rlp_lTopMarkedFibration.{u} (M.δ 1 e)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1))
  rwa [hCancel] at hBack

theorem rightFibrations_lTopArrowInitialProj :
    rightFibrations lTopArrowInitialProj.{u} :=
  rightFibrations_vertexSubcomplex_comp
    (MarkedSSet.rightFibrations_coefficientProjection _ _ rlp_lTopMarkedFibration.{u})
    isArrowInitialCoeffVertex_of_edge

/-- The fiberwise map `r_s : W' ⟶ W` over `s : Δ[0] ⟶ (LTop.{u}).op` induced by
`lTopOverInitialMap`. -/
private abbrev lTopOverInitialFiberMap (s : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op) :
    pullback lTopOverInitialMarked.{u}.hom.hom s ⟶
      pullback lTopMarkedFibration.{u}.hom.hom s :=
  pullback.lift (pullback.fst _ s ≫ lTopOverInitialProj.{u}) (pullback.snd _ s)
    (by rw [Category.assoc]; exact pullback.condition)

private theorem isRightFibration_lTopOverInitialFiberMap
    (s : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op) :
    IsRightFibration (lTopOverInitialFiberMap s) := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have : InnerFibration lTopMarkedFibration.{u}.hom.hom :=
    isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  have : lTopMarkedFibration.{u}.left.obj.Quasicategory :=
    quasicategory_of_innerFibration lTopMarkedFibration.{u}.hom.hom
  have hPb : IsPullback (pullback.fst lTopOverInitialMarked.{u}.hom.hom s)
      (lTopOverInitialFiberMap s) lTopOverInitialProj.{u}
      (pullback.fst lTopMarkedFibration.{u}.hom.hom s) :=
    IsPullback.of_bot
      (by
        rw [pullback.lift_snd]
        exact IsPullback.of_hasPullback lTopOverInitialMarked.{u}.hom.hom s)
      (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback lTopMarkedFibration.{u}.hom.hom s)
  exact (isRightFibration_iff_rightFibrations _).2
    (rightFibrations.of_isPullback hPb
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)))

set_option backward.isDefEq.respectTransparency false in
private theorem join_map_to_interval_ext_local {A B : SSet.{v}}
    {f g : LeanFormalizations.Quasicategories.simplicialJoin A B ⟶ Δ[1]}
    (h₀ : LeanFormalizations.Quasicategories.simplicialJoinInl A B ≫ f =
      LeanFormalizations.Quasicategories.simplicialJoinInl A B ≫ g)
    (h₁ : LeanFormalizations.Quasicategories.simplicialJoinInr A B ≫ f =
      LeanFormalizations.Quasicategories.simplicialJoinInr A B ≫ g) : f = g := by
  have hVert : ∀ v : (LeanFormalizations.Quasicategories.simplicialJoin A B) _⦋0⦌,
      f.app (op ⦋0⦌) v = g.app (op ⦋0⦌) v := by
    intro v
    let a : (Δ[0] : SSet.{v}) ⟶ LeanFormalizations.Quasicategories.simplicialJoin A B :=
      SSet.yonedaEquiv.symm v
    suffices a ≫ f = a ≫ g by
      simpa only [a, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using
        congrArg SSet.yonedaEquiv this
    let i := stdSimplex.obj₀Equiv
      (SSet.yonedaEquiv (a ≫ LeanFormalizations.Quasicategories.simplicialJoinColor A B))
    have ha : a ≫ LeanFormalizations.Quasicategories.simplicialJoinColor A B =
        SSet.const (stdSimplex.obj₀Equiv.symm i) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, Equiv.symm_apply_apply]
    rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with hi | hi
    · have p := LeanFormalizations.Quasicategories.isPullback_simplicialJoinInl_color A B
      have w : a ≫ LeanFormalizations.Quasicategories.simplicialJoinColor A B =
          𝟙 _ ≫ stdSimplex.δ (1 : Fin 2) := by
        rw [Category.id_comp, stdSimplex.δ_one_eq_const]
        simpa only [hi] using ha
      have hl : p.lift a (𝟙 _) w ≫ LeanFormalizations.Quasicategories.simplicialJoinInl A B = a :=
        p.lift_fst _ _ _
      rw [← hl]
      simp only [Category.assoc, h₀]
    · have p := LeanFormalizations.Quasicategories.isPullback_simplicialJoinInr_color A B
      have w : a ≫ LeanFormalizations.Quasicategories.simplicialJoinColor A B =
          𝟙 _ ≫ stdSimplex.δ (0 : Fin 2) := by
        rw [Category.id_comp, stdSimplex.δ_zero_eq_const]
        simpa only [hi] using ha
      have hr : p.lift a (𝟙 _) w ≫ LeanFormalizations.Quasicategories.simplicialJoinInr A B = a :=
        p.lift_fst _ _ _
      rw [← hr]
      simp only [Category.assoc, h₁]
  apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro σ
  apply SSet.stdSimplex.ext; intro i
  let k := (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op
  have hf := NatTrans.naturality_apply f k σ
  have hg := NatTrans.naturality_apply g k σ
  have hv := hVert ((LeanFormalizations.Quasicategories.simplicialJoin A B).map k σ)
  rw [hf, hg] at hv
  exact congrArg (fun x ↦ (stdSimplex.obj₀Equiv x : Fin 2)) hv

set_option backward.isDefEq.respectTransparency false in
private theorem exists_final_mixedComma_with_source {C D : SSet.{v}} (M : IntervalCorrespondence C D)
    [IsIso M.source] (d : (Δ[0] : SSet.{v}) ⟶ D) (x₀ : C _⦋0⦌)
    (eH : (Δ[1] : SSet.{v}) ⟶ M.total)
    (hTgt : stdSimplex.δ (0 : Fin 2) ≫ eH = d ≫ M.targetInclusion)
    (hSrc : stdSimplex.δ (1 : Fin 2) ≫ eH = SSet.const x₀ ≫ M.sourceInclusion)
    (hCart : IsCartesianEdge M.projection eH) :
    ∃ z : (M.mixedComma d) _⦋0⦌,
      IsFinal (M.mixedComma d) z ∧
        (pullback.snd (simplicialOvercategoryProjection (d ≫ M.targetInclusion)) M.sourceInclusion).app
          (op ⦋0⦌) z = x₀ := by
  let E0 := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0
  have h₀0 : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] ≫ E0.hom =
      stdSimplex.δ (1 : Fin 2) := by
    rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply congrArg (stdSimplex.{v}.map (X := ⦋0⦌) (Y := ⦋1⦌)); ext i; fin_cases i; rfl
  have h₁0 : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] ≫ E0.hom =
      stdSimplex.δ (0 : Fin 2) := by
    rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply congrArg (stdSimplex.{v}.map (X := ⦋0⦌) (Y := ⦋1⦌)); ext i; fin_cases i; rfl
  let bH : (Δ[0] : SSet.{v}) ⟶ simplicialOvercategory (d ≫ M.targetInclusion) :=
    (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) Δ[0]).symm
      ⟨E0.hom ≫ eH, by erw [← Category.assoc, h₁0, hTgt]⟩
  let zH_hom : (Δ[0] : SSet.{v}) ⟶ M.mixedComma d :=
    pullback.lift bH (SSet.const x₀) (by
      rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      erw [← Category.assoc, h₀0, hSrc])
  let zH : (M.mixedComma d) _⦋0⦌ := SSet.yonedaEquiv zH_hom
  have hzH_src : (pullback.snd (simplicialOvercategoryProjection (d ≫ M.targetInclusion))
      M.sourceInclusion).app (op ⦋0⦌) zH = x₀ := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, pullback.lift_snd, SSet.yonedaEquiv_symm_zero]
  let mixedExt {T : SSet.{v}} (x : T ⟶ M.mixedComma d) :
      LeanFormalizations.Quasicategories.simplicialJoin T Δ[0] ⟶ M.total :=
    (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) T (x ≫ pullback.fst _ _)).val
  have hExtNat : ∀ {T U : SSet.{v}} (k : U ⟶ T) (x : T ⟶ M.mixedComma d),
      mixedExt (k ≫ x) =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
          mixedExt x := fun k x ↦ by
    dsimp only [mixedExt]
    rw [Category.assoc]
    exact simplicialOvercategoryHomEquiv_naturality (d ≫ M.targetInclusion) k (x ≫ pullback.fst _ _)
  have hExtColor : ∀ {T : SSet.{v}} (x : T ⟶ M.mixedComma d),
      mixedExt x ≫ M.projection = LeanFormalizations.Quasicategories.simplicialJoinColor T Δ[0] := by
    intro T x
    apply join_map_to_interval_ext_local
    · rw [← Category.assoc]
      erw [← simplicialOvercategoryProjection_homEquiv]
      rw [Category.assoc x, pullback.condition, Category.assoc, Category.assoc,
        LeanFormalizations.Quasicategories.simplicialJoinInl_color, stdSimplex.δ_one_eq_const,
        SSet.comp_const]
      have hS : M.sourceInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        change M.source ≫ pullback.fst M.projection _ ≫ M.projection = _
        rw [pullback.condition, ← Category.assoc, SSet.comp_const]
      rw [hS, SSet.comp_const, SSet.comp_const]
    · rw [← Category.assoc]
      erw [(simplicialOvercategoryHomEquiv _ _ _).property]
      rw [Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_color,
        stdSimplex.δ_zero_eq_const, SSet.comp_const]
      have hT : M.targetInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        change M.target ≫ pullback.fst M.projection _ ≫ M.projection = _
        rw [pullback.condition, ← Category.assoc, SSet.comp_const]
      rw [hT, SSet.comp_const]
  have hExt_zH : E0.inv ≫ mixedExt (SSet.const zH) = eH := by
    have hzConst : SSet.const zH = zH_hom := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    dsimp only [mixedExt]
    rw [hzConst, pullback.lift_fst, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
  refine ⟨zH, fun n ↦ ?_, hzH_src⟩
  rw [← Nat.zero_add n]
  intro b hb
  let e := LeanFormalizations.Quasicategories.suffixPointJoinBoundaryIso.{v} (0 + n)
  let E := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} (0 + n + 1) 0
  let g := E.inv ≫ LeanFormalizations.Quasicategories.simplicialJoinColor (Δ[0 + n + 1] : SSet.{v}) Δ[0]
  let a := e.inv ≫ mixedExt b
  have w : a ≫ M.projection = (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ g := by
    dsimp only [a, g]
    apply (cancel_epi e.hom).1
    rw [← Category.assoc e.hom, Iso.hom_inv_id_assoc, hExtColor, ← Category.assoc e.hom,
      LeanFormalizations.Quasicategories.suffixPointJoinBoundaryIso_hom_ι,
      Category.assoc, Iso.hom_inv_id_assoc,
      LeanFormalizations.Quasicategories.simplicialJoinColor_naturality]
  have hEdge : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫ a = eH := by
    have hLastJoin : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{v} n =
        E0.inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((SSet.const (LeanFormalizations.Quasicategories.boundaryLastVertex (0 + n)) :
            (Δ[0] : SSet.{v}) ⟶ _) ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
        e.hom := by
      have hv : (SSet.const (LeanFormalizations.Quasicategories.boundaryLastVertex (0 + n)) :
            (Δ[0] : SSet.{v}) ⟶ _) ≫ (SSet.boundary (0 + n + 1)).ι =
          SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ (Fin.last (0 + n + 1))) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]; rfl
      apply (cancel_mono (SSet.horn (0 + n + 2) (Fin.last (0 + n + 2))).ι).1
      rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion,
        Category.assoc, Category.assoc,
        LeanFormalizations.Quasicategories.suffixPointJoinBoundaryIso_hom_ι,
        ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
        ← Functor.map_comp, prod_comp, hv, Category.id_comp, ← SSet.stdSimplex.map_id]
      erw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality, Iso.inv_hom_id_assoc]
      congr 1; ext i; fin_cases i <;> rfl
    dsimp only [a]
    rw [hLastJoin, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← hExtNat,
      SSet.const_comp, hb, hExt_zH]
  let sq : CommSq a (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι M.projection g := ⟨w⟩
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn _ _).1 hCart n sq hEdge).exists_lift
  let L : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0 + n + 1] : SSet.{v}) Δ[0] ⟶ M.total :=
    E.hom ≫ l.l
  have hL : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      ((boundary (0 + n + 1)).ι ×ₘ 𝟙 _) ≫ L = mixedExt b := by
    dsimp only [L]
    rw [← Category.assoc]
    have hEq : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((boundary (0 + n + 1)).ι ×ₘ 𝟙 _) ≫ E.hom =
        e.hom ≫ (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι :=
      (LeanFormalizations.Quasicategories.suffixPointJoinBoundaryIso_hom_ι (0 + n)).symm
    rw [hEq, Category.assoc, l.fac_left]
    exact Iso.hom_inv_id_assoc e _
  have h₁ : LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ L = d ≫ M.targetInclusion := by
    have h := congrArg (LeanFormalizations.Quasicategories.simplicialJoinInr
      (∂Δ[0 + n + 1] : SSet.{v}) Δ[0] ≫ ·) hL
    rw [← Category.assoc] at h
    erw [simplicialJoinInr_naturality, Category.id_comp] at h
    exact h.trans (simplicialOvercategoryHomEquiv _ _ _).property
  have h₀ : LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ L ≫ M.projection =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    dsimp only [L]
    rw [Category.assoc E.hom, l.fac_right]
    dsimp only [g]
    rw [Iso.hom_inv_id_assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_color,
      stdSimplex.δ_one_eq_const, SSet.comp_const]
  let bL := (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) _).symm ⟨L, h₁⟩
  let cL : (Δ[0 + n + 1] : SSet.{v}) ⟶ correspondenceFiber M.projection 0 :=
    pullback.lift (LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ L)
      (stdSimplex.isTerminalObj₀.from _) (by rw [Category.assoc, h₀, SSet.comp_const])
  let l' : (Δ[0 + n + 1] : SSet.{v}) ⟶ M.mixedComma d :=
    pullback.lift bL (cL ≫ inv M.source) (by
      rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      change LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ L =
        (cL ≫ inv M.source) ≫ M.source ≫ pullback.fst _ _
      rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst])
  refine ⟨l', ?_⟩
  have hExtEq : mixedExt ((boundary (0 + n + 1)).ι ≫ l') = mixedExt b := by
    rw [hExtNat]
    have hExtL : mixedExt l' = L := by
      simp only [mixedExt, l', pullback.lift_fst, bL, Equiv.apply_symm_apply]
    rw [hExtL, hL]
  have hab := (simplicialOvercategoryHomEquiv (d ≫ M.targetInclusion) _).injective (Subtype.ext hExtEq)
  have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) :=
    stdSimplex.isTerminalObj₀.mono_from _
  have : Mono M.sourceInclusion :=
    mono_comp M.source (pullback.fst M.projection _)
  apply pullback.hom_ext hab
  apply (cancel_mono M.sourceInclusion).1
  have h := congrArg (· ≫ simplicialOvercategoryProjection (d ≫ M.targetInclusion)) hab
  simpa only [Category.assoc, pullback.condition] using h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Every fiber `W' = pullback lTopOverInitialMarked.hom.hom s` has a final object, and a vertex
`y' ∈ W'` is final in `W'` iff its projection `r_s(y')` is initial in `W`. -/
private theorem lTopOverInitialFiber_final_iff_initial
    (s : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op) :
    let W := pullback lTopMarkedFibration.{u}.hom.hom s
    let W' := pullback lTopOverInitialMarked.{u}.hom.hom s
    let r_s := lTopOverInitialFiberMap s
    (∃ o' : W' _⦋0⦌, IsFinal W' o') ∧
      ∀ y' : W' _⦋0⦌, IsFinal W' y' ↔ IsInitial W (r_s.app (op ⦋0⦌) y') := by
  intro W W' r_s
  let S := (LTop.{u} : SSet.{u + 2}).op
  let Z := lTopMarkedFibration.{u}
  let sv := SSet.yonedaEquiv s
  have hsEq : SSet.const sv = s := by apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : S.Quasicategory := quasicategory_op
  have hCart := isCartesianFibration_lTopMarkedFibration.{u}
  have : InnerFibration Z.hom.hom := hCart.innerFibration
  have : Z.left.obj.Quasicategory := quasicategory_of_innerFibration Z.hom.hom
  have : W.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z.hom.hom s)
  have hRF := isRightFibration_lTopOverInitialFiberMap s
  have : InnerFibration r_s := hRF.innerFibration
  have : W'.Quasicategory := quasicategory_of_innerFibration r_s
  have hFinS : IsFinal S (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}) := by
    rw [isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection]
    refine trivialKanFibrations_of_isRightFibration_of_contractibleFibers _
      (isRightFibration_simplicialOvercategoryProjection _) ?_
    have hZig := rightFibrationZigzag_overcategory_lTopInverseImageCoeff
      spaces.{u} isInfinityTopos_spaces.{u}
    refine hZig.hasSimplicialHomotopyInverse_terminal_iff.2 fun t ↦ ?_
    have hTrivT : trivialKanFibrations (terminal.from (pullback (lTopInverseImageCoeffProj spaces.{u}) t)) := by
      have hPb := IsPullback.of_hasPullback (lTopInverseImageCoeffProj spaces.{u}) t
      have hSnd : trivialKanFibrations (pullback.snd (lTopInverseImageCoeffProj spaces.{u}) t) := by
        rw [trivialKanFibrations_eq_rlp_monomorphisms]
        exact (MorphismProperty.monomorphisms SSet.{u + 2}).rlp.of_isPullback hPb
          (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations_lTopInverseImageCoeff_spaces.{u})
      have hEq : terminal.from (pullback (lTopInverseImageCoeffProj spaces.{u}) t) =
          pullback.snd (lTopInverseImageCoeffProj spaces.{u}) t ≫ terminal.from Δ[0] :=
        terminalIsTerminal.hom_ext _ _
      rw [hEq, trivialKanFibrations_eq_rlp_monomorphisms]
      have : IsIso (terminal.from (Δ[0] : SSet.{u + 2})) :=
        isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
      exact MorphismProperty.comp_mem _ _ _
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hSnd) (MorphismProperty.of_isIso _ _)
    have : (Δ[0] : SSet.{u + 2}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
    have : (pullback (Over.mk (lTopInverseImageCoeffProj spaces.{u})).hom t).KanComplex :=
      kanComplex_pullback_of_rightFibrations _
        (rightFibrations_lTopInverseImageCoeffProj spaces.{u} isInfinityTopos_spaces.{u}) t
    exact (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse _).1 hTrivT
  have hTrivRMS : trivialKanFibrations
      (terminal.from (rightMappingSpace sv (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}))) :=
    (trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace _).1
      ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 hFinS) sv
  have : (Δ[0] : SSet.{u + 2}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : (rightMappingSpace sv (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ _
  obtain ⟨secRM, -⟩ := (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse _).1 hTrivRMS
  let vE : (rightMappingSpace sv (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})) _⦋0⦌ :=
    secRM.app (op ⦋0⦌) ((terminal.from (Δ[0] : SSet.{u + 2})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  let eEdge := rightMappingSpaceEdgeEquiv sv (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}) vE
  let e : (Δ[1] : SSet.{u + 2}) ⟶ S := SSet.yonedaEquiv.symm eEdge.edge
  have he0 : edgeEndpointPoint e 0 = s := by
    rw [← hsEq]; apply SSet.yonedaEquiv.injective
    rw [edgeEndpointPoint_zero, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact eEdge.src_eq
  have he1 : edgeEndpointPoint e 1 =
      SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}) := by
    apply SSet.yonedaEquiv.injective
    rw [edgeEndpointPoint_one, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact eEdge.tgt_eq
  -- Step 1: Use `IntervalCorrespondence.ofEdge Z.hom.hom e` and `exists_cartesianLift_iff_exists_final_mixedComma`!
  let M := IntervalCorrespondence.ofEdge Z.hom.hom e
  have : IsIso M.source := inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom e 0).inv)
  have : IsIso M.target := inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom e 1).inv)
  have hMCart : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ e) hCart
  have : InnerFibration M.projection := hMCart.innerFibration
  have : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  have hMTargetProj : M.targetInclusion ≫ M.projection =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
    change (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom e 1).inv ≫
      pullback.fst (pullback.snd Z.hom.hom e) _ ≫ pullback.snd Z.hom.hom e = _
    rw [pullback.condition, ← Category.assoc]
    have hT : (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom e 1).inv ≫
        pullback.snd (pullback.snd Z.hom.hom e) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
        stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hT, stdSimplex.δ_zero_eq_const]
  let d₀ : (Δ[0] : SSet.{u + 2}) ⟶ pullback Z.hom.hom (edgeEndpointPoint e 1) :=
    pullback.lift (SSet.const lTopUniversalInitialVertex.{u}) (𝟙 Δ[0]) (by
      rw [SSet.const_comp, lTopUniversalInitialVertex_proj, Category.id_comp, he1])
  have : (pullback Z.hom.hom (edgeEndpointPoint e 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Z.hom.hom _)
  have : (pullback Z.hom.hom (edgeEndpointPoint e 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Z.hom.hom _)
  obtain ⟨gStar, hgStar⟩ := M.exists_isAssociatedRight hMCart
  have hLex : IsLeftExact (SSet.opFunctor.map gStar) :=
    (isInverseImage_op_associatedRight_lTopMarkedFibration e hgStar).2
  obtain ⟨H, hH⟩ := hgStar
  have hIntTgt : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv d₀) =
      d₀ ≫ IntervalCorrespondence.intervalFace _ 1 := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, lift_fst, Category.comp_id]
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, lift_snd, SSet.comp_const,
        stdSimplex.δ_zero_eq_const]
  have hIntSrc : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv d₀) =
      d₀ ≫ IntervalCorrespondence.intervalFace _ 0 := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, lift_fst, Category.comp_id]
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, lift_snd, SSet.comp_const,
        stdSimplex.δ_one_eq_const]
  have hTgtH : stdSimplex.δ (0 : Fin 2) ≫
      IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv d₀) ≫ H.hom = d₀ ≫ M.targetInclusion := by
    rw [← Category.assoc, hIntTgt, Category.assoc, H.atTarget]
  have hSrcH : stdSimplex.δ (1 : Fin 2) ≫
      IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv d₀) ≫ H.hom =
      SSet.const (gStar.app (op ⦋0⦌) (SSet.yonedaEquiv d₀)) ≫ M.sourceInclusion := by
    rw [← Category.assoc, hIntSrc, Category.assoc, H.atSource, ← Category.assoc]
    congr 1
    have hd0Eq : d₀ = SSet.const (SSet.yonedaEquiv d₀) := by
      apply SSet.yonedaEquiv.injective; exact (SSet.yonedaEquiv_const _).symm
    conv_lhs => rw [hd0Eq]
    rw [SSet.const_comp]
  obtain ⟨zM, hzM, hzM_src⟩ := exists_final_mixedComma_with_source M d₀
    (gStar.app (op ⦋0⦌) (SSet.yonedaEquiv d₀))
    (IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv d₀) ≫ H.hom)
    hTgtH hSrcH (hH (SSet.yonedaEquiv d₀))
  -- Step 2: Connect `M.mixedComma d₀` to `W'` via the Cartesian fibration `q_s : W' ⟶ rightMappingSpace sv 𝒮^op`!
  let uPt : (Δ[0] : SSet.{u + 2}) ⟶ Z.left.obj := SSet.const lTopUniversalInitialVertex.{u}
  have hPostCart : IsCartesianFibration (simplicialOvercategoryPostcomp uPt Z.hom.hom) :=
    hCart.isCartesianFibration_simplicialOvercategoryPostcomp uPt
  have hPtEq : uPt ≫ Z.hom.hom =
      SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}) := by
    dsimp only [uPt]; rw [SSet.const_comp, lTopUniversalInitialVertex_proj]
  have hEqProj : ∀ {p₁ p₂ : (Δ[0] : SSet.{u + 2}) ⟶ S} (hp : p₁ = p₂),
      (eqToIso (congrArg simplicialOvercategory hp)).hom ≫ simplicialOvercategoryProjection p₂ =
        simplicialOvercategoryProjection p₁ := by
    rintro _ _ rfl; simp
  let qs : W' ⟶ rightMappingSpace sv (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}) :=
    pullback.lift
      (pullback.fst _ s ≫ simplicialOvercategoryPostcomp uPt Z.hom.hom ≫
        (eqToIso (congrArg simplicialOvercategory hPtEq)).hom)
      (pullback.snd _ s)
      (by
        rw [Category.assoc, Category.assoc, hEqProj hPtEq, simplicialOvercategoryPostcomp_projection,
          hsEq]
        exact pullback.condition)
  have hqsPb : IsPullback
      (pullback.fst lTopOverInitialMarked.{u}.hom.hom s)
      qs
      (simplicialOvercategoryPostcomp uPt Z.hom.hom ≫
        (eqToIso (congrArg simplicialOvercategory hPtEq)).hom)
      (pullback.fst (simplicialOvercategoryProjection
        (SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}))) (SSet.const sv)) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
    have hSnd : qs ≫ pullback.snd (simplicialOvercategoryProjection
        (SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}))) (SSet.const sv) =
        pullback.snd lTopOverInitialMarked.{u}.hom.hom s := pullback.lift_snd _ _ _
    have h1 : (simplicialOvercategoryPostcomp uPt Z.hom.hom ≫
        (eqToIso (congrArg simplicialOvercategory hPtEq)).hom) ≫
        simplicialOvercategoryProjection (SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})) =
        lTopOverInitialMarked.{u}.hom.hom := by
      rw [Category.assoc, hEqProj hPtEq, simplicialOvercategoryPostcomp_projection]; rfl
    rw [hSnd, h1, hsEq]
    exact IsPullback.of_hasPullback lTopOverInitialMarked.{u}.hom.hom s
  have hqsCart : IsCartesianFibration qs := by
    have hIsoCart : IsCartesianFibration
        (simplicialOvercategoryPostcomp uPt Z.hom.hom ≫
          (eqToIso (congrArg simplicialOvercategory hPtEq)).hom) :=
      isCartesianFibration_comp hPostCart (isCartesianFibration_of_isIso _)
    exact isCartesianFibration_of_isPullback hqsPb hIsoCart
  -- The point `ptVE : Δ[0] ⟶ rightMappingSpace sv 𝒮^op` is a categorical equivalence!
  let ptVE : (Δ[0] : SSet.{u + 2}) ⟶
      rightMappingSpace sv (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}) :=
    SSet.const vE
  have hvECat : SSet.categoricalEquivalences ptVE := by
    apply (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
    have hTerm : HasSimplicialHomotopyInverse
        (terminal.from (rightMappingSpace sv (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}))) :=
      (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse _).1 hTrivRMS
    have : (⊤_ SSet.{u + 2}).KanComplex :=
      kanComplex_of_iso (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal)
    have hComp : ptVE ≫ terminal.from _ = terminal.from (Δ[0] : SSet.{u + 2}) :=
      terminalIsTerminal.hom_ext _ _
    have hIsoT : IsIso (terminal.from (Δ[0] : SSet.{u + 2})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    exact hasSimplicialHomotopyInverse_of_comp_right_v hTerm
      (hComp ▸ hasSimplicialHomotopyInverse_of_isIso_v _)
  have hFibEquiv : SSet.categoricalEquivalences (pullback.fst qs ptVE) :=
    (hqsCart.isCategoricalEquivalence_pullback_fst
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hvECat)).categoricalEquivalences
  -- Step 3: Strict isomorphism `M.mixedComma d₀ ≅ pullback qs ptVE` over `W`!
  have hTgt_fst : M.targetInclusion ≫ pullback.fst Z.hom.hom e =
      pullback.fst Z.hom.hom (edgeEndpointPoint e 1) := by
    change (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom e 1).inv ≫
      pullback.fst (pullback.snd Z.hom.hom e) _ ≫ pullback.fst Z.hom.hom e = _
    rw [Iso.inv_comp_eq]
    exact (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst Z.hom.hom e 1).symm
  have hSrc_fst : M.sourceInclusion ≫ pullback.fst Z.hom.hom e =
      pullback.fst Z.hom.hom (edgeEndpointPoint e 0) := by
    change (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom e 0).inv ≫
      pullback.fst (pullback.snd Z.hom.hom e) _ ≫ pullback.fst Z.hom.hom e = _
    rw [Iso.inv_comp_eq]
    exact (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst Z.hom.hom e 0).symm
  have hSrc_snd : M.sourceInclusion ≫ pullback.snd Z.hom.hom e =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
    change (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom e 0).inv ≫
      pullback.fst (pullback.snd Z.hom.hom e) _ ≫ pullback.snd Z.hom.hom e = _
    rw [pullback.condition, ← Category.assoc, stdSimplex.δ_one_eq_const]
    congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hPt_u : (d₀ ≫ M.targetInclusion) ≫ pullback.fst Z.hom.hom e = uPt :=
    (Category.assoc d₀ M.targetInclusion (pullback.fst Z.hom.hom e)).trans
      (by rw [hTgt_fst, pullback.lift_fst])
  have hEqPZ : ∀ {p₁ p₂ : (Δ[0] : SSet.{u + 2}) ⟶ Z.left.obj} (hp : p₁ = p₂),
      (eqToIso (congrArg simplicialOvercategory hp)).hom ≫ simplicialOvercategoryProjection p₂ =
        simplicialOvercategoryProjection p₁ := by rintro _ _ rfl; simp
  have hInΔ1 : (simplicialOvercategoryHomEquiv (d₀ ≫ M.targetInclusion) _
      (pullback.fst (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion)) M.sourceInclusion)).val ≫
      pullback.snd Z.hom.hom e =
      simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from (M.mixedComma d₀) ×ₘ 𝟙 Δ[0]) ≫
        (simplicialJoinStdIso 0 0).hom := by
    apply join_map_to_interval_ext_local
    · have hL0 : LeanFormalizations.Quasicategories.simplicialJoinInl (M.mixedComma d₀) Δ[0] ≫
          (simplicialOvercategoryHomEquiv (d₀ ≫ M.targetInclusion) _
            (pullback.fst (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion)) M.sourceInclusion)).val =
          pullback.snd (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion)) M.sourceInclusion ≫
            M.sourceInclusion := by
        erw [← simplicialOvercategoryProjection_homEquiv]
        exact pullback.condition
      have hb : simplicialJoinInl (M.mixedComma d₀) Δ[0] ≫
          simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from (M.mixedComma d₀) ×ₘ 𝟙 Δ[0]) ≫
          (simplicialJoinStdIso 0 0).hom =
          stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, simplicialJoinStdIso_inl]
        congr 1; apply congrArg stdSimplex.map; ext j; fin_cases j; rfl
      calc LeanFormalizations.Quasicategories.simplicialJoinInl (M.mixedComma d₀) Δ[0] ≫
            (simplicialOvercategoryHomEquiv (d₀ ≫ M.targetInclusion) _
              (pullback.fst (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion)) M.sourceInclusion)).val ≫
            pullback.snd Z.hom.hom e
          = (LeanFormalizations.Quasicategories.simplicialJoinInl (M.mixedComma d₀) Δ[0] ≫
              (simplicialOvercategoryHomEquiv (d₀ ≫ M.targetInclusion) _
                (pullback.fst (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion)) M.sourceInclusion)).val) ≫
              pullback.snd Z.hom.hom e := (Category.assoc _ _ _).symm
        _ = (pullback.snd (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion)) M.sourceInclusion ≫
              M.sourceInclusion) ≫ pullback.snd Z.hom.hom e :=
              congrArg (· ≫ pullback.snd Z.hom.hom e) hL0
        _ = pullback.snd (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion)) M.sourceInclusion ≫
              M.sourceInclusion ≫ pullback.snd Z.hom.hom e := Category.assoc _ _ _
        _ = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
              rw [hSrc_snd, ← Category.assoc (pullback.snd _ _)]
              exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        _ = _ := hb.symm
    · have hR0 : LeanFormalizations.Quasicategories.simplicialJoinInr (M.mixedComma d₀) Δ[0] ≫
          (simplicialOvercategoryHomEquiv (d₀ ≫ M.targetInclusion) _
            (pullback.fst (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion)) M.sourceInclusion)).val =
          d₀ ≫ M.targetInclusion :=
        (simplicialOvercategoryHomEquiv _ _ _).property
      have hTgt : d₀ ≫ M.targetInclusion ≫ pullback.snd Z.hom.hom e = stdSimplex.δ (0 : Fin 2) := by
        change d₀ ≫ M.targetInclusion ≫ M.projection = _
        rw [hMTargetProj, ← Category.assoc,
          show d₀ ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 Δ[0] from stdSimplex.isTerminalObj₀.hom_ext _ _,
          Category.id_comp]
      have hb : simplicialJoinInr (M.mixedComma d₀) Δ[0] ≫
          simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from (M.mixedComma d₀) ×ₘ 𝟙 Δ[0]) ≫
          (simplicialJoinStdIso 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, simplicialJoinStdIso_inr]
        apply congrArg stdSimplex.map; ext j; fin_cases j; rfl
      calc LeanFormalizations.Quasicategories.simplicialJoinInr (M.mixedComma d₀) Δ[0] ≫
            (simplicialOvercategoryHomEquiv (d₀ ≫ M.targetInclusion) _
              (pullback.fst (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion)) M.sourceInclusion)).val ≫
            pullback.snd Z.hom.hom e
          = (LeanFormalizations.Quasicategories.simplicialJoinInr (M.mixedComma d₀) Δ[0] ≫
              (simplicialOvercategoryHomEquiv (d₀ ≫ M.targetInclusion) _
                (pullback.fst (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion)) M.sourceInclusion)).val) ≫
              pullback.snd Z.hom.hom e := (Category.assoc _ _ _).symm
        _ = (d₀ ≫ M.targetInclusion) ≫ pullback.snd Z.hom.hom e :=
              congrArg (· ≫ pullback.snd Z.hom.hom e) hR0
        _ = d₀ ≫ M.targetInclusion ≫ pullback.snd Z.hom.hom e := Category.assoc _ _ _
        _ = stdSimplex.δ (0 : Fin 2) := hTgt
        _ = _ := hb.symm
  let toOverZ : M.mixedComma d₀ ⟶ simplicialOvercategory uPt :=
    pullback.fst (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion)) M.sourceInclusion ≫
      simplicialOvercategoryPostcomp (d₀ ≫ M.targetInclusion) (pullback.fst Z.hom.hom e) ≫
      (eqToIso (congrArg simplicialOvercategory hPt_u)).hom
  have hToOverZ_proj : toOverZ ≫ lTopOverInitialMarked.{u}.hom.hom =
      stdSimplex.isTerminalObj₀.from _ ≫ s := by
    dsimp only [toOverZ]
    change _ ≫ lTopOverInitialProj.{u} ≫ Z.hom.hom = _
    rw [Category.assoc, Category.assoc, ← Category.assoc (eqToIso _).hom, hEqPZ hPt_u]
    have hPostProjZ : simplicialOvercategoryPostcomp (d₀ ≫ M.targetInclusion) (pullback.fst Z.hom.hom e) ≫
        simplicialOvercategoryProjection ((d₀ ≫ M.targetInclusion) ≫ pullback.fst Z.hom.hom e) ≫ Z.hom.hom =
        simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion) ≫ pullback.fst Z.hom.hom e ≫ Z.hom.hom := by
      have h1 := simplicialOvercategoryPostcomp_projection (d₀ ≫ M.targetInclusion) (pullback.fst Z.hom.hom e)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Z.hom.hom) h1).trans (Category.assoc _ _ _))
    have hPbE' : M.sourceInclusion ≫ pullback.fst Z.hom.hom e ≫ Z.hom.hom =
        M.sourceInclusion ≫ pullback.snd Z.hom.hom e ≫ e :=
      congrArg (M.sourceInclusion ≫ ·) pullback.condition
    rw [hPostProjZ, ← Category.assoc, pullback.condition, Category.assoc, hPbE', ← Category.assoc]
    rw [Category.assoc, ← Category.assoc M.sourceInclusion (pullback.snd Z.hom.hom e) e,
      hSrc_snd, Category.assoc, ← edgeEndpointPoint_zero, he0, ← Category.assoc]
    exact congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let toW' : M.mixedComma d₀ ⟶ W' := pullback.lift toOverZ (stdSimplex.isTerminalObj₀.from _) hToOverZ_proj
  let iM : M.mixedComma d₀ ⟶ pullback qs ptVE :=
    pullback.lift toW' (stdSimplex.isTerminalObj₀.from _) (by
      apply (rightMappingSpaceHomEquiv _ _ _).injective; apply Subtype.ext
      rw [rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val]
      have hFst : (toW' ≫ qs) ≫ pullback.fst _ (SSet.const sv) =
          toOverZ ≫ simplicialOvercategoryPostcomp uPt Z.hom.hom ≫
            (eqToIso (congrArg simplicialOvercategory hPtEq)).hom := by
        rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rw [hFst]
      have hPostIso : ∀ {p₁ p₂ : (Δ[0] : SSet.{u + 2}) ⟶ S} (hp : p₁ = p₂)
          (g : M.mixedComma d₀ ⟶ simplicialOvercategory p₁),
          (simplicialOvercategoryHomEquiv p₂ _ (g ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom)).val =
            (simplicialOvercategoryHomEquiv p₁ _ g).val := by rintro _ _ rfl _; simp
      have hPostIsoZ : ∀ {p₁ p₂ : (Δ[0] : SSet.{u + 2}) ⟶ Z.left.obj} (hp : p₁ = p₂)
          (g : M.mixedComma d₀ ⟶ simplicialOvercategory p₁),
          (simplicialOvercategoryHomEquiv (p₂ ≫ Z.hom.hom) _
            (g ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom ≫
              simplicialOvercategoryPostcomp p₂ Z.hom.hom)).val =
            (simplicialOvercategoryHomEquiv p₁ _ g).val ≫ Z.hom.hom := by
        rintro _ _ rfl _
        rw [eqToIso_refl, Iso.refl_hom, Category.id_comp, simplicialOvercategoryHomEquiv_postcomp]
      dsimp only [toOverZ]
      rw [← Category.assoc, ← Category.assoc, hPostIso hPtEq, Category.assoc _ (eqToIso _).hom,
        hPostIsoZ hPt_u]
      have hPostE : (simplicialOvercategoryHomEquiv ((d₀ ≫ M.targetInclusion) ≫ pullback.fst Z.hom.hom e) _
          (pullback.fst (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion)) M.sourceInclusion ≫
            simplicialOvercategoryPostcomp (d₀ ≫ M.targetInclusion) (pullback.fst Z.hom.hom e))).val =
          (simplicialOvercategoryHomEquiv (d₀ ≫ M.targetInclusion) _
            (pullback.fst (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion)) M.sourceInclusion)).val ≫
            pullback.fst Z.hom.hom e :=
        simplicialOvercategoryHomEquiv_postcomp (p := d₀ ≫ M.targetInclusion) (q := pullback.fst Z.hom.hom e) _
      rw [hPostE]
      dsimp only [M, IntervalCorrespondence.ofEdge]
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      refine (congrArg (· ≫ e) hInΔ1).trans ?_
      rw [Category.assoc]
      have hvE_val := rightMappingSpaceHomEquiv_vertex vE
      rw [SSet.yonedaEquiv_symm_zero] at hvE_val
      have hNatRM := rightMappingSpaceHomEquiv_naturality sv (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})
        (stdSimplex.isTerminalObj₀.from (M.mixedComma d₀)) (SSet.yonedaEquiv.symm vE)
      rw [SSet.yonedaEquiv_symm_zero] at hNatRM
      change _ = (rightMappingSpaceHomEquiv (M.mixedComma d₀) sv
        (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})
        (stdSimplex.isTerminalObj₀.from (M.mixedComma d₀) ≫ SSet.const vE)).val
      rw [hNatRM, hvE_val])
  have hIsIso_iM : IsIso iM := by
    let toW : pullback qs ptVE ⟶ pullback Z.hom.hom (edgeEndpointPoint e 0) :=
      pullback.fst qs ptVE ≫ r_s ≫
        (eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) he0.symm)).hom
    let toOverM_hom : simplicialJoin (pullback qs ptVE) Δ[0] ⟶ M.total :=
      pullback.lift
        (simplicialOvercategoryHomEquiv uPt _
          (pullback.fst qs ptVE ≫ pullback.fst lTopOverInitialMarked.{u}.hom.hom s)).val
        (simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 Δ[0]) ≫
          (simplicialJoinStdIso 0 0).hom)
        (by
          have hcond : (pullback.fst qs ptVE ≫ qs) ≫
              pullback.fst (simplicialOvercategoryProjection
                (SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}))) (SSet.const sv) =
              (stdSimplex.isTerminalObj₀.from _ ≫ ptVE) ≫
              pullback.fst _ (SSet.const sv) := by
            rw [pullback.condition,
              stdSimplex.isTerminalObj₀.hom_ext (pullback.snd qs ptVE)
                (stdSimplex.isTerminalObj₀.from _)]
          have hqsFst : qs ≫ pullback.fst (simplicialOvercategoryProjection
              (SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}))) (SSet.const sv) =
              pullback.fst lTopOverInitialMarked.{u}.hom.hom s ≫
                simplicialOvercategoryPostcomp uPt Z.hom.hom ≫
                (eqToIso (congrArg simplicialOvercategory hPtEq)).hom := pullback.lift_fst _ _ _
          have hPostIso : ∀ {p₁ p₂ : (Δ[0] : SSet.{u + 2}) ⟶ S} (hp : p₁ = p₂)
              (g : pullback qs ptVE ⟶ simplicialOvercategory p₁),
              (simplicialOvercategoryHomEquiv p₂ _
                (g ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom)).val =
                (simplicialOvercategoryHomEquiv p₁ _ g).val := by rintro _ _ rfl _; simp
          have hL1 : (simplicialOvercategoryHomEquiv uPt _
              (pullback.fst qs ptVE ≫ pullback.fst lTopOverInitialMarked.{u}.hom.hom s)).val ≫ Z.hom.hom =
              (simplicialOvercategoryHomEquiv (SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})) _
                ((pullback.fst qs ptVE ≫ qs) ≫ pullback.fst _ (SSet.const sv))).val := by
            rw [Category.assoc, hqsFst, ← Category.assoc, ← Category.assoc, hPostIso hPtEq,
              simplicialOvercategoryHomEquiv_postcomp]
          have hR : (simplicialOvercategoryHomEquiv
                (SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})) (pullback qs ptVE)
                ((stdSimplex.isTerminalObj₀.from (pullback qs ptVE) ≫ ptVE) ≫
                  pullback.fst (simplicialOvercategoryProjection
                    (SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}))) (SSet.const sv))).val =
              (rightMappingSpaceHomEquiv (pullback qs ptVE) sv
                (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})
                (stdSimplex.isTerminalObj₀.from (pullback qs ptVE) ≫ SSet.const vE)).val := by
            rw [rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val]
          have hvE_val := rightMappingSpaceHomEquiv_vertex vE
          rw [SSet.yonedaEquiv_symm_zero] at hvE_val
          have hNatRM := rightMappingSpaceHomEquiv_naturality sv
            (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})
            (stdSimplex.isTerminalObj₀.from (pullback qs ptVE)) (SSet.yonedaEquiv.symm vE)
          rw [SSet.yonedaEquiv_symm_zero] at hNatRM
          rw [hL1, hcond, hR, hNatRM, hvE_val, ← Category.assoc])
    have htoOverM_hom_fst : toOverM_hom ≫ pullback.fst Z.hom.hom e =
        (simplicialOvercategoryHomEquiv uPt _
          (pullback.fst qs ptVE ≫ pullback.fst lTopOverInitialMarked.{u}.hom.hom s)).val :=
      pullback.lift_fst _ _ _
    have htoOverM_hom_snd : toOverM_hom ≫ pullback.snd Z.hom.hom e =
        simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 Δ[0]) ≫
          (simplicialJoinStdIso 0 0).hom :=
      pullback.lift_snd _ _ _
    let toOverM : pullback qs ptVE ⟶ simplicialOvercategory (d₀ ≫ M.targetInclusion) :=
      (simplicialOvercategoryHomEquiv (d₀ ≫ M.targetInclusion) _).symm
        ⟨toOverM_hom, by
          apply pullback.hom_ext
          · rw [Category.assoc, htoOverM_hom_fst, (simplicialOvercategoryHomEquiv _ _ _).property]
            exact hPt_u.symm
          · rw [Category.assoc, htoOverM_hom_snd, ← Category.assoc, simplicialJoinInr_naturality,
              Category.id_comp, simplicialJoinStdIso_inr, Category.assoc]
            change stdSimplex.map _ = d₀ ≫ M.targetInclusion ≫ M.projection
            rw [hMTargetProj, ← Category.assoc,
              show d₀ ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 Δ[0] from stdSimplex.isTerminalObj₀.hom_ext _ _,
              Category.id_comp]
            apply congrArg stdSimplex.map; ext j; fin_cases j; rfl⟩
    have htoOverM_val : (simplicialOvercategoryHomEquiv (d₀ ≫ M.targetInclusion) _ toOverM).val =
        toOverM_hom := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have htoOverM_proj : toOverM ≫ simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion) =
        simplicialJoinInl _ Δ[0] ≫ toOverM_hom :=
      (simplicialOvercategoryProjection_homEquiv _ _).trans (congrArg (simplicialJoinInl _ Δ[0] ≫ ·) htoOverM_val)
    let iM_inv : pullback qs ptVE ⟶ M.mixedComma d₀ :=
      pullback.lift toOverM toW (by
        apply pullback.hom_ext
        · rw [htoOverM_proj, Category.assoc, htoOverM_hom_fst,
            ← simplicialOvercategoryProjection_homEquiv, Category.assoc toW, hSrc_fst]
          have hEqFst : ∀ {t₁ t₂ : (Δ[0] : SSet.{u + 2}) ⟶ S} (ht : t₁ = t₂),
              (eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) ht)).hom ≫ pullback.fst Z.hom.hom t₂ =
                pullback.fst Z.hom.hom t₁ := by rintro _ _ rfl; simp
          dsimp only [toW]
          rw [Category.assoc, Category.assoc, Category.assoc, hEqFst he0.symm, pullback.lift_fst]
        · rw [htoOverM_proj, Category.assoc, htoOverM_hom_snd,
            ← Category.assoc, simplicialJoinInl_naturality,
            Category.assoc, simplicialJoinStdIso_inl, Category.assoc toW, hSrc_snd, ← Category.assoc]
          exact congrArg₂ (· ≫ ·) (stdSimplex.isTerminalObj₀.hom_ext _ _)
            (by apply congrArg stdSimplex.map; ext j; fin_cases j; rfl))
    have hiM_fst : iM ≫ pullback.fst qs ptVE = toW' := pullback.lift_fst _ _ _
    have htoW'_fst : toW' ≫ pullback.fst lTopOverInitialMarked.{u}.hom.hom s = toOverZ :=
      pullback.lift_fst _ _ _
    have hiM_inv_fst : iM_inv ≫ pullback.fst (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion))
        M.sourceInclusion = toOverM := pullback.lift_fst _ _ _
    have hiM_inv_snd : iM_inv ≫ pullback.snd (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion))
        M.sourceInclusion = toW := pullback.lift_snd _ _ _
    refine ⟨⟨iM_inv, ?_, ?_⟩⟩
    · apply pullback.hom_ext
      · apply (simplicialOvercategoryHomEquiv (d₀ ≫ M.targetInclusion) _).injective
        apply Subtype.ext; apply pullback.hom_ext
        · rw [Category.assoc, simplicialOvercategoryHomEquiv_naturality, hiM_inv_fst,
            Category.assoc, htoOverM_val, htoOverM_hom_fst,
            ← simplicialOvercategoryHomEquiv_naturality, ← Category.assoc, hiM_fst, htoW'_fst]
          have hPostIsoZ : ∀ {p₁ p₂ : (Δ[0] : SSet.{u + 2}) ⟶ Z.left.obj} (hp : p₁ = p₂)
              (g : M.mixedComma d₀ ⟶ simplicialOvercategory p₁),
              (simplicialOvercategoryHomEquiv p₂ _ (g ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom)).val =
                (simplicialOvercategoryHomEquiv p₁ _ g).val := by rintro _ _ rfl _; simp
          dsimp only [toOverZ]
          rw [← Category.assoc, hPostIsoZ hPt_u, simplicialOvercategoryHomEquiv_postcomp, Category.id_comp]
        · rw [Category.assoc, simplicialOvercategoryHomEquiv_naturality, hiM_inv_fst,
            Category.assoc, htoOverM_val, htoOverM_hom_snd,
            ← Category.assoc, ← simplicialJoinBifunctor.map_comp, prod_comp, Category.id_comp,
            stdSimplex.isTerminalObj₀.hom_ext (iM ≫ stdSimplex.isTerminalObj₀.from _)
              (stdSimplex.isTerminalObj₀.from _), Category.id_comp]
          exact hInΔ1.symm
      · apply pullback.hom_ext
        · have hEqFst : ∀ {t₁ t₂ : (Δ[0] : SSet.{u + 2}) ⟶ S} (ht : t₁ = t₂),
              (eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) ht)).hom ≫ pullback.fst Z.hom.hom t₂ =
                pullback.fst Z.hom.hom t₁ := by rintro _ _ rfl; simp
          rw [Category.id_comp, Category.assoc iM, hiM_inv_snd, Category.assoc iM]
          dsimp only [toW]
          rw [Category.assoc, Category.assoc, hEqFst he0.symm, pullback.lift_fst,
            ← Category.assoc iM, hiM_fst, ← Category.assoc toW', htoW'_fst]
          dsimp only [toOverZ]
          rw [Category.assoc, Category.assoc, hEqPZ hPt_u,
            simplicialOvercategoryPostcomp_projection, ← Category.assoc, pullback.condition,
            Category.assoc, hSrc_fst]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply pullback.hom_ext
      · apply pullback.hom_ext
        · rw [Category.id_comp, Category.assoc iM_inv, hiM_fst, Category.assoc, htoW'_fst]
          apply (simplicialOvercategoryHomEquiv uPt _).injective
          apply Subtype.ext
          have hPostIsoZ : ∀ {p₁ p₂ : (Δ[0] : SSet.{u + 2}) ⟶ Z.left.obj} (hp : p₁ = p₂)
              (g : pullback qs ptVE ⟶ simplicialOvercategory p₁),
              (simplicialOvercategoryHomEquiv p₂ _ (g ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom)).val =
                (simplicialOvercategoryHomEquiv p₁ _ g).val := by rintro _ _ rfl _; simp
          dsimp only [toOverZ]
          rw [← Category.assoc, ← Category.assoc, hPostIsoZ hPt_u,
            simplicialOvercategoryHomEquiv_postcomp, hiM_inv_fst,
            htoOverM_val, htoOverM_hom_fst]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  -- Step 4: Now `jM := iM ≫ pullback.fst qs ptVE : M.mixedComma d₀ ⟶ W'` is a categorical equivalence!
  let jM : M.mixedComma d₀ ⟶ W' := iM ≫ pullback.fst qs ptVE
  have hjM : SSet.categoricalEquivalences jM :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso iM) hFibEquiv
  have : (M.mixedComma d₀).Quasicategory := by
    have : InnerFibration M.projection := hMCart.innerFibration
    have : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
    have : InnerFibration (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion)) :=
      (isRightFibration_simplicialOvercategoryProjection _).innerFibration
    exact quasicategory_of_innerFibration (pullback.snd _ M.sourceInclusion)
  let o' : W' _⦋0⦌ := jM.app (op ⦋0⦌) zM
  have ho' : IsFinal W' o' := isFinal_of_categoricalEquivalences hjM hzM
  -- Show `r_s(o')` is initial in `W`!
  have ho_init : IsInitial W (r_s.app (op ⦋0⦌) o') := by
    have hd₀_init : IsInitial (pullback Z.hom.hom (edgeEndpointPoint e 1)) (SSet.yonedaEquiv d₀) := by
      let pSpaces : (Δ[0] : SSet.{u + 2}) ⟶ S :=
        SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u})
      have : (pullback Z.hom.hom pSpaces).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd Z.hom.hom pSpaces)
      let e1 := eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) he1)
      have h1 : IsInitial (pullback Z.hom.hom pSpaces)
          (e1.hom.app (op ⦋0⦌) (SSet.yonedaEquiv d₀)) := by
        apply isInitial_lTopUniversalInitialVertex
        have hFst : ∀ {t₁ t₂ : (Δ[0] : SSet.{u + 2}) ⟶ S} (ht : t₁ = t₂),
            (eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) ht)).hom ≫ pullback.fst Z.hom.hom t₂ =
              pullback.fst Z.hom.hom t₁ := by rintro _ _ rfl; simp
        apply SSet.yonedaEquiv.symm.injective
        rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
          ← SSet.const_comp, Category.assoc, hFst he1]
        have hd0Eq : SSet.const (SSet.yonedaEquiv d₀) = d₀ := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        rw [hd0Eq]; exact pullback.lift_fst _ _ _
      have h2 := isInitial_of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso e1.inv) h1
      have hc : e1.inv.app (op ⦋0⦌) (e1.hom.app (op ⦋0⦌) (SSet.yonedaEquiv d₀)) =
          SSet.yonedaEquiv d₀ := by
        apply SSet.yonedaEquiv.symm.injective
        rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
          ← SSet.const_comp, ← SSet.const_comp, Category.assoc, e1.hom_inv_id, Category.comp_id]
      rwa [hc] at h2
    let mixedProj : M.mixedComma d₀ ⟶ pullback Z.hom.hom (edgeEndpointPoint e 0) :=
      pullback.snd (simplicialOvercategoryProjection (d₀ ≫ M.targetInclusion)) M.sourceInclusion
    have hgInit : IsInitial (pullback Z.hom.hom (edgeEndpointPoint e 0))
        (gStar.app (op ⦋0⦌) (SSet.yonedaEquiv d₀)) := by
      have : (pullback Z.hom.hom (edgeEndpointPoint e 0)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 0))
      have : (pullback Z.hom.hom (edgeEndpointPoint e 1)).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 1))
      have : (pullback Z.hom.hom (edgeEndpointPoint e 0)).op.Quasicategory := quasicategory_op
      have : (pullback Z.hom.hom (edgeEndpointPoint e 1)).op.Quasicategory := quasicategory_op
      rw [isInitial_iff_isFinal_op] at hd₀_init ⊢
      exact SliceClassification.isFinal_app_of_isLeftExact hLex hd₀_init
    have hzInit : IsInitial (pullback Z.hom.hom (edgeEndpointPoint e 0))
        (mixedProj.app (op ⦋0⦌) zM) := by
      rwa [hzM_src]
    -- Transport along `he0 : edgeEndpointPoint e 0 = s`!
    let e0 := eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) he0)
    have hTrans := isInitial_of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso e0.hom) hzInit
    have hEqPt : e0.hom.app (op ⦋0⦌) (mixedProj.app (op ⦋0⦌) zM) =
        r_s.app (op ⦋0⦌) o' := by
      apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
      · have hFst : ∀ {t₁ t₂ : (Δ[0] : SSet.{u + 2}) ⟶ S} (ht : t₁ = t₂),
            (eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) ht)).hom ≫ pullback.fst Z.hom.hom t₂ =
              pullback.fst Z.hom.hom t₁ := by rintro _ _ rfl; simp
        have hEqProj : (jM ≫ pullback.fst lTopOverInitialMarked.{u}.hom.hom s ≫ lTopOverInitialProj.{u}) =
            mixedProj ≫ pullback.fst Z.hom.hom (edgeEndpointPoint e 0) := by
          have hjM_fst : jM ≫ pullback.fst lTopOverInitialMarked.{u}.hom.hom s = toOverZ := by
            change (iM ≫ pullback.fst qs ptVE) ≫ _ = _
            rw [show iM ≫ pullback.fst qs ptVE = toW' from pullback.lift_fst _ _ _]
            exact pullback.lift_fst _ _ _
          rw [← Category.assoc, hjM_fst]
          dsimp only [toOverZ]
          rw [Category.assoc, Category.assoc, hEqPZ hPt_u,
            simplicialOvercategoryPostcomp_projection, ← Category.assoc, pullback.condition,
            Category.assoc, hSrc_fst]
        have hRsFst : r_s ≫ pullback.fst Z.hom.hom s =
            pullback.fst lTopOverInitialMarked.{u}.hom.hom s ≫ lTopOverInitialProj.{u} :=
          pullback.lift_fst _ _ _
        calc SSet.yonedaEquiv.symm (e0.hom.app (op ⦋0⦌) (mixedProj.app (op ⦋0⦌) zM)) ≫ pullback.fst Z.hom.hom s
            = (SSet.const (X := (Δ[0] : SSet.{u + 2})) zM ≫ mixedProj) ≫ e0.hom ≫ pullback.fst Z.hom.hom s := by
                rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, ← SSet.const_comp, Category.assoc]
          _ = SSet.const (X := (Δ[0] : SSet.{u + 2})) zM ≫ mixedProj ≫ pullback.fst Z.hom.hom (edgeEndpointPoint e 0) := by
                rw [hFst he0, Category.assoc]
          _ = SSet.const (X := (Δ[0] : SSet.{u + 2})) zM ≫
                jM ≫ pullback.fst lTopOverInitialMarked.{u}.hom.hom s ≫ lTopOverInitialProj.{u} := by
                rw [← hEqProj]
          _ = (SSet.const (X := (Δ[0] : SSet.{u + 2})) zM ≫ jM) ≫ r_s ≫ pullback.fst Z.hom.hom s := by
                rw [hRsFst]; exact (Category.assoc _ _ _).symm
          _ = SSet.const (X := (Δ[0] : SSet.{u + 2})) o' ≫ r_s ≫ pullback.fst Z.hom.hom s := by
                rw [SSet.const_comp]
          _ = (SSet.const (X := (Δ[0] : SSet.{u + 2})) o' ≫ r_s) ≫ pullback.fst Z.hom.hom s :=
                (Category.assoc _ _ _).symm
          _ = SSet.yonedaEquiv.symm (r_s.app (op ⦋0⦌) o') ≫ pullback.fst Z.hom.hom s := by
                rw [SSet.const_comp, SSet.yonedaEquiv_symm_zero]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rwa [hEqPt] at hTrans
  -- Step 5: Prove `IsFinal W' y' ↔ IsInitial W (r_s y')`!
  refine ⟨⟨o', ho'⟩, fun y' ↦ ⟨fun hy' ↦ ?_, fun hy' ↦ ?_⟩⟩
  · obtain ⟨ty'⟩ := ((SimplicialMap.isHFinal_iff_isFinal y').2 hy').isTerminal_homotopyCategory
    obtain ⟨to'⟩ := ((SimplicialMap.isHFinal_iff_isFinal o').2 ho').isTerminal_homotopyCategory
    let eY : HomotopyCategory.mk y' ≅ HomotopyCategory.mk o' := ty'.uniqueUpToIso to'
    exact (SimplicialMap.isHInitial_iff_isInitial _).1
      ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso
        ((SSet.mapHomotopyCategory r_s).mapIso eY)).2
        ((SimplicialMap.isHInitial_iff_isInitial _).2 ho_init))
  · -- Since `o'` is final in `W'`, `Map_{W'}(y', o')` is contractible, so pick an edge `fEdge : y' ⟶ o'`!
    have hTrivO' : trivialKanFibrations (terminal.from (rightMappingSpace y' o')) :=
      (trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace _).1
        ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 ho') y'
    have : (rightMappingSpace y' o').KanComplex :=
      kanComplex_pullback_of_rightFibrations _
        ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) _
    obtain ⟨secY, -⟩ := (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse _).1 hTrivO'
    let fEdge := rightMappingSpaceEdgeEquiv y' o'
      (secY.app (op ⦋0⦌) ((terminal.from (Δ[0] : SSet.{u + 2})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    -- Its image `r_s(fEdge) : r_s(y') ⟶ r_s(o')` is a morphism between INITIAL objects of `W`, hence an ISO in `W`!
    have hImgIso : IsIso (HomotopyCategory.homMk (fEdge.map r_s)) := by
      obtain ⟨ty'⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hy').isInitial_homotopyCategory
      obtain ⟨to'⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 ho_init).isInitial_homotopyCategory
      have hMapEq : HomotopyCategory.homMk (fEdge.map r_s) = (ty'.uniqueUpToIso to').hom :=
        ty'.hom_ext _ _
      rw [hMapEq]; infer_instance
    -- Since `r_s` is a right fibration and `r_s(fEdge)` is an iso in `W`, `fEdge` IS AN ISO IN `W'`!
    have hfIso : IsIso (HomotopyCategory.homMk fEdge) :=
      isIso_homMk_of_isRightFibration r_s hRF fEdge hImgIso
    exact (SimplicialMap.isHFinal_iff_isFinal y').1
      ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso
        (asIso (HomotopyCategory.homMk fEdge))).2
        ((SimplicialMap.isHFinal_iff_isFinal o').2 ho'))

/-! ### Section 5: The arrow-final subcomplex of `Z'_{u₀}` and the two pointwise equivalences -/

/-- The vertex predicate on `Coeff_1(lTopOverInitialMarked)` selecting fiberwise arrows `x' ⟶ o'`
whose target `o' = f(1)` is final in the fiber `W'`. -/
def isArrowFinalOverInitialVertex
    (v : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
      lTopOverInitialMarked.{u}).left : SSet.{u + 2}) _⦋0⦌) : Prop :=
  IsFinal
    (pullback lTopOverInitialMarked.{u}.hom.hom
      (SSet.const (X := (Δ[0] : SSet.{u + 2}))
        ((MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) lTopOverInitialMarked.{u}).app (op ⦋0⦌) v)))
    ((coefficientVertexFunctor rlp_lTopOverInitialMarked.{u} v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))

/-- The subcomplex `Coeff_1^{fin}(Z'_{u₀})`. -/
abbrev lTopArrowFinalOverInitialSub :
    (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
      lTopOverInitialMarked.{u}).left : SSet.{u + 2}).Subcomplex :=
  vertexSubcomplex _ isArrowFinalOverInitialVertex.{u}

/-- The projection `lTopArrowFinalOverInitialSub ⟶ (LTop.{u}).op`. -/
abbrev lTopArrowFinalOverInitialProj :
    (lTopArrowFinalOverInitialSub.{u} : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op :=
  lTopArrowFinalOverInitialSub.{u}.ι ≫
    MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) lTopOverInitialMarked.{u}

/-- The induced functor on fibers for `coefficientProjectionPost` commutes with
`coefficientVertexFunctor`. -/
private theorem coefficientVertexFunctor_post {S : SSet.{v}} {Z W : MarkedSSetOver S}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hW : MarkedSSet.markedAnodyne.rlp W.hom)
    (f : Z ⟶ W) (K : SSet.{v})
    (v : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor K Z).left : SSet.{v}) _⦋0⦌) :
    let pv := (MarkedSSet.coefficientProjection K Z).app (op ⦋0⦌) v
    let fv := (coefficientProjectionPost K f).left.app (op ⦋0⦌) v
    let hbase : (MarkedSSet.coefficientProjection K W).app (op ⦋0⦌) fv = pv := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (Over.w (coefficientProjectionPost K f)) (op ⦋0⦌)) v
      exact h
    let fibMap : pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{v})) pv) ⟶
        pullback W.hom.hom (SSet.const (X := (Δ[0] : SSet.{v})) pv) :=
      pullback.lift (pullback.fst _ _ ≫ f.left.hom) (pullback.snd _ _)
        (by rw [Category.assoc, ← MarkedSSet.comp_hom, Over.w f]; exact pullback.condition)
    coefficientVertexFunctor hZ v ≫ fibMap =
      coefficientVertexFunctor hW fv ≫
        (eqToIso (congrArg (fun x ↦ pullback W.hom.hom (SSet.const (X := (Δ[0] : SSet.{v})) x)) hbase)).hom := by
  intro pv fv hbase fibMap
  have h1 := coefficientFiberCoreIso_natural_post K hZ hW f (SSet.const (X := (Δ[0] : SSet.{v})) pv)
  let vFib : (pullback (MarkedSSet.coefficientProjection K Z)
      (SSet.const (X := (Δ[0] : SSet.{v})) pv)) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const v) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp]))
  let fvFib : (pullback (MarkedSSet.coefficientProjection K W)
      (SSet.const (X := (Δ[0] : SSet.{v})) pv)) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const fv) (𝟙 Δ[0])
      (by rw [SSet.const_comp, Category.id_comp, hbase]))
  have hMapV : (((Over.pullback (SSet.const (X := (Δ[0] : SSet.{v})) pv)).map
      (coefficientProjectionPost K f)).left).app (op ⦋0⦌) vFib = fvFib := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · dsimp only [Over.mk_hom]
      have hLift : ((Over.pullback (SSet.const (X := (Δ[0] : SSet.{v})) pv)).map
          (coefficientProjectionPost K f)).left ≫
          pullback.fst (MarkedSSet.coefficientProjection K W) (SSet.const pv) =
          pullback.fst (MarkedSSet.coefficientProjection K Z) (SSet.const pv) ≫
            (coefficientProjectionPost K f).left := pullback.lift_fst _ _ _
      rw [Category.assoc, hLift, ← Category.assoc, pullback.lift_fst, pullback.lift_fst,
        SSet.const_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) vFib
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hApp
  rw [hMapV] at hApp
  have hVal := congrArg (fun x ↦ (SSet.equivalenceCore _).ι.app (op ⦋0⦌) x) hApp
  have hLeft : (SSet.equivalenceCore _).ι.app (op ⦋0⦌)
      ((SSet.equivalenceCoreMap ((ihom K).map fibMap)).app (op ⦋0⦌)
        ((coefficientFiberCoreIso K Z hZ (SSet.const pv)).hom.app (op ⦋0⦌) vFib)) =
      functionSpaceVertexEquiv K (pullback W.hom.hom (SSet.const pv))
        (coefficientVertexFunctor hZ v ≫ fibMap) := by
    change (SSet.equivalenceCoreMap ((ihom K).map fibMap) ≫ (SSet.equivalenceCore _).ι).app (op ⦋0⦌) _ = _
    rw [SSet.equivalenceCoreMap_ι]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    have hV : (SSet.equivalenceCore _).ι.app (op ⦋0⦌)
        ((coefficientFiberCoreIso K Z hZ (SSet.const pv)).hom.app (op ⦋0⦌) vFib) =
        functionSpaceVertexEquiv K (pullback Z.hom.hom (SSet.const pv)) (coefficientVertexFunctor hZ v) :=
      (functionSpaceVertexEquiv_coefficientVertexFunctor hZ v).symm
    rw [hV]
    exact (functionSpaceVertexEquiv_post (coefficientVertexFunctor hZ v) fibMap).symm
  have hRight : (SSet.equivalenceCore _).ι.app (op ⦋0⦌)
      ((coefficientFiberCoreIso K W hW (SSet.const pv)).hom.app (op ⦋0⦌) fvFib) =
      functionSpaceVertexEquiv K (pullback W.hom.hom (SSet.const pv))
        (coefficientVertexFunctor hW fv ≫
          (eqToIso (congrArg (fun x ↦ pullback W.hom.hom (SSet.const (X := (Δ[0] : SSet.{v})) x)) hbase)).hom) := by
    have hGen : ∀ (x : S _⦋0⦌) (hx : (MarkedSSet.coefficientProjection K W).app (op ⦋0⦌) fv = x),
        (SSet.equivalenceCore _).ι.app (op ⦋0⦌)
          ((coefficientFiberCoreIso K W hW (SSet.const x)).hom.app (op ⦋0⦌)
            (SSet.yonedaEquiv (pullback.lift (SSet.const fv) (𝟙 Δ[0])
              (by rw [SSet.const_comp, Category.id_comp, hx])))) =
        functionSpaceVertexEquiv K (pullback W.hom.hom (SSet.const x))
          (coefficientVertexFunctor hW fv ≫
            (eqToIso (congrArg (fun y ↦ pullback W.hom.hom (SSet.const (X := (Δ[0] : SSet.{v})) y)) hx)).hom) := by
      rintro _ rfl
      simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
      exact (functionSpaceVertexEquiv_coefficientVertexFunctor hW fv).symm
    exact hGen pv hbase
  exact (functionSpaceVertexEquiv K _).injective (hLeft.symm.trans (hVal.symm.trans hRight))

private theorem isArrowFinalOverInitialVertex_iff
    (v : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
      lTopOverInitialMarked.{u}).left : SSet.{u + 2}) _⦋0⦌) :
    isArrowFinalOverInitialVertex.{u} v ↔
      isArrowInitialCoeffVertex.{u}
        ((coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u}).left.app (op ⦋0⦌) v) := by
  let pv := (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) lTopOverInitialMarked.{u}).app (op ⦋0⦌) v
  let fv := (coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u}).left.app (op ⦋0⦌) v
  have hbase : (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) lTopMarkedFibration.{u}).app (op ⦋0⦌) fv = pv :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (Over.w (coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u})) (op ⦋0⦌)) v
  have hComp := coefficientVertexFunctor_post rlp_lTopOverInitialMarked.{u} rlp_lTopMarkedFibration.{u}
    lTopOverInitialMap.{u} (Δ[1] : SSet.{u + 2}) v
  have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hComp (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
  have hFib := (lTopOverInitialFiber_final_iff_initial (SSet.const (X := (Δ[0] : SSet.{u + 2})) pv)).2
    ((coefficientVertexFunctor rlp_lTopOverInitialMarked.{u} v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
  rw [isArrowFinalOverInitialVertex, hFib]
  have hApp' : (lTopOverInitialFiberMap (SSet.const pv)).app (op ⦋0⦌)
      ((coefficientVertexFunctor rlp_lTopOverInitialMarked.{u} v).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1)) =
      ((coefficientVertexFunctor rlp_lTopMarkedFibration.{u} fv ≫
        (eqToIso (congrArg (fun x ↦ pullback lTopMarkedFibration.{u}.hom.hom
          (SSet.const (X := (Δ[0] : SSet.{u + 2})) x)) hbase)).hom).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1)) := hApp
  rw [hApp']
  have hGen : ∀ (x : (LTop.{u} : SSet.{u + 2}).op _⦋0⦌)
      (hx : (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) lTopMarkedFibration.{u}).app (op ⦋0⦌) fv = x),
      IsInitial (pullback lTopMarkedFibration.{u}.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) x))
        ((coefficientVertexFunctor rlp_lTopMarkedFibration.{u} fv ≫
          (eqToIso (congrArg (fun y ↦ pullback lTopMarkedFibration.{u}.hom.hom
            (SSet.const (X := (Δ[0] : SSet.{u + 2})) y)) hx)).hom).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1)) ↔
      isArrowInitialCoeffVertex.{u} fv := by
    rintro _ rfl
    simp [isArrowInitialCoeffVertex]
  exact hGen pv hbase

theorem rightFibrations_lTopArrowFinalOverInitialProj :
    rightFibrations lTopArrowFinalOverInitialProj.{u} := by
  refine rightFibrations_vertexSubcomplex_comp
    (MarkedSSet.rightFibrations_coefficientProjection _ _ rlp_lTopOverInitialMarked.{u}) ?_
  intro e he
  let f := (coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u}).left
  rw [isArrowFinalOverInitialVertex_iff] at he ⊢
  have hNat0 := NatTrans.naturality_apply f (SimplexCategory.δ (0 : Fin 2)).op e
  have hNat1 := NatTrans.naturality_apply f (SimplexCategory.δ (1 : Fin 2)).op e
  let M : SSet.{u + 2} := MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
    lTopMarkedFibration.{u}).left
  let eZ : M _⦋1⦌ := f.app (op ⦋1⦌) e
  have heZ0 : isArrowInitialCoeffVertex.{u} (M.δ 0 eZ) := by
    have hEq0 : M.δ 0 eZ = f.app (op ⦋0⦌)
        ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
          lTopOverInitialMarked.{u}).left : SSet.{u + 2}).δ 0 e) := hNat0.symm
    rw [hEq0]; exact he
  have heZ1 : isArrowInitialCoeffVertex.{u} (M.δ 1 eZ) := isArrowInitialCoeffVertex_of_edge eZ heZ0
  have hEq1 : f.app (op ⦋0⦌)
      ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
        lTopOverInitialMarked.{u}).left : SSet.{u + 2}).δ 1 e) = M.δ 1 eZ := hNat1
  rw [hEq1]; exact heZ1

/-- Evaluation at `0 ∈ Δ¹` on `lTopArrowFinalOverInitialSub`. -/
def lTopArrowFinalEvalZero :
    Over.mk lTopArrowFinalOverInitialProj.{u} ⟶
      Over.mk (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopOverInitialMarked.{u}) :=
  Over.homMk (lTopArrowFinalOverInitialSub.{u}.ι ≫
      (coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) lTopOverInitialMarked.{u}).left)
    (by
      change (lTopArrowFinalOverInitialSub.{u}.ι ≫ _) ≫ _ = lTopArrowFinalOverInitialSub.{u}.ι ≫ _
      rw [Category.assoc]
      exact congrArg (lTopArrowFinalOverInitialSub.{u}.ι ≫ ·)
        (Over.w (coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) lTopOverInitialMarked.{u})))

/-- Restriction of `coefficientProjectionPost Δ[1] lTopOverInitialMap` to the arrow-final
subcomplex `lTopArrowFinalOverInitialSub ⟶ lTopArrowInitialSub`. -/
def lTopArrowFinalToArrowInitial :
    Over.mk lTopArrowFinalOverInitialProj.{u} ⟶ Over.mk lTopArrowInitialProj.{u} :=
  Over.homMk
    (Subcomplex.lift (lTopArrowFinalOverInitialSub.{u}.ι ≫
        (coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u}).left) (by
      rintro ⟨n⟩ _ ⟨⟨σ, hσ⟩, rfl⟩ k
      change isArrowInitialCoeffVertex.{u}
        ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
          lTopMarkedFibration.{u}).left : SSet.{u + 2}).map k.op
            ((coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u}).left.app (op n) σ))
      rw [← NatTrans.naturality_apply]
      exact (isArrowFinalOverInitialVertex_iff _).1 (hσ k)))
    (by
      change Subcomplex.lift _ _ ≫ lTopArrowInitialSub.{u}.ι ≫ _ = _
      rw [Subcomplex.lift_ι_assoc, Category.assoc]
      exact congrArg (lTopArrowFinalOverInitialSub.{u}.ι ≫ ·)
        (Over.w (coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u})))

private theorem lTopArrowFinalToArrowInitial_left_ι :
    lTopArrowFinalToArrowInitial.{u}.left ≫ lTopArrowInitialSub.{u}.ι =
      lTopArrowFinalOverInitialSub.{u}.ι ≫
        (coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u}).left := by
  unfold lTopArrowFinalToArrowInitial
  simp only [Over.homMk_left, Subcomplex.lift_ι]

/-! ### Fiberwise trivial Kan fibration lemmas for Section 5 -/

/-- For any quasicategory `C` and any property `P` on `Ho(C)`, the equivalence core of
`arrowTargetPullback (fullSubcategory C P).ι` is strictly isomorphic to the vertex subcomplex of
`equivalenceCore ((ihom Δ[1]).obj C)` on arrows whose target satisfies `P`. -/
private def equivalenceCoreArrowTargetPullbackIso {C : SSet.{v}} (P : ObjectProperty C.HomotopyCategory) :
    (SSet.equivalenceCore (arrowTargetPullback (fullSubcategory C P).ι) : SSet.{v}) ≅
      (vertexSubcomplex (SSet.equivalenceCore ((ihom (Δ[1] : SSet.{v})).obj C) : SSet.{v})
        (fun x ↦ P (HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) x.1))) : SSet.{v}) := by
  let A := arrowTargetPullback (fullSubcategory C P).ι
  let j : A ⟶ (ihom (Δ[1] : SSet.{v})).obj C := pullback.fst (arrowEndpoint C 1) (fullSubcategory C P).ι
  let V := vertexSubcomplex (SSet.equivalenceCore ((ihom (Δ[1] : SSet.{v})).obj C) : SSet.{v})
    (fun x ↦ P (HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) x.1)))
  let hom : (SSet.equivalenceCore A : SSet.{v}) ⟶ (V : SSet.{v}) :=
    Subcomplex.lift (SSet.equivalenceCoreMap j) (by
      rintro ⟨n⟩ _ ⟨⟨σ, hσ⟩, rfl⟩ k
      have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := arrowEndpoint C 1) (g := (fullSubcategory C P).ι)) (op ⦋0⦌))
        (A.map k.op σ)
      have hNat := NatTrans.naturality_apply j k.op σ
      change P (HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌)
        (((ihom (Δ[1] : SSet.{v})).obj C).map k.op (j.app (op n) σ))))
      rw [← hNat]
      have hEq : (arrowEndpoint C 1).app (op ⦋0⦌) (j.app (op ⦋0⦌) (A.map k.op σ)) =
          ((pullback.snd (arrowEndpoint C 1) (fullSubcategory C P).ι).app (op ⦋0⦌)
            (A.map k.op σ)).val := hcond
      rw [hEq]
      simpa using ((pullback.snd (arrowEndpoint C 1) (fullSubcategory C P).ι).app (op ⦋0⦌)
        (A.map k.op σ)).property (𝟙 ⦋0⦌))
  let toA : (V : SSet.{v}) ⟶ A :=
    pullback.lift (V.ι ≫ (SSet.equivalenceCore _).ι)
      (Subcomplex.lift (V.ι ≫ (SSet.equivalenceCore _).ι ≫ arrowEndpoint C 1) (by
        rintro ⟨n⟩ _ ⟨⟨⟨σ, hσ⟩, hV⟩, rfl⟩ k
        have hNat := NatTrans.naturality_apply (arrowEndpoint C 1) k.op σ
        change P (HomotopyCategory.mk (C.map k.op ((arrowEndpoint C 1).app (op n) σ)))
        rw [← hNat]
        exact hV k))
      (by rw [Subcomplex.lift_ι, Category.assoc])
  let inv : (V : SSet.{v}) ⟶ (SSet.equivalenceCore A : SSet.{v}) :=
    Subcomplex.lift toA (by
      rintro ⟨n⟩ _ ⟨⟨⟨σ, hσ⟩, hV⟩, rfl⟩ θ
      obtain ⟨I⟩ := hσ θ
      have hMemP (k : SimplexCategory) (τ : ((ihom (Δ[1] : SSet.{v})).obj C).obj (op k))
          (hτ : ∀ i : Fin (k.len + 1),
            ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.const ⦋0⦌ k i).op τ =
              ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 0)).op σ ∨
            ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.const ⦋0⦌ k i).op τ =
              ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 1)).op σ) :
          ∃ τA : A.obj (op k), j.app (op k) τA = τ := by
        let bτ : Δ[k.len] ⟶ (fullSubcategory C P : SSet.{v}) :=
          Subcomplex.lift (SSet.yonedaEquiv.symm τ ≫ arrowEndpoint C 1) (by
            rintro ⟨m⟩ _ ⟨α, rfl⟩ r
            let αHom : m ⟶ k := stdSimplex.objEquiv α
            have h1 := hτ ((r ≫ αHom).toOrderHom 0)
            have hApp : (SSet.yonedaEquiv.symm τ ≫ arrowEndpoint C 1).app (op m) α =
                (arrowEndpoint C 1).app (op m) (((ihom (Δ[1] : SSet.{v})).obj C).map αHom.op τ) := by
              change (arrowEndpoint C 1).app (op m) ((SSet.yonedaEquiv.symm τ).app (op m) α) = _
              congr 1
            change P (HomotopyCategory.mk (C.map r.op ((SSet.yonedaEquiv.symm τ ≫ arrowEndpoint C 1).app (op m) α)))
            rw [hApp, ← NatTrans.naturality_apply (arrowEndpoint C 1),
              ← Functor.map_comp_apply, ← op_comp]
            have hc : r ≫ αHom = SimplexCategory.const ⦋0⦌ k ((r ≫ αHom).toOrderHom 0) := by
              ext j; fin_cases j; rfl
            rw [hc]
            rcases h1 with h1 | h1 <;> rw [h1]
            · exact hV (SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 0))
            · exact hV (SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 1)))
        let fτ : Δ[k.len] ⟶ A :=
          pullback.lift (f := arrowEndpoint C 1) (g := (fullSubcategory C P).ι)
            (SSet.yonedaEquiv.symm τ) bτ (by rw [Subcomplex.lift_ι])
        refine ⟨SSet.yonedaEquiv fτ, ?_⟩
        have h := congrArg SSet.yonedaEquiv
          (pullback.lift_fst (f := arrowEndpoint C 1) (g := (fullSubcategory C P).ι)
            (SSet.yonedaEquiv.symm τ) bτ (by rw [Subcomplex.lift_ι]))
        rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
      have hSrcE : (((ihom (Δ[1] : SSet.{v})).obj C).δ 1 (((ihom (Δ[1] : SSet.{v})).obj C).map θ.op σ)) =
          ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 0)).op σ := by
        change ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.δ (1 : Fin 2)).op _ = _
        rw [← Functor.map_comp_apply, ← op_comp]
        have hEq : SimplexCategory.δ (1 : Fin 2) ≫ θ = SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 0) := by
          ext j; fin_cases j; rfl
        rw [hEq]
      have hTgtE : (((ihom (Δ[1] : SSet.{v})).obj C).δ 0 (((ihom (Δ[1] : SSet.{v})).obj C).map θ.op σ)) =
          ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 1)).op σ := by
        change ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.δ (0 : Fin 2)).op _ = _
        rw [← Functor.map_comp_apply, ← op_comp]
        have hEq : SimplexCategory.δ (0 : Fin 2) ≫ θ = SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 1) := by
          ext j; fin_cases j; rfl
        rw [hEq]
      obtain ⟨invA, hinvA⟩ := hMemP ⦋1⦌ I.inv.edge (fun i ↦ by
        fin_cases i <;> dsimp only
        · right
          have h0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) := by
            ext j; fin_cases j; rfl
          change ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op _ = _
          rw [h0]; exact I.inv.src_eq.trans hTgtE
        · left
          have h1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) := by
            ext j; fin_cases j; rfl
          change ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op _ = _
          rw [h1]; exact I.inv.tgt_eq.trans hSrcE)
      obtain ⟨s1A, hs1A⟩ := hMemP ⦋2⦌ I.homInvId.simplex (fun i ↦ by
        fin_cases i <;> dsimp only
        · left
          have h0 : SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3) =
              SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by ext j; fin_cases j; rfl
          change ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3)).op _ = _
          rw [h0, op_comp, Functor.map_comp_apply]
          change ((ihom (Δ[1] : SSet.{v})).obj C).δ 1 (((ihom (Δ[1] : SSet.{v})).obj C).δ 2 I.homInvId.simplex) = _
          rw [I.homInvId.d₂]; exact hSrcE
        · right
          have h1 : SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3) =
              SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by ext j; fin_cases j; rfl
          change ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)).op _ = _
          rw [h1, op_comp, Functor.map_comp_apply]
          change ((ihom (Δ[1] : SSet.{v})).obj C).δ 0 (((ihom (Δ[1] : SSet.{v})).obj C).δ 2 I.homInvId.simplex) = _
          rw [I.homInvId.d₂]; exact hTgtE
        · left
          have h2 : SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3) =
              SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by ext j; fin_cases j; rfl
          change ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3)).op _ = _
          rw [h2, op_comp, Functor.map_comp_apply]
          change ((ihom (Δ[1] : SSet.{v})).obj C).δ 0 (((ihom (Δ[1] : SSet.{v})).obj C).δ 0 I.homInvId.simplex) = _
          rw [I.homInvId.d₀]; exact I.inv.tgt_eq.trans hSrcE)
      obtain ⟨s2A, hs2A⟩ := hMemP ⦋2⦌ I.invHomId.simplex (fun i ↦ by
        fin_cases i <;> dsimp only
        · right
          have h0 : SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3) =
              SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by ext j; fin_cases j; rfl
          change ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3)).op _ = _
          rw [h0, op_comp, Functor.map_comp_apply]
          change ((ihom (Δ[1] : SSet.{v})).obj C).δ 1 (((ihom (Δ[1] : SSet.{v})).obj C).δ 2 I.invHomId.simplex) = _
          rw [I.invHomId.d₂]; exact I.inv.src_eq.trans hTgtE
        · left
          have h1 : SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3) =
              SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by ext j; fin_cases j; rfl
          change ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)).op _ = _
          rw [h1, op_comp, Functor.map_comp_apply]
          change ((ihom (Δ[1] : SSet.{v})).obj C).δ 0 (((ihom (Δ[1] : SSet.{v})).obj C).δ 2 I.invHomId.simplex) = _
          rw [I.invHomId.d₂]; exact I.inv.tgt_eq.trans hSrcE
        · right
          have h2 : SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3) =
              SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by ext j; fin_cases j; rfl
          change ((ihom (Δ[1] : SSet.{v})).obj C).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3)).op _ = _
          rw [h2, op_comp, Functor.map_comp_apply]
          change ((ihom (Δ[1] : SSet.{v})).obj C).δ 0 (((ihom (Δ[1] : SSet.{v})).obj C).δ 0 I.invHomId.simplex) = _
          rw [I.invHomId.d₀]; exact hTgtE)
      have hjInj : ∀ (k : SimplexCategory), Function.Injective (j.app (op k)) := by
        intro k x y hxy
        have : Mono j := inferInstance
        exact (ConcreteCategory.mono_iff_injective_of_preservesPullback (j.app (op k))).1 inferInstance hxy
      have hJtoA : j.app (op n) (toA.app (op n) ⟨⟨σ, hσ⟩, hV⟩) = σ := by
        have hEq : toA ≫ j = V.ι ≫ (SSet.equivalenceCore _).ι := pullback.lift_fst _ _ _
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hEq (op n)) ⟨⟨σ, hσ⟩, hV⟩
      have hJEdge : j.app (op ⦋1⦌) (A.map θ.op (toA.app (op n) ⟨⟨σ, hσ⟩, hV⟩)) =
          ((ihom (Δ[1] : SSet.{v})).obj C).map θ.op σ := by
        rw [NatTrans.naturality_apply j θ.op, hJtoA]
      let eEdgeA := A.map θ.op (toA.app (op n) ⟨⟨σ, hσ⟩, hV⟩)
      have hJEdge' : j.app (op ⦋1⦌) eEdgeA = ((ihom (Δ[1] : SSet.{v})).obj C).map θ.op σ := hJEdge
      have hJδ (r : Fin 2) (x : A _⦋1⦌) : j.app (op ⦋0⦌) (A.δ r x) =
          ((ihom (Δ[1] : SSet.{v})).obj C).δ r (j.app (op ⦋1⦌) x) :=
        NatTrans.naturality_apply j (SimplexCategory.δ r).op x
      have hJδ2 (r : Fin 3) (x : A _⦋2⦌) : j.app (op ⦋1⦌) (A.δ r x) =
          ((ihom (Δ[1] : SSet.{v})).obj C).δ r (j.app (op ⦋2⦌) x) :=
        NatTrans.naturality_apply j (SimplexCategory.δ r).op x
      have hJσ (x : A _⦋0⦌) : j.app (op ⦋1⦌) (A.σ (0 : Fin 1) x) =
          ((ihom (Δ[1] : SSet.{v})).obj C).σ (0 : Fin 1) (j.app (op ⦋0⦌) x) :=
        NatTrans.naturality_apply j (SimplexCategory.σ (0 : Fin 1)).op x
      let invEdgeA : Edge (A.δ 0 eEdgeA) (A.δ 1 eEdgeA) :=
        Edge.mk invA
          (hjInj ⦋0⦌ (by rw [hJδ 1 invA, hinvA, I.inv.src_eq, ← hJEdge', ← hJδ 0 eEdgeA]))
          (hjInj ⦋0⦌ (by rw [hJδ 0 invA, hinvA, I.inv.tgt_eq, ← hJEdge', ← hJδ 1 eEdgeA]))
      refine ⟨⟨invEdgeA,
        Edge.CompStruct.mk s1A
          (hjInj ⦋1⦌ (by dsimp only [Edge.mk'_edge]; rw [hJδ2 2 s1A, hs1A, I.homInvId.d₂]; exact hJEdge'.symm))
          (hjInj ⦋1⦌ (by dsimp only [invEdgeA]; rw [hJδ2 0 s1A, hs1A, I.homInvId.d₀]; exact hinvA.symm))
          (hjInj ⦋1⦌ (by
            rw [hJδ2 1 s1A, hs1A, I.homInvId.d₁]
            change ((ihom (Δ[1] : SSet.{v})).obj C).σ 0 _ = j.app (op ⦋1⦌) (A.σ 0 (A.δ 1 eEdgeA))
            rw [hJσ, hJδ 1 eEdgeA, hJEdge'])),
        Edge.CompStruct.mk s2A
          (hjInj ⦋1⦌ (by dsimp only [invEdgeA]; rw [hJδ2 2 s2A, hs2A, I.invHomId.d₂]; exact hinvA.symm))
          (hjInj ⦋1⦌ (by dsimp only [Edge.mk'_edge]; rw [hJδ2 0 s2A, hs2A, I.invHomId.d₀]; exact hJEdge'.symm))
          (hjInj ⦋1⦌ (by
            rw [hJδ2 1 s2A, hs2A, I.invHomId.d₁]
            change ((ihom (Δ[1] : SSet.{v})).obj C).σ 0 _ = j.app (op ⦋1⦌) (A.σ 0 (A.δ 0 eEdgeA))
            rw [hJσ, hJδ 0 eEdgeA, hJEdge']))⟩⟩)
  refine { hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply (cancel_mono (SSet.equivalenceCore A).ι).1
    apply (cancel_mono j).1
    rw [Category.assoc, Category.assoc, Category.id_comp]
    have h1 : inv ≫ (SSet.equivalenceCore A).ι = toA := Subcomplex.lift_ι _ _
    have h2 : hom ≫ V.ι = SSet.equivalenceCoreMap j := Subcomplex.lift_ι _ _
    have h3 : toA ≫ j = V.ι ≫ (SSet.equivalenceCore _).ι := pullback.lift_fst _ _ _
    rw [← Category.assoc inv, h1, h3, ← Category.assoc hom, h2, SSet.equivalenceCoreMap_ι]
  · apply (cancel_mono V.ι).1
    apply (cancel_mono (SSet.equivalenceCore _).ι).1
    rw [Category.assoc, Category.assoc, Category.id_comp]
    have h1 : inv ≫ (SSet.equivalenceCore A).ι = toA := Subcomplex.lift_ι _ _
    have h2 : hom ≫ V.ι = SSet.equivalenceCoreMap j := Subcomplex.lift_ι _ _
    have h3 : toA ≫ j = V.ι ≫ (SSet.equivalenceCore _).ι := pullback.lift_fst _ _ _
    rw [← Category.assoc hom, h2, SSet.equivalenceCoreMap_ι, ← Category.assoc inv, h1, h3]

private theorem equivalenceCoreArrowTargetPullbackIso_hom_ι {C : SSet.{v}}
    (P : ObjectProperty C.HomotopyCategory) :
    (equivalenceCoreArrowTargetPullbackIso P).hom ≫ (vertexSubcomplex _ _).ι =
      SSet.equivalenceCoreMap (pullback.fst (arrowEndpoint C 1) (fullSubcategory C P).ι) := by
  dsimp only [equivalenceCoreArrowTargetPullbackIso]
  exact Subcomplex.lift_ι _ _

/-- Any right fibration between contractible Kan complexes is a trivial Kan fibration. -/
private theorem trivialKanFibrations_of_isRightFibration_contractibleKan {K L : SSet.{v}}
    [K.KanComplex] [L.KanComplex] {q : K ⟶ L} (hq : IsRightFibration q)
    (hK : trivialKanFibrations (terminal.from K))
    (hL : trivialKanFibrations (terminal.from L)) :
    trivialKanFibrations q := by
  have : (Δ[0] : SSet.{v}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : (⊤_ SSet.{v}).KanComplex :=
    kanComplex_of_iso (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal)
  have hK' := (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse K).1 hK
  have hL' := (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse L).1 hL
  refine trivialKanFibrations_of_isRightFibration_of_contractibleFibers q hq fun t ↦ ?_
  have : (pullback q t).KanComplex :=
    kanComplex_pullback_of_rightFibrations q ((isRightFibration_iff_rightFibrations q).1 hq) t
  have hIsoT : IsIso (terminal.from (Δ[0] : SSet.{v})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  have htInv : HasSimplicialHomotopyInverse t :=
    hasSimplicialHomotopyInverse_of_comp_right_v hL'
      (by rw [show t ≫ terminal.from L = terminal.from Δ[0] from terminalIsTerminal.hom_ext _ _]
          exact hasSimplicialHomotopyInverse_of_isIso_v _)
  have htCat : SSet.categoricalEquivalences t :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan t).2 htInv
  have hFstCat : SSet.categoricalEquivalences (pullback.fst q t) :=
    (hq.isCartesianFibration.isCategoricalEquivalence_pullback_fst
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences t htCat)).categoricalEquivalences
  have hFstInv : HasSimplicialHomotopyInverse (pullback.fst q t) :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 hFstCat
  rw [show terminal.from (pullback q t) = pullback.fst q t ≫ terminal.from K from
    terminalIsTerminal.hom_ext _ _]
  exact hasSimplicialHomotopyInverse_comp_v hFstInv hK'

/-- If `C` has a final object, the source evaluation from arrows with final target to `C` is a
trivial Kan fibration. -/
private theorem trivialKanFibrations_arrowTargetFinalSource {C : SSet.{v}} [C.Quasicategory]
    (hC : ∃ t, IsFinal C t) :
    trivialKanFibrations (arrowTargetPullbackSource (fullSubcategory C (stronglyFinal C)).ι) := by
  obtain ⟨t, ht⟩ := hC
  let F := fullSubcategory C (stronglyFinal C)
  let P : SSet.{v} := arrowTargetPullback F.ι
  have hFCont := fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk t, (stronglyFinal_iff_isFinal _).2 ht⟩
  have : (F : SSet.{v}).KanComplex := hFCont.1
  have : IsGroupoid (F : SSet.{v}).HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  have hBif := isBifibration_arrowTargetPullbackProj (C := (F : SSet.{v})) (D := C) F.ι
  have hRF : IsRightFibration (arrowTargetPullbackSource F.ι) := by
    rw [isRightFibration_iff_isCartesianFibration_and_isCartesianEdge]
    refine ⟨hBif.isCartesianFibration_snd, fun e ↦ ?_⟩
    have he := (hBif.isCartesianEdge_snd_iff_isIso (Edge.mk' (SSet.yonedaEquiv e))).2 inferInstance
    rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at he
  refine trivialKanFibrations_of_isRightFibration_of_contractibleFibers _ hRF fun x ↦ ?_
  -- Over `x : Δ[0] ⟶ C`, the fiber `P_x := pullback (arrowTargetPullbackSource F.ι) x` maps to `F`
  -- by a left fibration whose fiber over `finalVertexPoint ht` is `cylinderMappingFiber (yonedaEquiv x) t`!
  let Px := pullback (arrowTargetPullbackSource F.ι) x
  let qx : Px ⟶ (F : SSet.{v}) := pullback.fst _ x ≫ pullback.snd (arrowEndpoint C 1) F.ι
  have hBifX : IsBifibration (lift qx (pullback.snd (arrowTargetPullbackSource F.ι) x)) := by
    refine hBif.of_isPullback (g := pullback.fst _ x) (a := 𝟙 (F : SSet.{v})) (b := x) ?_
    refine ⟨⟨by
      apply CartesianMonoidalCategory.hom_ext
      · simp [qx, arrowTargetPullbackProj]
      · simp [arrowTargetPullbackProj, arrowTargetPullbackSource, pullback.condition]⟩,
      ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ pullback.lift s.fst (s.snd ≫ snd (F : SSet.{v}) Δ[0]) (by
          have h := congrArg (· ≫ snd (F : SSet.{v}) C) s.condition
          simpa [arrowTargetPullbackProj, arrowTargetPullbackSource, Category.assoc] using h))
        (fun s ↦ pullback.lift_fst _ _ _)
        (fun s ↦ by
          apply CartesianMonoidalCategory.hom_ext
          · have h := congrArg (· ≫ fst (F : SSet.{v}) C) s.condition
            simpa [qx, arrowTargetPullbackProj, Category.assoc] using h
          · simp)
        (fun s m h1 h2 ↦ by
          apply pullback.hom_ext
          · rw [h1, pullback.lift_fst]
          · rw [pullback.lift_snd, ← h2, Category.assoc, lift_snd])⟩⟩
  have hCocart : IsCocartesianFibration qx := by
    have h := hBifX.isCocartesianFibration_fst
    rwa [lift_fst] at h
  have : (F : SSet.{v}).op.Quasicategory := quasicategory_op
  have : (Δ[0] : SSet.{v}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : Px.KanComplex := kanComplex_pullback_of_rightFibrations _
    ((isRightFibration_iff_rightFibrations _).1 hRF) x
  have : (⊤_ SSet.{v}).KanComplex :=
    kanComplex_of_iso (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal)
  have hPtCat : SSet.categoricalEquivalences (finalVertexPoint ht) := by
    have hIsoT : IsIso (terminal.from (Δ[0] : SSet.{v})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    have hFInv := (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse (F : SSet.{v})).1 hFCont.2
    exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (hasSimplicialHomotopyInverse_of_comp_right_v hFInv
        (by rw [show finalVertexPoint ht ≫ terminal.from (F : SSet.{v}) = terminal.from Δ[0] from
              terminalIsTerminal.hom_ext _ _]
            exact hasSimplicialHomotopyInverse_of_isIso_v _))
  -- Pull back along `finalVertexPoint ht`: since `qx.op` is a Cartesian fibration and `(finalVertexPoint ht).op`
  -- is a categorical equivalence, `(pullback.fst qx (finalVertexPoint ht)).op` is a categorical equivalence!
  have hCartOp : IsCartesianFibration (SSet.opFunctor.map qx) := hCocart
  have : SSet.opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hPbOp : IsPullback (SSet.opFunctor.map (pullback.fst qx (finalVertexPoint ht)))
      (SSet.opFunctor.map (pullback.snd qx (finalVertexPoint ht)))
      (SSet.opFunctor.map qx) (SSet.opFunctor.map (finalVertexPoint ht)) :=
    (IsPullback.of_hasPullback qx (finalVertexPoint ht)).map SSet.opFunctor
  have hFstOpCat : SSet.categoricalEquivalences (SSet.opFunctor.map (pullback.fst qx (finalVertexPoint ht))) := by
    rw [← hPbOp.isoPullback_hom_fst]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (hCartOp.isCategoricalEquivalence_pullback_fst
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          ((SSet.categoricalEquivalences_op_iff _).2 hPtCat))).categoricalEquivalences
  have hFstCat : SSet.categoricalEquivalences (pullback.fst qx (finalVertexPoint ht)) :=
    (SSet.categoricalEquivalences_op_iff _).1 hFstOpCat
  -- Identify `pullback qx (finalVertexPoint ht)` with `cylinderMappingFiber (SSet.yonedaEquiv x) t`!
  let xv := SSet.yonedaEquiv x
  have hxEq : SSet.const xv = x := by apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  let M := cylinderMappingFiber xv t
  have : M.KanComplex := cylinderMappingFiber_kanComplex xv t
  let p_xt : (Δ[0] : SSet.{v}) ⟶ C ⊗ C := SSet.const (xv, t)
  let mFst : M ⟶ (ihom (Δ[1] : SSet.{v})).obj C := pullback.fst (arrowEndpoints C) p_xt
  let mPtF : M ⟶ (F : SSet.{v}) := stdSimplex.isTerminalObj₀.from M ≫ finalVertexPoint ht
  let mToP : M ⟶ pullback (arrowEndpoint C 1) F.ι :=
    pullback.lift (f := arrowEndpoint C 1) (g := F.ι) mFst mPtF (by
      have hi : mFst ≫ arrowEndpoint C 1 = SSet.const (X := M) t := by
        have h := congrArg (· ≫ snd C C) (pullback.condition (f := arrowEndpoints C) (g := p_xt))
        rw [Category.assoc, arrowEndpoints, lift_snd, Category.assoc] at h
        exact h.trans (by
          apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro _; rfl)
      dsimp only [mPtF]; erw [hi, Category.assoc, finalVertexPoint_ι]; rfl)
  let mToPx : M ⟶ Px :=
    pullback.lift mToP (stdSimplex.isTerminalObj₀.from M) (by
      change mToP ≫ pullback.fst (arrowEndpoint C 1) F.ι ≫ arrowEndpoint C 0 = _
      have h1 : mToP ≫ pullback.fst (arrowEndpoint C 1) F.ι = mFst := pullback.lift_fst _ _ _
      rw [← Category.assoc, h1]
      have hi : mFst ≫ arrowEndpoint C 0 = SSet.const (X := M) xv := by
        have h := congrArg (· ≫ fst C C) (pullback.condition (f := arrowEndpoints C) (g := p_xt))
        rw [Category.assoc, arrowEndpoints, lift_fst, Category.assoc] at h
        exact h.trans (by
          apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro _; rfl)
      erw [hi, ← hxEq]; rfl)
  have hMpb : IsPullback mToPx (stdSimplex.isTerminalObj₀.from M) qx (finalVertexPoint ht) := by
    have hmP_fst : mToP ≫ pullback.fst (arrowEndpoint C 1) F.ι = mFst := pullback.lift_fst _ _ _
    have hmP_snd : mToP ≫ pullback.snd (arrowEndpoint C 1) F.ι = mPtF := pullback.lift_snd _ _ _
    have hmPx_fst : mToPx ≫ pullback.fst (arrowTargetPullbackSource F.ι) x = mToP :=
      pullback.lift_fst _ _ _
    let liftS (s : PullbackCone qx (finalVertexPoint ht)) : s.pt ⟶ M :=
      pullback.lift (s.fst ≫ pullback.fst _ x ≫ pullback.fst (arrowEndpoint C 1) F.ι)
        (stdSimplex.isTerminalObj₀.from _) (by
          have h0 : (s.fst ≫ pullback.fst _ x ≫ pullback.fst _ F.ι) ≫ arrowEndpoint C 0 = SSet.const xv := by
            have h := congrArg (s.fst ≫ ·) (pullback.condition (f := arrowTargetPullbackSource F.ι) (g := x))
            simpa [arrowTargetPullbackSource, Category.assoc, ← hxEq, SSet.comp_const] using h
          have h1 : (s.fst ≫ pullback.fst _ x ≫ pullback.fst _ F.ι) ≫ arrowEndpoint C 1 = SSet.const t := by
            rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
            change (s.fst ≫ qx) ≫ F.ι = _
            rw [s.condition, Category.assoc, finalVertexPoint_ι, SSet.comp_const]
          refine Eq.trans ?_ (SSet.comp_const _ _).symm
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, arrowEndpoints, lift_fst, h0]; rfl
          · rw [Category.assoc, arrowEndpoints, lift_snd, h1]; rfl)
    refine ⟨⟨by
      dsimp only [qx]
      rw [← Category.assoc, hmPx_fst, hmP_snd]⟩,
      ⟨PullbackCone.IsLimit.mk _ liftS
        (fun s ↦ by
          have hmPx_Fst : mToPx ≫ pullback.fst (arrowTargetPullbackSource F.ι) x ≫
              pullback.fst (arrowEndpoint C 1) F.ι = mFst := by
            rw [← Category.assoc, hmPx_fst, hmP_fst]
          have hmPx_Snd : mToPx ≫ pullback.fst (arrowTargetPullbackSource F.ι) x ≫
              pullback.snd (arrowEndpoint C 1) F.ι ≫ F.ι =
              stdSimplex.isTerminalObj₀.from M ≫ finalVertexPoint ht ≫ F.ι := by
            rw [← Category.assoc, hmPx_fst, ← Category.assoc, hmP_snd]; exact Category.assoc _ _ _
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · calc (liftS s ≫ mToPx) ≫ pullback.fst (arrowTargetPullbackSource F.ι) x ≫
                    pullback.fst (arrowEndpoint C 1) F.ι
                  = liftS s ≫ mToPx ≫ pullback.fst (arrowTargetPullbackSource F.ι) x ≫
                      pullback.fst (arrowEndpoint C 1) F.ι := Category.assoc _ _ _
                _ = liftS s ≫ mFst := congrArg (liftS s ≫ ·) hmPx_Fst
                _ = s.fst ≫ pullback.fst (arrowTargetPullbackSource F.ι) x ≫
                      pullback.fst (arrowEndpoint C 1) F.ι := pullback.lift_fst _ _ _
                _ = (s.fst ≫ pullback.fst (arrowTargetPullbackSource F.ι) x) ≫
                      pullback.fst (arrowEndpoint C 1) F.ι := (Category.assoc _ _ _).symm
            · apply (cancel_mono F.ι).1
              calc ((liftS s ≫ mToPx) ≫ pullback.fst (arrowTargetPullbackSource F.ι) x ≫
                    pullback.snd (arrowEndpoint C 1) F.ι) ≫ F.ι
                  = liftS s ≫ mToPx ≫ pullback.fst (arrowTargetPullbackSource F.ι) x ≫
                      pullback.snd (arrowEndpoint C 1) F.ι ≫ F.ι := by
                      simp only [Category.assoc]
                _ = liftS s ≫ stdSimplex.isTerminalObj₀.from M ≫
                      finalVertexPoint ht ≫ F.ι := congrArg (liftS s ≫ ·) hmPx_Snd
                _ = SSet.const t := by rw [finalVertexPoint_ι]; rfl
                _ = ((s.fst ≫ pullback.fst (arrowTargetPullbackSource F.ι) x) ≫
                      pullback.snd (arrowEndpoint C 1) F.ι) ≫ F.ι := by
                      change _ = (s.fst ≫ qx) ≫ F.ι
                      rw [s.condition, Category.assoc, finalVertexPoint_ι, SSet.comp_const]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
        (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
        (fun s m h1 _ ↦ by
          apply pullback.hom_ext
          · have hFst : mToPx ≫ pullback.fst _ x ≫ pullback.fst (arrowEndpoint C 1) F.ι = mFst := by
              rw [← Category.assoc, hmPx_fst, hmP_fst]
            have hLiftFst : liftS s ≫ mFst =
                s.fst ≫ pullback.fst (arrowTargetPullbackSource F.ι) x ≫ pullback.fst (arrowEndpoint C 1) F.ι :=
              pullback.lift_fst _ _ _
            change m ≫ mFst = liftS s ≫ mFst
            rw [hLiftFst, ← h1, Category.assoc, hFst]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
  have hIsoM : M ≅ pullback qx (finalVertexPoint ht) := hMpb.isoPullback
  have : (pullback qx (finalVertexPoint ht)).KanComplex := kanComplex_of_iso hIsoM
  -- `M = cylinderMappingFiber xv t` is weakly contractible since `t` is final in `C`!
  have hRMTriv : trivialKanFibrations (terminal.from (rightMappingSpace xv t)) :=
    (trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace _).1
      ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 ht) xv
  have : (rightMappingSpace xv t).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
  have : (LeanFormalizations.Quasicategories.rightMappingSpace xv t).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex xv t
  have hRMInv : HasSimplicialHomotopyInverse (terminal.from (rightMappingSpace xv t)) :=
    (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse _).1 hRMTriv
  have hMWeq : HasSimplicialHomotopyInverse
      ((rightMappingSpaceIso xv t).hom ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber xv t) :=
    hasSimplicialHomotopyInverse_comp_v (hasSimplicialHomotopyInverse_of_isIso_v _)
      (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber xv t)
  have hMInv : HasSimplicialHomotopyInverse (terminal.from M) :=
    hasSimplicialHomotopyInverse_of_comp_left_v hMWeq
      (by rw [show ((rightMappingSpaceIso xv t).hom ≫
            LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber xv t) ≫
            terminal.from M = terminal.from (rightMappingSpace xv t) from terminalIsTerminal.hom_ext _ _]
          exact hRMInv)
  have hFstInv : HasSimplicialHomotopyInverse (pullback.fst qx (finalVertexPoint ht)) :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 hFstCat
  have hPbInv : HasSimplicialHomotopyInverse (terminal.from (pullback qx (finalVertexPoint ht))) :=
    hasSimplicialHomotopyInverse_of_comp_left_v (hasSimplicialHomotopyInverse_of_isIso_v hIsoM.hom)
      (by rw [show hIsoM.hom ≫ terminal.from _ = terminal.from M from terminalIsTerminal.hom_ext _ _]
          exact hMInv)
  exact hasSimplicialHomotopyInverse_of_comp_left_v hFstInv
    (by rw [show pullback.fst qx (finalVertexPoint ht) ≫ terminal.from Px =
          terminal.from (pullback qx (finalVertexPoint ht)) from terminalIsTerminal.hom_ext _ _]
        exact hPbInv)

private def vertexSubcomplexFiberIso {S E K : SSet.{v}} (p : E ⟶ S) (P : E _⦋0⦌ → Prop)
    (s : (Δ[0] : SSet.{v}) ⟶ S) (e : pullback p s ≅ K) (Q : K _⦋0⦌ → Prop)
    (hMatch : ∀ v : (pullback p s) _⦋0⦌, P ((pullback.fst p s).app (op ⦋0⦌) v) ↔ Q (e.hom.app (op ⦋0⦌) v)) :
    pullback ((vertexSubcomplex E P).ι ≫ p) s ≅ (vertexSubcomplex K Q : SSet.{v}) := by
  let homF : pullback ((vertexSubcomplex E P).ι ≫ p) s ⟶ (vertexSubcomplex K Q : SSet.{v}) :=
    Subcomplex.lift
      (pullback.lift (pullback.fst _ s ≫ (vertexSubcomplex E P).ι) (pullback.snd _ s)
        (by rw [Category.assoc]; exact pullback.condition) ≫ e.hom)
      (by
        rintro ⟨n⟩ _ ⟨σ, rfl⟩ k
        let pbMap := pullback.lift (f := p) (g := s)
          (pullback.fst ((vertexSubcomplex E P).ι ≫ p) s ≫ (vertexSubcomplex E P).ι)
          (pullback.snd ((vertexSubcomplex E P).ι ≫ p) s)
          (by rw [Category.assoc]; exact pullback.condition)
        let v := pbMap.app (op ⦋0⦌) ((pullback ((vertexSubcomplex E P).ι ≫ p) s).map k.op σ)
        have hNat := NatTrans.naturality_apply (pbMap ≫ e.hom) k.op σ
        change Q (K.map k.op ((pbMap ≫ e.hom).app (op n) σ))
        rw [← hNat]
        apply (hMatch v).1
        have hv : (pullback.fst p s).app (op ⦋0⦌) v =
            ((pullback.fst ((vertexSubcomplex E P).ι ≫ p) s).app (op ⦋0⦌)
              ((pullback ((vertexSubcomplex E P).ι ≫ p) s).map k.op σ)).1 := by
          have hL := ConcreteCategory.congr_hom (NatTrans.congr_app
            (pullback.lift_fst (f := p) (g := s)
              (pullback.fst ((vertexSubcomplex E P).ι ≫ p) s ≫ (vertexSubcomplex E P).ι)
              (pullback.snd ((vertexSubcomplex E P).ι ≫ p) s)
              (by rw [Category.assoc]; exact pullback.condition)) (op ⦋0⦌))
            ((pullback ((vertexSubcomplex E P).ι ≫ p) s).map k.op σ)
          exact hL
        rw [hv]
        exact mem_vertexSubcomplex_zero_iff.1 ((pullback.fst ((vertexSubcomplex E P).ι ≫ p) s).app (op ⦋0⦌)
          ((pullback ((vertexSubcomplex E P).ι ≫ p) s).map k.op σ)).property)
  let invF : (vertexSubcomplex K Q : SSet.{v}) ⟶ pullback ((vertexSubcomplex E P).ι ≫ p) s :=
    pullback.lift
      (Subcomplex.lift ((vertexSubcomplex K Q).ι ≫ e.inv ≫ pullback.fst p s) (by
        rintro ⟨n⟩ _ ⟨⟨σ, hQ⟩, rfl⟩ k
        have hNat := NatTrans.naturality_apply ((vertexSubcomplex K Q).ι ≫ e.inv ≫ pullback.fst p s)
          k.op ⟨σ, hQ⟩
        change P (E.map k.op (((vertexSubcomplex K Q).ι ≫ e.inv ≫ pullback.fst p s).app (op n) ⟨σ, hQ⟩))
        rw [← hNat]
        apply (hMatch (e.inv.app (op ⦋0⦌) (K.map k.op σ))).2
        have hCancel : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (K.map k.op σ)) = K.map k.op σ :=
          ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _
        rw [hCancel]; exact hQ k))
      ((vertexSubcomplex K Q).ι ≫ e.inv ≫ pullback.snd p s)
      (by
        rw [Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc, pullback.condition,
          Category.assoc, Category.assoc])
  refine { hom := homF, inv := invF, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply pullback.hom_ext
    · apply (cancel_mono (vertexSubcomplex E P).ι).1
      rw [Category.assoc, Category.id_comp, Category.assoc]
      have h1 : invF ≫ pullback.fst ((vertexSubcomplex E P).ι ≫ p) s ≫ (vertexSubcomplex E P).ι =
          (vertexSubcomplex K Q).ι ≫ e.inv ≫ pullback.fst p s := by
        rw [← Category.assoc, pullback.lift_fst, Subcomplex.lift_ι]
      rw [h1, ← Category.assoc, ← Category.assoc, Subcomplex.lift_ι, Category.assoc, Category.assoc,
        Iso.hom_inv_id_assoc, pullback.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply (cancel_mono (vertexSubcomplex K Q).ι).1
    rw [Category.assoc, Category.id_comp, Subcomplex.lift_ι, ← Category.assoc]
    apply (cancel_mono e.inv).1
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst_assoc, Subcomplex.lift_ι]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem rightFibrationPointwiseEquivalence_arrowFinal_to_point :
    RightFibrationPointwiseEquivalence lTopArrowFinalEvalZero.{u} := by
  intro s
  let Z' := lTopOverInitialMarked.{u}
  let W' := pullback Z'.hom.hom s
  have : (Δ[0] : SSet.{u + 2}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hZ' := (MarkedSSet.rlp_markedAnodyne_toSharp_iff Z'.left Z'.hom.hom).1 rlp_lTopOverInitialMarked.{u}
  have : InnerFibration Z'.hom.hom := hZ'.1.innerFibration
  have : W'.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z'.hom.hom s)
  have : (pullback lTopArrowFinalOverInitialProj.{u} s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ rightFibrations_lTopArrowFinalOverInitialProj.{u} s
  have : (pullback (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) Z') s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _
      (MarkedSSet.rightFibrations_coefficientProjection _ _ rlp_lTopOverInitialMarked.{u}) s
  have hFin : ∃ o', IsFinal W' o' := (lTopOverInitialFiber_final_iff_initial s).1
  let F := fullSubcategory W' (stronglyFinal W')
  let A := arrowTargetPullback F.ι
  let pA : A ⟶ W' := arrowTargetPullbackSource F.ι
  have hTrivA : trivialKanFibrations pA := trivialKanFibrations_arrowTargetFinalSource hFin
  have hRlpA : (MorphismProperty.monomorphisms SSet.{u + 2}).rlp pA :=
    trivialKanFibrations_eq_rlp_monomorphisms ▸ hTrivA
  have hCatA : SSet.categoricalEquivalences pA :=
    categoricalEquivalence_of_rlp_monomorphisms hRlpA
  have hRF_A : rightFibrations pA := by
    rintro _ _ _ @⟨n, i, _⟩
    exact hRlpA _ (MorphismProperty.monomorphisms.infer_property _)
  have : InnerFibration pA := ((isRightFibration_iff_rightFibrations _).2 hRF_A).innerFibration
  have : A.Quasicategory := quasicategory_of_innerFibration pA
  have hCoreA : HasSimplicialHomotopyInverse (SSet.equivalenceCoreMap pA) :=
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hCatA
  let V := vertexSubcomplex (SSet.equivalenceCore ((ihom (Δ[1] : SSet.{u + 2})).obj W') : SSet.{u + 2})
    (fun x ↦ stronglyFinal W' (HomotopyCategory.mk ((arrowEndpoint W' 1).app (op ⦋0⦌) x.1)))
  let isoFib1 := coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z' rlp_lTopOverInitialMarked.{u} s
  let isoFib0 := coefficientFiberCoreIso (Δ[0] : SSet.{u + 2}) Z' rlp_lTopOverInitialMarked.{u} s
  let isoCoreA := equivalenceCoreArrowTargetPullbackIso (C := W') (stronglyFinal W')
  have hMatch : ∀ v : (pullback (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z') s) _⦋0⦌,
      isArrowFinalOverInitialVertex.{u} ((pullback.fst _ s).app (op ⦋0⦌) v) ↔
        stronglyFinal W' (HomotopyCategory.mk
          ((arrowEndpoint W' 1).app (op ⦋0⦌) (isoFib1.hom.app (op ⦋0⦌) v).1)) := by
    intro v
    rw [stronglyFinal_iff_isFinal]
    let v0 := (pullback.fst (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z') s).app (op ⦋0⦌) v
    have hsEq : SSet.const (X := (Δ[0] : SSet.{u + 2}))
        ((MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z').app (op ⦋0⦌) v0) = s := by
      have h := congrArg (SSet.yonedaEquiv.symm v ≫ ·)
        (pullback.condition (f := MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z') (g := s))
      have h1 : SSet.yonedaEquiv.symm v ≫ pullback.snd _ s = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc (SSet.yonedaEquiv.symm v) (pullback.snd _ s), h1, Category.id_comp] at h
      have h2 : SSet.yonedaEquiv.symm v ≫
          pullback.fst (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z') s =
          SSet.const v0 := by
        rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
      rw [← Category.assoc (SSet.yonedaEquiv.symm v), h2] at h
      exact (SSet.const_comp _ _).symm.trans h
    have hGen : ∀ (t : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)
        (w : (pullback (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z') t) _⦋0⦌)
        (hw0 : (pullback.fst (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z') t).app (op ⦋0⦌) w = v0)
        (ht : SSet.const (X := (Δ[0] : SSet.{u + 2}))
          ((MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z').app (op ⦋0⦌) v0) = t),
        isArrowFinalOverInitialVertex.{u} v0 ↔
          IsFinal (pullback Z'.hom.hom t)
            ((arrowEndpoint (pullback Z'.hom.hom t) 1).app (op ⦋0⦌)
              ((coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z' rlp_lTopOverInitialMarked.{u} t).hom.app (op ⦋0⦌) w).1) := by
      rintro _ w hw0 rfl
      have hEqV : w = SSet.yonedaEquiv (pullback.lift (SSet.const v0) (𝟙 Δ[0]) (by
          rw [SSet.const_comp, Category.id_comp])) := by
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        apply pullback.hom_ext
        · rw [pullback.lift_fst, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, hw0]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hV : ((coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z' rlp_lTopOverInitialMarked.{u} _).hom.app (op ⦋0⦌) w).1 =
          functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) _
            (coefficientVertexFunctor rlp_lTopOverInitialMarked.{u} v0) := by
        rw [hEqV]
        exact (functionSpaceVertexEquiv_coefficientVertexFunctor rlp_lTopOverInitialMarked.{u} v0).symm
      have hEval : (arrowEndpoint _ 1).app (op ⦋0⦌)
            ((coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z' rlp_lTopOverInitialMarked.{u} _).hom.app (op ⦋0⦌) w).1 =
          (coefficientVertexFunctor rlp_lTopOverInitialMarked.{u} v0).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 1) := by
        rw [hV]
        exact evalAtVertex_app_functionSpaceVertexEquiv _ (stdSimplex.obj₀Equiv.symm 1)
      rw [hEval]; rfl
    exact hGen s v rfl hsEq
  let fibSubIso : pullback lTopArrowFinalOverInitialProj.{u} s ≅ (V : SSet.{u + 2}) :=
    vertexSubcomplexFiberIso (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z')
      isArrowFinalOverInitialVertex.{u} s isoFib1 _ hMatch
  have hSq : isoCoreA.hom ≫ fibSubIso.inv ≫
      ((Over.pullback s).map lTopArrowFinalEvalZero.{u}).left ≫
      isoFib0.hom ≫ SSet.equivalenceCoreMap (pointCotensorNatIso.hom.app W') =
      SSet.equivalenceCoreMap pA := by
    apply (cancel_mono (SSet.equivalenceCore W').ι).1
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, SSet.equivalenceCoreMap_ι,
      SSet.equivalenceCoreMap_ι]
    have hPre := coefficientFiberCoreIso_natural_pre (stdSimplex.δ (1 : Fin 2)) Z'
      rlp_lTopOverInitialMarked.{u} s
    have hL : fibSubIso.inv ≫ ((Over.pullback s).map lTopArrowFinalEvalZero.{u}).left =
        V.ι ≫ isoFib1.inv ≫
          ((Over.pullback s).map (coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) Z')).left := by
      apply pullback.hom_ext
      · change (fibSubIso.inv ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ =
          (V.ι ≫ isoFib1.inv ≫ pullback.lift _ _ _) ≫ pullback.fst _ _
        rw [Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc, pullback.lift_fst,
          ← Category.assoc fibSubIso.inv]
        have hInvFst : fibSubIso.inv ≫ pullback.fst lTopArrowFinalOverInitialProj.{u} s =
            Subcomplex.lift (V.ι ≫ isoFib1.inv ≫
              pullback.fst (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z') s) _ :=
          pullback.lift_fst _ _ _
        change (fibSubIso.inv ≫ pullback.fst lTopArrowFinalOverInitialProj.{u} s) ≫
          lTopArrowFinalOverInitialSub.{u}.ι ≫
            (coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) Z').left = _
        rw [hInvFst, ← Category.assoc (Subcomplex.lift _ _), Subcomplex.lift_ι]
        simp only [Category.assoc]; rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc fibSubIso.inv, hL, Category.assoc V.ι, Category.assoc isoFib1.inv,
      ← Category.assoc _ isoFib0.hom, hPre, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc isoCoreA.hom V.ι, equivalenceCoreArrowTargetPullbackIso_hom_ι,
      SSet.equivalenceCoreMap_ι_assoc, SSet.equivalenceCoreMap_ι_assoc]
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
        ((ihom (Δ[1] : SSet.{u + 2})).obj W') ⟶ Δ[0]) ≫ stdSimplex.δ (1 : Fin 2) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [SSet.const_comp]; congr 1
    have h' := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 0) (𝟙 ((ihom (Δ[1] : SSet.{u + 2})).obj W'))
    rw [Category.id_comp, ← h0] at h'
    have hPre0 : (pre (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1])).app W' ≫
        pointCotensorNatIso.hom.app W' = arrowEndpoint W' 0 := by
      refine Eq.trans ?_ h'.symm
      rw [pointCotensorNatIso_hom_app]
      apply Eq.trans (b := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        Δ[0] ◁ (pre (stdSimplex.δ (1 : Fin 2))).app W' ≫ (ihom.ev Δ[0]).app W')
      · rw [CartesianMonoidalCategory.lift_whiskerLeft_assoc, ← Category.assoc,
          CartesianMonoidalCategory.comp_lift, Category.id_comp, Category.comp_id, SSet.comp_const]
      · rw [id_tensor_pre_app_comp_ev, CartesianMonoidalCategory.lift_whiskerRight_assoc]
        rfl
    rw [hPre0]
  have : (SSet.equivalenceCore A : SSet.{u + 2}).KanComplex := equivalenceCore_kanComplex A
  have : (SSet.equivalenceCore W' : SSet.{u + 2}).KanComplex := equivalenceCore_kanComplex W'
  have : ((𝟭 SSet.{u + 2}).obj W').Quasicategory := inferInstanceAs W'.Quasicategory
  have : (SSet.equivalenceCore ((𝟭 SSet.{u + 2}).obj W') : SSet.{u + 2}).KanComplex :=
    equivalenceCore_kanComplex ((𝟭 SSet.{u + 2}).obj W')
  have : (SSet.equivalenceCore ((ihom (Δ[0] : SSet.{u + 2})).obj W') : SSet.{u + 2}).KanComplex :=
    equivalenceCore_kanComplex _
  have : (V : SSet.{u + 2}).KanComplex := kanComplex_of_iso isoCoreA
  have : (pullback (Over.mk lTopArrowFinalOverInitialProj.{u}).hom s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ rightFibrations_lTopArrowFinalOverInitialProj.{u} s
  have : ((Over.pullback s).obj (Over.mk lTopArrowFinalOverInitialProj.{u})).left.KanComplex :=
    kanComplex_pullback_of_rightFibrations _ rightFibrations_lTopArrowFinalOverInitialProj.{u} s
  have : (pullback (Over.mk (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2})
      lTopOverInitialMarked.{u})).hom s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _
      (MarkedSSet.rightFibrations_coefficientProjection _ _ rlp_lTopOverInitialMarked.{u}) s
  have : IsIso (SSet.equivalenceCoreMap (pointCotensorNatIso.hom.app W')) :=
    inferInstanceAs (IsIso (SSet.equivalenceCoreFunctor.map (pointCotensorNatIso.hom.app W')))
  have h1 : HasSimplicialHomotopyInverse (isoCoreA.hom ≫ fibSubIso.inv) :=
    hasSimplicialHomotopyInverse_of_isIso_v _
  have h2 : HasSimplicialHomotopyInverse (isoFib0.hom ≫
      SSet.equivalenceCoreMap (pointCotensorNatIso.hom.app W')) :=
    hasSimplicialHomotopyInverse_of_isIso_v _
  have h3 : HasSimplicialHomotopyInverse
      (((Over.pullback s).map lTopArrowFinalEvalZero.{u}).left ≫
        (isoFib0.hom ≫ SSet.equivalenceCoreMap (pointCotensorNatIso.hom.app W'))) :=
    hasSimplicialHomotopyInverse_of_comp_left_v h1 (by simpa [Category.assoc] using hSq.symm ▸ hCoreA)
  exact hasSimplicialHomotopyInverse_of_comp_right_v h2 h3

theorem rightFibrationPointwiseEquivalence_arrowFinal_to_arrowInitial :
    RightFibrationPointwiseEquivalence lTopArrowFinalToArrowInitial.{u} := by
  intro s
  let Z := lTopMarkedFibration.{u}
  let Z' := lTopOverInitialMarked.{u}
  let W := pullback Z.hom.hom s
  let W' := pullback Z'.hom.hom s
  let r_s := lTopOverInitialFiberMap s
  have hCart := isCartesianFibration_lTopMarkedFibration.{u}
  have : InnerFibration Z.hom.hom := hCart.innerFibration
  have : W.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z.hom.hom s)
  have : W.op.Quasicategory := quasicategory_op
  have hRF := isRightFibration_lTopOverInitialFiberMap s
  have : InnerFibration r_s := hRF.innerFibration
  have : W'.Quasicategory := quasicategory_of_innerFibration r_s
  have : (Δ[0] : SSet.{u + 2}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : (pullback lTopArrowFinalOverInitialProj.{u} s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ rightFibrations_lTopArrowFinalOverInitialProj.{u} s
  have : (pullback lTopArrowInitialProj.{u} s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ rightFibrations_lTopArrowInitialProj.{u} s
  obtain ⟨⟨o', ho'⟩, hFinIff⟩ := lTopOverInitialFiber_final_iff_initial s
  let stronglyInitW : ObjectProperty W.HomotopyCategory :=
    fun x ↦ stronglyFinal W.op (HomotopyCategory.mk (SSet.opObjEquiv.symm (HomotopyCategory.objEquiv x)))
  have hStronglyInit_iff : ∀ x : W _⦋0⦌, stronglyInitW (HomotopyCategory.mk x) ↔ IsInitial W x := by
    intro x
    dsimp only [stronglyInitW]
    rw [isInitial_iff_isFinal_op, stronglyFinal_iff_isFinal]
    rfl
  let F' := fullSubcategory W' (stronglyFinal W')
  let F := fullSubcategory W stronglyInitW
  let A' : SSet.{u + 2} := arrowTargetPullback F'.ι
  let A : SSet.{u + 2} := arrowTargetPullback F.ι
  let rF : (F' : SSet.{u + 2}) ⟶ (F : SSet.{u + 2}) := Subcomplex.lift (F'.ι ≫ r_s) (by
    rintro ⟨n⟩ _ ⟨⟨σ, hσ⟩, rfl⟩ k
    have hNat := NatTrans.naturality_apply r_s k.op σ
    change stronglyInitW (HomotopyCategory.mk (W.map k.op (r_s.app (op n) σ)))
    rw [← hNat, hStronglyInit_iff, ← hFinIff]
    exact (stronglyFinal_iff_isFinal _).1 (hσ k))
  have hPbF : IsPullback F'.ι rF r_s F.ι := by
    refine ⟨⟨(Subcomplex.lift_ι _ _).symm⟩, ⟨PullbackCone.IsLimit.mk _
      (fun c ↦ Subcomplex.lift c.fst (by
        rintro ⟨n⟩ _ ⟨σ, rfl⟩ k
        have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app c.condition (op ⦋0⦌))
          (c.pt.map k.op σ)
        have hNat := NatTrans.naturality_apply c.fst k.op σ
        change stronglyFinal W' (HomotopyCategory.mk (W'.map k.op (c.fst.app (op n) σ)))
        rw [← hNat]
        refine (stronglyFinal_iff_isFinal _).2 ((hFinIff _).2 ?_)
        have hEq : r_s.app (op ⦋0⦌) (c.fst.app (op ⦋0⦌) (c.pt.map k.op σ)) =
            (c.snd.app (op ⦋0⦌) (c.pt.map k.op σ)).val := hcond
        change IsInitial W (r_s.app (op ⦋0⦌) (c.fst.app (op ⦋0⦌) (c.pt.map k.op σ)))
        rw [hEq, ← hStronglyInit_iff]
        simpa using (c.snd.app (op ⦋0⦌) (c.pt.map k.op σ)).property (𝟙 ⦋0⦌)))
      (fun c ↦ Subcomplex.lift_ι _ _)
      (fun c ↦ by
        apply (cancel_mono F.ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
        exact c.condition)
      (fun c m h1 _ ↦ by
        apply (cancel_mono F'.ι).1
        rw [Subcomplex.lift_ι]; exact h1)⟩⟩
  have hRF_rF : IsRightFibration rF :=
    (isRightFibration_iff_rightFibrations rF).2
      (rightFibrations.of_isPullback hPbF ((isRightFibration_iff_rightFibrations r_s).1 hRF))
  have hF'Cont := fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk o', (stronglyFinal_iff_isFinal _).2 ho'⟩
  have : (F' : SSet.{u + 2}).KanComplex := hF'Cont.1
  -- `F ≅ (fullSubcategory W.op (stronglyFinal W.op)).op` is ALSO a contractible Kan complex!
  let Fop : SSet.{u + 2} := fullSubcategory W.op (stronglyFinal W.op)
  have hFopCont := fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk (SSet.opObjEquiv.symm (r_s.app (op ⦋0⦌) o')),
      (stronglyFinal_iff_isFinal _).2 ((isInitial_iff_isFinal_op _).1 ((hFinIff o').1 ho'))⟩
  have : Fop.KanComplex := hFopCont.1
  have hFisoOp : (F : SSet.{u + 2}) ≅ Fop.op := by
    refine {
      hom :=
        { app := fun ⟨n⟩ ↦ ↾fun ⟨σ, hσ⟩ ↦
            ⟨SSet.opObjEquiv.symm σ, fun k ↦ by
              have hNat : W.op.map k.op (SSet.opObjEquiv.symm σ) =
                  SSet.opObjEquiv.symm (W.map (SimplexCategory.rev.map k).op σ) := rfl
              rw [hNat]
              exact hσ (SimplexCategory.rev.map k)⟩
          naturality := fun ⟨n⟩ ⟨m⟩ f ↦ by
            apply ConcreteCategory.hom_ext; rintro ⟨σ, hσ⟩; apply Subtype.ext
            change SSet.opObjEquiv.symm (W.map f σ) =
              SSet.opObjEquiv.symm (W.map (SimplexCategory.rev.map (SimplexCategory.rev.map f.unop)).op σ)
            rw [SimplexCategory.rev_map_rev_map]; rfl }
      inv :=
        { app := fun ⟨n⟩ ↦ ↾fun ⟨σ, hσ⟩ ↦
            ⟨SSet.opObjEquiv σ, fun k ↦ by
              have hRev : SimplexCategory.rev.map (SimplexCategory.rev.map k) = k :=
                SimplexCategory.rev_map_rev_map k
              have h1 := hσ (SimplexCategory.rev.map k)
              change stronglyFinal W.op (HomotopyCategory.mk (SSet.opObjEquiv.symm (W.map k.op (SSet.opObjEquiv σ))))
              have hNat : W.op.map (SimplexCategory.rev.map k).op σ =
                  SSet.opObjEquiv.symm (W.map k.op (SSet.opObjEquiv σ)) := by
                change SSet.opObjEquiv.symm (W.map (SimplexCategory.rev.map (SimplexCategory.rev.map k)).op
                  (SSet.opObjEquiv σ)) = _
                rw [hRev]
              rwa [hNat] at h1⟩
          naturality := fun ⟨n⟩ ⟨m⟩ f ↦ by
            apply ConcreteCategory.hom_ext; rintro ⟨σ, hσ⟩; apply Subtype.ext
            change W.map (SimplexCategory.rev.map (SimplexCategory.rev.map f.unop)).op (SSet.opObjEquiv σ) =
              W.map f (SSet.opObjEquiv σ)
            rw [SimplexCategory.rev_map_rev_map]; rfl }
      hom_inv_id := by
        apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; rintro ⟨σ, hσ⟩
        apply Subtype.ext; exact Equiv.apply_symm_apply SSet.opObjEquiv σ
      inv_hom_id := by
        apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; rintro ⟨σ, hσ⟩
        apply Subtype.ext; exact Equiv.symm_apply_apply SSet.opObjEquiv σ }
  have : Fop.op.KanComplex := kanComplex_op
  have : (F : SSet.{u + 2}).KanComplex := kanComplex_of_iso hFisoOp.symm
  have hFTriv : trivialKanFibrations (terminal.from (F : SSet.{u + 2})) := by
    have hOpTriv : trivialKanFibrations (SSet.opFunctor.map (terminal.from Fop)) := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms]
      exact (LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff _).2
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hFopCont.2)
    let eTerm : (⊤_ SSet.{u + 2}).op ≅ ⊤_ SSet.{u + 2} :=
      (SSet.opFunctor.mapIso (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal)).symm ≪≫
        stdSimplex.opIso ⦋0⦌ ≪≫ stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
    have hEq : terminal.from (F : SSet.{u + 2}) =
        hFisoOp.hom ≫ SSet.opFunctor.map (terminal.from Fop) ≫ eTerm.hom :=
      terminalIsTerminal.hom_ext _ _
    rw [hEq, trivialKanFibrations_eq_rlp_monomorphisms]
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
      (MorphismProperty.comp_mem _ _ _ (trivialKanFibrations_eq_rlp_monomorphisms ▸ hOpTriv)
        (MorphismProperty.of_isIso _ _))
  have hTriv_rF : trivialKanFibrations rF :=
    trivialKanFibrations_of_isRightFibration_contractibleKan hRF_rF hF'Cont.2 hFTriv
  -- Now form the induced map `fA : A' ⟶ A` and factor it as two trivial Kan fibrations!
  let fA : A' ⟶ A :=
    pullback.lift (pullback.fst (arrowEndpoint W' 1) F'.ι ≫ (ihom (Δ[1] : SSet.{u + 2})).map r_s)
      (pullback.snd (arrowEndpoint W' 1) F'.ι ≫ rF)
      (by
        rw [Category.assoc, arrowEndpoint_postcomp, ← Category.assoc, pullback.condition,
          Category.assoc, Category.assoc, Subcomplex.lift_ι])
  have hTriv_fA : trivialKanFibrations fA := by
    let M1 := pullback (arrowEndpoint W 1) (F'.ι ≫ r_s)
    let g1 : A' ⟶ M1 :=
      pullback.lift (pullback.fst _ _ ≫ (ihom (Δ[1] : SSet.{u + 2})).map r_s)
        (pullback.snd _ _)
        (by rw [Category.assoc, arrowEndpoint_postcomp, ← Category.assoc, pullback.condition, Category.assoc])
    let g2 : M1 ⟶ A :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ rF)
        (by rw [Category.assoc, Subcomplex.lift_ι]; exact pullback.condition)
    have hComp : fA = g1 ≫ g2 := by
      apply pullback.hom_ext <;> simp [fA, g1, g2]
    let u1 : M1 ⟶ pullback (arrowEndpoint W 1) r_s :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ F'.ι)
        (by rw [Category.assoc]; exact pullback.condition)
    let u2 : (ihom (Δ[1] : SSet.{u + 2})).obj W' ⟶ pullback (arrowEndpoint W 1) r_s :=
      pullback.lift ((ihom (Δ[1] : SSet.{u + 2})).map r_s) (arrowEndpoint W' 1)
        (arrowEndpoint_postcomp 1 r_s)
    have hPb1 : IsPullback g1 (pullback.fst _ F'.ι) u1 u2 := by
      refine ⟨⟨by
        apply pullback.hom_ext
        · simp [g1, u1, u2]
        · simp [g1, u1, u2, pullback.condition]⟩, ⟨PullbackCone.IsLimit.mk _
        (fun c ↦ pullback.lift c.snd (c.fst ≫ pullback.snd _ _) (by
          have h1 : (c.fst ≫ u1) ≫ pullback.snd (arrowEndpoint W 1) r_s =
              c.fst ≫ pullback.snd (arrowEndpoint W 1) (F'.ι ≫ r_s) ≫ F'.ι := by
            rw [Category.assoc, pullback.lift_snd]
          have h2 : (c.snd ≫ u2) ≫ pullback.snd (arrowEndpoint W 1) r_s =
              c.snd ≫ arrowEndpoint W' 1 := by
            rw [Category.assoc, pullback.lift_snd]
          exact h2.symm.trans ((congrArg (· ≫ pullback.snd (arrowEndpoint W 1) r_s) c.condition).symm.trans h1)))
        (fun c ↦ by
          apply pullback.hom_ext
          · have h1 : (c.fst ≫ u1) ≫ pullback.fst (arrowEndpoint W 1) r_s =
                c.fst ≫ pullback.fst (arrowEndpoint W 1) (F'.ι ≫ r_s) := by
              rw [Category.assoc, pullback.lift_fst]
            have h2 : (c.snd ≫ u2) ≫ pullback.fst (arrowEndpoint W 1) r_s =
                c.snd ≫ (ihom (Δ[1] : SSet.{u + 2})).map r_s := by
              rw [Category.assoc, pullback.lift_fst]
            have hEq : c.snd ≫ (ihom (Δ[1] : SSet.{u + 2})).map r_s =
                c.fst ≫ pullback.fst (arrowEndpoint W 1) (F'.ι ≫ r_s) :=
              h2.symm.trans ((congrArg (· ≫ pullback.fst (arrowEndpoint W 1) r_s) c.condition).symm.trans h1)
            dsimp only [g1]
            rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hEq]
          · simp [g1])
        (fun c ↦ pullback.lift_fst _ _ _)
        (fun c m h1 h2 ↦ by
          apply pullback.hom_ext
          · rw [h2, pullback.lift_fst]
          · calc m ≫ pullback.snd (arrowEndpoint W' 1) F'.ι
                = m ≫ g1 ≫ pullback.snd (arrowEndpoint W 1) (F'.ι ≫ r_s) := by
                    dsimp only [g1]; rw [pullback.lift_snd]
              _ = (m ≫ g1) ≫ pullback.snd (arrowEndpoint W 1) (F'.ι ≫ r_s) := (Category.assoc _ _ _).symm
              _ = c.fst ≫ pullback.snd (arrowEndpoint W 1) (F'.ι ≫ r_s) := by rw [h1]
              _ = pullback.lift _ _ _ ≫ pullback.snd (arrowEndpoint W' 1) F'.ι :=
                    (pullback.lift_snd _ _ _).symm)⟩⟩
    have hPb2 : IsPullback g2 (pullback.snd _ _) (pullback.snd (arrowEndpoint W 1) F.ι) rF :=
      IsPullback.of_right
        (by
          have hSub : rF ≫ F.ι = F'.ι ≫ r_s := Subcomplex.lift_ι _ _
          have hFst : g2 ≫ pullback.fst (arrowEndpoint W 1) F.ι =
              pullback.fst (arrowEndpoint W 1) (F'.ι ≫ r_s) := pullback.lift_fst _ _ _
          rw [hFst, hSub]
          exact IsPullback.of_hasPullback (arrowEndpoint W 1) (F'.ι ≫ r_s))
        (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback (arrowEndpoint W 1) F.ι)
    have hTriv1 : trivialKanFibrations g1 := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms]
      exact (MorphismProperty.monomorphisms SSet.{u + 2}).rlp.of_isPullback hPb1.flip
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hRF.trivialKanFibrations_arrows)
    have hTriv2 : trivialKanFibrations g2 := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms]
      exact (MorphismProperty.monomorphisms SSet.{u + 2}).rlp.of_isPullback hPb2.flip
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTriv_rF)
    rw [hComp, trivialKanFibrations_eq_rlp_monomorphisms]
    exact MorphismProperty.comp_mem _ _ _
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTriv1)
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTriv2)
  have hCat_fA : SSet.categoricalEquivalences fA :=
    categoricalEquivalence_of_rlp_monomorphisms (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTriv_fA)
  -- `A'` and `A` are quasicategories (pullbacks of full subcategories along the inner fibration `arrowEndpoint _ 1`)!
  have : InnerFibration (arrowEndpoint W' 1) := arrowTarget_innerFibration
  have : InnerFibration (arrowEndpoint W 1) := arrowTarget_innerFibration
  have : (F' : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  have : (F : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  have : A'.Quasicategory := quasicategory_of_innerFibration (pullback.snd (arrowEndpoint W' 1) F'.ι)
  have : A.Quasicategory := quasicategory_of_innerFibration (pullback.snd (arrowEndpoint W 1) F.ι)
  have hCore_fA : HasSimplicialHomotopyInverse (SSet.equivalenceCoreMap fA) :=
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hCat_fA
  -- Now transport `SSet.equivalenceCoreMap fA` to the fiber map of `lTopArrowFinalToArrowInitial`!
  let V' := vertexSubcomplex (SSet.equivalenceCore ((ihom (Δ[1] : SSet.{u + 2})).obj W') : SSet.{u + 2})
    (fun x ↦ stronglyFinal W' (HomotopyCategory.mk ((arrowEndpoint W' 1).app (op ⦋0⦌) x.1)))
  let V := vertexSubcomplex (SSet.equivalenceCore ((ihom (Δ[1] : SSet.{u + 2})).obj W) : SSet.{u + 2})
    (fun x ↦ stronglyInitW (HomotopyCategory.mk ((arrowEndpoint W 1).app (op ⦋0⦌) x.1)))
  let isoFib' := coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z' rlp_lTopOverInitialMarked.{u} s
  let isoFib := coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z rlp_lTopMarkedFibration.{u} s
  let isoCoreA' := equivalenceCoreArrowTargetPullbackIso (C := W') (stronglyFinal W')
  let isoCoreA := equivalenceCoreArrowTargetPullbackIso (C := W) stronglyInitW
  -- Helper to identify the two vertex-subcomplex fibers:
  have hMatch' : ∀ v : (pullback (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z') s) _⦋0⦌,
      isArrowFinalOverInitialVertex.{u} ((pullback.fst _ s).app (op ⦋0⦌) v) ↔
        stronglyFinal W' (HomotopyCategory.mk
          ((arrowEndpoint W' 1).app (op ⦋0⦌) (isoFib'.hom.app (op ⦋0⦌) v).1)) := by
    intro v
    rw [stronglyFinal_iff_isFinal]
    let v0 := (pullback.fst (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z') s).app (op ⦋0⦌) v
    have hsEq : SSet.const (X := (Δ[0] : SSet.{u + 2}))
        ((MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z').app (op ⦋0⦌) v0) = s := by
      have h := congrArg (SSet.yonedaEquiv.symm v ≫ ·)
        (pullback.condition (f := MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z') (g := s))
      have h1 : SSet.yonedaEquiv.symm v ≫ pullback.snd _ s = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc (SSet.yonedaEquiv.symm v) (pullback.snd _ s), h1, Category.id_comp] at h
      have h2 : SSet.yonedaEquiv.symm v ≫
          pullback.fst (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z') s =
          SSet.const v0 := by
        rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
      rw [← Category.assoc (SSet.yonedaEquiv.symm v), h2] at h
      exact (SSet.const_comp _ _).symm.trans h
    have hGen : ∀ (t : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)
        (w : (pullback (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z') t) _⦋0⦌)
        (hw0 : (pullback.fst (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z') t).app (op ⦋0⦌) w = v0)
        (ht : SSet.const (X := (Δ[0] : SSet.{u + 2}))
          ((MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z').app (op ⦋0⦌) v0) = t),
        isArrowFinalOverInitialVertex.{u} v0 ↔
          IsFinal (pullback Z'.hom.hom t)
            ((arrowEndpoint (pullback Z'.hom.hom t) 1).app (op ⦋0⦌)
              ((coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z' rlp_lTopOverInitialMarked.{u} t).hom.app (op ⦋0⦌) w).1) := by
      rintro _ w hw0 rfl
      have hEqV : w = SSet.yonedaEquiv (pullback.lift (SSet.const v0) (𝟙 Δ[0]) (by
          rw [SSet.const_comp, Category.id_comp])) := by
        apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
        apply pullback.hom_ext
        · rw [pullback.lift_fst, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, hw0]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hV : ((coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z' rlp_lTopOverInitialMarked.{u} _).hom.app (op ⦋0⦌) w).1 =
          functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) _
            (coefficientVertexFunctor rlp_lTopOverInitialMarked.{u} v0) := by
        rw [hEqV]; exact (functionSpaceVertexEquiv_coefficientVertexFunctor rlp_lTopOverInitialMarked.{u} v0).symm
      have hEval : (arrowEndpoint _ 1).app (op ⦋0⦌)
            ((coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z' rlp_lTopOverInitialMarked.{u} _).hom.app (op ⦋0⦌) w).1 =
          (coefficientVertexFunctor rlp_lTopOverInitialMarked.{u} v0).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
        rw [hV]
        exact evalAtVertex_app_functionSpaceVertexEquiv _ (stdSimplex.obj₀Equiv.symm 1)
      rw [hEval]; rfl
    exact hGen s v rfl hsEq
  have hMatch : ∀ v : (pullback (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z) s) _⦋0⦌,
      isArrowInitialCoeffVertex.{u} ((pullback.fst _ s).app (op ⦋0⦌) v) ↔
        stronglyInitW (HomotopyCategory.mk
          ((arrowEndpoint W 1).app (op ⦋0⦌) (isoFib.hom.app (op ⦋0⦌) v).1)) := by
    intro v
    rw [hStronglyInit_iff]
    let v0 := (pullback.fst (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z) s).app (op ⦋0⦌) v
    have hsEq : SSet.const (X := (Δ[0] : SSet.{u + 2}))
        ((MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z).app (op ⦋0⦌) v0) = s := by
      have h := congrArg (SSet.yonedaEquiv.symm v ≫ ·)
        (pullback.condition (f := MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z) (g := s))
      have h1 : SSet.yonedaEquiv.symm v ≫ pullback.snd _ s = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc (SSet.yonedaEquiv.symm v) (pullback.snd _ s), h1, Category.id_comp] at h
      have h2 : SSet.yonedaEquiv.symm v ≫
          pullback.fst (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z) s =
          SSet.const v0 := by
        rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
      rw [← Category.assoc (SSet.yonedaEquiv.symm v), h2] at h
      exact (SSet.const_comp _ _).symm.trans h
    have hGen : ∀ (t : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)
        (w : (pullback (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z) t) _⦋0⦌)
        (hw0 : (pullback.fst (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z) t).app (op ⦋0⦌) w = v0)
        (ht : SSet.const (X := (Δ[0] : SSet.{u + 2}))
          ((MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z).app (op ⦋0⦌) v0) = t),
        isArrowInitialCoeffVertex.{u} v0 ↔
          IsInitial (pullback Z.hom.hom t)
            ((arrowEndpoint (pullback Z.hom.hom t) 1).app (op ⦋0⦌)
              ((coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z rlp_lTopMarkedFibration.{u} t).hom.app (op ⦋0⦌) w).1) := by
      rintro _ w hw0 rfl
      have hEqV : w = SSet.yonedaEquiv (pullback.lift (SSet.const v0) (𝟙 Δ[0]) (by
          rw [SSet.const_comp, Category.id_comp])) := by
        apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
        apply pullback.hom_ext
        · rw [pullback.lift_fst, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, hw0]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hV : ((coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z rlp_lTopMarkedFibration.{u} _).hom.app (op ⦋0⦌) w).1 =
          functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) _
            (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v0) := by
        rw [hEqV]; exact (functionSpaceVertexEquiv_coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v0).symm
      have hEval : (arrowEndpoint _ 1).app (op ⦋0⦌)
            ((coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z rlp_lTopMarkedFibration.{u} _).hom.app (op ⦋0⦌) w).1 =
          (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v0).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
        rw [hV]
        exact evalAtVertex_app_functionSpaceVertexEquiv _ (stdSimplex.obj₀Equiv.symm 1)
      rw [hEval]; rfl
    exact hGen s v rfl hsEq
  let fibIso' : pullback lTopArrowFinalOverInitialProj.{u} s ≅ (V' : SSet.{u + 2}) :=
    vertexSubcomplexFiberIso (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z')
      isArrowFinalOverInitialVertex.{u} s isoFib' _ hMatch'
  let fibIso : pullback lTopArrowInitialProj.{u} s ≅ (V : SSet.{u + 2}) :=
    vertexSubcomplexFiberIso (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z)
      isArrowInitialCoeffVertex.{u} s isoFib _ hMatch
  have hSq : isoCoreA'.hom ≫ fibIso'.inv ≫
      ((Over.pullback s).map lTopArrowFinalToArrowInitial.{u}).left ≫
      fibIso.hom ≫ isoCoreA.inv = SSet.equivalenceCoreMap fA := by
    apply (cancel_mono isoCoreA.hom).1
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_mono V.ι).1
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      equivalenceCoreArrowTargetPullbackIso_hom_ι]
    have hCoreComp : SSet.equivalenceCoreMap fA ≫
        SSet.equivalenceCoreMap (pullback.fst (arrowEndpoint W 1) (fullSubcategory W stronglyInitW).ι) =
        SSet.equivalenceCoreMap (fA ≫ pullback.fst (arrowEndpoint W 1) (fullSubcategory W stronglyInitW).ι) :=
      (SSet.equivalenceCoreFunctor.map_comp _ _).symm
    rw [hCoreComp]
    have hPost := coefficientFiberCoreIso_natural_post (Δ[1] : SSet.{u + 2})
      rlp_lTopOverInitialMarked.{u} rlp_lTopMarkedFibration.{u} lTopOverInitialMap.{u} s
    let liftInit : pullback lTopArrowInitialProj.{u} s ⟶
        pullback (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z) s :=
      pullback.lift (pullback.fst lTopArrowInitialProj.{u} s ≫ lTopArrowInitialSub.{u}.ι)
        (pullback.snd lTopArrowInitialProj.{u} s)
        (by rw [Category.assoc]; exact pullback.condition)
    have hF1 : fibIso.hom ≫ V.ι = liftInit ≫ isoFib.hom := by
      dsimp only [fibIso, vertexSubcomplexFiberIso, liftInit]
      exact Subcomplex.lift_ι _ _
    rw [hF1]
    have hLiftComp : fibIso'.inv ≫
        ((Over.pullback s).map lTopArrowFinalToArrowInitial.{u}).left ≫ liftInit =
        V'.ι ≫ isoFib'.inv ≫
          ((Over.pullback s).map (coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u})).left := by
      apply pullback.hom_ext
      · change (fibIso'.inv ≫ pullback.lift _ _ _ ≫ liftInit) ≫ pullback.fst _ _ =
          (V'.ι ≫ isoFib'.inv ≫ pullback.lift _ _ _) ≫ pullback.fst _ _
        dsimp only [liftInit]
        rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc,
          pullback.lift_fst]
        have hW : lTopArrowFinalToArrowInitial.{u}.left ≫ lTopArrowInitialProj.{u} =
            lTopArrowFinalOverInitialProj.{u} := Over.w lTopArrowFinalToArrowInitial.{u}
        have hPb1 : pullback.lift (pullback.fst (Over.mk lTopArrowFinalOverInitialProj.{u}).hom s ≫
              lTopArrowFinalToArrowInitial.{u}.left)
            (pullback.snd (Over.mk lTopArrowFinalOverInitialProj.{u}).hom s)
            (by rw [Category.assoc, hW]; exact pullback.condition) ≫
            pullback.fst lTopArrowInitialProj.{u} s =
            pullback.fst lTopArrowFinalOverInitialProj.{u} s ≫ lTopArrowFinalToArrowInitial.{u}.left :=
          pullback.lift_fst _ _ _
        rw [← Category.assoc _ (pullback.fst lTopArrowInitialProj.{u} s), hPb1,
          Category.assoc, lTopArrowFinalToArrowInitial_left_ι,
          ← Category.assoc (pullback.fst lTopArrowFinalOverInitialProj.{u} s),
          ← Category.assoc fibIso'.inv]
        have hInvFst : fibIso'.inv ≫ pullback.fst lTopArrowFinalOverInitialProj.{u} s =
            Subcomplex.lift (V'.ι ≫ isoFib'.inv ≫
              pullback.fst (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z') s) _ :=
          pullback.lift_fst _ _ _
        rw [← Category.assoc fibIso'.inv (pullback.fst lTopArrowFinalOverInitialProj.{u} s),
          hInvFst, Subcomplex.lift_ι]
        simp only [Category.assoc]; rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc (((Over.pullback s).map lTopArrowFinalToArrowInitial.{u}).left) liftInit isoFib.hom,
      ← Category.assoc fibIso'.inv _ isoFib.hom, hLiftComp, Category.assoc V'.ι,
      Category.assoc isoFib'.inv, hPost, Iso.inv_hom_id_assoc,
      ← Category.assoc isoCoreA'.hom V'.ι, equivalenceCoreArrowTargetPullbackIso_hom_ι]
    change SSet.equivalenceCoreMap (pullback.fst (arrowEndpoint W' 1) F'.ι) ≫
        SSet.equivalenceCoreMap ((ihom (Δ[1] : SSet.{u + 2})).map r_s) = _
    have hCoreCompL : SSet.equivalenceCoreMap (pullback.fst (arrowEndpoint W' 1) F'.ι) ≫
        SSet.equivalenceCoreMap ((ihom (Δ[1] : SSet.{u + 2})).map r_s) =
        SSet.equivalenceCoreMap (pullback.fst (arrowEndpoint W' 1) F'.ι ≫
          (ihom (Δ[1] : SSet.{u + 2})).map r_s) :=
      (SSet.equivalenceCoreFunctor.map_comp _ _).symm
    rw [hCoreCompL]
    exact congrArg SSet.equivalenceCoreMap (pullback.lift_fst _ _ _).symm
  have : (SSet.equivalenceCore A' : SSet.{u + 2}).KanComplex := equivalenceCore_kanComplex A'
  have : (SSet.equivalenceCore A : SSet.{u + 2}).KanComplex := equivalenceCore_kanComplex A
  have : (V' : SSet.{u + 2}).KanComplex := kanComplex_of_iso isoCoreA'
  have : (V : SSet.{u + 2}).KanComplex := kanComplex_of_iso isoCoreA
  have : (pullback (Over.mk lTopArrowFinalOverInitialProj.{u}).hom s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ rightFibrations_lTopArrowFinalOverInitialProj.{u} s
  have : (pullback (Over.mk lTopArrowInitialProj.{u}).hom s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ rightFibrations_lTopArrowInitialProj.{u} s
  have : ((Over.pullback s).obj (Over.mk lTopArrowFinalOverInitialProj.{u})).left.KanComplex :=
    kanComplex_pullback_of_rightFibrations _ rightFibrations_lTopArrowFinalOverInitialProj.{u} s
  have : ((Over.pullback s).obj (Over.mk lTopArrowInitialProj.{u})).left.KanComplex :=
    kanComplex_pullback_of_rightFibrations _ rightFibrations_lTopArrowInitialProj.{u} s
  have h1 : HasSimplicialHomotopyInverse (isoCoreA'.hom ≫ fibIso'.inv) :=
    hasSimplicialHomotopyInverse_of_isIso_v _
  have h2 : HasSimplicialHomotopyInverse (fibIso.hom ≫ isoCoreA.inv) :=
    hasSimplicialHomotopyInverse_of_isIso_v _
  have h3 : HasSimplicialHomotopyInverse
      (((Over.pullback s).map lTopArrowFinalToArrowInitial.{u}).left ≫
        (fibIso.hom ≫ isoCoreA.inv)) :=
    hasSimplicialHomotopyInverse_of_comp_left_v h1 (by simpa [Category.assoc] using hSq.symm ▸ hCore_fA)
  exact hasSimplicialHomotopyInverse_of_comp_right_v h2 h3

/-! ### Section 6: Main universal-sections zigzag theorem -/

/-- A right fibration with pullback marking has the right lifting property against all marked
anodyne maps. -/
private theorem rlp_markedAnodyne_of_rightFibrations_pullbackMarking {X Y : MarkedSSet.{v}}
    (p : X ⟶ Y) (hp : rightFibrations p.hom)
    (hMark : ∀ e : (Δ[1] : SSet.{v}) ⟶ X.obj, e ∈ X.marked ↔ e ≫ p.hom ∈ Y.marked) :
    MarkedSSet.markedAnodyne.rlp p := by
  have liftOfUnderlying {A B : MarkedSSet.{v}} (f : A ⟶ B)
      (hL : HasLiftingProperty f.hom p.hom) : HasLiftingProperty f p := by
    refine ⟨fun {t b} sq ↦ ?_⟩
    have sq' : CommSq t.hom f.hom p.hom b.hom := ⟨congrArg MarkedSSet.Hom.hom sq.w⟩
    obtain ⟨L⟩ := (hL.sq_hasLift sq').exists_lift
    let lM : B ⟶ X :=
      { hom := L.l
        map_mem := fun {e} he ↦ (hMark _).2 (by rw [Category.assoc, L.fac_right]; exact b.map_mem he) }
    exact ⟨⟨⟨lM, MarkedSSet.Hom.ext L.fac_left, MarkedSSet.Hom.ext L.fac_right⟩⟩⟩
  rw [MarkedSSet.markedAnodyne, HigherToposTheory.rlp_weakSaturation]
  rintro A B f (((h1 | h2) | h3) | h4)
  · cases h1 with
    | mk n i h₀ _ =>
      rcases n with _ | m
      · exact absurd h₀ (by omega)
      · exact liftOfUnderlying _ (hp _ (LeanFormalizations.Quasicategories.rightHornInclusions.intro i h₀))
  · cases h2 with
    | mk n =>
      exact liftOfUnderlying _ (hp _ (LeanFormalizations.Quasicategories.rightHornInclusions.intro
        (Fin.last (n + 1)) (Nat.succ_pos n)))
  · cases h3 with
    | mk =>
      exact liftOfUnderlying _ (by change HasLiftingProperty (𝟙 (Δ[2] : SSet.{v})) p.hom; infer_instance)
  · cases h4 with
    | mk K =>
      exact liftOfUnderlying _ (by change HasLiftingProperty (𝟙 K) p.hom; infer_instance)

set_option backward.isDefEq.respectTransparency false in
/-- For any monomorphism `k : K ⟶ L` and marked Cartesian fibration `Z`, the induced restriction
`coefficientCotensorPre k Z` has the right lifting property against all marked anodyne maps. -/
private theorem rlp_markedAnodyne_coefficientCotensorPre {S K L : SSet.{v}} (k : K ⟶ L) [Mono k]
    (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) :
    MarkedSSet.markedAnodyne.rlp (coefficientCotensorPre k Z).left := by
  intro A B g hg
  have hk : MarkedSSet.cofibrations (MarkedSSet.flat.map k) :=
    (MarkedSSet.cofibrations_iff _).2 (inferInstanceAs (Mono k))
  have hPP : MarkedSSet.markedAnodyne (Arrow.mk (MarkedSSet.flat.map k) □ Arrow.mk g).hom :=
    MarkedSSet.markedAnodyne_pushoutProduct_comm.2 (MarkedSSet.markedAnodyne_pushoutProduct hg hk)
  let P := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor MarkedSSet.{v})
    (MarkedSSet.flat.map k) g
  have hP : MarkedSSet.markedAnodyne P.ι := (MarkedSSet.markedAnodyne_pushoutProduct_iff P).1 hPP
  refine ⟨fun {t b} sq ↦ ?_⟩
  let bS : B ⟶ MarkedSSet.sharp.obj S :=
    b ≫ pullback.snd ((ihom (MarkedSSet.flat.obj K)).map Z.hom)
      (curry (snd (MarkedSSet.flat.obj K) (MarkedSSet.sharp.obj S)))
  let α : MarkedSSet.flat.obj L ⊗ A ⟶ Z.left :=
    MonoidalClosed.uncurry (t ≫ pullback.fst ((ihom (MarkedSSet.flat.obj L)).map Z.hom)
      (curry (snd (MarkedSSet.flat.obj L) (MarkedSSet.sharp.obj S))))
  let β : MarkedSSet.flat.obj K ⊗ B ⟶ Z.left :=
    MonoidalClosed.uncurry (b ≫ pullback.fst ((ihom (MarkedSSet.flat.obj K)).map Z.hom)
      (curry (snd (MarkedSSet.flat.obj K) (MarkedSSet.sharp.obj S))))
  have hαβ : MarkedSSet.flat.map k ▷ A ≫ α = MarkedSSet.flat.obj K ◁ g ≫ β := by
    let u := t ≫ pullback.fst ((ihom (MarkedSSet.flat.obj L)).map Z.hom)
      (curry (snd (MarkedSSet.flat.obj L) (MarkedSSet.sharp.obj S)))
    calc MarkedSSet.flat.map k ▷ A ≫ α
        = MarkedSSet.flat.map k ▷ A ≫ (MarkedSSet.flat.obj L ◁ u ≫ (ihom.ev _).app Z.left) := rfl
      _ = (MarkedSSet.flat.map k ▷ A ≫ MarkedSSet.flat.obj L ◁ u) ≫ (ihom.ev _).app Z.left :=
          (Category.assoc _ _ _).symm
      _ = (MarkedSSet.flat.obj K ◁ u ≫ MarkedSSet.flat.map k ▷ _) ≫ (ihom.ev _).app Z.left := by
          rw [whisker_exchange]
      _ = MarkedSSet.flat.obj K ◁ u ≫ MonoidalClosed.uncurry ((MonoidalClosed.pre (MarkedSSet.flat.map k)).app Z.left) := by
          rw [Category.assoc, MonoidalClosed.uncurry_pre]
      _ = MonoidalClosed.uncurry (u ≫ (MonoidalClosed.pre (MarkedSSet.flat.map k)).app Z.left) :=
          (MonoidalClosed.uncurry_natural_left u _).symm
      _ = MonoidalClosed.uncurry (g ≫ b ≫ pullback.fst ((ihom (MarkedSSet.flat.obj K)).map Z.hom)
            (curry (snd (MarkedSSet.flat.obj K) (MarkedSSet.sharp.obj S)))) := by
          congr 1
          dsimp only [u]
          rw [Category.assoc, ← coefficientCotensorPre_left_fst, ← Category.assoc, sq.w, Category.assoc]
      _ = MarkedSSet.flat.obj K ◁ g ≫ β := MonoidalClosed.uncurry_natural_left g _
  have hαS : α ≫ Z.hom = snd (MarkedSSet.flat.obj L) A ≫ g ≫ bS := by
    dsimp only [α, bS]
    rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, pullback.condition,
      ← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      whiskerLeft_snd]
    congr 1
    rw [← Category.assoc, ← sq.w, Category.assoc, coefficientCotensorPre_left_snd]
  have hβS : β ≫ Z.hom = snd (MarkedSSet.flat.obj K) B ≫ bS := by
    dsimp only [β, bS]
    rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, pullback.condition,
      ← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      whiskerLeft_snd]
  have sq' : CommSq (P.isPushout.desc α β hαβ) P.ι Z.hom
      (snd (MarkedSSet.flat.obj L) B ≫ bS) := by
    refine ⟨P.isPushout.hom_ext ?_ ?_⟩
    · rw [P.isPushout.inl_desc_assoc, hαS, P.inl_ι_assoc]
      change snd _ _ ≫ g ≫ bS = (MarkedSSet.flat.obj L ◁ g) ≫ snd _ _ ≫ bS
      rw [whiskerLeft_snd_assoc]
    · rw [P.isPushout.inr_desc_assoc, hβS, P.inr_ι_assoc]
      change snd _ _ ≫ bS = (MarkedSSet.flat.map k ▷ B) ≫ snd _ _ ≫ bS
      rw [whiskerRight_snd_assoc]
  obtain ⟨L_lift⟩ := ((hZ _ hP).sq_hasLift sq').exists_lift
  let l : B ⟶ (MarkedSSet.coefficientCotensor L Z).left :=
    pullback.lift (MonoidalClosed.curry L_lift.l) bS (by
      rw [← MonoidalClosed.curry_natural_right, L_lift.fac_right,
        ← MonoidalClosed.curry_natural_left, whiskerLeft_snd])
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      have h1 : MarkedSSet.flat.obj L ◁ g = P.inl ≫ P.ι := P.inl_ι.symm
      rw [h1, Category.assoc, L_lift.fac_left, P.isPushout.inl_desc]
    · rw [Category.assoc, pullback.lift_snd]
      dsimp only [bS]; rw [← Category.assoc, ← sq.w, Category.assoc, coefficientCotensorPre_left_snd]
  · apply pullback.hom_ext
    · rw [Category.assoc, coefficientCotensorPre_left_fst, pullback.lift_fst_assoc]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
        ← Category.assoc, whisker_exchange, Category.assoc,
        show MarkedSSet.flat.obj L ◁ MonoidalClosed.curry L_lift.l ≫ (ihom.ev _).app _ =
          MonoidalClosed.uncurry (MonoidalClosed.curry L_lift.l) from rfl,
        MonoidalClosed.uncurry_curry]
      have h1 : MarkedSSet.flat.map k ▷ B = P.inr ≫ P.ι := P.inr_ι.symm
      rw [h1, Category.assoc, L_lift.fac_left, P.isPushout.inr_desc]
    · rw [Category.assoc, coefficientCotensorPre_left_snd, pullback.lift_snd]

private theorem trivialKanFibrations_of_rightFibrations_pointwiseEquiv {S : SSet.{v}} {A B : Over S}
    {f : A ⟶ B} (hf : rightFibrations f.left) (hB : rightFibrations B.hom)
    (hPE : RightFibrationPointwiseEquivalence f) :
    trivialKanFibrations f.left := by
  have : (Δ[0] : SSet.{v}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  refine rlp_monomorphisms_of_rightFibrations_of_rlp_vertexFiberMap A.hom B.hom f.left (Over.w f) hf fun s ↦ ?_
  have : (pullback B.hom s).KanComplex := kanComplex_pullback_of_rightFibrations B.hom hB s
  have hPb : IsPullback (pullback.fst A.hom s)
      (LeanFormalizations.Quasicategories.vertexFiberMap A.hom B.hom f.left (Over.w f) s)
      f.left (pullback.fst B.hom s) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback B.hom s)
    have hSnd : LeanFormalizations.Quasicategories.vertexFiberMap A.hom B.hom f.left (Over.w f) s ≫
        pullback.snd B.hom s = pullback.snd A.hom s := pullback.lift_snd _ _ _
    rw [hSnd]
    have hEq : f.left ≫ B.hom = A.hom := Over.w f
    rw [hEq]; exact IsPullback.of_hasPullback A.hom s
  have hRF_s : rightFibrations (LeanFormalizations.Quasicategories.vertexFiberMap A.hom B.hom f.left (Over.w f) s) :=
    rightFibrations.of_isPullback hPb hf
  exact rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _ hRF_s (hPE s)

private theorem rightFibrationPointwiseEquivalence_of_trivialKanFibrations {S : SSet.{v}}
    {A B : Over S} {f : A ⟶ B} (hA : rightFibrations A.hom) (hB : rightFibrations B.hom)
    (hf : trivialKanFibrations f.left) :
    RightFibrationPointwiseEquivalence f := by
  intro s
  have : (Δ[0] : SSet.{v}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : (pullback A.hom s).KanComplex := kanComplex_pullback_of_rightFibrations A.hom hA s
  have : (pullback B.hom s).KanComplex := kanComplex_pullback_of_rightFibrations B.hom hB s
  have hPb : IsPullback (pullback.fst A.hom s) (((Over.pullback s).map f).left)
      f.left (pullback.fst B.hom s) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback B.hom s)
    have hSnd : ((Over.pullback s).map f).left ≫ pullback.snd B.hom s = pullback.snd A.hom s :=
      pullback.lift_snd _ _ _
    rw [hSnd]
    have hEq : f.left ≫ B.hom = A.hom := Over.w f
    rw [hEq]; exact IsPullback.of_hasPullback A.hom s
  have hTriv : trivialKanFibrations (((Over.pullback s).map f).left) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact (MorphismProperty.monomorphisms SSet.{v}).rlp.of_isPullback hPb
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ hf)
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (categoricalEquivalence_of_rlp_monomorphisms (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTriv))

/-- Evaluation at `0 ∈ Δ¹` on `lTopArrowInitialSub` is a right fibration. -/
theorem rightFibrations_lTopArrowInitialEvalZero :
    rightFibrations lTopArrowInitialEvalZero.{u}.left :=
  rightFibrations_vertexSubcomplex_comp
    (rightFibrations_coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) lTopMarkedFibration.{u}
      (rlp_markedAnodyne_coefficientCotensorPre (stdSimplex.δ (1 : Fin 2))
        lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u}))
    isArrowInitialCoeffVertex_of_edge

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A single span compares the marked arrows over a diagram of points with the unmarked
universal overcategory. Both legs are trivial Kan fibrations and their
projections retain the same chosen marked lift. -/
theorem exists_arrowInitialPullback_matchedSpan_over
    {B : SSet.{u + 2}} {b : B ⟶ (LTop.{u} : SSet.{u + 2}).op}
    (σ : Over.mk b ⟶
      Over.mk (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u})) :
    let σ_E := σ.left ≫ (coefficientProjectionPointIso lTopMarkedFibration.{u}).hom.left ≫
      (MarkedSSet.markedCore lTopMarkedFibration.{u}.left).ι
    let q := (coefficientProjectionPost (Δ[0] : SSet.{u + 2}) lTopOverInitialMap.{u}).left
    let T := Over.mk (pullback.snd (lTopArrowFinalEvalZero.{u}.left ≫ q) σ.left)
    let P := Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left σ.left)
    let Q := Over.mk (pullback.snd lTopOverInitialProj.{u} σ_E)
    ∃ (f : T ⟶ P) (g : T ⟶ Q),
      rightFibrations T.hom ∧
      trivialKanFibrations f.left ∧ trivialKanFibrations g.left ∧
      f.left ≫ pullback.fst lTopArrowInitialEvalZero.{u}.left σ.left =
        pullback.fst (lTopArrowFinalEvalZero.{u}.left ≫ q) σ.left ≫ lTopArrowFinalToArrowInitial.{u}.left ∧
      g.left ≫ pullback.fst lTopOverInitialProj.{u} σ_E =
        pullback.fst (lTopArrowFinalEvalZero.{u}.left ≫ q) σ.left ≫ lTopArrowFinalEvalZero.{u}.left ≫
          (coefficientProjectionPointIso lTopOverInitialMarked.{u}).hom.left ≫
          (MarkedSSet.markedCore lTopOverInitialMarked.{u}.left).ι := by
  intro σ_E q T P Q
  let S := (LTop.{u} : SSet.{u + 2}).op
  let Z := lTopMarkedFibration.{u}
  let Z' := lTopOverInitialMarked.{u}
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : S.Quasicategory := quasicategory_op
  have : InnerFibration Z.hom.hom := isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  have : Z.left.obj.Quasicategory := quasicategory_of_innerFibration Z.hom.hom
  let qPost := coefficientProjectionPost (Δ[0] : SSet.{u + 2}) lTopOverInitialMap.{u}
  have hFinToInitι : lTopArrowFinalToArrowInitial.{u}.left ≫ lTopArrowInitialSub.{u}.ι =
      lTopArrowFinalOverInitialSub.{u}.ι ≫
        (coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u}).left :=
    lTopArrowFinalToArrowInitial_left_ι.{u}
  have hComm : lTopArrowFinalEvalZero.{u}.left ≫ qPost.left =
      lTopArrowFinalToArrowInitial.{u}.left ≫ lTopArrowInitialEvalZero.{u}.left := by
    change (lTopArrowFinalOverInitialSub.{u}.ι ≫
        (coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) Z').left) ≫ qPost.left =
      lTopArrowFinalToArrowInitial.{u}.left ≫ lTopArrowInitialSub.{u}.ι ≫
        (coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) Z).left
    rw [Category.assoc, ← Category.assoc lTopArrowFinalToArrowInitial.{u}.left, hFinToInitι,
      Category.assoc]
    congr 1
    exact congrArg Over.Hom.left
      (coefficientProjectionPre_post_comm (stdSimplex.δ (1 : Fin 2)) lTopOverInitialMap.{u})
  -- Prove that `lTopOverInitialMap.left` has `markedAnodyne.rlp`, hence `Coeff_1(Z') ⟶ Coeff_1(Z)` is a right fibration!
  have hRlpMap : MarkedSSet.markedAnodyne.rlp lTopOverInitialMap.{u}.left :=
    rlp_markedAnodyne_of_rightFibrations_pullbackMarking lTopOverInitialMap.{u}.left
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
      (fun _ ↦ Iff.rfl)
  have hRlpCotPost1 : MarkedSSet.markedAnodyne.rlp
      (coefficientCotensorPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u}).left := by
    have hPb : IsPullback
        (pullback.fst ((ihom (MarkedSSet.flat.obj (Δ[1] : SSet.{u + 2}))).map Z'.hom)
          (curry (snd (MarkedSSet.flat.obj (Δ[1] : SSet.{u + 2})) (MarkedSSet.sharp.obj S))))
        (coefficientCotensorPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u}).left
        ((ihom (MarkedSSet.flat.obj (Δ[1] : SSet.{u + 2}))).map lTopOverInitialMap.{u}.left)
        (pullback.fst ((ihom (MarkedSSet.flat.obj (Δ[1] : SSet.{u + 2}))).map Z.hom)
          (curry (snd (MarkedSSet.flat.obj (Δ[1] : SSet.{u + 2})) (MarkedSSet.sharp.obj S)))) := by
      refine IsPullback.of_bot ?_ (coefficientCotensorPost_left_fst _ _).symm
        (IsPullback.of_hasPullback _ _)
      rw [coefficientCotensorPost_left_snd]
      have h1 : ((ihom (MarkedSSet.flat.obj (Δ[1] : SSet.{u + 2}))).map lTopOverInitialMap.{u}.left) ≫
          ((ihom (MarkedSSet.flat.obj (Δ[1] : SSet.{u + 2}))).map Z.hom) =
          (ihom (MarkedSSet.flat.obj (Δ[1] : SSet.{u + 2}))).map Z'.hom := by
        rw [← Functor.map_comp, Over.w lTopOverInitialMap.{u}]
      rw [h1]
      exact IsPullback.of_hasPullback _ _
    exact MarkedSSet.markedAnodyne.rlp.of_isPullback hPb
      (MarkedSSet.rlp_markedAnodyne_ihom_map _ hRlpMap)
  have hRF_post1 : rightFibrations
      (coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u}).left :=
    rightFibrations_coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u} hRlpCotPost1
  -- `lTopArrowFinalOverInitialSub` is strictly the pullback of `lTopArrowInitialSub` along `coefficientProjectionPost Δ[1] lTopOverInitialMap`!
  have hPb_fin_init : IsPullback
      lTopArrowFinalOverInitialSub.{u}.ι
      lTopArrowFinalToArrowInitial.{u}.left
      (coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u}).left
      lTopArrowInitialSub.{u}.ι := by
    refine ⟨⟨hFinToInitι.symm⟩, ⟨PullbackCone.IsLimit.mk _
      (fun c ↦ Subcomplex.lift c.fst (by
        rintro ⟨n⟩ _ ⟨σ, rfl⟩ k
        rw [isArrowFinalOverInitialVertex_iff]
        have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app c.condition (op ⦋0⦌))
          (c.pt.map k.op σ)
        have hNat := NatTrans.naturality_apply c.fst k.op σ
        change isArrowInitialCoeffVertex.{u}
          ((coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u}).left.app (op ⦋0⦌)
            (((MarkedSSet.markedCore _ : SSet.{u + 2})).map k.op (c.fst.app (op n) σ)))
        rw [← hNat]
        have hEq : (coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u}).left.app
            (op ⦋0⦌) (c.fst.app (op ⦋0⦌) (c.pt.map k.op σ)) =
            (c.snd.app (op ⦋0⦌) (c.pt.map k.op σ)).val := hcond
        rw [hEq]
        exact mem_vertexSubcomplex_zero_iff.1 (c.snd.app (op ⦋0⦌) (c.pt.map k.op σ)).property))
      (fun c ↦ Subcomplex.lift_ι _ _)
      (fun c ↦ by
        apply (cancel_mono lTopArrowInitialSub.{u}.ι).1
        rw [Category.assoc, hFinToInitι, Subcomplex.lift_ι_assoc]
        exact c.condition)
      (fun c m h1 _ ↦ by
        apply (cancel_mono lTopArrowFinalOverInitialSub.{u}.ι).1
        rw [Subcomplex.lift_ι]; exact h1)⟩⟩
  have hRF_fin_to_init : rightFibrations lTopArrowFinalToArrowInitial.{u}.left :=
    rightFibrations.of_isPullback hPb_fin_init hRF_post1
  have hRF_preZ' : rightFibrations (coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) Z').left :=
    rightFibrations_coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) Z'
      (rlp_markedAnodyne_coefficientCotensorPre (stdSimplex.δ (1 : Fin 2)) Z' rlp_lTopOverInitialMarked.{u})
  have hRF_init_eval : rightFibrations lTopArrowInitialEvalZero.{u}.left :=
    rightFibrations_lTopArrowInitialEvalZero.{u}
  have hRF_fin_eval : rightFibrations lTopArrowFinalEvalZero.{u}.left :=
    rightFibrations_vertexSubcomplex_comp hRF_preZ' (fun e he ↦ by
      rw [isArrowFinalOverInitialVertex_iff] at he ⊢
      let f := (coefficientProjectionPost (Δ[1] : SSet.{u + 2}) lTopOverInitialMap.{u}).left
      have hNat0 := NatTrans.naturality_apply f (SimplexCategory.δ (0 : Fin 2)).op e
      have hNat1 := NatTrans.naturality_apply f (SimplexCategory.δ (1 : Fin 2)).op e
      let M : SSet.{u + 2} := MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
        lTopMarkedFibration.{u}).left
      let eZ : M _⦋1⦌ := f.app (op ⦋1⦌) e
      have hEq1 : f.app (op ⦋0⦌)
          ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
            lTopOverInitialMarked.{u}).left : SSet.{u + 2}).δ 1 e) = M.δ 1 eZ := hNat1
      change isArrowInitialCoeffVertex.{u} (f.app (op ⦋0⦌)
        ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
          lTopOverInitialMarked.{u}).left : SSet.{u + 2}).δ 1 e))
      rw [hEq1]
      exact isArrowInitialCoeffVertex_of_edge eZ (by
        have hEq0 : M.δ 0 eZ = f.app (op ⦋0⦌)
            ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor (Δ[1] : SSet.{u + 2})
              lTopOverInitialMarked.{u}).left : SSet.{u + 2}).δ 0 e) := hNat0.symm
        rw [hEq0]; exact he))
  have hRF_post : rightFibrations qPost.left := by
    have hNat := congrArg Over.Hom.left (coefficientProjectionPointIso_natural lTopOverInitialMap.{u})
    have hEq : qPost.left = (coefficientProjectionPointIso Z').hom.left ≫
        MarkedSSet.markedCoreMap lTopOverInitialMap.{u}.left ≫
        (coefficientProjectionPointIso Z).inv.left := by
      have h1 : qPost.left ≫ (coefficientProjectionPointIso Z).hom.left =
          (coefficientProjectionPointIso Z').hom.left ≫
            MarkedSSet.markedCoreMap lTopOverInitialMap.{u}.left := hNat
      rw [← Category.assoc, ← h1, Category.assoc]
      have hInv := congrArg Over.Hom.left (coefficientProjectionPointIso Z).hom_inv_id
      simpa using (Category.comp_id _).symm.trans (congrArg (qPost.left ≫ ·) hInv.symm)
    rw [hEq]
    exact rightFibrations.comp_mem _ _ (rightFibrations.of_isIso _)
      (rightFibrations.comp_mem _ _
        (rightFibrations.of_isPullback isPullback_markedCoreMap_lTopOverInitial.flip
          ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)))
        (rightFibrations.of_isIso _))
  let f1 : Over.mk (pullback.snd (lTopArrowFinalEvalZero.{u}.left ≫ qPost.left) σ.left) ⟶
      Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left σ.left) :=
    Over.homMk
      (pullback.lift (pullback.fst _ σ.left ≫ lTopArrowFinalToArrowInitial.{u}.left)
        (pullback.snd _ σ.left)
        (by rw [Category.assoc, ← hComm]; exact pullback.condition))
      (pullback.lift_snd _ _ _)
  let f2 : Over.mk (pullback.snd (lTopArrowFinalEvalZero.{u}.left ≫ qPost.left) σ.left) ⟶
      Over.mk (pullback.snd qPost.left σ.left) :=
    Over.homMk
      (pullback.lift (pullback.fst _ σ.left ≫ lTopArrowFinalEvalZero.{u}.left)
        (pullback.snd _ σ.left)
        (by rw [Category.assoc]; exact pullback.condition))
      (pullback.lift_snd _ _ _)
  have hTriv_f1_base : trivialKanFibrations lTopArrowFinalToArrowInitial.{u}.left :=
    trivialKanFibrations_of_rightFibrations_pointwiseEquiv hRF_fin_to_init
      rightFibrations_lTopArrowInitialProj.{u}
      rightFibrationPointwiseEquivalence_arrowFinal_to_arrowInitial.{u}
  have hTriv_f2_base : trivialKanFibrations lTopArrowFinalEvalZero.{u}.left :=
    trivialKanFibrations_of_rightFibrations_pointwiseEquiv hRF_fin_eval
      (MarkedSSet.rightFibrations_coefficientProjection _ _ rlp_lTopOverInitialMarked.{u})
      rightFibrationPointwiseEquivalence_arrowFinal_to_point.{u}
  have hPb_f1 : IsPullback (pullback.fst (lTopArrowFinalEvalZero.{u}.left ≫ qPost.left) σ.left) f1.left
      lTopArrowFinalToArrowInitial.{u}.left (pullback.fst lTopArrowInitialEvalZero.{u}.left σ.left) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback lTopArrowInitialEvalZero.{u}.left σ.left)
    have hSnd : f1.left ≫ pullback.snd lTopArrowInitialEvalZero.{u}.left σ.left =
        pullback.snd (lTopArrowFinalEvalZero.{u}.left ≫ qPost.left) σ.left :=
      pullback.lift_snd _ _ _
    rw [hSnd, ← hComm]; exact IsPullback.of_hasPullback _ σ.left
  have hPb_f2 : IsPullback (pullback.fst (lTopArrowFinalEvalZero.{u}.left ≫ qPost.left) σ.left) f2.left
      lTopArrowFinalEvalZero.{u}.left (pullback.fst qPost.left σ.left) :=
    IsPullback.of_bot
      (by
        have hSnd : f2.left ≫ pullback.snd qPost.left σ.left =
            pullback.snd (lTopArrowFinalEvalZero.{u}.left ≫ qPost.left) σ.left :=
          pullback.lift_snd _ _ _
        rw [hSnd]
        exact IsPullback.of_hasPullback (lTopArrowFinalEvalZero.{u}.left ≫ qPost.left) σ.left)
      (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback qPost.left σ.left)
  have hTriv_f1 : trivialKanFibrations f1.left := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact (MorphismProperty.monomorphisms SSet.{u + 2}).rlp.of_isPullback hPb_f1
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTriv_f1_base)
  have hTriv_f2 : trivialKanFibrations f2.left := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact (MorphismProperty.monomorphisms SSet.{u + 2}).rlp.of_isPullback hPb_f2
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTriv_f2_base)
  have hPb_pt' : IsPullback
      (pullback.fst qPost.left σ.left ≫ (coefficientProjectionPointIso Z').hom.left ≫
        (MarkedSSet.markedCore Z'.left).ι)
      (pullback.snd qPost.left σ.left) lTopOverInitialProj.{u} σ_E := by
    have hNat := congrArg Over.Hom.left (coefficientProjectionPointIso_natural lTopOverInitialMap.{u})
    have hIsoPb : IsPullback (pullback.fst qPost.left σ.left ≫ (coefficientProjectionPointIso Z').hom.left)
        (pullback.snd qPost.left σ.left) (MarkedSSet.markedCoreMap lTopOverInitialMap.{u}.left)
        (σ.left ≫ (coefficientProjectionPointIso Z).hom.left) :=
      (IsPullback.of_hasPullback qPost.left σ.left).of_iso (Iso.refl _)
        ((Over.forget _).mapIso (coefficientProjectionPointIso Z')) (Iso.refl _)
        ((Over.forget _).mapIso (coefficientProjectionPointIso Z))
        (Category.id_comp _).symm (Category.id_comp _).symm
        (by simpa using hNat) (Category.id_comp _).symm
    exact hIsoPb.paste_horiz isPullback_markedCoreMap_lTopOverInitial.flip
  let isoEnd : Over.mk (pullback.snd qPost.left σ.left) ≅
      Over.mk (pullback.snd lTopOverInitialProj.{u} σ_E) :=
    Over.isoMk hPb_pt'.isoPullback (by
      change hPb_pt'.isoPullback.hom ≫ pullback.snd lTopOverInitialProj.{u} σ_E = _
      exact hPb_pt'.isoPullback_hom_snd)
  have ht : rightFibrations T.hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (rightFibrations.comp_mem _ _ hRF_fin_eval hRF_post)
  refine ⟨f1, f2 ≫ isoEnd.hom, ht, hTriv_f1, ?_, pullback.lift_fst _ _ _, ?_⟩
  · rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact (MorphismProperty.monomorphisms SSet.{u + 2}).rlp.comp_mem _ _
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTriv_f2)
      (MorphismProperty.of_isIso _ ((Over.forget B).mapIso isoEnd).hom)
  · change (f2.left ≫ hPb_pt'.isoPullback.hom) ≫ pullback.fst lTopOverInitialProj.{u} σ_E = _
    rw [Category.assoc, hPb_pt'.isoPullback_hom_fst, ← Category.assoc f2.left]
    rw [show f2.left ≫ pullback.fst qPost.left σ.left = _ from pullback.lift_fst _ _ _,
      Category.assoc]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A single span compares the marked arrows over the section with the unmarked
universal overcategory. Both legs are trivial Kan fibrations and their
projections retain the same chosen marked lift. -/
theorem exists_arrowInitialPullback_matchedSpan
    (σ : Over.mk (𝟙 (LTop.{u} : SSet.{u + 2}).op) ⟶
      Over.mk (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u})) :
    let σ_E := σ.left ≫ (coefficientProjectionPointIso lTopMarkedFibration.{u}).hom.left ≫
      (MarkedSSet.markedCore lTopMarkedFibration.{u}.left).ι
    let q := (coefficientProjectionPost (Δ[0] : SSet.{u + 2}) lTopOverInitialMap.{u}).left
    let T := Over.mk (pullback.snd (lTopArrowFinalEvalZero.{u}.left ≫ q) σ.left)
    let P := Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left σ.left)
    let Q := Over.mk (pullback.snd lTopOverInitialProj.{u} σ_E)
    ∃ (f : T ⟶ P) (g : T ⟶ Q),
      rightFibrations T.hom ∧
      trivialKanFibrations f.left ∧ trivialKanFibrations g.left ∧
      f.left ≫ pullback.fst lTopArrowInitialEvalZero.{u}.left σ.left =
        pullback.fst (lTopArrowFinalEvalZero.{u}.left ≫ q) σ.left ≫ lTopArrowFinalToArrowInitial.{u}.left ∧
      g.left ≫ pullback.fst lTopOverInitialProj.{u} σ_E =
        pullback.fst (lTopArrowFinalEvalZero.{u}.left ≫ q) σ.left ≫ lTopArrowFinalEvalZero.{u}.left ≫
          (coefficientProjectionPointIso lTopOverInitialMarked.{u}).hom.left ≫
          (MarkedSSet.markedCore lTopOverInitialMarked.{u}.left).ι :=
  exists_arrowInitialPullback_matchedSpan_over σ

set_option backward.isDefEq.respectTransparency false in
/-- **Universal-sections zigzag for `lTopMarkedFibration` (Step C).**
For any section `σ` of `Coeff_0(lTopMarkedFibration) ⟶ (LTop.{u}).op` with underlying section
`σ_E := σ.left ≫ (coefficientProjectionPointIso _).hom.left ≫ (MarkedSSet.markedCore _).ι` of
`lTopMarkedFibration.hom.hom`, the pullback of `lTopArrowInitialEvalZero` along `σ` is connected by
a `RightFibrationZigzag` over `(LTop.{u}).op` to the pullback of the universal overcategory
projection `lTopOverInitialProj : (Z_E)_{/ u₀} ⟶ Z_E` along `σ_E`. -/
theorem rightFibrationZigzag_arrowInitialPullback_overInitial
    (σ : Over.mk (𝟙 (LTop.{u} : SSet.{u + 2}).op) ⟶
      Over.mk (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u})) :
    let σ_E : (LTop.{u} : SSet.{u + 2}).op ⟶ lTopMarkedFibration.{u}.left.obj :=
      σ.left ≫ (coefficientProjectionPointIso lTopMarkedFibration.{u}).hom.left ≫
        (MarkedSSet.markedCore lTopMarkedFibration.{u}.left).ι
    RightFibrationZigzag
      (Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left σ.left))
      (Over.mk (pullback.snd lTopOverInitialProj.{u} σ_E)) := by
  intro σ_E
  obtain ⟨f, g, hT, hf, hg, _, _⟩ := exists_arrowInitialPullback_matchedSpan σ
  have hP : rightFibrations (pullback.snd lTopArrowInitialEvalZero.{u}.left σ.left) :=
    rightFibrations.pullback_snd _ _ rightFibrations_lTopArrowInitialEvalZero.{u}
  let : ((LTop.{u} : SSet.{u + 2}).op).Quasicategory := quasicategory_op
  let : InnerFibration lTopMarkedFibration.{u}.hom.hom :=
    isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  let : lTopMarkedFibration.{u}.left.obj.Quasicategory :=
    quasicategory_of_innerFibration lTopMarkedFibration.{u}.hom.hom
  have hQ : rightFibrations (pullback.snd lTopOverInitialProj.{u} σ_E) :=
    rightFibrations.pullback_snd _ _
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  exact (RightFibrationZigzag.of_pointwise hT hP f
    (rightFibrationPointwiseEquivalence_of_trivialKanFibrations hT hP hf)).symm.trans
    (RightFibrationZigzag.of_pointwise hT hQ g
      (rightFibrationPointwiseEquivalence_of_trivialKanFibrations hT hQ hg))

end

end HigherToposTheory.ToposShape
