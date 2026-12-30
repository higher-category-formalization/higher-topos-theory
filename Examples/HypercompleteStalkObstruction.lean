import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.HypercompleteStalkObstruction
import HigherToposTheory.Chapter7.EnoughPointsSheaves

/-!
# Examples for HTT Remark 6.5.4.9

Demonstrates both halves of
[HTT Remark 6.5.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=705)
(April 9, 2017, printed p. 687) using the exported theorems of
`HigherToposTheory.Chapter6.HypercompleteStalkObstruction`:

1. **Positive separation (`Shv(Q)` vs `Shv(Q)^∧`)**: On the Hilbert cube `Q = [0, 1]^ℕ`,
   `Shv(Q)` does not have enough points (because `Shv(Q)` is not hypercomplete), yet its
   hypercompletion `Shv(Q)^∧` *does* have enough points via
   `hasEnoughPoints_hypercompletion_sheavesOfSpace`.
2. **Stalkwise testing of the hypercomplete unit on `π : Q × [0, 1] ⟶ [0, 1]`**: The hypercomplete
   geometric morphism `hypercompleteGeometricMorphism` exists for `π`, agrees strictly with
   `hypercompleteProperBaseChangeProj`, and its unit `u : Id ⟶ π_*^∧ (π^*)^∧` is a natural
   isomorphism if and only if every component stalk `(u_F)_y` is an equivalence
   (`isIso_unit_hypercomplete_iff_forall_stalk`).
3. **Finite-dimensional positive boundary contrast**: On the proper projection
   `snd : [0, 1] × [0, 1] ⟶ [0, 1]`, both `Shv([0, 1])` and `Shv([0, 1]^2)` are hypercomplete
   (covering dimension `≤ 1` and `≤ 2`), and for every morphism `f` of sheaves on `[0, 1] × [0, 1]`
   and every `y ∈ [0, 1]`, stalk equivalence of `snd_* f` at `y` coincides with equivalence of
   global sections on the fiber `[0, 1] × {y}` (`isStalkEquivalence_sheafDirectImage_iff`).
4. **Hypercomplete stalk-vs-fiber-sections obstruction on `π : Q × [0, 1] ⟶ [0, 1]`**: Invokes
   `hypercompleteStalkVsFiberObstruction` to exhibit the morphism `f : G ⟶ tX` in
   `Shv(Q × [0, 1])^∧` whose hypercomplete fiber global sections over `Q × {0}` are an equivalence
   while its direct-image stalk at `0` fails to be an equivalence and `(π_*^∧ G)_0` is not
   isomorphic in `h(𝒮)` to `Γ(Q, (G|_{Q × {0}})^∧)`.
-/

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory
open HigherToposTheory.HypercompleteStalkObstruction
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.KSheafLocality
open SSet.HomotopyCategory (homMk)
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory.HypercompleteStalkObstructionExamples

/-! ### 1. Positive separation: `Shv(Q)` lacks enough points, while `Shv(Q)^∧` has enough points -/

/-- On the Hilbert cube `Q = [0, 1]^ℕ`, `Shv(Q)` does not have enough points, whereas its
hypercompletion `Shv(Q)^∧` does (`hasEnoughPoints_hypercompletion_sheavesOfSpace`). -/
example :
    ¬ HasEnoughPoints
        (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} : SSet.{u + 1}) ∧
      HasEnoughPoints
        (hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
          SSet.{u + 1}) : SSet.{u + 1}) :=
  ⟨fun h ↦ hypercompletion_sheavesOfSpace_hilbertCube_ne_top.{u} h.hypercompletion_eq_top,
    hasEnoughPoints_hypercompletion_sheavesOfSpace _⟩

/-! ### 2. Stalkwise testing of the unit `u : F ⟶ π_*^∧ (π^*)^∧ F` for `π : Q × [0, 1] ⟶ [0, 1]` -/

/-- The hypercomplete direct image along `π : Q × [0, 1] ⟶ [0, 1]` has a left exact left adjoint,
agrees with `hypercompleteProperBaseChangeProj`, and its unit is detected on stalks at all points
of `[0, 1]`. -/
example :
    hypercompleteSheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) =
      hypercompleteProperBaseChangeProj.{u} ∧
    ∃ (pL : (hypercompletion (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} :
          SSet.{u + 1})).toSSet.HomotopyCategory ⥤
        (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
          SSet.{u + 1})).toSSet.HomotopyCategory)
      (adj : pL ⊣ SSet.mapHomotopyCategory
        (hypercompleteSheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}))),
      (IsIso adj.unit ↔
        ∀ (F : (hypercompletion (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} :
            SSet.{u + 1})).toSSet.HomotopyCategory)
          (y : ULift.{u + 1} IntervalU.{u}),
          IsIso ((SSet.mapHomotopyCategory (hypercompletePointOfSpace y).inverseImage).map
            (adj.unit.app F))) := by
  let (Z : Type (u + 1)) [TopologicalSpace Z] :
      (hypercompletion (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let pU := uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}
  obtain ⟨L, hL, -⟩ := exists_inverseImage_hypercompleteSheafDirectImage pU
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  exact ⟨hypercompleteSheafDirectImage_properBaseChangeProj.{u},
    SSet.mapHomotopyCategory L, adj,
    isIso_unit_hypercomplete_iff_forall_stalk pU adj⟩

/-! ### 3. Finite-dimensional positive contrast: `[0, 1] × [0, 1] ⟶ [0, 1]` -/

/-- Projection `snd : [0, 1] × [0, 1] ⟶ [0, 1]` in `Type u`. -/
noncomputable def squareProj : C(IntervalU.{u} × IntervalU.{u}, IntervalU.{u}) :=
  ContinuousMap.snd

/-- Fiber inclusion `[0, 1] ↪ [0, 1] × [0, 1]` at `y ∈ [0, 1]`. -/
noncomputable def squareFiberIncl (y : IntervalU.{u}) :
    C(IntervalU.{u}, IntervalU.{u} × IntervalU.{u}) :=
  ⟨fun t ↦ (t, y), continuous_id.prodMk continuous_const⟩

/-- Positive boundary contrast: on `[0, 1] × [0, 1] ⟶ [0, 1]`, the base and fiber `[0, 1]` are
finite-dimensional (hence hypercomplete), and stalk equivalence of `squareProj_* f` at any moving
point `y ∈ [0, 1]` coincides with equivalence of global sections over the fiber `[0, 1] × {y}`. -/
example (y : IntervalU.{u})
    {F G : (sheavesOfSpace (ULift.{u + 1} (IntervalU.{u} × IntervalU.{u})) spaces.{u} :
      SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} :
      SSet.{u + 1}) = ⊤ ∧
    (IsStalkEquivalence
        (f.map (sheafDirectImage (uliftContinuousMap.{u, u + 1} squareProj.{u}) spaces.{u}))
        (ULift.up y) ↔
      IsIso (homMk (f.map (sheafInverseImage.{u + 1, u} hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces (i := uliftContinuousMap.{u, u + 1} (squareFiberIncl.{u} y))
        (ULift.map_injective.2 fun _ _ h ↦ congrArg Prod.fst h) ≫
        sheafGlobalSections (ULift.{u + 1} IntervalU.{u}) spaces.{u})))) := by
  refine ⟨hypercompletion_sheavesOfSpace_interval_eq_top.{u},
    isStalkEquivalence_sheafDirectImage_iff f squareProj.{u}.continuous.isProperMap
      (fun _ _ h ↦ congrArg Prod.fst h) ?_⟩
  ext ⟨t, s⟩
  constructor
  · rintro ⟨t', ht'⟩
    exact congrArg Prod.snd ht'.symm
  · intro hs
    exact ⟨t, Prod.ext rfl hs.symm⟩

/-! ### 4. Negative obstruction witness: `Q × [0, 1] ⟶ [0, 1]` at `y = 0` -/

/-- Direct witness of the stalk-vs-fiber-sections obstruction for hypercomplete sheaves on the proper
projection `π : Q × [0, 1] ⟶ [0, 1]` at `0 ∈ [0, 1]`, contrasted with the non-hypercomplete fiber
sections map on the exact same morphism `f : G ⟶ tX`. -/
example :
    HasEnoughPoints (hypercompletion (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} :
      SSet.{u + 1}) : SSet.{u + 1}) ∧
    (∃ j'L, Nonempty (j'L ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u})) ∧
    ∃ (tX : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
      (htX : LeanFormalizations.Quasicategories.IsFinal
        (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) tX)
      (f : Edge counterexampleSheafHyp.{u} ⟨tX, mem_hypercompletion_of_isFinal htX⟩),
      ¬ IsIso (homMk ((f.map hypercompleteProperBaseChangeProj.{u}).map
          (hypercompletePointOfSpace zeroPointU.{u}).inverseImage)) ∧
      ¬ IsStalkEquivalence
          ((f.map hypercompleteProperBaseChangeProj.{u}).map (hypercompletionInclusion _))
          zeroPointU.{u} ∧
      ¬ IsIso (homMk ((f.map (hypercompletionInclusion _)).map
          (sheafInverseImage.{u + 1, u} hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
            (i := uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u})
            (ULift.map_injective.2 isClosedEmbedding_properBaseChangeFiberIncl.injective) ≫
            sheafGlobalSections (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u}))) ∧
      ∀ {j'L}, (j'L ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}) →
        IsIso ((SSet.mapHomotopyCategory
          (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
            SSet.{u + 1}) ≫ sheafGlobalSections (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u})).map
          (j'L.map (homMk f))) ∧
        IsEmpty
          ((SSet.mapHomotopyCategory (hypercompletePointOfSpace zeroPointU.{u}).inverseImage).obj
              ((SSet.mapHomotopyCategory hypercompleteProperBaseChangeProj.{u}).obj
                (HomotopyCategory.mk counterexampleSheafHyp.{u})) ≅
            (SSet.mapHomotopyCategory
              (hypercompletionInclusion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
                SSet.{u + 1}) ≫ sheafGlobalSections (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u})).obj
              (j'L.obj (HomotopyCategory.mk counterexampleSheafHyp.{u}))) :=
  hypercompleteStalkVsFiberObstruction.{u}

end HigherToposTheory.HypercompleteStalkObstructionExamples
