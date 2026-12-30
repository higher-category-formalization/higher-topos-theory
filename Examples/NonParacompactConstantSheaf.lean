module

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter7.FiniteAlexandrovConstantSheafUnit
import HigherToposTheory.Chapter7.NonParacompactConstantSheaf

/-!
# Examples for the constant sheaf comparison on arbitrary spaces (HTT Remark 7.1.0.2)

Concrete witnesses for `HigherToposTheory.Chapter7.NonParacompactConstantSheaf`:

1. **Paracompactness of geometric realizations**: the infinite-dimensional classifying space
   `|N(B C₂)|` is paracompact (`paracompactSpace_realization`), and the result holds at an
   arbitrary symbolic universe `u`.
2. **Positive moving paracompact witness (`ℝ`)**: on the real line `ℝ`, the general comparison
   `nonParacompact_constantSheaf_map` agrees on the nose with the HTT Theorem 7.1.0.1 bijection
   `paracompact_constantSheaf_equiv`, is bijective, and satisfies contravariant naturality along
   non-identity maps (`x ↦ x + 1`) as well as homotopy invariance (`x ↦ f ((1 - t) * x)`).
3. **Negative non-paracompact control (four-point Alexandrov crown `P`)**: `AlexandrovCrown.P` is
   not Hausdorff (`not_t2Space_crown`, hence not paracompact in Lurie's sense), yet the comparison
   map `φ : [P, |N(B C₂)|] → π₀ ((p_* p^* K_*)(⊤))` exists; however, it fails to be surjective and
   hence fails to be bijective (`not_surjective_nonParacompact_constantSheaf_map_crown`,
   `not_bijective_nonParacompact_constantSheaf_map_crown`, and the `Δ ⊣ Γ` form
   `not_bijective_nonParacompact_homotopyClasses_to_pi0_globalSections_crown`).
-/

open CategoryTheory HigherToposTheory HigherToposTheory.AlexandrovCrown
open HigherToposTheory.FiniteAlexandrovSheafShape
open HigherToposTheory.FiniteAlexandrovConstantSheafUnit
open Opposite SSet TopologicalSpace
open scoped Simplicial

namespace HigherToposTheory.Examples.NonParacompactConstantSheaf

universe u

noncomputable section

/-- Symbolic-universe paracompactness of geometric realizations. -/
example (K : SSet.{u}) : ParacompactSpace |K| :=
  paracompactSpace_realization K

/-- The geometric realization `|N(B C₂)|` of the classifying Kan complex of `C₂` is paracompact. -/
example : ParacompactSpace |nerve AlexandrovCrown.B| :=
  paracompactSpace_realization (nerve AlexandrovCrown.B)

/-- The canonical point sheaf of a Kan complex `K`, with global sections `K` on the nose. -/
abbrev pointSheafIso (K : SSet.{u}) [K.KanComplex] :
    HomotopyCategory.mk
        (sheafValue (pointSheafFunctor.app (op ⦋0⦌) (spaces.ofKan (KanCat.of K))) ⊤) ≅
      HomotopyCategory.mk (spaces.ofKan (KanCat.of K)) :=
  eqToIso (by rw [sheafValue_pointSheafFunctor_top])

/-- The moving linear contraction `x ↦ f ((1 - t) * x)` on `ℝ`. -/
def realContraction {Y : Type} [TopologicalSpace Y] (f : C(ℝ, Y)) :
    ContinuousMap.Homotopy f (ContinuousMap.const ℝ (f 0)) where
  toFun p := f ((1 - (p.1 : ℝ)) * p.2)
  continuous_toFun := f.continuous.comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd)
  map_zero_left x := by simp
  map_one_left x := by simp

/-- On the paracompact Hausdorff space `ℝ`, the general comparison map agrees on the nose with
HTT Theorem 7.1.0.1 and is bijective. -/
example (adj : SSet.mapHomotopyCategory (constantSheafPullbackGeneral ℝ) ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint ℝ) spaces.{0}))
    (K : SSet.{0}) [K.KanComplex] :
    nonParacompact_constantSheaf_map ℝ adj K _ (pointSheafIso K) =
      paracompact_constantSheaf_equiv ℝ adj K _ (pointSheafIso K) ∧
    Function.Bijective (nonParacompact_constantSheaf_map ℝ adj K _ (pointSheafIso K)) :=
  ⟨nonParacompact_constantSheaf_map_eq_paracompact ℝ adj K _ (pointSheafIso K),
   bijective_nonParacompact_constantSheaf_map_of_paracompact ℝ adj K _ (pointSheafIso K)⟩

/-- Homotopy invariance on `ℝ`: the moving contraction `x ↦ f ((1 - t) * x)` induces equality of
the pullback morphisms `Γ(|K|; p^* K_*) ⟶ Γ(ℝ; p^* K_*)` in `ho(𝒮)`. -/
example (adjR : SSet.mapHomotopyCategory (constantSheafPullbackGeneral ℝ) ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint ℝ) spaces.{0}))
    (K : SSet.{0}) [K.KanComplex]
    (adjK : SSet.mapHomotopyCategory (constantSheafPullbackGeneral |K|) ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint |K|) spaces.{0}))
    (f : C(ℝ, |K|)) :
    constantSheafGlobalSectionsMap f adjR adjK
        (pointSheafFunctor.app (op ⦋0⦌) (spaces.ofKan (KanCat.of K))) =
      constantSheafGlobalSectionsMap (ContinuousMap.const ℝ (f 0)) adjR adjK
        (pointSheafFunctor.app (op ⦋0⦌) (spaces.ofKan (KanCat.of K))) :=
  constantSheafGlobalSectionsMap_eq_of_homotopic ⟨realContraction f⟩ adjR adjK _

/-- Naturality of `nonParacompact_constantSheaf_map` along the non-identity translation `x ↦ x + 1`
on `ℝ`. -/
example (adj : SSet.mapHomotopyCategory (constantSheafPullbackGeneral ℝ) ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint ℝ) spaces.{0}))
    (K : SSet.{0}) [K.KanComplex] (f : C(ℝ, |K|)) :
    let shift : C(ℝ, ℝ) := ⟨fun x ↦ x + 1, continuous_id.add continuous_const⟩
    constantSheafPi0Pullback shift adj adj
        (pointSheafFunctor.app (op ⦋0⦌) (spaces.ofKan (KanCat.of K)))
        (nonParacompact_constantSheaf_map ℝ adj K _ (pointSheafIso K) (Quot.mk _ f)) =
      nonParacompact_constantSheaf_map ℝ adj K _ (pointSheafIso K) (Quot.mk _ (f.comp shift)) :=
  nonParacompact_constantSheaf_map_naturality
    ⟨fun x ↦ x + 1, continuous_id.add continuous_const⟩ adj adj K _ (pointSheafIso K) f

/-- Negative control (non-paracompact crown `P` with `K = N(B C₂)`): `P` is not Hausdorff, yet
`nonParacompact_constantSheaf_map` exists for `constantSheafPullbackGeneral P`, and it fails to be
surjective and hence fails to be bijective. -/
example :
    let : (nerve AlexandrovCrown.B).KanComplex := kanComplex_nerve_of_isGroupoid AlexandrovCrown.B
    ¬ T2Space AlexandrovCrown.P ∧
    ∃ (adj : SSet.mapHomotopyCategory (constantSheafPullbackGeneral AlexandrovCrown.P) ⊣
        SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint AlexandrovCrown.P) spaces.{0})),
      ¬ Function.Surjective
          (nonParacompact_constantSheaf_map AlexandrovCrown.P adj (nerve AlexandrovCrown.B) _
            (pointSheafIso (nerve AlexandrovCrown.B))) ∧
      ¬ Function.Bijective
          (nonParacompact_constantSheaf_map AlexandrovCrown.P adj (nerve AlexandrovCrown.B) _
            (pointSheafIso (nerve AlexandrovCrown.B))) := by
  let : (nerve AlexandrovCrown.B).KanComplex := kanComplex_nerve_of_isGroupoid AlexandrovCrown.B
  obtain ⟨adj⟩ := IsQuasicategoryLeftAdjoint.nonempty_adjunction
    (isQuasicategoryLeftAdjoint_constantSheafPullbackGeneral AlexandrovCrown.P)
  exact ⟨not_t2Space_crown, adj,
    not_surjective_nonParacompact_constantSheaf_map_crown adj _ _,
    not_bijective_nonParacompact_constantSheaf_map_crown adj _ _⟩

/-- Negative control in the `Δ ⊣ Γ` global-sections form on the crown, paired with the two distinct
global-section components from `FiniteAlexandrovConstantSheafUnit.crownComponentsEquiv`. -/
example :
    let : (nerve AlexandrovCrown.B).KanComplex := kanComplex_nerve_of_isGroupoid AlexandrovCrown.B
    ∃ (adj : SSet.mapHomotopyCategory (constantSheafFunctor (ULift.{1} AlexandrovCrown.P)) ⊣
        SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{1} AlexandrovCrown.P) spaces.{0}))
      (η : AdjunctionUnitTransformation (constantSheafFunctor (ULift.{1} AlexandrovCrown.P))
        (sheafGlobalSections (ULift.{1} AlexandrovCrown.P) spaces.{0}))
      (hη : η.IsUnit),
      ¬ Function.Bijective
          (nonParacompact_homotopyClasses_to_pi0_globalSections AlexandrovCrown.P adj
            (nerve AlexandrovCrown.B)) ∧
      (crownComponentsEquiv η hη).symm false ≠ (crownComponentsEquiv η hη).symm true := by
  let : (nerve AlexandrovCrown.B).KanComplex := kanComplex_nerve_of_isGroupoid AlexandrovCrown.B
  obtain ⟨adj⟩ := IsQuasicategoryLeftAdjoint.nonempty_adjunction
    (constantSheafFunctor_isLeftAdjoint (ULift.{1} AlexandrovCrown.P))
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (constantSheafFunctor_isLeftAdjoint (ULift.{1} AlexandrovCrown.P))
  exact ⟨adj, η, hη,
    not_bijective_nonParacompact_homotopyClasses_to_pi0_globalSections_crown adj,
    crownComponentsEquiv_symm_false_ne_true η hη⟩

/-- Symbolic-universe satisfiability of `nonParacompact_constantSheaf_map` on an arbitrary space `X`
with no paracompactness or separation hypotheses. -/
example (X : Type u) [TopologicalSpace X] (K : SSet.{u}) [K.KanComplex] :
    Nonempty (Σ (adj : SSet.mapHomotopyCategory (constantSheafPullbackGeneral X) ⊣
        SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})),
      { φ : ContinuousMapHomotopyClasses X |K| →
          π₀ (sheafSections
            ((sheafDirectImage (projectionToPoint X) spaces.{u}).app (Opposite.op ⦋0⦌)
              ((constantSheafPullbackGeneral X).app (Opposite.op ⦋0⦌)
                (pointSheafFunctor.app (Opposite.op ⦋0⦌) (spaces.ofKan (KanCat.of K))))) ⊤) //
        φ = nonParacompact_constantSheaf_map X adj K _ (pointSheafIso K) }) := by
  obtain ⟨adj⟩ := IsQuasicategoryLeftAdjoint.nonempty_adjunction
    (isQuasicategoryLeftAdjoint_constantSheafPullbackGeneral X)
  exact ⟨⟨adj, nonParacompact_constantSheaf_map X adj K _ (pointSheafIso K), rfl⟩⟩

end

end HigherToposTheory.Examples.NonParacompactConstantSheaf
