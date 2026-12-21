module

public import HigherToposTheory.Chapter5.ArrowLimits
import all HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import LeanFormalizations.Quasicategories.CartesianCoherentSlicePath
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.RightFibrationTrivialLiftingCancellation
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint curry_arrowEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory
open Chapter5.ArrowLimits

noncomputable section

open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories
  (leftAnodyneExtensions leftAnodyneExtensions_coherentSource leftAnodyneExtensions_coherentTarget
   rightFibrations rlp_monomorphisms_of_rightFibrations_of_rlp_comp rlp_monomorphisms_of_rlp_precomp)

private theorem leftAnodyne_coherent_endpoint (A : SSet.{u})
    (v : SSet.coherentIso.{u} _⦋0⦌)
    (hv : leftAnodyneExtensions (SSet.const v : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u})) :
    leftAnodyneExtensions (lift (𝟙 A) (SSet.const v)) := by
  let e : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  have hv' : leftAnodyneExtensions (e.inv ≫ SSet.const v) :=
    LeanFormalizations.Quasicategories.leftFibrations.llp.comp_mem _ _
      (LeanFormalizations.Quasicategories.leftFibrations.llp.of_isIso e.inv) hv
  have he : lift (𝟙 A) (SSet.const v) = (ρ_ A).inv ≫ A ◁ (e.inv ≫ SSet.const v) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_snd]
      rw [← Category.assoc, ← Category.assoc]
      exact (SSet.comp_const _ v).symm
  rw [he]
  exact LeanFormalizations.Quasicategories.leftFibrations.llp.comp_mem _ _
    (LeanFormalizations.Quasicategories.leftFibrations.llp.of_isIso (ρ_ A).inv)
    (leftAnodyneExtensions_whiskerLeft_local A _ hv')

private theorem overRestrict_trivial_iff_of_square {A B A' B' C : SSet.{u}} [C.Quasicategory]
    (i : A ⟶ B) (j : A' ⟶ B') [Mono j]
    (a : A ⟶ A') (b : B ⟶ B')
    (ha : leftAnodyneExtensions a) (hb : leftAnodyneExtensions b)
    (comm : i ≫ b = a ≫ j) (f : B' ⟶ C) :
    trivialKanFibrations (simplicialOvercategoryRestrict (p := b ≫ f) i rfl) ↔
      trivialKanFibrations (simplicialOvercategoryRestrict (p := f) j rfl) := by
  let rA := simplicialOvercategoryRestrict (p := j ≫ f)
    (r := i ≫ b ≫ f) a (by rw [← Category.assoc, ← comm, Category.assoc])
  let rB := simplicialOvercategoryRestrict (p := f) b rfl
  let p := simplicialOvercategoryRestrict (p := f) j rfl
  let q := simplicialOvercategoryRestrict (p := b ≫ f) i rfl
  have hrA : trivialKanFibrations rA :=
    trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne a ha _
  have hrB : trivialKanFibrations rB :=
    trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne b hb _
  have hcomm : rB ≫ q = p ≫ rA := by
    apply (sOverEquiv _ _).injective
    apply Subtype.ext
    dsimp only [rA, rB, p, q]
    rw [sOverEquiv_restrict, sOverEquiv_restrict,
      ← Category.id_comp (simplicialOvercategoryRestrict (p := f) b rfl),
      ← Category.id_comp (simplicialOvercategoryRestrict (p := f) j rfl),
      sOverEquiv_restrict, sOverEquiv_restrict,
      ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      prod_comp, prod_comp]
    change sJoinBif.map (𝟙 _ ×ₘ (i ≫ b)) ≫ _ = sJoinBif.map (𝟙 _ ×ₘ (a ≫ j)) ≫ _
    rw [comm]
  have hRF : rightFibrations p := by
    exact (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryRestrict j rfl)
  change trivialKanFibrations q ↔ trivialKanFibrations p
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hrA hrB ⊢
  exact ⟨fun h ↦ rlp_monomorphisms_of_rightFibrations_of_rlp_comp p rA hRF hrA
      (hcomm ▸ (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _ hrB h),
    fun h ↦ rlp_monomorphisms_of_rlp_precomp rB q hrB
      (hcomm.symm ▸ (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _ h hrA)⟩

set_option backward.isDefEq.respectTransparency false in
/-- An equivalence between actual cone diagrams preserves limitingness. -/
theorem isLimitDiagram_iff_of_coherentCylinder {K C : SSet.{u}} [C.Quasicategory]
    (H : sJoin (Δ[0] : SSet.{u}) K ⊗ SSet.coherentIso.{u} ⟶ C) :
    IsLimitDiagram (lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H) ↔
      IsLimitDiagram (lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H) := by
  let i := sJoinInr (Δ[0] : SSet.{u}) K
  let j := i ▷ SSet.coherentIso.{u}
  have : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  have : Mono j := ⟨fun {_} g h eq ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono i).1
      simpa only [j, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst] using
        congrArg (· ≫ fst _ _) eq
    · simpa only [j, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd] using
        congrArg (· ≫ snd _ _) eq⟩
  have aux (v : SSet.coherentIso.{u} _⦋0⦌)
      (hv : leftAnodyneExtensions (SSet.const v : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u})) :
      IsLimitDiagram (lift (𝟙 _) (SSet.const v) ≫ H) ↔
        trivialKanFibrations (simplicialOvercategoryRestrict (p := H) j rfl) := by
    rw [isLimitDiagram_iff_trivialKanFibrations_restrict]
    exact overRestrict_trivial_iff_of_square i j _ _ (leftAnodyne_coherent_endpoint _ v hv)
      (leftAnodyne_coherent_endpoint _ v hv)
      (by apply CartesianMonoidalCategory.hom_ext <;> simp [j]) H
  exact (aux _ (SSet.coherentIso.sourceInclusion_eq_const ▸ leftAnodyneExtensions_coherentSource)).trans
    (aux _ leftAnodyneExtensions_coherentTarget).symm

end
end HigherToposTheory
