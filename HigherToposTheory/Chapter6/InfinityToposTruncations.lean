module

public import HigherToposTheory.Chapter6.MoorePostnikovTruncation
public import HigherToposTheory.Chapter6.DiagonalConnectivity
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.InfinityToposConnectivity

import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.StrictKanPullbacks
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter7.SpacesPointClasses
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.SubterminalPresheaves

/-!
# Bounded-dimension lifting

An input for the proof of HTT Proposition 6.3.6.6 that is not specific to it.

## Main results

- `hasLiftingProperty_of_mono_of_hasDimensionLE`: a map with the right lifting property against
  `(∂Δ[k]).ι` for all `k ≤ m` has the right lifting property against every monomorphism whose target
  has dimension `≤ m`.

That `spaces.{u}` and presheaf ∞-categories are ∞-topoi is taken from
`HigherToposTheory.Chapter7.InfinityToposPoints` (`isInfinityTopos_spaces`,
`isInfinityTopos_of_iso_presheaves`).

Truncations with connective units in an ∞-topos are taken from
`HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity`
(`IsInfinityTopos.exists_isLocalizationMorphism_truncated`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory

open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal
  exists_edge_of_homotopyCategory_hom
  isIso_toKanHomotopyCategory_map_iff_of_kan quasicategory_op
  simplicialJoin simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr
  simplicialJoinInl_naturality simplicialJoinInr_naturality
  simplicialJoinUnderLeftAdjunction simplicialJoinStdIso simplicialJoinAssociator)

noncomputable section

/-! ### Section 1: Lifting against monomorphisms of bounded dimension -/

section BoundedDimensionLifting

/-- Inductive lifting helper along a countable chain of maps with the left lifting property. -/
private def liftNatChainDim {F : ℕ ⥤ SSet.{u}} {X Y B : SSet.{u}} {p : X ⟶ Y}
    (incl : F ⟶ (Functor.const ℕ).obj B) (g : B ⟶ Y)
    (l0 : F.obj 0 ⟶ X) (hl0 : l0 ≫ p = incl.app 0 ≫ g)
    (hstep : ∀ n : ℕ, HasLiftingProperty (F.map (homOfLE (Nat.le_succ n))) p)
    (n : ℕ) : { l : F.obj n ⟶ X // l ≫ p = incl.app n ≫ g } :=
  match n with
  | 0 => ⟨l0, hl0⟩
  | n + 1 =>
    let prev := liftNatChainDim incl g l0 hl0 hstep n
    have hsq : CommSq prev.1 (F.map (homOfLE (Nat.le_succ n))) p (incl.app (n + 1) ≫ g) :=
      ⟨by
        rw [prev.2, ← Category.assoc]
        have hnat : F.map (homOfLE (Nat.le_succ n)) ≫ incl.app (n + 1) = incl.app n := by
          have h1 := incl.naturality (homOfLE (Nat.le_succ n))
          change F.map (homOfLE (Nat.le_succ n)) ≫ incl.app (n + 1) = incl.app n ≫ 𝟙 B at h1
          exact h1.trans (Category.comp_id _)
        rw [hnat]⟩
    let fill := ((hstep n).sq_hasLift hsq).exists_lift.some
    ⟨fill.l, fill.fac_right⟩

private theorem liftNatChainDim_succ {F : ℕ ⥤ SSet.{u}} {X Y B : SSet.{u}} {p : X ⟶ Y}
    (incl : F ⟶ (Functor.const ℕ).obj B) (g : B ⟶ Y)
    (l0 : F.obj 0 ⟶ X) (hl0 : l0 ≫ p = incl.app 0 ≫ g)
    (hstep : ∀ n : ℕ, HasLiftingProperty (F.map (homOfLE (Nat.le_succ n))) p) (n : ℕ) :
    F.map (homOfLE (Nat.le_succ n)) ≫ (liftNatChainDim incl g l0 hl0 hstep (n + 1)).1 =
      (liftNatChainDim incl g l0 hl0 hstep n).1 :=
  (((hstep n).sq_hasLift _).exists_lift.some).fac_left

private theorem liftNatChainDim_le {F : ℕ ⥤ SSet.{u}} {X Y B : SSet.{u}} {p : X ⟶ Y}
    (incl : F ⟶ (Functor.const ℕ).obj B) (g : B ⟶ Y)
    (l0 : F.obj 0 ⟶ X) (hl0 : l0 ≫ p = incl.app 0 ≫ g)
    (hstep : ∀ n : ℕ, HasLiftingProperty (F.map (homOfLE (Nat.le_succ n))) p)
    {a b : ℕ} (hab : a ≤ b) :
    F.map (homOfLE hab) ≫ (liftNatChainDim incl g l0 hl0 hstep b).1 =
      (liftNatChainDim incl g l0 hl0 hstep a).1 := by
  induction hab with
  | refl =>
    have h1 : homOfLE (le_refl a) = 𝟙 a := Subsingleton.elim _ _
    rw [h1, F.map_id, Category.id_comp]
  | @step k hle ih =>
    rw [← homOfLE_comp hle (Nat.le_succ k), F.map_comp, Category.assoc, liftNatChainDim_succ, ih]

/-- A map `p : X ⟶ Y` that has the right lifting property against `(∂Δ[k]).ι` for all `k ≤ m`
has the right lifting property against any monomorphism `i : A ⟶ B` whose target `B` has
dimension `≤ m`. -/
theorem hasLiftingProperty_of_mono_of_hasDimensionLE
    {X Y A B : SSet.{u}} (p : X ⟶ Y) (m : ℕ)
    (hp : ∀ k : ℕ, k ≤ m → HasLiftingProperty (boundary.{u} k).ι p)
    (i : A ⟶ B) [Mono i] [B.HasDimensionLE m] :
    HasLiftingProperty i p := by
  let R := SSet.relativeCellComplexOfMono i
  have hstep (n : ℕ) : HasLiftingProperty (R.F.map (homOfLE (Nat.le_succ n))) p := by
    have hpo := SSet.relativeCellComplexOfMono.isPushout i n
    have hl : HasLiftingProperty (SSet.relativeCellComplexOfMono.l i n) p := by
      refine ⟨fun {f g} sq ↦ ?_⟩
      by_cases hnm : n ≤ m
      · have hbn : HasLiftingProperty (boundary.{u} n).ι p := hp n hnm
        have hlift (c : SSet.relativeCellComplexOfMono.Cell i n) :
            CommSq.HasLift ⟨show (Sigma.ι (fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦
                (boundary.{u} n : SSet.{u})) c ≫ f) ≫ p =
              (boundary n).ι ≫
                (Sigma.ι (fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦
                  (Δ[n] : SSet.{u})) c ≫ g) by
              rw [Category.assoc, sq.w, ← Category.assoc]
              exact congrArg (· ≫ g) (Sigma.ι_map _ c) |>.trans (Category.assoc _ _ _)⟩ :=
          hbn.sq_hasLift _
        refine CommSq.HasLift.mk'
          ⟨Sigma.desc (fun c ↦ (hlift c).exists_lift.some.l), ?_, ?_⟩
        · apply Sigma.hom_ext; intro c
          change Sigma.ι _ c ≫ Limits.Sigma.map _ ≫ _ = _
          rw [Sigma.ι_map_assoc, Sigma.ι_comp_desc]
          exact (hlift c).exists_lift.some.fac_left
        · apply Sigma.hom_ext; intro c
          rw [Sigma.ι_comp_desc_assoc]
          exact (hlift c).exists_lift.some.fac_right
      · have hEmpty : IsEmpty (SSet.relativeCellComplexOfMono.Cell i n) :=
          ⟨fun c ↦ absurd (B.dim_le_of_nonDegenerate ⟨c.simplex, c.nonDegenerate⟩ m) hnm⟩
        have hInit : IsInitial (∐ fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦
            (Δ[n] : SSet.{u})) :=
          IsInitial.ofUniqueHom (fun Z ↦ Sigma.desc fun c ↦ hEmpty.elim c)
            (fun Z k ↦ Sigma.hom_ext _ _ fun c ↦ hEmpty.elim c)
        refine CommSq.HasLift.mk' ⟨hInit.to X, ?_, hInit.hom_ext _ _⟩
        apply Sigma.hom_ext; intro c; exact hEmpty.elim c
    change HasLiftingProperty (SSet.relativeCellComplexOfMono.r i n) p
    refine ⟨fun {f g} sq ↦ ?_⟩
    have hsq1 : CommSq (SSet.relativeCellComplexOfMono.t i n ≫ f)
        (SSet.relativeCellComplexOfMono.l i n) p
        (SSet.relativeCellComplexOfMono.b i n ≫ g) :=
      ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hpo.w, Category.assoc]⟩
    obtain ⟨fill⟩ := (hl.sq_hasLift hsq1).exists_lift
    let L := hpo.desc f fill.l fill.fac_left.symm
    refine CommSq.HasLift.mk' ⟨L, hpo.inl_desc _ _ _, hpo.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, hpo.inl_desc, sq.w]
    · rw [← Category.assoc, hpo.inr_desc, fill.fac_right]
  refine ⟨fun {f g} sq ↦ ?_⟩
  let e0 : A ≅ R.F.obj 0 := R.isoBot.symm
  have he0 : e0.hom ≫ R.incl.app 0 = i := R.fac
  have hl0 : (e0.inv ≫ f) ≫ p = R.incl.app 0 ≫ g := by
    rw [Category.assoc, sq.w]
    have h1 : e0.inv ≫ i = R.incl.app 0 := (Iso.inv_comp_eq e0).2 he0.symm
    rw [← Category.assoc, h1]
  let cX : Cocone R.F :=
    { pt := X
      ι :=
        { app := fun n ↦ (liftNatChainDim R.incl g (e0.inv ≫ f) hl0 hstep n).1
          naturality := fun a b h ↦ by
            change R.F.map h ≫ (liftNatChainDim R.incl g (e0.inv ≫ f) hl0 hstep b).1 =
              (liftNatChainDim R.incl g (e0.inv ≫ f) hl0 hstep a).1 ≫ 𝟙 X
            rw [Category.comp_id]
            exact liftNatChainDim_le R.incl g (e0.inv ≫ f) hl0 hstep (leOfHom h) } }
  let L : B ⟶ X := R.isColimit.desc cX
  refine CommSq.HasLift.mk' ⟨L, ?_, ?_⟩
  · rw [← he0, Category.assoc, R.isColimit.fac cX 0]
    change e0.hom ≫ e0.inv ≫ f = f
    rw [Iso.hom_inv_id_assoc]
  · refine R.isColimit.hom_ext fun n ↦ ?_
    rw [R.isColimit.fac_assoc cX n]
    exact (liftNatChainDim R.incl g (e0.inv ≫ f) hl0 hstep n).2

end BoundedDimensionLifting

end

end HigherToposTheory
