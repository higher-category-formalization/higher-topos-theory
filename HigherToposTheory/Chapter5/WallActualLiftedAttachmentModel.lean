module

public import HigherToposTheory.Chapter5.SimplicialCoverShortExact
public import HigherToposTheory.Chapter5.WallCoverRelativeHomology
public import HigherToposTheory.Chapter5.WallNonzeroAttachmentModel

import all HigherToposTheory.Chapter5.WallCoverRelativeHomology
import all HigherToposTheory.Chapter5.WallNonzeroAttachmentChainCone
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# The chain model of an actual lifted Wall attachment

The canonical relative normalized cover chains of a family of disks are a stalk
with one group-ring generator for each lifted disk. This is the chain-level
input for the finite cell attachment in
[Wall's finiteness argument, §3, pp. 65–66](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/findom1.pdf#page=11),
cited in [HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440).
-/

public section

open CategoryTheory Limits HomologicalComplex SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeDiskAttachment

noncomputable section

variable {G : Type u} [Group G] {X Y : TopCat.{u}} {f : X ⟶ Y} {J : Type u}

local notation "R" => MonoidAlgebra ℤ G
local notation "cellModule" => Functor.obj (ModuleCat.free R) J
local notation "shape" => ComplexShape.down ℕ

section Stalk

variable {n : ℕ} (disks : J → RealizedRelativeDisk (Arrow.mk f) n)
  (α : (simplicialAttachmentPair disks).right ⟶ BG G)

private def liftedAttachmentStalkComponent (k : ℕ) :
    (coverNormalizedRelative (simplicialAttachmentPair disks) α).X k ≅
      ((single _ shape n).obj cellModule).X k :=
  if hk : k = n then by
    subst k
    exact coverNormalizedRelativeXIso (simplicialAttachmentPair disks) α n ≪≫
      (ModuleCat.free R).mapIso (cellNewSimplexEquiv disks).symm.toIso ≪≫
      (singleObjXSelf shape n cellModule).symm
  else (isZero_liftedAttachmentChains disks α k hk).iso (isZero_single_obj_X shape n cellModule k hk)

/-- The actual relative cover cokernel is the stalk of the free group-ring module
on the disks, in the attachment degree. -/
def liftedAttachmentStalkIso :
    coverNormalizedRelative (simplicialAttachmentPair disks) α ≅ (single _ shape n).obj cellModule :=
  Hom.isoOfComponents (liftedAttachmentStalkComponent disks α) fun i j hij ↦ by
    by_cases hi : i = n
    · have hj : j ≠ n := by
        change j + 1 = i at hij
        omega
      exact (isZero_single_obj_X shape n cellModule j hj).eq_of_tgt _ _
    · exact (isZero_liftedAttachmentChains disks α i hi).eq_of_src _ _

/-- In the occupied degree, the stalk coordinates are the relative cover coordinates
reindexed by the actual disks. -/
theorem liftedAttachmentStalkIso_hom_f :
    (liftedAttachmentStalkIso disks α).hom.f n ≫ (singleObjXSelf shape n cellModule).hom =
      (coverNormalizedRelativeXIso (simplicialAttachmentPair disks) α n).hom ≫
        (ModuleCat.free R).map (TypeCat.ofHom (cellNewSimplexEquiv disks).symm) := by
  change (liftedAttachmentStalkComponent disks α n).hom ≫ _ = _
  simp [liftedAttachmentStalkComponent, Category.assoc]; rfl

/-- The actual top simplex of the disk with deck label one maps to its own free generator. -/
@[simp]
theorem liftedAttachmentStalkIso_generator (j : J) :
    ((liftedAttachmentStalkIso disks α).hom.f n ≫ (singleObjXSelf shape n cellModule).hom)
      (coverNormalizedRelativeGenerator (simplicialAttachmentPair disks) α
        (cellNewSimplex disks j)) = ModuleCat.freeMk j := by
  rw [liftedAttachmentStalkIso_hom_f, ModuleCat.comp_apply, coverNormalizedRelativeGenerator_XIso,
    ModuleCat.free_map_apply, TypeCat.ofHom_apply, ← cellNewSimplexEquiv_apply,
    Equiv.symm_apply_apply]

end Stalk

open WallStalkAttachment

section Model

variable {m : ℕ} (disks : J → RealizedRelativeDisk (Arrow.mk f) (m + 1))
  (α : (simplicialAttachmentPair disks).right ⟶ BG G)

local notation "oldInclusion" => simplicialOldIn disks
local notation "cellSequence" =>
  ShortComplex.cokernelSequence (coverNormalizedChainComplexMap oldInclusion α)
local notation "attachmentExact" => coverNormalizedChainComplex_shortExact oldInclusion α
local notation "quotientStalk" => liftedAttachmentStalkIso disks α

local instance : Projective cellModule :=
  ModuleCat.projective_of_free (M := cellModule) Finsupp.basisSingleOne

/-- The free generators lift to the actual normalized chains of the top disk simplices
with deck label one. -/
def liftedAttachmentCellLift : cellModule ⟶ (coverNormalizedChainComplex α).X (m + 1) :=
  ModuleCat.freeDesc (TypeCat.ofHom fun j ↦
    coverNormalizedSimplex α ((cellNewSimplex disks j).val.val, (1 : G)) 1)

/-- Projecting the chosen lifts gives the inverse of the quotient coordinates. -/
theorem liftedAttachmentCellLift_comp_projection :
    liftedAttachmentCellLift disks α ≫ (cellSequence).g.f (m + 1) =
      (quotientObjIso (S := cellSequence) quotientStalk).hom := by
  let e := quotientObjIso (S := cellSequence) quotientStalk
  have h : e.inv = (quotientStalk).hom.f (m + 1) ≫
      (singleObjXSelf shape (m + 1) cellModule).hom := by
    simp only [e, quotientObjIso, Iso.trans_inv, Iso.symm_inv]
    rfl
  change _ = e.hom
  apply (cancel_mono e.inv).1
  rw [Iso.hom_inv_id]
  apply ModuleCat.free_hom_ext
  intro j
  have hj : (cellSequence).g.f (m + 1) (liftedAttachmentCellLift disks α (ModuleCat.freeMk j)) =
      coverNormalizedRelativeGenerator (simplicialAttachmentPair disks) α
        (cellNewSimplex disks j) := by
    rw [liftedAttachmentCellLift, ModuleCat.freeDesc_apply, TypeCat.ofHom_apply]
    rfl
  let x := coverNormalizedRelativeGenerator (simplicialAttachmentPair disks) α
    (cellNewSimplex disks j)
  change e.inv ((cellSequence).g.f (m + 1) (liftedAttachmentCellLift disks α (ModuleCat.freeMk j))) =
    ModuleCat.freeMk j
  calc
    _ = e.inv x := congrArg e.inv hj
    _ = ((quotientStalk).hom.f (m + 1) ≫ (singleObjXSelf shape (m + 1) cellModule).hom) x :=
      congrArg (fun p : (cellSequence).X₃.X (m + 1) ⟶ cellModule ↦ p x) h
    _ = _ := liftedAttachmentStalkIso_generator disks α j

/-- The transported boundary is independent of the lift when the model has zero term
in the cell degree. -/
private theorem transportedBoundary_eq
    {P : ChainComplex (ModuleCat.{u} R) ℕ} (g : (cellSequence).X₁ ⟶ P)
    (hP : IsZero (P.X (m + 1))) (s t : cellModule ⟶ (cellSequence).X₂.X (m + 1))
    (hst : s ≫ (cellSequence).g.f (m + 1) = t ≫ (cellSequence).g.f (m + 1)) :
    boundary attachmentExact quotientStalk s ≫ g = boundary attachmentExact quotientStalk t ≫ g := by
  let A := (cellSequence).map (eval (ModuleCat.{u} R) shape (m + 1))
  have hA : A.ShortExact := (shortExact_iff_degreewise_shortExact cellSequence).mp attachmentExact (m + 1)
  have := hA.mono_f
  have hk : (s - t) ≫ A.g = 0 := by
    change (s - t) ≫ (cellSequence).g.f (m + 1) = 0
    rw [Preadditive.sub_comp, hst, sub_self]
  let k := hA.exact.lift (s - t) hk
  have hkf : k ≫ (cellSequence).f.f (m + 1) = s - t := hA.exact.lift_f _ _
  have : Mono ((cellSequence).f.f m) :=
    ((shortExact_iff_degreewise_shortExact cellSequence).mp attachmentExact m).mono_f
  have hboundary :
      (boundary attachmentExact quotientStalk s).f m - (boundary attachmentExact quotientStalk t).f m =
        (singleObjXSelf shape m cellModule).hom ≫ k ≫ (cellSequence).X₁.d (m + 1) m := by
    apply (cancel_mono ((cellSequence).f.f m)).1
    rw [Preadditive.sub_comp, boundary_f_comp_inclusion attachmentExact quotientStalk s,
      boundary_f_comp_inclusion attachmentExact quotientStalk t]
    simp only [Category.assoc]
    rw [← (cellSequence).f.comm, ← Category.assoc k, hkf, Preadditive.sub_comp, Preadditive.comp_sub]
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = m
  · subst i
    rw [comp_f, comp_f, ← sub_eq_zero, ← Preadditive.sub_comp, hboundary]
    simp only [Category.assoc, ← g.comm (m + 1) m, hP.eq_of_tgt (g.f (m + 1)) 0,
      zero_comp, comp_zero]
  · exact (isZero_single_obj_X shape m cellModule i hi).eq_of_src _ _

/-- A finite family of actual lifted disks extends a finite free model through degree `m`
to one through degree `m + 1`. The comparison carries the old inclusion along `e.hom`.
Its attaching map is the transported boundary of the actual deck-one top simplices. -/
theorem liftedAttachmentFiniteFreeModel [Finite J]
    {P : ChainComplex (ModuleCat.{u} R) ℕ} (e : HomotopyEquiv (cellSequence).X₁ P)
    (hFin : ∀ k, Module.Finite R (P.X k))
    (hFree : ∀ k, Module.Free R (P.X k))
    (hBound : ∀ k ≥ m + 1, Subsingleton (P.X k)) :
    let s := sectionHom attachmentExact quotientStalk
    let a := boundary attachmentExact quotientStalk s
    let p := coneIso attachmentExact quotientStalk s (sectionHom_comp_g attachmentExact quotientStalk)
    let b := boundary attachmentExact quotientStalk (liftedAttachmentCellLift disks α)
    let Q := homotopyCofiber (a ≫ e.hom)
    ∃ E : HomotopyEquiv (coverNormalizedChainComplex α) Q,
      E.hom = p.inv ≫ wallRelativeConeMap a e.hom ∧
      (cellSequence).f ≫ E.hom = e.hom ≫ homotopyCofiber.inr (a ≫ e.hom) ∧
      b.f m ≫ (cellSequence).f.f m = (singleObjXSelf shape m cellModule).hom ≫
        liftedAttachmentCellLift disks α ≫ (coverNormalizedChainComplex α).d (m + 1) m ∧
      a ≫ e.hom = b ≫ e.hom ∧
      (∀ k, Module.Finite R (Q.X k)) ∧
      (∀ k, Module.Free R (Q.X k)) ∧
      (∀ k ≥ m + 2, Subsingleton (Q.X k)) := by
  dsimp only
  have : Module.Finite R (↑cellModule) := by
    change Module.Finite R (J →₀ R)
    infer_instance
  have : Module.Free R (↑cellModule) := by
    change Module.Free R (J →₀ R)
    infer_instance
  obtain ⟨E, hE, hi, hQFin, hQFree, hQBound⟩ :=
    wallAttachmentModelFromShortExact (F := cellModule) attachmentExact quotientStalk e hFin hFree hBound
  refine ⟨E, hE, hi, boundary_f_comp_inclusion attachmentExact quotientStalk _, ?_, hQFin, hQFree, hQBound⟩
  have := hBound (m + 1) le_rfl
  exact transportedBoundary_eq disks α e.hom (ModuleCat.isZero_of_subsingleton _) _ _
    ((sectionHom_comp_g attachmentExact quotientStalk).trans
      (liftedAttachmentCellLift_comp_projection disks α).symm)

end Model

end

end HigherToposTheory.RelativeDiskAttachment
