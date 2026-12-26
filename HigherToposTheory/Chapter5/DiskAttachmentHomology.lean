module

public import HigherToposTheory.Chapter5.SimplicialDiskGenerators
public import HigherToposTheory.Chapter5.SingularDiskAttachment

import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Relative homology of a finite-model disk attachment

The relative homology of the attachment is concentrated in the dimension
of its disks. Its summands are the images of the disk homology under the
given characteristic maps into the singular pair of the actual old image.
-/

public section

open CategoryTheory Limits HomologicalComplex SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeDiskAttachment

noncomputable section

private theorem zeroDegree {P : SSetPair.{u}} {R : AddCommGrpCat.{u}} {k : ℕ}
    (h : IsEmpty (P.NewSimplex k)) : IsZero ((P.normalizedRelative R).X k) := by
  apply IsZero.of_iso _ (P.normalizedRelativeXIso R k)
  rw [IsZero.iff_id_eq_zero]
  apply Sigma.hom_ext
  exact fun x ↦ (h.false x).elim

private theorem zeroDifferential {P : SSetPair.{u}} {R : AddCommGrpCat.{u}} {n : ℕ}
    (h : ∀ k, k ≠ n → IsEmpty (P.NewSimplex k)) (i j : ℕ) :
    (P.normalizedRelative R).d i j = 0 := by
  by_cases hi : i = n
  · subst i
    by_cases hj : j = n
    · subst j
      exact (P.normalizedRelative R).shape n n (by simp)
    · exact (zeroDegree (R := R) (h j hj)).eq_of_tgt _ _
  · exact (zeroDegree (R := R) (h i hi)).eq_of_src _ _

private theorem zeroHomology {P : SSetPair.{u}} {R : AddCommGrpCat.{u}} {k : ℕ}
    (h : IsEmpty (P.NewSimplex k)) : IsZero (P.homology R k) := by
  have himg : IsIso (homologyMap (P.toNormalizedRelative R) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
  apply IsZero.of_iso _ (asIso (homologyMap (P.toNormalizedRelative R) k))
  exact (exactAt_iff_isZero_homology _ _).1 (.of_isZero (zeroDegree h))

private def degreeHomologyIso {K : ChainComplex AddCommGrpCat.{u} ℕ} {n : ℕ}
    (h : ∀ i j, K.d i j = 0) : K.X n ≅ K.homology n :=
  (K.iCyclesIso n _ rfl (h _ _)).symm ≪≫ K.isoHomologyπ _ n rfl (h _ _)

@[reassoc]
private theorem iCycles_degreeHomologyIso {K : ChainComplex AddCommGrpCat.{u} ℕ} {n : ℕ}
    (h : ∀ i j, K.d i j = 0) :
    K.iCycles n ≫ (degreeHomologyIso h).hom = K.homologyπ n := by
  simp [degreeHomologyIso]

private theorem degreeHomologyIso_naturality {K L : ChainComplex AddCommGrpCat.{u} ℕ} {n : ℕ}
    (hK : ∀ i j, K.d i j = 0) (hL : ∀ i j, L.d i j = 0) (g : K ⟶ L) :
    g.f n ≫ (degreeHomologyIso hL).hom = (degreeHomologyIso hK).hom ≫ homologyMap g n := by
  have := K.isIso_iCycles n _ rfl (hK _ _)
  apply (cancel_epi (K.iCycles n)).1
  rw [← cyclesMap_i_assoc, iCycles_degreeHomologyIso, iCycles_degreeHomologyIso_assoc,
    homologyπ_naturality]

private def relativeDegreeHomologyIso {P : SSetPair.{u}} (R : AddCommGrpCat.{u}) {n : ℕ}
    (h : ∀ k, k ≠ n → IsEmpty (P.NewSimplex k)) :
    (P.normalizedRelative R).X n ≅ P.homology R n :=
  haveI : IsIso (homologyMap (P.toNormalizedRelative R) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  degreeHomologyIso (zeroDifferential h) ≪≫ (asIso (homologyMap (P.toNormalizedRelative R) n)).symm

private theorem relativeDegreeHomologyIso_naturality {P Q : SSetPair.{u}}
    (R : AddCommGrpCat.{u}) {n : ℕ} (hP : ∀ k, k ≠ n → IsEmpty (P.NewSimplex k))
    (hQ : ∀ k, k ≠ n → IsEmpty (Q.NewSimplex k)) (g : P ⟶ Q) :
    (SSetPair.normalizedRelativeMap R g).f n ≫ (relativeDegreeHomologyIso R hQ).hom =
      (relativeDegreeHomologyIso R hP).hom ≫ SSetPair.homologyMap g R n := by
  have : IsIso (homologyMap (Q.toNormalizedRelative R) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  have : IsIso (homologyMap (P.toNormalizedRelative R) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  have hn : SSetPair.homologyMap g R n ≫ homologyMap (Q.toNormalizedRelative R) n =
      homologyMap (P.toNormalizedRelative R) n ≫ homologyMap (SSetPair.normalizedRelativeMap R g) n :=
    (HomologicalComplex.homologyMap_comp _ _ _).symm.trans ((congrArg (fun α ↦ homologyMap α n)
      (SSetPair.toNormalizedRelative_naturality R g).symm).trans (HomologicalComplex.homologyMap_comp _ _ _))
  apply (cancel_mono (homologyMap (Q.toNormalizedRelative R) n)).1
  simp only [relativeDegreeHomologyIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, hn, IsIso.inv_hom_id_assoc]
  exact degreeHomologyIso_naturality _ _ _

private def relativeClass {P : SSetPair.{u}} (R : AddCommGrpCat.{u}) {n : ℕ}
    (h : ∀ k, k ≠ n → IsEmpty (P.NewSimplex k)) (x : P.NewSimplex n) :
    R ⟶ P.homology R n :=
  P.normalizedRelativeGenerator R x ≫ (relativeDegreeHomologyIso R h).hom

@[reassoc]
private theorem relativeClass_naturality {P Q : SSetPair.{u}}
    (R : AddCommGrpCat.{u}) {n : ℕ} (hP : ∀ k, k ≠ n → IsEmpty (P.NewSimplex k))
    (hQ : ∀ k, k ≠ n → IsEmpty (Q.NewSimplex k)) (g : P ⟶ Q)
    (x : P.NewSimplex n) (y : Q.NewSimplex n) (h : g.right.app _ x.val.val = y.val.val) :
    relativeClass R hP x ≫ SSetPair.homologyMap g R n = relativeClass R hQ y := by
  unfold relativeClass
  rw [Category.assoc, ← relativeDegreeHomologyIso_naturality R hP hQ,
    SSetPair.normalizedRelativeGenerator_map_assoc R g x y h]

private def sigmaIndexIso {J K : Type u} (A : AddCommGrpCat.{u}) (e : J ≃ K) :
    (∐ fun _ : J ↦ A) ≅ ∐ fun _ : K ↦ A where
  hom := Sigma.desc (fun j ↦ Sigma.ι (fun _ : K ↦ A) (e j))
  inv := Sigma.desc (fun k ↦ Sigma.ι (fun _ : J ↦ A) (e.symm k))
  hom_inv_id := by
    apply Sigma.hom_ext
    intro j
    simp
  inv_hom_id := by
    apply Sigma.hom_ext
    intro k
    simp

private def sigmaCopiesIso {J : Type u} {A B : AddCommGrpCat.{u}} (e : A ≅ B) :
    (∐ fun _ : J ↦ A) ≅ ∐ fun _ : J ↦ B where
  hom := Sigma.desc (fun j ↦ e.hom ≫ Sigma.ι (fun _ : J ↦ B) j)
  inv := Sigma.desc (fun j ↦ e.inv ≫ Sigma.ι (fun _ : J ↦ A) j)
  hom_inv_id := by
    apply Sigma.hom_ext
    intro j
    simp
  inv_hom_id := by
    apply Sigma.hom_ext
    intro j
    simp

private def sigmaUniqueIso {J : Type u} [Unique J] (A : AddCommGrpCat.{u}) :
    A ≅ ∐ fun _ : J ↦ A where
  hom := Sigma.ι (fun _ : J ↦ A) default
  inv := Sigma.desc fun _ : J ↦ 𝟙 A
  hom_inv_id := by simp
  inv_hom_id := by
    apply Sigma.hom_ext
    intro j
    rw [Unique.eq_default j]
    simp

/-- The top relative homology of a simplicial disk pair is one copy of the
coefficients. This fixes a generator via the identity simplex. -/
def diskTopHomologyIso (n : ℕ) (R : AddCommGrpCat.{u}) :
    R ≅ (simplexDiskPair.{u} n).homology R n :=
  sigmaUniqueIso (J := (simplexDiskPair n).NewSimplex n) R ≪≫
    ((simplexDiskPair n).normalizedRelativeXIso R n).symm ≪≫
    relativeDegreeHomologyIso R (isEmpty_diskNewSimplex (n := n))

private theorem diskTopHomologyIso_hom (n : ℕ) (R : AddCommGrpCat.{u}) :
    (diskTopHomologyIso n R).hom =
      relativeClass R (isEmpty_diskNewSimplex (n := n)) (diskNewSimplex n) := by
  dsimp only [diskTopHomologyIso, sigmaUniqueIso, Iso.trans_hom, Iso.symm_hom, relativeClass]
  have h := (simplexDiskPair n).normalizedRelativeGenerator_XIso R (diskNewSimplex n)
  rw [← Unique.eq_default (diskNewSimplex n), ← h, Category.assoc, Iso.hom_inv_id_assoc]

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {J : Type u} {n : ℕ}
  (disks : J → RealizedRelativeDisk (Arrow.mk f) n)

/-- The singular homology of the attachment relative to the actual old-stage
image vanishes outside the attachment degree. -/
theorem isZero_singularAttachmentHomology (hX : FiniteCellAssembly.Model X)
    (R : AddCommGrpCat.{u}) (k : ℕ) (hk : k ≠ n) :
    IsZero ((singularSubsetPair (Set.range (oldIn disks))).homology R k) := by
  have := isIso_homologyMap_singularComparison disks hX R k
  exact (zeroHomology (R := R) (isEmpty_newSimplex disks k hk)).of_iso
    (asIso (SSetPair.homologyMap (singularComparison disks) R k)).symm

/-- The coproduct of the relative disk homology groups is the relative singular
homology of the attachment in the disk degree. The summand maps are the
literal characteristic maps. -/
def singularAttachmentHomologyIso (hX : FiniteCellAssembly.Model X) (R : AddCommGrpCat.{u}) :
    (∐ fun _ : J ↦ (simplexDiskPair.{u} n).homology R n) ≅
      (singularSubsetPair (Set.range (oldIn disks))).homology R n :=
  haveI := isIso_homologyMap_singularComparison disks hX R n
  sigmaCopiesIso (diskTopHomologyIso n R).symm ≪≫
    sigmaIndexIso R (cellNewSimplexEquiv disks) ≪≫
    ((simplicialAttachmentPair disks).normalizedRelativeXIso R n).symm ≪≫
    relativeDegreeHomologyIso R (isEmpty_newSimplex disks) ≪≫
    asIso (SSetPair.homologyMap (singularComparison disks) R n)

@[reassoc]
theorem ι_singularAttachmentHomologyIso (hX : FiniteCellAssembly.Model X)
    (R : AddCommGrpCat.{u}) (j : J) :
    Sigma.ι _ j ≫ (singularAttachmentHomologyIso disks hX R).hom =
      SSetPair.homologyMap (characteristicSingularPairMap disks j) R n := by
  dsimp only [singularAttachmentHomologyIso, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    sigmaCopiesIso, sigmaIndexIso]
  simp only [Category.assoc, Sigma.ι_comp_desc_assoc, cellNewSimplexEquiv_apply]
  change (diskTopHomologyIso n R).inv ≫
    Sigma.ι (fun _ : (simplicialAttachmentPair disks).NewSimplex n ↦ R) (cellNewSimplex disks j) ≫ _ =
      SSetPair.homologyMap (characteristicSingularPairMap disks j) R n
  rw [← (simplicialAttachmentPair disks).normalizedRelativeGenerator_XIso R (cellNewSimplex disks j)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hgen : relativeClass R (isEmpty_diskNewSimplex (n := n)) (diskNewSimplex n) ≫
      SSetPair.homologyMap (simplicialCellPair disks j) R n =
      relativeClass R (isEmpty_newSimplex disks) (cellNewSimplex disks j) :=
    relativeClass_naturality R _ _ (simplicialCellPair disks j) _ _ (simplicialCellPair_top disks j)
  change (diskTopHomologyIso n R).inv ≫
      relativeClass R (isEmpty_newSimplex disks) (cellNewSimplex disks j) ≫ _ = _
  rw [← hgen, ← diskTopHomologyIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← SSetPair.homologyMap_comp, simplicialCellPair_singularComparison]

private def finsuppCoefficientsIso (J : Type u) (A : AddCommGrpCat.{u}) :
    AddCommGrpCat.of (J →₀ A) ≅ ∐ fun _ : J ↦ A :=
  let F := forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}
  IsColimit.coconePointUniqueUpToIso
    (isColimitCofanMkObjOfIsColimit F (fun _ : J ↦ ModuleCat.of ℤ A) _
      (ModuleCat.finsuppCoconeIsColimit ℤ A J))
    (coproductIsCoproduct _)

private theorem finsuppCoefficientsIso_single {J : Type u} (A : AddCommGrpCat.{u})
    (j : J) (x : A) :
    (finsuppCoefficientsIso J A).hom (Finsupp.single j x) = Sigma.ι (fun _ : J ↦ A) j x := by
  let F := forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}
  exact ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitCofanMkObjOfIsColimit F (fun _ : J ↦ ModuleCat.of ℤ A) _
      (ModuleCat.finsuppCoconeIsColimit ℤ A J))
    (coproductIsCoproduct _) ⟨j⟩) x

/-- With a specified disk orientation, the characteristic classes form an
integral basis of the relative singular homology of the attachment. -/
theorem exists_basis_integralSingularAttachmentHomology (hX : FiniteCellAssembly.Model X)
    (orientation : ULift.{u} ℤ ≃+
      (simplexDiskPair.{u} n).homology (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) n) :
    ∃ basis : Module.Basis J ℤ
        ((singularSubsetPair (Set.range (oldIn disks))).homology (C := AddCommGrpCat.{u})
          (AddCommGrpCat.of (ULift.{u} ℤ)) n),
      ∀ j, basis j = SSetPair.homologyMap (C := AddCommGrpCat.{u})
        (characteristicSingularPairMap disks j) (AddCommGrpCat.of (ULift.{u} ℤ)) n (orientation (ULift.up 1)) := by
  classical
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  let H := (simplexDiskPair.{u} n).homology R n
  let α : ℤ ≃ₗ[ℤ] H := (AddEquiv.ulift.symm.trans orientation).toIntLinearEquiv
  let e := finsuppCoefficientsIso J H ≪≫ singularAttachmentHomologyIso disks hX R
  refine ⟨Finsupp.basisSingleOne.map
    ((Finsupp.mapRange.linearEquiv α).trans e.addCommGroupIsoToAddEquiv.toIntLinearEquiv), ?_⟩
  intro j
  have hh := ConcreteCategory.congr_hom (ι_singularAttachmentHomologyIso disks hX R j)
    (orientation (ULift.up 1))
  simp only [Module.Basis.map_apply, Finsupp.coe_basisSingleOne, LinearEquiv.trans_apply,
    Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single]
  change (singularAttachmentHomologyIso disks hX R).hom
      ((finsuppCoefficientsIso J H).hom (Finsupp.single j (orientation (ULift.up 1)))) = _
  rw [finsuppCoefficientsIso_single]
  exact hh

/-- Outside the disk degree, a vanishing homology group of the old stage
remains zero in the attachment. -/
theorem isZero_singularHomology_attachment (hX : FiniteCellAssembly.Model X)
    (R : AddCommGrpCat.{u}) (k : ℕ) (hk : k ≠ n)
    (hOld : IsZero ((TopCat.toSSet.obj X).homology R k)) :
    IsZero ((TopCat.toSSet.obj (attachment disks)).homology R k) := by
  let P := singularSubsetPair (Set.range (oldIn disks))
  let e := (SSet.homologyFunctor R k).mapIso (TopCat.toSSet.mapIso (oldInRangeIso disks))
  have hLeft : IsZero (P.left.homology R k) := hOld.of_iso e.symm
  exact (P.homology_exact₂ R k).isZero_of_both_isZero hLeft
    (isZero_singularAttachmentHomology disks hX R k hk)

/-- When the old stage has no homology in the disk degree, the attachment's
absolute integral homology in that degree embeds into its free relative group.
The result applies to the old-stage model used by the attachment construction. -/
theorem integralSingularHomology_attachment_isTorsionFree_top (hX : FiniteCellAssembly.Model X)
    (hOld : IsZero ((TopCat.toSSet.obj X).homology (AddCommGrpCat.of (ULift.{u} ℤ)) n)) :
    Module.IsTorsionFree ℤ ((TopCat.toSSet.obj (attachment disks)).homology
      (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) n) := by
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  let P := singularSubsetPair (Set.range (oldIn disks))
  let e := (SSet.homologyFunctor R n).mapIso (TopCat.toSSet.mapIso (oldInRangeIso disks))
  have hLeft : IsZero (P.left.homology R n) := hOld.of_iso e.symm
  have hπ : Mono (P.homologyπ R n) :=
    (P.homology_exact₂ R n).mono_g (hLeft.eq_of_src _ _)
  let orientation := (diskTopHomologyIso n R).addCommGroupIsoToAddEquiv
  obtain ⟨b, _⟩ := exists_basis_integralSingularAttachmentHomology disks hX orientation
  have : Module.Free ℤ (P.homology (C := AddCommGrpCat.{u}) R n) := Module.Free.of_basis b
  exact Function.Injective.moduleIsTorsionFree (P.homologyπ R n).hom.toIntLinearMap
    ((AddCommGrpCat.mono_iff_injective _).1 hπ) (map_smul _)

end

end HigherToposTheory.RelativeDiskAttachment
