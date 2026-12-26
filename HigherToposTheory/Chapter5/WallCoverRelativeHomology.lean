module

public import HigherToposTheory.Chapter5.WallCoverCellBasis
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions

import all HigherToposTheory.Chapter5.DiskAttachmentHomology
import all HigherToposTheory.Chapter5.SimplicialCoveringHomology
import all HigherToposTheory.Chapter5.SimplicialDiskGenerators
import all HigherToposTheory.Chapter5.NormalizedSimplicialPairs
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The relative group-ring chains of a lifted Wall attachment

The normalized cover inclusion sends each old generator to the same
generator in the attachment. Its cokernel is free on the actual new top
simplices, with one chosen lift of every disk as a group-ring generator.
The underlying integral homology is the relative homology of the covered
simplicial pair.
-/

public section

open CategoryTheory Limits HomologicalComplex Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeDiskAttachment

noncomputable section

variable {G : Type u} [Group G]

private abbrev GroupRing (G : Type u) [Group G] := MonoidAlgebra ℤ G

/-- Quotient the equivariant normalized cover chains by those of the old subobject. -/
abbrev coverNormalizedRelative (P : SSetPair.{u}) (α : P.right ⟶ BG G) :
    ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ :=
  cokernel (coverNormalizedChainComplexMap P.hom α)

private abbrev coverNormalizedRelativeπ (P : SSetPair.{u}) (α : P.right ⟶ BG G) :=
  cokernel.π (coverNormalizedChainComplexMap P.hom α)

private abbrev forgetCoverModule (G : Type u) [Group G] :=
  forget₂ (ModuleCat.{u} (MonoidAlgebra ℤ G)) AddCommGrpCat.{u}

private abbrev forgetCoverComplex (G : Type u) [Group G] :=
  (forgetCoverModule G).mapHomologicalComplex (ComplexShape.down ℕ)

private def coverNormalizedUnderlyingIso {S : SSet.{u}} (α : S ⟶ BG G) :
    (forgetCoverComplex G).obj (coverNormalizedChainComplex α) ≅
      (simplicialCover α).normalizedChainComplex coeffInt.{u} :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun i j _ ↦ by
    ext x
    rfl)

private theorem coverNormalizedUnderlyingIso_naturality {S T : SSet.{u}}
    (f : S ⟶ T) (α : T ⟶ BG G) :
    (forgetCoverComplex G).map (coverNormalizedChainComplexMap f α) ≫
        (coverNormalizedUnderlyingIso α).hom =
      (coverNormalizedUnderlyingIso (f ≫ α)).hom ≫
        SSet.normalizedChainComplexMap (simplicialCover.map f α) coeffInt.{u} := by
  ext n x
  rfl

private def coverNormalizedRelativeUnderlyingIso (P : SSetPair.{u}) (α : P.right ⟶ BG G) :
    (forgetCoverComplex G).obj (coverNormalizedRelative P α) ≅
      (coveredAttachmentPair P α).normalizedRelative coeffInt.{u} :=
  PreservesCokernel.iso (forgetCoverComplex G) (coverNormalizedChainComplexMap P.hom α) ≪≫
    cokernel.mapIso _ _ (coverNormalizedUnderlyingIso (P.hom ≫ α))
      (coverNormalizedUnderlyingIso α) (coverNormalizedUnderlyingIso_naturality P.hom α)

/-- Forgetting the group-ring action on relative cover homology yields the
integral relative simplicial homology of the actual covered pair. -/
def coverNormalizedRelativeIntegralHomologyIso (P : SSetPair.{u}) (α : P.right ⟶ BG G)
    (n : ℕ) :
    (forget₂ (ModuleCat.{u} (MonoidAlgebra ℤ G)) AddCommGrpCat.{u}).obj
        ((coverNormalizedRelative P α).homology n) ≅
      (coveredAttachmentPair P α).homology (AddCommGrpCat.of (ULift.{u} ℤ)) n :=
  (((coverNormalizedRelative P α).sc n).mapHomologyIso (forgetCoverModule G)).symm ≪≫
    (homologyFunctor _ _ n).mapIso (coverNormalizedRelativeUnderlyingIso P α) ≪≫
    (asIso (homologyMap ((coveredAttachmentPair P α).toNormalizedRelative coeffInt.{u}) n)).symm

@[reassoc]
private theorem coverNormalizedRelativeUnderlyingIso_π
    (P : SSetPair.{u}) (α : P.right ⟶ BG G) :
    (forgetCoverComplex G).map (coverNormalizedRelativeπ P α) ≫
        (coverNormalizedRelativeUnderlyingIso P α).hom =
      (coverNormalizedUnderlyingIso α).hom ≫
        (coveredAttachmentPair P α).normalizedRelativeπ coeffInt.{u} := by
  simp only [coverNormalizedRelativeUnderlyingIso, Iso.trans_hom, ← Category.assoc,
    PreservesCokernel.π_iso_hom]
  exact cokernel.π_desc _ _ _

private theorem coverNormalizedRelativeUnderlyingIso_naturality {P Q : SSetPair.{u}}
    (g : P ⟶ Q) (β : Q.right ⟶ BG G)
    (gCover : coveredAttachmentPair P (g.right ≫ β) ⟶ coveredAttachmentPair Q β)
    (hg : gCover.right = simplicialCover.map g.right β)
    (f : coverNormalizedRelative P (g.right ≫ β) ⟶ coverNormalizedRelative Q β)
    (hf : coverNormalizedRelativeπ P (g.right ≫ β) ≫ f =
      coverNormalizedChainComplexMap g.right β ≫ coverNormalizedRelativeπ Q β) :
    (forgetCoverComplex G).map f ≫ (coverNormalizedRelativeUnderlyingIso Q β).hom =
      (coverNormalizedRelativeUnderlyingIso P (g.right ≫ β)).hom ≫
        SSetPair.normalizedRelativeMap coeffInt.{u} gCover := by
  let F := forgetCoverComplex G
  let i := coverNormalizedChainComplexMap P.hom (g.right ≫ β)
  have hi : F.map (cokernel.π i) = cokernel.π (F.map i) ≫ (PreservesCokernel.iso F i).inv :=
    (Iso.eq_comp_inv (PreservesCokernel.iso F i)).2 (PreservesCokernel.π_iso_hom F i)
  have : Epi (F.map (coverNormalizedRelativeπ P (g.right ≫ β))) := by
    change Epi (F.map (cokernel.π i))
    rw [hi]
    infer_instance
  apply (cancel_epi (F.map (coverNormalizedRelativeπ P (g.right ≫ β)))).1
  have hf' := F.congr_map hf
  rw [F.map_comp, F.map_comp] at hf'
  calc
    F.map (coverNormalizedRelativeπ P (g.right ≫ β)) ≫ F.map f ≫
        (coverNormalizedRelativeUnderlyingIso Q β).hom =
      F.map (coverNormalizedChainComplexMap g.right β) ≫
        (coverNormalizedUnderlyingIso β).hom ≫
        (coveredAttachmentPair Q β).normalizedRelativeπ coeffInt.{u} := by
      rw [← Category.assoc, hf', Category.assoc, coverNormalizedRelativeUnderlyingIso_π]
    _ = (coverNormalizedUnderlyingIso (g.right ≫ β)).hom ≫
        SSet.normalizedChainComplexMap (simplicialCover.map g.right β) coeffInt.{u} ≫
        (coveredAttachmentPair Q β).normalizedRelativeπ coeffInt.{u} :=
      (reassoc_of% (coverNormalizedUnderlyingIso_naturality g.right β)) _
    _ = (coverNormalizedUnderlyingIso (g.right ≫ β)).hom ≫
        ((coveredAttachmentPair P (g.right ≫ β)).normalizedRelativeπ coeffInt.{u} ≫
          SSetPair.normalizedRelativeMap coeffInt.{u} gCover) := by
      have h := SSetPair.normalizedRelativeπ_map coeffInt.{u} gCover
      rw [hg] at h
      exact congrArg ((coverNormalizedUnderlyingIso (g.right ≫ β)).hom ≫ ·) h.symm
    _ = _ := ((reassoc_of% (coverNormalizedRelativeUnderlyingIso_π P (g.right ≫ β)))
      (SSetPair.normalizedRelativeMap coeffInt.{u} gCover)).symm

/-- The integral comparison commutes with maps of covered pairs and their induced
maps of relative group-ring chains. The quotient square specifies the induced map. -/
@[reassoc]
theorem coverNormalizedRelativeIntegralHomologyIso_naturality {P Q : SSetPair.{u}}
    (g : P ⟶ Q) (β : Q.right ⟶ BG G)
    (gCover : coveredAttachmentPair P (g.right ≫ β) ⟶ coveredAttachmentPair Q β)
    (hg : gCover.right = simplicialCover.map g.right β)
    (f : coverNormalizedRelative P (g.right ≫ β) ⟶ coverNormalizedRelative Q β)
    (hf : cokernel.π (coverNormalizedChainComplexMap P.hom (g.right ≫ β)) ≫ f =
      coverNormalizedChainComplexMap g.right β ≫ cokernel.π (coverNormalizedChainComplexMap Q.hom β))
    (n : ℕ) :
    (forget₂ (ModuleCat.{u} (MonoidAlgebra ℤ G)) AddCommGrpCat.{u}).map (homologyMap f n) ≫
        (coverNormalizedRelativeIntegralHomologyIso Q β n).hom =
      (coverNormalizedRelativeIntegralHomologyIso P (g.right ≫ β) n).hom ≫
        SSetPair.homologyMap gCover (AddCommGrpCat.of (ULift.{u} ℤ)) n := by
  let A := coveredAttachmentPair P (g.right ≫ β)
  let B := coveredAttachmentPair Q β
  have hforget := ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor _ _ n).map f) (forgetCoverModule G)
  change (forgetCoverModule G).map (homologyMap f n) ≫
      (((coverNormalizedRelative Q β).sc n).mapHomologyIso (forgetCoverModule G)).inv =
    (((coverNormalizedRelative P (g.right ≫ β)).sc n).mapHomologyIso (forgetCoverModule G)).inv ≫
      homologyMap ((forgetCoverComplex G).map f) n at hforget
  have hquot := congrArg (fun k ↦ homologyMap k n)
    (coverNormalizedRelativeUnderlyingIso_naturality g β gCover hg f hf)
  simp only [HomologicalComplex.homologyMap_comp] at hquot
  have hnorm := congrArg (fun k ↦ homologyMap k n)
    (SSetPair.toNormalizedRelative_naturality coeffInt.{u} gCover)
  simp only [HomologicalComplex.homologyMap_comp] at hnorm
  apply (cancel_mono (homologyMap (B.toNormalizedRelative coeffInt.{u}) n)).1
  simp only [coverNormalizedRelativeIntegralHomologyIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map, asIso_inv, Category.assoc]
  change _ ≫ _ ≫ _ ≫ inv (homologyMap (B.toNormalizedRelative coeffInt.{u}) n) ≫
      homologyMap (B.toNormalizedRelative coeffInt.{u}) n =
    _ ≫ _ ≫ inv (homologyMap (A.toNormalizedRelative coeffInt.{u}) n) ≫
      homologyMap (SSetPair.chainComplexMap gCover coeffInt.{u}) n ≫
      homologyMap (B.toNormalizedRelative coeffInt.{u}) n
  rw [IsIso.inv_hom_id, Category.comp_id, reassoc_of% hforget, hquot,
    ← hnorm, IsIso.inv_hom_id_assoc]


private theorem degreeEquiv_symm_single_one {S : SSet.{u}} (α : S ⟶ BG G)
    (k : ℕ) (x : S.nonDegenerate k) :
    (coverNormalizedChainComplex_degreeEquiv α k).symm (Finsupp.single x 1) =
      coverNormalizedSimplex α (x.val, (1 : G)) 1 := by
  apply (coverNormalizedChainComplex_degreeEquiv α k).injective
  rw [LinearEquiv.apply_symm_apply, coverNormalizedChainComplex_degreeEquiv_ι,
    ← MonoidAlgebra.one_def]

private def degreeIso {S : SSet.{u}} (α : S ⟶ BG G) (k : ℕ) :
    (coverNormalizedChainComplex α).X k ≅ (ModuleCat.free (GroupRing G)).obj (S.nonDegenerate k) :=
  (coverNormalizedChainComplex_degreeEquiv α k).toModuleIso

private theorem degreeIso_inv_generator {S : SSet.{u}} (α : S ⟶ BG G)
    {k : ℕ} (x : S.nonDegenerate k) :
    (degreeIso α k).inv (ModuleCat.freeMk x) =
      coverNormalizedSimplex α (x.val, (1 : G)) 1 :=
  degreeEquiv_symm_single_one α k x

private theorem degreeIso_naturality (P : SSetPair.{u}) (α : P.right ⟶ BG G) (k : ℕ) :
    (coverNormalizedChainComplexMap P.hom α).f k ≫ (degreeIso α k).hom =
      (degreeIso (P.hom ≫ α) k).hom ≫
        (ModuleCat.free (GroupRing G)).map (TypeCat.ofHom (P.nonDegenerateIn k)) := by
  apply (cancel_epi (degreeIso (P.hom ≫ α) k).inv).1
  simp only [Iso.inv_hom_id_assoc]
  apply (cancel_mono (degreeIso α k).inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply ModuleCat.free_hom_ext
  intro x
  simp only [ModuleCat.comp_apply, ModuleCat.free_map_apply, TypeCat.ofHom_apply, degreeIso_inv_generator]
  exact coverNormalizedChainComplexMap_simplex P.hom α x.val 1 1

private def freeComplementProjection {R A B : Type u} [Ring R] (i : A → B) :
    (ModuleCat.free R).obj B ⟶ (ModuleCat.free R).obj ((Set.range i)ᶜ : Set B) := by
  classical
  exact ModuleCat.freeDesc (TypeCat.ofHom fun b ↦
    if h : b ∈ Set.range i then 0 else ModuleCat.freeMk ⟨b, h⟩)

private theorem freeComplementProjection_apply {R A B : Type u} [Ring R] (i : A → B) (b : B) :
    freeComplementProjection (R := R) i (ModuleCat.freeMk b) =
      (by classical exact if h : b ∈ Set.range i then 0 else ModuleCat.freeMk ⟨b, h⟩) := by
  classical
  exact ModuleCat.freeDesc_apply _ b

private abbrev freeCofork {R A B : Type u} [Ring R] (i : A → B) :
    CokernelCofork ((ModuleCat.free R).map (TypeCat.ofHom i)) :=
  CokernelCofork.ofπ (freeComplementProjection i) (by
    apply ModuleCat.free_hom_ext
    intro a
    simp [freeComplementProjection_apply])

private theorem freeCofork_π_generator {R A B : Type u} [Ring R]
    (i : A → B) (x : ((Set.range i)ᶜ : Set B)) :
    (freeCofork (R := R) i).π (ModuleCat.freeMk x.val) = ModuleCat.freeMk x := by
  classical
  change freeComplementProjection i (ModuleCat.freeMk x.val) = _
  have hx : x.val ∉ Set.range i := x.property
  rw [freeComplementProjection_apply, dite_eq_right hx]

private def freeCoforkIsColimit {R A B : Type u} [Ring R] (i : A → B) :
    IsColimit (freeCofork (R := R) i) := by
  classical
  let F := ModuleCat.free R
  refine Limits.isColimitAux _
    (fun s ↦ ModuleCat.freeDesc (TypeCat.ofHom fun x : ((Set.range i)ᶜ : Set B) ↦
      s.π (ModuleCat.freeMk x.val))) ?_ ?_
  · intro s
    apply ModuleCat.free_hom_ext
    intro b
    by_cases hb : b ∈ Set.range i
    · obtain ⟨a, rfl⟩ := hb
      have h : s.π (ModuleCat.freeMk (i a)) = 0 := by
        have hs := congrArg (fun p : F.obj A ⟶ s.pt ↦ p (ModuleCat.freeMk a)) s.condition
        change s.π (F.map (TypeCat.ofHom i) (ModuleCat.freeMk a)) = 0 at hs
        rw [ModuleCat.free_map_apply] at hs
        exact hs
      simp [freeComplementProjection_apply, h]
    · rw [ModuleCat.comp_apply, freeCofork_π_generator i (⟨b, hb⟩ : ((Set.range i)ᶜ : Set B))]
      simp
  · intro s m hm
    apply ModuleCat.free_hom_ext
    intro x
    have h := congrArg (fun p : F.obj B ⟶ s.pt ↦ p (ModuleCat.freeMk x.val)) hm
    change m ((freeCofork (R := R) i).π (ModuleCat.freeMk x.val)) = s.π (ModuleCat.freeMk x.val) at h
    rw [freeCofork_π_generator] at h
    simpa only [ModuleCat.freeDesc_apply, TypeCat.ofHom_apply] using h

/-- The normalized relative cover chains in each degree are free on the new base simplices.
Each standard generator represents its lift with deck label one. -/
def coverNormalizedRelativeXIso (P : SSetPair.{u}) (α : P.right ⟶ BG G) (k : ℕ) :
    (coverNormalizedRelative P α).X k ≅ (ModuleCat.free (MonoidAlgebra ℤ G)).obj (P.NewSimplex k) :=
  PreservesCokernel.iso (eval _ _ k) (coverNormalizedChainComplexMap P.hom α) ≪≫
    cokernel.mapIso _ _ (degreeIso (P.hom ≫ α) k) (degreeIso α k)
      (degreeIso_naturality P α k) ≪≫
    (cokernelIsCokernel _).coconePointUniqueUpToIso (freeCoforkIsColimit (P.nonDegenerateIn k))

/-- The chain of the lift with deck label one, taken modulo the old cover chains. -/
def coverNormalizedRelativeGenerator (P : SSetPair.{u}) (α : P.right ⟶ BG G)
    {k : ℕ} (x : P.NewSimplex k) : (coverNormalizedRelative P α).X k :=
  (coverNormalizedRelativeπ P α).f k (coverNormalizedSimplex α (x.val.val, (1 : G)) 1)

private theorem coverNormalizedRelative_π_XIso (P : SSetPair.{u}) (α : P.right ⟶ BG G) (k : ℕ) :
    (coverNormalizedRelativeπ P α).f k ≫ (coverNormalizedRelativeXIso P α k).hom =
      (degreeIso α k).hom ≫ (freeCofork (R := GroupRing G) (P.nonDegenerateIn k)).π := by
  let F := eval (ModuleCat.{u} (GroupRing G)) (ComplexShape.down ℕ) k
  let i := coverNormalizedChainComplexMap P.hom α
  let j := (ModuleCat.free (GroupRing G)).map (TypeCat.ofHom (P.nonDegenerateIn k))
  let a := degreeIso (P.hom ≫ α) k
  let b := degreeIso α k
  let e := PreservesCokernel.iso F i
  let q := cokernel.mapIso (F.map i) j a b (degreeIso_naturality P α k)
  let s : cokernel j ≅ (ModuleCat.free (GroupRing G)).obj (P.NewSimplex k) :=
    (cokernelIsCokernel j).coconePointUniqueUpToIso (freeCoforkIsColimit (P.nonDegenerateIn k))
  have hπ : (coverNormalizedRelativeπ P α).f k ≫ (PreservesCokernel.iso F i).hom =
      cokernel.π (F.map i) := PreservesCokernel.π_iso_hom F i
  have hm : cokernel.π (F.map i) ≫ q.hom =
      b.hom ≫ cokernel.π j := cokernel.π_desc _ _ _
  have hs : cokernel.π j ≫ s.hom = (freeCofork (R := GroupRing G) (P.nonDegenerateIn k)).π :=
    (cokernelIsCokernel j).comp_coconePointUniqueUpToIso_hom
      (freeCoforkIsColimit (P.nonDegenerateIn k)) WalkingParallelPair.one
  change (coverNormalizedRelativeπ P α).f k ≫ (e ≪≫ (q ≪≫ s)).hom = _
  simp only [Iso.trans_hom]
  rw [reassoc_of% hπ, reassoc_of% hm, hs]

@[simp]
theorem coverNormalizedRelativeGenerator_XIso (P : SSetPair.{u}) (α : P.right ⟶ BG G)
    {k : ℕ} (x : P.NewSimplex k) :
    (coverNormalizedRelativeXIso P α k).hom (coverNormalizedRelativeGenerator P α x) =
      ModuleCat.freeMk x := by
  rw [coverNormalizedRelativeGenerator, ← degreeIso_inv_generator α x.val,
    ← ModuleCat.comp_apply, coverNormalizedRelative_π_XIso, ModuleCat.comp_apply]
  simp only [Iso.inv_hom_id_apply]
  exact freeCofork_π_generator (P.nonDegenerateIn k) x

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {J : Type u} {n : ℕ}
  (disks : J → RealizedRelativeDisk (Arrow.mk f) n)
  (α : simplicialAttachment disks ⟶ BG G)

/-- There are no relative group-ring chains outside the dimension of the attached disks. -/
theorem isZero_liftedAttachmentChains (k : ℕ) (hk : k ≠ n) :
    IsZero ((coverNormalizedRelative (simplicialAttachmentPair disks) α).X k) := by
  have h : IsZero ((ModuleCat.free (GroupRing G)).obj ((simplicialAttachmentPair disks).NewSimplex k)) := by
    rw [IsZero.iff_id_eq_zero]
    exact ModuleCat.free_hom_ext (fun x : (simplicialAttachmentPair disks).NewSimplex k ↦
      False.elim ((isEmpty_newSimplex disks k hk).false x))
  exact h.of_iso (coverNormalizedRelativeXIso (simplicialAttachmentPair disks) α k)

private theorem liftedAttachment_d (i j : ℕ) :
    (coverNormalizedRelative (simplicialAttachmentPair disks) α).d i j = 0 := by
  by_cases hi : i = n
  · subst i
    by_cases hj : j = n
    · subst j
      exact (coverNormalizedRelative (simplicialAttachmentPair disks) α).shape n n (by simp)
    · exact (isZero_liftedAttachmentChains disks α j hj).eq_of_tgt _ _
  · exact (isZero_liftedAttachmentChains disks α i hi).eq_of_src _ _

/-- There is no relative cover homology outside the dimension of the attached disks. -/
theorem isZero_liftedAttachmentHomology (k : ℕ) (hk : k ≠ n) :
    IsZero ((coverNormalizedRelative (simplicialAttachmentPair disks) α).homology k) :=
  (exactAt_iff_isZero_homology _ _).1
    (.of_isZero (isZero_liftedAttachmentChains disks α k hk))

private def liftedAttachmentDegreeHomologyIso :
    (coverNormalizedRelative (simplicialAttachmentPair disks) α).X n ≅
      (coverNormalizedRelative (simplicialAttachmentPair disks) α).homology n :=
  let C := coverNormalizedRelative (simplicialAttachmentPair disks) α
  (C.iCyclesIso n _ rfl (liftedAttachment_d disks α _ _)).symm ≪≫
    C.isoHomologyπ _ n rfl (liftedAttachment_d disks α _ _)

/-- The homology class of the actual top simplex of a disk, lifted with deck label one. -/
def liftedAttachmentCellClass (j : J) :
    (coverNormalizedRelative (simplicialAttachmentPair disks) α).homology n :=
  (liftedAttachmentDegreeHomologyIso disks α).hom
    (coverNormalizedRelativeGenerator (simplicialAttachmentPair disks) α (cellNewSimplex disks j))

/-- The chosen lifts of the actual characteristic disks form a basis over the group ring. -/
theorem exists_basis_liftedAttachmentHomology :
    ∃ basis : Module.Basis J (MonoidAlgebra ℤ G)
        ((coverNormalizedRelative (simplicialAttachmentPair disks) α).homology n),
      ∀ j, basis j = liftedAttachmentCellClass disks α j := by
  classical
  let P := simplicialAttachmentPair disks
  let e := coverNormalizedRelativeXIso P α n
  let h := liftedAttachmentDegreeHomologyIso disks α
  let s : (J →₀ MonoidAlgebra ℤ G) ≃ₗ[MonoidAlgebra ℤ G]
      (P.NewSimplex n →₀ MonoidAlgebra ℤ G) :=
    Finsupp.domLCongr (cellNewSimplexEquiv disks)
  refine ⟨Finsupp.basisSingleOne.map (s.trans (e.symm ≪≫ h).toLinearEquiv), ?_⟩
  intro j
  rw [Module.Basis.map_apply, Finsupp.coe_basisSingleOne]
  change h.hom (e.inv (s (Finsupp.single j 1))) = _
  have hs : s (Finsupp.single j 1) = ModuleCat.freeMk (cellNewSimplex disks j) := by
    change s (Finsupp.single j 1) = Finsupp.single (cellNewSimplex disks j) 1
    dsimp only [s]
    rw [Finsupp.domLCongr_single, cellNewSimplexEquiv_apply]
  rw [hs]
  rw [← coverNormalizedRelativeGenerator_XIso P α (cellNewSimplex disks j)]
  exact congrArg h.hom (e.toLinearEquiv.symm_apply_apply _)

private abbrev liftedAttachmentRelativeComplex :=
  coverNormalizedRelative (simplicialAttachmentPair disks) α

private theorem forget_liftedAttachmentDegreeHomologyIso :
    (forgetCoverModule G).map (liftedAttachmentDegreeHomologyIso disks α).hom ≫
        (((liftedAttachmentRelativeComplex disks α).sc n).mapHomologyIso (forgetCoverModule G)).inv =
      (degreeHomologyIso (K := (forgetCoverComplex G).obj (liftedAttachmentRelativeComplex disks α)) (fun i j ↦ by
        change (forgetCoverModule G).map ((liftedAttachmentRelativeComplex disks α).d i j) = 0
        rw [liftedAttachment_d, Functor.map_zero])).hom := by
  let K := liftedAttachmentRelativeComplex disks α
  let U := forgetCoverModule G
  let E := (forgetCoverComplex G).obj K
  let hE : ∀ i j, E.d i j = 0 := fun i j ↦ by
    change U.map (K.d i j) = 0
    rw [liftedAttachment_d, Functor.map_zero]
  have : IsIso (E.iCycles n) := E.isIso_iCycles n _ rfl (hE _ _)
  apply (cancel_epi (E.iCycles n)).1
  have hπ : K.iCycles n ≫ (liftedAttachmentDegreeHomologyIso disks α).hom =
      K.homologyπ n := by simp [liftedAttachmentDegreeHomologyIso, K]
  have hmap := U.congr_map hπ
  rw [U.map_comp] at hmap
  let S := K.sc n
  have hcycle : (S.mapCyclesIso U).hom ≫ U.map (K.iCycles n) = E.iCycles n :=
    ShortComplex.mapCyclesIso_hom_iCycles S U
  have hhom : U.map (K.homologyπ n) ≫ (S.mapHomologyIso U).inv =
      (S.mapCyclesIso U).inv ≫ E.homologyπ n := by
    let H := S.homologyData.left
    have hπ := U.congr_map (H.homologyπ_comp_homologyIso_hom)
    simp only [U.map_comp] at hπ
    change U.map S.homologyπ ≫ (S.mapHomologyIso U).inv =
      (S.mapCyclesIso U).inv ≫ (S.map U).homologyπ
    simp only [H.mapHomologyIso_eq, H.mapCyclesIso_eq, Iso.trans_inv, Functor.mapIso_inv,
      Iso.symm_inv, Category.assoc]
    rw [← Category.assoc (U.map S.homologyπ), hπ, Category.assoc]
    exact congrArg (U.map H.cyclesIso.hom ≫ ·) (H.map U).π_comp_homologyIso_inv
  change E.iCycles n ≫ U.map (liftedAttachmentDegreeHomologyIso disks α).hom ≫
      (S.mapHomologyIso U).inv = E.iCycles n ≫ (degreeHomologyIso hE).hom
  rw [← hcycle, Category.assoc, reassoc_of% hmap, hhom, Iso.hom_inv_id_assoc,
    hcycle, iCycles_degreeHomologyIso]

private theorem liftedAttachmentCellClass_integral (j : J) :
    let e := coverNormalizedRelativeIntegralHomologyIso (simplicialAttachmentPair disks) α n
    e.hom (liftedAttachmentCellClass disks α j) =
      relativeClass coeffInt.{u} (isEmpty_liftedCellNewSimplex disks α)
        (liftedCellNewSimplexEquiv disks α (j, 1)) (ULift.up 1) := by
  let U := forgetCoverModule G
  let E := (forgetCoverComplex G).obj (liftedAttachmentRelativeComplex disks α)
  let e := coverNormalizedRelativeUnderlyingIso (simplicialAttachmentPair disks) α
  let q := coveredAttachmentPair (simplicialAttachmentPair disks) α
  let x := liftedCellNewSimplexEquiv disks α (j, 1)
  let hE : ∀ i j, E.d i j = 0 := fun i j ↦ by
    change U.map ((liftedAttachmentRelativeComplex disks α).d i j) = 0
    rw [liftedAttachment_d, Functor.map_zero]
  let hq := zeroDifferential (R := coeffInt.{u}) (isEmpty_liftedCellNewSimplex disks α)
  have hchain := congrArg (fun h ↦ h.f n) (coverNormalizedRelativeUnderlyingIso_π (simplicialAttachmentPair disks) α)
  simp only [HomologicalComplex.comp_f] at hchain
  have hgen : e.hom.f n (coverNormalizedRelativeGenerator (simplicialAttachmentPair disks) α (cellNewSimplex disks j)) =
      q.normalizedRelativeGenerator coeffInt.{u} x (ULift.up 1) := by
    let y := coverNormalizedSimplex α ((cellNewSimplex disks j).val.val, 1) 1
    have he := ConcreteCategory.congr_hom hchain y
    have hx : x.val.val = ((cellNewSimplex disks j).val.val, 1) := by
      change (liftedCellNewSimplexEquiv disks α (j, 1)).val.val = _
      rw [liftedCellNewSimplexEquiv_val]
      rfl
    change e.hom.f n ((coverNormalizedRelativeπ (simplicialAttachmentPair disks) α).f n y) =
      (q.normalizedRelativeπ coeffInt.{u}).f n
        (q.right.ιNormalizedChainComplex (R := coeffInt.{u}) x.val.val (ULift.up 1))
    rw [hx]
    exact he
  have hnat := degreeHomologyIso_naturality (n := n) hE hq e.hom
  have hcomp :
      U.map (liftedAttachmentDegreeHomologyIso disks α).hom ≫
          (coverNormalizedRelativeIntegralHomologyIso (simplicialAttachmentPair disks) α n).hom =
        e.hom.f n ≫ (relativeDegreeHomologyIso coeffInt.{u}
          (isEmpty_liftedCellNewSimplex disks α)).hom := by
    simp only [coverNormalizedRelativeIntegralHomologyIso, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map]
    rw [reassoc_of% forget_liftedAttachmentDegreeHomologyIso, ← reassoc_of% hnat]
    rfl
  exact (ConcreteCategory.congr_hom hcomp _).trans (by
    let k := relativeDegreeHomologyIso coeffInt.{u} (isEmpty_liftedCellNewSimplex disks α)
    change k.hom (e.hom.f n (coverNormalizedRelativeGenerator (simplicialAttachmentPair disks) α
      (cellNewSimplex disks j))) = k.hom (q.normalizedRelativeGenerator coeffInt.{u} x (ULift.up 1))
    exact congrArg k.hom hgen)

/-- The comparison carries each chosen lifted cell class to the integral
characteristic class of that lift, oriented by the top simplex. -/
theorem coverNormalizedRelativeIntegralHomologyIso_liftedAttachmentCellClass
    (j : J) (g : simplexDiskPair.{u} n ⟶ coveredAttachmentPair (simplicialAttachmentPair disks) α)
    (hg : g.right.app (op ⦋n⦌) (topSimplex n) =
      ((simplicialCell disks j).app (op ⦋n⦌) (topSimplex n), 1)) :
    (coverNormalizedRelativeIntegralHomologyIso (simplicialAttachmentPair disks) α n).hom
        (liftedAttachmentCellClass disks α j) =
      SSetPair.homologyMap g (AddCommGrpCat.of (ULift.{u} ℤ)) n
        ((diskTopHomologyIso n (AddCommGrpCat.of (ULift.{u} ℤ))).hom (ULift.up 1)) := by
  rw [liftedAttachmentCellClass_integral]
  have hx : g.right.app (op ⦋n⦌) (diskNewSimplex n).val.val =
      (liftedCellNewSimplexEquiv disks α (j, 1)).val.val := by
    rw [liftedCellNewSimplexEquiv_val]
    exact hg
  have h := relativeClass_naturality coeffInt.{u} (isEmpty_diskNewSimplex (n := n))
    (isEmpty_liftedCellNewSimplex disks α) g (diskNewSimplex n)
    (liftedCellNewSimplexEquiv disks α (j, 1)) hx
  rw [← diskTopHomologyIso_hom] at h
  exact (ConcreteCategory.congr_hom h (ULift.up 1)).symm


end

end HigherToposTheory.RelativeDiskAttachment
