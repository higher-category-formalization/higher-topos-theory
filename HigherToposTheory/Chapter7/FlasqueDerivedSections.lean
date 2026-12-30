module

public import HigherToposTheory.Chapter7.FlasqueInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Bounded-below flasque complexes compute derived sections

The dimension-shifting argument for exact complexes of flasque sheaves takes
place in the category of sheaves on the ambient space. Each short exact sequence
of cycles remains exact on sections over every chosen open.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape TopologicalSpace Opposite

universe u

namespace HigherToposTheory.FlasqueCohomology

variable {X : TopCat.{u}}

local notation "Γₒ" U => Functor.obj (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat) (op U)

private def cycleSequence (K : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) (i j : ℤ) :
    ShortComplex (X.Sheaf AddCommGrpCat.{u}) :=
  ShortComplex.mk (kernel.ι (K.d i j))
    (kernel.lift (K.d j (j + 1)) (K.d i j) (K.d_comp_d _ _ _))
    (by simp [← cancel_mono (kernel.ι (K.d j (j + 1)))])

private theorem cycleSequence_shortExact (K : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ)
    (i j : ℤ) (hij : i + 1 = j) (hex : K.ExactAt j) : (cycleSequence K i j).ShortExact := by
  have hs : (K.sc' i j (j + 1)).Exact :=
    (K.exactAt_iff' _ _ _ (by simp; omega) (by simp)).mp hex
  have : Epi (cycleSequence K i j).g := hs.epi_kernelLift
  have : Mono (cycleSequence K i j).f := inferInstanceAs (Mono (kernel.ι (K.d i j)))
  refine { exact := ?_ }
  apply ShortComplex.exact_of_f_is_kernel
  apply KernelFork.IsLimit.ofι'
  intro A k hk
  change A ⟶ K.X i at k
  let g := kernel.lift (K.d j (j + 1)) (K.d i j) (K.d_comp_d _ _ _)
  change k ≫ g = 0 at hk
  have h : k ≫ K.d i j = 0 := calc
    _ = (k ≫ g) ≫ kernel.ι (K.d j (j + 1)) := by
      rw [Category.assoc, show g ≫ kernel.ι _ = K.d i j from kernel.lift_ι _ _ _]
    _ = 0 := by rw [hk, zero_comp]
  exact ⟨kernel.lift _ k h, kernel.lift_ι _ _ _⟩

/-- An isomorphism of abelian sheaves transports flasqueness. -/
theorem abelianFlasque_of_iso {A B : X.Sheaf AddCommGrpCat.{u}}
    (e : A ≅ B) [TopCat.Sheaf.IsFlasque B] : TopCat.Sheaf.IsFlasque A where
  epi {U V} i := by
    let F := sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}
    let τ := F.map i
    let f := (F.obj U).map e.hom
    let g := (F.obj V).map e.hom
    have hf : IsIso f := ((F.obj U).mapIso e).isIso_hom
    have hg : IsIso g := ((F.obj V).mapIso e).isIso_hom
    have hB : Epi (τ.app B) := TopCat.Presheaf.IsFlasque.epi (F := B.obj) i
    have h : f ≫ τ.app B = τ.app A ≫ g := τ.naturality e.hom
    have hcomp : Epi (τ.app A ≫ g) := h ▸ epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ hf) hB
    exact (@epi_comp_iff_of_isIso _ _ _ _ _ _ g hg).mp hcomp

private theorem isFlasque_of_isZero (F : (X.Sheaf AddCommGrpCat.{u})) (hF : IsZero F) :
    TopCat.Sheaf.IsFlasque F where
  epi {_U V} i :=
    ((Functor.obj (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}) V).map_isZero hF).epi
      (F.obj.map i)

private theorem cycle_isFlasque (K : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) (b : ℤ) [K.IsStrictlyGE b]
    (hex : ∀ i, K.ExactAt i) (hF : ∀ i, TopCat.Sheaf.IsFlasque (K.X i)) (i : ℤ) :
    TopCat.Sheaf.IsFlasque (kernel (K.d i (i + 1))) := by
  have hb (j : ℤ) (hj : j ≤ b) : TopCat.Sheaf.IsFlasque (kernel (K.d j (j + 1))) := by
    let S := cycleSequence K (j - 1) j
    have hs : S.ShortExact := cycleSequence_shortExact _ _ _ (by omega) (hex _)
    have : Epi S.g := hs.epi_g
    have hzero₂ : IsZero S.X₂ := K.isZero_of_isStrictlyGE b _ (by omega)
    have : IsZero S.X₃ := IsZero.of_epi S.g hzero₂
    exact isFlasque_of_isZero S.X₃ this
  by_cases hi : i ≤ b
  · exact hb i hi
  have hn : i = b + (i - b).toNat := by omega
  rw [hn]
  generalize (i - b).toNat = n
  induction n with
  | zero =>
    rw [show b + (↑(0 : ℕ) : ℤ) = b by omega]
    exact hb b le_rfl
  | succ n ih =>
    let S := cycleSequence K (b + n) (b + n + 1)
    have : TopCat.Sheaf.IsFlasque S.X₁ := ih
    have : TopCat.Sheaf.IsFlasque S.X₂ := hF _
    have hs := TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂
      (cycleSequence_shortExact K (b + n) (b + n + 1) rfl (hex _))
    rw [show b + (↑(n + 1) : ℤ) = b + ↑n + 1 by omega]
    exact hs

/-- Evaluating an exact bounded-below complex of flasque abelian sheaves on any
open produces an exact complex. -/
theorem exactAt_sections_of_flasque (U : Opens X) (K : CochainComplex.Plus (X.Sheaf AddCommGrpCat.{u}))
    (hex : ∀ i, K.obj.ExactAt i) (hF : ∀ i, TopCat.Sheaf.IsFlasque (K.obj.X i)) (i : ℤ) :
    (((Γₒ U).mapHomologicalComplex (.up ℤ)).obj K.obj).ExactAt i := by
  obtain ⟨b, hb⟩ := K.property
  let F := Γₒ U
  let S := cycleSequence K.obj (i - 1) i
  have : TopCat.Sheaf.IsFlasque S.X₁ := by
    have h := cycle_isFlasque K.obj b hex hF (i - 1)
    rwa [show i - 1 + 1 = i by omega] at h
  have hE : Epi (F.map S.g) :=
    TopCat.Sheaf.IsFlasque.epi_of_shortExact (cycleSequence_shortExact _ _ _ (by omega) (hex _))
  let L := (F.mapHomologicalComplex (.up ℤ)).obj K.obj
  rw [L.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp), ShortComplex.exact_iff_epi_kernel_lift]
  let g := kernel.lift (K.obj.d i (i + 1)) (K.obj.d (i - 1) i) (K.obj.d_comp_d _ _ _)
  have hcomp : F.map g ≫ kernelComparison (K.obj.d i (i + 1)) F =
      kernel.lift (L.d i (i + 1)) (L.d (i - 1) i) (L.d_comp_d _ _ _) := by
    rw [← cancel_mono (kernel.ι (L.d i (i + 1)))]
    simp [L, g]
  change Epi (kernel.lift (L.d i (i + 1)) (L.d (i - 1) i) _)
  rw [← hcomp]
  have : Epi (F.map g) := hE
  have : PreservesLimits F := inferInstanceAs (PreservesLimits
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)))
  have : IsIso (kernelComparison (K.obj.d i (i + 1)) F) :=
    inferInstanceAs (IsIso (PreservesKernel.iso F (K.obj.d i (i + 1))).hom)
  infer_instance

private theorem shortExact_sections (U : Opens X) {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) [TopCat.Sheaf.IsFlasque S.X₁] : (S.map (Γₒ U)).ShortExact := by
  let F : X.Sheaf AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} := Γₒ U
  have : PreservesLimits F := inferInstanceAs (PreservesLimits
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)))
  have := hS.mono_f
  have hmono : Mono (F.map S.f) := inferInstance
  have hepi : Epi (F.map S.g) := TopCat.Sheaf.IsFlasque.epi_of_shortExact hS
  change (S.map F).ShortExact
  exact {
    mono_f := hmono
    epi_g := hepi
    exact := (ShortComplex.ab_exact_iff _).2 fun s hs ↦
      TopCat.Sheaf.sections_exact_of_left_exact hS.exact hS.mono_f s hs }

private theorem quasiIso_sections_of_mono (U : Opens X)
    {K L : CochainComplex.Plus (X.Sheaf AddCommGrpCat.{u})}
    (f : K.obj ⟶ L.obj) (hf : Mono f) (hq : QuasiIso f)
    (hK : ∀ i, TopCat.Sheaf.IsFlasque (K.obj.X i))
    (hL : ∀ i, TopCat.Sheaf.IsFlasque (L.obj.X i)) :
    QuasiIso (((Γₒ U).mapHomologicalComplex (.up ℤ)).map f) := by
  have : Mono f := hf
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  have hS' (i : ℤ) := (shortExact_iff_degreewise_shortExact S).mp hS i
  obtain ⟨b, hb⟩ := L.property
  let Q : CochainComplex.Plus (X.Sheaf AddCommGrpCat.{u}) := ⟨S.X₃, b, by
    constructor
    intro i hi
    have : Epi (S.g.f i) := (hS' i).epi_g
    exact IsZero.of_epi (S.g.f i)
      (L.obj.isZero_of_isStrictlyGE b i (by simpa only [notMem_range_embeddingUpIntGE_iff] using hi))⟩
  have hQ (i : ℤ) : TopCat.Sheaf.IsFlasque (Q.obj.X i) := by
    have : TopCat.Sheaf.IsFlasque ((S.map (eval _ _ i)).X₁) := hK i
    have : TopCat.Sheaf.IsFlasque ((S.map (eval _ _ i)).X₂) := hL i
    exact TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (hS' i)
  let T := S.map ((Γₒ U).mapHomologicalComplex (.up ℤ))
  have hT : T.ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro i
    have : TopCat.Sheaf.IsFlasque ((S.map (eval _ _ i)).X₁) := hK i
    exact shortExact_sections U (hS' i)
  have hz (i : ℤ) : IsZero (T.X₃.homology i) :=
    (exactAt_iff_isZero_homology _ _).mp
      (exactAt_sections_of_flasque U Q (hS.acyclic_X₃ hq) hQ i)
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (homologyMap T.f i)
  have : Mono (homologyMap T.f i) :=
    (hT.homology_exact₁ (i - 1) i (by simp)).mono_g ((hz _).eq_of_src _ _)
  have : Epi (homologyMap T.f i) :=
    (hT.homology_exact₂ i).epi_f ((hz i).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

local instance (U : Opens X) : Functor.Additive
    ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)) :=
  inferInstanceAs (Functor.Additive (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)))

/-- The actual bounded-below derived open-section unit is invertible on
complexes that are flasque in every degree. -/
theorem isIso_sectionsDerivedUnit
    [HasDerivedCategory (X.Sheaf AddCommGrpCat.{u})] [HasDerivedCategory AddCommGrpCat.{u}]
    (U : Opens X)
    (K : CochainComplex.Plus (X.Sheaf AddCommGrpCat.{u}))
    (hK : ∀ i, TopCat.Sheaf.IsFlasque (K.obj.X i)) :
    IsIso ((Γₒ U).rightDerivedFunctorPlusUnit.app K) := by
  let F := Γₒ U
  obtain ⟨b, hb⟩ := K.property
  obtain ⟨L, f, hf, hq, hI, hbL⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_mono_quasiIso_injective K.obj (b - 1) b
      (by omega)
  let J : CochainComplex (InjectiveObject (X.Sheaf AddCommGrpCat.{u})) ℤ :=
    liftObjectProperty (isInjective _) L hI
  have hJ : J.IsStrictlyGE (b - 1) := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact hbL
  let J' : CochainComplex.Plus (InjectiveObject (X.Sheaf AddCommGrpCat.{u})) := ⟨J, b - 1, hJ⟩
  let L' := (InjectiveObject.ι _).mapCochainComplexPlus.obj J'
  let f' : K ⟶ L' := ObjectProperty.homMk f
  have hFq : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f) :=
    quasiIso_sections_of_mono U (K := K) (L := L') f hf hq hK (fun i ↦ by
      have := hI i
      exact abelianInjective_isFlasque (L.X i))
  have hq₁ : IsIso (DerivedCategory.Plus.Q.map f') :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) f' hq
  have hq₂ : IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f')) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hFq
  let η := F.rightDerivedFunctorPlusUnit
  have : IsIso (η.app L') := inferInstanceAs (IsIso
    (F.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι _).mapCochainComplexPlus.obj J')))
  change IsIso (η.app K)
  have hη := η.naturality f'
  change DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f') ≫ η.app L' =
    η.app K ≫ F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f') at hη
  rw [← isIso_comp_right_iff _ (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f')), ← hη]
  infer_instance

section Resolution

variable [HasDerivedCategory (X.Sheaf AddCommGrpCat.{u})] [HasDerivedCategory AddCommGrpCat.{u}]
variable {K L : CochainComplex.Plus (X.Sheaf AddCommGrpCat.{u})}

/-- A bounded-below termwise flasque resolution computes the actual derived
section value of its source. -/
def flasqueResolutionSectionsIso (U : Opens X) (f : K ⟶ L) (hf : QuasiIso f.hom)
    (hL : ∀ i, TopCat.Sheaf.IsFlasque (L.obj.X i)) :
    DerivedCategory.Plus.Q.obj ((Γₒ U).mapCochainComplexPlus.obj L) ≅
      (Γₒ U).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) :=
  have := isIso_sectionsDerivedUnit U L hL
  have : IsIso (DerivedCategory.Plus.Q.map f) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) f hf
  asIso ((Γₒ U).rightDerivedFunctorPlusUnit.app L) ≪≫
    (Γₒ U).rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map f)).symm

/-- Restriction between opens commutes with the flasque-resolution comparison. -/
theorem flasqueResolutionSectionsIso_natural_open {U V : Opens X} (i : V ⟶ U)
    (f : K ⟶ L) (hf : QuasiIso f.hom) (hL : ∀ i, TopCat.Sheaf.IsFlasque (L.obj.X i)) :
    let τ := (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map i.op
    DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app L) ≫
        (flasqueResolutionSectionsIso V f hf hL).hom =
      (flasqueResolutionSectionsIso U f hf hL).hom ≫
        τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj K) := by
  intro τ
  have : IsIso (DerivedCategory.Plus.Q.map f) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) f hf
  let e := asIso (DerivedCategory.Plus.Q.map f)
  simp only [flasqueResolutionSectionsIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [← NatTrans.rightDerivedFunctorPlus_fac_app_assoc τ L]
  congr 1
  exact (τ.rightDerivedFunctorPlus.naturality e.inv).symm

/-- An individual flasque sheaf has vanishing positive-degree derived sections
on every open. -/
theorem isZero_homology_derivedSections_of_flasque (U : Opens X)
    (A : X.Sheaf AddCommGrpCat.{u}) [TopCat.Sheaf.IsFlasque A] (n : ℤ) (hn : 0 < n) :
    IsZero ((DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
      ((Γₒ U).rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj A))) := by
  let F := Γₒ U
  let K : CochainComplex.Plus (X.Sheaf AddCommGrpCat.{u}) :=
    ⟨(CochainComplex.singleFunctor _ 0).obj A, 0, inferInstance⟩
  have hF (i : ℤ) : TopCat.Sheaf.IsFlasque (K.obj.X i) := by
    by_cases hi : i = 0
    · subst i
      exact abelianFlasque_of_iso (singleObjXSelf (.up ℤ) 0 A)
    · exact isFlasque_of_isZero _ (isZero_single_obj_X (.up ℤ) 0 A i hi)
  have : IsIso (F.rightDerivedFunctorPlusUnit.app K) := isIso_sectionsDerivedUnit U K hF
  let e : DerivedCategory.Plus.Q.obj K ≅ (DerivedCategory.Plus.singleFunctor _ 0).obj A :=
    DerivedCategory.Plus.ι.preimageIso (Iso.refl _)
  let E := asIso (F.rightDerivedFunctorPlusUnit.app K) ≪≫ F.rightDerivedFunctorPlus.mapIso e
  let H := DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} n
  let L := (F.mapHomologicalComplex (.up ℤ)).obj K.obj
  have hzero : IsZero (L.X n) :=
    F.map_isZero (isZero_single_obj_X (.up ℤ) 0 A n (by omega))
  let eH : H.obj (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K)) ≅ L.homology n :=
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} n).app L
  exact (ExactAt.of_isZero hzero).isZero_homology.of_iso ((H.mapIso E).symm ≪≫ eH)

end Resolution

end HigherToposTheory.FlasqueCohomology
