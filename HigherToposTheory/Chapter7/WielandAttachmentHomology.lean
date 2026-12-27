module

public import HigherToposTheory.Chapter1.EuclideanSpherePowerHomology
public import HigherToposTheory.Chapter7.WielandAttachmentTopology
public import HigherToposTheory.Chapter7.WielandPowerAttachment
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

import HigherToposTheory.Chapter1.FiniteCWSimplicialModels
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Singular homology of the Wieland sphere-power attachment

We compute the singular homology of the literal topological pushout `SphereAttachment.space d`
for an arbitrary continuous attaching map `d : C(EuclideanSphere 2, EuclideanSphere 2)`, and
specialize via `SpherePower.singularHomology_map_powerMap` to `WielandPowerAttachment.space k`
for every `k : ℕ` and small abelian coefficient group `R : AddCommGrpCat.{0}`.

* **General attachment (`SphereAttachment`):** reframing to the `ℓ_∞` sphere/disk model and
  applying `FiniteSimplicialApproximation.Mesh.finite_nerve_approximation` and
  `FiniteCellAssembly.poset_cell` produces a finite poset model whose
  `FinitePosetAttachment.explicit_square` is a simplicial pushout along a monomorphism.
  Simplicial pushout excision (`isIso_sSetPair_chainComplexMap_of_isPushout`) transported along
  `sSetToSingularIso` yields `H₀ ≅ R`, `H₁ = 0`, `H_n = 0` (`n ≥ 4`), and an exact 4-term
  sequence linking `H₃(space d; R)`, `H₂(d; R)`, and `H₂(bottom d; R)`.
* **Power attachment (`WielandPowerAttachment`):** specializing to `d = SpherePower.powerMap pole k`
  gives `H₂ ≅ cokernel (k • 𝟙 R)` and `H₃ ≅ kernel (k • 𝟙 R)`, yielding the integral computation
  (`H₂ ≅ ZMod k` and `H_{n ≥ 1, n ≠ 2} = 0` for `k ≥ 1`; `H₂ ≅ ℤ` and `H₃ ≅ ℤ` for `k = 0`),
  `Localization.Away (k : ℤ)`-acyclicity, rational acyclicity, mod-`k` homology, and coprime
  mod-`q` acyclicity.
* **Augmentation quasi-isomorphisms:** combining `PathConnectedSpace (space k)`,
  `sSet_homologyMap_comp_homology₀ε`, and forgetful transport along
  `forget₂ (ModuleCat.{0} S) AddCommGrpCat.{0}` produces `QuasiIso` for both the literal singular
  nerve augmentation `TopCat.toSSet.obj (space k) ⟶ Δ[0]` and the literal topological
  augmentation `space k ⟶ TopCat.of PUnit.{1}` over `Localization.Away (k : ℤ)`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology SSet Opposite
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

private abbrev H (R : AddCommGrpCat.{0}) (n : ℕ) : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  (singularHomologyFunctor AddCommGrpCat.{0} n).obj R

/-! ### Section 1: Excision / cofiber exact sequence for `SphereAttachment.space d` -/

namespace SphereAttachment

open FinitePosetAttachment PosetRealizationGeometry FiniteSimplicialApproximation
open StarRealization FiniteCellAssembly FiniteCWSimplicialModels AttachmentHomotopy FaceComparison

private theorem isIso_singularHomology_map_of_he {X Y : TopCat.{0}} {f : C(X, Y)}
    (hf : AttachmentHomotopy.HE f) (R : AddCommGrpCat.{0}) (n : ℕ) :
    IsIso ((H R n).map (TopCat.ofHom f)) := by
  obtain ⟨g, hgf, hfg⟩ := hf
  refine ⟨⟨(H R n).map (TopCat.ofHom g), ?_, ?_⟩⟩
  · rw [← CategoryTheory.Functor.map_comp]
    exact (singularHomology_map_eq_of_homotopic (f := TopCat.ofHom (g.comp f))
      (g := 𝟙 X) hgf R n).trans ((H R n).map_id X)
  · rw [← CategoryTheory.Functor.map_comp]
    exact (singularHomology_map_eq_of_homotopic (f := TopCat.ofHom (f.comp g))
      (g := 𝟙 Y) hfg R n).trans ((H R n).map_id Y)

private abbrev E3 : Type := ULift.{0} (Fin 3)

private def sphereToLInf : EuclideanSphere 2 ≃ₜ ConePair.Sphere E3 :=
  Homeomorph.ulift.symm.trans (euclideanSphereHomeo.{0} 3)

private def diskToLInf : Disk ≃ₜ ConePair.Disk E3 :=
  Homeomorph.ulift.symm.trans (euclideanDiskHomeo.{0} 3)

private theorem diskToLInf_comm (s : EuclideanSphere 2) :
    diskToLInf (SphereExtendsToBall.sphereInclusion 2 s) = sphInc (sphereToLInf s) := by
  rcases s with ⟨x, hx⟩
  have h : (⟨SphereExtendsToBall.sphereInclusion 2 ⟨x, hx⟩⟩ : (TopCat.disk.{0} 3 : TopCat.{0})) =
      TopCat.diskBoundaryInclusion.{0} 3 ⟨⟨x, hx⟩⟩ := by
    apply ULift.ext
    apply Subtype.ext
    simp [TopCat.diskBoundaryInclusion]
    rfl
  change euclideanDiskHomeo.{0} 3 ⟨SphereExtendsToBall.sphereInclusion 2 ⟨x, hx⟩⟩ =
    sphInc (euclideanSphereHomeo.{0} 3 ⟨⟨x, hx⟩⟩)
  rw [h]
  exact euclideanPair_comm.{0} 3 ⟨⟨x, hx⟩⟩

/-- Conjugating `d : C(S², S²)` to the `ℓ_∞` sphere model. -/
private def conjAttaching (d : C(EuclideanSphere 2, EuclideanSphere 2)) :
    C(ConePair.Sphere E3, ConePair.Sphere E3) :=
  (sphereToLInf : C(_, _)).comp (d.comp (sphereToLInf.symm : C(_, _)))

private theorem attachmentReframeSquare (d : C(EuclideanSphere 2, EuclideanSphere 2)) :
    IsPushout (TopCat.ofHom (conjAttaching d)) (TopCat.ofHom (sphInc (E := E3)))
      ((TopCat.isoOfHomeo (X := TopCat.of (EuclideanSphere 2))
        (Y := TopCat.of (ConePair.Sphere E3)) sphereToLInf).inv ≫
          TopCat.ofHom (bottom d))
      ((TopCat.isoOfHomeo (X := TopCat.of Disk)
        (Y := TopCat.of (ConePair.Disk E3)) diskToLInf).inv ≫
          TopCat.ofHom (cell d)) := by
  let sq0 : IsPushout (TopCat.ofHom d) (TopCat.ofHom (SphereExtendsToBall.sphereInclusion 2))
      (TopCat.ofHom (bottom d)) (TopCat.ofHom (cell d)) :=
    IsPushout.of_hasPushout _ _
  let eS : TopCat.of (EuclideanSphere 2) ≅ TopCat.of (ConePair.Sphere E3) :=
    TopCat.isoOfHomeo sphereToLInf
  let eD : TopCat.of Disk ≅ TopCat.of (ConePair.Disk E3) :=
    TopCat.isoOfHomeo diskToLInf
  exact sq0.of_iso eS eS eD (Iso.refl _)
    (by
      apply TopCat.ext; intro s
      change sphereToLInf (d s) = sphereToLInf (d (sphereToLInf.symm (sphereToLInf s)))
      rw [sphereToLInf.symm_apply_apply])
    (by
      apply TopCat.ext; intro s
      exact diskToLInf_comm s)
    (by rw [Iso.hom_inv_id_assoc]; exact Category.comp_id _)
    (by rw [Iso.hom_inv_id_assoc]; exact Category.comp_id _)

/-- Homeomorphic identification of the `ℓ_∞` attachment pushout with the literal Euclidean pushout
`SphereAttachment.space d`, intertwining the bottom sphere inclusions. -/
private def attachmentReframeIso (d : C(EuclideanSphere 2, EuclideanSphere 2)) :
    PO sphInc (conjAttaching d) ≅ space d :=
  (attachmentReframeSquare d).isoPushout.symm

private theorem attachmentReframeIso_inl (d : C(EuclideanSphere 2, EuclideanSphere 2)) :
    TopCat.ofHom (left sphInc (conjAttaching d)) ≫ (attachmentReframeIso d).hom =
      (TopCat.isoOfHomeo (X := TopCat.of (ConePair.Sphere E3))
        (Y := TopCat.of (EuclideanSphere 2)) sphereToLInf.symm).hom ≫
        TopCat.ofHom (bottom d) :=
  (attachmentReframeSquare d).inl_isoPushout_inv

/-- Simplicial poset model of `SphereAttachment.space d` retaining the attaching homotopy and
bottom-sphere commutativity. -/
private structure AttachmentPosetModel (d : C(EuclideanSphere 2, EuclideanSphere 2)) where
  P : Type
  Q : Type
  instP : PartialOrder P
  instQ : PartialOrder Q
  instFinP : Fintype P
  instFinQ : Fintype Q
  m : P →o Q
  eP : |nerve P| ≃ₜ EuclideanSphere 2
  eQ : |nerve Q| ≃ₜ EuclideanSphere 2
  eCone : |nerve (WithTop P)| ≃ₜ ConePair.Disk E3
  hAtt : ((eQ : C(_, _)).comp (SSet.toTop.map (nerveMap m.monotone.functor)).hom).Homotopy
    (d.comp (eP : C(_, _)))
  F : C(|nerve (Obj m)|, space d)
  hF : AttachmentHomotopy.HE F
  hBot : ∀ y : |nerve Q|,
    F (SSet.toTop.map (nerveMap (cylToObj m).monotone.functor) (SSet.toTop.map (J m) y)) =
      bottom d (eQ y)

attribute [local instance] AttachmentPosetModel.instP AttachmentPosetModel.instQ
  AttachmentPosetModel.instFinP AttachmentPosetModel.instFinQ

/-- Construct an explicit finite poset model for any `SphereAttachment.space d` from any finite
simplicial triangulation of the 2-sphere. -/
private theorem exists_attachmentPosetModel_of_triangulation
    {V : Type} [Fintype V] [DecidableEq V] (K : Set (Finset V))
    (a : Realize K ≃ₜ ConePair.Sphere E3)
    (d : C(EuclideanSphere 2, EuclideanSphere 2)) :
    Nonempty (AttachmentPosetModel d) := by
  classical
  let g := conjAttaching d
  let f : C(Realize K, Realize K) :=
    (a.symm : C(ConePair.Sphere E3, Realize K)).comp (g.comp (a : C(Realize K, ConePair.Sphere E3)))
  obtain ⟨n, l, hl, ⟨H⟩⟩ := Mesh.finite_nerve_approximation f
  let T := Mesh.levels K (n + 1)
  let m : Faces T.cells →o Faces K := imageFace l hl
  let eu : |nerve (Faces T.cells)| ≃ₜ Realize K := Layers.nerveBaryHomeo.trans T.chart.e
  let ea : |nerve (Faces T.cells)| ≃ₜ ConePair.Sphere E3 := eu.trans a
  let er : |nerve (Faces K)| ≃ₜ Realize K := Layers.nerveBaryHomeo
  let p : C(|nerve (Faces K)|, ConePair.Sphere E3) :=
    (a : C(Realize K, ConePair.Sphere E3)).comp (er : C(|nerve (Faces K)|, Realize K))
  have hp : AttachmentHomotopy.HE p := he_comp (he_homeo er) (he_homeo a)
  have : Nonempty (ConePair.Sphere E3) := sphere_nonempty_succ 2
  have : Nonempty (Faces T.cells) :=
    ((nerveHomeo (ea.symm (Classical.arbitrary (ConePair.Sphere E3)))).val).nonempty
  have hsub : (p.comp (domMap m)).Homotopic
      ((a : C(Realize K, ConePair.Sphere E3)).comp
        (f.comp (eu : C(|nerve (Faces T.cells)|, Realize K)))) :=
    (ContinuousMap.Homotopic.refl (a : C(Realize K, ConePair.Sphere E3))).comp ⟨H.symm⟩
  have haf : (a : C(Realize K, ConePair.Sphere E3)).comp
      (f.comp (eu : C(|nerve (Faces T.cells)|, Realize K))) =
      g.comp (ea : C(|nerve (Faces T.cells)|, ConePair.Sphere E3)) := by
    apply ContinuousMap.ext
    intro x
    change a (a.symm (g (a (eu x)))) = g (a (eu x))
    rw [a.apply_symm_apply]
  rw [haf] at hsub
  obtain ⟨Hs⟩ := hsub
  obtain ⟨_, k, hk, hbot⟩ :=
    poset_cell (Y := TopCat.of (ConePair.Sphere E3)) m ea p hp g (lInfSphere_hep E3) Hs
  let refr := attachmentReframeIso d
  let F : C(|nerve (Obj m)|, space d) := refr.hom.hom.comp k
  have hF : AttachmentHomotopy.HE F := he_comp hk (he_homeo (TopCat.homeoOfIso refr))
  let eP : |nerve (Faces T.cells)| ≃ₜ EuclideanSphere 2 := ea.trans sphereToLInf.symm
  let eQ : |nerve (Faces K)| ≃ₜ EuclideanSphere 2 := er.trans (a.trans sphereToLInf.symm)
  have hAtt : ((eQ : C(_, _)).comp (SSet.toTop.map (nerveMap m.monotone.functor)).hom).Homotopy
      (d.comp (eP : C(_, _))) := by
    let H' := (ContinuousMap.Homotopy.refl
      (sphereToLInf.symm : C(ConePair.Sphere E3, EuclideanSphere 2))).comp Hs
    refine H'.cast (ContinuousMap.ext fun _ => rfl) (by
      apply ContinuousMap.ext
      intro x
      change sphereToLInf.symm (sphereToLInf (d (sphereToLInf.symm (ea x)))) =
        d (sphereToLInf.symm (ea x))
      rw [sphereToLInf.symm_apply_apply])
  have hBot : ∀ y : |nerve (Faces K)|,
      F (SSet.toTop.map (nerveMap (cylToObj m).monotone.functor) (SSet.toTop.map (J m) y)) =
        bottom d (eQ y) := by
    intro y
    change refr.hom (k (SSet.toTop.map (nerveMap (cylToObj m).monotone.functor)
      (SSet.toTop.map (J m) y))) = _
    rw [hbot y]
    exact ConcreteCategory.congr_hom (attachmentReframeIso_inl d) (p y)
  exact ⟨{
    P := Faces T.cells
    Q := Faces K
    instP := inferInstance
    instQ := inferInstance
    instFinP := inferInstance
    instFinQ := inferInstance
    m := m
    eP := eP
    eQ := eQ
    eCone := ConePair.nerveDisk ea
    hAtt := hAtt
    F := F
    hF := hF
    hBot := hBot
  }⟩

private theorem exists_attachmentPosetModel (d : C(EuclideanSphere 2, EuclideanSphere 2)) :
    Nonempty (AttachmentPosetModel d) :=
  exists_attachmentPosetModel_of_triangulation
    (proper (ULift.{0} (Fin 4))) (sphereTriangulation.{0} 2) d

private theorem mono_nerveMap_of_injective {A B : Type} [PartialOrder A] [PartialOrder B]
    (f : A →o B) (hf : Function.Injective f) :
    Mono (nerveMap f.monotone.functor) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro s t hst
  exact ComposableArrows.ext
    (fun i => hf (congrArg (fun u : (nerve B).obj n => u.obj i) hst))
    (fun _ _ => Subsingleton.elim _ _)

private theorem sSetPair_homologyδ_naturality {P Q : SSetPair.{0}} (φ : P ⟶ Q)
    (R : AddCommGrpCat.{0}) (n m : ℕ) (h : m + 1 = n) :
    SSetPair.homologyMap φ R n ≫ Q.homologyδ R n m h =
      P.homologyδ R n m h ≫ SSet.homologyMap φ.left R m := by
  let ψ : P.chainComplexShortComplex R ⟶ Q.chainComplexShortComplex R :=
    { τ₁ := SSet.chainComplexMap φ.left R
      τ₂ := SSet.chainComplexMap φ.right R
      τ₃ := SSetPair.chainComplexMap φ R
      comm₁₂ := by
        change SSet.chainComplexMap φ.left R ≫ SSet.chainComplexMap Q.hom R =
          SSet.chainComplexMap P.hom R ≫ SSet.chainComplexMap φ.right R
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        congr 1
        exact φ.w
      comm₂₃ := (((SSetPair.chainComplexFunctorπ AddCommGrpCat.{0}).app R).naturality φ) }
  exact (HomologicalComplex.HomologySequence.δ_naturality ψ
    (P.shortExact_chainComplexShortComplex R)
    (Q.shortExact_chainComplexShortComplex R) n m (by simpa)).symm

private theorem isZero_conePair_homology_one {P : Type} [PartialOrder P]
    (eP : |nerve P| ≃ₜ EuclideanSphere 2)
    (eCone : |nerve (WithTop P)| ≃ₜ ConePair.Disk E3)
    (R : AddCommGrpCat.{0})
    [Mono (nerveMap (coneSource (P := P)).monotone.functor)] :
    IsZero ((SSetPair.of (nerveMap (coneSource (P := P)).monotone.functor)).homology R 1) := by
  let coneIncl : nerve P ⟶ nerve (WithTop P) :=
    nerveMap (coneSource (P := P)).monotone.functor
  let P_cone := SSetPair.of coneIncl
  have hConeContract : ContractibleSpace |nerve (WithTop P)| :=
    haveI : ContractibleSpace (ConePair.Disk E3) :=
      (convex_closedBall (0 : E3 → ℝ) 1).contractibleSpace ⟨0, by simp⟩
    eCone.contractibleSpace
  have hH1 : IsZero ((nerve (WithTop P)).homology R 1) :=
    isZero_sSet_homology_of_contractible_realization (nerve (WithTop P)) hConeContract R (by decide)
  have hSpherePC : PathConnectedSpace (EuclideanSphere 2) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by
        rw [finrank_euclideanSpace_fin]; decide)) (0 : Ambient) zero_le_one)
  have hDiskPC : PathConnectedSpace (ConePair.Disk E3) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : E3 → ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have : PathConnectedSpace |nerve P| := eP.symm.pathConnectedSpace
  have : PathConnectedSpace |nerve (WithTop P)| := eCone.symm.pathConnectedSpace
  have hεNat : (H R 0).map (SSet.toTop.map coneIncl) ≫
      TopCat.singularHomology₀ε |nerve (WithTop P)| R =
      TopCat.singularHomology₀ε |nerve P| R :=
    sSet_homologyMap_comp_homology₀ε (TopCat.toSSet.map (SSet.toTop.map coneIncl)) R
  have hIsoTop : IsIso ((H R 0).map (SSet.toTop.map coneIncl)) := by
    have : IsIso (TopCat.singularHomology₀ε |nerve P| R) := inferInstance
    have : IsIso (TopCat.singularHomology₀ε |nerve (WithTop P)| R) := inferInstance
    have : IsIso ((H R 0).map (SSet.toTop.map coneIncl) ≫
        TopCat.singularHomology₀ε |nerve (WithTop P)| R) := by
      rw [hεNat]; infer_instance
    exact IsIso.of_isIso_comp_right ((H R 0).map (SSet.toTop.map coneIncl))
      (TopCat.singularHomology₀ε |nerve (WithTop P)| R)
  have hIso0 : IsIso (SSet.homologyMap P_cone.hom R 0) := by
    change IsIso (SSet.homologyMap coneIncl R 0)
    have hnat := sSetToSingularIso_naturality coneIncl R 0
    have : IsIso (SSet.homologyMap coneIncl R 0 ≫
        (sSetToSingularIso (nerve (WithTop P)) R 0).hom) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_right (SSet.homologyMap coneIncl R 0)
      (sSetToSingularIso (nerve (WithTop P)) R 0).hom
  have hMonoδ : Mono (P_cone.homologyδ R 1 0 rfl) :=
    ShortComplex.Exact.mono_g (P_cone.homology_exact₃ R 1 0 rfl) (hH1.eq_of_src _ _)
  have hδ0 : P_cone.homologyδ R 1 0 rfl = 0 := by
    apply (cancel_mono (SSet.homologyMap P_cone.hom R 0)).1
    rw [zero_comp]
    exact P_cone.homologyδ_comp R 1 0 rfl
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (P_cone.homologyδ R 1 0 rfl),
    Category.id_comp, zero_comp, hδ0]

/-- Canonical degree-0 singular homology isomorphism `H₀(space d; R) ≅ R`, given by the
augmentation `TopCat.singularHomology₀ε`. -/
def singularHomologyZeroIso (d : C(EuclideanSphere 2, EuclideanSphere 2))
    (R : AddCommGrpCat.{0}) :
    ((singularHomologyFunctor AddCommGrpCat.{0} 0).obj R).obj (space d) ≅ R :=
  asIso (TopCat.singularHomology₀ε (space d) R)

theorem singularHomologyZeroIso_hom (d : C(EuclideanSphere 2, EuclideanSphere 2))
    (R : AddCommGrpCat.{0}) :
    (singularHomologyZeroIso d R).hom = TopCat.singularHomology₀ε (space d) R := by
  unfold singularHomologyZeroIso
  rfl

/-- Excision / cofiber exact sequence for the literal sphere attachment `SphereAttachment.space d`:
- `H₀(space d; R) ≅ R` via `TopCat.singularHomology₀ε`,
- `H₁(space d; R) = 0`,
- `H_n(space d; R) = 0` for all `n ≥ 4`,
- exact 4-term sequence
  `0 ⟶ H₃(space d; R) —connect₃→ H₂(S²; R) —H₂(d)→ H₂(S²; R) —H₂(bottom d)→ H₂(space d; R) ⟶ 0`. -/
theorem singularHomology_exact (d : C(EuclideanSphere 2, EuclideanSphere 2))
    (R : AddCommGrpCat.{0}) :
    IsIso (TopCat.singularHomology₀ε (space d) R) ∧
      IsZero (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj R).obj (space d)) ∧
      (∀ n : ℕ, 4 ≤ n →
        IsZero (((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).obj (space d))) ∧
      (∃ (connect₃ : ((singularHomologyFunctor AddCommGrpCat.{0} 3).obj R).obj (space d) ⟶
            ((singularHomologyFunctor AddCommGrpCat.{0} 2).obj R).obj
              (TopCat.of (EuclideanSphere 2)))
         (hcomp₃ : connect₃ ≫
            ((singularHomologyFunctor AddCommGrpCat.{0} 2).obj R).map (TopCat.ofHom d) = 0),
        Mono connect₃ ∧
        (ShortComplex.mk connect₃
          (((singularHomologyFunctor AddCommGrpCat.{0} 2).obj R).map (TopCat.ofHom d))
          hcomp₃).Exact) ∧
      (∃ hcomp₂ : ((singularHomologyFunctor AddCommGrpCat.{0} 2).obj R).map (TopCat.ofHom d) ≫
            ((singularHomologyFunctor AddCommGrpCat.{0} 2).obj R).map
              (TopCat.ofHom (bottom d)) = 0,
        (ShortComplex.mk
          (((singularHomologyFunctor AddCommGrpCat.{0} 2).obj R).map (TopCat.ofHom d))
          (((singularHomologyFunctor AddCommGrpCat.{0} 2).obj R).map (TopCat.ofHom (bottom d)))
          hcomp₂).Exact ∧
        Epi (((singularHomologyFunctor AddCommGrpCat.{0} 2).obj R).map
          (TopCat.ofHom (bottom d)))) := by
  obtain ⟨M⟩ := exists_attachmentPosetModel d
  let coneIncl : nerve M.P ⟶ nerve (WithTop M.P) :=
    nerveMap (coneSource (P := M.P)).monotone.functor
  let cylIncl : nerve (cylinder M.m) ⟶ nerve (Obj M.m) :=
    nerveMap (cylToObj M.m).monotone.functor
  have : Mono coneIncl :=
    mono_nerveMap_of_injective (coneSource (P := M.P)) (fun _ _ h => WithTop.coe_inj.mp h)
  have : Mono cylIncl :=
    mono_nerveMap_of_injective (cylToObj M.m) (fun _ _ h => Subtype.ext h)
  let P_cone := SSetPair.of coneIncl
  let P_obj := SSetPair.of cylIncl
  let sq := FinitePosetAttachment.explicit_square M.m
  let φ : P_cone ⟶ P_obj :=
    SSetPair.homMk (nerveMap (ICyl M.m).monotone.functor)
      (nerveMap (coneToObj M.m).monotone.functor) sq.w
  have : IsIso (SSetPair.chainComplexMap φ R) :=
    isIso_sSetPair_chainComplexMap_of_isPushout R sq
  have hExcIso (n : ℕ) : IsIso (SSetPair.homologyMap φ R n) :=
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} _ n).map_isIso
      (SSetPair.chainComplexMap φ R)
  have hConeContract : ContractibleSpace |nerve (WithTop M.P)| :=
    haveI : ContractibleSpace (ConePair.Disk E3) :=
      (convex_closedBall (0 : E3 → ℝ) 1).contractibleSpace ⟨0, by simp⟩
    M.eCone.contractibleSpace
  have hConeZero (n : ℕ) (hn : n ≠ 0) : IsZero ((nerve (WithTop M.P)).homology R n) :=
    isZero_sSet_homology_of_contractible_realization (nerve (WithTop M.P)) hConeContract R hn
  have hConeδIso (n : ℕ) (hn : n ≠ 0) : IsIso (P_cone.homologyδ R (n + 1) n rfl) := by
    have : Mono (P_cone.homologyδ R (n + 1) n rfl) :=
      ShortComplex.Exact.mono_g (P_cone.homology_exact₃ R (n + 1) n rfl)
        ((hConeZero (n + 1) (Nat.succ_ne_zero n)).eq_of_src _ _)
    have : Epi (P_cone.homologyδ R (n + 1) n rfl) :=
      ShortComplex.Exact.epi_f (P_cone.homology_exact₁ R (n + 1) n rfl)
        ((hConeZero n hn).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  let eP (n : ℕ) : (nerve M.P).homology R n ≅ (H R n).obj (TopCat.of (EuclideanSphere 2)) :=
    sSetToSingularIso (nerve M.P) R n ≪≫ (H R n).mapIso (TopCat.isoOfHomeo M.eP)
  let eQ (n : ℕ) : (nerve M.Q).homology R n ≅ (H R n).obj (TopCat.of (EuclideanSphere 2)) :=
    sSetToSingularIso (nerve M.Q) R n ≪≫ (H R n).mapIso (TopCat.isoOfHomeo M.eQ)
  have hR_iso (n : ℕ) : IsIso (SSet.homologyMap (FinitePosetAttachment.R M.m) R n) := by
    have : IsIso ((H R n).map (SSet.toTop.map (FinitePosetAttachment.R M.m))) :=
      isIso_singularHomology_map_of_he (FinitePosetAttachment.realizeProjection_he M.m) R n
    have hnat := sSetToSingularIso_naturality (FinitePosetAttachment.R M.m) R n
    have : IsIso (SSet.homologyMap (FinitePosetAttachment.R M.m) R n ≫
        (sSetToSingularIso (nerve M.Q) R n).hom) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_right (SSet.homologyMap (FinitePosetAttachment.R M.m) R n)
      (sSetToSingularIso (nerve M.Q) R n).hom
  let eCyl_nerve (n : ℕ) : (nerve (cylinder M.m)).homology R n ≅
      (H R n).obj (TopCat.of (EuclideanSphere 2)) :=
    (@asIso _ _ _ _ (SSet.homologyMap (FinitePosetAttachment.R M.m) R n) (hR_iso n)) ≪≫ eQ n
  have hF_iso (n : ℕ) : IsIso ((H R n).map (TopCat.ofHom M.F)) :=
    isIso_singularHomology_map_of_he M.hF R n
  let eObj_nerve (n : ℕ) : (nerve (Obj M.m)).homology R n ≅ (H R n).obj (space d) :=
    sSetToSingularIso (nerve (Obj M.m)) R n ≪≫
      @asIso _ _ _ _ ((H R n).map (TopCat.ofHom M.F)) (hF_iso n)
  have hBotComm_nerve (n : ℕ) :
      SSet.homologyMap cylIncl R n ≫ (eObj_nerve n).hom =
        (eCyl_nerve n).hom ≫ (H R n).map (TopCat.ofHom (bottom d)) := by
    have hJinv : SSet.homologyMap (FinitePosetAttachment.J M.m) R n ≫
        SSet.homologyMap (FinitePosetAttachment.R M.m) R n = 𝟙 _ := by
      rw [← SSet.homologyMap_comp, FinitePosetAttachment.JR, SSet.homologyMap_id]
    have hRinv : (@asIso _ _ _ _ (SSet.homologyMap (FinitePosetAttachment.R M.m) R n)
        (hR_iso n)).inv = SSet.homologyMap (FinitePosetAttachment.J M.m) R n := by
      apply (cancel_mono (SSet.homologyMap (FinitePosetAttachment.R M.m) R n)).1
      rw [asIso_inv, IsIso.inv_hom_id, hJinv]
    have hJeq : (eCyl_nerve n).inv =
        (eQ n).inv ≫ SSet.homologyMap (FinitePosetAttachment.J M.m) R n := by
      change (eQ n).inv ≫ (@asIso _ _ _ _ (SSet.homologyMap (FinitePosetAttachment.R M.m) R n)
        (hR_iso n)).inv = _
      rw [hRinv]
    apply (cancel_epi (eCyl_nerve n).inv).1
    rw [Iso.inv_hom_id_assoc, hJeq]
    change (eQ n).inv ≫ (SSet.homologyMap (FinitePosetAttachment.J M.m) R n ≫
        SSet.homologyMap cylIncl R n) ≫ (eObj_nerve n).hom = _
    rw [← SSet.homologyMap_comp]
    dsimp only [eObj_nerve, eQ]
    rw [Iso.trans_hom, Iso.trans_inv, Category.assoc, sSetToSingularIso_naturality_assoc]
    have htop : SSet.toTop.map (FinitePosetAttachment.J M.m ≫ cylIncl) ≫ TopCat.ofHom M.F =
        (TopCat.isoOfHomeo M.eQ).hom ≫ TopCat.ofHom (bottom d) := by
      apply TopCat.ext
      intro y
      change M.F (SSet.toTop.map (FinitePosetAttachment.J M.m ≫ cylIncl) y) =
        bottom d (M.eQ y)
      rw [SSet.toTop.map_comp]
      exact M.hBot y
    rw [asIso_hom, ← (H R n).map_comp, htop, (H R n).map_comp,
      Iso.inv_hom_id_assoc, Functor.mapIso_inv,
      ← (H R n).map_comp_assoc, Iso.inv_hom_id, (H R n).map_id, Category.id_comp]
  let eCyl (n : ℕ) : P_obj.left.homology R n ≅
      (H R n).obj (TopCat.of (EuclideanSphere 2)) :=
    eCyl_nerve n
  let eObj (n : ℕ) : P_obj.right.homology R n ≅ (H R n).obj (space d) :=
    eObj_nerve n
  have hBotComm (n : ℕ) :
      SSet.homologyMap P_obj.hom R n ≫ (eObj n).hom =
        (eCyl n).hom ≫ (H R n).map (TopCat.ofHom (bottom d)) :=
    hBotComm_nerve n
  have hAttComm (n : ℕ) :
      SSet.homologyMap (nerveMap M.m.monotone.functor) R n ≫ (eQ n).hom =
        (eP n).hom ≫ (H R n).map (TopCat.ofHom d) := by
    dsimp only [eP, eQ]
    rw [Iso.trans_hom, Iso.trans_hom, sSetToSingularIso_naturality_assoc, Category.assoc,
      Functor.mapIso_hom, Functor.mapIso_hom, ← (H R n).map_comp, ← (H R n).map_comp]
    congr 1
    exact singularHomology_map_eq_of_homotopic ⟨M.hAtt⟩ R n
  let eRel (n : ℕ) (hn : n ≠ 0) :
      P_obj.homology R (n + 1) ≅ (H R n).obj (TopCat.of (EuclideanSphere 2)) :=
    (@asIso _ _ _ _ (SSetPair.homologyMap φ R (n + 1)) (hExcIso (n + 1))).symm ≪≫
      @asIso _ _ _ _ (P_cone.homologyδ R (n + 1) n rfl) (hConeδIso n hn) ≪≫ eP n
  have hδComm (n : ℕ) (hn : n ≠ 0) :
      P_obj.homologyδ R (n + 1) n rfl ≫ (eCyl n).hom =
        (eRel n hn).hom ≫ (H R n).map (TopCat.ofHom d) := by
    apply (cancel_epi (SSetPair.homologyMap φ R (n + 1))).1
    have hnat := sSetPair_homologyδ_naturality φ R (n + 1) n rfl
    rw [← Category.assoc, hnat, Category.assoc]
    have hRelPhi : SSetPair.homologyMap φ R (n + 1) ≫ (eRel n hn).hom =
        P_cone.homologyδ R (n + 1) n rfl ≫ (eP n).hom := by
      change SSetPair.homologyMap φ R (n + 1) ≫
          inv (SSetPair.homologyMap φ R (n + 1)) ≫
            P_cone.homologyδ R (n + 1) n rfl ≫ (eP n).hom = _
      rw [IsIso.hom_inv_id_assoc]
    have hδ_rhs : SSetPair.homologyMap φ R (n + 1) ≫ (eRel n hn).hom ≫
        (H R n).map (TopCat.ofHom d) =
        P_cone.homologyδ R (n + 1) n rfl ≫
          SSet.homologyMap (nerveMap M.m.monotone.functor) R n ≫ (eQ n).hom := by
      calc SSetPair.homologyMap φ R (n + 1) ≫ (eRel n hn).hom ≫ (H R n).map (TopCat.ofHom d)
          = (SSetPair.homologyMap φ R (n + 1) ≫ (eRel n hn).hom) ≫ (H R n).map (TopCat.ofHom d) :=
            (Category.assoc _ _ _).symm
        _ = (P_cone.homologyδ R (n + 1) n rfl ≫ (eP n).hom) ≫ (H R n).map (TopCat.ofHom d) := by
            rw [hRelPhi]
        _ = P_cone.homologyδ R (n + 1) n rfl ≫ ((eP n).hom ≫ (H R n).map (TopCat.ofHom d)) :=
            Category.assoc _ _ _
        _ = P_cone.homologyδ R (n + 1) n rfl ≫
              SSet.homologyMap (nerveMap M.m.monotone.functor) R n ≫ (eQ n).hom :=
            congrArg (P_cone.homologyδ R (n + 1) n rfl ≫ ·) (hAttComm n).symm
    rw [hδ_rhs]
    change P_cone.homologyδ R (n + 1) n rfl ≫
        SSet.homologyMap (nerveMap (ICyl M.m).monotone.functor) R n ≫
          SSet.homologyMap (FinitePosetAttachment.R M.m) R n ≫ (eQ n).hom =
      P_cone.homologyδ R (n + 1) n rfl ≫
        SSet.homologyMap (nerveMap M.m.monotone.functor) R n ≫ (eQ n).hom
    have hIJ : SSet.homologyMap (nerveMap (ICyl M.m).monotone.functor) R n ≫
        SSet.homologyMap (FinitePosetAttachment.R M.m) R n ≫ (eQ n).hom =
        SSet.homologyMap (nerveMap M.m.monotone.functor) R n ≫ (eQ n).hom := by
      rw [← Category.assoc, ← SSet.homologyMap_comp, FinitePosetAttachment.IJ]
    exact congrArg (P_cone.homologyδ R (n + 1) n rfl ≫ ·) hIJ
  have hObjZero_of_ends {n : ℕ}
      (hC : IsZero (P_obj.left.homology R n))
      (hRel : IsZero (P_obj.homology R n)) :
      IsZero ((H R n).obj (space d)) := by
    have hEx := P_obj.homology_exact₂ R n
    have : Mono (P_obj.homologyπ R n) := hEx.mono_g (hC.eq_of_src _ _)
    have hD : IsZero (P_obj.right.homology R n) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_mono (P_obj.homologyπ R n),
        Category.id_comp, zero_comp]
      exact hRel.eq_of_tgt _ _
    exact hD.of_iso (eObj n).symm
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · have hC1 : IsZero (P_obj.left.homology R 1) :=
      (isZero_singularHomologySphereTwo R 1 (by decide) (by decide)).of_iso (eCyl 1)
    have hCone1 : IsZero (P_cone.homology R 1) :=
      isZero_conePair_homology_one M.eP M.eCone R
    have hRel1 : IsZero (P_obj.homology R 1) :=
      hCone1.of_iso (@asIso _ _ _ _ (SSetPair.homologyMap φ R 1) (hExcIso 1)).symm
    exact hObjZero_of_ends hC1 hRel1
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm0 : m ≠ 0 := by omega
    have hCn : IsZero (P_obj.left.homology R (m + 1)) :=
      (isZero_singularHomologySphereTwo R (m + 1) (by omega) (by omega)).of_iso (eCyl (m + 1))
    have hReln : IsZero (P_obj.homology R (m + 1)) :=
      (isZero_singularHomologySphereTwo R m hm0 (by omega)).of_iso (eRel m hm0)
    exact hObjZero_of_ends hCn hReln
  · let connect₃ : (H R 3).obj (space d) ⟶ (H R 2).obj (TopCat.of (EuclideanSphere 2)) :=
      (eObj 3).inv ≫ P_obj.homologyπ R 3 ≫ (eRel 2 (by decide)).hom
    have hcomp₃ : connect₃ ≫ (H R 2).map (TopCat.ofHom d) = 0 := by
      dsimp only [connect₃]
      rw [Category.assoc, Category.assoc, ← hδComm 2 (by decide),
        P_obj.comp_homologyδ_assoc R 3 2 rfl, zero_comp, comp_zero]
    refine ⟨connect₃, hcomp₃, ?_, ?_⟩
    · have hC3 : IsZero (P_obj.left.homology R 3) :=
        (isZero_singularHomologySphereTwo R 3 (by decide) (by decide)).of_iso (eCyl 3)
      have : Mono (P_obj.homologyπ R 3) :=
        (P_obj.homology_exact₂ R 3).mono_g (hC3.eq_of_src _ _)
      dsimp only [connect₃]
      infer_instance
    · let S₁ := ShortComplex.mk (P_obj.homologyπ R 3) (P_obj.homologyδ R 3 2 rfl)
        (P_obj.comp_homologyδ R 3 2 rfl)
      let S₂ := ShortComplex.mk connect₃ ((H R 2).map (TopCat.ofHom d)) hcomp₃
      let eSC : S₁ ≅ S₂ := ShortComplex.isoMk (eObj 3) (eRel 2 (by decide)) (eCyl 2)
        (by dsimp [S₁, S₂, connect₃]; rw [Iso.hom_inv_id_assoc])
        (by dsimp [S₁, S₂]; exact (hδComm 2 (by decide)).symm)
      exact ShortComplex.exact_of_iso eSC (P_obj.homology_exact₃ R 3 2 rfl)
  · have hcomp₂ : (H R 2).map (TopCat.ofHom d) ≫
        (H R 2).map (TopCat.ofHom (bottom d)) = 0 := by
      apply (cancel_epi (eRel 2 (by decide)).hom).1
      rw [← Category.assoc, ← hδComm 2 (by decide), Category.assoc, ← hBotComm 2,
        P_obj.homologyδ_comp_assoc R 3 2 rfl, zero_comp, comp_zero]
    refine ⟨hcomp₂, ?_, ?_⟩
    · let S₁ := ShortComplex.mk (P_obj.homologyδ R 3 2 rfl) (SSet.homologyMap P_obj.hom R 2)
        (P_obj.homologyδ_comp R 3 2 rfl)
      let S₂ := ShortComplex.mk ((H R 2).map (TopCat.ofHom d))
        ((H R 2).map (TopCat.ofHom (bottom d))) hcomp₂
      let eSC : S₁ ≅ S₂ := ShortComplex.isoMk (eRel 2 (by decide)) (eCyl 2) (eObj 2)
        (by dsimp [S₁, S₂]; exact (hδComm 2 (by decide)).symm)
        (by dsimp [S₁, S₂]; exact (hBotComm 2).symm)
      exact ShortComplex.exact_of_iso eSC (P_obj.homology_exact₁ R 3 2 rfl)
    · have hRel2 : IsZero (P_obj.homology R 2) :=
        (isZero_singularHomologySphereTwo R 1 (by decide) (by decide)).of_iso (eRel 1 (by decide))
      have : Epi (SSet.homologyMap P_obj.hom R 2) :=
        (P_obj.homology_exact₂ R 2).epi_f (hRel2.eq_of_tgt _ _)
      have hfac : (H R 2).map (TopCat.ofHom (bottom d)) =
          (eCyl 2).inv ≫ SSet.homologyMap P_obj.hom R 2 ≫ (eObj 2).hom := by
        rw [hBotComm 2, Iso.inv_hom_id_assoc]
      rw [hfac]
      infer_instance

end SphereAttachment

/-! ### Section 2: Universal, integral, localized, and torsion homology of `WielandPowerAttachment.space k` -/

namespace WielandPowerAttachment

private def isoKernelOfExactMono {A B C : AddCommGrpCat.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (hfg : f ≫ g = 0) (hex : (ShortComplex.mk f g hfg).Exact) [Mono f] :
    A ≅ kernel g :=
  let lift {T : AddCommGrpCat.{0}} (k : T ⟶ B) (hk : k ≫ g = 0) : T ⟶ A :=
    have h : ∀ t : T, ∃ a : A, f a = k t := fun t =>
      (ShortComplex.ab_exact_iff _).1 hex (k t) (ConcreteCategory.congr_hom hk t)
    AddCommGrpCat.ofHom
      { toFun := fun t => (h t).choose
        map_zero' := (AddCommGrpCat.mono_iff_injective f).1 inferInstance (by
          rw [(h 0).choose_spec, map_zero, map_zero])
        map_add' := fun x y => (AddCommGrpCat.mono_iff_injective f).1 inferInstance (
          calc f ((h (x + y)).choose) = k (x + y) := (h (x + y)).choose_spec
            _ = k x + k y := map_add k.hom x y
            _ = f ((h x).choose) + f ((h y).choose) := by
              rw [(h x).choose_spec, (h y).choose_spec]
            _ = f ((h x).choose + (h y).choose) := (map_add f.hom _ _).symm) }
  let hlim : IsLimit (KernelFork.ofι f hfg) :=
    KernelFork.IsLimit.ofι _ _
      (fun {T} k hk => lift k hk)
      (fun {T} k hk => by
        ext t
        exact ((ShortComplex.ab_exact_iff _).1 hex (k t)
          (ConcreteCategory.congr_hom hk t)).choose_spec)
      (fun {T} k hk m hm => by
        apply (cancel_mono f).1
        rw [hm]
        ext t
        exact ((ShortComplex.ab_exact_iff _).1 hex (k t)
          (ConcreteCategory.congr_hom hk t)).choose_spec.symm)
  hlim.conePointUniqueUpToIso (limit.isLimit _)

private def isoCokernelOfExactEpi {A B C : AddCommGrpCat.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (hfg : f ≫ g = 0) (hex : (ShortComplex.mk f g hfg).Exact) [Epi g] :
    C ≅ cokernel f :=
  let hcolim : IsColimit (CokernelCofork.ofπ g hfg) :=
    CokernelCofork.IsColimit.ofπ _ _
      (fun {T} k hk =>
        have hsurj : Function.Surjective g := (AddCommGrpCat.epi_iff_surjective g).1 inferInstance
        have hwd : ∀ b₁ b₂ : B, g b₁ = g b₂ → k b₁ = k b₂ := fun b₁ b₂ hb => by
          have hsub : g (b₁ - b₂) = 0 := by rw [map_sub, hb, sub_self]
          obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff _).1 hex (b₁ - b₂) hsub
          have hka : k (b₁ - b₂) = 0 := by
            rw [← ha]
            exact ConcreteCategory.congr_hom hk a
          exact sub_eq_zero.mp (by rwa [map_sub] at hka)
        AddCommGrpCat.ofHom
          { toFun := fun c => k (hsurj c).choose
            map_zero' := by
              rw [hwd (hsurj 0).choose 0 ((hsurj 0).choose_spec.trans (map_zero g.hom).symm),
                map_zero]
            map_add' := fun x y => by
              rw [hwd (hsurj (x + y)).choose ((hsurj x).choose + (hsurj y).choose) (by
                rw [(hsurj (x + y)).choose_spec, map_add, (hsurj x).choose_spec,
                  (hsurj y).choose_spec]), map_add] })
      (fun {T} k hk => by
        ext b
        have hsurj : Function.Surjective g := (AddCommGrpCat.epi_iff_surjective g).1 inferInstance
        have hwd : ∀ b₁ b₂ : B, g b₁ = g b₂ → k b₁ = k b₂ := fun b₁ b₂ hb => by
          have hsub : g (b₁ - b₂) = 0 := by rw [map_sub, hb, sub_self]
          obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff _).1 hex (b₁ - b₂) hsub
          have hka : k (b₁ - b₂) = 0 := by
            rw [← ha]
            exact ConcreteCategory.congr_hom hk a
          exact sub_eq_zero.mp (by rwa [map_sub] at hka)
        exact hwd (hsurj (g b)).choose b (hsurj (g b)).choose_spec)
      (fun {T} k hk m hm => by
        apply (cancel_epi g).1
        rw [hm]
        ext b
        have hsurj : Function.Surjective g := (AddCommGrpCat.epi_iff_surjective g).1 inferInstance
        have hwd : ∀ b₁ b₂ : B, g b₁ = g b₂ → k b₁ = k b₂ := fun b₁ b₂ hb => by
          have hsub : g (b₁ - b₂) = 0 := by rw [map_sub, hb, sub_self]
          obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff _).1 hex (b₁ - b₂) hsub
          have hka : k (b₁ - b₂) = 0 := by
            rw [← ha]
            exact ConcreteCategory.congr_hom hk a
          exact sub_eq_zero.mp (by rwa [map_sub] at hka)
        exact (hwd (hsurj (g b)).choose b (hsurj (g b)).choose_spec).symm)
  hcolim.coconePointUniqueUpToIso (colimit.isColimit _)

private def cokernelIsoOfEqZero {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) (hf : f = 0) :
    cokernel f ≅ Y := by
  have : IsIso (cokernel.π f) :=
    CokernelCofork.IsColimit.isIso_π (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f))
      (cokernelIsCokernel f) hf
  exact (asIso (cokernel.π f)).symm

private def kernelIsoOfEqZero {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) (hf : f = 0) :
    kernel f ≅ X := by
  have : IsIso (kernel.ι f) :=
    KernelFork.IsLimit.isIso_ι (KernelFork.ofι (kernel.ι f) (kernel.condition f))
      (kernelIsKernel f) hf
  exact asIso (kernel.ι f)

private def cokernelIntNsmulIsoZMod (k : ℕ) :
    cokernel (k • 𝟙 (AddCommGrpCat.of ℤ)) ≅ AddCommGrpCat.of (ZMod k) := by
  let π : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod k) :=
    AddCommGrpCat.ofHom (Int.castAddHom (ZMod k))
  have hcond : (k • 𝟙 (AddCommGrpCat.of ℤ)) ≫ π = 0 := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change ((k • x : ℤ) : ZMod k) = 0
    simp
  have hsurj : Function.Surjective π := ZMod.intCast_surjective
  have hwd : ∀ {T : AddCommGrpCat.{0}} (g : AddCommGrpCat.of ℤ ⟶ T),
      (k • 𝟙 (AddCommGrpCat.of ℤ)) ≫ g = 0 →
      ∀ z₁ z₂ : ℤ, (z₁ : ZMod k) = (z₂ : ZMod k) → g z₁ = g z₂ := by
    intro T g hg z₁ z₂ hz
    have hg1 : g (k : ℤ) = 0 := by
      have h1 := ConcreteCategory.congr_hom hg (1 : ℤ)
      change g (k • (1 : ℤ)) = 0 at h1
      simpa [nsmul_eq_mul] using h1
    have h0 : ((z₁ - z₂ : ℤ) : ZMod k) = 0 := by rw [Int.cast_sub, hz, sub_self]
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z₁ - z₂) k).1 h0
    have hq' : z₁ - z₂ = q • (k : ℤ) := by
      rw [hq, mul_comm, zsmul_eq_mul]
      rfl
    have hsub : g (z₁ - z₂) = 0 := by
      rw [hq', map_zsmul, hg1, smul_zero]
    exact sub_eq_zero.mp (by rwa [map_sub] at hsub)
  let descFn {T : AddCommGrpCat.{0}} (g : AddCommGrpCat.of ℤ ⟶ T)
      (hg : (k • 𝟙 (AddCommGrpCat.of ℤ)) ≫ g = 0) : AddCommGrpCat.of (ZMod k) ⟶ T :=
    AddCommGrpCat.ofHom
      { toFun := fun c => g (hsurj c).choose
        map_zero' := by
          rw [hwd g hg (hsurj 0).choose 0
            ((hsurj 0).choose_spec.trans Int.cast_zero.symm), map_zero]
        map_add' := fun x y => by
          have hxy : (((hsurj (x + y)).choose : ℤ) : ZMod k) =
              (((hsurj x).choose + (hsurj y).choose : ℤ) : ZMod k) := by
            rw [Int.cast_add]
            exact (hsurj (x + y)).choose_spec.trans
              (congrArg₂ (· + ·) (hsurj x).choose_spec.symm (hsurj y).choose_spec.symm)
          rw [hwd g hg _ _ hxy, map_add] }
  have hcolim : IsColimit (CokernelCofork.ofπ π hcond) :=
    CokernelCofork.IsColimit.ofπ _ _
      (fun {T} g hg => descFn g hg)
      (fun {T} g hg => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro z
        exact hwd g hg (hsurj (z : ZMod k)).choose z (hsurj (z : ZMod k)).choose_spec)
      (fun {T} g hg m hm => by
        have : Epi π := (AddCommGrpCat.epi_iff_surjective π).2 hsurj
        apply (cancel_epi π).1
        rw [hm]
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro z
        exact (hwd g hg (hsurj (z : ZMod k)).choose z (hsurj (z : ZMod k)).choose_spec).symm)
  exact (colimit.isColimit _).coconePointUniqueUpToIso hcolim

/-- Universal singular homology characterization of the literal `WielandPowerAttachment.space k`
for every `k : ℕ` and small abelian group `R : AddCommGrpCat.{0}`:
- `TopCat.singularHomology₀ε (space k) R : H₀(space k; R) ⟶ R` is an isomorphism,
- `H₁(space k; R) = 0`,
- `H₂(space k; R) ≅ cokernel (k • 𝟙 R)`,
- `H₃(space k; R) ≅ kernel (k • 𝟙 R)`,
- `H_n(space k; R) = 0` for all `n ≥ 4`. -/
theorem singularHomology_universal (k : ℕ) (R : AddCommGrpCat.{0}) :
    IsIso (TopCat.singularHomology₀ε (space k) R) ∧
      IsZero (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj R).obj (space k)) ∧
      Nonempty (((singularHomologyFunctor AddCommGrpCat.{0} 2).obj R).obj (space k) ≅
        cokernel (k • 𝟙 R)) ∧
      Nonempty (((singularHomologyFunctor AddCommGrpCat.{0} 3).obj R).obj (space k) ≅
        kernel (k • 𝟙 R)) ∧
      (∀ n : ℕ, 4 ≤ n →
        IsZero (((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).obj (space k))) := by
  let d := SpherePower.powerMap pole k
  obtain ⟨h0, h1, hge4, ⟨connect₃, hcomp₃, hMono₃, hex₃⟩, ⟨hcomp₂, hex₂, hEpi₂⟩⟩ :=
    SphereAttachment.singularHomology_exact d R
  obtain ⟨eS2⟩ := nonempty_singularHomologySphereTwoIso R
  have hd_eq : (H R 2).map (TopCat.ofHom d) =
      k • 𝟙 ((H R 2).obj (TopCat.of (EuclideanSphere 2))) :=
    SpherePower.singularHomology_map_powerMap pole k R (by decide)
  have hconj : eS2.inv ≫ (H R 2).map (TopCat.ofHom d) ≫ eS2.hom = k • 𝟙 R := by
    rw [hd_eq, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Iso.inv_hom_id]
  have hsq : (H R 2).map (TopCat.ofHom d) ≫ eS2.hom = eS2.hom ≫ (k • 𝟙 R) := by
    rw [← hconj, Iso.hom_inv_id_assoc]
  refine ⟨h0, h1, ?_, ?_, hge4⟩
  · let eCok₁ : (H R 2).obj (space k) ≅ cokernel ((H R 2).map (TopCat.ofHom d)) :=
      isoCokernelOfExactEpi _ _ hcomp₂ hex₂
    let eCok₂ : cokernel ((H R 2).map (TopCat.ofHom d)) ≅ cokernel (k • 𝟙 R) :=
      cokernel.mapIso _ _ eS2 eS2 hsq
    exact ⟨eCok₁ ≪≫ eCok₂⟩
  · let eKer₁ : (H R 3).obj (space k) ≅ kernel ((H R 2).map (TopCat.ofHom d)) :=
      isoKernelOfExactMono _ _ hcomp₃ hex₃
    let eKer₂ : kernel ((H R 2).map (TopCat.ofHom d)) ≅ kernel (k • 𝟙 R) :=
      kernel.mapIso _ _ eS2 eS2 hsq
    exact ⟨eKer₁ ≪≫ eKer₂⟩

/-- If multiplication by `k` is an automorphism of `R`, then all positive-degree singular
homology groups of `WielandPowerAttachment.space k` with coefficients in `R` vanish. -/
theorem singularHomology_acyclic_of_isIso_nsmul (k : ℕ) (R : AddCommGrpCat.{0})
    (hIso : IsIso (k • 𝟙 R)) :
    ∀ n : ℕ, 1 ≤ n →
      IsZero (((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).obj (space k)) := by
  obtain ⟨_, h1, ⟨e2⟩, ⟨e3⟩, hge4⟩ := singularHomology_universal k R
  intro n hn
  match n with
  | 0 => omega
  | 1 => exact h1
  | 2 =>
    have hπ0 : cokernel.π (k • 𝟙 R) = 0 := by
      rw [← cancel_epi (k • 𝟙 R), cokernel.condition, comp_zero]
    have hCok0 : IsZero (cokernel (k • 𝟙 R)) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (cokernel.π (k • 𝟙 R)), hπ0, zero_comp, comp_zero]
    exact hCok0.of_iso e2
  | 3 =>
    have hι0 : kernel.ι (k • 𝟙 R) = 0 := by
      rw [← cancel_mono (k • 𝟙 R), kernel.condition, zero_comp]
    have hKer0 : IsZero (kernel (k • 𝟙 R)) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_mono (kernel.ι (k • 𝟙 R)), hι0, comp_zero, zero_comp]
    exact hKer0.of_iso e3
  | n + 4 => exact hge4 (n + 4) (by omega)

/-- Integral singular homology of `WielandPowerAttachment.space k` for every `k ≥ 1`:
- `TopCat.singularHomology₀ε (space k) ℤ : H₀(space k; ℤ) ⟶ ℤ` is an isomorphism,
- `H₂(space k; ℤ) ≅ ZMod k`,
- `H_n(space k; ℤ) = 0` for all `n ≥ 1, n ≠ 2`. -/
theorem singularHomology_integral (k : ℕ) (hk : 1 ≤ k) :
    IsIso (TopCat.singularHomology₀ε (space k) (AddCommGrpCat.of ℤ)) ∧
      Nonempty (((singularHomologyFunctor AddCommGrpCat.{0} 2).obj (AddCommGrpCat.of ℤ)).obj
        (space k) ≅ AddCommGrpCat.of (ZMod k)) ∧
      (∀ n : ℕ, 1 ≤ n → n ≠ 2 →
        IsZero (((singularHomologyFunctor AddCommGrpCat.{0} n).obj (AddCommGrpCat.of ℤ)).obj
          (space k))) := by
  obtain ⟨h0, h1, ⟨e2⟩, ⟨e3⟩, hge4⟩ := singularHomology_universal k (AddCommGrpCat.of ℤ)
  refine ⟨h0, ⟨e2 ≪≫ cokernelIntNsmulIsoZMod k⟩, ?_⟩
  intro n hn hn2
  match n with
  | 0 => omega
  | 1 => exact h1
  | 2 => exact (hn2 rfl).elim
  | 3 =>
    have hMono : Mono (k • 𝟙 (AddCommGrpCat.of ℤ)) := by
      rw [AddCommGrpCat.mono_iff_injective]
      intro a b hab
      have hk0 : (k : ℤ) ≠ 0 := by omega
      change (k : ℤ) * a = (k : ℤ) * b at hab
      exact mul_left_cancel₀ hk0 hab
    have hι0 : kernel.ι (k • 𝟙 (AddCommGrpCat.of ℤ)) = 0 := by
      rw [← cancel_mono (k • 𝟙 (AddCommGrpCat.of ℤ)), kernel.condition, zero_comp]
    have hKer0 : IsZero (kernel (k • 𝟙 (AddCommGrpCat.of ℤ))) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_mono (kernel.ι (k • 𝟙 (AddCommGrpCat.of ℤ))),
        hι0, comp_zero, zero_comp]
    exact hKer0.of_iso e3
  | n + 4 => exact hge4 (n + 4) (by omega)

/-- Integral singular homology at `k = 0` (attaching along the constant map yields the homology of
`S² ∨ S³`): `H₀ ≅ ℤ`, `H₁ = 0`, `H₂ ≅ ℤ`, `H₃ ≅ ℤ`, and `H_n = 0` for `n ≥ 4`. -/
theorem singularHomology_integral_zero :
    IsIso (TopCat.singularHomology₀ε (space 0) (AddCommGrpCat.of ℤ)) ∧
      IsZero (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj (AddCommGrpCat.of ℤ)).obj
        (space 0)) ∧
      Nonempty (((singularHomologyFunctor AddCommGrpCat.{0} 2).obj (AddCommGrpCat.of ℤ)).obj
        (space 0) ≅ AddCommGrpCat.of ℤ) ∧
      Nonempty (((singularHomologyFunctor AddCommGrpCat.{0} 3).obj (AddCommGrpCat.of ℤ)).obj
        (space 0) ≅ AddCommGrpCat.of ℤ) ∧
      (∀ n : ℕ, 4 ≤ n →
        IsZero (((singularHomologyFunctor AddCommGrpCat.{0} n).obj (AddCommGrpCat.of ℤ)).obj
          (space 0))) := by
  obtain ⟨h0, h1, ⟨e2⟩, ⟨e3⟩, hge4⟩ := singularHomology_universal 0 (AddCommGrpCat.of ℤ)
  have hz : (0 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ) = 0 := zero_nsmul _
  exact ⟨h0, h1, ⟨e2 ≪≫ cokernelIsoOfEqZero _ hz⟩, ⟨e3 ≪≫ kernelIsoOfEqZero _ hz⟩, hge4⟩

/-- For every `k ≥ 1`, the localized coefficient ring `Localization.Away (k : ℤ)` is nontrivial
(contrasting with `k = 0`, where `Localization.Away (0 : ℤ)` is the zero ring). -/
theorem nontrivial_localizationAway (k : ℕ) (hk : 1 ≤ k) :
    Nontrivial (Localization.Away (k : ℤ)) :=
  ⟨⟨0, 1, fun h => by
    have h1 : algebraMap ℤ (Localization.Away (k : ℤ)) 1 = 0 := by
      rw [map_one]; exact h.symm
    obtain ⟨⟨c, r, hr⟩, hc⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (k : ℤ))
      (Localization.Away (k : ℤ)) 1).1 h1
    rw [mul_one] at hc
    have hk0 : (k : ℤ) ≠ 0 := by omega
    exact pow_ne_zero r hk0 (hr.trans hc)⟩⟩

private theorem isIso_nsmul_localizationAway (k : ℕ) :
    IsIso (k • 𝟙 (AddCommGrpCat.of (Localization.Away (k : ℤ)))) := by
  let S := Localization.Away (k : ℤ)
  let u : Sˣ := (IsLocalization.Away.algebraMap_isUnit (S := S) (k : ℤ)).unit
  let inv : AddCommGrpCat.of S ⟶ AddCommGrpCat.of S :=
    AddCommGrpCat.ofHom (AddMonoidHom.mulLeft ((u⁻¹ : Sˣ) : S))
  have hu : (u : S) = (k : S) := by
    change algebraMap ℤ S (k : ℤ) = (k : S)
    simp
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · ext x
    change ((u⁻¹ : Sˣ) : S) * (k • x) = x
    rw [nsmul_eq_mul, ← mul_assoc, ← hu, Units.inv_mul, one_mul]
  · ext x
    change k • (((u⁻¹ : Sˣ) : S) * x) = x
    rw [nsmul_eq_mul, ← mul_assoc, ← hu, Units.mul_inv, one_mul]

/-- Localized singular homology away from `k`: all positive-degree singular homology groups of
`WielandPowerAttachment.space k` with `Localization.Away (k : ℤ)` coefficients vanish.
(For `k ≥ 1`, `Localization.Away (k : ℤ)` is nontrivial by `nontrivial_localizationAway`; at
`k = 0`, `Localization.Away (0 : ℤ)` is the zero ring.) -/
theorem singularHomology_localized_acyclic (k : ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      IsZero (((singularHomologyFunctor AddCommGrpCat.{0} n).obj
        (AddCommGrpCat.of (Localization.Away (k : ℤ)))).obj (space k)) :=
  singularHomology_acyclic_of_isIso_nsmul k _ (isIso_nsmul_localizationAway k)

/-- Rational singular homology: for every `k ≥ 1`, all positive-degree rational singular homology
groups of `WielandPowerAttachment.space k` vanish. -/
theorem singularHomology_rational_acyclic (k : ℕ) (hk : 1 ≤ k) :
    ∀ n : ℕ, 1 ≤ n →
      IsZero (((singularHomologyFunctor AddCommGrpCat.{0} n).obj (AddCommGrpCat.of ℚ)).obj
        (space k)) := by
  apply singularHomology_acyclic_of_isIso_nsmul k
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let inv : AddCommGrpCat.of ℚ ⟶ AddCommGrpCat.of ℚ :=
    AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (k : ℚ)⁻¹)
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · ext x
    change (k : ℚ)⁻¹ * (k • x) = x
    rw [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
  · ext x
    change k • ((k : ℚ)⁻¹ * x) = x
    rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]

/-- Mod-`k` singular homology: `H₂(space k; ZMod k) ≅ ZMod k` and `H₃(space k; ZMod k) ≅ ZMod k`. -/
theorem singularHomology_modSelf (k : ℕ) :
    Nonempty (((singularHomologyFunctor AddCommGrpCat.{0} 2).obj (AddCommGrpCat.of (ZMod k))).obj
        (space k) ≅ AddCommGrpCat.of (ZMod k)) ∧
      Nonempty (((singularHomologyFunctor AddCommGrpCat.{0} 3).obj (AddCommGrpCat.of (ZMod k))).obj
        (space k) ≅ AddCommGrpCat.of (ZMod k)) := by
  obtain ⟨_, _, ⟨e2⟩, ⟨e3⟩, _⟩ := singularHomology_universal k (AddCommGrpCat.of (ZMod k))
  have hz : k • 𝟙 (AddCommGrpCat.of (ZMod k)) = 0 := by
    ext x
    change k • x = 0
    simp [nsmul_eq_mul]
  exact ⟨⟨e2 ≪≫ cokernelIsoOfEqZero _ hz⟩, ⟨e3 ≪≫ kernelIsoOfEqZero _ hz⟩⟩

/-- Coprime-torsion acyclicity: if `Nat.Coprime k q`, all positive-degree mod-`q` singular
homology groups of `WielandPowerAttachment.space k` vanish. -/
theorem singularHomology_coprime_acyclic (k q : ℕ) (hcop : Nat.Coprime k q) :
    ∀ n : ℕ, 1 ≤ n →
      IsZero (((singularHomologyFunctor AddCommGrpCat.{0} n).obj (AddCommGrpCat.of (ZMod q))).obj
        (space k)) := by
  apply singularHomology_acyclic_of_isIso_nsmul k
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime k hcop
  let inv : AddCommGrpCat.of (ZMod q) ⟶ AddCommGrpCat.of (ZMod q) :=
    AddCommGrpCat.ofHom (AddMonoidHom.mulLeft ((u⁻¹ : (ZMod q)ˣ) : ZMod q))
  have hu : (u : ZMod q) = (k : ZMod q) := ZMod.coe_unitOfCoprime k hcop
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · ext x
    change ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (k • x) = x
    rw [nsmul_eq_mul, ← mul_assoc, ← hu, Units.inv_mul, one_mul]
  · ext x
    change k • (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * x) = x
    rw [nsmul_eq_mul, ← mul_assoc, ← hu, Units.mul_inv, one_mul]

/-! ### Section 3: Augmentation quasi-isomorphisms and degree-0 augmentation comparison -/

private instance isConnected_stdSimplex_zero : (Δ[0] : SSet.{0}).IsConnected := by
  have hsub : Subsingleton (π₀ (Δ[0] : SSet.{0})) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := π₀.mk_surjective b
    congr 1
    exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  have : SSet.IsPreconnected (Δ[0] : SSet.{0}) := hsub
  exact {}

private def isTerminal_toSSet_pUnit : IsTerminal (TopCat.toSSet.obj (TopCat.of PUnit.{1})) :=
  IsTerminal.ofUniqueHom
    (fun _ =>
      { app := fun n => TypeCat.ofHom (fun _ =>
          ULift.up (TopCat.ofHom (ContinuousMap.const (SimplexCategory.toTop.{0}.obj n.unop)
            (PUnit.unit : PUnit.{1}))))
        naturality := fun _ _ _ => by
          ext _
          apply ULift.ext
          apply TopCat.ext
          intro _
          rfl })
    (fun _ _ => by
      ext _ _
      apply ULift.ext
      apply TopCat.ext
      intro _
      rfl)

private theorem quasiIso_singularChainComplexMap_iff_toSSet
    {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{0} C] [CategoryWithHomology C]
    (X : TopCat.{0}) (t : X ⟶ TopCat.of PUnit.{1})
    (f : TopCat.toSSet.obj X ⟶ (Δ[0] : SSet.{0})) (R : C) :
    QuasiIso (((singularChainComplexFunctor C).obj R).map t) ↔
      QuasiIso (SSet.chainComplexMap f R) := by
  change QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map t) R) ↔
    QuasiIso (SSet.chainComplexMap f R)
  let e : TopCat.toSSet.obj (TopCat.of PUnit.{1}) ≅ (Δ[0] : SSet.{0}) :=
    isTerminal_toSSet_pUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  have hcomp : TopCat.toSSet.map t ≫ e.hom = f :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hch : SSet.chainComplexMap (TopCat.toSSet.map t) R ≫ SSet.chainComplexMap e.hom R =
      SSet.chainComplexMap f R := by
    rw [← Functor.map_comp, hcomp]
  have : IsIso (SSet.chainComplexMap e.hom R) :=
    ((SSet.chainComplexFunctor C).obj R).map_isIso e.hom
  have : QuasiIso (SSet.chainComplexMap e.hom R) := inferInstance
  constructor
  · intro _
    rw [← hch]
    exact quasiIso_comp (SSet.chainComplexMap (TopCat.toSSet.map t) R)
      (SSet.chainComplexMap e.hom R)
  · intro hf
    have : QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map t) R ≫
        SSet.chainComplexMap e.hom R) := by
      rwa [hch]
    exact quasiIso_of_comp_right
      (SSet.chainComplexMap (TopCat.toSSet.map t) R)
      (SSet.chainComplexMap e.hom R)

private theorem quasiIso_chainComplexMap_moduleCat_iff_addCommGrp
    {S : Type} [Ring S] (M : ModuleCat.{0} S) {X Y : SSet.{0}} (f : X ⟶ Y) :
    QuasiIso (SSet.chainComplexMap f M) ↔
      QuasiIso (SSet.chainComplexMap f (AddCommGrpCat.of M)) := by
  let F := forget₂ (ModuleCat.{0} S) AddCommGrpCat.{0}
  let e := SSet.chainComplexFunctorObjCompMapIso F M
  have hnat : (F.mapHomologicalComplex (.down ℕ)).map (SSet.chainComplexMap f M) ≫ e.hom.app Y =
      e.hom.app X ≫ SSet.chainComplexMap f (F.obj M) :=
    e.hom.naturality f
  have hsq : QuasiIso ((F.mapHomologicalComplex (.down ℕ)).map (SSet.chainComplexMap f M)) ↔
      QuasiIso (SSet.chainComplexMap f (F.obj M)) := by
    have : IsIso (e.hom.app X) := inferInstance
    have : IsIso (e.hom.app Y) := inferInstance
    have : QuasiIso (e.hom.app X) := inferInstance
    have : QuasiIso (e.hom.app Y) := inferInstance
    constructor
    · intro _
      have : QuasiIso (e.hom.app X ≫ SSet.chainComplexMap f (F.obj M)) := by
        rw [← hnat]
        infer_instance
      exact quasiIso_of_comp_left (e.hom.app X) (SSet.chainComplexMap f (F.obj M))
    · intro _
      have : QuasiIso ((F.mapHomologicalComplex (.down ℕ)).map (SSet.chainComplexMap f M) ≫
          e.hom.app Y) := by
        rw [hnat]
        infer_instance
      exact quasiIso_of_comp_right
        ((F.mapHomologicalComplex (.down ℕ)).map (SSet.chainComplexMap f M))
        (e.hom.app Y)
  change QuasiIso (SSet.chainComplexMap f M) ↔ QuasiIso (SSet.chainComplexMap f (F.obj M))
  rw [← hsq, HomologicalComplex.quasiIso_map_iff_of_preservesHomology]

/-- Degree-0 augmentation comparison on the literal singular nerve of `WielandPowerAttachment.space k`:
the terminal map `f : TopCat.toSSet.obj (space k) ⟶ Δ[0]` induces an isomorphism on `H₀` with
coefficients in any `R : C`, commuting with `SSet.homology₀ε`. -/
theorem isIso_homologyMap_zero_toSSet
    {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{0} C] [CategoryWithHomology C]
    (k : ℕ) (f : TopCat.toSSet.obj (space k) ⟶ (Δ[0] : SSet.{0})) (R : C) :
    IsIso (SSet.homologyMap f R 0) ∧
      SSet.homologyMap f R 0 ≫ (Δ[0] : SSet.{0}).homology₀ε R =
        (TopCat.toSSet.obj (space k)).homology₀ε R := by
  have hcomp := sSet_homologyMap_comp_homology₀ε f R
  have : (TopCat.toSSet.obj (space k)).IsConnected := inferInstance
  have : IsIso (SSet.homologyMap f R 0 ≫ (Δ[0] : SSet.{0}).homology₀ε R) := by
    rw [hcomp]
    infer_instance
  exact ⟨IsIso.of_isIso_comp_right (SSet.homologyMap f R 0) ((Δ[0] : SSet.{0}).homology₀ε R), hcomp⟩

/-- Augmentation quasi-isomorphism on the literal singular nerve `TopCat.toSSet.obj (space k) ⟶ Δ[0]`
for any `R : AddCommGrpCat.{0}` on which multiplication by `k` is an isomorphism. -/
theorem quasiIso_chainComplexMap_toSSet_of_isIso_nsmul
    (k : ℕ) (R : AddCommGrpCat.{0}) (hIso : IsIso (k • 𝟙 R))
    (f : TopCat.toSSet.obj (space k) ⟶ (Δ[0] : SSet.{0})) :
    QuasiIso (SSet.chainComplexMap f R) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  match n with
  | 0 => exact (isIso_homologyMap_zero_toSSet k f R).1
  | m + 1 =>
    have hX : IsZero ((TopCat.toSSet.obj (space k)).homology R (m + 1)) :=
      singularHomology_acyclic_of_isIso_nsmul k R hIso (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    have : (Δ[0] : SSet.{0}).HasDimensionLT 1 := by
      change SSet.HasDimensionLT (Δ[0] : SSet.{0}) (0 + 1)
      infer_instance
    have h0 : IsZero ((Δ[0] : SSet.{0}).homology R (m + 1)) :=
      SSet.isZero_homology_of_hasDimensionLT (X := (Δ[0] : SSet.{0})) (R := R) (m + 1) 1
        (Nat.succ_le_succ (Nat.zero_le m))
    exact ⟨⟨0, hX.eq_of_src _ _, h0.eq_of_src _ _⟩⟩

/-- Augmentation quasi-isomorphism on the literal topological space `space k ⟶ TopCat.of PUnit`
for any `R : AddCommGrpCat.{0}` on which multiplication by `k` is an isomorphism. -/
theorem quasiIso_singularChainComplexMap_of_isIso_nsmul
    (k : ℕ) (R : AddCommGrpCat.{0}) (hIso : IsIso (k • 𝟙 R))
    (t : space k ⟶ TopCat.of PUnit.{1}) :
    QuasiIso (((singularChainComplexFunctor AddCommGrpCat.{0}).obj R).map t) :=
  (quasiIso_singularChainComplexMap_iff_toSSet (space k) t
    (SSet.stdSimplex.isTerminalObj₀.from _) R).2
    (quasiIso_chainComplexMap_toSSet_of_isIso_nsmul k R hIso _)

/-- Module-category augmentation quasi-isomorphism on the literal singular nerve
`TopCat.toSSet.obj (space k) ⟶ Δ[0]` for any ring `S` in which `(k : S)` is a unit and any
`M : ModuleCat.{0} S` (transported along `forget₂ (ModuleCat.{0} S) AddCommGrpCat.{0}`). -/
theorem quasiIso_chainComplexMap_toSSet_module_of_isUnit
    (k : ℕ) {S : Type} [Ring S] (M : ModuleCat.{0} S) (hu : IsUnit (k : S))
    (f : TopCat.toSSet.obj (space k) ⟶ (Δ[0] : SSet.{0})) :
    QuasiIso (SSet.chainComplexMap f M) := by
  rw [quasiIso_chainComplexMap_moduleCat_iff_addCommGrp]
  apply quasiIso_chainComplexMap_toSSet_of_isIso_nsmul k (AddCommGrpCat.of M)
  obtain ⟨u, huk⟩ := hu
  let inv : AddCommGrpCat.of M ⟶ AddCommGrpCat.of M :=
    AddCommGrpCat.ofHom
      (AddMonoidHom.mk' (fun x : M => ((u⁻¹ : Sˣ) : S) • x) (fun x y => smul_add _ x y))
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · ext x
    change ((u⁻¹ : Sˣ) : S) • (k • x) = x
    rw [← Nat.cast_smul_eq_nsmul S, ← mul_smul, ← huk, Units.inv_mul, one_smul]
  · ext x
    change k • (((u⁻¹ : Sˣ) : S) • x) = x
    rw [← Nat.cast_smul_eq_nsmul S, ← mul_smul, ← huk, Units.mul_inv, one_smul]

/-- Localized augmentation quasi-isomorphism on the literal singular nerve
`TopCat.toSSet.obj (space k) ⟶ Δ[0]` with coefficients in the free rank-1 module
`ModuleCat.of (Localization.Away (k : ℤ)) (Localization.Away (k : ℤ))`. -/
theorem quasiIso_chainComplexMap_toSSet_localized
    (k : ℕ) (f : TopCat.toSSet.obj (space k) ⟶ (Δ[0] : SSet.{0})) :
    QuasiIso (SSet.chainComplexMap f
      (ModuleCat.of (Localization.Away (k : ℤ)) (Localization.Away (k : ℤ)))) := by
  rw [quasiIso_chainComplexMap_moduleCat_iff_addCommGrp]
  exact quasiIso_chainComplexMap_toSSet_of_isIso_nsmul k
    (AddCommGrpCat.of (Localization.Away (k : ℤ))) (isIso_nsmul_localizationAway k) f

/-- Localized augmentation quasi-isomorphism on the literal topological space
`space k ⟶ TopCat.of PUnit.{1}` with coefficients in
`ModuleCat.of (Localization.Away (k : ℤ)) (Localization.Away (k : ℤ))`. -/
theorem quasiIso_singularChainComplexMap_localized
    (k : ℕ) (t : space k ⟶ TopCat.of PUnit.{1}) :
    QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} (Localization.Away (k : ℤ)))).obj
      (ModuleCat.of (Localization.Away (k : ℤ)) (Localization.Away (k : ℤ)))).map t) :=
  (quasiIso_singularChainComplexMap_iff_toSSet (space k) t
    (SSet.stdSimplex.isTerminalObj₀.from _)
    (ModuleCat.of (Localization.Away (k : ℤ)) (Localization.Away (k : ℤ)))).2
    (quasiIso_chainComplexMap_toSSet_localized k _)

end WielandPowerAttachment

end

end HigherToposTheory
