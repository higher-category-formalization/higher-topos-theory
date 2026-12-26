module

public import HigherToposTheory.Chapter5.WallCoverRelativeHomology

import all HigherToposTheory.Chapter5.SimplicialCoveringHomology
import all HigherToposTheory.Chapter5.WallCoverCellBasis
import all HigherToposTheory.Chapter5.WallCoverRelativeHomology
import all HigherToposTheory.Chapter5.SingularDiskAttachment
import all HigherToposTheory.Chapter5.SimplicialDiskGenerators
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The relative cover homology of the realized Wall attachment

The comparison with the singular pair of the realized pushout carries the
relative basis to the singular chains of the actual characteristic disks.
-/

public section

open CategoryTheory Limits HomologicalComplex Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeDiskAttachment

noncomputable section

variable {G : Type u} [Group G]

private def mapCover {S T : Over (BG G)} (r : S ⟶ T) :
    simplicialCover S.hom ⟶ simplicialCover T.hom :=
  (simplicialCover.overFunctor G).map r

private abbrev normalizedCoverMap {S T : Over (BG G)} (r : S ⟶ T) :
    coverNormalizedChainComplex S.hom ⟶ coverNormalizedChainComplex T.hom :=
  liftChainMap
    (SSet.normalizedChainComplexMap (mapCover r) coeffInt.{u})
    (fun g ↦ by
      let F := SSet.normalizedChainComplexFunctorObj coeffInt.{u}
      change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
      have h : simplicialCover.mulLeft S.hom g ≫ mapCover r =
          mapCover r ≫ simplicialCover.mulLeft T.hom g := by
        ext k x
        rfl
      rw [← F.map_comp, ← F.map_comp, h])

private theorem normalizedCoverMap_comp {S T U : Over (BG G)} (r : S ⟶ T) (s : T ⟶ U) :
    normalizedCoverMap (r ≫ s) = normalizedCoverMap r ≫ normalizedCoverMap s := by
  let F := simplicialCover.overFunctor G ⋙ SSet.normalizedChainComplexFunctorObj coeffInt.{u}
  ext k x
  exact congrArg (fun m : F.obj S ⟶ F.obj U ↦ m.f k x) (F.map_comp r s)

private theorem normalizedCoverMap_homMk {S T : SSet.{u}} (r : S ⟶ T) (α : T ⟶ BG G) :
    normalizedCoverMap (Over.homMk (U := Over.mk (r ≫ α)) (V := Over.mk α) r rfl) =
      coverNormalizedChainComplexMap r α := by
  ext k x
  rfl

private theorem quasiIso_normalizedCoverMap {S T : Over (BG G)} (r : S ⟶ T)
    [hT : T.left.KanComplex] (hr : simplicialGeometricWeakEquivalences r.left) :
    QuasiIso (normalizedCoverMap r) := by
  obtain ⟨S, ⟨⟨⟩⟩, s⟩ := S
  obtain ⟨T, ⟨⟨⟩⟩, t⟩ := T
  change T.KanComplex at hT
  obtain ⟨r, ⟨_⟩, h⟩ := r
  change S ⟶ T at r
  have hs : r ≫ t = s := by simpa using h
  subst s
  have : QuasiIso (coverChainComplexMap r t) :=
    quasiIso_coverChainComplexMap_of_geometric hr t
  have h' : coverNormalizedChainComplexMap r t =
      coverFromNormalized (r ≫ t) ≫ coverChainComplexMap r t ≫ coverToNormalized t := by
    ext k x
    rfl
  change QuasiIso (normalizedCoverMap (Over.homMk (U := Over.mk (r ≫ t)) (V := Over.mk t) r rfl))
  rw [normalizedCoverMap_homMk, h']
  infer_instance

private theorem mono_normalizedCoverIn (P : SSetPair.{u}) (α : P.right ⟶ BG G) :
    Mono (coverNormalizedChainComplexMap P.hom α) := by
  refine mono_of_mono_f _ fun k ↦ ?_
  have : Mono ((ModuleCat.free (MonoidAlgebra ℤ G)).map (TypeCat.ofHom (P.nonDegenerateIn k))) :=
    (ModuleCat.mono_iff_injective _).2 (Finsupp.mapDomain_injective (P.nonDegenerateIn_injective k))
  exact mono_of_mono_fac (degreeIso_naturality P α k)

private def normalizedCoverShortComplex (P : SSetPair.{u}) (α : P.right ⟶ BG G) :
    ShortComplex (ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ) :=
  ShortComplex.mk (coverNormalizedChainComplexMap P.hom α) (coverNormalizedRelativeπ P α)
    (cokernel.condition _)

private theorem normalizedCoverShortExact (P : SSetPair.{u}) (α : P.right ⟶ BG G) :
    (normalizedCoverShortComplex P α).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := mono_normalizedCoverIn P α
  epi_g := inferInstanceAs (Epi (coverNormalizedRelativeπ P α))

private theorem normalizedCoverMap_square {P Q : SSetPair.{u}} (g : P ⟶ Q) (β : Q.right ⟶ BG G) :
    coverNormalizedChainComplexMap P.hom (g.right ≫ β) ≫ coverNormalizedChainComplexMap g.right β =
      normalizedCoverMap
        (Over.homMk (U := Over.mk (P.hom ≫ g.right ≫ β))
          (V := Over.mk (Q.hom ≫ β)) g.left (by
            change g.left ≫ Q.hom ≫ β = P.hom ≫ g.right ≫ β
            rw [← Category.assoc, MorphismProperty.Arrow.w, Category.assoc])) ≫
          coverNormalizedChainComplexMap Q.hom β := by
  rw [← normalizedCoverMap_homMk P.hom, ← normalizedCoverMap_homMk g.right,
    ← normalizedCoverMap_homMk Q.hom,
    ← normalizedCoverMap_comp, ← normalizedCoverMap_comp]
  congr 1
  apply Over.OverMorphism.ext
  exact (MorphismProperty.Arrow.w g).symm

private def normalizedCoverRelativeMap {P Q : SSetPair.{u}} (g : P ⟶ Q) (β : Q.right ⟶ BG G) :
    coverNormalizedRelative P (g.right ≫ β) ⟶ coverNormalizedRelative Q β :=
  cokernel.map _ _ _ _ (normalizedCoverMap_square g β)

private theorem quasiIso_normalizedCoverRelativeMap {P Q : SSetPair.{u}} (g : P ⟶ Q)
    (β : Q.right ⟶ BG G) [hQl : Q.left.KanComplex] [hQr : Q.right.KanComplex]
    (hl : simplicialGeometricWeakEquivalences g.left) (hr : simplicialGeometricWeakEquivalences g.right) :
    QuasiIso (normalizedCoverRelativeMap g β) := by
  let m : normalizedCoverShortComplex P (g.right ≫ β) ⟶ normalizedCoverShortComplex Q β :=
    { τ₁ := _
      τ₂ := coverNormalizedChainComplexMap g.right β
      τ₃ := normalizedCoverRelativeMap g β
      comm₁₂ := (normalizedCoverMap_square g β).symm
      comm₂₃ := (cokernel.π_desc _ _ _).symm }
  have : (Over.mk (Q.hom ≫ β)).left.KanComplex := hQl
  have : (Over.mk β).left.KanComplex := hQr
  have h₁ : QuasiIso m.τ₁ := quasiIso_normalizedCoverMap _ hl
  have h₂ : QuasiIso m.τ₂ := by
    change QuasiIso (coverNormalizedChainComplexMap g.right β)
    rw [← normalizedCoverMap_homMk]
    exact quasiIso_normalizedCoverMap _ hr
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ m
    (normalizedCoverShortExact P _) (normalizedCoverShortExact Q β) h₁ h₂

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {J : Type u} {n : ℕ}
  (disks : J → RealizedRelativeDisk (Arrow.mk f) n)

private abbrev realizedPair := singularSubsetPair (Set.range (oldIn disks))

/-- The classifying map of the actual pushout induced by its map into the original target. -/
def realizedClassifyingMap (β : TopCat.toSSet.obj Y ⟶ BG G) :
    (singularSubsetPair (Set.range (oldIn disks))).right ⟶ BG G :=
  TopCat.toSSet.map (extend disks) ≫ β

/-- The relative group-ring chains of the cover of the actual realized pushout and its old stage. -/
abbrev realizedCoverRelative (β : TopCat.toSSet.obj Y ⟶ BG G) :
    ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ :=
  coverNormalizedRelative (singularSubsetPair (Set.range (oldIn disks)))
    (realizedClassifyingMap disks β)

/-- Project a chain in the actual cover modulo the old stage. -/
abbrev realizedCoverRelativeπ (β : TopCat.toSSet.obj Y ⟶ BG G) :
    coverNormalizedChainComplex (realizedClassifyingMap disks β) ⟶
      realizedCoverRelative disks β :=
  cokernel.π (coverNormalizedChainComplexMap
    (singularSubsetPair (Set.range (oldIn disks))).hom (realizedClassifyingMap disks β))

private abbrev simplicialRelative (β : TopCat.toSSet.obj Y ⟶ BG G) :=
  coverNormalizedRelative (simplicialAttachmentPair disks) (classifyingMapOfTarget disks β)

private def comparisonMap (β : TopCat.toSSet.obj Y ⟶ BG G) :
    simplicialRelative disks β ⟶ realizedCoverRelative disks β :=
  normalizedCoverRelativeMap (singularComparison disks) (realizedClassifyingMap disks β)

private theorem quasiIso_comparisonMap (β : TopCat.toSSet.obj Y ⟶ BG G)
    (hX : FiniteCellAssembly.Model X) : QuasiIso (comparisonMap disks β) := by
  have : (realizedPair disks).left.KanComplex := singularSet_kanComplex _
  have : (realizedPair disks).right.KanComplex := singularSet_kanComplex _
  unfold comparisonMap
  refine quasiIso_normalizedCoverRelativeMap _ _ ?_ ?_
  · change simplicialGeometricWeakEquivalences (TopCat.toSSet.map (oldInRangeIso disks).hom)
    exact MorphismProperty.of_isIso _ _
  · obtain ⟨e, he⟩ := (AttachmentHomotopy.he_iff_nonempty_homotopyEquiv _).1
      (realizeComparison_he disks hX)
    change simplicialGeometricWeakEquivalences (sSetTopAdj.homEquiv _ _ (realizeComparison disks))
    have heq : TopCat.ofHom e.toFun = realizeComparison disks := by
      apply ConcreteCategory.hom_ext
      exact DFunLike.congr_fun he
    rw [← heq]
    exact FiniteCWSimplicialModels.simplicialGeometricWeakEquivalences_of_homotopyEquiv e

private def simplicialCellCycle (β : TopCat.toSSet.obj Y ⟶ BG G) (j : J) :
    (simplicialRelative disks β).cycles n :=
  ((simplicialRelative disks β).iCyclesIso n _ rfl
    (liftedAttachment_d disks (classifyingMapOfTarget disks β) _ _)).inv
      (coverNormalizedRelativeGenerator (simplicialAttachmentPair disks)
        (classifyingMapOfTarget disks β) (cellNewSimplex disks j))

/-- The relative cycle of the characteristic disk in the cover of the actual pushout. -/
def realizedCoverCellCycle (β : TopCat.toSSet.obj Y ⟶ BG G) (j : J) :
    (realizedCoverRelative disks β).cycles n :=
  cyclesMap (comparisonMap disks β) n (simplicialCellCycle disks β j)

/-- As a chain, the cycle is the characteristic simplex with deck label one,
taken modulo the old cover. -/
theorem realizedCoverCellCycle_iCycles (β : TopCat.toSSet.obj Y ⟶ BG G) (j : J) :
    (realizedCoverRelative disks β).iCycles n (realizedCoverCellCycle disks β j) =
      (realizedCoverRelativeπ disks β).f n
        (coverNormalizedSimplex (realizedClassifyingMap disks β)
          ((characteristicSingularPairMap disks j).right.app (op ⦋n⦌) (topSimplex n), 1) 1) := by
  rw [realizedCoverCellCycle, ← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply,
    simplicialCellCycle, ← ModuleCat.comp_apply _ ((simplicialRelative disks β).iCycles n),
    iCyclesIso_inv_hom_id, ModuleCat.id_apply, coverNormalizedRelativeGenerator]
  rw [← ModuleCat.comp_apply]
  change ((coverNormalizedRelativeπ (simplicialAttachmentPair disks)
    (classifyingMapOfTarget disks β) ≫ comparisonMap disks β).f n) _ = _
  rw [show coverNormalizedRelativeπ (simplicialAttachmentPair disks)
    (classifyingMapOfTarget disks β) ≫ comparisonMap disks β = _ from cokernel.π_desc _ _ _,
    HomologicalComplex.comp_f]
  let γ := realizedClassifyingMap disks β
  change ((coverNormalizedChainComplexMap (singularComparison disks).right γ).f n ≫
      (realizedCoverRelativeπ disks β).f n)
    (coverNormalizedSimplex ((singularComparison disks).right ≫ γ)
      ((cellNewSimplex disks j).val.val, 1) 1) = _
  rw [ModuleCat.comp_apply, coverNormalizedChainComplexMap_simplex]
  have h := liftedCell_singularComparison disks (realizedClassifyingMap disks β) j 1
  rw [liftedCellNewSimplexEquiv_val] at h
  exact congrArg (fun x ↦ (realizedCoverRelativeπ disks β).f n
    (coverNormalizedSimplex (realizedClassifyingMap disks β) x 1)) h

/-- The homology classes of the chosen characteristic disks form a group-ring basis in
the cover of the actual realized pushout. -/
theorem exists_basis_realizedCoverRelativeHomology (β : TopCat.toSSet.obj Y ⟶ BG G)
    (hX : FiniteCellAssembly.Model X) :
    ∃ basis : Module.Basis J (MonoidAlgebra ℤ G) ((realizedCoverRelative disks β).homology n),
      ∀ j, basis j = (realizedCoverRelative disks β).homologyπ n (realizedCoverCellCycle disks β j) := by
  have := quasiIso_comparisonMap disks β hX
  have : IsIso (homologyMap (comparisonMap disks β) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
  let e : (simplicialRelative disks β).homology n ≅ (realizedCoverRelative disks β).homology n :=
    asIso (homologyMap (comparisonMap disks β) n)
  obtain ⟨basis, hb⟩ := exists_basis_liftedAttachmentHomology disks (classifyingMapOfTarget disks β)
  refine ⟨basis.map e.toLinearEquiv, fun j ↦ ?_⟩
  rw [Module.Basis.map_apply, hb j]
  have h : liftedAttachmentCellClass disks (classifyingMapOfTarget disks β) j =
      (simplicialRelative disks β).homologyπ n (simplicialCellCycle disks β j) := rfl
  rw [h]
  change homologyMap (comparisonMap disks β) n
      ((simplicialRelative disks β).homologyπ n (simplicialCellCycle disks β j)) =
      (realizedCoverRelative disks β).homologyπ n
        (cyclesMap (comparisonMap disks β) n (simplicialCellCycle disks β j))
  exact congrArg (fun φ : (simplicialRelative disks β).cycles n ⟶ _ ↦
    φ (simplicialCellCycle disks β j)) (homologyπ_naturality (comparisonMap disks β) n)

/-- The relative homology of the actual covered pushout vanishes in every other degree. -/
theorem isZero_realizedCoverRelativeHomology (β : TopCat.toSSet.obj Y ⟶ BG G)
    (hX : FiniteCellAssembly.Model X) (k : ℕ) (hk : k ≠ n) :
    IsZero ((realizedCoverRelative disks β).homology k) := by
  have := quasiIso_comparisonMap disks β hX
  have : IsIso (homologyMap (comparisonMap disks β) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
  exact (isZero_liftedAttachmentHomology disks (classifyingMapOfTarget disks β) k hk).of_iso
    (asIso (homologyMap (comparisonMap disks β) k)).symm

end

end HigherToposTheory.RelativeDiskAttachment
