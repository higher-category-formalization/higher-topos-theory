module

import HigherToposTheory.Chapter6.TruncatedArrowSubcategories
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import HigherToposTheory.Chapter7.ConnectiveSliceTruncatedDescent
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects

import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter2.NerveTriangleLifts
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.ArrowsOverEdge
import HigherToposTheory.Chapter7.BandedGerbeCompatibility
import HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherToposTheory.Foundations.NaturalMonoidStructures
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import all HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import all HigherToposTheory.Chapter7.GerbeCohomologyClassification
import all LeanFormalizations.Quasicategories.CylinderMappingComponents

public import HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor

import all HigherToposTheory.Chapter7.RelativeBandFunctor.DiscretePullbackHoms

/-!
# Relative gerbe band descent

In degrees at least two, discrete descent takes the relative homotopy group of a gerbe to
an abelian group object on its base. This is the object assignment in
[HTT Notation 7.2.2.22 and Remark 7.2.2.23](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=749).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.ConnectiveSliceTruncatedDescent
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge
    boundaryLastVertex componentSubcomplex componentSubcomplexMap componentSubcomplexMap_ι
    componentSubcomplex_kanComplex cylinderMappingFiberComponentsEquiv_mk
    cylinderMappingFiberHomEquiv cylinderMappingFiberVertexEquiv
    cylinderToPrefixPointJoin_zero_comp_std exists_edge_of_homotopyCategory_hom
    factors_componentSubcomplex_iff hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    leftMappingSpace leftMappingSpaceHomEquiv leftMappingSpaceHomEquiv_naturality
    leftMappingSpaceMap leftMappingSpaceMap_comp leftMappingSpaceMap_homEquiv
    leftMappingSpaceMap_id leftMappingSpaceToCylinderFiber
    leftMappingSpaceToCylinderFiber_computation leftMappingSpace_kanComplex
    mem_componentSubcomplex_iff mem_componentSubcomplex_obj_zero rightFibrations)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

/-- Any natural transformation between finite-product-preserving (Cartesian monoidal) functors
evaluates on every monoid object to a monoid homomorphism. -/
private theorem isMonHom_natTrans_app {C D : Type*} [Category* C] [Category* D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (η : F ⟶ G) (M : C) [MonObj M] :
    letI := F.monObjObj M
    letI := G.monObjObj M
    IsMonHom (η.app M) := by
  let _ := F.monObjObj M
  let _ := G.monObjObj M
  have hε : Functor.LaxMonoidal.ε F ≫ η.app (𝟙_ C) = Functor.LaxMonoidal.ε G := by
    have hIso : IsIso (toUnit (G.obj (𝟙_ C))) := by
      have h : toUnit (G.obj (𝟙_ C)) = Functor.OplaxMonoidal.η G := toUnit_unique _ _
      rw [h]
      infer_instance
    apply (cancel_mono (toUnit (G.obj (𝟙_ C)))).1
    exact toUnit_unique _ _
  have hμ : Functor.LaxMonoidal.μ F M M ≫ η.app (M ⊗ M) =
      (η.app M ⊗ₘ η.app M) ≫ Functor.LaxMonoidal.μ G M M := by
    have hIso : IsIso (Functor.OplaxMonoidal.δ G M M) := inferInstance
    apply (cancel_mono (Functor.OplaxMonoidal.δ G M M)).1
    have hδ : Functor.OplaxMonoidal.δ G M M = lift (G.map (fst M M)) (G.map (snd M M)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst]
        exact (Functor.OplaxMonoidal.δ_fst G M M)
      · rw [lift_snd]
        exact (Functor.OplaxMonoidal.δ_snd G M M)
    rw [Category.assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [hδ, Category.assoc, Category.assoc, lift_fst, ← η.naturality (fst M M),
        ← Category.assoc, Functor.Monoidal.μ_fst, tensorHom_fst]
    · rw [hδ, Category.assoc, Category.assoc, lift_snd, ← η.naturality (snd M M),
        ← Category.assoc, Functor.Monoidal.μ_snd, tensorHom_snd]
  refine ⟨?_, ?_⟩
  · change (Functor.LaxMonoidal.ε F ≫ F.map MonObj.one) ≫ η.app M =
      Functor.LaxMonoidal.ε G ≫ G.map MonObj.one
    rw [Category.assoc, η.naturality, ← Category.assoc, hε]
  · change (Functor.LaxMonoidal.μ F M M ≫ F.map MonObj.mul) ≫ η.app M =
      (η.app M ⊗ₘ η.app M) ≫ Functor.LaxMonoidal.μ G M M ≫ G.map MonObj.mul
    rw [Category.assoc, η.naturality, ← Category.assoc, hμ, Category.assoc]

open scoped MonObj

/-! ## The descended band and its truncation map -/

/-- Underlying slice vertex `f_slice : (X_{/S}) _⦋0⦌` of an unbanded `n`-gerbe `f_u`. -/
@[expose] def unbandedGerbeSliceVertex {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ}
    (f_u : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌) :
    (sliceAt X ((unbandedGerbesTarget X n).app (op ⦋0⦌) f_u)) _⦋0⦌ :=
  overcategoryVertex (arrowVertexEdge ((unbandedGerbesIncl X n).app (op ⦋0⦌) f_u))

/-- An unbanded `n`-gerbe `f_u` over `S` is an `n`-gerbe in the slice `∞`-topos `X_{/S}`. -/
theorem isGerbe_unbandedGerbeSliceVertex {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ}
    (f_u : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌) :
    IsGerbe n (unbandedGerbeSliceVertex f_u) := by
  have hmem : (unbandedGerbesIncl X n).app (op ⦋0⦌) f_u ∈
      (arrowClassFullSubcategory (relativeNGerbeArrows X n)).obj (op ⦋0⦌) :=
    f_u.val.property
  unfold arrowClassFullSubcategory at hmem
  rw [mem_fullSubcategory_obj_zero] at hmem
  let e₀ := arrowVertexEdge ((unbandedGerbesIncl X n).app (op ⦋0⦌) f_u)
  have hrel : IsRelativeNGerbe n (SSet.yonedaEquiv.symm e₀.edge) := by
    have heq : SSet.yonedaEquiv.symm e₀.edge =
        arrowVertexEquiv X ((unbandedGerbesIncl X n).app (op ⦋0⦌) f_u) := by
      rw [arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
    rw [heq]
    exact hmem
  have hedge : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e₀.edge))).edge = e₀.edge :=
    Equiv.apply_symm_apply _ _
  have hKey {a₁ b₁ a₂ b₂ : X _⦋0⦌} (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂) (h : e₁.edge = e₂.edge)
      (hconn : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) e₁)
      (htr : IsTruncatedMorphism (n : ℤ) e₁) :
      IsGerbe n (overcategoryVertex e₂) := by
    have ha : a₁ = a₂ := e₁.src_eq.symm.trans ((congrArg _ h).trans e₂.src_eq)
    have hb : b₁ = b₂ := e₁.tgt_eq.symm.trans ((congrArg _ h).trans e₂.tgt_eq)
    subst ha hb
    rw [← Edge.ext h]
    exact (LowDegreeNonabelianCohomologyDim.isGerbe_overcategoryVertex_iff hX e₁ n).2 ⟨htr, hconn⟩
  exact hKey _ e₀ hedge hrel.1 hrel.2

/-- Auxiliary bundle of descent data for an unbanded `(m + 2)`-gerbe `f_u` over `S`:
- right adjoint `r_f : X_{/S} ⟶ (X_{/S})_{/f_slice}` to slice projection `π_f`,
- ordinary homotopy adjunction `adj_f : mapHomotopyCategory π_f ⊣ mapHomotopyCategory r_f`,
- equivalence `R_f : Disc(X_{/S}) ⥤ Disc((X_{/S})_{/f_slice})` (HTT Lemma 7.2.1.13),
- sphere homotopy group data `piData_f` for `π_{m+2}(f_slice)`,
- descended abelian group object `band : RelativeBand hX` over `S` with comparison isomorphism
  `δ_f : R_f(A_f) ≅ Π_f`. -/
structure GerbeBandDescentData {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) where
  r : sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u) ⟶
    sliceAt (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))
      (unbandedGerbeSliceVertex f_u)
  hrAdj : IsQuasicategoryLeftAdjoint
    (simplicialOvercategoryProjection
      (SSet.const (unbandedGerbeSliceVertex f_u) :
        (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))) r
  adj : SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection
        (SSet.const (unbandedGerbeSliceVertex f_u) :
          (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))) ⊣
    SSet.mapHomotopyCategory r
  hR_equiv :
    letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (SSet.mapHomotopyCategory (truncatedObjectsMap r 0
      (isTruncatedObject_sliceRightAdjoint r hrAdj 0))).IsEquivalence
  q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
    sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)
  hq : simplicialJoinInr _ _ ≫ q = SSet.const (unbandedGerbeSliceVertex f_u)
  hlim : IsLimitDiagram q
  t : (sliceAt (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))
    (unbandedGerbeSliceVertex f_u)) _⦋0⦌
  τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (m + 2))) t
  hτ :
    letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge)
  grpObj :
    letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI := sliceHomotopyCart
      (isInfinityTopos_simplicialOvercategory hX ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))
      (unbandedGerbeSliceVertex f_u)
    GrpObj (HomotopyCategory.mk t)
  isMonHom_τ :
    letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI := sliceHomotopyCart
      (isInfinityTopos_simplicialOvercategory hX ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))
      (unbandedGerbeSliceVertex f_u)
    letI := sphereEvaluationGrpObj hq hlim
    letI := grpObj
    IsMonHom (homMk τ)
  group :
    letI := discSliceCart hX ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)
    letI := discSliceBraided hX ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)
    CommGrp (discreteObjectsCategory
      (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)))
  δ :
    letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk
      (RelativeBand.mk ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u) group).sliceVertex) ≅
      HomotopyCategory.mk t
  hδ_mon :
    letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI hXS := isInfinityTopos_simplicialOvercategory hX
      ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)
    letI := sliceHomotopyCart hX ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)
    letI := sliceHomotopyCart hXS (unbandedGerbeSliceVertex f_u)
    letI : PreservesLimits (SSet.mapHomotopyCategory r) := adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory r) := inferInstance
    letI : (SSet.mapHomotopyCategory r).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI := (RelativeBand.mk ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u) group).sliceGrpObj
    letI := (SSet.mapHomotopyCategory r).monObjObj
      (HomotopyCategory.mk
        (RelativeBand.mk ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u) group).sliceVertex)
    letI := grpObj
    IsMonHom δ.hom

/-- The relative band `(S, A_f)` packaged by `GerbeBandDescentData`. -/
abbrev GerbeBandDescentData.band {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    (D : GerbeBandDescentData hX m f_u) : RelativeBand hX :=
  ⟨(unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u, D.group⟩

/-- The `SphereHomotopyGroupData` packaged by `GerbeBandDescentData`. -/
def GerbeBandDescentData.piData {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    (D : GerbeBandDescentData hX m f_u) :
    letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    SphereHomotopyGroupData
      (isInfinityTopos_simplicialOvercategory hX ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))
      (m + 1) (unbandedGerbeSliceVertex f_u) :=
  letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  ⟨D.q, D.hq, D.hlim, D.t, D.τ, D.hτ,
    sliceHomotopyCart
      (isInfinityTopos_simplicialOvercategory hX ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))
      (unbandedGerbeSliceVertex f_u),
    D.grpObj, D.isMonHom_τ⟩

set_option maxHeartbeats 600000 in
/-- Every unbanded `(m + 2)`-gerbe `f_u` unconditionally admits `GerbeBandDescentData`. -/
private theorem nonempty_gerbeBandDescentData {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (GerbeBandDescentData hX m f_u) := by
  let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u
  let XS := sliceAt X S
  let : XS.Quasicategory := quasicategory_simplicialOvercategory _
  let hXS : IsInfinityTopos.{u, u + 1} XS := isInfinityTopos_simplicialOvercategory hX S
  let f_s : XS _⦋0⦌ := unbandedGerbeSliceVertex f_u
  let XSf := sliceAt XS f_s
  let : XSf.Quasicategory := quasicategory_simplicialOvercategory _
  let hXSf : IsInfinityTopos.{u, u + 1} XSf := isInfinityTopos_simplicialOvercategory hXS f_s
  -- Step 1: `f_s` is `2`-connective in `X_{/S}`.
  have hgerbe : IsGerbe (m + 2) f_s := isGerbe_unbandedGerbeSliceVertex hX f_u
  have h2conn : IsNConnectiveObject (connectivityDegreeOfInt ((1 : ℤ) + 1)) f_s := by
    refine hgerbe.isNConnectiveObject.mono ?_
    change (((2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) ≤
      (((m + 2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
    exact WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (Nat.le_add_left 2 m))
  -- Step 2: Right adjoint `r : X_{/S} ⟶ (X_{/S})_{/f_s}` and equivalence `R : Disc(X_{/S}) ≃ Disc((X_{/S})_{/f_s})`.
  obtain ⟨r, hrAdj, -⟩ := exists_rightAdjoint_simplicialOvercategoryProjection
    hXS.connectivityAmbient.isCartesianFibration hXS.connectivityAmbient.exists_isFinal f_s
  obtain ⟨adj⟩ := hrAdj.nonempty_adjunction
  have hR_cat : categoricalEquivalences
      (truncatedObjectsMap r 0 (isTruncatedObject_sliceRightAdjoint r hrAdj 0)) :=
    categoricalEquivalences_truncatedObjectsMap_sliceRightAdjoint hXS (m := 1) (k := 0)
      (by omega) (by omega) (by omega) h2conn r hrAdj
  let R := SSet.mapHomotopyCategory
    (truncatedObjectsMap r 0 (isTruncatedObject_sliceRightAdjoint r hrAdj 0))
  have hR_equiv : R.IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hR_cat).isEquivalence_mapHomotopyCategory
  -- Step 3: `SphereHomotopyGroupData` for `π_{m+2}(f_s)` with `sliceHomotopyCart hXS f_s`.
  let := sliceHomotopyCart hXS f_s
  let : BraidedCategory XSf.HomotopyCategory := BraidedCategory.ofCartesianMonoidalCategory
  obtain ⟨t, b, hb⟩ := hXS.exists_isSphereHomotopyGroup f_s (m + 2) (boundaryLastVertex (m + 2))
  have : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}).Finite := inferInstance
  obtain ⟨q, hq, hlim⟩ := hXS.connectivityAmbient.exists_isLimitDiagram
    (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) (SSet.const f_s)
  obtain ⟨G, τ, hτ, hG, -⟩ := hb.exists_grpObj hXS hq hlim
  have ht_trunc : IsTruncatedObject 0 t :=
    ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).1
  -- Step 4: Commutative group object structure on `t` in `Disc((X_{/S})_{/f_s})`.
  let := discSliceCart hXS f_s
  let := discSliceBraided hXS f_s
  let := discSliceCart hX S
  let := discSliceBraided hX S
  let tDisc : (truncatedObjects 0 XSf : SSet.{u + 1}) _⦋0⦌ :=
    ⟨t, (mem_fullSubcategory_obj_zero _ _).2 ht_trunc⟩
  let : GrpObj (HomotopyCategory.mk tDisc.val) := G
  have hComm_ho : IsCommMonObj (HomotopyCategory.mk tDisc.val) :=
    hXS.isCommMonObj_sphereHomotopyGroup hq hlim hτ hG
  obtain ⟨Gdisc, hGdisc, -⟩ := existsUnique_grpObj_discreteObjectsCategory tDisc
  let : GrpObj (HomotopyCategory.mk tDisc : discreteObjectsCategory XSf) := Gdisc
  have hComm_disc : IsCommMonObj (HomotopyCategory.mk tDisc : discreteObjectsCategory XSf) :=
    isCommMonObj_discreteObjectsCategory tDisc hGdisc
  let piDisc : CommGrp (discreteObjectsCategory XSf) :=
    ⟨HomotopyCategory.mk tDisc⟩
  -- Step 5: Descend `piDisc` along `R.inv` to `A_disc : CommGrp (Disc(X_{/S}))`.
  let : R.IsEquivalence := hR_equiv
  let : R.inv.IsEquivalence := inferInstance
  let : PreservesFiniteProducts R := inferInstance
  let : PreservesFiniteProducts R.inv := inferInstance
  let : R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : R.inv.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : R.Braided := Functor.Braided.ofChosenFiniteProducts _
  let : R.inv.Braided := Functor.Braided.ofChosenFiniteProducts _
  let A_disc : CommGrp (discreteObjectsCategory XS) := R.inv.mapCommGrp.obj piDisc
  let band : RelativeBand hX := ⟨S, A_disc⟩
  -- Step 6: Build `δ : r(A_disc) ≅ t` in `h(XSf)` and verify `IsMonHom δ.hom`.
  let := sliceHomotopyCart hX S
  let : PreservesLimits (SSet.mapHomotopyCategory r) := adj.rightAdjoint_preservesLimits
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory r) := inferInstance
  let : (SSet.mapHomotopyCategory r).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : PreservesFiniteProducts (discreteObjectsInclusion XS) :=
    preservesFiniteProducts_discreteObjectsInclusion hXS.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion XS).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : PreservesFiniteProducts (discreteObjectsInclusion XSf) :=
    preservesFiniteProducts_discreteObjectsInclusion hXSf.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion XSf).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  have hCommR : truncatedObjectsMap r 0 (isTruncatedObject_sliceRightAdjoint r hrAdj 0) ≫
      (truncatedObjects 0 XSf).ι = (truncatedObjects 0 XS).ι ≫ r :=
    truncatedObjectsMap_ι r 0 (isTruncatedObject_sliceRightAdjoint r hrAdj 0)
  have hObjA : (discreteObjectsInclusion XS).obj A_disc.X = HomotopyCategory.mk band.sliceVertex := by
    rw [← HomotopyCategory.objEquiv.symm_apply_apply A_disc.X]
    rfl
  have hObjRA : (discreteObjectsInclusion XSf).obj (R.obj A_disc.X) =
      (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk band.sliceVertex) := by
    change HomotopyCategory.mk (((truncatedObjectsMap r 0 _ ≫ (truncatedObjects 0 XSf).ι)).app (op ⦋0⦌)
      (HomotopyCategory.objEquiv A_disc.X)) = _
    rw [hCommR]
    rfl
  let εDisc : R.obj A_disc.X ≅ piDisc.X := R.asEquivalence.counitIso.app piDisc.X
  let δ : (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk band.sliceVertex) ≅
      HomotopyCategory.mk t :=
    eqToIso hObjRA.symm ≪≫ (discreteObjectsInclusion XSf).mapIso εDisc
  have hεDisc_mon :
      @IsMonHom _ _ _ (R.obj A_disc.X) piDisc.X (R.monObjObj A_disc.X) _ εDisc.hom := by
    let : (R.asEquivalence.inverse ⋙ R.asEquivalence.functor).Monoidal :=
      inferInstanceAs (R.inv ⋙ R).Monoidal
    let m1 := (R.asEquivalence.inverse ⋙ R.asEquivalence.functor).monObjObj piDisc.X
    let m2 := R.monObjObj A_disc.X
    let mId := (𝟭 (discreteObjectsCategory XSf)).monObjObj piDisc.X
    have h1 : @IsMonHom _ _ _ ((R.asEquivalence.inverse ⋙ R.asEquivalence.functor).obj piDisc.X)
        ((𝟭 (discreteObjectsCategory XSf)).obj piDisc.X) m1 mId
        (R.asEquivalence.counitIso.hom.app piDisc.X) :=
      isMonHom_natTrans_app R.asEquivalence.counitIso.hom piDisc.X
    have hId1 : @IsMonHom _ _ _ (R.obj A_disc.X)
        ((R.asEquivalence.inverse ⋙ R.asEquivalence.functor).obj piDisc.X) m2 m1 (𝟙 _) :=
      ((Functor.mapMonCompIso (F := R.inv) (G := R)).inv.app (Mon.mk piDisc.X)).isMonHom_hom
    have hId2 : @IsMonHom _ _ _ ((𝟭 (discreteObjectsCategory XSf)).obj piDisc.X)
        piDisc.X mId _ (𝟙 piDisc.X) :=
      ((Functor.mapMonIdIso (C := discreteObjectsCategory XSf)).hom.app (Mon.mk piDisc.X)).isMonHom_hom
    have hcomp := @isMonHom_comp' _ _ _ _ _ _ m2 m1 _ (𝟙 _) _ hId1
      (@isMonHom_comp' _ _ _ _ _ _ m1 mId _ _ (𝟙 piDisc.X) h1 hId2)
    have hEq : (𝟙 (R.obj A_disc.X) ≫ R.asEquivalence.counitIso.hom.app piDisc.X ≫ 𝟙 piDisc.X) =
        εDisc.hom := by
      exact (Category.id_comp _).trans (Category.comp_id (R.asEquivalence.counitIso.hom.app piDisc.X))
    exact hEq ▸ hcomp
  let mInclT : MonObj ((discreteObjectsInclusion XSf).obj piDisc.X) :=
    (discreteObjectsInclusion XSf).monObjObj piDisc.X
  have hInclT_mon :
      @IsMonHom _ _ _ ((discreteObjectsInclusion XSf).obj piDisc.X)
        ((discreteObjectsInclusion XSf).obj piDisc.X)
        mInclT G.toMonObj (𝟙 ((discreteObjectsInclusion XSf).obj piDisc.X)) := by
    have hEq : (discreteObjectsInclusion XSf).map μ[piDisc.X] =
        Functor.OplaxMonoidal.δ (discreteObjectsInclusion XSf) piDisc.X piDisc.X ≫
          @MonObj.mul _ _ _ ((discreteObjectsInclusion XSf).obj piDisc.X) G.toMonObj := by
      have h1 := hGdisc (fst piDisc.X piDisc.X) (snd piDisc.X piDisc.X)
      dsimp only [discreteHomVal] at h1
      rw [Hom.mul_def, lift_fst_snd, Category.id_comp] at h1
      change (discreteObjectsInclusion XSf).map μ[piDisc.X] =
        lift ((discreteObjectsInclusion XSf).map (fst piDisc.X piDisc.X))
          ((discreteObjectsInclusion XSf).map (snd piDisc.X piDisc.X)) ≫
          @MonObj.mul _ _ _ ((discreteObjectsInclusion XSf).obj piDisc.X) G.toMonObj at h1
      exact h1
    have hMul : @MonObj.mul _ _ _ ((discreteObjectsInclusion XSf).obj piDisc.X) mInclT ≫
        𝟙 ((discreteObjectsInclusion XSf).obj piDisc.X) =
        (𝟙 ((discreteObjectsInclusion XSf).obj piDisc.X) ⊗ₘ
          𝟙 ((discreteObjectsInclusion XSf).obj piDisc.X)) ≫
          @MonObj.mul _ _ _ ((discreteObjectsInclusion XSf).obj piDisc.X) G.toMonObj := by
      rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]
      change Functor.LaxMonoidal.μ (discreteObjectsInclusion XSf) piDisc.X piDisc.X ≫
          (discreteObjectsInclusion XSf).map μ[piDisc.X] =
        @MonObj.mul _ _ _ ((discreteObjectsInclusion XSf).obj piDisc.X) G.toMonObj
      rw [hEq, ← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp]
    have hOne : @MonObj.one _ _ _ ((discreteObjectsInclusion XSf).obj piDisc.X) mInclT ≫
        𝟙 ((discreteObjectsInclusion XSf).obj piDisc.X) =
        @MonObj.one _ _ _ ((discreteObjectsInclusion XSf).obj piDisc.X) G.toMonObj := by
      rw [Category.comp_id]
      let e1 : 𝟙_ XSf.HomotopyCategory ⟶ (discreteObjectsInclusion XSf).obj piDisc.X :=
        @MonObj.one _ _ _ ((discreteObjectsInclusion XSf).obj piDisc.X) mInclT
      have hMul' : @MonObj.mul _ _ _ ((discreteObjectsInclusion XSf).obj piDisc.X) mInclT =
          @MonObj.mul _ _ _ ((discreteObjectsInclusion XSf).obj piDisc.X) G.toMonObj := by
        simpa only [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp] using hMul
      have hIdem : lift e1 e1 ≫
          @MonObj.mul _ _ _ ((discreteObjectsInclusion XSf).obj piDisc.X) G.toMonObj = e1 := by
        rw [← hMul']
        let : MonObj ((discreteObjectsInclusion XSf).obj piDisc.X) := mInclT
        have h1 : (1 : 𝟙_ XSf.HomotopyCategory ⟶ (discreteObjectsInclusion XSf).obj piDisc.X) = e1 := by
          rw [Hom.one_def, toUnit_unit, Category.id_comp]
        simpa only [Hom.mul_def, h1] using
          (mul_one (1 : 𝟙_ XSf.HomotopyCategory ⟶ (discreteObjectsInclusion XSf).obj piDisc.X))
      have hOneG : ∀ (T : XSf.HomotopyCategory) [GrpObj T] (x : 𝟙_ XSf.HomotopyCategory ⟶ T),
          lift x x ≫ μ[T] = x → x = η[T] := by
        intro T _ x hx
        have hx' : x * x = x := hx
        have h1 : x = 1 := mul_eq_left.1 hx'
        simpa only [Hom.one_def, toUnit_unit, Category.id_comp] using h1
      exact @hOneG ((discreteObjectsInclusion XSf).obj piDisc.X) G e1 hIdem
    exact @IsMonHom.mk _ _ _ _ _ mInclT G.toMonObj _ hOne hMul
  have hFuncEq : R ⋙ discreteObjectsInclusion XSf =
      discreteObjectsInclusion XS ⋙ SSet.mapHomotopyCategory r := by
    have h1 := congrArg Cat.Hom.toFunctor
      (SSet.hoFunctor.map_comp (truncatedObjectsMap r 0 (isTruncatedObject_sliceRightAdjoint r hrAdj 0))
        (truncatedObjects 0 XSf).ι)
    have h2 := congrArg Cat.Hom.toFunctor
      (SSet.hoFunctor.map_comp (truncatedObjects 0 XS).ι r)
    exact h1.symm.trans ((congrArg SSet.mapHomotopyCategory hCommR).trans h2)
  let hCommNat : R ⋙ discreteObjectsInclusion XSf ≅
      discreteObjectsInclusion XS ⋙ SSet.mapHomotopyCategory r :=
    eqToIso hFuncEq
  have hδ_mon :
      letI : GrpObj (HomotopyCategory.mk band.sliceVertex) := band.sliceGrpObj
      letI := (SSet.mapHomotopyCategory r).monObjObj (HomotopyCategory.mk band.sliceVertex)
      IsMonHom δ.hom := by
    let : GrpObj ((discreteObjectsInclusion XS).obj A_disc.X) :=
      (discreteObjectsInclusion XS).grpObjObj
    let mA_ho : MonObj ((discreteObjectsInclusion XS).obj A_disc.X) :=
      (discreteObjectsInclusion XS).monObjObj A_disc.X
    let mA_v : MonObj (HomotopyCategory.mk band.sliceVertex) := band.sliceGrpObj.toMonObj
    let mrA_v : MonObj ((SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk band.sliceVertex)) :=
      @Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory r) _ _ mA_v
    let mrA_ho : MonObj ((SSet.mapHomotopyCategory r).obj ((discreteObjectsInclusion XS).obj A_disc.X)) :=
      @Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory r) _ _ mA_ho
    have hIsoA : @IsMonHom _ _ _ ((discreteObjectsInclusion XS).obj A_disc.X)
        (HomotopyCategory.mk band.sliceVertex) mA_ho mA_v (eqToIso hObjA).hom :=
      isMonHom_grpObjOfIso (eqToIso hObjA)
    have hIsoA_inv : @IsMonHom _ _ _ (HomotopyCategory.mk band.sliceVertex)
        ((discreteObjectsInclusion XS).obj A_disc.X) mA_v mA_ho (eqToIso hObjA).inv :=
      @isMonHom_inv_of_iso _ _ _ _ _ mA_ho mA_v (eqToIso hObjA) hIsoA
    have hrA_inv : @IsMonHom _ _ _
        ((SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk band.sliceVertex))
        ((SSet.mapHomotopyCategory r).obj ((discreteObjectsInclusion XS).obj A_disc.X))
        mrA_v mrA_ho
        ((SSet.mapHomotopyCategory r).map (eqToIso hObjA).inv) :=
      @Functor.map.instIsMonHom _ _ _ _ _ _ (SSet.mapHomotopyCategory r) _ _ _ mA_v mA_ho _ hIsoA_inv
    let mComp1 := (discreteObjectsInclusion XS ⋙ SSet.mapHomotopyCategory r).monObjObj A_disc.X
    let mComp2 := (R ⋙ discreteObjectsInclusion XSf).monObjObj A_disc.X
    let mInclR := @Functor.monObjObj _ _ _ _ _ _ (discreteObjectsInclusion XSf) _
      (R.obj A_disc.X) (R.monObjObj A_disc.X)
    have hStep1 : @IsMonHom _ _ _
        ((SSet.mapHomotopyCategory r).obj ((discreteObjectsInclusion XS).obj A_disc.X))
        ((discreteObjectsInclusion XS ⋙ SSet.mapHomotopyCategory r).obj A_disc.X)
        mrA_ho mComp1 (𝟙 _) :=
      ((Functor.mapMonCompIso (F := discreteObjectsInclusion XS)
        (G := SSet.mapHomotopyCategory r)).inv.app (Mon.mk A_disc.X)).isMonHom_hom
    have hStep2 : @IsMonHom _ _ _
        ((discreteObjectsInclusion XS ⋙ SSet.mapHomotopyCategory r).obj A_disc.X)
        ((R ⋙ discreteObjectsInclusion XSf).obj A_disc.X)
        mComp1 mComp2 (hCommNat.inv.app A_disc.X) :=
      isMonHom_natTrans_app hCommNat.inv A_disc.X
    have hStep3 : @IsMonHom _ _ _
        ((R ⋙ discreteObjectsInclusion XSf).obj A_disc.X)
        ((discreteObjectsInclusion XSf).obj (R.obj A_disc.X))
        mComp2 mInclR (𝟙 _) :=
      ((Functor.mapMonCompIso (F := R)
        (G := discreteObjectsInclusion XSf)).hom.app (Mon.mk A_disc.X)).isMonHom_hom
    have hStep4 : @IsMonHom _ _ _
        ((discreteObjectsInclusion XSf).obj (R.obj A_disc.X))
        ((discreteObjectsInclusion XSf).obj piDisc.X)
        mInclR mInclT ((discreteObjectsInclusion XSf).map εDisc.hom) :=
      @Functor.map.instIsMonHom _ _ _ _ _ _ (discreteObjectsInclusion XSf) _ _ _
        (R.monObjObj A_disc.X) _ _ hεDisc_mon
    have hAll := @isMonHom_comp' _ _ _ _ _ _ mrA_v mrA_ho G.toMonObj _ _ hrA_inv
      (@isMonHom_comp' _ _ _ _ _ _ mrA_ho mComp1 G.toMonObj _ _ hStep1
        (@isMonHom_comp' _ _ _ _ _ _ mComp1 mComp2 G.toMonObj _ _ hStep2
          (@isMonHom_comp' _ _ _ _ _ _ mComp2 mInclR G.toMonObj _ _ hStep3
            (@isMonHom_comp' _ _ _ _ _ _ mInclR mInclT G.toMonObj _ _ hStep4 hInclT_mon))))
    have hEqMorph :
        (SSet.mapHomotopyCategory r).map (eqToIso hObjA).inv ≫
          𝟙 _ ≫ hCommNat.inv.app A_disc.X ≫ 𝟙 _ ≫
          (discreteObjectsInclusion XSf).map εDisc.hom ≫
          𝟙 ((discreteObjectsInclusion XSf).obj piDisc.X) = δ.hom := by
      simp only [Category.id_comp, Category.comp_id]
      have hLeft : (SSet.mapHomotopyCategory r).map (eqToIso hObjA).inv ≫
          hCommNat.inv.app A_disc.X = (eqToIso hObjRA.symm).hom := by
        have h1 : (SSet.mapHomotopyCategory r).map (eqToIso hObjA).inv =
            eqToHom (congrArg (SSet.mapHomotopyCategory r).obj hObjA.symm) :=
          (eqToHom_map (SSet.mapHomotopyCategory r) hObjA.symm).symm
        have h2 : hCommNat.inv.app A_disc.X =
            eqToHom (congrArg (fun F : discreteObjectsCategory XS ⥤ XSf.HomotopyCategory ↦
              F.obj A_disc.X) hFuncEq.symm) := by
          dsimp only [hCommNat]
          exact eqToHom_app hFuncEq.symm A_disc.X
        rw [h1, h2, eqToHom_trans]
        rfl
      dsimp only [δ, Iso.trans_hom, Functor.mapIso_hom]
      rw [← Category.assoc, hLeft]
      rfl
    exact hEqMorph ▸ hAll
  exact ⟨⟨r, hrAdj, adj, hR_equiv, q, hq, hlim, t, τ, hτ, G, hG, A_disc, δ, hδ_mon⟩⟩

/-- Canonical chosen descent data for an unbanded `(m + 2)`-gerbe `f_u`. -/
def gerbeBandDescentData {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    GerbeBandDescentData hX m f_u :=
  (nonempty_gerbeBandDescentData hX m f_u).some

/-- **Object assignment of the relative band functor `χ` (HTT Notation 7.2.2.22 & Remark 7.2.2.23):**
to each relative `(m + 2)`-gerbe `f_u : E ⟶ S` in `Gerb_{m+2}(X)` assigns the descended relative
band `(S, A_f) ∈ Band(X)` over `S`. -/
@[expose] def relativeBandOfGerbe {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    RelativeBand hX :=
  (gerbeBandDescentData hX m f_u).band

@[simp]
theorem relativeBandOfGerbe_base {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    (relativeBandOfGerbe hX m f_u).base = (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u := by
  rfl

/-- The underlying vertex `apex(piData_f.q)` in `X_{/S}` of the sphere cotensor of `f_slice`. -/
private abbrev GerbeBandDescentData.cotensorApex {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    (D : GerbeBandDescentData hX m f_u) :
    (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)) _⦋0⦌ :=
  (simplicialOvercategoryProjection
    (SSet.const (unbandedGerbeSliceVertex f_u) :
      (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))).app
    (op ⦋0⦌)
    (cotensorEvaluation D.q D.hq (boundaryLastVertex (m + 2)))

/-- Total `0`-truncation morphism `ρ_f : apex(piData_f.q) ⟶ A_f` in `h(X_{/S})`, obtained as the
adjoint transpose of `piData_f.τ ≫ δ_f.inv`. -/
private def GerbeBandDescentData.totalTruncationHom {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    (D : GerbeBandDescentData hX m f_u) :
    HomotopyCategory.mk D.cotensorApex ⟶ HomotopyCategory.mk D.band.sliceVertex :=
  (D.adj.homEquiv
    (HomotopyCategory.mk (cotensorEvaluation D.q D.hq (boundaryLastVertex (m + 2))))
    (HomotopyCategory.mk D.band.sliceVertex)).symm
    (homMk D.τ ≫ D.δ.inv)

/-- Chosen edge representing `D.totalTruncationHom` in `X_{/S}`. -/
private def GerbeBandDescentData.totalTruncationEdge {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    (D : GerbeBandDescentData hX m f_u) :
    Edge D.cotensorApex D.band.sliceVertex :=
  letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (exists_edge_of_homotopyCategory_hom D.totalTruncationHom).choose

private theorem GerbeBandDescentData.homMk_totalTruncationEdge {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    (D : GerbeBandDescentData hX m f_u) :
    homMk D.totalTruncationEdge = D.totalTruncationHom :=
  letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (exists_edge_of_homotopyCategory_hom D.totalTruncationHom).choose_spec

/-- **Key universal property:** `D.totalTruncationEdge : apex(piData_f.q) ⟶ A_f` is a
`0`-truncation in `X_{/S}`! -/
private theorem GerbeBandDescentData.isLocalizationMorphism_totalTruncationEdge
    {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    (D : GerbeBandDescentData hX m f_u) :
    letI : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm D.totalTruncationEdge.edge) := by
  let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  have hconn := (isGerbe_unbandedGerbeSliceVertex hX f_u).isNConnectiveObject.mono
    (show ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ (((m + 2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) by
      exact WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (show (1 : ℕ) ≤ m + 2 by omega)))
  exact isLocalizationMorphism_adjointTranspose_of_oneConnective
    (isInfinityTopos_simplicialOvercategory hX S) hconn D.r D.hrAdj D.adj D.τ D.hτ
    D.band.isTruncatedObject_sliceVertex D.δ.symm D.totalTruncationEdge D.homMk_totalTruncationEdge

end

end HigherToposTheory.RelativeBandFunctor
