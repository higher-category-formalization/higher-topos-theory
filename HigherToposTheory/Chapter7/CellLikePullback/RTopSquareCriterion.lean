module

public import HigherToposTheory.Chapter6.LTopCoherentNerve
public import HigherToposTheory.Chapter6.LTopEdges
public import HigherToposTheory.Chapter6.StrictPushoutSquares
public import HigherToposTheory.Chapter7.ClosedSubtoposPullback
public import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import HigherToposTheory.Chapter7.RTopMappingSpaces
public import HigherToposTheory.Chapter7.RTopMembership

import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter3.OppositeFunctorSimplicialSets
import all HigherToposTheory.Chapter5.ColimitDiagramRestriction
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.Idempotents
import Mathlib.CategoryTheory.Adjunction.Mates
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import HigherToposTheory.Chapter6.GiraudFromDescent
import HigherToposTheory.Chapter6.GiraudTopos
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionKanEdges
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Coherent nerve pullback criterion and initial-vertex evaluation in `RTop`

Foundational infrastructure for unconditional base-change stability of cell-like geometric
morphisms (HTT Remark 7.3.6.8):

1. **Strict pullback squares in `rTop.{u}`**:
   - `rTopSimplicial`, `rTopNerveIso`, `rTopHomIso`, `RTopStrict`, `rTopSquare`:
     coherent nerve presentation of `ProperGeometricMorphisms.rTop.{u}` and strict commutative
     squares of direct image functors.
   - `rTopSquare_edges`: identifies the four boundary edges (`squareTopEdge`, `squareBottomEdge`,
     `squareLeftEdge`, `squareRightEdge`) of `rTopSquare` with `geometricMorphismEdge`.
   - `isPullbackSquare_rTopSquare`: a strictly commutative square of geometric morphisms in
     `RTopStrict` yields a pullback square in `rTop.{u}` whenever for every ∞-topos `Z`, the
     induced square of Kan complexes `geometricMorphismCore Z -` has a Kan fibration along its
     right leg and its canonical map into the strict pullback is a homotopy equivalence.
2. **Kan fibration property of evaluation on `geometricMorphismCore`**:
   - `fibration_geometricMorphismCorePostcomp_evalAtVertex`: postcomposition with
     `evalAtVertex k₀ W : Fun(K, W) ⟶ W` induces a Kan fibration on `geometricMorphismCore Z -`.
3. **Initial-vertex evaluation geometric morphisms and global sections**:
   - `isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtVertex`: when `k₀` is initial in a small
     quasicategory `K`, `diagonalFunctor K X` is left adjoint to `evalAtVertex k₀ X` for any
     ∞-topos `X`.
   - `evalAtInitialGeometricMorphism`: packages `evalAtVertex k₀ X` as a `GeometricMorphism`.
   - `exists_finiteLimit_presheafEmbedding` and `exists_geometricMorphism_spaces`: every ∞-topos
     admits a fully faithful geometric morphism into `printedPresheaves C` for a small
     quasicategory `C` with finite limits, and in particular a geometric morphism to `spaces.{u}`.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.ClosedComplementSubtopos (IsGeometricMorphism geometricMorphisms)
open HigherToposTheory.ClosedSubtoposPullback (geometricMorphismsPostcomp
  geometricMorphismsPostcomp_ι)
open HigherToposTheory.FilteredDiagonalBaseChange (diagonalFunctor diagonalFunctor_comp_evalAtVertex
  isLeftExact_diagonalFunctor isInfinityTopos_functorSimplicialSet
  colimitFunctorFromSection_isQuasicategoryLeftAdjoint)
open HigherToposTheory.ProperGeometricMorphisms (rTop geometricMorphismCore
  isInfinityTopos_of_mem_rTop mem_rTop_vertex_iff mem_rTop_edge_iff
  mem_geometricMorphisms_iff mem_rTop_of_edges toposVertex geometricMorphismEdge
  geometricMorphismEdge_ι squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge
  quasicategory_rTop)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint leftCylinderEndpoint
    quasicategoryIsofibrations_pre_of_mono fibration_equivalenceCoreMap_of_quasicategoryIsofibrations
    quasicategoryIsofibrations_leibnizCotensor)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.CellLikePullback

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Basic closure of `IsGeometricMorphism` and `geometricMorphismCorePostcomp` -/

theorem isGeometricMorphism_id (X : SSet.{u + 1}) [X.Quasicategory] :
    IsGeometricMorphism (𝟙 X) :=
  ⟨𝟙 X, isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (by rw [Category.id_comp]; exact AreHomotopic.refl _)
    (by rw [Category.id_comp]; exact AreHomotopic.refl _),
    isLeftExact_of_categoricalEquivalences (categoricalEquivalences.id_mem X)⟩

theorem isGeometricMorphism_comp {X Y Z : SSet.{u + 1}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsGeometricMorphism f) (hg : IsGeometricMorphism g) :
    IsGeometricMorphism (f ≫ g) := by
  obtain ⟨fL, hadjF, hlexF⟩ := hf
  obtain ⟨gL, hadjG, hlexG⟩ := hg
  exact ⟨gL ≫ fL, isQuasicategoryLeftAdjoint_comp _ _ _ _ hadjG hadjF, hlexG.comp hlexF⟩

theorem isGeometricMorphism_iff_of_areHomotopic {X Y : SSet.{u + 1}} [X.Quasicategory]
    [Y.Quasicategory] {f g : X ⟶ Y} (h : AreHomotopic f g) :
    IsGeometricMorphism f ↔ IsGeometricMorphism g := by
  constructor
  · rintro ⟨fL, hadj, hlex⟩
    exact ⟨fL, hadj.of_areHomotopic_right h, hlex⟩
  · rintro ⟨gL, hadj, hlex⟩
    exact ⟨gL, hadj.of_areHomotopic_right h.symm, hlex⟩

theorem isGeometricMorphism_of_geometricMorphism {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) : IsGeometricMorphism φ.pushforward :=
  ⟨φ.inverseImage, φ.adjunction, φ.leftExact⟩

/-- Postcomposition with a geometric morphism on `geometricMorphismCore Z -`. -/
@[expose] def geometricMorphismCorePostcomp (Z : SSet.{u + 1}) {X Y : SSet.{u + 1}} {f : X ⟶ Y}
    (hf : IsGeometricMorphism f) :
    geometricMorphismCore Z X ⟶ geometricMorphismCore Z Y :=
  equivalenceCoreMap (geometricMorphismsPostcomp Z hf)

theorem geometricMorphismCorePostcomp_ι (Z : SSet.{u + 1}) {X Y : SSet.{u + 1}} {f : X ⟶ Y}
    (hf : IsGeometricMorphism f) :
    geometricMorphismCorePostcomp Z hf ≫
        (equivalenceCore (geometricMorphisms Z Y : SSet.{u + 1})).ι ≫
        (geometricMorphisms Z Y).ι =
      ((equivalenceCore (geometricMorphisms Z X : SSet.{u + 1})).ι ≫
        (geometricMorphisms Z X).ι) ≫ (ihom Z).map f := by
  refine (equivalenceCoreMap_ι_assoc (geometricMorphismsPostcomp Z hf)
    (geometricMorphisms Z Y).ι).trans ?_
  rw [geometricMorphismsPostcomp_ι, Category.assoc]

/-! ### Section 2: `RTop` as a coherent nerve and strict pullback squares -/

/-- The simplicial subcategory of `catInfinitySimplicial.{u + 1}` spanned by ∞-topoi and
pushforwards of geometric morphisms. -/
@[expose] def rTopSubcategory : SimplicialSubcategory catInfinitySimplicial.{u + 1} where
  objs X := IsInfinityTopos.{u, u + 1} X.1
  arrows X Y f := IsGeometricMorphism (catInfinity.homVertexEquiv X Y f)
  id_mem X _ := by
    have := X.2
    exact (congrArg IsGeometricMorphism (homVertexEquiv_eId X)).mpr (isGeometricMorphism_id X.1)
  comp_mem f g hf hg :=
    (congrArg IsGeometricMorphism (homVertexEquiv_eComp f g)).mpr (isGeometricMorphism_comp hf hg)
  of_edge {X Y f g} e hf := by
    have := X.2
    have := Y.2
    exact (isGeometricMorphism_iff_of_areHomotopic (areHomotopic_of_hom_edge e)).1 hf

/-- The simplicial category of ∞-topoi and direct image functors. -/
abbrev rTopSimplicial : SmallSimplicialCategory.{u + 2} :=
  rTopSubcategory.{u}.toSimplicialCategory

theorem range_nerve_rTopInclusion :
    Subcomplex.range (simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion) = rTop.{u} := by
  have hv (x : (largeCatInfinity.{u}) _⦋0⦌) : x ∈ rTop.{u}.obj (op ⦋0⦌) ↔
      rTopSubcategory.{u}.objs (EnrichedFunctor.obj x (SimplicialThickening.mk (ULift.up 0))) := by
    rw [mem_rTop_vertex_iff]
    exact iff_of_eq (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ IsInfinityTopos.{u, u + 1} C.1)
      (coherentNerveVertexEquiv_eval x))
  have he (e : (largeCatInfinity.{u}) _⦋1⦌) : e ∈ rTop.{u}.obj (op ⦋1⦌) ↔
      (largeCatInfinity.{u}).δ 1 e ∈ rTop.{u}.obj (op ⦋0⦌) ∧
      (largeCatInfinity.{u}).δ 0 e ∈ rTop.{u}.obj (op ⦋0⦌) ∧
      rTopSubcategory.{u}.IsArrow e := by
    rw [mem_rTop_edge_iff, mem_rTop_vertex_iff, mem_rTop_vertex_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    refine Iff.trans ?_ (iff_of_eq (congrArg rTopSubcategory.{u}.IsArrow
      (Equiv.apply_symm_apply SSet.yonedaEquiv e)))
    exact (rTopSubcategory.{u}.isArrow_iff _).symm
  ext ⟨⟨n⟩⟩ σ
  refine (rTopSubcategory.{u}.mem_range_nerve_inclusion_iff σ).trans
    ⟨fun ⟨h₀, h₁⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hvert (i : Fin (n + 1)) : (largeCatInfinity.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ ∈ rTop.{u}.obj (op ⦋0⦌) :=
      (hv _).2 (h₀ (SimplicialThickening.mk (ULift.up i)))
    have hconst (α : ⦋0⦌ ⟶ ⦋n⦌) : (largeCatInfinity.{u}).map α.op σ ∈ rTop.{u}.obj (op ⦋0⦌) := by
      rw [SimplexCategory.eq_const_of_zero α]
      exact hvert _
    refine mem_rTop_of_edges n σ fun α ↦ (he _).2 ⟨?_, ?_, h₁ α⟩
    · have h := hconst (SimplexCategory.δ 1 ≫ α)
      rwa [op_comp, Functor.map_comp_apply] at h
    · have h := hconst (SimplexCategory.δ 0 ≫ α)
      rwa [op_comp, Functor.map_comp_apply] at h
  · refine ⟨fun i ↦ ?_, fun α ↦ ((he _).1 (rTop.{u}.map α.op h)).2.2⟩
    exact (hv _).1 (rTop.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.as.down).op h)

/-- **`rTop` is a coherent nerve.** -/
@[expose] def rTopNerveIso : simplicialNerveFunctor.obj rTopSimplicial.{u} ≅ (rTop.{u} : SSet.{u + 2}) :=
  haveI := rTopSubcategory.{u}.mono_nerve_inclusion
  asIso (Subcomplex.toRange (simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion)) ≪≫
    Subcomplex.eqToIso range_nerve_rTopInclusion

@[reassoc]
theorem rTopNerveIso_hom_ι : rTopNerveIso.{u}.hom ≫ rTop.{u}.ι =
    simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion :=
  rfl

private theorem exists_iso_of_range_eq {A B C : SSet.{u}} (i : A ⟶ C) (j : B ⟶ C) [Mono i] [Mono j]
    (h : Subcomplex.range i = Subcomplex.range j) : ∃ e : A ≅ B, e.hom ≫ j = i := by
  refine ⟨asIso (Subcomplex.toRange i) ≪≫ Subcomplex.eqToIso h ≪≫
    (asIso (Subcomplex.toRange j)).symm, ?_⟩
  have hj : inv (Subcomplex.toRange j) ≫ j = (Subcomplex.range j).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  simp only [Iso.trans_hom, Category.assoc, Iso.symm_hom, asIso_inv, asIso_hom, hj]
  rfl

private def geomCoreInclusion (X Y : SmallQuasicategory.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore X.1 Y.1) ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore ((ihom X.1).obj Y.1) : SSet.{u + 1}) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (geometricMorphisms X.1 Y.1).ι)

private theorem mono_geomCoreInclusion (X Y : SmallQuasicategory.{u + 1}) :
    Mono (geomCoreInclusion X Y) := by
  have : Mono (equivalenceCoreMap (geometricMorphisms X.1 Y.1).ι) := by
    have : Mono (equivalenceCoreMap (geometricMorphisms X.1 Y.1).ι ≫
        (equivalenceCore ((ihom X.1).obj Y.1)).ι) := by
      rw [equivalenceCoreMap_ι]
      exact mono_comp _ _
    exact mono_of_mono _ (equivalenceCore ((ihom X.1).obj Y.1)).ι
  rw [NatTrans.mono_iff_mono_app] at this ⊢
  intro n
  have hn := (mono_iff_injective _).1 (this n)
  exact (mono_iff_injective _).2 fun a b h ↦
    ULift.down_injective (hn (congrArg ULift.down h))

private theorem mem_range_geomCoreInclusion_iff (X Y : SmallQuasicategory.{u + 1})
    {n : SimplexCategoryᵒᵖ} (x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore ((ihom X.1).obj Y.1) : SSet.{u + 1})).obj n) :
    x ∈ (Subcomplex.range (geomCoreInclusion X Y)).obj n ↔
      x.down.val ∈ (geometricMorphisms X.1 Y.1).obj n := by
  have := X.2
  have := Y.2
  have : ((ihom X.1).obj Y.1).Quasicategory := quasicategory_ihom _ _
  have : (geometricMorphisms X.1 Y.1 : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  constructor
  · rintro ⟨y, rfl⟩
    exact y.down.val.property
  · intro h
    refine ⟨ULift.up ⟨⟨x.down.val, h⟩, fun θ ↦ ?_⟩, rfl⟩
    refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
    refine SliceClassification.isIso_homMk_of_fullSubcategory_ι ⟨_, rfl⟩ _ ?_
    exact (isIso_homMk_iff_nonempty_invStruct _).2 (x.down.property θ)

private def rTopHomInclusionCore (X Y : SmallQuasicategory.{u + 1}) :
    (rTopSubcategory.{u}.hom X Y : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore ((ihom X.1).obj Y.1) : SSet.{u + 1}) :=
  (rTopSubcategory.{u}.hom X Y).ι ≫ (catInfinity.homIsoULiftEquivalenceCore X Y).hom

private theorem mono_rTopHomInclusionCore (X Y : SmallQuasicategory.{u + 1}) :
    Mono (rTopHomInclusionCore X Y) := by
  have : Mono (catInfinity.homIsoULiftEquivalenceCore X Y).hom := IsIso.mono_of_iso _
  have : Mono (rTopSubcategory.{u}.hom X Y).ι := inferInstance
  exact @mono_comp _ _ _ _ _ _ this _ ‹_›

private theorem homIsoULift_app_vertex' {C D : SmallQuasicategory.{u}}
    (v : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) :
    (catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) v =
      ULift.up (catInfinity.coreVertex (catInfinity.homVertexEquiv C D v)) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (catInfinity.homIsoULiftEquivalenceCore_hom_comp C D) (op ⦋0⦌)) v
  rw [catInfinity.homInclusion_app_vertex] at h
  have := isIso_simplicialULiftExpComparison.{u, u + 1} C.1 D.1
  have hinj := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
    (inferInstance : Mono (simplicialULiftExpComparison.{u, u + 1} C.1 D.1)) (op ⦋0⦌))
  exact ULift.down_injective (Subtype.ext (congrArg ULift.down
    (hinj (h.trans (simplicialULiftExpComparison_vertex _).symm))))

private theorem rTopHomInclusionCore_app (X Y : SmallQuasicategory.{u + 1})
    {n : SimplexCategoryᵒᵖ} (y : (rTopSubcategory.{u}.hom X Y : SSet.{u + 2}).obj n) :
    (rTopHomInclusionCore X Y).app n y =
      (catInfinity.homIsoULiftEquivalenceCore X Y).hom.app n y.val :=
  rfl

private theorem iso_hom_inv_app_apply {A B : SSet.{u}} (e : A ≅ B)
    (n : SimplexCategoryᵒᵖ) (x : B.obj n) :
    e.hom.app n (e.inv.app n x) = x := by
  simp

private theorem range_rTopHomInclusionCore (X Y : SmallQuasicategory.{u + 1}) :
    Subcomplex.range (rTopHomInclusionCore X Y) = Subcomplex.range (geomCoreInclusion X Y) := by
  have := X.2
  have := Y.2
  let eIso := catInfinity.homIsoULiftEquivalenceCore X Y
  have key (v : (X ⟶[SSet.{u + 2}] Y) _⦋0⦌) : rTopSubcategory.{u}.arrows X Y v ↔
      (eIso.hom.app (op ⦋0⦌) v).down.val ∈ (geometricMorphisms X.1 Y.1).obj (op ⦋0⦌) := by
    rw [homIsoULift_app_vertex', geometricMorphisms, mem_fullSubcategory_obj_zero]
    change IsGeometricMorphism (catInfinity.homVertexEquiv X Y v) ↔
      IsGeometricMorphism ((functionSpaceVertexEquiv X.1 Y.1).symm
        (functionSpaceVertexEquiv X.1 Y.1 (catInfinity.homVertexEquiv X Y v)))
    rw [Equiv.symm_apply_apply]
  have key' {n : SimplexCategoryᵒᵖ} (y : (X ⟶[SSet.{u + 2}] Y).obj n) :
      y ∈ (rTopSubcategory.{u}.hom X Y).obj n ↔
        (eIso.hom.app n y).down.val ∈ (geometricMorphisms X.1 Y.1).obj n := by
    refine forall_congr' fun i ↦ (key _).trans ?_
    have hnat : ((eIso.hom.app (op ⦋0⦌) ((X ⟶[SSet.{u + 2}] Y).map i.op y)).down.val) =
        ((ihom X.1).obj Y.1).map i.op (eIso.hom.app n y).down.val :=
      congrArg (fun z ↦ z.down.val) (NatTrans.naturality_apply eIso.hom i.op y)
    rw [hnat, geometricMorphisms, mem_fullSubcategory_obj_zero]
  ext n x
  refine Iff.trans ?_ (mem_range_geomCoreInclusion_iff X Y x).symm
  change (∃ y, (rTopHomInclusionCore X Y).app n y = x) ↔ _
  constructor
  · rintro ⟨y, hy⟩
    rw [← hy, rTopHomInclusionCore_app]
    exact (key' y.val).1 y.property
  · intro h
    have hx : eIso.hom.app n (eIso.inv.app n x) = x := iso_hom_inv_app_apply eIso n x
    have hxd : (eIso.hom.app n (eIso.inv.app n x)).down.val = x.down.val :=
      congrArg (fun z ↦ z.down.val) hx
    have hxmem : (eIso.hom.app n (eIso.inv.app n x)).down.val ∈
        (geometricMorphisms X.1 Y.1).obj n :=
      hxd.symm ▸ h
    exact ⟨⟨eIso.inv.app n x, (key' (eIso.inv.app n x)).2 hxmem⟩,
      (rTopHomInclusionCore_app X Y _).trans hx⟩

private def geomCoreLift (X Y : SmallQuasicategory.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore X.1 Y.1) ⟶
      catInfinity.funSpace X Y :=
  geomCoreInclusion X Y ≫
    (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom X.1).obj Y.1)).ι ≫
      simplicialULiftExpComparison.{u + 1, u + 2} X.1 Y.1

private theorem mono_geomCoreLift (X Y : SmallQuasicategory.{u + 1}) :
    Mono (geomCoreLift X Y) := by
  have := mono_geomCoreInclusion X Y
  have h := catInfinity.homIsoULiftEquivalenceCore_hom_comp X Y
  rw [← Iso.eq_inv_comp] at h
  unfold geomCoreLift
  rw [h]
  infer_instance

private theorem geomCoreLift_eq (X Y : SmallQuasicategory.{u + 1}) : geomCoreLift X Y =
    (SSet.uliftFunctor.{u + 2, u + 1}).map ((equivalenceCore (geometricMorphisms X.1 Y.1 :
      SSet.{u + 1})).ι ≫ (geometricMorphisms X.1 Y.1).ι) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} X.1 Y.1 := by
  have h : geomCoreInclusion X Y ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCore ((ihom X.1).obj Y.1)).ι = (SSet.uliftFunctor.{u + 2, u + 1}).map
        ((equivalenceCore (geometricMorphisms X.1 Y.1 : SSet.{u + 1})).ι ≫
          (geometricMorphisms X.1 Y.1).ι) :=
    ((SSet.uliftFunctor.{u + 2, u + 1}).map_comp _ _).symm.trans
      (congrArg _ (equivalenceCoreMap_ι _))
  rw [geomCoreLift, reassoc_of% h]

private def rTopHomLift (X Y : SmallQuasicategory.{u + 1}) :
    (rTopSubcategory.{u}.hom X Y : SSet.{u + 2}) ⟶ catInfinity.funSpace X Y :=
  (rTopSubcategory.{u}.hom X Y).ι ≫ catInfinity.homInclusion X Y

private theorem exists_rTopHomIso (X Y : SmallQuasicategory.{u + 1}) :
    ∃ e : (rTopSubcategory.{u}.hom X Y : SSet.{u + 2}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore X.1 Y.1),
      e.hom ≫ geomCoreLift X Y = rTopHomLift X Y := by
  have := mono_rTopHomInclusionCore X Y
  have := mono_geomCoreInclusion X Y
  obtain ⟨e, he⟩ := exists_iso_of_range_eq _ _ (range_rTopHomInclusionCore X Y)
  refine ⟨e, ?_⟩
  rw [geomCoreLift, reassoc_of% he]
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (catInfinity.homIsoULiftEquivalenceCore_hom_comp X Y))

/-- **Mapping spaces of `rTopSimplicial`.** -/
def rTopHomIso (X Y : rTopSimplicial.{u}) : (X ⟶[SSet.{u + 2}] Y) ≅
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore X.val.1 Y.val.1) :=
  (exists_rTopHomIso X.val Y.val).choose

private theorem kanComplex_of_iso {A B : SSet.{u}} [A.KanComplex] (e : A ≅ B) : B.KanComplex := by
  apply (kanComplex_iff_hornFilling B).2
  intro n i f
  obtain ⟨l, hl⟩ := (kanComplex_iff_hornFilling A).1 inferInstance n i (f ≫ e.inv)
  exact ⟨l ≫ e.hom, by rw [← Category.assoc, hl, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

theorem kanComplex_rTopSimplicial_hom (X Y : rTopSimplicial.{u}) :
    (X ⟶[SSet.{u + 2}] Y).KanComplex := by
  have := Y.val.2
  have : ((ihom X.val.1).obj Y.val.1).Quasicategory := quasicategory_ihom _ _
  have : (geometricMorphisms X.val.1 Y.val.1 : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (geometricMorphismCore X.val.1 Y.val.1).KanComplex :=
    equivalenceCore_kanComplex _
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (geometricMorphismCore X.val.1 Y.val.1)).KanComplex := inferInstance
  exact kanComplex_of_iso (rTopHomIso X Y).symm

/-- The ordinary category underlying `rTopSimplicial`. -/
abbrev RTopStrict := ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}

/-- An ∞-topos as an object of `RTopStrict`. -/
@[expose] def RTopStrict.of {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) : RTopStrict.{u} :=
  (⟨⟨X, IsInfinityTopos.quasicategory_ambient hX⟩, hX⟩ : rTopSubcategory.{u}.Obj)

private theorem range_rTopHomPointEquiv_le {X Y : SmallQuasicategory.{u + 1}} {f : X.1 ⟶ Y.1}
    (hf : IsGeometricMorphism f) :
    Subcomplex.range (catInfinity.homPointEquiv X Y f) ≤ rTopSubcategory.{u}.hom X Y := by
  rintro n _ ⟨a, rfl⟩ i
  have h : IsGeometricMorphism (catInfinity.homVertexEquiv X Y
      ((catInfinity.homVertexEquiv X Y).symm f)) := by
    rwa [Equiv.apply_symm_apply]
  exact (congrArg (rTopSubcategory.{u}.arrows X Y)
    (NatTrans.naturality_apply (catInfinity.homPointEquiv X Y f) i.op a)).mp h

/-- A direct image functor as an arrow of `rTopSimplicial`. -/
def rTopArrow {X Y : rTopSimplicial.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsGeometricMorphism f) : 𝟙_ SSet.{u + 2} ⟶ (X ⟶[SSet.{u + 2}] Y) :=
  Subcomplex.lift (catInfinity.homPointEquiv X.val Y.val f) (range_rTopHomPointEquiv_le hf)

theorem rTopArrow_ι {X Y : rTopSimplicial.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsGeometricMorphism f) :
    rTopArrow hf ≫ rTopSubcategory.{u}.inclusion.map X Y =
      catInfinity.homPointEquiv X.val Y.val f :=
  Subcomplex.lift_ι _ _

/-- A direct image functor as a morphism of `RTopStrict`. -/
@[expose] def RTopStrict.hom {X Y : RTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsGeometricMorphism f) : X ⟶ Y :=
  (eHomEquiv SSet.{u + 2}).symm (rTopArrow hf)

theorem RTopStrict.eHomEquiv_hom {X Y : RTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsGeometricMorphism f) :
    eHomEquiv SSet.{u + 2} (RTopStrict.hom hf) = rTopArrow hf :=
  Equiv.apply_symm_apply _ _

theorem RTopStrict.hom_comp {X Y Z : RTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    {g : Y.val.1 ⟶ Z.val.1} (hf : IsGeometricMorphism f) (hg : IsGeometricMorphism g) :
    RTopStrict.hom hf ≫ RTopStrict.hom hg =
      RTopStrict.hom (X := X) (Y := Z) (isGeometricMorphism_comp hf hg) := by
  apply (eHomEquiv SSet.{u + 2}).injective
  refine (eHomEquiv_comp SSet.{u + 2} _ _).trans
    (Eq.trans ?_ (RTopStrict.eHomEquiv_hom _).symm)
  have hm : Mono (rTopSubcategory.{u}.hom X.val Z.val).ι := inferInstance
  refine (@cancel_mono _ _ _ _ _ _ hm _ _).1 ?_
  rw [RTopStrict.eHomEquiv_hom, RTopStrict.eHomEquiv_hom]
  have hcomp : rTopArrow (X := X) (Y := Z) (isGeometricMorphism_comp hf hg) ≫
      (rTopSubcategory.{u}.hom X.val Z.val).ι = catInfinity.homPointEquiv X.val Z.val (f ≫ g) :=
    rTopArrow_ι _
  rw [hcomp]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (catInfinity.homPointEquiv_comp f g).symm)
  refine congrArg ((λ_ _).inv ≫ ·) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (rTopSubcategory.{u}.comp_ι X.val Y.val Z.val)).trans ?_)
  refine (tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans ?_
  exact congrArg₂ (fun a b ↦ (a ⊗ₘ b) ≫ eComp SSet.{u + 2} X.val Y.val Z.val)
    (rTopArrow_ι hf) (rTopArrow_ι hg)

private theorem simplicialULiftExpComparison_post (Z X Y : SSet.{u + 1}) (f : X ⟶ Y) :
    (SSet.uliftFunctor.{u + 2, u + 1}).map ((ihom Z).map f) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} Z Y =
      simplicialULiftExpComparison.{u + 1, u + 2} Z X ≫
        (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map f) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  apply uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
  have h1 : ∀ {A B : SSet.{u + 1}},
      uncurry (simplicialULiftExpComparison.{u + 1, u + 2} A B) =
        Functor.LaxMonoidal.μ L A ((ihom A).obj B) ≫ L.map ((ihom.ev A).app B) := by
    intro A B
    dsimp only [simplicialULiftExpComparison]
    rw [uncurry_curry]
  rw [h1, h1, ← Category.assoc, Functor.LaxMonoidal.μ_natural_right, Category.assoc,
    Category.assoc, ← L.map_comp, ← L.map_comp]
  congr 2

private theorem geomCoreLift_postcomp (Z : SmallQuasicategory.{u + 1})
    {X Y : SmallQuasicategory.{u + 1}} {f : X.1 ⟶ Y.1} (hf : IsGeometricMorphism f) :
    (SSet.uliftFunctor.{u + 2, u + 1}).map (geometricMorphismCorePostcomp Z.1 hf) ≫
        geomCoreLift Z Y =
      geomCoreLift Z X ≫
        (ihom (catInfinity.lift Z)).map ((SSet.uliftFunctor.{u + 2, u + 1}).map f) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  rw [geomCoreLift_eq, geomCoreLift_eq, ← Category.assoc, ← L.map_comp,
    geometricMorphismCorePostcomp_ι, L.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (simplicialULiftExpComparison_post Z.1 X.1 Y.1 f)

private theorem unit_whisker_comp_left_sset {Z X Y P Q R : SSet.{u + 2}} {f : X ⟶ Y}
    {b : 𝟙_ SSet.{u + 2} ⟶ Q} {p : P ⟶ (ihom Z).obj X} {q : Q ⟶ (ihom X).obj Y}
    {c : P ⊗ Q ⟶ R} {r : R ⟶ (ihom Z).obj Y}
    (h₁ : c ≫ r = (p ⊗ₘ q) ≫ MonoidalClosed.comp Z X Y) (h₂ : b ≫ q = curry' f) :
    ((ρ_ P).inv ≫ P ◁ b ≫ c) ≫ r = p ≫ (ihom Z).map f := by
  rw [Category.assoc, Category.assoc, h₁, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, h₂]
  apply uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_right]
  change (Z ◁ (ρ_ P).inv) ≫ (Z ◁ (p ⊗ₘ curry' f)) ≫
      uncurry (MonoidalClosed.comp Z X Y) = uncurry p ≫ f
  have hcomp : uncurry (MonoidalClosed.comp Z X Y) =
      (α_ Z ((ihom Z).obj X) ((ihom X).obj Y)).inv ≫
        ((ihom.ev Z).app X ▷ ((ihom X).obj Y)) ≫ (ihom.ev X).app Y := by
    change uncurry (curry _) = _
    rw [uncurry_curry]
    rfl
  rw [hcomp]
  have hcurry' : uncurry (curry' f) = (ρ_ X).hom ≫ f := by
    dsimp only [curry']
    rw [uncurry_curry]
  have hmid : (Z ◁ (ρ_ P).inv) ≫ (Z ◁ (p ⊗ₘ curry' f)) ≫
      (α_ Z ((ihom Z).obj X) ((ihom X).obj Y)).inv ≫
      ((ihom.ev Z).app X ▷ ((ihom X).obj Y)) =
      (Z ◁ p) ≫ (ihom.ev Z).app X ≫ (ρ_ X).inv ≫ (X ◁ curry' f) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨z, a⟩; rfl
  calc (Z ◁ (ρ_ P).inv) ≫ (Z ◁ (p ⊗ₘ curry' f)) ≫
        (α_ Z ((ihom Z).obj X) ((ihom X).obj Y)).inv ≫
        ((ihom.ev Z).app X ▷ ((ihom X).obj Y)) ≫ (ihom.ev X).app Y
      = ((Z ◁ (ρ_ P).inv) ≫ (Z ◁ (p ⊗ₘ curry' f)) ≫
          (α_ Z ((ihom Z).obj X) ((ihom X).obj Y)).inv ≫
          ((ihom.ev Z).app X ▷ ((ihom X).obj Y))) ≫ (ihom.ev X).app Y := by
        simp only [Category.assoc]
    _ = ((Z ◁ p) ≫ (ihom.ev Z).app X) ≫ ((ρ_ X).inv ≫ (X ◁ curry' f) ≫ (ihom.ev X).app Y) := by
        rw [hmid]; simp only [Category.assoc]
    _ = uncurry p ≫ f := by
        rw [← MonoidalClosed.uncurry_eq p, ← MonoidalClosed.uncurry_eq (curry' f), hcurry',
          Iso.inv_hom_id_assoc]

theorem RTopStrict.eHomWhiskerLeft_hom (Z : RTopStrict.{u}) {X Y : RTopStrict.{u}}
    {f : X.val.1 ⟶ Y.val.1} (hf : IsGeometricMorphism f) :
    eHomWhiskerLeft SSet.{u + 2} Z (RTopStrict.hom hf) ≫ (rTopHomIso Z Y).hom =
      (rTopHomIso Z X).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (geometricMorphismCorePostcomp Z.val.1 hf) := by
  have := mono_geomCoreLift Z.val Y.val
  have h₁ : (rTopHomIso Z X).hom ≫ geomCoreLift Z.val X.val = rTopHomLift Z.val X.val :=
    (exists_rTopHomIso Z.val X.val).choose_spec
  have h₂ : (rTopHomIso Z Y).hom ≫ geomCoreLift Z.val Y.val = rTopHomLift Z.val Y.val :=
    (exists_rTopHomIso Z.val Y.val).choose_spec
  refine (cancel_mono (geomCoreLift Z.val Y.val)).1 ?_
  rw [Category.assoc, h₂, Category.assoc, geomCoreLift_postcomp, ← Category.assoc, h₁]
  have hc : rTopSubcategory.{u}.comp Z.val X.val Y.val ≫ rTopHomLift Z.val Y.val =
      (rTopHomLift Z.val X.val ⊗ₘ rTopHomLift X.val Y.val) ≫
        MonoidalClosed.comp (catInfinity.lift Z.val) (catInfinity.lift X.val)
          (catInfinity.lift Y.val) := by
    refine (rTopSubcategory.{u}.comp_ι_assoc Z.val X.val Y.val
      (catInfinity.homInclusion Z.val Y.val)).trans ?_
    exact (congrArg (_ ≫ ·) (catInfinity.eComp_homInclusion Z.val X.val Y.val)).trans
      (tensorHom_comp_tensorHom_assoc _ _ _ _ _)
  have hb : rTopArrow (X := X) (Y := Y) hf ≫ rTopHomLift X.val Y.val =
      curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map f) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (rTopArrow_ι hf))).trans
      (catInfinity.homPointEquiv_homInclusion f)
  change ((ρ_ _).inv ≫ _ ◁ (eHomEquiv SSet.{u + 2} (RTopStrict.hom hf)) ≫
      rTopSubcategory.{u}.comp Z.val X.val Y.val) ≫ rTopHomLift Z.val Y.val = _
  rw [RTopStrict.eHomEquiv_hom]
  exact unit_whisker_comp_left_sset hc hb

/-- The vertex of `rTop.{u}` given by an object of `RTopStrict.{u}`. -/
def rTopVertex (X : RTopStrict.{u}) : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  rTopNerveIso.hom.app (op ⦋0⦌) (simplicialNerveVertex X)

/-- The edge of `rTop.{u}` given by a direct image functor in `RTopStrict.{u}`. -/
def rTopEdge {X Y : RTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1} (hf : IsGeometricMorphism f) :
    Edge (rTopVertex X) (rTopVertex Y) :=
  (simplicialNerveEdge (RTopStrict.hom hf)).map rTopNerveIso.hom

private theorem vertexEquiv_rTopVertex (X : RTopStrict.{u}) :
    catInfinity.vertexEquiv (rTop.{u}.ι.app (op ⦋0⦌) (rTopVertex X)) = X.val := by
  have h : rTop.{u}.ι.app (op ⦋0⦌) (rTopVertex X) =
      (simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion).app (op ⦋0⦌)
        (simplicialNerveVertex X) :=
    ConcreteCategory.congr_hom (congr_app rTopNerveIso_hom_ι (op ⦋0⦌)) (simplicialNerveVertex X)
  rw [h]
  exact coherentNerveVertexEquiv_eval (C := catInfinitySimplicial.{u + 1}) _

private theorem rTopEdge_ι_edge {X Y : RTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsGeometricMorphism f) : ((rTopEdge hf).map rTop.{u}.ι).edge =
      (simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion).app (op ⦋1⦌)
        (simplicialNerveEdge (RTopStrict.hom hf)).edge :=
  ConcreteCategory.congr_hom (congr_app rTopNerveIso_hom_ι (op ⦋1⦌))
    (simplicialNerveEdge (RTopStrict.hom hf)).edge

private theorem coherentNerveEdgeEquiv_vertex' {C : SmallSimplicialCategory.{u}} {x y : C}
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj C) (h : _ ∧ _)
    (s : (simplicialNerveFunctor.obj C) _⦋1⦌) (hs : SSet.yonedaEquiv f = s)
    (hx : EnrichedFunctor.obj s coherentIntervalSource = x)
    (hy : EnrichedFunctor.obj s coherentIntervalTarget = y) :
    coherentNerveEdgeEquiv x y ⟨f, h⟩ = SSet.unitHomEquiv _ (eHomEquiv SSet.{u}
      (thickenedIntervalPath.{u}) ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap s hx hy) := by
  subst hs hx hy
  rw [coherentNerveEdgeEquiv_apply]
  have hs : Subsingleton
      (𝟙_ SSet.{u} ⟶ (coherentIntervalSource.{u} ⟶[SSet.{u}] coherentIntervalTarget)) :=
    ⟨fun a b ↦ (cancel_mono coherentIntervalPathIso.inv).1
      (CartesianMonoidalCategory.toUnit_unique _ _)⟩
  exact congrArg (fun g ↦ SSet.unitHomEquiv _ (g ≫ _)) (hs.elim _ _)

private theorem homMap_inclusion' {C : SmallSimplicialCategory.{u}} (S : SimplicialSubcategory C)
    (s : (simplicialNerveFunctor.obj S.toSimplicialCategory) _⦋1⦌)
    (g : 𝟙_ SSet.{u} ⟶ (coherentIntervalSource.{u} ⟶[SSet.{u}] coherentIntervalTarget)) :
    g ≫ LeanFormalizations.Quasicategories.RightMappingComparison.homMap
        ((simplicialNerveFunctor.map S.inclusion).app (op ⦋1⦌) s) rfl rfl =
      (g ≫ EnrichedFunctor.map s coherentIntervalSource coherentIntervalTarget) ≫
        S.inclusion.map (EnrichedFunctor.obj s coherentIntervalSource)
          (EnrichedFunctor.obj s coherentIntervalTarget) :=
  (congrArg (g ≫ ·) (Category.comp_id _)).trans (Category.assoc _ _ _).symm

private theorem rTopEdge_yonedaEquiv_symm {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) :
    SSet.yonedaEquiv.symm
        (rTopEdge (X := RTopStrict.of φ.sourceTopos) (Y := RTopStrict.of φ.targetTopos)
          (isGeometricMorphism_of_geometricMorphism φ)).edge =
      geometricMorphismEdge φ := by
  let X' := RTopStrict.of φ.sourceTopos
  let Y' := RTopStrict.of φ.targetTopos
  let hf := isGeometricMorphism_of_geometricMorphism φ
  let e := rTopEdge (X := X') (Y := Y') hf
  apply (cancel_mono rTop.{u}.ι).1
  rw [geometricMorphismEdge_ι]
  have heι : SSet.yonedaEquiv.symm e.edge ≫ rTop.{u}.ι =
      SSet.yonedaEquiv.symm (e.map rTop.{u}.ι).edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  rw [heι]
  have hprop :
      coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} (SSet.yonedaEquiv
        (SSet.stdSimplex.map (SimplexCategory.δ 1) ≫
          SSet.yonedaEquiv.symm (e.map rTop.{u}.ι).edge)) = X'.val ∧
      coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} (SSet.yonedaEquiv
        (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫
          SSet.yonedaEquiv.symm (e.map rTop.{u}.ι).edge)) = Y'.val := by
    rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact ⟨(congrArg _ (e.map rTop.{u}.ι).src_eq).trans (vertexEquiv_rTopVertex X'),
      (congrArg _ (e.map rTop.{u}.ι).tgt_eq).trans (vertexEquiv_rTopVertex Y')⟩
  let ce : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from X'.val) Y'.val :=
    ⟨SSet.yonedaEquiv.symm (e.map rTop.{u}.ι).edge, hprop⟩
  have hfun : catInfinity.edgeEquiv X'.val Y'.val ce = φ.pushforward := by
    rw [catInfinity.edgeEquiv, Equiv.trans_apply]
    have h₀ := coherentNerveEdgeEquiv_vertex' (C := catInfinitySimplicial.{u + 1})
      (SSet.yonedaEquiv.symm (e.map rTop.{u}.ι).edge) hprop _
      ((Equiv.apply_symm_apply _ _).trans (rTopEdge_ι_edge hf)) rfl rfl
    have hthick : eHomEquiv SSet.{u + 2} (thickenedIntervalPath.{u + 2}) ≫ EnrichedFunctor.map
        (show EnrichedFunctor SSet.{u + 2} _ _ from
          (simplicialNerveEdge (RTopStrict.hom (X := X') (Y := Y') hf)).edge)
          coherentIntervalSource coherentIntervalTarget =
        rTopArrow (X := X') (Y := Y') hf := by
      refine (eHomEquiv_thickeningFunctorHom (C := RTopStrict.{u}) _ _).symm.trans ?_
      refine Eq.trans ?_ (RTopStrict.eHomEquiv_hom hf)
      exact congrArg (eHomEquiv SSet.{u + 2})
        (simplicialNerveEdgeHom_ordinaryToSimplicialNerve (RTopStrict.hom (X := X') (Y := Y') hf))
    have h₂ := (congrArg (· ≫ rTopSubcategory.{u}.inclusion.map X' Y') hthick).trans (rTopArrow_ι hf)
    have h₃ := h₀.trans (congrArg (SSet.unitHomEquiv _)
      ((homMap_inclusion' rTopSubcategory.{u} _ _).trans h₂))
    rw [h₃]
    exact (catInfinity.homVertexEquiv X'.val Y'.val).apply_symm_apply φ.pushforward
  have heq : ce = (catInfinity.edgeEquiv X'.val Y'.val).symm φ.pushforward :=
    (catInfinity.edgeEquiv X'.val Y'.val).symm_apply_eq.2 hfun.symm |>.symm
  exact congrArg Subtype.val heq

/-- A strictly commutative square of ∞-topoi and direct image functors, as a square in `rTop.{u}`. -/
def rTopSquare {A B C D : RTopStrict.{u}} {top : A.val.1 ⟶ B.val.1} {left : A.val.1 ⟶ C.val.1}
    {right : B.val.1 ⟶ D.val.1} {bot : C.val.1 ⟶ D.val.1}
    (htop : IsGeometricMorphism top) (hleft : IsGeometricMorphism left)
    (hright : IsGeometricMorphism right) (hbot : IsGeometricMorphism bot)
    (w : top ≫ right = left ≫ bot) : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (rTop.{u} : SSet.{u + 2}) :=
  (squareIsoNerve.hom ≫ nerveMap (commSquareDiagram (RTopStrict.hom htop) (RTopStrict.hom hleft)
    (RTopStrict.hom hright) (RTopStrict.hom hbot) (by
      rw [RTopStrict.hom_comp, RTopStrict.hom_comp]
      simp only [w])) ≫ ordinaryToSimplicialNerve RTopStrict.{u}) ≫ rTopNerveIso.hom

/-- The four boundary edges of `rTopSquare` for four `GeometricMorphism`s. -/
theorem rTopSquare_edges {A B C D : SSet.{u + 1}}
    (top : GeometricMorphism.{u, u + 1} A B) (left : GeometricMorphism.{u, u + 1} A C)
    (right : GeometricMorphism.{u, u + 1} B D) (bot : GeometricMorphism.{u, u + 1} C D)
    (w : top.pushforward ≫ right.pushforward = left.pushforward ≫ bot.pushforward) :
    let σ := rTopSquare (A := RTopStrict.of top.sourceTopos) (B := RTopStrict.of top.targetTopos)
      (C := RTopStrict.of left.targetTopos) (D := RTopStrict.of right.targetTopos)
      (isGeometricMorphism_of_geometricMorphism top)
      (isGeometricMorphism_of_geometricMorphism left)
      (isGeometricMorphism_of_geometricMorphism right)
      (isGeometricMorphism_of_geometricMorphism bot) w
    squareTopEdge σ = geometricMorphismEdge top ∧
    squareBottomEdge σ = geometricMorphismEdge bot ∧
    squareLeftEdge σ = geometricMorphismEdge left ∧
    squareRightEdge σ = geometricMorphismEdge right := by
  intro σ
  have key {T M N : SSet.{u + 2}} {a b : M _⦋0⦌} {e : Edge a b} {t : (Δ[1] : SSet.{u + 2}) ⟶ T}
      {s : T ⟶ M} (h : SSet.yonedaEquiv.symm e.edge = t ≫ s) (F : M ⟶ N) :
      SSet.yonedaEquiv.symm (e.map F).edge = t ≫ s ≫ F := by
    rw [← Category.assoc, ← h, SSet.yonedaEquiv_symm_comp]
    rfl
  have h := isSquareWithSides_commSquareDiagram (C := RTopStrict.{u})
    (fst := RTopStrict.hom (X := RTopStrict.of top.sourceTopos) (Y := RTopStrict.of top.targetTopos)
      (isGeometricMorphism_of_geometricMorphism top))
    (snd := RTopStrict.hom (X := RTopStrict.of top.sourceTopos) (Y := RTopStrict.of left.targetTopos)
      (isGeometricMorphism_of_geometricMorphism left))
    (f := RTopStrict.hom (X := RTopStrict.of top.targetTopos) (Y := RTopStrict.of right.targetTopos)
      (isGeometricMorphism_of_geometricMorphism right))
    (g := RTopStrict.hom (X := RTopStrict.of left.targetTopos) (Y := RTopStrict.of right.targetTopos)
      (isGeometricMorphism_of_geometricMorphism bot))
    (by rw [RTopStrict.hom_comp, RTopStrict.hom_comp]; simp only [w])
  exact ⟨(key h.left rTopNerveIso.hom).symm.trans (rTopEdge_yonedaEquiv_symm top),
    (key h.right rTopNerveIso.hom).symm.trans (rTopEdge_yonedaEquiv_symm bot),
    (key h.top rTopNerveIso.hom).symm.trans (rTopEdge_yonedaEquiv_symm left),
    (key h.bottom rTopNerveIso.hom).symm.trans (rTopEdge_yonedaEquiv_symm right)⟩

private theorem fibration_of_iso {K L K' L' : SSet.{u}} {p : K ⟶ L} {p' : K' ⟶ L'} (e : K' ≅ K)
    (e' : L' ≅ L) (h : p' ≫ e'.hom = e.hom ≫ p) (hp : Fibration p) : Fibration p' := by
  have h' : p' = e.hom ≫ p ≫ e'.inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h']
  infer_instance

private theorem isPullback_of_isos {C : Type*} [Category* C] {Q K L M K' L' M' : C}
    {q₁ : Q ⟶ K'} {q₂ : Q ⟶ L'} {a : K ⟶ M} {b : L ⟶ M} {a' : K' ⟶ M'} {b' : L' ⟶ M'}
    (h : IsPullback q₁ q₂ a' b') (eK : K ≅ K') (eL : L ≅ L') (eM : M ≅ M')
    (ha : a ≫ eM.hom = eK.hom ≫ a') (hb : b ≫ eM.hom = eL.hom ≫ b') :
    IsPullback (q₁ ≫ eK.inv) (q₂ ≫ eL.inv) a b := by
  refine .of_iso h (Iso.refl _) eK.symm eL.symm eM.symm ?_ ?_ ?_ ?_
  · simp
  · simp
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, ha, Iso.inv_hom_id_assoc]
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hb, Iso.inv_hom_id_assoc]

private theorem isPullback_uliftFunctor {P K L M : SSet.{u}} {f : P ⟶ K} {g : P ⟶ L} {a : K ⟶ M}
    {b : L ⟶ M} (h : IsPullback f g a b) :
    IsPullback ((SSet.uliftFunctor.{u + 1, u}).map f) ((SSet.uliftFunctor.{u + 1, u}).map g)
      ((SSet.uliftFunctor.{u + 1, u}).map a) ((SSet.uliftFunctor.{u + 1, u}).map b) := by
  have : CategoryTheory.Limits.PreservesFiniteLimits (SSet.uliftFunctor.{u + 1, u}) := by
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  exact h.map _

private theorem hasSimplicialHomotopyInverse_iso_ulift {H : SSet.{u + 1}} {H' Q : SSet.{u}}
    (hH : H.KanComplex) (e : H ≅ (SSet.uliftFunctor.{u + 1, u}).obj H') [H'.KanComplex]
    [Q.KanComplex] {c : H' ⟶ Q} (hc : HasSimplicialHomotopyInverse c) :
    HasSimplicialHomotopyInverse (e.hom ≫ (SSet.uliftFunctor.{u + 1, u}).map c) :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_uliftFunctor_map
        ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hc)))

private theorem isLimitDiagram_square_of_eq' (H : SquarePoset.{u} ⥤ SSet.{u})
    (hH : ∀ a, (H.obj a).KanComplex)
    {f₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩} {f₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩}
    {g₁ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩} {g₂ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩}
    {p : H.obj ⟨(1, 0)⟩ ⟶ H.obj ⟨(1, 1)⟩} {q : H.obj ⟨(0, 1)⟩ ⟶ H.obj ⟨(1, 1)⟩}
    (hp : H.map g₁ = p) (hq : H.map g₂ = q) (hg : Fibration p) (c : H.obj ⟨(0, 0)⟩ ⟶ pullback p q)
    (hc : HasSimplicialHomotopyInverse c) (h₁ : c ≫ pullback.fst _ _ = H.map f₁)
    (h₂ : c ≫ pullback.snd _ _ = H.map f₂) :
    IsLimitDiagram (strictKanCone squareConeChart.{u} H hH) := by
  subst hp hq
  exact isLimitDiagram_strictKanCone_square_of_homotopyPullback H hH f₁ f₂ g₁ g₂ hg c hc h₁ h₂

private theorem exists_map_pullback' {H K L M Q : SSet.{u}} {p : K ⟶ M} {q : L ⟶ M} {q₁ : Q ⟶ K}
    {q₂ : Q ⟶ L} (hQ : IsPullback q₁ q₂ p q) {c : H ⟶ Q} (hc : HasSimplicialHomotopyInverse c)
    {h : H ⟶ K} {k : H ⟶ L} (h₁ : c ≫ q₁ = h) (h₂ : c ≫ q₂ = k) :
    ∃ c : H ⟶ pullback p q, HasSimplicialHomotopyInverse c ∧ c ≫ pullback.fst p q = h ∧
      c ≫ pullback.snd p q = k := by
  refine ⟨c ≫ hQ.isoPullback.hom, ?_, by rw [Category.assoc, hQ.isoPullback_hom_fst, h₁],
    by rw [Category.assoc, hQ.isoPullback_hom_snd, h₂]⟩
  obtain ⟨t, ⟨H₁⟩, ⟨H₂⟩⟩ := hc
  refine ⟨hQ.isoPullback.inv ≫ t, ?_, ?_⟩
  · rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact ⟨H₁⟩
  · obtain ⟨K⟩ := LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_postcomp H₂
      hQ.isoPullback.hom
    obtain ⟨L⟩ := LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_precomp
      hQ.isoPullback.inv K
    have e₁ : (hQ.isoPullback.inv ≫ t) ≫ c ≫ hQ.isoPullback.hom =
        hQ.isoPullback.inv ≫ (t ≫ c) ≫ hQ.isoPullback.hom := by simp only [Category.assoc]
    have e₂ : 𝟙 (pullback p q) = hQ.isoPullback.inv ≫ 𝟙 Q ≫ hQ.isoPullback.hom := by simp
    rw [e₁, e₂]
    exact ⟨L⟩

private theorem comp_of_isos' {C : Type*} [Category* C] {H H' Q K K' : C} {c : H' ⟶ Q}
    {q : Q ⟶ K'} {k : H ⟶ K} {k' : H' ⟶ K'} (eH : H ≅ H') (eK : K ≅ K')
    (hk : k ≫ eK.hom = eH.hom ≫ k') (hc : c ≫ q = k') : (eH.hom ≫ c) ≫ q ≫ eK.inv = k := by
  rw [Category.assoc, ← Category.assoc c, hc, ← Category.assoc, ← hk, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private theorem isPullbackSquare_rTopSquare_step {A B C D : RTopStrict.{u}}
    {top : A.val.1 ⟶ B.val.1} {left : A.val.1 ⟶ C.val.1}
    {right : B.val.1 ⟶ D.val.1} {bot : C.val.1 ⟶ D.val.1}
    (htop : IsGeometricMorphism top) (hleft : IsGeometricMorphism left)
    (hright : IsGeometricMorphism right) (hbot : IsGeometricMorphism bot)
    (w : top ≫ right = left ≫ bot)
    (Z : RTopStrict.{u})
    (hfibZ : Fibration (geometricMorphismCorePostcomp Z.val.1 hright))
    (c : geometricMorphismCore Z.val.1 A.val.1 ⟶
        pullback (geometricMorphismCorePostcomp Z.val.1 hright)
          (geometricMorphismCorePostcomp Z.val.1 hbot))
    (hc : HasSimplicialHomotopyInverse c)
    (h₁ : c ≫ pullback.fst _ _ = geometricMorphismCorePostcomp Z.val.1 htop)
    (h₂ : c ≫ pullback.snd _ _ = geometricMorphismCorePostcomp Z.val.1 hleft) :
    let F := commSquareDiagram (RTopStrict.hom htop) (RTopStrict.hom hleft)
      (RTopStrict.hom hright) (RTopStrict.hom hbot) (by
        rw [RTopStrict.hom_comp, RTopStrict.hom_comp]; simp only [w])
    IsLimitDiagram (strictKanCone squareConeChart.{u + 2}
      (enrichedDiagramHomFunctor rTopSimplicial.{u} F Z)
      (fun d ↦ kanComplex_rTopSimplicial_hom Z (F.obj d))) := by
  intro F
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let f₁ : (⟨(0, 0)⟩ : SquarePoset.{u + 2}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let f₂ : (⟨(0, 0)⟩ : SquarePoset.{u + 2}) ⟶ ⟨(0, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let g₁ : (⟨(1, 0)⟩ : SquarePoset.{u + 2}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let g₂ : (⟨(0, 1)⟩ : SquarePoset.{u + 2}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let H := enrichedDiagramHomFunctor rTopSimplicial.{u} F Z
  have e₁ : H.map g₁ = eHomWhiskerLeft SSet.{u + 2} Z (RTopStrict.hom hright) :=
    congrArg (eHomWhiskerLeft SSet.{u + 2} Z) (commSquareDiagram_map₃ _ _ _ _ _ g₁)
  have e₂ : H.map g₂ = eHomWhiskerLeft SSet.{u + 2} Z (RTopStrict.hom hbot) :=
    congrArg (eHomWhiskerLeft SSet.{u + 2} Z) (commSquareDiagram_map₄ _ _ _ _ _ g₂)
  have e₃ : H.map f₁ = eHomWhiskerLeft SSet.{u + 2} Z (RTopStrict.hom htop) :=
    congrArg (eHomWhiskerLeft SSet.{u + 2} Z) (commSquareDiagram_map₁ _ _ _ _ _ f₁)
  have e₄ : H.map f₂ = eHomWhiskerLeft SSet.{u + 2} Z (RTopStrict.hom hleft) :=
    congrArg (eHomWhiskerLeft SSet.{u + 2} Z) (commSquareDiagram_map₂ _ _ _ _ _ f₂)
  have hfib' : Fibration (eHomWhiskerLeft SSet.{u + 2} Z (RTopStrict.hom hright)) :=
    fibration_of_iso (rTopHomIso Z B) (rTopHomIso Z D)
      (RTopStrict.eHomWhiskerLeft_hom Z hright)
      (SplitUniverseQuillen.fibration_ulift.{u + 1, u + 2}
        (geometricMorphismCorePostcomp Z.val.1 hright))
  have := A.val.2; have := B.val.2; have := C.val.2; have := D.val.2
  have : ((ihom Z.val.1).obj A.val.1).Quasicategory := quasicategory_ihom _ _
  have : ((ihom Z.val.1).obj B.val.1).Quasicategory := quasicategory_ihom _ _
  have : ((ihom Z.val.1).obj C.val.1).Quasicategory := quasicategory_ihom _ _
  have : ((ihom Z.val.1).obj D.val.1).Quasicategory := quasicategory_ihom _ _
  have : (geometricMorphisms Z.val.1 A.val.1 : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (geometricMorphisms Z.val.1 B.val.1 : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (geometricMorphisms Z.val.1 C.val.1 : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (geometricMorphisms Z.val.1 D.val.1 : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (geometricMorphismCore Z.val.1 A.val.1).KanComplex := equivalenceCore_kanComplex _
  have : (geometricMorphismCore Z.val.1 B.val.1).KanComplex := equivalenceCore_kanComplex _
  have : (geometricMorphismCore Z.val.1 C.val.1).KanComplex := equivalenceCore_kanComplex _
  have : (geometricMorphismCore Z.val.1 D.val.1).KanComplex := equivalenceCore_kanComplex _
  have : Fibration (pullback.snd (geometricMorphismCorePostcomp Z.val.1 hright)
      (geometricMorphismCorePostcomp Z.val.1 hbot)) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      (SSet.modelCategoryQuillen.J.rlp.pullback_snd _ _
        ((SSet.modelCategoryQuillen.fibration_iff _).1 hfibZ))
  have : (pullback (geometricMorphismCorePostcomp Z.val.1 hright)
      (geometricMorphismCorePostcomp Z.val.1 hbot)).KanComplex :=
    isFibrant_of_fibration (pullback.snd _ _)
  have hQ := isPullback_of_isos (isPullback_uliftFunctor (.of_hasPullback
      (geometricMorphismCorePostcomp Z.val.1 hright)
      (geometricMorphismCorePostcomp Z.val.1 hbot)))
    (rTopHomIso Z B) (rTopHomIso Z C) (rTopHomIso Z D)
    (RTopStrict.eHomWhiskerLeft_hom Z hright)
    (RTopStrict.eHomWhiskerLeft_hom Z hbot)
  have hc' : HasSimplicialHomotopyInverse ((rTopHomIso Z A).hom ≫ L.map c) :=
    hasSimplicialHomotopyInverse_iso_ulift (kanComplex_rTopSimplicial_hom Z A) _ hc
  have h₁' := comp_of_isos' (rTopHomIso Z A) (rTopHomIso Z B)
    (RTopStrict.eHomWhiskerLeft_hom Z htop) ((L.map_comp _ _).symm.trans (congrArg L.map h₁))
  have h₂' := comp_of_isos' (rTopHomIso Z A) (rTopHomIso Z C)
    (RTopStrict.eHomWhiskerLeft_hom Z hleft) ((L.map_comp _ _).symm.trans (congrArg L.map h₂))
  obtain ⟨c'', hc'', hc₁'', hc₂''⟩ := exists_map_pullback' hQ hc' h₁' h₂'
  exact isLimitDiagram_square_of_eq' H _ e₁ e₂ hfib' c'' hc'' (hc₁''.trans e₃.symm)
    (hc₂''.trans e₄.symm)

/-- **Strict pullback squares in `rTop.{u}`.** -/
theorem isPullbackSquare_rTopSquare {A B C D : RTopStrict.{u}}
    {top : A.val.1 ⟶ B.val.1} {left : A.val.1 ⟶ C.val.1}
    {right : B.val.1 ⟶ D.val.1} {bot : C.val.1 ⟶ D.val.1}
    (htop : IsGeometricMorphism top) (hleft : IsGeometricMorphism left)
    (hright : IsGeometricMorphism right) (hbot : IsGeometricMorphism bot)
    (w : top ≫ right = left ≫ bot)
    (hfib : ∀ {Z : SSet.{u + 1}}, IsInfinityTopos.{u, u + 1} Z →
      Fibration (geometricMorphismCorePostcomp Z hright))
    (hpb : ∀ {Z : SSet.{u + 1}}, IsInfinityTopos.{u, u + 1} Z →
      ∃ c : geometricMorphismCore Z A.val.1 ⟶
          pullback (geometricMorphismCorePostcomp Z hright) (geometricMorphismCorePostcomp Z hbot),
        HasSimplicialHomotopyInverse c ∧
        c ≫ pullback.fst _ _ = geometricMorphismCorePostcomp Z htop ∧
        c ≫ pullback.snd _ _ = geometricMorphismCorePostcomp Z hleft) :
    IsPullbackSquare (rTopSquare htop hleft hright hbot w) := by
  have : (simplicialNerveFunctor.obj rTopSimplicial.{u}).Quasicategory :=
    @SimplicialNerve.quasicategory RTopStrict.{u} _ _ kanComplex_rTopSimplicial_hom
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  have he : SimplicialMap.IsCategoricalEquivalence rTopNerveIso.{u}.hom :=
    .of_categoricalEquivalences _ (MorphismProperty.of_isIso _ _)
  let F := commSquareDiagram (RTopStrict.hom htop) (RTopStrict.hom hleft)
    (RTopStrict.hom hright) (RTopStrict.hom hbot) (by
      rw [RTopStrict.hom_comp, RTopStrict.hom_comp]; simp only [w])
  change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫
    (squareIsoNerve.hom ≫ nerveMap F ≫ ordinaryToSimplicialNerve RTopStrict.{u}) ≫
      rTopNerveIso.{u}.hom)
  have hchart : horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom = squareConeChart := rfl
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hchart]
  refine (isLimitDiagram_comp_iff_of_isCategoricalEquivalence he _).2 ?_
  rw [Category.assoc]
  refine isLimitDiagram_strictCoherentCone_of_strictKanCone kanComplex_rTopSimplicial_hom F _
    fun Z ↦ ?_
  obtain ⟨c, hc, h₁, h₂⟩ := hpb Z.property
  exact isPullbackSquare_rTopSquare_step htop hleft hright hbot w Z (hfib Z.property) c hc h₁ h₂

/-! ### Section 3: Kan fibration property of evaluation on `geometricMorphismCore` -/

/-- Restricting a Kan fibration between Kan complexes to full subcomplexes closed under edges
yields a Kan fibration. -/
theorem fibration_subcomplex_of_connected {E B : SSet.{u}}
    (E₀ : E.Subcomplex) (B₀ : B.Subcomplex)
    {p : E ⟶ B} [hp : Fibration p]
    (hE₀_full : ∀ {n : ℕ} (x : E _⦋n⦌),
      (∀ i : Fin (n + 1), E.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x ∈ E₀.obj (op ⦋0⦌)) →
        x ∈ E₀.obj (op ⦋n⦌))
    (hE₀_edge : ∀ (e : E _⦋1⦌),
      (E.δ 1 e ∈ E₀.obj (op ⦋0⦌) ∨ E.δ 0 e ∈ E₀.obj (op ⦋0⦌)) →
        E.δ 1 e ∈ E₀.obj (op ⦋0⦌) ∧ E.δ 0 e ∈ E₀.obj (op ⦋0⦌))
    {p₀ : (E₀ : SSet.{u}) ⟶ (B₀ : SSet.{u})}
    (hp₀ : p₀ ≫ B₀.ι = E₀.ι ≫ p) :
    Fibration p₀ := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  rintro _ _ _ hJ
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hJ
  obtain ⟨n, ⟨i⟩⟩ := hJ
  refine ⟨fun {f g} sq ↦ ⟨?_⟩⟩
  have sq' : CommSq (f ≫ E₀.ι) (horn (n + 1) i).ι p (g ≫ B₀.ι) :=
    ⟨by rw [Category.assoc, ← hp₀, ← Category.assoc, sq.w, Category.assoc]⟩
  have hrlp : HasLiftingProperty (horn.{u} (n + 1) i).ι p :=
    ((SSet.modelCategoryQuillen.fibration_iff p).1 hp) _
      (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) i)
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (hrlp.sq_hasLift sq').exists_lift
  have hmem : SSet.yonedaEquiv l ∈ E₀.obj (op ⦋n + 1⦌) := by
    apply hE₀_full
    intro v
    by_cases hne : (n + 1) = 1
    · obtain rfl : n = 0 := by omega
      have hδ1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by
        ext k; fin_cases k; rfl
      have hδ0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by
        ext k; fin_cases k; rfl
      have h0 : E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
          (SSet.yonedaEquiv l) ∈ E₀.obj (op ⦋0⦌) := by
        let j : Fin 2 := if i = 0 then 1 else 0
        have hj : j ≠ i := by fin_cases i <;> decide
        have hmem_horn : stdSimplex.obj₀Equiv.symm i ∈ (horn.{u} 1 i).obj (op ⦋0⦌) := by
          rw [SSet.mem_horn_iff_notMem_range]
          refine ⟨j, hj, ?_⟩
          rintro ⟨t, ht⟩
          have ht0 : t = 0 := Fin.eq_zero t
          subst ht0
          exact hj ht.symm
        have heq := (ConcreteCategory.congr_hom (congr_app hl₁ (op ⦋0⦌)) ⟨_, hmem_horn⟩).symm
        change (E₀.ι.app (op ⦋0⦌) (f.app (op ⦋0⦌) ⟨_, hmem_horn⟩)) =
          l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) at heq
        have hv' : l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
            E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (SSet.yonedaEquiv l) := by
          rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
          rfl
        rw [← hv', ← heq]
        exact (f.app (op ⦋0⦌) ⟨_, hmem_horn⟩).2
      have hboth : E.δ 1 (SSet.yonedaEquiv l) ∈ E₀.obj (op ⦋0⦌) ∧
          E.δ 0 (SSet.yonedaEquiv l) ∈ E₀.obj (op ⦋0⦌) := by
        apply hE₀_edge
        fin_cases i
        · left
          change E.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv l) ∈ E₀.obj (op ⦋0⦌)
          rw [← hδ1]; exact h0
        · right
          change E.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv l) ∈ E₀.obj (op ⦋0⦌)
          rw [← hδ0]; exact h0
      fin_cases v
      · change E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (SSet.yonedaEquiv l) ∈ E₀.obj (op ⦋0⦌)
        rw [hδ1]; exact hboth.1
      · change E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (SSet.yonedaEquiv l) ∈ E₀.obj (op ⦋0⦌)
        rw [hδ0]; exact hboth.2
    · have hmem_horn : stdSimplex.obj₀Equiv.symm v ∈ (horn.{u} (n + 1) i).obj (op ⦋0⦌) := by
        rw [horn_obj_eq_univ i 0 (by omega)]
        trivial
      have heq := (ConcreteCategory.congr_hom (congr_app hl₁ (op ⦋0⦌)) ⟨_, hmem_horn⟩).symm
      change (E₀.ι.app (op ⦋0⦌) (f.app (op ⦋0⦌) ⟨_, hmem_horn⟩)) =
        l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm v) at heq
      have hv' : l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm v) =
          E.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ v).op (SSet.yonedaEquiv l) := by
        rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
        rfl
      rw [← hv', ← heq]
      exact (f.app (op ⦋0⦌) ⟨_, hmem_horn⟩).2
  have hrange : Subcomplex.range l ≤ E₀ := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact hmem
  exact ⟨⟨Subcomplex.lift l hrange,
    (cancel_mono E₀.ι).1 (by rw [Category.assoc, Subcomplex.lift_ι, hl₁]),
    (cancel_mono B₀.ι).1 (by rw [Category.assoc, hp₀, ← Category.assoc, Subcomplex.lift_ι, hl₂])⟩⟩

private theorem isIso_evalAtVertex_stdSimplexZero (X : SSet.{u}) :
    IsIso (evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) X) := by
  let invMap : X ⟶ (ihom (Δ[0] : SSet.{u})).obj X := diagonalFunctor (Δ[0] : SSet.{u}) X
  refine ⟨invMap, ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left]
    dsimp only [invMap, diagonalFunctor]
    rw [uncurry_curry]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
    have ha : a = stdSimplex.const 0 0 d := by
      obtain ⟨n⟩ := d
      exact SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
    subst ha
    rfl
  · exact diagonalFunctor_comp_evalAtVertex (Δ[0] : SSet.{u}) X _

/-- `evalAtVertex k X : (ihom K).obj X ⟶ X` is an isofibration of quasicategories. -/
theorem quasicategoryIsofibrations_evalAtVertex {K X : SSet.{u}} [X.Quasicategory]
    (k : K _⦋0⦌) : SSet.quasicategoryIsofibrations (evalAtVertex k X) := by
  have hmono : Mono (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro a b _
    obtain ⟨n⟩ := d
    exact SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hpre : SSet.quasicategoryIsofibrations
      ((MonoidalClosed.pre (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)).app X) :=
    quasicategoryIsofibrations_pre_of_mono (SSet.const k) X
  have hev : evalAtVertex k X =
      (MonoidalClosed.pre (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)).app X ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X := by
    rw [pre_app_comp_evalAtVertex]
    exact congrArg (evalAtVertex · X) (by simp)
  rw [hev]
  have hiso : IsIso (evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) X) :=
    isIso_evalAtVertex_stdSimplexZero X
  exact SSet.quasicategoryIsofibrations.comp_mem _ _ hpre
    (SSet.quasicategoryIsofibrations.of_isIso _)

/-- Postcomposition with `evalAtVertex k₀ W` induces a Kan fibration on `geometricMorphismCore`. -/
theorem fibration_geometricMorphismCorePostcomp_evalAtVertex {K W Z : SSet.{u + 1}}
    [W.Quasicategory] [Z.Quasicategory] (k₀ : K _⦋0⦌)
    (hev : IsGeometricMorphism (evalAtVertex k₀ W)) :
    Fibration (geometricMorphismCorePostcomp Z hev) := by
  have hW : ((ihom K).obj W).Quasicategory := quasicategory_ihom K W
  have h1 : SSet.quasicategoryIsofibrations (evalAtVertex k₀ W) :=
    quasicategoryIsofibrations_evalAtVertex k₀
  have h2 : SSet.quasicategoryIsofibrations ((ihom Z).map (evalAtVertex k₀ W)) :=
    quasicategoryIsofibrations_leibnizCotensor h1
      (Functor.PullbackObjObj.ofIsInitial internalHom (initial.to Z) (evalAtVertex k₀ W)
        initialIsInitial)
  have : ((ihom Z).obj ((ihom K).obj W)).Quasicategory := quasicategory_ihom _ _
  have : ((ihom Z).obj W).Quasicategory := quasicategory_ihom _ _
  have : Fibration (equivalenceCoreMap ((ihom Z).map (evalAtVertex k₀ W))) :=
    fibration_equivalenceCoreMap_of_quasicategoryIsofibrations _ h2
  let E := (equivalenceCore ((ihom Z).obj ((ihom K).obj W)) : SSet.{u + 1})
  let B := (equivalenceCore ((ihom Z).obj W) : SSet.{u + 1})
  let iE : geometricMorphismCore Z ((ihom K).obj W) ⟶ E :=
    equivalenceCoreMap (geometricMorphisms Z ((ihom K).obj W)).ι
  let iB : geometricMorphismCore Z W ⟶ B :=
    equivalenceCoreMap (geometricMorphisms Z W).ι
  have hiE : Mono iE := by
    have : Mono (iE ≫ (equivalenceCore ((ihom Z).obj ((ihom K).obj W))).ι) := by
      dsimp only [iE]; rw [equivalenceCoreMap_ι]; exact mono_comp _ _
    exact mono_of_mono iE (equivalenceCore _).ι
  have hiB : Mono iB := by
    have : Mono (iB ≫ (equivalenceCore ((ihom Z).obj W)).ι) := by
      dsimp only [iB]; rw [equivalenceCoreMap_ι]; exact mono_comp _ _
    exact mono_of_mono iB (equivalenceCore _).ι
  let eE : geometricMorphismCore Z ((ihom K).obj W) ≅ (Subcomplex.range iE : SSet.{u + 1}) :=
    asIso (Subcomplex.toRange iE)
  let eB : geometricMorphismCore Z W ≅ (Subcomplex.range iB : SSet.{u + 1}) :=
    asIso (Subcomplex.toRange iB)
  have hcomm : geometricMorphismCorePostcomp Z hev ≫ iB =
      iE ≫ equivalenceCoreMap ((ihom Z).map (evalAtVertex k₀ W)) := by
    apply (cancel_mono (equivalenceCore ((ihom Z).obj W)).ι).1
    rw [Category.assoc, Category.assoc, equivalenceCoreMap_ι]
    dsimp only [iB, iE, geometricMorphismCorePostcomp]
    rw [equivalenceCoreMap_ι, ← Category.assoc, equivalenceCoreMap_ι, ← Category.assoc,
      equivalenceCoreMap_ι, Category.assoc, Category.assoc, geometricMorphismsPostcomp_ι]
  have hsq : (eE.inv ≫ geometricMorphismCorePostcomp Z hev ≫ eB.hom) ≫ (Subcomplex.range iB).ι =
      (Subcomplex.range iE).ι ≫ equivalenceCoreMap ((ihom Z).map (evalAtVertex k₀ W)) := by
    rw [Category.assoc, Category.assoc, Iso.inv_comp_eq]
    dsimp only [eE, eB]
    rw [asIso_hom, asIso_hom, Subcomplex.toRange_ι, ← Category.assoc, Subcomplex.toRange_ι, hcomm]
  have hmemE : ∀ {n : SimplexCategoryᵒᵖ} (x : E.obj n),
      x ∈ (Subcomplex.range iE).obj n ↔ x.val ∈ (geometricMorphisms Z ((ihom K).obj W)).obj n := by
    intro n x
    constructor
    · rintro ⟨y, rfl⟩; exact y.val.property
    · intro hx
      have : (geometricMorphisms Z ((ihom K).obj W) : SSet.{u + 1}).Quasicategory :=
        fullSubcategory_quasicategory _
      refine ⟨⟨⟨x.val, hx⟩, fun θ ↦ ?_⟩, rfl⟩
      refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
      refine SliceClassification.isIso_homMk_of_fullSubcategory_ι ⟨_, rfl⟩ _ ?_
      exact (isIso_homMk_iff_nonempty_invStruct _).2 (x.property θ)
  have hfib' : Fibration (eE.inv ≫ geometricMorphismCorePostcomp Z hev ≫ eB.hom) := by
    refine fibration_subcomplex_of_connected (Subcomplex.range iE) (Subcomplex.range iB)
      (p := equivalenceCoreMap ((ihom Z).map (evalAtVertex k₀ W))) ?_ ?_ hsq
    · intro n x hx
      rw [hmemE]
      intro α
      rw [SimplexCategory.eq_const_of_zero α]
      exact (mem_fullSubcategory_obj_zero _ _).1 ((hmemE _).1 (hx (α.toOrderHom 0)))
    · intro e he
      have hEdge : AreHomotopic
          ((functionSpaceVertexEquiv Z ((ihom K).obj W)).symm (E.δ 1 e).val)
          ((functionSpaceVertexEquiv Z ((ihom K).obj W)).symm (E.δ 0 e).val) := by
        refine (areHomotopic_iff_exists_equivalenceEdge _ _).2 ⟨e.val, ?_, ?_, ?_⟩
        · exact (Equiv.apply_symm_apply _ _).symm
        · exact (Equiv.apply_symm_apply _ _).symm
        · exact (isGreatest_equivalences_equivalenceCore ((ihom Z).obj ((ihom K).obj W))).1 e
      have hiff : (E.δ 1 e) ∈ (Subcomplex.range iE).obj (op ⦋0⦌) ↔
          (E.δ 0 e) ∈ (Subcomplex.range iE).obj (op ⦋0⦌) := by
        rw [hmemE, hmemE, geometricMorphisms, mem_fullSubcategory_obj_zero,
          mem_fullSubcategory_obj_zero]
        exact isGeometricMorphism_iff_of_areHomotopic hEdge
      rcases he with h1 | h0
      · exact ⟨h1, hiff.1 h1⟩
      · exact ⟨hiff.2 h0, h0⟩
  exact fibration_of_iso eE eB (by simp) hfib'

/-! ### Section 4: Initial-vertex evaluation geometric morphisms and global sections -/

private theorem small_op {K : SSet.{u + 1}} [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} K.op := fun ⟨n⟩ ↦ hK (op n)

private theorem isIso_homMk_ofEq_iff' {C : SSet.{u}} {x y x' y' : C _⦋0⦌}
    (e : Edge x y) (hx : x = x') (hy : y = y') :
    IsIso (homMk (e.ofEq hx hy)) ↔ IsIso (homMk e) := by
  subst hx; subst hy; rfl

/-- When `k₀` is initial in a small quasicategory `K`, `diagonalFunctor K X` is left adjoint to
`evalAtVertex k₀ X` for every ∞-topos `X`. -/
theorem isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtVertex {X K : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) [K.Quasicategory] [FunctorToTypes.Small.{u} K]
    {k₀ : K _⦋0⦌} (hk₀ : LeanFormalizations.Quasicategories.IsInitial K k₀) :
    IsQuasicategoryLeftAdjoint (diagonalFunctor K X) (evalAtVertex k₀ X) := by
  let : X.Quasicategory := hX.quasicategory
  let : X.op.Quasicategory := quasicategory_op
  let : K.op.Quasicategory := quasicategory_op
  let x₀ : K.op _⦋0⦌ := opObjEquiv.symm k₀
  have hx₀ : IsFinal K.op x₀ := (isInitial_iff_isFinal_op k₀).1 hk₀
  have htriv : trivialKanFibrations
      (simplicialOvercategoryProjection (SSet.const x₀ : (Δ[0] : SSet.{u + 1}) ⟶ K.op)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection x₀).1 hx₀
  obtain ⟨sec, hsec⟩ := exists_section_of_trivialKanFibrations htriv
  let rPair := simplicialOvercategoryHomEquiv (SSet.const x₀ : (Δ[0] : SSet.{u + 1}) ⟶ K.op)
    K.op sec
  let r : simplicialJoin K.op (Δ[0] : SSet.{u + 1}) ⟶ K.op := rPair.val
  have hr_diag : simplicialRightConeDiagram.app K.op ≫ r = 𝟙 K.op :=
    (simplicialOvercategoryProjection_homEquiv (SSet.const x₀) sec).symm.trans hsec
  have hr_pt : simplicialRightConePoint.app K.op ≫ r = SSet.const x₀ := rPair.property
  have hCof : IsCofinal (SSet.const x₀ : (Δ[0] : SSet.{u + 1}) ⟶ K.op) :=
    isCofinal_of_isRightAnodyne
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 hx₀.rightAnodyneExtensions_point)
  have hr_colim (F : K.op ⟶ X.op) : IsColimitDiagram (r ≫ F) := by
    rw [isColimitDiagram_restrict_iff hCof (r ≫ F)]
    have hwc : IsWeaklyContractible (Δ[0] : SSet.{u + 1}) :=
      isWeaklyContractible_stdSimplex ⦋0⦌
    change IsColimitDiagram (simplicialRightConeFunctor.map (SSet.const x₀) ≫ (r ≫ F))
    rw [isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible hwc
      (SSet.const x₀ ≫ F) (fun e ↦ by
        have he : (SSet.const x₀ ≫ F).app (op ⦋1⦌) e =
            X.op.σ 0 (F.app (op ⦋0⦌) x₀) := by
          change F.app (op ⦋1⦌) (K.op.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀) = _
          have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
            ext k
            have h1 := Fin.eq_zero ((SimplexCategory.Hom.toOrderHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) k)
            have h2 := Fin.eq_zero ((SimplexCategory.Hom.toOrderHom (SimplexCategory.σ (0 : Fin 1))) k)
            rw [h1, h2]
          rw [hσ]
          exact ConcreteCategory.congr_hom (F.naturality (SimplexCategory.σ (0 : Fin 1)).op) x₀
        have hEq : Edge.mk' ((SSet.const x₀ ≫ F).app (op ⦋1⦌) e) =
            (Edge.id (F.app (op ⦋0⦌) x₀)).ofEq
              (by rw [he]; exact (ConcreteCategory.congr_hom
                (SimplicialObject.δ_comp_σ_succ (X := X.op) (i := 0)) _).symm)
              (by rw [he]; exact (ConcreteCategory.congr_hom
                (SimplicialObject.δ_comp_σ_self (X := X.op) (i := 0)) _).symm) := by
          apply Edge.ext
          exact he
        rw [hEq, isIso_homMk_ofEq_iff', HomotopyCategory.homMk_id]
        infer_instance)
      (simplicialRightConeFunctor.map (SSet.const x₀) ≫ r ≫ F)
      (by
        change (simplicialRightConeDiagram.app (Δ[0] : SSet.{u + 1}) ≫
          simplicialRightConeFunctor.map (SSet.const x₀)) ≫ r ≫ F = SSet.const x₀ ≫ F
        rw [← simplicialRightConeDiagram.naturality, Category.assoc, ← Category.assoc _ r,
          hr_diag]
        simp only [Functor.id_obj, Functor.id_map, Category.id_comp])]
    intro e
    let g : simplicialJoin (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ⟶ K.op :=
      simplicialRightConeFunctor.map (SSet.const x₀) ≫ r
    let eK : Edge (g.app (op ⦋0⦌) ((simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]).δ 1 e))
      (g.app (op ⦋0⦌) ((simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]).δ 0 e)) :=
      (Edge.mk' e).map g
    have hv_eq (v : (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) _⦋0⦌) :
        g.app (op ⦋0⦌) v = x₀ := by
      obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective
        ((simplicialJoinStdIso.{u + 1} 0 0).hom.app (op ⦋0⦌) v)
      have hv' : v =
          (simplicialJoinStdIso.{u + 1} 0 0).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) := by
        rw [hj]
        exact (ConcreteCategory.congr_hom (congr_app (simplicialJoinStdIso 0 0).hom_inv_id (op ⦋0⦌))
          v).symm
      rw [hv']
      fin_cases j <;> dsimp only
      · have h0 : (simplicialJoinStdIso.{u + 1} 0 0).inv.app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm ⟨0, by decide⟩) =
            (simplicialRightConeDiagram.app (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) := by
          have hinl := simplicialJoinStdIso_inl.{u + 1} (p := 0) (q := 0)
          have hinv : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫
              (simplicialJoinStdIso.{u + 1} 0 0).inv =
              simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
            rw [← hinl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          exact ConcreteCategory.congr_hom (congr_app hinv (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.symm 0)
        rw [h0]
        change (simplicialRightConeDiagram.app (Δ[0] : SSet.{u + 1}) ≫
          simplicialRightConeFunctor.map (SSet.const x₀) ≫ r).app (op ⦋0⦌) _ = x₀
        rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hr_diag]
        simp only [Functor.id_obj, Functor.id_map, Category.comp_id]
        exact SSet.yonedaEquiv_const x₀
      · have h1 : (simplicialJoinStdIso.{u + 1} 0 0).inv.app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm ⟨1, by decide⟩) =
            (simplicialRightConePoint.app (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) := by
          have hinr := simplicialJoinStdIso_inr.{u + 1} (p := 0) (q := 0)
          have hinv : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫
              (simplicialJoinStdIso.{u + 1} 0 0).inv =
              simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
            rw [← hinr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          exact ConcreteCategory.congr_hom (congr_app hinv (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.symm 0)
        rw [h1]
        have hpt : simplicialRightConePoint.app (Δ[0] : SSet.{u + 1}) ≫
            simplicialRightConeFunctor.map (SSet.const x₀) =
            simplicialRightConePoint.app K.op := by
          rw [← simplicialRightConePoint.naturality]
          simp
        change ((simplicialRightConePoint.app (Δ[0] : SSet.{u + 1}) ≫
          simplicialRightConeFunctor.map (SSet.const x₀)) ≫ r).app (op ⦋0⦌) _ = x₀
        rw [hpt, hr_pt]
        exact SSet.yonedaEquiv_const x₀
    have hsrc : g.app (op ⦋0⦌) ((simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]).δ 1 e) = x₀ :=
      hv_eq _
    have htgt : g.app (op ⦋0⦌) ((simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]).δ 0 e) = x₀ :=
      hv_eq _
    have heK_iso : IsIso (homMk eK) := by
      obtain ⟨t⟩ := (SimplicialMap.isHFinal_of_isFinal hx₀).isTerminal_homotopyCategory
      have heq : homMk (eK.ofEq hsrc htgt) = 𝟙 (HomotopyCategory.mk x₀) :=
        t.hom_ext _ _
      have hi : IsIso (homMk (eK.ofEq hsrc htgt)) := heq ▸ inferInstance
      exact (isIso_homMk_ofEq_iff' eK hsrc htgt).1 hi
    have hmap : IsIso ((mapHomotopyCategory F).map (homMk eK)) :=
      Functor.map_isIso (mapHomotopyCategory F) (homMk eK)
    have hEdgeIso : IsIso (homMk ((eK.map F).ofEq
        ((ConcreteCategory.congr_hom (F.naturality (SimplexCategory.δ 1).op)
            (g.app (op ⦋1⦌) e)).symm.trans
          (congrArg (F.app (op ⦋0⦌))
            (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ 1).op) e).symm)).symm
        ((ConcreteCategory.congr_hom (F.naturality (SimplexCategory.δ 0).op)
            (g.app (op ⦋1⦌) e)).symm.trans
          (congrArg (F.app (op ⦋0⦌))
            (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ 0).op) e).symm)).symm)) :=
      (isIso_homMk_ofEq_iff' _ _ _).2 hmap
    exact hEdgeIso
  let s : functorSimplicialSet K.op X.op ⟶ (colimitDiagrams K.op X.op : SSet.{u + 1}) :=
    Subcomplex.lift ((MonoidalClosed.pre r).app X.op) (by
      rintro ⟨n⟩ x ⟨y, rfl⟩
      refine (mem_colimitDiagrams _).2 fun i ↦ ?_
      have hnat := ConcreteCategory.congr_hom
        (((MonoidalClosed.pre r).app X.op).naturality i.op) y
      change ((MonoidalClosed.pre r).app X.op).app (op ⦋0⦌)
          ((functorSimplicialSet K.op X.op).map i.op y) =
        (functorSimplicialSet (simplicialJoin K.op Δ[0]) X.op).map
          i.op (((MonoidalClosed.pre r).app X.op).app (op n) y) at hnat
      rw [← hnat]
      have hpre (v : (functorSimplicialSet K.op X.op) _⦋0⦌) :
          functorSimplicialSetVertexEquiv (simplicialJoin K.op Δ[0]) X.op
            (((MonoidalClosed.pre r).app X.op).app (op ⦋0⦌) v) =
          r ≫ functorSimplicialSetVertexEquiv K.op X.op v := by
        dsimp only [functorSimplicialSetVertexEquiv, functorSimplicialSetSimplexEquiv,
          Equiv.trans_apply, Iso.homCongr_apply, Iso.trans_inv, tensorIso_inv, Iso.refl_inv,
          Iso.refl_hom, Category.comp_id]
        change (ρ_ _).inv ≫ (_ ◁ _) ≫
            uncurry (SSet.yonedaEquiv.symm (((MonoidalClosed.pre r).app X.op).app (op ⦋0⦌) v)) =
          r ≫ (ρ_ _).inv ≫ (_ ◁ _) ≫ uncurry (SSet.yonedaEquiv.symm v)
        rw [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app,
          ← Category.assoc _ (r ▷ _), whisker_exchange, Category.assoc,
          ← Category.assoc _ (r ▷ _), ← rightUnitor_inv_naturality, Category.assoc]
      rw [hpre]
      exact hr_colim _)
  have hs : s ≫ colimitDiagramRestriction K.op X.op = 𝟙 (functorSimplicialSet K.op X.op) := by
    change Subcomplex.lift ((MonoidalClosed.pre r).app X.op) _ ≫
      (colimitDiagrams K.op X.op).ι ≫ (MonoidalClosed.pre (simplicialJoinInl K.op Δ[0])).app X.op =
        𝟙 _
    rw [← Category.assoc, Subcomplex.lift_ι, ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    change (MonoidalClosed.pre (simplicialRightConeDiagram.app K.op ≫ r)).app X.op = 𝟙 _
    rw [hr_diag, MonoidalClosed.pre_id, NatTrans.id_app]
  have hXop : AdmitsSmallColimits.{u} X.op := by
    intro J _ p
    let : FunctorToTypes.Small.{u} J.op := small_op
    obtain ⟨c, hc, hlim⟩ := hX.exists_smallLimitDiagram
      (opFunctor.map p ≫ (SSet.opEquivalence.counitIso.app X).hom)
    let eJ : J ≅ J.op.op := (SSet.opEquivalence.counitIso.app J).symm
    let c' : simplicialRightCone J ⟶ X.op :=
      simplicialRightConeFunctor.map eJ.hom ≫ (simplicialLeftConeOpIso J.op).inv ≫ opFunctor.map c
    have hc'_base : simplicialRightConeDiagram.app J ≫ c' = p := by
      have h1 : simplicialRightConeDiagram.app J ≫ simplicialRightConeFunctor.map eJ.hom =
          eJ.hom ≫ simplicialRightConeDiagram.app J.op.op :=
        (simplicialRightConeDiagram.naturality eJ.hom).symm
      have h2 : simplicialRightConeDiagram.app J.op.op ≫ (simplicialLeftConeOpIso J.op).inv =
          opFunctor.map (simplicialLeftConeDiagram.app J.op) :=
        simplicialLeftConeOpIso_inv_diagram J.op
      calc simplicialRightConeDiagram.app J ≫
            simplicialRightConeFunctor.map eJ.hom ≫ (simplicialLeftConeOpIso J.op).inv ≫
              opFunctor.map c
          = (simplicialRightConeDiagram.app J ≫ simplicialRightConeFunctor.map eJ.hom) ≫
              (simplicialLeftConeOpIso J.op).inv ≫ opFunctor.map c := (Category.assoc _ _ _).symm
        _ = eJ.hom ≫ (simplicialRightConeDiagram.app J.op.op ≫
              (simplicialLeftConeOpIso J.op).inv) ≫ opFunctor.map c := by
            rw [h1, Category.assoc, Category.assoc]
        _ = eJ.hom ≫ opFunctor.map (simplicialLeftConeDiagram.app J.op ≫ c) := by
            rw [h2, ← Functor.map_comp]
        _ = eJ.hom ≫ opFunctor.map (opFunctor.map p ≫ (SSet.opEquivalence.counitIso.app X).hom) := by
            rw [hc]
        _ = p := by
            ext d x
            rfl
    have hc'_col : IsColimitDiagram c' := by
      have hcol0 : IsColimitDiagram (oppositeLimitConeDiagram c) :=
        (isLimitDiagram_iff_isColimitDiagram_opposite c).1 hlim
      exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso eJ.hom) _).1 hcol0
    exact ⟨c', hc'_base, hc'_col⟩
  have : FunctorToTypes.Small.{u} K.op := small_op
  have hadjOp : IsQuasicategoryLeftAdjoint (colimitFunctorFromSection s)
      (diagonalFunctor K.op X.op) :=
    colimitFunctorFromSection_isQuasicategoryLeftAdjoint K.op hXop s hs
  have hcolimEq : colimitFunctorFromSection s = evalAtVertex x₀ X.op := by
    change Subcomplex.lift ((MonoidalClosed.pre r).app X.op) _ ≫
      (colimitDiagrams K.op X.op).ι ≫
        colimitDiagramApexInclusion K.op _ ≫ (ihom.ev (simplicialJoin K.op Δ[0])).app X.op =
      evalAtVertex x₀ X.op
    rw [← Category.assoc, Subcomplex.lift_ι]
    have hpull : (MonoidalClosed.pre r).app X.op ≫
        colimitDiagramApexInclusion K.op ((ihom (simplicialJoin K.op Δ[0])).obj X.op) =
        colimitDiagramApexInclusion K.op ((ihom K.op).obj X.op) ≫
          (simplicialJoin K.op Δ[0] ◁ (MonoidalClosed.pre r).app X.op) := by
      dsimp only [colimitDiagramApexInclusion]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerLeft_fst, lift_fst]
        rw [← Category.assoc]
        exact congrArg (· ≫ simplicialJoinInr K.op Δ[0]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      · simp
    change (MonoidalClosed.pre r).app X.op ≫
        colimitDiagramApexInclusion K.op ((ihom (simplicialJoin K.op Δ[0])).obj X.op) ≫
          (ihom.ev (simplicialJoin K.op Δ[0])).app X.op =
      lift (SSet.const x₀) (𝟙 ((ihom K.op).obj X.op)) ≫ (ihom.ev K.op).app X.op
    rw [← Category.assoc, hpull, Category.assoc, ← uncurry_eq,
      ← Category.id_comp ((MonoidalClosed.pre r).app X.op), uncurry_pre_app, uncurry_id_eq_ev,
      ← Category.assoc]
    congr 1
    dsimp only [colimitDiagramApexInclusion]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, Category.assoc]
      change stdSimplex.isTerminalObj₀.from ((ihom K.op).obj X.op) ≫
        simplicialRightConePoint.app K.op ≫ r = SSet.const x₀
      rw [hr_pt]
      exact SSet.comp_const _ x₀
    · simp
  rw [hcolimEq] at hadjOp
  let eOp : ((ihom K).obj X).op ≅ (ihom K.op).obj X.op := functorSimplicialSetOpIso K X
  have : ((ihom K).obj X).Quasicategory := quasicategory_ihom K X
  have : ((ihom K).obj X).op.Quasicategory := quasicategory_op
  have : ((ihom K.op).obj X.op).Quasicategory := quasicategory_ihom K.op X.op
  have hL : eOp.hom ≫ evalAtVertex x₀ X.op = opFunctor.map (evalAtVertex k₀ X) :=
    functorSimplicialSetOpIso_hom_evalAtVertex k₀ X
  have hdiag : opFunctor.map (diagonalFunctor K X) ≫ eOp.hom = diagonalFunctor K.op X.op := by
    apply uncurry_injective
    apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    apply (cancel_mono (SSet.opFunctorCompOpFunctorIso.app X).hom).1
    let j := SSet.opFunctorCompOpFunctorIso.{u + 1}
    have hUncurry : opFunctor.map (uncurry eOp.hom) ≫ (j.app X).hom =
        CartesianMonoidalCategory.prodComparison opFunctor K.op ((ihom K).obj X).op ≫
          ((j.app K).hom ▷ ((ihom K).obj X).op.op) ≫
          (K ◁ (j.app ((ihom K).obj X)).hom) ≫ (ihom.ev K).app X := by
      have hMate := conjugateEquiv_counit
        (SSet.opEquivalence.toAdjunction.comp (ihom.adjunction K))
        ((ihom.adjunction K.op).comp SSet.opEquivalence.toAdjunction)
        (oppositeTensorLeftIso K).hom X
      rw [uncurry_eq, Functor.map_comp, Category.assoc]
      rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app] at hMate
      change opFunctor.map (K.op ◁ eOp.hom) ≫
        opFunctor.map ((ihom.ev K.op).app X.op) ≫ (j.app X).hom =
        (CartesianMonoidalCategory.prodComparison opFunctor K.op ((ihom K).obj X).op ≫
        ((j.app K).hom ▷ ((ihom K).obj X).op.op)) ≫
        (K ◁ (j.app ((ihom K).obj X)).hom) ≫ (ihom.ev K).app X at hMate
      simpa only [Category.assoc] using hMate
    have hnat1 : opFunctor.map (K.op ◁ opFunctor.map (diagonalFunctor K X)) ≫
        CartesianMonoidalCategory.prodComparison opFunctor K.op ((ihom K).obj X).op =
        CartesianMonoidalCategory.prodComparison opFunctor K.op X.op ≫
          (K.op.op ◁ opFunctor.map (opFunctor.map (diagonalFunctor K X))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [CartesianMonoidalCategory.prodComparison, ← Functor.map_comp]
      · simp [CartesianMonoidalCategory.prodComparison, ← Functor.map_comp]
    have hswap : (K.op.op ◁ opFunctor.map (opFunctor.map (diagonalFunctor K X))) ≫
        ((j.app K).hom ▷ ((ihom K).obj X).op.op) =
        ((j.app K).hom ▷ X.op.op) ≫
          (K ◁ opFunctor.map (opFunctor.map (diagonalFunctor K X))) := by
      simpa only [Functor.comp_obj, Functor.id_obj] using
        whisker_exchange (j.app K).hom (opFunctor.map (opFunctor.map (diagonalFunctor K X)))
    have hjnat : opFunctor.map (opFunctor.map (diagonalFunctor K X)) ≫
        (j.app ((ihom K).obj X)).hom = (j.app X).hom ≫ diagonalFunctor K X :=
      j.hom.naturality (diagonalFunctor K X)
    have hev' : K ◁ diagonalFunctor K X ≫ (ihom.ev K).app X = snd K X := by
      dsimp only [diagonalFunctor]
      rw [← uncurry_eq, uncurry_curry]
    calc opFunctor.map (uncurry (opFunctor.map (diagonalFunctor K X) ≫ eOp.hom)) ≫ (j.app X).hom
        = opFunctor.map (K.op ◁ opFunctor.map (diagonalFunctor K X)) ≫
            opFunctor.map (uncurry eOp.hom) ≫ (j.app X).hom := by
          rw [uncurry_natural_left, Functor.map_comp, Category.assoc]
      _ = CartesianMonoidalCategory.prodComparison opFunctor K.op X.op ≫
            ((j.app K).hom ▷ X.op.op) ≫
            (K ◁ (opFunctor.map (opFunctor.map (diagonalFunctor K X)) ≫
              (j.app ((ihom K).obj X)).hom)) ≫ (ihom.ev K).app X := by
          rw [hUncurry, reassoc_of% hnat1, reassoc_of% hswap,
            ← MonoidalCategory.whiskerLeft_comp_assoc]
      _ = CartesianMonoidalCategory.prodComparison opFunctor K.op X.op ≫
            ((j.app K).hom ▷ X.op.op) ≫ (K ◁ (j.app X).hom) ≫ snd K X := by
          rw [hjnat, MonoidalCategory.whiskerLeft_comp, Category.assoc, hev']
      _ = CartesianMonoidalCategory.prodComparison opFunctor K.op X.op ≫
            snd K.op.op X.op.op ≫ (j.app X).hom := by
          simp
      _ = opFunctor.map (uncurry (diagonalFunctor K.op X.op)) ≫ (j.app X).hom := by
          dsimp only [diagonalFunctor]
          rw [uncurry_curry, CartesianMonoidalCategory.prodComparison_snd_assoc]
  have hadjOp' : IsQuasicategoryLeftAdjoint (opFunctor.map (evalAtVertex k₀ X))
      (opFunctor.map (diagonalFunctor K X)) := by
    have h1 : IsQuasicategoryLeftAdjoint (eOp.hom ≫ evalAtVertex x₀ X.op)
        (diagonalFunctor K.op X.op ≫ eOp.inv) :=
      isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso eOp) hadjOp
    have hR : diagonalFunctor K.op X.op ≫ eOp.inv = opFunctor.map (diagonalFunctor K X) := by
      rw [← hdiag, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rwa [hL, hR] at h1
  have hadj2 := hadjOp'.op
  let : X.op.op.Quasicategory := quasicategory_op
  let : ((ihom K).obj X).op.op.Quasicategory := quasicategory_op
  let eX : X.op.op ≅ X := SSet.opFunctorCompOpFunctorIso.app X
  let eKX : ((ihom K).obj X).op.op ≅ (ihom K).obj X :=
    SSet.opFunctorCompOpFunctorIso.app ((ihom K).obj X)
  have h1 := isQuasicategoryLeftAdjoint_comp _ _ _ _
    (isQuasicategoryLeftAdjoint_of_iso eX.symm)
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ hadj2 (isQuasicategoryLeftAdjoint_of_iso eKX))
  have hL' : eX.symm.hom ≫ opFunctor.map (opFunctor.map (diagonalFunctor K X)) ≫ eKX.hom =
      diagonalFunctor K X := by
    have hn := SSet.opFunctorCompOpFunctorIso.hom.naturality (diagonalFunctor K X)
    change opFunctor.map (opFunctor.map (diagonalFunctor K X)) ≫ eKX.hom =
      eX.hom ≫ diagonalFunctor K X at hn
    rw [hn]
    exact eX.inv_hom_id_assoc _
  have hR' : eKX.inv ≫ opFunctor.map (opFunctor.map (evalAtVertex k₀ X)) ≫ eX.symm.inv =
      evalAtVertex k₀ X := by
    have hn := SSet.opFunctorCompOpFunctorIso.hom.naturality (evalAtVertex k₀ X)
    change opFunctor.map (opFunctor.map (evalAtVertex k₀ X)) ≫ eX.hom =
      eKX.hom ≫ evalAtVertex k₀ X at hn
    rw [show eX.symm.inv = eX.hom from rfl, hn]
    exact eKX.inv_hom_id_assoc _
  simpa only [Category.assoc, hL', hR'] using h1

/-- Evaluation at an initial vertex `k₀` of a small quasicategory `K` is a geometric morphism
`Fun(K, X) ⟶ X` with inverse image `diagonalFunctor K X`. -/
@[expose] def evalAtInitialGeometricMorphism {X K : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) [K.Quasicategory] [FunctorToTypes.Small.{u} K]
    {k₀ : K _⦋0⦌} (hk₀ : LeanFormalizations.Quasicategories.IsInitial K k₀) :
    GeometricMorphism.{u, u + 1} ((ihom K).obj X) X where
  sourceTopos := isInfinityTopos_functorSimplicialSet hX K
  targetTopos := hX
  pushforward := evalAtVertex k₀ X
  inverseImage := diagonalFunctor K X
  adjunction := isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtVertex hX hk₀
  leftExact :=
    have : X.Quasicategory := hX.quasicategory
    isLeftExact_diagonalFunctor K X hX.admitsFiniteColimits_op

/-- Every ∞-topos `Z` admits a fully faithful geometric morphism into `printedPresheaves C`
for a small quasicategory `C` admitting finite limits (`AdmitsFiniteColimits C.op`). -/
theorem exists_finiteLimit_presheafEmbedding {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory), AdmitsFiniteColimits C.op ∧
      ∃ (i : GeometricMorphism.{u, u + 1} Z (printedPresheaves C)),
        SimplicialMap.IsFullyFaithful i.pushforward := by
  let : Z.Quasicategory := hZ.quasicategory
  have hDesc : HasColimitDescent.{u, u + 1} Z :=
    fun K _ α hq hK ↦ IsInfinityTopos.isColimitDiagram_iff_isCartesianTransformation hZ hq hK
  obtain ⟨hPres, hUniv, hDisj, hEff⟩ :=
    htt61319_of_isPresentable
      (InfinityToposIsSemitopos.isPresentableQuasicategory_of_isInfinityTopos hZ) hDesc
  have hInd : IsIndPresentableQuasicategory.{u, u + 1} Z :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory Z).1 hPres
  obtain ⟨C, hCq, hCfin, L, G, hAdj, hG, hLex, -⟩ :=
    GiraudPresheafPresentation.exists_finiteLimitPresheafLocalization.{u, u + 1}
      hInd hUniv hDisj hEff
  let : C.Quasicategory := hCq
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} (printedPresheaves C)
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  have heAdj : IsQuasicategoryLeftAdjoint e.inv e.hom :=
    isQuasicategoryLeftAdjoint_of_iso e.symm
  have heLex : IsLeftExact e.inv :=
    isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso e.inv)
  have heFF : SimplicialMap.IsFullyFaithful e.hom :=
    categoricalEquivalences.fullyFaithful (categoricalEquivalences.of_isIso e.hom)
  have hToposP : IsInfinityTopos.{u, u + 1} (printedPresheaves C) := by
    let : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj C.op) := fun _ ↦
      small_of_injective ULift.down_injective
    exact isInfinityTopos_functorSimplicialSet_of_small isInfinityTopos_spaces
  let i : GeometricMorphism.{u, u + 1} Z (printedPresheaves C) :=
    { sourceTopos := hZ
      targetTopos := hToposP
      pushforward := G ≫ e.hom
      inverseImage := e.inv ≫ L
      adjunction := isQuasicategoryLeftAdjoint_comp _ _ _ _ heAdj hAdj
      leftExact := heLex.comp hLex }
  exact ⟨C, hCq, hCfin, i, SimplicialMap.IsFullyFaithful.comp hG heFF⟩

/-- Every ∞-topos admits a geometric morphism to the ∞-topos `spaces.{u}` of spaces. -/
theorem exists_geometricMorphism_spaces {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    Nonempty (GeometricMorphism.{u, u + 1} Z spaces.{u}) := by
  obtain ⟨C, hCq, hCfin, i, -⟩ := exists_finiteLimit_presheafEmbedding hZ
  let : C.Quasicategory := hCq
  let : C.op.Quasicategory := quasicategory_op
  obtain ⟨c₁, hc₁⟩ := exists_isFinal_of_admitsFiniteColimits_op hCfin
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let : K.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C.op).2 inferInstance
  let : FunctorToTypes.Small.{u} K := fun _ ↦ small_of_injective ULift.down_injective
  have hc₁_init : LeanFormalizations.Quasicategories.IsInitial C.op (opObjEquiv.symm c₁) := by
    rw [isInitial_iff_isFinal_op]
    let e : C.op.op ≅ C := SSet.opEquivalence.counitIso.app C
    have htriv : (MorphismProperty.monomorphisms SSet.{u}).rlp
        (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
          (SSet.const c₁ : (Δ[0] : SSet.{u}) ⟶ C)) :=
      (LeanFormalizations.Quasicategories.isFinal_iff_rlp_leftJoinExtensionsProjection c₁).1 hc₁
    rw [LeanFormalizations.Quasicategories.isFinal_iff_rlp_leftJoinExtensionsProjection]
    let p₀ : (Δ[0] : SSet.{u}) ⟶ C.op.op := SSet.const (opObjEquiv.symm (opObjEquiv.symm c₁))
    let p₁ : (Δ[0] : SSet.{u}) ⟶ C := SSet.const c₁
    have hIso : Arrow.mk (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p₀) ≅
        Arrow.mk (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p₁) :=
      (LeanFormalizations.Quasicategories.leftJoinExtensionsArrow (Δ[0] : SSet.{u})).mapIso
        (Under.isoMk (f := Under.mk p₀) (g := Under.mk p₁) e (by rfl))
    exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff hIso).2 htriv
  let k₀ : K _⦋0⦌ := ULift.up (opObjEquiv.symm c₁)
  have hk₀ : LeanFormalizations.Quasicategories.IsInitial K k₀ :=
    (isInitial_ulift_iff (X := C.op) (x := opObjEquiv.symm c₁)).2 hc₁_init
  let ev : GeometricMorphism.{u, u + 1} (printedPresheaves C) spaces.{u} :=
    evalAtInitialGeometricMorphism isInfinityTopos_spaces hk₀
  exact ⟨i.comp ev⟩

end

end HigherToposTheory.CellLikePullback
