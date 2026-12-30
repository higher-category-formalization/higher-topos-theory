module

public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
public import HigherToposTheory.Chapter2.SimplicialSubcategories
public import HigherToposTheory.Chapter6.LTopCoherentNerve
public import HigherToposTheory.Chapter6.LTopEdges
public import HigherToposTheory.Chapter6.StrictPushoutSquares
public import HigherToposTheory.Chapter7.ClosedSubtoposPullback
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import HigherToposTheory.Chapter7.RTopMappingSpaces
public import HigherToposTheory.Chapter7.RTopMembership

import all HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# `RTop` as a coherent nerve and strict pullback squares

[HTT Definition 6.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619) defines
`RTop ⊆ Cat̂∞` as the subcategory whose objects are ∞-topoi and whose morphisms are direct images
of geometric morphisms (`ProperGeometricMorphisms.rTop`).

This module mirrors `HigherToposTheory.Chapter6.LTopCoherentNerve` and
`HigherToposTheory.Chapter6.LTopPushouts` on the right-adjoint side:

- `rTopSubcategory` and `rTopSimplicial`: the simplicial category of ∞-topoi and direct image
  functors, as a simplicial subcategory of `catInfinitySimplicial.{u + 1}`.
- `rTopNerveIso`: its coherent nerve is isomorphic to `ProperGeometricMorphisms.rTop.{u}`,
  commuting with the inclusions into `largeCatInfinity.{u}`.
- `rTopHomIso`: the enriched Hom from `Z` to `X` is isomorphic to the universe lift of
  `ProperGeometricMorphisms.geometricMorphismCore Z X`, the largest Kan complex in `Fun_*(Z, X)`.
- `RTopStrict`: the ordinary category underlying `rTopSimplicial`, with `RTopStrict.eHomWhiskerLeft_hom`
  identifying postcomposition in `rTopSimplicial` with `geometricMorphismCorePostcomp`.
- `rTopSquare`, `isSquareWithSides_rTopSquare`, and `isPullbackSquare_rTopSquare`: a strictly
  commutative square of direct image functors gives a square in `rTop`, which is a pullback square
  whenever for every ∞-topos `T` postcomposition on `geometricMorphismCore T -` forms a homotopy
  pullback square of Kan complexes.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  Opposite SSet
open HigherToposTheory.ClosedComplementSubtopos (IsGeometricMorphism geometricMorphisms)
open HigherToposTheory.ClosedSubtoposPullback (geometricMorphismsPostcomp
  geometricMorphismsPostcomp_ι)
open HigherToposTheory.ProperGeometricMorphisms (rTop geometricMorphismCore
  isInfinityTopos_of_mem_rTop mem_rTop_vertex_iff mem_rTop_edge_iff
  mem_geometricMorphisms_iff mem_rTop_of_edges toposVertex geometricMorphismEdge
  geometricMorphismEdge_ι)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RTopPullbacks

noncomputable section

/-! ### Basic properties of `IsGeometricMorphism` -/

theorem isGeometricMorphism_id (X : SSet.{u + 1}) [X.Quasicategory] :
    IsGeometricMorphism (𝟙 X) :=
  ⟨𝟙 X, isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (by rw [Category.id_comp]; exact AreHomotopic.refl _)
    (by rw [Category.id_comp]; exact AreHomotopic.refl _),
    isLeftExact_of_isIso (𝟙 X)⟩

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

/-- Postcomposition on the largest Kan complex of geometric morphisms. -/
def geometricMorphismCorePostcomp (Z : SSet.{u + 1}) {X Y : SSet.{u + 1}} {f : X ⟶ Y}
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

/-! ### `RTop` as a simplicial subcategory of `Cat̂∞` -/

/-- The simplicial category of ∞-topoi and direct image functors, as a subcategory of
`catInfinitySimplicial.{u + 1}`. -/
def rTopSubcategory : SimplicialSubcategory catInfinitySimplicial.{u + 1} where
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

/-- `rTop` consists of the simplices of the coherent nerve of `rTopSimplicial`. -/
theorem range_nerve_rTopInclusion :
    Subcomplex.range (simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion) = rTop.{u} := by
  have hv (x : (largeCatInfinity.{u}) _⦋0⦌) : x ∈ rTop.{u}.obj (op ⦋0⦌) ↔
      rTopSubcategory.{u}.objs (EnrichedFunctor.obj x (SimplicialThickening.mk (ULift.up 0))) :=
    (mem_rTop_vertex_iff x).trans
      (iff_of_eq (congrArg rTopSubcategory.{u}.objs (coherentNerveVertexEquiv_eval x)))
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
  refine (rTopSubcategory.{u}.mem_range_nerve_inclusion_iff σ).trans ⟨fun ⟨h₀, h₁⟩ ↦ ?_, fun h ↦ ?_⟩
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

/-- **`RTop` is a coherent nerve.** -/
def rTopNerveIso : simplicialNerveFunctor.obj rTopSimplicial.{u} ≅ (rTop.{u} : SSet.{u + 2}) :=
  haveI := rTopSubcategory.{u}.mono_nerve_inclusion
  asIso (Subcomplex.toRange (simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion)) ≪≫
    Subcomplex.eqToIso range_nerve_rTopInclusion

@[reassoc]
theorem rTopNerveIso_hom_ι : rTopNerveIso.{u}.hom ≫ rTop.{u}.ι =
    simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion := by
  rfl

/-! ### Mapping spaces of `rTopSimplicial` -/

private theorem homIsoULift_app_vertex {C D : SmallQuasicategory.{u}}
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

private theorem exists_iso_of_range_eq {A B C : SSet.{u}} (i : A ⟶ C) (j : B ⟶ C) [Mono i] [Mono j]
    (h : Subcomplex.range i = Subcomplex.range j) : ∃ e : A ≅ B, e.hom ≫ j = i := by
  refine ⟨asIso (Subcomplex.toRange i) ≪≫ Subcomplex.eqToIso h ≪≫
    (asIso (Subcomplex.toRange j)).symm, ?_⟩
  have hj : inv (Subcomplex.toRange j) ≫ j = (Subcomplex.range j).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  simp only [Iso.trans_hom, Category.assoc, Iso.symm_hom, asIso_inv, asIso_hom, hj]
  rfl

private def coreInclusion (Z X : SmallQuasicategory.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore Z.1 X.1) ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore ((ihom Z.1).obj X.1) : SSet.{u + 1}) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (geometricMorphisms Z.1 X.1).ι)

private theorem mono_coreInclusion (Z X : SmallQuasicategory.{u + 1}) :
    Mono (coreInclusion Z X) := by
  have : Mono (equivalenceCoreMap (geometricMorphisms Z.1 X.1).ι) := by
    have : Mono (equivalenceCoreMap (geometricMorphisms Z.1 X.1).ι ≫
        (equivalenceCore ((ihom Z.1).obj X.1)).ι) := by
      rw [equivalenceCoreMap_ι]
      exact mono_comp _ _
    exact mono_of_mono _ (equivalenceCore ((ihom Z.1).obj X.1)).ι
  rw [NatTrans.mono_iff_mono_app] at this ⊢
  intro n
  have hn := (mono_iff_injective _).1 (this n)
  exact (mono_iff_injective _).2 fun a b h ↦
    ULift.down_injective (hn (congrArg ULift.down h))

private theorem mem_range_coreInclusion_iff (Z X : SmallQuasicategory.{u + 1})
    {n : SimplexCategoryᵒᵖ} (x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore ((ihom Z.1).obj X.1) : SSet.{u + 1})).obj n) :
    x ∈ (Subcomplex.range (coreInclusion Z X)).obj n ↔
      x.down.val ∈ (geometricMorphisms Z.1 X.1).obj n := by
  have := Z.2
  have := X.2
  have : ((ihom Z.1).obj X.1).Quasicategory := quasicategory_ihom _ _
  have : (geometricMorphisms Z.1 X.1 : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  constructor
  · rintro ⟨y, rfl⟩
    exact y.down.val.property
  · intro h
    refine ⟨ULift.up ⟨⟨x.down.val, h⟩, fun θ ↦ ?_⟩, rfl⟩
    refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
    refine SliceClassification.isIso_homMk_of_fullSubcategory_ι ⟨_, rfl⟩ _ ?_
    exact (isIso_homMk_iff_nonempty_invStruct _).2 (x.down.property θ)

private def homInclusionCore (Z X : SmallQuasicategory.{u + 1}) :
    (rTopSubcategory.{u}.hom Z X : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore ((ihom Z.1).obj X.1) : SSet.{u + 1}) :=
  (rTopSubcategory.{u}.hom Z X).ι ≫ (catInfinity.homIsoULiftEquivalenceCore Z X).hom

private theorem mono_homInclusionCore (Z X : SmallQuasicategory.{u + 1}) :
    Mono (homInclusionCore Z X) := by
  have : Mono (catInfinity.homIsoULiftEquivalenceCore Z X).hom := IsIso.mono_of_iso _
  have : Mono (rTopSubcategory.{u}.hom Z X).ι := inferInstance
  exact @mono_comp _ _ _ _ _ _ this _ ‹_›

private theorem range_homInclusionCore (Z X : SmallQuasicategory.{u + 1}) :
    Subcomplex.range (homInclusionCore Z X) = Subcomplex.range (coreInclusion Z X) := by
  have := Z.2
  have := X.2
  have key (v : (Z ⟶[SSet.{u + 2}] X) _⦋0⦌) : rTopSubcategory.{u}.arrows Z X v ↔
      ((catInfinity.homIsoULiftEquivalenceCore Z X).hom.app (op ⦋0⦌) v).down.val ∈
        (geometricMorphisms Z.1 X.1).obj (op ⦋0⦌) := by
    rw [homIsoULift_app_vertex, geometricMorphisms, mem_fullSubcategory_obj_zero]
    change IsGeometricMorphism (catInfinity.homVertexEquiv Z X v) ↔
      IsGeometricMorphism ((functionSpaceVertexEquiv Z.1 X.1).symm
        (functionSpaceVertexEquiv Z.1 X.1 (catInfinity.homVertexEquiv Z X v)))
    rw [Equiv.symm_apply_apply]
  obtain ⟨P, hGP⟩ : ∃ P : ObjectProperty ((ihom Z.1).obj X.1).HomotopyCategory,
      geometricMorphisms Z.1 X.1 = fullSubcategory ((ihom Z.1).obj X.1) P := ⟨_, rfl⟩
  have key' {n : SimplexCategoryᵒᵖ} (y : (Z ⟶[SSet.{u + 2}] X).obj n) :
      y ∈ (rTopSubcategory.{u}.hom Z X).obj n ↔
        ((catInfinity.homIsoULiftEquivalenceCore Z X).hom.app n y).down.val ∈
          (geometricMorphisms Z.1 X.1).obj n := by
    rw [hGP]
    refine forall_congr' fun i ↦ (key _).trans ?_
    rw [hGP]
    refine Iff.trans (iff_of_eq ?_) (mem_fullSubcategory_obj_zero P _)
    exact congrArg (fun x ↦ x.down.val ∈ (fullSubcategory _ P).obj (op ⦋0⦌))
      (NatTrans.naturality_apply (catInfinity.homIsoULiftEquivalenceCore Z X).hom i.op y)
  ext n x
  refine Iff.trans ?_ (mem_range_coreInclusion_iff Z X x).symm
  constructor
  · rintro ⟨y, rfl⟩
    exact (key' y.val).1 y.property
  · intro h
    let y : (Z ⟶[SSet.{u + 2}] X).obj n :=
      (catInfinity.homIsoULiftEquivalenceCore Z X).inv.app n x
    have hx : (catInfinity.homIsoULiftEquivalenceCore Z X).hom.app n y = x := by
      change ((catInfinity.homIsoULiftEquivalenceCore Z X).inv.app n ≫
        (catInfinity.homIsoULiftEquivalenceCore Z X).hom.app n) x = x
      rw [← NatTrans.comp_app, Iso.inv_hom_id]
      rfl
    have hy : y ∈ (rTopSubcategory.{u}.hom Z X).obj n := by
      rw [← hx] at h
      exact (key' y).2 h
    exact ⟨⟨y, hy⟩, hx⟩

private theorem exists_rTopHomIso (Z X : SmallQuasicategory.{u + 1}) :
    ∃ e : (rTopSubcategory.{u}.hom Z X : SSet.{u + 2}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore Z.1 X.1),
      e.hom ≫ coreInclusion Z X = homInclusionCore Z X := by
  have := mono_homInclusionCore Z X
  have := mono_coreInclusion Z X
  exact exists_iso_of_range_eq _ _ (range_homInclusionCore Z X)

private def coreLift (Z X : SmallQuasicategory.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore Z.1 X.1) ⟶
      catInfinity.funSpace Z X :=
  coreInclusion Z X ≫
    (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom Z.1).obj X.1)).ι ≫
      simplicialULiftExpComparison.{u + 1, u + 2} Z.1 X.1

private theorem mono_coreLift (Z X : SmallQuasicategory.{u + 1}) : Mono (coreLift Z X) := by
  have := mono_coreInclusion Z X
  have h := catInfinity.homIsoULiftEquivalenceCore_hom_comp Z X
  rw [← Iso.eq_inv_comp] at h
  unfold coreLift
  rw [h]
  infer_instance

private theorem coreLift_eq (Z X : SmallQuasicategory.{u + 1}) : coreLift Z X =
    (SSet.uliftFunctor.{u + 2, u + 1}).map ((equivalenceCore (geometricMorphisms Z.1 X.1 :
      SSet.{u + 1})).ι ≫ (geometricMorphisms Z.1 X.1).ι) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} Z.1 X.1 := by
  have h : coreInclusion Z X ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCore ((ihom Z.1).obj X.1)).ι = (SSet.uliftFunctor.{u + 2, u + 1}).map
        ((equivalenceCore (geometricMorphisms Z.1 X.1 : SSet.{u + 1})).ι ≫
          (geometricMorphisms Z.1 X.1).ι) :=
    ((SSet.uliftFunctor.{u + 2, u + 1}).map_comp _ _).symm.trans
      (congrArg _ (equivalenceCoreMap_ι _))
  rw [coreLift, reassoc_of% h]
  rfl

private theorem simplicialULiftExpComparison_post (Z : SSet.{u + 1}) {X Y : SSet.{u + 1}}
    (f : X ⟶ Y) :
    simplicialULiftExpComparison.{u + 1, u + 2} Z X ≫
        (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map f) =
      (SSet.uliftFunctor.{u + 2, u + 1}).map ((ihom Z).map f) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} Z Y := by
  unfold simplicialULiftExpComparison
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry, Category.assoc,
    ← CategoryTheory.Functor.map_comp, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← CategoryTheory.Functor.map_comp, ihom.ev_naturality]

private theorem coreLift_postcomp (Z : SmallQuasicategory.{u + 1})
    {X Y : SmallQuasicategory.{u + 1}} {f : X.1 ⟶ Y.1} (hf : IsGeometricMorphism f) :
    (SSet.uliftFunctor.{u + 2, u + 1}).map (geometricMorphismCorePostcomp Z.1 hf) ≫
        coreLift Z Y =
      coreLift Z X ≫
        (ihom (catInfinity.lift Z)).map ((SSet.uliftFunctor.{u + 2, u + 1}).map f) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have h1 : L.map (geometricMorphismCorePostcomp Z.1 hf) ≫
      L.map ((equivalenceCore (geometricMorphisms Z.1 Y.1 : SSet.{u + 1})).ι ≫
        (geometricMorphisms Z.1 Y.1).ι) =
      L.map ((equivalenceCore (geometricMorphisms Z.1 X.1 : SSet.{u + 1})).ι ≫
        (geometricMorphisms Z.1 X.1).ι) ≫ L.map ((ihom Z.1).map f) := by
    refine (L.map_comp _ _).symm.trans ?_
    refine (congrArg L.map (geometricMorphismCorePostcomp_ι Z.1 hf)).trans ?_
    exact L.map_comp _ _
  rw [coreLift_eq, coreLift_eq]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ simplicialULiftExpComparison.{u + 1, u + 2} Z.1 Y.1) h1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (simplicialULiftExpComparison_post Z.1 f).symm).trans ?_
  exact (Category.assoc _ _ _).symm

private def homLift (Z X : SmallQuasicategory.{u + 1}) :
    (rTopSubcategory.{u}.hom Z X : SSet.{u + 2}) ⟶ catInfinity.funSpace Z X :=
  (rTopSubcategory.{u}.hom Z X).ι ≫ catInfinity.homInclusion Z X

private theorem range_homPointEquiv_le {X Y : SmallQuasicategory.{u + 1}} {f : X.1 ⟶ Y.1}
    (hf : IsGeometricMorphism f) :
    Subcomplex.range (catInfinity.homPointEquiv X Y f) ≤ rTopSubcategory.{u}.hom X Y := by
  rintro n _ ⟨a, rfl⟩ i
  have h : IsGeometricMorphism (catInfinity.homVertexEquiv X Y
      ((catInfinity.homVertexEquiv X Y).symm f)) := by
    rwa [Equiv.apply_symm_apply]
  exact (congrArg (rTopSubcategory.{u}.arrows X Y)
    (NatTrans.naturality_apply (catInfinity.homPointEquiv X Y f) i.op a)).mp h

private theorem unit_whisker_postcomp {V : Type*} [Category V] [MonoidalCategory V]
    [MonoidalClosed V] {Z X Y P Q R : V} {f : X ⟶ Y} {a : 𝟙_ V ⟶ Q}
    {p : P ⟶ (ihom Z).obj X} {q : Q ⟶ (ihom X).obj Y}
    {c : P ⊗ Q ⟶ R} {r : R ⟶ (ihom Z).obj Y}
    (h₁ : c ≫ r = (p ⊗ₘ q) ≫ MonoidalClosed.comp Z X Y)
    (h₂ : a ≫ q = curry' f) :
    ((ρ_ P).inv ≫ P ◁ a ≫ c) ≫ r = p ≫ (ihom Z).map f := by
  rw [Category.assoc, Category.assoc, h₁, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, h₂, tensorHom_def, Category.assoc, whiskerLeft_curry'_comp,
    MonoidalCategory.whiskerRight_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private theorem homLift_postcomp (Z : SmallQuasicategory.{u + 1})
    {X Y : SmallQuasicategory.{u + 1}} {f : X.1 ⟶ Y.1}
    (a : 𝟙_ SSet.{u + 2} ⟶ (rTopSubcategory.{u}.hom X Y : SSet.{u + 2}))
    (ha : a ≫ (rTopSubcategory.{u}.hom X Y).ι = catInfinity.homPointEquiv X Y f) :
    ((ρ_ _).inv ≫ _ ◁ a ≫ rTopSubcategory.{u}.comp Z X Y) ≫ homLift Z Y =
      homLift Z X ≫
        (ihom (catInfinity.lift Z)).map ((SSet.uliftFunctor.{u + 2, u + 1}).map f) := by
  have h₁ : rTopSubcategory.{u}.comp Z X Y ≫ homLift Z Y =
      (homLift Z X ⊗ₘ homLift X Y) ≫
        MonoidalClosed.comp (catInfinity.lift Z) (catInfinity.lift X) (catInfinity.lift Y) := by
    refine (rTopSubcategory.{u}.comp_ι_assoc Z X Y (catInfinity.homInclusion Z Y)).trans ?_
    exact (congrArg (_ ≫ ·) (catInfinity.eComp_homInclusion Z X Y)).trans
      (tensorHom_comp_tensorHom_assoc _ _ _ _ _)
  have h₂ : a ≫ homLift X Y = curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map f) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ha)).trans
      (catInfinity.homPointEquiv_homInclusion f)
  exact unit_whisker_postcomp h₁ h₂

private theorem exists_homIso (Z X : SmallQuasicategory.{u + 1}) :
    ∃ e : (rTopSubcategory.{u}.hom Z X : SSet.{u + 2}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore Z.1 X.1),
      e.hom ≫ coreLift Z X = homLift Z X := by
  obtain ⟨e, he⟩ := exists_rTopHomIso Z X
  refine ⟨e, ?_⟩
  rw [coreLift, reassoc_of% he]
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (catInfinity.homIsoULiftEquivalenceCore_hom_comp Z X))

/-- **Mapping spaces of `RTop`.** The enriched Hom of `rTopSimplicial` from `Z` to `X` is the
universe lift of the largest Kan complex in `Fun_*(Z, X)`. -/
@[no_expose] def rTopHomIso (Z X : rTopSimplicial.{u}) : (Z ⟶[SSet.{u + 2}] X) ≅
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore Z.val.1 X.val.1) :=
  (exists_homIso Z.val X.val).choose

private theorem kanComplex_of_iso {A B : SSet.{u}} [A.KanComplex] (e : A ≅ B) : B.KanComplex := by
  apply (kanComplex_iff_hornFilling B).2
  intro n i f
  obtain ⟨l, hl⟩ := (kanComplex_iff_hornFilling A).1 inferInstance n i (f ≫ e.inv)
  exact ⟨l ≫ e.hom, by rw [← Category.assoc, hl, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

/-- The largest Kan complex in `Fun_*(Z, X)` is a Kan complex. -/
theorem kanComplex_geometricMorphismCore (Z X : SSet.{u + 1}) [X.Quasicategory] :
    (geometricMorphismCore Z X).KanComplex := by
  have : ((ihom Z).obj X).Quasicategory := quasicategory_ihom _ _
  have : (geometricMorphisms Z X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  exact equivalenceCore_kanComplex _

/-- The enriched Homs of `rTopSimplicial` are Kan complexes. -/
theorem kanComplex_rTopSimplicial_hom (Z X : rTopSimplicial.{u}) :
    (Z ⟶[SSet.{u + 2}] X).KanComplex := by
  have := X.val.2
  have := kanComplex_geometricMorphismCore Z.val.1 X.val.1
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
    (geometricMorphismCore Z.val.1 X.val.1)).KanComplex := inferInstance
  exact kanComplex_of_iso (rTopHomIso Z X).symm

/-- A direct image functor as an arrow of `rTopSimplicial`. -/
@[no_expose] def rTopArrow {X Y : rTopSimplicial.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsGeometricMorphism f) : 𝟙_ SSet.{u + 2} ⟶ (X ⟶[SSet.{u + 2}] Y) :=
  Subcomplex.lift (catInfinity.homPointEquiv X.val Y.val f) (range_homPointEquiv_le hf)

theorem rTopArrow_ι {X Y : rTopSimplicial.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsGeometricMorphism f) :
    rTopArrow hf ≫ rTopSubcategory.{u}.inclusion.map X Y =
      catInfinity.homPointEquiv X.val Y.val f :=
  Subcomplex.lift_ι _ _

theorem rTopArrow_id (X : rTopSimplicial.{u}) (h : IsGeometricMorphism (𝟙 X.val.1)) :
    rTopArrow h = eId SSet.{u + 2} X := by
  have hm : Mono (rTopSubcategory.{u}.hom X.val X.val).ι := inferInstance
  refine (@cancel_mono _ _ _ _ _ _ hm _ _).1 ?_
  exact (rTopArrow_ι h).trans ((catInfinity.homPointEquiv_id X.val).trans
    (rTopSubcategory.{u}.inclusion.map_id X).symm)

private theorem comp_homPointEquiv {X Y Z : SmallQuasicategory.{u + 1}} {f : X.1 ⟶ Y.1}
    {g : Y.1 ⟶ Z.1} (a : 𝟙_ SSet.{u + 2} ⟶ (rTopSubcategory.{u}.hom X Y : SSet.{u + 2}))
    (b : 𝟙_ SSet.{u + 2} ⟶ (rTopSubcategory.{u}.hom Y Z : SSet.{u + 2}))
    (ha : a ≫ (rTopSubcategory.{u}.hom X Y).ι = catInfinity.homPointEquiv X Y f)
    (hb : b ≫ (rTopSubcategory.{u}.hom Y Z).ι = catInfinity.homPointEquiv Y Z g) :
    ((λ_ _).inv ≫ (a ⊗ₘ b) ≫ rTopSubcategory.{u}.comp X Y Z) ≫ (rTopSubcategory.{u}.hom X Z).ι =
      catInfinity.homPointEquiv X Z (f ≫ g) := by
  refine Eq.trans ?_ (catInfinity.homPointEquiv_comp f g).symm
  refine (Category.assoc _ _ _).trans (congrArg ((λ_ _).inv ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (rTopSubcategory.{u}.comp_ι X Y Z)).trans ?_)
  refine (tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans ?_
  exact congrArg₂ (fun a b ↦ (a ⊗ₘ b) ≫ eComp SSet.{u + 2} X Y Z) ha hb

theorem rTopArrow_comp {X Y Z : rTopSimplicial.{u}} {f : X.val.1 ⟶ Y.val.1} {g : Y.val.1 ⟶ Z.val.1}
    (hf : IsGeometricMorphism f) (hg : IsGeometricMorphism g) :
    (λ_ _).inv ≫ (rTopArrow hf ⊗ₘ rTopArrow hg) ≫ eComp SSet.{u + 2} X Y Z =
      rTopArrow (X := X) (Y := Z) (isGeometricMorphism_comp hf hg) := by
  have h : Mono (rTopSubcategory.{u}.hom X.val Z.val).ι := inferInstance
  refine (@cancel_mono _ _ _ _ _ _ h _ _).1 ?_
  exact (comp_homPointEquiv _ _ (rTopArrow_ι hf) (rTopArrow_ι hg)).trans (rTopArrow_ι _).symm

/-- Postcomposition with a direct image functor `f : X ⟶ Y` in `rTopSimplicial` corresponds under
`rTopHomIso` to `geometricMorphismCorePostcomp`. -/
theorem rTopArrow_eComp_rTopHomIso (Z : rTopSimplicial.{u}) {X Y : rTopSimplicial.{u}}
    {f : X.val.1 ⟶ Y.val.1} (hf : IsGeometricMorphism f) :
    ((ρ_ _).inv ≫ _ ◁ rTopArrow hf ≫ eComp SSet.{u + 2} Z X Y) ≫ (rTopHomIso Z Y).hom =
      (rTopHomIso Z X).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (geometricMorphismCorePostcomp Z.val.1 hf) := by
  have := mono_coreLift Z.val Y.val
  have h₁ : (rTopHomIso Z X).hom ≫ coreLift Z.val X.val = homLift Z.val X.val :=
    (exists_homIso Z.val X.val).choose_spec
  have h₂ : (rTopHomIso Z Y).hom ≫ coreLift Z.val Y.val = homLift Z.val Y.val :=
    (exists_homIso Z.val Y.val).choose_spec
  refine (cancel_mono (coreLift Z.val Y.val)).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  refine (homLift_postcomp Z.val _ (rTopArrow_ι hf)).trans ((congrArg (· ≫ _) h₁.symm).trans ?_)
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (coreLift_postcomp Z.val hf)).symm.trans ?_)
  exact (Category.assoc _ _ _).symm

/-! ### `RTopStrict` and strict pullback squares in `RTop` -/

/-- The underlying ordinary category of `rTopSimplicial`. -/
abbrev RTopStrict := ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}

/-- An ∞-topos as an object of `RTopStrict`. -/
def RTopStrict.of {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) : RTopStrict.{u} :=
  (⟨⟨X, IsInfinityTopos.quasicategory_ambient hX⟩, hX⟩ : rTopSubcategory.{u}.Obj)

/-- A direct image functor as a morphism of `RTopStrict`. -/
def RTopStrict.hom {X Y : RTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1} (hf : IsGeometricMorphism f) :
    X ⟶ Y :=
  (eHomEquiv SSet.{u + 2}).symm (rTopArrow hf)

theorem RTopStrict.eHomEquiv_hom {X Y : RTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsGeometricMorphism f) :
    eHomEquiv SSet.{u + 2} (RTopStrict.hom hf) = rTopArrow hf := by
  unfold RTopStrict.hom
  exact Equiv.apply_symm_apply _ _

theorem RTopStrict.hom_id (X : RTopStrict.{u}) (h : IsGeometricMorphism (𝟙 X.val.1)) :
    RTopStrict.hom h = 𝟙 X := by
  apply (eHomEquiv SSet.{u + 2}).injective
  exact (RTopStrict.eHomEquiv_hom h).trans
    ((rTopArrow_id X h).trans (eHomEquiv_id SSet.{u + 2} X).symm)

theorem RTopStrict.hom_comp {X Y Z : RTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    {g : Y.val.1 ⟶ Z.val.1} (hf : IsGeometricMorphism f) (hg : IsGeometricMorphism g) :
    RTopStrict.hom hf ≫ RTopStrict.hom hg =
      RTopStrict.hom (X := X) (Y := Z) (isGeometricMorphism_comp hf hg) := by
  apply (eHomEquiv SSet.{u + 2}).injective
  refine (eHomEquiv_comp SSet.{u + 2} _ _).trans (Eq.trans ?_ (RTopStrict.eHomEquiv_hom _).symm)
  refine Eq.trans ?_ (rTopArrow_comp hf hg)
  exact congrArg₂ (fun a b ↦ (λ_ _).inv ≫ (a ⊗ₘ b) ≫ eComp SSet.{u + 2} X Y Z)
    (RTopStrict.eHomEquiv_hom hf)
    (RTopStrict.eHomEquiv_hom hg)

theorem RTopStrict.eHomWhiskerLeft_hom (Z : RTopStrict.{u}) {X Y : RTopStrict.{u}}
    {f : X.val.1 ⟶ Y.val.1} (hf : IsGeometricMorphism f) :
    eHomWhiskerLeft SSet.{u + 2} Z (RTopStrict.hom hf) ≫ (rTopHomIso Z Y).hom =
      (rTopHomIso Z X).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (geometricMorphismCorePostcomp Z.val.1 hf) := by
  refine Eq.trans ?_ (rTopArrow_eComp_rTopHomIso Z hf)
  exact congrArg (fun a ↦ ((ρ_ _).inv ≫ _ ◁ a ≫ eComp SSet.{u + 2} Z X Y) ≫ (rTopHomIso Z Y).hom)
    (RTopStrict.eHomEquiv_hom hf)

/-- The vertex of `rTop` given by an object of `RTopStrict`. -/
def rTopVertex (X : RTopStrict.{u}) : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  rTopNerveIso.hom.app (op ⦋0⦌) (simplicialNerveVertex X)

/-- `rTopVertex` agrees with `ProperGeometricMorphisms.toposVertex`. -/
theorem rTopVertex_eq_toposVertex (X : RTopStrict.{u}) :
    rTopVertex X = toposVertex X.property := by
  apply Subtype.ext
  apply catInfinity.vertexEquiv.{u + 1}.injective
  have h : rTop.{u}.ι.app (op ⦋0⦌) (rTopVertex X) =
      (simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion).app (op ⦋0⦌)
        (simplicialNerveVertex X) :=
    ConcreteCategory.congr_hom (congr_app rTopNerveIso_hom_ι (op ⦋0⦌)) (simplicialNerveVertex X)
  change catInfinity.vertexEquiv.{u + 1} (rTop.{u}.ι.app (op ⦋0⦌) (rTopVertex X)) = _
  rw [h]
  refine (coherentNerveVertexEquiv_eval (C := catInfinitySimplicial.{u + 1}) _).trans ?_
  exact (Equiv.apply_symm_apply _ _).symm

/-- The edge of `rTop` given by a direct image functor. -/
def rTopEdge {X Y : RTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1} (hf : IsGeometricMorphism f) :
    Edge (rTopVertex X) (rTopVertex Y) :=
  (simplicialNerveEdge (RTopStrict.hom hf)).map rTopNerveIso.hom

private theorem rTopEdge_ι_edge {X Y : RTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsGeometricMorphism f) : ((rTopEdge hf).map rTop.{u}.ι).edge =
      (simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion).app (op ⦋1⦌)
        (simplicialNerveEdge (RTopStrict.hom hf)).edge :=
  ConcreteCategory.congr_hom (congr_app rTopNerveIso_hom_ι (op ⦋1⦌))
    (simplicialNerveEdge (RTopStrict.hom hf)).edge

private theorem coherentNerveEdgeEquiv_vertex {C : SmallSimplicialCategory.{u}} {x y : C}
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj C) (h : _ ∧ _)
    (s : (simplicialNerveFunctor.obj C) _⦋1⦌) (hs : SSet.yonedaEquiv f = s)
    (hx : EnrichedFunctor.obj s coherentIntervalSource = x)
    (hy : EnrichedFunctor.obj s coherentIntervalTarget = y) :
    coherentNerveEdgeEquiv x y ⟨f, h⟩ = SSet.unitHomEquiv _ (eHomEquiv SSet.{u}
      (thickenedIntervalPath.{u}) ≫ RightMappingComparison.homMap s hx hy) := by
  subst hs hx hy
  rw [coherentNerveEdgeEquiv_apply]
  have hs : Subsingleton
      (𝟙_ SSet.{u} ⟶ (coherentIntervalSource.{u} ⟶[SSet.{u}] coherentIntervalTarget)) :=
    ⟨fun a b ↦ (cancel_mono coherentIntervalPathIso.inv).1
      (CartesianMonoidalCategory.toUnit_unique _ _)⟩
  exact congrArg (fun g ↦ SSet.unitHomEquiv _ (g ≫ _)) (hs.elim _ _)

private theorem thickenedIntervalPath_rTopEdge {X Y : RTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsGeometricMorphism f) :
    eHomEquiv SSet.{u + 2} (thickenedIntervalPath.{u + 2}) ≫ EnrichedFunctor.map
      (show EnrichedFunctor SSet.{u + 2} _ _ from (simplicialNerveEdge (RTopStrict.hom hf)).edge)
        ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = rTopArrow hf := by
  refine (eHomEquiv_thickeningFunctorHom (C := RTopStrict.{u}) _ _).symm.trans ?_
  refine Eq.trans ?_ (RTopStrict.eHomEquiv_hom hf)
  exact congrArg (eHomEquiv SSet.{u + 2})
    (simplicialNerveEdgeHom_ordinaryToSimplicialNerve (RTopStrict.hom hf))

private theorem homMap_inclusion {C : SmallSimplicialCategory.{u}} (S : SimplicialSubcategory C)
    (s : (simplicialNerveFunctor.obj S.toSimplicialCategory) _⦋1⦌)
    (g : 𝟙_ SSet.{u} ⟶ (coherentIntervalSource.{u} ⟶[SSet.{u}] coherentIntervalTarget)) :
    g ≫ RightMappingComparison.homMap ((simplicialNerveFunctor.map S.inclusion).app (op ⦋1⦌) s)
        rfl rfl =
      (g ≫ EnrichedFunctor.map s coherentIntervalSource coherentIntervalTarget) ≫
        S.inclusion.map (EnrichedFunctor.obj s coherentIntervalSource)
          (EnrichedFunctor.obj s coherentIntervalTarget) :=
  (congrArg (g ≫ ·) (Category.comp_id _)).trans (Category.assoc _ _ _).symm

/-- `rTopEdge` agrees with `ProperGeometricMorphisms.geometricMorphismEdge`. -/
theorem rTopEdge_eq_geometricMorphismEdge {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) :
    SSet.yonedaEquiv.symm
        (rTopEdge (X := RTopStrict.of φ.sourceTopos) (Y := RTopStrict.of φ.targetTopos)
          (isGeometricMorphism_of_geometricMorphism φ)).edge =
      geometricMorphismEdge φ := by
  apply (cancel_mono rTop.{u}.ι).1
  rw [geometricMorphismEdge_ι]
  have h1 : SSet.yonedaEquiv.symm
      (rTopEdge (X := RTopStrict.of φ.sourceTopos) (Y := RTopStrict.of φ.targetTopos)
        (isGeometricMorphism_of_geometricMorphism φ)).edge ≫ rTop.{u}.ι =
      SSet.yonedaEquiv.symm
        ((rTopEdge (X := RTopStrict.of φ.sourceTopos) (Y := RTopStrict.of φ.targetTopos)
          (isGeometricMorphism_of_geometricMorphism φ)).map rTop.{u}.ι).edge := by
    rw [SSet.yonedaEquiv_symm_comp]; rfl
  rw [h1]
  let X' := RTopStrict.of φ.sourceTopos
  let Y' := RTopStrict.of φ.targetTopos
  let e := (rTopEdge (X := X') (Y := Y') (isGeometricMorphism_of_geometricMorphism φ)).map rTop.{u}.ι
  have hprop :
      coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} (SSet.yonedaEquiv
        (SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ SSet.yonedaEquiv.symm e.edge)) = X'.val ∧
      coherentNerveVertexEquiv catInfinitySimplicial.{u + 1} (SSet.yonedaEquiv
        (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ SSet.yonedaEquiv.symm e.edge)) = Y'.val := by
    rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    refine ⟨(congrArg _ e.src_eq).trans ?_, (congrArg _ e.tgt_eq).trans ?_⟩
    · change catInfinity.vertexEquiv.{u + 1} (rTop.{u}.ι.app (op ⦋0⦌) (rTopVertex X')) = X'.val
      rw [rTopVertex_eq_toposVertex]; exact Equiv.apply_symm_apply _ _
    · change catInfinity.vertexEquiv.{u + 1} (rTop.{u}.ι.app (op ⦋0⦌) (rTopVertex Y')) = Y'.val
      rw [rTopVertex_eq_toposVertex]; exact Equiv.apply_symm_apply _ _
  have h₀ := coherentNerveEdgeEquiv_vertex (C := catInfinitySimplicial.{u + 1})
    (SSet.yonedaEquiv.symm e.edge) hprop _
    ((Equiv.apply_symm_apply _ _).trans (rTopEdge_ι_edge _)) rfl rfl
  have h₂ := (congrArg (· ≫ rTopSubcategory.{u}.inclusion.map X' Y')
    (thickenedIntervalPath_rTopEdge (X := X') (Y := Y')
      (isGeometricMorphism_of_geometricMorphism φ))).trans (rTopArrow_ι _)
  have h₃ := h₀.trans (congrArg (SSet.unitHomEquiv _) ((homMap_inclusion
    rTopSubcategory.{u} (simplicialNerveEdge (RTopStrict.hom
      (X := X') (Y := Y') (isGeometricMorphism_of_geometricMorphism φ))).edge _).trans h₂))
  have hfun : catInfinity.edgeEquiv X'.val Y'.val ⟨SSet.yonedaEquiv.symm e.edge, hprop⟩ =
      φ.pushforward :=
    (congrArg (catInfinity.homVertexEquiv X'.val Y'.val) h₃).trans
      ((catInfinity.homVertexEquiv X'.val Y'.val).apply_symm_apply φ.pushforward)
  exact congrArg Subtype.val ((Equiv.eq_symm_apply _).2 hfun)

/-- A strictly commutative square of direct image functors, as a square in `rTop`.
Here `fst : W ⟶ X` is the edge `(0,0) → (1,0)`, `snd : W ⟶ Y` is `(0,0) → (0,1)`,
`f : X ⟶ Z` is `(1,0) → (1,1)`, and `g : Y ⟶ Z` is `(0,1) → (1,1)`. -/
def rTopSquare {W X Y Z : RTopStrict.{u}} {fst : W.val.1 ⟶ X.val.1} {snd : W.val.1 ⟶ Y.val.1}
    {f : X.val.1 ⟶ Z.val.1} {g : Y.val.1 ⟶ Z.val.1}
    (hfst : IsGeometricMorphism fst) (hsnd : IsGeometricMorphism snd)
    (hf : IsGeometricMorphism f) (hg : IsGeometricMorphism g) (w : fst ≫ f = snd ≫ g) :
    (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (rTop.{u} : SSet.{u + 2}) :=
  (squareIsoNerve.hom ≫ nerveMap (commSquareDiagram (RTopStrict.hom hfst) (RTopStrict.hom hsnd)
    (RTopStrict.hom hf) (RTopStrict.hom hg) (by
      rw [RTopStrict.hom_comp, RTopStrict.hom_comp]
      simp only [w])) ≫ ordinaryToSimplicialNerve RTopStrict.{u}) ≫ rTopNerveIso.hom

/-- The four sides of `rTopSquare`. -/
theorem isSquareWithSides_rTopSquare {W X Y Z : RTopStrict.{u}} {fst : W.val.1 ⟶ X.val.1}
    {snd : W.val.1 ⟶ Y.val.1} {f : X.val.1 ⟶ Z.val.1} {g : Y.val.1 ⟶ Z.val.1}
    (hfst : IsGeometricMorphism fst) (hsnd : IsGeometricMorphism snd)
    (hf : IsGeometricMorphism f) (hg : IsGeometricMorphism g) (w : fst ≫ f = snd ≫ g) :
    IsSquareWithSides (rTopSquare hfst hsnd hf hg w) (rTopEdge hfst) (rTopEdge hsnd)
      (rTopEdge hf) (rTopEdge hg) := by
  have key {T A B : SSet.{u + 2}} {a b : A _⦋0⦌} {e : Edge a b} {t : (Δ[1] : SSet.{u + 2}) ⟶ T}
      {s : T ⟶ A} (h : SSet.yonedaEquiv.symm e.edge = t ≫ s) (F : A ⟶ B) :
      SSet.yonedaEquiv.symm (e.map F).edge = t ≫ s ≫ F := by
    rw [← Category.assoc, ← h, SSet.yonedaEquiv_symm_comp]
    rfl
  have h := isSquareWithSides_commSquareDiagram (C := RTopStrict.{u})
    (fst := RTopStrict.hom hfst) (snd := RTopStrict.hom hsnd) (f := RTopStrict.hom hf)
    (g := RTopStrict.hom hg) (by
      rw [RTopStrict.hom_comp, RTopStrict.hom_comp]
      simp only [w])
  exact ⟨key h.left _, key h.top _, key h.bottom _, key h.right _⟩

/-! ### Pullback recognition for strict squares in `RTop` -/

private theorem fibration_of_iso {K L K' L' : SSet.{u}} {p : K ⟶ L} {p' : K' ⟶ L'} (e : K' ≅ K)
    (e' : L' ≅ L) (h : p' ≫ e'.hom = e.hom ≫ p) (hp : Fibration p) : Fibration p' := by
  have h' : p' = e.hom ≫ p ≫ e'.inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h']
  infer_instance

private theorem isPullback_of_isos {C : Type*} [Category* C] {Q K L M K' L' M' : C} {q₁ : Q ⟶ K'}
    {q₂ : Q ⟶ L'} {a : K ⟶ M} {b : L ⟶ M} {a' : K' ⟶ M'} {b' : L' ⟶ M'} (h : IsPullback q₁ q₂ a' b')
    (eK : K ≅ K') (eL : L ≅ L') (eM : M ≅ M') (ha : a ≫ eM.hom = eK.hom ≫ a')
    (hb : b ≫ eM.hom = eL.hom ≫ b') : IsPullback (q₁ ≫ eK.inv) (q₂ ≫ eL.inv) a b := by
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

private theorem comp_of_isos {C : Type*} [Category* C] {H H' Q K K' : C} {c : H' ⟶ Q} {q : Q ⟶ K'}
    {k : H ⟶ K} {k' : H' ⟶ K'} (eH : H ≅ H') (eK : K ≅ K') (hk : k ≫ eK.hom = eH.hom ≫ k')
    (hc : c ≫ q = k') : (eH.hom ≫ c) ≫ q ≫ eK.inv = k := by
  rw [Category.assoc, ← Category.assoc c, hc, ← Category.assoc, ← hk, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private theorem exists_map_pullback {H K L M Q : SSet.{u}} {p : K ⟶ M} {q : L ⟶ M} {q₁ : Q ⟶ K}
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
  · obtain ⟨K⟩ := KanHomotopyCategory.homotopy_postcomp H₂ hQ.isoPullback.hom
    obtain ⟨L⟩ := KanHomotopyCategory.homotopy_precomp hQ.isoPullback.inv K
    have e₁ : (hQ.isoPullback.inv ≫ t) ≫ c ≫ hQ.isoPullback.hom =
        hQ.isoPullback.inv ≫ (t ≫ c) ≫ hQ.isoPullback.hom := by simp only [Category.assoc]
    have e₂ : 𝟙 (pullback p q) = hQ.isoPullback.inv ≫ 𝟙 Q ≫ hQ.isoPullback.hom := by simp
    rw [e₁, e₂]
    exact ⟨L⟩

private theorem isLimitDiagram_square_of_eq (H : SquarePoset.{u} ⥤ SSet.{u})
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

/-- **Strict pullback squares in `RTop`.** Let `fst : W ⟶ X`, `snd : W ⟶ Y`, `f : X ⟶ Z`, and
`g : Y ⟶ Z` be direct image functors between ∞-topoi with `fst ≫ f = snd ≫ g`. The square
`rTopSquare hfst hsnd hf hg w` is a pullback square in `rTop.{u}` if for every ∞-topos `T`,
postcomposition with `f` is a Kan fibration on `geometricMorphismCore T -` and the comparison from
`geometricMorphismCore T W` to the strict pullback of `geometricMorphismCore T X` and
`geometricMorphismCore T Y` over `geometricMorphismCore T Z` is a simplicial homotopy equivalence. -/
theorem isPullbackSquare_rTopSquare {W X Y Z : RTopStrict.{u}} {fst : W.val.1 ⟶ X.val.1}
    {snd : W.val.1 ⟶ Y.val.1} {f : X.val.1 ⟶ Z.val.1} {g : Y.val.1 ⟶ Z.val.1}
    (hfst : IsGeometricMorphism fst) (hsnd : IsGeometricMorphism snd)
    (hf : IsGeometricMorphism f) (hg : IsGeometricMorphism g) (w : fst ≫ f = snd ≫ g)
    (hfib : ∀ {T : SSet.{u + 1}}, IsInfinityTopos.{u, u + 1} T →
      Fibration (geometricMorphismCorePostcomp T hf))
    (hpb : ∀ {T : SSet.{u + 1}}, IsInfinityTopos.{u, u + 1} T →
      ∃ c : geometricMorphismCore T W.val.1 ⟶
          pullback (geometricMorphismCorePostcomp T hf) (geometricMorphismCorePostcomp T hg),
        HasSimplicialHomotopyInverse c ∧
        c ≫ pullback.fst _ _ = geometricMorphismCorePostcomp T hfst ∧
        c ≫ pullback.snd _ _ = geometricMorphismCorePostcomp T hsnd) :
    IsPullbackSquare (rTopSquare hfst hsnd hf hg w) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have : (simplicialNerveFunctor.obj rTopSimplicial.{u}).Quasicategory :=
    @SimplicialNerve.quasicategory RTopStrict.{u} _ _ kanComplex_rTopSimplicial_hom
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := ProperGeometricMorphisms.quasicategory_rTop
  have he : SimplicialMap.IsCategoricalEquivalence rTopNerveIso.{u}.hom :=
    .of_categoricalEquivalences _ (MorphismProperty.of_isIso _ _)
  let F := commSquareDiagram (RTopStrict.hom hfst) (RTopStrict.hom hsnd)
    (RTopStrict.hom hf) (RTopStrict.hom hg) (by
      rw [RTopStrict.hom_comp, RTopStrict.hom_comp]
      simp only [w])
  have hsq : horn22LeftConeIsoSquare.hom ≫ rTopSquare hfst hsnd hf hg w =
      (squareConeChart.{u + 2} ≫ nerveMap F ≫ ordinaryToSimplicialNerve RTopStrict.{u}) ≫
        rTopNerveIso.hom := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine congrArg (· ≫ rTopNerveIso.hom) ?_
    exact (Category.assoc _ _ _).symm
  rw [IsPullbackSquare, hsq]
  refine (isLimitDiagram_comp_iff_of_isCategoricalEquivalence he _).2 ?_
  refine isLimitDiagram_strictCoherentCone_of_strictKanCone kanComplex_rTopSimplicial_hom F
    squareConeChart.{u + 2} fun T ↦ ?_
  let f₁ : (⟨(0, 0)⟩ : SquarePoset.{u + 2}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let f₂ : (⟨(0, 0)⟩ : SquarePoset.{u + 2}) ⟶ ⟨(0, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let g₁ : (⟨(1, 0)⟩ : SquarePoset.{u + 2}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let g₂ : (⟨(0, 1)⟩ : SquarePoset.{u + 2}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let H := enrichedDiagramHomFunctor rTopSimplicial.{u} F T
  have e₁ : H.map f₁ = eHomWhiskerLeft SSet.{u + 2} T (RTopStrict.hom hfst) :=
    congrArg (eHomWhiskerLeft SSet.{u + 2} T) (commSquareDiagram_map₁ _ _ _ _ _ f₁)
  have e₂ : H.map f₂ = eHomWhiskerLeft SSet.{u + 2} T (RTopStrict.hom hsnd) :=
    congrArg (eHomWhiskerLeft SSet.{u + 2} T) (commSquareDiagram_map₂ _ _ _ _ _ f₂)
  have e₃ : H.map g₁ = eHomWhiskerLeft SSet.{u + 2} T (RTopStrict.hom hf) :=
    congrArg (eHomWhiskerLeft SSet.{u + 2} T) (commSquareDiagram_map₃ _ _ _ _ _ g₁)
  have e₄ : H.map g₂ = eHomWhiskerLeft SSet.{u + 2} T (RTopStrict.hom hg) :=
    congrArg (eHomWhiskerLeft SSet.{u + 2} T) (commSquareDiagram_map₄ _ _ _ _ _ g₂)
  have hfib' : Fibration (eHomWhiskerLeft SSet.{u + 2} T (RTopStrict.hom hf)) := by
    have := hfib T.property
    exact fibration_of_iso (rTopHomIso T X) (rTopHomIso T Z)
      (RTopStrict.eHomWhiskerLeft_hom T hf)
      (SplitUniverseQuillen.fibration_ulift.{u + 1, u + 2}
        (geometricMorphismCorePostcomp T.val.1 hf))
  obtain ⟨c, hc, hc₁, hc₂⟩ := hpb T.property
  have := W.val.2
  have := X.val.2
  have := Y.val.2
  have := Z.val.2
  have := kanComplex_geometricMorphismCore T.val.1 W.val.1
  have := kanComplex_geometricMorphismCore T.val.1 X.val.1
  have := kanComplex_geometricMorphismCore T.val.1 Y.val.1
  have := kanComplex_geometricMorphismCore T.val.1 Z.val.1
  have := hfib T.property
  have : Fibration (pullback.snd (geometricMorphismCorePostcomp T.val.1 hf)
      (geometricMorphismCorePostcomp T.val.1 hg)) := kanFibration_pullback_snd _ _
  have : (pullback (geometricMorphismCorePostcomp T.val.1 hf)
      (geometricMorphismCorePostcomp T.val.1 hg)).KanComplex :=
    isFibrant_of_fibration (pullback.snd _ _)
  have hQ : IsPullback (L.map (pullback.fst _ _) ≫ (rTopHomIso T X).inv)
      (L.map (pullback.snd _ _) ≫ (rTopHomIso T Y).inv)
      (eHomWhiskerLeft SSet.{u + 2} T (RTopStrict.hom hf))
      (eHomWhiskerLeft SSet.{u + 2} T (RTopStrict.hom hg)) :=
    isPullback_of_isos (isPullback_uliftFunctor (.of_hasPullback _ _))
      (rTopHomIso T X) (rTopHomIso T Y) (rTopHomIso T Z)
      (RTopStrict.eHomWhiskerLeft_hom T hf) (RTopStrict.eHomWhiskerLeft_hom T hg)
  have hc' : HasSimplicialHomotopyInverse ((rTopHomIso T W).hom ≫ L.map c) :=
    hasSimplicialHomotopyInverse_iso_ulift (kanComplex_rTopSimplicial_hom T W) _ hc
  have hc₁' : ((rTopHomIso T W).hom ≫ L.map c) ≫
      (L.map (pullback.fst _ _) ≫ (rTopHomIso T X).inv) =
      eHomWhiskerLeft SSet.{u + 2} T (RTopStrict.hom hfst) :=
    comp_of_isos (rTopHomIso T W) (rTopHomIso T X)
      (RTopStrict.eHomWhiskerLeft_hom T hfst)
      ((L.map_comp _ _).symm.trans (congrArg L.map hc₁))
  have hc₂' : ((rTopHomIso T W).hom ≫ L.map c) ≫
      (L.map (pullback.snd _ _) ≫ (rTopHomIso T Y).inv) =
      eHomWhiskerLeft SSet.{u + 2} T (RTopStrict.hom hsnd) :=
    comp_of_isos (rTopHomIso T W) (rTopHomIso T Y)
      (RTopStrict.eHomWhiskerLeft_hom T hsnd)
      ((L.map_comp _ _).symm.trans (congrArg L.map hc₂))
  obtain ⟨c'', hc'', h₁'', h₂''⟩ := exists_map_pullback hQ hc' hc₁' hc₂'
  exact isLimitDiagram_square_of_eq H
    (fun d ↦ kanComplex_rTopSimplicial_hom T (F.obj d)) e₃ e₄ hfib' c'' hc''
    (h₁''.trans e₁.symm) (h₂''.trans e₂.symm)

end

end HigherToposTheory.RTopPullbacks
