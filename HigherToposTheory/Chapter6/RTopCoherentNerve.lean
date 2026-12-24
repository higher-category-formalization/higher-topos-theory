module

public import HigherToposTheory.Chapter6.LTopCoherentNerve
public import HigherToposTheory.Chapter6.ProductDirectImages
public import HigherToposTheory.Chapter7.RTopMappingSpaces
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.NToposGeometricMorphisms
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import all HigherToposTheory.Chapter6.LTopCoherentNerve

/-!
# `RTop` as a coherent nerve, and its mapping spaces

[HTT Definition 6.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619) defines `RTop` as
the subcategory of the ∞-category of large ∞-categories whose objects are the ∞-topoi and whose
morphisms are the direct image functors of geometric morphisms. This file is the counterpart for
`RTop` of `LTopCoherentNerve`.

- `rTopSimplicial` is the simplicial category of ∞-topoi and direct image functors.
- `rTopNerveIso`: its coherent nerve is isomorphic to `RTop`, over the ∞-category of large
  ∞-categories.
- `rTopHomIso`: its Hom from `X` to `Z` is isomorphic to `geometricMorphismCore X Z`, the largest
  Kan complex in the ∞-category `Fun_*(X, Z)` of direct image functors.
- `rTopArrow_eComp_rTopHomIso`: under these isomorphisms, the composition with a direct image
  functor `f : X ⟶ Y` is the restriction along `f`.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ClosedComplementSubtopos (IsGeometricMorphism geometricMorphisms
  functorOfVertex isGeometricMorphism_comp)
open HigherToposTheory.EtaleSliceFibration (IsRightGeometricMorphism)
open scoped Simplicial

universe u

namespace HigherToposTheory.ProperGeometricMorphisms

noncomputable section

/-- A functor homotopic to a direct image functor is a direct image functor. -/
theorem isGeometricMorphism_of_areHomotopic {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {f g : X ⟶ Y} (h : AreHomotopic f g) (hf : IsGeometricMorphism f) : IsGeometricMorphism g :=
  let ⟨l, hl, hlex⟩ := hf
  ⟨l, hl.of_areHomotopic_right h, hlex⟩

/-- Between ∞-topoi the functors `IsGeometricMorphism` are the direct images of geometric
morphisms. -/
theorem isGeometricMorphism_iff_isRightGeometricMorphism {X Y : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y) (f : X ⟶ Y) :
    IsGeometricMorphism f ↔ IsRightGeometricMorphism.{u, u + 1} f :=
  ⟨fun ⟨g, hadj, hlex⟩ ↦ ⟨⟨hX, hY, f, g, hadj, hlex⟩, rfl⟩,
    fun ⟨φ, hφ⟩ ↦ hφ ▸ ⟨φ.inverseImage, φ.adjunction, φ.leftExact⟩⟩

/-- `Fun_*(X, Y)` is an ∞-category. -/
theorem quasicategory_geometricMorphisms (X Y : SSet.{u}) [Y.Quasicategory] :
    (geometricMorphisms X Y : SSet.{u}).Quasicategory := by
  have := quasicategory_ihom X Y
  exact inferInstanceAs (fullSubcategory _ _ : SSet.{u}).Quasicategory

theorem kanComplex_geometricMorphismCore (X Y : SSet.{u + 1}) [Y.Quasicategory] :
    (geometricMorphismCore X Y).KanComplex := by
  have := quasicategory_geometricMorphisms X Y
  exact equivalenceCore_kanComplex _

/-- A functor is an object of `Fun_*(X, Y)` if and only if it is a direct image functor. -/
theorem functionSpaceVertexEquiv_mem_geometricMorphisms_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    functionSpaceVertexEquiv X Y f ∈ (geometricMorphisms X Y).obj (op ⦋0⦌) ↔
      IsGeometricMorphism f := by
  rw [geometricMorphisms, mem_fullSubcategory_obj_zero]
  exact iff_of_eq (congrArg IsGeometricMorphism
    (Equiv.symm_apply_apply (functionSpaceVertexEquiv X Y) f))

/-- Composition with a direct image functor `f : X ⟶ Y`, on mapping spaces. -/
def geometricMorphismCoreRestriction {X Y : SSet.{u + 1}} {f : X ⟶ Y} (hf : IsGeometricMorphism f)
    (Z : SSet.{u + 1}) : geometricMorphismCore Y Z ⟶ geometricMorphismCore X Z :=
  equivalenceCoreMap (directImageRestriction hf Z)

/-- The simplicial category of ∞-topoi and direct image functors, as a subcategory of the
simplicial category of large ∞-categories. -/
def rTopSubcategory : SimplicialSubcategory catInfinitySimplicial.{u + 1} where
  objs X := IsInfinityTopos.{u, u + 1} X.1
  arrows X Y f := IsGeometricMorphism (catInfinity.homVertexEquiv X Y f)
  id_mem X _ := (congrArg IsGeometricMorphism (homVertexEquiv_eId X)).mpr (by
    have := X.2
    exact NToposGeometricMorphisms.isGeometricMorphism_id X.1)
  comp_mem f g hf hg := (congrArg IsGeometricMorphism (homVertexEquiv_eComp f g)).mpr
    (isGeometricMorphism_comp hf hg)
  of_edge {X Y f g} e hf := by
    have := X.2
    have := Y.2
    exact isGeometricMorphism_of_areHomotopic (areHomotopic_of_hom_edge e) hf

/-- The simplicial category of ∞-topoi and direct image functors. -/
abbrev rTopSimplicial : SmallSimplicialCategory.{u + 2} := rTopSubcategory.{u}.toSimplicialCategory

/-- A vertex of the ∞-category of large ∞-categories lies in `RTop` if and only if it is an
∞-topos. -/
theorem mem_rTop_vertex_iff_isInfinityTopos (x : (largeCatInfinity.{u}) _⦋0⦌) :
    x ∈ rTop.{u}.obj (op ⦋0⦌) ↔ IsInfinityTopos.{u, u + 1} (vertexCarrier x) := by
  refine ⟨fun h ↦ isInfinityTopos_of_mem_rTop ⟨x, h⟩, fun h ↦ ?_⟩
  have h' : (toposVertex h).1 = x := catInfinity.vertexEquiv.{u + 1}.symm_apply_apply x
  exact h' ▸ (toposVertex h).2

/-- `RTop` consists of the simplices of the coherent nerve of `rTopSimplicial`. -/
theorem range_nerve_rTopInclusion :
    Subcomplex.range (simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion) = rTop.{u} := by
  have hv (x : (largeCatInfinity.{u}) _⦋0⦌) : x ∈ rTop.{u}.obj (op ⦋0⦌) ↔
      rTopSubcategory.{u}.objs (EnrichedFunctor.obj x (SimplicialThickening.mk (ULift.up 0))) :=
    (mem_rTop_vertex_iff_isInfinityTopos x).trans
      (iff_of_eq (congrArg rTopSubcategory.{u}.objs (coherentNerveVertexEquiv_eval x)))
  have he (e : (largeCatInfinity.{u}) _⦋1⦌)
      (h₁ : (largeCatInfinity.{u}).δ 1 e ∈ rTop.{u}.obj (op ⦋0⦌))
      (h₀ : (largeCatInfinity.{u}).δ 0 e ∈ rTop.{u}.obj (op ⦋0⦌)) : e ∈ rTop.{u}.obj (op ⦋1⦌) ↔
      rTopSubcategory.{u}.IsArrow e := by
    refine (edge_mem_rTop_iff (v := ⟨_, h₁⟩) (w := ⟨_, h₀⟩) (Edge.mk' e)).trans ?_
    refine (isGeometricMorphism_iff_isRightGeometricMorphism
      ((mem_rTop_vertex_iff_isInfinityTopos _).1 h₁)
      ((mem_rTop_vertex_iff_isInfinityTopos _).1 h₀) _).symm.trans ?_
    refine Iff.trans ?_ (iff_of_eq (congrArg rTopSubcategory.{u}.IsArrow
      (Equiv.apply_symm_apply SSet.yonedaEquiv e)))
    exact (rTopSubcategory.{u}.isArrow_iff _).symm
  ext ⟨⟨n⟩⟩ σ
  refine (rTopSubcategory.{u}.mem_range_nerve_inclusion_iff σ).trans ⟨fun ⟨h₀, h₁⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hconst (α : ⦋0⦌ ⟶ ⦋n⦌) : (largeCatInfinity.{u}).map α.op σ ∈ rTop.{u}.obj (op ⦋0⦌) := by
      rw [SimplexCategory.eq_const_of_zero α]
      exact (hv _).2 (h₀ (SimplicialThickening.mk (ULift.up _)))
    refine mem_rTop_of_edges n σ fun α ↦ (he _ ?_ ?_).2 (h₁ α)
    · have h := hconst (SimplexCategory.δ 1 ≫ α)
      rwa [op_comp, Functor.map_comp_apply] at h
    · have h := hconst (SimplexCategory.δ 0 ≫ α)
      rwa [op_comp, Functor.map_comp_apply] at h
  · refine ⟨fun i ↦ ?_, fun α ↦ (he _ ?_ ?_).1 (rTop.{u}.map α.op h)⟩
    · exact (hv _).1 (rTop.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.as.down).op h)
    · exact rTop.{u}.map (SimplexCategory.δ 1).op (rTop.{u}.map α.op h)
    · exact rTop.{u}.map (SimplexCategory.δ 0).op (rTop.{u}.map α.op h)

/-- **`RTop` is a coherent nerve.** -/
def rTopNerveIso : simplicialNerveFunctor.obj rTopSimplicial.{u} ≅ (rTop.{u} : SSet.{u + 2}) :=
  haveI := rTopSubcategory.{u}.mono_nerve_inclusion
  asIso (Subcomplex.toRange (simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion)) ≪≫
    Subcomplex.eqToIso range_nerve_rTopInclusion

@[reassoc]
theorem rTopNerveIso_hom_ι : rTopNerveIso.{u}.hom ≫ rTop.{u}.ι =
    simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion := by
  rfl

/-! ### Mapping spaces -/

/-- The inclusion of the mapping space of direct image functors in the enriched Hom of `Cat∞`. -/
private def coreInclusion (X Z : SmallQuasicategory.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore X.1 Z.1) ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore ((ihom X.1).obj Z.1) : SSet.{u + 1}) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (geometricMorphisms X.1 Z.1).ι)

private theorem mono_coreInclusion (X Z : SmallQuasicategory.{u + 1}) :
    Mono (coreInclusion X Z) := by
  have : Mono (equivalenceCoreMap (geometricMorphisms X.1 Z.1).ι) := by
    have : Mono (equivalenceCoreMap (geometricMorphisms X.1 Z.1).ι ≫
        (equivalenceCore ((ihom X.1).obj Z.1)).ι) := by
      rw [equivalenceCoreMap_ι]
      exact mono_comp _ _
    exact mono_of_mono _ (equivalenceCore ((ihom X.1).obj Z.1)).ι
  rw [NatTrans.mono_iff_mono_app] at this ⊢
  intro n
  have hn := (mono_iff_injective _).1 (this n)
  exact (mono_iff_injective _).2 fun a b h ↦
    ULift.down_injective (hn (congrArg ULift.down h))

private theorem mem_range_coreInclusion_iff (X Z : SmallQuasicategory.{u + 1})
    {n : SimplexCategoryᵒᵖ} (x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore ((ihom X.1).obj Z.1) : SSet.{u + 1})).obj n) :
    x ∈ (Subcomplex.range (coreInclusion X Z)).obj n ↔
      x.down.val ∈ (geometricMorphisms X.1 Z.1).obj n := by
  have := X.2
  have := Z.2
  have : ((ihom X.1).obj Z.1).Quasicategory := quasicategory_ihom _ _
  have : (geometricMorphisms X.1 Z.1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_geometricMorphisms _ _
  constructor
  · rintro ⟨y, rfl⟩
    exact y.down.val.property
  · intro h
    refine ⟨ULift.up ⟨⟨x.down.val, h⟩, fun θ ↦ ?_⟩, rfl⟩
    refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
    refine SliceClassification.isIso_homMk_of_fullSubcategory_ι
      ⟨_, rfl⟩ _ ?_
    exact (isIso_homMk_iff_nonempty_invStruct _).2 (x.down.property θ)

/-- The Hom of the subcategory in the enriched Hom of `Cat∞`, as natural equivalences. -/
private def homInclusionCore (X Z : SmallQuasicategory.{u + 1}) :
    (rTopSubcategory.{u}.hom X Z : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore ((ihom X.1).obj Z.1) : SSet.{u + 1}) :=
  (rTopSubcategory.{u}.hom X Z).ι ≫ (catInfinity.homIsoULiftEquivalenceCore X Z).hom

private theorem mono_homInclusionCore (X Z : SmallQuasicategory.{u + 1}) :
    Mono (homInclusionCore X Z) := by
  have : Mono (catInfinity.homIsoULiftEquivalenceCore X Z).hom := IsIso.mono_of_iso _
  have : Mono (rTopSubcategory.{u}.hom X Z).ι := inferInstance
  exact @mono_comp _ _ _ _ _ _ this _ ‹_›

private theorem range_homInclusionCore (X Z : SmallQuasicategory.{u + 1}) :
    Subcomplex.range (homInclusionCore X Z) = Subcomplex.range (coreInclusion X Z) := by
  have := X.2
  have := Z.2
  have key (v : (X ⟶[SSet.{u + 2}] Z) _⦋0⦌) : rTopSubcategory.{u}.arrows X Z v ↔
      ((catInfinity.homIsoULiftEquivalenceCore X Z).hom.app (op ⦋0⦌) v).down.val ∈
        (geometricMorphisms X.1 Z.1).obj (op ⦋0⦌) := by
    rw [homIsoULift_app_vertex]
    exact (functionSpaceVertexEquiv_mem_geometricMorphisms_iff _).symm
  have key' {n : SimplexCategoryᵒᵖ} (y : (X ⟶[SSet.{u + 2}] Z).obj n) :
      y ∈ (rTopSubcategory.{u}.hom X Z).obj n ↔
        ((catInfinity.homIsoULiftEquivalenceCore X Z).hom.app n y).down.val ∈
          (geometricMorphisms X.1 Z.1).obj n := by
    obtain ⟨P, hP⟩ : ∃ P, geometricMorphisms X.1 Z.1 = fullSubcategory _ P := ⟨_, rfl⟩
    rw [hP]
    refine forall_congr' fun i ↦ (key _).trans ?_
    rw [hP]
    refine Iff.trans (iff_of_eq ?_) (mem_fullSubcategory_obj_zero _ _)
    exact congrArg (fun x ↦ x.down.val ∈ (fullSubcategory _ P).obj (op ⦋0⦌))
      (NatTrans.naturality_apply (catInfinity.homIsoULiftEquivalenceCore X Z).hom i.op y)
  have hr {n : SimplexCategoryᵒᵖ} (x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore ((ihom X.1).obj Z.1) : SSet.{u + 1})).obj n) :=
    mem_range_coreInclusion_iff X Z x
  generalize geometricMorphisms X.1 Z.1 = S at key' hr
  ext n x
  refine Iff.trans ?_ (hr x).symm
  constructor
  · rintro ⟨y, rfl⟩
    exact (key' y.val).1 y.property
  · intro h
    have hx := ConcreteCategory.congr_hom
      (congr_app (catInfinity.homIsoULiftEquivalenceCore X Z).inv_hom_id n) x
    exact ⟨⟨_, (key' ((catInfinity.homIsoULiftEquivalenceCore X Z).inv.app n x)).2
      ((congrArg (fun z ↦ z.down.val ∈ S.obj n) hx).mpr h)⟩, hx⟩

private theorem exists_rTopHomIso (X Z : SmallQuasicategory.{u + 1}) :
    ∃ e : (rTopSubcategory.{u}.hom X Z : SSet.{u + 2}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore X.1 Z.1),
      e.hom ≫ coreInclusion X Z = homInclusionCore X Z := by
  have := mono_homInclusionCore X Z
  have := mono_coreInclusion X Z
  exact exists_iso_of_range_eq _ _ (range_homInclusionCore X Z)

/-- The mapping space of direct image functors in the functor ∞-category of the lifted
∞-categories. -/
private def coreLift (X Z : SmallQuasicategory.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore X.1 Z.1) ⟶
      catInfinity.funSpace X Z :=
  coreInclusion X Z ≫
    (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom X.1).obj Z.1)).ι ≫
      simplicialULiftExpComparison.{u + 1, u + 2} X.1 Z.1

private theorem mono_coreLift (X Z : SmallQuasicategory.{u + 1}) : Mono (coreLift X Z) := by
  have := mono_coreInclusion X Z
  have h := catInfinity.homIsoULiftEquivalenceCore_hom_comp X Z
  rw [← Iso.eq_inv_comp] at h
  unfold coreLift
  rw [h]
  infer_instance

private theorem coreLift_eq (X Z : SmallQuasicategory.{u + 1}) : coreLift X Z =
    (SSet.uliftFunctor.{u + 2, u + 1}).map ((equivalenceCore (geometricMorphisms X.1 Z.1 :
      SSet.{u + 1})).ι ≫ (geometricMorphisms X.1 Z.1).ι) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} X.1 Z.1 := by
  have h : coreInclusion X Z ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCore ((ihom X.1).obj Z.1)).ι = (SSet.uliftFunctor.{u + 2, u + 1}).map
        ((equivalenceCore (geometricMorphisms X.1 Z.1 : SSet.{u + 1})).ι ≫
          (geometricMorphisms X.1 Z.1).ι) :=
    ((SSet.uliftFunctor.{u + 2, u + 1}).map_comp _ _).symm.trans
      (congrArg _ (equivalenceCoreMap_ι _))
  rw [coreLift, reassoc_of% h]
  rfl

private theorem coreLift_restriction {X Y : SmallQuasicategory.{u + 1}} {f : X.1 ⟶ Y.1}
    (hf : IsGeometricMorphism f) (Z : SmallQuasicategory.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).map (geometricMorphismCoreRestriction hf Z.1) ≫
      coreLift X Z =
      coreLift Y Z ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map f)).app (catInfinity.lift Z) := by
  have h : geometricMorphismCoreRestriction hf Z.1 ≫ (equivalenceCore (geometricMorphisms X.1 Z.1 :
      SSet.{u + 1})).ι ≫ (geometricMorphisms X.1 Z.1).ι =
        ((equivalenceCore (geometricMorphisms Y.1 Z.1 : SSet.{u + 1})).ι ≫
          (geometricMorphisms Y.1 Z.1).ι) ≫ (pre f).app Z.1 := by
    refine (equivalenceCoreMap_ι_assoc _ _).trans ?_
    rw [directImageRestriction_ι, Category.assoc]
  rw [coreLift_eq, coreLift_eq]
  exact functor_square (SSet.uliftFunctor.{u + 2, u + 1}) h (simplicialULiftExpComparison_pre f Z.1)

private def homLift (X Z : SmallQuasicategory.{u + 1}) :
    (rTopSubcategory.{u}.hom X Z : SSet.{u + 2}) ⟶ catInfinity.funSpace X Z :=
  (rTopSubcategory.{u}.hom X Z).ι ≫ catInfinity.homInclusion X Z

private theorem range_homPointEquiv_le {X Y : SmallQuasicategory.{u + 1}} {f : X.1 ⟶ Y.1}
    (hf : IsGeometricMorphism f) :
    Subcomplex.range (catInfinity.homPointEquiv X Y f) ≤ rTopSubcategory.{u}.hom X Y := by
  rintro n _ ⟨a, rfl⟩ i
  have h : IsGeometricMorphism (catInfinity.homVertexEquiv X Y
      ((catInfinity.homVertexEquiv X Y).symm f)) := by
    rwa [Equiv.apply_symm_apply]
  exact (congrArg (rTopSubcategory.{u}.arrows X Y)
    (NatTrans.naturality_apply (catInfinity.homPointEquiv X Y f) i.op a)).mp h

private theorem homLift_comp {X Y : SmallQuasicategory.{u + 1}} {f : X.1 ⟶ Y.1}
    (a : 𝟙_ SSet.{u + 2} ⟶ (rTopSubcategory.{u}.hom X Y : SSet.{u + 2}))
    (ha : a ≫ (rTopSubcategory.{u}.hom X Y).ι = catInfinity.homPointEquiv X Y f)
    (Z : SmallQuasicategory.{u + 1}) :
    ((λ_ _).inv ≫ a ▷ _ ≫ rTopSubcategory.{u}.comp X Y Z) ≫ homLift X Z = homLift Y Z ≫
      (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map f)).app (catInfinity.lift Z) := by
  have h₁ : rTopSubcategory.{u}.comp X Y Z ≫ homLift X Z =
      (homLift X Y ⊗ₘ homLift Y Z) ≫
        MonoidalClosed.comp (catInfinity.lift X) (catInfinity.lift Y) (catInfinity.lift Z) := by
    refine (rTopSubcategory.{u}.comp_ι_assoc X Y Z (catInfinity.homInclusion X Z)).trans ?_
    exact (congrArg (_ ≫ ·) (catInfinity.eComp_homInclusion X Y Z)).trans
      (tensorHom_comp_tensorHom_assoc _ _ _ _ _)
  have h₂ : a ≫ homLift X Y = curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map f) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ha)).trans
      (catInfinity.homPointEquiv_homInclusion f)
  exact unit_whisker_comp h₁ h₂

private theorem exists_homIso (X Z : SmallQuasicategory.{u + 1}) :
    ∃ e : (rTopSubcategory.{u}.hom X Z : SSet.{u + 2}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore X.1 Z.1),
      e.hom ≫ coreLift X Z = homLift X Z := by
  obtain ⟨e, he⟩ := exists_rTopHomIso X Z
  refine ⟨e, ?_⟩
  rw [coreLift, reassoc_of% he]
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (catInfinity.homIsoULiftEquivalenceCore_hom_comp X Z))

/-- **Mapping spaces of `RTop`.** The enriched Hom of `rTopSimplicial` from `X` to `Z` is the
largest Kan complex in `Fun_*(X, Z)`. -/
@[no_expose] def rTopHomIso (X Z : rTopSimplicial.{u}) : (X ⟶[SSet.{u + 2}] Z) ≅
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore X.val.1 Z.val.1) :=
  (exists_homIso X.val Z.val).choose

/-- The enriched Homs of `rTopSimplicial` are Kan complexes. -/
theorem kanComplex_rTopSimplicial_hom (X Z : rTopSimplicial.{u}) :
    (X ⟶[SSet.{u + 2}] Z).KanComplex := by
  have := Z.val.2
  have := kanComplex_geometricMorphismCore X.val.1 Z.val.1
  have h : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
    (geometricMorphismCore X.val.1 Z.val.1)).KanComplex := inferInstance
  exact kanComplex_of_iso (rTopHomIso X Z).symm

/-- A direct image functor as an arrow of `rTopSimplicial`. -/
@[no_expose] def rTopArrow {X Y : rTopSimplicial.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsGeometricMorphism f) : 𝟙_ SSet.{u + 2} ⟶ (X ⟶[SSet.{u + 2}] Y) :=
  Subcomplex.lift (catInfinity.homPointEquiv X.val Y.val f) (range_homPointEquiv_le hf)

/-- The arrow of `rTopSimplicial` given by `f` is the arrow of `Cat∞` given by `f`. -/
theorem rTopArrow_ι {X Y : rTopSimplicial.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsGeometricMorphism f) :
    rTopArrow hf ≫ rTopSubcategory.{u}.inclusion.map X Y =
      catInfinity.homPointEquiv X.val Y.val f :=
  Subcomplex.lift_ι _ _

/-- Composition with an direct image functor `f : X ⟶ Y` in the simplicial category
`rTopSimplicial` is the restriction along `f`. -/
theorem rTopArrow_eComp_rTopHomIso {X Y : rTopSimplicial.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsGeometricMorphism f) (Z : rTopSimplicial.{u}) :
    ((λ_ _).inv ≫ rTopArrow hf ▷ _ ≫ eComp SSet.{u + 2} X Y Z) ≫ (rTopHomIso X Z).hom =
      (rTopHomIso Y Z).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (geometricMorphismCoreRestriction hf Z.val.1) := by
  have := mono_coreLift X.val Z.val
  have h₁ : (rTopHomIso X Z).hom ≫ coreLift X.val Z.val = homLift X.val Z.val :=
    (exists_homIso X.val Z.val).choose_spec
  have h₂ : (rTopHomIso Y Z).hom ≫ coreLift Y.val Z.val = homLift Y.val Z.val :=
    (exists_homIso Y.val Z.val).choose_spec
  refine (cancel_mono (coreLift X.val Z.val)).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine (homLift_comp _ (rTopArrow_ι hf) Z.val).trans ((congrArg (· ≫ _) h₂.symm).trans ?_)
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (coreLift_restriction hf Z.val)).symm.trans ?_)
  exact (Category.assoc _ _ _).symm

end

end HigherToposTheory.ProperGeometricMorphisms
