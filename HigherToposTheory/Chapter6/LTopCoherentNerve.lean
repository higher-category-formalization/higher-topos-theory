module

public import HigherToposTheory.Chapter2.SimplicialSubcategories
public import HigherToposTheory.Chapter3.CatInfinityMappingSpaces
public import HigherToposTheory.Chapter6.LTopSubcategory
public import HigherToposTheory.Chapter6.SliceMappingSpaces
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom

/-!
# `LTop` as a coherent nerve, and its mapping spaces

[HTT Definition 6.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619) defines `LTop` as
a subcategory of the ∞-category of large ∞-categories. The latter is the coherent nerve of a
simplicial category, whose Hom from `X` to `Z` is the largest Kan complex in `Fun(X, Z)`.

- `lTopSimplicial` is the simplicial category of ∞-topoi and inverse image functors.
- `lTopNerveIso`: its coherent nerve is isomorphic to `LTop`, over the ∞-category of large
  ∞-categories.
- `lTopHomIso`: its Hom from `X` to `Z` is isomorphic to `inverseImageCore X Z`, the largest Kan
  complex in the ∞-category `Fun*(X, Z)` of inverse image functors.
- `lTopArrow_eComp_lTopHomIso`: under these isomorphisms, the composition with an inverse image
  functor `f : X ⟶ Y` is the restriction along `f`.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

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

/-- An edge of the enriched Hom of `Cat∞` is a natural equivalence between its endpoints. -/
theorem areHomotopic_of_hom_edge {C D : SmallQuasicategory.{u}}
    {f g : (C ⟶[SSet.{u + 1}] D) _⦋0⦌} (e : Edge f g) :
    AreHomotopic (catInfinity.homVertexEquiv C D f) (catInfinity.homVertexEquiv C D g) := by
  have := D.2
  let e' := e.map (catInfinity.homIsoULiftEquivalenceCore C D).hom
  let s := e'.edge.down
  refine (areHomotopic_iff_exists_equivalenceEdge _ _).2 ⟨s.val, ?_, ?_, ?_⟩
  · rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact congrArg (fun x ↦ x.down.val) (e'.src_eq.trans (homIsoULift_app_vertex f))
  · rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact congrArg (fun x ↦ x.down.val) (e'.tgt_eq.trans (homIsoULift_app_vertex g))
  · have : ((ihom C.1).obj D.1).Quasicategory := quasicategory_ihom _ _
    exact (isGreatest_equivalences_equivalenceCore ((ihom C.1).obj D.1)).1 s

/-- The enriched identity corresponds to the identity functor. -/
theorem homVertexEquiv_eId (X : SmallQuasicategory.{u}) :
    catInfinity.homVertexEquiv X X (SSet.unitHomEquiv _ (eId SSet.{u + 1} X)) = 𝟙 X.1 := by
  rw [← catInfinity.homPointEquiv_id]
  exact (catInfinity.homVertexEquiv X X).apply_symm_apply (𝟙 X.1)

/-- Composition of vertices of the enriched Homs of `Cat∞` is composition of functors. -/
theorem homVertexEquiv_eComp {X Y Z : SmallQuasicategory.{u}} (f : (X ⟶[SSet.{u + 1}] Y) _⦋0⦌)
    (g : (Y ⟶[SSet.{u + 1}] Z) _⦋0⦌) :
    catInfinity.homVertexEquiv X Z ((eComp SSet.{u + 1} X Y Z).app (op ⦋0⦌) (f, g)) =
      catInfinity.homVertexEquiv X Y f ≫ catInfinity.homVertexEquiv Y Z g := by
  have h := catInfinity.homVertexEquiv_symm_comp (catInfinity.homVertexEquiv X Y f)
    (catInfinity.homVertexEquiv Y Z g)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  rw [h, Equiv.apply_symm_apply]

/-- The simplicial category of ∞-topoi and inverse image functors, as a subcategory of the
simplicial category of large ∞-categories. -/
def lTopSubcategory : SimplicialSubcategory catInfinitySimplicial.{u + 1} where
  objs X := IsInfinityTopos.{u, u + 1} X.1
  arrows X Y f := IsLTopMorphism.{u} (catInfinity.homVertexEquiv X Y f)
  id_mem X _ := (congrArg IsLTopMorphism.{u} (homVertexEquiv_eId X)).mpr (isLTopMorphism_id X.1)
  comp_mem f g hf hg := (congrArg IsLTopMorphism.{u} (homVertexEquiv_eComp f g)).mpr (hf.comp hg)
  of_edge {X Y f g} e hf := by
    have := Y.2
    exact (isLTopMorphism_iff_of_areHomotopic (areHomotopic_of_hom_edge e)).1 hf

/-- The simplicial category of ∞-topoi and inverse image functors. -/
abbrev lTopSimplicial : SmallSimplicialCategory.{u + 2} := lTopSubcategory.{u}.toSimplicialCategory

/-- `LTop` consists of the simplices of the coherent nerve of `lTopSimplicial`. -/
theorem range_nerve_lTopInclusion :
    Subcomplex.range (simplicialNerveFunctor.map lTopSubcategory.{u}.inclusion) = LTop.{u} := by
  have hv (x : (largeCatInfinity.{u}) _⦋0⦌) : x ∈ LTop.{u}.obj (op ⦋0⦌) ↔
      lTopSubcategory.{u}.objs (EnrichedFunctor.obj x (SimplicialThickening.mk (ULift.up 0))) :=
    (mem_LTop_vertex_iff x).trans
      (iff_of_eq (congrArg lTopSubcategory.{u}.objs (coherentNerveVertexEquiv_eval x)))
  have he (e : (largeCatInfinity.{u}) _⦋1⦌) : e ∈ LTop.{u}.obj (op ⦋1⦌) ↔
      (largeCatInfinity.{u}).δ 1 e ∈ LTop.{u}.obj (op ⦋0⦌) ∧
      (largeCatInfinity.{u}).δ 0 e ∈ LTop.{u}.obj (op ⦋0⦌) ∧
      lTopSubcategory.{u}.IsArrow e := by
    rw [mem_LTop_edge_iff, mem_LTop_vertex_iff, mem_LTop_vertex_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    refine Iff.trans ?_ (iff_of_eq (congrArg lTopSubcategory.{u}.IsArrow
      (Equiv.apply_symm_apply SSet.yonedaEquiv e)))
    exact (lTopSubcategory.{u}.isArrow_iff _).symm
  ext ⟨⟨n⟩⟩ σ
  refine (lTopSubcategory.{u}.mem_range_nerve_inclusion_iff σ).trans ⟨fun ⟨h₀, h₁⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hvert (i : Fin (n + 1)) : (largeCatInfinity.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ ∈ LTop.{u}.obj (op ⦋0⦌) :=
      (hv _).2 (h₀ (SimplicialThickening.mk (ULift.up i)))
    have hconst (α : ⦋0⦌ ⟶ ⦋n⦌) : (largeCatInfinity.{u}).map α.op σ ∈ LTop.{u}.obj (op ⦋0⦌) := by
      rw [SimplexCategory.eq_const_of_zero α]
      exact hvert _
    refine isVertexEdgeDetermined_LTop σ hvert fun α ↦ (he _).2 ⟨?_, ?_, h₁ α⟩
    · have h := hconst (SimplexCategory.δ 1 ≫ α)
      rwa [op_comp, Functor.map_comp_apply] at h
    · have h := hconst (SimplexCategory.δ 0 ≫ α)
      rwa [op_comp, Functor.map_comp_apply] at h
  · refine ⟨fun i ↦ ?_, fun α ↦ ((he _).1 (LTop.{u}.map α.op h)).2.2⟩
    exact (hv _).1 (LTop.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.as.down).op h)

/-- **`LTop` is a coherent nerve.** -/
def lTopNerveIso : simplicialNerveFunctor.obj lTopSimplicial.{u} ≅ (LTop.{u} : SSet.{u + 2}) :=
  haveI := lTopSubcategory.{u}.mono_nerve_inclusion
  asIso (Subcomplex.toRange (simplicialNerveFunctor.map lTopSubcategory.{u}.inclusion)) ≪≫
    Subcomplex.eqToIso range_nerve_lTopInclusion

@[reassoc]
theorem lTopNerveIso_hom_ι : lTopNerveIso.{u}.hom ≫ LTop.{u}.ι =
    simplicialNerveFunctor.map lTopSubcategory.{u}.inclusion := by
  rfl

/-! ### Mapping spaces -/

/-- For functors between ∞-topoi, the arrows of `LTop` are the inverse image functors. -/
theorem isInverseImageFunctor_iff_isLTopMorphism {X Z : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) [Z.Quasicategory] (f : X ⟶ Z) :
    IsInverseImageFunctor f ↔ IsLTopMorphism.{u} f := by
  have := IsInfinityTopos.quasicategory_ambient hX
  refine and_congr_right fun _ ↦ ⟨IsLeftExact.preservesFiniteLimits, fun h ↦ ?_⟩
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams
    (IsInfinityTopos.admitsFiniteColimits_op hX) f).2
    fun K _ q hq ↦ h K q hq

private theorem exists_iso_of_range_eq {A B C : SSet.{u}} (i : A ⟶ C) (j : B ⟶ C) [Mono i] [Mono j]
    (h : Subcomplex.range i = Subcomplex.range j) : ∃ e : A ≅ B, e.hom ≫ j = i := by
  refine ⟨asIso (Subcomplex.toRange i) ≪≫ Subcomplex.eqToIso h ≪≫
    (asIso (Subcomplex.toRange j)).symm, ?_⟩
  have hj : inv (Subcomplex.toRange j) ≫ j = (Subcomplex.range j).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  simp only [Iso.trans_hom, Category.assoc, Iso.symm_hom, asIso_inv, asIso_hom, hj]
  rfl

/-- The inclusion of the mapping space of inverse image functors in the enriched Hom of `Cat∞`. -/
private def coreInclusion (X Z : SmallQuasicategory.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (inverseImageCore X.1 Z.1) ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore ((ihom X.1).obj Z.1) : SSet.{u + 1}) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (inverseImageFunctors X.1 Z.1).ι)

private theorem mono_coreInclusion (X Z : SmallQuasicategory.{u + 1}) :
    Mono (coreInclusion X Z) := by
  have : Mono (equivalenceCoreMap (inverseImageFunctors X.1 Z.1).ι) := by
    have : Mono (equivalenceCoreMap (inverseImageFunctors X.1 Z.1).ι ≫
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
      x.down.val ∈ (inverseImageFunctors X.1 Z.1).obj n := by
  have := X.2
  have := Z.2
  have : ((ihom X.1).obj Z.1).Quasicategory := quasicategory_ihom _ _
  have : (inverseImageFunctors X.1 Z.1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_inverseImageFunctors _ _
  constructor
  · rintro ⟨y, rfl⟩
    exact y.down.val.property
  · intro h
    refine ⟨ULift.up ⟨⟨x.down.val, h⟩, fun θ ↦ ?_⟩, rfl⟩
    refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
    refine SliceClassification.isIso_homMk_of_fullSubcategory_ι
      (exists_inverseImageFunctors_eq _ _) _ ?_
    exact (isIso_homMk_iff_nonempty_invStruct _).2 (x.down.property θ)

/-- The Hom of the subcategory in the enriched Hom of `Cat∞`, as natural equivalences. -/
private def homInclusionCore (X Z : SmallQuasicategory.{u + 1}) :
    (lTopSubcategory.{u}.hom X Z : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore ((ihom X.1).obj Z.1) : SSet.{u + 1}) :=
  (lTopSubcategory.{u}.hom X Z).ι ≫ (catInfinity.homIsoULiftEquivalenceCore X Z).hom

private theorem mono_homInclusionCore (X Z : SmallQuasicategory.{u + 1}) :
    Mono (homInclusionCore X Z) := by
  have : Mono (catInfinity.homIsoULiftEquivalenceCore X Z).hom := IsIso.mono_of_iso _
  have : Mono (lTopSubcategory.{u}.hom X Z).ι := inferInstance
  exact @mono_comp _ _ _ _ _ _ this _ ‹_›

private theorem range_homInclusionCore (X Z : SmallQuasicategory.{u + 1})
    (hX : IsInfinityTopos.{u, u + 1} X.1) :
    Subcomplex.range (homInclusionCore X Z) = Subcomplex.range (coreInclusion X Z) := by
  have := X.2
  have := Z.2
  have key (v : (X ⟶[SSet.{u + 2}] Z) _⦋0⦌) : lTopSubcategory.{u}.arrows X Z v ↔
      ((catInfinity.homIsoULiftEquivalenceCore X Z).hom.app (op ⦋0⦌) v).down.val ∈
        (inverseImageFunctors X.1 Z.1).obj (op ⦋0⦌) := by
    rw [homIsoULift_app_vertex, mem_inverseImageFunctors]
    refine Iff.trans ?_ (iff_of_eq (congrArg IsInverseImageFunctor
      (Equiv.symm_apply_apply _ (catInfinity.homVertexEquiv X Z v)))).symm
    exact (isInverseImageFunctor_iff_isLTopMorphism hX _).symm
  have key' {n : SimplexCategoryᵒᵖ} (y : (X ⟶[SSet.{u + 2}] Z).obj n) :
      y ∈ (lTopSubcategory.{u}.hom X Z).obj n ↔
        ((catInfinity.homIsoULiftEquivalenceCore X Z).hom.app n y).down.val ∈
          (inverseImageFunctors X.1 Z.1).obj n := by
    obtain ⟨P, hP⟩ := exists_inverseImageFunctors_eq X.1 Z.1
    rw [hP]
    refine forall_congr' fun i ↦ (key _).trans ?_
    rw [hP]
    refine Iff.trans (iff_of_eq ?_) (mem_fullSubcategory_obj_zero _ _)
    exact congrArg (fun x ↦ x.down.val ∈ (fullSubcategory _ P).obj (op ⦋0⦌))
      (NatTrans.naturality_apply (catInfinity.homIsoULiftEquivalenceCore X Z).hom i.op y)
  ext n x
  refine Iff.trans ?_ (mem_range_coreInclusion_iff X Z x).symm
  constructor
  · rintro ⟨y, rfl⟩
    exact (key' y.val).1 y.property
  · intro h
    have hx := ConcreteCategory.congr_hom
      (congr_app (catInfinity.homIsoULiftEquivalenceCore X Z).inv_hom_id n) x
    exact ⟨⟨_, (key' ((catInfinity.homIsoULiftEquivalenceCore X Z).inv.app n x)).2
      ((congrArg (fun z ↦ z.down.val ∈ (inverseImageFunctors X.1 Z.1).obj n) hx).mpr h)⟩, hx⟩

private theorem exists_lTopHomIso (X Z : SmallQuasicategory.{u + 1})
    (hX : IsInfinityTopos.{u, u + 1} X.1) :
    ∃ e : (lTopSubcategory.{u}.hom X Z : SSet.{u + 2}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj (inverseImageCore X.1 Z.1),
      e.hom ≫ coreInclusion X Z = homInclusionCore X Z := by
  have := mono_homInclusionCore X Z
  have := mono_coreInclusion X Z
  exact exists_iso_of_range_eq _ _ (range_homInclusionCore X Z hX)

/-- The mapping space of inverse image functors in the functor ∞-category of the lifted
∞-categories. -/
private def coreLift (X Z : SmallQuasicategory.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (inverseImageCore X.1 Z.1) ⟶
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
    (SSet.uliftFunctor.{u + 2, u + 1}).map ((equivalenceCore (inverseImageFunctors X.1 Z.1 :
      SSet.{u + 1})).ι ≫ (inverseImageFunctors X.1 Z.1).ι) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} X.1 Z.1 := by
  have h : coreInclusion X Z ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCore ((ihom X.1).obj Z.1)).ι = (SSet.uliftFunctor.{u + 2, u + 1}).map
        ((equivalenceCore (inverseImageFunctors X.1 Z.1 : SSet.{u + 1})).ι ≫
          (inverseImageFunctors X.1 Z.1).ι) :=
    ((SSet.uliftFunctor.{u + 2, u + 1}).map_comp _ _).symm.trans
      (congrArg _ (equivalenceCoreMap_ι _))
  rw [coreLift, reassoc_of% h]
  rfl

private theorem functor_square {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A B K L : C}
    {r : A ⟶ B} {i : B ⟶ K} {j : A ⟶ L} {p : L ⟶ K} {K' L' : D} {φ : F.obj K ⟶ K'}
    {ψ : F.obj L ⟶ L'} {p' : L' ⟶ K'} (h : r ≫ i = j ≫ p) (hφ : F.map p ≫ φ = ψ ≫ p') :
    F.map r ≫ F.map i ≫ φ = (F.map j ≫ ψ) ≫ p' := by
  rw [← F.map_comp_assoc, h, F.map_comp_assoc, hφ, Category.assoc]

private theorem unit_whisker_comp {V : Type*} [Category V] [MonoidalCategory V] [MonoidalClosed V]
    {X Y Z P Q R : V} {f : X ⟶ Y} {a : 𝟙_ V ⟶ P} {p : P ⟶ (ihom X).obj Y} {q : Q ⟶ (ihom Y).obj Z}
    {c : P ⊗ Q ⟶ R} {r : R ⟶ (ihom X).obj Z} (h₁ : c ≫ r = (p ⊗ₘ q) ≫ MonoidalClosed.comp X Y Z)
    (h₂ : a ≫ p = curry' f) :
    ((λ_ Q).inv ≫ a ▷ Q ≫ c) ≫ r = q ≫ (pre f).app Z := by
  rw [Category.assoc, Category.assoc, h₁, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, h₂, tensorHom_def', Category.assoc, curry'_whiskerRight_comp,
    leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

private theorem coreLift_restriction {X Y : SmallQuasicategory.{u + 1}} {f : X.1 ⟶ Y.1}
    (hf : IsInverseImageFunctor f) (Z : SmallQuasicategory.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).map (inverseImageCoreRestriction hf Z.1) ≫ coreLift X Z =
      coreLift Y Z ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map f)).app (catInfinity.lift Z) := by
  have h : inverseImageCoreRestriction hf Z.1 ≫ (equivalenceCore (inverseImageFunctors X.1 Z.1 :
      SSet.{u + 1})).ι ≫ (inverseImageFunctors X.1 Z.1).ι =
        ((equivalenceCore (inverseImageFunctors Y.1 Z.1 : SSet.{u + 1})).ι ≫
          (inverseImageFunctors Y.1 Z.1).ι) ≫ (pre f).app Z.1 := by
    refine (equivalenceCoreMap_ι_assoc _ _).trans ?_
    rw [inverseImageRestriction_ι, Category.assoc]
  rw [coreLift_eq, coreLift_eq]
  exact functor_square (SSet.uliftFunctor.{u + 2, u + 1}) h (simplicialULiftExpComparison_pre f Z.1)

private def homLift (X Z : SmallQuasicategory.{u + 1}) :
    (lTopSubcategory.{u}.hom X Z : SSet.{u + 2}) ⟶ catInfinity.funSpace X Z :=
  (lTopSubcategory.{u}.hom X Z).ι ≫ catInfinity.homInclusion X Z

private theorem range_homPointEquiv_le {X Y : SmallQuasicategory.{u + 1}} {f : X.1 ⟶ Y.1}
    (hf : IsLTopMorphism.{u} f) :
    Subcomplex.range (catInfinity.homPointEquiv X Y f) ≤ lTopSubcategory.{u}.hom X Y := by
  rintro n _ ⟨a, rfl⟩ i
  have h : IsLTopMorphism.{u} (catInfinity.homVertexEquiv X Y
      ((catInfinity.homVertexEquiv X Y).symm f)) := by
    rwa [Equiv.apply_symm_apply]
  exact (congrArg (lTopSubcategory.{u}.arrows X Y)
    (NatTrans.naturality_apply (catInfinity.homPointEquiv X Y f) i.op a)).mp h

private theorem homLift_comp {X Y : SmallQuasicategory.{u + 1}} {f : X.1 ⟶ Y.1}
    (a : 𝟙_ SSet.{u + 2} ⟶ (lTopSubcategory.{u}.hom X Y : SSet.{u + 2}))
    (ha : a ≫ (lTopSubcategory.{u}.hom X Y).ι = catInfinity.homPointEquiv X Y f)
    (Z : SmallQuasicategory.{u + 1}) :
    ((λ_ _).inv ≫ a ▷ _ ≫ lTopSubcategory.{u}.comp X Y Z) ≫ homLift X Z = homLift Y Z ≫
      (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map f)).app (catInfinity.lift Z) := by
  have h₁ : lTopSubcategory.{u}.comp X Y Z ≫ homLift X Z =
      (homLift X Y ⊗ₘ homLift Y Z) ≫
        MonoidalClosed.comp (catInfinity.lift X) (catInfinity.lift Y) (catInfinity.lift Z) := by
    refine (lTopSubcategory.{u}.comp_ι_assoc X Y Z (catInfinity.homInclusion X Z)).trans ?_
    exact (congrArg (_ ≫ ·) (catInfinity.eComp_homInclusion X Y Z)).trans
      (tensorHom_comp_tensorHom_assoc _ _ _ _ _)
  have h₂ : a ≫ homLift X Y = curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map f) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ha)).trans
      (catInfinity.homPointEquiv_homInclusion f)
  exact unit_whisker_comp h₁ h₂

private theorem exists_homIso (X Z : SmallQuasicategory.{u + 1})
    (hX : IsInfinityTopos.{u, u + 1} X.1) :
    ∃ e : (lTopSubcategory.{u}.hom X Z : SSet.{u + 2}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj (inverseImageCore X.1 Z.1),
      e.hom ≫ coreLift X Z = homLift X Z := by
  obtain ⟨e, he⟩ := exists_lTopHomIso X Z hX
  refine ⟨e, ?_⟩
  rw [coreLift, reassoc_of% he]
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (catInfinity.homIsoULiftEquivalenceCore_hom_comp X Z))

/-- **Mapping spaces of `LTop`.** The enriched Hom of `lTopSimplicial` from `X` to `Z` is the
largest Kan complex in `Fun*(X, Z)`. -/
@[no_expose] def lTopHomIso (X Z : lTopSimplicial.{u}) : (X ⟶[SSet.{u + 2}] Z) ≅
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (inverseImageCore X.val.1 Z.val.1) :=
  (exists_homIso X.val Z.val X.property).choose

private theorem kanComplex_of_iso {A B : SSet.{u}} [A.KanComplex] (e : A ≅ B) : B.KanComplex := by
  apply (kanComplex_iff_hornFilling B).2
  intro n i f
  obtain ⟨l, hl⟩ := (kanComplex_iff_hornFilling A).1 inferInstance n i (f ≫ e.inv)
  exact ⟨l ≫ e.hom, by rw [← Category.assoc, hl, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

/-- The enriched Homs of `lTopSimplicial` are Kan complexes. -/
theorem kanComplex_lTopSimplicial_hom (X Z : lTopSimplicial.{u}) :
    (X ⟶[SSet.{u + 2}] Z).KanComplex := by
  have := Z.val.2
  have := kanComplex_inverseImageCore X.val.1 Z.val.1
  have h : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
    (inverseImageCore X.val.1 Z.val.1)).KanComplex := inferInstance
  exact kanComplex_of_iso (lTopHomIso X Z).symm

/-- An inverse image functor as an arrow of `lTopSimplicial`. -/
@[no_expose] def lTopArrow {X Y : lTopSimplicial.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsInverseImageFunctor f) : 𝟙_ SSet.{u + 2} ⟶ (X ⟶[SSet.{u + 2}] Y) :=
  Subcomplex.lift (catInfinity.homPointEquiv X.val Y.val f) (range_homPointEquiv_le (by
    have := Y.val.2
    exact (isInverseImageFunctor_iff_isLTopMorphism X.property f).1 hf))

/-- The arrow of `lTopSimplicial` given by `f` is the arrow of `Cat∞` given by `f`. -/
theorem lTopArrow_ι {X Y : lTopSimplicial.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsInverseImageFunctor f) :
    lTopArrow hf ≫ lTopSubcategory.{u}.inclusion.map X Y =
      catInfinity.homPointEquiv X.val Y.val f :=
  Subcomplex.lift_ι _ _

/-- The arrow of `lTopSimplicial` given by the identity functor is the enriched identity. -/
theorem lTopArrow_id (X : lTopSimplicial.{u}) (h : IsInverseImageFunctor (𝟙 X.val.1)) :
    lTopArrow h = eId SSet.{u + 2} X := by
  have hm : Mono (lTopSubcategory.{u}.hom X.val X.val).ι := inferInstance
  refine (@cancel_mono _ _ _ _ _ _ hm _ _).1 ?_
  exact (lTopArrow_ι h).trans ((catInfinity.homPointEquiv_id X.val).trans
    (lTopSubcategory.{u}.inclusion.map_id X).symm)

private theorem comp_homPointEquiv {X Y Z : SmallQuasicategory.{u + 1}} {f : X.1 ⟶ Y.1}
    {g : Y.1 ⟶ Z.1} (a : 𝟙_ SSet.{u + 2} ⟶ (lTopSubcategory.{u}.hom X Y : SSet.{u + 2}))
    (b : 𝟙_ SSet.{u + 2} ⟶ (lTopSubcategory.{u}.hom Y Z : SSet.{u + 2}))
    (ha : a ≫ (lTopSubcategory.{u}.hom X Y).ι = catInfinity.homPointEquiv X Y f)
    (hb : b ≫ (lTopSubcategory.{u}.hom Y Z).ι = catInfinity.homPointEquiv Y Z g) :
    ((λ_ _).inv ≫ (a ⊗ₘ b) ≫ lTopSubcategory.{u}.comp X Y Z) ≫ (lTopSubcategory.{u}.hom X Z).ι =
      catInfinity.homPointEquiv X Z (f ≫ g) := by
  refine Eq.trans ?_ (catInfinity.homPointEquiv_comp f g).symm
  refine (Category.assoc _ _ _).trans (congrArg ((λ_ _).inv ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (lTopSubcategory.{u}.comp_ι X Y Z)).trans ?_)
  refine (tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans ?_
  exact congrArg₂ (fun a b ↦ (a ⊗ₘ b) ≫ eComp SSet.{u + 2} X Y Z) ha hb

/-- Composition of arrows of `lTopSimplicial` is composition of functors. -/
theorem lTopArrow_comp {X Y Z : lTopSimplicial.{u}} {f : X.val.1 ⟶ Y.val.1} {g : Y.val.1 ⟶ Z.val.1}
    (hf : IsInverseImageFunctor f) (hg : IsInverseImageFunctor g) :
    (λ_ _).inv ≫ (lTopArrow hf ⊗ₘ lTopArrow hg) ≫ eComp SSet.{u + 2} X Y Z =
      lTopArrow (X := X) (Y := Z) (hf.comp hg) := by
  have h : Mono (lTopSubcategory.{u}.hom X.val Z.val).ι := inferInstance
  refine (@cancel_mono _ _ _ _ _ _ h _ _).1 ?_
  exact (comp_homPointEquiv _ _ (lTopArrow_ι hf) (lTopArrow_ι hg)).trans (lTopArrow_ι _).symm

/-- Composition with an inverse image functor `f : X ⟶ Y` in the simplicial category
`lTopSimplicial` is the restriction along `f`. -/
theorem lTopArrow_eComp_lTopHomIso {X Y : lTopSimplicial.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsInverseImageFunctor f) (Z : lTopSimplicial.{u}) :
    ((λ_ _).inv ≫ lTopArrow hf ▷ _ ≫ eComp SSet.{u + 2} X Y Z) ≫ (lTopHomIso X Z).hom =
      (lTopHomIso Y Z).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (inverseImageCoreRestriction hf Z.val.1) := by
  have := mono_coreLift X.val Z.val
  have h₁ : (lTopHomIso X Z).hom ≫ coreLift X.val Z.val = homLift X.val Z.val :=
    (exists_homIso X.val Z.val X.property).choose_spec
  have h₂ : (lTopHomIso Y Z).hom ≫ coreLift Y.val Z.val = homLift Y.val Z.val :=
    (exists_homIso Y.val Z.val Y.property).choose_spec
  refine (cancel_mono (coreLift X.val Z.val)).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine (homLift_comp _ (lTopArrow_ι hf) Z.val).trans ((congrArg (· ≫ _) h₂.symm).trans ?_)
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (coreLift_restriction hf Z.val)).symm.trans ?_)
  exact (Category.assoc _ _ _).symm

/-- Under the description of the mapping spaces, the arrow of `lTopSimplicial` given by `f` is the
functor `f`. -/
theorem lTopHomIso_lTopArrow {X Y : lTopSimplicial.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsInverseImageFunctor f) :
    (lTopHomIso X Y).hom.app (op ⦋0⦌) ((lTopArrow hf).app (op ⦋0⦌) PUnit.unit) =
      ULift.up (inverseImageCoreVertex hf) := by
  have := mono_coreLift X.val Y.val
  have hinj := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 this (op ⦋0⦌))
  have h₁ : (lTopHomIso X Y).hom ≫ coreLift X.val Y.val = homLift X.val Y.val :=
    (exists_homIso X.val Y.val X.property).choose_spec
  apply hinj
  refine (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) _).trans ?_
  have h₂ := congrArg (fun g ↦ (catInfinity.homInclusion X.val Y.val).app (op ⦋0⦌)
    (g.app (op ⦋0⦌) PUnit.unit)) (lTopArrow_ι hf)
  refine Eq.trans h₂ ?_
  refine (catInfinity.homInclusion_app_vertex _).trans ?_
  have h₃ : catInfinity.homVertexEquiv X.val Y.val
      ((catInfinity.homPointEquiv X.val Y.val f).app (op ⦋0⦌) PUnit.unit) = f :=
    (catInfinity.homVertexEquiv X.val Y.val).apply_symm_apply f
  refine (congrArg (fun g ↦ SSet.unitHomEquiv _ (curry'
    ((SSet.uliftFunctor.{u + 2, u + 1}).map g))) h₃).trans ?_
  refine (simplicialULiftExpComparison_vertex f).symm.trans ?_
  have h₄ : ((inverseImageCoreVertex hf).val).val = functionSpaceVertexEquiv X.val.1 Y.val.1 f :=
    (congrArg Subtype.val (inverseImageCoreVertex_val hf)).trans (inverseImageVertex_val hf)
  exact congrArg (fun x ↦ (simplicialULiftExpComparison.{u + 1, u + 2} X.val.1 Y.val.1).app
    (op ⦋0⦌) (ULift.up x)) h₄.symm

end

end HigherToposTheory
