module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter5.AccessibleCompactRestriction

import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter4.NerveFunctorInvariance
import HigherToposTheory.Chapter5.AccessibleFunctorCategories
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CoherentNervePrecomposition
import HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import HigherToposTheory.Chapter5.IndIdempotentCompletion
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall

/-!
# Accessible `∞`-categories as a localization of `Cat_∞` (HTT Proposition 5.4.2.17)

Formalizes [HTT Proposition 5.4.2.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=445)
(April 9, 2017, printed p. 427; Hub `#4067`):

1. **Models of `Cat_∞` in universe `u + 2` and equivalence with `catInfinity.{u}`**:
   - `EssSmallCatObject.{u}`, `essSmallCatSimplicial`, and `essSmallCat`: the locally Kan
     simplicial category of essentially `u`-small quasicategories in `SSet.{u + 1}` and its
     coherent nerve in `SSet.{u + 2}`.
   - `uliftCatInfinityToEssSmall : (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶ essSmallCat`
     and `categoricalEquivalences_uliftCatInfinityToEssSmall`: canonical categorical equivalence
     identifying the universe lift of `catInfinity.{u}` (HTT Definition 3.0.0.1) with
     `essSmallCat`.
   - `essSmallCatIdem`: the full subcategory `Cat_∞^∨ ⊆ Cat_∞` of idempotent-complete objects.
2. **Accessible `∞`-categories `Acc_κ` and compact-objects functor `θ : Acc_κ ⟶ Cat_∞`**:
   - `AccKappaObject κ`, `accKappaSimplicial κ`, and `accKappa κ`: the locally Kan simplicial
     category of `κ`-accessible quasicategories (`HigherToposTheory.IsIndKappaAccessible`) and
     `κ`-continuous `κ`-compact-preserving functors (`IsSmallKappaContinuous` +
     `PreservesKappaCompactObjects`), and its coherent nerve `Acc_κ`.
   - `accKappaCompactFunctorSimplicial` and `accKappaCompactFunctor` (`θ : Acc_κ ⟶ essSmallCat`),
     proved fully faithful (`isFullyFaithful_accKappaCompactFunctor`) and factoring as a
     categorical equivalence `accKappaCompactToIdem : Acc_κ ⟶ essSmallCatIdem`
     (`categoricalEquivalences_accKappaCompactToIdem`).
3. **Reflectivity of `Cat_∞^∨ ⊆ Cat_∞` and `Ind_κ : Cat_∞ ⟶ Acc_κ` (HTT Proposition 5.4.2.17)**:
   - `isReflectiveSubcategory_essSmallCatIdem`: `Cat_∞^∨` is reflective in `Cat_∞` via the
     universal property of idempotent completions (`IdempotentCompletionUniversalProperty`) and
     the reflectivity criterion `isReflectiveSubcategory_of_exists_localizationMorphism`.
   - **Essentially small model (`essSmallCat`)**: `indKappaEssSmallFunctor κ hκ : essSmallCat ⟶ accKappa κ`,
     left adjoint to `θ` (`isQuasicategoryLeftAdjoint_indKappaEssSmallFunctor`), satisfying
     `IsLocalizationFunctor` (`isLocalizationFunctor_indKappaEssSmallFunctor`), and sending each
     object with small model `C₀` to `Ind_κ(C₀)` up to isomorphism in `h(Acc_κ)`
     (`indKappaEssSmallFunctor_obj_iso_indObjects`).
   - **Literal `catInfinity.{u}` model**: `indKappaFunctor κ hκ : ulift(catInfinity.{u}) ⟶ accKappa κ`,
     left adjoint to `accKappaCompactToUliftCatInfinity κ hκ`
     (`isQuasicategoryLeftAdjoint_indKappaFunctor`), satisfying `IsLocalizationFunctor`
     (`isLocalizationFunctor_indKappaFunctor`), and sending every `u`-small quasicategory `C₀` to
     `Ind_κ(C₀)` up to isomorphism in `h(Acc_κ)` (`indKappaFunctor_obj_iso_indObjects`).
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory MonoidalClosed
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen Cardinal

universe u

namespace HigherToposTheory.AccessibleLocalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Enriched subcategory and equivalence-core helpers -/

private theorem homIsoULiftEquivalenceCore_app_zero {C D : SmallQuasicategory.{u + 1}}
    (x : (C ⟶[SSet.{u + 2}] D) _⦋0⦌) :
    ((equivalenceCore ((ihom C.1).obj D.1)).ι.app (op ⦋0⦌)
      ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) x).down) =
      functionSpaceVertexEquiv C.1 D.1 (catInfinity.homVertexEquiv C D x) := by
  let φ := simplicialULiftExpComparison.{u + 1, u + 2} C.1 D.1
  have : IsIso φ := isIso_simplicialULiftExpComparison.{u + 1, u + 2} C.1 D.1
  have hComp := catInfinity.homIsoULiftEquivalenceCore_hom_comp C D
  have hFun : ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCore ((ihom C.1).obj D.1)).ι).app (op ⦋0⦌)
      ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) x) =
      ULift.up (functionSpaceVertexEquiv C.1 D.1 (catInfinity.homVertexEquiv C D x)) := by
    apply ((mono_iff_injective (φ.app (op ⦋0⦌))).1 ((NatTrans.mono_iff_mono_app φ).1 inferInstance _))
    have hL : φ.app (op ⦋0⦌) (((SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCore ((ihom C.1).obj D.1)).ι).app (op ⦋0⦌)
        ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) x)) =
        (catInfinity.homInclusion C D).app (op ⦋0⦌) x := by
      simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using
        ConcreteCategory.congr_hom (NatTrans.congr_app hComp (op ⦋0⦌)) x
    rw [hL, catInfinity.homInclusion_app_vertex x]
    exact (simplicialULiftExpComparison_vertex (catInfinity.homVertexEquiv C D x)).symm
  exact congrArg ULift.down hFun

private theorem mem_equivalenceCore_fullSubcategory_of_ambient
    {X : SSet.{u + 1}} [X.Quasicategory] (P : ObjectProperty X.HomotopyCategory)
    {d : SimplexCategoryᵒᵖ} (s : (fullSubcategory X P : SSet.{u + 1}).obj d)
    (hs : s.val ∈ (equivalenceCore X).obj d) :
    s ∈ (equivalenceCore (fullSubcategory X P : SSet.{u + 1})).obj d := by
  have hRefl := (isFullyFaithful_fullSubcategory_ι P).ordinary.some.reflectsIsomorphisms
  intro θ
  have h1 : IsIso (HomotopyCategory.homMk (Edge.mk' (X.map θ.op s.val))) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk _).1 (edge_mem_equivalenceCore_iff.2 (hs θ))
  have h2 : IsIso (HomotopyCategory.homMk
      (Edge.mk' ((fullSubcategory X P : SSet.{u + 1}).map θ.op s))) := by
    have : IsIso ((SSet.mapHomotopyCategory (fullSubcategory X P).ι).map
        (HomotopyCategory.homMk (Edge.mk' ((fullSubcategory X P : SSet.{u + 1}).map θ.op s)))) := h1
    exact isIso_of_reflects_iso _ (SSet.mapHomotopyCategory (fullSubcategory X P).ι)
  exact edge_mem_equivalenceCore_iff.1 ((edge_mem_equivalenceCore_iff_isIso_homMk _).2 h2)

private theorem mem_equivalenceCore_ambient_of_fullSubcategory
    {X : SSet.{u + 1}} [X.Quasicategory] (P : ObjectProperty X.HomotopyCategory)
    {d : SimplexCategoryᵒᵖ} (s : (fullSubcategory X P : SSet.{u + 1}).obj d)
    (hs : s ∈ (equivalenceCore (fullSubcategory X P : SSet.{u + 1})).obj d) :
    s.val ∈ (equivalenceCore X).obj d := by
  intro θ
  have h1 : IsIso (HomotopyCategory.homMk
      (Edge.mk' ((fullSubcategory X P : SSet.{u + 1}).map θ.op s))) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk _).1 (edge_mem_equivalenceCore_iff.2 (hs θ))
  have h2 : IsIso (HomotopyCategory.homMk (Edge.mk' (X.map θ.op s.val))) :=
    CategoryTheory.Functor.map_isIso (SSet.mapHomotopyCategory (fullSubcategory X P).ι)
      (HomotopyCategory.homMk (Edge.mk' ((fullSubcategory X P : SSet.{u + 1}).map θ.op s)))
  exact edge_mem_equivalenceCore_iff.1 ((edge_mem_equivalenceCore_iff_isIso_homMk _).2 h2)

private def fullSubcategoryCoreIsoOfAmbient
    {X : SSet.{u + 2}} {E : SSet.{u + 1}} [E.Quasicategory]
    (PX : ObjectProperty X.HomotopyCategory) (PE : ObjectProperty E.HomotopyCategory)
    (e : X ≅ (SSet.uliftFunctor.{u + 2, u + 1}).obj (equivalenceCore E : SSet.{u + 1}))
    (hCompat : ∀ x : X _⦋0⦌,
      PX (HomotopyCategory.mk x) ↔
        PE (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) x).down.val)) :
    (fullSubcategory X PX : SSet.{u + 2}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (fullSubcategory E PE : SSet.{u + 1}) : SSet.{u + 1}) where
  hom :=
    { app := fun d ↦ ↾fun x ↦ ULift.up ⟨⟨(e.hom.app d x.val).down.val, by
        rw [mem_fullSubcategory_obj]
        intro i
        have hv : X.map i.op x.val ∈ (fullSubcategory X PX).obj (op ⦋0⦌) :=
          ((fullSubcategory X PX : SSet.{u + 2}).map i.op x).property
        have hEq : E.map i.op (e.hom.app d x.val).down.val =
            (e.hom.app (op ⦋0⦌) (X.map i.op x.val)).down.val :=
          congrArg (fun z ↦ z.down.val) (NatTrans.naturality_apply e.hom i.op x.val).symm
        rw [hEq]
        exact (hCompat (X.map i.op x.val)).1 ((mem_fullSubcategory_obj_zero PX _).1 hv)⟩,
        mem_equivalenceCore_fullSubcategory_of_ambient PE _ (e.hom.app d x.val).down.property⟩
      naturality := fun _ _ f ↦ by
        ext x
        apply ULift.ext; apply Subtype.ext; apply Subtype.ext
        exact congrArg (fun z ↦ z.down.val) (NatTrans.naturality_apply e.hom f x.val) }
  inv :=
    { app := fun d ↦ ↾fun x ↦ ⟨e.inv.app d (ULift.up ⟨x.down.val.val,
        mem_equivalenceCore_ambient_of_fullSubcategory PE x.down.val x.down.property⟩), by
        rw [mem_fullSubcategory_obj]
        intro i
        let y : X _⦋0⦌ := e.inv.app (op ⦋0⦌) (ULift.up ⟨((fullSubcategory E PE : SSet.{u + 1}).map i.op x.down.val).val,
          mem_equivalenceCore_ambient_of_fullSubcategory PE _
            ((equivalenceCore (fullSubcategory E PE : SSet.{u + 1}) : SSet.{u + 1}).map i.op x.down).property⟩)
        have hnat : X.map i.op (e.inv.app d (ULift.up ⟨x.down.val.val,
            mem_equivalenceCore_ambient_of_fullSubcategory PE x.down.val x.down.property⟩)) = y :=
          (NatTrans.naturality_apply e.inv i.op _).symm
        rw [hnat]
        have hy : (e.hom.app (op ⦋0⦌) y).down.val =
            ((fullSubcategory E PE : SSet.{u + 1}).map i.op x.down.val).val :=
          congrArg (fun z ↦ z.down.val)
            (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _)
        exact (hCompat y).2 (hy.symm ▸ (mem_fullSubcategory_obj_zero PE _).1
          ((fullSubcategory E PE : SSet.{u + 1}).map i.op x.down.val).property)⟩
      naturality := fun _ _ f ↦ by
        ext x
        apply Subtype.ext
        have h := e.inv.naturality f
        exact congrArg (fun φ ↦ φ (ULift.up ⟨x.down.val.val,
          mem_equivalenceCore_ambient_of_fullSubcategory PE x.down.val x.down.property⟩)) h }
  hom_inv_id := by
    ext d x
    apply Subtype.ext
    have h := NatTrans.congr_app e.hom_inv_id d
    exact congrArg (fun φ ↦ φ x.val) h
  inv_hom_id := by
    ext d x
    apply ULift.ext; apply Subtype.ext; apply Subtype.ext
    have h := NatTrans.congr_app e.inv_hom_id d
    exact congrArg (fun φ ↦ (φ (ULift.up ⟨x.down.val.val,
      mem_equivalenceCore_ambient_of_fullSubcategory PE x.down.val x.down.property⟩)).down.val) h

private theorem fullSubcategoryCoreIsoOfAmbient_hom_comp
    {X : SSet.{u + 2}} {E : SSet.{u + 1}} [E.Quasicategory]
    (PX : ObjectProperty X.HomotopyCategory) (PE : ObjectProperty E.HomotopyCategory)
    (e : X ≅ (SSet.uliftFunctor.{u + 2, u + 1}).obj (equivalenceCore E : SSet.{u + 1}))
    (hCompat : ∀ x : X _⦋0⦌,
      PX (HomotopyCategory.mk x) ↔
        PE (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) x).down.val)) :
    (fullSubcategoryCoreIsoOfAmbient PX PE e hCompat).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (fullSubcategory E PE).ι) =
      (fullSubcategory X PX).ι ≫ e.hom := by
  ext d x
  rfl

private theorem kanComplex_of_iso {X Y : SSet.{u + 2}} (e : X ≅ Y) [hY : Y.KanComplex] :
    X.KanComplex := by
  apply (kanComplex_iff_hornFilling X).2
  intro n i σ
  obtain ⟨τ, hτ⟩ := (kanComplex_iff_hornFilling Y).1 hY n i (σ ≫ e.hom)
  refine ⟨τ ≫ e.inv, ?_⟩
  rw [← Category.assoc, hτ, Category.assoc, e.hom_inv_id, Category.comp_id]

private theorem simplicialULiftExpComparison_post {X Y Z : SSet.{u + 1}} (f : Y ⟶ Z) :
    (SSet.uliftFunctor.{u + 2, u + 1}).map ((ihom X).map f) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} X Z =
      simplicialULiftExpComparison.{u + 1, u + 2} X Y ≫
        (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj X)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map f) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
    simplicialULiftExpComparison, MonoidalClosed.uncurry_curry,
    simplicialULiftExpComparison, MonoidalClosed.uncurry_curry,
    Functor.LaxMonoidal.μ_natural_right_assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp]
  congr 1

private theorem uncurry_tensorHom_comp {X Y Z K L : SSet.{u + 2}} (f : K ⟶ (ihom X).obj Y)
    (g : L ⟶ (ihom Y).obj Z) :
    MonoidalClosed.uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp X Y Z) =
      (α_ X K L).inv ≫ MonoidalClosed.uncurry f ▷ L ≫ MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose_eq, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonoidalCategory.associator_inv_naturality_right_assoc,
    MonoidalCategory.associator_inv_naturality_middle_assoc,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whisker_exchange_assoc]
  rfl

private theorem uncurry_tensorHom_comp' {X Y Z K L : SSet.{u + 1}} (f : K ⟶ (ihom X).obj Y)
    (g : L ⟶ (ihom Y).obj Z) :
    MonoidalClosed.uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp X Y Z) =
      (α_ X K L).inv ≫ MonoidalClosed.uncurry f ▷ L ≫ MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose_eq, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonoidalCategory.associator_inv_naturality_right_assoc,
    MonoidalCategory.associator_inv_naturality_middle_assoc,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whisker_exchange_assoc]
  rfl

private theorem mapπ₀_comp_apply {X Y Z : SSet.{u + 2}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : π₀ X) :
    mapπ₀ g (mapπ₀ f x) = mapπ₀ (f ≫ g) x := by
  obtain ⟨v, rfl⟩ := π₀.mk_surjective x
  rfl

private theorem mapπ₀_comp_apply' {X Y Z : SSet.{u + 1}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : π₀ X) :
    mapπ₀ g (mapπ₀ f x) = mapπ₀ (f ≫ g) x := by
  obtain ⟨v, rfl⟩ := π₀.mk_surjective x
  rfl

private theorem mapπ₀_id_apply {X : SSet.{u + 2}} (x : π₀ X) :
    mapπ₀ (𝟙 X) x = x := by
  obtain ⟨v, rfl⟩ := π₀.mk_surjective x
  rfl

private theorem mapπ₀_id_apply' {X : SSet.{u + 1}} (x : π₀ X) :
    mapπ₀ (𝟙 X) x = x := by
  obtain ⟨v, rfl⟩ := π₀.mk_surjective x
  rfl

private theorem bijective_mapπ₀_of_homotopyInverse {X Y : SSet.{u + 1}} {f : X ⟶ Y}
    (hf : HasSimplicialHomotopyInverse f) :
    Function.Bijective (mapπ₀ f) := by
  obtain ⟨g, h1, h2⟩ := hf
  have hMapEq {A B : SSet.{u + 1}} {p q : A ⟶ B} (h : Nonempty (SSet.Homotopy p q)) (x : π₀ A) :
      mapπ₀ p x = mapπ₀ q x := by
    obtain ⟨β⟩ := h
    obtain ⟨v, rfl⟩ := π₀.mk_surjective x
    change π₀.mk (p.app (op ⦋0⦌) v) = π₀.mk (q.app (op ⦋0⦌) v)
    exact π₀.sound (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy v)
  refine Function.bijective_iff_has_inverse.2 ⟨mapπ₀ g, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [mapπ₀_comp_apply' f g x, hMapEq h1 x]
    exact mapπ₀_id_apply' x
  · rw [mapπ₀_comp_apply' g f y, hMapEq h2 y]
    exact mapπ₀_id_apply' y

private theorem bijective_mapπ₀_ulift {X Y : SSet.{u + 1}} (f : X ⟶ Y)
    (hf : Function.Bijective (mapπ₀ f)) :
    Function.Bijective (mapπ₀ ((SSet.uliftFunctor.{u + 2, u + 1}).map f)) := by
  let eX : π₀ X ≃ π₀ ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) :=
    { toFun := π₀.lift (fun x ↦ π₀.mk (ULift.up x)) fun _ _ e ↦
        π₀.sound (Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq))
      invFun := π₀.lift (fun x ↦ π₀.mk x.down) fun _ _ e ↦
        π₀.sound (Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq))
      left_inv := fun x ↦ by obtain ⟨v, rfl⟩ := π₀.mk_surjective x; rfl
      right_inv := fun x ↦ by obtain ⟨v, rfl⟩ := π₀.mk_surjective x; rfl }
  let eY : π₀ Y ≃ π₀ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Y) :=
    { toFun := π₀.lift (fun x ↦ π₀.mk (ULift.up x)) fun _ _ e ↦
        π₀.sound (Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq))
      invFun := π₀.lift (fun x ↦ π₀.mk x.down) fun _ _ e ↦
        π₀.sound (Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq))
      left_inv := fun x ↦ by obtain ⟨v, rfl⟩ := π₀.mk_surjective x; rfl
      right_inv := fun x ↦ by obtain ⟨v, rfl⟩ := π₀.mk_surjective x; rfl }
  have hComm : mapπ₀ ((SSet.uliftFunctor.{u + 2, u + 1}).map f) ∘ eX = eY ∘ mapπ₀ f := by
    funext x
    obtain ⟨v, rfl⟩ := π₀.mk_surjective x
    rfl
  rw [← Function.Bijective.of_comp_iff _ eX.bijective, hComm]
  exact eY.bijective.comp hf

private theorem bijective_mapπ₀_of_iso {X Y : SSet.{u + 2}} (e : X ≅ Y) :
    Function.Bijective (mapπ₀ e.hom) :=
  Function.bijective_iff_has_inverse.2 ⟨mapπ₀ e.inv,
    fun x ↦ by rw [mapπ₀_comp_apply e.hom e.inv x, e.hom_inv_id]; exact mapπ₀_id_apply x,
    fun y ↦ by rw [mapπ₀_comp_apply e.inv e.hom y, e.inv_hom_id]; exact mapπ₀_id_apply y⟩

/-! ### Section 2: `Cat_∞` of essentially `u`-small `∞`-categories and comparison with `catInfinity.{u}` -/

/-- Objects of essentially `u`-small `Cat_∞` inside `Cat̂_∞`. -/
abbrev EssSmallCatObject : Type (u + 2) :=
  { C : SmallQuasicategory.{u + 1} // IsEssentiallySmallQuasicategory.{u} C.1 }

/-- Full `SSet.{u + 2}`-enrichment on `EssSmallCatObject.{u}` inherited from `SmallQuasicategory.{u + 1}`. -/
@[instance_reducible]
def essSmallCatEnrichedCategory : EnrichedCategory SSet.{u + 2} EssSmallCatObject.{u} where
  Hom C D := C.1 ⟶[SSet.{u + 2}] D.1
  id C := eId SSet.{u + 2} C.1
  comp B C D := eComp SSet.{u + 2} B.1 C.1 D.1
  id_comp C D := e_id_comp SSet.{u + 2} C.1 D.1
  comp_id C D := e_comp_id SSet.{u + 2} C.1 D.1
  assoc B C D E := e_assoc SSet.{u + 2} B.1 C.1 D.1 E.1

/-- Locally Kan simplicial category of essentially `u`-small `∞`-categories. -/
@[expose]
def essSmallCatSimplicial : SmallSimplicialCategory.{u + 2} :=
  letI := essSmallCatEnrichedCategory.{u}
  EnrichedCat.of SSet.{u + 2} EssSmallCatObject.{u}

/-- Underlying ordinary simplicial category of `essSmallCatSimplicial`. -/
abbrev EssSmallCat : Type (u + 2) :=
  letI := essSmallCatEnrichedCategory.{u}
  ForgetEnrichment SSet.{u + 2} EssSmallCatObject.{u}

/-- Coherent nerve `Cat_∞` of essentially `u`-small `∞`-categories in `SSet.{u + 2}`. -/
abbrev essSmallCat : SSet.{u + 2} :=
  simplicialNerveFunctor.obj essSmallCatSimplicial.{u}

theorem essSmallCat_quasicategory : essSmallCat.{u}.Quasicategory := by
  let := essSmallCatEnrichedCategory.{u}
  exact @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} EssSmallCatObject.{u}) _ _
    (fun C D ↦ catInfinity.kanComplex_hom C.1 D.1)

private theorem coherentNerveVertexEquiv_essSmallCat_eq (x : essSmallCat.{u} _⦋0⦌) :
    letI := essSmallCatEnrichedCategory.{u}
    coherentNerveVertexEquiv essSmallCatSimplicial.{u} x =
      (simplicialNerveVertexEquiv EssSmallCat.{u} x : EssSmallCatObject.{u}) :=
  coherentNerveVertexEquiv_eval x

private theorem simplicialNerveVertexEquiv_symm_essSmallCat_eq (X : EssSmallCatObject.{u}) :
    letI := essSmallCatEnrichedCategory.{u}
    (simplicialNerveVertexEquiv EssSmallCat.{u}).symm (ForgetEnrichment.of SSet.{u + 2} X) =
      (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm X := by
  let := essSmallCatEnrichedCategory.{u}
  apply (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_essSmallCat_eq]
  exact Equiv.apply_symm_apply (simplicialNerveVertexEquiv EssSmallCat.{u}) _

/-- An isomorphism in `h(essSmallCat)` yields a categorical equivalence between the underlying
quasicategories. -/
theorem exists_categoricalEquivalences_of_essSmallCat_iso
    {x y : essSmallCat.{u} _⦋0⦌}
    (iso : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    ∃ f : (coherentNerveVertexEquiv essSmallCatSimplicial.{u} x).1.1 ⟶
      (coherentNerveVertexEquiv essSmallCatSimplicial.{u} y).1.1, categoricalEquivalences f := by
  let := essSmallCatEnrichedCategory.{u}
  let C : EssSmallCatObject.{u} := coherentNerveVertexEquiv essSmallCatSimplicial.{u} x
  let D : EssSmallCatObject.{u} := coherentNerveVertexEquiv essSmallCatSimplicial.{u} y
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let : ((ihom C.1.1).obj C.1.1).Quasicategory := functorSimplicialSet_quasicategory C.1.1 C.1.1
  let : ((ihom D.1.1).obj D.1.1).Quasicategory := functorSimplicialSet_quasicategory D.1.1 D.1.1
  have hVtx (z : essSmallCat.{u} _⦋0⦌) :
      (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2}
        (coherentNerveVertexEquiv essSmallCatSimplicial.{u} z : EssSmallCatObject.{u}) :
          EssSmallCat.{u}) : essSmallCat.{u} _⦋0⦌) = z := by
    apply (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).injective
    rw [coherentNerveVertexEquiv_eval]
    exact Equiv.apply_symm_apply (simplicialNerveVertexEquiv EssSmallCat.{u}) _
  let iso' : HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} C : EssSmallCat.{u})) ≅
      HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} D : EssSmallCat.{u})) :=
    eqToIso (congrArg HomotopyCategory.mk (hVtx x)) ≪≫ iso ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hVtx y).symm)
  obtain ⟨fHom, hfHom⟩ := homMk_simplicialNerveEdge_surjective
    (ForgetEnrichment.of SSet.{u + 2} C : EssSmallCat.{u})
    (ForgetEnrichment.of SSet.{u + 2} D) iso'.hom
  obtain ⟨gHom, hgHom⟩ := homMk_simplicialNerveEdge_surjective
    (ForgetEnrichment.of SSet.{u + 2} D : EssSmallCat.{u})
    (ForgetEnrichment.of SSet.{u + 2} C) iso'.inv
  dsimp only at hfHom hgHom
  let toFun {A B : EssSmallCatObject.{u}}
      (u : (ForgetEnrichment.of SSet.{u + 2} A : EssSmallCat.{u}) ⟶
        ForgetEnrichment.of SSet.{u + 2} B) : A.1.1 ⟶ B.1.1 :=
    catInfinity.homVertexEquiv A.1 B.1 (SSet.unitHomEquiv (A.1 ⟶[SSet.{u + 2}] B.1) (eHomEquiv SSet.{u + 2} u))
  have hToFunComp {A B E : EssSmallCatObject.{u}}
      (u : (ForgetEnrichment.of SSet.{u + 2} A : EssSmallCat.{u}) ⟶
        ForgetEnrichment.of SSet.{u + 2} B)
      (v : (ForgetEnrichment.of SSet.{u + 2} B : EssSmallCat.{u}) ⟶
        ForgetEnrichment.of SSet.{u + 2} E) :
      toFun (u ≫ v) = toFun u ≫ toFun v := by
    apply (catInfinity.homVertexEquiv A.1 E.1).symm.injective
    dsimp only [toFun]
    rw [Equiv.symm_apply_apply, ← catInfinity.homVertexEquiv_symm_comp,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, eHomEquiv_comp]
    rfl
  have hToFunId (A : EssSmallCatObject.{u}) :
      toFun (𝟙 (ForgetEnrichment.of SSet.{u + 2} A : EssSmallCat.{u})) = 𝟙 A.1.1 := by
    apply (catInfinity.homVertexEquiv A.1 A.1).symm.injective
    dsimp only [toFun]
    rw [Equiv.symm_apply_apply, eHomEquiv_id]
    change SSet.unitHomEquiv (A.1 ⟶[SSet.{u + 2}] A.1) (eId SSet.{u + 2} A.1) = _
    rw [← catInfinity.homPointEquiv_id A.1]
    rfl
  have hClassEq {A : EssSmallCatObject.{u}}
      {u v : (ForgetEnrichment.of SSet.{u + 2} A : EssSmallCat.{u}) ⟶
        ForgetEnrichment.of SSet.{u + 2} A}
      (h : (simplicialHomClassFunctor EssSmallCat.{u}).map u =
        (simplicialHomClassFunctor EssSmallCat.{u}).map v) :
      functionSpaceIsoClass (toFun u) = functionSpaceIsoClass (toFun v) := by
    let : A.1.1.Quasicategory := A.1.2
    let : ((ihom A.1.1).obj A.1.1).Quasicategory := functorSimplicialSet_quasicategory A.1.1 A.1.1
    have hπ : π₀.mk ((eHomEquiv SSet.{u + 2} u).app (op ⦋0⦌) PUnit.unit) =
        π₀.mk ((eHomEquiv SSet.{u + 2} v).app (op ⦋0⦌) PUnit.unit) :=
      (SimplicialComponents.homEquiv _ _).injective h
    have hMap : π₀.mk ((catInfinity.homIsoULiftEquivalenceCore A.1 A.1).hom.app (op ⦋0⦌)
          ((eHomEquiv SSet.{u + 2} u).app (op ⦋0⦌) PUnit.unit)) =
        π₀.mk ((catInfinity.homIsoULiftEquivalenceCore A.1 A.1).hom.app (op ⦋0⦌)
          ((eHomEquiv SSet.{u + 2} v).app (op ⦋0⦌) PUnit.unit)) :=
      congrArg (mapπ₀ (catInfinity.homIsoULiftEquivalenceCore A.1 A.1).hom) hπ
    let proj : π₀ ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore ((ihom A.1.1).obj A.1.1) : SSet.{u + 1})) →
        ((hoFunctor ⋙ isomorphismClasses).obj ((ihom A.1.1).obj A.1.1)) :=
      π₀.lift (fun z ↦ (Quotient.mk _ (HomotopyCategory.mk z.down.val) :
          (hoFunctor ⋙ isomorphismClasses).obj ((ihom A.1.1).obj A.1.1))) fun a b e ↦ by
        apply Quotient.sound
        let eDown : (equivalenceCore ((ihom A.1.1).obj A.1.1) : SSet.{u + 1}).Edge a.down b.down :=
          Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)
        have hIso1 : IsIso (HomotopyCategory.homMk
            (eDown.map (equivalenceCore ((ihom A.1.1).obj A.1.1)).ι)) :=
          (edge_mem_equivalenceCore_iff_isIso_homMk _).1 eDown.edge.property
        exact ⟨@asIso _ _ _ _ _ hIso1⟩
    have hProj := congrArg proj hMap
    have hVal (w : (ForgetEnrichment.of SSet.{u + 2} A : EssSmallCat.{u}) ⟶
        ForgetEnrichment.of SSet.{u + 2} A) :
        ((catInfinity.homIsoULiftEquivalenceCore A.1 A.1).hom.app (op ⦋0⦌)
          ((eHomEquiv SSet.{u + 2} w).app (op ⦋0⦌) PUnit.unit)).down.val =
        functionSpaceVertexEquiv A.1.1 A.1.1 (toFun w) :=
      homIsoULiftEquivalenceCore_app_zero ((eHomEquiv SSet.{u + 2} w).app (op ⦋0⦌) PUnit.unit)
    change (Quotient.mk _ (HomotopyCategory.mk ((catInfinity.homIsoULiftEquivalenceCore A.1 A.1).hom.app (op ⦋0⦌) _).down.val) :
        (hoFunctor ⋙ isomorphismClasses).obj ((ihom A.1.1).obj A.1.1)) =
      (Quotient.mk _ (HomotopyCategory.mk ((catInfinity.homIsoULiftEquivalenceCore A.1 A.1).hom.app (op ⦋0⦌) _).down.val) :
        (hoFunctor ⋙ isomorphismClasses).obj ((ihom A.1.1).obj A.1.1)) at hProj
    rw [hVal u, hVal v] at hProj
    exact hProj
  have hFGClass : (simplicialHomClassFunctor EssSmallCat.{u}).map (fHom ≫ gHom) =
      (simplicialHomClassFunctor EssSmallCat.{u}).map (𝟙 _) := by
    let Φ := nerveHomotopyCategoryToComponents EssSmallCat.{u}
    rw [CategoryTheory.Functor.map_comp, ← nerveHomotopyCategoryToComponents_map_edge fHom,
      ← nerveHomotopyCategoryToComponents_map_edge gHom, ← Φ.map_comp, hfHom, hgHom,
      iso'.hom_inv_id, ← HomotopyCategory.homMk_id, ← simplicialNerveEdge_id,
      nerveHomotopyCategoryToComponents_map_edge]
  have hGFClass : (simplicialHomClassFunctor EssSmallCat.{u}).map (gHom ≫ fHom) =
      (simplicialHomClassFunctor EssSmallCat.{u}).map (𝟙 _) := by
    let Φ := nerveHomotopyCategoryToComponents EssSmallCat.{u}
    rw [CategoryTheory.Functor.map_comp, ← nerveHomotopyCategoryToComponents_map_edge gHom,
      ← nerveHomotopyCategoryToComponents_map_edge fHom, ← Φ.map_comp, hgHom, hfHom,
      iso'.inv_hom_id, ← HomotopyCategory.homMk_id, ← simplicialNerveEdge_id,
      nerveHomotopyCategoryToComponents_map_edge]
  refine ⟨toFun fHom, (categoricalEquivalences_iff_exists_inverse (toFun fHom)).2 ⟨toFun gHom, ?_, ?_⟩⟩
  · rw [← hToFunComp, ← hToFunId]; exact hClassEq hFGClass
  · rw [← hToFunComp, ← hToFunId]; exact hClassEq hGFClass

/-- A categorical equivalence between two objects of `essSmallCat` gives an isomorphism in
`essSmallCat.HomotopyCategory`. -/
private theorem essSmallCat_homotopyIso_of_categoricalEquivalences
    {C D : EssSmallCatObject.{u}} (f : C.1.1 ⟶ D.1.1) (hf : categoricalEquivalences f) :
    Nonempty (HomotopyCategory.mk ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm C) ≅
      HomotopyCategory.mk ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm D)) := by
  let := essSmallCatEnrichedCategory.{u}
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  obtain ⟨g, hgf, hfg⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hEdge : ∀ {A B : EssSmallCatObject.{u}} {p q : A.1.1 ⟶ B.1.1} (hpq : AreHomotopic p q),
      Nonempty ((A.1 ⟶[SSet.{u + 2}] B.1).Edge
        ((catInfinity.homVertexEquiv A.1 B.1).symm p)
        ((catInfinity.homVertexEquiv A.1 B.1).symm q)) := by
    intro A B p q hpq
    let : A.1.1.Quasicategory := A.1.2
    let : B.1.1.Quasicategory := B.1.2
    let : (functorSimplicialSet A.1.1 B.1.1).Quasicategory := functorSimplicialSet_quasicategory A.1.1 B.1.1
    let : ((ihom A.1.1).obj B.1.1).Quasicategory := functorSimplicialSet_quasicategory A.1.1 B.1.1
    obtain ⟨iso⟩ := hpq
    obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom iso.hom
    have hMemCore : e.edge ∈ (equivalenceCore ((ihom A.1.1).obj B.1.1)).obj (op ⦋1⦌) :=
      (edge_mem_equivalenceCore_iff_isIso_homMk e).2 (he ▸ inferInstance)
    let eUp : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore ((ihom A.1.1).obj B.1.1) : SSet.{u + 1})) _⦋1⦌ :=
      ULift.up ⟨e.edge, hMemCore⟩
    let s := (catInfinity.homIsoULiftEquivalenceCore A.1 B.1).inv.app (op ⦋1⦌) eUp
    have hEnd (u : (A.1 ⟶[SSet.{u + 2}] B.1) _⦋0⦌) (k : A.1.1 ⟶ B.1.1)
        (heq : ((catInfinity.homIsoULiftEquivalenceCore A.1 B.1).hom.app (op ⦋0⦌) u).down.val =
          functionSpaceVertexEquiv A.1.1 B.1.1 k) :
        u = (catInfinity.homVertexEquiv A.1 B.1).symm k := by
      apply (catInfinity.homVertexEquiv A.1 B.1).injective
      rw [Equiv.apply_symm_apply]
      apply (functionSpaceVertexEquiv A.1.1 B.1.1).injective
      rw [← heq, ← homIsoULiftEquivalenceCore_app_zero u]
      rfl
    refine ⟨Edge.mk s ?_ ?_⟩
    · apply hEnd _ p
      have h2 := NatTrans.naturality_apply (catInfinity.homIsoULiftEquivalenceCore A.1 B.1).inv
        (SimplexCategory.δ (n := 0) 1).op eUp
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (catInfinity.homIsoULiftEquivalenceCore A.1 B.1).inv_hom_id (op ⦋0⦌))
        (((SSet.uliftFunctor.{u + 2, u + 1}).obj
          (equivalenceCore ((ihom A.1.1).obj B.1.1) : SSet.{u + 1})).δ 1 eUp)
      change ((catInfinity.homIsoULiftEquivalenceCore A.1 B.1).hom.app (op ⦋0⦌)
        ((A.1 ⟶[SSet.{u + 2}] B.1).δ 1
          ((catInfinity.homIsoULiftEquivalenceCore A.1 B.1).inv.app (op ⦋1⦌) eUp))).down.val = _
      rw [show (A.1 ⟶[SSet.{u + 2}] B.1).δ 1
            ((catInfinity.homIsoULiftEquivalenceCore A.1 B.1).inv.app (op ⦋1⦌) eUp) =
          (catInfinity.homIsoULiftEquivalenceCore A.1 B.1).inv.app (op ⦋0⦌)
            (((SSet.uliftFunctor.{u + 2, u + 1}).obj
              (equivalenceCore ((ihom A.1.1).obj B.1.1) : SSet.{u + 1})).δ 1 eUp)
          from h2.symm,
        show (catInfinity.homIsoULiftEquivalenceCore A.1 B.1).hom.app (op ⦋0⦌)
            ((catInfinity.homIsoULiftEquivalenceCore A.1 B.1).inv.app (op ⦋0⦌) _) = _ from h1]
      exact e.src_eq
    · apply hEnd _ q
      have h2 := NatTrans.naturality_apply (catInfinity.homIsoULiftEquivalenceCore A.1 B.1).inv
        (SimplexCategory.δ (n := 0) 0).op eUp
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (catInfinity.homIsoULiftEquivalenceCore A.1 B.1).inv_hom_id (op ⦋0⦌))
        (((SSet.uliftFunctor.{u + 2, u + 1}).obj
          (equivalenceCore ((ihom A.1.1).obj B.1.1) : SSet.{u + 1})).δ 0 eUp)
      change ((catInfinity.homIsoULiftEquivalenceCore A.1 B.1).hom.app (op ⦋0⦌)
        ((A.1 ⟶[SSet.{u + 2}] B.1).δ 0
          ((catInfinity.homIsoULiftEquivalenceCore A.1 B.1).inv.app (op ⦋1⦌) eUp))).down.val = _
      rw [show (A.1 ⟶[SSet.{u + 2}] B.1).δ 0
            ((catInfinity.homIsoULiftEquivalenceCore A.1 B.1).inv.app (op ⦋1⦌) eUp) =
          (catInfinity.homIsoULiftEquivalenceCore A.1 B.1).inv.app (op ⦋0⦌)
            (((SSet.uliftFunctor.{u + 2, u + 1}).obj
              (equivalenceCore ((ihom A.1.1).obj B.1.1) : SSet.{u + 1})).δ 0 eUp)
          from h2.symm,
        show (catInfinity.homIsoULiftEquivalenceCore A.1 B.1).hom.app (op ⦋0⦌)
            ((catInfinity.homIsoULiftEquivalenceCore A.1 B.1).inv.app (op ⦋0⦌) _) = _ from h1]
      exact e.tgt_eq
  let fHom : (ForgetEnrichment.of SSet.{u + 2} C : EssSmallCat.{u}) ⟶
      ForgetEnrichment.of SSet.{u + 2} D :=
    (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv C.1 D.1 f)
  let gHom : (ForgetEnrichment.of SSet.{u + 2} D : EssSmallCat.{u}) ⟶
      ForgetEnrichment.of SSet.{u + 2} C :=
    (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv D.1 C.1 g)
  have hCompFG : fHom ≫ gHom =
      (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv C.1 C.1 (f ≫ g)) := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (catInfinity.homPointEquiv_comp f g).symm
  have hCompGF : gHom ≫ fHom =
      (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv D.1 D.1 (g ≫ f)) := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (catInfinity.homPointEquiv_comp g f).symm
  have hIdC : (𝟙 (ForgetEnrichment.of SSet.{u + 2} C : EssSmallCat.{u})) =
      (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv C.1 C.1 (𝟙 C.1.1)) := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_id]
    exact (catInfinity.homPointEquiv_id C.1).symm
  have hIdD : (𝟙 (ForgetEnrichment.of SSet.{u + 2} D : EssSmallCat.{u})) =
      (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv D.1 D.1 (𝟙 D.1.1)) := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_id]
    exact (catInfinity.homPointEquiv_id D.1).symm
  have hHomVtx {A B : EssSmallCatObject.{u}} (k : A.1.1 ⟶ B.1.1) :
      SSet.unitHomEquiv (A.1 ⟶[SSet.{u + 2}] B.1) (catInfinity.homPointEquiv A.1 B.1 k) =
        (catInfinity.homVertexEquiv A.1 B.1).symm k := by
    unfold catInfinity.homVertexEquiv; simp
  rw [← simplicialNerveVertexEquiv_symm_essSmallCat_eq C,
    ← simplicialNerveVertexEquiv_symm_essSmallCat_eq D]
  let F := toSimplicialNerveHomotopyCategory EssSmallCat.{u}
  refine ⟨{
    hom := F.map fHom
    inv := F.map gHom
    hom_inv_id := by
      change F.map fHom ≫ F.map gHom = 𝟙 (F.obj (ForgetEnrichment.of SSet.{u + 2} C))
      rw [← F.map_comp, ← F.map_id]
      change HomotopyCategory.homMk (nerveEdgeOfHom (fHom ≫ gHom)) =
        HomotopyCategory.homMk (nerveEdgeOfHom (𝟙 _))
      apply homMk_nerveEdgeOfHom_eq
      rw [hCompFG, hIdC]
      dsimp only [simplicialHomVertex]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change (C.1 ⟶[SSet.{u + 2}] C.1).Edge
        (SSet.unitHomEquiv (C.1 ⟶[SSet.{u + 2}] C.1) (catInfinity.homPointEquiv C.1 C.1 (f ≫ g)))
        (SSet.unitHomEquiv (C.1 ⟶[SSet.{u + 2}] C.1) (catInfinity.homPointEquiv C.1 C.1 (𝟙 C.1.1)))
      rw [hHomVtx, hHomVtx]
      exact (hEdge ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgf)).some
    inv_hom_id := by
      change F.map gHom ≫ F.map fHom = 𝟙 (F.obj (ForgetEnrichment.of SSet.{u + 2} D))
      rw [← F.map_comp, ← F.map_id]
      change HomotopyCategory.homMk (nerveEdgeOfHom (gHom ≫ fHom)) =
        HomotopyCategory.homMk (nerveEdgeOfHom (𝟙 _))
      apply homMk_nerveEdgeOfHom_eq
      rw [hCompGF, hIdD]
      dsimp only [simplicialHomVertex]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change (D.1 ⟶[SSet.{u + 2}] D.1).Edge
        (SSet.unitHomEquiv (D.1 ⟶[SSet.{u + 2}] D.1) (catInfinity.homPointEquiv D.1 D.1 (g ≫ f)))
        (SSet.unitHomEquiv (D.1 ⟶[SSet.{u + 2}] D.1) (catInfinity.homPointEquiv D.1 D.1 (𝟙 D.1.1)))
      rw [hHomVtx, hHomVtx]
      exact (hEdge ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfg)).some }⟩

/-- Object property on `essSmallCat` selecting idempotent-complete `∞`-categories. -/
@[expose]
def essSmallCatIdemProp : ObjectProperty essSmallCat.{u}.HomotopyCategory :=
  fun v ↦ IsIdempotentComplete
    (coherentNerveVertexEquiv essSmallCatSimplicial.{u} (HomotopyCategory.objEquiv v)).1.1

/-- Full subcategory `Cat_∞^∨ ⊆ Cat_∞` of essentially `u`-small idempotent-complete `∞`-categories. -/
abbrev essSmallCatIdem : essSmallCat.{u}.Subcomplex :=
  fullSubcategory essSmallCat.{u} essSmallCatIdemProp.{u}

/-! ### Section 3: Equivalence `(SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ≃ essSmallCat.{u}` -/

/-- Object map embedding lifted `u`-small quasicategories into `EssSmallCatObject.{u}`. -/
def uliftCatInfinityObject (x : coherentYonedaLift catInfinitySimplicial.{u}) :
    EssSmallCatObject.{u} :=
  ⟨⟨catInfinity.lift x.down, inferInstance⟩,
    isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.2
      ⟨x.down.1, x.down.2, 𝟙 _, categoricalEquivalences.id_mem _⟩⟩

/-- Isomorphism on Hom Kan complexes for `uliftCatInfinityToEssSmallSimplicial`. -/
def uliftCatInfinityHomIso (x y : coherentYonedaLift catInfinitySimplicial.{u}) :
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj (x.down ⟶[SSet.{u + 1}] y.down)) ≅
      ((uliftCatInfinityObject x).1 ⟶[SSet.{u + 2}] (uliftCatInfinityObject y).1) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).mapIso (catInfinity.homIsoEquivalenceCore x.down y.down) ≪≫
    (catInfinity.homIsoULiftEquivalenceCore (uliftCatInfinityObject x).1
      (uliftCatInfinityObject y).1).symm

private theorem uliftCatInfinityHomIso_hom_homInclusion
    (x y : coherentYonedaLift catInfinitySimplicial.{u}) :
    (uliftCatInfinityHomIso x y).hom ≫
        catInfinity.homInclusion (uliftCatInfinityObject x).1 (uliftCatInfinityObject y).1 =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homInclusion x.down y.down) ≫
        simplicialULiftExpComparison.{u + 1, u + 2}
          (uliftCatInfinityObject x).1.1 (uliftCatInfinityObject y).1.1 := by
  dsimp only [uliftCatInfinityHomIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Category.assoc, ← catInfinity.homIsoULiftEquivalenceCore_hom_comp
      (uliftCatInfinityObject x).1 (uliftCatInfinityObject y).1,
    Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp_assoc]
  rfl

private theorem uncurry_uliftMap_simplicialULiftExpComparison {X Y T : SSet.{u + 1}}
    (a : T ⟶ (ihom X).obj Y) :
    uncurry ((SSet.uliftFunctor.{u + 2, u + 1}).map a ≫
        simplicialULiftExpComparison.{u + 1, u + 2} X Y) =
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1} X T ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (uncurry a) := by
  rw [MonoidalClosed.uncurry_natural_left, simplicialULiftExpComparison,
    MonoidalClosed.uncurry_curry, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← CategoryTheory.Functor.map_comp, ← MonoidalClosed.uncurry_eq]

/-- Strict simplicial functor from `coherentYonedaLift catInfinitySimplicial.{u}` to
`essSmallCatSimplicial.{u}`. -/
def uliftCatInfinityToEssSmallSimplicial :
    coherentYonedaLift catInfinitySimplicial.{u} ⟶ essSmallCatSimplicial.{u} :=
  letI := coherentYonedaLiftObjectEnrichment catInfinitySimplicial.{u}
  letI := essSmallCatEnrichedCategory.{u}
  { obj := uliftCatInfinityObject
    map := fun x y ↦ (uliftCatInfinityHomIso x y).hom
    map_id := fun x ↦ by
      apply (cancel_mono (catInfinity.homInclusion (uliftCatInfinityObject x).1
        (uliftCatInfinityObject x).1)).1
      rw [Category.assoc, uliftCatInfinityHomIso_hom_homInclusion x x,
        show eId SSet.{u + 2} (uliftCatInfinityObject x) =
          eId SSet.{u + 2} (uliftCatInfinityObject x).1 from rfl,
        catInfinity.eId_homInclusion]
      change (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 2, u + 1} ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (eId SSet.{u + 1} x.down)) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homInclusion x.down x.down) ≫
          simplicialULiftExpComparison.{u + 1, u + 2}
            (catInfinity.lift x.down) (catInfinity.lift x.down) =
        MonoidalClosed.id ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift x.down))
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
        catInfinity.eId_homInclusion x.down]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, uncurry_uliftMap_simplicialULiftExpComparison]
      have hId1 : uncurry (MonoidalClosed.id (catInfinity.lift x.down)) =
          (ρ_ (catInfinity.lift x.down)).hom := MonoidalClosed.uncurry_curry _
      have hId2 : uncurry (MonoidalClosed.id
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift x.down))) =
          (ρ_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift x.down))).hom :=
        MonoidalClosed.uncurry_curry _
      rw [hId1, hId2]
      exact (Functor.LaxMonoidal.right_unitality SSet.uliftFunctor.{u + 2, u + 1}
        (catInfinity.lift x.down)).symm
    map_comp := fun x y z ↦ by
      apply (cancel_mono (catInfinity.homInclusion (uliftCatInfinityObject x).1
        (uliftCatInfinityObject z).1)).1
      rw [Category.assoc, uliftCatInfinityHomIso_hom_homInclusion x z,
        Category.assoc,
        show eComp SSet.{u + 2} (uliftCatInfinityObject x) (uliftCatInfinityObject y)
          (uliftCatInfinityObject z) =
          eComp SSet.{u + 2} (uliftCatInfinityObject x).1 (uliftCatInfinityObject y).1
            (uliftCatInfinityObject z).1 from rfl,
        catInfinity.eComp_homInclusion,
        ← Category.assoc ((uliftCatInfinityHomIso x y).hom ⊗ₘ (uliftCatInfinityHomIso y z).hom),
        MonoidalCategory.tensorHom_comp_tensorHom,
        uliftCatInfinityHomIso_hom_homInclusion x y,
        uliftCatInfinityHomIso_hom_homInclusion y z]
      change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1} _ _ ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (eComp SSet.{u + 1} x.down y.down z.down)) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homInclusion x.down z.down) ≫
          simplicialULiftExpComparison.{u + 1, u + 2}
            (catInfinity.lift x.down) (catInfinity.lift z.down) =
        (((SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homInclusion x.down y.down) ≫
            simplicialULiftExpComparison.{u + 1, u + 2}
              (catInfinity.lift x.down) (catInfinity.lift y.down)) ⊗ₘ
          ((SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homInclusion y.down z.down) ≫
            simplicialULiftExpComparison.{u + 1, u + 2}
              (catInfinity.lift y.down) (catInfinity.lift z.down))) ≫
          MonoidalClosed.comp
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift x.down))
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift y.down))
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift z.down))
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
        catInfinity.eComp_homInclusion x.down y.down z.down]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left,
        uncurry_uliftMap_simplicialULiftExpComparison,
        uncurry_tensorHom_comp, uncurry_tensorHom_comp',
        uncurry_uliftMap_simplicialULiftExpComparison,
        uncurry_uliftMap_simplicialULiftExpComparison,
        MonoidalCategory.comp_whiskerRight_assoc,
        Functor.LaxMonoidal.μ_natural_left_assoc,
        ← CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp SSet.uliftFunctor.{u + 2, u + 1} (α_ _ _ _).inv]
      have hAssoc : (SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift x.down) ◁
            Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1}
              (x.down ⟶[SSet.{u + 1}] y.down) (y.down ⟶[SSet.{u + 1}] z.down) ≫
          Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1} (catInfinity.lift x.down)
            ((x.down ⟶[SSet.{u + 1}] y.down) ⊗ (y.down ⟶[SSet.{u + 1}] z.down)) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map
            (α_ (catInfinity.lift x.down)
              (x.down ⟶[SSet.{u + 1}] y.down) (y.down ⟶[SSet.{u + 1}] z.down)).inv =
        (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift x.down))
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj (x.down ⟶[SSet.{u + 1}] y.down))
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj (y.down ⟶[SSet.{u + 1}] z.down))).inv ≫
          Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1}
            (catInfinity.lift x.down) (x.down ⟶[SSet.{u + 1}] y.down) ▷
            (SSet.uliftFunctor.{u + 2, u + 1}).obj (y.down ⟶[SSet.{u + 1}] z.down) ≫
          Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1}
            (catInfinity.lift x.down ⊗ (x.down ⟶[SSet.{u + 1}] y.down))
            (y.down ⟶[SSet.{u + 1}] z.down) := by
        have h := Functor.LaxMonoidal.associativity SSet.uliftFunctor.{u + 2, u + 1}
          (catInfinity.lift x.down)
          (x.down ⟶[SSet.{u + 1}] y.down) (y.down ⟶[SSet.{u + 1}] z.down)
        apply (cancel_epi (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift x.down))
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj (x.down ⟶[SSet.{u + 1}] y.down))
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj (y.down ⟶[SSet.{u + 1}] z.down))).hom).1
        apply (cancel_mono ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (α_ (catInfinity.lift x.down)
            (x.down ⟶[SSet.{u + 1}] y.down) (y.down ⟶[SSet.{u + 1}] z.down)).hom)).1
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
        exact h.symm
      simpa only [Category.assoc] using congrArg
        (· ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map
          ((uncurry (catInfinity.homInclusion x.down y.down) ▷ _) ≫
            uncurry (catInfinity.homInclusion y.down z.down))) hAssoc }

/-- Canonical functor `(SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶ essSmallCat.{u}`
sending each `u`-small quasicategory `C₀` to `C₀↑`. -/
def uliftCatInfinityToEssSmall :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶ essSmallCat.{u} :=
  (coherentYonedaLiftNerveIso catInfinitySimplicial.{u}).hom ≫
    simplicialNerveFunctor.map uliftCatInfinityToEssSmallSimplicial.{u}

/-- `uliftCatInfinityToEssSmall` is a categorical equivalence, identifying the universe lift of
`catInfinity.{u}` (HTT Definition 3.0.0.1) with `essSmallCat.{u}`. -/
theorem categoricalEquivalences_uliftCatInfinityToEssSmall :
    categoricalEquivalences uliftCatInfinityToEssSmall.{u} := by
  let := coherentYonedaLiftObjectEnrichment catInfinitySimplicial.{u}
  let : ∀ a b : coherentYonedaLift catInfinitySimplicial.{u}, (a ⟶[SSet.{u + 2}] b).KanComplex :=
    fun a b ↦ (kanComplex_ulift_iff _).2 (catInfinity.kanComplex_hom a.down b.down)
  let : ∀ a b : essSmallCatSimplicial.{u}, (a ⟶[SSet.{u + 2}] b).KanComplex :=
    fun a b ↦ catInfinity.kanComplex_hom a.1 b.1
  let : (simplicialNerveFunctor.obj (coherentYonedaLift catInfinitySimplicial.{u})).Quasicategory :=
    @SimplicialNerve.quasicategory
      (ForgetEnrichment SSet.{u + 2} (coherentYonedaLift catInfinitySimplicial.{u})) _ _
      (fun a b ↦ (kanComplex_ulift_iff _).2 (catInfinity.kanComplex_hom a.down b.down))
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  have hFFSimp : SimplicialFunctor.IsFullyFaithful uliftCatInfinityToEssSmallSimplicial.{u} := by
    intro a b
    change IsIso (simplicialGeometricWeakEquivalences.Q.map (uliftCatInfinityHomIso a b).hom)
    exact Localization.inverts simplicialGeometricWeakEquivalences.Q
      simplicialGeometricWeakEquivalences _ (simplicialGeometricWeakEquivalences.of_isIso _)
  have hFFNerve : SimplicialMap.IsFullyFaithful
      (simplicialNerveFunctor.map uliftCatInfinityToEssSmallSimplicial.{u}) :=
    (SimplicialFunctor.isFullyFaithful_iff_coherentNerve
      uliftCatInfinityToEssSmallSimplicial.{u}).1 hFFSimp
  have hEssNerve : SimplicialMap.IsEssentiallySurjective
      (simplicialNerveFunctor.map uliftCatInfinityToEssSmallSimplicial.{u}) := by
    refine ⟨fun Y₀ ↦ ?_⟩
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective Y₀
    let C : EssSmallCatObject.{u} := coherentNerveVertexEquiv essSmallCatSimplicial.{u} y
    obtain ⟨C₀, hC₀q, e, he⟩ :=
      isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.1 C.2
    let xObj : coherentYonedaLift catInfinitySimplicial.{u} :=
      coherentYonedaLiftObject ⟨C₀, hC₀q⟩
    let x : (simplicialNerveFunctor.obj (coherentYonedaLift catInfinitySimplicial.{u})) _⦋0⦌ :=
      (coherentNerveVertexEquiv (coherentYonedaLift catInfinitySimplicial.{u})).symm xObj
    have hMapX : (simplicialNerveFunctor.map uliftCatInfinityToEssSmallSimplicial.{u}).app (op ⦋0⦌) x =
        (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm (uliftCatInfinityObject xObj) := by
      apply (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_naturality]
      change uliftCatInfinityObject
        (coherentNerveVertexEquiv (coherentYonedaLift catInfinitySimplicial.{u}) x) = _
      rw [Equiv.apply_symm_apply]
    obtain ⟨iso⟩ := essSmallCat_homotopyIso_of_categoricalEquivalences
      (C := uliftCatInfinityObject xObj) (D := C) e he
    have hy : (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm C = y :=
      Equiv.symm_apply_apply _ y
    exact ⟨HomotopyCategory.mk x, ⟨eqToIso (congrArg HomotopyCategory.mk hMapX) ≪≫ iso ≪≫
      eqToIso (congrArg HomotopyCategory.mk hy)⟩⟩
  have hCatNerve : categoricalEquivalences
      (simplicialNerveFunctor.map uliftCatInfinityToEssSmallSimplicial.{u}) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hFFNerve, hEssNerve⟩)
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso (coherentYonedaLiftNerveIso catInfinitySimplicial.{u}).hom)
    hCatNerve

/-- Chosen homotopy inverse `essSmallCat.{u} ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}`
to `uliftCatInfinityToEssSmall`. -/
def essSmallToUliftCatInfinity :
    essSmallCat.{u} ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} :=
  letI : ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  letI : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  ((categoricalEquivalences_iff_exists_inverse uliftCatInfinityToEssSmall.{u}).1
    categoricalEquivalences_uliftCatInfinityToEssSmall.{u}).choose

theorem areHomotopic_uliftCatInfinityToEssSmall_comp_inv :
    AreHomotopic (uliftCatInfinityToEssSmall.{u} ≫ essSmallToUliftCatInfinity.{u})
      (𝟙 ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u})) :=
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    ((categoricalEquivalences_iff_exists_inverse uliftCatInfinityToEssSmall.{u}).1
      categoricalEquivalences_uliftCatInfinityToEssSmall.{u}).choose_spec.1

theorem areHomotopic_inv_comp_uliftCatInfinityToEssSmall :
    AreHomotopic (essSmallToUliftCatInfinity.{u} ≫ uliftCatInfinityToEssSmall.{u})
      (𝟙 essSmallCat.{u}) :=
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    ((categoricalEquivalences_iff_exists_inverse uliftCatInfinityToEssSmall.{u}).1
      categoricalEquivalences_uliftCatInfinityToEssSmall.{u}).choose_spec.2

theorem categoricalEquivalences_essSmallToUliftCatInfinity :
    categoricalEquivalences essSmallToUliftCatInfinity.{u} := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  have hSpec := ((categoricalEquivalences_iff_exists_inverse uliftCatInfinityToEssSmall.{u}).1
    categoricalEquivalences_uliftCatInfinityToEssSmall.{u}).choose_spec
  exact (categoricalEquivalences_iff_exists_inverse essSmallToUliftCatInfinity.{u}).2
    ⟨uliftCatInfinityToEssSmall.{u}, hSpec.2, hSpec.1⟩

/-! ### Section 4: `Acc_κ` and the compact-objects functor `θ : Acc_κ ⟶ Cat_∞` -/

/-- Objects of `Acc_κ`: `κ`-accessible `∞`-categories in `Cat̂_∞` (using the canonical
`HigherToposTheory.IsIndKappaAccessible` of HTT Definition 5.4.2.1). -/
abbrev AccKappaObject (κ : Cardinal.{u}) : Type (u + 2) :=
  { C : SmallQuasicategory.{u + 1} // HigherToposTheory.IsIndKappaAccessible.{u} C.1 κ }

/-- The Hom Kan complex of `Acc_κ`: the full subcomplex of `(C ⟶[SSet.{u + 2}] D)` whose vertices
are `κ`-continuous functors preserving `κ`-compact objects (HTT Definition 5.4.2.14). -/
@[expose]
def accKappaHom (κ : Cardinal.{u}) (C D : AccKappaObject.{u} κ) :
    (C.1 ⟶[SSet.{u + 2}] D.1).Subcomplex :=
  fullSubcategory (C.1 ⟶[SSet.{u + 2}] D.1) fun v ↦
    let f := catInfinity.homVertexEquiv C.1 D.1 (HomotopyCategory.objEquiv v)
    IsSmallKappaContinuous.{u + 1, u, u} f κ ∧ PreservesKappaCompactObjects.{u + 1, u, u} κ f

@[simp]
theorem mem_accKappaHom_zero (κ : Cardinal.{u}) (C D : AccKappaObject.{u} κ)
    (v : (C.1 ⟶[SSet.{u + 2}] D.1) _⦋0⦌) :
    v ∈ (accKappaHom κ C D).obj (op ⦋0⦌) ↔
      IsSmallKappaContinuous.{u + 1, u, u} (catInfinity.homVertexEquiv C.1 D.1 v) κ ∧
        PreservesKappaCompactObjects.{u + 1, u, u} κ (catInfinity.homVertexEquiv C.1 D.1 v) :=
  mem_fullSubcategory_obj_zero _ v

/-- Identification of `accKappaHom κ C D` with the lifted equivalence core of
`accKappaFunctorCategory κ C.1.1 D.1.1`. -/
def accKappaHomIso (κ : Cardinal.{u}) (C D : AccKappaObject.{u} κ) :
    (accKappaHom κ C D : SSet.{u + 2}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (accKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1}) : SSet.{u + 1}) :=
  letI : C.1.1.Quasicategory := C.1.2
  letI : D.1.1.Quasicategory := D.1.2
  letI : ((ihom C.1.1).obj D.1.1).Quasicategory := functorSimplicialSet_quasicategory C.1.1 D.1.1
  fullSubcategoryCoreIsoOfAmbient
    (fun v ↦
      let f := catInfinity.homVertexEquiv C.1 D.1 (HomotopyCategory.objEquiv v)
      IsSmallKappaContinuous.{u + 1, u, u} f κ ∧ PreservesKappaCompactObjects.{u + 1, u, u} κ f)
    (fun v ↦
      let f := (functionSpaceVertexEquiv C.1.1 D.1.1).symm (HomotopyCategory.objEquiv v)
      IsSmallKappaContinuous.{u + 1, u, u} f κ ∧ PreservesKappaCompactObjects.{u + 1, u, u} κ f)
    (catInfinity.homIsoULiftEquivalenceCore C.1 D.1)
    (fun x ↦ by
      change (IsSmallKappaContinuous.{u + 1, u, u} (catInfinity.homVertexEquiv C.1 D.1 x) κ ∧
          PreservesKappaCompactObjects.{u + 1, u, u} κ (catInfinity.homVertexEquiv C.1 D.1 x)) ↔
        (IsSmallKappaContinuous.{u + 1, u, u}
            ((functionSpaceVertexEquiv C.1.1 D.1.1).symm
              (((equivalenceCore ((ihom C.1.1).obj D.1.1)).ι.app (op ⦋0⦌)
                ((catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom.app (op ⦋0⦌) x).down))) κ ∧
          PreservesKappaCompactObjects.{u + 1, u, u} κ
            ((functionSpaceVertexEquiv C.1.1 D.1.1).symm
              (((equivalenceCore ((ihom C.1.1).obj D.1.1)).ι.app (op ⦋0⦌)
                ((catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom.app (op ⦋0⦌) x).down))))
      rw [homIsoULiftEquivalenceCore_app_zero x, Equiv.symm_apply_apply])

@[reassoc]
theorem accKappaHomIso_hom_comp (κ : Cardinal.{u}) (C D : AccKappaObject.{u} κ) :
    (accKappaHomIso κ C D).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCoreMap (accKappaFunctorCategory κ C.1.1 D.1.1).ι) =
      (accKappaHom κ C D).ι ≫ (catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom := by
  ext d x
  rfl

theorem kanComplex_accKappaHom (κ : Cardinal.{u}) (C D : AccKappaObject.{u} κ) :
    (accKappaHom κ C D : SSet.{u + 2}).KanComplex := by
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let : ((ihom C.1.1).obj D.1.1).Quasicategory := functorSimplicialSet_quasicategory C.1.1 D.1.1
  let : (accKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore (accKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1}) :
        SSet.{u + 1})).KanComplex :=
    (kanComplex_ulift_iff _).2 (kanComplex_equivalenceCore _)
  exact kanComplex_of_iso (accKappaHomIso κ C D)

private theorem range_eId_le_accKappaHom (κ : Cardinal.{u}) (C : AccKappaObject.{u} κ) :
    Subcomplex.range (eId SSet.{u + 2} C.1) ≤ accKappaHom κ C C := by
  let : C.1.1.Quasicategory := C.1.2
  apply range_le_fullSubcategory_of_vertices
  intro _
  have hv : (eId SSet.{u + 2} C.1).app (op ⦋0⦌) PUnit.unit =
      (catInfinity.homVertexEquiv C.1 C.1).symm (𝟙 C.1.1) := by
    rw [← catInfinity.homPointEquiv_id C.1]
    rfl
  change IsSmallKappaContinuous.{u + 1, u, u}
      (catInfinity.homVertexEquiv C.1 C.1 ((eId SSet.{u + 2} C.1).app (op ⦋0⦌) PUnit.unit)) κ ∧
    PreservesKappaCompactObjects.{u + 1, u, u} κ
      (catInfinity.homVertexEquiv C.1 C.1 ((eId SSet.{u + 2} C.1).app (op ⦋0⦌) PUnit.unit))
  rw [hv, Equiv.apply_symm_apply]
  exact ⟨AccessibleFunctors.isSmallKappaContinuous_id
      (isIndKappaAccessible_hasSmallKappaFilteredColimits C.2),
    fun _ hx ↦ hx⟩

private theorem range_eComp_le_accKappaHom (κ : Cardinal.{u}) (C D E : AccKappaObject.{u} κ) :
    Subcomplex.range (((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫
      eComp SSet.{u + 2} C.1 D.1 E.1) ≤ accKappaHom κ C E := by
  apply range_le_fullSubcategory_of_vertices
  rintro ⟨v, w⟩
  have hvw : (eComp SSet.{u + 2} C.1 D.1 E.1).app (op ⦋0⦌) (v.val, w.val) =
      (catInfinity.homVertexEquiv C.1 E.1).symm
        (catInfinity.homVertexEquiv C.1 D.1 v.val ≫ catInfinity.homVertexEquiv D.1 E.1 w.val) := by
    conv_lhs =>
      rw [← Equiv.symm_apply_apply (catInfinity.homVertexEquiv C.1 D.1) v.val,
        ← Equiv.symm_apply_apply (catInfinity.homVertexEquiv D.1 E.1) w.val]
    exact catInfinity.homVertexEquiv_symm_comp _ _
  change IsSmallKappaContinuous.{u + 1, u, u}
      (catInfinity.homVertexEquiv C.1 E.1 ((eComp SSet.{u + 2} C.1 D.1 E.1).app (op ⦋0⦌) (v.val, w.val))) κ ∧
    PreservesKappaCompactObjects.{u + 1, u, u} κ
      (catInfinity.homVertexEquiv C.1 E.1 ((eComp SSet.{u + 2} C.1 D.1 E.1).app (op ⦋0⦌) (v.val, w.val)))
  rw [hvw, Equiv.apply_symm_apply]
  have hv := (mem_accKappaHom_zero κ C D v.val).1 v.property
  have hw := (mem_accKappaHom_zero κ D E w.val).1 w.property
  exact ⟨AccessibleFunctors.isSmallKappaContinuous_comp hv.1 hw.1, fun x hx ↦ hw.2 _ (hv.2 x hx)⟩

/-- `SSet.{u + 2}`-enrichment on `AccKappaObject.{u} κ`. -/
@[instance_reducible]
def accKappaEnrichedCategory (κ : Cardinal.{u}) :
    EnrichedCategory SSet.{u + 2} (AccKappaObject.{u} κ) where
  Hom C D := (accKappaHom κ C D : SSet.{u + 2})
  id C := Subcomplex.lift (eId SSet.{u + 2} C.1) (range_eId_le_accKappaHom κ C)
  comp C D E := Subcomplex.lift
    (((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1)
    (range_eComp_le_accKappaHom κ C D E)
  id_comp C D := (cancel_mono (accKappaHom κ C D).ι).1 (by
    simp only [Category.assoc, Subcomplex.lift_ι]
    have hW : (Subcomplex.lift (eId SSet.{u + 2} C.1) (range_eId_le_accKappaHom κ C) ▷
          (accKappaHom κ C D : SSet.{u + 2})) ≫
        ((accKappaHom κ C C).ι ⊗ₘ (accKappaHom κ C D).ι) =
        eId SSet.{u + 2} C.1 ⊗ₘ (accKappaHom κ C D).ι := by
      rw [MonoidalCategory.tensorHom_def, ← Category.assoc,
        ← MonoidalCategory.comp_whiskerRight, Subcomplex.lift_ι, MonoidalCategory.tensorHom_def]
    rw [← Category.assoc _ ((accKappaHom κ C C).ι ⊗ₘ _), hW]
    have h1 := e_id_comp SSet.{u + 2} C.1 D.1
    calc (λ_ (accKappaHom κ C D : SSet.{u + 2})).inv ≫
          (eId SSet.{u + 2} C.1 ⊗ₘ (accKappaHom κ C D).ι) ≫ eComp SSet.{u + 2} C.1 C.1 D.1
        = (accKappaHom κ C D).ι ≫ (λ_ (C.1 ⟶[SSet.{u + 2}] D.1)).inv ≫
            (eId SSet.{u + 2} C.1 ▷ (C.1 ⟶[SSet.{u + 2}] D.1)) ≫ eComp SSet.{u + 2} C.1 C.1 D.1 := by
          rw [MonoidalCategory.tensorHom_def', ← Category.assoc, ← Category.assoc,
            ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc, Category.assoc]
      _ = (accKappaHom κ C D).ι := by rw [h1, Category.comp_id]
      _ = 𝟙 _ ≫ (accKappaHom κ C D).ι := (Category.id_comp _).symm)
  comp_id C D := (cancel_mono (accKappaHom κ C D).ι).1 (by
    simp only [Category.assoc, Subcomplex.lift_ι]
    have hW : ((accKappaHom κ C D : SSet.{u + 2}) ◁
          Subcomplex.lift (eId SSet.{u + 2} D.1) (range_eId_le_accKappaHom κ D)) ≫
        ((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D D).ι) =
        (accKappaHom κ C D).ι ⊗ₘ eId SSet.{u + 2} D.1 := by
      rw [MonoidalCategory.tensorHom_def', ← Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, Subcomplex.lift_ι, MonoidalCategory.tensorHom_def']
    rw [← Category.assoc _ ((accKappaHom κ C D).ι ⊗ₘ _), hW]
    have h1 := e_comp_id SSet.{u + 2} C.1 D.1
    calc (ρ_ (accKappaHom κ C D : SSet.{u + 2})).inv ≫
          ((accKappaHom κ C D).ι ⊗ₘ eId SSet.{u + 2} D.1) ≫ eComp SSet.{u + 2} C.1 D.1 D.1
        = (accKappaHom κ C D).ι ≫ (ρ_ (C.1 ⟶[SSet.{u + 2}] D.1)).inv ≫
            ((C.1 ⟶[SSet.{u + 2}] D.1) ◁ eId SSet.{u + 2} D.1) ≫ eComp SSet.{u + 2} C.1 D.1 D.1 := by
          rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← Category.assoc,
            ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc, Category.assoc]
      _ = (accKappaHom κ C D).ι := by rw [h1, Category.comp_id]
      _ = 𝟙 _ ≫ (accKappaHom κ C D).ι := (Category.id_comp _).symm)
  assoc B C D E := (cancel_mono (accKappaHom κ B E).ι).1 (by
    simp only [Category.assoc, Subcomplex.lift_ι]
    have h1 := e_assoc SSet.{u + 2} B.1 C.1 D.1 E.1
    have hL : ((accKappaHom κ B C).ι ⊗ₘ (accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫
        ((B.1 ⟶[SSet.{u + 2}] C.1) ◁ eComp SSet.{u + 2} C.1 D.1 E.1) =
        ((accKappaHom κ B C).ι ⊗ₘ
          ((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1) := by
      rw [← Category.comp_id (accKappaHom κ B C).ι, ← MonoidalCategory.tensorHom_comp_tensorHom]
      simp [MonoidalCategory.tensorHom_def]
    have hR : (((accKappaHom κ B C).ι ⊗ₘ (accKappaHom κ C D).ι) ⊗ₘ (accKappaHom κ D E).ι) ≫
        (eComp SSet.{u + 2} B.1 C.1 D.1 ▷ (D.1 ⟶[SSet.{u + 2}] E.1)) =
        ((((accKappaHom κ B C).ι ⊗ₘ (accKappaHom κ C D).ι) ≫ eComp SSet.{u + 2} B.1 C.1 D.1) ⊗ₘ
          (accKappaHom κ D E).ι) := by
      rw [← Category.comp_id (accKappaHom κ D E).ι, ← MonoidalCategory.tensorHom_comp_tensorHom]
      simp [MonoidalCategory.tensorHom_def']
    have hWL : ((accKappaHom κ B C : SSet.{u + 2}) ◁
          Subcomplex.lift (((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫
            eComp SSet.{u + 2} C.1 D.1 E.1) (range_eComp_le_accKappaHom κ C D E)) ≫
          ((accKappaHom κ B C).ι ⊗ₘ (accKappaHom κ C E).ι) =
        (accKappaHom κ B C).ι ⊗ₘ
          (((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Subcomplex.lift_ι]
    have hWR : (Subcomplex.lift (((accKappaHom κ B C).ι ⊗ₘ (accKappaHom κ C D).ι) ≫
            eComp SSet.{u + 2} B.1 C.1 D.1) (range_eComp_le_accKappaHom κ B C D) ▷
          (accKappaHom κ D E : SSet.{u + 2})) ≫
          ((accKappaHom κ B D).ι ⊗ₘ (accKappaHom κ D E).ι) =
        (((accKappaHom κ B C).ι ⊗ₘ (accKappaHom κ C D).ι) ≫ eComp SSet.{u + 2} B.1 C.1 D.1) ⊗ₘ
          (accKappaHom κ D E).ι := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Subcomplex.lift_ι]
    rw [← Category.assoc _ ((accKappaHom κ B C).ι ⊗ₘ _), hWL, ← hL,
      ← Category.assoc _ ((accKappaHom κ B D).ι ⊗ₘ _), hWR, ← hR,
      ← Category.assoc (α_ _ _ _).inv, ← Category.assoc (α_ _ _ _).inv,
      ← MonoidalCategory.associator_inv_naturality, Category.assoc, Category.assoc, h1,
      ← Category.assoc])

/-- Locally Kan simplicial category `Acc_κ^Δ`. -/
@[expose]
def accKappaSimplicial (κ : Cardinal.{u}) : SmallSimplicialCategory.{u + 2} :=
  letI := accKappaEnrichedCategory κ
  EnrichedCat.of SSet.{u + 2} (AccKappaObject.{u} κ)

/-- Underlying ordinary simplicial category of `accKappaSimplicial κ`. -/
abbrev AccKappaCat (κ : Cardinal.{u}) : Type (u + 2) :=
  letI := accKappaEnrichedCategory κ
  ForgetEnrichment SSet.{u + 2} (AccKappaObject.{u} κ)

/-- Coherent nerve `Acc_κ` of `κ`-accessible `∞`-categories (HTT Definition 5.4.2.14). -/
abbrev accKappa (κ : Cardinal.{u}) : SSet.{u + 2} :=
  simplicialNerveFunctor.obj (accKappaSimplicial κ)

theorem accKappa_quasicategory (κ : Cardinal.{u}) : (accKappa κ).Quasicategory := by
  let := accKappaEnrichedCategory κ
  exact @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} (AccKappaObject.{u} κ)) _ _
    (fun C D ↦ kanComplex_accKappaHom κ C D)

/-- On objects, `θ : Acc_κ ⟶ essSmallCat` sends `C` to its `κ`-compact full subcategory `C^κ`. -/
def accKappaCompactObject (κ : Cardinal.{u}) (C : AccKappaObject.{u} κ) :
    EssSmallCatObject.{u} :=
  letI : C.1.1.Quasicategory := C.1.2
  ⟨⟨(kappaCompactObjects.{u + 1, u, u} C.1.1 κ : SSet.{u + 1}),
      quasicategory_kappaCompactObjects C.1.1 κ⟩,
    (isEssentiallySmall_and_isIdempotentComplete_kappaCompact C.2).1⟩

theorem isIdempotentComplete_accKappaCompactObject (κ : Cardinal.{u}) (C : AccKappaObject.{u} κ) :
    IsIdempotentComplete (accKappaCompactObject κ C).1.1 :=
  letI : C.1.1.Quasicategory := C.1.2
  (isEssentiallySmall_and_isIdempotentComplete_kappaCompact C.2).2

/-- Enriched Hom map of `θ : Acc_κ ⟶ essSmallCat`. -/
def accKappaCompactHomMap (κ : Cardinal.{u}) (C D : AccKappaObject.{u} κ) :
    (accKappaHom κ C D : SSet.{u + 2}) ⟶
      ((accKappaCompactObject κ C).1 ⟶[SSet.{u + 2}] (accKappaCompactObject κ D).1) :=
  letI : C.1.1.Quasicategory := C.1.2
  letI : D.1.1.Quasicategory := D.1.2
  (accKappaHomIso κ C D).hom ≫
    (SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCoreMap (accKappaRestrict κ C.1.1 D.1.1)) ≫
    (catInfinity.homIsoULiftEquivalenceCore
      (accKappaCompactObject κ C).1 (accKappaCompactObject κ D).1).inv

private theorem mono_uliftFunctor_map {X Y : SSet.{u + 1}} (f : X ⟶ Y) [Mono f] :
    Mono ((SSet.uliftFunctor.{u + 2, u + 1}).map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y hxy
  apply ULift.ext
  exact (mono_iff_injective (f.app d)).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance d)
    (congrArg ULift.down hxy)

private theorem accKappaCompactHomMap_homInclusion (κ : Cardinal.{u}) (C D : AccKappaObject.{u} κ) :
    accKappaCompactHomMap κ C D ≫
        catInfinity.homInclusion (accKappaCompactObject κ C).1 (accKappaCompactObject κ D).1 ≫
        (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj (accKappaCompactObject κ C).1.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, u, u} D.1.1 κ).ι) =
      (accKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1 ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjects.{u + 1, u, u} C.1.1 κ).ι)).app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1.1) := by
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let CK := (accKappaCompactObject κ C).1
  let DK := (accKappaCompactObject κ D).1
  unfold accKappaCompactHomMap
  rw [← catInfinity.homIsoULiftEquivalenceCore_hom_comp CK DK,
    ← catInfinity.homIsoULiftEquivalenceCore_hom_comp C.1 D.1]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc]
  have hL : (SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCoreMap (accKappaRestrict κ C.1.1 D.1.1)) ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom CK.1).obj DK.1)).ι =
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCore (accKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1})).ι ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (accKappaRestrict κ C.1.1 D.1.1) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, equivalenceCoreMap_ι]
  have hMid : (accKappaHomIso κ C D).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCore (accKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1})).ι ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (accKappaFunctorCategory κ C.1.1 D.1.1).ι =
      (accKappaHom κ C D).ι ≫ (catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom C.1.1).obj D.1.1)).ι := by
    rw [← CategoryTheory.Functor.map_comp, ← equivalenceCoreMap_ι,
      CategoryTheory.Functor.map_comp, ← Category.assoc, accKappaHomIso_hom_comp, Category.assoc]
  have hPost : (SSet.uliftFunctor.{u + 2, u + 1}).map (accKappaRestrict κ C.1.1 D.1.1) ≫
      simplicialULiftExpComparison.{u + 1, u + 2} CK.1 DK.1 ≫
      (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1)).map
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjects.{u + 1, u, u} D.1.1 κ).ι) =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (accKappaFunctorCategory κ C.1.1 D.1.1).ι ≫
        simplicialULiftExpComparison.{u + 1, u + 2} C.1.1 D.1.1 ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjects.{u + 1, u, u} C.1.1 κ).ι)).app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1.1) := by
    rw [← simplicialULiftExpComparison_post, ← CategoryTheory.Functor.map_comp_assoc]
    dsimp only [CK, DK, accKappaCompactObject]
    rw [accKappaRestrict_post κ C.1.1 D.1.1, CategoryTheory.Functor.map_comp_assoc,
      simplicialULiftExpComparison_pre]
  calc (accKappaHomIso κ C D).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCoreMap (accKappaRestrict κ C.1.1 D.1.1)) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom CK.1).obj DK.1)).ι ≫
        simplicialULiftExpComparison.{u + 1, u + 2} CK.1 DK.1 ≫
        (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, u, u} D.1.1 κ).ι)
      = (accKappaHomIso κ C D).hom ≫
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (equivalenceCoreMap (accKappaRestrict κ C.1.1 D.1.1)) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom CK.1).obj DK.1)).ι) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} CK.1 DK.1 ≫
        (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, u, u} D.1.1 κ).ι) := by simp only [Category.assoc]
    _ = (accKappaHomIso κ C D).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCore (accKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1})).ι ≫
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (accKappaRestrict κ C.1.1 D.1.1) ≫
          simplicialULiftExpComparison.{u + 1, u + 2} CK.1 DK.1 ≫
          (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1)).map
            ((SSet.uliftFunctor.{u + 2, u + 1}).map
              (kappaCompactObjects.{u + 1, u, u} D.1.1 κ).ι)) := by
        rw [hL]; simp only [Category.assoc]
    _ = ((accKappaHomIso κ C D).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCore (accKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1})).ι ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (accKappaFunctorCategory κ C.1.1 D.1.1).ι) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} C.1.1 D.1.1 ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjects.{u + 1, u, u} C.1.1 κ).ι)).app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1.1) := by
        rw [hPost]; simp only [Category.assoc]
    _ = _ := by rw [hMid]; simp only [Category.assoc]

/-- Strict simplicial functor `θ_S : Acc_κ^Δ ⟶ essSmallCatSimplicial` sending `C` to `C^κ`. -/
def accKappaCompactFunctorSimplicial (κ : Cardinal.{u}) :
    accKappaSimplicial κ ⟶ essSmallCatSimplicial.{u} :=
  letI := accKappaEnrichedCategory κ
  letI := essSmallCatEnrichedCategory.{u}
  { obj := accKappaCompactObject κ
    map := accKappaCompactHomMap κ
    map_id := fun C ↦ by
      let CK := accKappaCompactObject κ C
      have : Mono ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjects.{u + 1, u, u} C.1.1 κ).ι) := mono_uliftFunctor_map _
      have : Mono ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, u, u} C.1.1 κ).ι)) :=
        CategoryTheory.Functor.map_mono _ _
      apply (cancel_mono (catInfinity.homInclusion CK.1 CK.1)).1
      apply (cancel_mono ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, u, u} C.1.1 κ).ι))).1
      rw [Category.assoc, Category.assoc,
        accKappaCompactHomMap_homInclusion κ C C,
        ← Category.assoc (eId SSet.{u + 2} C),
        show eId SSet.{u + 2} C ≫ (accKappaHom κ C C).ι = eId SSet.{u + 2} C.1 from
          Subcomplex.lift_ι _ (range_eId_le_accKappaHom κ C),
        Category.assoc, ← Category.assoc (eId SSet.{u + 2} C.1), catInfinity.eId_homInclusion,
        show eId SSet.{u + 2} (accKappaCompactObject κ C) = eId SSet.{u + 2} CK.1 from rfl,
        ← Category.assoc (eId SSet.{u + 2} CK.1), catInfinity.eId_homInclusion]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.id, MonoidalClosed.id,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      exact MonoidalCategory.rightUnitor_naturality _
    map_comp := fun C D E ↦ by
      let CK := accKappaCompactObject κ C
      let DK := accKappaCompactObject κ D
      let EK := accKappaCompactObject κ E
      have : Mono ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjects.{u + 1, u, u} E.1.1 κ).ι) := mono_uliftFunctor_map _
      have : Mono ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, u, u} E.1.1 κ).ι)) :=
        CategoryTheory.Functor.map_mono _ _
      apply (cancel_mono (catInfinity.homInclusion CK.1 EK.1)).1
      apply (cancel_mono ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, u, u} E.1.1 κ).ι))).1
      rw [Category.assoc, Category.assoc,
        accKappaCompactHomMap_homInclusion κ C E,
        ← Category.assoc (eComp SSet.{u + 2} C D E),
        show eComp SSet.{u + 2} C D E ≫ (accKappaHom κ C E).ι =
          ((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1 from
          Subcomplex.lift_ι _ (range_eComp_le_accKappaHom κ C D E),
        Category.assoc, Category.assoc, ← Category.assoc (eComp SSet.{u + 2} C.1 D.1 E.1),
        catInfinity.eComp_homInclusion,
        show eComp SSet.{u + 2} (accKappaCompactObject κ C) (accKappaCompactObject κ D)
          (accKappaCompactObject κ E) = eComp SSet.{u + 2} CK.1 DK.1 EK.1 from rfl,
        Category.assoc (accKappaCompactHomMap κ C D ⊗ₘ accKappaCompactHomMap κ D E),
        Category.assoc, ← Category.assoc (eComp SSet.{u + 2} CK.1 DK.1 EK.1),
        catInfinity.eComp_homInclusion]
      apply MonoidalClosed.uncurry_injective
      have hPost1 : uncurry (accKappaCompactHomMap κ C D ≫
          catInfinity.homInclusion CK.1 DK.1) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, u, u} D.1.1 κ).ι =
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjects.{u + 1, u, u} C.1.1 κ).ι ▷ _) ≫
          uncurry ((accKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1) := by
        have hL := congrArg MonoidalClosed.uncurry (accKappaCompactHomMap_homInclusion κ C D)
        rw [← Category.assoc (accKappaCompactHomMap κ C D),
          ← Category.assoc (accKappaHom κ C D).ι,
          MonoidalClosed.uncurry_natural_right,
          MonoidalClosed.uncurry_natural_left ((accKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1),
          MonoidalClosed.uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalClosed.uncurry_eq] at hL
        exact hL
      have hPost2 : uncurry (accKappaCompactHomMap κ D E ≫
          catInfinity.homInclusion DK.1 EK.1) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, u, u} E.1.1 κ).ι =
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjects.{u + 1, u, u} D.1.1 κ).ι ▷ _) ≫
          uncurry ((accKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1) := by
        have hR := congrArg MonoidalClosed.uncurry (accKappaCompactHomMap_homInclusion κ D E)
        rw [← Category.assoc (accKappaCompactHomMap κ D E),
          ← Category.assoc (accKappaHom κ D E).ι,
          MonoidalClosed.uncurry_natural_right,
          MonoidalClosed.uncurry_natural_left ((accKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1),
          MonoidalClosed.uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalClosed.uncurry_eq] at hR
        exact hR
      rw [← Category.assoc ((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι),
        ← Category.assoc (((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫ _),
        ← Category.assoc (accKappaCompactHomMap κ C D ⊗ₘ accKappaCompactHomMap κ D E),
        MonoidalClosed.uncurry_natural_right,
        ← Category.assoc (accKappaCompactHomMap κ C D ⊗ₘ accKappaCompactHomMap κ D E),
        MonoidalClosed.uncurry_natural_left ((((accKappaHom κ C D).ι ⊗ₘ (accKappaHom κ D E).ι) ≫ _) ≫ _),
        MonoidalClosed.uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
        ← MonoidalClosed.uncurry_eq,
        MonoidalCategory.tensorHom_comp_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom,
        uncurry_tensorHom_comp ((accKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1)
          ((accKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1),
        uncurry_tensorHom_comp
          (accKappaCompactHomMap κ C D ≫ catInfinity.homInclusion CK.1 DK.1)
          (accKappaCompactHomMap κ D E ≫ catInfinity.homInclusion DK.1 EK.1)]
      simp only [Category.assoc] at hPost1 hPost2 ⊢
      calc ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjects.{u + 1, u, u} C.1.1 κ).ι ▷ _) ≫
            (α_ _ _ _).inv ≫
            (uncurry ((accKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1) ▷ _) ≫
            uncurry ((accKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1)
        _ = (α_ _ _ _).inv ≫
            (((SSet.uliftFunctor.{u + 2, u + 1}).map
              (kappaCompactObjects.{u + 1, u, u} C.1.1 κ).ι ▷ _) ▷ _) ≫
            (uncurry ((accKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1) ▷ _) ≫
            uncurry ((accKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1) := by
            rw [MonoidalCategory.associator_inv_naturality_left_assoc]
        _ = (α_ _ _ _).inv ≫
            ((((SSet.uliftFunctor.{u + 2, u + 1}).map
              (kappaCompactObjects.{u + 1, u, u} C.1.1 κ).ι ▷ _) ≫
              uncurry ((accKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1)) ▷ _) ≫
            uncurry ((accKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1) := by
            rw [MonoidalCategory.comp_whiskerRight_assoc]
        _ = (α_ _ _ _).inv ≫
            ((uncurry (accKappaCompactHomMap κ C D ≫ catInfinity.homInclusion CK.1 DK.1) ≫
              (SSet.uliftFunctor.{u + 2, u + 1}).map
                (kappaCompactObjects.{u + 1, u, u} D.1.1 κ).ι) ▷ _) ≫
            uncurry ((accKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1) := by
            rw [← hPost1]; rfl
        _ = (α_ _ _ _).inv ≫
            (uncurry (accKappaCompactHomMap κ C D ≫ catInfinity.homInclusion CK.1 DK.1) ▷ _) ≫
            uncurry (accKappaCompactHomMap κ D E ≫ catInfinity.homInclusion DK.1 EK.1) ≫
            (SSet.uliftFunctor.{u + 2, u + 1}).map
              (kappaCompactObjects.{u + 1, u, u} E.1.1 κ).ι := by
            rw [MonoidalCategory.comp_whiskerRight_assoc, ← hPost2] }

/-- Coherent nerve functor `θ : Acc_κ ⟶ essSmallCat` sending each `κ`-accessible `∞`-category `C`
to its `κ`-compact full subcategory `C^κ`. -/
def accKappaCompactFunctor (κ : Cardinal.{u}) :
    accKappa κ ⟶ essSmallCat.{u} :=
  simplicialNerveFunctor.map (accKappaCompactFunctorSimplicial κ)

/-- Full faithfulness of `θ_S : Acc_κ^Δ ⟶ essSmallCatSimplicial` (HTT Proposition 5.4.2.15(1)). -/
theorem isFullyFaithful_accKappaCompactFunctorSimplicial (κ : Cardinal.{u}) :
    SimplicialFunctor.IsFullyFaithful (accKappaCompactFunctorSimplicial κ) := by
  let := accKappaEnrichedCategory κ
  let := essSmallCatEnrichedCategory.{u}
  intro C D
  let C' : AccKappaObject.{u} κ := C
  let D' : AccKappaObject.{u} κ := D
  let : C'.1.1.Quasicategory := C'.1.2
  let : D'.1.1.Quasicategory := D'.1.2
  let : (kappaCompactObjects.{u + 1, u, u} C'.1.1 κ : SSet.{u + 1}).Quasicategory :=
    quasicategory_kappaCompactObjects C'.1.1 κ
  let : (kappaCompactObjects.{u + 1, u, u} D'.1.1 κ : SSet.{u + 1}).Quasicategory :=
    quasicategory_kappaCompactObjects D'.1.1 κ
  let : ((ihom C'.1.1).obj D'.1.1).Quasicategory := functorSimplicialSet_quasicategory C'.1.1 D'.1.1
  let : ((ihom (kappaCompactObjects.{u + 1, u, u} C'.1.1 κ : SSet.{u + 1})).obj
      (kappaCompactObjects.{u + 1, u, u} D'.1.1 κ : SSet.{u + 1})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (accKappaFunctorCategory κ C'.1.1 D'.1.1 : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hRes : categoricalEquivalences (accKappaRestrict κ C'.1.1 D'.1.1) :=
    categoricalEquivalences_accKappaRestrict C'.2
      (isIndKappaAccessible_hasSmallKappaFilteredColimits D'.2)
  have hCore : HasSimplicialHomotopyInverse
      (equivalenceCoreMap (accKappaRestrict κ C'.1.1 D'.1.1)) :=
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hRes
  have hULift : simplicialGeometricWeakEquivalences
      ((SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCoreMap (accKappaRestrict κ C'.1.1 D'.1.1))) :=
    (simplicialGeometricWeakEquivalences_ulift_iff _).2
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hCore)
  change IsIso (simplicialGeometricWeakEquivalences.Q.map (accKappaCompactHomMap κ C' D'))
  have hWeq : simplicialGeometricWeakEquivalences (accKappaCompactHomMap κ C' D') := by
    dsimp only [accKappaCompactHomMap]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hULift
        (simplicialGeometricWeakEquivalences.of_isIso _))
  exact Localization.inverts simplicialGeometricWeakEquivalences.Q
    simplicialGeometricWeakEquivalences _ hWeq

/-- Full faithfulness of `θ : Acc_κ ⟶ essSmallCat` (HTT Proposition 5.4.2.15(1)). -/
theorem isFullyFaithful_accKappaCompactFunctor (κ : Cardinal.{u}) :
    SimplicialMap.IsFullyFaithful (accKappaCompactFunctor κ) := by
  let : ∀ a b : accKappaSimplicial κ, (a ⟶[SSet.{u + 2}] b).KanComplex :=
    fun a b ↦ kanComplex_accKappaHom κ a b
  let : ∀ a b : essSmallCatSimplicial.{u}, (a ⟶[SSet.{u + 2}] b).KanComplex :=
    fun a b ↦ catInfinity.kanComplex_hom a.1 b.1
  exact (SimplicialFunctor.isFullyFaithful_iff_coherentNerve
    (accKappaCompactFunctorSimplicial κ)).1
    (isFullyFaithful_accKappaCompactFunctorSimplicial κ)

/-- For every `u`-small quasicategory `C₀` and regular cardinal `κ`, `Ind_κ(C₀)` is an object of
`Acc_κ`. -/
def indObjectsAccKappa (C₀ : SSet.{u}) [C₀.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    AccKappaObject.{u} κ :=
  ⟨⟨(indObjects C₀ κ : SSet.{u + 1}), inferInstance⟩,
    ⟨hκ, C₀, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩⟩

private theorem coherentNerveVertexEquiv_accKappaCompactFunctor (κ : Cardinal.{u})
    (v : (accKappa κ) _⦋0⦌) :
    coherentNerveVertexEquiv essSmallCatSimplicial.{u}
        ((accKappaCompactFunctor κ).app (op ⦋0⦌) v) =
      accKappaCompactObject κ (coherentNerveVertexEquiv (accKappaSimplicial κ) v) := by
  rw [accKappaCompactFunctor, coherentNerveVertexEquiv_naturality]
  rfl

/-- Factorization of `θ : Acc_κ ⟶ essSmallCat` into the idempotent-complete full subcategory
`essSmallCatIdem` (`Cat_∞^∨`). -/
def accKappaCompactToIdem (κ : Cardinal.{u}) :
    accKappa κ ⟶ (essSmallCatIdem.{u} : SSet.{u + 2}) :=
  Subcomplex.lift (accKappaCompactFunctor κ) (by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change IsIdempotentComplete
      (coherentNerveVertexEquiv essSmallCatSimplicial.{u}
        ((accKappaCompactFunctor κ).app (op ⦋0⦌) v)).1.1
    rw [coherentNerveVertexEquiv_accKappaCompactFunctor]
    exact isIdempotentComplete_accKappaCompactObject κ _)

@[reassoc (attr := simp)]
theorem accKappaCompactToIdem_ι (κ : Cardinal.{u}) :
    accKappaCompactToIdem κ ≫ essSmallCatIdem.{u}.ι = accKappaCompactFunctor κ :=
  Subcomplex.lift_ι _ _

/-- The corestricted compact-objects functor `Acc_κ ⟶ Cat_∞^∨` is a categorical equivalence
(HTT Proposition 5.4.2.15). -/
theorem categoricalEquivalences_accKappaCompactToIdem (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    categoricalEquivalences (accKappaCompactToIdem κ) := by
  let : (accKappa κ).Quasicategory := accKappa_quasicategory κ
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  let : (essSmallCatIdem.{u} : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  have hFF : SimplicialMap.IsFullyFaithful (accKappaCompactToIdem κ) := by
    have hComp : SimplicialMap.IsFullyFaithful (accKappaCompactToIdem κ ≫ essSmallCatIdem.{u}.ι) := by
      rw [accKappaCompactToIdem_ι]
      exact isFullyFaithful_accKappaCompactFunctor κ
    have hι := isFullyFaithful_fullSubcategory_ι essSmallCatIdemProp.{u}
    rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hComp hι ⊢
    intro x y
    have h1 := hComp x y
    have h2 := hι ((accKappaCompactToIdem κ).app (op ⦋0⦌) x)
      ((accKappaCompactToIdem κ).app (op ⦋0⦌) y)
    have hEq := RightMappingComparison.realizedHomMap_comp
      coherentRealization coherentRealizationObjectsIso
      (rfl : accKappaCompactToIdem κ ≫ essSmallCatIdem.{u}.ι = _)
      (x := x) (y := y) rfl rfl rfl rfl rfl rfl
    rw [← hEq, CategoryTheory.Functor.map_comp] at h1
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h2 h1
  have hEss : SimplicialMap.IsEssentiallySurjective (accKappaCompactToIdem κ) := by
    refine ⟨fun Y₀ ↦ ?_⟩
    obtain ⟨Y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective Y₀
    let D : EssSmallCatObject.{u} := coherentNerveVertexEquiv essSmallCatSimplicial.{u} Y.val
    have hDIdem : IsIdempotentComplete D.1.1 := (mem_fullSubcategory_obj_zero _ Y.val).1 Y.property
    let : D.1.1.Quasicategory := D.1.2
    obtain ⟨D₀, _, e, he⟩ :=
      isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.1 D.2
    let U := (SSet.uliftFunctor.{u + 1, u}).obj D₀
    let : U.Quasicategory := (quasicategory_ulift_iff D₀).2 inferInstance
    obtain ⟨eInv, he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
    have heInv : categoricalEquivalences eInv :=
      (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, he2, he1⟩
    have hUIdem : IsIdempotentComplete U :=
      isIdempotentComplete_of_categoricalEquivalences heInv hDIdem
    let I : AccKappaObject.{u} κ := indObjectsAccKappa D₀ hκ
    let : (kappaCompactObjects.{u + 1, u, u} (indObjects D₀ κ : SSet.{u + 1}) κ :
        SSet.{u + 1}).Quasicategory := quasicategory_kappaCompactObjects _ κ
    have hJ : categoricalEquivalences (indYonedaToCompact D₀ hκ) :=
      (isIdempotentCompletion_indYonedaToCompact D₀ hκ).categoricalEquivalences_of_isIdempotentComplete hUIdem
    obtain ⟨jInv, hj1, hj2⟩ := (categoricalEquivalences_iff_exists_inverse (indYonedaToCompact D₀ hκ)).1 hJ
    have hjInv : categoricalEquivalences jInv :=
      (categoricalEquivalences_iff_exists_inverse jInv).2 ⟨indYonedaToCompact D₀ hκ, hj2, hj1⟩
    have hIsoAmb : Nonempty
        (HomotopyCategory.mk ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm
            (accKappaCompactObject κ I)) ≅
          HomotopyCategory.mk ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm D)) :=
      essSmallCat_homotopyIso_of_categoricalEquivalences (jInv ≫ e)
        (categoricalEquivalences.comp_mem _ _ hjInv he)
    let x : (accKappa κ) _⦋0⦌ := (coherentNerveVertexEquiv (accKappaSimplicial κ)).symm I
    have hFx : essSmallCatIdem.{u}.ι.app (op ⦋0⦌) ((accKappaCompactToIdem κ).app (op ⦋0⦌) x) =
        (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm (accKappaCompactObject κ I) := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (accKappaCompactToIdem_ι κ) (op ⦋0⦌)) x
      change essSmallCatIdem.{u}.ι.app (op ⦋0⦌) ((accKappaCompactToIdem κ).app (op ⦋0⦌) x) =
        (accKappaCompactFunctor κ).app (op ⦋0⦌) x at h1
      rw [h1]
      apply (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_accKappaCompactFunctor,
        Equiv.apply_symm_apply]
    have hYval : (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm D = Y.val :=
      Equiv.symm_apply_apply _ _
    have hFull := (isFullyFaithful_fullSubcategory_ι essSmallCatIdemProp.{u}).ordinary.some
    obtain ⟨iso⟩ := hIsoAmb
    have hIso' : (SSet.mapHomotopyCategory essSmallCatIdem.{u}.ι).obj
          (HomotopyCategory.mk ((accKappaCompactToIdem κ).app (op ⦋0⦌) x)) ≅
        (SSet.mapHomotopyCategory essSmallCatIdem.{u}.ι).obj (HomotopyCategory.mk Y) :=
      eqToIso (congrArg HomotopyCategory.mk hFx) ≪≫ iso ≪≫ eqToIso (congrArg HomotopyCategory.mk hYval)
    exact ⟨HomotopyCategory.mk x, ⟨hFull.preimageIso hIso'⟩⟩
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hFF, hEss⟩)

/-! ### Section 5: Reflectivity of `Cat_∞^∨ ⊆ Cat_∞` (HTT Proposition 5.4.2.16) -/

private theorem eHomWhiskerRight_essSmallCat_eq
    {C D : EssSmallCatObject.{u}} (f₀ : C.1.1 ⟶ D.1.1) (E : EssSmallCatObject.{u}) :
    letI := essSmallCatEnrichedCategory.{u}
    letI : C.1.1.Quasicategory := C.1.2
    letI : D.1.1.Quasicategory := D.1.2
    letI : E.1.1.Quasicategory := E.1.2
    let fHom : (ForgetEnrichment.of SSet.{u + 2} C : EssSmallCat.{u}) ⟶
        ForgetEnrichment.of SSet.{u + 2} D :=
      (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv C.1 D.1 f₀)
    eHomWhiskerRight SSet.{u + 2} fHom (ForgetEnrichment.of SSet.{u + 2} E) =
      (catInfinity.homIsoULiftEquivalenceCore D.1 E.1).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((pre f₀).app E.1.1)) ≫
        (catInfinity.homIsoULiftEquivalenceCore C.1 E.1).inv := by
  let := essSmallCatEnrichedCategory.{u}
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let : E.1.1.Quasicategory := E.1.2
  intro fHom
  apply (cancel_mono (catInfinity.homInclusion C.1 E.1)).1
  have hLHS : eHomWhiskerRight SSet.{u + 2} fHom (ForgetEnrichment.of SSet.{u + 2} E) ≫
      catInfinity.homInclusion C.1 E.1 =
      catInfinity.homInclusion D.1 E.1 ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀)).app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj E.1.1) := by
    dsimp only [eHomWhiskerRight]
    change (λ_ (D.1 ⟶[SSet.{u + 2}] E.1)).inv ≫
        ((eHomEquiv SSet.{u + 2} fHom ▷ (D.1 ⟶[SSet.{u + 2}] E.1)) ≫
          eComp SSet.{u + 2} C.1 D.1 E.1) ≫
        catInfinity.homInclusion C.1 E.1 = _
    rw [Category.assoc, catInfinity.eComp_homInclusion, ← Category.assoc (λ_ _).inv]
    have hf : eHomEquiv SSet.{u + 2} fHom ≫ catInfinity.homInclusion C.1 D.1 =
        curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀) := by
      dsimp only [fHom]
      rw [Equiv.apply_symm_apply]
      exact catInfinity.homPointEquiv_homInclusion f₀
    have hW : ((eHomEquiv SSet.{u + 2} fHom ▷ (D.1 ⟶[SSet.{u + 2}] E.1)) ≫
        (catInfinity.homInclusion C.1 D.1 ⊗ₘ catInfinity.homInclusion D.1 E.1)) =
        curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀) ⊗ₘ catInfinity.homInclusion D.1 E.1 := by
      rw [MonoidalCategory.tensorHom_def, ← Category.assoc,
        ← MonoidalCategory.comp_whiskerRight, hf, MonoidalCategory.tensorHom_def]
    rw [Category.assoc (λ_ _).inv, ← Category.assoc (eHomEquiv SSet.{u + 2} fHom ▷ _), hW]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left (catInfinity.homInclusion D.1 E.1),
      MonoidalClosed.uncurry_pre,
      MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_natural_left, uncurry_tensorHom_comp]
    have hCur : uncurry (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀)) =
        (ρ_ _).hom ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map f₀ := by
      unfold curry'
      rw [MonoidalClosed.uncurry_curry]
    have hTri : (catInfinity.lift C.1 ◁ (λ_ (D.1 ⟶[SSet.{u + 2}] E.1)).inv) ≫
        (α_ (catInfinity.lift C.1) (𝟙_ SSet.{u + 2}) (D.1 ⟶[SSet.{u + 2}] E.1)).inv ≫
        ((ρ_ (catInfinity.lift C.1)).hom ▷ (D.1 ⟶[SSet.{u + 2}] E.1)) = 𝟙 _ := by
      have hTri' : (α_ (catInfinity.lift C.1) (𝟙_ SSet.{u + 2}) (D.1 ⟶[SSet.{u + 2}] E.1)).inv ≫
          ((ρ_ (catInfinity.lift C.1)).hom ▷ (D.1 ⟶[SSet.{u + 2}] E.1)) =
          catInfinity.lift C.1 ◁ (λ_ (D.1 ⟶[SSet.{u + 2}] E.1)).hom :=
        (Iso.inv_comp_eq _).2
          (MonoidalCategory.triangle (catInfinity.lift C.1) (D.1 ⟶[SSet.{u + 2}] E.1)).symm
      rw [hTri', ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
    rw [hCur, MonoidalCategory.comp_whiskerRight_assoc]
    calc (catInfinity.lift C.1 ◁ (λ_ (D.1 ⟶[SSet.{u + 2}] E.1)).inv) ≫
          (α_ (catInfinity.lift C.1) (𝟙_ SSet.{u + 2}) (D.1 ⟶[SSet.{u + 2}] E.1)).inv ≫
          ((ρ_ (catInfinity.lift C.1)).hom ▷ (D.1 ⟶[SSet.{u + 2}] E.1)) ≫
          ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀ ▷ (D.1 ⟶[SSet.{u + 2}] E.1)) ≫
          uncurry (catInfinity.homInclusion D.1 E.1)
        = ((catInfinity.lift C.1 ◁ (λ_ (D.1 ⟶[SSet.{u + 2}] E.1)).inv) ≫
            (α_ (catInfinity.lift C.1) (𝟙_ SSet.{u + 2}) (D.1 ⟶[SSet.{u + 2}] E.1)).inv ≫
            ((ρ_ (catInfinity.lift C.1)).hom ▷ (D.1 ⟶[SSet.{u + 2}] E.1))) ≫
          ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀ ▷ (D.1 ⟶[SSet.{u + 2}] E.1)) ≫
          uncurry (catInfinity.homInclusion D.1 E.1) := by
            simp only [Category.assoc]
      _ = _ := by rw [hTri, Category.id_comp]
  have hRHS : ((catInfinity.homIsoULiftEquivalenceCore D.1 E.1).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((pre f₀).app E.1.1)) ≫
      (catInfinity.homIsoULiftEquivalenceCore C.1 E.1).inv) ≫ catInfinity.homInclusion C.1 E.1 =
      catInfinity.homInclusion D.1 E.1 ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀)).app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj E.1.1) := by
    rw [← catInfinity.homIsoULiftEquivalenceCore_hom_comp C.1 E.1,
      ← catInfinity.homIsoULiftEquivalenceCore_hom_comp D.1 E.1]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← CategoryTheory.Functor.map_comp_assoc, equivalenceCoreMap_ι,
      CategoryTheory.Functor.map_comp_assoc, simplicialULiftExpComparison_pre]
  exact hLHS.trans hRHS.symm

private theorem isLocalizationMorphism_essSmallCatIdem_of_isIdempotentCompletion
    {C D : EssSmallCatObject.{u}} (f₀ : C.1.1 ⟶ D.1.1) (hfIC : IsIdempotentCompletion f₀) :
    ∃ eEdge : (Δ[1] : SSet.{u + 2}) ⟶ essSmallCat.{u},
      eEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm C ∧
      eEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm D ∧
      IsLocalizationMorphism essSmallCatIdemProp.{u} eEdge := by
  let := essSmallCatEnrichedCategory.{u}
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let f : (ForgetEnrichment.of SSet.{u + 2} C : EssSmallCat.{u}) ⟶
      ForgetEnrichment.of SSet.{u + 2} D :=
    (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv C.1 D.1 f₀)
  let e := nerveEdgeOfHom f
  let eEdge : (Δ[1] : SSet.{u + 2}) ⟶ essSmallCat.{u} := SSet.yonedaEquiv.symm e.edge
  have hSrc : eEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm C := by
    have h1 := congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at h1
    exact h1.trans (simplicialNerveVertexEquiv_symm_essSmallCat_eq C)
  have hTgt : eEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm D := by
    have h1 := congrArg SSet.yonedaEquiv e.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at h1
    exact h1.trans (simplicialNerveVertexEquiv_symm_essSmallCat_eq D)
  refine ⟨eEdge, hSrc, hTgt, ?_⟩
  rw [isLocalizationMorphism_iff_isIso_precompose_edge essSmallCatIdemProp.{u} e]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · change IsIdempotentComplete
      (coherentNerveVertexEquiv essSmallCatSimplicial.{u}
        ((simplicialNerveVertexEquiv EssSmallCat.{u}).symm
          (ForgetEnrichment.of SSet.{u + 2} D))).1.1
    rw [simplicialNerveVertexEquiv_symm_essSmallCat_eq D, Equiv.apply_symm_apply]
    exact hfIC.isIdempotentComplete
  · let hKan : ∀ a b : EssSmallCat.{u}, (a ⟶[SSet.{u + 2}] b).KanComplex :=
      fun a b ↦ catInfinity.kanComplex_hom a.1 b.1
    have hPre := isIso_homotopyHomPrecompose_iff_eHomWhiskerRight hKan (nerveEdgeOfHom f) z
    rw [homOfNerveEdge_nerveEdgeOfHom] at hPre
    refine hPre.2 ?_
    let E : EssSmallCatObject.{u} := simplicialNerveVertexEquiv EssSmallCat.{u} z
    have hEIdem : IsIdempotentComplete E.1.1 := by
      have h1 : IsIdempotentComplete (coherentNerveVertexEquiv essSmallCatSimplicial.{u} z).1.1 := hz
      rwa [coherentNerveVertexEquiv_essSmallCat_eq z] at h1
    let : E.1.1.Quasicategory := E.1.2
    let : ((ihom D.1.1).obj E.1.1).Quasicategory := functorSimplicialSet_quasicategory D.1.1 E.1.1
    let : ((ihom C.1.1).obj E.1.1).Quasicategory := functorSimplicialSet_quasicategory C.1.1 E.1.1
    have hCatPre : categoricalEquivalences ((pre f₀).app E.1.1) :=
      (isCategoricalEquivalence_pre_idempotentCompletion f₀
        hfIC.isFullyFaithful hfIC.isIdempotentComplete hEIdem hfIC.retractDense).categoricalEquivalences
    have hCorePre : HasSimplicialHomotopyInverse (equivalenceCoreMap ((pre f₀).app E.1.1)) :=
      hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hCatPre
    have hULiftPre : simplicialGeometricWeakEquivalences
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((pre f₀).app E.1.1))) :=
      (simplicialGeometricWeakEquivalences_ulift_iff _).2
        (simplicialGeometricWeakEquivalences_of_homotopyInverse hCorePre)
    change simplicialGeometricWeakEquivalences
      (eHomWhiskerRight SSet.{u + 2} f (ForgetEnrichment.of SSet.{u + 2} E))
    rw [eHomWhiskerRight_essSmallCat_eq f₀ E]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hULiftPre
        (simplicialGeometricWeakEquivalences.of_isIso _))

/-- **HTT Proposition 5.4.2.16**: idempotent-complete essentially `u`-small `∞`-categories form a
reflective subcategory of `essSmallCat` (`Cat_∞^∨ ⊆ Cat_∞`). -/
theorem isReflectiveSubcategory_essSmallCatIdem :
    IsReflectiveSubcategory essSmallCatIdemProp.{u} := by
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  apply isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism
  intro c
  let C : EssSmallCatObject.{u} := coherentNerveVertexEquiv essSmallCatSimplicial.{u} c
  let : C.1.1.Quasicategory := C.1.2
  obtain ⟨C₀, _, e, he⟩ :=
    isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.1 C.2
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C₀
  let : U.Quasicategory := (quasicategory_ulift_iff C₀).2 inferInstance
  obtain ⟨eInv, he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have heInv : categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, he2, he1⟩
  let D : EssSmallCatObject.{u} :=
    accKappaCompactObject Cardinal.aleph0.{u}
      (indObjectsAccKappa C₀ Cardinal.isRegular_aleph0.{u})
  have hfIC : IsIdempotentCompletion (eInv ≫ indYonedaToCompact C₀ Cardinal.isRegular_aleph0.{u}) := by
    have hIC := isIdempotentCompletion_indYonedaToCompact C₀ Cardinal.isRegular_aleph0.{u}
    refine ⟨isFullyFaithful_comp (isFullyFaithful_of_categoricalEquivalences heInv)
        hIC.isFullyFaithful, hIC.isIdempotentComplete, fun y ↦ ?_⟩
    obtain ⟨u₀, ⟨ret⟩⟩ := hIC.retractDense y
    have hess := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse eInv).1
      heInv).1
    obtain ⟨x₀, ⟨iso⟩⟩ := hess.mem_essImage (HomotopyCategory.mk u₀)
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x₀
    let iso' := (SSet.mapHomotopyCategory
      (indYonedaToCompact C₀ Cardinal.isRegular_aleph0.{u})).mapIso iso
    exact ⟨x, ⟨{
      i := ret.i ≫ iso'.inv
      r := iso'.hom ≫ ret.r
      retract := by rw [Category.assoc, Iso.inv_hom_id_assoc]; exact ret.retract }⟩⟩
  obtain ⟨eLoc, hSrc, _, hLoc⟩ :=
    isLocalizationMorphism_essSmallCatIdem_of_isIdempotentCompletion (C := C) (D := D)
      (eInv ≫ indYonedaToCompact C₀ Cardinal.isRegular_aleph0.{u}) hfIC
  exact ⟨eLoc, hSrc.trans (Equiv.symm_apply_apply _ c), hLoc⟩

/-- Chosen left adjoint `essSmallCat ⟶ essSmallCatIdem` (the idempotent completion functor). -/
def essSmallCatIdemLocalization :
    essSmallCat.{u} ⟶ (essSmallCatIdem.{u} : SSet.{u + 2}) :=
  isReflectiveSubcategory_essSmallCatIdem.{u}.choose

theorem isQuasicategoryLeftAdjoint_essSmallCatIdemLocalization :
    IsQuasicategoryLeftAdjoint essSmallCatIdemLocalization.{u} essSmallCatIdem.{u}.ι :=
  isReflectiveSubcategory_essSmallCatIdem.{u}.choose_spec

/-! ### Section 6: `Ind_κ : Cat_∞ ⟶ Acc_κ` and HTT Proposition 5.4.2.17 -/

/-- Chosen homotopy inverse `essSmallCatIdem ⟶ Acc_κ` to `accKappaCompactToIdem κ`. -/
def accKappaCompactToIdemInv (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    (essSmallCatIdem.{u} : SSet.{u + 2}) ⟶ accKappa κ :=
  letI : (accKappa κ).Quasicategory := accKappa_quasicategory κ
  letI : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  letI : (essSmallCatIdem.{u} : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  ((categoricalEquivalences_iff_exists_inverse (accKappaCompactToIdem κ)).1
    (categoricalEquivalences_accKappaCompactToIdem κ hκ)).choose

theorem areHomotopic_accKappaCompactToIdem_comp_inv (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    AreHomotopic (accKappaCompactToIdem κ ≫ accKappaCompactToIdemInv κ hκ) (𝟙 (accKappa κ)) :=
  let : (accKappa κ).Quasicategory := accKappa_quasicategory κ
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  let : (essSmallCatIdem.{u} : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    ((categoricalEquivalences_iff_exists_inverse (accKappaCompactToIdem κ)).1
      (categoricalEquivalences_accKappaCompactToIdem κ hκ)).choose_spec.1

theorem areHomotopic_inv_comp_accKappaCompactToIdem (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    AreHomotopic (accKappaCompactToIdemInv κ hκ ≫ accKappaCompactToIdem κ)
      (𝟙 (essSmallCatIdem.{u} : SSet.{u + 2})) :=
  let : (accKappa κ).Quasicategory := accKappa_quasicategory κ
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  let : (essSmallCatIdem.{u} : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    ((categoricalEquivalences_iff_exists_inverse (accKappaCompactToIdem κ)).1
      (categoricalEquivalences_accKappaCompactToIdem κ hκ)).choose_spec.2

/-- The functor `Ind_κ : Cat_∞ ⟶ Acc_κ` on the essentially `u`-small model `essSmallCat.{u}`
(**HTT Proposition 5.4.2.17**): composition of the idempotent completion localization
`essSmallCat ⟶ essSmallCatIdem` with the equivalence `essSmallCatIdem ≃ Acc_κ`. -/
def indKappaEssSmallFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    essSmallCat.{u} ⟶ accKappa κ :=
  essSmallCatIdemLocalization.{u} ≫ accKappaCompactToIdemInv κ hκ

/-- `Ind_κ : essSmallCat ⟶ Acc_κ` is left adjoint to the compact-objects functor
`θ : Acc_κ ⟶ essSmallCat`. -/
theorem isQuasicategoryLeftAdjoint_indKappaEssSmallFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    IsQuasicategoryLeftAdjoint (indKappaEssSmallFunctor κ hκ) (accKappaCompactFunctor κ) := by
  let : (accKappa κ).Quasicategory := accKappa_quasicategory κ
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  let : (essSmallCatIdem.{u} : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  refine isQuasicategoryLeftAdjoint_essSmallCatIdemLocalization.{u}.of_categoricalEquivalences
    (a := 𝟙 essSmallCat.{u}) (b := accKappaCompactToIdem κ)
    (categoricalEquivalences.id_mem _)
    (categoricalEquivalences_accKappaCompactToIdem κ hκ) ?_ ?_
  · dsimp only [indKappaEssSmallFunctor]
    rw [Category.id_comp, Category.assoc]
    simpa only [Category.comp_id] using
      (areHomotopic_inv_comp_accKappaCompactToIdem κ hκ).comp_left essSmallCatIdemLocalization.{u}
  · rw [Category.comp_id, accKappaCompactToIdem_ι]
    exact AreHomotopic.refl _

/-- **HTT Proposition 5.4.2.17** (essentially `u`-small model): `Ind_κ : essSmallCat ⟶ Acc_κ`
exhibits `Acc_κ` as a localization of `Cat_∞` (admitting the fully faithful compact-objects functor
`θ : Acc_κ ⟶ essSmallCat` as right adjoint). -/
theorem isLocalizationFunctor_indKappaEssSmallFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    IsLocalizationFunctor (indKappaEssSmallFunctor κ hκ) :=
  ⟨accKappaCompactFunctor κ,
    isQuasicategoryLeftAdjoint_indKappaEssSmallFunctor κ hκ,
    isFullyFaithful_accKappaCompactFunctor κ⟩

/-- On every object `C ∈ essSmallCat` represented by a `u`-small model `C₀ ≃ C`, the value
`Ind_κ(C)` is isomorphic in `h(Acc_κ)` to `Ind_κ(C₀)`. -/
theorem indKappaEssSmallFunctor_obj_iso_indObjects {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (C : EssSmallCatObject.{u}) {C₀ : SSet.{u}} [C₀.Quasicategory]
    (e : (SSet.uliftFunctor.{u + 1, u}).obj C₀ ⟶ C.1.1) (he : categoricalEquivalences e) :
    Nonempty
      (HomotopyCategory.mk ((indKappaEssSmallFunctor κ hκ).app (op ⦋0⦌)
          ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm C)) ≅
        HomotopyCategory.mk ((coherentNerveVertexEquiv (accKappaSimplicial κ)).symm
          (indObjectsAccKappa C₀ hκ))) := by
  let := essSmallCatEnrichedCategory.{u}
  let : (accKappa κ).Quasicategory := accKappa_quasicategory κ
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  let : C.1.1.Quasicategory := C.1.2
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C₀
  let : U.Quasicategory := (quasicategory_ulift_iff C₀).2 inferInstance
  obtain ⟨eInv, he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have heInv : categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, he2, he1⟩
  let I : AccKappaObject.{u} κ := indObjectsAccKappa C₀ hκ
  let D : EssSmallCatObject.{u} := accKappaCompactObject κ I
  let : D.1.1.Quasicategory := D.1.2
  have hfIC : IsIdempotentCompletion (eInv ≫ indYonedaToCompact C₀ hκ) := by
    have hIC := isIdempotentCompletion_indYonedaToCompact C₀ hκ
    refine ⟨isFullyFaithful_comp (isFullyFaithful_of_categoricalEquivalences heInv)
        hIC.isFullyFaithful, hIC.isIdempotentComplete, fun y ↦ ?_⟩
    obtain ⟨u₀, ⟨ret⟩⟩ := hIC.retractDense y
    have hess := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse eInv).1
      heInv).1
    obtain ⟨x₀, ⟨iso⟩⟩ := hess.mem_essImage (HomotopyCategory.mk u₀)
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x₀
    let iso' := (SSet.mapHomotopyCategory (indYonedaToCompact C₀ hκ)).mapIso iso
    exact ⟨x, ⟨{
      i := ret.i ≫ iso'.inv
      r := iso'.hom ≫ ret.r
      retract := by rw [Category.assoc, Iso.inv_hom_id_assoc]; exact ret.retract }⟩⟩
  let f₀ : C.1.1 ⟶ D.1.1 := eInv ≫ indYonedaToCompact C₀ hκ
  let fHom : (ForgetEnrichment.of SSet.{u + 2} C : EssSmallCat.{u}) ⟶
      ForgetEnrichment.of SSet.{u + 2} D :=
    (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv C.1 D.1 f₀)
  let cV := (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm C
  let dV := (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm D
  let iV := (coherentNerveVertexEquiv (accKappaSimplicial κ)).symm I
  have hθI : (accKappaCompactFunctor κ).app (op ⦋0⦌) iV = dV := by
    apply (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_accKappaCompactFunctor,
      Equiv.apply_symm_apply]
  let F := SSet.mapHomotopyCategory (indKappaEssSmallFunctor κ hκ)
  let G := SSet.mapHomotopyCategory (accKappaCompactFunctor κ)
  let fHo : HomotopyCategory.mk cV ⟶ G.obj (HomotopyCategory.mk iV) :=
    eqToHom (congrArg HomotopyCategory.mk (simplicialNerveVertexEquiv_symm_essSmallCat_eq C).symm) ≫
      HomotopyCategory.homMk (simplicialNerveEdge fHom) ≫
      eqToHom (congrArg HomotopyCategory.mk ((simplicialNerveVertexEquiv_symm_essSmallCat_eq D).trans hθI.symm))
  have hPreBij : ∀ z : (accKappa κ) _⦋0⦌,
      Function.Bijective fun g : G.obj (HomotopyCategory.mk iV) ⟶ G.obj (HomotopyCategory.mk z) ↦
        fHo ≫ g := by
    intro z
    let z' := (accKappaCompactFunctor κ).app (op ⦋0⦌) z
    let E : EssSmallCatObject.{u} := coherentNerveVertexEquiv essSmallCatSimplicial.{u} z'
    have hEIdem : IsIdempotentComplete E.1.1 := by
      change IsIdempotentComplete (coherentNerveVertexEquiv essSmallCatSimplicial.{u}
        ((accKappaCompactFunctor κ).app (op ⦋0⦌) z)).1.1
      rw [coherentNerveVertexEquiv_accKappaCompactFunctor]
      exact isIdempotentComplete_accKappaCompactObject κ _
    let : E.1.1.Quasicategory := E.1.2
    let : ((ihom D.1.1).obj E.1.1).Quasicategory := functorSimplicialSet_quasicategory D.1.1 E.1.1
    let : ((ihom C.1.1).obj E.1.1).Quasicategory := functorSimplicialSet_quasicategory C.1.1 E.1.1
    have hBijπ₀ : Function.Bijective
        (mapπ₀ (eHomWhiskerRight SSet.{u + 2} fHom (ForgetEnrichment.of SSet.{u + 2} E))) := by
      rw [eHomWhiskerRight_essSmallCat_eq f₀ E]
      have hFun : mapπ₀ ((catInfinity.homIsoULiftEquivalenceCore D.1 E.1).hom ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((pre f₀).app E.1.1)) ≫
          (catInfinity.homIsoULiftEquivalenceCore C.1 E.1).inv) =
          mapπ₀ (catInfinity.homIsoULiftEquivalenceCore C.1 E.1).inv ∘
            mapπ₀ ((SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((pre f₀).app E.1.1))) ∘
            mapπ₀ (catInfinity.homIsoULiftEquivalenceCore D.1 E.1).hom := by
        funext x
        rw [Function.comp_apply, Function.comp_apply, mapπ₀_comp_apply, mapπ₀_comp_apply]
      rw [hFun]
      have hCatPre : categoricalEquivalences ((pre f₀).app E.1.1) :=
        (isCategoricalEquivalence_pre_idempotentCompletion f₀
          hfIC.isFullyFaithful hfIC.isIdempotentComplete hEIdem hfIC.retractDense).categoricalEquivalences
      have hCore := hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hCatPre
      exact (bijective_mapπ₀_of_iso (catInfinity.homIsoULiftEquivalenceCore C.1 E.1).symm).comp
        ((bijective_mapπ₀_ulift _ (bijective_mapπ₀_of_homotopyInverse hCore)).comp
          (bijective_mapπ₀_of_iso (catInfinity.homIsoULiftEquivalenceCore D.1 E.1)))
    let Φ := nerveHomotopyCategoryToComponents EssSmallCat.{u}
    let hΦFF : Φ.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful Φ
    have hCompπ₀ (g : (SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} D : EssSmallCat.{u}) :
        SimplicialComponents.ComponentCategory.{u + 2} EssSmallCat.{u}) ⟶
        SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} E)) :
        (simplicialHomClassFunctor EssSmallCat.{u}).map fHom ≫ g =
          (SimplicialComponents.homEquiv (ForgetEnrichment.of SSet.{u + 2} C : EssSmallCat.{u})
            (ForgetEnrichment.of SSet.{u + 2} E))
            (mapπ₀ (eHomWhiskerRight SSet.{u + 2} fHom (ForgetEnrichment.of SSet.{u + 2} E))
              ((SimplicialComponents.homEquiv (ForgetEnrichment.of SSet.{u + 2} D : EssSmallCat.{u})
                (ForgetEnrichment.of SSet.{u + 2} E)).symm g)) := by
      obtain ⟨v, rfl⟩ := SimplicialComponents.homMk_surjective _ _ g
      change SimplicialComponents.homMk _ ≫ SimplicialComponents.homMk v = _
      rw [SimplicialComponents.homMk_comp]
      rfl
    have hBijComp : Function.Bijective fun g :
        (SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} D : EssSmallCat.{u}) :
          SimplicialComponents.ComponentCategory.{u + 2} EssSmallCat.{u}) ⟶
          SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} E) ↦
        (simplicialHomClassFunctor EssSmallCat.{u}).map fHom ≫ g := by
      have hEq : (fun g ↦ (simplicialHomClassFunctor EssSmallCat.{u}).map fHom ≫ g) =
          (SimplicialComponents.homEquiv (ForgetEnrichment.of SSet.{u + 2} C : EssSmallCat.{u})
            (ForgetEnrichment.of SSet.{u + 2} E)) ∘
            mapπ₀ (eHomWhiskerRight SSet.{u + 2} fHom (ForgetEnrichment.of SSet.{u + 2} E)) ∘
            (SimplicialComponents.homEquiv (ForgetEnrichment.of SSet.{u + 2} D : EssSmallCat.{u})
              (ForgetEnrichment.of SSet.{u + 2} E)).symm := funext hCompπ₀
      exact hEq.symm ▸ (SimplicialComponents.homEquiv _ _).bijective.comp
        (hBijπ₀.comp (SimplicialComponents.homEquiv _ _).symm.bijective)
    have hVtx (X : EssSmallCatObject.{u}) :
        (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} X : EssSmallCat.{u}) : essSmallCat.{u} _⦋0⦌) =
          (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm X :=
      simplicialNerveVertexEquiv_symm_essSmallCat_eq X
    have hZeq : (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} E : EssSmallCat.{u}) : essSmallCat.{u} _⦋0⦌) = z' :=
      (hVtx E).trans (Equiv.symm_apply_apply _ z')
    have hBijRaw : Function.Bijective fun g :
        HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} D : EssSmallCat.{u})) ⟶
        HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} E : EssSmallCat.{u})) ↦
        HomotopyCategory.homMk (simplicialNerveEdge fHom) ≫ g := by
      have hEdgeComp (a : (ForgetEnrichment.of SSet.{u + 2} D : EssSmallCat.{u}) ⟶
          ForgetEnrichment.of SSet.{u + 2} E) :
          HomotopyCategory.homMk (simplicialNerveEdge fHom) ≫
            HomotopyCategory.homMk (simplicialNerveEdge a) =
          HomotopyCategory.homMk (simplicialNerveEdge (fHom ≫ a)) := by
        apply hΦFF.map_injective
        rw [Φ.map_comp, nerveHomotopyCategoryToComponents_map_edge,
          nerveHomotopyCategoryToComponents_map_edge, nerveHomotopyCategoryToComponents_map_edge,
          CategoryTheory.Functor.map_comp]
      constructor
      · intro g₁ g₂ hg
        obtain ⟨a₁, rfl⟩ := homMk_simplicialNerveEdge_surjective
          (ForgetEnrichment.of SSet.{u + 2} D : EssSmallCat.{u})
          (ForgetEnrichment.of SSet.{u + 2} E) g₁
        obtain ⟨a₂, rfl⟩ := homMk_simplicialNerveEdge_surjective
          (ForgetEnrichment.of SSet.{u + 2} D : EssSmallCat.{u})
          (ForgetEnrichment.of SSet.{u + 2} E) g₂
        dsimp only at hg
        rw [hEdgeComp a₁, hEdgeComp a₂, homMk_simplicialNerveEdge_eq_iff,
          CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hg
        exact (homMk_simplicialNerveEdge_eq_iff a₁ a₂).2 (hBijComp.1 hg)
      · intro χ
        obtain ⟨k, rfl⟩ := homMk_simplicialNerveEdge_surjective
          (ForgetEnrichment.of SSet.{u + 2} C : EssSmallCat.{u})
          (ForgetEnrichment.of SSet.{u + 2} E) χ
        obtain ⟨u, hu⟩ := hBijComp.2 ((simplicialHomClassFunctor EssSmallCat.{u}).map k)
        obtain ⟨a, rfl⟩ := simplicialHomClassFunctor_map_surjective
          (ForgetEnrichment.of SSet.{u + 2} D : EssSmallCat.{u})
          (ForgetEnrichment.of SSet.{u + 2} E) u
        refine ⟨HomotopyCategory.homMk (simplicialNerveEdge a), ?_⟩
        dsimp only
        rw [hEdgeComp a, homMk_simplicialNerveEdge_eq_iff, CategoryTheory.Functor.map_comp]
        exact hu
    refine ⟨fun g₁ g₂ hg ↦ ?_, fun χ ↦ ?_⟩
    · dsimp only [fHo] at hg
      simp only [Category.assoc] at hg
      have hg1 := (cancel_epi (eqToHom (congrArg HomotopyCategory.mk (hVtx C).symm))).1 hg
      have hg2 := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hZeq.symm)) hg1
      simp only [Category.assoc] at hg2
      have hg3 : eqToHom (congrArg HomotopyCategory.mk ((hVtx D).trans hθI.symm)) ≫
          g₁ ≫ eqToHom (congrArg HomotopyCategory.mk hZeq.symm) =
          eqToHom (congrArg HomotopyCategory.mk ((hVtx D).trans hθI.symm)) ≫
          g₂ ≫ eqToHom (congrArg HomotopyCategory.mk hZeq.symm) := hBijRaw.1 hg2
      have hg4 := (cancel_epi (eqToHom (congrArg HomotopyCategory.mk ((hVtx D).trans hθI.symm)))).1 hg3
      exact (cancel_mono (eqToHom (congrArg HomotopyCategory.mk hZeq.symm))).1 hg4
    · obtain ⟨u, hu⟩ := hBijRaw.2
        (eqToHom (congrArg HomotopyCategory.mk (hVtx C)) ≫ χ ≫
          eqToHom (congrArg HomotopyCategory.mk hZeq.symm))
      refine ⟨eqToHom (congrArg HomotopyCategory.mk ((hVtx D).trans hθI.symm).symm) ≫ u ≫
          eqToHom (congrArg HomotopyCategory.mk hZeq), ?_⟩
      dsimp only [fHo]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      calc eqToHom (congrArg HomotopyCategory.mk (hVtx C).symm) ≫
            HomotopyCategory.homMk (simplicialNerveEdge fHom) ≫
            u ≫ eqToHom (congrArg HomotopyCategory.mk hZeq)
          = eqToHom (congrArg HomotopyCategory.mk (hVtx C).symm) ≫
            (HomotopyCategory.homMk (simplicialNerveEdge fHom) ≫ u) ≫
            eqToHom (congrArg HomotopyCategory.mk hZeq) := by simp only [Category.assoc]
        _ = eqToHom (congrArg HomotopyCategory.mk (hVtx C).symm) ≫
            (eqToHom (congrArg HomotopyCategory.mk (hVtx C)) ≫ χ ≫
              eqToHom (congrArg HomotopyCategory.mk hZeq.symm)) ≫
            eqToHom (congrArg HomotopyCategory.mk hZeq) :=
            congrArg (fun m ↦ eqToHom (congrArg HomotopyCategory.mk (hVtx C).symm) ≫ m ≫
              eqToHom (congrArg HomotopyCategory.mk hZeq)) hu
        _ = χ := by
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
              Category.id_comp, Category.comp_id]
  obtain ⟨adj⟩ := (isQuasicategoryLeftAdjoint_indKappaEssSmallFunctor κ hκ).nonempty_adjunction
  have hθFF := (isFullyFaithful_accKappaCompactFunctor κ).ordinary.some
  let β : F.obj (HomotopyCategory.mk cV) ⟶ HomotopyCategory.mk iV :=
    (adj.homEquiv (HomotopyCategory.mk cV) (HomotopyCategory.mk iV)).symm fHo
  have hβ : adj.unit.app (HomotopyCategory.mk cV) ≫ G.map β = fHo :=
    (adj.homEquiv (HomotopyCategory.mk cV) (HomotopyCategory.mk iV)).apply_symm_apply fHo
  obtain ⟨gα, hgα⟩ := (hPreBij ((indKappaEssSmallFunctor κ hκ).app (op ⦋0⦌) cV)).2
    (adj.unit.app (HomotopyCategory.mk cV))
  let α : HomotopyCategory.mk iV ⟶ F.obj (HomotopyCategory.mk cV) := hθFF.preimage gα
  have hα : fHo ≫ G.map α = adj.unit.app (HomotopyCategory.mk cV) := by
    rw [hθFF.map_preimage]; exact hgα
  refine ⟨{
    hom := β
    inv := α
    hom_inv_id := (adj.homEquiv (HomotopyCategory.mk cV) (F.obj (HomotopyCategory.mk cV))).injective (by
      change adj.unit.app (HomotopyCategory.mk cV) ≫ G.map (β ≫ α) =
        adj.unit.app (HomotopyCategory.mk cV) ≫ G.map (𝟙 (F.obj (HomotopyCategory.mk cV)))
      rw [G.map_comp, ← Category.assoc, hβ, hα, G.map_id]
      exact (Category.comp_id _).symm)
    inv_hom_id := hθFF.map_injective ((hPreBij iV).1 (by
      change fHo ≫ G.map (α ≫ β) = fHo ≫ G.map (𝟙 (HomotopyCategory.mk iV))
      rw [G.map_comp, ← Category.assoc, hα, hβ, G.map_id]
      exact (Category.comp_id _).symm)) }⟩

/-! ### Section 7: HTT Proposition 5.4.2.17 on the literal `catInfinity.{u}` model -/

/-- The functor `Ind_κ : ulift(catInfinity.{u}) ⟶ Acc_κ` on the literal `u`-small `Cat_∞` of
HTT Definition 3.0.0.1 (**HTT Proposition 5.4.2.17**). -/
def indKappaFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶ accKappa κ :=
  uliftCatInfinityToEssSmall.{u} ≫ indKappaEssSmallFunctor κ hκ

/-- Factorization of `indKappaFunctor` through `uliftCatInfinityToEssSmall`. -/
theorem indKappaFunctor_eq (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    indKappaFunctor.{u} κ hκ = uliftCatInfinityToEssSmall.{u} ≫ indKappaEssSmallFunctor κ hκ := by
  rfl

/-- Right adjoint `Acc_κ ⟶ ulift(catInfinity.{u})` obtained by composing `θ : Acc_κ ⟶ essSmallCat`
with `essSmallToUliftCatInfinity`. -/
def accKappaCompactToUliftCatInfinity (κ : Cardinal.{u}) :
    accKappa κ ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} :=
  accKappaCompactFunctor κ ≫ essSmallToUliftCatInfinity.{u}

/-- Factorization of `accKappaCompactToUliftCatInfinity` through `accKappaCompactFunctor`. -/
theorem accKappaCompactToUliftCatInfinity_eq (κ : Cardinal.{u}) :
    accKappaCompactToUliftCatInfinity.{u} κ =
      accKappaCompactFunctor κ ≫ essSmallToUliftCatInfinity.{u} := by
  rfl

/-- Full faithfulness of the right adjoint `Acc_κ ⟶ ulift(catInfinity.{u})`. -/
theorem isFullyFaithful_accKappaCompactToUliftCatInfinity (κ : Cardinal.{u}) :
    SimplicialMap.IsFullyFaithful (accKappaCompactToUliftCatInfinity κ) :=
  isFullyFaithful_comp (isFullyFaithful_accKappaCompactFunctor κ)
    (isFullyFaithful_of_categoricalEquivalences categoricalEquivalences_essSmallToUliftCatInfinity.{u})

/-- `indKappaFunctor κ hκ : ulift(catInfinity.{u}) ⟶ Acc_κ` is left adjoint to
`accKappaCompactToUliftCatInfinity κ`. -/
theorem isQuasicategoryLeftAdjoint_indKappaFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    IsQuasicategoryLeftAdjoint (indKappaFunctor κ hκ) (accKappaCompactToUliftCatInfinity κ) := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  let : (accKappa κ).Quasicategory := accKappa_quasicategory κ
  refine (isQuasicategoryLeftAdjoint_indKappaEssSmallFunctor κ hκ).of_categoricalEquivalences
    (a := uliftCatInfinityToEssSmall.{u}) (b := 𝟙 (accKappa κ))
    categoricalEquivalences_uliftCatInfinityToEssSmall.{u}
    (categoricalEquivalences.id_mem _) ?_ ?_
  · dsimp only [indKappaFunctor]
    rw [Category.comp_id]
    exact AreHomotopic.refl _
  · dsimp only [accKappaCompactToUliftCatInfinity]
    rw [Category.id_comp, Category.assoc]
    simpa only [Category.comp_id] using
      areHomotopic_inv_comp_uliftCatInfinityToEssSmall.{u}.comp_left (accKappaCompactFunctor κ)

/-- **HTT Proposition 5.4.2.17** (literal `catInfinity.{u}` model):
`indKappaFunctor κ hκ : (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶ accKappa κ`
exhibits `Acc_κ` as a localization of `Cat_∞`. -/
theorem isLocalizationFunctor_indKappaFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    IsLocalizationFunctor (indKappaFunctor κ hκ) :=
  ⟨accKappaCompactToUliftCatInfinity κ,
    isQuasicategoryLeftAdjoint_indKappaFunctor κ hκ,
    isFullyFaithful_accKappaCompactToUliftCatInfinity κ⟩

/-- On every `u`-small quasicategory `C₀ : SmallQuasicategory.{u}`, `indKappaFunctor κ hκ` sends
`ULift.up (catInfinity.vertexEquiv.symm C₀)` to an object isomorphic in `h(Acc_κ)` to
`Ind_κ(C₀)`. -/
theorem indKappaFunctor_obj_iso_indObjects {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (C₀ : SmallQuasicategory.{u}) :
    letI : C₀.1.Quasicategory := C₀.2
    Nonempty
      (HomotopyCategory.mk ((indKappaFunctor κ hκ).app (op ⦋0⦌)
          (ULift.up (catInfinity.vertexEquiv.symm C₀))) ≅
        HomotopyCategory.mk ((coherentNerveVertexEquiv (accKappaSimplicial κ)).symm
          (indObjectsAccKappa C₀.1 hκ))) := by
  let : C₀.1.Quasicategory := C₀.2
  have hVtx : uliftCatInfinityToEssSmall.{u}.app (op ⦋0⦌)
      (ULift.up (catInfinity.vertexEquiv.symm C₀)) =
      (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm
        (uliftCatInfinityObject (coherentYonedaLiftObject C₀)) := by
    apply (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).injective
    rw [Equiv.apply_symm_apply]
    dsimp only [uliftCatInfinityToEssSmall]
    change coherentNerveVertexEquiv essSmallCatSimplicial.{u}
      ((simplicialNerveFunctor.map uliftCatInfinityToEssSmallSimplicial.{u}).app (op ⦋0⦌)
        ((coherentYonedaLiftNerveIso catInfinitySimplicial.{u}).hom.app (op ⦋0⦌)
          (ULift.up (catInfinity.vertexEquiv.symm C₀)))) = _
    rw [coherentNerveVertexEquiv_naturality]
    change uliftCatInfinityObject
      (coherentNerveVertexEquiv (coherentYonedaLift catInfinitySimplicial.{u})
        ((coherentYonedaLiftNerveIso catInfinitySimplicial.{u}).hom.app (op ⦋0⦌)
          (ULift.up (catInfinity.vertexEquiv.symm C₀)))) = _
    rw [coherentYonedaLiftNerveIso_vertex]
    change uliftCatInfinityObject (coherentYonedaLiftObject
      (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm C₀))) = _
    rw [Equiv.apply_symm_apply]
  have hApp : (indKappaFunctor κ hκ).app (op ⦋0⦌) (ULift.up (catInfinity.vertexEquiv.symm C₀)) =
      (indKappaEssSmallFunctor κ hκ).app (op ⦋0⦌)
        ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm
          (uliftCatInfinityObject (coherentYonedaLiftObject C₀))) := by
    dsimp only [indKappaFunctor]
    change (indKappaEssSmallFunctor κ hκ).app (op ⦋0⦌)
      (uliftCatInfinityToEssSmall.{u}.app (op ⦋0⦌)
        (ULift.up (catInfinity.vertexEquiv.symm C₀))) = _
    rw [hVtx]
  rw [hApp]
  exact indKappaEssSmallFunctor_obj_iso_indObjects hκ
    (uliftCatInfinityObject (coherentYonedaLiftObject C₀)) (𝟙 _) (categoricalEquivalences.id_mem _)

end

end HigherToposTheory.AccessibleLocalization
