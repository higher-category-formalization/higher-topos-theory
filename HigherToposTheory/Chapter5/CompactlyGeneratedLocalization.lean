module

public import HigherToposTheory.Chapter5.AccessibleCoproducts
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.IdempotentCompletionKappaColimits

import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter4.NerveFunctorInvariance
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CoherentNervePrecomposition
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.IndIdempotentCompletion
import HigherToposTheory.Chapter5.KappaClosedIdempotentComplete
import HigherToposTheory.Chapter5.LeftAdjointSpaces
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.LiteralAccessibility

/-!
# Compactly generated `∞`-categories as a localization of `Cat_∞^{Rex(κ)}` (HTT Proposition 5.5.7.10)

Formalizes [HTT Proposition 5.5.7.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=522)
(April 9, 2017, printed p. 504; Hub `#4063`):

1. **Enriched models `Cat_∞^{Rex(κ)}` and `Pr^L_κ`**:
   - `CatRexObject κ`: essentially `u`-small `κ`-closed quasicategories in `largeCatInfinity.{u}`.
   - `catRexSimplicial κ` and `catRex κ`: locally Kan simplicial subcategory of
     `catInfinitySimplicial.{u + 1}` with morphisms preserving `κ`-small colimits, and its
     coherent nerve `Cat_∞^{Rex(κ)}`.
   - `catRexIdem κ`: full subcategory of `catRex κ` spanned by idempotent-complete objects.
   - `PrLKappaObject κ`, `prLKappaSimplicial κ`, `prLKappa κ`: locally Kan simplicial subcategory
     of `catInfinitySimplicial.{u + 1}` spanned by `κ`-compactly generated quasicategories and
     functors preserving all small colimits and `κ`-compact objects, and its coherent nerve
     `Pr^L_κ`.
2. **Compact-objects functor `θ : Pr^L_κ ⟶ Cat_∞^{Rex(κ)}`**:
   - `prLKappaCompactFunctorSimplicial κ hκ` and `prLKappaCompactFunctor κ hκ`: sends each
     `C ∈ Pr^L_κ` to `C^κ = kappaCompactObjectSubcategory C κ`.
   - `isFullyFaithful_prLKappaCompactFunctor`: `θ` is fully faithful (via
     `categoricalEquivalences_prLKappaRestrict`).
   - `prLKappaCompactToIdem` and `categoricalEquivalences_prLKappaCompactToIdem`: `θ` factors as
     a categorical equivalence `Pr^L_κ ⟶ catRexIdem κ`.
3. **Reflective localization and `Ind_κ : Cat_∞^{Rex(κ)} ⟶ Pr^L_κ` (HTT Proposition 5.5.7.10)**:
   - `isReflectiveSubcategory_catRexIdem`: every `C ∈ Cat_∞^{Rex(κ)}` receives a
     `catRexIdem`-localization morphism `C ⟶ Ind_κ(C₀)^κ` via
     `IsIdempotentCompletion.isKappaClosed_and_preserves`,
     `categoricalEquivalences_preRex_of_isIdempotentCompletion`,
     `isIso_homotopyHomPrecompose_iff_eHomWhiskerRight`, and HTT Proposition 5.2.7.8
     (`isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism`).
   - `indKappaRexFunctor κ hκ : catRex κ ⟶ prLKappa κ`: defined as the reflective localization
     followed by a homotopy inverse to `prLKappaCompactToIdem`.
   - `isQuasicategoryLeftAdjoint_indKappaRexFunctor` and
     `isLocalizationFunctor_indKappaRexFunctor`: `Ind_κ ⊣ θ` exhibits `Ind_κ` as a localization
     functor from `Cat_∞^{Rex(κ)}` onto `Pr^L_κ` (part 1 of HTT Proposition 5.5.7.10).
   - `indKappaRexFunctor_obj_iso_indObjects`: on each vertex `C` with small model `C₀`,
     `Ind_κ(C)` is equivalent in `Pr^L_κ` to `Ind_κ(C₀)`.
   - `categoricalEquivalences_prLKappaCompactFunctor_of_aleph0_lt` and
     `categoricalEquivalences_indKappaRexFunctor_of_aleph0_lt`: for `κ > ω`, every `κ`-closed
     quasicategory is idempotent complete (HTT Remark 5.5.7.9), so both `θ` and `Ind_κ` are
     categorical equivalences (part 2 of HTT Proposition 5.5.7.10).
4. **Bridges to `HigherToposTheory` (`IsIndKappaAccessible`, `IsKappaCompactlyGeneratedQuasicategory`,
   `largePrLKappa`, `catRexKappa`)**:
   - `isIndKappaAccessible_iff_root`, `isIndKappaAccessible_iff_isKappaAccessibleQuasicategory`,
     and `isKappaCompactlyGenerated_iff_isKappaCompactlyGeneratedQuasicategory`: explicit `iff`
     bridges between the local predicates and `HigherToposTheory.IsIndKappaAccessible` /
     `HigherToposTheory.IsKappaCompactlyGeneratedQuasicategory`.
   - `prLKappaSimplicialIsoRoot` and `prLKappaIsoLargePrLKappa`: isomorphism of simplicial
     categories and simplicial sets `prLKappa κ ≅ (HigherToposTheory.largePrLKappa.{u} κ : SSet.{u + 2})`
     compatible with inclusions into `largeCatInfinity.{u}`.
   - `isCatRexObject_iff_mem_largeCatRexKappa`, `catRexToLargeCatRexKappa`, and
     `categoricalEquivalences_uliftCatRexKappaToCatRex`: vertex/edge characterizations and
     comparison functors linking `catRex κ` both to the essentially `u`-small objects of
     `HigherToposTheory.catRexKappa.{u, u + 1} κ` and (by categorical equivalence) to the universe
     lift of `HigherToposTheory.catRexKappa.{u, u} κ`.
   - `indKappaCatRexKappaFunctor`, `isLocalizationFunctor_indKappaCatRexKappaFunctor`, and
     `categoricalEquivalences_indKappaCatRexKappaFunctor_of_aleph0_lt`: HTT Proposition 5.5.7.10
     transported directly to `(SSet.uliftFunctor.{u + 2, u + 1}).obj (HigherToposTheory.catRexKappa.{u, u} κ : SSet.{u + 1}) ⟶ (HigherToposTheory.largePrLKappa.{u} κ : SSet.{u + 2})`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory MonoidalClosed
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen Cardinal

universe u

namespace HigherToposTheory.CompactlyGeneratedLocalization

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

/-! ### Section 2: `Cat_∞^{Rex(κ)}` and its idempotent-complete subcategory -/

/-- Objects of `Cat_∞^{Rex(κ)}`: essentially `u`-small `κ`-closed quasicategories in `Cat̂_∞`
(HTT Notation 5.5.7.7 / Proposition 5.5.7.10). -/
abbrev CatRexObject (κ : Cardinal.{u}) : Type (u + 2) :=
  { C : SmallQuasicategory.{u + 1} //
    IsEssentiallySmallQuasicategory.{u} C.1 ∧ IsKappaClosed C.1 κ }

/-- The Hom Kan complex of `Cat_∞^{Rex(κ)}`: the full subcomplex of `(C ⟶[SSet.{u + 2}] D)`
spanned by functors preserving `κ`-small colimits. -/
@[expose]
def catRexHom (κ : Cardinal.{u}) (C D : CatRexObject.{u} κ) :
    (C.1 ⟶[SSet.{u + 2}] D.1).Subcomplex :=
  fullSubcategory (C.1 ⟶[SSet.{u + 2}] D.1) fun v ↦
    PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
      (catInfinity.homVertexEquiv C.1 D.1 (HomotopyCategory.objEquiv v))

@[simp]
theorem mem_catRexHom_zero (κ : Cardinal.{u}) (C D : CatRexObject.{u} κ)
    (v : (C.1 ⟶[SSet.{u + 2}] D.1) _⦋0⦌) :
    v ∈ (catRexHom κ C D).obj (op ⦋0⦌) ↔
      PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
        (catInfinity.homVertexEquiv C.1 D.1 v) :=
  mem_fullSubcategory_obj_zero _ v

/-- Identification of `(catRexHom κ C D)` with the lifted equivalence core of `Fun^{Rex(κ)}(C, D)`. -/
def catRexHomIso (κ : Cardinal.{u}) (C D : CatRexObject.{u} κ) :
    (catRexHom κ C D : SSet.{u + 2}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (rexFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1}) : SSet.{u + 1}) :=
  letI : C.1.1.Quasicategory := C.1.2
  letI : D.1.1.Quasicategory := D.1.2
  letI : ((ihom C.1.1).obj D.1.1).Quasicategory := functorSimplicialSet_quasicategory C.1.1 D.1.1
  fullSubcategoryCoreIsoOfAmbient
    (fun v ↦ PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
      (catInfinity.homVertexEquiv C.1 D.1 (HomotopyCategory.objEquiv v)))
    (fun v ↦ PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
      ((functionSpaceVertexEquiv C.1.1 D.1.1).symm (HomotopyCategory.objEquiv v)))
    (catInfinity.homIsoULiftEquivalenceCore C.1 D.1)
    (fun x ↦ by
      have hx : ((catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom.app (op ⦋0⦌) x).down.val =
          functionSpaceVertexEquiv C.1.1 D.1.1 (catInfinity.homVertexEquiv C.1 D.1 x) :=
        homIsoULiftEquivalenceCore_app_zero x
      change PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
          (catInfinity.homVertexEquiv C.1 D.1 x) ↔
        PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
          ((functionSpaceVertexEquiv C.1.1 D.1.1).symm
            ((catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom.app (op ⦋0⦌) x).down.val)
      rw [hx, Equiv.symm_apply_apply])

@[reassoc]
theorem catRexHomIso_hom_comp (κ : Cardinal.{u}) (C D : CatRexObject.{u} κ) :
    (catRexHomIso κ C D).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCoreMap (rexFunctorCategory κ C.1.1 D.1.1).ι) =
      (catRexHom κ C D).ι ≫ (catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom := by
  ext d x
  rfl

theorem kanComplex_catRexHom (κ : Cardinal.{u}) (C D : CatRexObject.{u} κ) :
    (catRexHom κ C D : SSet.{u + 2}).KanComplex := by
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let : ((ihom C.1.1).obj D.1.1).Quasicategory := functorSimplicialSet_quasicategory C.1.1 D.1.1
  let : (rexFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (equivalenceCore (rexFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1}) : SSet.{u + 1}).KanComplex :=
    kanComplex_equivalenceCore _
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore (rexFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1}) : SSet.{u + 1})).KanComplex :=
    (kanComplex_ulift_iff _).2 inferInstance
  exact kanComplex_of_iso (catRexHomIso κ C D)

private theorem range_eId_le_catRexHom (κ : Cardinal.{u}) (C : CatRexObject.{u} κ) :
    Subcomplex.range (eId SSet.{u + 2} C.1) ≤ catRexHom κ C C := by
  apply range_le_fullSubcategory_of_vertices
  intro _
  have hv : (eId SSet.{u + 2} C.1).app (op ⦋0⦌) PUnit.unit =
      (catInfinity.homVertexEquiv C.1 C.1).symm (𝟙 C.1.1) := by
    rw [← catInfinity.homPointEquiv_id C.1]
    rfl
  change PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
    (catInfinity.homVertexEquiv C.1 C.1 ((eId SSet.{u + 2} C.1).app (op ⦋0⦌) PUnit.unit))
  rw [hv, Equiv.apply_symm_apply]
  exact PreservesColimitsIndexedBy.id _ _

private theorem range_eComp_le_catRexHom (κ : Cardinal.{u}) (C D E : CatRexObject.{u} κ) :
    Subcomplex.range (((catRexHom κ C D).ι ⊗ₘ (catRexHom κ D E).ι) ≫
      eComp SSet.{u + 2} C.1 D.1 E.1) ≤ catRexHom κ C E := by
  apply range_le_fullSubcategory_of_vertices
  rintro ⟨v, w⟩
  have hvw : (eComp SSet.{u + 2} C.1 D.1 E.1).app (op ⦋0⦌) (v.val, w.val) =
      (catInfinity.homVertexEquiv C.1 E.1).symm
        (catInfinity.homVertexEquiv C.1 D.1 v.val ≫ catInfinity.homVertexEquiv D.1 E.1 w.val) := by
    conv_lhs =>
      rw [← Equiv.symm_apply_apply (catInfinity.homVertexEquiv C.1 D.1) v.val,
        ← Equiv.symm_apply_apply (catInfinity.homVertexEquiv D.1 E.1) w.val]
    exact catInfinity.homVertexEquiv_symm_comp _ _
  change PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
    (catInfinity.homVertexEquiv C.1 E.1 ((eComp SSet.{u + 2} C.1 D.1 E.1).app (op ⦋0⦌) (v.val, w.val)))
  rw [hvw, Equiv.apply_symm_apply]
  exact preservesColimitsIndexedBy_comp
    ((mem_catRexHom_zero κ C D v.val).1 v.property)
    ((mem_catRexHom_zero κ D E w.val).1 w.property)

/-- The `SSet.{u + 2}`-enrichment on `CatRexObject.{u} κ`. -/
@[instance_reducible]
def catRexEnrichedCategory (κ : Cardinal.{u}) :
    EnrichedCategory SSet.{u + 2} (CatRexObject.{u} κ) where
  Hom C D := (catRexHom κ C D : SSet.{u + 2})
  id C := Subcomplex.lift (eId SSet.{u + 2} C.1) (range_eId_le_catRexHom κ C)
  comp C D E := Subcomplex.lift
    (((catRexHom κ C D).ι ⊗ₘ (catRexHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1)
    (range_eComp_le_catRexHom κ C D E)
  id_comp C D := (cancel_mono (catRexHom κ C D).ι).1 (by
    simp only [Category.assoc, Subcomplex.lift_ι]
    have hW : (Subcomplex.lift (eId SSet.{u + 2} C.1) (range_eId_le_catRexHom κ C) ▷
          (catRexHom κ C D : SSet.{u + 2})) ≫
        ((catRexHom κ C C).ι ⊗ₘ (catRexHom κ C D).ι) =
        eId SSet.{u + 2} C.1 ⊗ₘ (catRexHom κ C D).ι := by
      rw [MonoidalCategory.tensorHom_def, ← Category.assoc,
        ← MonoidalCategory.comp_whiskerRight, Subcomplex.lift_ι, MonoidalCategory.tensorHom_def]
    rw [← Category.assoc _ ((catRexHom κ C C).ι ⊗ₘ _), hW]
    have h1 := e_id_comp SSet.{u + 2} C.1 D.1
    calc (λ_ (catRexHom κ C D : SSet.{u + 2})).inv ≫
          (eId SSet.{u + 2} C.1 ⊗ₘ (catRexHom κ C D).ι) ≫ eComp SSet.{u + 2} C.1 C.1 D.1
        = (catRexHom κ C D).ι ≫ (λ_ (C.1 ⟶[SSet.{u + 2}] D.1)).inv ≫
            (eId SSet.{u + 2} C.1 ▷ (C.1 ⟶[SSet.{u + 2}] D.1)) ≫ eComp SSet.{u + 2} C.1 C.1 D.1 := by
          rw [MonoidalCategory.tensorHom_def', ← Category.assoc, ← Category.assoc,
            ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc, Category.assoc]
      _ = (catRexHom κ C D).ι := by rw [h1, Category.comp_id]
      _ = 𝟙 _ ≫ (catRexHom κ C D).ι := (Category.id_comp _).symm)
  comp_id C D := (cancel_mono (catRexHom κ C D).ι).1 (by
    simp only [Category.assoc, Subcomplex.lift_ι]
    have hW : ((catRexHom κ C D : SSet.{u + 2}) ◁
          Subcomplex.lift (eId SSet.{u + 2} D.1) (range_eId_le_catRexHom κ D)) ≫
        ((catRexHom κ C D).ι ⊗ₘ (catRexHom κ D D).ι) =
        (catRexHom κ C D).ι ⊗ₘ eId SSet.{u + 2} D.1 := by
      rw [MonoidalCategory.tensorHom_def', ← Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, Subcomplex.lift_ι, MonoidalCategory.tensorHom_def']
    rw [← Category.assoc _ ((catRexHom κ C D).ι ⊗ₘ _), hW]
    have h1 := e_comp_id SSet.{u + 2} C.1 D.1
    calc (ρ_ (catRexHom κ C D : SSet.{u + 2})).inv ≫
          ((catRexHom κ C D).ι ⊗ₘ eId SSet.{u + 2} D.1) ≫ eComp SSet.{u + 2} C.1 D.1 D.1
        = (catRexHom κ C D).ι ≫ (ρ_ (C.1 ⟶[SSet.{u + 2}] D.1)).inv ≫
            ((C.1 ⟶[SSet.{u + 2}] D.1) ◁ eId SSet.{u + 2} D.1) ≫ eComp SSet.{u + 2} C.1 D.1 D.1 := by
          rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← Category.assoc,
            ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc, Category.assoc]
      _ = (catRexHom κ C D).ι := by rw [h1, Category.comp_id]
      _ = 𝟙 _ ≫ (catRexHom κ C D).ι := (Category.id_comp _).symm)
  assoc B C D E := (cancel_mono (catRexHom κ B E).ι).1 (by
    simp only [Category.assoc, Subcomplex.lift_ι]
    have h1 := e_assoc SSet.{u + 2} B.1 C.1 D.1 E.1
    have hL : ((catRexHom κ B C).ι ⊗ₘ (catRexHom κ C D).ι ⊗ₘ (catRexHom κ D E).ι) ≫
        ((B.1 ⟶[SSet.{u + 2}] C.1) ◁ eComp SSet.{u + 2} C.1 D.1 E.1) =
        ((catRexHom κ B C).ι ⊗ₘ
          ((catRexHom κ C D).ι ⊗ₘ (catRexHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1) := by
      rw [← Category.comp_id (catRexHom κ B C).ι, ← MonoidalCategory.tensorHom_comp_tensorHom]
      simp [MonoidalCategory.tensorHom_def]
    have hR : (((catRexHom κ B C).ι ⊗ₘ (catRexHom κ C D).ι) ⊗ₘ (catRexHom κ D E).ι) ≫
        (eComp SSet.{u + 2} B.1 C.1 D.1 ▷ (D.1 ⟶[SSet.{u + 2}] E.1)) =
        ((((catRexHom κ B C).ι ⊗ₘ (catRexHom κ C D).ι) ≫ eComp SSet.{u + 2} B.1 C.1 D.1) ⊗ₘ
          (catRexHom κ D E).ι) := by
      rw [← Category.comp_id (catRexHom κ D E).ι, ← MonoidalCategory.tensorHom_comp_tensorHom]
      simp [MonoidalCategory.tensorHom_def']
    have hWL : ((catRexHom κ B C : SSet.{u + 2}) ◁
          Subcomplex.lift (((catRexHom κ C D).ι ⊗ₘ (catRexHom κ D E).ι) ≫
            eComp SSet.{u + 2} C.1 D.1 E.1) (range_eComp_le_catRexHom κ C D E)) ≫
          ((catRexHom κ B C).ι ⊗ₘ (catRexHom κ C E).ι) =
        (catRexHom κ B C).ι ⊗ₘ
          (((catRexHom κ C D).ι ⊗ₘ (catRexHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Subcomplex.lift_ι]
    have hWR : (Subcomplex.lift (((catRexHom κ B C).ι ⊗ₘ (catRexHom κ C D).ι) ≫
            eComp SSet.{u + 2} B.1 C.1 D.1) (range_eComp_le_catRexHom κ B C D) ▷
          (catRexHom κ D E : SSet.{u + 2})) ≫
          ((catRexHom κ B D).ι ⊗ₘ (catRexHom κ D E).ι) =
        (((catRexHom κ B C).ι ⊗ₘ (catRexHom κ C D).ι) ≫ eComp SSet.{u + 2} B.1 C.1 D.1) ⊗ₘ
          (catRexHom κ D E).ι := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Subcomplex.lift_ι]
    rw [← Category.assoc _ ((catRexHom κ B C).ι ⊗ₘ _), hWL, ← hL,
      ← Category.assoc _ ((catRexHom κ B D).ι ⊗ₘ _), hWR, ← hR,
      ← Category.assoc (α_ _ _ _).inv, ← Category.assoc (α_ _ _ _).inv,
      ← MonoidalCategory.associator_inv_naturality, Category.assoc, Category.assoc, h1,
      ← Category.assoc])

/-- The locally Kan simplicial category `Cat_∞^{Rex(κ), Δ}`. -/
@[expose]
def catRexSimplicial (κ : Cardinal.{u}) : SmallSimplicialCategory.{u + 2} :=
  letI := catRexEnrichedCategory κ
  EnrichedCat.of SSet.{u + 2} (CatRexObject.{u} κ)

/-- The underlying ordinary simplicial category `ForgetEnrichment SSet.{u + 2} (CatRexObject κ)`. -/
abbrev CatRexCat (κ : Cardinal.{u}) : Type (u + 2) :=
  letI := catRexEnrichedCategory κ
  ForgetEnrichment SSet.{u + 2} (CatRexObject.{u} κ)

/-- The `∞`-category `Cat_∞^{Rex(κ)}` of essentially `u`-small `κ`-closed `∞`-categories and
`κ`-small-colimit-preserving functors. -/
abbrev catRex (κ : Cardinal.{u}) : SSet.{u + 2} :=
  simplicialNerveFunctor.obj (catRexSimplicial κ)

theorem catRex_quasicategory (κ : Cardinal.{u}) : (catRex κ).Quasicategory := by
  let := catRexEnrichedCategory κ
  exact @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} (CatRexObject.{u} κ)) _ _
    (fun C D ↦ kanComplex_catRexHom κ C D)

/-- An isomorphism in `h(Cat_∞^{Rex(κ)})` induces a categorical equivalence between the
underlying quasicategories. -/
theorem exists_categoricalEquivalences_of_catRex_iso {κ : Cardinal.{u}}
    {x y : (catRex κ) _⦋0⦌}
    (iso : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    ∃ f : (coherentNerveVertexEquiv (catRexSimplicial κ) x).1.1 ⟶
      (coherentNerveVertexEquiv (catRexSimplicial κ) y).1.1, categoricalEquivalences f := by
  let := catRexEnrichedCategory κ
  let C : CatRexObject.{u} κ := coherentNerveVertexEquiv (catRexSimplicial κ) x
  let D : CatRexObject.{u} κ := coherentNerveVertexEquiv (catRexSimplicial κ) y
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let : ((ihom C.1.1).obj C.1.1).Quasicategory := functorSimplicialSet_quasicategory C.1.1 C.1.1
  let : ((ihom D.1.1).obj D.1.1).Quasicategory := functorSimplicialSet_quasicategory D.1.1 D.1.1
  have hVtx (z : (catRex κ) _⦋0⦌) :
      (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2}
        (coherentNerveVertexEquiv (catRexSimplicial κ) z : CatRexObject.{u} κ) : CatRexCat κ) :
          (catRex κ) _⦋0⦌) = z := by
    apply (coherentNerveVertexEquiv (catRexSimplicial κ)).injective
    rw [coherentNerveVertexEquiv_eval]
    exact Equiv.apply_symm_apply (simplicialNerveVertexEquiv (CatRexCat κ)) _
  let iso' : HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} C : CatRexCat κ)) ≅
      HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} D : CatRexCat κ)) :=
    eqToIso (congrArg HomotopyCategory.mk (hVtx x)) ≪≫ iso ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hVtx y).symm)
  obtain ⟨fHom, hfHom⟩ := homMk_simplicialNerveEdge_surjective
    (ForgetEnrichment.of SSet.{u + 2} C : CatRexCat κ)
    (ForgetEnrichment.of SSet.{u + 2} D) iso'.hom
  obtain ⟨gHom, hgHom⟩ := homMk_simplicialNerveEdge_surjective
    (ForgetEnrichment.of SSet.{u + 2} D : CatRexCat κ)
    (ForgetEnrichment.of SSet.{u + 2} C) iso'.inv
  dsimp only at hfHom hgHom
  let toFun {A B : CatRexObject.{u} κ}
      (u : (ForgetEnrichment.of SSet.{u + 2} A : CatRexCat κ) ⟶
        ForgetEnrichment.of SSet.{u + 2} B) : A.1.1 ⟶ B.1.1 :=
    catInfinity.homVertexEquiv A.1 B.1
      (SSet.unitHomEquiv (A.1 ⟶[SSet.{u + 2}] B.1)
        (eHomEquiv SSet.{u + 2} u ≫ (catRexHom κ A B).ι))
  have hToFunComp {A B E : CatRexObject.{u} κ}
      (u : (ForgetEnrichment.of SSet.{u + 2} A : CatRexCat κ) ⟶
        ForgetEnrichment.of SSet.{u + 2} B)
      (v : (ForgetEnrichment.of SSet.{u + 2} B : CatRexCat κ) ⟶
        ForgetEnrichment.of SSet.{u + 2} E) :
      toFun (u ≫ v) = toFun u ≫ toFun v := by
    apply (catInfinity.homVertexEquiv A.1 E.1).symm.injective
    dsimp only [toFun]
    rw [Equiv.symm_apply_apply, ← catInfinity.homVertexEquiv_symm_comp,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, eHomEquiv_comp, Category.assoc, Category.assoc]
    have hCompι : eComp SSet.{u + 2} (ForgetEnrichment.of SSet.{u + 2} A : CatRexCat κ)
        (ForgetEnrichment.of SSet.{u + 2} B) (ForgetEnrichment.of SSet.{u + 2} E) ≫
        (catRexHom κ A E).ι =
        ((catRexHom κ A B).ι ⊗ₘ (catRexHom κ B E).ι) ≫ eComp SSet.{u + 2} A.1 B.1 E.1 :=
      Subcomplex.lift_ι _ (range_eComp_le_catRexHom κ A B E)
    rw [hCompι, ← Category.assoc (_ ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom]
    rfl
  have hToFunId (A : CatRexObject.{u} κ) :
      toFun (𝟙 (ForgetEnrichment.of SSet.{u + 2} A : CatRexCat κ)) = 𝟙 A.1.1 := by
    apply (catInfinity.homVertexEquiv A.1 A.1).symm.injective
    dsimp only [toFun]
    rw [Equiv.symm_apply_apply, eHomEquiv_id]
    have hIdι : eId SSet.{u + 2} (ForgetEnrichment.of SSet.{u + 2} A : CatRexCat κ) ≫
        (catRexHom κ A A).ι = eId SSet.{u + 2} A.1 :=
      Subcomplex.lift_ι _ (range_eId_le_catRexHom κ A)
    rw [hIdι, ← catInfinity.homPointEquiv_id A.1]
    rfl
  have hClassEq {A : CatRexObject.{u} κ}
      {u v : (ForgetEnrichment.of SSet.{u + 2} A : CatRexCat κ) ⟶
        ForgetEnrichment.of SSet.{u + 2} A}
      (h : (simplicialHomClassFunctor (CatRexCat κ)).map u =
        (simplicialHomClassFunctor (CatRexCat κ)).map v) :
      functionSpaceIsoClass (toFun u) = functionSpaceIsoClass (toFun v) := by
    let : A.1.1.Quasicategory := A.1.2
    let : ((ihom A.1.1).obj A.1.1).Quasicategory := functorSimplicialSet_quasicategory A.1.1 A.1.1
    let : (rexFunctorCategory κ A.1.1 A.1.1 : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have hπ : π₀.mk ((eHomEquiv SSet.{u + 2} u).app (op ⦋0⦌) PUnit.unit) =
        π₀.mk ((eHomEquiv SSet.{u + 2} v).app (op ⦋0⦌) PUnit.unit) :=
      (SimplicialComponents.homEquiv _ _).injective h
    have hMap : π₀.mk ((catRexHomIso κ A A).hom.app (op ⦋0⦌)
          ((eHomEquiv SSet.{u + 2} u).app (op ⦋0⦌) PUnit.unit)) =
        π₀.mk ((catRexHomIso κ A A).hom.app (op ⦋0⦌)
          ((eHomEquiv SSet.{u + 2} v).app (op ⦋0⦌) PUnit.unit)) :=
      congrArg (mapπ₀ (catRexHomIso κ A A).hom) hπ
    let proj : π₀ ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (rexFunctorCategory κ A.1.1 A.1.1 : SSet.{u + 1}) : SSet.{u + 1})) →
        ((hoFunctor ⋙ isomorphismClasses).obj ((ihom A.1.1).obj A.1.1)) :=
      π₀.lift (fun z ↦ (Quotient.mk _ (HomotopyCategory.mk z.down.val.val) :
          (hoFunctor ⋙ isomorphismClasses).obj ((ihom A.1.1).obj A.1.1))) fun a b e ↦ by
        apply Quotient.sound
        let eDown : (equivalenceCore (rexFunctorCategory κ A.1.1 A.1.1 : SSet.{u + 1}) :
            SSet.{u + 1}).Edge a.down b.down :=
          Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)
        have hIso1 : IsIso (HomotopyCategory.homMk
            (eDown.map (equivalenceCore (rexFunctorCategory κ A.1.1 A.1.1 : SSet.{u + 1})).ι)) :=
          (edge_mem_equivalenceCore_iff_isIso_homMk _).1 eDown.edge.property
        have hIso2 : IsIso ((SSet.mapHomotopyCategory (rexFunctorCategory κ A.1.1 A.1.1).ι).map
            (HomotopyCategory.homMk (eDown.map
              (equivalenceCore (rexFunctorCategory κ A.1.1 A.1.1 : SSet.{u + 1})).ι))) :=
          CategoryTheory.Functor.map_isIso _ _
        exact ⟨@asIso _ _ _ _ _ hIso2⟩
    have hProj := congrArg proj hMap
    have hVal (w : (ForgetEnrichment.of SSet.{u + 2} A : CatRexCat κ) ⟶
        ForgetEnrichment.of SSet.{u + 2} A) :
        ((catRexHomIso κ A A).hom.app (op ⦋0⦌)
          ((eHomEquiv SSet.{u + 2} w).app (op ⦋0⦌) PUnit.unit)).down.val.val =
        functionSpaceVertexEquiv A.1.1 A.1.1 (toFun w) :=
      homIsoULiftEquivalenceCore_app_zero
        ((eHomEquiv SSet.{u + 2} w).app (op ⦋0⦌) PUnit.unit).val
    change (Quotient.mk _ (HomotopyCategory.mk ((catRexHomIso κ A A).hom.app (op ⦋0⦌) _).down.val.val) :
        (hoFunctor ⋙ isomorphismClasses).obj ((ihom A.1.1).obj A.1.1)) =
      (Quotient.mk _ (HomotopyCategory.mk ((catRexHomIso κ A A).hom.app (op ⦋0⦌) _).down.val.val) :
        (hoFunctor ⋙ isomorphismClasses).obj ((ihom A.1.1).obj A.1.1)) at hProj
    rw [hVal u, hVal v] at hProj
    exact hProj
  have hFGClass : (simplicialHomClassFunctor (CatRexCat κ)).map (fHom ≫ gHom) =
      (simplicialHomClassFunctor (CatRexCat κ)).map (𝟙 _) := by
    let Φ := nerveHomotopyCategoryToComponents (CatRexCat κ)
    rw [CategoryTheory.Functor.map_comp, ← nerveHomotopyCategoryToComponents_map_edge fHom,
      ← nerveHomotopyCategoryToComponents_map_edge gHom, ← Φ.map_comp, hfHom, hgHom,
      iso'.hom_inv_id, ← HomotopyCategory.homMk_id, ← simplicialNerveEdge_id,
      nerveHomotopyCategoryToComponents_map_edge]
  have hGFClass : (simplicialHomClassFunctor (CatRexCat κ)).map (gHom ≫ fHom) =
      (simplicialHomClassFunctor (CatRexCat κ)).map (𝟙 _) := by
    let Φ := nerveHomotopyCategoryToComponents (CatRexCat κ)
    rw [CategoryTheory.Functor.map_comp, ← nerveHomotopyCategoryToComponents_map_edge gHom,
      ← nerveHomotopyCategoryToComponents_map_edge fHom, ← Φ.map_comp, hgHom, hfHom,
      iso'.inv_hom_id, ← HomotopyCategory.homMk_id, ← simplicialNerveEdge_id,
      nerveHomotopyCategoryToComponents_map_edge]
  refine ⟨toFun fHom, (categoricalEquivalences_iff_exists_inverse (toFun fHom)).2 ⟨toFun gHom, ?_, ?_⟩⟩
  · rw [← hToFunComp, ← hToFunId]; exact hClassEq hFGClass
  · rw [← hToFunComp, ← hToFunId]; exact hClassEq hGFClass

/-- Object property on `Cat_∞^{Rex(κ)}` selecting the idempotent-complete `∞`-categories. -/
@[expose]
def catRexIdemProp (κ : Cardinal.{u}) : ObjectProperty (catRex κ).HomotopyCategory :=
  fun v ↦ IsIdempotentComplete
    (coherentNerveVertexEquiv (catRexSimplicial κ) (HomotopyCategory.objEquiv v)).1.1

/-- The full subcategory of `Cat_∞^{Rex(κ)}` spanned by idempotent-complete `∞`-categories. -/
abbrev catRexIdem (κ : Cardinal.{u}) : (catRex κ).Subcomplex :=
  fullSubcategory (catRex κ) (catRexIdemProp κ)

/-! ### Section 3: `Pr^L_κ` and the compact-objects functor `θ : Pr^L_κ ⟶ Cat_∞^{Rex(κ)}` -/

/-- Objects of `Pr^L_κ`: `κ`-compactly generated presentable `∞`-categories in `Cat̂_∞`
(HTT Definition 5.5.7.1 / Notation 5.5.7.7). -/
abbrev PrLKappaObject (κ : Cardinal.{u}) : Type (u + 2) :=
  { C : SmallQuasicategory.{u + 1} // IsKappaCompactlyGenerated.{u} C.1 κ }

/-- The Hom Kan complex of `Pr^L_κ`: the full subcomplex of `(C ⟶[SSet.{u + 2}] D)` spanned by
functors preserving all small colimits and `κ`-compact objects. -/
@[expose]
def prLKappaHom (κ : Cardinal.{u}) (C D : PrLKappaObject.{u} κ) :
    (C.1 ⟶[SSet.{u + 2}] D.1).Subcomplex :=
  fullSubcategory (C.1 ⟶[SSet.{u + 2}] D.1) fun v ↦
    let f := catInfinity.homVertexEquiv C.1 D.1 (HomotopyCategory.objEquiv v)
    PreservesColimitsIndexedBy smallShapes.{u, u + 1} f ∧
      PreservesKappaCompactObjects.{u + 1, u, u} κ f

@[simp]
theorem mem_prLKappaHom_zero (κ : Cardinal.{u}) (C D : PrLKappaObject.{u} κ)
    (v : (C.1 ⟶[SSet.{u + 2}] D.1) _⦋0⦌) :
    v ∈ (prLKappaHom κ C D).obj (op ⦋0⦌) ↔
      PreservesColimitsIndexedBy smallShapes.{u, u + 1} (catInfinity.homVertexEquiv C.1 D.1 v) ∧
        PreservesKappaCompactObjects.{u + 1, u, u} κ (catInfinity.homVertexEquiv C.1 D.1 v) :=
  mem_fullSubcategory_obj_zero _ v

/-- Identification of `(prLKappaHom κ C D)` with the lifted equivalence core of `Fun^{L, κ}(C, D)`. -/
def prLKappaHomIso (κ : Cardinal.{u}) (C D : PrLKappaObject.{u} κ) :
    (prLKappaHom κ C D : SSet.{u + 2}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (prLKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1}) : SSet.{u + 1}) :=
  letI : C.1.1.Quasicategory := C.1.2
  letI : D.1.1.Quasicategory := D.1.2
  letI : ((ihom C.1.1).obj D.1.1).Quasicategory := functorSimplicialSet_quasicategory C.1.1 D.1.1
  fullSubcategoryCoreIsoOfAmbient
    (fun v ↦
      let f := catInfinity.homVertexEquiv C.1 D.1 (HomotopyCategory.objEquiv v)
      PreservesColimitsIndexedBy smallShapes.{u, u + 1} f ∧
        PreservesKappaCompactObjects.{u + 1, u, u} κ f)
    (fun v ↦
      let f := (functionSpaceVertexEquiv C.1.1 D.1.1).symm (HomotopyCategory.objEquiv v)
      PreservesColimitsIndexedBy smallShapes.{u, u + 1} f ∧
        PreservesKappaCompactObjects.{u + 1, u, u} κ f)
    (catInfinity.homIsoULiftEquivalenceCore C.1 D.1)
    (fun x ↦ by
      have hx : ((catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom.app (op ⦋0⦌) x).down.val =
          functionSpaceVertexEquiv C.1.1 D.1.1 (catInfinity.homVertexEquiv C.1 D.1 x) :=
        homIsoULiftEquivalenceCore_app_zero x
      change (PreservesColimitsIndexedBy smallShapes.{u, u + 1} (catInfinity.homVertexEquiv C.1 D.1 x) ∧
          PreservesKappaCompactObjects.{u + 1, u, u} κ (catInfinity.homVertexEquiv C.1 D.1 x)) ↔
        (PreservesColimitsIndexedBy smallShapes.{u, u + 1}
            ((functionSpaceVertexEquiv C.1.1 D.1.1).symm
              ((catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom.app (op ⦋0⦌) x).down.val) ∧
          PreservesKappaCompactObjects.{u + 1, u, u} κ
            ((functionSpaceVertexEquiv C.1.1 D.1.1).symm
              ((catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom.app (op ⦋0⦌) x).down.val))
      rw [hx, Equiv.symm_apply_apply])

@[reassoc]
theorem prLKappaHomIso_hom_comp (κ : Cardinal.{u}) (C D : PrLKappaObject.{u} κ) :
    (prLKappaHomIso κ C D).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCoreMap (prLKappaFunctorCategory κ C.1.1 D.1.1).ι) =
      (prLKappaHom κ C D).ι ≫ (catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom := by
  ext d x
  rfl

theorem kanComplex_prLKappaHom (κ : Cardinal.{u}) (C D : PrLKappaObject.{u} κ) :
    (prLKappaHom κ C D : SSet.{u + 2}).KanComplex := by
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let : ((ihom C.1.1).obj D.1.1).Quasicategory := functorSimplicialSet_quasicategory C.1.1 D.1.1
  let : (prLKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (equivalenceCore (prLKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1}) : SSet.{u + 1}).KanComplex :=
    kanComplex_equivalenceCore _
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore (prLKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1}) : SSet.{u + 1})).KanComplex :=
    (kanComplex_ulift_iff _).2 inferInstance
  exact kanComplex_of_iso (prLKappaHomIso κ C D)

private theorem range_eId_le_prLKappaHom (κ : Cardinal.{u}) (C : PrLKappaObject.{u} κ) :
    Subcomplex.range (eId SSet.{u + 2} C.1) ≤ prLKappaHom κ C C := by
  apply range_le_fullSubcategory_of_vertices
  intro _
  have hv : (eId SSet.{u + 2} C.1).app (op ⦋0⦌) PUnit.unit =
      (catInfinity.homVertexEquiv C.1 C.1).symm (𝟙 C.1.1) := by
    rw [← catInfinity.homPointEquiv_id C.1]
    rfl
  change PreservesColimitsIndexedBy smallShapes.{u, u + 1}
      (catInfinity.homVertexEquiv C.1 C.1 ((eId SSet.{u + 2} C.1).app (op ⦋0⦌) PUnit.unit)) ∧
    PreservesKappaCompactObjects.{u + 1, u, u} κ
      (catInfinity.homVertexEquiv C.1 C.1 ((eId SSet.{u + 2} C.1).app (op ⦋0⦌) PUnit.unit))
  rw [hv, Equiv.apply_symm_apply]
  exact ⟨PreservesColimitsIndexedBy.id _ _, fun _ hx ↦ hx⟩

private theorem range_eComp_le_prLKappaHom (κ : Cardinal.{u}) (C D E : PrLKappaObject.{u} κ) :
    Subcomplex.range (((prLKappaHom κ C D).ι ⊗ₘ (prLKappaHom κ D E).ι) ≫
      eComp SSet.{u + 2} C.1 D.1 E.1) ≤ prLKappaHom κ C E := by
  apply range_le_fullSubcategory_of_vertices
  rintro ⟨v, w⟩
  have hvw : (eComp SSet.{u + 2} C.1 D.1 E.1).app (op ⦋0⦌) (v.val, w.val) =
      (catInfinity.homVertexEquiv C.1 E.1).symm
        (catInfinity.homVertexEquiv C.1 D.1 v.val ≫ catInfinity.homVertexEquiv D.1 E.1 w.val) := by
    conv_lhs =>
      rw [← Equiv.symm_apply_apply (catInfinity.homVertexEquiv C.1 D.1) v.val,
        ← Equiv.symm_apply_apply (catInfinity.homVertexEquiv D.1 E.1) w.val]
    exact catInfinity.homVertexEquiv_symm_comp _ _
  change PreservesColimitsIndexedBy smallShapes.{u, u + 1}
      (catInfinity.homVertexEquiv C.1 E.1 ((eComp SSet.{u + 2} C.1 D.1 E.1).app (op ⦋0⦌) (v.val, w.val))) ∧
    PreservesKappaCompactObjects.{u + 1, u, u} κ
      (catInfinity.homVertexEquiv C.1 E.1 ((eComp SSet.{u + 2} C.1 D.1 E.1).app (op ⦋0⦌) (v.val, w.val)))
  rw [hvw, Equiv.apply_symm_apply]
  have hv := (mem_prLKappaHom_zero κ C D v.val).1 v.property
  have hw := (mem_prLKappaHom_zero κ D E w.val).1 w.property
  exact ⟨preservesColimitsIndexedBy_comp hv.1 hw.1, fun x hx ↦ hw.2 _ (hv.2 x hx)⟩

/-- The `SSet.{u + 2}`-enrichment on `PrLKappaObject.{u} κ`. -/
@[instance_reducible]
def prLKappaEnrichedCategory (κ : Cardinal.{u}) :
    EnrichedCategory SSet.{u + 2} (PrLKappaObject.{u} κ) where
  Hom C D := (prLKappaHom κ C D : SSet.{u + 2})
  id C := Subcomplex.lift (eId SSet.{u + 2} C.1) (range_eId_le_prLKappaHom κ C)
  comp C D E := Subcomplex.lift
    (((prLKappaHom κ C D).ι ⊗ₘ (prLKappaHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1)
    (range_eComp_le_prLKappaHom κ C D E)
  id_comp C D := (cancel_mono (prLKappaHom κ C D).ι).1 (by
    simp only [Category.assoc, Subcomplex.lift_ι]
    have hW : (Subcomplex.lift (eId SSet.{u + 2} C.1) (range_eId_le_prLKappaHom κ C) ▷
          (prLKappaHom κ C D : SSet.{u + 2})) ≫
        ((prLKappaHom κ C C).ι ⊗ₘ (prLKappaHom κ C D).ι) =
        eId SSet.{u + 2} C.1 ⊗ₘ (prLKappaHom κ C D).ι := by
      rw [MonoidalCategory.tensorHom_def, ← Category.assoc,
        ← MonoidalCategory.comp_whiskerRight, Subcomplex.lift_ι, MonoidalCategory.tensorHom_def]
    rw [← Category.assoc _ ((prLKappaHom κ C C).ι ⊗ₘ _), hW]
    have h1 := e_id_comp SSet.{u + 2} C.1 D.1
    calc (λ_ (prLKappaHom κ C D : SSet.{u + 2})).inv ≫
          (eId SSet.{u + 2} C.1 ⊗ₘ (prLKappaHom κ C D).ι) ≫ eComp SSet.{u + 2} C.1 C.1 D.1
        = (prLKappaHom κ C D).ι ≫ (λ_ (C.1 ⟶[SSet.{u + 2}] D.1)).inv ≫
            (eId SSet.{u + 2} C.1 ▷ (C.1 ⟶[SSet.{u + 2}] D.1)) ≫ eComp SSet.{u + 2} C.1 C.1 D.1 := by
          rw [MonoidalCategory.tensorHom_def', ← Category.assoc, ← Category.assoc,
            ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc, Category.assoc]
      _ = (prLKappaHom κ C D).ι := by rw [h1, Category.comp_id]
      _ = 𝟙 _ ≫ (prLKappaHom κ C D).ι := (Category.id_comp _).symm)
  comp_id C D := (cancel_mono (prLKappaHom κ C D).ι).1 (by
    simp only [Category.assoc, Subcomplex.lift_ι]
    have hW : ((prLKappaHom κ C D : SSet.{u + 2}) ◁
          Subcomplex.lift (eId SSet.{u + 2} D.1) (range_eId_le_prLKappaHom κ D)) ≫
        ((prLKappaHom κ C D).ι ⊗ₘ (prLKappaHom κ D D).ι) =
        (prLKappaHom κ C D).ι ⊗ₘ eId SSet.{u + 2} D.1 := by
      rw [MonoidalCategory.tensorHom_def', ← Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, Subcomplex.lift_ι, MonoidalCategory.tensorHom_def']
    rw [← Category.assoc _ ((prLKappaHom κ C D).ι ⊗ₘ _), hW]
    have h1 := e_comp_id SSet.{u + 2} C.1 D.1
    calc (ρ_ (prLKappaHom κ C D : SSet.{u + 2})).inv ≫
          ((prLKappaHom κ C D).ι ⊗ₘ eId SSet.{u + 2} D.1) ≫ eComp SSet.{u + 2} C.1 D.1 D.1
        = (prLKappaHom κ C D).ι ≫ (ρ_ (C.1 ⟶[SSet.{u + 2}] D.1)).inv ≫
            ((C.1 ⟶[SSet.{u + 2}] D.1) ◁ eId SSet.{u + 2} D.1) ≫ eComp SSet.{u + 2} C.1 D.1 D.1 := by
          rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← Category.assoc,
            ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc, Category.assoc]
      _ = (prLKappaHom κ C D).ι := by rw [h1, Category.comp_id]
      _ = 𝟙 _ ≫ (prLKappaHom κ C D).ι := (Category.id_comp _).symm)
  assoc B C D E := (cancel_mono (prLKappaHom κ B E).ι).1 (by
    simp only [Category.assoc, Subcomplex.lift_ι]
    have h1 := e_assoc SSet.{u + 2} B.1 C.1 D.1 E.1
    have hL : ((prLKappaHom κ B C).ι ⊗ₘ (prLKappaHom κ C D).ι ⊗ₘ (prLKappaHom κ D E).ι) ≫
        ((B.1 ⟶[SSet.{u + 2}] C.1) ◁ eComp SSet.{u + 2} C.1 D.1 E.1) =
        ((prLKappaHom κ B C).ι ⊗ₘ
          ((prLKappaHom κ C D).ι ⊗ₘ (prLKappaHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1) := by
      rw [← Category.comp_id (prLKappaHom κ B C).ι, ← MonoidalCategory.tensorHom_comp_tensorHom]
      simp [MonoidalCategory.tensorHom_def]
    have hR : (((prLKappaHom κ B C).ι ⊗ₘ (prLKappaHom κ C D).ι) ⊗ₘ (prLKappaHom κ D E).ι) ≫
        (eComp SSet.{u + 2} B.1 C.1 D.1 ▷ (D.1 ⟶[SSet.{u + 2}] E.1)) =
        ((((prLKappaHom κ B C).ι ⊗ₘ (prLKappaHom κ C D).ι) ≫ eComp SSet.{u + 2} B.1 C.1 D.1) ⊗ₘ
          (prLKappaHom κ D E).ι) := by
      rw [← Category.comp_id (prLKappaHom κ D E).ι, ← MonoidalCategory.tensorHom_comp_tensorHom]
      simp [MonoidalCategory.tensorHom_def']
    have hWL : ((prLKappaHom κ B C : SSet.{u + 2}) ◁
          Subcomplex.lift (((prLKappaHom κ C D).ι ⊗ₘ (prLKappaHom κ D E).ι) ≫
            eComp SSet.{u + 2} C.1 D.1 E.1) (range_eComp_le_prLKappaHom κ C D E)) ≫
          ((prLKappaHom κ B C).ι ⊗ₘ (prLKappaHom κ C E).ι) =
        (prLKappaHom κ B C).ι ⊗ₘ
          (((prLKappaHom κ C D).ι ⊗ₘ (prLKappaHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Subcomplex.lift_ι]
    have hWR : (Subcomplex.lift (((prLKappaHom κ B C).ι ⊗ₘ (prLKappaHom κ C D).ι) ≫
            eComp SSet.{u + 2} B.1 C.1 D.1) (range_eComp_le_prLKappaHom κ B C D) ▷
          (prLKappaHom κ D E : SSet.{u + 2})) ≫
          ((prLKappaHom κ B D).ι ⊗ₘ (prLKappaHom κ D E).ι) =
        (((prLKappaHom κ B C).ι ⊗ₘ (prLKappaHom κ C D).ι) ≫ eComp SSet.{u + 2} B.1 C.1 D.1) ⊗ₘ
          (prLKappaHom κ D E).ι := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Subcomplex.lift_ι]
    rw [← Category.assoc _ ((prLKappaHom κ B C).ι ⊗ₘ _), hWL, ← hL,
      ← Category.assoc _ ((prLKappaHom κ B D).ι ⊗ₘ _), hWR, ← hR,
      ← Category.assoc (α_ _ _ _).inv, ← Category.assoc (α_ _ _ _).inv,
      ← MonoidalCategory.associator_inv_naturality, Category.assoc, Category.assoc, h1,
      ← Category.assoc])

/-- The locally Kan simplicial category `Pr^{L, Δ}_κ`. -/
@[expose]
def prLKappaSimplicial (κ : Cardinal.{u}) : SmallSimplicialCategory.{u + 2} :=
  letI := prLKappaEnrichedCategory κ
  EnrichedCat.of SSet.{u + 2} (PrLKappaObject.{u} κ)

/-- The `∞`-category `Pr^L_κ` of `κ`-compactly generated presentable `∞`-categories and
`κ`-compact-preserving left-adjoint (small-colimit-preserving) functors. -/
abbrev prLKappa (κ : Cardinal.{u}) : SSet.{u + 2} :=
  simplicialNerveFunctor.obj (prLKappaSimplicial κ)

theorem prLKappa_quasicategory (κ : Cardinal.{u}) : (prLKappa κ).Quasicategory := by
  let := prLKappaEnrichedCategory κ
  exact @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} (PrLKappaObject.{u} κ)) _ _
    (fun C D ↦ kanComplex_prLKappaHom κ C D)

/-- On objects, `θ : Pr^L_κ ⟶ Cat_∞^{Rex(κ)}` sends `C` to its full subcategory `C^κ` of
`κ`-compact objects. -/
def prLKappaCompactObject (κ : Cardinal.{u}) (hκ : κ.IsRegular) (C : PrLKappaObject.{u} κ) :
    CatRexObject.{u} κ :=
  letI : C.1.1.Quasicategory := C.1.2
  ⟨⟨(kappaCompactObjectSubcategory.{u + 1, u, u} C.1.1 κ : SSet.{u + 1}),
      fullSubcategory_quasicategory _⟩,
    (isEssentiallySmall_and_isIdempotentComplete_kappaCompact hκ C.2.2).1,
    (isKappaClosed_and_preserves_kappaCompactObjectSubcategory hκ C.2.1).1⟩

theorem isIdempotentComplete_prLKappaCompactObject (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (C : PrLKappaObject.{u} κ) :
    IsIdempotentComplete (prLKappaCompactObject κ hκ C).1.1 :=
  letI : C.1.1.Quasicategory := C.1.2
  (isEssentiallySmall_and_isIdempotentComplete_kappaCompact hκ C.2.2).2

/-- The Hom map of `θ : Pr^L_κ ⟶ Cat_∞^{Rex(κ)}` on enriched mapping spaces. -/
def prLKappaCompactHomMap (κ : Cardinal.{u}) (hκ : κ.IsRegular) (C D : PrLKappaObject.{u} κ) :
    (prLKappaHom κ C D : SSet.{u + 2}) ⟶
      (catRexHom κ (prLKappaCompactObject κ hκ C) (prLKappaCompactObject κ hκ D) : SSet.{u + 2}) :=
  letI : C.1.1.Quasicategory := C.1.2
  letI : D.1.1.Quasicategory := D.1.2
  (prLKappaHomIso κ C D).hom ≫
    (SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCoreMap (prLKappaRestrict κ hκ C.1.1 D.1.1 C.2.1)) ≫
    (catRexHomIso κ (prLKappaCompactObject κ hκ C) (prLKappaCompactObject κ hκ D)).inv

private theorem mono_uliftFunctor_map {X Y : SSet.{u + 1}} (f : X ⟶ Y) [Mono f] :
    Mono ((SSet.uliftFunctor.{u + 2, u + 1}).map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y hxy
  apply ULift.ext
  exact (mono_iff_injective (f.app d)).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance d)
    (congrArg ULift.down hxy)

private theorem prLKappaCompactHomMap_homInclusion (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (C D : PrLKappaObject.{u} κ) :
    prLKappaCompactHomMap κ hκ C D ≫
        (catRexHom κ (prLKappaCompactObject κ hκ C) (prLKappaCompactObject κ hκ D)).ι ≫
        catInfinity.homInclusion (prLKappaCompactObject κ hκ C).1 (prLKappaCompactObject κ hκ D).1 ≫
        (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj (prLKappaCompactObject κ hκ C).1.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjectSubcategory.{u + 1, u, u} D.1.1 κ).ι) =
      (prLKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1 ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjectSubcategory.{u + 1, u, u} C.1.1 κ).ι)).app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1.1) := by
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let CK := (prLKappaCompactObject κ hκ C).1
  let DK := (prLKappaCompactObject κ hκ D).1
  unfold prLKappaCompactHomMap
  rw [← catInfinity.homIsoULiftEquivalenceCore_hom_comp CK DK,
    ← catInfinity.homIsoULiftEquivalenceCore_hom_comp C.1 D.1]
  simp only [Category.assoc]
  rw [← catRexHomIso_hom_comp_assoc, Iso.inv_hom_id_assoc]
  have hL : (SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCoreMap (prLKappaRestrict κ hκ C.1.1 D.1.1 C.2.1)) ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCoreMap (rexFunctorCategory κ CK.1 DK.1).ι) ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom CK.1).obj DK.1)).ι =
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCore (prLKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1})).ι ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (prLKappaRestrict κ hκ C.1.1 D.1.1 C.2.1 ≫ (rexFunctorCategory κ CK.1 DK.1).ι) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, equivalenceCoreMap_ι,
      ← Category.assoc, equivalenceCoreMap_ι, Category.assoc]
  have hMid : (prLKappaHomIso κ C D).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCore (prLKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1})).ι ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (prLKappaFunctorCategory κ C.1.1 D.1.1).ι =
      (prLKappaHom κ C D).ι ≫ (catInfinity.homIsoULiftEquivalenceCore C.1 D.1).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom C.1.1).obj D.1.1)).ι := by
    rw [← CategoryTheory.Functor.map_comp, ← equivalenceCoreMap_ι,
      CategoryTheory.Functor.map_comp, ← Category.assoc, prLKappaHomIso_hom_comp, Category.assoc]
  have hPost : (SSet.uliftFunctor.{u + 2, u + 1}).map
      (prLKappaRestrict κ hκ C.1.1 D.1.1 C.2.1 ≫ (rexFunctorCategory κ CK.1 DK.1).ι) ≫
      simplicialULiftExpComparison.{u + 1, u + 2} CK.1 DK.1 ≫
      (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1)).map
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjectSubcategory.{u + 1, u, u} D.1.1 κ).ι) =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (prLKappaFunctorCategory κ C.1.1 D.1.1).ι ≫
      simplicialULiftExpComparison.{u + 1, u + 2} C.1.1 D.1.1 ≫
      (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map
        (kappaCompactObjectSubcategory.{u + 1, u, u} C.1.1 κ).ι)).app
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1.1) := by
    rw [← simplicialULiftExpComparison_post,
      ← CategoryTheory.Functor.map_comp_assoc, Category.assoc]
    dsimp only [CK, DK, prLKappaCompactObject]
    rw [prLKappaRestrict_post κ hκ C.1.1 D.1.1 C.2.1, CategoryTheory.Functor.map_comp_assoc,
      simplicialULiftExpComparison_pre]
  calc (prLKappaHomIso κ C D).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCoreMap (prLKappaRestrict κ hκ C.1.1 D.1.1 C.2.1)) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCoreMap (rexFunctorCategory κ CK.1 DK.1).ι) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom CK.1).obj DK.1)).ι ≫
        simplicialULiftExpComparison.{u + 1, u + 2} CK.1 DK.1 ≫
        (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjectSubcategory.{u + 1, u, u} D.1.1 κ).ι)
      = (prLKappaHomIso κ C D).hom ≫
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (equivalenceCoreMap (prLKappaRestrict κ hκ C.1.1 D.1.1 C.2.1)) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map
            (equivalenceCoreMap (rexFunctorCategory κ CK.1 DK.1).ι) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom CK.1).obj DK.1)).ι) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} CK.1 DK.1 ≫
        (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjectSubcategory.{u + 1, u, u} D.1.1 κ).ι) := by simp only [Category.assoc]
    _ = (prLKappaHomIso κ C D).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCore (prLKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1})).ι ≫
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (prLKappaRestrict κ hκ C.1.1 D.1.1 C.2.1 ≫ (rexFunctorCategory κ CK.1 DK.1).ι) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} CK.1 DK.1 ≫
        (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjectSubcategory.{u + 1, u, u} D.1.1 κ).ι)) := by
        rw [hL]; simp only [Category.assoc]
    _ = ((prLKappaHomIso κ C D).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCore (prLKappaFunctorCategory κ C.1.1 D.1.1 : SSet.{u + 1})).ι ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (prLKappaFunctorCategory κ C.1.1 D.1.1).ι) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} C.1.1 D.1.1 ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjectSubcategory.{u + 1, u, u} C.1.1 κ).ι)).app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1.1) := by
        rw [hPost]; simp only [Category.assoc]
    _ = _ := by rw [hMid]; simp only [Category.assoc]

/-- The simplicial functor `θ_S : Pr^{L, Δ}_κ ⟶ Cat_∞^{Rex(κ), Δ}` sending each `κ`-compactly
generated `∞`-category `C` to `C^κ`. -/
def prLKappaCompactFunctorSimplicial (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    prLKappaSimplicial κ ⟶ catRexSimplicial κ :=
  letI := prLKappaEnrichedCategory κ
  letI := catRexEnrichedCategory κ
  { obj := prLKappaCompactObject κ hκ
    map := prLKappaCompactHomMap κ hκ
    map_id := fun C ↦ by
      let CK := prLKappaCompactObject κ hκ C
      have : Mono ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjectSubcategory.{u + 1, u, u} C.1.1 κ).ι) := mono_uliftFunctor_map _
      have : Mono ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjectSubcategory.{u + 1, u, u} C.1.1 κ).ι)) :=
        CategoryTheory.Functor.map_mono _ _
      apply (cancel_mono (catRexHom κ CK CK).ι).1
      apply (cancel_mono (catInfinity.homInclusion CK.1 CK.1)).1
      apply (cancel_mono ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjectSubcategory.{u + 1, u, u} C.1.1 κ).ι))).1
      rw [Category.assoc, Category.assoc, Category.assoc,
        prLKappaCompactHomMap_homInclusion κ hκ C C,
        ← Category.assoc (eId SSet.{u + 2} C),
        show eId SSet.{u + 2} C ≫ (prLKappaHom κ C C).ι = eId SSet.{u + 2} C.1 from
          Subcomplex.lift_ι _ (range_eId_le_prLKappaHom κ C),
        Category.assoc, ← Category.assoc (eId SSet.{u + 2} C.1), catInfinity.eId_homInclusion,
        show eId SSet.{u + 2} (prLKappaCompactObject κ hκ C) ≫ (catRexHom κ CK CK).ι =
          eId SSet.{u + 2} CK.1 from Subcomplex.lift_ι _ (range_eId_le_catRexHom κ CK),
        ← Category.assoc (eId SSet.{u + 2} CK.1), catInfinity.eId_homInclusion]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.id, MonoidalClosed.id,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      exact MonoidalCategory.rightUnitor_naturality _
    map_comp := fun C D E ↦ by
      let CK := prLKappaCompactObject κ hκ C
      let DK := prLKappaCompactObject κ hκ D
      let EK := prLKappaCompactObject κ hκ E
      have : Mono ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjectSubcategory.{u + 1, u, u} E.1.1 κ).ι) := mono_uliftFunctor_map _
      have : Mono ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjectSubcategory.{u + 1, u, u} E.1.1 κ).ι)) :=
        CategoryTheory.Functor.map_mono _ _
      apply (cancel_mono (catRexHom κ CK EK).ι).1
      apply (cancel_mono (catInfinity.homInclusion CK.1 EK.1)).1
      apply (cancel_mono ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj CK.1.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjectSubcategory.{u + 1, u, u} E.1.1 κ).ι))).1
      rw [Category.assoc, Category.assoc, Category.assoc,
        prLKappaCompactHomMap_homInclusion κ hκ C E,
        ← Category.assoc (eComp SSet.{u + 2} C D E),
        show eComp SSet.{u + 2} C D E ≫ (prLKappaHom κ C E).ι =
          ((prLKappaHom κ C D).ι ⊗ₘ (prLKappaHom κ D E).ι) ≫ eComp SSet.{u + 2} C.1 D.1 E.1 from
          Subcomplex.lift_ι _ (range_eComp_le_prLKappaHom κ C D E),
        Category.assoc, Category.assoc, ← Category.assoc (eComp SSet.{u + 2} C.1 D.1 E.1),
        catInfinity.eComp_homInclusion,
        Category.assoc (prLKappaCompactHomMap κ hκ C D ⊗ₘ prLKappaCompactHomMap κ hκ D E),
        show eComp SSet.{u + 2} (prLKappaCompactObject κ hκ C) (prLKappaCompactObject κ hκ D)
            (prLKappaCompactObject κ hκ E) ≫ (catRexHom κ CK EK).ι =
          ((catRexHom κ CK DK).ι ⊗ₘ (catRexHom κ DK EK).ι) ≫ eComp SSet.{u + 2} CK.1 DK.1 EK.1 from
          Subcomplex.lift_ι _ (range_eComp_le_catRexHom κ CK DK EK),
        Category.assoc, Category.assoc, Category.assoc,
        ← Category.assoc (eComp SSet.{u + 2} CK.1 DK.1 EK.1),
        catInfinity.eComp_homInclusion]
      apply MonoidalClosed.uncurry_injective
      have hPost1 : uncurry (prLKappaCompactHomMap κ hκ C D ≫
          (catRexHom κ CK DK).ι ≫ catInfinity.homInclusion CK.1 DK.1) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjectSubcategory.{u + 1, u, u} D.1.1 κ).ι =
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjectSubcategory.{u + 1, u, u} C.1.1 κ).ι ▷ _) ≫
          uncurry ((prLKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1) := by
        have hL := congrArg MonoidalClosed.uncurry (prLKappaCompactHomMap_homInclusion κ hκ C D)
        rw [← Category.assoc (prLKappaCompactHomMap κ hκ C D),
          ← Category.assoc (prLKappaCompactHomMap κ hκ C D ≫ _),
          ← Category.assoc (prLKappaHom κ C D).ι,
          MonoidalClosed.uncurry_natural_right,
          MonoidalClosed.uncurry_natural_left ((prLKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1),
          MonoidalClosed.uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalClosed.uncurry_eq] at hL
        exact hL
      have hPost2 : uncurry (prLKappaCompactHomMap κ hκ D E ≫
          (catRexHom κ DK EK).ι ≫ catInfinity.homInclusion DK.1 EK.1) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjectSubcategory.{u + 1, u, u} E.1.1 κ).ι =
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (kappaCompactObjectSubcategory.{u + 1, u, u} D.1.1 κ).ι ▷ _) ≫
          uncurry ((prLKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1) := by
        have hR := congrArg MonoidalClosed.uncurry (prLKappaCompactHomMap_homInclusion κ hκ D E)
        rw [← Category.assoc (prLKappaCompactHomMap κ hκ D E),
          ← Category.assoc (prLKappaCompactHomMap κ hκ D E ≫ _),
          ← Category.assoc (prLKappaHom κ D E).ι,
          MonoidalClosed.uncurry_natural_right,
          MonoidalClosed.uncurry_natural_left ((prLKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1),
          MonoidalClosed.uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalClosed.uncurry_eq] at hR
        exact hR
      rw [← Category.assoc ((prLKappaHom κ C D).ι ⊗ₘ (prLKappaHom κ D E).ι),
        ← Category.assoc (((prLKappaHom κ C D).ι ⊗ₘ (prLKappaHom κ D E).ι) ≫ _),
        ← Category.assoc (prLKappaCompactHomMap κ hκ C D ⊗ₘ prLKappaCompactHomMap κ hκ D E),
        ← Category.assoc ((prLKappaCompactHomMap κ hκ C D ⊗ₘ _) ≫ _),
        MonoidalClosed.uncurry_natural_right,
        MonoidalClosed.uncurry_natural_left ((((prLKappaHom κ C D).ι ⊗ₘ (prLKappaHom κ D E).ι) ≫ _) ≫ _),
        MonoidalClosed.uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
        ← MonoidalClosed.uncurry_eq,
        MonoidalCategory.tensorHom_comp_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom,
        ← Category.assoc ((prLKappaCompactHomMap κ hκ C D ≫ _) ⊗ₘ _),
        MonoidalCategory.tensorHom_comp_tensorHom,
        uncurry_tensorHom_comp ((prLKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1)
          ((prLKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1),
        uncurry_tensorHom_comp
          ((prLKappaCompactHomMap κ hκ C D ≫ (catRexHom κ CK DK).ι) ≫ catInfinity.homInclusion CK.1 DK.1)
          ((prLKappaCompactHomMap κ hκ D E ≫ (catRexHom κ DK EK).ι) ≫ catInfinity.homInclusion DK.1 EK.1)]
      simp only [Category.assoc] at hPost1 hPost2 ⊢
      calc ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (kappaCompactObjectSubcategory.{u + 1, u, u} C.1.1 κ).ι ▷ _) ≫
            (α_ _ _ _).inv ≫
            (uncurry ((prLKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1) ▷ _) ≫
            uncurry ((prLKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1)
        _ = (α_ _ _ _).inv ≫
            (((SSet.uliftFunctor.{u + 2, u + 1}).map
              (kappaCompactObjectSubcategory.{u + 1, u, u} C.1.1 κ).ι ▷ _) ▷ _) ≫
            (uncurry ((prLKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1) ▷ _) ≫
            uncurry ((prLKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1) := by
            rw [MonoidalCategory.associator_inv_naturality_left_assoc]
        _ = (α_ _ _ _).inv ≫
            ((((SSet.uliftFunctor.{u + 2, u + 1}).map
              (kappaCompactObjectSubcategory.{u + 1, u, u} C.1.1 κ).ι ▷ _) ≫
              uncurry ((prLKappaHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1)) ▷ _) ≫
            uncurry ((prLKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1) := by
            rw [MonoidalCategory.comp_whiskerRight_assoc]
        _ = (α_ _ _ _).inv ≫
            ((uncurry (prLKappaCompactHomMap κ hκ C D ≫ (catRexHom κ CK DK).ι ≫
              catInfinity.homInclusion CK.1 DK.1) ≫
              (SSet.uliftFunctor.{u + 2, u + 1}).map
                (kappaCompactObjectSubcategory.{u + 1, u, u} D.1.1 κ).ι) ▷ _) ≫
            uncurry ((prLKappaHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1) := by
            rw [← hPost1]; rfl
        _ = (α_ _ _ _).inv ≫
            (uncurry (prLKappaCompactHomMap κ hκ C D ≫ (catRexHom κ CK DK).ι ≫
              catInfinity.homInclusion CK.1 DK.1) ▷ _) ≫
            uncurry (prLKappaCompactHomMap κ hκ D E ≫ (catRexHom κ DK EK).ι ≫
              catInfinity.homInclusion DK.1 EK.1) ≫
            (SSet.uliftFunctor.{u + 2, u + 1}).map
              (kappaCompactObjectSubcategory.{u + 1, u, u} E.1.1 κ).ι := by
            rw [MonoidalCategory.comp_whiskerRight_assoc, ← hPost2]
        _ = ((α_ _ _ _).inv ≫
            (uncurry ((prLKappaCompactHomMap κ hκ C D ≫ (catRexHom κ CK DK).ι) ≫
              catInfinity.homInclusion CK.1 DK.1) ▷ _) ≫
            uncurry ((prLKappaCompactHomMap κ hκ D E ≫ (catRexHom κ DK EK).ι) ≫
              catInfinity.homInclusion DK.1 EK.1)) ≫
            (SSet.uliftFunctor.{u + 2, u + 1}).map
              (kappaCompactObjectSubcategory.{u + 1, u, u} E.1.1 κ).ι := by
            simp only [Category.assoc] }

/-- The functor `θ : Pr^L_κ ⟶ Cat_∞^{Rex(κ)}` assigning to each `κ`-compactly generated
`∞`-category `C` its full subcategory `C^κ` of `κ`-compact objects. -/
def prLKappaCompactFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    prLKappa κ ⟶ catRex κ :=
  simplicialNerveFunctor.map (prLKappaCompactFunctorSimplicial κ hκ)

/-- Full faithfulness of `θ_S : Pr^{L, Δ}_κ ⟶ Cat_∞^{Rex(κ), Δ}` (HTT Proposition 5.5.7.8 /
used in HTT Proposition 5.5.7.10). -/
theorem isFullyFaithful_prLKappaCompactFunctorSimplicial (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    SimplicialFunctor.IsFullyFaithful (prLKappaCompactFunctorSimplicial κ hκ) := by
  let := prLKappaEnrichedCategory κ
  let := catRexEnrichedCategory κ
  intro C D
  let C' : PrLKappaObject.{u} κ := C
  let D' : PrLKappaObject.{u} κ := D
  let : C'.1.1.Quasicategory := C'.1.2
  let : D'.1.1.Quasicategory := D'.1.2
  let : (prLKappaCompactObject κ hκ C').1.1.Quasicategory := (prLKappaCompactObject κ hκ C').1.2
  let : (prLKappaCompactObject κ hκ D').1.1.Quasicategory := (prLKappaCompactObject κ hκ D').1.2
  let : (kappaCompactObjectSubcategory.{u + 1, u, u} C'.1.1 κ : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (kappaCompactObjectSubcategory.{u + 1, u, u} D'.1.1 κ : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : ((ihom C'.1.1).obj D'.1.1).Quasicategory := functorSimplicialSet_quasicategory C'.1.1 D'.1.1
  let : ((ihom (kappaCompactObjectSubcategory.{u + 1, u, u} C'.1.1 κ : SSet.{u + 1})).obj
      (kappaCompactObjectSubcategory.{u + 1, u, u} D'.1.1 κ : SSet.{u + 1})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (prLKappaFunctorCategory κ C'.1.1 D'.1.1 : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (rexFunctorCategory κ (kappaCompactObjectSubcategory.{u + 1, u, u} C'.1.1 κ : SSet.{u + 1})
      (kappaCompactObjectSubcategory.{u + 1, u, u} D'.1.1 κ : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hRes : categoricalEquivalences (prLKappaRestrict κ hκ C'.1.1 D'.1.1 C'.2.1) :=
    categoricalEquivalences_prLKappaRestrict hκ C'.2 D'.2
  have hCore : HasSimplicialHomotopyInverse
      (equivalenceCoreMap (prLKappaRestrict κ hκ C'.1.1 D'.1.1 C'.2.1)) :=
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hRes
  have hULift : simplicialGeometricWeakEquivalences
      ((SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCoreMap (prLKappaRestrict κ hκ C'.1.1 D'.1.1 C'.2.1))) :=
    (simplicialGeometricWeakEquivalences_ulift_iff _).2
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hCore)
  change IsIso (simplicialGeometricWeakEquivalences.Q.map (prLKappaCompactHomMap κ hκ C' D'))
  have hWeq : simplicialGeometricWeakEquivalences (prLKappaCompactHomMap κ hκ C' D') := by
    dsimp only [prLKappaCompactHomMap]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hULift
        (simplicialGeometricWeakEquivalences.of_isIso _))
  exact Localization.inverts simplicialGeometricWeakEquivalences.Q
    simplicialGeometricWeakEquivalences _ hWeq

/-- Full faithfulness of `θ : Pr^L_κ ⟶ Cat_∞^{Rex(κ)}`. -/
theorem isFullyFaithful_prLKappaCompactFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    SimplicialMap.IsFullyFaithful (prLKappaCompactFunctor κ hκ) := by
  let : ∀ a b : prLKappaSimplicial κ, (a ⟶[SSet.{u + 2}] b).KanComplex :=
    fun a b ↦ kanComplex_prLKappaHom κ a b
  let : ∀ a b : catRexSimplicial κ, (a ⟶[SSet.{u + 2}] b).KanComplex :=
    fun a b ↦ kanComplex_catRexHom κ a b
  exact (SimplicialFunctor.isFullyFaithful_iff_coherentNerve
    (prLKappaCompactFunctorSimplicial κ hκ)).1
    (isFullyFaithful_prLKappaCompactFunctorSimplicial κ hκ)

/-- For any small `κ`-closed quasicategory `C₀`, `Ind_κ(C₀)` is an object of `Pr^L_κ`. -/
def indObjectsPrLKappa {C₀ : SSet.{u}} {κ : Cardinal.{u}} (hC₀ : IsKappaClosed C₀ κ) :
    PrLKappaObject.{u} κ :=
  letI : C₀.Quasicategory := hC₀.quasicategory
  ⟨⟨(indObjects C₀ κ : SSet.{u + 1}), inferInstance⟩,
    (isKappaCompactlyGenerated_iff_exists_isKappaClosed_indObjects hC₀.isRegular).2
      ⟨C₀, inferInstance, hC₀, 𝟙 _, categoricalEquivalences.id_mem _⟩⟩

private theorem coherentNerveVertexEquiv_prLKappaCompactFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (v : (prLKappa κ) _⦋0⦌) :
    coherentNerveVertexEquiv (catRexSimplicial κ) ((prLKappaCompactFunctor κ hκ).app (op ⦋0⦌) v) =
      prLKappaCompactObject κ hκ (coherentNerveVertexEquiv (prLKappaSimplicial κ) v) := by
  rw [prLKappaCompactFunctor, coherentNerveVertexEquiv_naturality]
  rfl

/-- Factorization of `θ : Pr^L_κ ⟶ Cat_∞^{Rex(κ)}` into the idempotent-complete full subcategory
`catRexIdem κ`. -/
def prLKappaCompactToIdem (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    prLKappa κ ⟶ (catRexIdem κ : SSet.{u + 2}) :=
  Subcomplex.lift (prLKappaCompactFunctor κ hκ) (by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change IsIdempotentComplete
      (coherentNerveVertexEquiv (catRexSimplicial κ)
        ((prLKappaCompactFunctor κ hκ).app (op ⦋0⦌) v)).1.1
    rw [coherentNerveVertexEquiv_prLKappaCompactFunctor]
    exact isIdempotentComplete_prLKappaCompactObject κ hκ _)

@[reassoc (attr := simp)]
theorem prLKappaCompactToIdem_ι (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    prLKappaCompactToIdem κ hκ ≫ (catRexIdem κ).ι = prLKappaCompactFunctor κ hκ :=
  Subcomplex.lift_ι _ _

private theorem coherentNerveVertexEquiv_catRex_eq (κ : Cardinal.{u}) (x : (catRex κ) _⦋0⦌) :
    letI := catRexEnrichedCategory κ
    coherentNerveVertexEquiv (catRexSimplicial κ) x =
      (simplicialNerveVertexEquiv (CatRexCat κ) x : CatRexObject.{u} κ) :=
  coherentNerveVertexEquiv_eval x

private theorem simplicialNerveVertexEquiv_symm_catRex_eq (κ : Cardinal.{u}) (X : CatRexObject.{u} κ) :
    letI := catRexEnrichedCategory κ
    (simplicialNerveVertexEquiv (CatRexCat κ)).symm (ForgetEnrichment.of SSet.{u + 2} X) =
      (coherentNerveVertexEquiv (catRexSimplicial κ)).symm X := by
  let := catRexEnrichedCategory κ
  apply (coherentNerveVertexEquiv (catRexSimplicial κ)).injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_catRex_eq]
  exact Equiv.apply_symm_apply (simplicialNerveVertexEquiv (CatRexCat κ)) _

/-- A categorical equivalence between two objects of `Cat_∞^{Rex(κ)}` gives an isomorphism in
`(catRex κ).HomotopyCategory`. -/
private theorem catRex_homotopyIso_of_categoricalEquivalences {κ : Cardinal.{u}}
    {C D : CatRexObject.{u} κ} (f : C.1.1 ⟶ D.1.1) (hf : categoricalEquivalences f) :
    Nonempty (HomotopyCategory.mk ((coherentNerveVertexEquiv (catRexSimplicial κ)).symm C) ≅
      HomotopyCategory.mk ((coherentNerveVertexEquiv (catRexSimplicial κ)).symm D)) := by
  let := catRexEnrichedCategory κ
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  obtain ⟨g, hgf, hfg⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hfg, hgf⟩
  have hfPres : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) f :=
    preservesColimitsIndexedBy_of_categoricalEquivalences _ hf
  have hgPres : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) g :=
    preservesColimitsIndexedBy_of_categoricalEquivalences _ hg
  let fV : (catRexHom κ C D : SSet.{u + 2}) _⦋0⦌ :=
    ⟨(catInfinity.homVertexEquiv C.1 D.1).symm f,
      (mem_catRexHom_zero κ C D _).2 (by rwa [Equiv.apply_symm_apply])⟩
  let gV : (catRexHom κ D C : SSet.{u + 2}) _⦋0⦌ :=
    ⟨(catInfinity.homVertexEquiv D.1 C.1).symm g,
      (mem_catRexHom_zero κ D C _).2 (by rwa [Equiv.apply_symm_apply])⟩
  let fHom : (ForgetEnrichment.of SSet.{u + 2} C : CatRexCat κ) ⟶
      ForgetEnrichment.of SSet.{u + 2} D :=
    (eHomEquiv SSet.{u + 2}).symm ((SSet.unitHomEquiv _).symm fV)
  let gHom : (ForgetEnrichment.of SSet.{u + 2} D : CatRexCat κ) ⟶
      ForgetEnrichment.of SSet.{u + 2} C :=
    (eHomEquiv SSet.{u + 2}).symm ((SSet.unitHomEquiv _).symm gV)
  -- Homotopic functors in `CatRexCat κ` are joined by an edge in `catRexHom κ A B`.
  have hEdge : ∀ {A B : CatRexObject.{u} κ} {p q : A.1.1 ⟶ B.1.1}
      (hp : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) p)
      (hq : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) q)
      (hpq : AreHomotopic p q),
      Nonempty ((catRexHom κ A B : SSet.{u + 2}).Edge
        ⟨(catInfinity.homVertexEquiv A.1 B.1).symm p,
          (mem_catRexHom_zero κ A B _).2 (by rwa [Equiv.apply_symm_apply])⟩
        ⟨(catInfinity.homVertexEquiv A.1 B.1).symm q,
          (mem_catRexHom_zero κ A B _).2 (by rwa [Equiv.apply_symm_apply])⟩) := by
    intro A B p q hp hq hpq
    let : A.1.1.Quasicategory := A.1.2
    let : B.1.1.Quasicategory := B.1.2
    let : (functorSimplicialSet A.1.1 B.1.1).Quasicategory := functorSimplicialSet_quasicategory A.1.1 B.1.1
    let : ((ihom A.1.1).obj B.1.1).Quasicategory := functorSimplicialSet_quasicategory A.1.1 B.1.1
    obtain ⟨iso⟩ := hpq
    obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom iso.hom
    have hMemRex : e.edge ∈ (rexFunctorCategory κ A.1.1 B.1.1).obj (op ⦋1⦌) := by
      dsimp only [rexFunctorCategory, functorsPreservingColimits]
      rw [mem_fullSubcategory_obj]
      intro i
      change PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
        ((functionSpaceVertexEquiv A.1.1 B.1.1).symm
          (((ihom A.1.1).obj B.1.1).map i.op e.edge))
      have hi : i = SimplexCategory.δ (n := 0) 1 ∨ i = SimplexCategory.δ (n := 0) 0 := by
        match hval : i.toOrderHom 0 with
        | 0 => left; ext j; fin_cases j; exact congrArg Fin.val hval
        | 1 => right; ext j; fin_cases j; exact congrArg Fin.val hval
      rcases hi with rfl | rfl
      · change PreservesColimitsIndexedBy _ ((functionSpaceVertexEquiv A.1.1 B.1.1).symm
          (((ihom A.1.1).obj B.1.1).δ 1 e.edge))
        have hsrc : ((ihom A.1.1).obj B.1.1).δ 1 e.edge = functionSpaceVertexEquiv A.1.1 B.1.1 p :=
          e.src_eq
        rw [hsrc, Equiv.symm_apply_apply]; exact hp
      · change PreservesColimitsIndexedBy _ ((functionSpaceVertexEquiv A.1.1 B.1.1).symm
          (((ihom A.1.1).obj B.1.1).δ 0 e.edge))
        have htgt : ((ihom A.1.1).obj B.1.1).δ 0 e.edge = functionSpaceVertexEquiv A.1.1 B.1.1 q :=
          e.tgt_eq
        rw [htgt, Equiv.symm_apply_apply]; exact hq
    have hMemCore : (⟨e.edge, hMemRex⟩ : (rexFunctorCategory κ A.1.1 B.1.1 : SSet.{u + 1}) _⦋1⦌) ∈
        (equivalenceCore (rexFunctorCategory κ A.1.1 B.1.1 : SSet.{u + 1})).obj (op ⦋1⦌) := by
      apply mem_equivalenceCore_fullSubcategory_of_ambient
      have hIsoE : IsIso (HomotopyCategory.homMk e) := he ▸ inferInstance
      exact (edge_mem_equivalenceCore_iff_isIso_homMk e).2 hIsoE
    let eUp : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (rexFunctorCategory κ A.1.1 B.1.1 : SSet.{u + 1}) : SSet.{u + 1})) _⦋1⦌ :=
      ULift.up ⟨⟨e.edge, hMemRex⟩, hMemCore⟩
    let s := (catRexHomIso κ A B).inv.app (op ⦋1⦌) eUp
    have hEnd (u : (catRexHom κ A B : SSet.{u + 2}) _⦋0⦌)
        (k : A.1.1 ⟶ B.1.1) (hk : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) k)
        (heq : ((catRexHomIso κ A B).hom.app (op ⦋0⦌) u).down.val.val =
          functionSpaceVertexEquiv A.1.1 B.1.1 k) :
        u = ⟨(catInfinity.homVertexEquiv A.1 B.1).symm k,
          (mem_catRexHom_zero κ A B _).2 (by rwa [Equiv.apply_symm_apply])⟩ := by
      apply Subtype.ext
      apply (catInfinity.homVertexEquiv A.1 B.1).injective
      rw [Equiv.apply_symm_apply]
      apply (functionSpaceVertexEquiv A.1.1 B.1.1).injective
      rw [← heq, ← homIsoULiftEquivalenceCore_app_zero u.val]
      rfl
    refine ⟨Edge.mk s ?_ ?_⟩
    · apply hEnd _ p hp
      have h2 := NatTrans.naturality_apply (catRexHomIso κ A B).inv (SimplexCategory.δ (n := 0) 1).op eUp
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (catRexHomIso κ A B).inv_hom_id (op ⦋0⦌))
        (((SSet.uliftFunctor.{u + 2, u + 1}).obj
          (equivalenceCore (rexFunctorCategory κ A.1.1 B.1.1 : SSet.{u + 1}) : SSet.{u + 1})).δ 1 eUp)
      change ((catRexHomIso κ A B).hom.app (op ⦋0⦌)
        ((catRexHom κ A B : SSet.{u + 2}).δ 1 ((catRexHomIso κ A B).inv.app (op ⦋1⦌) eUp))).down.val.val = _
      rw [show (catRexHom κ A B : SSet.{u + 2}).δ 1 ((catRexHomIso κ A B).inv.app (op ⦋1⦌) eUp) =
          (catRexHomIso κ A B).inv.app (op ⦋0⦌)
            (((SSet.uliftFunctor.{u + 2, u + 1}).obj
              (equivalenceCore (rexFunctorCategory κ A.1.1 B.1.1 : SSet.{u + 1}) : SSet.{u + 1})).δ 1 eUp)
          from h2.symm]
      rw [show (catRexHomIso κ A B).hom.app (op ⦋0⦌) ((catRexHomIso κ A B).inv.app (op ⦋0⦌) _) = _ from h1]
      exact e.src_eq
    · apply hEnd _ q hq
      have h2 := NatTrans.naturality_apply (catRexHomIso κ A B).inv (SimplexCategory.δ (n := 0) 0).op eUp
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (catRexHomIso κ A B).inv_hom_id (op ⦋0⦌))
        (((SSet.uliftFunctor.{u + 2, u + 1}).obj
          (equivalenceCore (rexFunctorCategory κ A.1.1 B.1.1 : SSet.{u + 1}) : SSet.{u + 1})).δ 0 eUp)
      change ((catRexHomIso κ A B).hom.app (op ⦋0⦌)
        ((catRexHom κ A B : SSet.{u + 2}).δ 0 ((catRexHomIso κ A B).inv.app (op ⦋1⦌) eUp))).down.val.val = _
      rw [show (catRexHom κ A B : SSet.{u + 2}).δ 0 ((catRexHomIso κ A B).inv.app (op ⦋1⦌) eUp) =
          (catRexHomIso κ A B).inv.app (op ⦋0⦌)
            (((SSet.uliftFunctor.{u + 2, u + 1}).obj
              (equivalenceCore (rexFunctorCategory κ A.1.1 B.1.1 : SSet.{u + 1}) : SSet.{u + 1})).δ 0 eUp)
          from h2.symm]
      rw [show (catRexHomIso κ A B).hom.app (op ⦋0⦌) ((catRexHomIso κ A B).inv.app (op ⦋0⦌) _) = _ from h1]
      exact e.tgt_eq
  let fgV : (catRexHom κ C C : SSet.{u + 2}) _⦋0⦌ :=
    ⟨(catInfinity.homVertexEquiv C.1 C.1).symm (f ≫ g),
      (mem_catRexHom_zero κ C C _).2
        (by rw [Equiv.apply_symm_apply]; exact preservesColimitsIndexedBy_comp hfPres hgPres)⟩
  let gfV : (catRexHom κ D D : SSet.{u + 2}) _⦋0⦌ :=
    ⟨(catInfinity.homVertexEquiv D.1 D.1).symm (g ≫ f),
      (mem_catRexHom_zero κ D D _).2
        (by rw [Equiv.apply_symm_apply]; exact preservesColimitsIndexedBy_comp hgPres hfPres)⟩
  let idCV : (catRexHom κ C C : SSet.{u + 2}) _⦋0⦌ :=
    ⟨(catInfinity.homVertexEquiv C.1 C.1).symm (𝟙 C.1.1),
      (mem_catRexHom_zero κ C C _).2
        (by rw [Equiv.apply_symm_apply]; exact PreservesColimitsIndexedBy.id _ _)⟩
  let idDV : (catRexHom κ D D : SSet.{u + 2}) _⦋0⦌ :=
    ⟨(catInfinity.homVertexEquiv D.1 D.1).symm (𝟙 D.1.1),
      (mem_catRexHom_zero κ D D _).2
        (by rw [Equiv.apply_symm_apply]; exact PreservesColimitsIndexedBy.id _ _)⟩
  have hUnit {A B : CatRexObject.{u} κ} (x : (catRexHom κ A B : SSet.{u + 2}) _⦋0⦌) :
      (SSet.unitHomEquiv (ForgetEnrichment.of SSet.{u + 2} A ⟶[SSet.{u + 2}]
        ForgetEnrichment.of SSet.{u + 2} B)).symm x ≫ (catRexHom κ A B).ι =
        (SSet.unitHomEquiv (A.1 ⟶[SSet.{u + 2}] B.1)).symm x.val := by
    apply (SSet.unitHomEquiv _).injective
    change (catRexHom κ A B).ι.app (op ⦋0⦌) (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm x)) =
      SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm x.val)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hCompFG : (fHom ≫ gHom) = (eHomEquiv SSet.{u + 2}).symm ((SSet.unitHomEquiv _).symm fgV) := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply (cancel_mono (catRexHom κ C C).ι).1
    rw [Category.assoc, Category.assoc,
      show eComp SSet.{u + 2} (ForgetEnrichment.of SSet.{u + 2} C : CatRexCat κ)
        (ForgetEnrichment.of SSet.{u + 2} D) (ForgetEnrichment.of SSet.{u + 2} C) ≫
        (catRexHom κ C C).ι =
        ((catRexHom κ C D).ι ⊗ₘ (catRexHom κ D C).ι) ≫ eComp SSet.{u + 2} C.1 D.1 C.1 from
        Subcomplex.lift_ι _ (range_eComp_le_catRexHom κ C D C),
      ← Category.assoc (_ ⊗ₘ _),
      MonoidalCategory.tensorHom_comp_tensorHom, hUnit fV, hUnit gV, hUnit fgV]
    have hfPt : (SSet.unitHomEquiv (C.1 ⟶[SSet.{u + 2}] D.1)).symm fV.val =
        catInfinity.homPointEquiv C.1 D.1 f := by
      change (SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv C.1 D.1).symm f) = _
      unfold catInfinity.homVertexEquiv; simp
    have hgPt : (SSet.unitHomEquiv (D.1 ⟶[SSet.{u + 2}] C.1)).symm gV.val =
        catInfinity.homPointEquiv D.1 C.1 g := by
      change (SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv D.1 C.1).symm g) = _
      unfold catInfinity.homVertexEquiv; simp
    have hfgPt : (SSet.unitHomEquiv (C.1 ⟶[SSet.{u + 2}] C.1)).symm fgV.val =
        catInfinity.homPointEquiv C.1 C.1 (f ≫ g) := by
      change (SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv C.1 C.1).symm (f ≫ g)) = _
      unfold catInfinity.homVertexEquiv; simp
    rw [hfPt, hgPt, hfgPt, catInfinity.homPointEquiv_comp f g]
  have hCompGF : (gHom ≫ fHom) = (eHomEquiv SSet.{u + 2}).symm ((SSet.unitHomEquiv _).symm gfV) := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply (cancel_mono (catRexHom κ D D).ι).1
    rw [Category.assoc, Category.assoc,
      show eComp SSet.{u + 2} (ForgetEnrichment.of SSet.{u + 2} D : CatRexCat κ)
        (ForgetEnrichment.of SSet.{u + 2} C) (ForgetEnrichment.of SSet.{u + 2} D) ≫
        (catRexHom κ D D).ι =
        ((catRexHom κ D C).ι ⊗ₘ (catRexHom κ C D).ι) ≫ eComp SSet.{u + 2} D.1 C.1 D.1 from
        Subcomplex.lift_ι _ (range_eComp_le_catRexHom κ D C D),
      ← Category.assoc (_ ⊗ₘ _),
      MonoidalCategory.tensorHom_comp_tensorHom, hUnit gV, hUnit fV, hUnit gfV]
    have hgPt : (SSet.unitHomEquiv (D.1 ⟶[SSet.{u + 2}] C.1)).symm gV.val =
        catInfinity.homPointEquiv D.1 C.1 g := by
      change (SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv D.1 C.1).symm g) = _
      unfold catInfinity.homVertexEquiv; simp
    have hfPt : (SSet.unitHomEquiv (C.1 ⟶[SSet.{u + 2}] D.1)).symm fV.val =
        catInfinity.homPointEquiv C.1 D.1 f := by
      change (SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv C.1 D.1).symm f) = _
      unfold catInfinity.homVertexEquiv; simp
    have hgfPt : (SSet.unitHomEquiv (D.1 ⟶[SSet.{u + 2}] D.1)).symm gfV.val =
        catInfinity.homPointEquiv D.1 D.1 (g ≫ f) := by
      change (SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv D.1 D.1).symm (g ≫ f)) = _
      unfold catInfinity.homVertexEquiv; simp
    rw [hgPt, hfPt, hgfPt, catInfinity.homPointEquiv_comp g f]
  have hIdC : (𝟙 (ForgetEnrichment.of SSet.{u + 2} C : CatRexCat κ)) =
      (eHomEquiv SSet.{u + 2}).symm ((SSet.unitHomEquiv _).symm idCV) := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_id]
    apply (cancel_mono (catRexHom κ C C).ι).1
    rw [show eId SSet.{u + 2} (ForgetEnrichment.of SSet.{u + 2} C : CatRexCat κ) ≫
        (catRexHom κ C C).ι = eId SSet.{u + 2} C.1 from
          Subcomplex.lift_ι _ (range_eId_le_catRexHom κ C),
      hUnit idCV, ← catInfinity.homPointEquiv_id C.1]
    change catInfinity.homPointEquiv C.1 C.1 (𝟙 C.1.1) =
      (SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv C.1 C.1).symm (𝟙 C.1.1))
    unfold catInfinity.homVertexEquiv; simp
  have hIdD : (𝟙 (ForgetEnrichment.of SSet.{u + 2} D : CatRexCat κ)) =
      (eHomEquiv SSet.{u + 2}).symm ((SSet.unitHomEquiv _).symm idDV) := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_id]
    apply (cancel_mono (catRexHom κ D D).ι).1
    rw [show eId SSet.{u + 2} (ForgetEnrichment.of SSet.{u + 2} D : CatRexCat κ) ≫
        (catRexHom κ D D).ι = eId SSet.{u + 2} D.1 from
          Subcomplex.lift_ι _ (range_eId_le_catRexHom κ D),
      hUnit idDV, ← catInfinity.homPointEquiv_id D.1]
    change catInfinity.homPointEquiv D.1 D.1 (𝟙 D.1.1) =
      (SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv D.1 D.1).symm (𝟙 D.1.1))
    unfold catInfinity.homVertexEquiv; simp
  rw [← simplicialNerveVertexEquiv_symm_catRex_eq κ C,
    ← simplicialNerveVertexEquiv_symm_catRex_eq κ D]
  let F := toSimplicialNerveHomotopyCategory (CatRexCat κ)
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
      simpa only [simplicialHomVertex, Equiv.apply_symm_apply] using
        (hEdge (preservesColimitsIndexedBy_comp hfPres hgPres)
          (PreservesColimitsIndexedBy.id _ _)
          ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgf)).some
    inv_hom_id := by
      change F.map gHom ≫ F.map fHom = 𝟙 (F.obj (ForgetEnrichment.of SSet.{u + 2} D))
      rw [← F.map_comp, ← F.map_id]
      change HomotopyCategory.homMk (nerveEdgeOfHom (gHom ≫ fHom)) =
        HomotopyCategory.homMk (nerveEdgeOfHom (𝟙 _))
      apply homMk_nerveEdgeOfHom_eq
      rw [hCompGF, hIdD]
      simpa only [simplicialHomVertex, Equiv.apply_symm_apply] using
        (hEdge (preservesColimitsIndexedBy_comp hgPres hfPres)
          (PreservesColimitsIndexedBy.id _ _)
          ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfg)).some }⟩

/-- The compact-objects functor `θ : Pr^L_κ ⟶ catRexIdem κ` is a categorical equivalence
(HTT Proposition 5.5.7.8). -/
theorem categoricalEquivalences_prLKappaCompactToIdem (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    categoricalEquivalences (prLKappaCompactToIdem κ hκ) := by
  let : (prLKappa κ).Quasicategory := prLKappa_quasicategory κ
  let : (catRex κ).Quasicategory := catRex_quasicategory κ
  let : (catRexIdem κ : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  have hFF : SimplicialMap.IsFullyFaithful (prLKappaCompactToIdem κ hκ) := by
    have hComp : SimplicialMap.IsFullyFaithful (prLKappaCompactToIdem κ hκ ≫ (catRexIdem κ).ι) := by
      rw [prLKappaCompactToIdem_ι]
      exact isFullyFaithful_prLKappaCompactFunctor κ hκ
    have hι := isFullyFaithful_fullSubcategory_ι (catRexIdemProp κ)
    rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hComp hι ⊢
    intro x y
    have h1 := hComp x y
    have h2 := hι ((prLKappaCompactToIdem κ hκ).app (op ⦋0⦌) x)
      ((prLKappaCompactToIdem κ hκ).app (op ⦋0⦌) y)
    have hEq := RightMappingComparison.realizedHomMap_comp
      coherentRealization coherentRealizationObjectsIso
      (rfl : prLKappaCompactToIdem κ hκ ≫ (catRexIdem κ).ι = _)
      (x := x) (y := y) rfl rfl rfl rfl rfl rfl
    rw [← hEq, CategoryTheory.Functor.map_comp] at h1
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h2 h1
  have hEss : SimplicialMap.IsEssentiallySurjective (prLKappaCompactToIdem κ hκ) := by
    refine ⟨fun Y₀ ↦ ?_⟩
    obtain ⟨Y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective Y₀
    let D : CatRexObject.{u} κ := coherentNerveVertexEquiv (catRexSimplicial κ) Y.val
    have hDIdem : IsIdempotentComplete D.1.1 := (mem_fullSubcategory_obj_zero _ Y.val).1 Y.property
    let : D.1.1.Quasicategory := D.1.2
    obtain ⟨D₀, _, e, he⟩ :=
      isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.1 D.2.1
    let U := (SSet.uliftFunctor.{u + 1, u}).obj D₀
    let : U.Quasicategory := (quasicategory_ulift_iff D₀).2 inferInstance
    obtain ⟨eInv, he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
    have heInv : categoricalEquivalences eInv :=
      (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, he2, he1⟩
    have hD₀Closed : IsKappaClosed D₀ κ :=
      isKappaClosed_ulift_iff.1 (D.2.2.of_categoricalEquivalences heInv)
    have hUIdem : IsIdempotentComplete U :=
      isIdempotentComplete_of_categoricalEquivalences heInv hDIdem
    let I : PrLKappaObject.{u} κ := indObjectsPrLKappa hD₀Closed
    have hJ : categoricalEquivalences (indYonedaToCompact D₀ hκ) :=
      (isIdempotentCompletion_indYonedaToCompact D₀ hκ).categoricalEquivalences_of_isIdempotentComplete hUIdem
    obtain ⟨jInv, hj1, hj2⟩ := (categoricalEquivalences_iff_exists_inverse (indYonedaToCompact D₀ hκ)).1 hJ
    have hjInv : categoricalEquivalences jInv :=
      (categoricalEquivalences_iff_exists_inverse jInv).2 ⟨indYonedaToCompact D₀ hκ, hj2, hj1⟩
    have hIsoAmb : Nonempty
        (HomotopyCategory.mk ((coherentNerveVertexEquiv (catRexSimplicial κ)).symm
            (prLKappaCompactObject κ hκ I)) ≅
          HomotopyCategory.mk ((coherentNerveVertexEquiv (catRexSimplicial κ)).symm D)) :=
      catRex_homotopyIso_of_categoricalEquivalences (jInv ≫ e)
        (categoricalEquivalences.comp_mem _ _ hjInv he)
    let x : (prLKappa κ) _⦋0⦌ := (coherentNerveVertexEquiv (prLKappaSimplicial κ)).symm I
    have hFx : (catRexIdem κ).ι.app (op ⦋0⦌) ((prLKappaCompactToIdem κ hκ).app (op ⦋0⦌) x) =
        (coherentNerveVertexEquiv (catRexSimplicial κ)).symm (prLKappaCompactObject κ hκ I) := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (prLKappaCompactToIdem_ι κ hκ) (op ⦋0⦌)) x
      change (catRexIdem κ).ι.app (op ⦋0⦌) ((prLKappaCompactToIdem κ hκ).app (op ⦋0⦌) x) =
        (prLKappaCompactFunctor κ hκ).app (op ⦋0⦌) x at h1
      rw [h1]
      apply (coherentNerveVertexEquiv (catRexSimplicial κ)).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_prLKappaCompactFunctor,
        Equiv.apply_symm_apply]
    have hYval : (coherentNerveVertexEquiv (catRexSimplicial κ)).symm D = Y.val :=
      Equiv.symm_apply_apply _ _
    have hFull := (isFullyFaithful_fullSubcategory_ι (catRexIdemProp κ)).ordinary.some
    obtain ⟨iso⟩ := hIsoAmb
    have hIso' : (SSet.mapHomotopyCategory (catRexIdem κ).ι).obj
          (HomotopyCategory.mk ((prLKappaCompactToIdem κ hκ).app (op ⦋0⦌) x)) ≅
        (SSet.mapHomotopyCategory (catRexIdem κ).ι).obj (HomotopyCategory.mk Y) :=
      eqToIso (congrArg HomotopyCategory.mk hFx) ≪≫ iso ≪≫ eqToIso (congrArg HomotopyCategory.mk hYval)
    exact ⟨HomotopyCategory.mk x, ⟨hFull.preimageIso hIso'⟩⟩
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hFF, hEss⟩)

/-! ### Section 4: Reflective localization `catRexIdem ⊆ catRex` via HTT Proposition 5.2.7.8 -/

/-- Precomposition on `Fun^{Rex(κ)}(-, E)` along a `κ`-small-colimit-preserving functor `f : C ⟶ D`. -/
private def preRex (κ : Cardinal.{u}) {C D : SSet.{u + 1}} (f : C ⟶ D)
    (hf : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) f) (E : SSet.{u + 1}) :
    (rexFunctorCategory κ D E : SSet.{u + 1}) ⟶ (rexFunctorCategory κ C E : SSet.{u + 1}) :=
  Subcomplex.lift ((rexFunctorCategory κ D E).ι ≫ (pre f).app E)
    (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
      change PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
        ((functionSpaceVertexEquiv C E).symm (((pre f).app E).app (op ⦋0⦌) v.val))
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv D E) v.val,
        functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      exact preservesColimitsIndexedBy_comp hf ((mem_fullSubcategory_obj_zero _ v.val).1 v.property))

private theorem preRex_ι (κ : Cardinal.{u}) {C D : SSet.{u + 1}} (f : C ⟶ D)
    (hf : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) f) (E : SSet.{u + 1}) :
    preRex κ f hf E ≫ (rexFunctorCategory κ C E).ι =
      (rexFunctorCategory κ D E).ι ≫ (pre f).app E :=
  Subcomplex.lift_ι _ _

/-- Enriched precomposition in `catRexSimplicial` corresponds under `catRexHomIso` to lifted
equivalence-core precomposition `preRex`. -/
private theorem eHomWhiskerRight_catRex_eq (κ : Cardinal.{u})
    {C D : CatRexObject.{u} κ} (f₀ : C.1.1 ⟶ D.1.1)
    (hf₀ : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) f₀)
    (E : CatRexObject.{u} κ) :
    letI := catRexEnrichedCategory κ
    let f : (ForgetEnrichment.of SSet.{u + 2} C : CatRexCat κ) ⟶
        ForgetEnrichment.of SSet.{u + 2} D :=
      (eHomEquiv SSet.{u + 2}).symm ((SSet.unitHomEquiv _).symm
        ⟨(catInfinity.homVertexEquiv C.1 D.1).symm f₀,
          (mem_catRexHom_zero κ C D _).2 (by rwa [Equiv.apply_symm_apply])⟩)
    eHomWhiskerRight SSet.{u + 2} f (ForgetEnrichment.of SSet.{u + 2} E) =
      (catRexHomIso κ D E).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCoreMap (preRex κ f₀ hf₀ E.1.1)) ≫
        (catRexHomIso κ C E).inv := by
  let := catRexEnrichedCategory κ
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let : E.1.1.Quasicategory := E.1.2
  intro f
  apply (cancel_mono (catRexHom κ C E).ι).1
  apply (cancel_mono (catInfinity.homInclusion C.1 E.1)).1
  have hfι : eHomEquiv SSet.{u + 2} f ≫ (catRexHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1 =
      curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀) := by
    have h1 : eHomEquiv SSet.{u + 2} f ≫ (catRexHom κ C D).ι =
        catInfinity.homPointEquiv C.1 D.1 f₀ := by
      dsimp only [f]
      rw [Equiv.apply_symm_apply]
      apply (SSet.unitHomEquiv _).injective
      change ((catRexHom κ C D).ι.app (op ⦋0⦌) (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm _))) =
        SSet.unitHomEquiv _ (catInfinity.homPointEquiv C.1 D.1 f₀)
      rw [Equiv.apply_symm_apply]
      change (catInfinity.homVertexEquiv C.1 D.1).symm f₀ = _
      unfold catInfinity.homVertexEquiv
      simp
    rw [← Category.assoc, h1, catInfinity.homPointEquiv_homInclusion]
  have hLHS : eHomWhiskerRight SSet.{u + 2} f (ForgetEnrichment.of SSet.{u + 2} E) ≫
      (catRexHom κ C E).ι ≫ catInfinity.homInclusion C.1 E.1 =
      ((catRexHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1) ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀)).app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj E.1.1) := by
    change ((λ_ _).inv ≫ (eHomEquiv SSet.{u + 2} f ▷ _) ≫
        Subcomplex.lift (((catRexHom κ C D).ι ⊗ₘ (catRexHom κ D E).ι) ≫
          eComp SSet.{u + 2} C.1 D.1 E.1) (range_eComp_le_catRexHom κ C D E)) ≫
        (catRexHom κ C E).ι ≫ catInfinity.homInclusion C.1 E.1 = _
    have hStep : (eHomEquiv SSet.{u + 2} f ▷ (catRexHom κ D E : SSet.{u + 2})) ≫
        ((catRexHom κ C D).ι ⊗ₘ (catRexHom κ D E).ι) ≫
        (catInfinity.homInclusion C.1 D.1 ⊗ₘ catInfinity.homInclusion D.1 E.1) =
        curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀) ⊗ₘ
          ((catRexHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom,
        MonoidalCategory.tensorHom_def (f := (catRexHom κ C D).ι ≫ catInfinity.homInclusion C.1 D.1),
        ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hfι, MonoidalCategory.tensorHom_def]
    rw [Category.assoc, Category.assoc, ← Category.assoc (Subcomplex.lift _ _), Subcomplex.lift_ι,
      Category.assoc, Category.assoc, catInfinity.eComp_homInclusion,
      ← Category.assoc (eHomEquiv SSet.{u + 2} f ▷ _),
      ← Category.assoc ((eHomEquiv SSet.{u + 2} f ▷ _) ≫ _),
      Category.assoc (eHomEquiv SSet.{u + 2} f ▷ _), hStep]
    apply MonoidalClosed.uncurry_injective
    rw [← Category.assoc (catRexHom κ D E).ι,
      MonoidalClosed.uncurry_natural_left ((catRexHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1),
      MonoidalClosed.uncurry_pre,
      MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_natural_left, uncurry_tensorHom_comp]
    have hCur : uncurry (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀)) =
        (ρ_ _).hom ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map f₀ := by
      unfold curry'
      rw [MonoidalClosed.uncurry_curry]
    have hTri : (catInfinity.lift C.1 ◁ (λ_ (catRexHom κ D E : SSet.{u + 2})).inv) ≫
        (α_ (catInfinity.lift C.1) (𝟙_ SSet.{u + 2}) (catRexHom κ D E : SSet.{u + 2})).inv ≫
        ((ρ_ (catInfinity.lift C.1)).hom ▷ (catRexHom κ D E : SSet.{u + 2})) = 𝟙 _ := by
      have hTri' : (α_ (catInfinity.lift C.1) (𝟙_ SSet.{u + 2}) (catRexHom κ D E : SSet.{u + 2})).inv ≫
          ((ρ_ (catInfinity.lift C.1)).hom ▷ (catRexHom κ D E : SSet.{u + 2})) =
          catInfinity.lift C.1 ◁ (λ_ (catRexHom κ D E : SSet.{u + 2})).hom :=
        (Iso.inv_comp_eq _).2
          (MonoidalCategory.triangle (catInfinity.lift C.1) (catRexHom κ D E : SSet.{u + 2})).symm
      rw [hTri', ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
    rw [hCur, MonoidalCategory.comp_whiskerRight_assoc]
    calc (catInfinity.lift C.1 ◁ (λ_ (catRexHom κ D E : SSet.{u + 2})).inv) ≫
          (α_ (catInfinity.lift C.1) (𝟙_ SSet.{u + 2}) (catRexHom κ D E : SSet.{u + 2})).inv ≫
          ((ρ_ (catInfinity.lift C.1)).hom ▷ (catRexHom κ D E : SSet.{u + 2})) ≫
          ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀ ▷ (catRexHom κ D E : SSet.{u + 2})) ≫
          uncurry ((catRexHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1)
        = ((catInfinity.lift C.1 ◁ (λ_ (catRexHom κ D E : SSet.{u + 2})).inv) ≫
            (α_ (catInfinity.lift C.1) (𝟙_ SSet.{u + 2}) (catRexHom κ D E : SSet.{u + 2})).inv ≫
            ((ρ_ (catInfinity.lift C.1)).hom ▷ (catRexHom κ D E : SSet.{u + 2}))) ≫
          ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀ ▷ (catRexHom κ D E : SSet.{u + 2})) ≫
          uncurry ((catRexHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1) := by
            simp only [Category.assoc]
      _ = _ := by rw [hTri, Category.id_comp]
  have hRHS : ((catRexHomIso κ D E).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (preRex κ f₀ hf₀ E.1.1)) ≫
      (catRexHomIso κ C E).inv) ≫ (catRexHom κ C E).ι ≫ catInfinity.homInclusion C.1 E.1 =
      ((catRexHom κ D E).ι ≫ catInfinity.homInclusion D.1 E.1) ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀)).app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj E.1.1) := by
    rw [← catInfinity.homIsoULiftEquivalenceCore_hom_comp C.1 E.1,
      ← catInfinity.homIsoULiftEquivalenceCore_hom_comp D.1 E.1]
    simp only [Category.assoc]
    rw [← catRexHomIso_hom_comp_assoc, Iso.inv_hom_id_assoc]
    have hL : (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCoreMap (preRex κ f₀ hf₀ E.1.1)) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCoreMap (rexFunctorCategory κ C.1.1 E.1.1).ι) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom C.1.1).obj E.1.1)).ι =
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCore (rexFunctorCategory κ D.1.1 E.1.1 : SSet.{u + 1})).ι ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (preRex κ f₀ hf₀ E.1.1 ≫ (rexFunctorCategory κ C.1.1 E.1.1).ι) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp, equivalenceCoreMap_ι,
        ← Category.assoc, equivalenceCoreMap_ι, Category.assoc]
    have hMid : (catRexHomIso κ D E).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCore (rexFunctorCategory κ D.1.1 E.1.1 : SSet.{u + 1})).ι ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (rexFunctorCategory κ D.1.1 E.1.1).ι =
        (catRexHom κ D E).ι ≫ (catInfinity.homIsoULiftEquivalenceCore D.1 E.1).hom ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom D.1.1).obj E.1.1)).ι := by
      rw [← CategoryTheory.Functor.map_comp, ← equivalenceCoreMap_ι,
        CategoryTheory.Functor.map_comp, ← Category.assoc, catRexHomIso_hom_comp, Category.assoc]
    calc (catRexHomIso κ D E).hom ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (preRex κ f₀ hf₀ E.1.1)) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map
            (equivalenceCoreMap (rexFunctorCategory κ C.1.1 E.1.1).ι) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom C.1.1).obj E.1.1)).ι ≫
          simplicialULiftExpComparison.{u + 1, u + 2} C.1.1 E.1.1
        = (catRexHomIso κ D E).hom ≫
          ((SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (preRex κ f₀ hf₀ E.1.1)) ≫
            (SSet.uliftFunctor.{u + 2, u + 1}).map
              (equivalenceCoreMap (rexFunctorCategory κ C.1.1 E.1.1).ι) ≫
            (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom C.1.1).obj E.1.1)).ι) ≫
          simplicialULiftExpComparison.{u + 1, u + 2} C.1.1 E.1.1 := by simp only [Category.assoc]
      _ = ((catRexHomIso κ D E).hom ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map
            (equivalenceCore (rexFunctorCategory κ D.1.1 E.1.1 : SSet.{u + 1})).ι ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (rexFunctorCategory κ D.1.1 E.1.1).ι) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map ((pre f₀).app E.1.1) ≫
          simplicialULiftExpComparison.{u + 1, u + 2} C.1.1 E.1.1 := by
          rw [hL, preRex_ι, CategoryTheory.Functor.map_comp]; simp only [Category.assoc]
      _ = _ := by
          rw [hMid, simplicialULiftExpComparison_pre]; simp only [Category.assoc]
  exact hLHS.trans hRHS.symm

/-- Every idempotent completion `f₀ : C ⟶ D` between objects of `Cat_∞^{Rex(κ)}` yields a
`catRexIdem`-localization morphism in `Cat_∞^{Rex(κ)}`. -/
private theorem isLocalizationMorphism_catRexIdem_of_isIdempotentCompletion {κ : Cardinal.{u}}
    {C D : CatRexObject.{u} κ} (f₀ : C.1.1 ⟶ D.1.1)
    (hfIC : IsIdempotentCompletion f₀) :
    letI := catRexEnrichedCategory κ
    let hf₀ : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) f₀ :=
      letI : C.1.1.Quasicategory := C.1.2
      letI : D.1.1.Quasicategory := D.1.2
      (IsIdempotentCompletion.isKappaClosed_and_preserves C.2.1 C.2.2 hfIC).2
    let f : (ForgetEnrichment.of SSet.{u + 2} C : CatRexCat κ) ⟶
        ForgetEnrichment.of SSet.{u + 2} D :=
      (eHomEquiv SSet.{u + 2}).symm ((SSet.unitHomEquiv _).symm
        ⟨(catInfinity.homVertexEquiv C.1 D.1).symm f₀,
          (mem_catRexHom_zero κ C D _).2 (by rwa [Equiv.apply_symm_apply])⟩)
    let eEdge : (Δ[1] : SSet.{u + 2}) ⟶ catRex κ := SSet.yonedaEquiv.symm (nerveEdgeOfHom f).edge
    eEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (coherentNerveVertexEquiv (catRexSimplicial κ)).symm C ∧
    eEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (coherentNerveVertexEquiv (catRexSimplicial κ)).symm D ∧
    IsLocalizationMorphism (catRexIdemProp κ) eEdge := by
  let := catRexEnrichedCategory κ
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let : (catRex κ).Quasicategory := catRex_quasicategory κ
  intro hf₀ f eEdge
  have hSrc : eEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (coherentNerveVertexEquiv (catRexSimplicial κ)).symm C := by
    have h1 := congrArg SSet.yonedaEquiv (nerveEdgeOfHom f).δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at h1
    exact h1.trans (simplicialNerveVertexEquiv_symm_catRex_eq κ C)
  have hTgt : eEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (coherentNerveVertexEquiv (catRexSimplicial κ)).symm D := by
    have h1 := congrArg SSet.yonedaEquiv (nerveEdgeOfHom f).δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at h1
    exact h1.trans (simplicialNerveVertexEquiv_symm_catRex_eq κ D)
  refine ⟨hSrc, hTgt, ?_⟩
  rw [isLocalizationMorphism_iff_isIso_precompose_edge (catRexIdemProp κ) (nerveEdgeOfHom f)]
  refine ⟨?_, ?_⟩
  · change IsIdempotentComplete
      (coherentNerveVertexEquiv (catRexSimplicial κ)
        ((simplicialNerveVertexEquiv (CatRexCat κ)).symm (ForgetEnrichment.of SSet.{u + 2} D))).1.1
    rw [simplicialNerveVertexEquiv_symm_catRex_eq κ D, Equiv.apply_symm_apply]
    exact hfIC.isIdempotentComplete
  · intro z hz
    have hKan : ∀ a b : CatRexCat κ, (a ⟶[SSet.{u + 2}] b).KanComplex := kanComplex_catRexHom κ
    have hPre := isIso_homotopyHomPrecompose_iff_eHomWhiskerRight hKan (nerveEdgeOfHom f) z
    rw [homOfNerveEdge_nerveEdgeOfHom] at hPre
    refine hPre.2 ?_
    let E : CatRexObject.{u} κ := simplicialNerveVertexEquiv (CatRexCat κ) z
    have hEIdem : IsIdempotentComplete E.1.1 := by
      have h1 : IsIdempotentComplete (coherentNerveVertexEquiv (catRexSimplicial κ) z).1.1 := hz
      rwa [coherentNerveVertexEquiv_catRex_eq κ z] at h1
    let : E.1.1.Quasicategory := E.1.2
    let : ((ihom D.1.1).obj E.1.1).Quasicategory := functorSimplicialSet_quasicategory D.1.1 E.1.1
    let : ((ihom C.1.1).obj E.1.1).Quasicategory := functorSimplicialSet_quasicategory C.1.1 E.1.1
    let : (rexFunctorCategory κ D.1.1 E.1.1 : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let : (rexFunctorCategory κ C.1.1 E.1.1 : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have hCatPre : categoricalEquivalences (preRex κ f₀ hf₀ E.1.1) :=
      categoricalEquivalences_preRex_of_isIdempotentCompletion C.2.1 C.2.2 hfIC E.2.1 hEIdem E.2.2
    have hCorePre : HasSimplicialHomotopyInverse (equivalenceCoreMap (preRex κ f₀ hf₀ E.1.1)) :=
      hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hCatPre
    have hULiftPre : simplicialGeometricWeakEquivalences
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCoreMap (preRex κ f₀ hf₀ E.1.1))) :=
      (simplicialGeometricWeakEquivalences_ulift_iff _).2
        (simplicialGeometricWeakEquivalences_of_homotopyInverse hCorePre)
    change simplicialGeometricWeakEquivalences
      (eHomWhiskerRight SSet.{u + 2} f (ForgetEnrichment.of SSet.{u + 2} E))
    rw [eHomWhiskerRight_catRex_eq κ f₀ hf₀ E]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hULiftPre
        (simplicialGeometricWeakEquivalences.of_isIso _))

/-- **Reflectivity of `catRexIdem ⊆ Cat_∞^{Rex(κ)}`**: every essentially `u`-small `κ`-closed
`∞`-category has a `catRexIdem`-localization (its idempotent completion `Ind_κ(C₀)^κ`), so
`catRexIdem` is a reflective subcategory of `Cat_∞^{Rex(κ)}` by HTT Proposition 5.2.7.8. -/
theorem isReflectiveSubcategory_catRexIdem (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    IsReflectiveSubcategory (catRexIdemProp κ) := by
  let : (catRex κ).Quasicategory := catRex_quasicategory κ
  apply isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism
  intro c
  let C : CatRexObject.{u} κ := coherentNerveVertexEquiv (catRexSimplicial κ) c
  let : C.1.1.Quasicategory := C.1.2
  obtain ⟨C₀, _, e, he⟩ :=
    isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.1 C.2.1
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C₀
  let : U.Quasicategory := (quasicategory_ulift_iff C₀).2 inferInstance
  obtain ⟨eInv, he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have heInv : categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, he2, he1⟩
  have hC₀ : IsKappaClosed C₀ κ :=
    isKappaClosed_ulift_iff.1 (C.2.2.of_categoricalEquivalences heInv)
  let D : CatRexObject.{u} κ := prLKappaCompactObject κ hκ (indObjectsPrLKappa hC₀)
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
  obtain ⟨hSrc, _, hLoc⟩ :=
    isLocalizationMorphism_catRexIdem_of_isIdempotentCompletion (C := C) (D := D)
      (eInv ≫ indYonedaToCompact C₀ hκ) hfIC
  exact ⟨_, hSrc.trans (Equiv.symm_apply_apply _ c), hLoc⟩

/-! ### Section 5: `Ind_κ : Cat_∞^{Rex(κ)} ⟶ Pr^L_κ` and HTT Proposition 5.5.7.10 -/

/-- A chosen left adjoint `catRex κ ⟶ catRexIdem κ` to the inclusion of idempotent-complete
objects. -/
def catRexIdemLocalization (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    catRex κ ⟶ (catRexIdem κ : SSet.{u + 2}) :=
  (isReflectiveSubcategory_catRexIdem κ hκ).choose

theorem isQuasicategoryLeftAdjoint_catRexIdemLocalization (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    IsQuasicategoryLeftAdjoint (catRexIdemLocalization κ hκ) (catRexIdem κ).ι :=
  (isReflectiveSubcategory_catRexIdem κ hκ).choose_spec

/-- A chosen homotopy inverse `(catRexIdem κ) ⟶ Pr^L_κ` to the categorical equivalence
`prLKappaCompactToIdem κ hκ`. -/
def prLKappaCompactToIdemInv (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    (catRexIdem κ : SSet.{u + 2}) ⟶ prLKappa κ :=
  letI : (prLKappa κ).Quasicategory := prLKappa_quasicategory κ
  letI : (catRex κ).Quasicategory := catRex_quasicategory κ
  letI : (catRexIdem κ : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  ((categoricalEquivalences_iff_exists_inverse (prLKappaCompactToIdem κ hκ)).1
    (categoricalEquivalences_prLKappaCompactToIdem κ hκ)).choose

theorem areHomotopic_prLKappaCompactToIdem_comp_inv (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    AreHomotopic (prLKappaCompactToIdem κ hκ ≫ prLKappaCompactToIdemInv κ hκ) (𝟙 (prLKappa κ)) :=
  let : (prLKappa κ).Quasicategory := prLKappa_quasicategory κ
  let : (catRex κ).Quasicategory := catRex_quasicategory κ
  let : (catRexIdem κ : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    ((categoricalEquivalences_iff_exists_inverse (prLKappaCompactToIdem κ hκ)).1
      (categoricalEquivalences_prLKappaCompactToIdem κ hκ)).choose_spec.1

theorem areHomotopic_inv_comp_prLKappaCompactToIdem (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    AreHomotopic (prLKappaCompactToIdemInv κ hκ ≫ prLKappaCompactToIdem κ hκ)
      (𝟙 (catRexIdem κ : SSet.{u + 2})) :=
  let : (prLKappa κ).Quasicategory := prLKappa_quasicategory κ
  let : (catRex κ).Quasicategory := catRex_quasicategory κ
  let : (catRexIdem κ : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    ((categoricalEquivalences_iff_exists_inverse (prLKappaCompactToIdem κ hκ)).1
      (categoricalEquivalences_prLKappaCompactToIdem κ hκ)).choose_spec.2

/-- The functor `Ind_κ : Cat_∞^{Rex(κ)} ⟶ Pr^L_κ` of **HTT Proposition 5.5.7.10**: the reflective
localization `Cat_∞^{Rex(κ)} ⟶ catRexIdem` followed by the inverse of `θ : Pr^L_κ ≃ catRexIdem`. -/
def indKappaRexFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    catRex κ ⟶ prLKappa κ :=
  catRexIdemLocalization κ hκ ≫ prLKappaCompactToIdemInv κ hκ

/-- `Ind_κ : Cat_∞^{Rex(κ)} ⟶ Pr^L_κ` is left adjoint to the compact-objects functor
`θ : Pr^L_κ ⟶ Cat_∞^{Rex(κ)}`. -/
theorem isQuasicategoryLeftAdjoint_indKappaRexFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    IsQuasicategoryLeftAdjoint (indKappaRexFunctor κ hκ) (prLKappaCompactFunctor κ hκ) := by
  let : (prLKappa κ).Quasicategory := prLKappa_quasicategory κ
  let : (catRex κ).Quasicategory := catRex_quasicategory κ
  let : (catRexIdem κ : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  refine (isQuasicategoryLeftAdjoint_catRexIdemLocalization κ hκ).of_categoricalEquivalences
    (a := 𝟙 (catRex κ)) (b := prLKappaCompactToIdem κ hκ)
    (categoricalEquivalences.id_mem _)
    (categoricalEquivalences_prLKappaCompactToIdem κ hκ) ?_ ?_
  · dsimp only [indKappaRexFunctor]
    rw [Category.id_comp, Category.assoc]
    simpa only [Category.comp_id] using
      (areHomotopic_inv_comp_prLKappaCompactToIdem κ hκ).comp_left (catRexIdemLocalization κ hκ)
  · rw [Category.comp_id, prLKappaCompactToIdem_ι]
    exact AreHomotopic.refl _

/-- **HTT Proposition 5.5.7.10 (part 1)**: `Ind_κ : Cat_∞^{Rex(κ)} ⟶ Pr^L_κ` is a localization
functor (having the fully faithful compact-objects functor `θ : Pr^L_κ ⟶ Cat_∞^{Rex(κ)}` as
right adjoint). -/
theorem isLocalizationFunctor_indKappaRexFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    IsLocalizationFunctor (indKappaRexFunctor κ hκ) :=
  ⟨prLKappaCompactFunctor κ hκ,
    isQuasicategoryLeftAdjoint_indKappaRexFunctor κ hκ,
    isFullyFaithful_prLKappaCompactFunctor κ hκ⟩

/-- On every object `C ∈ Cat_∞^{Rex(κ)}` represented by a small `κ`-closed model `C₀ ≃ C`, the
value `Ind_κ(C)` is equivalent in `h(Pr^L_κ)` to `Ind_κ(C₀)`. -/
theorem indKappaRexFunctor_obj_iso_indObjects {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (C : CatRexObject.{u} κ) {C₀ : SSet.{u}} [C₀.Quasicategory] (hC₀ : IsKappaClosed C₀ κ)
    (e : (SSet.uliftFunctor.{u + 1, u}).obj C₀ ⟶ C.1.1) (he : categoricalEquivalences e) :
    Nonempty
      (HomotopyCategory.mk ((indKappaRexFunctor κ hκ).app (op ⦋0⦌)
          ((coherentNerveVertexEquiv (catRexSimplicial κ)).symm C)) ≅
        HomotopyCategory.mk ((coherentNerveVertexEquiv (prLKappaSimplicial κ)).symm
          (indObjectsPrLKappa hC₀))) := by
  let := catRexEnrichedCategory κ
  let : (prLKappa κ).Quasicategory := prLKappa_quasicategory κ
  let : (catRex κ).Quasicategory := catRex_quasicategory κ
  let : C.1.1.Quasicategory := C.1.2
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C₀
  let : U.Quasicategory := (quasicategory_ulift_iff C₀).2 inferInstance
  obtain ⟨eInv, he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have heInv : categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, he2, he1⟩
  let I : PrLKappaObject.{u} κ := indObjectsPrLKappa hC₀
  let D : CatRexObject.{u} κ := prLKappaCompactObject κ hκ I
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
  have hf₀ : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) f₀ :=
    (IsIdempotentCompletion.isKappaClosed_and_preserves C.2.1 C.2.2 hfIC).2
  let fHom : (ForgetEnrichment.of SSet.{u + 2} C : CatRexCat κ) ⟶
      ForgetEnrichment.of SSet.{u + 2} D :=
    (eHomEquiv SSet.{u + 2}).symm ((SSet.unitHomEquiv _).symm
      ⟨(catInfinity.homVertexEquiv C.1 D.1).symm f₀,
        (mem_catRexHom_zero κ C D _).2 (by rwa [Equiv.apply_symm_apply])⟩)
  let cV := (coherentNerveVertexEquiv (catRexSimplicial κ)).symm C
  let dV := (coherentNerveVertexEquiv (catRexSimplicial κ)).symm D
  let iV := (coherentNerveVertexEquiv (prLKappaSimplicial κ)).symm I
  have hθI : (prLKappaCompactFunctor κ hκ).app (op ⦋0⦌) iV = dV := by
    apply (coherentNerveVertexEquiv (catRexSimplicial κ)).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_prLKappaCompactFunctor,
      Equiv.apply_symm_apply]
  let F := SSet.mapHomotopyCategory (indKappaRexFunctor κ hκ)
  let G := SSet.mapHomotopyCategory (prLKappaCompactFunctor κ hκ)
  let fHo : HomotopyCategory.mk cV ⟶ G.obj (HomotopyCategory.mk iV) :=
    eqToHom (congrArg HomotopyCategory.mk (simplicialNerveVertexEquiv_symm_catRex_eq κ C).symm) ≫
      HomotopyCategory.homMk (simplicialNerveEdge fHom) ≫
      eqToHom (congrArg HomotopyCategory.mk ((simplicialNerveVertexEquiv_symm_catRex_eq κ D).trans hθI.symm))
  -- Precomposition with `fHo` is bijective on homotopy-category Homs into every `θ(z)`.
  have hPreBij : ∀ z : (prLKappa κ) _⦋0⦌,
      Function.Bijective fun g : G.obj (HomotopyCategory.mk iV) ⟶ G.obj (HomotopyCategory.mk z) ↦
        fHo ≫ g := by
    intro z
    let z' := (prLKappaCompactFunctor κ hκ).app (op ⦋0⦌) z
    let E : CatRexObject.{u} κ := coherentNerveVertexEquiv (catRexSimplicial κ) z'
    have hEIdem : IsIdempotentComplete E.1.1 := by
      change IsIdempotentComplete (coherentNerveVertexEquiv (catRexSimplicial κ)
        ((prLKappaCompactFunctor κ hκ).app (op ⦋0⦌) z)).1.1
      rw [coherentNerveVertexEquiv_prLKappaCompactFunctor]
      exact isIdempotentComplete_prLKappaCompactObject κ hκ _
    let : E.1.1.Quasicategory := E.1.2
    let : (kappaCompactObjectSubcategory.{u + 1, u, u} (indObjects C₀ κ : SSet.{u + 1}) κ : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let : ((ihom D.1.1).obj E.1.1).Quasicategory := functorSimplicialSet_quasicategory D.1.1 E.1.1
    let : ((ihom (kappaCompactObjectSubcategory.{u + 1, u, u} (indObjects C₀ κ : SSet.{u + 1}) κ : SSet.{u + 1})).obj E.1.1).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    let : ((ihom C.1.1).obj E.1.1).Quasicategory := functorSimplicialSet_quasicategory C.1.1 E.1.1
    let : (rexFunctorCategory κ D.1.1 E.1.1 : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let : (rexFunctorCategory κ (kappaCompactObjectSubcategory.{u + 1, u, u} (indObjects C₀ κ : SSet.{u + 1}) κ : SSet.{u + 1}) E.1.1 : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let : (rexFunctorCategory κ C.1.1 E.1.1 : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have hBijπ₀ : Function.Bijective
        (mapπ₀ (eHomWhiskerRight SSet.{u + 2} fHom (ForgetEnrichment.of SSet.{u + 2} E))) := by
      rw [eHomWhiskerRight_catRex_eq κ f₀ hf₀ E]
      have hFun : mapπ₀ ((catRexHomIso κ D E).hom ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (preRex κ f₀ hf₀ E.1.1)) ≫
          (catRexHomIso κ C E).inv) =
          mapπ₀ (catRexHomIso κ C E).inv ∘
            mapπ₀ ((SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (preRex κ f₀ hf₀ E.1.1))) ∘
            mapπ₀ (catRexHomIso κ D E).hom := by
        funext x
        rw [Function.comp_apply, Function.comp_apply, mapπ₀_comp_apply, mapπ₀_comp_apply]
      rw [hFun]
      have hCore := hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
        (categoricalEquivalences_preRex_of_isIdempotentCompletion C.2.1 C.2.2 hfIC E.2.1 hEIdem E.2.2)
      exact (bijective_mapπ₀_of_iso (catRexHomIso κ C E).symm).comp
        ((bijective_mapπ₀_ulift _ (bijective_mapπ₀_of_homotopyInverse hCore)).comp
          (bijective_mapπ₀_of_iso (catRexHomIso κ D E)))
    let Φ := nerveHomotopyCategoryToComponents (CatRexCat κ)
    let hΦFF : Φ.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful Φ
    have hCompπ₀ (g : (SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} D : CatRexCat κ) :
        SimplicialComponents.ComponentCategory.{u + 2} (CatRexCat κ)) ⟶
        SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} E)) :
        (simplicialHomClassFunctor (CatRexCat κ)).map fHom ≫ g =
          (SimplicialComponents.homEquiv (ForgetEnrichment.of SSet.{u + 2} C : CatRexCat κ)
            (ForgetEnrichment.of SSet.{u + 2} E))
            (mapπ₀ (eHomWhiskerRight SSet.{u + 2} fHom (ForgetEnrichment.of SSet.{u + 2} E))
              ((SimplicialComponents.homEquiv (ForgetEnrichment.of SSet.{u + 2} D : CatRexCat κ)
                (ForgetEnrichment.of SSet.{u + 2} E)).symm g)) := by
      obtain ⟨v, rfl⟩ := SimplicialComponents.homMk_surjective _ _ g
      change SimplicialComponents.homMk _ ≫ SimplicialComponents.homMk v = _
      rw [SimplicialComponents.homMk_comp]
      rfl
    have hBijComp : Function.Bijective fun g :
        (SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} D : CatRexCat κ) :
          SimplicialComponents.ComponentCategory.{u + 2} (CatRexCat κ)) ⟶
          SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} E) ↦
        (simplicialHomClassFunctor (CatRexCat κ)).map fHom ≫ g := by
      have hEq : (fun g ↦ (simplicialHomClassFunctor (CatRexCat κ)).map fHom ≫ g) =
          (SimplicialComponents.homEquiv (ForgetEnrichment.of SSet.{u + 2} C : CatRexCat κ)
            (ForgetEnrichment.of SSet.{u + 2} E)) ∘
            mapπ₀ (eHomWhiskerRight SSet.{u + 2} fHom (ForgetEnrichment.of SSet.{u + 2} E)) ∘
            (SimplicialComponents.homEquiv (ForgetEnrichment.of SSet.{u + 2} D : CatRexCat κ)
              (ForgetEnrichment.of SSet.{u + 2} E)).symm := funext hCompπ₀
      exact hEq.symm ▸ (SimplicialComponents.homEquiv _ _).bijective.comp
        (hBijπ₀.comp (SimplicialComponents.homEquiv _ _).symm.bijective)
    have hVtx (X : CatRexObject.{u} κ) :
        (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} X : CatRexCat κ) : (catRex κ) _⦋0⦌) =
          (coherentNerveVertexEquiv (catRexSimplicial κ)).symm X :=
      simplicialNerveVertexEquiv_symm_catRex_eq κ X
    have hZeq : (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} E : CatRexCat κ) : (catRex κ) _⦋0⦌) = z' :=
      (hVtx E).trans (Equiv.symm_apply_apply _ z')
    have hBijRaw : Function.Bijective fun g :
        HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} D : CatRexCat κ)) ⟶
        HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} E : CatRexCat κ)) ↦
        HomotopyCategory.homMk (simplicialNerveEdge fHom) ≫ g := by
      have hEdgeComp (a : (ForgetEnrichment.of SSet.{u + 2} D : CatRexCat κ) ⟶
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
          (ForgetEnrichment.of SSet.{u + 2} D : CatRexCat κ)
          (ForgetEnrichment.of SSet.{u + 2} E) g₁
        obtain ⟨a₂, rfl⟩ := homMk_simplicialNerveEdge_surjective
          (ForgetEnrichment.of SSet.{u + 2} D : CatRexCat κ)
          (ForgetEnrichment.of SSet.{u + 2} E) g₂
        dsimp only at hg
        rw [hEdgeComp a₁, hEdgeComp a₂, homMk_simplicialNerveEdge_eq_iff,
          CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hg
        exact (homMk_simplicialNerveEdge_eq_iff a₁ a₂).2 (hBijComp.1 hg)
      · intro χ
        obtain ⟨k, rfl⟩ := homMk_simplicialNerveEdge_surjective
          (ForgetEnrichment.of SSet.{u + 2} C : CatRexCat κ)
          (ForgetEnrichment.of SSet.{u + 2} E) χ
        obtain ⟨u, hu⟩ := hBijComp.2 ((simplicialHomClassFunctor (CatRexCat κ)).map k)
        obtain ⟨a, rfl⟩ := simplicialHomClassFunctor_map_surjective
          (ForgetEnrichment.of SSet.{u + 2} D : CatRexCat κ)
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
  -- Combine `adj : hInd_κ ⊣ hθ`, full faithfulness of `hθ`, and `hPreBij` to get `Ind_κ(cV) ≅ iV`.
  obtain ⟨adj⟩ := (isQuasicategoryLeftAdjoint_indKappaRexFunctor κ hκ).nonempty_adjunction
  have hθFF := (isFullyFaithful_prLKappaCompactFunctor κ hκ).ordinary.some
  let β : F.obj (HomotopyCategory.mk cV) ⟶ HomotopyCategory.mk iV :=
    (adj.homEquiv (HomotopyCategory.mk cV) (HomotopyCategory.mk iV)).symm fHo
  have hβ : adj.unit.app (HomotopyCategory.mk cV) ≫ G.map β = fHo :=
    (adj.homEquiv (HomotopyCategory.mk cV) (HomotopyCategory.mk iV)).apply_symm_apply fHo
  obtain ⟨gα, hgα⟩ := (hPreBij ((indKappaRexFunctor κ hκ).app (op ⦋0⦌) cV)).2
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

/-- **HTT Proposition 5.5.7.10 (part 2, right adjoint)**: when `κ > ω`, every `κ`-closed
`∞`-category is already idempotent complete (HTT Remark 5.5.7.9), so the compact-objects functor
`θ : Pr^L_κ ⟶ Cat_∞^{Rex(κ)}` is a categorical equivalence. -/
theorem categoricalEquivalences_prLKappaCompactFunctor_of_aleph0_lt
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ) :
    categoricalEquivalences (prLKappaCompactFunctor κ hκ) := by
  have hTop : catRexIdem κ = ⊤ :=
    le_antisymm le_top fun d x _ ↦ (mem_fullSubcategory_obj _ _).2 fun i ↦
      (coherentNerveVertexEquiv (catRexSimplicial κ) _).2.2.isIdempotentComplete hω
  have hιIso : IsIso (catRexIdem κ).ι := by
    refine ⟨Subcomplex.lift (𝟙 (catRex κ)) (by rw [hTop]; exact le_top), ?_, Subcomplex.lift_ι _ _⟩
    apply (cancel_mono (catRexIdem κ).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id, Category.id_comp]
  rw [← prLKappaCompactToIdem_ι κ hκ]
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_prLKappaCompactToIdem κ hκ)
    (categoricalEquivalences.of_isIso _)

/-- **HTT Proposition 5.5.7.10 (part 2)**: for any uncountable regular cardinal `κ > ω`, the
functor `Ind_κ : Cat_∞^{Rex(κ)} ⟶ Pr^L_κ` is a categorical equivalence. -/
theorem categoricalEquivalences_indKappaRexFunctor_of_aleph0_lt
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ) :
    categoricalEquivalences (indKappaRexFunctor κ hκ) := by
  let : (prLKappa κ).Quasicategory := prLKappa_quasicategory κ
  let : (catRex κ).Quasicategory := catRex_quasicategory κ
  have hθ := categoricalEquivalences_prLKappaCompactFunctor_of_aleph0_lt hκ hω
  obtain ⟨θInv, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hθ
  have hAdjInv : IsQuasicategoryLeftAdjoint θInv (prLKappaCompactFunctor κ hκ) :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1)
  have hHom : functionSpaceIsoClass (indKappaRexFunctor κ hκ) = functionSpaceIsoClass θInv :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      ((isQuasicategoryLeftAdjoint_indKappaRexFunctor κ hκ).areHomotopic_of_commonRightAdjoint hAdjInv)
  apply (categoricalEquivalences_iff_exists_inverse _).2
  refine ⟨prLKappaCompactFunctor κ hκ, ?_, ?_⟩
  · rw [← post_functionSpaceIsoClass, hHom, post_functionSpaceIsoClass]; exact h2
  · rw [← pre_functionSpaceIsoClass, hHom, pre_functionSpaceIsoClass]; exact h1

/-! ### Section 6: Bridges to `HigherToposTheory` (`IsIndKappaAccessible`, `IsKappaCompactlyGeneratedQuasicategory`, `largePrLKappa`, `catRexKappa`) -/

private theorem quasicategory_of_iso {X Y : SSet.{u + 2}} (e : X ≅ Y) [X.Quasicategory] :
    Y.Quasicategory where
  hornFilling' n i f h0 hn := by
    obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling (S := X) h0 hn (f ≫ e.inv)
    refine ⟨g ≫ e.hom, ?_⟩
    rw [← Category.assoc, ← hg, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- `CompactlyGeneratedLocalization.IsIndKappaAccessible` together with `κ.IsRegular` agrees with
`HigherToposTheory.IsIndKappaAccessible` (HTT Definition 5.4.2.1). -/
theorem isIndKappaAccessible_and_isRegular_iff (C : SSet.{u + 1}) (κ : Cardinal.{u}) :
    IsIndKappaAccessible.{u, u} C κ ∧ κ.IsRegular ↔
      HigherToposTheory.IsIndKappaAccessible.{u} C κ :=
  and_comm

/-- For a regular cardinal `κ : Cardinal.{u}`, `CompactlyGeneratedLocalization.IsIndKappaAccessible`
is equivalent to `HigherToposTheory.IsIndKappaAccessible`. -/
theorem isIndKappaAccessible_iff_root (C : SSet.{u + 1}) {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsIndKappaAccessible.{u, u} C κ ↔ HigherToposTheory.IsIndKappaAccessible.{u} C κ :=
  ⟨fun h ↦ ⟨hκ, h⟩, fun h ↦ h.2⟩

/-- For a quasicategory `C : SSet.{u + 1}` and regular `κ : Cardinal.{u}`,
`CompactlyGeneratedLocalization.IsIndKappaAccessible` agrees with
`HigherToposTheory.IsKappaAccessibleQuasicategory` (via `HigherToposTheory.isIndKappaAccessible_iff`). -/
theorem isIndKappaAccessible_iff_isKappaAccessibleQuasicategory
    (C : SSet.{u + 1}) [C.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsIndKappaAccessible.{u, u} C κ ↔ IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ :=
  (isIndKappaAccessible_iff_root C hκ).trans HigherToposTheory.isIndKappaAccessible_iff

/-- `AdmitsColimitsIndexedBy smallShapes.{u, u + 1}` agrees with
`PresheafAmbient.AdmitsSmallColimits.{u, u + 1}`. -/
theorem admitsColimitsIndexedBy_smallShapes_iff_admitsSmallColimits (C : SSet.{u + 1}) :
    AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C ↔
      PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C :=
  ⟨fun h K hK d ↦ @h K hK d, fun h K hK d ↦ @h K hK d⟩

/-- `PreservesColimitsIndexedBy smallShapes.{u, u + 1}` agrees with
`PresheafAmbient.PreservesSmallColimits.{u, u + 1}`. -/
theorem preservesColimitsIndexedBy_smallShapes_iff_preservesSmallColimits {C D : SSet.{u + 1}}
    (f : C ⟶ D) :
    PreservesColimitsIndexedBy smallShapes.{u, u + 1} f ↔
      PresheafAmbient.PreservesSmallColimits.{u, u + 1} f :=
  ⟨fun h K hK q hq ↦ @h K hK q hq, fun h K hK q hq ↦ @h K hK q hq⟩

/-- For a regular cardinal `κ : Cardinal.{u}`, `CompactlyGeneratedLocalization.IsKappaCompactlyGenerated`
is equivalent to `HigherToposTheory.IsKappaCompactlyGeneratedQuasicategory`
(HTT Definition 5.5.7.1). -/
theorem isKappaCompactlyGenerated_iff_isKappaCompactlyGeneratedQuasicategory
    (C : SSet.{u + 1}) [C.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaCompactlyGenerated.{u} C κ ↔
      HigherToposTheory.IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ := by
  constructor
  · rintro ⟨hColim, hAcc⟩
    have hInd : HigherToposTheory.IsIndKappaAccessible.{u} C κ := ⟨hκ, hAcc⟩
    exact ⟨HigherToposTheory.isPresentableQuasicategory_iff_isIndAccessible.2
        ⟨⟨κ, hInd⟩, (admitsColimitsIndexedBy_smallShapes_iff_admitsSmallColimits C).1 hColim⟩,
      HigherToposTheory.isIndKappaAccessible_iff.1 hInd⟩
  · rintro ⟨hPres, hAcc⟩
    have hInd : HigherToposTheory.IsIndKappaAccessible.{u} C κ :=
      HigherToposTheory.isIndKappaAccessible_iff.2 hAcc
    exact ⟨(admitsColimitsIndexedBy_smallShapes_iff_admitsSmallColimits C).2
        (HigherToposTheory.isPresentableQuasicategory_iff_isIndAccessible.1 hPres).2,
      hInd.2⟩

/-- `CompactlyGeneratedLocalization.IsKappaCompactlyGenerated` together with `κ.IsRegular` is
equivalent to `HigherToposTheory.IsKappaCompactlyGeneratedQuasicategory`. -/
theorem isKappaCompactlyGenerated_and_isRegular_iff
    (C : SSet.{u + 1}) [C.Quasicategory] (κ : Cardinal.{u}) :
    IsKappaCompactlyGenerated.{u} C κ ∧ κ.IsRegular ↔
      HigherToposTheory.IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ :=
  ⟨fun ⟨h, hκ⟩ ↦
    (isKappaCompactlyGenerated_iff_isKappaCompactlyGeneratedQuasicategory C hκ).1 h,
   fun h ↦
    ⟨(isKappaCompactlyGenerated_iff_isKappaCompactlyGeneratedQuasicategory C h.2.1.isRegular).2 h,
     h.2.1.isRegular⟩⟩

/-- For a quasicategory in `SSet.{u + 1}` and regular `κ : Cardinal.{u}`, `IsKappaClosed` agrees
with `HasKappaSmallColimits`. -/
theorem isKappaClosed_iff_hasKappaSmallColimits (C : SmallQuasicategory.{u + 1})
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaClosed C.1 κ ↔ HasKappaSmallColimits C.1 κ :=
  (isKappaClosed_iff_shared C.1 κ).trans
    ⟨fun h ↦ h.2.2, fun h ↦ ⟨C.2, hκ, h⟩⟩

/-- For a quasicategory in `SSet.{u}` and regular `κ : Cardinal.{u}`, `IsKappaClosed` agrees with
`HasKappaSmallColimits`. -/
theorem isKappaClosed_small_iff_hasKappaSmallColimits (C₀ : SmallQuasicategory.{u})
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaClosed C₀.1 κ ↔ HasKappaSmallColimits C₀.1 κ :=
  (isKappaClosed_iff_shared C₀.1 κ).trans
    ⟨fun h ↦ h.2.2, fun h ↦ ⟨C₀.2, hκ, h⟩⟩

/-- `PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)` agrees with
`PreservesKappaSmallColimits`. -/
theorem preservesColimitsIndexedBy_isKappaSmall_iff {C D : SSet.{u + 1}} (f : C ⟶ D)
    (κ : Cardinal.{u}) :
    PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) f ↔
      PreservesKappaSmallColimits f κ :=
  (preservesKappaSmallColimits_iff_isColimitDiagram f κ).symm

/-- Vertex membership in `HigherToposTheory.largePrLKappa κ` is equivalent (for regular `κ`) to
the object predicate `IsKappaCompactlyGenerated` of `PrLKappaObject κ`. -/
theorem mem_largePrLKappa_zero_iff {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (C : SmallQuasicategory.{u + 1}) :
    catInfinity.vertexEquiv.symm C ∈ (HigherToposTheory.largePrLKappa.{u} κ).obj (op ⦋0⦌) ↔
      IsKappaCompactlyGenerated.{u} C.1 κ := by
  let : C.1.Quasicategory := C.2
  rw [HigherToposTheory.largePrLKappa, HigherToposTheory.prLKappa,
    mem_catInfinitySubcategory_zero_iff
      (fun A _ ↦ ⟨fun q hq ↦ (congrArg IsColimitDiagram (Category.comp_id q)).mpr hq,
        fun _ hx ↦ hx⟩),
    Equiv.apply_symm_apply]
  exact (isKappaCompactlyGenerated_iff_isKappaCompactlyGeneratedQuasicategory C.1 hκ).symm

/-- Edge membership in `HigherToposTheory.largePrLKappa κ` is equivalent (for regular `κ`) to
the object and morphism predicates of `PrLKappaObject κ` and `prLKappaHom κ`. -/
theorem mem_largePrLKappa_one_iff {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {C D : SmallQuasicategory.{u + 1}}
    (f : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from C) D) :
    SSet.yonedaEquiv f.val ∈ (HigherToposTheory.largePrLKappa.{u} κ).obj (op ⦋1⦌) ↔
      IsKappaCompactlyGenerated.{u} C.1 κ ∧
        IsKappaCompactlyGenerated.{u} D.1 κ ∧
        PreservesColimitsIndexedBy smallShapes.{u, u + 1} (catInfinity.edgeEquiv C D f) ∧
        PreservesKappaCompactObjects.{u + 1, u, u} κ (catInfinity.edgeEquiv C D f) := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  rw [HigherToposTheory.largePrLKappa, HigherToposTheory.prLKappa,
    mem_catInfinitySubcategory_one_iff
      (fun A _ ↦ ⟨fun q hq ↦ (congrArg IsColimitDiagram (Category.comp_id q)).mpr hq,
        fun _ hx ↦ hx⟩)]
  exact and_congr
    (isKappaCompactlyGenerated_iff_isKappaCompactlyGeneratedQuasicategory C.1 hκ).symm
    (and_congr
      (isKappaCompactlyGenerated_iff_isKappaCompactlyGeneratedQuasicategory D.1 hκ).symm
      (and_congr_left'
        (preservesColimitsIndexedBy_smallShapes_iff_preservesSmallColimits _).symm))

/-- Simplicial subcategory inclusion `prLKappaSimplicial κ ⟶ catInfinitySimplicial.{u + 1}`. -/
def prLKappaSimplicialInclusion (κ : Cardinal.{u}) :
    prLKappaSimplicial κ ⟶ catInfinitySimplicial.{u + 1} :=
  letI := prLKappaEnrichedCategory κ
  { obj := fun C ↦ C.1
    map := fun C D ↦ (prLKappaHom κ C D).ι
    map_id := fun C ↦ Subcomplex.lift_ι _ (range_eId_le_prLKappaHom κ C)
    map_comp := fun C D E ↦ Subcomplex.lift_ι _ (range_eComp_le_prLKappaHom κ C D E) }

private def prLKappaToRootObj (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (C : PrLKappaObject.{u} κ) : HigherToposTheory.prLKappaSimplicial.{u, u + 1} κ :=
  letI : C.1.1.Quasicategory := C.1.2
  ⟨C.1, (isKappaCompactlyGenerated_iff_isKappaCompactlyGeneratedQuasicategory C.1.1 hκ).1 C.2⟩

private def prLKappaOfRootObj (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (X : HigherToposTheory.prLKappaSimplicial.{u, u + 1} κ) : PrLKappaObject.{u} κ :=
  letI : X.1.1.Quasicategory := X.1.2
  ⟨X.1, (isKappaCompactlyGenerated_iff_isKappaCompactlyGeneratedQuasicategory X.1.1 hκ).2 X.2⟩

private theorem prLKappaToRootMap_range_le (κ : Cardinal.{u}) (C D : PrLKappaObject.{u} κ) :
    Subcomplex.range (prLKappaHom κ C D).ι ≤
      vertexSpannedSubcomplex
        (catInfinity.vertexPredicate
          (fun _ _ F ↦ PresheafAmbient.PreservesSmallColimits.{u} F ∧
            ∀ x, IsKappaCompactObject.{u + 1, u, u} κ x →
              IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x))
          C.1 D.1) := by
  rw [range_le_vertexSpannedSubcomplex_iff]
  intro t
  have ht := (mem_prLKappaHom_zero κ C D t.val).1 t.property
  exact ⟨(preservesColimitsIndexedBy_smallShapes_iff_preservesSmallColimits _).1 ht.1, ht.2⟩

private def prLKappaToRootMap (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (C D : PrLKappaObject.{u} κ) :
    (prLKappaHom κ C D : SSet.{u + 2}) ⟶
      (prLKappaToRootObj κ hκ C ⟶[SSet.{u + 2}] prLKappaToRootObj κ hκ D) :=
  Subcomplex.lift (prLKappaHom κ C D).ι (prLKappaToRootMap_range_le κ C D)

private theorem prLKappaToRootMap_ι (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (C D : PrLKappaObject.{u} κ) :
    prLKappaToRootMap κ hκ C D ≫
        (HigherToposTheory.prLKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion.map
          (prLKappaToRootObj κ hκ C) (prLKappaToRootObj κ hκ D) =
      (prLKappaHom κ C D).ι :=
  Subcomplex.lift_ι (prLKappaHom κ C D).ι (prLKappaToRootMap_range_le κ C D)

private theorem prLKappaOfRootMap_range_le (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (X Y : HigherToposTheory.prLKappaSimplicial.{u, u + 1} κ) :
    Subcomplex.range
        ((HigherToposTheory.prLKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion.map X Y) ≤
      prLKappaHom κ (prLKappaOfRootObj κ hκ X) (prLKappaOfRootObj κ hκ Y) :=
  range_le_fullSubcategory_of_vertices _ _ fun t ↦ by
    have ht := (mem_vertexSpannedSubcomplex_zero_iff _ t.val).1 t.property
    exact ⟨(preservesColimitsIndexedBy_smallShapes_iff_preservesSmallColimits _).2 ht.1, ht.2⟩

private def prLKappaOfRootMap (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (X Y : HigherToposTheory.prLKappaSimplicial.{u, u + 1} κ) :
    (X ⟶[SSet.{u + 2}] Y) ⟶
      (prLKappaHom κ (prLKappaOfRootObj κ hκ X) (prLKappaOfRootObj κ hκ Y) : SSet.{u + 2}) :=
  Subcomplex.lift
    ((HigherToposTheory.prLKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion.map X Y)
    (prLKappaOfRootMap_range_le κ hκ X Y)

private theorem prLKappaOfRootMap_ι (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (X Y : HigherToposTheory.prLKappaSimplicial.{u, u + 1} κ) :
    prLKappaOfRootMap κ hκ X Y ≫
        (prLKappaHom κ (prLKappaOfRootObj κ hκ X) (prLKappaOfRootObj κ hκ Y)).ι =
      (HigherToposTheory.prLKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion.map X Y :=
  Subcomplex.lift_ι _ (prLKappaOfRootMap_range_le κ hκ X Y)

/-- Isomorphism of simplicial categories between `CompactlyGeneratedLocalization.prLKappaSimplicial κ`
and `HigherToposTheory.prLKappaSimplicial.{u, u + 1} κ` for any regular cardinal `κ : Cardinal.{u}`. -/
def prLKappaSimplicialIsoRoot (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    prLKappaSimplicial κ ≅ HigherToposTheory.prLKappaSimplicial.{u, u + 1} κ :=
  letI := prLKappaEnrichedCategory κ
  let DSub := HigherToposTheory.prLKappa_isSimplicialSubcategoryData.{u, u + 1} κ
  { hom :=
      { obj := prLKappaToRootObj κ hκ
        map := prLKappaToRootMap κ hκ
        map_id := fun C ↦ by
          apply (cancel_mono (DSub.simplicialSubcategoryInclusion.map
            (prLKappaToRootObj κ hκ C) (prLKappaToRootObj κ hκ C))).1
          rw [Category.assoc, prLKappaToRootMap_ι κ hκ C C,
            show eId SSet.{u + 2} C ≫ (prLKappaHom κ C C).ι = eId SSet.{u + 2} C.1 from
              Subcomplex.lift_ι _ (range_eId_le_prLKappaHom κ C)]
          exact (DSub.simplicialSubcategoryInclusion.map_id (prLKappaToRootObj κ hκ C)).symm
        map_comp := fun A B E ↦ by
          apply (cancel_mono (DSub.simplicialSubcategoryInclusion.map
            (prLKappaToRootObj κ hκ A) (prLKappaToRootObj κ hκ E))).1
          rw [Category.assoc, prLKappaToRootMap_ι κ hκ A E,
            show eComp SSet.{u + 2} A B E ≫ (prLKappaHom κ A E).ι =
              ((prLKappaHom κ A B).ι ⊗ₘ (prLKappaHom κ B E).ι) ≫ eComp SSet.{u + 2} A.1 B.1 E.1 from
              Subcomplex.lift_ι _ (range_eComp_le_prLKappaHom κ A B E),
            Category.assoc, DSub.simplicialSubcategoryInclusion.map_comp,
            ← Category.assoc (prLKappaToRootMap κ hκ A B ⊗ₘ prLKappaToRootMap κ hκ B E),
            MonoidalCategory.tensorHom_comp_tensorHom,
            prLKappaToRootMap_ι κ hκ A B, prLKappaToRootMap_ι κ hκ B E]
          rfl }
    inv :=
      { obj := prLKappaOfRootObj κ hκ
        map := prLKappaOfRootMap κ hκ
        map_id := fun X ↦ by
          apply (cancel_mono
            (prLKappaHom κ (prLKappaOfRootObj κ hκ X) (prLKappaOfRootObj κ hκ X)).ι).1
          rw [Category.assoc, prLKappaOfRootMap_ι κ hκ X X,
            DSub.simplicialSubcategoryInclusion.map_id X]
          exact (Subcomplex.lift_ι _ (range_eId_le_prLKappaHom κ (prLKappaOfRootObj κ hκ X))).symm
        map_comp := fun X Y Z ↦ by
          apply (cancel_mono
            (prLKappaHom κ (prLKappaOfRootObj κ hκ X) (prLKappaOfRootObj κ hκ Z)).ι).1
          rw [Category.assoc, prLKappaOfRootMap_ι κ hκ X Z,
            DSub.simplicialSubcategoryInclusion.map_comp,
            Category.assoc,
            show eComp SSet.{u + 2} (prLKappaOfRootObj κ hκ X) (prLKappaOfRootObj κ hκ Y)
              (prLKappaOfRootObj κ hκ Z) ≫
              (prLKappaHom κ (prLKappaOfRootObj κ hκ X) (prLKappaOfRootObj κ hκ Z)).ι =
              ((prLKappaHom κ (prLKappaOfRootObj κ hκ X) (prLKappaOfRootObj κ hκ Y)).ι ⊗ₘ
                (prLKappaHom κ (prLKappaOfRootObj κ hκ Y) (prLKappaOfRootObj κ hκ Z)).ι) ≫
                eComp SSet.{u + 2} X.1 Y.1 Z.1 from
              Subcomplex.lift_ι _ (range_eComp_le_prLKappaHom κ _ _ _),
            ← Category.assoc (prLKappaOfRootMap κ hκ X Y ⊗ₘ prLKappaOfRootMap κ hκ Y Z),
            MonoidalCategory.tensorHom_comp_tensorHom,
            prLKappaOfRootMap_ι κ hκ X Y, prLKappaOfRootMap_ι κ hκ Y Z]
          rfl }
    hom_inv_id := by
      refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun C D ↦ ?_
      apply (cancel_mono (prLKappaHom κ C D).ι).1
      change ((prLKappaToRootMap κ hκ C D ≫
        prLKappaOfRootMap κ hκ (prLKappaToRootObj κ hκ C) (prLKappaToRootObj κ hκ D)) ≫ 𝟙 _) ≫
        (prLKappaHom κ C D).ι = 𝟙 _ ≫ (prLKappaHom κ C D).ι
      rw [Category.comp_id, Category.id_comp, Category.assoc]
      exact (congrArg (prLKappaToRootMap κ hκ C D ≫ ·)
        (prLKappaOfRootMap_ι κ hκ (prLKappaToRootObj κ hκ C) (prLKappaToRootObj κ hκ D))).trans
        (prLKappaToRootMap_ι κ hκ C D)
    inv_hom_id := by
      refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun X Y ↦ ?_
      apply (cancel_mono (DSub.simplicialSubcategoryInclusion.map X Y)).1
      change ((prLKappaOfRootMap κ hκ X Y ≫
        prLKappaToRootMap κ hκ (prLKappaOfRootObj κ hκ X) (prLKappaOfRootObj κ hκ Y)) ≫ 𝟙 _) ≫
        DSub.simplicialSubcategoryInclusion.map X Y =
        𝟙 _ ≫ DSub.simplicialSubcategoryInclusion.map X Y
      rw [Category.comp_id, Category.id_comp, Category.assoc]
      exact (congrArg (prLKappaOfRootMap κ hκ X Y ≫ ·)
        (prLKappaToRootMap_ι κ hκ (prLKappaOfRootObj κ hκ X) (prLKappaOfRootObj κ hκ Y))).trans
        (prLKappaOfRootMap_ι κ hκ X Y) }

theorem prLKappaSimplicialIsoRoot_hom_inclusion (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    (prLKappaSimplicialIsoRoot κ hκ).hom ≫
        (HigherToposTheory.prLKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion =
      prLKappaSimplicialInclusion κ := by
  let := prLKappaEnrichedCategory κ
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun C D ↦ ?_
  change (prLKappaToRootMap κ hκ C D ≫ _) ≫ 𝟙 _ = (prLKappaHom κ C D).ι
  rw [Category.comp_id]
  exact prLKappaToRootMap_ι κ hκ C D

/-- Isomorphism of simplicial sets `prLKappa κ ≅ (HigherToposTheory.largePrLKappa.{u} κ : SSet.{u + 2})`
identifying the local enriched nerve model of `Pr^L_κ` with the large `Pr^L_κ` subcomplex of
`largeCatInfinity.{u}` from HTT Notation 5.5.7.7. -/
def prLKappaIsoLargePrLKappa (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    prLKappa κ ≅ (HigherToposTheory.largePrLKappa.{u} κ : SSet.{u + 2}) :=
  simplicialNerveFunctor.mapIso (prLKappaSimplicialIsoRoot κ hκ) ≪≫
    HigherToposTheory.prLKappaNerveIso.{u, u + 1} κ

@[reassoc]
theorem prLKappaIsoLargePrLKappa_hom_ι (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    (prLKappaIsoLargePrLKappa κ hκ).hom ≫ (HigherToposTheory.largePrLKappa.{u} κ).ι =
      simplicialNerveFunctor.map (prLKappaSimplicialInclusion κ) := by
  dsimp only [prLKappaIsoLargePrLKappa, Iso.trans_hom, Functor.mapIso_hom]
  rw [Category.assoc, HigherToposTheory.prLKappaNerveIso_hom_ι,
    ← simplicialNerveFunctor.map_comp, prLKappaSimplicialIsoRoot_hom_inclusion]

/-- Vertex membership in `HigherToposTheory.catRexKappa.{u, u + 1} κ` is equivalent (for regular
`κ`) to `IsKappaClosed`. -/
theorem mem_largeCatRexKappa_zero_iff {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (C : SmallQuasicategory.{u + 1}) :
    catInfinity.vertexEquiv.symm C ∈ (HigherToposTheory.catRexKappa.{u, u + 1} κ).obj (op ⦋0⦌) ↔
      IsKappaClosed C.1 κ := by
  rw [HigherToposTheory.catRexKappa,
    mem_catInfinitySubcategory_zero_iff
      (fun A _ ↦ (preservesKappaSmallColimits_iff_isColimitDiagram (𝟙 A.1) κ).2
        fun _ _ c hc ↦ by rwa [Category.comp_id]),
    Equiv.apply_symm_apply]
  exact (isKappaClosed_iff_hasKappaSmallColimits C hκ).symm

/-- Object-level bridge for `CatRexObject κ`: a quasicategory `C : SmallQuasicategory.{u + 1}`
satisfies the `CatRexObject κ` predicate (`IsEssentiallySmallQuasicategory.{u} C.1 ∧ IsKappaClosed C.1 κ`)
iff `C` is essentially `u`-small and lies as a vertex in `HigherToposTheory.catRexKappa.{u, u + 1} κ`. -/
theorem isCatRexObject_iff_mem_largeCatRexKappa {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (C : SmallQuasicategory.{u + 1}) :
    (IsEssentiallySmallQuasicategory.{u} C.1 ∧ IsKappaClosed C.1 κ) ↔
      (IsEssentiallySmallQuasicategory.{u} C.1 ∧
        catInfinity.vertexEquiv.symm C ∈ (HigherToposTheory.catRexKappa.{u, u + 1} κ).obj (op ⦋0⦌)) :=
  and_congr_right' (mem_largeCatRexKappa_zero_iff hκ C).symm

/-- Edge membership in `HigherToposTheory.catRexKappa.{u, u + 1} κ` is equivalent (for regular
`κ`) to `IsKappaClosed` on endpoints and `PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)`
on the represented functor. -/
theorem mem_largeCatRexKappa_one_iff {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {C D : SmallQuasicategory.{u + 1}}
    (f : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from C) D) :
    SSet.yonedaEquiv f.val ∈ (HigherToposTheory.catRexKappa.{u, u + 1} κ).obj (op ⦋1⦌) ↔
      IsKappaClosed C.1 κ ∧
        IsKappaClosed D.1 κ ∧
        PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) (catInfinity.edgeEquiv C D f) := by
  rw [HigherToposTheory.catRexKappa,
    mem_catInfinitySubcategory_one_iff
      (fun A _ ↦ (preservesKappaSmallColimits_iff_isColimitDiagram (𝟙 A.1) κ).2
        fun _ _ c hc ↦ by rwa [Category.comp_id])]
  exact and_congr (isKappaClosed_iff_hasKappaSmallColimits C hκ).symm
    (and_congr (isKappaClosed_iff_hasKappaSmallColimits D hκ).symm
      (preservesColimitsIndexedBy_isKappaSmall_iff _ κ).symm)

/-- Vertex membership in the `u`-small `HigherToposTheory.catRexKappa.{u, u} κ` is equivalent
(for regular `κ`) to `IsKappaClosed`. -/
theorem mem_smallCatRexKappa_zero_iff {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (C₀ : SmallQuasicategory.{u}) :
    catInfinity.vertexEquiv.symm C₀ ∈ (HigherToposTheory.catRexKappa.{u, u} κ).obj (op ⦋0⦌) ↔
      IsKappaClosed C₀.1 κ := by
  rw [HigherToposTheory.catRexKappa,
    mem_catInfinitySubcategory_zero_iff
      (fun A _ ↦ (preservesKappaSmallColimits_iff_isColimitDiagram (𝟙 A.1) κ).2
        fun _ _ c hc ↦ by rwa [Category.comp_id]),
    Equiv.apply_symm_apply]
  exact (isKappaClosed_small_iff_hasKappaSmallColimits C₀ hκ).symm

/-- Edge membership in the `u`-small `HigherToposTheory.catRexKappa.{u, u} κ` is equivalent
(for regular `κ`) to `IsKappaClosed` on endpoints and `κ`-small colimit preservation. -/
theorem mem_smallCatRexKappa_one_iff {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {C₀ D₀ : SmallQuasicategory.{u}}
    (f : CoherentNerveEdge (show catInfinitySimplicial.{u} from C₀) D₀) :
    SSet.yonedaEquiv f.val ∈ (HigherToposTheory.catRexKappa.{u, u} κ).obj (op ⦋1⦌) ↔
      IsKappaClosed C₀.1 κ ∧
        IsKappaClosed D₀.1 κ ∧
        PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) (catInfinity.edgeEquiv C₀ D₀ f) := by
  rw [HigherToposTheory.catRexKappa,
    mem_catInfinitySubcategory_one_iff
      (fun A _ ↦ (preservesKappaSmallColimits_iff_isColimitDiagram (𝟙 A.1) κ).2
        fun _ _ c hc ↦ by rwa [Category.comp_id])]
  exact and_congr (isKappaClosed_small_iff_hasKappaSmallColimits C₀ hκ).symm
    (and_congr (isKappaClosed_small_iff_hasKappaSmallColimits D₀ hκ).symm
      (preservesKappaSmallColimits_iff_isColimitDiagram _ κ))

/-- Simplicial subcategory inclusion `catRexSimplicial κ ⟶ catInfinitySimplicial.{u + 1}`. -/
def catRexSimplicialInclusion (κ : Cardinal.{u}) :
    catRexSimplicial κ ⟶ catInfinitySimplicial.{u + 1} :=
  letI := catRexEnrichedCategory κ
  { obj := fun C ↦ C.1
    map := fun C D ↦ (catRexHom κ C D).ι
    map_id := fun C ↦ Subcomplex.lift_ι _ (range_eId_le_catRexHom κ C)
    map_comp := fun C D E ↦ Subcomplex.lift_ι _ (range_eComp_le_catRexHom κ C D E) }

/-- Canonical embedding `catRex κ ⟶ (HigherToposTheory.catRexKappa.{u, u + 1} κ : SSet.{u + 2})`
of the essentially `u`-small `Cat_∞^{Rex(κ)}` into the large `\widehat{Cat}_∞^{Rex(κ)}`. -/
def catRexToLargeCatRexKappa (κ : Cardinal.{u}) :
    catRex κ ⟶ (HigherToposTheory.catRexKappa.{u, u + 1} κ : SSet.{u + 2}) :=
  Subcomplex.lift (simplicialNerveFunctor.map (catRexSimplicialInclusion κ)) (by
    rw [HigherToposTheory.catRexKappa, range_le_catInfinitySubcategory_iff]
    refine ⟨fun x ↦ ?_, fun e ↦ ?_⟩
    · change HasKappaSmallColimits
        (coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}
          ((simplicialNerveFunctor.map (catRexSimplicialInclusion κ)).app (op ⦋0⦌) x)).1 κ
      rw [coherentNerveVertexEquiv_naturality]
      exact ((isKappaClosed_iff_shared _ κ).1
        (coherentNerveVertexEquiv (catRexSimplicial κ) x).2.2).2.2
    · let g : CoherentNerveEdge
          (coherentNerveVertexEquiv (catRexSimplicial κ)
            (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ e)))
          (coherentNerveVertexEquiv (catRexSimplicial κ)
            (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ e))) :=
        ⟨e, rfl, rfl⟩
      have hg : (g.map (catRexSimplicialInclusion κ)).val =
          e ≫ simplicialNerveFunctor.map (catRexSimplicialInclusion κ) := rfl
      rw [← hg, catInfinity.edgeSatisfies_iff]
      change PreservesKappaSmallColimits
        (catInfinity.homVertexEquiv _ _
          (coherentNerveEdgeEquiv _ _ (g.map (catRexSimplicialInclusion κ)))) κ
      rw [coherentNerveEdgeEquiv_naturality]
      exact (preservesKappaSmallColimits_iff_isColimitDiagram _ κ).2
        ((mem_catRexHom_zero κ _ _ _).1 (coherentNerveEdgeEquiv _ _ g).2))

@[reassoc (attr := simp)]
theorem catRexToLargeCatRexKappa_ι (κ : Cardinal.{u}) :
    catRexToLargeCatRexKappa κ ≫ (HigherToposTheory.catRexKappa.{u, u + 1} κ).ι =
      simplicialNerveFunctor.map (catRexSimplicialInclusion κ) :=
  Subcomplex.lift_ι _ _

/-- Simplicial subcategory data underlying the `u`-small `HigherToposTheory.catRexKappa.{u, u} κ`. -/
theorem catRexKappa_isSimplicialSubcategoryData (κ : Cardinal.{u}) :
    IsSimplicialSubcategoryData (C := catInfinitySimplicial.{u})
      (fun C₀ ↦ HasKappaSmallColimits C₀.1 κ)
      (catInfinity.vertexPredicate fun _ _ F ↦ PreservesKappaSmallColimits F κ) :=
  catInfinity.isSimplicialSubcategoryData
    (fun C₀ _ ↦ (preservesKappaSmallColimits_iff_isColimitDiagram (𝟙 C₀.1) κ).2
      fun _ _ c hc ↦ by rwa [Category.comp_id])
    (fun _ _ _ _ _ hf hg ↦ (preservesKappaSmallColimits_iff_isColimitDiagram _ κ).2
      fun _ hK c hc ↦ by
        rw [← Category.assoc]
        exact (preservesKappaSmallColimits_iff_isColimitDiagram _ κ).1 hg hK _
          ((preservesKappaSmallColimits_iff_isColimitDiagram _ κ).1 hf hK c hc))

/-- The simplicial subcategory of `catInfinitySimplicial.{u}` underlying `catRexKappa.{u, u} κ`. -/
abbrev smallCatRexKappaSimplicial (κ : Cardinal.{u}) : SmallSimplicialCategory.{u + 1} :=
  (catRexKappa_isSimplicialSubcategoryData.{u} κ).simplicialSubcategory

/-- Nerve isomorphism `N(smallCatRexKappaSimplicial κ) ≅ HigherToposTheory.catRexKappa.{u, u} κ`. -/
def smallCatRexKappaNerveIso (κ : Cardinal.{u}) :
    simplicialNerveFunctor.obj (smallCatRexKappaSimplicial.{u} κ) ≅
      (HigherToposTheory.catRexKappa.{u, u} κ : SSet.{u + 1}) :=
  (catRexKappa_isSimplicialSubcategoryData.{u} κ).simplicialSubcategoryNerveIso

theorem smallCatRexKappaNerveIso_hom_ι (κ : Cardinal.{u}) :
    (smallCatRexKappaNerveIso.{u} κ).hom ≫ (HigherToposTheory.catRexKappa.{u, u} κ).ι =
      simplicialNerveFunctor.map
        (catRexKappa_isSimplicialSubcategoryData.{u} κ).simplicialSubcategoryInclusion :=
  (catRexKappa_isSimplicialSubcategoryData.{u} κ).simplicialSubcategoryNerveIso_hom_ι

private abbrev uliftSmallToLargeObject (C₀ : SmallQuasicategory.{u}) : SmallQuasicategory.{u + 1} :=
  ⟨catInfinity.lift C₀, inferInstance⟩

private def uliftSmallToLargeHomIso (C₀ D₀ : SmallQuasicategory.{u}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (C₀ ⟶[SSet.{u + 1}] D₀) ≅
      (uliftSmallToLargeObject C₀ ⟶[SSet.{u + 2}] uliftSmallToLargeObject D₀) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).mapIso (catInfinity.homIsoEquivalenceCore C₀ D₀) ≪≫
    (catInfinity.homIsoULiftEquivalenceCore
      (uliftSmallToLargeObject C₀) (uliftSmallToLargeObject D₀)).symm

private theorem uliftSmallToLargeHomIso_hom_homInclusion (C₀ D₀ : SmallQuasicategory.{u}) :
    (uliftSmallToLargeHomIso C₀ D₀).hom ≫
        catInfinity.homInclusion (uliftSmallToLargeObject C₀) (uliftSmallToLargeObject D₀) =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homInclusion C₀ D₀) ≫
        simplicialULiftExpComparison.{u + 1, u + 2}
          (uliftSmallToLargeObject C₀).1 (uliftSmallToLargeObject D₀).1 := by
  dsimp only [uliftSmallToLargeHomIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Category.assoc, ← catInfinity.homIsoULiftEquivalenceCore_hom_comp
      (uliftSmallToLargeObject C₀) (uliftSmallToLargeObject D₀),
    Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp_assoc]
  rfl

private theorem homInclusion_app_zero_injective (C D : SmallQuasicategory.{u + 1}) :
    Function.Injective ((catInfinity.homInclusion C D).app (op ⦋0⦌)) :=
  (mono_iff_injective ((catInfinity.homInclusion C D).app (op ⦋0⦌))).1
    ((NatTrans.mono_iff_mono_app (catInfinity.homInclusion C D)).1 inferInstance (op ⦋0⦌))

private theorem homInclusion_app_vertex_eq_small {C D : SmallQuasicategory.{u}}
    (v : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) :
    (catInfinity.homInclusion C D).app (op ⦋0⦌) v =
      functionSpaceVertexEquiv (catInfinity.lift C) (catInfinity.lift D)
        ((SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv C D v)) :=
  catInfinity.homInclusion_app_vertex v

private theorem homInclusion_app_vertex_eq_large {C D : SmallQuasicategory.{u + 1}}
    (v : (C ⟶[SSet.{u + 2}] D) _⦋0⦌) :
    (catInfinity.homInclusion C D).app (op ⦋0⦌) v =
      functionSpaceVertexEquiv (catInfinity.lift C) (catInfinity.lift D)
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homVertexEquiv C D v)) :=
  catInfinity.homInclusion_app_vertex v

private theorem uliftFunctor_map_app {X Y : SSet.{u + 1}} (f : X ⟶ Y)
    (d : SimplexCategoryᵒᵖ) (x : X.obj d) :
    ((SSet.uliftFunctor.{u + 2, u + 1}).map f).app d (ULift.up x) = ULift.up (f.app d x) :=
  rfl

private theorem uliftFunctor_map_app_down {X Y : SSet.{u + 1}} (f : X ⟶ Y)
    (d : SimplexCategoryᵒᵖ) (z : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).obj d) :
    ((SSet.uliftFunctor.{u + 2, u + 1}).map f).app d z = ULift.up (f.app d z.down) :=
  rfl

private theorem subcomplex_ι_app_small {X : SSet.{u + 1}} (S : X.Subcomplex)
    (d : SimplexCategoryᵒᵖ) (s : (S : SSet.{u + 1}).obj d) :
    S.ι.app d s = s.val :=
  rfl

private theorem subcomplex_ι_app_large {X : SSet.{u + 2}} (S : X.Subcomplex)
    (d : SimplexCategoryᵒᵖ) (s : (S : SSet.{u + 2}).obj d) :
    S.ι.app d s = s.val :=
  rfl

private theorem uliftSmallToLargeHomIso_vertex (C₀ D₀ : SmallQuasicategory.{u})
    (v : (C₀ ⟶[SSet.{u + 1}] D₀) _⦋0⦌) :
    catInfinity.homVertexEquiv (uliftSmallToLargeObject C₀) (uliftSmallToLargeObject D₀)
      ((uliftSmallToLargeHomIso C₀ D₀).hom.app (op ⦋0⦌) (ULift.up v)) =
      (SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv C₀ D₀ v) := by
  let UC := uliftSmallToLargeObject C₀
  let UD := uliftSmallToLargeObject D₀
  let f₁ : UC.1 ⟶ UD.1 := (SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv C₀ D₀ v)
  apply (catInfinity.homVertexEquiv UC UD).symm.injective
  rw [Equiv.symm_apply_apply]
  apply homInclusion_app_zero_injective UC UD
  have hL : (catInfinity.homInclusion UC UD).app (op ⦋0⦌)
      ((uliftSmallToLargeHomIso C₀ D₀).hom.app (op ⦋0⦌) (ULift.up v)) =
      (simplicialULiftExpComparison.{u + 1, u + 2} UC.1 UD.1).app (op ⦋0⦌)
        (ULift.up ((catInfinity.homInclusion C₀ D₀).app (op ⦋0⦌) v)) := by
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, uliftFunctor_map_app] using
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (uliftSmallToLargeHomIso_hom_homInclusion C₀ D₀) (op ⦋0⦌))
        (show ((SSet.uliftFunctor.{u + 2, u + 1}).obj (C₀ ⟶[SSet.{u + 1}] D₀)) _⦋0⦌ from
          ULift.up v)
  rw [hL, homInclusion_app_vertex_eq_small v,
    homInclusion_app_vertex_eq_large ((catInfinity.homVertexEquiv UC UD).symm f₁),
    Equiv.apply_symm_apply]
  exact simplicialULiftExpComparison_vertex f₁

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

private theorem uncurry_uliftMap_simplicialULiftExpComparison {X Y T : SSet.{u + 1}}
    (a : T ⟶ (ihom X).obj Y) :
    uncurry ((SSet.uliftFunctor.{u + 2, u + 1}).map a ≫
        simplicialULiftExpComparison.{u + 1, u + 2} X Y) =
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1} X T ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (uncurry a) := by
  rw [MonoidalClosed.uncurry_natural_left, simplicialULiftExpComparison,
    MonoidalClosed.uncurry_curry, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← CategoryTheory.Functor.map_comp, ← MonoidalClosed.uncurry_eq]

private theorem uliftSmallToLargeHomIso_map_id (C₀ : SmallQuasicategory.{u}) :
    (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 2, u + 1} ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (eId SSet.{u + 1} C₀)) ≫
      (uliftSmallToLargeHomIso C₀ C₀).hom =
    eId SSet.{u + 2} (uliftSmallToLargeObject C₀) := by
  apply (cancel_mono (catInfinity.homInclusion (uliftSmallToLargeObject C₀)
    (uliftSmallToLargeObject C₀))).1
  rw [Category.assoc, uliftSmallToLargeHomIso_hom_homInclusion C₀ C₀,
    catInfinity.eId_homInclusion, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
    catInfinity.eId_homInclusion C₀]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, uncurry_uliftMap_simplicialULiftExpComparison]
  have hId1 : uncurry (MonoidalClosed.id (catInfinity.lift C₀)) =
      (ρ_ (catInfinity.lift C₀)).hom := MonoidalClosed.uncurry_curry _
  have hId2 : uncurry (MonoidalClosed.id
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift C₀))) =
      (ρ_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift C₀))).hom :=
    MonoidalClosed.uncurry_curry _
  rw [hId1, hId2]
  exact (Functor.LaxMonoidal.right_unitality SSet.uliftFunctor.{u + 2, u + 1}
    (catInfinity.lift C₀)).symm

private theorem uliftSmallToLargeHomIso_map_comp (C₀ D₀ E₀ : SmallQuasicategory.{u}) :
    Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1}
        (C₀ ⟶[SSet.{u + 1}] D₀) (D₀ ⟶[SSet.{u + 1}] E₀) ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (eComp SSet.{u + 1} C₀ D₀ E₀) ≫
      (uliftSmallToLargeHomIso C₀ E₀).hom =
    ((uliftSmallToLargeHomIso C₀ D₀).hom ⊗ₘ (uliftSmallToLargeHomIso D₀ E₀).hom) ≫
      eComp SSet.{u + 2} (uliftSmallToLargeObject C₀)
        (uliftSmallToLargeObject D₀) (uliftSmallToLargeObject E₀) := by
  apply (cancel_mono (catInfinity.homInclusion (uliftSmallToLargeObject C₀)
    (uliftSmallToLargeObject E₀))).1
  rw [Category.assoc, Category.assoc, uliftSmallToLargeHomIso_hom_homInclusion C₀ E₀,
    Category.assoc, catInfinity.eComp_homInclusion,
    ← Category.assoc ((uliftSmallToLargeHomIso C₀ D₀).hom ⊗ₘ
      (uliftSmallToLargeHomIso D₀ E₀).hom),
    MonoidalCategory.tensorHom_comp_tensorHom,
    uliftSmallToLargeHomIso_hom_homInclusion C₀ D₀,
    uliftSmallToLargeHomIso_hom_homInclusion D₀ E₀,
    ← CategoryTheory.Functor.map_comp_assoc,
    catInfinity.eComp_homInclusion C₀ D₀ E₀]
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
  have hAssoc : (SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift C₀) ◁
        Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1}
          (C₀ ⟶[SSet.{u + 1}] D₀) (D₀ ⟶[SSet.{u + 1}] E₀) ≫
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1} (catInfinity.lift C₀)
        ((C₀ ⟶[SSet.{u + 1}] D₀) ⊗ (D₀ ⟶[SSet.{u + 1}] E₀)) ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (α_ (catInfinity.lift C₀)
          (C₀ ⟶[SSet.{u + 1}] D₀) (D₀ ⟶[SSet.{u + 1}] E₀)).inv =
    (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift C₀))
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj (C₀ ⟶[SSet.{u + 1}] D₀))
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj (D₀ ⟶[SSet.{u + 1}] E₀))).inv ≫
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1}
        (catInfinity.lift C₀) (C₀ ⟶[SSet.{u + 1}] D₀) ▷
        (SSet.uliftFunctor.{u + 2, u + 1}).obj (D₀ ⟶[SSet.{u + 1}] E₀) ≫
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1}
        (catInfinity.lift C₀ ⊗ (C₀ ⟶[SSet.{u + 1}] D₀))
        (D₀ ⟶[SSet.{u + 1}] E₀) := by
    have h := Functor.LaxMonoidal.associativity SSet.uliftFunctor.{u + 2, u + 1}
      (catInfinity.lift C₀)
      (C₀ ⟶[SSet.{u + 1}] D₀) (D₀ ⟶[SSet.{u + 1}] E₀)
    apply (cancel_epi (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift C₀))
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj (C₀ ⟶[SSet.{u + 1}] D₀))
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj (D₀ ⟶[SSet.{u + 1}] E₀))).hom).1
    apply (cancel_mono ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (α_ (catInfinity.lift C₀)
        (C₀ ⟶[SSet.{u + 1}] D₀) (D₀ ⟶[SSet.{u + 1}] E₀)).hom)).1
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
    exact h.symm
  simpa only [Category.assoc] using congrArg
    (· ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map
      ((uncurry (catInfinity.homInclusion C₀ D₀) ▷ _) ≫
        uncurry (catInfinity.homInclusion D₀ E₀))) hAssoc

private def uliftSmallToLargeHomIsoOfEq {C₀ D₀ : SmallQuasicategory.{u}}
    {UC UD : SmallQuasicategory.{u + 1}}
    (hC : UC = uliftSmallToLargeObject C₀) (hD : UD = uliftSmallToLargeObject D₀) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (C₀ ⟶[SSet.{u + 1}] D₀) ≅
      (UC ⟶[SSet.{u + 2}] UD) :=
  uliftSmallToLargeHomIso C₀ D₀ ≪≫ eqToIso (by subst hC hD; rfl)

private theorem uliftSmallToLargeHomIsoOfEq_vertex {κ : Cardinal.{u}}
    {C₀ D₀ : SmallQuasicategory.{u}} {UC UD : SmallQuasicategory.{u + 1}}
    (hC : UC = uliftSmallToLargeObject C₀) (hD : UD = uliftSmallToLargeObject D₀)
    (v : (C₀ ⟶[SSet.{u + 1}] D₀) _⦋0⦌) :
    PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
        (catInfinity.homVertexEquiv UC UD
          ((uliftSmallToLargeHomIsoOfEq hC hD).hom.app (op ⦋0⦌) (ULift.up v))) ↔
      PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
        ((SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv C₀ D₀ v)) := by
  subst hC hD
  dsimp only [uliftSmallToLargeHomIsoOfEq, Iso.trans_hom]
  rw [eqToIso_refl, Iso.refl_hom, Category.comp_id, uliftSmallToLargeHomIso_vertex C₀ D₀ v]

private theorem uliftSmallToLargeHomIsoOfEq_map_id {C₀ : SmallQuasicategory.{u}}
    {UC : SmallQuasicategory.{u + 1}} (hC : UC = uliftSmallToLargeObject C₀) :
    (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 2, u + 1} ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (eId SSet.{u + 1} C₀)) ≫
      (uliftSmallToLargeHomIsoOfEq hC hC).hom =
    eId SSet.{u + 2} UC := by
  subst hC
  dsimp only [uliftSmallToLargeHomIsoOfEq, Iso.trans_hom]
  rw [eqToIso_refl, Iso.refl_hom, Category.comp_id]
  exact uliftSmallToLargeHomIso_map_id C₀

private theorem uliftSmallToLargeHomIsoOfEq_map_comp
    {C₀ D₀ E₀ : SmallQuasicategory.{u}} {UC UD UE : SmallQuasicategory.{u + 1}}
    (hC : UC = uliftSmallToLargeObject C₀)
    (hD : UD = uliftSmallToLargeObject D₀)
    (hE : UE = uliftSmallToLargeObject E₀) :
    Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1}
        (C₀ ⟶[SSet.{u + 1}] D₀) (D₀ ⟶[SSet.{u + 1}] E₀) ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (eComp SSet.{u + 1} C₀ D₀ E₀) ≫
      (uliftSmallToLargeHomIsoOfEq hC hE).hom =
    ((uliftSmallToLargeHomIsoOfEq hC hD).hom ⊗ₘ
      (uliftSmallToLargeHomIsoOfEq hD hE).hom) ≫
      eComp SSet.{u + 2} UC UD UE := by
  subst hC hD hE
  dsimp only [uliftSmallToLargeHomIsoOfEq, Iso.trans_hom]
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
  exact uliftSmallToLargeHomIso_map_comp C₀ D₀ E₀

/-- Object map embedding lifted `u`-small `κ`-closed quasicategories into `CatRexObject.{u} κ`. -/
def uliftCatRexKappaObject (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (x : coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ)) : CatRexObject.{u} κ :=
  ⟨uliftSmallToLargeObject x.down.1,
    isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.2
      ⟨x.down.1.1, x.down.1.2, 𝟙 _, categoricalEquivalences.id_mem _⟩,
    isKappaClosed_ulift_iff.2
      ((isKappaClosed_small_iff_hasKappaSmallColimits x.down.1 hκ).2 x.down.2)⟩

private theorem uliftCatRexKappaObject_fst (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (x : coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ)) :
    (uliftCatRexKappaObject κ hκ x).1 = uliftSmallToLargeObject x.down.1 :=
  rfl

private abbrev uliftCatRexKappaAmbientHomIso (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (x y : coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ)) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (x.down.1 ⟶[SSet.{u + 1}] y.down.1) ≅
      ((uliftCatRexKappaObject κ hκ x).1 ⟶[SSet.{u + 2}] (uliftCatRexKappaObject κ hκ y).1) :=
  uliftSmallToLargeHomIsoOfEq
    (uliftCatRexKappaObject_fst κ hκ x) (uliftCatRexKappaObject_fst κ hκ y)

private abbrev smallRexHomSubcomplex (κ : Cardinal.{u}) (C₀ D₀ : SmallQuasicategory.{u}) :
    (C₀ ⟶[SSet.{u + 1}] D₀).Subcomplex :=
  vertexSpannedSubcomplex
    (catInfinity.vertexPredicate (fun _ _ F ↦ PreservesKappaSmallColimits F κ) C₀ D₀)

private def subcomplexIsoOfULiftIso {A : SSet.{u + 1}} {B : SSet.{u + 2}}
    (RA : A _⦋0⦌ → Prop) (SB : B.Subcomplex)
    (eAmb : (SSet.uliftFunctor.{u + 2, u + 1}).obj A ≅ B)
    (hRange : Subcomplex.range
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (vertexSpannedSubcomplex RA).ι ≫ eAmb.hom) ≤ SB)
    (hInv : ∀ v : A _⦋0⦌, eAmb.hom.app (op ⦋0⦌) (ULift.up v) ∈ SB.obj (op ⦋0⦌) → RA v) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (vertexSpannedSubcomplex RA : SSet.{u + 1}) ≅
      (SB : SSet.{u + 2}) :=
  let homMap := Subcomplex.lift
    ((SSet.uliftFunctor.{u + 2, u + 1}).map (vertexSpannedSubcomplex RA).ι ≫ eAmb.hom) hRange
  { hom := homMap
    inv :=
      { app := fun ⟨n⟩ ↦ TypeCat.ofHom fun w ↦ ULift.up ⟨(eAmb.inv.app (op n) w.val).down,
          fun i ↦ by
            let w₀ : B _⦋0⦌ := B.map i.op w.val
            have hw₀ : w₀ ∈ SB.obj (op ⦋0⦌) := SB.map i.op w.property
            have hNat : A.map i.op (eAmb.inv.app (op n) w.val).down =
                (eAmb.inv.app (op ⦋0⦌) w₀).down :=
              congrArg ULift.down (NatTrans.naturality_apply eAmb.inv i.op w.val).symm
            rw [hNat]
            let u₀ : A _⦋0⦌ := (eAmb.inv.app (op ⦋0⦌) w₀).down
            have hu₀ : eAmb.hom.app (op ⦋0⦌) (ULift.up u₀) = w₀ := by
              simpa only [u₀, ULift.up_down, NatTrans.comp_app, ConcreteCategory.comp_apply,
                NatTrans.id_app, ConcreteCategory.id_apply] using
                ConcreteCategory.congr_hom (NatTrans.congr_app eAmb.inv_hom_id (op ⦋0⦌)) w₀
            apply hInv u₀
            rw [hu₀]
            exact hw₀⟩
        naturality := fun ⟨_⟩ ⟨_⟩ f ↦ by
          apply ConcreteCategory.hom_ext
          intro w
          apply ULift.ext; apply Subtype.ext
          exact congrArg ULift.down (NatTrans.naturality_apply eAmb.inv f w.val) }
    hom_inv_id := by
      have hHomVal : ∀ d z, (homMap.app d z).val = eAmb.hom.app d (ULift.up z.down.val) :=
        fun d z ↦ by
          simpa only [homMap, NatTrans.comp_app, ConcreteCategory.comp_apply,
            subcomplex_ι_app_large, uliftFunctor_map_app_down, subcomplex_ι_app_small] using
            ConcreteCategory.congr_hom (NatTrans.congr_app (Subcomplex.lift_ι _ hRange) d) z
      apply NatTrans.ext; funext ⟨n⟩; apply ConcreteCategory.hom_ext; intro z
      apply ULift.ext; apply Subtype.ext
      change (eAmb.inv.app (op n) (homMap.app (op n) z).val).down = z.down.val
      rw [hHomVal (op n) z]
      simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app,
        ConcreteCategory.id_apply] using
        congrArg ULift.down
          (ConcreteCategory.congr_hom (NatTrans.congr_app eAmb.hom_inv_id (op n))
            (show ((SSet.uliftFunctor.{u + 2, u + 1}).obj A).obj (op n) from ULift.up z.down.val))
    inv_hom_id := (cancel_mono SB.ι).1 (by
      rw [Category.assoc, Category.id_comp, Subcomplex.lift_ι _ hRange]
      apply NatTrans.ext; funext ⟨n⟩; apply ConcreteCategory.hom_ext; intro w
      change eAmb.hom.app (op n)
        (((SSet.uliftFunctor.{u + 2, u + 1}).map (vertexSpannedSubcomplex RA).ι).app (op n)
          (ULift.up ⟨(eAmb.inv.app (op n) w.val).down, _⟩)) = SB.ι.app (op n) w
      rw [uliftFunctor_map_app, subcomplex_ι_app_small, subcomplex_ι_app_large]
      simpa only [ULift.up_down, NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app,
        ConcreteCategory.id_apply] using
        ConcreteCategory.congr_hom (NatTrans.congr_app eAmb.inv_hom_id (op n)) w.val) }

private theorem subcomplexIsoOfULiftIso_hom_ι {A : SSet.{u + 1}} {B : SSet.{u + 2}}
    (RA : A _⦋0⦌ → Prop) (SB : B.Subcomplex)
    (eAmb : (SSet.uliftFunctor.{u + 2, u + 1}).obj A ≅ B)
    (hRange : Subcomplex.range
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (vertexSpannedSubcomplex RA).ι ≫ eAmb.hom) ≤ SB)
    (hInv : ∀ v : A _⦋0⦌, eAmb.hom.app (op ⦋0⦌) (ULift.up v) ∈ SB.obj (op ⦋0⦌) → RA v) :
    (subcomplexIsoOfULiftIso RA SB eAmb hRange hInv).hom ≫ SB.ι =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (vertexSpannedSubcomplex RA).ι ≫ eAmb.hom :=
  Subcomplex.lift_ι _ hRange

private theorem uliftSmallRexHom_range_le (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (x y : coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ)) :
    Subcomplex.range
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (smallRexHomSubcomplex κ x.down.1 y.down.1).ι ≫
          (uliftCatRexKappaAmbientHomIso κ hκ x y).hom) ≤
      catRexHom κ (uliftCatRexKappaObject κ hκ x) (uliftCatRexKappaObject κ hκ y) := by
  let C₀ := x.down.1
  let D₀ := y.down.1
  let : C₀.1.Quasicategory := C₀.2
  let : D₀.1.Quasicategory := D₀.2
  apply range_le_fullSubcategory_of_vertices
  intro z
  have hz : PreservesKappaSmallColimits (catInfinity.homVertexEquiv C₀ D₀ z.down.val) κ :=
    (mem_vertexSpannedSubcomplex_zero_iff _ z.down.val).1 z.down.property
  change PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
    (catInfinity.homVertexEquiv (uliftCatRexKappaObject κ hκ x).1
      (uliftCatRexKappaObject κ hκ y).1
      ((uliftCatRexKappaAmbientHomIso κ hκ x y).hom.app (op ⦋0⦌) (ULift.up z.down.val)))
  rw [uliftSmallToLargeHomIsoOfEq_vertex (κ := κ)
      (uliftCatRexKappaObject_fst κ hκ x) (uliftCatRexKappaObject_fst κ hκ y) z.down.val,
    preservesColimitsIndexedBy_isKappaSmall_ulift_iff hκ]
  exact (preservesKappaSmallColimits_iff_isColimitDiagram _ κ).1 hz

private theorem uliftSmallRexHom_mem_inv (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (x y : coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ))
    (v : (x.down.1 ⟶[SSet.{u + 1}] y.down.1) _⦋0⦌)
    (hv : (uliftCatRexKappaAmbientHomIso κ hκ x y).hom.app (op ⦋0⦌) (ULift.up v) ∈
      (catRexHom κ (uliftCatRexKappaObject κ hκ x)
        (uliftCatRexKappaObject κ hκ y)).obj (op ⦋0⦌)) :
    catInfinity.vertexPredicate (fun _ _ F ↦ PreservesKappaSmallColimits F κ)
      x.down.1 y.down.1 v := by
  let : x.down.1.1.Quasicategory := x.down.1.2
  let : y.down.1.1.Quasicategory := y.down.1.2
  have hMem : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
      (catInfinity.homVertexEquiv (uliftCatRexKappaObject κ hκ x).1
        (uliftCatRexKappaObject κ hκ y).1
        ((uliftCatRexKappaAmbientHomIso κ hκ x y).hom.app (op ⦋0⦌) (ULift.up v))) :=
    (mem_catRexHom_zero κ _ _ _).1 hv
  rw [uliftSmallToLargeHomIsoOfEq_vertex (κ := κ)
      (uliftCatRexKappaObject_fst κ hκ x) (uliftCatRexKappaObject_fst κ hκ y) v,
    preservesColimitsIndexedBy_isKappaSmall_ulift_iff hκ] at hMem
  exact (preservesKappaSmallColimits_iff_isColimitDiagram _ κ).2 hMem

/-- Isomorphism on Hom Kan complexes between `coherentYonedaLift (smallCatRexKappaSimplicial κ)`
and `catRexSimplicial κ`. -/
def uliftCatRexKappaHomIso (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (x y : coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ)) :
    letI := coherentYonedaLiftObjectEnrichment (smallCatRexKappaSimplicial.{u} κ)
    (x ⟶[SSet.{u + 2}] y) ≅
      (catRexHom κ (uliftCatRexKappaObject κ hκ x) (uliftCatRexKappaObject κ hκ y) : SSet.{u + 2}) :=
  subcomplexIsoOfULiftIso
    (catInfinity.vertexPredicate (fun _ _ F ↦ PreservesKappaSmallColimits F κ)
      x.down.1 y.down.1)
    (catRexHom κ (uliftCatRexKappaObject κ hκ x) (uliftCatRexKappaObject κ hκ y))
    (uliftCatRexKappaAmbientHomIso κ hκ x y)
    (uliftSmallRexHom_range_le κ hκ x y)
    (uliftSmallRexHom_mem_inv κ hκ x y)

private theorem uliftCatRexKappaHomIso_hom_ι (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (x y : coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ)) :
    (uliftCatRexKappaHomIso κ hκ x y).hom ≫
        (catRexHom κ (uliftCatRexKappaObject κ hκ x) (uliftCatRexKappaObject κ hκ y)).ι =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (smallRexHomSubcomplex κ x.down.1 y.down.1).ι ≫
        (uliftCatRexKappaAmbientHomIso κ hκ x y).hom :=
  subcomplexIsoOfULiftIso_hom_ι _ _ _ _ _

private theorem smallCatRexKappa_eId_ι (κ : Cardinal.{u})
    (a : smallCatRexKappaSimplicial.{u} κ) :
    eId SSet.{u + 1} a ≫ (smallRexHomSubcomplex κ a.1 a.1).ι = eId SSet.{u + 1} a.1 :=
  Subcomplex.lift_ι _ ((catRexKappa_isSimplicialSubcategoryData.{u} κ).range_eId_le a)

private theorem smallCatRexKappa_eComp_ι (κ : Cardinal.{u})
    (a b c : smallCatRexKappaSimplicial.{u} κ) :
    eComp SSet.{u + 1} a b c ≫ (smallRexHomSubcomplex κ a.1 c.1).ι =
      ((smallRexHomSubcomplex κ a.1 b.1).ι ⊗ₘ (smallRexHomSubcomplex κ b.1 c.1).ι) ≫
        eComp SSet.{u + 1} a.1 b.1 c.1 :=
  Subcomplex.lift_ι _ ((catRexKappa_isSimplicialSubcategoryData.{u} κ).range_eComp_le a b c)

private theorem uliftCatRexKappaToCatRexSimplicial_map_id (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (x : coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ)) :
    letI := coherentYonedaLiftObjectEnrichment (smallCatRexKappaSimplicial.{u} κ)
    letI := catRexEnrichedCategory κ
    eId SSet.{u + 2} x ≫ (uliftCatRexKappaHomIso κ hκ x x).hom =
      eId SSet.{u + 2} (uliftCatRexKappaObject κ hκ x) := by
  let := coherentYonedaLiftObjectEnrichment (smallCatRexKappaSimplicial.{u} κ)
  let := catRexEnrichedCategory κ
  apply (cancel_mono (catRexHom κ (uliftCatRexKappaObject κ hκ x)
    (uliftCatRexKappaObject κ hκ x)).ι).1
  rw [Category.assoc, uliftCatRexKappaHomIso_hom_ι κ hκ x x,
    show eId SSet.{u + 2} (uliftCatRexKappaObject κ hκ x) ≫
        (catRexHom κ (uliftCatRexKappaObject κ hκ x) (uliftCatRexKappaObject κ hκ x)).ι =
      eId SSet.{u + 2} (uliftCatRexKappaObject κ hκ x).1 from
      Subcomplex.lift_ι _ (range_eId_le_catRexHom κ _)]
  change (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 2, u + 1} ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (eId SSet.{u + 1} x.down)) ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (smallRexHomSubcomplex κ x.down.1 x.down.1).ι ≫
      (uliftCatRexKappaAmbientHomIso κ hκ x x).hom =
    eId SSet.{u + 2} (uliftCatRexKappaObject κ hκ x).1
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
    smallCatRexKappa_eId_ι κ x.down]
  exact uliftSmallToLargeHomIsoOfEq_map_id (uliftCatRexKappaObject_fst κ hκ x)

private theorem uliftCatRexKappaToCatRexSimplicial_map_comp (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (x y z : coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ)) :
    letI := coherentYonedaLiftObjectEnrichment (smallCatRexKappaSimplicial.{u} κ)
    letI := catRexEnrichedCategory κ
    eComp SSet.{u + 2} x y z ≫ (uliftCatRexKappaHomIso κ hκ x z).hom =
      ((uliftCatRexKappaHomIso κ hκ x y).hom ⊗ₘ (uliftCatRexKappaHomIso κ hκ y z).hom) ≫
        eComp SSet.{u + 2} (uliftCatRexKappaObject κ hκ x)
          (uliftCatRexKappaObject κ hκ y) (uliftCatRexKappaObject κ hκ z) := by
  let := coherentYonedaLiftObjectEnrichment (smallCatRexKappaSimplicial.{u} κ)
  let := catRexEnrichedCategory κ
  apply (cancel_mono (catRexHom κ (uliftCatRexKappaObject κ hκ x)
    (uliftCatRexKappaObject κ hκ z)).ι).1
  rw [Category.assoc, uliftCatRexKappaHomIso_hom_ι κ hκ x z,
    Category.assoc,
    show eComp SSet.{u + 2} (uliftCatRexKappaObject κ hκ x) (uliftCatRexKappaObject κ hκ y)
        (uliftCatRexKappaObject κ hκ z) ≫
        (catRexHom κ (uliftCatRexKappaObject κ hκ x) (uliftCatRexKappaObject κ hκ z)).ι =
      ((catRexHom κ (uliftCatRexKappaObject κ hκ x) (uliftCatRexKappaObject κ hκ y)).ι ⊗ₘ
        (catRexHom κ (uliftCatRexKappaObject κ hκ y) (uliftCatRexKappaObject κ hκ z)).ι) ≫
        eComp SSet.{u + 2} (uliftCatRexKappaObject κ hκ x).1
          (uliftCatRexKappaObject κ hκ y).1 (uliftCatRexKappaObject κ hκ z).1 from
      Subcomplex.lift_ι _ (range_eComp_le_catRexHom κ _ _ _),
    ← Category.assoc ((uliftCatRexKappaHomIso κ hκ x y).hom ⊗ₘ
      (uliftCatRexKappaHomIso κ hκ y z).hom),
    MonoidalCategory.tensorHom_comp_tensorHom,
    uliftCatRexKappaHomIso_hom_ι κ hκ x y,
    uliftCatRexKappaHomIso_hom_ι κ hκ y z]
  change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1} _ _ ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (eComp SSet.{u + 1} x.down y.down z.down)) ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (smallRexHomSubcomplex κ x.down.1 z.down.1).ι ≫
      (uliftCatRexKappaAmbientHomIso κ hκ x z).hom =
    (((SSet.uliftFunctor.{u + 2, u + 1}).map (smallRexHomSubcomplex κ x.down.1 y.down.1).ι ≫
        (uliftCatRexKappaAmbientHomIso κ hκ x y).hom) ⊗ₘ
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (smallRexHomSubcomplex κ y.down.1 z.down.1).ι ≫
        (uliftCatRexKappaAmbientHomIso κ hκ y z).hom)) ≫
      eComp SSet.{u + 2} (uliftCatRexKappaObject κ hκ x).1
        (uliftCatRexKappaObject κ hκ y).1 (uliftCatRexKappaObject κ hκ z).1
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
    smallCatRexKappa_eComp_ι κ x.down y.down z.down, CategoryTheory.Functor.map_comp_assoc,
    ← Functor.LaxMonoidal.μ_natural_assoc,
    uliftSmallToLargeHomIsoOfEq_map_comp
      (uliftCatRexKappaObject_fst κ hκ x)
      (uliftCatRexKappaObject_fst κ hκ y)
      (uliftCatRexKappaObject_fst κ hκ z),
    MonoidalCategory.tensorHom_comp_tensorHom_assoc]

/-- Simplicial functor `coherentYonedaLift (smallCatRexKappaSimplicial κ) ⟶ catRexSimplicial κ`. -/
def uliftCatRexKappaToCatRexSimplicial (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ) ⟶ catRexSimplicial κ :=
  letI := coherentYonedaLiftObjectEnrichment (smallCatRexKappaSimplicial.{u} κ)
  letI := catRexEnrichedCategory κ
  { obj := uliftCatRexKappaObject κ hκ
    map := fun x y ↦ (uliftCatRexKappaHomIso κ hκ x y).hom
    map_id := uliftCatRexKappaToCatRexSimplicial_map_id κ hκ
    map_comp := uliftCatRexKappaToCatRexSimplicial_map_comp κ hκ }

/-- Canonical functor `(SSet.uliftFunctor.{u + 2, u + 1}).obj (HigherToposTheory.catRexKappa.{u, u} κ : SSet.{u + 1}) ⟶ catRex κ`
sending each `u`-small `κ`-closed quasicategory `C₀` to `C₀↑`. -/
def uliftCatRexKappaToCatRex (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (HigherToposTheory.catRexKappa.{u, u} κ : SSet.{u + 1}) ⟶
      catRex κ :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map (smallCatRexKappaNerveIso.{u} κ).inv ≫
    (coherentYonedaLiftNerveIso (smallCatRexKappaSimplicial.{u} κ)).hom ≫
    simplicialNerveFunctor.map (uliftCatRexKappaToCatRexSimplicial κ hκ)

/-- `uliftCatRexKappaToCatRex κ hκ` is a categorical equivalence, identifying the universe lift
of the `u`-small `HigherToposTheory.catRexKappa.{u, u} κ` (HTT Notation 5.5.7.7) with `catRex κ`. -/
theorem categoricalEquivalences_uliftCatRexKappaToCatRex (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    categoricalEquivalences (uliftCatRexKappaToCatRex κ hκ) := by
  let := coherentYonedaLiftObjectEnrichment (smallCatRexKappaSimplicial.{u} κ)
  have hKanSrc : ∀ a b : coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ),
      (a ⟶[SSet.{u + 2}] b).KanComplex := fun a b ↦ by
    let : (catRexHom κ (uliftCatRexKappaObject κ hκ a)
        (uliftCatRexKappaObject κ hκ b) : SSet.{u + 2}).KanComplex :=
      kanComplex_catRexHom κ _ _
    exact kanComplex_of_iso (uliftCatRexKappaHomIso κ hκ a b)
  let := hKanSrc
  let : ∀ a b : catRexSimplicial κ, (a ⟶[SSet.{u + 2}] b).KanComplex :=
    fun a b ↦ kanComplex_catRexHom κ a b
  let : (simplicialNerveFunctor.obj
      (coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ))).Quasicategory :=
    @SimplicialNerve.quasicategory
      (ForgetEnrichment SSet.{u + 2} (coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ))) _ _
      hKanSrc
  let : (catRex κ).Quasicategory := catRex_quasicategory κ
  have hFFSimp : SimplicialFunctor.IsFullyFaithful (uliftCatRexKappaToCatRexSimplicial κ hκ) := by
    intro a b
    change IsIso (simplicialGeometricWeakEquivalences.Q.map
      (uliftCatRexKappaHomIso κ hκ a b).hom)
    exact Localization.inverts simplicialGeometricWeakEquivalences.Q
      simplicialGeometricWeakEquivalences _ (simplicialGeometricWeakEquivalences.of_isIso _)
  have hFFNerve : SimplicialMap.IsFullyFaithful
      (simplicialNerveFunctor.map (uliftCatRexKappaToCatRexSimplicial κ hκ)) :=
    (SimplicialFunctor.isFullyFaithful_iff_coherentNerve
      (uliftCatRexKappaToCatRexSimplicial κ hκ)).1 hFFSimp
  have hEssNerve : SimplicialMap.IsEssentiallySurjective
      (simplicialNerveFunctor.map (uliftCatRexKappaToCatRexSimplicial κ hκ)) := by
    refine ⟨fun Y₀ ↦ ?_⟩
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective Y₀
    let C : CatRexObject.{u} κ := coherentNerveVertexEquiv (catRexSimplicial κ) y
    let : C.1.1.Quasicategory := C.1.2
    obtain ⟨C₀, hC₀q, e, he⟩ :=
      isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.1 C.2.1
    let : C₀.Quasicategory := hC₀q
    let : ((SSet.uliftFunctor.{u + 1, u}).obj C₀).Quasicategory :=
      (quasicategory_ulift_iff C₀).2 hC₀q
    obtain ⟨eInv, he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
    have heInv : categoricalEquivalences eInv :=
      (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, he2, he1⟩
    have hC₀Closed : IsKappaClosed C₀ κ :=
      isKappaClosed_ulift_iff.1 (C.2.2.of_categoricalEquivalences heInv)
    let xDown : smallCatRexKappaSimplicial.{u} κ :=
      ⟨⟨C₀, hC₀q⟩, (isKappaClosed_small_iff_hasKappaSmallColimits ⟨C₀, hC₀q⟩ hκ).1 hC₀Closed⟩
    let xObj : coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ) :=
      coherentYonedaLiftObject xDown
    let x : (simplicialNerveFunctor.obj
        (coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ))) _⦋0⦌ :=
      (coherentNerveVertexEquiv (coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ))).symm xObj
    have hMapX : (simplicialNerveFunctor.map
        (uliftCatRexKappaToCatRexSimplicial κ hκ)).app (op ⦋0⦌) x =
        (coherentNerveVertexEquiv (catRexSimplicial κ)).symm
          (uliftCatRexKappaObject κ hκ xObj) := by
      apply (coherentNerveVertexEquiv (catRexSimplicial κ)).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_naturality]
      change uliftCatRexKappaObject κ hκ
        (coherentNerveVertexEquiv
          (coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ)) x) = _
      rw [Equiv.apply_symm_apply]
    obtain ⟨iso⟩ := catRex_homotopyIso_of_categoricalEquivalences
      (C := uliftCatRexKappaObject κ hκ xObj) (D := C) e he
    have hy : (coherentNerveVertexEquiv (catRexSimplicial κ)).symm C = y :=
      Equiv.symm_apply_apply _ y
    exact ⟨HomotopyCategory.mk x, ⟨eqToIso (congrArg HomotopyCategory.mk hMapX) ≪≫ iso ≪≫
      eqToIso (congrArg HomotopyCategory.mk hy)⟩⟩
  have hCatNerve : categoricalEquivalences
      (simplicialNerveFunctor.map (uliftCatRexKappaToCatRexSimplicial κ hκ)) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hFFNerve, hEssNerve⟩)
  let : IsIso ((SSet.uliftFunctor.{u + 2, u + 1}).map (smallCatRexKappaNerveIso.{u} κ).inv) :=
    ((SSet.uliftFunctor.{u + 2, u + 1}).mapIso (smallCatRexKappaNerveIso.{u} κ).symm).isIso_hom
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso
        (coherentYonedaLiftNerveIso (smallCatRexKappaSimplicial.{u} κ)).hom)
      hCatNerve)

private theorem uliftSmallCatRexKappa_quasicategory (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (HigherToposTheory.catRexKappa.{u, u} κ : SSet.{u + 1})).Quasicategory := by
  let := coherentYonedaLiftObjectEnrichment (smallCatRexKappaSimplicial.{u} κ)
  have hKanSrc : ∀ a b : coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ),
      (a ⟶[SSet.{u + 2}] b).KanComplex := fun a b ↦ by
    let : (catRexHom κ (uliftCatRexKappaObject κ hκ a)
        (uliftCatRexKappaObject κ hκ b) : SSet.{u + 2}).KanComplex :=
      kanComplex_catRexHom κ _ _
    exact kanComplex_of_iso (uliftCatRexKappaHomIso κ hκ a b)
  let : (simplicialNerveFunctor.obj
      (coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ))).Quasicategory :=
    @SimplicialNerve.quasicategory
      (ForgetEnrichment SSet.{u + 2} (coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ))) _ _
      hKanSrc
  let e : (SSet.uliftFunctor.{u + 2, u + 1}).obj
      (HigherToposTheory.catRexKappa.{u, u} κ : SSet.{u + 1}) ≅
      simplicialNerveFunctor.obj (coherentYonedaLift (smallCatRexKappaSimplicial.{u} κ)) :=
    (SSet.uliftFunctor.{u + 2, u + 1}).mapIso (smallCatRexKappaNerveIso.{u} κ).symm ≪≫
      coherentYonedaLiftNerveIso (smallCatRexKappaSimplicial.{u} κ)
  exact quasicategory_of_iso e.symm

/-- Chosen homotopy inverse `catRex κ ⟶ ulift(HigherToposTheory.catRexKappa.{u, u} κ)` to
`uliftCatRexKappaToCatRex κ hκ`. -/
def catRexToUliftCatRexKappa (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    catRex κ ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (HigherToposTheory.catRexKappa.{u, u} κ : SSet.{u + 1}) :=
  letI := uliftSmallCatRexKappa_quasicategory κ hκ
  letI : (catRex κ).Quasicategory := catRex_quasicategory κ
  ((categoricalEquivalences_iff_exists_inverse (uliftCatRexKappaToCatRex κ hκ)).1
    (categoricalEquivalences_uliftCatRexKappaToCatRex κ hκ)).choose

theorem areHomotopic_uliftCatRexKappaToCatRex_comp_inv (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    AreHomotopic (uliftCatRexKappaToCatRex κ hκ ≫ catRexToUliftCatRexKappa κ hκ)
      (𝟙 ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (HigherToposTheory.catRexKappa.{u, u} κ : SSet.{u + 1}))) :=
  let := uliftSmallCatRexKappa_quasicategory κ hκ
  let : (catRex κ).Quasicategory := catRex_quasicategory κ
  (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    ((categoricalEquivalences_iff_exists_inverse (uliftCatRexKappaToCatRex κ hκ)).1
      (categoricalEquivalences_uliftCatRexKappaToCatRex κ hκ)).choose_spec.1

theorem areHomotopic_inv_comp_uliftCatRexKappaToCatRex (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    AreHomotopic (catRexToUliftCatRexKappa κ hκ ≫ uliftCatRexKappaToCatRex κ hκ)
      (𝟙 (catRex κ)) :=
  let := uliftSmallCatRexKappa_quasicategory κ hκ
  let : (catRex κ).Quasicategory := catRex_quasicategory κ
  (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    ((categoricalEquivalences_iff_exists_inverse (uliftCatRexKappaToCatRex κ hκ)).1
      (categoricalEquivalences_uliftCatRexKappaToCatRex κ hκ)).choose_spec.2

theorem categoricalEquivalences_catRexToUliftCatRexKappa (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    categoricalEquivalences (catRexToUliftCatRexKappa κ hκ) := by
  let := uliftSmallCatRexKappa_quasicategory κ hκ
  let : (catRex κ).Quasicategory := catRex_quasicategory κ
  have hSpec := ((categoricalEquivalences_iff_exists_inverse (uliftCatRexKappaToCatRex κ hκ)).1
    (categoricalEquivalences_uliftCatRexKappaToCatRex κ hκ)).choose_spec
  exact (categoricalEquivalences_iff_exists_inverse (catRexToUliftCatRexKappa κ hκ)).2
    ⟨uliftCatRexKappaToCatRex κ hκ, hSpec.2, hSpec.1⟩

/-- The localization functor `Ind_κ : ulift(HigherToposTheory.catRexKappa.{u, u} κ) ⟶ HigherToposTheory.largePrLKappa.{u} κ`
on the subcomplexes of HTT Notation 5.5.7.7 (**HTT Proposition 5.5.7.10**). -/
def indKappaCatRexKappaFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (HigherToposTheory.catRexKappa.{u, u} κ : SSet.{u + 1}) ⟶
      (HigherToposTheory.largePrLKappa.{u} κ : SSet.{u + 2}) :=
  uliftCatRexKappaToCatRex κ hκ ≫ indKappaRexFunctor κ hκ ≫ (prLKappaIsoLargePrLKappa κ hκ).hom

/-- Right adjoint `HigherToposTheory.largePrLKappa.{u} κ ⟶ ulift(HigherToposTheory.catRexKappa.{u, u} κ)`
on the subcomplexes of HTT Notation 5.5.7.7. -/
def largePrLKappaCompactToUliftCatRexKappa (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    (HigherToposTheory.largePrLKappa.{u} κ : SSet.{u + 2}) ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (HigherToposTheory.catRexKappa.{u, u} κ : SSet.{u + 1}) :=
  (prLKappaIsoLargePrLKappa κ hκ).inv ≫ prLKappaCompactFunctor κ hκ ≫
    catRexToUliftCatRexKappa κ hκ

/-- Full faithfulness of `largePrLKappaCompactToUliftCatRexKappa κ hκ`. -/
theorem isFullyFaithful_largePrLKappaCompactToUliftCatRexKappa (κ : Cardinal.{u})
    (hκ : κ.IsRegular) :
    SimplicialMap.IsFullyFaithful (largePrLKappaCompactToUliftCatRexKappa κ hκ) :=
  isFullyFaithful_comp
    (isFullyFaithful_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso (prLKappaIsoLargePrLKappa κ hκ).inv))
    (isFullyFaithful_comp (isFullyFaithful_prLKappaCompactFunctor κ hκ)
      (isFullyFaithful_of_categoricalEquivalences
        (categoricalEquivalences_catRexToUliftCatRexKappa κ hκ)))

/-- `indKappaCatRexKappaFunctor κ hκ` is left adjoint to `largePrLKappaCompactToUliftCatRexKappa κ hκ`. -/
theorem isQuasicategoryLeftAdjoint_indKappaCatRexKappaFunctor (κ : Cardinal.{u})
    (hκ : κ.IsRegular) :
    IsQuasicategoryLeftAdjoint (indKappaCatRexKappaFunctor κ hκ)
      (largePrLKappaCompactToUliftCatRexKappa κ hκ) := by
  let := uliftSmallCatRexKappa_quasicategory κ hκ
  let : (catRex κ).Quasicategory := catRex_quasicategory κ
  let : (prLKappa κ).Quasicategory := prLKappa_quasicategory κ
  let : (HigherToposTheory.largePrLKappa.{u} κ : SSet.{u + 2}).Quasicategory :=
    quasicategory_of_iso (prLKappaIsoLargePrLKappa κ hκ)
  refine (isQuasicategoryLeftAdjoint_indKappaRexFunctor κ hκ).of_categoricalEquivalences
    (a := uliftCatRexKappaToCatRex κ hκ) (b := (prLKappaIsoLargePrLKappa κ hκ).inv)
    (categoricalEquivalences_uliftCatRexKappaToCatRex κ hκ)
    (categoricalEquivalences.of_isIso (prLKappaIsoLargePrLKappa κ hκ).inv) ?_ ?_
  · dsimp only [indKappaCatRexKappaFunctor]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact AreHomotopic.refl _
  · dsimp only [largePrLKappaCompactToUliftCatRexKappa]
    rw [Category.assoc, Category.assoc]
    simpa only [Category.comp_id] using
      ((areHomotopic_inv_comp_uliftCatRexKappaToCatRex κ hκ).comp_left
        (prLKappaCompactFunctor κ hκ)).comp_left (prLKappaIsoLargePrLKappa κ hκ).inv

/-- **HTT Proposition 5.5.7.10 (part 1, Notation 5.5.7.7 model)**:
`indKappaCatRexKappaFunctor κ hκ : ulift(HigherToposTheory.catRexKappa.{u, u} κ) ⟶ HigherToposTheory.largePrLKappa.{u} κ`
is a localization functor. -/
theorem isLocalizationFunctor_indKappaCatRexKappaFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    IsLocalizationFunctor (indKappaCatRexKappaFunctor κ hκ) :=
  ⟨largePrLKappaCompactToUliftCatRexKappa κ hκ,
    isQuasicategoryLeftAdjoint_indKappaCatRexKappaFunctor κ hκ,
    isFullyFaithful_largePrLKappaCompactToUliftCatRexKappa κ hκ⟩

/-- On every `u`-small `κ`-closed quasicategory `C₀`, `indKappaCatRexKappaFunctor κ hκ` evaluates
up to isomorphism in `h(HigherToposTheory.largePrLKappa.{u} κ)` to `Ind_κ(C₀)`. -/
theorem indKappaCatRexKappaFunctor_obj_iso_indObjects {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (C₀ : SmallQuasicategory.{u}) (hC₀ : IsKappaClosed C₀.1 κ) :
    letI : C₀.1.Quasicategory := C₀.2
    let v₀ : (HigherToposTheory.catRexKappa.{u, u} κ : SSet.{u + 1}) _⦋0⦌ :=
      ⟨catInfinity.vertexEquiv.symm C₀, (mem_smallCatRexKappa_zero_iff hκ C₀).2 hC₀⟩
    Nonempty
      (HomotopyCategory.mk ((indKappaCatRexKappaFunctor κ hκ).app (op ⦋0⦌) (ULift.up v₀)) ≅
        HomotopyCategory.mk ((prLKappaIsoLargePrLKappa κ hκ).hom.app (op ⦋0⦌)
          ((coherentNerveVertexEquiv (prLKappaSimplicial κ)).symm
            (indObjectsPrLKappa hC₀)))) := by
  let : C₀.1.Quasicategory := C₀.2
  intro v₀
  let xDown : smallCatRexKappaSimplicial.{u} κ :=
    ⟨C₀, (isKappaClosed_small_iff_hasKappaSmallColimits C₀ hκ).1 hC₀⟩
  let w₀ : (simplicialNerveFunctor.obj (smallCatRexKappaSimplicial.{u} κ)) _⦋0⦌ :=
    (coherentNerveVertexEquiv (smallCatRexKappaSimplicial.{u} κ)).symm xDown
  have hw₀ : (smallCatRexKappaNerveIso.{u} κ).hom.app (op ⦋0⦌) w₀ = v₀ := by
    apply Subtype.ext
    change ((smallCatRexKappaNerveIso.{u} κ).hom ≫
      (HigherToposTheory.catRexKappa.{u, u} κ).ι).app (op ⦋0⦌) w₀ = catInfinity.vertexEquiv.symm C₀
    rw [smallCatRexKappaNerveIso_hom_ι]
    apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply]
    change coherentNerveVertexEquiv catInfinitySimplicial.{u}
      ((simplicialNerveFunctor.map _).app (op ⦋0⦌) w₀) = C₀
    rw [coherentNerveVertexEquiv_naturality]
    change ((catRexKappa_isSimplicialSubcategoryData.{u} κ).simplicialSubcategoryInclusion).obj
      (coherentNerveVertexEquiv (smallCatRexKappaSimplicial.{u} κ) w₀) = C₀
    rw [Equiv.apply_symm_apply]
    rfl
  have hInvV₀ : (smallCatRexKappaNerveIso.{u} κ).inv.app (op ⦋0⦌) v₀ = w₀ := by
    rw [← hw₀]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (smallCatRexKappaNerveIso.{u} κ).hom_inv_id (op ⦋0⦌)) w₀
  have hVtx : (uliftCatRexKappaToCatRex κ hκ).app (op ⦋0⦌) (ULift.up v₀) =
      (coherentNerveVertexEquiv (catRexSimplicial κ)).symm
        (uliftCatRexKappaObject κ hκ (coherentYonedaLiftObject xDown)) := by
    apply (coherentNerveVertexEquiv (catRexSimplicial κ)).injective
    rw [Equiv.apply_symm_apply]
    dsimp only [uliftCatRexKappaToCatRex]
    change coherentNerveVertexEquiv (catRexSimplicial κ)
      ((simplicialNerveFunctor.map (uliftCatRexKappaToCatRexSimplicial κ hκ)).app (op ⦋0⦌)
        ((coherentYonedaLiftNerveIso (smallCatRexKappaSimplicial.{u} κ)).hom.app (op ⦋0⦌)
          (ULift.up ((smallCatRexKappaNerveIso.{u} κ).inv.app (op ⦋0⦌) v₀)))) = _
    rw [hInvV₀, coherentNerveVertexEquiv_naturality,
      coherentYonedaLiftNerveIso_vertex, Equiv.apply_symm_apply]
    rfl
  obtain ⟨iso⟩ := indKappaRexFunctor_obj_iso_indObjects hκ
    (uliftCatRexKappaObject κ hκ (coherentYonedaLiftObject xDown)) hC₀
    (𝟙 _) (categoricalEquivalences.id_mem _)
  have hApp : (indKappaCatRexKappaFunctor κ hκ).app (op ⦋0⦌) (ULift.up v₀) =
      (prLKappaIsoLargePrLKappa κ hκ).hom.app (op ⦋0⦌)
        ((indKappaRexFunctor κ hκ).app (op ⦋0⦌)
          ((coherentNerveVertexEquiv (catRexSimplicial κ)).symm
            (uliftCatRexKappaObject κ hκ (coherentYonedaLiftObject xDown)))) := by
    dsimp only [indKappaCatRexKappaFunctor]
    change (prLKappaIsoLargePrLKappa κ hκ).hom.app (op ⦋0⦌)
      ((indKappaRexFunctor κ hκ).app (op ⦋0⦌)
        ((uliftCatRexKappaToCatRex κ hκ).app (op ⦋0⦌) (ULift.up v₀))) = _
    rw [hVtx]
  rw [hApp]
  exact ⟨(SSet.mapHomotopyCategory (prLKappaIsoLargePrLKappa κ hκ).hom).mapIso iso⟩

/-- **HTT Proposition 5.5.7.10 (part 2, right adjoint on Notation 5.5.7.7 model)**: for `κ > ω`,
`largePrLKappaCompactToUliftCatRexKappa κ hκ` is a categorical equivalence. -/
theorem categoricalEquivalences_largePrLKappaCompactToUliftCatRexKappa_of_aleph0_lt
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ) :
    categoricalEquivalences (largePrLKappaCompactToUliftCatRexKappa κ hκ) :=
  categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso (prLKappaIsoLargePrLKappa κ hκ).inv)
    (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_prLKappaCompactFunctor_of_aleph0_lt hκ hω)
      (categoricalEquivalences_catRexToUliftCatRexKappa κ hκ))

/-- **HTT Proposition 5.5.7.10 (part 2, Notation 5.5.7.7 model)**: for any uncountable regular
cardinal `κ > ω`, `indKappaCatRexKappaFunctor κ hκ` is a categorical equivalence. -/
theorem categoricalEquivalences_indKappaCatRexKappaFunctor_of_aleph0_lt
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ) :
    categoricalEquivalences (indKappaCatRexKappaFunctor κ hκ) :=
  categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftCatRexKappaToCatRex κ hκ)
    (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_indKappaRexFunctor_of_aleph0_lt hκ hω)
      (categoricalEquivalences.of_isIso (prLKappaIsoLargePrLKappa κ hκ).hom))

end

end HigherToposTheory.CompactlyGeneratedLocalization
