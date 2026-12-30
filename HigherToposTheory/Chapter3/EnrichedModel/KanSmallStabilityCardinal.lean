module

public import HigherToposTheory.Chapter3.EnrichedModel.KanUniverseLiftHomotopyLimits
public import HigherToposTheory.Chapter3.EnrichedModel.LargeLocalizedDiagram
public import HigherToposTheory.Chapter1.HomotopyLimitFilteredColimits

import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGeneratorSizes
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedPresentability
import HigherToposTheory.Chapter3.FiniteEquivalenceDetector
import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter1.DiagramGoodCellIntersections
import HigherToposTheory.Chapter1.DiagramCompactPushouts
import HigherToposTheory.Chapter1.FilteredOrdinaryNerve
import HigherToposTheory.Chapter1.SimplicialCategoryFilteredHoms
import HigherToposTheory.Chapter1.CoherentRealizationComponents
import HigherToposTheory.Chapter1.GeometricKanLifting
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.SmallObject.Iteration.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Elements

/-!
# `u`-small homotopy-limit stability cardinal for Kan–Quillen simplicial categories

For [HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923)
(April 9, 2017, printed p. 905; Hub `#3707`), this module discharges the `(hstab)` hypothesis of
`IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit` unconditionally for the
Kan–Quillen universe enlargement `SSet.uliftFunctor.{u + 1, u} : SSet.{u} ⥤ SSet.{u + 1}`:

* `ssetChangeBaseLift.{0, u + 1} : Cat_{SSet.{0}} ⥤ Cat_{SSet.{u + 1}}` sends `μ0`-presentable
  objects to `Cardinal.lift.{u + 1, 0} μ0`-presentable objects, and every
  `Cardinal.lift.{u + 1, 0} κ`-presentable object/arrow of `Cat_{SSet.{u + 1}}` lies in its
  essential image;
* the Bergner weak equivalences in `Cat_{SSet.{u + 1}}` are generated under
  `Cardinal.lift.{u + 1, 0} κ₁`-filtered colimits by `Cardinal.lift.{u + 1, 0} κ₁`-presentable
  weak equivalences for a `0`-small regular cardinal `κ₁ : Cardinal.{0}`;
* consequently, lifting the `0`-small generating trivial cofibrations `G₀` of `Cat_{SSet.{0}}`
  along `ssetChangeBaseLift.{0, u + 1}` yields a generating trivial cofibration family `G` of
  `Cat_{SSet.{u + 1}}` whose endpoints are `Cardinal.lift.{u + 1, 0} μ0`-presentable for a
  `0`-small regular cardinal `μ0 : Cardinal.{0}`;
* running the injective diagram weak-saturation generator construction (HTT Lemma A.2.8.3) and
  the homotopy-limit filtered-colimit stability argument (HTT Corollary A.3.6.18, step (2)) at an
  explicit `u`-small regular cardinal `κ_stab : Cardinal.{u}` yields
  `exists_small_stabilityCardinal_kanEnrichedCat`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra Opposite ConcreteCategory
open Cardinal.SharplyLT
open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open HigherToposTheory.JoyalBergner
open HigherToposTheory.SimplicialCategoryFilteredHoms
open HigherToposTheory.FiniteEquivalenceDetector
open HigherToposTheory.WeakExponentialLimit

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe u v w

attribute [local instance] enrichedCategory
attribute [local instance] Cardinal.fact_isRegular_aleph0
attribute [local instance] kanQuillenModelCategory
attribute [local instance] isMonoidal_weakEquivalences_kan

set_option backward.isDefEq.respectTransparency false

/-! ### Part 1: `ssetChangeBaseLift.{0, u + 1}` and presentability -/

section PresentabilityLift

private abbrev L0 :
    EnrichedCat.{0, 1, 0} SSet.{0} ⥤ EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1} :=
  ssetChangeBaseLift.{0, u + 1}

private theorem walkingArrowMap_id_eq {V : Type*} [Category V] [MonoidalCategory V]
    [HasInitial V]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
    (K : V) : walkingArrowMap (𝟙 K) = 𝟙 (walkingArrow K) :=
  WalkingArrow.ext K rfl rfl (Category.comp_id _)

private theorem walkingArrowMap_comp_eq {V : Type*} [Category V] [MonoidalCategory V]
    [HasInitial V]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
    {K L M : V} (f : K ⟶ L) (g : L ⟶ M) :
    walkingArrowMap (f ≫ g) = walkingArrowMap f ≫ walkingArrowMap g :=
  WalkingArrow.ext K rfl rfl (Category.comp_id _)

private def ssetULift_stdSimplexIso (n : SimplexCategory) :
    SSet.uliftFunctor.{u + 1, 0}.obj (SSet.stdSimplex.{0}.obj n) ≅ SSet.stdSimplex.{u + 1}.obj n :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := TypeCat.ofHom fun x ↦ ULift.up x.down.down
        inv := TypeCat.ofHom fun x ↦ ULift.up (ULift.up x.down)
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ ↦ rfl)

private def ssetChangeBaseLift_pointIso :
    L0.{u}.obj (point SSet.{0}) ≅ point SSet.{u + 1} := by
  let F : L0.{u}.obj (point SSet.{0}) ⟶ point SSet.{u + 1} :=
    { obj := fun _ ↦ PUnit.unit
      map := fun _ _ ↦
        { app := fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit
          naturality := fun _ _ _ ↦ rfl }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ _ ↦ rfl }
  have hbij : Function.Bijective F.obj :=
    ⟨fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ _ ↦ rfl, fun ⟨⟩ ↦ ⟨ULift.up PUnit.unit, rfl⟩⟩
  have hmap : ∀ x y : L0.{u}.obj (point SSet.{0}), IsIso (F.map x y) := fun _ _ ↦ by
    refine ⟨{ app := fun _ ↦ TypeCat.ofHom fun _ ↦ ULift.up PUnit.unit
              naturality := fun _ _ _ ↦ rfl }, ?_, ?_⟩
    · ext _ ⟨⟨⟩⟩; rfl
    · ext _ ⟨⟩; rfl
  have : IsIso F := isIso_of_bijective_of_hom_isIso F hbij hmap
  exact asIso F

private def ssetChangeBaseLift_addObject_arrowIso' :
    L0.{u}.mapArrow.obj (Arrow.mk (addObject SSet.{0})) ≅ Arrow.mk (addObject SSet.{u + 1}) := by
  let eEmpty : L0.{u}.obj (empty SSet.{0}) ≅ empty SSet.{u + 1} :=
    { hom := { obj := fun x ↦ x.down.elim, map := fun x _ ↦ x.down.elim,
               map_id := fun x ↦ x.down.elim, map_comp := fun x _ _ ↦ x.down.elim }
      inv := { obj := fun x ↦ x.elim, map := fun x _ ↦ x.elim,
               map_id := fun x ↦ x.elim, map_comp := fun x _ _ ↦ x.elim }
      hom_inv_id := EnrichedFunctor.ext _ (fun x ↦ x.down.elim) (fun x _ ↦ x.down.elim)
      inv_hom_id := EnrichedFunctor.ext _ (fun x ↦ x.elim) (fun x _ ↦ x.elim) }
  exact Arrow.isoMk eEmpty ssetChangeBaseLift_pointIso
    (EnrichedFunctor.ext _ (fun x ↦ x.down.elim) (fun x _ ↦ x.down.elim))

private theorem monoidal_μ_map_leftUnitor_hom_η' :
    Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, 0} (𝟙_ SSet.{0}) (𝟙_ SSet.{0}) ≫
      (SSet.uliftFunctor.{u + 1, 0}).map (λ_ (𝟙_ SSet.{0})).hom ≫
      Functor.OplaxMonoidal.η SSet.uliftFunctor.{u + 1, 0} =
    (Functor.OplaxMonoidal.η SSet.uliftFunctor.{u + 1, 0} ⊗ₘ
      Functor.OplaxMonoidal.η SSet.uliftFunctor.{u + 1, 0}) ≫ (λ_ (𝟙_ SSet.{u + 1})).hom := by
  have h1 := (Functor.LaxMonoidal.left_unitality SSet.uliftFunctor.{u + 1, 0} (𝟙_ SSet.{0})).symm
  have h2 : Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, 0} (𝟙_ SSet.{0}) (𝟙_ SSet.{0}) ≫
      (SSet.uliftFunctor.{u + 1, 0}).map (λ_ (𝟙_ SSet.{0})).hom =
      (Functor.OplaxMonoidal.η SSet.uliftFunctor.{u + 1, 0} ▷
        (SSet.uliftFunctor.{u + 1, 0}).obj (𝟙_ SSet.{0})) ≫
      (λ_ ((SSet.uliftFunctor.{u + 1, 0}).obj (𝟙_ SSet.{0}))).hom := by
    rw [← h1, ← Category.assoc, ← Category.assoc, ← comp_whiskerRight,
      Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp]
  rw [← Category.assoc, h2, Category.assoc, ← leftUnitor_naturality, ← Category.assoc,
    ← tensorHom_def]

private def ssetChangeBaseLift_walkingArrow_iso (K : SSet.{0}) :
    L0.{u}.obj (walkingArrow K) ≅ walkingArrow ((SSet.uliftFunctor.{u + 1, 0}).obj K) := by
  have : PreservesColimitsOfSize.{0, 0} SSet.uliftFunctor.{u + 1, 0} :=
    preservesColimits_ssetULift.{0, u + 1}
  have hInit : IsInitial ((SSet.uliftFunctor.{u + 1, 0}).obj (⊥_ SSet.{0})) :=
    isColimitMapCoconeEmptyCoconeEquiv SSet.uliftFunctor.{u + 1, 0} _
      (isColimitOfPreserves SSet.uliftFunctor.{u + 1, 0} initialIsInitial)
  let mapObj : WalkingArrow.Obj.{0} K → WalkingArrow.Obj.{u + 1} ((SSet.uliftFunctor.{u + 1, 0}).obj K)
    | .source => .source
    | .target => .target
  let invObj : WalkingArrow.Obj.{u + 1} ((SSet.uliftFunctor.{u + 1, 0}).obj K) → WalkingArrow.Obj.{0} K
    | .source => .source
    | .target => .target
  let g : L0.{u}.obj (walkingArrow K) ⟶ walkingArrow ((SSet.uliftFunctor.{u + 1, 0}).obj K) :=
    { obj := fun x ↦ mapObj x.down
      map := fun ⟨a⟩ ⟨b⟩ ↦
        match a, b with
        | .source, .source => Functor.OplaxMonoidal.η SSet.uliftFunctor.{u + 1, 0}
        | .source, .target => 𝟙 _
        | .target, .source => hInit.to (⊥_ SSet.{u + 1})
        | .target, .target => Functor.OplaxMonoidal.η SSet.uliftFunctor.{u + 1, 0}
      map_id := fun ⟨a⟩ ↦ by
        cases a <;>
        · change (Functor.LaxMonoidal.ε _ ≫ (SSet.uliftFunctor.{u + 1, 0}).map (𝟙 _)) ≫
            Functor.OplaxMonoidal.η _ = 𝟙 _
          rw [(SSet.uliftFunctor.{u + 1, 0}).map_id, Category.comp_id, Functor.Monoidal.ε_η]
      map_comp := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ by
        cases a <;> cases b <;> cases c
        · change (Functor.LaxMonoidal.μ _ _ _ ≫ (SSet.uliftFunctor.{u + 1, 0}).map (λ_ _).hom) ≫
              Functor.OplaxMonoidal.η _ = (Functor.OplaxMonoidal.η _ ⊗ₘ Functor.OplaxMonoidal.η _) ≫
              (λ_ _).hom
          rw [Category.assoc, monoidal_μ_map_leftUnitor_hom_η']
        · change (Functor.LaxMonoidal.μ _ (𝟙_ SSet.{0}) K ≫
              (SSet.uliftFunctor.{u + 1, 0}).map (λ_ K).hom) ≫ 𝟙 _ =
            (Functor.OplaxMonoidal.η _ ⊗ₘ 𝟙 _) ≫ (λ_ ((SSet.uliftFunctor.{u + 1, 0}).obj K)).hom
          have h1 := (Functor.LaxMonoidal.left_unitality SSet.uliftFunctor.{u + 1, 0} K).symm
          rw [Category.comp_id, tensorHom_id, ← h1, ← Category.assoc, ← Category.assoc,
            ← comp_whiskerRight, Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp]
        · exact (hInit.isInitialObj (tensorLeft _) _).hom_ext _ _
        · change (Functor.LaxMonoidal.μ _ K (𝟙_ SSet.{0}) ≫
              (SSet.uliftFunctor.{u + 1, 0}).map (ρ_ K).hom) ≫ 𝟙 _ =
            (𝟙 _ ⊗ₘ Functor.OplaxMonoidal.η _) ≫ (ρ_ ((SSet.uliftFunctor.{u + 1, 0}).obj K)).hom
          have h1 := (Functor.LaxMonoidal.right_unitality SSet.uliftFunctor.{u + 1, 0} K).symm
          rw [Category.comp_id, id_tensorHom, ← h1, ← Category.assoc, ← Category.assoc,
            ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.η_ε,
            MonoidalCategory.whiskerLeft_id, Category.id_comp]
        · exact (hInit.isInitialObj (tensorRight _) _).hom_ext _ _
        · exact (hInit.isInitialObj (tensorRight _) _).hom_ext _ _
        · exact (hInit.isInitialObj (tensorLeft _) _).hom_ext _ _
        · change (Functor.LaxMonoidal.μ _ _ _ ≫ (SSet.uliftFunctor.{u + 1, 0}).map (λ_ _).hom) ≫
              Functor.OplaxMonoidal.η _ = (Functor.OplaxMonoidal.η _ ⊗ₘ Functor.OplaxMonoidal.η _) ≫
              (λ_ _).hom
          rw [Category.assoc, monoidal_μ_map_leftUnitor_hom_η'] }
  have : IsIso g := isIso_of_bijective_of_hom_isIso g
    ⟨fun ⟨a⟩ ⟨b⟩ h ↦ by cases a <;> cases b <;> simp [g, mapObj] at h ⊢,
     fun a ↦ ⟨ULift.up (invObj a), by cases a <;> rfl⟩⟩ fun ⟨a⟩ ⟨b⟩ ↦ by
      cases a <;> cases b
      · change IsIso (Functor.OplaxMonoidal.η SSet.uliftFunctor.{u + 1, 0}); infer_instance
      · change IsIso (𝟙 _); infer_instance
      · change IsIso (hInit.to (⊥_ SSet.{u + 1}))
        have heq : hInit.to (⊥_ SSet.{u + 1}) = (hInit.uniqueUpToIso initialIsInitial).hom :=
          hInit.hom_ext _ _
        rw [heq]; infer_instance
      · change IsIso (Functor.OplaxMonoidal.η SSet.uliftFunctor.{u + 1, 0}); infer_instance
  exact asIso g

private def ssetChangeBaseLift_walkingArrowMap_arrowIso' {X Y : SSet.{0}} (f : X ⟶ Y) :
    L0.{u}.mapArrow.obj (Arrow.mk (walkingArrowMap f)) ≅
      Arrow.mk (walkingArrowMap ((SSet.uliftFunctor.{u + 1, 0}).map f)) := by
  have : PreservesColimitsOfSize.{0, 0} SSet.uliftFunctor.{u + 1, 0} :=
    preservesColimits_ssetULift.{0, u + 1}
  have hInit : IsInitial ((SSet.uliftFunctor.{u + 1, 0}).obj (⊥_ SSet.{0})) :=
    isColimitMapCoconeEmptyCoconeEquiv SSet.uliftFunctor.{u + 1, 0} _
      (isColimitOfPreserves SSet.uliftFunctor.{u + 1, 0} initialIsInitial)
  refine Arrow.isoMk (ssetChangeBaseLift_walkingArrow_iso X) (ssetChangeBaseLift_walkingArrow_iso Y)
    (EnrichedFunctor.ext _ (fun ⟨a⟩ ↦ by cases a <;> rfl) fun ⟨a⟩ ⟨b⟩ ↦ ?_)
  cases a <;> cases b
  · change ((SSet.uliftFunctor.{u + 1, 0}).map (𝟙 _) ≫ Functor.OplaxMonoidal.η _) ≫ 𝟙 _ =
      Functor.OplaxMonoidal.η _ ≫ 𝟙 _
    simp
  · change ((SSet.uliftFunctor.{u + 1, 0}).map f ≫ 𝟙 _) ≫ 𝟙 _ =
      𝟙 _ ≫ (SSet.uliftFunctor.{u + 1, 0}).map f
    simp
  · exact hInit.hom_ext _ _
  · change ((SSet.uliftFunctor.{u + 1, 0}).map (𝟙 _) ≫ Functor.OplaxMonoidal.η _) ≫ 𝟙 _ =
      Functor.OplaxMonoidal.η _ ≫ 𝟙 _
    simp

/-- A `0`-small category with fewer than `Cardinal.lift.{u + 1, 0} κ` arrows is equivalent to a
`Type 0` small category with fewer than `κ` arrows. -/
private theorem exists_smallModel_of_hasCardinalLT_lift
    {κ : Cardinal.{0}} (J : Type (u + 1)) [SmallCategory J]
    (hJ : HasCardinalLT (Arrow J) (Cardinal.lift.{u + 1, 0} κ)) :
    ∃ (J₀ : Type 0) (_ : SmallCategory J₀),
      Nonempty (J₀ ≌ J) ∧ HasCardinalLT (Arrow J₀) κ := by
  have hsmallArrow : Small.{0} (Arrow J) := by
    have hlt : Cardinal.mk (Arrow J) < Cardinal.lift.{u + 1, 0} κ :=
      (hasCardinalLT_iff_cardinal_mk_lt _ _).1 hJ
    obtain ⟨β, -, hβ⟩ := Cardinal.lt_lift_iff.1 hlt
    have heq : Cardinal.mk (Arrow J) = Cardinal.mk (ULift.{u + 1, 0} β.out) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_out]; exact hβ.symm
    obtain ⟨eA⟩ := Cardinal.eq.1 heq
    exact ⟨β.out, ⟨eA.trans Equiv.ulift⟩⟩
  have hsmallObj : Small.{0} J :=
    small_of_injective (f := fun j : J ↦ Arrow.mk (𝟙 j)) fun _ _ h ↦ congrArg Comma.left h
  have hsmallHom (x y : J) : Small.{0} (x ⟶ y) :=
    small_of_injective (f := fun f : x ⟶ y ↦ Arrow.mk f) fun f g h ↦ by
      have : HEq f g := by cases h; rfl
      exact eq_of_heq this
  let J₀ := Shrink.{0} J
  let : SmallCategory J₀ :=
    { Hom := fun x y ↦ Shrink.{0} ((equivShrink.{0} J).symm x ⟶ (equivShrink.{0} J).symm y)
      id := fun x ↦ equivShrink.{0} _ (𝟙 _)
      comp := fun f g ↦ equivShrink.{0} _ ((equivShrink.{0} _).symm f ≫ (equivShrink.{0} _).symm g)
      id_comp := fun f ↦ by simp only [Equiv.symm_apply_apply, Category.id_comp, Equiv.apply_symm_apply]
      comp_id := fun f ↦ by simp only [Equiv.symm_apply_apply, Category.comp_id, Equiv.apply_symm_apply]
      assoc := fun f g h ↦ by simp only [Equiv.symm_apply_apply, Category.assoc] }
  let eqJ : J₀ ⥤ J :=
    { obj := (equivShrink.{0} J).symm
      map := fun f ↦ (equivShrink.{0} _).symm f
      map_id := fun _ ↦ (equivShrink.{0} _).symm_apply_apply _
      map_comp := fun _ _ ↦ (equivShrink.{0} _).symm_apply_apply _ }
  let invJ : J ⥤ J₀ :=
    { obj := equivShrink.{0} J
      map := fun {x y} f ↦ equivShrink.{0} _ (eqToHom ((equivShrink.{0} J).symm_apply_apply x) ≫
        f ≫ eqToHom ((equivShrink.{0} J).symm_apply_apply y).symm)
      map_id := fun x ↦ by
        change equivShrink.{0} _ _ = equivShrink.{0} _ (𝟙 _)
        simp
      map_comp := fun {x y z} f g ↦ by
        change equivShrink.{0} _ _ = equivShrink.{0} _ _
        simp only [Equiv.symm_apply_apply, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp] }
  let hff : eqJ.FullyFaithful :=
    { preimage := fun f ↦ equivShrink.{0} _ f
      map_preimage := fun f ↦ (equivShrink.{0} _).symm_apply_apply f
      preimage_map := fun f ↦ (equivShrink.{0} _).apply_symm_apply f }
  have : eqJ.Full := hff.full
  have : eqJ.Faithful := hff.faithful
  have : eqJ.EssSurj := ⟨fun j ↦ ⟨equivShrink.{0} J j, ⟨eqToIso ((equivShrink.{0} J).symm_apply_apply j)⟩⟩⟩
  have : eqJ.IsEquivalence := {}
  have hArrowEquiv : Arrow J₀ ≃ Arrow J :=
    { toFun := fun f ↦ Arrow.mk (eqJ.map f.hom)
      invFun := fun f ↦ Arrow.mk (invJ.map f.hom)
      left_inv := fun ⟨x, y, f⟩ ↦ by
        have hx : (equivShrink.{0} J) ((equivShrink.{0} J).symm x) = x :=
          (equivShrink.{0} J).apply_symm_apply x
        have hy : (equivShrink.{0} J) ((equivShrink.{0} J).symm y) = y :=
          (equivShrink.{0} J).apply_symm_apply y
        refine Arrow.ext hx hy ?_
        change invJ.map (eqJ.map f) = eqToHom hx ≫ f ≫ eqToHom hy.symm
        apply (equivShrink.{0} _).symm.injective
        change eqJ.map (invJ.map (eqJ.map f)) = eqJ.map (eqToHom hx ≫ f ≫ eqToHom hy.symm)
        rw [eqJ.map_comp, eqJ.map_comp, eqToHom_map, eqToHom_map]
        dsimp only [eqJ, invJ]
        simp only [Equiv.symm_apply_apply]
        rfl
      right_inv := fun ⟨x, y, f⟩ ↦ by
        have hx : (equivShrink.{0} J).symm ((equivShrink.{0} J) x) = x :=
          (equivShrink.{0} J).symm_apply_apply x
        have hy : (equivShrink.{0} J).symm ((equivShrink.{0} J) y) = y :=
          (equivShrink.{0} J).symm_apply_apply y
        refine Arrow.ext hx hy ?_
        change eqJ.map (invJ.map f) = eqToHom hx ≫ f ≫ eqToHom hy.symm
        dsimp only [eqJ, invJ]
        exact (equivShrink.{0} _).symm_apply_apply _ }
  have hlt0 : HasCardinalLT (Arrow J₀) κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    have hlt' : Cardinal.lift.{u + 1, 0} (Cardinal.mk (Arrow J₀)) < Cardinal.lift.{u + 1, 0} κ := by
      rw [← Cardinal.mk_uLift, Cardinal.mk_congr (Equiv.ulift.trans hArrowEquiv)]
      exact (hasCardinalLT_iff_cardinal_mk_lt _ _).1 hJ
    exact Cardinal.lift_lt.1 hlt'
  exact ⟨J₀, inferInstance, ⟨eqJ.asEquivalence⟩, hlt0⟩

private theorem ssetULift_isFinitelyPresentable (K : SSet.{0}) [IsFinitelyPresentable.{0} K] :
    IsFinitelyPresentable.{u + 1} (SSet.uliftFunctor.{u + 1, 0}.obj K) := by
  let S : ObjectProperty SSet.{0} := ObjectProperty.ofObj (fun n : SimplexCategory ↦ SSet.stdSimplex.{0}.obj n)
  have hS_strong : S.IsStrongGenerator := by
    rw [ObjectProperty.isStrongGenerator_iff]
    constructor
    · intro X Y f g h
      ext d x
      rcases d with ⟨d⟩
      have hx := h _ ⟨d⟩ (SSet.yonedaEquiv.symm x)
      have hx' := congrArg SSet.yonedaEquiv hx
      simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hx'
      exact hx'
    · intro X Y f _ h
      have hbij (d : SimplexCategoryᵒᵖ) : Function.Bijective (f.app d) := by
        rcases d with ⟨d⟩
        have hmono : Mono (f.app (op d)) := (NatTrans.mono_iff_mono_app f).1 inferInstance (op d)
        refine ⟨(mono_iff_injective _).1 hmono, fun y ↦ ?_⟩
        obtain ⟨g, hg⟩ := h _ ⟨d⟩ (SSet.yonedaEquiv.symm y)
        refine ⟨SSet.yonedaEquiv g, ?_⟩
        have hg' := congrArg SSet.yonedaEquiv hg
        simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hg'
      have (d : SimplexCategoryᵒᵖ) : IsIso (f.app d) :=
        (ConcreteCategory.isIso_iff_bijective _).2 (hbij d)
      exact NatIso.isIso_of_isIso_app f
  have hS_pres : S ≤ isCardinalPresentable SSet.{0} Cardinal.aleph0.{0} := by
    rintro _ ⟨n⟩
    exact inferInstanceAs (IsFinitelyPresentable.{0} (SSet.stdSimplex.{0}.obj n))
  let Q : ObjectProperty SSet.{0} :=
    (isCardinalPresentable SSet.{u + 1} Cardinal.aleph0.{u + 1}).inverseImage
      SSet.uliftFunctor.{u + 1, 0}
  have hQ : S.colimitsCardinalClosure Cardinal.aleph0.{0} ≤ Q := by
    have : PreservesColimitsOfSize.{0, 0} SSet.uliftFunctor.{u + 1, 0} :=
      preservesColimits_ssetULift.{0, u + 1}
    refine S.colimitsCardinalClosure_le Cardinal.aleph0.{0} (Q := Q) ?_ ?_
    · intro J _ hJ
      refine ⟨fun X ⟨p⟩ ↦ ?_⟩
      let eJ := AsSmall.equiv.{0, 0, u + 1} (C := J)
      let D' : AsSmall.{u + 1} J ⥤ SSet.{u + 1} :=
        eJ.inverse ⋙ (p.diag ⋙ SSet.uliftFunctor.{u + 1, 0})
      have hc' : IsColimit ((SSet.uliftFunctor.{u + 1, 0}.mapCocone p.cocone).whisker eJ.inverse) :=
        (Functor.Final.isColimitWhiskerEquiv eJ.inverse _).2
          (isColimitOfPreserves SSet.uliftFunctor.{u + 1, 0} p.isColimit)
      have hJ' : HasCardinalLT (Arrow (AsSmall.{u + 1} J)) Cardinal.aleph0.{u + 1} := by
        rw [hasCardinalLT_iff_cardinal_mk_lt]
        have heq : Cardinal.mk (Arrow (AsSmall.{u + 1} J)) =
            Cardinal.lift.{u + 1, 0} (Cardinal.mk (Arrow J)) := by
          rw [← Cardinal.mk_uLift]
          exact Cardinal.eq.2 ⟨
            { toFun := fun a ↦ ULift.up (Arrow.mk (eJ.inverse.map a.hom))
              invFun := fun a ↦ Arrow.mk (eJ.functor.map a.down.hom)
              left_inv := fun ⟨⟨l⟩, ⟨r⟩, ⟨f⟩⟩ ↦ rfl
              right_inv := fun ⟨⟨l, r, f⟩⟩ ↦ rfl }⟩
        rw [heq, ← Cardinal.lift_aleph0.{u + 1, 0}]
        exact Cardinal.lift_lt.2 ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hJ)
      have hobj (j : AsSmall.{u + 1} J) : IsCardinalPresentable (D'.obj j) Cardinal.aleph0.{u + 1} :=
        p.prop_diag_obj (eJ.inverse.obj j)
      exact isCardinalPresentable_of_isColimit _ hc' Cardinal.aleph0.{u + 1} hJ'
    · rintro _ ⟨n⟩
      have : IsCardinalPresentable (SSet.stdSimplex.{u + 1}.obj n) Cardinal.aleph0.{u + 1} :=
        inferInstanceAs (IsFinitelyPresentable.{u + 1} (SSet.stdSimplex.{u + 1}.obj n))
      exact isCardinalPresentable_of_iso (ssetULift_stdSimplexIso n).symm Cardinal.aleph0.{u + 1}
  rw [← IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable hS_strong hS_pres] at hQ
  exact hQ K inferInstance

/-- `L0 = ssetChangeBaseLift.{0, u + 1}` sends every `μ0`-presentable object of `Cat_{SSet.{0}}`
to a `Cardinal.lift.{u + 1, 0} μ0`-presentable object of `Cat_{SSet.{u + 1}}`. -/
theorem isCardinalPresentable_ssetChangeBaseLift
    (μ0 : Cardinal.{0}) [Fact μ0.IsRegular]
    (X : EnrichedCat.{0, 1, 0} SSet.{0}) [IsCardinalPresentable X μ0] :
    letI : Fact (Cardinal.lift.{u + 1, 0} μ0).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    IsCardinalPresentable (ssetChangeBaseLift.{0, u + 1}.obj X) (Cardinal.lift.{u + 1, 0} μ0) := by
  have : Fact (Cardinal.lift.{u + 1, 0} μ0).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have hLP0 : IsLocallyPresentable.{0} (EnrichedCat.{0, 1, 0} SSet.{0}) :=
    isExcellentModelCategory_kan.{0}.isLocallyPresentable_enrichedCat
  have hLP1 : IsLocallyPresentable.{u + 1} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
    isExcellentModelCategory_kan.{u + 1}.isLocallyPresentable_enrichedCat
  have : PreservesColimitsOfSize.{0, 0} SSet.uliftFunctor.{u + 1, 0} :=
    preservesColimits_ssetULift.{0, u + 1}
  have : PreservesColimitsOfSize.{0, 0} L0.{u} :=
    preservesColimitsOfSize_changeBaseLift.{0, u + 1} SSet.uliftFunctor.{u + 1, 0}
  have hμ0_ge : Cardinal.aleph0.{0} ≤ μ0 := Cardinal.IsRegular.aleph0_le Fact.out
  have hμ0'_ge : Cardinal.aleph0.{u + 1} ≤ Cardinal.lift.{u + 1, 0} μ0 :=
    Cardinal.IsRegular.aleph0_le Fact.out
  obtain ⟨P, hPsmall, hPstrong, hPpres⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator SSet.{0} Cardinal.aleph0.{0}).1
      inferInstance
  have : Small.{0} (Option (Subtype P)) :=
    small_of_injective ((equivShrink.{0} (Subtype P)).optionCongr).injective
  let S : ObjectProperty (EnrichedCat.{0, 1, 0} SSet.{0}) :=
    ObjectProperty.ofObj (generatorFamily P)
  have hS_strong : S.IsStrongGenerator := generatorFamily_isStrongGenerator hPstrong
  have hS_pres : S ≤ isCardinalPresentable (EnrichedCat.{0, 1, 0} SSet.{0}) μ0 := by
    rintro _ ⟨_ | K⟩
    · exact point_isCardinalPresentable μ0
    · have : IsCardinalPresentable K.val Cardinal.aleph0.{0} := hPpres K.val K.property
      have : IsCardinalPresentable K.val μ0 := isCardinalPresentable_of_le K.val hμ0_ge
      exact walking_isCardinalPresentable μ0 K.val
  let Q : ObjectProperty (EnrichedCat.{0, 1, 0} SSet.{0}) :=
    (isCardinalPresentable (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
      (Cardinal.lift.{u + 1, 0} μ0)).inverseImage L0.{u}
  have hQ : S.colimitsCardinalClosure μ0 ≤ Q := by
    refine S.colimitsCardinalClosure_le μ0 (Q := Q) ?_ ?_
    · intro J _ hJ
      refine ⟨fun Y ⟨p⟩ ↦ ?_⟩
      let eJ := AsSmall.equiv.{0, 0, u + 1} (C := J)
      let D' : AsSmall.{u + 1} J ⥤ EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1} :=
        eJ.inverse ⋙ (p.diag ⋙ L0.{u})
      have hc' : IsColimit ((L0.{u}.mapCocone p.cocone).whisker eJ.inverse) :=
        (Functor.Final.isColimitWhiskerEquiv eJ.inverse _).2
          (isColimitOfPreserves L0.{u} p.isColimit)
      have hJ' : HasCardinalLT (Arrow (AsSmall.{u + 1} J)) (Cardinal.lift.{u + 1, 0} μ0) := by
        rw [hasCardinalLT_iff_cardinal_mk_lt]
        have heq : Cardinal.mk (Arrow (AsSmall.{u + 1} J)) =
            Cardinal.lift.{u + 1, 0} (Cardinal.mk (Arrow J)) := by
          rw [← Cardinal.mk_uLift]
          exact Cardinal.eq.2 ⟨
            { toFun := fun a ↦ ULift.up (Arrow.mk (eJ.inverse.map a.hom))
              invFun := fun a ↦ Arrow.mk (eJ.functor.map a.down.hom)
              left_inv := fun ⟨⟨l⟩, ⟨r⟩, ⟨f⟩⟩ ↦ rfl
              right_inv := fun ⟨⟨l, r, f⟩⟩ ↦ rfl }⟩
        rw [heq]
        exact Cardinal.lift_lt.2 ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hJ)
      have hobj (j : AsSmall.{u + 1} J) :
          IsCardinalPresentable (D'.obj j) (Cardinal.lift.{u + 1, 0} μ0) :=
        p.prop_diag_obj (eJ.inverse.obj j)
      exact isCardinalPresentable_of_isColimit _ hc' (Cardinal.lift.{u + 1, 0} μ0) hJ'
    · rintro _ ⟨_ | K⟩
      · have : IsCardinalPresentable (point SSet.{u + 1}) (Cardinal.lift.{u + 1, 0} μ0) :=
          point_isCardinalPresentable _
        exact isCardinalPresentable_of_iso ssetChangeBaseLift_pointIso.symm _
      · have : IsFinitelyPresentable.{0} K.val := hPpres K.val K.property
        have : IsFinitelyPresentable.{u + 1} (SSet.uliftFunctor.{u + 1, 0}.obj K.val) :=
          ssetULift_isFinitelyPresentable K.val
        have : IsCardinalPresentable (SSet.uliftFunctor.{u + 1, 0}.obj K.val)
            (Cardinal.lift.{u + 1, 0} μ0) := isCardinalPresentable_of_le _ hμ0'_ge
        have : IsCardinalPresentable (walkingArrow (SSet.uliftFunctor.{u + 1, 0}.obj K.val))
            (Cardinal.lift.{u + 1, 0} μ0) := walking_isCardinalPresentable _ _
        exact isCardinalPresentable_of_iso (ssetChangeBaseLift_walkingArrow_iso K.val).symm _
  rw [← IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable hS_strong hS_pres] at hQ
  exact hQ X inferInstance

/-- Every `Cardinal.lift.{u + 1, 0} κ`-presentable object of `Cat_{SSet.{u + 1}}` lies in the
essential image of `L0 = ssetChangeBaseLift.{0, u + 1}`. -/
theorem mem_essImage_ssetChangeBaseLift_of_isCardinalPresentable
    (κ : Cardinal.{0}) [Fact κ.IsRegular]
    (X : EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
    [letI : Fact (Cardinal.lift.{u + 1, 0} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalPresentable X (Cardinal.lift.{u + 1, 0} κ)] :
    ssetChangeBaseLift.{0, u + 1}.essImage X := by
  have : Fact (Cardinal.lift.{u + 1, 0} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have hLP0 : IsLocallyPresentable.{0} (EnrichedCat.{0, 1, 0} SSet.{0}) :=
    isExcellentModelCategory_kan.{0}.isLocallyPresentable_enrichedCat
  have hLP1 : IsLocallyPresentable.{u + 1} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
    isExcellentModelCategory_kan.{u + 1}.isLocallyPresentable_enrichedCat
  have : PreservesColimitsOfSize.{0, 0} SSet.uliftFunctor.{u + 1, 0} :=
    preservesColimits_ssetULift.{0, u + 1}
  have : PreservesColimitsOfSize.{0, 0} L0.{u} :=
    preservesColimitsOfSize_changeBaseLift.{0, u + 1} SSet.uliftFunctor.{u + 1, 0}
  have hκ'_ge : Cardinal.aleph0.{u + 1} ≤ Cardinal.lift.{u + 1, 0} κ :=
    Cardinal.IsRegular.aleph0_le Fact.out
  let P_sset : ObjectProperty SSet.{u + 1} :=
    ObjectProperty.ofObj (fun n : SimplexCategory ↦ SSet.stdSimplex.{u + 1}.obj n)
  have hP_strong : P_sset.IsStrongGenerator := by
    rw [ObjectProperty.isStrongGenerator_iff]
    constructor
    · intro A B f g h
      ext d x
      rcases d with ⟨d⟩
      have hx := h _ ⟨d⟩ (SSet.yonedaEquiv.symm x)
      have hx' := congrArg SSet.yonedaEquiv hx
      simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hx'
      exact hx'
    · intro A B f _ h
      have hbij (d : SimplexCategoryᵒᵖ) : Function.Bijective (f.app d) := by
        rcases d with ⟨d⟩
        have hmono : Mono (f.app (op d)) := (NatTrans.mono_iff_mono_app f).1 inferInstance (op d)
        refine ⟨(mono_iff_injective _).1 hmono, fun y ↦ ?_⟩
        obtain ⟨g, hg⟩ := h _ ⟨d⟩ (SSet.yonedaEquiv.symm y)
        refine ⟨SSet.yonedaEquiv g, ?_⟩
        have hg' := congrArg SSet.yonedaEquiv hg
        simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hg'
      have (d : SimplexCategoryᵒᵖ) : IsIso (f.app d) :=
        (ConcreteCategory.isIso_iff_bijective _).2 (hbij d)
      exact NatIso.isIso_of_isIso_app f
  have hP_small : Small.{u + 1} (Subtype P_sset) := by
    have : Small.{u + 1} SimplexCategory := small_lift.{0, 0, u + 1} _
    exact small_of_surjective (f := fun n : SimplexCategory ↦ (⟨_, ⟨n⟩⟩ : Subtype P_sset))
      (fun ⟨_, ⟨n⟩⟩ ↦ ⟨n, rfl⟩)
  have : Small.{u + 1} (Option (Subtype P_sset)) :=
    small_of_injective ((equivShrink.{u + 1} (Subtype P_sset)).optionCongr).injective
  let S : ObjectProperty (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
    ObjectProperty.ofObj (generatorFamily P_sset)
  have hS_small : ObjectProperty.Small.{u + 1} S := inferInstance
  have hS_strong : S.IsStrongGenerator := generatorFamily_isStrongGenerator hP_strong
  have hS_pres : S ≤ isCardinalPresentable (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
      (Cardinal.lift.{u + 1, 0} κ) := by
    rintro _ ⟨_ | ⟨K, ⟨n⟩⟩⟩
    · exact point_isCardinalPresentable _
    · have : IsFinitelyPresentable.{u + 1} (SSet.stdSimplex.{u + 1}.obj n) := inferInstance
      have : IsCardinalPresentable (SSet.stdSimplex.{u + 1}.obj n) (Cardinal.lift.{u + 1, 0} κ) :=
        isCardinalPresentable_of_le _ hκ'_ge
      exact walking_isCardinalPresentable _ _
  let Q : ObjectProperty (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) := L0.{u}.essImage
  have hQ : S.colimitsCardinalClosure (Cardinal.lift.{u + 1, 0} κ) ≤ Q := by
    refine S.colimitsCardinalClosure_le (Cardinal.lift.{u + 1, 0} κ) (Q := Q) ?_ ?_
    · intro J _ hJ
      refine ⟨fun Y ⟨p⟩ ↦ ?_⟩
      obtain ⟨J₀, _, ⟨eJ⟩, _⟩ := exists_smallModel_of_hasCardinalLT_lift J hJ
      let ff := fullyFaithful_ssetChangeBaseLift.{0, u + 1}
      let obj0 (j : J₀) : EnrichedCat.{0, 1, 0} SSet.{0} :=
        (p.prop_diag_obj (eJ.functor.obj j)).choose
      let iso0 (j : J₀) : L0.{u}.obj (obj0 j) ≅ p.diag.obj (eJ.functor.obj j) :=
        (p.prop_diag_obj (eJ.functor.obj j)).choose_spec.some
      let D₀ : J₀ ⥤ EnrichedCat.{0, 1, 0} SSet.{0} :=
        { obj := obj0
          map := fun {i j} f ↦ ff.preimage
            ((iso0 i).hom ≫ p.diag.map (eJ.functor.map f) ≫ (iso0 j).inv)
          map_id := fun j ↦ by
            apply ff.map_injective
            rw [L0.map_id, ff.map_preimage, eJ.functor.map_id, p.diag.map_id,
              Category.id_comp, Iso.hom_inv_id]
          map_comp := fun {i j k} f g ↦ by
            apply ff.map_injective
            rw [L0.map_comp, ff.map_preimage, ff.map_preimage, ff.map_preimage,
              eJ.functor.map_comp, p.diag.map_comp]
            simp only [Category.assoc, Iso.inv_hom_id_assoc] }
      let eD : D₀ ⋙ L0.{u} ≅ eJ.functor ⋙ p.diag :=
        NatIso.ofComponents iso0 fun {i j} f ↦ by
          change L0.{u}.map (ff.preimage _) ≫ (iso0 j).hom = _
          rw [ff.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rfl
      have hc0 : IsColimit (L0.{u}.mapCocone (colimit.cocone D₀)) :=
        isColimitOfPreserves L0.{u} (colimit.isColimit D₀)
      have hc1 : IsColimit ((Cocone.precompose eD.hom).obj (p.cocone.whisker eJ.functor)) :=
        (IsColimit.precomposeHomEquiv eD _).2 ((Functor.Final.isColimitWhiskerEquiv eJ.functor _).2 p.isColimit)
      exact ⟨colimit D₀, ⟨hc0.coconePointUniqueUpToIso hc1⟩⟩
    · rintro _ ⟨_ | ⟨K, ⟨n⟩⟩⟩
      · exact ⟨point SSet.{0}, ⟨ssetChangeBaseLift_pointIso⟩⟩
      · refine ⟨walkingArrow (SSet.stdSimplex.{0}.obj n), ⟨ssetChangeBaseLift_walkingArrow_iso _ ≪≫ ?_⟩⟩
        let e := ssetULift_stdSimplexIso.{u} n
        exact
          { hom := walkingArrowMap e.hom
            inv := walkingArrowMap e.inv
            hom_inv_id := by rw [← walkingArrowMap_comp_eq, e.hom_inv_id, walkingArrowMap_id_eq]
            inv_hom_id := by rw [← walkingArrowMap_comp_eq, e.inv_hom_id, walkingArrowMap_id_eq]; rfl }
  rw [← IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable hS_strong hS_pres] at hQ
  exact hQ X inferInstance

/-- Every `Cardinal.lift.{u + 1, 0} κ`-presentable arrow of `Cat_{SSet.{u + 1}}` is isomorphic to
`L0.mapArrow.obj b₀` for some arrow `b₀` of `Cat_{SSet.{0}}`. -/
private theorem mem_essImage_mapArrow_ssetChangeBaseLift_of_isCardinalPresentable
    (κ : Cardinal.{0}) [Fact κ.IsRegular]
    (B : Arrow (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}))
    [letI : Fact (Cardinal.lift.{u + 1, 0} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalPresentable B (Cardinal.lift.{u + 1, 0} κ)] :
    ∃ b₀ : Arrow (EnrichedCat.{0, 1, 0} SSet.{0}),
      Nonempty (L0.{u}.mapArrow.obj b₀ ≅ B) := by
  have : Fact (Cardinal.lift.{u + 1, 0} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := isLocallyFinitelyPresentable_smallSimplicialCategory.{u + 1}
  have : IsCardinalLocallyPresentable (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
      (Cardinal.lift.{u + 1, 0} κ) :=
    IsCardinalLocallyPresentable.of_le _ (Cardinal.IsRegular.aleph0_le Fact.out)
  have hL : IsCardinalPresentable B.left (Cardinal.lift.{u + 1, 0} κ) :=
    Functor.le_inverseImage_isCardinalPresentable
      (Arrow.leftFunc : Arrow (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) ⥤ _) _ B inferInstance
  have hR : IsCardinalPresentable B.right (Cardinal.lift.{u + 1, 0} κ) :=
    Functor.le_inverseImage_isCardinalPresentable
      (Arrow.rightFunc : Arrow (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) ⥤ _) _ B inferInstance
  obtain ⟨X₀, ⟨eX⟩⟩ := mem_essImage_ssetChangeBaseLift_of_isCardinalPresentable κ B.left
  obtain ⟨Y₀, ⟨eY⟩⟩ := mem_essImage_ssetChangeBaseLift_of_isCardinalPresentable κ B.right
  let ff := fullyFaithful_ssetChangeBaseLift.{0, u + 1}
  let f₀ : X₀ ⟶ Y₀ := ff.preimage (eX.hom ≫ B.hom ≫ eY.inv)
  refine ⟨Arrow.mk f₀, ⟨?_⟩⟩
  exact Arrow.isoMk eX eY (by
    change eX.hom ≫ B.hom = L0.{u}.map f₀ ≫ eY.hom
    rw [ff.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])

end PresentabilityLift

/-! ### Part 2: `0`-smallness of `kanFactorization.Z` on `0`-small arrows -/

section KanSmallness

open CategoryTheory.SmallObject
open scoped Simplicial SSet.modelCategoryQuillen

private abbrev kanHorns' : MorphismProperty SSet.{u + 1} := SSet.modelCategoryQuillen.J.{u + 1}

private theorem kanHornSourcePresentable' (a : kanHorns'.{u}.toSet) :
    IsFinitelyPresentable.{u + 1} a.val.left := by
  obtain ⟨⟨A, B, f⟩, hf⟩ := a
  change SSet.modelCategoryQuillen.J f at hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact inferInstanceAs (IsFinitelyPresentable.{u + 1} (Λ[n + 1, i] : SSet.{u + 1}))

private theorem kanHornTargetPresentable' (a : kanHorns'.{u}.toSet) :
    IsFinitelyPresentable.{u + 1} a.val.right := by
  obtain ⟨⟨A, B, f⟩, hf⟩ := a
  change SSet.modelCategoryQuillen.J f at hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact inferInstanceAs (IsFinitelyPresentable.{u + 1} (Δ[n + 1] : SSet.{u + 1}))

private local instance kanAleph0OrderBot :
    OrderBot (Cardinal.aleph0.{u + 1}).ord.ToType :=
  let := Cardinal.nonempty_ord_toType (Cardinal.isRegular_aleph0.ne_zero)
  WellFoundedLT.toOrderBot _

private local instance kanHorns'_isCardinalForSmallObjectArgument :
    kanHorns'.{u}.IsCardinalForSmallObjectArgument Cardinal.aleph0.{u + 1} where
  preservesColimit {A _ _ _} i hi _ _ := by
    let : IsCardinalPresentable A Cardinal.aleph0.{u + 1} :=
      kanHornSourcePresentable' ⟨Arrow.mk i, hi⟩
    let := preservesColimitsOfShape_of_isCardinalPresentable A Cardinal.aleph0.{u + 1}
      (Cardinal.aleph0.{u + 1}).ord.ToType
    infer_instance

private abbrev kanFac :
    MorphismProperty.FunctorialFactorizationData kanHorns'.{u}.rlp.llp kanHorns'.{u}.rlp :=
  SmallObject.functorialFactorizationData kanHorns'.{u} Cardinal.aleph0.{u + 1}

private def kanRightFac : Arrow SSet.{u + 1} ⥤ Arrow SSet.{u + 1} where
  obj f := Arrow.mk (kanFac.p.app f)
  map m := Arrow.homMk (kanFac.Z.map m) m.right (kanFac.p.naturality m)
  map_id f := Arrow.hom_ext _ _ (kanFac.Z.map_id f) rfl
  map_comp f g := Arrow.hom_ext _ _ (kanFac.Z.map_comp f g) rfl

private theorem preservesColimit_kanHorns_cellAttachment
    {J : Type (u + 1)} [SmallCategory J] [IsCardinalFiltered J Cardinal.aleph0.{u + 1}]
    (D : J ⥤ Arrow SSet.{u + 1}) :
    PreservesColimit D (SmallObject.functor kanHorns'.{u}.homFamily) := by
  let f := kanHorns'.{u}.homFamily
  have hκ (a : kanHorns'.{u}.toSet) :
      IsCardinalPresentable (Arrow.mk (f a)) Cardinal.aleph0.{u + 1} := by
    let := kanHornSourcePresentable' a
    let := kanHornTargetPresentable' a
    exact Comma.isCardinalPresentable_mk (F₁ := 𝟭 _) (F₂ := 𝟭 _) (f a)
  let cell {p : Arrow SSet.{u + 1}} {i : kanHorns'.{u}.toSet} (s : Arrow.mk (f i) ⟶ p) :
      i.val.right ⟶ functorObj f p.hom :=
    Sigma.ι (functorObjTgtFamily f p.hom) ⟨i, s.left, s.right, s.w⟩ ≫ ρFunctorObj f p.hom
  have cell_naturality {p q : Arrow SSet.{u + 1}} (m : p ⟶ q) {i : kanHorns'.{u}.toSet}
      (s : Arrow.mk (f i) ⟶ p) :
      cell s ≫ functorMap f m = cell (s ≫ m) := by
    simp [cell, functorMap, ι_functorMapTgt_assoc f m i s.left s.right s.w _ rfl _ rfl]
  have cell_boundary {p : Arrow SSet.{u + 1}} {i : kanHorns'.{u}.toSet} (s : Arrow.mk (f i) ⟶ p) :
      f i ≫ cell s = s.left ≫ ιFunctorObj f p.hom :=
    FunctorObjIndex.comm f p.hom ⟨i, s.left, s.right, s.w⟩
  constructor
  intro c hc
  refine ⟨Comma.fstSndJointlyReflectColimit (L := 𝟭 _) (R := 𝟭 _) ?_ ?_⟩
  · let hleft := isColimitOfPreserves Arrow.leftFunc hc
    have homColimit (i : kanHorns'.{u}.toSet) :
        IsColimit ((coyoneda.obj (op (Arrow.mk (f i)))).mapCocone c) := by
      let := hκ i
      let := preservesColimitsOfShape_of_isCardinalPresentable (Arrow.mk (f i)) Cardinal.aleph0.{u + 1} J
      exact isColimitOfPreserves _ hc
    let F := D ⋙ SmallObject.functor f ⋙ Arrow.leftFunc
    change IsColimit ((SmallObject.functor f ⋙ Arrow.leftFunc).mapCocone c)
    let leftCocone (s : Cocone F) : Cocone (D ⋙ Arrow.leftFunc) :=
      ⟨s.pt, Functor.whiskerLeft D (Functor.whiskerRight (SmallObject.ε f) Arrow.leftFunc) ≫ s.ι⟩
    have left_fac (s : Cocone F) (j : J) :
        (c.ι.app j).left ≫ hleft.desc (leftCocone s) =
          ιFunctorObj f (D.obj j).hom ≫ s.ι.app j := hleft.fac (leftCocone s) j
    let cellCocone (s : Cocone F) (i : kanHorns'.{u}.toSet) :
        Cocone (D ⋙ coyoneda.obj (op (Arrow.mk (f i)))) :=
      ⟨i.val.right ⟶ s.pt,
        { app := fun j ↦ TypeCat.ofHom (fun t ↦ cell (i := i) t ≫ s.ι.app j)
          naturality := fun j j' e ↦ by
            ext t
            change cell (t ≫ D.map e) ≫ s.ι.app j' = cell t ≫ s.ι.app j
            rw [← cell_naturality, Category.assoc]
            exact congrArg (cell t ≫ ·) (s.w e) }⟩
    let liftCell (s : Cocone F) (i : kanHorns'.{u}.toSet) := (homColimit i).desc (cellCocone s i)
    have liftCell_fac (s : Cocone F) {i : kanHorns'.{u}.toSet} {j : J} (t : Arrow.mk (f i) ⟶ D.obj j) :
        liftCell s i (t ≫ c.ι.app j) = cell t ≫ s.ι.app j :=
      ConcreteCategory.congr_hom ((homColimit i).fac (cellCocone s i) j) t
    let lift (s : Cocone F) : functorObj f c.pt.hom ⟶ s.pt :=
      pushout.desc (hleft.desc (leftCocone s)) (Sigma.desc (fun x ↦
        liftCell s x.i (Arrow.homMk x.t x.b x.w))) (by
          apply Sigma.hom_ext
          rintro ⟨i, t, b, w⟩
          let p : Arrow.mk (f i) ⟶ c.pt := Arrow.homMk t b w
          let := hκ i
          obtain ⟨j, q, hq⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{u + 1} hc p
          simp only [Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_comp_desc]
          change p.left ≫ hleft.desc (leftCocone s) = f i ≫ liftCell s i p
          rw [← hq, liftCell_fac, ← Category.assoc, cell_boundary, Category.assoc]
          change (q.left ≫ (c.ι.app j).left) ≫ hleft.desc (leftCocone s) =
            q.left ≫ ιFunctorObj f (D.obj j).hom ≫ s.ι.app j
          rw [Category.assoc, left_fac])
    refine { desc := lift, fac := ?_, uniq := ?_ }
    · intro s j
      change functorMap f (c.ι.app j) ≫ lift s = s.ι.app j
      apply pushout.hom_ext
      · change ιFunctorObj f (D.obj j).hom ≫ functorMap f (c.ι.app j) ≫ lift s = _
        rw [ιFunctorObj_naturality_assoc]
        change (c.ι.app j).left ≫ pushout.inl _ _ ≫ pushout.desc _ _ _ = _
        rw [pushout.inl_desc, left_fac]
      · apply Sigma.hom_ext
        rintro ⟨i, t, b, w⟩
        let q : Arrow.mk (f i) ⟶ D.obj j := Arrow.homMk t b w
        have eq : cell q ≫ functorMap f (c.ι.app j) ≫ lift s = cell q ≫ s.ι.app j := by
          rw [← Category.assoc, cell_naturality]
          change (Sigma.ι _ _ ≫ pushout.inr _ _) ≫ pushout.desc _ _ _ = _
          rw [Category.assoc, pushout.inr_desc, Sigma.ι_comp_desc]
          exact liftCell_fac s q
        simpa only [cell, ρFunctorObj, q, Arrow.homMk_left, Arrow.homMk_right, Category.assoc] using eq
    · intro s m hm
      have hstage (j : J) : functorMap f (c.ι.app j) ≫ m = s.ι.app j := hm j
      apply pushout.hom_ext
      · change ιFunctorObj f c.pt.hom ≫ m = pushout.inl _ _ ≫ pushout.desc _ _ _
        rw [pushout.inl_desc]
        apply hleft.hom_ext
        intro j
        change (c.ι.app j).left ≫ ιFunctorObj f c.pt.hom ≫ m = _
        rw [← ιFunctorObj_naturality_assoc, hstage]
        exact (left_fac s j).symm
      · apply Sigma.hom_ext
        rintro ⟨i, t, b, w⟩
        let p : Arrow.mk (f i) ⟶ c.pt := Arrow.homMk t b w
        let := hκ i
        obtain ⟨j, q, hq⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{u + 1} hc p
        have eval : cell p ≫ lift s = liftCell s i p := by
          change (Sigma.ι (functorObjTgtFamily f c.pt.hom) ⟨i, t, b, w⟩ ≫
            pushout.inr _ _) ≫ pushout.desc _ _ _ = _
          rw [Category.assoc, pushout.inr_desc, Sigma.ι_comp_desc]
        have eq : cell p ≫ m = cell p ≫ lift s := by
          rw [eval, ← hq, ← cell_naturality, Category.assoc, hstage, liftCell_fac]
        simpa only [cell, ρFunctorObj, p, Arrow.homMk_left, Arrow.homMk_right, Category.assoc] using eq
  · change IsColimit (Arrow.rightFunc.mapCocone c)
    exact isColimitOfPreserves Arrow.rightFunc hc

private instance : PreservesFilteredColimitsOfSize.{u + 1, u + 1} kanRightFac.{u} where
  preserves_filtered_colimits J _ _ := by
    let : IsCardinalFiltered J Cardinal.aleph0.{u + 1} :=
      (isCardinalFiltered_aleph0_iff J).2 inferInstance
    have hPresColimF (D : J ⥤ Arrow SSet.{u + 1}) {K : Type (u + 1)} [SmallCategory K]
        (F : K ⥤ Arrow SSet.{u + 1} ⥤ Arrow SSet.{u + 1})
        (h : ∀ k, PreservesColimit D (F.obj k)) : PreservesColimit D (colimit F) := by
      let : PreservesColimit D F.flip := preservesColimit_of_evaluation F.flip D h
      let : PreservesColimit D (F.flip ⋙ colim) := inferInstance
      exact preservesColimit_of_natIso D (colimitFlipIsoCompColim F.flip).symm
    let Φ := SmallObject.succStruct kanHorns'.{u} Cardinal.aleph0.{u + 1}
    have hIter : PreservesColimitsOfShape J (SmallObject.iteration kanHorns'.{u} Cardinal.aleph0.{u + 1}) := by
      constructor
      intro D
      have h (k : (Cardinal.aleph0.{u + 1}).ord.ToType) :
          PreservesColimit D ((Φ.iterationFunctor (Cardinal.aleph0.{u + 1}).ord.ToType).obj k) := by
        induction k using SuccOrder.limitRecOn with
        | isMin k hk =>
          rw [show k = ⊥ from le_antisymm (hk bot_le) bot_le]
          let : PreservesColimit D Φ.X₀ := inferInstanceAs (PreservesColimit D (𝟭 _))
          exact preservesColimit_of_natIso D (Φ.iterationFunctorObjBotIso _).symm
        | succ k hk ih =>
          let := ih
          let := preservesColimit_kanHorns_cellAttachment (D ⋙ (Φ.iterationFunctor _).obj k)
          have : PreservesColimit D (Φ.succ ((Φ.iterationFunctor _).obj k)) :=
            inferInstanceAs (PreservesColimit D (((Φ.iterationFunctor _).obj k) ⋙ SmallObject.functor _))
          exact preservesColimit_of_natIso D (Φ.iterationFunctorObjSuccIso k hk).symm
        | isSuccLimit k hk ih =>
          let := hasColimitsOfShape_of_isSuccLimit (Arrow SSet.{u + 1}) k hk
          let G := (Set.principalSegIio k).monotone.functor ⋙ Φ.iterationFunctor _
          let c := (Set.principalSegIio k).cocone (Φ.iterationFunctor _)
          have hc := (Φ.iterationFunctor _).isColimitOfIsWellOrderContinuous k hk
          let := hPresColimF D G (fun j ↦ ih j.1 j.2)
          exact preservesColimit_of_natIso D (colimit.isoColimitCocone ⟨c, hc⟩)
      exact hPresColimF D _ h
    have : PreservesColimitsOfShape J kanFac.{u}.Z := by
      let eZ : SmallObject.iteration kanHorns'.{u} Cardinal.aleph0.{u + 1} ⋙ Arrow.leftFunc ≅ kanFac.{u}.Z :=
        NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
          simp [kanFac, SmallObject.functorialFactorizationData, SmallObject.obj, SmallObject.objMap])
      exact preservesColimitsOfShape_of_natIso eZ
    refine ⟨fun {_} ↦ ⟨fun {c} h ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · exact isColimitOfPreserves kanFac.Z h
    · change IsColimit (Arrow.rightFunc.mapCocone c)
      exact isColimitOfPreserves (Arrow.rightFunc : Arrow SSet.{u + 1} ⥤ SSet.{u + 1}) h

private theorem geometricWeakEquivalence_iff_kanRightFac_rlp (f : Arrow SSet.{u + 1}) :
    simplicialGeometricWeakEquivalences f.hom ↔
      (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (kanRightFac.obj f).hom := by
  change _ ↔ (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (kanFac.p.app f)
  let : Fibration (kanFac.p.app f) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (kanFac.hp f)
  have ha : SSet.anodyneExtensions (kanFac.i.app f) := by
    rw [SSet.anodyneExtensions_eq_llp_rlp]
    exact kanFac.hi f
  let := isIso_toKanHomotopyCategory_map_of_anodyneExtensions ha
  simp only [rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  rw [← kanFac.fac_app (f := f), Functor.map_comp, isIso_comp_left_iff]

private theorem small0_of_functorToTypes_colimit {J : Type w} [SmallCategory J]
    [Small.{0} J] (D : J ⥤ SSet.{u + 1}) (hD : ∀ j, FunctorToTypes.Small.{0} (D.obj j))
    (c : Cocone D) (hc : IsColimit c) :
    FunctorToTypes.Small.{0} c.pt := fun d ↦ by
  have hcd := isColimitOfPreserves ((evaluation _ _).obj d) hc
  have hsurj : Function.Surjective
      (fun p : Σ j : J, (D.obj j).obj d ↦ (((evaluation _ _).obj d).mapCocone c).ι.app p.1 p.2) :=
    fun y ↦ by
      obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit hcd y
      exact ⟨⟨j, x⟩, hx⟩
  have (j : J) : Small.{0} ((D.obj j).obj d) := hD j d
  exact small_of_surjective hsurj

private theorem small0_hom_of_small0_sset {X Y : SSet.{u + 1}}
    (hX : FunctorToTypes.Small.{0} X) (hY : FunctorToTypes.Small.{0} Y) :
    Small.{0} (X ⟶ Y) := by
  have (d : SimplexCategoryᵒᵖ) : Small.{0} (X.obj d) := hX d
  have (d : SimplexCategoryᵒᵖ) : Small.{0} (Y.obj d) := hY d
  exact small_of_injective (f := fun g : X ⟶ Y ↦ fun d x ↦ g.app d x) fun g₁ g₂ h ↦ by
    ext d x; exact congrFun (congrFun h d) x

private theorem small0_of_sset_finite (X : SSet.{u + 1}) [X.Finite] :
    FunctorToTypes.Small.{0} X := fun d ↦ by
  have : Finite (X.obj d) := inferInstance
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (X.obj d)
  exact ⟨Fin n, ⟨e⟩⟩

private theorem small0_kanHorns : Small.{0} kanHorns'.{u}.toSet := by
  let g : (Σ n : ℕ, Fin (n + 2)) → kanHorns'.{u}.toSet := fun ⟨n, i⟩ ↦
    ⟨Arrow.mk Λ[n + 1, i].ι, by
      change SSet.modelCategoryQuillen.J Λ[n + 1, i].ι
      simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]
      exact ⟨n, ⟨i⟩⟩⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨⟨A, B, f⟩, hf⟩
    change SSet.modelCategoryQuillen.J f at hf
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
    obtain ⟨n, ⟨i⟩⟩ := hf
    exact ⟨⟨n, i⟩, rfl⟩
  exact small_of_surjective hsurj

private theorem small0_kanHorns_endpoints (a : kanHorns'.{u}.toSet) :
    FunctorToTypes.Small.{0} a.val.left ∧ FunctorToTypes.Small.{0} a.val.right := by
  obtain ⟨⟨A, B, f⟩, hf⟩ := a
  change SSet.modelCategoryQuillen.J f at hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact ⟨small0_of_sset_finite Λ[n + 1, i], small0_of_sset_finite Δ[n + 1]⟩

private theorem small0_functorObj_kanHorns (f : Arrow SSet.{u + 1})
    (hL : FunctorToTypes.Small.{0} f.left) (hR : FunctorToTypes.Small.{0} f.right) :
    FunctorToTypes.Small.{0} ((SmallObject.functor kanHorns'.{u}.homFamily).obj f).left := by
  have : Small.{0} kanHorns'.{u}.toSet := small0_kanHorns
  have hIdx : Small.{0} (SmallObject.FunctorObjIndex kanHorns'.{u}.homFamily f.hom) := by
    let φ : SmallObject.FunctorObjIndex kanHorns'.{u}.homFamily f.hom →
        Σ a : kanHorns'.{u}.toSet, (a.val.left ⟶ f.left) × (a.val.right ⟶ f.right) :=
      fun x ↦ ⟨x.i, x.t, x.b⟩
    have hinj : Function.Injective φ := by
      rintro ⟨i₁, t₁, b₁, w₁⟩ ⟨i₂, t₂, b₂, w₂⟩ h
      simp only [φ, Sigma.mk.injEq] at h
      rcases h with ⟨rfl, htb⟩
      rcases eq_of_heq htb with ⟨rfl, rfl⟩
      rfl
    have (a : kanHorns'.{u}.toSet) : Small.{0} ((a.val.left ⟶ f.left) × (a.val.right ⟶ f.right)) := by
      have h1 := small0_hom_of_small0_sset (small0_kanHorns_endpoints a).1 hL
      have h2 := small0_hom_of_small0_sset (small0_kanHorns_endpoints a).2 hR
      infer_instance
    exact small_of_injective hinj
  have hDiscIdx : Small.{0} (Discrete (SmallObject.FunctorObjIndex kanHorns'.{u}.homFamily f.hom)) :=
    small_of_injective (f := Discrete.as) fun ⟨a⟩ ⟨b⟩ h ↦ by cases h; rfl
  have hcoprod : FunctorToTypes.Small.{0}
      (∐ SmallObject.functorObjTgtFamily kanHorns'.{u}.homFamily f.hom) :=
    small0_of_functorToTypes_colimit
      (Discrete.functor (SmallObject.functorObjTgtFamily kanHorns'.{u}.homFamily f.hom))
      (fun x ↦ (small0_kanHorns_endpoints x.as.i).2)
      (colimit.cocone _) (colimit.isColimit _)
  have hsrc : FunctorToTypes.Small.{0}
      (∐ SmallObject.functorObjSrcFamily kanHorns'.{u}.homFamily f.hom) :=
    small0_of_functorToTypes_colimit
      (Discrete.functor (SmallObject.functorObjSrcFamily kanHorns'.{u}.homFamily f.hom))
      (fun x ↦ (small0_kanHorns_endpoints x.as.i).1)
      (colimit.cocone _) (colimit.isColimit _)
  have : Small.{0} WalkingSpan := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin WalkingSpan
    exact ⟨Fin n, ⟨e⟩⟩
  refine small0_of_functorToTypes_colimit (span _ _) ?_ (colimit.cocone _) (colimit.isColimit _)
  intro s
  cases s with
  | none => exact hsrc
  | some b =>
    cases b with
    | left => exact hL
    | right => exact hcoprod

private theorem small0_kanFac_Z (f : Arrow SSet.{u + 1})
    (hL : FunctorToTypes.Small.{0} f.left) (hR : FunctorToTypes.Small.{0} f.right) :
    FunctorToTypes.Small.{0} (kanFac.{u}.Z.obj f) := by
  let := SmallObject.hasIterationOfShape kanHorns'.{u} Cardinal.aleph0.{u + 1}
  let Φ := SmallObject.succStruct kanHorns'.{u} Cardinal.aleph0.{u + 1}
  have hOrd : Small.{0} (Cardinal.aleph0.{u + 1}).ord.ToType := by
    have hmk : Cardinal.mk (Cardinal.aleph0.{u + 1}).ord.ToType =
        Cardinal.mk (ULift.{u + 1, 0} Cardinal.aleph0.{0}.out) := by
      rw [Cardinal.mk_ord_toType, Cardinal.mk_uLift, Cardinal.mk_out, Cardinal.lift_aleph0]
    obtain ⟨e⟩ := Cardinal.eq.1 hmk
    exact ⟨Cardinal.aleph0.{0}.out, ⟨e.trans Equiv.ulift⟩⟩
  have hstep (k : (Cardinal.aleph0.{u + 1}).ord.ToType) :
      FunctorToTypes.Small.{0} (((Φ.iterationFunctor (Cardinal.aleph0.{u + 1}).ord.ToType).obj k).obj f).left ∧
      FunctorToTypes.Small.{0} (((Φ.iterationFunctor (Cardinal.aleph0.{u + 1}).ord.ToType).obj k).obj f).right := by
    induction k using SuccOrder.limitRecOn with
    | isMin k hk =>
      have hkbot : k = ⊥ := le_antisymm (hk bot_le) bot_le
      subst hkbot
      let e := (Φ.iterationFunctorObjBotIso (Cardinal.aleph0.{u + 1}).ord.ToType).app f
      exact ⟨fun d ↦ by
              have : Small.{0} ((Φ.X₀.obj f).left.obj d) := hL d
              have hIso : IsIso (e.inv.left.app d) := inferInstance
              exact small_of_surjective ((ConcreteCategory.isIso_iff_bijective (e.inv.left.app d)).1 hIso).2,
             fun d ↦ by
              have : Small.{0} ((Φ.X₀.obj f).right.obj d) := hR d
              have hIso : IsIso (e.inv.right.app d) := inferInstance
              exact small_of_surjective ((ConcreteCategory.isIso_iff_bijective (e.inv.right.app d)).1 hIso).2⟩
    | succ k hk ih =>
      let e := (Φ.iterationFunctorObjSuccIso k hk).app f
      have hnextL := small0_functorObj_kanHorns _ ih.1 ih.2
      exact ⟨fun d ↦ by
              have : Small.{0} (((Φ.succ ((Φ.iterationFunctor _).obj k)).obj f).left.obj d) := hnextL d
              have hIso : IsIso (e.inv.left.app d) := inferInstance
              exact small_of_surjective ((ConcreteCategory.isIso_iff_bijective (e.inv.left.app d)).1 hIso).2,
             fun d ↦ by
              have : Small.{0} (((Φ.succ ((Φ.iterationFunctor _).obj k)).obj f).right.obj d) := ih.2 d
              have hIso : IsIso (e.inv.right.app d) := inferInstance
              exact small_of_surjective ((ConcreteCategory.isIso_iff_bijective (e.inv.right.app d)).1 hIso).2⟩
    | isSuccLimit k hk ih =>
      let := hasColimitsOfShape_of_isSuccLimit (Arrow SSet.{u + 1}) k hk
      let c := (Set.principalSegIio k).cocone (Φ.iterationFunctor (Cardinal.aleph0.{u + 1}).ord.ToType)
      have hc := (Φ.iterationFunctor (Cardinal.aleph0.{u + 1}).ord.ToType).isColimitOfIsWellOrderContinuous k hk
      have hcf := isColimitOfPreserves ((evaluation _ _).obj f) hc
      have : Small.{0} (Set.Iio k) := small_of_injective Subtype.val_injective
      exact ⟨small0_of_functorToTypes_colimit _ (fun j ↦ (ih j.1 j.2).1)
              (Arrow.leftFunc.mapCocone (((evaluation _ _).obj f).mapCocone c))
              (isColimitOfPreserves Arrow.leftFunc hcf),
             small0_of_functorToTypes_colimit _ (fun j ↦ (ih j.1 j.2).2)
              (Arrow.rightFunc.mapCocone (((evaluation _ _).obj f).mapCocone c))
              (isColimitOfPreserves Arrow.rightFunc hcf)⟩
  let cIter := Arrow.leftFunc.mapCocone (((evaluation _ _).obj f).mapCocone
    (Φ.iterationCocone (Cardinal.aleph0.{u + 1}).ord.ToType))
  have hcIter : IsColimit cIter :=
    isColimitOfPreserves Arrow.leftFunc
      (isColimitOfPreserves ((evaluation _ _).obj f) (Φ.isColimitIterationCocone _))
  exact small0_of_functorToTypes_colimit _ (fun k ↦ (hstep k).1) cIter hcIter

end KanSmallness

/-! ### Part 3: `0`-small-presentable Bergner weak-equivalence presentation & generating trivial cofibrations -/

section SmallTrivialGenerators

open scoped Simplicial

private abbrev ScatArr := Arrow (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})

private abbrev boundarySq (n : ℕ) : Arrow SSet.{u + 1} := Arrow.mk (SSet.boundary.{u + 1} n).ι

private abbrev boundaryLifts' (n : ℕ) : Arrow SSet.{u + 1} ⥤ Type (u + 1) :=
  Arrow.leftFunc ⋙ coyoneda.obj (op (Δ[n] : SSet.{u + 1}))

private abbrev boundarySquares' (n : ℕ) : Arrow SSet.{u + 1} ⥤ Type (u + 1) :=
  coyoneda.obj (op (boundarySq.{u} n))

private def boundaryLiftToSquare' (n : ℕ) : boundaryLifts'.{u} n ⟶ boundarySquares'.{u} n where
  app f := ↾fun x ↦ Arrow.homMk ((SSet.boundary.{u + 1} n).ι ≫ x) (x ≫ f.hom) (Category.assoc _ _ _)
  naturality _ _ m := by
    ext x
    apply Arrow.hom_ext
    · exact (Category.assoc _ _ _).symm
    · exact (Category.assoc _ _ _).trans
        ((congrArg (x ≫ ·) (Arrow.w m)).trans (Category.assoc _ _ _).symm)

private theorem boundaryLiftToSquare'_surjective_iff (n : ℕ) (f : Arrow SSet.{u + 1}) :
    Function.Surjective ((boundaryLiftToSquare' n).app f) ↔
      HasLiftingProperty (SSet.boundary.{u + 1} n).ι f.hom := by
  constructor
  · intro h
    constructor
    intro x y sq
    obtain ⟨l, hl⟩ := h (Arrow.homMk x y sq.w)
    exact CommSq.HasLift.mk' ⟨l, congrArg Arrow.Hom.left hl, congrArg Arrow.Hom.right hl⟩
  · intro h a
    let sq : CommSq a.left (SSet.boundary.{u + 1} n).ι f.hom a.right := ⟨Arrow.w a⟩
    obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
    exact ⟨l.l, Arrow.hom_ext _ _ l.fac_left l.fac_right⟩

private instance (n : ℕ) : IsFinitelyPresentable.{u + 1} (boundarySq.{u} n) :=
  Comma.isCardinalPresentable_mk (F₁ := 𝟭 SSet.{u + 1}) (F₂ := 𝟭 SSet.{u + 1})
    (X₁ := (∂Δ[n] : SSet.{u + 1})) (X₂ := (Δ[n] : SSet.{u + 1})) (SSet.boundary.{u + 1} n).ι

private abbrev objPairs : ScatArr.{u} ⥤ Type (u + 1) where
  obj A := A.left × A.left
  map f := ↾fun x ↦ (f.left.obj x.1, f.left.obj x.2)
  map_id _ := rfl
  map_comp _ _ := rfl

private instance : PreservesFilteredColimitsOfSize.{u + 1, u + 1} objPairs.{u} where
  preserves_filtered_colimits J _ _ := by
    let O : ScatArr.{u} ⥤ Type (u + 1) := Arrow.leftFunc ⋙ simplicialCategoryObjects
    let := preservesColimitsOfShape_objects (J := J)
    refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
    let hO := isColimitOfPreserves O hc
    apply Types.FilteredColimit.isColimitOf'
    · rintro ⟨a, b⟩
      obtain ⟨j, x, y, hx, hy⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂ hO a b
      exact ⟨j, (x, y), Prod.ext hx.symm hy.symm⟩
    · rintro i ⟨a, b⟩ ⟨a', b'⟩ h
      obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hO a a').1 (congrArg Prod.fst h)
      have hb : O.map (c.ι.app j) (O.map (D.map f) b) =
          O.map (c.ι.app j) (O.map (D.map f) b') := by
        have hb' : O.map (c.ι.app i) b = O.map (c.ι.app i) b' := congrArg Prod.snd h
        have hcomp := congr_hom ((O.map_comp _ _).symm.trans (congrArg O.map (c.w f)))
        exact (hcomp b).trans (hb'.trans (hcomp b').symm)
      obtain ⟨k, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' hO _ _).1 hb
      change O.map (D.map f) a = O.map (D.map f) a' at hf
      change O.map (D.map g) (O.map (D.map f) b) = O.map (D.map g) (O.map (D.map f) b') at hg
      refine ⟨k, f ≫ g, Prod.ext ?_ ?_⟩
      · change O.map (D.map (f ≫ g)) a = O.map (D.map (f ≫ g)) a'
        simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using congrArg (O.map (D.map g)) hf
      · change O.map (D.map (f ≫ g)) b = O.map (D.map (f ≫ g)) b'
        simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using hg

private abbrev elemMap {C : Type*} [Category C] {B : C ⥤ Type (u + 1)}
    {X Y : C} (f : X ⟶ Y) (b : B.obj X) :
    B.elementsMk X b ⟶ B.elementsMk Y (B.map f b) :=
  Functor.Elements.homMk f rfl

private theorem packMap {C : Type*} [Category C] {B : C ⥤ Type (u + 1)}
    (T : B.Elements ⥤ Type (u + 1)) {X Y : C} (f : X ⟶ Y) {a : B.obj X} {b : B.obj Y}
    (e : B.map f a = b) (z : T.obj (B.elementsMk X a)) :
    (⟨B.map f a, T.map (elemMap f a) z⟩ : Σ c : B.obj Y, T.obj (B.elementsMk Y c)) =
      ⟨b, T.map (Functor.Elements.homMk f e : B.elementsMk X a ⟶ B.elementsMk Y b) z⟩ := by
  subst e; rfl

private def totalF {C : Type*} [Category C] {B : C ⥤ Type (u + 1)}
    (T : B.Elements ⥤ Type (u + 1)) : C ⥤ Type (u + 1) where
  obj X := Σ b : B.obj X, T.obj (B.elementsMk X b)
  map f := ↾fun p ↦ ⟨B.map f p.1, T.map (elemMap f p.1) p.2⟩
  map_id X := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b, z⟩
    have e : B.map (𝟙 X) b = b := by simp
    exact (packMap T (𝟙 X) e z).trans (congrArg (Sigma.mk b) (by
      change T.map (𝟙 (B.elementsMk X b)) z = z; simp))
  map_comp {X Y Z} f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b, z⟩
    have e : B.map (f ≫ g) b = B.map g (B.map f b) := by simp
    exact (packMap T (f ≫ g) e z).trans
      (congrArg (Sigma.mk (B.map g (B.map f b)))
        (congr_hom (T.map_comp (elemMap f b) (elemMap g (B.map f b))) z))

private def totalNat {C : Type*} [Category C] {B : C ⥤ Type (u + 1)}
    {T S : B.Elements ⥤ Type (u + 1)} (η : T ⟶ S) : totalF T ⟶ totalF S where
  app X := ↾fun p ↦ ⟨p.1, η.app _ p.2⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b, z⟩
    exact congrArg (fun t ↦ (⟨B.map f b, t⟩ : Σ c, S.obj (B.elementsMk _ c)))
      (congr_hom (η.naturality (elemMap f b)) z)

private theorem totalNat_surjective_iff {C : Type*} [Category C] {B : C ⥤ Type (u + 1)}
    {T S : B.Elements ⥤ Type (u + 1)} (η : T ⟶ S) (X : C) :
    Function.Surjective ((totalNat η).app X) ↔
      ∀ b : B.obj X, Function.Surjective (η.app (B.elementsMk X b)) := by
  constructor
  · intro h b y
    obtain ⟨⟨a, x⟩, e⟩ := h ⟨b, y⟩
    obtain rfl := congrArg Sigma.fst e
    exact ⟨x, eq_of_heq (Sigma.mk.inj_iff.mp e).2⟩
  · intro h ⟨b, y⟩
    obtain ⟨x, rfl⟩ := h b y
    exact ⟨⟨b, x⟩, rfl⟩

private def pointedTail' {C : Type*} [Category C] {B : C ⥤ Type (u + 1)}
    {J : Type (u + 1)} [SmallCategory J] {D : J ⥤ C} {i : J} (b : B.obj (D.obj i)) :
    Under i ⥤ B.Elements where
  obj j := B.elementsMk (D.obj j.right) (B.map (D.map j.hom) b)
  map {j k} f := Functor.Elements.homMk (D.map f.right) (by
    change B.map (D.map f.right) (B.map (D.map j.hom) b) = B.map (D.map k.hom) b
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, Under.w])
  map_id _ := Functor.Elements.hom_ext (D.map_id _)
  map_comp _ _ := Functor.Elements.hom_ext (D.map_comp _ _)

private def pointedTailCocone' {C : Type*} [Category C] {B : C ⥤ Type (u + 1)}
    {J : Type (u + 1)} [SmallCategory J] {D : J ⥤ C} (c : Cocone D) {i : J} (b : B.obj (D.obj i)) :
    Cocone (pointedTail' (B := B) (D := D) b) where
  pt := B.elementsMk c.pt (B.map (c.ι.app i) b)
  ι.app j := Functor.Elements.homMk (c.ι.app j.right) (by
    change B.map (c.ι.app j.right) (B.map (D.map j.hom) b) = B.map (c.ι.app i) b
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, c.w]; rfl)
  ι.naturality j k f := Functor.Elements.hom_ext (by
    change D.map f.right ≫ c.ι.app k.right = c.ι.app j.right ≫ 𝟙 _
    rw [Category.comp_id, c.w])

private def isColimit_totalF {C : Type*} [Category C] {B : C ⥤ Type (u + 1)}
    {J : Type (u + 1)} [SmallCategory J] [CategoryTheory.IsFiltered J] {D : J ⥤ C} (c : Cocone D)
    (T : B.Elements ⥤ Type (u + 1))
    (hB : IsColimit (B.mapCocone c))
    (hT : ∀ (i : J) (b : B.obj (D.obj i)),
      IsColimit (T.mapCocone (pointedTailCocone' (B := B) c b))) :
    IsColimit ((totalF T).mapCocone c) := by
  apply Types.FilteredColimit.isColimitOf'
  · rintro ⟨b', y⟩
    obtain ⟨i, b, rfl⟩ := Types.jointly_surjective_of_isColimit hB b'
    obtain ⟨j, z, rfl⟩ := Types.jointly_surjective_of_isColimit (hT i b) y
    exact ⟨j.right, ⟨B.map (D.map j.hom) b, z⟩,
      (packMap T (c.ι.app j.right) ((pointedTailCocone' c b).ι.app j).map_val z).symm⟩
  · have samePoint (i : J) (b : B.obj (D.obj i))
        (x y : T.obj (B.elementsMk (D.obj i) b))
        (h : (totalF T).map (c.ι.app i) ⟨b, x⟩ = (totalF T).map (c.ι.app i) ⟨b, y⟩) :
        ∃ (k : J) (f : i ⟶ k),
          (totalF T).map (D.map f) ⟨b, x⟩ = (totalF T).map (D.map f) ⟨b, y⟩ := by
      let j := Under.mk (𝟙 i)
      let m : B.elementsMk (D.obj i) b ⟶ (pointedTail' (B := B) (D := D) b).obj j :=
        Functor.Elements.homMk (𝟙 (D.obj i)) (by
          change B.map (𝟙 _) b = B.map (D.map (𝟙 i)) b; rw [D.map_id])
      have hm (z : T.obj (B.elementsMk (D.obj i) b)) :
          (⟨b, z⟩ : Σ c, T.obj (B.elementsMk (D.obj i) c)) =
            ⟨B.map (D.map j.hom) b, T.map m z⟩ :=
        (congr_hom ((totalF T).map_id (D.obj i)) ⟨b, z⟩).symm.trans (packMap T _ m.map_val z)
      rw [hm x, hm y] at h
      have h' := (packMap T (c.ι.app j.right) ((pointedTailCocone' c b).ι.app j).map_val (T.map m x)).symm.trans
        (h.trans (packMap T (c.ι.app j.right) ((pointedTailCocone' c b).ι.app j).map_val (T.map m y)))
      obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' (hT i b) _ _).1
        (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
      refine ⟨k.right, f.right, ?_⟩
      rw [hm x, hm y]
      exact (packMap T (D.map f.right) ((pointedTail' (B := B) (D := D) b).map f).map_val _).trans
        ((congrArg (Sigma.mk ((pointedTail' (B := B) (D := D) b).obj k).val) hf).trans
          (packMap T (D.map f.right) ((pointedTail' (B := B) (D := D) b).map f).map_val _).symm)
    rintro i ⟨a, x⟩ ⟨b, y⟩ h
    obtain ⟨k, f, e⟩ := (Types.FilteredColimit.isColimit_eq_iff' hB a b).1 (congrArg Sigma.fst h)
    have hk (p : (totalF T).obj (D.obj i)) :
        (totalF T).map (c.ι.app k) ((totalF T).map (D.map f) p) = (totalF T).map (c.ι.app i) p :=
      congr_hom (((totalF T).map_comp _ _).symm.trans (congrArg (totalF T).map (c.w f))) p
    have h' : (totalF T).map (c.ι.app k) ((totalF T).map (D.map f) ⟨a, x⟩) =
        (totalF T).map (c.ι.app k) ((totalF T).map (D.map f) ⟨b, y⟩) :=
      (hk _).trans (h.trans (hk _).symm)
    let z := T.map (Functor.Elements.homMk (D.map f) e :
      B.elementsMk (D.obj i) a ⟶ B.elementsMk (D.obj k) (B.map (D.map f) b)) x
    have hz : (totalF T).map (D.map f) ⟨a, x⟩ = ⟨B.map (D.map f) b, z⟩ := packMap T _ e x
    rw [hz] at h'
    obtain ⟨l, g, hg⟩ := samePoint k _ z (T.map (elemMap (D.map f) b) y) h'
    refine ⟨l, f ≫ g, ?_⟩
    change (totalF T).map (D.map (f ≫ g)) ⟨a, x⟩ = (totalF T).map (D.map (f ≫ g)) ⟨b, y⟩
    rw [D.map_comp, (totalF T).map_comp]
    change (totalF T).map (D.map g) ((totalF T).map (D.map f) ⟨a, x⟩) =
      (totalF T).map (D.map g) ((totalF T).map (D.map f) ⟨b, y⟩)
    rw [hz]
    exact hg

private theorem leftObjEq {A B : objPairs.{u}.Elements} (f : A ⟶ B) :
    f.hom.left.obj A.val.1 = B.val.1 ∧ f.hom.left.obj A.val.2 = B.val.2 :=
  ⟨congrArg Prod.fst f.map_val, congrArg Prod.snd f.map_val⟩

private theorem rightObjEq {A B : objPairs.{u}.Elements} (f : A ⟶ B) (x : A.obj.left)
    {y : B.obj.left} (h : f.hom.left.obj x = y) :
    f.hom.right.obj (A.obj.hom.obj x) = B.obj.hom.obj y :=
  (congrArg (fun p : A.obj.left ⟶ B.obj.right ↦ p.obj x) (Arrow.w f.hom).symm).trans
    (congrArg B.obj.hom.obj h)

private def homArrows' : objPairs.{u}.Elements ⥤ Arrow SSet.{u + 1} where
  obj A := Arrow.mk (A.obj.hom.map A.val.1 A.val.2)
  map {A B} f :=
    Arrow.homMk
      (homMap f.hom.left (leftObjEq f).1 (leftObjEq f).2)
      (homMap f.hom.right (rightObjEq f _ (leftObjEq f).1) (rightObjEq f _ (leftObjEq f).2))
      (by
        have h₁ := homMap_comp (Arrow.w f.hom).symm rfl rfl
          (rightObjEq f _ (leftObjEq f).1) (rightObjEq f _ (leftObjEq f).2)
          (congrArg B.obj.hom.obj (leftObjEq f).1) (congrArg B.obj.hom.obj (leftObjEq f).2)
        have h₂ := homMap_comp rfl (leftObjEq f).1 (leftObjEq f).2 rfl rfl
          (congrArg B.obj.hom.obj (leftObjEq f).1) (congrArg B.obj.hom.obj (leftObjEq f).2)
        change homMap f.hom.left _ _ ≫ B.obj.hom.map B.val.1 B.val.2 =
          A.obj.hom.map A.val.1 A.val.2 ≫ homMap f.hom.right _ _
        calc _ = homMap f.hom.left (leftObjEq f).1 (leftObjEq f).2 ≫
                homMap B.obj.hom (a := B.val.1) (b := B.val.2) rfl rfl :=
                congrArg (_ ≫ ·) (Category.comp_id _).symm
             _ = homMap A.obj.hom (a := A.val.1) (b := A.val.2) rfl rfl ≫
                homMap f.hom.right (rightObjEq f _ (leftObjEq f).1) (rightObjEq f _ (leftObjEq f).2) :=
                h₂.trans h₁.symm
             _ = _ := congrArg (· ≫ _) (Category.comp_id _))
  map_id _ := Arrow.hom_ext _ _ (Category.comp_id _) (Category.comp_id _)
  map_comp f g :=
    Arrow.hom_ext _ _
      (homMap_comp rfl (leftObjEq f).1 (leftObjEq f).2 (leftObjEq g).1 (leftObjEq g).2
        (leftObjEq (f ≫ g)).1 (leftObjEq (f ≫ g)).2).symm
      (homMap_comp rfl (rightObjEq f _ (leftObjEq f).1) (rightObjEq f _ (leftObjEq f).2)
        (rightObjEq g _ (leftObjEq g).1) (rightObjEq g _ (leftObjEq g).2)
        (rightObjEq (f ≫ g) _ (leftObjEq (f ≫ g)).1)
        (rightObjEq (f ≫ g) _ (leftObjEq (f ≫ g)).2)).symm

private theorem exists_tail_eq' {J : Type (u + 1)} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {F : J ⥤ SmallSimplicialCategory.{u + 1}} {i : J} {c : Cocone F} (hc : IsColimit c)
    {j : Under i} (a b x y : F.obj j.right)
    (hx : (c.ι.app j.right).obj a = (c.ι.app j.right).obj x)
    (hy : (c.ι.app j.right).obj b = (c.ι.app j.right).obj y) :
    ∃ (k : Under i) (f : j ⟶ k), (F.map f.right).obj a = (F.map f.right).obj x ∧
      (F.map f.right).obj b = (F.map f.right).obj y := by
  let := preservesColimitsOfShape_objects (J := Under i)
  let h := isColimitOfPreserves simplicialCategoryObjects
    ((Functor.Final.isColimitWhiskerEquiv (Under.forget i) c).symm hc)
  obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' h a x).mp hx
  have hy' : (c.ι.app k.right).obj ((F.map f.right).obj b) =
      (c.ι.app k.right).obj ((F.map f.right).obj y) := by
    have h (t : F.obj j.right) :=
      congrArg (fun p : F.obj j.right ⟶ c.pt ↦ p.obj t) (c.w f.right)
    exact (h b).trans (hy.trans (h y).symm)
  obtain ⟨l, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' h
    ((F.map f.right).obj b) ((F.map f.right).obj y)).mp hy'
  refine ⟨l, f ≫ g, ?_, ?_⟩
  · exact (congrArg (fun p : F.obj j.right ⟶ F.obj l.right ↦ p.obj a)
      (F.map_comp f.right g.right)).trans
        ((congrArg (F.map g.right).obj hf).trans
          (congrArg (fun p : F.obj j.right ⟶ F.obj l.right ↦ p.obj x)
            (F.map_comp f.right g.right)).symm)
  · exact (congrArg (fun p : F.obj j.right ⟶ F.obj l.right ↦ p.obj b)
      (F.map_comp f.right g.right)).trans
        (hg.trans (congrArg (fun p : F.obj j.right ⟶ F.obj l.right ↦ p.obj y)
          (F.map_comp f.right g.right)).symm)

private def isColimit_localTailHomCocone {J : Type (u + 1)} [SmallCategory J]
    [CategoryTheory.IsFiltered J] {F : J ⥤ SmallSimplicialCategory.{u + 1}} {i : J}
    (c : Cocone F) (hc : IsColimit c) (x y : F.obj i)
    (objX objY : ∀ j : Under i, F.obj j.right)
    (ptX ptY : c.pt)
    (hXmap : ∀ {j k : Under i} (f : j ⟶ k), (F.map f.right).obj (objX j) = objX k)
    (hYmap : ∀ {j k : Under i} (f : j ⟶ k), (F.map f.right).obj (objY j) = objY k)
    (hXι : ∀ j : Under i, (c.ι.app j.right).obj (objX j) = ptX)
    (hYι : ∀ j : Under i, (c.ι.app j.right).obj (objY j) = ptY)
    (hXi : objX (Under.mk (𝟙 i)) = x) (hYi : objY (Under.mk (𝟙 i)) = y)
    (G : Under i ⥤ SSet.{u + 1}) (s : Cocone G)
    (hGobj : ∀ j, G.obj j = (objX j ⟶[SSet.{u + 1}] objY j))
    (hGmap : ∀ {j k : Under i} (f : j ⟶ k),
      eqToHom (hGobj j).symm ≫ G.map f ≫ eqToHom (hGobj k) = homMap (F.map f.right) (hXmap f) (hYmap f))
    (hspt : s.pt = (ptX ⟶[SSet.{u + 1}] ptY))
    (hsι : ∀ j : Under i,
      eqToHom (hGobj j).symm ≫ s.ι.app j ≫ eqToHom hspt = homMap (c.ι.app j.right) (hXι j) (hYι j)) :
    IsColimit s := by
  let _ := hXi; let _ := hYi
  let H : Under i ⥤ SSet.{u + 1} :=
    { obj := fun j ↦ objX j ⟶[SSet.{u + 1}] objY j
      map := fun f ↦ homMap (F.map f.right) (hXmap f) (hYmap f)
      map_id := fun j ↦ by
        have hid : ∀ {A : SmallSimplicialCategory.{u + 1}} {g : A ⟶ A} (h : g = 𝟙 A)
            {a b : A} (ha : g.obj a = a) (hb : g.obj b = b), homMap g ha hb = 𝟙 _ := by
          intro A g h a b ha hb; subst h; exact Category.comp_id _
        exact hid (F.map_id j.right) _ _
      map_comp := fun f g ↦ (homMap_comp (F.map_comp f.right g.right).symm
        (hXmap f) (hYmap f) (hXmap g) (hYmap g) (hXmap (f ≫ g)) (hYmap (f ≫ g))).symm }
  let cH : Cocone H :=
    { pt := ptX ⟶[SSet.{u + 1}] ptY
      ι :=
        { app := fun j ↦ homMap (c.ι.app j.right) (hXι j) (hYι j)
          naturality := fun j k f ↦ by
            change homMap (F.map f.right) (hXmap f) (hYmap f) ≫
              homMap (c.ι.app k.right) (hXι k) (hYι k) =
              𝟙 _ ≫ homMap (c.ι.app j.right) (hXι j) (hYι j)
            rw [Category.id_comp]
            exact homMap_comp (c.w f.right) _ _ _ _ _ _ } }
  let eG : G ≅ H := NatIso.ofComponents (fun j ↦ eqToIso (hGobj j)) fun f ↦ by
    change G.map f ≫ eqToHom (hGobj _) = eqToHom (hGobj _) ≫ homMap (F.map f.right) (hXmap f) (hYmap f)
    rw [← hGmap f, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hcH : IsColimit cH := by
    apply evaluationJointlyReflectsColimits
    intro d
    let := preservesColimitsOfShape_degreeArrows (J := Under i) d
    let hA := isColimitOfPreserves (degreeArrows d)
      ((Functor.Final.isColimitWhiskerEquiv (Under.forget i) c).symm hc)
    apply Types.FilteredColimit.isColimitOf'
    · intro t
      obtain ⟨j, a, ha⟩ := Types.jointly_surjective_of_isColimit hA
        (@Arrow.mk (degreeCat c.pt d) _ ptX ptY t)
      have hx := (congrArg (fun p : Arrow (degreeCat c.pt d) ↦ p.left) ha).trans (hXι j).symm
      have hy := (congrArg (fun p : Arrow (degreeCat c.pt d) ↦ p.right) ha).trans (hYι j).symm
      obtain ⟨k, f, hf, hf'⟩ := exists_tail_eq' hc a.left a.right (objX j) (objY j) hx hy
      let e := hf.trans (hXmap f)
      let e' := hf'.trans (hYmap f)
      let b := (homMap (F.map f.right) e e').app d a.hom
      refine ⟨k, b, ?_⟩
      change t = (homMap (c.ι.app k.right) (hXι k) (hYι k)).app d b
      apply (@Arrow.mk_inj (degreeCat c.pt d) _ _ _ _ _).mp
      have hb : @Arrow.mk (degreeCat (F.obj k.right) d) _ (objX k) (objY k) b =
          (degreeArrows d).map (F.map f.right) a :=
        arrow_mk_homMap (F.map f.right) e e' d a.hom
      rw [arrow_mk_homMap, hb, ← ConcreteCategory.comp_apply, ← Functor.map_comp, c.w f.right]
      exact ha.symm
    · intro j a b hab
      change (homMap (c.ι.app j.right) (hXι j) (hYι j)).app d a =
        (homMap (c.ι.app j.right) (hXι j) (hYι j)).app d b at hab
      let a' := @Arrow.mk (degreeCat (F.obj j.right) d) _ (objX j) (objY j) a
      let b' := @Arrow.mk (degreeCat (F.obj j.right) d) _ (objX j) (objY j) b
      have hEq : (degreeArrows d).map (c.ι.app j.right) a' =
          (degreeArrows d).map (c.ι.app j.right) b' := by
        rw [← arrow_mk_homMap (c.ι.app j.right) (hXι j) (hYι j) d a,
          ← arrow_mk_homMap (c.ι.app j.right) (hXι j) (hYι j) d b, hab]
      obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hA a' b').mp hEq
      refine ⟨k, f, ?_⟩
      change (homMap (F.map f.right) (hXmap f) (hYmap f)).app d a =
        (homMap (F.map f.right) (hXmap f) (hYmap f)).app d b
      apply (@Arrow.mk_inj (degreeCat (F.obj k.right) d) _ _ _ _ _).mp
      rw [arrow_mk_homMap, arrow_mk_homMap]
      exact hf
  exact (IsColimit.equivOfNatIsoOfIso eG s cH (Cocone.ext (eqToIso hspt) fun j ↦ by
    change eqToHom (hGobj j).symm ≫ s.ι.app j ≫ eqToHom hspt = _
    exact hsι j)).symm hcH

private def isColimit_homArrows' {J : Type (u + 1)} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {D : J ⥤ ScatArr.{u}} {c : Cocone D} (hc : IsColimit c)
    (i : J) (b : objPairs.obj (D.obj i)) :
    IsColimit (homArrows'.mapCocone (pointedTailCocone' (B := objPairs) c b)) := by
  let F := D ⋙ Arrow.leftFunc
  let G := D ⋙ Arrow.rightFunc
  let S := Arrow.leftFunc.mapCocone c
  let T := Arrow.rightFunc.mapCocone c
  let hS := isColimitOfPreserves Arrow.leftFunc hc
  let hT := isColimitOfPreserves Arrow.rightFunc hc
  apply Comma.fstSndJointlyReflectColimit
  · exact isColimit_localTailHomCocone S hS b.1 b.2
      (fun j ↦ (F.map j.hom).obj b.1) (fun j ↦ (F.map j.hom).obj b.2)
      ((S.ι.app i).obj b.1) ((S.ι.app i).obj b.2)
      (fun {j k} f ↦ (leftObjEq ((pointedTail' (B := objPairs) b).map f)).1)
      (fun {j k} f ↦ (leftObjEq ((pointedTail' (B := objPairs) b).map f)).2)
      (fun j ↦ (leftObjEq ((pointedTailCocone' (B := objPairs) c b).ι.app j)).1)
      (fun j ↦ (leftObjEq ((pointedTailCocone' (B := objPairs) c b).ι.app j)).2)
      (congrArg (fun p : F.obj i ⟶ F.obj i ↦ p.obj b.1) (F.map_id i))
      (congrArg (fun p : F.obj i ⟶ F.obj i ↦ p.obj b.2) (F.map_id i))
      _ _ (fun _ ↦ rfl) (fun _ ↦ by simp [homArrows']; rfl) rfl (fun _ ↦ by simp [homArrows']; rfl)
  · exact isColimit_localTailHomCocone T hT ((D.obj i).hom.obj b.1) ((D.obj i).hom.obj b.2)
      (fun j ↦ (D.obj j.right).hom.obj ((F.map j.hom).obj b.1))
      (fun j ↦ (D.obj j.right).hom.obj ((F.map j.hom).obj b.2))
      (c.pt.hom.obj ((S.ι.app i).obj b.1)) (c.pt.hom.obj ((S.ι.app i).obj b.2))
      (fun {j k} f ↦ rightObjEq ((pointedTail' (B := objPairs) b).map f) _
        (leftObjEq ((pointedTail' (B := objPairs) b).map f)).1)
      (fun {j k} f ↦ rightObjEq ((pointedTail' (B := objPairs) b).map f) _
        (leftObjEq ((pointedTail' (B := objPairs) b).map f)).2)
      (fun j ↦ rightObjEq ((pointedTailCocone' (B := objPairs) c b).ι.app j) _
        (leftObjEq ((pointedTailCocone' (B := objPairs) c b).ι.app j)).1)
      (fun j ↦ rightObjEq ((pointedTailCocone' (B := objPairs) c b).ι.app j) _
        (leftObjEq ((pointedTailCocone' (B := objPairs) c b).ι.app j)).2)
      (congrArg (D.obj i).hom.obj (congrArg (fun p : F.obj i ⟶ F.obj i ↦ p.obj b.1) (F.map_id i)))
      (congrArg (D.obj i).hom.obj (congrArg (fun p : F.obj i ⟶ F.obj i ↦ p.obj b.2) (F.map_id i)))
      _ _ (fun _ ↦ rfl) (fun _ ↦ by simp [homArrows']; rfl) rfl (fun _ ↦ by simp [homArrows']; rfl)

private abbrev homLifts' (n : ℕ) : objPairs.{u}.Elements ⥤ Type (u + 1) :=
  homArrows' ⋙ kanRightFac ⋙ boundaryLifts' n

private abbrev homSquares' (n : ℕ) : objPairs.{u}.Elements ⥤ Type (u + 1) :=
  homArrows' ⋙ kanRightFac ⋙ boundarySquares' n

private def homLiftsToSquares' (n : ℕ) : homLifts'.{u} n ⟶ homSquares'.{u} n :=
  Functor.whiskerLeft (homArrows' ⋙ kanRightFac) (boundaryLiftToSquare' n)

private instance (n : ℕ) : PreservesFilteredColimitsOfSize.{u + 1, u + 1} (totalF (homLifts'.{u} n)) where
  preserves_filtered_colimits J _ _ := by
    let P := coyoneda.obj (op (SSet.stdSimplex.{u + 1}.obj ⦋n⦌ : SSet.{u + 1}))
    let : PreservesFilteredColimitsOfSize.{u + 1, u + 1} P :=
      (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize
        (X := (SSet.stdSimplex.{u + 1}.obj ⦋n⦌ : SSet.{u + 1}))).1 inferInstance
    refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨isColimit_totalF c _ (isColimitOfPreserves objPairs hc)
      (fun i b ↦
        isColimitOfPreserves P
          (isColimitOfPreserves Arrow.leftFunc
            (isColimitOfPreserves kanRightFac (isColimit_homArrows' hc i b))))⟩⟩⟩

private instance (n : ℕ) : PreservesFilteredColimitsOfSize.{u + 1, u + 1} (totalF (homSquares'.{u} n)) where
  preserves_filtered_colimits J _ _ := by
    let : PreservesFilteredColimitsOfSize.{u + 1, u + 1} (boundarySquares'.{u} n) :=
      (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize
        (X := boundarySq.{u} n)).1 inferInstance
    refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨isColimit_totalF c _ (isColimitOfPreserves objPairs hc)
      (fun i b ↦
        isColimitOfPreserves (boundarySquares'.{u} n)
          (isColimitOfPreserves kanRightFac (isColimit_homArrows' hc i b)))⟩⟩⟩

private def matchingF {C : Type*} [Category C] {F G O : C ⥤ Type (u + 1)} (α : F ⟶ O) (β : G ⟶ O) :
    C ⥤ Type (u + 1) where
  obj X := { p : F.obj X × G.obj X // α.app X p.1 = β.app X p.2 }
  map f := ↾fun p ↦ ⟨(F.map f p.val.1, G.map f p.val.2), by
    change α.app _ (F.map f p.val.1) = β.app _ (G.map f p.val.2)
    rw [α.naturality_apply, β.naturality_apply, p.property]⟩
  map_id _ := by apply ConcreteCategory.hom_ext; intro p; exact Subtype.ext (Prod.ext (by simp) (by simp))
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro p; exact Subtype.ext (Prod.ext (by simp) (by simp))

private instance {C : Type*} [Category C] {F G O : C ⥤ Type (u + 1)} (α : F ⟶ O) (β : G ⟶ O)
    [PreservesFilteredColimitsOfSize.{u + 1, u + 1} F]
    [PreservesFilteredColimitsOfSize.{u + 1, u + 1} G]
    [PreservesFilteredColimitsOfSize.{u + 1, u + 1} O] :
    PreservesFilteredColimitsOfSize.{u + 1, u + 1} (matchingF α β) where
  preserves_filtered_colimits J _ _ := by
    refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
    let hF := isColimitOfPreserves F hc
    let hG := isColimitOfPreserves G hc
    let hO := isColimitOfPreserves O hc
    apply Types.FilteredColimit.isColimitOf
    · rintro ⟨⟨x, y⟩, h⟩
      obtain ⟨i, a, rfl⟩ := Types.jointly_surjective_of_isColimit hF x
      obtain ⟨j, b, rfl⟩ := Types.jointly_surjective_of_isColimit hG y
      have h' : O.map (c.ι.app i) (α.app (D.obj i) a) = O.map (c.ι.app j) (β.app (D.obj j) b) :=
        (α.naturality_apply _ _).symm.trans (h.trans (β.naturality_apply _ _))
      obtain ⟨k, f, g, e⟩ := (Types.FilteredColimit.isColimit_eq_iff (D ⋙ O) hO).1 h'
      have e' : α.app (D.obj k) (F.map (D.map f) a) = β.app (D.obj k) (G.map (D.map g) b) :=
        (α.naturality_apply _ _).trans (e.trans (β.naturality_apply _ _).symm)
      refine ⟨k, ⟨(F.map (D.map f) a, G.map (D.map g) b), e'⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact (congr_hom ((F.map_comp _ _).symm.trans (congrArg F.map (c.w f))) a).symm
      · exact (congr_hom ((G.map_comp _ _).symm.trans (congrArg G.map (c.w g))) b).symm
    · intro i j x y h
      obtain ⟨k, f, g, e⟩ := (Types.FilteredColimit.isColimit_eq_iff (D ⋙ F) hF).1
        (congrArg (Prod.fst ∘ Subtype.val) h)
      have hg (l : J) (a : l ⟶ k) (z : G.obj (D.obj l)) :
          G.map (c.ι.app k) (G.map (D.map a) z) = G.map (c.ι.app l) z :=
        congr_hom ((G.map_comp _ _).symm.trans (congrArg G.map (c.w a))) z
      have h' : G.map (c.ι.app k) (G.map (D.map f) x.val.2) =
          G.map (c.ι.app k) (G.map (D.map g) y.val.2) :=
        (hg i f _).trans ((congrArg (Prod.snd ∘ Subtype.val) h).trans (hg j g _).symm)
      obtain ⟨l, q, eq⟩ := (Types.FilteredColimit.isColimit_eq_iff' hG _ _).1 h'
      change F.map (D.map f) x.val.1 = F.map (D.map g) y.val.1 at e
      change G.map (D.map q) (G.map (D.map f) x.val.2) =
        G.map (D.map q) (G.map (D.map g) y.val.2) at eq
      refine ⟨l, f ≫ q, g ≫ q, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change F.map (D.map (f ≫ q)) x.val.1 = F.map (D.map (g ≫ q)) y.val.1
        simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using congrArg (F.map (D.map q)) e
      · change G.map (D.map (f ≫ q)) x.val.2 = G.map (D.map (g ≫ q)) y.val.2
        simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using eq

private abbrev srcObjs : ScatArr.{u} ⥤ Type (u + 1) := Arrow.leftFunc ⋙ simplicialCategoryObjects
private abbrev tgtObjs : ScatArr.{u} ⥤ Type (u + 1) := Arrow.rightFunc ⋙ simplicialCategoryObjects
private abbrev compNerve : ScatArr.{u} ⥤ SSet.{u + 1} :=
  Arrow.rightFunc ⋙ simplicialComponentFunctor ⋙ nerveFunctor
private abbrev compPaths : ScatArr.{u} ⥤ Type (u + 1) :=
  compNerve ⋙ coyoneda.obj (op shape.{u + 1})

private instance : PreservesFilteredColimitsOfSize.{u + 1, u + 1} srcObjs.{u} where
  preserves_filtered_colimits J _ _ := by
    let := preservesColimitsOfShape_objects (J := J); infer_instance

private instance : PreservesFilteredColimitsOfSize.{u + 1, u + 1} tgtObjs.{u} where
  preserves_filtered_colimits J _ _ := by
    let := preservesColimitsOfShape_objects (J := J); infer_instance

private instance : PreservesFilteredColimitsOfSize.{u + 1, u + 1} compPaths.{u} where
  preserves_filtered_colimits J _ _ := by
    let := preservesColimitsOfShape_ordinaryNerve (J := J)
    let : PreservesFilteredColimitsOfSize.{u + 1, u + 1} (coyoneda.obj (op shape.{u + 1})) :=
      (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize (X := shape.{u + 1})).1 inferInstance
    infer_instance

private abbrev imgObjs : srcObjs.{u} ⟶ tgtObjs.{u} :=
  Functor.whiskerRight Arrow.leftToRight simplicialCategoryObjects

private abbrev compEdge {A : ScatArr.{u}} (g : compPaths.obj A) :
    ComposableArrows (SimplicialComponents.ComponentCategory.{u + 1} A.right) 1 :=
  SSet.yonedaEquiv (edge ≫ g)

private def compPathSrc : compPaths.{u} ⟶ tgtObjs.{u} where
  app _ := ↾fun g ↦ (compEdge g).left
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro g
    change (SSet.yonedaEquiv (edge ≫ (g ≫ compNerve.map f))).left =
      (SimplicialComponents.componentFunctor f.right).obj (compEdge g).left
    rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl

private def compPathTgt : compPaths.{u} ⟶ tgtObjs.{u} where
  app _ := ↾fun g ↦ (compEdge g).right
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro g
    change (SSet.yonedaEquiv (edge ≫ (g ≫ compNerve.map f))).right =
      (SimplicialComponents.componentFunctor f.right).obj (compEdge g).right
    rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl

private def essSurjWit : matchingF imgObjs.{u} compPathSrc.{u} ⟶ tgtObjs.{u} where
  app A := ↾fun p ↦ compPathTgt.app A p.val.2
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro p; exact congr_hom (compPathTgt.naturality f) p.val.2

private def isoOfCompPath {A : ScatArr.{u}} (g : compPaths.obj A) :
    (compEdge g).left ≅ (compEdge g).right := by
  let e := (SSet.Edge.mk' (SSet.yonedaEquiv edge.{u + 1})).map g
  let h := edgeInvStruct.map g
  have he : e.edge = compEdge g := (SSet.yonedaEquiv_comp _ _).symm
  let iso : nerveEquiv _ ≅ nerveEquiv _ :=
    { hom := nerve.homEquiv e
      inv := nerve.homEquiv h.inv
      hom_inv_id := (nerve.homEquiv_comp h.homInvId).trans (nerve.homEquiv_id _)
      inv_hom_id := (nerve.homEquiv_comp h.invHomId).trans (nerve.homEquiv_id _) }
  exact eqToIso ((congrArg ComposableArrows.left he).symm.trans (nerve.left_edge e)) ≪≫
    iso ≪≫ eqToIso ((nerve.right_edge e).symm.trans (congrArg ComposableArrows.right he))

private theorem essSurjWit_surjective_iff (A : ScatArr.{u}) :
    Function.Surjective (essSurjWit.app A) ↔ (SimplicialComponents.componentFunctor A.hom).EssSurj := by
  constructor
  · intro h
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨⟨⟨x, g⟩, hg⟩, hy⟩ := h y
    exact ⟨x, ⟨eqToIso hg ≪≫ isoOfCompPath g ≪≫ eqToIso hy⟩⟩
  · intro h y
    obtain ⟨x, ⟨e⟩⟩ := h.mem_essImage y
    let E : WalkingIso.{u + 1} ⥤ SimplicialComponents.ComponentCategory.{u + 1} A.right :=
      WalkingIso.fromIso e
    let f : SSet.coherentIso.{u + 1} ⟶ compNerve.obj A :=
      { app _ := ↾fun s ↦ (E.mapComposableArrows _).obj s }
    let g : compPaths.obj A := toCoherentIso ≫ f
    have hg : compEdge g = ComposableArrows.mk₁ e.hom := by
      change SSet.yonedaEquiv (edge ≫ toCoherentIso ≫ f) = ComposableArrows.mk₁ e.hom
      rw [edge_toCoherentIso_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change (E.mapComposableArrows 1).obj (ComposableArrows.mk₁ WalkingIso.iso.hom) =
        ComposableArrows.mk₁ e.hom
      exact ComposableArrows.ext₁ rfl rfl (by
        change E.map WalkingIso.iso.hom = eqToHom rfl ≫ e.hom ≫ eqToHom rfl
        simp only [E, WalkingIso.fromIso_hom, eqToHom_refl, Category.id_comp, Category.comp_id])
    exact ⟨⟨(x, g), (congrArg ComposableArrows.left hg).symm⟩, congrArg ComposableArrows.right hg⟩

private def testSrc (t : ULift.{u + 1} (Option ℕ)) : ScatArr.{u} ⥤ Type (u + 1) :=
  match t.down with
  | none => matchingF imgObjs compPathSrc
  | some n => totalF (homLifts' n)

private def testTgt (t : ULift.{u + 1} (Option ℕ)) : ScatArr.{u} ⥤ Type (u + 1) :=
  match t.down with
  | none => tgtObjs
  | some n => totalF (homSquares' n)

private def testMap (t : ULift.{u + 1} (Option ℕ)) : testSrc.{u} t ⟶ testTgt.{u} t :=
  match t with
  | ⟨none⟩ => essSurjWit
  | ⟨some n⟩ => totalNat (homLiftsToSquares' n)

private instance (t : ULift.{u + 1} (Option ℕ)) :
    (testSrc.{u} t).IsCardinalAccessible Cardinal.aleph0.{u + 1} where
  preservesColimitOfShape J _ _ := by
    have : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u + 1}
    rcases t with ⟨_ | n⟩ <;> (unfold testSrc; infer_instance)

private instance (t : ULift.{u + 1} (Option ℕ)) :
    (testTgt.{u} t).IsCardinalAccessible Cardinal.aleph0.{u + 1} where
  preservesColimitOfShape J _ _ := by
    have : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u + 1}
    rcases t with ⟨_ | n⟩ <;> (unfold testTgt; infer_instance)

private theorem bergner_iff_testMap (A : ScatArr.{u}) :
    bergnerWeakEquivalences A.hom ↔ ∀ t, Function.Surjective ((testMap.{u} t).app A) := by
  have hhom : (∀ n : ℕ, Function.Surjective ((totalNat (homLiftsToSquares'.{u} n)).app A)) ↔
      ∀ x y : A.left, simplicialGeometricWeakEquivalences (A.hom.map x y) := by
    constructor
    · intro h x y
      have h' (n : ℕ) := (totalNat_surjective_iff (homLiftsToSquares'.{u} n) A).1 (h n) (x, y)
      change simplicialGeometricWeakEquivalences (Arrow.mk (A.hom.map x y)).hom
      rw [geometricWeakEquivalence_iff_kanRightFac_rlp (Arrow.mk (A.hom.map x y)),
        SSet.rlp_monomorphisms]
      rintro _ _ _ ⟨n⟩
      exact (boundaryLiftToSquare'_surjective_iff n _).1 (h' n)
    · intro h n
      rw [totalNat_surjective_iff]
      intro b
      have hrlp := (geometricWeakEquivalence_iff_kanRightFac_rlp (Arrow.mk (A.hom.map b.1 b.2))).1
        (h b.1 b.2)
      rw [SSet.rlp_monomorphisms] at hrlp
      exact (boundaryLiftToSquare'_surjective_iff n _).2 (hrlp _ ⟨n⟩)
  constructor
  · rintro ⟨h1, h2⟩ ⟨_ | n⟩
    · exact (essSurjWit_surjective_iff A).2 h2
    · exact hhom.2 h1 n
  · intro h
    exact ⟨hhom.1 (fun n ↦ h ⟨some n⟩), (essSurjWit_surjective_iff A).1 (h ⟨none⟩)⟩

/-- On any arrow in `L0.mapArrow.essImage`, every Bergner surjectivity test target is `0`-small. -/
private theorem small0_testTgt_of_essImage (b₀ : Arrow (EnrichedCat.{0, 1, 0} SSet.{0}))
    (t : ULift.{u + 1} (Option ℕ)) :
    Small.{0} ((testTgt.{u} t).obj (L0.{u}.mapArrow.obj b₀)) := by
  rcases t with ⟨_ | n⟩
  · exact ⟨b₀.right, ⟨Equiv.ulift⟩⟩
  · have hLeft : Small.{0} (L0.{u}.obj b₀.left) := ⟨b₀.left, ⟨Equiv.ulift⟩⟩
    have hPair : Small.{0} ((L0.{u}.obj b₀.left) × (L0.{u}.obj b₀.left)) := inferInstance
    have hFiber (p : (L0.{u}.obj b₀.left) × (L0.{u}.obj b₀.left)) :
        Small.{0} ((homSquares'.{u} n).obj (objPairs.elementsMk (L0.{u}.mapArrow.obj b₀) p)) := by
      have hsrc : FunctorToTypes.Small.{0} (p.1 ⟶[SSet.{u + 1}] p.2) :=
        fun d ↦ ⟨(p.1.down ⟶[SSet.{0}] p.2.down).obj d, ⟨Equiv.ulift⟩⟩
      have htgt : FunctorToTypes.Small.{0}
          ((L0.{u}.map b₀.hom).obj p.1 ⟶[SSet.{u + 1}] (L0.{u}.map b₀.hom).obj p.2) :=
        fun d ↦ ⟨(b₀.hom.obj p.1.down ⟶[SSet.{0}] b₀.hom.obj p.2.down).obj d, ⟨Equiv.ulift⟩⟩
      have hZ : FunctorToTypes.Small.{0} (kanFac.{u}.Z.obj (Arrow.mk ((L0.{u}.map b₀.hom).map p.1 p.2))) :=
        small0_kanFac_Z _ hsrc htgt
      have hbd : FunctorToTypes.Small.{0} (∂Δ[n] : SSet.{u + 1}) := small0_of_sset_finite _
      have hstd : FunctorToTypes.Small.{0} (Δ[n] : SSet.{u + 1}) := small0_of_sset_finite _
      have h1 : Small.{0} ((boundarySq.{u} n).left ⟶
          (kanRightFac.obj (Arrow.mk ((L0.{u}.map b₀.hom).map p.1 p.2))).left) :=
        small0_hom_of_small0_sset hbd hZ
      have h2 : Small.{0} ((boundarySq.{u} n).right ⟶
          (kanRightFac.obj (Arrow.mk ((L0.{u}.map b₀.hom).map p.1 p.2))).right) :=
        small0_hom_of_small0_sset hstd htgt
      exact small_of_injective
        (f := fun s : boundarySq.{u} n ⟶ kanRightFac.obj (Arrow.mk ((L0.{u}.map b₀.hom).map p.1 p.2)) ↦
          (s.left, s.right))
        (fun s₁ s₂ h ↦ Arrow.hom_ext _ _ (congrArg Prod.fst h) (congrArg Prod.snd h))
    change Small.{0} (Σ p : (L0.{u}.obj b₀.left) × (L0.{u}.obj b₀.left),
      (homSquares'.{u} n).obj (objPairs.elementsMk (L0.{u}.mapArrow.obj b₀) p))
    infer_instance

/-- Every uncountable regular cardinal is sharply greater than `ℵ₀`. -/
private theorem aleph0_sharplyLT_of_lt {κ : Cardinal.{u + 1}} [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0.{u + 1} < κ) :
    Cardinal.aleph0.{u + 1}.SharplyLT κ := by
  refine Cardinal.SharplyLT.of_pow_lt hκ fun α β hα hβ ↦ ?_
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 hα
  by_cases hβ0 : β < Cardinal.aleph0.{u + 1}
  · obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 hβ0
    have hpow : (m : Cardinal.{u + 1}) ^ (n : Cardinal.{u + 1}) = ((m ^ n : ℕ) : Cardinal.{u + 1}) := by
      simp
    rw [hpow]
    exact Cardinal.natCast_lt_aleph0.trans hκ
  · have hge : Cardinal.aleph0.{u + 1} ≤ β := not_lt.1 hβ0
    have hpow_nat : ∀ k : ℕ, β ^ k ≤ β := by
      intro k
      induction k with
      | zero => simpa using (Cardinal.one_le_aleph0.trans hge)
      | succ k ih =>
        rw [pow_succ]
        calc β ^ k * β ≤ β * β := mul_le_mul_of_nonneg_right ih zero_le
          _ = β := Cardinal.mul_eq_self hge
    have hpow_le : β ^ (n : Cardinal.{u + 1}) ≤ β := by
      rw [show β ^ (n : Cardinal.{u + 1}) = β ^ n by simp]
      exact hpow_nat n
    exact hpow_le.trans_lt hβ

/-- Adaptation of `CardinalSurjectivity.exists_small_surjectivity_presentation` at an explicit
regular cardinal `κ` with `μ.SharplyLT κ`. -/
private theorem exists_surjectivity_presentation_at {C : Type*} [Category.{u + 1} C]
    {I : Type (u + 1)} {μ : Cardinal.{u + 1}} [Fact μ.IsRegular]
    (F G : I → C ⥤ Type (u + 1)) (α : ∀ i, F i ⟶ G i)
    [∀ i, (F i).IsCardinalAccessible μ] [∀ i, (G i).IsCardinalAccessible μ]
    [IsCardinalAccessibleCategory C μ]
    {κ : Cardinal.{u + 1}} [Fact κ.IsRegular] (hκ : μ.SharplyLT κ)
    (hI : HasCardinalLT I κ)
    (hG : ∀ {X : C}, IsCardinalPresentable X μ → ∀ i, HasCardinalLT ((G i).obj X) κ)
    {X : C} (hX : ∀ i, Function.Surjective ((α i).app X)) :
    ∃ (J : Type (u + 1)) (_ : PartialOrder J) (_ : IsCardinalFiltered J κ),
      ((isCardinalPresentable C κ) ⊓
        (fun Y : C ↦ ∀ i, Function.Surjective ((α i).app Y))).colimitsOfShape J X := by
  classical
  let P : ObjectProperty C := fun Y ↦ ∀ i, Function.Surjective ((α i).app Y)
  obtain ⟨J₀, _, _, ⟨p₀⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable C μ).exists_colimitsOfShape X
  obtain ⟨J, _, hJ, e, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ μ
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J μ
  let p := p₀.reindex e
  have hstep (j : J) (i : I) (y : (G i).obj (p.diag.obj j)) :
      ∃ (k : J) (e' : j ⟶ k) (x : (F i).obj (p.diag.obj k)),
        (α i).app (p.diag.obj k) x = (G i).map (p.diag.map e') y := by
    obtain ⟨x, hx⟩ := hX i ((G i).map (p.ι.app j) y)
    let := (F i).preservesColimitsOfShape_of_isCardinalAccessible μ J
    let := (G i).preservesColimitsOfShape_of_isCardinalAccessible μ J
    obtain ⟨l, z, hz⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (F i) p.isColimit) x
    have heq : (G i).map (p.ι.app l) ((α i).app (p.diag.obj l) z) =
        (G i).map (p.ι.app j) y :=
      (congr_hom ((α i).naturality (p.ι.app l)) z).symm.trans
        ((congrArg ((α i).app X) hz).trans hx)
    obtain ⟨k, a, b, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff
      (p.diag ⋙ G i) (isColimitOfPreserves (G i) p.isColimit)).1 heq
    exact ⟨k, b, (F i).map (p.diag.map a) z,
      (congr_hom ((α i).naturality (p.diag.map a)) z).trans hk⟩
  let liftAt (j : J) (i : I) (y : (G i).obj (p.diag.obj j)) := (hstep j i y).choose
  let K := Subtype (IsCardinalFilteredAndHasCardinalLT μ κ J)
  let L : K ⥤ C := functor μ κ p
  let good := { A : K // P (L.obj A) }
  have exists_good (A : Set J) (hA : HasCardinalLT A κ) : ∃ B : good, A ⊆ B.val.val := by
    let requested (B : Set J) := B ∪ Set.range
      (fun t : (Σ j : B, Σ i : I, (G i).obj (p.diag.obj j.val)) ↦ liftAt t.1.val t.2.1 t.2.2)
    have hrequested (B : Set J) (hB : HasCardinalLT B κ) : HasCardinalLT (requested B) κ := by
      refine hasCardinalLT_union ((Cardinal.IsRegular.aleph0_le (show μ.IsRegular from Fact.out)).trans hκ.le)
        hB (HasCardinalLT.of_surjective ?_ _ Set.rangeFactorization_surjective)
      exact hasCardinalLT_sigma _ _ hB fun j ↦ hasCardinalLT_sigma _ _ hI (hG (p.prop_diag_obj j.val))
    have chooseNext (B : Set J) (hB : HasCardinalLT B κ) :
        ∃ B' : Set J, requested B ⊆ B' ∧ IsCardinalFiltered B' μ ∧ HasCardinalLT B' κ :=
      hκ.exists_isCardinalFiltered_set (requested B) (hrequested B hB)
    let next (B : Set J) := if hB : HasCardinalLT B κ then (chooseNext B hB).choose else B
    have next_spec (B : Set J) (hB : HasCardinalLT B κ) :
        requested B ⊆ next B ∧ IsCardinalFiltered (next B) μ ∧ HasCardinalLT (next B) κ := by
      have e' : next B = (chooseNext B hB).choose := dite_eq_left hB
      rw [e']; exact (chooseNext B hB).choose_spec
    have hnext (B : Set J) : B ≤ next B := by
      by_cases hB : HasCardinalLT B κ
      · exact Set.subset_union_left.trans (next_spec B hB).1
      · simp [next, hB]
    let stages (n : μ.ord.ToType) := supTransfiniteIterate next n A
    have hmono : Monotone stages := supTransfiniteIterate_monotone _ hnext
    have hsmall (n : μ.ord.ToType) : HasCardinalLT (stages n) κ := by
      induction n using SuccOrder.limitRecOn with
      | isMin n hn =>
        have := Cardinal.nonempty_ord_toType (c := μ) (Cardinal.IsRegular.ne_zero Fact.out)
        let := WellFoundedLT.toOrderBot μ.ord.ToType
        simpa [stages, hn.eq_bot] using hA
      | succ n hn ih =>
        dsimp only [stages]
        rw [supTransfiniteIterate_succ_of_not_isMax _ _ hn]
        exact (next_spec _ ih).2.2
      | isSuccLimit n hn ih =>
        dsimp only [stages]
        rw [supTransfiniteIterate_limit _ _ hn, Set.iSup_eq_iUnion]
        exact hasCardinalLT_iUnion _
          (HasCardinalLT.of_injective (by simpa [hasCardinalLT_iff_cardinal_mk_lt] using hκ.lt)
            _ Subtype.val_injective) (fun j ↦ ih _ j.prop)
    have hμ : μ.IsRegular := Fact.out
    let : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder hμ.aleph0_le
    let B := ⋃ n, stages n
    have hstep' (n : μ.ord.ToType) : stages (Order.succ n) = next (stages n) :=
      supTransfiniteIterate_succ _ _ _
    have hAB : A ⊆ B := by
      have := Cardinal.nonempty_ord_toType (c := μ) hμ.ne_zero
      let := WellFoundedLT.toOrderBot μ.ord.ToType
      exact (by simp [stages] : A ⊆ stages ⊥).trans (Set.subset_iUnion _ _)
    have hBfilt : IsCardinalFiltered B μ :=
      isCardinalFiltered_preorder _ _ (fun Z f hZ ↦ by
        have hZ' := (hasCardinalLT_iff_cardinal_mk_lt _ _).2 hZ
        have (z : Z) : ∃ n, (f z).val ∈ stages n := Set.mem_iUnion.1 (f z).prop
        choose n hn using this
        let l := IsCardinalFiltered.max n hZ'
        let : IsCardinalFiltered (stages (Order.succ l)) μ :=
          hstep' l ▸ (next_spec _ (hsmall l)).2.1
        let v (z : Z) : stages (Order.succ l) :=
          ⟨(f z).val, hmono ((leOfHom (IsCardinalFiltered.toMax n hZ' z)).trans (Order.le_succ l)) (hn z)⟩
        let z0 := IsCardinalFiltered.max v hZ'
        exact ⟨⟨z0.val, Set.subset_iUnion _ _ z0.prop⟩, fun z ↦ leOfHom (IsCardinalFiltered.toMax v hZ' z)⟩)
    have hBsmall : HasCardinalLT B κ :=
      hasCardinalLT_iUnion _ (by simpa [hasCardinalLT_iff_cardinal_mk_lt] using hκ.lt) hsmall
    let B' : K := ⟨B, hBfilt, hBsmall⟩
    have hB' : P (L.obj B') := by
      let : IsCardinalFiltered B'.val μ := B'.prop.1
      let : CategoryTheory.IsFiltered B'.val := isFiltered_of_isCardinalFiltered B'.val μ
      let : HasColimitsOfShape B'.val C := HasCardinalFilteredColimits.hasColimitsOfShape C μ B'.val
      intro i y
      let := (G i).preservesColimitsOfShape_of_isCardinalAccessible μ B'.val
      let E := B'.val.mono_coe.functor ⋙ p.diag
      obtain ⟨j, z, hz⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves (G i) (colimit.isColimit E)) y
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 j.prop
      have hmem : liftAt j.val i z ∈ stages (Order.succ n) := by
        rw [hstep']
        exact (next_spec _ (hsmall n)).1 (Or.inr ⟨⟨⟨j.val, hn⟩, i, z⟩, rfl⟩)
      obtain ⟨e', x, hx⟩ := (hstep j.val i z).choose_spec
      let k' : B'.val := ⟨liftAt j.val i z, Set.subset_iUnion _ _ hmem⟩
      refine ⟨(F i).map (colimit.ι E k') x, ?_⟩
      calc _ = (G i).map (colimit.ι E k') ((α i).app (E.obj k') x) :=
              congr_hom ((α i).naturality (colimit.ι E k')) x
           _ = (G i).map (colimit.ι E j) z := by
              change (G i).map (colimit.ι E k') ((α i).app (p.diag.obj (liftAt j.val i z)) x) = _
              rw [hx]
              exact congr_hom (((G i).map_comp (E.map (homOfLE (leOfHom e') : j ⟶ k'))
                (colimit.ι E k')).symm.trans
                ((G i).congr_map (colimit.w E (homOfLE (leOfHom e') : j ⟶ k')))) z
           _ = y := hz
    exact ⟨⟨B', hB'⟩, hAB⟩
  let : IsCardinalFiltered good κ := isCardinalFiltered_preorder good κ (fun Z A hA ↦ by
    obtain ⟨B, hB⟩ := exists_good (⋃ z, (A z).val.val)
      (hasCardinalLT_iUnion _ ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 hA)
        (fun z ↦ (A z).val.prop.2))
    exact ⟨B, fun z ↦ (Set.subset_iUnion (fun z ↦ (A z).val.val) z).trans hB⟩)
  let : CategoryTheory.IsFiltered good := isFiltered_of_isCardinalFiltered good κ
  let : IsDirectedOrder good := CategoryTheory.IsFiltered.isDirectedOrder good
  let hmon : Monotone (Subtype.val : good → K) := fun _ _ h ↦ h
  let : hmon.functor.Final := (Monotone.final_functor_iff hmon).2 fun B ↦ exists_good B.val B.prop.2
  let D : good ⥤ C := hmon.functor ⋙ L
  let c : Cocone D := (cocone μ κ p).whisker hmon.functor
  have hc : IsColimit c := (Functor.Final.isColimitWhiskerEquiv _ _).symm (isColimit μ κ p)
  refine ⟨good, inferInstance, inferInstance, ⟨⟨D, c.ι, hc⟩, fun B ↦ ⟨?_, B.prop⟩⟩⟩
  let E := B.val.val.mono_coe.functor ⋙ p.diag
  let (b : B.val.val) : IsCardinalPresentable (E.obj b) κ := by
    let : IsCardinalPresentable (E.obj b) μ := p.prop_diag_obj b.val
    exact isCardinalPresentable_of_le _ hκ.le
  exact isCardinalPresentable_of_isColimit _ (colimit.isColimit E) κ
    ((hasCardinalLT_arrow_iff_of_isThin _ _
      ((Cardinal.IsRegular.aleph0_le (show μ.IsRegular from Fact.out)).trans hκ.le)).2 B.val.prop.2)

/-- Every square from a finitely presentable arrow `L0.mapArrow.obj i₀` into a Bergner weak
equivalence `p` in `Cat_{SSet.{u + 1}}` factors through `L0.mapArrow.obj b₀` for a Bergner weak
equivalence `b₀` in `Cat_{SSet.{0}}`. -/
private theorem exists_small_bergnerWE_factorization
    (i₀ : Arrow (EnrichedCat.{0, 1, 0} SSet.{0})) [IsFinitelyPresentable.{0} i₀]
    (p : ScatArr.{u}) (hp : bergnerWeakEquivalences p.hom)
    (f : L0.{u}.mapArrow.obj i₀ ⟶ p) :
    ∃ (b₀ : Arrow (EnrichedCat.{0, 1, 0} SSet.{0}))
      (_ : bergnerWeakEquivalences b₀.hom)
      (l : L0.{u}.mapArrow.obj i₀ ⟶ L0.{u}.mapArrow.obj b₀)
      (r : L0.{u}.mapArrow.obj b₀ ⟶ p), l ≫ r = f := by
  let := isLocallyFinitelyPresentable_smallSimplicialCategory.{0}
  let := isLocallyFinitelyPresentable_smallSimplicialCategory.{u + 1}
  let P₀ : ObjectProperty (Arrow (EnrichedCat.{0, 1, 0} SSet.{0})) :=
    isCardinalPresentable _ Cardinal.aleph0.{0}
  have : ObjectProperty.EssentiallySmall.{0} P₀ := inferInstance
  obtain ⟨ι, rep₀, hrep₀⟩ := ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{0} P₀
  have hsmall (q : ι × Option ℕ) :
      Small.{0} ((testTgt.{u} ⟨q.2⟩).obj (L0.{u}.mapArrow.obj (rep₀ q.1))) :=
    small0_testTgt_of_essImage (rep₀ q.1) ⟨q.2⟩
  let κ₀ : Cardinal.{0} :=
    Order.succ (max (⨆ q : ι × Option ℕ,
      Cardinal.mk (Shrink.{0} ((testTgt.{u} ⟨q.2⟩).obj (L0.{u}.mapArrow.obj (rep₀ q.1)))))
      Cardinal.aleph0.{0})
  have : Fact κ₀.IsRegular := ⟨Cardinal.isRegular_succ (le_max_right _ _)⟩
  have hκ₀_gt : Cardinal.aleph0.{0} < κ₀ := (le_max_right _ _).trans_lt (Order.lt_succ _)
  let κ : Cardinal.{u + 1} := Cardinal.lift.{u + 1, 0} κ₀
  have : Fact κ.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have hκ_gt : Cardinal.aleph0.{u + 1} < κ := by
    rw [← Cardinal.lift_aleph0.{u + 1, 0}]; exact Cardinal.lift_lt.2 hκ₀_gt
  have hκ_sharp : Cardinal.aleph0.{u + 1}.SharplyLT κ := aleph0_sharplyLT_of_lt hκ_gt
  have hI : HasCardinalLT (ULift.{u + 1} (Option ℕ)) κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_uLift,
      show Cardinal.mk (Option ℕ) = Cardinal.aleph0.{0} from Cardinal.mk_denumerable _,
      Cardinal.lift_aleph0]
    exact hκ_sharp.lt
  have hG : ∀ {B : ScatArr.{u}}, IsCardinalPresentable B Cardinal.aleph0.{u + 1} →
      ∀ t : ULift.{u + 1} (Option ℕ), HasCardinalLT ((testTgt.{u} t).obj B) κ := by
    intro B hB t
    have : Fact (Cardinal.lift.{u + 1, 0} Cardinal.aleph0.{0}).IsRegular :=
      ⟨Cardinal.IsRegular.lift Cardinal.isRegular_aleph0⟩
    have : IsCardinalPresentable B (Cardinal.lift.{u + 1, 0} Cardinal.aleph0.{0}) := by
      simpa only [Cardinal.lift_aleph0] using hB
    obtain ⟨b₀, ⟨eB⟩⟩ :=
      mem_essImage_mapArrow_ssetChangeBaseLift_of_isCardinalPresentable Cardinal.aleph0.{0} B
    have hb₀_fp : IsCardinalPresentable b₀ Cardinal.aleph0.{0} := by
      have hBL0 : IsCardinalPresentable B.left Cardinal.aleph0.{u + 1} :=
        Functor.le_inverseImage_isCardinalPresentable
          (Arrow.leftFunc : Arrow (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) ⥤ _) _ B hB
      have hBR0 : IsCardinalPresentable B.right Cardinal.aleph0.{u + 1} :=
        Functor.le_inverseImage_isCardinalPresentable
          (Arrow.rightFunc : Arrow (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) ⥤ _) _ B hB
      have hpull : ∀ (X₀ : EnrichedCat.{0, 1, 0} SSet.{0}),
          IsCardinalPresentable (L0.{u}.obj X₀) Cardinal.aleph0.{u + 1} →
          IsCardinalPresentable X₀ Cardinal.aleph0.{0} := fun X₀ hX ↦ by
        have : PreservesColimitsOfSize.{0, 0} SSet.uliftFunctor.{u + 1, 0} :=
          preservesColimits_ssetULift.{0, u + 1}
        have : PreservesColimitsOfSize.{0, 0} L0.{u} :=
          preservesColimitsOfSize_changeBaseLift.{0, u + 1} SSet.uliftFunctor.{u + 1, 0}
        apply IsCardinalPresentable.mk
        intro J _ _ D c hc
        let eJ := AsSmall.equiv.{0, 0, u + 1} (C := J)
        have : IsCardinalFiltered (AsSmall.{u + 1} J) Cardinal.aleph0.{u + 1} := by
          simpa only [Cardinal.lift_aleph0] using
            isCardinalFiltered_of_equivalence_lift eJ.symm Cardinal.aleph0.{0}
        have hcL : IsColimit ((L0.{u}.mapCocone c).whisker eJ.inverse) :=
          (Functor.Final.isColimitWhiskerEquiv eJ.inverse _).2 (isColimitOfPreserves L0.{u} hc)
        let ff := fullyFaithful_ssetChangeBaseLift.{0, u + 1}
        constructor
        · intro g
          obtain ⟨j, h, hh⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{u + 1}
            hcL (L0.{u}.map g)
          refine ⟨eJ.inverse.obj j, ff.preimage h, ff.map_injective ?_⟩
          rw [L0.map_comp, ff.map_preimage]; exact hh
        · intro j g₁ g₂ heq
          obtain ⟨k, m, hm⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{u + 1}
            hcL (i := eJ.functor.obj j) (L0.{u}.map g₁) (L0.{u}.map g₂)
            (by
              change L0.{u}.map g₁ ≫ L0.{u}.map (c.ι.app j) = L0.{u}.map g₂ ≫ L0.{u}.map (c.ι.app j)
              rw [← L0.map_comp, ← L0.map_comp, heq])
          refine ⟨eJ.inverse.obj k, eJ.inverse.map m, ff.map_injective ?_⟩
          rw [L0.map_comp, L0.map_comp]; exact hm
      have hb₀L : IsCardinalPresentable b₀.left Cardinal.aleph0.{0} :=
        hpull b₀.left (isCardinalPresentable_of_iso (Arrow.leftFunc.mapIso eB).symm _)
      have hb₀R : IsCardinalPresentable b₀.right Cardinal.aleph0.{0} :=
        hpull b₀.right (isCardinalPresentable_of_iso (Arrow.rightFunc.mapIso eB).symm _)
      exact Comma.isCardinalPresentable_mk (F₁ := 𝟭 _) (F₂ := 𝟭 _) b₀.hom
    have hmem : (ObjectProperty.ofObj rep₀).isoClosure b₀ := hrep₀ ▸ hb₀_fp
    obtain ⟨_, ⟨j⟩, ⟨ej⟩⟩ := hmem
    rcases t with ⟨t⟩
    let eTot : (testTgt.{u} ⟨t⟩).obj (L0.{u}.mapArrow.obj (rep₀ j)) ≅ (testTgt.{u} ⟨t⟩).obj B :=
      (testTgt.{u} ⟨t⟩).mapIso (L0.{u}.mapArrow.mapIso ej.symm ≪≫ eB)
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    have hmk1 : Cardinal.mk ((testTgt.{u} ⟨t⟩).obj B) =
        Cardinal.mk ((testTgt.{u} ⟨t⟩).obj (L0.{u}.mapArrow.obj (rep₀ j))) :=
      Cardinal.eq.2 ⟨eTot.toEquiv.symm⟩
    have : Small.{0} ((testTgt.{u} ⟨t⟩).obj (L0.{u}.mapArrow.obj (rep₀ j))) := hsmall (j, t)
    have hmk2 : Cardinal.mk ((testTgt.{u} ⟨t⟩).obj (L0.{u}.mapArrow.obj (rep₀ j))) =
        Cardinal.lift.{u + 1, 0}
          (Cardinal.mk (Shrink.{0} ((testTgt.{u} ⟨t⟩).obj (L0.{u}.mapArrow.obj (rep₀ j))))) := by
      rw [← Cardinal.mk_uLift]
      exact Cardinal.eq.2 ⟨(equivShrink.{0} _).trans Equiv.ulift.symm⟩
    rw [hmk1, hmk2]
    exact Cardinal.lift_lt.2
      (((le_ciSup Cardinal.bddAbove_of_small (j, t)).trans (le_max_left _ _)).trans_lt
        (Order.lt_succ _))
  obtain ⟨J, hJ, hJκ, ⟨pres⟩⟩ := exists_surjectivity_presentation_at
    testSrc.{u} testTgt.{u} testMap.{u} hκ_sharp hI hG ((bergner_iff_testMap p).1 hp)
  have hi₀_pres : IsCardinalPresentable (L0.{u}.mapArrow.obj i₀) κ := by
    have hL0 : IsCardinalPresentable i₀.left Cardinal.aleph0.{0} :=
      Functor.le_inverseImage_isCardinalPresentable
        (Arrow.leftFunc : Arrow (EnrichedCat.{0, 1, 0} SSet.{0}) ⥤ _) _ i₀ inferInstance
    have hR0 : IsCardinalPresentable i₀.right Cardinal.aleph0.{0} :=
      Functor.le_inverseImage_isCardinalPresentable
        (Arrow.rightFunc : Arrow (EnrichedCat.{0, 1, 0} SSet.{0}) ⥤ _) _ i₀ inferInstance
    have hL1 : IsCardinalPresentable (L0.{u}.obj i₀.left) Cardinal.aleph0.{u + 1} := by
      simpa only [Cardinal.lift_aleph0] using
        isCardinalPresentable_ssetChangeBaseLift Cardinal.aleph0.{0} i₀.left
    have hR1 : IsCardinalPresentable (L0.{u}.obj i₀.right) Cardinal.aleph0.{u + 1} := by
      simpa only [Cardinal.lift_aleph0] using
        isCardinalPresentable_ssetChangeBaseLift Cardinal.aleph0.{0} i₀.right
    have hArr : IsCardinalPresentable (Arrow.mk (L0.{u}.map i₀.hom)) Cardinal.aleph0.{u + 1} :=
      Comma.isCardinalPresentable_mk (F₁ := 𝟭 _) (F₂ := 𝟭 _)
        (X₁ := L0.{u}.obj i₀.left) (X₂ := L0.{u}.obj i₀.right) (L0.{u}.map i₀.hom)
    have : IsCardinalPresentable (L0.{u}.mapArrow.obj i₀) Cardinal.aleph0.{u + 1} := hArr
    exact isCardinalPresentable_of_le (L0.{u}.mapArrow.obj i₀) hκ_sharp.le
  obtain ⟨j, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ pres.isColimit f
  have hj_pres : IsCardinalPresentable (pres.diag.obj j) κ := (pres.prop_diag_obj j).1
  have hj_we : bergnerWeakEquivalences (pres.diag.obj j).hom :=
    (bergner_iff_testMap _).2 (pres.prop_diag_obj j).2
  obtain ⟨b₀, ⟨eb⟩⟩ :=
    mem_essImage_mapArrow_ssetChangeBaseLift_of_isCardinalPresentable κ₀ (pres.diag.obj j)
  have hb₀_we : bergnerWeakEquivalences b₀.hom := by
    let := isExcellentModelCategory_kan.{u + 1}.enrichedModel
    have h1 : bergnerWeakEquivalences (L0.{u}.mapArrow.obj b₀).hom := by
      rw [← enrichedWeakEquivalences_kan, ← isExcellentModelCategory_kan.{u + 1}.enrichedModel_weakEquivalences]
      rw [(weakEquivalences _).arrow_iso_iff eb]
      rw [isExcellentModelCategory_kan.{u + 1}.enrichedModel_weakEquivalences, enrichedWeakEquivalences_kan]
      exact hj_we
    rw [← enrichedWeakEquivalences_kan] at h1 ⊢
    exact (enrichedWeakEquivalences_ssetChangeBaseLift_iff.{0, u + 1} b₀.hom).1 h1
  exact ⟨b₀, hb₀_we, g ≫ eb.inv, eb.hom ≫ pres.ι.app j, by
    rw [Category.assoc, Iso.inv_hom_id_assoc, hg]⟩

/-- **`0`-small-presentable generating trivial cofibrations of `Cat_{SSet.{u + 1}}`**:
there exist a `0`-small regular cardinal `μ0 : Cardinal.{0}` and a small family
`G : MorphismProperty (Cat_{SSet.{u + 1}})` generating `trivialCofibrations (Cat_{SSet.{u + 1}})`
whose endpoints are all `Cardinal.lift.{u + 1, 0} μ0`-presentable. -/
theorem exists_smallPresentable_trivialGenerators_kanEnrichedCat :
    letI := isExcellentModelCategory_kan.{u + 1}.enrichedModel
    ∃ (μ0 : Cardinal.{0}) (_ : Fact μ0.IsRegular)
      (G : MorphismProperty (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}))
      (_ : MorphismProperty.IsSmall.{u + 1} G),
      trivialCofibrations (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) =
        weakSaturation.{u + 1} G ∧
      letI : Fact (Cardinal.lift.{u + 1, 0} μ0).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ a : G.toSet,
        IsCardinalPresentable a.1.left (Cardinal.lift.{u + 1, 0} μ0) ∧
        IsCardinalPresentable a.1.right (Cardinal.lift.{u + 1, 0} μ0) := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  let := isExcellentModelCategory_kan.{u + 1}.enrichedModel
  have hLP0 : IsLocallyPresentable.{0} (EnrichedCat.{0, 1, 0} SSet.{0}) :=
    isExcellentModelCategory_kan.{0}.isLocallyPresentable_enrichedCat
  have hLP1 : IsLocallyPresentable.{u + 1} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
    isExcellentModelCategory_kan.{u + 1}.isLocallyPresentable_enrichedCat
  have : PreservesColimitsOfSize.{0, 0} SSet.uliftFunctor.{u + 1, 0} :=
    preservesColimits_ssetULift.{0, u + 1}
  have : PreservesColimitsOfSize.{0, 0} L0.{u} :=
    preservesColimitsOfSize_changeBaseLift.{0, u + 1} SSet.uliftFunctor.{u + 1, 0}
  obtain ⟨G₀, hG₀sm, hG₀⟩ := isExcellentModelCategory_kan.{0}.exists_enrichedModel.choose_spec.2.2.2.1
  let G : MorphismProperty (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
    MorphismProperty.ofHoms (fun g : G₀.toSet ↦ L0.{u}.map g.1.hom)
  have hG_small : MorphismProperty.IsSmall.{u + 1} G := by
    have : Small.{0} G₀.toSet := inferInstance
    have : Small.{u + 1} G₀.toSet :=
      small_of_injective (f := fun g : G₀.toSet ↦ ULift.up.{u + 1, 0} (equivShrink.{0} G₀.toSet g))
        fun _ _ h ↦ (equivShrink.{0} G₀.toSet).injective (congrArg ULift.down h)
    infer_instance
  let ep₀ : G₀.toSet ⊕ G₀.toSet → EnrichedCat.{0, 1, 0} SSet.{0} :=
    Sum.elim (fun a ↦ a.1.left) (fun a ↦ a.1.right)
  obtain ⟨μ0, hμ0, hμ0ep⟩ := (ObjectProperty.ofObj ep₀).le_isCardinalPresentable.{0}
  have : Fact (Cardinal.lift.{u + 1, 0} μ0).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have hG_pres : ∀ a : G.toSet,
      IsCardinalPresentable a.1.left (Cardinal.lift.{u + 1, 0} μ0) ∧
      IsCardinalPresentable a.1.right (Cardinal.lift.{u + 1, 0} μ0) := by
    rintro ⟨⟨X, Y, f⟩, hf⟩
    obtain ⟨g₀, hg₀⟩ := (MorphismProperty.ofHoms_iff _ _).1 hf
    have hL : IsCardinalPresentable g₀.1.left μ0 := hμ0ep _ ⟨Sum.inl g₀⟩
    have hR : IsCardinalPresentable g₀.1.right μ0 := hμ0ep _ ⟨Sum.inr g₀⟩
    have hL' : IsCardinalPresentable (Arrow.leftFunc.obj (Arrow.mk (L0.{u}.map g₀.1.hom)))
        (Cardinal.lift.{u + 1, 0} μ0) :=
      isCardinalPresentable_ssetChangeBaseLift μ0 g₀.1.left
    have hR' : IsCardinalPresentable (Arrow.rightFunc.obj (Arrow.mk (L0.{u}.map g₀.1.hom)))
        (Cardinal.lift.{u + 1, 0} μ0) :=
      isCardinalPresentable_ssetChangeBaseLift μ0 g₀.1.right
    exact ⟨isCardinalPresentable_of_iso (Arrow.leftFunc.mapIso (eqToIso hg₀)).symm _,
           isCardinalPresentable_of_iso (Arrow.rightFunc.mapIso (eqToIso hg₀)).symm _⟩
  have hG_le : G ≤ trivialCofibrations (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) := by
    intro X Y f hf
    obtain ⟨g₀, hg₀⟩ := (MorphismProperty.ofHoms_iff _ _).1 hf
    rw [(trivialCofibrations (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})).arrow_mk_iso_iff (eqToIso hg₀)]
    have hg0_tc : trivialCofibrations (EnrichedCat.{0, 1, 0} SSet.{0}) g₀.1.hom := by
      rw [hG₀]; exact le_weakSaturation G₀ _ g₀.2
    refine ⟨?_, ?_⟩
    · rw [isExcellentModelCategory_kan.{u + 1}.enrichedModel_cofibrations]
      exact cofibrations_ssetChangeBaseLift.{0, u + 1}
        (isExcellentModelCategory_kan.{0}.enrichedModel_cofibrations ▸ hg0_tc.1)
    · rw [isExcellentModelCategory_kan.{u + 1}.enrichedModel_weakEquivalences,
        enrichedWeakEquivalences_ssetChangeBaseLift_iff.{0, u + 1}]
      exact isExcellentModelCategory_kan.{0}.enrichedModel_weakEquivalences ▸ hg0_tc.2
  have hsat_le : weakSaturation.{u + 1} G ≤
      trivialCofibrations (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) := by
    rw [← fibrations_llp (C := EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})]
    intro A B f hf X Y p hp
    have hrlp : (trivialCofibrations (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})).rlp p := by
      rwa [trivialCofibrations_rlp]
    exact (weakSaturation_le_llp_rlp G f hf) p fun _ _ g hg ↦ hrlp g (hG_le g hg)
  -- `L0` sends `weakSaturation.{0} G₀` into `weakSaturation.{u + 1} G`!
  have hL0_sat : ∀ ⦃A B : EnrichedCat.{0, 1, 0} SSet.{0}⦄ (f : A ⟶ B),
      weakSaturation.{0} G₀ f →
      weakSaturation.{u + 1} G (L0.{u}.map f) := by
    let P : MorphismProperty (EnrichedCat.{0, 1, 0} SSet.{0}) :=
      (weakSaturation.{u + 1} G).inverseImage L0.{u}
    have hllp : weakSaturation.{u + 1} G = G.rlp.llp :=
      weakSaturation_eq_llp_rlp_of_isLocallyPresentable G
    have hP_retract : P.IsStableUnderRetracts := by
      have : (weakSaturation.{u + 1} G).IsStableUnderRetracts := by rw [hllp]; infer_instance
      exact { of_retract := fun r hg ↦ (weakSaturation.{u + 1} G).of_retract (r.map L0.{u}) hg }
    have hP_po : P.IsStableUnderCobaseChange := by
      have : (weakSaturation.{u + 1} G).IsStableUnderCobaseChange := by rw [hllp]; infer_instance
      exact { of_isPushout := fun sq hf ↦ (weakSaturation.{u + 1} G).of_isPushout (sq.map L0.{u}) hf }
    have hP_tc : P.IsStableUnderTransfiniteComposition.{0} := by
      have hsat : (weakSaturation.{u + 1} G).IsStableUnderTransfiniteComposition.{0} := by
        rw [hllp]; infer_instance
      exact
        { isStableUnderTransfiniteCompositionOfShape := fun J _ _ _ _ ↦
            { le := fun _ _ _ ⟨t⟩ ↦ by
                have : PreservesWellOrderContinuousOfShape J L0.{u} := ⟨fun j hj ↦ by
                  let : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
                  infer_instance⟩
                exact (hsat.isStableUnderTransfiniteCompositionOfShape J).le _
                  ⟨{ toTransfiniteCompositionOfShape := t.toTransfiniteCompositionOfShape.map L0.{u}
                     map_mem := fun j hj ↦ t.map_mem j hj }⟩ } }
    have : IsWeaklySaturated.{0} P :=
      (isWeaklySaturated_iff_of_hasCoproducts P).2 ⟨hP_po, hP_tc, hP_retract⟩
    have hG0_P : G₀ ≤ P := fun _ _ f hf ↦
      le_weakSaturation G _ ((MorphismProperty.ofHoms_iff _ _).2 ⟨⟨Arrow.mk f, hf⟩, rfl⟩)
    exact weakSaturation_le (W := P) hG0_P
  -- Key step: `G.rlp ⊓ W ≤ trivialFibrations`.
  have hrlp_W : G.rlp ⊓ weakEquivalences (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) ≤
      trivialFibrations (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) := by
    intro X Y p ⟨hp_rlp, hp_we⟩
    have hp_berg : bergnerWeakEquivalences p := by
      rw [← enrichedWeakEquivalences_kan, ← isExcellentModelCategory_kan.{u + 1}.enrichedModel_weakEquivalences]
      exact hp_we
    have hofHoms1 :
        MorphismProperty.ofHoms (fun n : ULift.{u + 1} ℕ ↦ (SSet.boundary.{u + 1} n.down).ι) =
        SSet.modelCategoryQuillen.I.{u + 1} := by
      ext _ _ f; exact ⟨fun ⟨n⟩ ↦ ⟨n.down⟩, fun ⟨n⟩ ↦ ⟨ULift.up n⟩⟩
    have hofHoms0 :
        MorphismProperty.ofHoms (fun n : ULift.{0} ℕ ↦ (SSet.boundary.{0} n.down).ι) =
        SSet.modelCategoryQuillen.I.{0} := by
      ext _ _ f; exact ⟨fun ⟨n⟩ ↦ ⟨n.down⟩, fun ⟨n⟩ ↦ ⟨ULift.up n⟩⟩
    let I₁ := sourceCofibrationGenerators (fun n : ULift.{u + 1} ℕ ↦ (SSet.boundary.{u + 1} n.down).ι)
    have hI₁ : cofibrations (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) =
        weakSaturation.{u + 1} I₁ := by
      rw [isExcellentModelCategory_kan.{u + 1}.enrichedModel_cofibrations,
        ← weakSaturation_eq_enrichedCofibrations
          (fun n : ULift.{u + 1} ℕ ↦ (SSet.boundary.{u + 1} n.down).ι)
          (by rw [hofHoms1]; exact KanModelStructure.combinatorial.2.2.2.1.symm)]
    rw [← cofibrations_rlp, hI₁, rlp_weakSaturation.{u + 1}]
    intro A B i hi
    have hgen : ∃ (A₀ B₀ : EnrichedCat.{0, 1, 0} SSet.{0}) (i₀ : A₀ ⟶ B₀),
        IsFinitelyPresentable.{0} (Arrow.mk i₀) ∧
        Cofibration i₀ ∧ Nonempty (L0.{u}.mapArrow.obj (Arrow.mk i₀) ≅ Arrow.mk i) := by
      rcases hi with _ | ⟨n⟩
      · refine ⟨_, _, addObject SSet.{0}, ?_, ?_, ⟨ssetChangeBaseLift_addObject_arrowIso'.{u}⟩⟩
        · have : IsFinitelyPresentable.{0} (empty SSet.{0}) := by
            have hinit : IsInitial (empty SSet.{0}) :=
              IsInitial.ofUniqueHom
                (fun C ↦ { obj := PEmpty.elim, map := fun x ↦ PEmpty.elim x,
                           map_id := fun x ↦ PEmpty.elim x, map_comp := fun x ↦ PEmpty.elim x })
                (fun _ _ ↦ EnrichedFunctor.ext _ (fun x ↦ PEmpty.elim x) (fun x ↦ PEmpty.elim x))
            have : ∀ k : Discrete PEmpty.{1},
                IsCardinalPresentable ((Functor.empty (EnrichedCat.{0, 1, 0} SSet.{0})).obj k)
                  Cardinal.aleph0.{0} := fun ⟨x⟩ ↦ x.elim
            exact isCardinalPresentable_of_isColimit (asEmptyCocone (empty SSet.{0})) hinit
              Cardinal.aleph0.{0} (hasCardinalLT_of_finite _ _ le_rfl)
          have : IsFinitelyPresentable.{0} (point SSet.{0}) := point_isCardinalPresentable _
          exact Comma.isCardinalPresentable_mk (F₁ := 𝟭 _) (F₂ := 𝟭 _)
            (X₁ := empty SSet.{0}) (X₂ := point SSet.{0}) (addObject SSet.{0})
        · rw [cofibration_iff, isExcellentModelCategory_kan.{0}.enrichedModel_cofibrations,
            ← weakSaturation_eq_enrichedCofibrations
              (fun k : ULift.{0} ℕ ↦ (SSet.boundary.{0} k.down).ι)
              (by rw [hofHoms0]; exact KanModelStructure.combinatorial.2.2.2.1.symm)]
          exact le_weakSaturation _ _ (MorphismProperty.ofHoms.mk none)
      · refine ⟨_, _, walkingArrowMap (SSet.boundary.{0} n.down).ι, ?_, ?_,
          ⟨ssetChangeBaseLift_walkingArrowMap_arrowIso'.{u} (SSet.boundary.{0} n.down).ι ≪≫ ?_⟩⟩
        · have : IsFinitelyPresentable.{0} (∂Δ[n.down] : SSet.{0}) := inferInstance
          have : IsFinitelyPresentable.{0} (Δ[n.down] : SSet.{0}) := inferInstance
          have : IsFinitelyPresentable.{0} (walkingArrow (∂Δ[n.down] : SSet.{0})) :=
            walking_isCardinalPresentable _ _
          have : IsFinitelyPresentable.{0} (walkingArrow (Δ[n.down] : SSet.{0})) :=
            walking_isCardinalPresentable _ _
          exact Comma.isCardinalPresentable_mk (F₁ := 𝟭 _) (F₂ := 𝟭 _) _
        · rw [cofibration_iff, isExcellentModelCategory_kan.{0}.enrichedModel_cofibrations,
            ← weakSaturation_eq_enrichedCofibrations
              (fun k : ULift.{0} ℕ ↦ (SSet.boundary.{0} k.down).ι)
              (by rw [hofHoms0]; exact KanModelStructure.combinatorial.2.2.2.1.symm)]
          exact le_weakSaturation _ _ (MorphismProperty.ofHoms.mk (some (ULift.up n.down)))
        · let eD := ssetULift_stdSimplexIso.{u} ⦋n.down⦌
          let eB : SSet.uliftFunctor.{u + 1, 0}.obj (∂Δ[n.down] : SSet.{0}) ≅ (∂Δ[n.down] : SSet.{u + 1}) :=
            NatIso.ofComponents
              (fun _ ↦
                { hom := TypeCat.ofHom fun x ↦ ⟨ULift.up x.down.1.down, x.down.2⟩
                  inv := TypeCat.ofHom fun x ↦ ULift.up ⟨ULift.up x.1.down, x.2⟩
                  hom_inv_id := rfl
                  inv_hom_id := rfl })
              (fun _ ↦ rfl)
          have hcomm : SSet.uliftFunctor.{u + 1, 0}.map (SSet.boundary.{0} n.down).ι ≫ eD.hom =
              eB.hom ≫ (SSet.boundary.{u + 1} n.down).ι := rfl
          let eWB : walkingArrow (SSet.uliftFunctor.{u + 1, 0}.obj (∂Δ[n.down] : SSet.{0})) ≅
              walkingArrow (∂Δ[n.down] : SSet.{u + 1}) :=
            { hom := walkingArrowMap eB.hom
              inv := walkingArrowMap eB.inv
              hom_inv_id := by rw [← walkingArrowMap_comp_eq, eB.hom_inv_id, walkingArrowMap_id_eq]
              inv_hom_id := by rw [← walkingArrowMap_comp_eq, eB.inv_hom_id, walkingArrowMap_id_eq] }
          let eWD : walkingArrow (SSet.uliftFunctor.{u + 1, 0}.obj (Δ[n.down] : SSet.{0})) ≅
              walkingArrow (Δ[n.down] : SSet.{u + 1}) :=
            { hom := walkingArrowMap eD.hom
              inv := walkingArrowMap eD.inv
              hom_inv_id := by rw [← walkingArrowMap_comp_eq, eD.hom_inv_id, walkingArrowMap_id_eq]
              inv_hom_id := by rw [← walkingArrowMap_comp_eq, eD.inv_hom_id, walkingArrowMap_id_eq] }
          exact Arrow.isoMk eWB eWD (by
            change walkingArrowMap eB.hom ≫ walkingArrowMap (SSet.boundary.{u + 1} n.down).ι =
              walkingArrowMap (SSet.uliftFunctor.{u + 1, 0}.map (SSet.boundary.{0} n.down).ι) ≫
                walkingArrowMap eD.hom
            rw [← walkingArrowMap_comp_eq, ← walkingArrowMap_comp_eq, hcomm])
    obtain ⟨A₀, B₀, i₀, hi₀_fp, hi₀_cof, ⟨ei⟩⟩ := hgen
    constructor
    intro f g sq
    let sq' : L0.{u}.mapArrow.obj (Arrow.mk i₀) ⟶ Arrow.mk p := ei.hom ≫ Arrow.homMk f g sq.w
    obtain ⟨b₀, hb₀_we, l, r, hlr⟩ := exists_small_bergnerWE_factorization (Arrow.mk i₀) (Arrow.mk p) hp_berg sq'
    let ff := fullyFaithful_ssetChangeBaseLift.{0, u + 1}
    let lL : A₀ ⟶ b₀.left := ff.preimage l.left
    let lR : B₀ ⟶ b₀.right := ff.preimage l.right
    have hl_comm : i₀ ≫ lR = lL ≫ b₀.hom := ff.map_injective (by
      rw [L0.map_comp, L0.map_comp, ff.map_preimage, ff.map_preimage]
      exact (Arrow.w l).symm)
    let P₀ := pushout i₀ lL
    let hP₀ : P₀ ⟶ b₀.right := pushout.desc lR b₀.hom hl_comm
    let fac := MorphismProperty.factorizationData (cofibrations (EnrichedCat.{0, 1, 0} SSet.{0}))
      (trivialFibrations (EnrichedCat.{0, 1, 0} SSet.{0})) hP₀
    have hpo_cof : Cofibration (pushout.inr i₀ lL) :=
      (cofibration_iff _).2 ((cofibrations _).of_isPushout (IsPushout.of_hasPushout i₀ lL).flip
        ((cofibration_iff _).1 hi₀_cof))
    let j₀ : b₀.left ⟶ fac.Z := pushout.inr i₀ lL ≫ fac.i
    have hj₀_cof : Cofibration j₀ := by
      have : Cofibration fac.i := (cofibration_iff _).2 fac.hi
      infer_instance
    have hj₀_we : WeakEquivalence j₀ := by
      have hfac_eq : j₀ ≫ fac.p = b₀.hom := by
        dsimp only [j₀]; rw [Category.assoc, fac.fac, pushout.inr_desc]
      have hb₀_w : WeakEquivalence b₀.hom :=
        (weakEquivalence_iff _).2 (isExcellentModelCategory_kan.{0}.enrichedModel_weakEquivalences.symm ▸
          enrichedWeakEquivalences_kan.symm ▸ hb₀_we)
      have hfp_w : WeakEquivalence fac.p := (weakEquivalence_iff _).2 fac.hp.2
      exact (weakEquivalence_iff _).2
        ((weakEquivalences _).of_postcomp j₀ fac.p ((weakEquivalence_iff _).1 hfp_w)
          (hfac_eq.symm ▸ (weakEquivalence_iff _).1 hb₀_w))
    have hj₀_sat : weakSaturation.{0} G₀ j₀ := by
      rw [← hG₀]; exact ⟨(cofibration_iff _).1 hj₀_cof, (weakEquivalence_iff _).1 hj₀_we⟩
    have hLj₀_sat : weakSaturation.{u + 1} G (L0.{u}.map j₀) := hL0_sat j₀ hj₀_sat
    have hp_sat_rlp : (weakSaturation.{u + 1} G).rlp p :=
      (rlp_weakSaturation.{u + 1} G).symm ▸ hp_rlp
    let sqLift : CommSq r.left (L0.{u}.map j₀) p (L0.{u}.map fac.p ≫ r.right) :=
      ⟨by
        rw [← Category.assoc, ← L0.map_comp]
        have hfac_eq : j₀ ≫ fac.p = b₀.hom := by
          dsimp only [j₀]; rw [Category.assoc, fac.fac, pushout.inr_desc]
        rw [hfac_eq]
        exact Arrow.w r⟩
    obtain ⟨m⟩ := ((hp_sat_rlp _ hLj₀_sat).sq_hasLift sqLift).exists_lift
    refine CommSq.HasLift.mk' ⟨ei.inv.right ≫ L0.{u}.map (pushout.inl i₀ lL ≫ fac.i) ≫ m.l, ?_, ?_⟩
    · have h1 : f = ei.inv.left ≫ l.left ≫ r.left := by
        have h := congrArg Arrow.Hom.left hlr
        change l.left ≫ r.left = ei.hom.left ≫ f at h
        rw [h, ← Category.assoc, show ei.inv.left ≫ ei.hom.left = 𝟙 A from
          congrArg Arrow.Hom.left ei.inv_hom_id]
        exact (Category.id_comp f).symm
      have h2 : i ≫ ei.inv.right = ei.inv.left ≫ L0.{u}.map i₀ := (Arrow.w ei.inv).symm
      rw [← Category.assoc, ← Category.assoc, h2, Category.assoc, Category.assoc,
        ← Category.assoc (L0.{u}.map i₀), ← L0.map_comp, ← Category.assoc i₀, pushout.condition,
        Category.assoc, L0.map_comp, Category.assoc, m.fac_left, ← Category.assoc, ff.map_preimage]
      exact h1.symm
    · have h1 : g = ei.inv.right ≫ l.right ≫ r.right := by
        have h := congrArg Arrow.Hom.right hlr
        change l.right ≫ r.right = ei.hom.right ≫ g at h
        rw [h, ← Category.assoc, show ei.inv.right ≫ ei.hom.right = 𝟙 B from
          congrArg Arrow.Hom.right ei.inv_hom_id]
        exact (Category.id_comp g).symm
      rw [Category.assoc, Category.assoc, m.fac_right, ← Category.assoc (L0.{u}.map _),
        ← L0.map_comp, Category.assoc, fac.fac, pushout.inl_desc, ff.map_preimage]
      exact h1.symm
  -- Retract argument: `trivialCofibrations ≤ weakSaturation.{u + 1} G`.
  have hle_sat : trivialCofibrations (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) ≤
      weakSaturation.{u + 1} G := by
    intro X Y i hi
    have := hasFunctorialFactorization_smallObject G
    let fac := MorphismProperty.factorizationData (weakSaturation.{u + 1} G) G.rlp i
    have hg_we : weakEquivalences (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) fac.i :=
      (hsat_le _ fac.hi).2
    have hq_we : weakEquivalences (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) fac.p :=
      (weakEquivalences _).of_precomp fac.i fac.p hg_we (fac.fac.symm ▸ hi.2)
    have hq_tf : trivialFibrations (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) fac.p :=
      hrlp_W _ ⟨fac.hp, hq_we⟩
    have hlift : HasLiftingProperty i fac.p :=
      (trivialFibrations_llp (C := EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) ▸ hi.1) _ hq_tf
    let sq : CommSq fac.i i fac.p (𝟙 Y) := ⟨by rw [fac.fac, Category.comp_id]⟩
    obtain ⟨m⟩ := (hlift.sq_hasLift sq).exists_lift
    let ret : RetractArrow i fac.i :=
      { i := Arrow.homMk (𝟙 X) m.l ((Category.id_comp fac.i).trans m.fac_left.symm)
        r := Arrow.homMk (𝟙 X) fac.p ((Category.id_comp i).trans fac.fac.symm)
        retract := Arrow.hom_ext _ _ (Category.id_comp _) m.fac_right }
    exact (weakSaturation.{u + 1} G).of_retract ret fac.hi
  exact ⟨μ0, hμ0, G, hG_small, le_antisymm hle_sat hsat_le, hG_pres⟩

end SmallTrivialGenerators

/-! ### Part 4: Explicit `u`-small stability cardinal in `Aᵒᵖ ⥤ Cat_{SSet.{u + 1}}` -/

section SmallStabilityCardinal

private theorem isHomotopyLimit_whisker_of_equivalence
    {M : Type*} [Category.{u + 1} M] [ModelCategory M]
    {K₁ K₂ : Type*} [Category K₁] [Category K₂]
    [HasLimitsOfShape K₁ M] [HasLimitsOfShape K₂ M]
    (eqv : K₂ ≌ K₁) (F : K₁ ⥤ M) (s : Cone F)
    (h : IsHomotopyLimit s) : IsHomotopyLimit (s.whisker eqv.functor) := by
  obtain ⟨R, hR⟩ := h
  have hRf : IsInjectivelyFibrant (eqv.functor ⋙ R.diagram) := fun A B i hi ↦ by
    let hT₁ := Functor.isTerminalConst K₁ (terminalIsTerminal (C := M))
    let hT₂ := Functor.isTerminalConst K₂ (terminalIsTerminal (C := M))
    let tA := eqv.inverse ⋙ A
    let tB := eqv.inverse ⋙ B
    let ti : tA ⟶ tB := Functor.whiskerLeft eqv.inverse i
    have hti : (injectiveCofibrations K₁ M ⊓ diagramWeakEquivalences K₁ M) ti :=
      ⟨fun k ↦ hi.1 (eqv.inverse.obj k), fun k ↦ hi.2 (eqv.inverse.obj k)⟩
    constructor
    intro f g sq
    let eR : eqv.inverse ⋙ eqv.functor ⋙ R.diagram ≅ R.diagram :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eqv.counitIso R.diagram ≪≫
        Functor.leftUnitor R.diagram
    let sq' : CommSq (Functor.whiskerLeft eqv.inverse f ≫ eR.hom) ti
        (hT₁.from R.diagram) (hT₁.from tB) := ⟨hT₁.hom_ext _ _⟩
    obtain ⟨m⟩ := ((R.fibrant ti hti).sq_hasLift sq').exists_lift
    let l : B ⟶ eqv.functor ⋙ R.diagram :=
      (Functor.leftUnitor B).inv ≫ Functor.whiskerRight eqv.unitIso.hom B ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft eqv.functor (m.l ≫ eR.inv) ≫
        (Functor.associator _ _ _).symm.hom ≫ Functor.whiskerRight eqv.unitIso.inv _ ≫
        (Functor.leftUnitor _).hom
    refine CommSq.HasLift.mk' ⟨l, ?_, hT₂.hom_ext _ _⟩
    ext k
    have hmk := NatTrans.congr_app m.fac_left (eqv.functor.obj k)
    change (i.app (eqv.inverse.obj (eqv.functor.obj k))) ≫ m.l.app (eqv.functor.obj k) =
      f.app (eqv.inverse.obj (eqv.functor.obj k)) ≫ eR.hom.app (eqv.functor.obj k) at hmk
    dsimp only [l, eR, NatTrans.comp_app, Functor.comp_obj, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.leftUnitor_inv_app, Functor.leftUnitor_hom_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv] at hmk ⊢
    simp only [Category.id_comp, Category.comp_id] at hmk ⊢
    have hi_nat := i.naturality (eqv.unitIso.hom.app k)
    have hf_nat := f.naturality (eqv.unitIso.hom.app k)
    change A.map (eqv.unitIso.hom.app k) ≫ i.app (eqv.inverse.obj (eqv.functor.obj k)) =
      i.app k ≫ B.map (eqv.unitIso.hom.app k) at hi_nat
    change A.map (eqv.unitIso.hom.app k) ≫ f.app (eqv.inverse.obj (eqv.functor.obj k)) =
      f.app k ≫ (eqv.functor ⋙ R.diagram).map (eqv.unitIso.hom.app k) at hf_nat
    simp only [Category.assoc]
    rw [← reassoc_of% hi_nat, reassoc_of% hmk, ← R.diagram.map_comp_assoc,
      eqv.counitIso.hom_inv_id_app]
    have h1 : R.diagram.map (𝟙 ((eqv.inverse ⋙ eqv.functor).obj (eqv.functor.obj k))) = 𝟙 _ :=
      R.diagram.map_id _
    rw [h1]
    change A.map (eqv.unitIso.hom.app k) ≫ f.app (eqv.inverse.obj (eqv.functor.obj k)) ≫
      𝟙 _ ≫ (eqv.functor ⋙ R.diagram).map (eqv.unitIso.inv.app k) ≫ 𝟙 _ = f.app k
    rw [Category.id_comp, Category.comp_id, ← Category.assoc, hf_nat, Category.assoc]
    change f.app k ≫ (eqv.functor ⋙ R.diagram).map (eqv.unitIso.hom.app k) ≫
      (eqv.functor ⋙ R.diagram).map (eqv.unitIso.inv.app k) = f.app k
    rw [← (eqv.functor ⋙ R.diagram).map_comp, eqv.unitIso.hom_inv_id_app]
    change f.app k ≫ (eqv.functor ⋙ R.diagram).map (𝟙 k) = f.app k
    rw [(eqv.functor ⋙ R.diagram).map_id, Category.comp_id]
  let R' : InjectiveFibrantReplacement (eqv.functor ⋙ F) :=
    { diagram := eqv.functor ⋙ R.diagram
      hom := Functor.whiskerLeft eqv.functor R.hom
      weakEquivalence := fun k ↦ R.weakEquivalence (eqv.functor.obj k)
      fibrant := hRf }
  refine ⟨R', ?_⟩
  let isLim1 : IsLimit ((limit.cone R.diagram).whisker eqv.functor) :=
    (Functor.Initial.isLimitWhiskerEquiv eqv.functor _).2 (limit.isLimit R.diagram)
  let isoLim : limit R.diagram ≅ limit (eqv.functor ⋙ R.diagram) :=
    isLim1.conePointUniqueUpToIso (limit.isLimit (eqv.functor ⋙ R.diagram))
  have hcmp : R.comparison s ≫ isoLim.hom = R'.comparison (s.whisker eqv.functor) := by
    apply limit.hom_ext
    intro k
    rw [Category.assoc]
    have h1 : isoLim.hom ≫ limit.π (eqv.functor ⋙ R.diagram) k =
        limit.π R.diagram (eqv.functor.obj k) :=
      isLim1.conePointUniqueUpToIso_hom_comp (limit.isLimit _) k
    rw [h1]
    simp [InjectiveFibrantReplacement.comparison, R']
  rw [← hcmp]
  infer_instance

/-- Equivalence of indexing categories preserves `IsHomotopyLimit`. -/
private theorem isHomotopyLimit_whiskerEquiv_iff
    {M : Type*} [Category.{u + 1} M] [ModelCategory M]
    [HasLimitsOfSize.{u + 1, u + 1} M] [HasLimitsOfSize.{u, u} M]
    {J₁ : Type u} [SmallCategory J₁] {J₂ : Type (u + 1)} [SmallCategory J₂]
    (e : J₂ ≌ J₁) (D : J₁ ⥤ M) (c : Cone D) :
    IsHomotopyLimit c ↔ IsHomotopyLimit (c.whisker e.functor) := by
  constructor
  · exact isHomotopyLimit_whisker_of_equivalence e D c
  · intro h
    have h2 := isHomotopyLimit_whisker_of_equivalence e.symm (e.functor ⋙ D) (c.whisker e.functor) h
    obtain ⟨R, hR⟩ := h2
    let eD : e.inverse ⋙ e.functor ⋙ D ≅ D :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso D ≪≫ Functor.leftUnitor D
    let R' : InjectiveFibrantReplacement D :=
      { diagram := R.diagram
        hom := eD.inv ≫ R.hom
        weakEquivalence := fun k ↦ (weakEquivalences M).comp_mem _ _
          (mem_weakEquivalences (eD.inv.app k)) (R.weakEquivalence k)
        fibrant := R.fibrant }
    refine ⟨R', ?_⟩
    have hcmp : R'.comparison c = R.comparison ((c.whisker e.functor).whisker e.inverse) := by
      apply limit.hom_ext
      intro k
      simp only [InjectiveFibrantReplacement.comparison, R', limit.lift_π, Cone.postcompose_obj_π,
        NatTrans.comp_app, Cone.whisker_π, Functor.whiskerLeft_app, eD, Iso.trans_inv,
        Iso.symm_inv, Functor.isoWhiskerRight_inv, Functor.leftUnitor_inv_app,
        Functor.associator_hom_app, Category.id_comp, Category.comp_id]
      rw [← Category.assoc]
      congr 1
      exact c.w (e.counitIso.inv.app k)
    rwa [hcmp]

/-- **Unconditional `u`-small homotopy-limit stability cardinal for Kan–Quillen simplicial
categories**, discharging the `(hstab)` hypothesis of
`IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit` for `S' = SSet.{u + 1}`. -/
theorem exists_small_stabilityCardinal_kanEnrichedCat
    {A : Type u} [PartialOrder A] [OrderTop A] :
    letI := isExcellentModelCategory_kan.{u + 1}.enrichedModel
    letI := isExcellentModelCategory_kan.{u + 1}.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable
      (C := EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
    letI : HasLimitsOfSize.{u, u} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
      hasLimitsOfSizeShrink.{u, u, u + 1, u + 1} _
    ∃ κ_stab : Cardinal.{u}, ∀ (κ : Cardinal.{u}) [Fact κ.IsRegular], κ_stab ≤ κ →
      letI : Fact (Cardinal.lift.{u + 1, u} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ (I : Type (u + 1)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{u + 1, u} κ)]
        (Z : I ⥤ Aᵒᵖ ⥤ EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) (c : Cocone Z),
        IsColimit c → (∀ j, IsHomotopyLimit (topCone (Z.obj j))) →
          IsHomotopyLimit (topCone c.pt) := by
  classical
  let := isExcellentModelCategory_kan.{u + 1}.enrichedModel
  let := isExcellentModelCategory_kan.{u + 1}.isLocallyPresentable_enrichedCat
  let : HasLimitsOfSize.{u + 1, u + 1} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
    hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
  let : HasLimitsOfSize.{u, u} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
    hasLimitsOfSizeShrink.{u, u, u + 1, u + 1} _
  let M := EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}
  let K0 := (BelowTop A)ᵒᵖ
  let K := AsSmall.{u + 1} K0
  let eK : K ≌ K0 := AsSmall.equiv.{u, u, u + 1}.symm
  -- Step 1: Generating cofibrations `I₁` and `0`-small-presentable generating trivial cofibrations `G`.
  have hofHoms : MorphismProperty.ofHoms (fun n : ULift.{u + 1} ℕ ↦ (SSet.boundary.{u + 1} n.down).ι) =
      SSet.modelCategoryQuillen.I.{u + 1} := by
    ext _ _ f; exact ⟨fun ⟨n⟩ ↦ ⟨n.down⟩, fun ⟨n⟩ ↦ ⟨ULift.up n⟩⟩
  let I₁ := sourceCofibrationGenerators (fun n : ULift.{u + 1} ℕ ↦ (SSet.boundary.{u + 1} n.down).ι)
  have : MorphismProperty.IsSmall.{u + 1} I₁ := enrichedGenerators_small.{u + 1, u + 1, u + 2, u + 1} _ _ _
  have hI₁ : I₁.rlp = trivialFibrations M := by
    rw [← rlp_weakSaturation.{u + 1}, ← cofibrations_rlp,
      isExcellentModelCategory_kan.{u + 1}.enrichedModel_cofibrations,
      ← weakSaturation_eq_enrichedCofibrations
        (fun n : ULift.{u + 1} ℕ ↦ (SSet.boundary.{u + 1} n.down).ι)
        (by rw [hofHoms]; exact KanModelStructure.combinatorial.2.2.2.1.symm)]
  obtain ⟨μ0, _, G, hGsm, hGsat, hGpres⟩ := exists_smallPresentable_trivialGenerators_kanEnrichedCat.{u}
  have : Fact (Cardinal.lift.{u + 1, 0} μ0).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have hG_rlp : G.rlp = fibrations M := by
    rw [← rlp_weakSaturation.{u + 1}, ← hGsat, trivialCofibrations_rlp]
  -- Step 2: Explicit `u`-small regular cardinal `κ_stab` dominating `μ0`, `Arrow K0`, and `ℵ₀`.
  let κ_stab : Cardinal.{u} :=
    Order.succ (max (max (Cardinal.lift.{u, 0} μ0) (Cardinal.mk (Arrow K0))) Cardinal.aleph0.{u})
  have hκs_reg : Fact κ_stab.IsRegular := ⟨Cardinal.isRegular_succ (le_max_right _ _)⟩
  let κ' : Cardinal.{u + 1} := Cardinal.lift.{u + 1, u} κ_stab
  have hκ'_reg : Fact κ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have hω_lt : Cardinal.aleph0.{u + 1} < κ' := by
    rw [← Cardinal.lift_aleph0.{u + 1, u}]
    exact Cardinal.lift_lt.2 ((le_max_right _ _).trans_lt (Order.lt_succ _))
  have hμ0_le : Cardinal.lift.{u + 1, 0} μ0 ≤ κ' := by
    have h1 : Cardinal.lift.{u, 0} μ0 ≤ κ_stab :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
    simpa only [κ', Cardinal.lift_lift] using Cardinal.lift_le.2 h1
  have hK_lt : HasCardinalLT (Arrow K) κ' := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    have hmk : Cardinal.mk (Arrow K) = Cardinal.lift.{u + 1, u} (Cardinal.mk (Arrow K0)) := by
      rw [← Cardinal.mk_uLift]
      exact Cardinal.eq.2 ⟨
        { toFun := fun a ↦ ULift.up (Arrow.mk (eK.functor.map a.hom))
          invFun := fun a ↦ Arrow.mk (eK.inverse.map a.down.hom)
          left_inv := fun ⟨⟨l⟩, ⟨r⟩, ⟨f⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨l, r, f⟩⟩ ↦ rfl }⟩
    rw [hmk]
    exact Cardinal.lift_lt.2
      (((le_max_right (Cardinal.lift.{u, 0} μ0) _).trans (le_max_left _ _)).trans_lt
        (Order.lt_succ _))
  have hM_κ' : IsCardinalLocallyPresentable M κ' := by
    let := isLocallyFinitelyPresentable_smallSimplicialCategory.{u + 1}
    exact IsCardinalLocallyPresentable.of_le M hω_lt.le
  have hKM_κ' : IsCardinalLocallyPresentable (K ⥤ M) κ' :=
    isCardinalLocallyPresentable_functorCategory K κ'
  have hKM_LP : IsLocallyPresentable.{u + 1} (K ⥤ M) := ⟨κ', hκ'_reg, hKM_κ'⟩
  -- Step 3: Build `κ'`-presentable generating trivial cofibrations `L_inj` for `K ⥤ M`!
  let S := weakSaturation.{u + 1} G
  obtain ⟨L_inj, hLsm, hL_char⟩ := exists_boundedDiagramGenerators K κ' G
  have hcG : G ≤ compactArrows S κ' := fun _ _ g hg ↦
    ⟨le_weakSaturation G g hg,
     isCardinalPresentable_monotone M hμ0_le _ (hGpres ⟨Arrow.mk g, hg⟩).1,
     isCardinalPresentable_monotone M hμ0_le _ (hGpres ⟨Arrow.mk g, hg⟩).2⟩
  have hL_le : L_inj ≤ S.functorCategory K := fun _ _ f hf ↦
    ((hL_char f).mp (L_inj.le_isoClosure f hf)).2.2
  have hL_eq : weakSaturation.{u + 1} L_inj = S.functorCategory K := by
    refine (weakSaturation_eq_functorCategory_iff_rlp K G L_inj hL_le).mpr ?_
    intro X Y p hp F H f hf
    let T := diagramGoodCellTrees hω_lt G rfl hcG f hf
    apply CellTree.GoodPresentation.hasLiftingProperty_of_slice_extensions T hω_lt hK_lt p
    intro M' N' e hsmall
    have hs (k : K) : (compactArrows S κ').pushouts (e.hom.app k) :=
      (T k).inclusion_pushout_of_smallDifference G rfl hcG
        (M'.support k).lower' (N'.support k).lower' (e.le k) (hsmall k)
    obtain ⟨B, C, g, b, d, hB, hC, hg, sq⟩ :=
      exists_boundedDiagram_pushout hK_lt
        (fun D hD k ↦ by let := hD; exact isCardinalPresentable_eval K κ' hK_lt k D)
        (fun D hD ↦ isCardinalPresentable_of_eval K κ' hK_lt D hD) e.hom hs
    have hSat : ∀ k, S (g.app k) :=
      fun k ↦ (MorphismProperty.pushouts_le_iff (P := compactArrows S κ') (Q := S)).2
        (fun _ _ _ h ↦ h.1) _ (hg k)
    have hKg : weakSaturation.{u + 1} L_inj g := by
      obtain ⟨B', C', g', hg', ⟨e'⟩⟩ := (hL_char g).mpr ⟨hB, hC, hSat⟩
      exact ((weakSaturation.{u + 1} L_inj).arrow_mk_iso_iff e').mp
        (le_weakSaturation L_inj _ hg')
    have hp' : (weakSaturation.{u + 1} L_inj).rlp p :=
      (rlp_weakSaturation L_inj).symm ▸ hp
    exact hp' _ (MorphismProperty.of_isPushout sq.flip hKg)
  have hLsat : weakSaturation.{u + 1} L_inj =
      injectiveCofibrations K M ⊓ diagramWeakEquivalences K M := by
    rw [hL_eq]
    change (weakSaturation.{u + 1} G).functorCategory K = _
    rw [← hGsat]
    ext X Y f
    exact ⟨fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩, fun h k ↦ ⟨h.1 k, h.2 k⟩⟩
  have hLrlp : L_inj.rlp = injectiveFibrations K M := by
    rw [← rlp_weakSaturation.{u + 1} L_inj, hLsat]; rfl
  obtain ⟨data, hdata⟩ := exists_smallObjectFactorization L_inj
  -- Step 4: Stability under `Cardinal.lift.{u + 1, u} κ`-filtered colimits for all regular `κ ≥ κ_stab`.
  refine ⟨κ_stab, ?_⟩
  intro κ hκ_reg hκ_ge I _ _ Z cZ hcZ hZ
  have : Fact (Cardinal.lift.{u + 1, u} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let κL : Cardinal.{u + 1} := Cardinal.lift.{u + 1, u} κ
  have hκ'_le : κ' ≤ κL := Cardinal.lift_le.2 hκ_ge
  have : IsCardinalLocallyPresentable M κL := IsCardinalLocallyPresentable.of_le M hκ'_le
  have hK_lt' : HasCardinalLT (Arrow K) κL := hK_lt.of_le hκ'_le
  have : CategoryTheory.IsFiltered I := isFiltered_of_isCardinalFiltered I κL
  have : IsConnected I := CategoryTheory.IsFiltered.isConnected I
  have hW : (weakEquivalences M).IsStableUnderColimitsOfShape I := by
    have hperf : IsPerfectMorphismClass.{u + 1} (weakEquivalences M) := by
      rw [isExcellentModelCategory_kan.{u + 1}.enrichedModel_weakEquivalences, enrichedWeakEquivalences_kan]
      exact isPerfectMorphismClass_bergnerWeakEquivalences.{u + 1}
    exact hperf.isStableUnderFilteredColimits.isStableUnderColimitsOfShape I
  have hacc := hdata κL
    (fun a ↦ isCardinalPresentable_monotone _ hκ'_le _
      ((hL_char a.1.hom).mp (L_inj.le_isoClosure _ a.2)).1)
    (fun a ↦ isCardinalPresentable_monotone _ hκ'_le _
      ((hL_char a.1.hom).mp (L_inj.le_isoClosure _ a.2)).2.1)
  have := Functor.preservesColimitsOfShape_of_isCardinalAccessible (factorizationDiagram data) κL I
  have := preservesColimitsOfShape_lim_of_isCardinalFiltered (M := M) κL hK_lt' I
  let Rfun : (Aᵒᵖ ⥤ M) ⥤ (K ⥤ M) :=
    (Functor.whiskeringLeft K Aᵒᵖ M).obj (eK.functor ⋙ (belowTopInclusion (A := A)).op)
  let X : I ⥤ K ⥤ M := Z ⋙ Rfun
  let cX : Cocone X := Rfun.mapCocone cZ
  have hcX : IsColimit cX := isColimitOfPreserves Rfun hcZ
  let P : I ⥤ M := Z ⋙ (evaluation Aᵒᵖ M).obj (op (⊤ : A))
  let cP : Cocone P := ((evaluation Aᵒᵖ M).obj (op (⊤ : A))).mapCocone cZ
  have hcP : IsColimit cP := isColimitOfPreserves ((evaluation Aᵒᵖ M).obj (op (⊤ : A))) hcZ
  let π : P ⋙ Functor.const K ⟶ X :=
    { app := fun j ↦ ((topCone (Z.obj j)).whisker eK.functor).π
      naturality := fun {i j} m ↦ by
        ext k
        exact ((Z.map m).naturality (homOfLE (le_top : (eK.functor.obj k).unop.val ≤ ⊤)).op).symm }
  let hT : IsTerminal ((Functor.const K).obj (⊤_ M)) := Functor.isTerminalConst K terminalIsTerminal
  let T : (K ⥤ M) ⥤ Arrow (K ⥤ M) :=
    { obj := fun F ↦ Arrow.mk (hT.from F)
      map := fun f ↦ Arrow.homMk f (𝟙 _) (hT.hom_ext _ _) }
  have hTc : IsColimit (T.mapCocone cX) :=
    Comma.fstSndJointlyReflectColimit hcX (isColimitConstCocone I ((Functor.const K).obj (⊤_ M)))
  have hZc : IsColimit (data.Z.mapCocone (T.mapCocone cX)) :=
    isColimitOfPreserves (factorizationDiagram data ⋙ (evaluation _ _).obj 1) hTc
  have hlimc : IsColimit (lim.mapCocone (data.Z.mapCocone (T.mapCocone cX))) :=
    isColimitOfPreserves lim hZc
  let rep (F : K ⥤ M) : InjectiveFibrantReplacement F :=
    { diagram := data.Z.obj (T.obj F)
      hom := data.i.app (T.obj F)
      weakEquivalence := (hLsat.le _ (data.hi (T.obj F))).2
      fibrant := by
        have h := hLrlp.le _ (data.hp (T.obj F))
        change injectiveFibrations K M (hT.from _)
        rwa [hT.hom_ext (hT.from _) (data.p.app (T.obj F))] }
  let φ : P ⟶ X ⋙ T ⋙ data.Z ⋙ lim :=
    { app := fun j ↦ (rep (X.obj j)).comparison ((topCone (Z.obj j)).whisker eK.functor)
      naturality := fun {j j'} g ↦ by
        apply limit.hom_ext
        intro k
        have h₁ : P.map g ≫ (π.app j').app k = (π.app j).app k ≫ (X.map g).app k := by
          simpa using congrArg (fun t ↦ t.app k) (π.naturality g)
        have h₂ : (X.map g).app k ≫ (data.i.app (T.obj (X.obj j'))).app k =
            (data.i.app (T.obj (X.obj j))).app k ≫ (data.Z.map (T.map (X.map g))).app k :=
          congrArg (fun t ↦ t.app k) (data.i.naturality (T.map (X.map g)))
        dsimp only [rep]
        simp only [Functor.comp_map, lim_map, Category.assoc, limMap_π,
          InjectiveFibrantReplacement.comparison, limit.lift_π, limit.lift_π_assoc,
          Cone.postcompose_obj_π, NatTrans.comp_app, Functor.const_obj_obj]
        rw [reassoc_of% h₁, h₂] }
  have hφ (j : I) : weakEquivalences M (φ.app j) :=
    (weakEquivalence_iff _).1
      ((isHomotopyLimit_iff_of_injectiveReplacement hI₁ hG_rlp _ (rep (X.obj j))).1
        ((isHomotopyLimit_whiskerEquiv_iff eK _ _).1 (hZ j)))
  rw [isHomotopyLimit_whiskerEquiv_iff eK _ _,
    isHomotopyLimit_iff_of_injectiveReplacement hI₁ hG_rlp _ (rep cX.pt), weakEquivalence_iff]
  refine hW.condition P _ cP _ hcP hlimc φ hφ _ fun j ↦ ?_
  apply limit.hom_ext
  intro k
  have hcomm : cP.ι.app j ≫ ((topCone cZ.pt).whisker eK.functor).π.app k =
      (π.app j).app k ≫ (cX.ι.app j).app k :=
    ((cZ.ι.app j).naturality (homOfLE (le_top : (eK.functor.obj k).unop.val ≤ ⊤)).op).symm
  have h₂ : (cX.ι.app j).app k ≫ (data.i.app (T.obj cX.pt)).app k =
      (data.i.app (T.obj (X.obj j))).app k ≫ (data.Z.map (T.map (cX.ι.app j))).app k :=
    congrArg (fun t ↦ t.app k) (data.i.naturality (T.map (cX.ι.app j)))
  dsimp only [rep, φ, Functor.mapCocone_pt, Functor.comp_obj]
  simp only [Functor.mapCocone_ι_app, lim_map, Category.assoc,
    InjectiveFibrantReplacement.comparison, limit.lift_π, Cone.postcompose_obj_π, NatTrans.comp_app]
  rw [reassoc_of% hcomm, h₂]
  simp
  rfl

end SmallStabilityCardinal

end

end HigherToposTheory.EnrichedModel
