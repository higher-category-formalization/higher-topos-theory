module

public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory
public import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
public import HigherToposTheory.Chapter3.MarkedCartesianModel
public import HigherToposTheory.Chapter3.MarkedCofibrationGenerators
public import HigherToposTheory.Chapter3.MarkedLimits
public import HigherToposTheory.Chapter3.SharpRightAnodyne

import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter3.AbsoluteMarkedPushoutProducts
import HigherToposTheory.Chapter3.MarkedAbsoluteProjectiveModelTransport
import HigherToposTheory.Chapter3.MarkedInternalHom
import HigherToposTheory.Chapter3.SharpGeometricEquivalences
import all HigherToposTheory.Chapter3.MarkedDerivedUnit
import all HigherToposTheory.Chapter3.MarkedPresentability

/-!
# Marked simplicial sets with the Cartesian model structure are excellent

[HTT Example A.3.2.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=882),
April 9, 2017, printed p. 864.

We first establish the transfer of the invertibility hypothesis along a monoidal left Quillen
functor ([HTT Lemma A.3.2.20](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=882),
printed p. 864), supplying all-object cofibrancy explicitly rather than invoking the refuted
inference of Remark A.3.2.17. We then transport the Cartesian model structure on
`MarkedSSetOver Δ[0]` from `§3.1` to `MarkedSSet.{u}`, verify axioms `(A1)`–`(A4)` and
all-object cofibrancy directly, prove that `X ↦ X♯ : SSet.{u} ⥤ MarkedSSet.{u}` is a monoidal
left Quillen functor from the Kan–Quillen model structure, and combine Example A.3.2.18 with
Lemma A.3.2.20 to conclude that `MarkedSSet.{u}` with the Cartesian model structure and
Cartesian product is an excellent model category.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  MorphismProperty SSet
open Functor.LaxMonoidal Functor.OplaxMonoidal
open HigherToposTheory.EnrichedModel
open scoped Simplicial

namespace HigherToposTheory.MarkedCartesianExcellentModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Part 1: Transfer of the invertibility hypothesis (HTT Lemma A.3.2.20) -/

section InvertibilityTransfer

universe w u u'

attribute [local instance] enrichedCategory

section WalkingIsos

variable {V : Type u} {W : Type u'} [Category.{w} V] [Category.{w} W]
  [MonoidalCategory V] [MonoidalCategory W]
  (F : V ⥤ W) [F.Monoidal]

private theorem lax_mu_leftUnitor_comp_eta :
    μ F (𝟙_ V) (𝟙_ V) ≫ F.map (λ_ (𝟙_ V)).hom ≫ η F = (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ W)).hom := by
  rw [← cancel_epi (ε F ⊗ₘ ε F), tensorHom_comp_tensorHom_assoc,
    Functor.Monoidal.ε_η, tensorHom_id, id_whiskerRight, Category.id_comp,
    tensorHom_def', Category.assoc, ← Functor.LaxMonoidal.left_unitality_assoc,
    leftUnitor_naturality_assoc, Functor.Monoidal.ε_η, Category.comp_id]

private theorem lax_mu_rightUnitor_comp_eta :
    μ F (𝟙_ V) (𝟙_ V) ≫ F.map (ρ_ (𝟙_ V)).hom ≫ η F = (η F ⊗ₘ η F) ≫ (ρ_ (𝟙_ W)).hom := by
  rw [← cancel_epi (ε F ⊗ₘ ε F), tensorHom_comp_tensorHom_assoc,
    Functor.Monoidal.ε_η, tensorHom_id, id_whiskerRight, Category.id_comp,
    tensorHom_def, Category.assoc, ← Functor.LaxMonoidal.right_unitality_assoc,
    rightUnitor_naturality_assoc, Functor.Monoidal.ε_η, Category.comp_id]

/-- Change of base along a strong monoidal functor identifies the enriched walking isomorphisms. -/
def changeBaseWalkingIsomorphismIso :
    (changeBase.{w, u, u', w} F).obj (walkingIsomorphism.{w} V) ≅ walkingIsomorphism.{w} W where
  hom :=
    { obj := fun x ↦ match x with
        | .source => .source
        | .target => .target
      map := fun _ _ ↦ η F
      map_id := fun _ ↦ by
        change (ε F ≫ F.map (𝟙 (𝟙_ V))) ≫ η F = 𝟙 (𝟙_ W)
        rw [F.map_id, Category.comp_id, Functor.Monoidal.ε_η]
      map_comp := fun _ _ _ ↦ by
        change (μ F (𝟙_ V) (𝟙_ V) ≫ F.map (λ_ (𝟙_ V)).hom) ≫ η F = (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ W)).hom
        rw [Category.assoc]
        exact lax_mu_leftUnitor_comp_eta F }
  inv :=
    { obj := fun x ↦ match x with
        | .source => .source
        | .target => .target
      map := fun _ _ ↦ ε F
      map_id := fun _ ↦ by
        change 𝟙 (𝟙_ W) ≫ ε F = ε F ≫ F.map (𝟙 (𝟙_ V))
        rw [F.map_id, Category.id_comp, Category.comp_id]
      map_comp := fun _ _ _ ↦ by
        change (λ_ (𝟙_ W)).hom ≫ ε F = (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ V) (𝟙_ V) ≫ F.map (λ_ (𝟙_ V)).hom
        rw [tensorHom_def', Category.assoc, ← Functor.LaxMonoidal.left_unitality,
          leftUnitor_naturality] }
  hom_inv_id := by
    refine EnrichedFunctor.ext _ (fun x ↦ by cases x <;> rfl) (fun x y ↦ ?_)
    change (η F ≫ ε F) ≫ eqToHom _ = 𝟙 (F.obj (𝟙_ V))
    have h : eqToHom (by cases x <;> cases y <;> rfl) = 𝟙 (F.obj (𝟙_ V)) := by
      cases x <;> cases y <;> rfl
    rw [h, Category.comp_id, Functor.Monoidal.η_ε]
  inv_hom_id := by
    refine EnrichedFunctor.ext _ (fun x ↦ by cases x <;> rfl) (fun x y ↦ ?_)
    change (ε F ≫ η F) ≫ eqToHom _ = 𝟙 (𝟙_ W)
    have h : eqToHom (by cases x <;> cases y <;> rfl) = 𝟙 (𝟙_ W) := by
      cases x <;> cases y <;> rfl
    rw [h, Category.comp_id, Functor.Monoidal.ε_η]

variable [HasInitial V] [HasInitial W]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorLeft X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorRight X)]
  [PreservesColimit (Functor.empty.{0} V) F]

/-- Change of base along a strong monoidal functor preserving initial objects identifies
the enriched walking arrows on the tensor units. -/
def changeBaseWalkingArrowIso :
    (changeBase.{w, u, u', w} F).obj (walkingArrow.{w, w, u} (𝟙_ V)) ≅
      walkingArrow.{w, w, u'} (𝟙_ W) where
  hom :=
    { obj := fun x ↦ match x with
        | .source => .source
        | .target => .target
      map := fun x y ↦ match x, y with
        | .source, .source => η F
        | .source, .target => η F
        | .target, .source => (initialIsInitial.isInitialObj F _).to (⊥_ W)
        | .target, .target => η F
      map_id := fun x ↦ by
        cases x <;>
        · change (ε F ≫ F.map (𝟙 (𝟙_ V))) ≫ η F = 𝟙 (𝟙_ W)
          rw [F.map_id, Category.comp_id, Functor.Monoidal.ε_η]
      map_comp := fun a b c ↦ by
        have hInit : IsInitial (F.obj (⊥_ V)) := initialIsInitial.isInitialObj F _
        cases a <;> cases b <;> cases c
        · change (μ F (𝟙_ V) (𝟙_ V) ≫ F.map (λ_ (𝟙_ V)).hom) ≫ η F =
            (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ W)).hom
          rw [Category.assoc]; exact lax_mu_leftUnitor_comp_eta F
        · change (μ F (𝟙_ V) (𝟙_ V) ≫ F.map (λ_ (𝟙_ V)).hom) ≫ η F =
            (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ W)).hom
          rw [Category.assoc]; exact lax_mu_leftUnitor_comp_eta F
        · exact (hInit.isInitialObj (tensorLeft (F.obj (𝟙_ V))) _).hom_ext _ _
        · change (μ F (𝟙_ V) (𝟙_ V) ≫ F.map (ρ_ (𝟙_ V)).hom) ≫ η F =
            (η F ⊗ₘ η F) ≫ (ρ_ (𝟙_ W)).hom
          rw [Category.assoc]; exact lax_mu_rightUnitor_comp_eta F
        · exact (hInit.isInitialObj (tensorRight (F.obj (𝟙_ V))) _).hom_ext _ _
        · exact (hInit.isInitialObj (tensorRight (F.obj (𝟙_ V))) _).hom_ext _ _
        · exact (hInit.isInitialObj (tensorLeft (F.obj (𝟙_ V))) _).hom_ext _ _
        · change (μ F (𝟙_ V) (𝟙_ V) ≫ F.map (λ_ (𝟙_ V)).hom) ≫ η F =
            (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ W)).hom
          rw [Category.assoc]; exact lax_mu_leftUnitor_comp_eta F }
  inv := WalkingArrow.desc (𝟙_ W) WalkingArrow.Obj.source WalkingArrow.Obj.target (ε F)
  hom_inv_id := by
    have hInit : IsInitial (F.obj (⊥_ V)) := initialIsInitial.isInitialObj F _
    refine EnrichedFunctor.ext _ (fun x ↦ by cases x <;> rfl) (fun x y ↦ ?_)
    cases x <;> cases y
    · change (η F ≫ ε F ≫ F.map (𝟙 (𝟙_ V))) ≫ 𝟙 _ = 𝟙 _
      rw [F.map_id, Category.comp_id, Category.comp_id, Functor.Monoidal.η_ε]
    · change (η F ≫ ε F) ≫ 𝟙 _ = 𝟙 _
      rw [Category.comp_id, Functor.Monoidal.η_ε]
    · exact hInit.hom_ext _ _
    · change (η F ≫ ε F ≫ F.map (𝟙 (𝟙_ V))) ≫ 𝟙 _ = 𝟙 _
      rw [F.map_id, Category.comp_id, Category.comp_id, Functor.Monoidal.η_ε]
  inv_hom_id := by
    refine WalkingArrow.ext (𝟙_ W) rfl rfl ?_
    change (ε F ≫ η F) ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id, Functor.Monoidal.ε_η]

/-- The walking-arrow and walking-isomorphism comparisons intertwine the canonical inclusions. -/
theorem changeBaseWalkingArrowIso_inv_comp_walkingArrowToIsomorphism :
    (changeBaseWalkingArrowIso.{w, u, u'} F).inv ≫
      (changeBase.{w, u, u', w} F).map (walkingArrowToIsomorphism.{w} V) ≫
      (changeBaseWalkingIsomorphismIso.{w, u, u'} F).hom =
      walkingArrowToIsomorphism.{w} W := by
  refine WalkingArrow.ext (𝟙_ W) rfl rfl ?_
  change (ε F ≫ F.map (𝟙 (𝟙_ V)) ≫ η F) ≫ 𝟙 (𝟙_ W) = 𝟙 (𝟙_ W)
  rw [F.map_id, Category.id_comp, Category.comp_id, Functor.Monoidal.ε_η]

end WalkingIsos

section EquivPreservation

variable {V : Type u} {W : Type u'} [Category.{w} V] [Category.{w} W]
  [MonoidalCategory V] [MonoidalCategory W]
  [ModelCategory V] [ModelCategory W]
  [(weakEquivalences V).IsMonoidal] [(weakEquivalences W).IsMonoidal]
  {F : V ⥤ W} {G : W ⥤ V} [F.Monoidal] {adj : F ⊣ G}

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

omit [(weakEquivalences V).IsMonoidal] [(weakEquivalences W).IsMonoidal] in
private theorem localization_map_adj_eq (hQ : IsQuillenAdjunction adj)
    {X : W} [IsCofibrant (𝟙_ V)] [IsFibrant X]
    {u v : 𝟙_ W ⟶ X} (huv : (Q[W]).map u = (Q[W]).map v) :
    letI := adj.rightAdjointLaxMonoidal
    (Q[V]).map (ε G ≫ G.map u) = (Q[V]).map (ε G ≫ G.map v) := by
  let := adj.rightAdjointLaxMonoidal
  have heq (k : 𝟙_ W ⟶ X) : ε G ≫ G.map k = adj.homEquiv (𝟙_ V) X (η F ≫ k) := by
    rw [Adjunction.homEquiv_unit, G.map_comp, ← Category.assoc]
    rfl
  rw [heq u, heq v]
  rw [← cancel_mono (hQ.rightComparison.app X)]
  rw [← hQ.derived_homEquiv (η F ≫ u), ← hQ.derived_homEquiv (η F ≫ v),
    (Q[W]).map_comp, (Q[W]).map_comp, huv]

private theorem isIso_localizedClassifiedEdge_adjunct (hQ : IsQuillenAdjunction adj)
    [HasInitial V] [HasInitial W]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
    [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorLeft X)]
    [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorRight X)]
    [IsCofibrant (𝟙_ V)] [IsCofibrant (𝟙_ W)]
    {C : EnrichedCat.{w, u', w} W} (hLoc : IsLocallyFibrant W C)
    (f : walkingArrow.{w, w, u'} (𝟙_ W) ⟶ C)
    (hf : IsIso (localizedClassifiedEdge f)) :
    letI := adj.rightAdjointLaxMonoidal
    letI : PreservesColimit (Functor.empty.{0} V) F :=
      adj.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
    IsIso (localizedClassifiedEdge
      ((changeBaseAdjunction.{w, u, u', w} adj).homEquiv _ _
        ((changeBaseWalkingArrowIso.{w, u, u'} F).hom ≫ f))) := by
  let := adj.rightAdjointLaxMonoidal
  let : PreservesColimit (Functor.empty.{0} V) F :=
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
  let x : C := f.obj WalkingArrow.Obj.source
  let y : C := f.obj WalkingArrow.Obj.target
  let fMap : 𝟙_ W ⟶ (x ⟶[W] y) := f.map WalkingArrow.Obj.source WalkingArrow.Obj.target
  have hfEq : IsEnrichedEquivalence (homotopyBase W) fMap := hf
  let : IsIso (homotopyArrow (homotopyBase W) fMap) := hfEq
  -- Lift the inverse of `[fMap]` in `hC` to an actual morphism `gMap : 𝟙_ W ⟶ C(y, x)`.
  let invArr : homotopyObject (homotopyBase W) y ⟶ homotopyObject (homotopyBase W) x :=
    inv (homotopyArrow (homotopyBase W) fMap)
  let invBase : (Q[W]).obj (𝟙_ W) ⟶ (Q[W]).obj (y ⟶[W] x) :=
    η (homotopyBase W) ≫ ForgetEnrichment.homTo (localizedBase W) invArr
  have : IsFibrant (y ⟶[W] x) := hLoc y x
  have : IsFibrant (x ⟶[W] x) := hLoc x x
  have : IsFibrant (y ⟶[W] y) := hLoc y y
  obtain ⟨gMap, hgMap⟩ := map_surjective_of_isLocalization (X := 𝟙_ W) (Y := (y ⟶[W] x)) (Q[W]) invBase
  have hgArrow : homotopyArrow (homotopyBase W) gMap = invArr := by
    unfold homotopyArrow
    change ForgetEnrichment.homOf (localizedBase W) (ε (homotopyBase W) ≫ (Q[W]).map gMap) = invArr
    rw [hgMap]
    change ForgetEnrichment.homOf (localizedBase W)
      (ε (homotopyBase W) ≫ η (homotopyBase W) ≫ ForgetEnrichment.homTo (localizedBase W) invArr) = invArr
    rw [← Category.assoc, Functor.Monoidal.ε_η, Category.id_comp]
    rfl
  let compFG : 𝟙_ W ⟶ (x ⟶[W] x) := (λ_ (𝟙_ W)).inv ≫ (fMap ⊗ₘ gMap) ≫ eComp W x y x
  let compGF : 𝟙_ W ⟶ (y ⟶[W] y) := (λ_ (𝟙_ W)).inv ≫ (gMap ⊗ₘ fMap) ≫ eComp W y x y
  have hQ_fg : (Q[W]).map compFG = (Q[W]).map (eId W x) := by
    have h1 : homotopyArrow (homotopyBase W) compFG = homotopyArrow (homotopyBase W) (eId W x) := by
      rw [← homotopyArrow_comp, hgArrow, IsIso.hom_inv_id, homotopyArrow_eId]
    have h2 : ε (homotopyBase W) ≫ (Q[W]).map compFG = ε (homotopyBase W) ≫ (Q[W]).map (eId W x) :=
      congrArg (ForgetEnrichment.homTo (localizedBase W)) h1
    exact (cancel_epi (ε (homotopyBase W))).1 h2
  have hQ_gf : (Q[W]).map compGF = (Q[W]).map (eId W y) := by
    have h1 : homotopyArrow (homotopyBase W) compGF = homotopyArrow (homotopyBase W) (eId W y) := by
      rw [← homotopyArrow_comp, hgArrow, IsIso.inv_hom_id, homotopyArrow_eId]
    have h2 : ε (homotopyBase W) ≫ (Q[W]).map compGF = ε (homotopyBase W) ≫ (Q[W]).map (eId W y) :=
      congrArg (ForgetEnrichment.homTo (localizedBase W)) h1
    exact (cancel_epi (ε (homotopyBase W))).1 h2
  -- Transport `fMap` and `gMap` into `G(C)` along the lax monoidal right adjoint `G`.
  let GC : EnrichedCat.{w, u, w} V := (changeBase.{w, u', u, w} G).obj C
  let f₀ := (changeBaseAdjunction.{w, u, u', w} adj).homEquiv _ _
    ((changeBaseWalkingArrowIso.{w, u, u'} F).hom ≫ f)
  let x₀ : GC := x
  let y₀ : GC := y
  let f₀Map : 𝟙_ V ⟶ (x₀ ⟶[V] y₀) := ε G ≫ G.map fMap
  let g₀Map : 𝟙_ V ⟶ (y₀ ⟶[V] x₀) := ε G ≫ G.map gMap
  have hf₀_eq : (f₀.map WalkingArrow.Obj.source WalkingArrow.Obj.target : 𝟙_ V ⟶ (x₀ ⟶[V] y₀)) = f₀Map := by
    change adj.unit.app (𝟙_ V) ≫ G.map (η F ≫ fMap) = ε G ≫ G.map fMap
    rw [G.map_comp, ← Category.assoc]
    rfl
  have lax_comp {a b c : GC} (p : 𝟙_ W ⟶ ((show C from a) ⟶[W] (show C from b)))
      (q : 𝟙_ W ⟶ ((show C from b) ⟶[W] (show C from c))) :
      (λ_ (𝟙_ V)).inv ≫ ((ε G ≫ G.map p) ⊗ₘ (ε G ≫ G.map q)) ≫ eComp V a b c =
        ε G ≫ G.map ((λ_ (𝟙_ W)).inv ≫ (p ⊗ₘ q) ≫ eComp W (show C from a) (show C from b) (show C from c)) := by
    change (λ_ (𝟙_ V)).inv ≫ ((ε G ≫ G.map p) ⊗ₘ (ε G ≫ G.map q)) ≫
      μ G _ _ ≫ G.map (eComp W _ _ _) = _
    have hUnit : (λ_ (𝟙_ V)).inv ≫ (ε G ⊗ₘ ε G) ≫ μ G (𝟙_ W) (𝟙_ W) = ε G ≫ G.map (λ_ (𝟙_ W)).inv := by
      rw [← cancel_mono (G.map (λ_ (𝟙_ W)).hom), Category.assoc, Category.assoc, Category.assoc,
        ← G.map_comp, Iso.inv_hom_id, G.map_id, Category.comp_id,
        ← Functor.LaxMonoidal.tensorUnit_whiskerLeft_comp_leftUnitor_hom, leftUnitor_naturality,
        Iso.inv_hom_id_assoc]
    rw [← tensorHom_comp_tensorHom_assoc, μ_natural_assoc, ← G.map_comp,
      reassoc_of% hUnit, ← G.map_comp]
  have hV_fg : (Q[V]).map ((λ_ (𝟙_ V)).inv ≫ (f₀Map ⊗ₘ g₀Map) ≫ eComp V x₀ y₀ x₀) =
      (Q[V]).map (eId V x₀) := by
    rw [lax_comp fMap gMap]
    exact localization_map_adj_eq hQ hQ_fg
  have hV_gf : (Q[V]).map ((λ_ (𝟙_ V)).inv ≫ (g₀Map ⊗ₘ f₀Map) ≫ eComp V y₀ x₀ y₀) =
      (Q[V]).map (eId V y₀) := by
    rw [lax_comp gMap fMap]
    exact localization_map_adj_eq hQ hQ_gf
  change IsEnrichedEquivalence (homotopyBase V)
    (f₀.map WalkingArrow.Obj.source WalkingArrow.Obj.target : 𝟙_ V ⟶ (x₀ ⟶[V] y₀))
  rw [hf₀_eq]
  refine ⟨homotopyArrow (homotopyBase V) g₀Map, ?_, ?_⟩
  · change homotopyArrow (homotopyBase V) f₀Map ≫ homotopyArrow (homotopyBase V) g₀Map =
      𝟙 (homotopyObject (homotopyBase V) x₀)
    rw [homotopyArrow_comp, ← homotopyArrow_eId (homotopyBase V) x₀]
    unfold homotopyArrow
    exact congrArg (ForgetEnrichment.homOf (localizedBase V))
      (congrArg (ε (homotopyBase V) ≫ ·) hV_fg)
  · change homotopyArrow (homotopyBase V) g₀Map ≫ homotopyArrow (homotopyBase V) f₀Map =
      𝟙 (homotopyObject (homotopyBase V) y₀)
    rw [homotopyArrow_comp, ← homotopyArrow_eId (homotopyBase V) y₀]
    unfold homotopyArrow
    exact congrArg (ForgetEnrichment.homOf (localizedBase V))
      (congrArg (ε (homotopyBase V) ≫ ·) hV_gf)

end EquivPreservation

/-- **HTT Lemma A.3.2.20**: Let `F : V ⥤ W` be a monoidal left Quillen functor between
combinatorial monoidal model categories satisfying `(A1)`, `(A3)`, `(A4)` and all-object
cofibrancy (explicitly supplied rather than inferred from refuted Remark A.3.2.17).
If `V` satisfies the invertibility hypothesis `(A5)`, then so does `W`. -/
theorem invertibilityHypothesis_of_monoidal_isQuillenAdjunction
    {V : Type u} {W : Type u'} [Category.{w} V] [Category.{w} W]
    [MonoidalCategory V] [MonoidalCategory W]
    [ModelCategory V] [ModelCategory W]
    [IsLocallyPresentable.{w} V] [IsLocallyPresentable.{w} W]
    (hIV : ∃ (I : MorphismProperty V) (_ : IsSmall.{w} I), cofibrations V = weakSaturation.{w} I)
    (hJV : ∃ (J : MorphismProperty V) (_ : IsSmall.{w} J), trivialCofibrations V = weakSaturation.{w} J)
    (hIW : ∃ (I : MorphismProperty W) (_ : IsSmall.{w} I), cofibrations W = weakSaturation.{w} I)
    (hJW : ∃ (J : MorphismProperty W) (_ : IsSmall.{w} J), trivialCofibrations W = weakSaturation.{w} J)
    (hFiltV : (weakEquivalences V).IsStableUnderFilteredColimits.{w, w})
    (hFiltW : (weakEquivalences W).IsStableUnderFilteredColimits.{w, w})
    (hBiV : IsLeftQuillenBifunctor (curriedTensor V))
    (hBiW : IsLeftQuillenBifunctor (curriedTensor W))
    (hCofV : ∀ X : V, IsCofibrant X)
    (hCofW : ∀ X : W, IsCofibrant X)
    [(weakEquivalences V).IsMonoidal] [(weakEquivalences W).IsMonoidal]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
    [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorLeft X)]
    [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorRight X)]
    {F : V ⥤ W} {G : W ⥤ V} [F.Monoidal] {adj : F ⊣ G}
    (hQ : IsQuillenAdjunction adj)
    (hInvV : InvertibilityHypothesis V) :
    InvertibilityHypothesis W := by
  have : ∀ Z : V, PreservesColimitsOfSize.{w, w} (tensorLeft Z) := hBiV.1
  have : ∀ Z : V, PreservesColimitsOfSize.{w, w} (tensorRight Z) := hBiV.2.1
  have : ∀ Z : W, PreservesColimitsOfSize.{w, w} (tensorLeft Z) := hBiW.1
  have : ∀ Z : W, PreservesColimitsOfSize.{w, w} (tensorRight Z) := hBiW.2.1
  have : (weakEquivalences V).IsStableUnderFilteredColimits.{w, w} := hFiltV
  have : (weakEquivalences W).IsStableUnderFilteredColimits.{w, w} := hFiltW
  -- Extract small generating sets for `V` and `W` and build both A.3.2.4 enriched model categories.
  obtain ⟨I'V, hI'V_small, hI'V⟩ := hIV
  obtain ⟨JV, hJV_small, hJV'⟩ := hJV
  obtain ⟨IV, AV, BV, iV, rfl⟩ := (isSmall_iff_eq_ofHoms.{w} I'V).1 hI'V_small
  have hJV_rlp : JV.rlp = fibrations V := by
    rw [← rlp_weakSaturation.{w}, ← hJV', trivialCofibrations_rlp]
  obtain ⟨_, _, MV, hProperV, hCofCatV, hWeakCatV, _, _⟩ :=
    exists_enrichedModelCategory iV JV hI'V.symm hJV_rlp hCofV
      (fun P Q hP hQ' ↦ (hBiV.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ').1)
      (fun P Q hP hQ' hw ↦ (weakEquivalence_iff _).2
        ((hBiV.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ').2 (.inl hw)).2)
      (fun P Q hP hQ' hw ↦ (weakEquivalence_iff _).2
        ((hBiV.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ').2 (.inr hw)).2)
  obtain ⟨I'W, hI'W_small, hI'W⟩ := hIW
  obtain ⟨JW, hJW_small, hJW'⟩ := hJW
  obtain ⟨IW, AW, BW, iW', rfl⟩ := (isSmall_iff_eq_ofHoms.{w} I'W).1 hI'W_small
  have hJW_rlp : JW.rlp = fibrations W := by
    rw [← rlp_weakSaturation.{w}, ← hJW', trivialCofibrations_rlp]
  obtain ⟨_, _, MW, hProperW, hCofCatW, hWeakCatW, _, _⟩ :=
    exists_enrichedModelCategory iW' JW hI'W.symm hJW_rlp hCofW
      (fun P Q hP hQ' ↦ (hBiW.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ').1)
      (fun P Q hP hQ' hw ↦ (weakEquivalence_iff _).2
        ((hBiW.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ').2 (.inl hw)).2)
      (fun P Q hP hQ' hw ↦ (weakEquivalence_iff _).2
        ((hBiW.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ').2 (.inr hw)).2)
  let := MV
  let := MW
  let := adj.rightAdjointLaxMonoidal
  let : PreservesColimit (Functor.empty.{0} V) F :=
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
  have hCofCatV' : cofibrations (EnrichedCat.{w, u, w} V) = enrichedCofibrations V :=
    hCofCatV.trans (weakSaturation_eq_enrichedCofibrations iV hI'V.symm)
  have hCofCatW' : cofibrations (EnrichedCat.{w, u', w} W) = enrichedCofibrations W :=
    hCofCatW.trans (weakSaturation_eq_enrichedCofibrations iW' hI'W.symm)
  -- The change-of-base adjunction `changeBase F ⊣ changeBase G` is Quillen (HTT A.3.2.6).
  let adjE := changeBaseAdjunction.{w, u, u', w} adj
  have hQE : IsQuillenAdjunction adjE :=
    changeBase_isQuillenAdjunction hI'V.symm hI'W.symm hCofCatV hCofCatW hWeakCatV hWeakCatW hQ hCofV
  -- Factor `[1]_V ⟶ [1]^~_V` as a cofibration `j` followed by a trivial fibration `j'`.
  let fac := MorphismProperty.factorizationData (cofibrations (EnrichedCat.{w, u, w} V))
    (trivialFibrations (EnrichedCat.{w, u, w} V)) (walkingArrowToIsomorphism.{w} V)
  have hjCof : Cofibration fac.i := (cofibration_iff _).2 fac.hi
  have hj'Weq : WeakEquivalence fac.p := ((mem_trivialFibrations_iff _).1 fac.hp).2
  -- Transport this factorization along `changeBase F`.
  let α := changeBaseWalkingArrowIso.{w, u, u'} F
  let β := changeBaseWalkingIsomorphismIso.{w, u, u'} F
  let iW : walkingArrow.{w, w, u'} (𝟙_ W) ⟶ (changeBase.{w, u, u', w} F).obj fac.Z :=
    α.inv ≫ (changeBase.{w, u, u', w} F).map fac.i
  let eW : (changeBase.{w, u, u', w} F).obj fac.Z ⟶ walkingIsomorphism.{w} W :=
    (changeBase.{w, u, u', w} F).map fac.p ≫ β.hom
  have hiWeW : iW ≫ eW = walkingArrowToIsomorphism.{w} W := by
    dsimp only [iW, eW]
    rw [Category.assoc, ← Category.assoc ((changeBase F).map fac.i), ← (changeBase F).map_comp,
      fac.fac]
    exact changeBaseWalkingArrowIso_inv_comp_walkingArrowToIsomorphism F
  have hiWCof : Cofibration iW := by
    have : Cofibration ((changeBase F).map fac.i) :=
      (cofibration_iff _).2 (hQE.map_cofibration _ (mem_cofibrations fac.i))
    infer_instance
  have heWWeq : WeakEquivalence eW := by
    have : WeakEquivalence ((changeBase F).map fac.p) := by
      rw [weakEquivalence_iff, hWeakCatW]
      exact changeBase_enrichedWeakEquivalence hQ hCofV (hWeakCatV ▸ mem_weakEquivalences fac.p)
    infer_instance
  -- By Remark A.3.2.14, it suffices to prove derived invertibility for `(iW, eW)`.
  rw [← enrichedInvertibility_iff_invertibilityHypothesis hCofCatW' hWeakCatW,
    enrichedInvertibility_iff_derived hWeakCatW hProperW iW eW hiWeW]
  have hInvV' : EnrichedDerivedInvertibility fac.i :=
    (enrichedInvertibility_iff_derived hWeakCatV hProperV fac.i fac.p fac.fac).1
      ((enrichedInvertibility_iff_invertibilityHypothesis hCofCatV' hWeakCatV).2 hInvV)
  -- Check derived invertibility for an arbitrary `f : walkingArrow (𝟙_ W) ⟶ C`.
  intro C f hf
  -- Reduce to a fibrant target `C'` via fibrant replacement `u : C ⟶ C'`.
  let fibFac := MorphismProperty.factorizationData (trivialCofibrations (EnrichedCat.{w, u', w} W))
    (fibrations (EnrichedCat.{w, u', w} W)) (terminal.from C)
  let u : C ⟶ fibFac.Z := fibFac.i
  have huCof : Cofibration u := ((mem_trivialCofibrations_iff _).1 fibFac.hi).1
  have huWeq : WeakEquivalence u := ((mem_trivialCofibrations_iff _).1 fibFac.hi).2
  have hC'Fib : IsFibrant fibFac.Z := by
    rw [isFibrant_iff, fibration_iff]
    have hterm : terminal.from fibFac.Z = fibFac.p := terminalIsTerminal.hom_ext _ _
    exact hterm ▸ fibFac.hp
  suffices hFibrant : WeakEquivalence (pushout.inr iW (f ≫ u)) by
    have hMap : WeakEquivalence (derivedInversionMap iW f u) :=
      weakEquivalence_derivedInversionMap hProperW iW f u
    have hComp : WeakEquivalence (u ≫ pushout.inr iW (f ≫ u)) := inferInstance
    rw [← inr_derivedInversionMap iW f u] at hComp
    exact weakEquivalence_of_postcomp (pushout.inr iW f) (derivedInversionMap iW f u)
  -- Now work on the fibrant target `C' := fibFac.Z`.
  let f' : walkingArrow.{w, w, u'} (𝟙_ W) ⟶ fibFac.Z := f ≫ u
  have hf' : IsIso (localizedClassifiedEdge f') :=
    (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hWeakCatW f u).2 hf
  have hLocC' : IsLocallyFibrant W fibFac.Z := fun x y ↦
    isFibrant_enrichedHom hI'W.symm hCofCatW hWeakCatW fibFac.Z x y
  have : IsCofibrant (𝟙_ V) := hCofV (𝟙_ V)
  have : IsCofibrant (𝟙_ W) := hCofW (𝟙_ W)
  let f₀ : walkingArrow.{w, w, u} (𝟙_ V) ⟶ (changeBase.{w, u', u, w} G).obj fibFac.Z :=
    adjE.homEquiv _ _ (α.hom ≫ f')
  have hf₀ : IsIso (localizedClassifiedEdge f₀) :=
    isIso_localizedClassifiedEdge_adjunct hQ hLocC' f' hf'
  -- By invertibility in `V`, `pushout.inr fac.i f₀` is a trivial cofibration in `EnrichedCat V`.
  have hWeqV : WeakEquivalence (pushout.inr fac.i f₀) := hInvV' f₀
  have hTrivCofV : trivialCofibrations (EnrichedCat.{w, u, w} V) (pushout.inr fac.i f₀) :=
    (mem_trivialCofibrations_iff _).2 ⟨inferInstance, hWeqV⟩
  -- Apply `changeBase F` (left Quillen): `F(pushout.inr fac.i f₀)` is a trivial cofibration in `EnrichedCat W`.
  have hTrivCofW : trivialCofibrations (EnrichedCat.{w, u', w} W)
      ((changeBase.{w, u, u', w} F).map (pushout.inr fac.i f₀)) :=
    hQE.map_trivialCofibration _ hTrivCofV
  -- Express `pushout.inr iW f'` as a pushout of `F(pushout.inr fac.i f₀)` along `adjE.counit.app fibFac.Z`.
  have hAdjFac : (changeBase.{w, u, u', w} F).map f₀ ≫ adjE.counit.app fibFac.Z = α.hom ≫ f' := by
    have h := (adjE.homEquiv _ _).symm_apply_apply (α.hom ≫ f')
    rwa [Adjunction.homEquiv_counit] at h
  have : (changeBase.{w, u, u', w} F).IsLeftAdjoint := adjE.isLeftAdjoint
  have hTopSq : IsPushout ((changeBase F).map fac.i) ((changeBase F).map f₀)
      ((changeBase F).map (pushout.inl fac.i f₀))
      ((changeBase F).map (pushout.inr fac.i f₀)) :=
    (IsPushout.of_hasPushout fac.i f₀).map (changeBase F)
  have hOuterSq : IsPushout ((changeBase F).map fac.i)
      ((changeBase F).map f₀ ≫ adjE.counit.app fibFac.Z)
      (pushout.inl iW f') (pushout.inr iW f') := by
    have hIsoSq : IsPushout (α.hom ≫ iW) (α.hom ≫ f')
        (pushout.inl iW f') (pushout.inr iW f') := by
      have hBase := IsPushout.of_hasPushout iW f'
      have hComm : (α.hom ≫ iW) ≫ pushout.inl iW f' = (α.hom ≫ f') ≫ pushout.inr iW f' := by
        rw [Category.assoc α.hom iW, pushout.condition, ← Category.assoc]
      refine IsPushout.mk ⟨hComm⟩ ⟨PushoutCocone.isColimitAux'
        (PushoutCocone.mk (pushout.inl iW f') (pushout.inr iW f') hComm) fun s ↦ ?_⟩
      refine ⟨hBase.desc s.inl s.inr ((cancel_epi α.hom).1 (by
        simpa only [Category.assoc] using s.condition)), ?_, ?_, fun hm₁ hm₂ ↦ ?_⟩
      · exact hBase.inl_desc _ _ _
      · exact hBase.inr_desc _ _ _
      · exact hBase.hom_ext (hm₁.trans (hBase.inl_desc _ _ _).symm)
          (hm₂.trans (hBase.inr_desc _ _ _).symm)
    have hiFac : α.hom ≫ iW = (changeBase F).map fac.i := by
      dsimp only [iW]
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rwa [hiFac, ← hAdjFac] at hIsoSq
  let q : (changeBase F).obj (pushout fac.i f₀) ⟶ pushout iW f' :=
    hTopSq.desc (pushout.inl iW f') (adjE.counit.app fibFac.Z ≫ pushout.inr iW f')
      (by rw [← Category.assoc, hOuterSq.w])
  have hBotSq : IsPushout ((changeBase F).map (pushout.inr fac.i f₀)) (adjE.counit.app fibFac.Z)
      q (pushout.inr iW f') := by
    have h := hOuterSq.flip.of_left' hTopSq.flip
    have hq : hTopSq.flip.desc (adjE.counit.app fibFac.Z ≫ pushout.inr iW f') (pushout.inl iW f')
        (by rw [← Category.assoc, hOuterSq.w.symm]) = q :=
      hTopSq.hom_ext (by simp [q]) (by simp [q])
    exact (hq ▸ h).flip
  have hOut : trivialCofibrations (EnrichedCat.{w, u', w} W) (pushout.inr iW f') :=
    (trivialCofibrations (EnrichedCat.{w, u', w} W)).of_isPushout hBotSq.flip hTrivCofW
  exact ((mem_trivialCofibrations_iff _).1 hOut).2

end InvertibilityTransfer

/-! ### Part 2: The absolute Cartesian model structure on `MarkedSSet.{u}` -/

section AbsoluteCartesianModel

universe u

/-- `MarkedSSet.cofibrationGenerators` is `u`-small (indexed by `Option ℕ`). -/
theorem isSmall_cofibrationGenerators :
    IsSmall.{u} MarkedSSet.cofibrationGenerators.{u} := by
  let g : ULift.{u} (Option ℕ) → Arrow MarkedSSet.{u} := fun k ↦ match k.down with
    | none => Arrow.mk (MarkedSSet.flatToSharp.app Δ[1])
    | some n => Arrow.mk (MarkedSSet.flat.map (SSet.boundary n).ι)
  have hEq : MarkedSSet.cofibrationGenerators.{u} = MorphismProperty.ofHoms (fun k ↦ (g k).hom) := by
    ext X Y f
    constructor
    · rintro (hf | hf)
      · cases hf with
        | mk n => exact MorphismProperty.ofHoms.mk (ULift.up (some n))
      · cases hf
        exact MorphismProperty.ofHoms.mk (ULift.up none)
    · rintro ⟨⟨_ | n⟩⟩
      · exact Or.inr .mk
      · exact Or.inl (.mk n)
  rw [hEq]
  exact MorphismProperty.isSmall_ofHoms.{u} (fun k : ULift.{u} (Option ℕ) ↦ (g k).hom)

/-- The monomorphisms in `MarkedSSet.{u}` are precisely `MarkedSSet.cofibrations`. -/
theorem cofibrations_eq_monomorphisms :
    MarkedSSet.cofibrations.{u} = monomorphisms MarkedSSet.{u} := by
  ext X Y f
  rw [MarkedSSet.cofibrations_iff, monomorphisms.iff]
  constructor
  · intro hf
    exact ⟨fun {Z} g h hgh ↦ MarkedSSet.hom_ext ((cancel_mono f.hom).1 (congrArg MarkedSSet.Hom.hom hgh))⟩
  · intro hf
    let : PreservesLimits MarkedSSet.forget.{u} := MarkedSSet.flatAdjunction.rightAdjoint_preservesLimits
    exact inferInstanceAs (Mono (MarkedSSet.forget.map f))

/-- Existence of the Cartesian model structure on `MarkedSSet.{u}` over the point `Δ[0]`,
with small generating cofibrations and small generating trivial cofibrations. -/
theorem exists_absoluteCartesianModelCategory :
    ∃ M : ModelCategory MarkedSSet.{u}, letI := M
      HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations ∧
      weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u} ∧
      ∃ (J : MorphismProperty MarkedSSet.{u}) (_ : IsSmall.{u} J),
        trivialCofibrations MarkedSSet.{u} = weakSaturation.{u} J := by
  obtain ⟨MP, _, hCP, hWP, _, JP, hJP_small, hJP⟩ :=
    MarkedSSet.exists_cartesianModelCategory (Δ[0] : SSet.{u})
  let := MP
  let := hJP_small
  obtain ⟨M, hC, hW, J, hJ_small, hJ_rlp⟩ :=
    MarkedSSet.exists_absoluteMarkedModelCategory_of_pointSlice hCP hWP JP hJP
  let := M
  let := hJ_small
  let : IsLocallyPresentable.{u} MarkedSSet.{u} := MarkedSSet.isLocallyPresentable
  have hJ : trivialCofibrations MarkedSSet.{u} = weakSaturation.{u} J := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, hJ_rlp, fibrations_llp]
  exact ⟨M, hC, hW, J, hJ_small, hJ⟩

/-- The absolute Cartesian model structure on `MarkedSSet.{u}` (over `Δ[0]`). -/
@[instance_reducible]
def absoluteCartesianModelCategory : ModelCategory MarkedSSet.{u} :=
  exists_absoluteCartesianModelCategory.choose

theorem absoluteCartesianModelCategory_cofibrations :
    letI := absoluteCartesianModelCategory.{u}
    HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations :=
  exists_absoluteCartesianModelCategory.choose_spec.1

theorem absoluteCartesianModelCategory_weakEquivalences :
    letI := absoluteCartesianModelCategory.{u}
    weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u} :=
  exists_absoluteCartesianModelCategory.choose_spec.2.1

theorem absoluteCartesianModelCategory_exists_trivialCofibrationGenerators :
    letI := absoluteCartesianModelCategory.{u}
    ∃ (J : MorphismProperty MarkedSSet.{u}) (_ : IsSmall.{u} J),
      trivialCofibrations MarkedSSet.{u} = weakSaturation.{u} J :=
  exists_absoluteCartesianModelCategory.choose_spec.2.2

/-- Axiom `(A3)`: Absolute Cartesian equivalences in `MarkedSSet.{u}` are stable under
filtered colimits. -/
theorem isStableUnderFilteredColimits_absoluteCartesianEquivalences :
    MarkedSSet.absoluteCartesianEquivalences.{u}.IsStableUnderFilteredColimits.{u, u} where
  isStableUnderColimitsOfShape J _ _ := by
    refine ⟨fun X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ ↦ ?_⟩
    change MarkedSSet.IsCartesianEquivalence (MarkedSSet.overPointFunctor.map φ)
    rw [MarkedSSet.cartesianEquivalence_iff_finiteReplacementVertexFiber]
    intro s
    let G : MarkedSSet.{u} ⥤ SSet.{u} :=
      MarkedSSet.overPointFunctor.{u} ⋙ MarkedSSet.finiteReplacementVertexFiber s
    let : (MarkedSSet.overPointFunctor.{u}).IsEquivalence :=
      (Over.equivalenceOfIsTerminal MarkedSSet.isTerminalSharpPoint).symm.isEquivalence_functor
    let : PreservesColimitsOfShape J (MarkedSSet.finiteReplacementVertexFiber s) :=
      MarkedSSet.preservesColimitsOfShape_finiteReplacementVertexFiber s
    let : PreservesColimitsOfShape J G := comp_preservesColimitsOfShape _ _
    exact (isPerfectMorphismClass_categoricalEquivalences.{u}.isStableUnderFilteredColimits.isStableUnderColimitsOfShape J).condition
      (X₁ ⋙ G) (X₂ ⋙ G) (G.mapCocone c₁) (G.mapCocone c₂)
      (isColimitOfPreserves G h₁) (isColimitOfPreserves G h₂)
      (Functor.whiskerRight f G)
      (fun j ↦ (MarkedSSet.cartesianEquivalence_iff_finiteReplacementVertexFiber _).1 (hf j) s)
      (G.map φ)
      (fun j ↦ by
        change G.map (c₁.ι.app j) ≫ G.map φ = G.map (f.app j) ≫ G.map (c₂.ι.app j)
        rw [← G.map_comp, ← G.map_comp, hφ j])

/-- Axiom `(A4)`: The Cartesian product on `MarkedSSet.{u}` is a left Quillen bifunctor
with respect to the absolute Cartesian model structure. -/
theorem isLeftQuillenBifunctor_tensor_markedCartesian [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u}) :
    IsLeftQuillenBifunctor (curriedTensor MarkedSSet.{u}) := by
  refine ⟨fun X ↦ inferInstance, fun X ↦ inferInstance, fun A B C D f g P hf hg ↦ ?_⟩
  have hf' : MarkedSSet.cofibrations f := hC ▸ (cofibration_iff f).1 hf
  have hg' : MarkedSSet.cofibrations g := hC ▸ (cofibration_iff g).1 hg
  obtain ⟨hPC, hPW⟩ := MarkedSSet.absoluteCartesian_pushoutProduct P hf' hg'
  refine ⟨(cofibration_iff P.ι).2 (hC ▸ hPC), fun hw ↦ ?_⟩
  have hW' : MarkedSSet.absoluteCartesianEquivalences f ∨ MarkedSSet.absoluteCartesianEquivalences g :=
    hw.imp (fun h ↦ hW ▸ (weakEquivalence_iff f).1 h) (fun h ↦ hW ▸ (weakEquivalence_iff g).1 h)
  exact (mem_trivialCofibrations_iff P.ι).2
    ⟨(cofibration_iff P.ι).2 (hC ▸ hPC), (weakEquivalence_iff P.ι).2 (hW ▸ hPW hW')⟩

/-- Every marked simplicial set is cofibrant in the absolute Cartesian model structure,
verified directly without relying on the refuted Remark A.3.2.17. -/
theorem allCofibrant_markedCartesian [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (X : MarkedSSet.{u}) : IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff, hC, MarkedSSet.cofibrations_iff]
  let : PreservesColimits MarkedSSet.forget.{u} := MarkedSSet.sharpAdjunction.leftAdjoint_preservesColimits
  have hInit : IsInitial (⊥_ MarkedSSet.{u}).obj :=
    initialIsInitial.isInitialObj MarkedSSet.forget _
  have e : (⊥_ MarkedSSet.{u}).obj ≅ (⊥_ SSet.{u}) := hInit.uniqueUpToIso initialIsInitial
  have hFac : (initial.to X).hom = e.hom ≫ initial.to X.obj := hInit.hom_ext _ _
  rw [hFac]
  let := kanQuillenModelCategory.{u}
  have hMono : Mono (initial.to X.obj) :=
    (monomorphisms.iff _).1
      (SSet.modelCategoryQuillen.cofibrations_eq ▸
        (cofibration_iff _).1 (isExcellentModelCategory_kan.allCofibrant X.obj))
  exact mono_comp _ _

end AbsoluteCartesianModel

/-! ### Part 3: `X ↦ X♯` is a monoidal left Quillen functor -/

section SharpMonoidalQuillen

universe u

/-- The sharp marking functor `X ↦ X♯ : SSet.{u} ⥤ MarkedSSet.{u}` is strong monoidal
with respect to the Cartesian products on `SSet.{u}` and `MarkedSSet.{u}`. -/
@[instance_reducible]
def sharpMonoidal : MarkedSSet.sharp.{u}.Monoidal :=
  have : PreservesLimits MarkedSSet.sharp.{u} :=
    MarkedSSet.sharpAdjunction.rightAdjoint_preservesLimits
  Functor.Monoidal.ofChosenFiniteProducts MarkedSSet.sharp.{u}

/-- `X ↦ X♯` is a left Quillen functor from the Kan–Quillen model structure on `SSet.{u}`
to any Cartesian model structure on `MarkedSSet.{u}` over `Δ[0]`. -/
theorem sharpCoreAdjunction_isQuillenAdjunction [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u}) :
    letI := kanQuillenModelCategory.{u}
    IsQuillenAdjunction MarkedSSet.sharpCoreAdjunction.{u} := by
  let := kanQuillenModelCategory.{u}
  refine ⟨fun A B f hf ↦ ?_, fun A B f hf ↦ ?_⟩
  · rw [hC, MarkedSSet.cofibrations_iff]
    exact (monomorphisms.iff f).1 (SSet.modelCategoryQuillen.cofibrations_eq ▸ hf)
  · obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff f).1 hf
    refine (mem_trivialCofibrations_iff _).2 ⟨?_, ?_⟩
    · rw [cofibration_iff, hC, MarkedSSet.cofibrations_iff]
      exact (monomorphisms.iff f).1
        (SSet.modelCategoryQuillen.cofibrations_eq ▸ (cofibration_iff f).1 hc)
    · rw [weakEquivalence_iff, hW]
      exact MarkedSSet.absoluteCartesianEquivalences_sharpMap_of_geometricWeakEquivalence
        ((weakEquivalence_iff f).1 hw)

end SharpMonoidalQuillen

/-! ### Part 4: HTT Example A.3.2.22 — `MarkedSSet.{u}` is an excellent model category -/

section ExcellentMarkedCartesian

universe u

private theorem trivialCofibrations_eq_of_classes {C : Type*} [Category* C]
    (M₁ M₂ : ModelCategory C)
    (hC : (letI := M₁; HomotopicalAlgebra.cofibrations C) =
      (letI := M₂; HomotopicalAlgebra.cofibrations C))
    (hW : (letI := M₁; weakEquivalences C) =
      (letI := M₂; weakEquivalences C)) :
    (letI := M₁; trivialCofibrations C) = (letI := M₂; trivialCofibrations C) := by
  ext X Y f
  exact and_congr
    (congrFun (congrFun (congrFun hC X) Y) f).to_iff
    (congrFun (congrFun (congrFun hW X) Y) f).to_iff

/-- Any model structure on `MarkedSSet.{u}` with the Cartesian cofibrations and absolute
Cartesian weak equivalences admits a small set of generating trivial cofibrations. -/
theorem exists_trivialCofibrationGenerators_of_classes [M : ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u}) :
    ∃ (J : MorphismProperty MarkedSSet.{u}) (_ : IsSmall.{u} J),
      trivialCofibrations MarkedSSet.{u} = weakSaturation.{u} J := by
  obtain ⟨M₀, hC₀, hW₀, J, hJ_small, hJ₀⟩ := exists_absoluteCartesianModelCategory.{u}
  refine ⟨J, hJ_small, ?_⟩
  exact (trivialCofibrations_eq_of_classes M M₀ (hC.trans hC₀.symm) (hW.trans hW₀.symm)).trans hJ₀

/-- The Cartesian model structure on `MarkedSSet.{u}` has monoidal weak equivalences. -/
theorem isMonoidal_weakEquivalences_markedCartesian [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u}) :
    (weakEquivalences MarkedSSet.{u}).IsMonoidal := by
  have hBi := isLeftQuillenBifunctor_tensor_markedCartesian hC hW
  exact weakEquivalences_isMonoidal_of_pushoutProduct
    (allCofibrant_markedCartesian hC)
    (fun P Q hP hQ hw ↦ (weakEquivalence_iff _).2
      ((hBi.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ).2 (.inl hw)).2)
    (fun P Q hP hQ hw ↦ (weakEquivalence_iff _).2
      ((hBi.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ).2 (.inr hw)).2)

/-- **HTT Example A.3.2.22**, clause `(A5)`: `MarkedSSet.{u}` with the Cartesian model structure
over `Δ[0]` satisfies the invertibility hypothesis, proved by transferring `SSet.{u}`'s
invertibility hypothesis (Example A.3.2.18) along `X ↦ X♯` via Lemma A.3.2.20. -/
theorem invertibilityHypothesis_markedCartesian [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u})
    [(weakEquivalences MarkedSSet.{u}).IsMonoidal] :
    InvertibilityHypothesis MarkedSSet.{u} := by
  let := kanQuillenModelCategory.{u}
  let := isMonoidal_weakEquivalences_kan.{u}
  let := sharpMonoidal.{u}
  let : IsLocallyPresentable.{u} SSet.{u} := isExcellentModelCategory_kan.isLocallyPresentable
  let : IsLocallyPresentable.{u} MarkedSSet.{u} := MarkedSSet.isLocallyPresentable
  have hKan := isExcellentModelCategory_kan.{u}
  let : ∀ X : SSet.{u}, PreservesColimit (Functor.empty.{0} SSet.{u}) (tensorLeft X) :=
    fun X ↦
      let _ := hKan.isLeftQuillenBifunctor_tensor.1 X
      let _ := preservesColimitsOfSize_shrink.{0, 0, u, u} (tensorLeft X)
      inferInstance
  let : ∀ X : SSet.{u}, PreservesColimit (Functor.empty.{0} SSet.{u}) (tensorRight X) :=
    fun X ↦
      let _ := hKan.isLeftQuillenBifunctor_tensor.2.1 X
      let _ := preservesColimitsOfSize_shrink.{0, 0, u, u} (tensorRight X)
      inferInstance
  exact invertibilityHypothesis_of_monoidal_isQuillenAdjunction
    hKan.exists_cofibrationGenerators
    hKan.exists_trivialCofibrationGenerators
    ⟨MarkedSSet.cofibrationGenerators.{u}, isSmall_cofibrationGenerators,
      hC.trans MarkedSSet.weakSaturation_cofibrationGenerators.symm⟩
    (exists_trivialCofibrationGenerators_of_classes hC hW)
    hKan.weakEquivalences_isStableUnderFilteredColimits
    (hW ▸ isStableUnderFilteredColimits_absoluteCartesianEquivalences)
    hKan.isLeftQuillenBifunctor_tensor
    (isLeftQuillenBifunctor_tensor_markedCartesian hC hW)
    hKan.allCofibrant
    (allCofibrant_markedCartesian hC)
    (sharpCoreAdjunction_isQuillenAdjunction hC hW)
    invertibilityHypothesis_kan

/-- **HTT Example A.3.2.22**: Any model structure on `MarkedSSet.{u}` with the Cartesian
cofibrations and absolute Cartesian weak equivalences over `Δ[0]` is an excellent model category
with respect to the Cartesian product. -/
theorem isExcellentModelCategory_markedCartesian_of_classes [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u}) :
    IsExcellentModelCategory MarkedSSet.{u} where
  isLocallyPresentable := MarkedSSet.isLocallyPresentable
  exists_cofibrationGenerators :=
    ⟨MarkedSSet.cofibrationGenerators.{u}, isSmall_cofibrationGenerators,
      hC.trans MarkedSSet.weakSaturation_cofibrationGenerators.symm⟩
  exists_trivialCofibrationGenerators := exists_trivialCofibrationGenerators_of_classes hC hW
  monomorphisms_le_cofibrations := (hC.trans cofibrations_eq_monomorphisms).ge
  cofibrations_isStableUnderProducts K := by
    rw [hC, cofibrations_eq_monomorphisms]
    exact isStableUnderProductsOfShape_monomorphisms K
  weakEquivalences_isStableUnderFilteredColimits :=
    hW ▸ isStableUnderFilteredColimits_absoluteCartesianEquivalences
  isLeftQuillenBifunctor_tensor := isLeftQuillenBifunctor_tensor_markedCartesian hC hW
  allCofibrant := allCofibrant_markedCartesian hC
  invertibility :=
    letI := isMonoidal_weakEquivalences_markedCartesian hC hW
    ⟨inferInstance, inferInstance, inferInstance, invertibilityHypothesis_markedCartesian hC hW⟩

/-- **HTT Example A.3.2.22**: Marked simplicial sets with the Cartesian model structure over
`Δ[0]` and the Cartesian product form an excellent model category. -/
theorem isExcellentModelCategory_markedCartesian :
    letI := absoluteCartesianModelCategory.{u}
    IsExcellentModelCategory MarkedSSet.{u} :=
  letI := absoluteCartesianModelCategory.{u}
  isExcellentModelCategory_markedCartesian_of_classes
    absoluteCartesianModelCategory_cofibrations
    absoluteCartesianModelCategory_weakEquivalences

end ExcellentMarkedCartesian

end

end HigherToposTheory.MarkedCartesianExcellentModel
