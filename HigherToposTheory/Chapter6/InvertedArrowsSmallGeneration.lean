module

public import HigherToposTheory.Chapter6.AccessibleDiagramCategories
public import HigherToposTheory.Chapter6.CompactlyFactorizableClasses
public import HigherToposTheory.Chapter6.EquivalenceTestFactorizations
public import HigherToposTheory.Chapter6.GeometricMorphismComposition

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import all HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import all HigherToposTheory.Chapter5.FunctorFactorizationSystem
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.SaturatedFactorizationSystems
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter6.EquivalenceTestFactorizations
import all HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import all HigherToposTheory.Chapter6.NTopoi

/-!
# Small generation of the class of arrows inverted by a continuous functor

Let `C` be a presentable quasicategory, let `E` be an accessible one and let `G : C ⟶ E` be a
functor which commutes with small `ρ`-filtered colimits for some regular cardinal `ρ`. We show that
the class of arrows of `C` which `G` takes to equivalences is of small generation as soon as it is
strongly saturated. The functor `G` need not preserve other colimits.

More generally, let `E j` be a small family of accessible quasicategories with functors
`M j : Fun(Δ¹, C) ⟶ Fun(Δ¹, E j)` whose sources and targets commute with small `ρ`-filtered
colimits. The same holds for the class of the arrows `m` such that all `M j m` are equivalences. The
functors `M j` need not come from functors `C ⟶ E j`.

## Outline

For arbitrarily large `κ`, the quasicategory `E j` is equivalent to `Ind_κ` of a small quasicategory
`S`. So an arrow of `E j` is an equivalence exactly when its images under a small family of
`κ`-continuous functors `H s : E j ⟶ spaces` are equivalences, one for each object `s` of `S`.
Together with `M j` each `H s` defines a transformation of space-valued functors on the
quasicategory of arrows of `C`, whose value at an arrow `m` is the map of spaces `H s (M j m)`. A
map from a `κ`-compact arrow to an arrow in the class then factors through a `τ`-compact arrow in
the class, for a suitable `τ` (`exists_compact_factorization_of_equivalenceTests`). The `τ`-compact
arrows form a small set up to equivalence, and
`isSmallGeneratedStronglySaturated_of_compact_factorizations` applies.

## Main results

* `isSmallGeneratedStronglySaturated_of_mem_iff_forall_isEquivalenceEdge`: a small family of
  functors on arrows.
* `isSmallGeneratedStronglySaturated_of_mem_iff_isEquivalenceEdge_comp`: the arrows inverted by one
  functor `G : C ⟶ E`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

namespace FunctorEquivalenceTest

/-- Fully faithful functors detect equivalences. -/
private theorem isEquivalenceEdge_comp_iff {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    {F : X ⟶ Y} (hF : SimplicialMap.IsFullyFaithful F) (f : (Δ[1] : SSet.{v}) ⟶ X) :
    IsEquivalenceEdge (f ≫ F) ↔ IsEquivalenceEdge f := by
  obtain ⟨φ⟩ := SimplicialMap.IsFullyFaithful.ordinary hF
  have h : IsEquivalenceEdge (f ≫ F) ↔ IsIso ((mapHomotopyCategory F).map
      (homMk (Edge.mk' (SSet.yonedaEquiv f)))) := by
    rw [mapHomotopyCategory_map_homMk]
    exact ⟨isIso_homMk_of_edge_eq _ _ (SSet.yonedaEquiv_comp f F),
      isIso_homMk_of_edge_eq _ _ (SSet.yonedaEquiv_comp f F).symm⟩
  rw [h]
  exact ⟨fun _ ↦ φ.isIso_of_isIso_map _, fun (_ : IsIso _) ↦ inferInstance⟩

private theorem isEquivalenceEdge_ulift {X : SSet.{u}} [X.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ X) (hf : IsEquivalenceEdge f) :
    IsEquivalenceEdge (uliftStdMapEquiv.{u, v} ⦋1⦌ X f) := by
  have : ((SSet.uliftFunctor.{v, u}).obj X).Quasicategory :=
    (quasicategory_ulift_iff X).2 inferInstance
  have h : ∃ x, AreHomotopic (SSet.const x) f :=
    ⟨_, (congrArg (AreHomotopic _) (Equiv.symm_apply_apply SSet.yonedaEquiv f)).mp
      (areHomotopic_const_of_isIso (Edge.mk' (SSet.yonedaEquiv f)) hf)⟩
  obtain ⟨x, h⟩ := h
  have h' := (areHomotopic_uliftFunctor_map.{u, v} h).comp_left (uliftStdIso.{u, v} ⦋1⦌).inv
  exact (isEquivalenceEdge_iff_of_areHomotopic h').1 (isEquivalenceEdge_const _)

/-! ### Tests defined by space-valued functors -/

section Test

variable {C : SSet.{u + 1}}

private abbrev Ar (C : SSet.{u + 1}) := (ihom (Δ[1] : SSet.{u + 1})).obj C

private abbrev Up := SSet.uliftFunctor.{u + 2, u + 1}

/-- The transformation of functors on the category of arrows of `C` which takes an arrow `f` to
the map of spaces `H(f)`. -/
private def functorTest (H : C ⟶ spaces.{u}) :
    Up.{u}.obj (Ar C) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  (𝟙 _ ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫ Functor.LaxMonoidal.μ Up.{u} _ _ ≫
    Up.{u}.map ((β_ _ _).hom ≫ (ihom.ev _).app C ≫ H) ≫ spacesValueUniverseLift.{u}

private theorem lift_functorTest (H : C ⟶ spaces.{u}) {K : SSet.{u + 1}} (a : K ⟶ Ar C)
    (b : K ⟶ Δ[1]) {b' : Up.{u}.obj K ⟶ Δ[1]}
    (hb : b' ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv = Up.{u}.map b) :
    lift (Up.{u}.map a) b' ≫ functorTest H =
      Up.{u}.map (lift b a ≫ (ihom.ev _).app C ≫ H) ≫ spacesValueUniverseLift.{u} := by
  have h : lift (Up.{u}.map a) (Up.{u}.map b) ≫ Functor.LaxMonoidal.μ Up.{u} _ _ =
      Up.{u}.map (lift a b) := Functor.Monoidal.lift_μ _ _ _
  unfold functorTest
  rw [lift_map_assoc, hb, Category.comp_id, reassoc_of% h, ← Functor.map_comp_assoc,
    lift_braiding_hom_assoc]

private theorem lift_const_functorTest (H : C ⟶ spaces.{u}) (i : Fin 2) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ functorTest H =
      Up.{u}.map (arrowEndpoint C i ≫ H) ≫ spacesValueUniverseLift.{u} := by
  have h : (𝟙 (Up.{u}.obj (Ar C))) = Up.{u}.map (𝟙 _) := (Up.{u}.map_id _).symm
  rw [h, lift_functorTest H _ (SSet.const (stdSimplex.obj₀Equiv.symm i))]
  · refine congrArg (fun q ↦ Up.{u}.map q ≫ spacesValueUniverseLift.{u}) ?_
    rw [← Category.assoc, arrowEndpoint_eq_evalAtVertex]
    refine congrArg (· ≫ H) ?_
    have h' := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm i) (𝟙 (Ar C))
    rw [Category.id_comp, uncurry_id_eq_ev] at h'
    exact h'.symm
  · exact SSet.const_comp _ _

private theorem ι_functorTest (H : C ⟶ spaces.{u}) :
    (ι₀ ≫ functorTest H = Up.{u}.map (arrowEndpoint C 0 ≫ H) ≫ spacesValueUniverseLift.{u}) ∧
      ι₁ ≫ functorTest H = Up.{u}.map (arrowEndpoint C 1 ≫ H) ≫ spacesValueUniverseLift.{u} :=
  ⟨lift_const_functorTest H 0, lift_const_functorTest H 1⟩

private theorem equivalenceTestEdge_functorTest (H : C ⟶ spaces.{u}) (x : (Ar C) _⦋0⦌) :
    equivalenceTestEdge (functorTest H) x = (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
      Up.{u}.map (edgeOfArrowVertex x ≫ H) ≫ spacesValueUniverseLift.{u} := by
  apply (cancel_epi (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom).1
  rw [Iso.hom_inv_id_assoc]
  change _ ≫ lift (SSet.const _) (𝟙 _) ≫ _ = _
  rw [comp_lift_assoc, Category.comp_id]
  have h : (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom ≫
      (SSet.const (ULift.up x) : _ ⟶ Up.{u}.obj (Ar C)) =
      Up.{u}.map (SSet.const x) := rfl
  rw [h, lift_functorTest H (SSet.const x) (𝟙 _)
    ((Iso.hom_inv_id _).trans (Up.{u}.map_id _).symm)]
  refine congrArg (fun q ↦ Up.{u}.map q ≫ spacesValueUniverseLift.{u}) ?_
  rw [← Category.assoc]
  refine congrArg (· ≫ H) ?_
  have hx : (SSet.const x : (Δ[1] : SSet.{u + 1}) ⟶ Ar C) =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm x := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [hx]
  unfold edgeOfArrowVertex
  rw [uncurry_eq, lift_whiskerLeft_assoc]

private theorem isEquivalenceEdge_functorTest_iff [C.Quasicategory] (H : C ⟶ spaces.{u})
    (x : (Ar C) _⦋0⦌) : IsEquivalenceEdge (equivalenceTestEdge (functorTest H) x) ↔
      IsEquivalenceEdge (edgeOfArrowVertex x ≫ H) := by
  rw [equivalenceTestEdge_functorTest]
  have hq : (Up.{u}.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hq' : (Up.{u}.obj (Δ[1] : SSet.{u + 1})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  rw [← Category.assoc]
  refine (isEquivalenceEdge_comp_iff spacesValueUniverseLift_isFullyFaithful _).trans ?_
  exact ⟨isEquivalenceEdge_of_ulift.{u + 1, u + 2} _, isEquivalenceEdge_ulift _⟩

private theorem functorTest_app (H : C ⟶ spaces.{u}) (x : (Ar C) _⦋0⦌)
    (i : (Δ[1] : SSet.{u + 2}) _⦋0⦌) : ∃ j : Fin 2,
      (functorTest H).app (op ⦋0⦌) (ULift.up x, i) =
        spacesValueUniverseLift.{u}.app (op ⦋0⦌)
          (ULift.up ((arrowEndpoint C j ≫ H).app (op ⦋0⦌) x)) := by
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  refine ⟨j, ?_⟩
  have h := congrArg (fun q ↦ q.app (op ⦋0⦌) (ULift.up x)) (lift_const_functorTest H j)
  refine Eq.trans ?_ h
  refine congrArg ((functorTest H).app (op ⦋0⦌)) (Prod.ext rfl ?_)
  exact (const_app_zero (X := Up.{u}.obj (Ar C)) _ _).symm

/-- The test of a functor `H` on `E`, transported along a functor `M` from the arrows of `C` to the
arrows of `E`. -/
private def transportedTest {E : SSet.{u + 1}} (M : Ar C ⟶ Ar E) (H : E ⟶ spaces.{u}) :
    Up.{u}.obj (Ar C) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  Up.{u}.map M ▷ _ ≫ functorTest H

private theorem ι_transportedTest {E : SSet.{u + 1}} (M : Ar C ⟶ Ar E) (H : E ⟶ spaces.{u}) :
    (ι₀ ≫ transportedTest M H =
      Up.{u}.map (M ≫ arrowEndpoint E 0 ≫ H) ≫ spacesValueUniverseLift.{u}) ∧
        ι₁ ≫ transportedTest M H =
          Up.{u}.map (M ≫ arrowEndpoint E 1 ≫ H) ≫ spacesValueUniverseLift.{u} := by
  obtain ⟨h₀, h₁⟩ := ι_functorTest H
  constructor
  · rw [Functor.map_comp, Category.assoc, ← h₀]
    rfl
  · rw [Functor.map_comp, Category.assoc, ← h₁]
    rfl

private theorem isEquivalenceEdge_transportedTest_iff {E : SSet.{u + 1}} [E.Quasicategory]
    (M : Ar C ⟶ Ar E) (H : E ⟶ spaces.{u}) (x : (Ar C) _⦋0⦌) :
    IsEquivalenceEdge (equivalenceTestEdge (transportedTest M H) x) ↔
      IsEquivalenceEdge (edgeOfArrowVertex (M.app (op ⦋0⦌) x) ≫ H) := by
  have h : equivalenceTestEdge (transportedTest M H) x =
      equivalenceTestEdge (functorTest H) (M.app (op ⦋0⦌) x) := by
    change lift (SSet.const _) (𝟙 _) ≫ _ ▷ _ ≫ functorTest H = lift (SSet.const _) (𝟙 _) ≫ _
    rw [lift_whiskerRight_assoc]
    exact congrArg (fun q ↦ lift q (𝟙 _) ≫ functorTest H) (SSet.const_comp _ _)
  rw [h]
  exact isEquivalenceEdge_functorTest_iff H (M.app (op ⦋0⦌) x)

private theorem isContinuousTest_transportedTest {E : SSet.{u + 1}} {κ : Cardinal.{u}}
    {M : Ar C ⟶ Ar E} {H : E ⟶ spaces.{u}}
    (hH : ∀ (i : Fin 2) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ c : simplicialRightCone K ⟶ Ar C, IsColimitDiagram c →
        IsColimitDiagram (c ≫ M ≫ arrowEndpoint E i ≫ H)) :
    IsContinuousTest κ (transportedTest M H) := by
  intro K _ hK c hc
  have key (i : Fin 2) : IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} c ≫
      Up.{u}.map (M ≫ arrowEndpoint E i ≫ H) ≫ spacesValueUniverseLift.{u}) := by
    have : FunctorToTypes.Small.{u} (Up.{u}.obj K) := fun d ↦
      small_of_injective (f := ULift.down) ULift.down_injective
    have h₂ := preservesSmallColimits_spacesValueUniverseLift _
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} _).2 (hH i hK _ hc))
    refine Eq.mp (congrArg (IsColimitDiagram (K := Up.{u}.obj K)) ?_) h₂
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) ?_
    exact (congrArg (· ≫ spacesValueUniverseLift.{u}) (Up.{u}.map_comp c _)).trans
      (Category.assoc _ _ _)
  rw [(ι_transportedTest M H).1, (ι_transportedTest M H).2]
  exact ⟨key 0, key 1⟩

private theorem transportedTest_app {E : SSet.{u + 1}} (M : Ar C ⟶ Ar E) (H : E ⟶ spaces.{u})
    (x : (Ar C) _⦋0⦌) (i : (Δ[1] : SSet.{u + 2}) _⦋0⦌) : ∃ j : Fin 2,
      (transportedTest M H).app (op ⦋0⦌) (ULift.up x, i) =
        spacesValueUniverseLift.{u}.app (op ⦋0⦌)
          (ULift.up ((M ≫ arrowEndpoint E j ≫ H).app (op ⦋0⦌) x)) :=
  functorTest_app H (M.app (op ⦋0⦌) x) i

end Test

/-! ### Sizes -/

/-- A small family of spaces of the small universe has values of bounded size in the large
universe. -/
private theorem exists_isEssentiallyCardinalSmallSpace_lift {P : Type u}
    (x : P → spaces.{u} _⦋0⦌) : ∃ μ : Cardinal.{u}, ∀ τ : Cardinal.{u}, μ < τ → ∀ p,
      IsEssentiallyCardinalSmallSpace τ
        (spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (x p))) := by
  refine ⟨Cardinal.sum fun p ↦ Cardinal.mk (spaces.vertexEquiv (x p)).obj.N, fun τ hτ p ↦ ?_⟩
  rw [show spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (x p)) = _ from
    spacesValueUniverseLift_vertex (ULift.up (x p)),
    isEssentiallyCardinalSmallSpace_iff_exists_kanModel]
  let X := spaces.vertexEquiv (x p)
  refine ⟨(rawKanLift.obj X).obj, (rawKanLift.obj X).property, ?_, ?_⟩
  · have h : HasCardinalLT X.obj.N τ := (hasCardinalLT_iff_cardinal_mk_lt _ _).2
      ((Cardinal.le_sum _ p).trans_lt hτ)
    let g : ((SSet.uliftFunctor.{u + 1, u}).obj X.obj).N → X.obj.N := fun s ↦
      SSet.N.mk s.simplex.down
        ((LeanFormalizations.Quasicategories.nonDegenerate_ulift_iff X.obj s.simplex.down).1
          s.nonDegenerate)
    let g' : X.obj.N → ((SSet.uliftFunctor.{u + 1, u}).obj X.obj).N := fun s ↦
      SSet.N.mk (ULift.up s.simplex)
        ((LeanFormalizations.Quasicategories.nonDegenerate_ulift_iff X.obj s.simplex).2
          s.nonDegenerate)
    refine h.of_injective g (Function.LeftInverse.injective (g := g') fun s ↦ ?_)
    obtain ⟨n, s, rfl⟩ := s.mk_surjective
    rfl
  · rw [spaces.vertexEquiv_ofKan]
    let e : (rawKanLift.obj X).obj ≅ (liftKanObj X).obj :=
      (ObjectProperty.ι SSet.KanComplex.{u + 1}).mapIso (liftKanObjIso X)
    exact ⟨e.hom, hasSimplicialHomotopyInverse_of_isIso _⟩

private theorem isEssentiallyCardinalSmallSpace_lift_congr {τ : Cardinal.{u}}
    {x y : spaces.{u} _⦋0⦌} (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hx : IsEssentiallyCardinalSmallSpace τ
      (spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up x))) :
    IsEssentiallyCardinalSmallSpace τ
      (spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up y)) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have : (L.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have h₁ : AreHomotopic (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) (SSet.const y) := by
    have h := (areHomotopic_const_of_isIso f
      (show IsIso (homMk f) from hf ▸ Iso.isIso_hom i)).comp_left (stdSimplex.δ (0 : Fin 2))
    rwa [SSet.comp_const, stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq,
      SSet.yonedaEquiv_symm_zero] at h
  obtain ⟨j⟩ := (areHomotopic_uliftFunctor_map.{u + 1, u + 2} h₁).nonempty_iso_app
    (ULift.up (stdSimplex.obj₀Equiv.symm 0))
  have hc (z : spaces.{u} _⦋0⦌) : (L.map (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ _)).app (op ⦋0⦌)
      (ULift.up (stdSimplex.obj₀Equiv.symm 0)) = ULift.up z :=
    congrArg ULift.up (const_app_zero _ _)
  rw [hc, hc] at j
  exact hx.of_iso ((mapHomotopyCategory spacesValueUniverseLift.{u}).mapIso j.symm)

private theorem exists_compact_representatives {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsAccessibleQuasicategory.{u, u + 1} C) (κ : Cardinal.{u}) :
    ∃ (P : Type u) (r : P → C _⦋0⦌), (∀ p, IsKappaCompactObject.{u + 1, u, u} κ (r p)) ∧
      ∀ x, IsKappaCompactObject.{u + 1, u, u} κ x →
        ∃ p, Nonempty (HomotopyCategory.mk (r p) ≅ HomotopyCategory.mk x) := by
  obtain ⟨D, _, f, hf⟩ := hC.exists_smallModel_kappaCompactObjects κ
  have : (kappaCompactObjects.{u + 1, u, u} C κ).toSSet.Quasicategory :=
    fullSubcategory_quasicategory _
  have hEss := ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hf)).2
  refine ⟨D _⦋0⦌, fun d ↦ (f.app (op ⦋0⦌) (ULift.up d)).1,
    fun d ↦ (mem_kappaCompactObjects_obj_zero _).1 (f.app (op ⦋0⦌) (ULift.up d)).2, fun x hx ↦ ?_⟩
  obtain ⟨z, ⟨i⟩⟩ := hEss.mem_essImage
    (HomotopyCategory.mk ⟨x, (mem_kappaCompactObjects_obj_zero x).2 hx⟩)
  obtain ⟨d, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
  exact ⟨d.down, ⟨(mapHomotopyCategory (kappaCompactObjects.{u + 1, u, u} C κ).ι).mapIso i⟩⟩

/-! ### Space-valued functors which detect equivalences -/

/-- A `κ`-accessible quasicategory has a small family of `κ`-continuous space-valued functors which
detect equivalences. -/
private theorem exists_detecting_functors {E : SSet.{u + 1}} [E.Quasicategory] {κ : Cardinal.{u}}
    (hE : IsKappaAccessibleQuasicategory.{u + 1, u, u} E κ) :
    ∃ (Γ : Type u) (H : Γ → (E ⟶ spaces.{u})),
      (∀ γ, ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
        ∀ c : simplicialRightCone K ⟶ E, IsColimitDiagram c → IsColimitDiagram (c ≫ H γ)) ∧
      ∀ m : (Δ[1] : SSet.{u + 1}) ⟶ E,
        IsEquivalenceEdge m ↔ ∀ γ, IsEquivalenceEdge (m ≫ H γ) := by
  obtain ⟨S, _, F, hF⟩ := hE.exists_categoricalEquivalence_indObjects
  obtain ⟨G, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse F).1 hF
  have hG : categoricalEquivalences G :=
    (categoricalEquivalences_iff_exists_inverse G).2 ⟨F, h₂, h₁⟩
  refine ⟨S.op _⦋0⦌, fun s ↦ G ≫ (indObjects S κ).ι ≫ evalAtVertex (ULift.up s) spaces.{u},
    fun s K _ hK c hc ↦ ?_, fun m ↦ ?_⟩
  · have h := (isColimitDiagram_functorSpaces_iff _).1 (isColimitDiagram_indObjects_inclusion hK _
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences hG c).2 hc)) (ULift.up s)
    exact h
  · have : (printedPresheaves S).Quasicategory := functorSimplicialSet_quasicategory _ spaces
    have hι := isFullyFaithful_fullSubcategory_ι (C := printedPresheaves S)
    refine (isEquivalenceEdge_comp_iff (F := G) (isFullyFaithful_of_categoricalEquivalences hG)
      m).symm.trans ((isEquivalenceEdge_comp_iff (F := (indObjects S κ).ι) (hι _)
        (m ≫ G)).symm.trans ((isEquivalenceEdge_iff_evalVertex _).trans ?_))
    exact ⟨fun h s ↦ h (ULift.up s), fun h s ↦ h s.down⟩

end FunctorEquivalenceTest

open FunctorEquivalenceTest

/-- **Arrows inverted by a small family of continuous functors on arrows.** Let `C` be presentable,
let `E j` be a small family of accessible quasicategories and let `M j` be functors from the arrows
of `C` to the arrows of `E j`. Suppose that for one regular cardinal `ρ` the source and the target
of `M j` commute with small `ρ`-filtered colimits. If the class `W` of the arrows `m` of `C` such
that every `M j m` is an equivalence is strongly saturated, then it is of small generation. -/
theorem isSmallGeneratedStronglySaturated_of_mem_iff_forall_isEquivalenceEdge
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, u + 1} C)
    {J : Type u} {E : J → SSet.{u + 1}} [∀ j, (E j).Quasicategory]
    (hE : ∀ j, IsAccessibleQuasicategory.{u, u + 1} (E j))
    {M : ∀ j, (ihom (Δ[1] : SSet.{u + 1})).obj C ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (E j)}
    {ρ : Cardinal.{u}} (hρ : ρ.IsRegular)
    (hM : ∀ (j : J) (i : Fin 2) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K],
      IsKappaFiltered K ρ →
        ∀ c : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C, IsColimitDiagram c →
          IsColimitDiagram (c ≫ M j ≫ arrowEndpoint (E j) i))
    {W : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)}
    (hWM : ∀ m, m ∈ W ↔
      ∀ j, IsEquivalenceEdge (edgeOfArrowVertex ((M j).app (op ⦋0⦌) (arrowVertex m))))
    (hW : LocalEquivalences.IsStronglySaturated.{u + 1, u} W) :
    IsSmallGeneratedStronglySaturated.{u + 1, u} W := by
  refine isSmallGeneratedStronglySaturated_of_compact_factorizations hC hW fun κ hκ ↦ ?_
  have hAr : IsAccessibleQuasicategory.{u, u + 1} ((ihom (Δ[1] : SSet.{u + 1})).obj C) :=
    hC.1.finitePosetDiagrams _ (stdSimplexIsoULiftNerve 1)
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj C).Quasicategory := quasicategory_ihom _ C
  obtain ⟨κ₁, hκ₁, hκκ₁, hρκ₁, hArκ, hEκ⟩ : ∃ κ₁ : Cardinal.{u}, κ₁.IsRegular ∧ κ ≤ κ₁ ∧ ρ ≤ κ₁ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} ((ihom (Δ[1] : SSet.{u + 1})).obj C) κ₁ ∧
      ∀ j, IsKappaAccessibleQuasicategory.{u + 1, u, u} (E j) κ₁ := by
    obtain ⟨-, κC, hκC⟩ := hAr
    choose _ κE hκE using hE
    let μ : Cardinal.{u} := max Cardinal.aleph0 (max (max κ ρ) (max κC (Cardinal.sum κE)))
    have hμ : Cardinal.aleph0 ≤ μ := le_max_left _ _
    have hle : μ ≤ Order.succ ((2 : Cardinal.{u}) ^ μ) :=
      (Cardinal.cantor μ).le.trans (Order.le_succ _)
    have hreg : (Order.succ ((2 : Cardinal.{u}) ^ μ)).IsRegular :=
      Cardinal.isRegular_succ (hμ.trans (Cardinal.cantor μ).le)
    have hB : max (max κ ρ) (max κC (Cardinal.sum κE)) ≤ μ := le_max_right _ _
    exact ⟨_, hreg, ((le_max_left _ _).trans ((le_max_left _ _).trans hB)).trans hle,
      ((le_max_right _ _).trans ((le_max_left _ _).trans hB)).trans hle,
      hκC.of_hasSharpCardinalBound hreg (hasSharpCardinalBound_succ_two_pow
        ((le_max_left _ _).trans ((le_max_right _ _).trans hB)) hμ),
      fun j ↦ (hκE j).of_hasSharpCardinalBound hreg (hasSharpCardinalBound_succ_two_pow
        ((Cardinal.le_sum κE j).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hB)))
        hμ)⟩
  choose Γ H hH hdet using fun j ↦ exists_detecting_functors (hEκ j)
  let T (γ : Σ j, Γ j) := transportedTest (M γ.1) (H γ.1 γ.2)
  obtain ⟨P, r, hr, hP⟩ := exists_compact_representatives hAr κ₁
  obtain ⟨μ₀, hμ₀⟩ := exists_isEssentiallyCardinalSmallSpace_lift
    fun q : (Σ j, Γ j) × P × Fin 2 ↦
      (M q.1.1 ≫ arrowEndpoint (E q.1.1) q.2.2 ≫ H q.1.1 q.1.2).app (op ⦋0⦌) (r q.2.1)
  obtain ⟨τ, hτ, hτ₀, hκτ, hSharp, hΓτ, hμτ⟩ : ∃ τ : Cardinal.{u}, τ.IsRegular ∧
      Cardinal.aleph0 < τ ∧ κ₁ < τ ∧ HasSharpCardinalBound κ₁ τ ∧
        Cardinal.mk (Σ j, Γ j) < τ ∧ μ₀ < τ := by
    let μ : Cardinal.{u} := max Cardinal.aleph0 (max κ₁ (max (Cardinal.mk (Σ j, Γ j)) μ₀))
    have hμ : Cardinal.aleph0 ≤ μ := le_max_left _ _
    have hlt : μ < Order.succ ((2 : Cardinal.{u}) ^ μ) :=
      (Cardinal.cantor μ).trans (Order.lt_succ _)
    have hB : max κ₁ (max (Cardinal.mk (Σ j, Γ j)) μ₀) ≤ μ := le_max_right _ _
    exact ⟨_, Cardinal.isRegular_succ (hμ.trans (Cardinal.cantor μ).le), hμ.trans_lt hlt,
      ((le_max_left _ _).trans hB).trans_lt hlt,
      hasSharpCardinalBound_succ_two_pow ((le_max_left _ _).trans hB) hμ,
      ((le_max_left _ _).trans ((le_max_right _ _).trans hB)).trans_lt hlt,
      ((le_max_right _ _).trans ((le_max_right _ _).trans hB)).trans_lt hlt⟩
  obtain ⟨Q, r', hr', hQ⟩ := exists_compact_representatives hAr τ
  have : Fact κ₁.IsRegular := ⟨hκ₁⟩
  have : Fact τ.IsRegular := ⟨hτ⟩
  -- An arrow lies in `W` if and only if the tests given by the functors `H j γ` hold.
  have htest (x : ((ihom (Δ[1] : SSet.{u + 1})).obj C) _⦋0⦌) :
      edgeOfArrowVertex x ∈ W ↔ ∀ γ, IsEquivalenceEdge (equivalenceTestEdge (T γ) x) := by
    rw [hWM, arrowVertex_edgeOfArrowVertex, Sigma.forall]
    refine forall_congr' fun j ↦ (hdet j _).trans (forall_congr' fun γ ↦ ?_)
    exact (isEquivalenceEdge_transportedTest_iff (M j) (H j γ) x).symm
  refine ⟨Set.range (fun q : {q // edgeOfArrowVertex (r' q) ∈ W} ↦
    edgeOfArrowVertex (r' q)), small_range _, by rintro _ ⟨q, rfl⟩; exact q.2, fun a n ha hn g ↦ ?_⟩
  obtain ⟨s, hs, hsW, h, k, hhk⟩ := exists_compact_factorization_of_equivalenceTests hArκ hκτ hSharp
    hτ₀ ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 hΓτ) T
    (fun γ ↦ isContinuousTest_transportedTest fun i {K} _ hK c hc ↦ by
      have h := hH γ.1 γ.2 hK _ (hM γ.1 i (hK.of_le hρ hρκ₁) c hc)
      exact h)
    (fun γ x hx i ↦ by
      obtain ⟨j, hj⟩ := transportedTest_app (M γ.1) (H γ.1 γ.2) x i
      rw [hj]
      obtain ⟨p, ⟨e⟩⟩ := hP x hx
      exact isEssentiallyCardinalSmallSpace_lift_congr
        ((mapHomotopyCategory (M γ.1 ≫ arrowEndpoint (E γ.1) j ≫ H γ.1 γ.2)).mapIso e)
        (hμ₀ τ hμτ (γ, p, j)))
    (ha.of_le hκ₁ hκκ₁) ((htest n).1 hn) g
  obtain ⟨q, ⟨e⟩⟩ := hQ s hs
  have hq : edgeOfArrowVertex (r' q) ∈ W :=
    (htest _).2 fun γ ↦ (isEquivalenceEdge_equivalenceTestEdge_congr ⟨e⟩).2 (hsW γ)
  exact ⟨r' q, ⟨⟨q, hq⟩, rfl⟩, h ≫ e.inv, e.hom ≫ k, by simp [hhk]⟩

/-- **Arrows inverted by a continuous functor.** Let `C` be presentable, let `E` be accessible and
let `G : C ⟶ E` commute with small `ρ`-filtered colimits for some `ρ`. If the class `W` of arrows of
`C` which `G` takes to equivalences is strongly saturated, then it is of small generation. -/
theorem isSmallGeneratedStronglySaturated_of_mem_iff_isEquivalenceEdge_comp {C E : SSet.{u + 1}}
    [C.Quasicategory] [E.Quasicategory] (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hE : IsAccessibleQuasicategory.{u, u + 1} E) {G : C ⟶ E}
    (hG : ∃ ρ : Cardinal.{u}, IsKappaContinuousOfSize G ρ)
    {W : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)} (hWG : ∀ m, m ∈ W ↔ IsEquivalenceEdge (m ≫ G))
    (hW : LocalEquivalences.IsStronglySaturated.{u + 1, u} W) :
    IsSmallGeneratedStronglySaturated.{u + 1, u} W := by
  obtain ⟨ρ, hG⟩ := hG
  refine isSmallGeneratedStronglySaturated_of_mem_iff_forall_isEquivalenceEdge hC
    (J := PUnit) (E := fun _ ↦ E) (fun _ ↦ hE) (M := fun _ ↦ (ihom (Δ[1] : SSet.{u + 1})).map G)
    hG.isRegular (fun _ i {K} _ hK c hc ↦ ?_) (fun m ↦ ?_) hW
  · have h₁ : IsColimitDiagram (c ≫ arrowEndpoint C i) :=
      (isColimitDiagram_functorSimplicialSet_iff c fun s ↦
        hC.2 (K := K) ((simplicialRightConeDiagram.app K ≫ c) ≫ evalAtVertex s C)).1 hc
          (stdSimplex.obj₀Equiv.symm i)
    have h₂ := hG.preserves_colimit hK _ h₁
    exact h₂
  · rw [forall_const, hWG]
    have h : ((ihom (Δ[1] : SSet.{u + 1})).map G).app (op ⦋0⦌) (arrowVertex m) =
        arrowVertex (m ≫ G) := arrowVertex_map G m
    rw [h, edgeOfArrowVertex_arrowVertex]

end

end HigherToposTheory
