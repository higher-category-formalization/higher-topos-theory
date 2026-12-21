module
public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import all Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Enriched.Basic
public import LeanFormalizations.Quasicategories.EnrichedEquivalence
import all Mathlib.CategoryTheory.Enriched.Basic

public section

open CategoryTheory MonoidalCategory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
universe u

namespace HigherToposTheory

noncomputable section

private abbrev H := SimplicialGeometricHomotopyCategory.{u}

private def ordinaryHomequiv {A B : Type u} [EnrichedCategory H.{u} A] [EnrichedCategory H.{u} B]
    {F : EnrichedFunctor H.{u} A B} {G : EnrichedFunctor H.{u} B A}
    (w : HomotopyEnrichedAdjunction F G) (a : ForgetEnrichment H.{u} A)
    (b : ForgetEnrichment H.{u} B) :
    (F.forget.obj a ⟶ b) ≃ (a ⟶ G.forget.obj b) where
  toFun v := ForgetEnrichment.homOf _ (ForgetEnrichment.homTo _ v ≫ (w.homIso a b).hom)
  invFun v := ForgetEnrichment.homOf _ (ForgetEnrichment.homTo _ v ≫ (w.homIso a b).inv)
  left_inv v := by
    change (ForgetEnrichment.homTo _ v ≫ (w.homIso a b).hom) ≫ (w.homIso a b).inv =
      ForgetEnrichment.homTo _ v
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv v := by
    change (ForgetEnrichment.homTo _ v ≫ (w.homIso a b).inv) ≫ (w.homIso a b).hom =
      ForgetEnrichment.homTo _ v
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem homTo_injective {A : Type u} [EnrichedCategory H.{u} A]
    {a b : ForgetEnrichment H.{u} A} :
    Function.Injective (ForgetEnrichment.homTo H.{u} (X := a) (Y := b)) :=
  fun _ _ h ↦ h

set_option backward.isDefEq.respectTransparency false in
private theorem precompose_point {A : Type u} [EnrichedCategory H.{u} A] {a b c : A}
    (p : 𝟙_ H ⟶ (a ⟶[H] b)) (k : 𝟙_ H ⟶ (b ⟶[H] c)) :
    k ≫ homotopyHomPrecompose p c =
      (λ_ (𝟙_ H)).inv ≫ (p ⊗ₘ k) ≫ eComp H a b c := by
  change k ≫ (λ_ (b ⟶[H] c)).inv ≫ (p ▷ _) ≫ eComp H a b c = _
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem postcompose_point {A : Type u} [EnrichedCategory H.{u} A] {a b c : A}
    (k : 𝟙_ H ⟶ (a ⟶[H] b)) (p : 𝟙_ H ⟶ (b ⟶[H] c)) :
    k ≫ homotopyHomPostcompose a p =
      (λ_ (𝟙_ H)).inv ≫ (k ⊗ₘ p) ≫ eComp H a b c := by
  change k ≫ (ρ_ (a ⟶[H] b)).inv ≫ (_ ◁ p) ≫ eComp H a b c = _
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, unitors_inv_equal]

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryHomequiv_apply {A B : Type u} [EnrichedCategory H.{u} A]
    [EnrichedCategory H.{u} B] {F : EnrichedFunctor H.{u} A B} {G : EnrichedFunctor H.{u} B A}
    (w : HomotopyEnrichedAdjunction F G) (a : ForgetEnrichment H.{u} A)
    (b : ForgetEnrichment H.{u} B) (f : F.forget.obj a ⟶ b) :
    ordinaryHomequiv w a b f = ForgetEnrichment.homOf _ (w.unit a) ≫ G.forget.map f := by
  apply homTo_injective
  rw [ordinaryHomequiv, Equiv.coe_fn_mk, ForgetEnrichment.homTo_homOf,
    ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf, HomotopyEnrichedAdjunction.homIso_hom]
  rw [← Category.assoc, Category.assoc ((λ_ (𝟙_ H)).inv)]
  exact precompose_point (w.unit (ForgetEnrichment.to H a))
    (ForgetEnrichment.homTo H f ≫ G.map (F.obj a) b)

set_option backward.isDefEq.respectTransparency false in
private def ordinaryAdjunction {A B : Type u} [EnrichedCategory H.{u} A]
    [EnrichedCategory H.{u} B] {F : EnrichedFunctor H.{u} A B} {G : EnrichedFunctor H.{u} B A}
    (w : HomotopyEnrichedAdjunction F G) :
    F.forget ⊣ G.forget :=
  Adjunction.mkOfHomEquiv
    { homEquiv := ordinaryHomequiv w
      homEquiv_naturality_left_symm := by
        intro a a' b f g
        apply (ordinaryHomequiv w a b).injective
        rw [Equiv.apply_symm_apply]
        let v := (ordinaryHomequiv w a' b).symm g
        have hv : g = ForgetEnrichment.homOf _ (w.unit a') ≫ G.forget.map v :=
          ((ordinaryHomequiv w a' b).apply_symm_apply g).symm.trans (ordinaryHomequiv_apply w a' b v)
        change f ≫ g = ordinaryHomequiv w a b (F.forget.map f ≫ v)
        rw [hv, ordinaryHomequiv_apply, Functor.map_comp, ← Category.assoc, ← Category.assoc]
        congr 1
        apply homTo_injective
        rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf,
          ForgetEnrichment.homTo_homOf]
        let k := ForgetEnrichment.homTo H f
        let a₀ := ForgetEnrichment.to H a
        let a₁ := ForgetEnrichment.to H a'
        let k' := (k ≫ F.map a₀ a₁) ≫ G.map (F.obj a₀) (F.obj a₁)
        have hn : k ≫ homotopyHomPostcompose a₀ (w.unit a₁) =
            k' ≫ homotopyHomPrecompose (w.unit a₀) (G.obj (F.obj a₁)) := by
          simpa only [k', Category.assoc] using congrArg (k ≫ ·) (w.naturality a₀ a₁)
        rw [postcompose_point, precompose_point] at hn
        rw [Category.assoc, Category.assoc]
        exact hn
      homEquiv_naturality_right := by
        intro a b b' f g
        change ordinaryHomequiv w a b' (f ≫ g) =
          ordinaryHomequiv w a b f ≫ G.forget.map g
        rw [ordinaryHomequiv_apply, ordinaryHomequiv_apply, Functor.map_comp, Category.assoc] }

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryAdjunction_unit {A B : Type u} [EnrichedCategory H.{u} A]
    [EnrichedCategory H.{u} B] {F : EnrichedFunctor H.{u} A B} {G : EnrichedFunctor H.{u} B A}
    (w : HomotopyEnrichedAdjunction F G) (a : ForgetEnrichment H.{u} A) :
    (ordinaryAdjunction w).unit.app a = ForgetEnrichment.homOf H (w.unit a) := by
  change ordinaryHomequiv w a (F.forget.obj a) (𝟙 _) = _
  rw [ordinaryHomequiv_apply]
  let η : a ⟶ G.forget.obj (F.forget.obj a) :=
    ForgetEnrichment.homOf H (w.unit (ForgetEnrichment.to H a))
  exact (congrArg (η ≫ ·) (G.forget.map_id (F.forget.obj a))).trans (Category.comp_id η)

/-- The actual underlying left functor inverts the given enriched unit
when the enriched right functor is fully faithful. -/
theorem HomotopyEnrichedAdjunction.isIso_map_unit_of_fullyFaithful {A B : Type u}
    [EnrichedCategory SimplicialGeometricHomotopyCategory.{u} A] [EnrichedCategory SimplicialGeometricHomotopyCategory.{u} B]
    {F : EnrichedFunctor SimplicialGeometricHomotopyCategory.{u} A B} {G : EnrichedFunctor SimplicialGeometricHomotopyCategory.{u} B A}
    (w : HomotopyEnrichedAdjunction F G) (hG : EnrichedEquivalence.FullyFaithful G)
    (a : ForgetEnrichment SimplicialGeometricHomotopyCategory.{u} A) :
    IsIso (F.forget.map (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory (w.unit a))) := by
  let ff := EnrichedEquivalence.forgetFullyFaithful G hG
  let : G.forget.Full := ff.full
  let : G.forget.Faithful := ff.faithful
  let adj := ordinaryAdjunction w
  let : IsIso adj.counit := Adjunction.counit_isIso_of_R_fully_faithful adj
  have hc : IsIso (F.forget.map (adj.unit.app a) ≫ adj.counit.app (F.forget.obj a)) := by
    exact (adj.left_triangle_components a).symm ▸
      (inferInstance : IsIso (𝟙 (F.forget.obj a)))
  have hu := IsIso.of_isIso_comp_right (F.forget.map (adj.unit.app a)) (adj.counit.app (F.forget.obj a))
  change IsIso (F.forget.map ((ordinaryAdjunction w).unit.app a)) at hu
  rwa [ordinaryAdjunction_unit] at hu

set_option backward.isDefEq.respectTransparency false in
private theorem homOf_transport {A : Type u} [EnrichedCategory H.{u} A]
    {x y x' y' : A} (p : 𝟙_ H ⟶ (x ⟶[H] y)) (hx : x = x') (hy : y = y') :
    ForgetEnrichment.homOf H (p ≫ eqToHom (congrArg₂ (fun a b : A ↦ a ⟶[H] b) hx hy)) =
      eqToHom (congrArg (ForgetEnrichment.of H) hx.symm) ≫ ForgetEnrichment.homOf H p ≫
        eqToHom (congrArg (ForgetEnrichment.of H) hy) := by
  subst x' y'
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem typed_hEdgePoint_eq {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X)
    {x y : X _⦋0⦌} (hx : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x)
    (hy : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y)
    (e : Edge x y) (he : e.edge = SSet.yonedaEquiv f) :
    ForgetEnrichment.homOf H (homotopyEnrichmentEdge e) =
      eqToHom (hoToForgetEnrichment_obj x).symm ≫
        (hoToForgetEnrichment X).map (SSet.HomotopyCategory.homMk e) ≫
        eqToHom (hoToForgetEnrichment_obj y) := by
  subst x y
  have he' : e = edgeOfSimplicialMap f := Edge.ext he
  subst e
  convert hoToForgetEnrichment_homMk_edge f using 1
  unfold homotopyEnrichmentEdge SimplicialMap.homotopyEnrichmentEdge
  have hc {r s : (Δ[1] : SSet.{u}) ⟶ X} (h : r = s)
      {x y : X _⦋0⦌} (hrx : r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x)
      (hry : r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y)
      (hsx : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x)
      (hsy : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y) :
      hEdgePoint r hrx hry = hEdgePoint s hsx hsy := by
    subst s
    rfl
  exact congrArg (ForgetEnrichment.homOf H)
    (hc (Equiv.symm_apply_apply SSet.yonedaEquiv f) _ _ _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem ho_image_isIso_of_enriched_image {X Y : SSet.{u}} (L : X ⟶ Y)
    {x y : X _⦋0⦌} (e : Edge x y)
    (h : IsIso ((SimplicialMap.homotopyEnrichedFunctor L).forget.map
      (ForgetEnrichment.homOf H (homotopyEnrichmentEdge e)))) :
    IsIso (SSet.HomotopyCategory.homMk (e.map L)) := by
  have he := typed_hEdgePoint_eq (SSet.yonedaEquiv.symm e.edge)
    (edgeMap_source e) (edgeMap_target e) e (Equiv.apply_symm_apply _ _).symm
  rw [he, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    isIso_comp_left_iff, isIso_comp_right_iff] at h
  let ff : (hoToForgetEnrichment Y).FullyFaithful :=
    (Cat.equivOfIso (coherentRealizationComponentsIso.app Y).symm).fullyFaithfulFunctor.comp
    (SimplicialFunctor.geometricComponentComparisonFullyFaithful (coherentRealization.obj Y))
  have hEq := CategoryTheory.Functor.congr_hom (hoToForgetEnrichment_comp_eq L)
    (SSet.HomotopyCategory.homMk e)
  simp only [CategoryTheory.Functor.comp_map, SSet.mapHomotopyCategory_map_homMk] at hEq
  have hh : IsIso ((hoToForgetEnrichment Y).map (SSet.HomotopyCategory.homMk (e.map L))) := by
    rw [hEq, isIso_comp_left_iff, isIso_comp_right_iff]
    exact h
  exact @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ ff _ _ _ hh

set_option backward.isDefEq.respectTransparency false in
/-- A fully faithful right adjoint forces the localization to invert each actual unit edge. -/
theorem AdjunctionUnitTransformation.component_map_invStruct {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (hη : η.IsUnit) (hG : SimplicialMap.IsFullyFaithful G)
    (x : X _⦋0⦌) : Nonempty ((η.component x).map L).InvStruct := by
  let a := SimplicialMap.homotopyEnrichmentVertex X x
  have hu := (η.homotopyEnrichedAdjunction hη).isIso_map_unit_of_fullyFaithful
    ((SimplicialMap.isFullyFaithful_iff_geometric G).1 hG) a
  change IsIso ((SimplicialMap.homotopyEnrichedFunctor L).forget.map
    (ForgetEnrichment.homOf H (η.enrichedComponent a))) at hu
  rw [enrichedComponent_vertex, unitAtLabel, homOf_transport _ rfl (unitTargetVertex (f := L) (g := G) x).symm,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    isIso_comp_left_iff, isIso_comp_right_iff] at hu
  exact (isIso_homMk_iff_nonempty_invStruct _).1 (ho_image_isIso_of_enriched_image L _ hu)

set_option backward.isDefEq.respectTransparency false in
private theorem enriched_terminal_preserved {A B : Type u}
    [EnrichedCategory H.{u} A] [EnrichedCategory H.{u} B]
    {F : EnrichedFunctor H.{u} A B} {G : EnrichedFunctor H.{u} B A}
    (w : HomotopyEnrichedAdjunction F G) (hG : EnrichedEquivalence.FullyFaithful G)
    (a : A) (ha : ∀ x : A, Nonempty (Limits.IsTerminal (x ⟶[H] a))) (b : B) :
    Nonempty (Limits.IsTerminal (b ⟶[H] F.obj a)) := by
  let ff := EnrichedEquivalence.forgetFullyFaithful G hG
  let adj := ordinaryAdjunction w
  let a' : ForgetEnrichment H A := ForgetEnrichment.of H a
  let z := F.forget.obj a'
  let e := adj.unit.app a'
  let t : Limits.IsTerminal a' := Limits.IsTerminal.ofUniqueHom
    (fun x ↦ ForgetEnrichment.homOf H ((ha (ForgetEnrichment.to H x)).some.from (𝟙_ H)))
    (fun x f ↦ (ha (ForgetEnrichment.to H x)).some.hom_ext _ _)
  let r := t.from (G.forget.obj z)
  have her : e ≫ r = 𝟙 a' := t.hom_ext _ _
  have cancel : Function.Injective (fun g : G.forget.obj z ⟶ G.forget.obj z ↦ e ≫ g) := by
    intro g g' hg
    have compEq (f : G.forget.obj z ⟶ G.forget.obj z) :
        (adj.homEquiv a' z) (ff.preimage f) = e ≫ f :=
      (adj.homEquiv_unit a' z (ff.preimage f)).trans (congrArg (e ≫ ·) (ff.map_preimage f))
    have h := (adj.homEquiv a' z).injective ((compEq g).trans (hg.trans (compEq g').symm))
    exact (ff.map_preimage g).symm.trans ((congrArg G.forget.map h).trans (ff.map_preimage g'))
  have hre : r ≫ e = 𝟙 (G.forget.obj z) := cancel (by
    change e ≫ r ≫ e = e ≫ 𝟙 (G.forget.obj z)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e) her).trans ((Category.id_comp e).trans (Category.comp_id e).symm)))
  let i : a' ≅ G.forget.obj z := ⟨e, r, her, hre⟩
  let compared := Iso.eHomCongr H (Iso.refl (ForgetEnrichment.of H (G.obj b))) i
  exact ⟨(ha (G.obj b)).some.ofIso (compared ≪≫ (EnrichedEquivalence.homIso G hG b (F.obj a)).symm)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The localization preserves final objects under its actual object map. -/
theorem IsLocalizationFunctor.isFinal_image {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} (hL : IsLocalizationFunctor L) (x : X _⦋0⦌) (hx : IsFinal X x) :
    IsFinal Y (L.app (op ⦋0⦌) x) := by
  obtain ⟨G, hAdj, hG⟩ := hL
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L G).1 hAdj
  let a := SimplicialMap.homotopyEnrichmentVertex X x
  have ha := (SimplicialMap.isHFinal_iff_isFinal x).2 hx
  apply (SimplicialMap.isHFinal_iff_isFinal _).1
  intro b
  have h := enriched_terminal_preserved (η.homotopyEnrichedAdjunction hη)
    ((SimplicialMap.isFullyFaithful_iff_geometric G).1 hG) a ha b
  change Nonempty (Limits.IsTerminal (b ⟶[H]
    SimplicialMap.homotopyEnrichmentVertex Y (L.app (op ⦋0⦌) x)))
  rw [← hFunctor_vertex L x]
  exact h

end

end HigherToposTheory
