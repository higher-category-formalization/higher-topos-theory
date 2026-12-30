module

public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
public import HigherToposTheory.Chapter1.ProperModelCategories
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Detecting simplicial Quillen adjunctions

[HTT Corollary A.3.7.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=926)
(April 2017, printed p. 908).
-/

public section

open CategoryTheory CategoryTheory.Functor HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open MonoidalCategory
open scoped Simplicial
open LeanFormalizations.Quasicategories (endpointPair endpointInclusion)

universe s u v u' v'

namespace HigherToposTheory

noncomputable section

namespace SimplicialTensorCotensor

variable {C : Type u} [Category.{v} C]
  [EnrichedOrdinaryCategory SSet.{s} C] (T : SimplicialTensorCotensor (C := C))

private theorem tensorPoint_naturality {X Y : C} (i : X ⟶ Y) :
    (T.tensorPointIso X).hom ≫ i = (T.tensor.map i).app Δ[0] ≫ (T.tensorPointIso Y).hom := by
  apply (cancel_mono (T.tensorPointIso Y).inv).1
  rw [Category.assoc, ← T.tensorPointIso_inv_naturality, Iso.hom_inv_id_assoc,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

private def vertex (X Y : C) : (X ⟶ Y) ≃ ((Δ[0] : SSet.{s}) ⟶ (X ⟶[SSet.{s}] Y)) :=
  let e := T.tensorPointIso X
  let hom : (((T.tensor.obj X).obj Δ[0]) ⟶ Y) ≃
      ((Δ[0] : SSet.{s}) ⟶ (X ⟶[SSet.{s}] Y)) := T.tensorHom.homEquiv
  { toFun := fun f ↦ hom (e.hom ≫ f)
    invFun := fun a ↦ e.inv ≫ hom.symm a
    left_inv := by
      intro f
      change e.inv ≫ hom.symm (hom (e.hom ≫ f)) = f
      rw [Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]
    right_inv := by
      intro a
      change hom (e.hom ≫ e.inv ≫ hom.symm a) = a
      rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply] }

private theorem vertex_apply {X Y : C} (f : X ⟶ Y) :
    T.vertex X Y f = T.tensorHom.homEquiv ((T.tensorPointIso X).hom ≫ f) := rfl

private theorem vertex_precomp {X Y Z : C} (i : X ⟶ Y) (f : Y ⟶ Z) :
    T.vertex X Z (i ≫ f) = T.vertex Y Z f ≫ eHomWhiskerRight SSet.{s} i Z := by
  simp only [T.vertex_apply]
  rw [← Category.assoc, T.tensorPoint_naturality, Category.assoc, T.tensorHom.homEquiv_naturality_one]
  rfl

private def endpointPoint (b : Bool) : (Δ[0] : SSet.{s}) ⟶ endpointPair.{s} :=
  SSet.const (ULift.up b)

private def endpointMap {X : SSet.{s}} (f : Bool → ((Δ[0] : SSet.{s}) ⟶ X)) :
    endpointPair.{s} ⟶ X where
  app d := ↾fun b ↦ (SSet.const (SSet.yonedaEquiv (f b.down)) :
    endpointPair.{s} ⟶ X).app d b
  naturality {d e} g := by
    apply ConcreteCategory.hom_ext
    intro b
    exact ConcreteCategory.congr_hom
      ((SSet.const (X := endpointPair.{s}) (SSet.yonedaEquiv (f b.down))).naturality g) b

@[reassoc]
private theorem endpointPoint_endpointMap {X : SSet.{s}}
    (f : Bool → ((Δ[0] : SSet.{s}) ⟶ X)) (b : Bool) :
    endpointPoint b ≫ endpointMap f = f b := by
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (SSet.const (SSet.yonedaEquiv (f b))) = SSet.yonedaEquiv (f b)
  exact SSet.yonedaEquiv_const _

private theorem endpointPair_hom_ext {X : SSet.{s}} {f g : endpointPair.{s} ⟶ X}
    (h : ∀ b : Bool, endpointPoint b ≫ f = endpointPoint b ≫ g) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro b
  let x : (Δ[0] : SSet.{s}).obj d :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h b.down) d) x

variable [ModelCategory C]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

private theorem localized_eq_of_edge (h : T.IsModelCompatible) {X Z : C}
    (f g : X ⟶ Z) (a : (Δ[1] : SSet.{s}) ⟶ (X ⟶[SSet.{s}] Z))
    (ha : ∀ b : Bool, endpointPoint b ≫ endpointInclusion ≫ a =
      T.vertex X Z (if b then g else f)) : (Q[C]).map f = (Q[C]).map g := by
  let X' := CofibrantObject.HoCat.resolutionObj X
  let p : X' ⟶ X := CofibrantObject.HoCat.pResolutionObj X
  let P := T.tensorPointIso X'
  let c := T.simplexProjection X' 1
  let ell (b : Bool) := (T.tensor.obj X').map (endpointPoint b ≫ endpointInclusion)
  let H : (T.tensor.obj X').obj Δ[1] ⟶ Z :=
    T.tensorHom.homEquiv.symm (a ≫ eHomWhiskerRight SSet.{s} p Z)
  have hH (b : Bool) : ell b ≫ H = P.hom ≫ p ≫ if b then g else f := by
    apply T.tensorHom.homEquiv.injective
    have hv : T.vertex X' Z (p ≫ if b then g else f) =
        T.tensorHom.homEquiv (P.hom ≫ p ≫ if b then g else f) := by
      exact T.vertex_apply _
    rw [← hv]
    rw [T.tensorHom.homEquiv_naturality_two, Equiv.apply_symm_apply, T.vertex_precomp]
    change (endpointPoint b ≫ endpointInclusion) ≫ a ≫ eHomWhiskerRight SSet.{s} p Z =
      T.vertex X Z (if b then g else f) ≫ eHomWhiskerRight SSet.{s} p Z
    simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ eHomWhiskerRight SSet.{s} p Z) (ha b)
  have hell (b : Bool) : ell b ≫ c = 𝟙 _ := by
    rw [← Functor.map_comp, show (endpointPoint b ≫ endpointInclusion) ≫
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{s}) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact (T.tensor.obj X').map_id _
  let : WeakEquivalence c := T.weakEquivalence_simplexProjection h X' 1
  let : IsIso ((Q[C]).map c) := (weakEquivalence_iff_localization_isIso c).1 inferInstance
  have he : (Q[C]).map (ell false) = (Q[C]).map (ell true) := by
    apply (cancel_mono ((Q[C]).map c)).1
    simpa only [Functor.map_comp] using (Q[C]).congr_map ((hell false).trans (hell true).symm)
  have hh : (Q[C]).map (P.hom ≫ p ≫ f) = (Q[C]).map (P.hom ≫ p ≫ g) := by
    rw [← show ell false ≫ H = P.hom ≫ p ≫ f from hH false,
      ← show ell true ≫ H = P.hom ≫ p ≫ g from hH true,
      Functor.map_comp, Functor.map_comp, he]
  let : IsIso ((Q[C]).map p) := (weakEquivalence_iff_localization_isIso p).1 inferInstance
  simpa only [Functor.map_comp, cancel_epi] using hh

/-- A trivial cofibration induces a trivial Kan fibration on the actual
precomposition map into any fibrant object. -/
theorem precomp_rlp_monomorphisms_of_trivialCofibration (h : T.IsModelCompatible)
    {X Y Z : C} (i : X ⟶ Y) (hi : trivialCofibrations C i) [IsFibrant Z] :
    (monomorphisms SSet.{s}).rlp (eHomWhiskerRight SSet.{s} i Z) := by
  intro K L j hj
  let : ((eHomFunctor SSet.{s} C).obj (op X)).IsRightAdjoint :=
    (T.tensorHom.adj X).isRightAdjoint
  let : ((eHomFunctor SSet.{s} C).obj (op Y)).IsRightAdjoint :=
    (T.tensorHom.adj Y).isRightAdjoint
  let P := PullbackObjObj.ofIsTerminal (eHomFunctor SSet.{s} C) i (terminal.from Z)
    terminalIsTerminal
  let Q := PushoutObjObj.ofHasPushout T.tensor i j
  have hQ : trivialCofibrations C Q.ι :=
    h.2 i j ((mem_trivialCofibrations_iff i).1 hi).1 hj
      (Or.inl ((mem_trivialCofibrations_iff i).1 hi).2)
  rw [← fibrations_llp] at hQ
  exact (T.tensorHom.hasLiftingProperty_iff Q P).1 (hQ _ (mem_fibrations _))

/-- Precomposition with `i` detects a weak equivalence already at two targets
`X'` and `Y'`, joined to the endpoints by weak equivalences `a` and `b` over
which `i` extends to `t`. For `a` and `b` identities, `t = i`. -/
theorem weakEquivalence_of_precomp_rlp_monomorphisms_of_replacement (h : T.IsModelCompatible)
    {X Y X' Y' : C} (i : X ⟶ Y) (a : X ⟶ X') (b : Y ⟶ Y') (t : X' ⟶ Y')
    [WeakEquivalence a] [WeakEquivalence b] (hat : a ≫ t = i ≫ b)
    (hX' : (monomorphisms SSet.{s}).rlp (eHomWhiskerRight SSet.{s} i X'))
    (hY' : (monomorphisms SSet.{s}).rlp (eHomWhiskerRight SSet.{s} i Y')) :
    WeakEquivalence i := by
  let initialPoint := initial.to (Δ[0] : SSet.{s})
  let : HasLiftingProperty initialPoint (eHomWhiskerRight SSet.{s} i X') :=
    hX' initialPoint (by infer_instance)
  let sq : CommSq (initial.to _) initialPoint (eHomWhiskerRight SSet.{s} i X')
      (T.vertex X X' a) := ⟨initialIsInitial.hom_ext _ _⟩
  let r := (T.vertex Y X').symm sq.lift
  have hir : i ≫ r = a := by
    apply (T.vertex X X').injective
    rw [T.vertex_precomp, Equiv.apply_symm_apply]
    exact sq.fac_right
  have he : i ≫ r ≫ t = i ≫ b := by rw [← Category.assoc, hir, hat]
  let f : Bool → (Y ⟶ Y') := fun k ↦ if k then b else r ≫ t
  let boundaryMap := endpointMap (T.vertex Y Y' ∘ f)
  let pathBase := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{s}) ≫ T.vertex X Y' (i ≫ b)
  let : HasLiftingProperty endpointInclusion.{s} (eHomWhiskerRight SSet.{s} i Y') :=
    hY' endpointInclusion inferInstance
  let homotopy : CommSq boundaryMap endpointInclusion
      (eHomWhiskerRight SSet.{s} i Y') pathBase := ⟨by
    apply endpointPair_hom_ext
    intro k
    rw [endpointPoint_endpointMap_assoc]
    change T.vertex Y Y' (f k) ≫ _ = _
    rw [← T.vertex_precomp]
    have hc : endpointPoint k ≫ endpointInclusion ≫
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{s}) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simp only [pathBase, ← Category.assoc, hc, Category.id_comp]
    cases k
    · exact congrArg _ he
    · rfl⟩
  have hrt : (Q[C]).map (r ≫ t) = (Q[C]).map b :=
    T.localized_eq_of_edge h _ _ homotopy.lift (fun k ↦ by
      rw [homotopy.fac_left, endpointPoint_endpointMap]
      rfl)
  apply (weakEquivalence_iff_localization_isIso i).2
  let Q := Q[C]
  let : IsIso (Q.map a) := (weakEquivalence_iff_localization_isIso a).1 inferInstance
  let : IsIso (Q.map b) := (weakEquivalence_iff_localization_isIso b).1 inferInstance
  refine ⟨⟨Q.map r ≫ inv (Q.map a), ?_, ?_⟩⟩
  · rw [← Category.assoc, ← Functor.map_comp, hir, IsIso.hom_inv_id]
  · have hab : Q.map i ≫ Q.map b = Q.map a ≫ Q.map t := by
      rw [← Q.map_comp, ← Q.map_comp, hat]
    apply (cancel_mono (Q.map b)).1
    change ((Q.map r ≫ inv (Q.map a)) ≫ Q.map i) ≫ Q.map b = 𝟙 _ ≫ Q.map b
    rw [Category.assoc, Category.assoc, hab, IsIso.inv_hom_id_assoc, ← Q.map_comp, hrt,
      Category.id_comp]

/-- Testing actual precomposition against simplicial monomorphisms at every
fibrant target detects weak equivalences. -/
theorem weakEquivalence_of_precomp_rlp_monomorphisms (h : T.IsModelCompatible)
    {X Y : C} (i : X ⟶ Y)
    (hi : ∀ Z : C, IsFibrant Z → (monomorphisms SSet.{s}).rlp
      (eHomWhiskerRight SSet.{s} i Z)) : WeakEquivalence i := by
  let a := FibrantObject.HoCat.iResolutionObj X
  let b := FibrantObject.HoCat.iResolutionObj Y
  let extend : CommSq (i ≫ b) a (terminal.from (FibrantObject.HoCat.resolutionObj Y))
      (terminal.from (FibrantObject.HoCat.resolutionObj X)) := ⟨terminalIsTerminal.hom_ext _ _⟩
  exact T.weakEquivalence_of_precomp_rlp_monomorphisms_of_replacement h i a b extend.lift
    extend.fac_left (hi _ inferInstance) (hi _ inferInstance)

end SimplicialTensorCotensor

section Adjunction

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [ModelCategory C] [ModelCategory D]
  [EnrichedOrdinaryCategory SSet.{s} C] [EnrichedOrdinaryCategory SSet.{s} D]
  {F : C ⥤ D} {G : EnrichedFunctor SSet.{s} D C}
  (adj : F ⊣ enrichedUnderlying G)

omit [ModelCategory C] [ModelCategory D] in
/-- The actual enriched adjunction map commutes with precomposition by
the original arrow and its image under the left adjoint. -/
@[reassoc]
theorem enrichedAdjunctionHom_precomp {X Y : C} (i : X ⟶ Y) (Z : D) :
    eHomWhiskerRight SSet.{s} (F.map i) Z ≫ enrichedAdjunctionHom adj X Z =
      enrichedAdjunctionHom adj Y Z ≫ eHomWhiskerRight SSet.{s} i (G.obj Z) := by
  have hG : eHomWhiskerRight SSet.{s} (F.map i) Z ≫ G.map (F.obj X) Z =
      G.map (F.obj Y) Z ≫ eHomWhiskerRight SSet.{s}
        ((enrichedUnderlying G).map (F.map i)) (G.obj Z) := by
    simp only [eHomWhiskerRight, Category.assoc, G.map_comp, tensorHom_def]
    rw [← comp_whiskerRight_assoc, ← whisker_exchange_assoc]
    simp only [leftUnitor_inv_naturality_assoc, Equiv.apply_symm_apply]
  simp only [enrichedAdjunctionHom, reassoc_of% hG, Category.assoc, ← eHomWhiskerRight_comp]
  exact congrArg (fun f ↦ G.map (F.obj Y) Z ≫ eHomWhiskerRight SSet.{s} f (G.obj Z))
    (adj.unit.naturality i).symm

private theorem map_fibrant_of_isQuillen (q : IsQuillenAdjunction adj) (Z : D)
    (hZ : IsFibrant Z) : IsFibrant (G.obj Z) := by
  let : IsFibrant Z := hZ
  let : (enrichedUnderlying G).IsRightAdjoint := adj.isRightAdjoint
  let hT := IsTerminal.isTerminalObj (enrichedUnderlying G) _ (terminalIsTerminal (C := D))
  apply (isFibrant_iff_of_isTerminal ((enrichedUnderlying G).map (terminal.from Z)) hT).2
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro X Y i hi
  exact (adj.hasLiftingProperty_iff i (terminal.from Z)).1
    (by
      have hf : fibrations D (terminal.from Z) := mem_fibrations _
      rw [← trivialCofibrations_rlp] at hf
      exact hf _ (q.map_trivialCofibration i hi))

/-- A simplicial adjunction is Quillen exactly when the left adjoint
preserves cofibrations and the right adjoint preserves fibrant objects.
The isomorphisms are the canonical enriched hom maps of the given adjunction. -/
theorem isQuillenAdjunction_iff_map_cofibrations_and_fibrant
    (TC : SimplicialTensorCotensor (C := C)) (TD : SimplicialTensorCotensor (C := D))
    (hC : TC.IsModelCompatible) (hD : TD.IsModelCompatible)
    (hAdj : ∀ (X : C) (Z : D), IsIso (enrichedAdjunctionHom adj X Z)) :
    IsQuillenAdjunction adj ↔
      (∀ ⦃X Y : C⦄ (i : X ⟶ Y), cofibrations C i → cofibrations D (F.map i)) ∧
      (∀ Z : D, IsFibrant Z → IsFibrant (G.obj Z)) := by
  constructor
  · intro q
    exact ⟨q.map_cofibration, map_fibrant_of_isQuillen adj q⟩
  · rintro ⟨hF, hG⟩
    refine ⟨hF, fun {X Y} i hi ↦ ⟨hF _ hi.1, ?_⟩⟩
    apply (weakEquivalence_iff _).1
    apply TD.weakEquivalence_of_precomp_rlp_monomorphisms hD
    intro Z hZ
    let : IsFibrant (G.obj Z) := hG Z hZ
    have h := TC.precomp_rlp_monomorphisms_of_trivialCofibration hC i hi
      (Z := G.obj Z)
    let : IsIso (enrichedAdjunctionHom adj Y Z) := hAdj Y Z
    let : IsIso (enrichedAdjunctionHom adj X Z) := hAdj X Z
    let e : Arrow.mk (eHomWhiskerRight SSet.{s} (F.map i) Z) ≅
        Arrow.mk (eHomWhiskerRight SSet.{s} i (G.obj Z)) :=
      Arrow.isoMk (asIso (enrichedAdjunctionHom adj Y Z))
        (asIso (enrichedAdjunctionHom adj X Z)) (enrichedAdjunctionHom_precomp adj i Z).symm
    exact ((monomorphisms SSet.{s}).rlp.arrow_mk_iso_iff e).2 h

/-- **HTT Corollary A.3.7.2.** The same criterion on the source's
left proper target. -/
theorem isQuillenAdjunction_iff_map_cofibrations_and_fibrant_of_isLeftProper
    (TC : SimplicialTensorCotensor (C := C)) (TD : SimplicialTensorCotensor (C := D))
    (hC : TC.IsModelCompatible) (hD : TD.IsModelCompatible) (_leftProper : IsLeftProper D)
    (hAdj : ∀ (X : C) (Z : D), IsIso (enrichedAdjunctionHom adj X Z)) :
    IsQuillenAdjunction adj ↔
      (∀ ⦃X Y : C⦄ (i : X ⟶ Y), cofibrations C i → cofibrations D (F.map i)) ∧
      (∀ Z : D, IsFibrant Z → IsFibrant (G.obj Z)) :=
  isQuillenAdjunction_iff_map_cofibrations_and_fibrant adj TC TD hC hD hAdj

end Adjunction

end
end HigherToposTheory
