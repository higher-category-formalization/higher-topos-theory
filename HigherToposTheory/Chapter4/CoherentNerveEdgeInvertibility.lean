module

public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import Mathlib.CategoryTheory.Enriched.Opposite
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter2.OrdinalStraightening
import all HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
import all HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
import all LeanFormalizations.Quasicategories.KanHomotopyInverse

/-!
# Invertibility of coherent nerve edges

The coherent realization counit sends an actual edge to its enriched forward
point on ordinary components. For opposite Kan complexes, we compare that
point through the enrichment lift and use a simplicial homotopy inverse of
the given geometric weak equivalence.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev N := simplicialNerveFunctor.{u}
private abbrev R := coherentRealization.{u}
private abbrev I := (Δ[1] : SSet.{u})
private abbrev i := coherentRealizationStdSimplexIso.{u}.app ⦋1⦌

set_option backward.isDefEq.respectTransparency false in
private theorem interval_counit_mate {C : SmallSimplicialCategory.{u}} (f : I ⟶ N.obj C) :
    i.inv ≫ R.map f ≫ coherentRealizationAdjunction.counit.app C = SSet.yonedaEquiv f := by
  have h := coherentRealizationAdjunction_generator
    (coherentRealizationAdjunction.counit.app C) f
  rw [show coherentRealizationAdjunction.homEquiv _ _
    (coherentRealizationAdjunction.counit.app C) = 𝟙 (N.obj C) from
    (coherentRealizationAdjunction.homEquiv _ _).eq_symm_apply.mp
      ((coherentRealizationAdjunction.homEquiv_counit _ _ (𝟙 (N.obj C))).trans
        (by rw [R.map_id, Category.id_comp])).symm] at h
  exact h.symm

private abbrev forwardPoint :=
  SSet.unitHomEquiv _ coherentIntervalPathIso.{u}.hom

private abbrev componentForward :=
  SimplicialComponents.homMk forwardPoint.{u}

private def stdIntervalEdge : I.{u}.Edge
    (I.δ 1 (SSet.yonedaEquiv (𝟙 I))) (I.δ 0 (SSet.yonedaEquiv (𝟙 I))) :=
  Edge.mk' (SSet.yonedaEquiv (𝟙 I))

private abbrev realizationComponents (X : SSet.{u}) :
    Cat.of (SimplicialComponents.ComponentCategory.{u} (R.obj X)) ≅
      Cat.of X.HomotopyCategory := coherentRealizationComponentsIso.app X

private abbrev componentCounit (C : SmallSimplicialCategory.{u}) :
    SimplicialComponents.ComponentCategory.{u} (R.obj (N.obj C)) ⥤
      SimplicialComponents.ComponentCategory.{u} C :=
  SimplicialComponents.componentFunctor (coherentRealizationAdjunction.counit.app C)

private theorem interval_components_comparison {C : SmallSimplicialCategory.{u}}
    (f : I ⟶ N.obj C) :
    SimplicialComponents.componentFunctor (SSet.yonedaEquiv f) =
      SimplicialComponents.componentFunctor i.inv ⋙
      (realizationComponents I).hom.toFunctor ⋙
      mapHomotopyCategory f ⋙ (realizationComponents (N.obj C)).inv.toFunctor ⋙
      componentCounit C := by
  rw [← interval_counit_mate f]
  have hc : SimplicialComponents.componentFunctor
      (i.inv ≫ R.map f ≫ coherentRealizationAdjunction.counit.app C) =
      SimplicialComponents.componentFunctor i.inv ⋙
        SimplicialComponents.componentFunctor (R.map f) ⋙ componentCounit C :=
    (SimplicialComponents.componentFunctor_comp i.inv
      (R.map f ≫ coherentRealizationAdjunction.counit.app C)).trans
      (congrArg (SimplicialComponents.componentFunctor i.inv ⋙ ·)
        (SimplicialComponents.componentFunctor_comp (R.map f)
          (coherentRealizationAdjunction.counit.app C)))
  rw [hc]
  have he : SimplicialComponents.componentFunctor (R.map f) ⋙
      (realizationComponents (N.obj C)).hom.toFunctor =
      (realizationComponents I).hom.toFunctor ⋙ mapHomotopyCategory f :=
    coherentRealizationComponentsIso_naturality f
  have hid : (realizationComponents (N.obj C)).hom.toFunctor ⋙
      (realizationComponents (N.obj C)).inv.toFunctor = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (realizationComponents (N.obj C)).hom_inv_id
  have hmid := congrArg (fun F ↦ F ⋙ (realizationComponents (N.obj C)).inv.toFunctor) he
  simp only [Functor.assoc, hid] at hmid
  have hmid' : SimplicialComponents.componentFunctor (R.map f) =
      (realizationComponents I).hom.toFunctor ⋙ mapHomotopyCategory f ⋙
        (realizationComponents (N.obj C)).inv.toFunctor :=
    (Functor.comp_id _).symm.trans hmid
  exact congrArg (fun E ↦ SimplicialComponents.componentFunctor i.inv ⋙ E ⋙ componentCounit C)
    hmid' |>.trans (by simp only [Functor.assoc])


private theorem interval_component_homMk :
    let F := SimplicialComponents.componentFunctor i.inv ⋙
      (realizationComponents I).hom.toFunctor
    ∃ (h₀ : F.obj (SimplicialComponents.of coherentIntervalSource.{u}) =
        HomotopyCategory.mk (I.δ 1 (SSet.yonedaEquiv (𝟙 I))))
      (h₁ : F.obj (SimplicialComponents.of coherentIntervalTarget.{u}) =
        HomotopyCategory.mk (I.δ 0 (SSet.yonedaEquiv (𝟙 I)))),
      F.map componentForward.{u} =
        eqToHom h₀ ≫ HomotopyCategory.homMk stdIntervalEdge.{u} ≫ eqToHom h₁.symm := by
  dsimp only
  let F := SimplicialComponents.componentFunctor i.inv ⋙
    (realizationComponents I).hom.toFunctor
  have h (j : Fin 2) :
      F.obj (SimplicialComponents.of (SimplicialThickening.mk (ULift.up j))) =
        HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm j) := by
    change (realizationComponents I).hom.toFunctor.obj
      (SimplicialComponents.of (i.inv.obj _)) = _
    have hj : i.inv.obj (SimplicialThickening.mk (ULift.up j)) =
        vertex R coherentRealizationObjectsIso (stdSimplex.obj₀Equiv.symm j) := by
      apply ((coherentRealizationObjectsIso.app I).toEquiv).injective
      change coherentRealizationObjectsIso.hom.app I (i.inv.obj _) = _
      rw [coherentRealizationObjectsIso_stdSimplex]
      have hi := congrArg (fun g : cosimplicialThickening.obj ⦋1⦌ ⟶ _ ↦ g.obj
        (SimplicialThickening.mk (ULift.up j))) i.inv_hom_id
      change i.hom.obj (i.inv.obj _) = _ at hi
      exact (congrArg (fun a : cosimplicialThickening.obj ⦋1⦌ ↦
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ a.as.down)) hi).trans
        (show (coherentRealizationObjectsIso.app I).toEquiv
          ((coherentRealizationObjectsIso.app I).toEquiv.symm (stdSimplex.obj₀Equiv.symm j)) =
            stdSimplex.obj₀Equiv.symm j from Equiv.apply_symm_apply _ _).symm
    exact (congrArg (fun a : R.obj I ↦ (realizationComponents I).hom.toFunctor.obj
      (SimplicialComponents.of a)) hj).trans (coherentRealizationComponentsIso_vertex _)
  have h₀ : F.obj (SimplicialComponents.of coherentIntervalSource.{u}) =
      HomotopyCategory.mk (I.δ 1 (SSet.yonedaEquiv (𝟙 I))) := by
    exact (h 0).trans (congrArg HomotopyCategory.mk (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const,
        SSet.yonedaEquiv_const]))
  have h₁ : F.obj (SimplicialComponents.of coherentIntervalTarget.{u}) =
      HomotopyCategory.mk (I.δ 0 (SSet.yonedaEquiv (𝟙 I))) := by
    exact (h 1).trans (congrArg HomotopyCategory.mk (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const,
        SSet.yonedaEquiv_const]))
  refine ⟨h₀, h₁, ?_⟩
  have : Subsingleton (F.obj (SimplicialComponents.of coherentIntervalSource.{u}) ⟶
      F.obj (SimplicialComponents.of coherentIntervalTarget.{u})) := by
    let e := (stdSimplex.isoNerve.{u} 1)
    let j := (Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of (ULift.{u} (Fin 2))))).functor
    have k := (Cat.equivOfIso (hoFunctor.mapIso e)).fullyFaithfulFunctor
    have : (mapHomotopyCategory e.hom).Faithful := k.faithful
    exact ⟨fun f g ↦ (mapHomotopyCategory e.hom).map_injective
      ((Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of (ULift.{u} (Fin 2))))).fullyFaithfulFunctor.map_injective (show j.map ((mapHomotopyCategory e.hom).map f) =
        j.map ((mapHomotopyCategory e.hom).map g) from
        Subsingleton.elim (α := (show ULift.{u} (Fin 2) from j.obj _) ⟶
          (show ULift.{u} (Fin 2) from j.obj _)) _ _))⟩
  exact Subsingleton.elim _ _


private theorem isIso_nerveEdge_of_component {C : SmallSimplicialCategory.{u}}
    (hC : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex) (f : I ⟶ N.obj C)
    (h : IsIso ((SimplicialComponents.componentFunctor (SSet.yonedaEquiv f)).map componentForward.{u})) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f))) := by
  let G := (realizationComponents (N.obj C)).inv.toFunctor ⋙ componentCounit C
  have hff : Nonempty (componentCounit C).FullyFaithful := by
    let : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex := hC
    apply (SimplicialComponents.fullyFaithful_iff _).2
    intro a b
    obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective (N.obj C) a
    obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective (N.obj C) b
    exact (isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components _
      (coherentNerveCounit_geometricWeakEquivalence_vertex C x y))
  let : G.ReflectsIsomorphisms := by
    obtain ⟨ff⟩ := hff
    let := ff.full
    let := ff.faithful
    let : (realizationComponents (N.obj C)).inv.toFunctor.IsEquivalence :=
      (Cat.equivOfIso (realizationComponents (N.obj C)).symm).isEquivalence_functor
    dsimp only [G]
    infer_instance
  let L := mapHomotopyCategory f ⋙ G
  have hh : IsIso (L.map (HomotopyCategory.homMk stdIntervalEdge.{u})) := by
    obtain ⟨h₀, h₁, he⟩ := interval_component_homMk.{u}
    rw [interval_components_comparison f] at h
    change IsIso (L.map ((SimplicialComponents.componentFunctor i.inv ⋙
      (realizationComponents I).hom.toFunctor).map componentForward.{u})) at h
    rw [he, L.map_comp, L.map_comp, isIso_comp_left_iff, isIso_comp_right_iff] at h
    exact h
  have hraw : ((stdIntervalEdge.{u}).map f).edge = SSet.yonedaEquiv f := by
    change f.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 I)) = _
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
  have : IsIso (G.map (HomotopyCategory.homMk (stdIntervalEdge.map f))) := hh
  have hIso := isIso_of_reflects_iso (HomotopyCategory.homMk (stdIntervalEdge.map f)) G
  let : (N.obj C).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} C) _ _ hC
  obtain ⟨e⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hIso
  exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨e.ofEq hraw.symm⟩

private abbrev Lift := SSet.uliftFunctor.{u+1,u}
private abbrev D := simplicialEnrichmentULift.{u,u+1} (KanCat.{u}ᵒᵖ)
private abbrev cmp := simplicialNerveEnrichmentULiftIso.{u,u+1} (KanCat.{u}ᵒᵖ)

private abbrev compArrow {X Y : KanCat.{u}} (f : X.obj ⟶ Y.obj) :
    SimplicialComponents.of (C := D) (op Y) ⟶ SimplicialComponents.of (C := D) (op X) :=
  SimplicialComponents.homMk (C := D) (ULift.up (SSet.unitHomEquiv _ (curry' f)))

private theorem compArrow_id (X : KanCat.{u}) : compArrow (𝟙 X.obj) = 𝟙 _ := by
  unfold compArrow
  rw [curry'_id]
  exact SimplicialComponents.homMk_id (C := D) (op X)

set_option backward.isDefEq.respectTransparency false in
private theorem compArrow_comp {X Y Z : KanCat.{u}} (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    compArrow g ≫ compArrow f = compArrow (f ≫ g) := by
  unfold compArrow
  rw [SimplicialComponents.homMk_comp, curry'_comp]
  congr 1
  apply ULift.ext
  change ((Lift.map (eComp SSet.{u} (op Z : KanCatᵒᵖ) (op Y) (op X))).app _
    ((Functor.LaxMonoidal.μ Lift _ _).app _
      (ULift.up (SSet.unitHomEquiv _ (curry' g)), ULift.up (SSet.unitHomEquiv _ (curry' f))))).down = _
  rw [uliftTensor_app]
  change ((eComp SSet.{u} (op Z : KanCatᵒᵖ) (op Y) (op X)).app _
    (SSet.unitHomEquiv _ (curry' g), SSet.unitHomEquiv _ (curry' f))) = _
  rw [eComp_op_eq]
  rfl

private theorem compArrow_homotopy {X Y : KanCat.{u}} {f g : X.obj ⟶ Y.obj}
    (H : SSet.Homotopy f g) : compArrow f = compArrow g := by
  let T := (ihom X.obj).obj Y.obj
  let c : (Δ[1] : SSet.{u}) ⟶ T := curry H.h
  have hv (f : X.obj ⟶ Y.obj) :
      SSet.yonedaEquiv (functionSpaceDiagramPoint f) = SSet.unitHomEquiv _ (curry' f) := by
    rfl
  have h₀ : T.δ 1 (SSet.yonedaEquiv c) = SSet.unitHomEquiv _ (curry' f) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← hv]
    apply congrArg SSet.yonedaEquiv
    change stdSimplex.δ (1 : Fin 2) ≫ curry H.h = _
    rw [← curry_natural_left, whiskerLeft_δ_source, Category.assoc, H.h₀, curry_fst]
  have h₁ : T.δ 0 (SSet.yonedaEquiv c) = SSet.unitHomEquiv _ (curry' g) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← hv]
    apply congrArg SSet.yonedaEquiv
    change stdSimplex.δ (0 : Fin 2) ≫ curry H.h = _
    rw [← curry_natural_left, whiskerLeft_δ_target, Category.assoc, H.h₁, curry_fst]
  change SSet.π₀.mk (X := Lift.obj T) _ = SSet.π₀.mk _
  exact SSet.π₀.sound (Edge.mk (ULift.up (SSet.yonedaEquiv c))
    (congrArg ULift.up h₀) (congrArg ULift.up h₁))

private theorem isIso_compArrow {X Y : KanCat.{u}} (f : X.obj ⟶ Y.obj)
    (hf : simplicialGeometricWeakEquivalences f) : IsIso (compArrow f) := by
  let : _ := X.property
  let : _ := Y.property
  obtain ⟨g, ⟨hfg⟩, ⟨hgf⟩⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf)
  refine ⟨⟨compArrow g, ?_, ?_⟩⟩
  · rw [compArrow_comp, compArrow_homotopy hgf, compArrow_id]
  · rw [compArrow_comp, compArrow_homotopy hfg, compArrow_id]


private abbrev lowThick := cosimplicialThickening.{u}.obj ⦋1⦌
private abbrev highThick := cosimplicialThickening.{u+1}.obj ⦋1⦌
private abbrev lowSource := coherentIntervalSource.{u}
private abbrev lowTarget := coherentIntervalTarget.{u}
private abbrev highSource := coherentIntervalSource.{u+1}
private abbrev highTarget := coherentIntervalTarget.{u+1}
private abbrev highPoint := SSet.unitHomEquiv _ coherentIntervalPathIso.{u+1}.hom

private theorem lifted_ordinal_forward :
    ((uliftOrdinalEnrichedFunctor.{u,u+1} 1).map lowSource lowTarget).app (op ⦋0⦌)
      (ULift.up (SSet.unitHomEquiv _ coherentIntervalPathIso.{u}.hom)) = highPoint.{u} := by
  let := intervalPathSubsingleton.{u+1}
  have h := SimplicialThickening.hom_ext_of_subsingleton (i := highSource) (j := highTarget)
    (Functor.LaxMonoidal.ε Lift ≫ Lift.map coherentIntervalPathIso.{u}.hom ≫
      (uliftOrdinalEnrichedFunctor.{u,u+1} 1).map lowSource lowTarget)
    coherentIntervalPathIso.{u+1}.hom
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
    PUnit.unit
  exact hv

private theorem transported_map_eq {A : Type u} [EnrichedCategory SSet.{u+1} A]
    {G H : EnrichedFunctor SSet.{u+1} A D} (h : G = H)
    {a b : A} {x y : D} (hx : G.obj a = x) (hy : G.obj b = y)
    (hx' : H.obj a = x) (hy' : H.obj b = y) :
    G.map a b ≫ eqToHom (by rw [hx, hy]) = H.map a b ≫ eqToHom (by rw [hx', hy']) := by
  subst H
  rfl

private theorem componentOf_transport {a b x y : D} (hx : a = x) (hy : b = y)
    (p : (a ⟶[SSet.{u+1}] b) _⦋0⦌) :
    SimplicialComponents.homMk (C := D)
      ((eqToHom (show (a ⟶[SSet.{u+1}] b) = (x ⟶[SSet.{u+1}] y) by rw [hx, hy])).app _ p) =
    eqToHom (congrArg (SimplicialComponents.of (C := D)) hx).symm ≫
      SimplicialComponents.homMk p ≫
      eqToHom (congrArg (SimplicialComponents.of (C := D)) hy) := by
  subst x
  subst y
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem mixed_edge_component {X Y : KanCat.{u}}
    (σ : EnrichedFunctor SSet.{u} lowThick (KanCat.{u}ᵒᵖ))
    (hs : σ.obj lowSource = op Y) (ht : σ.obj lowTarget = op X)
    (f : X.obj ⟶ Y.obj) (hw : simplicialGeometricWeakEquivalences f)
    (hf : (σ.map lowSource lowTarget ≫ eqToHom (show
      (σ.obj lowSource ⟶[SSet.{u}] σ.obj lowTarget) = (op Y ⟶[SSet.{u}] op X) by rw [hs, ht])).app (op ⦋0⦌)
      (SSet.unitHomEquiv _ coherentIntervalPathIso.{u}.hom) = SSet.unitHomEquiv _ (curry' f)) :
    IsIso ((SimplicialComponents.componentFunctor (cmp.inv.app (op ⦋1⦌) σ)).map
      (SimplicialComponents.homMk highPoint.{u})) := by
  let τ : highThick ⟶ D := cmp.inv.app (op ⦋1⦌) σ
  let J := uliftOrdinalEnrichedFunctor.{u,u+1} 1
  have hτ : enrichedFunctorTransport Lift σ = J.comp SSet.{u+1} τ := by
    have h := nerveSimplexEquiv_transport (KanCat.{u}ᵒᵖ) (op ⦋1⦌) τ
    rw [show nerveSimplexEquiv (KanCat.{u}ᵒᵖ) (op ⦋1⦌) τ = σ from
      (nerveSimplexEquiv (KanCat.{u}ᵒᵖ) (op ⦋1⦌)).apply_symm_apply σ] at h
    exact h
  have hs' : τ.obj highSource = op Y :=
    (congrArg (fun q ↦ q.obj lowSource) hτ).symm.trans hs
  have ht' : τ.obj highTarget = op X :=
    (congrArg (fun q ↦ q.obj lowTarget) hτ).symm.trans ht
  have hp : (τ.map highSource highTarget ≫ eqToHom (by rw [hs', ht'])).app (op ⦋0⦌)
      highPoint.{u} = ULift.up (SSet.unitHomEquiv _ (curry' f)) := by
    have he := transported_map_eq hτ (a := lowSource) (b := lowTarget) hs ht hs' ht'
    change Lift.map (σ.map lowSource lowTarget) ≫
      eqToHom (show Lift.obj (σ.obj lowSource ⟶[SSet.{u}] σ.obj lowTarget) =
        Lift.obj (op Y ⟶[SSet.{u}] op X) by rw [hs, ht]) =
      (J.map lowSource lowTarget ≫ τ.map highSource highTarget) ≫
        eqToHom (show (τ.obj highSource ⟶[SSet.{u+1}] τ.obj highTarget) =
          Lift.obj ((ihom X.obj).obj Y.obj) from
          congrArg₂ (fun a b : D ↦ Lift.obj ((ihom b.unop.obj).obj a.unop.obj)) hs' ht') at he
    have hh : Lift.map (σ.map lowSource lowTarget) ≫
        eqToHom (show Lift.obj (σ.obj lowSource ⟶[SSet.{u}] σ.obj lowTarget) =
        Lift.obj (op Y ⟶[SSet.{u}] op X) by rw [hs, ht]) =
          Lift.map (σ.map lowSource lowTarget ≫ eqToHom (show
            (σ.obj lowSource ⟶[SSet.{u}] σ.obj lowTarget) = (op Y ⟶[SSet.{u}] op X) by rw [hs, ht])) := by
      rw [Functor.map_comp, eqToHom_map]
    rw [hh, Category.assoc] at he
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋0⦌))
      (show (Lift.obj (lowSource ⟶[SSet.{u}] lowTarget)) _⦋0⦌ from
        ULift.up (SSet.unitHomEquiv _ coherentIntervalPathIso.{u}.hom))
    let q : (τ.obj highSource ⟶[SSet.{u+1}] τ.obj highTarget) ⟶
        Lift.obj ((ihom X.obj).obj Y.obj) := eqToHom (by
      exact congrArg₂ (fun a b : D ↦ Lift.obj ((ihom b.unop.obj).obj a.unop.obj)) hs' ht')
    let p := SSet.unitHomEquiv _ coherentIntervalPathIso.{u}.hom
    have hv' : ULift.up ((σ.map lowSource lowTarget ≫ eqToHom (show
        (σ.obj lowSource ⟶[SSet.{u}] σ.obj lowTarget) = (op Y ⟶[SSet.{u}] op X) by
          rw [hs, ht])).app (op ⦋0⦌) p) =
      (τ.map highSource highTarget ≫ q).app (op ⦋0⦌)
        (((uliftOrdinalEnrichedFunctor.{u,u+1} 1).map lowSource lowTarget).app (op ⦋0⦌)
          (ULift.up p)) := hv
    exact (congrArg (fun z ↦ (τ.map highSource highTarget ≫ q).app (op ⦋0⦌) z)
      lifted_ordinal_forward).symm.trans (hv'.symm.trans (congrArg ULift.up hf))
  change IsIso ((SimplicialComponents.componentFunctor τ).map (SimplicialComponents.homMk highPoint.{u}))
  rw [SimplicialComponents.componentFunctor_map_homMk]
  have hcomp := componentOf_transport hs' ht' ((τ.map highSource highTarget).app _ highPoint.{u})
  have hcomp' := (congrArg (SimplicialComponents.homMk (C := D)
    (x := op Y) (y := op X)) hp).symm.trans hcomp
  have hi : IsIso (SimplicialComponents.homMk (C := D)
    (ULift.up (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (curry' f)))) := isIso_compArrow f hw
  rw [hcomp', isIso_comp_left_iff, isIso_comp_right_iff] at hi
  exact hi


/-- An edge of the actual mixed-universe nerve of opposite Kan complexes is
invertible when its forward enriched point represents a geometric weak
equivalence of the underlying Kan complexes. -/
theorem invStruct_oppositeKanNerveEdge_of_geometricWeakEquivalence {X Y : KanCat.{u}}
    (σ : EnrichedFunctor SSet.{u} (cosimplicialThickening.{u}.obj ⦋1⦌) (KanCat.{u}ᵒᵖ))
    (hs : σ.obj coherentIntervalSource.{u} = op Y) (ht : σ.obj coherentIntervalTarget.{u} = op X)
    (f : X.obj ⟶ Y.obj) (hw : simplicialGeometricWeakEquivalences f)
    (hf : (σ.map coherentIntervalSource.{u} coherentIntervalTarget.{u} ≫ eqToHom (show
      (σ.obj coherentIntervalSource.{u} ⟶[SSet.{u}] σ.obj coherentIntervalTarget.{u}) =
        (op Y ⟶[SSet.{u}] op X) by rw [hs, ht])).app (op ⦋0⦌)
      (SSet.unitHomEquiv _ coherentIntervalPathIso.{u}.hom) = SSet.unitHomEquiv _ (curry' f)) :
    Nonempty (Edge.mk' (X := CategoryTheory.SimplicialNerve (KanCat.{u}ᵒᵖ)) σ).InvStruct := by
  let τ : highThick ⟶ D := cmp.inv.app (op ⦋1⦌) σ
  let hK (x y : D) : (x ⟶[SSet.{u+1}] y).KanComplex :=
    (kanComplex_ulift_iff _).2 (KanCat.kanComplex_sHom y.unop x.unop)
  let : (simplicialNerveFunctor.obj D).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u+1} D) _ _ hK
  let e : (Δ[1] : SSet.{u+1}) ⟶ simplicialNerveFunctor.obj D := SSet.yonedaEquiv.symm τ
  have hτ : SSet.yonedaEquiv e = τ := Equiv.apply_symm_apply _ _
  have hb := mixed_edge_component σ hs ht f hw hf
  have hi := isIso_nerveEdge_of_component hK e (by rw [hτ]; exact hb)
  obtain ⟨i⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hi
  refine ⟨(i.map cmp.hom).ofEq ?_⟩
  rw [Edge.map_edge, Edge.mk'_edge, hτ]
  exact Iso.inv_hom_id_app_apply cmp (op ⦋1⦌) σ

end

end HigherToposTheory
