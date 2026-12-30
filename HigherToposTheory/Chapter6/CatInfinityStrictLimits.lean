module

public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter4.LimitSectionCriterion
public import HigherToposTheory.Chapter4.StrictKanLimitCones
public import HigherToposTheory.Chapter5.CoherentCovariantYoneda
public import HigherToposTheory.Chapter5.ProductColimits
public import HigherToposTheory.Chapter5.RealizationSingularYoneda
public import HigherToposTheory.Chapter6.SmallLimitReduction
import all HigherToposTheory.Chapter1.CoherentRealizationOpposite
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter2.OvercategoryRightFibration
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.CoproductColimits
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter4.StrictKanLimitCones
import all HigherToposTheory.Chapter4.StrictKanSquareSections
import all HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.KappaRightExactUniverse
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Strict limits in coherent nerves and products in `Cat̂∞`

For a locally Kan small simplicial category `B`, a left cone in the coherent nerve `N(B)`
arising from an ordinary functor `F : D ⥤ B₀` is a limit diagram whenever, for every object
`a : B`, the induced strict Kan-complex cone `Hom_B(a, F -)` is a limit diagram in `spaces`.

Applying this criterion to `catInfinitySimplicial.{u + 1}` gives explicit `u`-small products
in `largeCatInfinity.{u}` (with apex `∏ᶜ C` and cone edges representing the strict
projections `Pi.π`), and also prepares the exact same testing interface for pullbacks in
`largeCatInfinity.{u}`.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] coherentYonedaLiftObjectEnrichment

/-! ### Universe-lift invariance of limit diagrams -/

private def uliftOpIso (X : SSet.{v}) :
    ((SSet.uliftFunctor.{v + 1, v}).obj X).op ≅ (SSet.uliftFunctor.{v + 1, v}).obj X.op :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up (opObjEquiv.symm (opObjEquiv x).down)
      invFun := fun x ↦ opObjEquiv.symm (ULift.up (opObjEquiv x.down))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl })
    (by intro _ _ _; rfl)

private theorem isFinal_lift_iff {X : SSet.{v}} (x : X _⦋0⦌) :
    IsFinal ((SSet.uliftFunctor.{v + 1, v}).obj X) (ULift.up x) ↔ IsFinal X x := by
  rw [isFinal_iff_isInitial_op, isFinal_iff_isInitial_op]
  have hIso := isInitial_iff_of_iso (uliftOpIso X) (opObjEquiv.symm (ULift.up x))
  change IsInitial ((SSet.uliftFunctor.{v + 1, v}).obj X).op (opObjEquiv.symm (ULift.up x)) ↔
    IsInitial ((SSet.uliftFunctor.{v + 1, v}).obj X.op) (ULift.up (opObjEquiv.symm x)) at hIso
  exact hIso.trans (IndAmbient.isInitial_lift_iff.{v, v + 1} (opObjEquiv.symm x))

private theorem isLimitDiagram_iff_shared {K C : SSet.{v}} (p : K ⟶ C)
    (q : simplicialLeftCone K ⟶ C) (hq : simplicialLeftConeDiagram.app K ≫ q = p) :
    IsLimitDiagram q ↔ IsFinal (leftJoinExtensions p) (Under.homMk q hq) := by
  let x := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩
  have hx : (simplicialOvercategoryVertexEquiv p x).val = q :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hs : (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) x = Under.homMk q hq := by
    apply Under.UnderMorphism.ext
    have hEq := simplicialOvercategoryIsoShared_homEquiv p (SSet.yonedaEquiv.symm x)
    let g := SSet.yonedaEquiv.symm x ≫ (simplicialOvercategoryIsoShared p).hom
    let f := ((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K).homEquiv
      Δ[0] (Under.mk p)).symm g
    have hApp := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right
      f (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})))
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hApp
    have hId : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{v}) ×ₘ 𝟙 K) = 𝟙 _ := by
      rw [← prod_id]; exact LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _
    rw [hId, Category.id_comp] at hApp
    have hY : g.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v}))) =
        (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) x := by
      change SSet.yonedaEquiv g = _
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hR : ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) x).right = f.right :=
      (congrArg Under.Hom.right hY.symm).trans hApp
    exact hR.trans (hEq.trans (by rw [← simplicialOvercategoryVertexEquiv_apply_val]; exact hx))
  calc
    IsLimitDiagram q ↔ IsInfinityLimit p x := hx ▸ (isInfinityLimit_iff_isLimitDiagram p x).symm
    _ ↔ IsFinal (leftJoinExtensions p) ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) x) :=
      isInfinityLimit_iff_isLimitCone p x
    _ ↔ IsFinal (leftJoinExtensions p) (Under.homMk q hq) := by rw [hs]

private theorem isLimitDiagram_uliftLeftCone_iff {K C : SSet.{v}}
    (q : simplicialLeftCone K ⟶ C) :
    IsLimitDiagram ((liftLeftConeIso.{v, v + 1} K).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map q) ↔
      IsLimitDiagram q := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let p := simplicialLeftConeDiagram.app K ≫ q
  let qL := (liftLeftConeIso.{v, v + 1} K).inv ≫ L.map q
  have hDiag : simplicialLeftConeDiagram.app (L.obj K) ≫ qL = L.map p := by
    dsimp only [qL, p]
    rw [← liftLeftConeIso_inclusion.{v, v + 1} K, Category.assoc, Iso.hom_inv_id_assoc,
      Functor.map_comp]
  let x : (leftJoinExtensions p) _⦋0⦌ := Under.homMk q rfl
  let e := uliftLeftJoinExtensionsIso.{v, v + 1} p
  have he : e.hom.app (op ⦋0⦌) (ULift.up x) =
      (Under.homMk qL hDiag : (leftJoinExtensions (L.map p)) _⦋0⦌) := by
    apply Under.UnderMorphism.ext
    simp only [e, uliftLeftJoinExtensionsIso, NatIso.ofComponents_hom_app]
    change qL ≫ 𝟙 _ = qL
    exact Category.comp_id _
  rw [isLimitDiagram_iff_shared (L.map p) qL hDiag, isLimitDiagram_iff_shared p q rfl, ← he]
  have hIso : IsFinal (L.obj (leftJoinExtensions p)) (ULift.up x) ↔
      IsFinal (leftJoinExtensions (L.map p)) (e.hom.app (op ⦋0⦌) (ULift.up x)) := by
    refine ⟨fun h ↦ IsFinal.map_iso h e, fun h ↦ ?_⟩
    have h' := IsFinal.map_iso h e.symm
    change IsFinal (L.obj (leftJoinExtensions p))
      (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (ULift.up x))) at h'
    rwa [Iso.hom_inv_id_app_apply] at h'
  exact hIso.symm.trans (isFinal_lift_iff x)

/-! ### Covariant Yoneda testing for strict cones in a locally Kan simplicial category -/

/-- The canonical isomorphism embedding the universe-lifted coherent nerve of a small
simplicial category `B` into the opposite coherent nerve of `coherentYonedaLift (O B)`. -/
def coherentNerveRepresentableIso (B : SmallSimplicialCategory.{v}) :
    (SSet.uliftFunctor.{v + 1, v}).obj (simplicialNerveFunctor.obj B) ≅
      (simplicialNerveFunctor.obj (coherentYonedaLift (NativeCoherentOpposite.O B))).op :=
  (SSet.uliftFunctor.{v + 1, v}).mapIso
    ((opFunctorCompOpFunctorIso.app (simplicialNerveFunctor.obj B)).symm ≪≫
      opFunctor.mapIso (simplicialNerveOppositeIso (ForgetEnrichment SSet.{v} B))) ≪≫
    opFunctor.mapIso (coherentYonedaLiftNerveIso (NativeCoherentOpposite.O B))

private theorem covariantYoneda_precomp' {B : SmallSimplicialCategory.{v}}
    {S T : SSet.{v + 1}} (f : T ⟶ S)
    (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift B)).op)
    (a : B) (h : ∀ x : B, (x ⟶[SSet.{v}] a).KanComplex) :
    f ≫ coherentCovariantYonedaDiagram i a h = coherentCovariantYonedaDiagram (f ≫ i) a h := by
  let : opFunctor.IsEquivalence := opEquivalence.isEquivalence_functor
  apply opFunctor.map_injective
  apply (cancel_mono (simplicialNerveOppositeIso KanCat.{v}).hom).1
  rw [Functor.map_comp, Category.assoc, coherentCovariantYonedaDiagram_op,
    coherentCovariantYonedaDiagram_op, Functor.map_comp]
  simp only [Category.assoc]

/-- The ordinary Kan-complex-valued functor `d ↦ Hom_B(a, F d)` associated to an ordinary
functor `F : D ⥤ B₀` into the underlying ordinary category of a simplicial category `B`. -/
def enrichedDiagramHomFunctor (B : SmallSimplicialCategory.{v}) {D : Type v} [SmallCategory D]
    (F : D ⥤ ForgetEnrichment SSet.{v} B) (a : ForgetEnrichment SSet.{v} B) : D ⥤ SSet.{v} where
  obj d := (a ⟶[SSet.{v}] F.obj d)
  map f := eHomWhiskerLeft SSet.{v} a (F.map f)
  map_id d := by
    rw [F.map_id]
    exact eHomWhiskerLeft_id SSet.{v} a (F.obj d)
  map_comp f g := by
    rw [F.map_comp]
    exact eHomWhiskerLeft_comp SSet.{v} a (F.map f) (F.map g)

private theorem eHomEquiv_comp_coherentKanPresheafLabel {B : SmallSimplicialCategory.{v}}
    (hKan : ∀ x y : B, (x ⟶[SSet.{v}] y).KanComplex)
    (a x y : ForgetEnrichment SSet.{v} B) (g : x ⟶ y) :
    eHomEquiv SSet.{v} g ≫
      (coherentKanPresheafLabel (B := NativeCoherentOpposite.O B)
        (coherentRepresentableDiagram (B := NativeCoherentOpposite.O B) (op a)).presheaf
        (fun z ↦ hKan a z.unop)).map (op y) (op x) =
      eHomEquiv SSet.{v}
        (show (op (⟨a ⟶[SSet.{v}] y, hKan a y⟩ : KanCat.{v})) ⟶
          op (⟨a ⟶[SSet.{v}] x, hKan a x⟩ : KanCat.{v}) from
            op (ObjectProperty.homMk (eHomWhiskerLeft SSet.{v} a g))) := by
  let : EnrichedCategory SSet.{v} SSet.{v} := MonoidalClosed.enrichedCategorySelf SSet.{v}
  apply uncurry_injective
  rw [uncurry_natural_left]
  change ((a ⟶[SSet.{v}] x) ◁ eHomEquiv SSet.{v} g) ≫
      uncurry ((enrichedHomPresheaf (𝟙 (NativeCoherentOpposite.O B)) (op a)).map
        (op (op x)) (op (op y))) =
    (ρ_ (a ⟶[SSet.{v}] x)).hom ≫ eHomWhiskerLeft SSet.{v} a g
  have hAct : uncurry ((enrichedHomPresheaf (𝟙 (NativeCoherentOpposite.O B)) (op a)).map
      (op (op x)) (op (op y))) =
      (β_ (a ⟶[SSet.{v}] x) (x ⟶[SSet.{v}] y)).hom ≫
        eComp SSet.{v} (op y) (op x) (op a) := by
    change uncurry (curry ((β_ _ _).hom ≫
      𝟙 (x ⟶[SSet.{v}] y) ▷ (a ⟶[SSet.{v}] x) ≫
        eComp SSet.{v} (op y) (op x) (op a))) = _
    rw [uncurry_curry, id_whiskerRight, Category.id_comp]
  rw [hAct]
  change ((a ⟶[SSet.{v}] x) ◁ eHomEquiv SSet.{v} g) ≫
      (β_ _ _).hom ≫ (β_ _ _).hom ≫ eComp SSet.{v} a x y =
    (ρ_ _).hom ≫ (ρ_ _).inv ≫ (_ ◁ eHomEquiv SSet.{v} g) ≫ eComp SSet.{v} a x y
  rw [SymmetricCategory.symmetry_assoc, Iso.hom_inv_id_assoc]

/-- The covariant Yoneda image of the strict nerve of an ordinary functor `F : D ⥤ B₀`
is literally the strict Kan diagram nerve of `d ↦ Hom_B(a, F d)`. -/
theorem ordinaryToSimplicialNerve_comp_covariantYoneda {B : SmallSimplicialCategory.{v}}
    (hKan : ∀ x y : B, (x ⟶[SSet.{v}] y).KanComplex) {D : Type v} [SmallCategory D]
    (F : D ⥤ ForgetEnrichment SSet.{v} B) (a : ForgetEnrichment SSet.{v} B) :
    (SSet.uliftFunctor.{v + 1, v}).map
        (nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)) ≫
      coherentCovariantYonedaDiagram (coherentNerveRepresentableIso B).hom (op a)
        (fun x ↦ hKan a x.unop) =
      strictKanDiagramNerve (enrichedDiagramHomFunctor B F a) (fun d ↦ hKan a (F.obj d)) := by
  let : opFunctor.IsEquivalence := opEquivalence.isEquivalence_functor
  apply opFunctor.map_injective
  apply (cancel_mono (simplicialNerveOppositeIso KanCat.{v}).hom).1
  rw [Functor.map_comp, Category.assoc, coherentCovariantYonedaDiagram_op]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let c : ComposableArrows D d.unop.len := (opObjEquiv s).down
  apply (enrichedFunctorTransportEquiv (SSet.uliftFunctor.{v + 1, v}) fullyFaithfulSSetULift).injective
  have hLHS0 : enrichedFunctorTransport (SSet.uliftFunctor.{v + 1, v})
      ((((SSet.opFunctor.map
          ((SSet.uliftFunctor.{v + 1, v}).map
            (nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B))) ≫
          (SSet.opFunctor.map (coherentNerveRepresentableIso B).hom ≫
          (opFunctorCompOpFunctorIso.app _).hom) ≫
          simplicialNerveFunctor.map (coherentRepresentableKanLabel (B := NativeCoherentOpposite.O B)
            (op a) (fun x ↦ hKan a x.unop)) ≫
          (simplicialNerveEnrichmentULiftIso.{v, v + 1} (KanCat.{v}ᵒᵖ)).hom).app d) s)) =
      (uliftOrdinalEnrichedFunctor.{v, v + 1} d.unop.len).comp SSet.{v + 1}
        ((((SSet.opFunctor.map
          ((SSet.uliftFunctor.{v + 1, v}).map
            (nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B))) ≫
          (SSet.opFunctor.map (coherentNerveRepresentableIso B).hom ≫
          (opFunctorCompOpFunctorIso.app _).hom) ≫
          simplicialNerveFunctor.map (coherentRepresentableKanLabel (B := NativeCoherentOpposite.O B)
            (op a) (fun x ↦ hKan a x.unop))).app d) s)) :=
    nerveSimplexEquiv_transport (KanCat.{v}ᵒᵖ) d _
  let s0 : (simplicialNerveFunctor.obj (NativeCoherentOpposite.O B)).obj d :=
    ((simplicialNerveOppositeIso (ForgetEnrichment SSet.{v} B)).hom.app d)
      (opObjEquiv.symm (((nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)).app d) c))
  have hLHS1 : (uliftOrdinalEnrichedFunctor.{v, v + 1} d.unop.len).comp SSet.{v + 1}
      ((((SSet.opFunctor.map
        ((SSet.uliftFunctor.{v + 1, v}).map
          (nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B))) ≫
        (SSet.opFunctor.map (coherentNerveRepresentableIso B).hom ≫
        (opFunctorCompOpFunctorIso.app _).hom) ≫
        simplicialNerveFunctor.map (coherentRepresentableKanLabel (B := NativeCoherentOpposite.O B)
          (op a) (fun x ↦ hKan a x.unop))).app d) s)) =
      enrichedFunctorTransport (SSet.uliftFunctor.{v + 1, v})
        (s0.comp SSet.{v} (coherentKanPresheafLabel (B := NativeCoherentOpposite.O B)
          (coherentRepresentableDiagram (B := NativeCoherentOpposite.O B) (op a)).presheaf
          (fun x ↦ hKan a x.unop))) := by
    have hPre := nerveSimplexEquiv_precomp (NativeCoherentOpposite.O B) d (ULift.up s0)
    rw [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at hPre
    have hStep : (uliftOrdinalEnrichedFunctor.{v, v + 1} d.unop.len).comp SSet.{v + 1}
        (((coherentYonedaLiftNerveIso (NativeCoherentOpposite.O B)).hom.app d (ULift.up s0)).comp SSet.{v + 1}
          (coherentRepresentableKanLabel (B := NativeCoherentOpposite.O B)
            (op a) (fun x ↦ hKan a x.unop))) =
        (enrichedFunctorTransport (SSet.uliftFunctor.{v + 1, v}) (relabel s0)).comp SSet.{v + 1}
          (coherentRepresentableKanLabel (B := NativeCoherentOpposite.O B)
            (op a) (fun x ↦ hKan a x.unop)) := by
      rw [← EnrichedFunctor.comp_assoc]
      exact congrArg (fun k : EnrichedFunctor SSet.{v + 1}
          (TransportEnrichment (SSet.uliftFunctor.{v + 1, v})
            (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))))
          (coherentYonedaLift (NativeCoherentOpposite.O B)) ↦
        k.comp SSet.{v + 1} (coherentRepresentableKanLabel (B := NativeCoherentOpposite.O B)
          (op a) (fun x ↦ hKan a x.unop))) hPre
    refine hStep.trans ?_
    rw [coherentRepresentableKanLabel, ← enrichedFunctorTransport_comp]
    apply congrArg (enrichedFunctorTransport (SSet.uliftFunctor.{v + 1, v}))
    rw [← EnrichedFunctor.comp_assoc]
    exact congrArg (fun k : EnrichedFunctor SSet.{v}
        (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) (NativeCoherentOpposite.O B) ↦
      k.comp SSet.{v} (coherentKanPresheafLabel (B := NativeCoherentOpposite.O B)
        (coherentRepresentableDiagram (B := NativeCoherentOpposite.O B) (op a)).presheaf
        (fun x ↦ hKan a x.unop)))
      (EnrichedFunctor.ext SSet.{v} (fun _ ↦ rfl) (fun _ _ ↦ Category.comp_id _))
  change enrichedFunctorTransport (SSet.uliftFunctor.{v + 1, v}) _ =
    enrichedFunctorTransport (SSet.uliftFunctor.{v + 1, v}) _
  rw [hLHS0, hLHS1]
  apply congrArg (enrichedFunctorTransport (SSet.uliftFunctor.{v + 1, v}))
  refine EnrichedFunctor.ext SSet.{v} (fun i ↦ ?_) fun i j ↦ ?_
  · rfl
  · by_cases h : i.as.down ≤ j.as.down
    · let i' : Fin (d.unop.len + 1) := j.as.down.rev
      let j' : Fin (d.unop.len + 1) := i.as.down.rev
      have h' : i' ≤ j' := Fin.rev_le_rev.2 h
      let fD : c.obj i' ⟶ c.obj j' := c.map (homOfLE h')
      let g : F.obj (c.obj i') ⟶ F.obj (c.obj j') := F.map fD
      have hs0Map : s0.map i j =
          CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{v} g := by
        change (NativeCoherentOpposite.revForward d.unop).map i j ≫
            (((nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)).app d c).map
              ⟨⟨i'⟩⟩ ⟨⟨j'⟩⟩) = _
        have hOrd : (((nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)).app d c).map
              ⟨⟨i'⟩⟩ ⟨⟨j'⟩⟩) = CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{v} g :=
          ordinaryChainSimplex_map ((nerveMap F).app d c) ⟨⟨i'⟩⟩ ⟨⟨j'⟩⟩ h'
        rw [hOrd, ← Category.assoc]
        exact congrArg (· ≫ eHomEquiv SSet.{v} g) (SemiCartesianMonoidalCategory.toUnit_unique _ _)
      have hLHS : ((s0.comp SSet.{v} (coherentKanPresheafLabel (B := NativeCoherentOpposite.O B)
            (coherentRepresentableDiagram (B := NativeCoherentOpposite.O B) (op a)).presheaf
            (fun x ↦ hKan a x.unop))).map i j) =
          CartesianMonoidalCategory.toUnit _ ≫
            eHomEquiv SSet.{v} (op ((strictKanDiagram (enrichedDiagramHomFunctor B F a)
              (fun x ↦ hKan a (F.obj x))).map fD)) := by
        change s0.map i j ≫ _ = _
        rw [hs0Map, Category.assoc]
        exact congrArg (CartesianMonoidalCategory.toUnit _ ≫ ·)
          (eHomEquiv_comp_coherentKanPresheafLabel hKan a (F.obj (c.obj i')) (F.obj (c.obj j')) g)
      have hRHS : ((((SSet.opFunctor.map (strictKanDiagramNerve (enrichedDiagramHomFunctor B F a)
            (fun x ↦ hKan a (F.obj x))) ≫ (simplicialNerveOppositeIso KanCat.{v}).hom).app d) s).map i j) =
          CartesianMonoidalCategory.toUnit _ ≫
            eHomEquiv SSet.{v} (op ((strictKanDiagram (enrichedDiagramHomFunctor B F a)
              (fun x ↦ hKan a (F.obj x))).map fD)) := by
        let G := strictKanDiagram (enrichedDiagramHomFunctor B F a) (fun x ↦ hKan a (F.obj x))
        change (NativeCoherentOpposite.revForward d.unop).map i j ≫
            (ordinaryChainSimplex (c ⋙ G)).map ⟨⟨i'⟩⟩ ⟨⟨j'⟩⟩ = _
        rw [ordinaryChainSimplex_map (c ⋙ G) ⟨⟨i'⟩⟩ ⟨⟨j'⟩⟩ h', ← Category.assoc]
        exact congrArg (· ≫ _) (SemiCartesianMonoidalCategory.toUnit_unique _ _)
      exact hLHS.trans hRHS.symm
    · ext e p
      exact (h (pathDownLE (i := i) (j := j) (p.obj 0))).elim

/-- **Strict coherent limit criterion.** A cone in `N(B)` coming from an ordinary functor
`F : D ⥤ B₀` and an indexing cone `κ : Δ⁰ ⋆ K ⟶ N(D)` is a limit diagram in `N(B)`
whenever each represented strict Kan cone `strictKanCone κ (Hom_B(a, F -))` is a limit
diagram in `spaces`. -/
theorem isLimitDiagram_strictCoherentCone_of_strictKanCone {B : SmallSimplicialCategory.{v}}
    (hKan : ∀ x y : B, (x ⟶[SSet.{v}] y).KanComplex) {D : Type v} [SmallCategory D]
    (F : D ⥤ ForgetEnrichment SSet.{v} B) {K : SSet.{v}}
    (κ : simplicialLeftCone K ⟶ nerve D)
    (hLim : ∀ a : ForgetEnrichment SSet.{v} B,
      IsLimitDiagram (strictKanCone κ (enrichedDiagramHomFunctor B F a) (fun d ↦ hKan a (F.obj d)))) :
    IsLimitDiagram (κ ≫ nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)) := by
  let q := κ ≫ nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)
  let : (simplicialNerveFunctor.obj B).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{v} B) _ _ hKan
  let OB := NativeCoherentOpposite.O B
  have hOB : ∀ x y : coherentYonedaLift OB, (x ⟶[SSet.{v + 1}] y).KanComplex := fun x y ↦
    (kanComplex_ulift_iff _).2 (hKan y.down.unop x.down.unop)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift OB)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{v + 1} (coherentYonedaLift OB)) _ _ hOB
  let E := (simplicialNerveFunctor.obj (coherentYonedaLift OB)).op
  let : E.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{v + 1, v}).obj (simplicialNerveFunctor.obj B)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  apply (isLimitDiagram_uliftLeftCone_iff q).1
  let qL := (liftLeftConeIso.{v, v + 1} K).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map q
  have hIso : SimplicialMap.IsCategoricalEquivalence (coherentNerveRepresentableIso B).hom :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
      (coherentNerveRepresentableIso B).hom (MorphismProperty.of_isIso _ _)
  apply (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hIso qL).1
  let q' := qL ≫ (coherentNerveRepresentableIso B).hom
  apply (isLimitDiagram_iff_representableSectionRestriction q').2
  intro y
  let a : ForgetEnrichment SSet.{v} B :=
    (coherentNerveVertexEquiv (coherentYonedaLift OB) (opObjEquiv y)).down.unop
  have hy : y = coherentCovariantYonedaVertex (B := OB) (op a) := by
    apply opObjEquiv.injective
    apply (coherentNerveVertexEquiv (coherentYonedaLift OB)).injective
    rw [coherentCovariantYonedaVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  rw [hy]
  let p := simplicialUndercategoryProjection
    (SSet.const (coherentCovariantYonedaVertex (B := OB) (op a)) : (Δ[0] : SSet.{v + 1}) ⟶ E)
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations p).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hpb := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback pointedSpacesProjection
      (coherentCovariantYonedaDiagram q' (op a) (fun x ↦ hKan a x.unop)))
    leftFibrations_pointedSpacesProjection
  have e := coherentCovariantYonedaDiagramIso q' (op a) (fun x ↦ hKan a x.unop)
  have hSpaces : IsLimitDiagram (coherentCovariantYonedaDiagram q' (op a) (fun x ↦ hKan a x.unop)) := by
    have hEq : coherentCovariantYonedaDiagram q' (op a) (fun x ↦ hKan a x.unop) =
        strictKanCone κ (enrichedDiagramHomFunctor B F a) (fun d ↦ hKan a (F.obj d)) := by
      rw [← covariantYoneda_precomp' (B := OB) qL (coherentNerveRepresentableIso B).hom (op a)
        (fun x ↦ hKan a x.unop)]
      dsimp only [qL, q, strictKanCone]
      rw [Functor.map_comp, Category.assoc, Category.assoc,
        ordinaryToSimplicialNerve_comp_covariantYoneda hKan F a]
    rw [hEq]
    exact hLim a
  exact (sectionRestriction_iff_baseChange hp q' (simplicialLeftConeDiagram.app _)).2
    ((isLimitDiagram_iff_classifiedSectionRestriction _ _
      (LeftFibrationCovariantZigzag.of_iso e hpb)).1 hSpaces)

/-! ### Strict product cones in `spaces` and in `largeCatInfinity` -/

/-- The poset indexing a product cone over `I`: a minimum cone vertex `none` below every
element `some i` (`i : I`), with no relations between distinct elements of `I`. -/
abbrev ProductConePoset (I : Type v) := Option I

instance (I : Type v) : PartialOrder (ProductConePoset I) where
  le x y := x = none ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans _ _ _ h₁ h₂ := by
    rcases h₁ with rfl | rfl
    · exact Or.inl rfl
    · exact h₂
  le_antisymm _ _ h₁ h₂ := by
    rcases h₁ with rfl | rfl
    · rcases h₂ with h | h
      · exact h.symm
      · exact h.symm
    · rfl

theorem productConePoset_not_some_le_none {I : Type v} {i : I}
    (h : (some i : ProductConePoset I) ≤ none) : False := by
  rcases h with h0 | h1
  · cases h0
  · cases h1

theorem productConePoset_some_eq {I : Type v} {i j : I}
    (h : (some i : ProductConePoset I) ≤ some j) : i = j := by
  rcases h with h0 | h1
  · cases h0
  · exact Option.some.inj h1

/-- The inclusion of the discrete category `Discrete I` into `ProductConePoset I`. -/
def productConeBaseFunctor (I : Type v) : Discrete I ⥤ ProductConePoset I :=
  Discrete.functor (fun i ↦ some i)

/-- The canonical ordinary cone in `ProductConePoset I` with apex `none`. -/
def productConeInPoset (I : Type v) : Cone (productConeBaseFunctor I) where
  pt := none
  π :=
    { app := fun _ ↦ homOfLE (Or.inl rfl)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- The strict Kan-complex product cone diagram on `ProductConePoset I`. -/
def strictProductPosetDiagram {I : Type v} (A : I → SSet.{v}) :
    ProductConePoset I ⥤ SSet.{v} where
  obj
    | none => ∏ᶜ A
    | some i => A i
  map {x y} f :=
    match x, y, f with
    | none, none, _ => 𝟙 (∏ᶜ A)
    | none, some i, _ => Pi.π A i
    | some i, some j, h => eqToHom (congrArg A (productConePoset_some_eq (leOfHom h)))
    | some _, none, h => (productConePoset_not_some_le_none (leOfHom h)).elim
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    cases x with
    | none =>
      cases y with
      | none =>
        cases z <;> simp
      | some i =>
        cases z with
        | none => exact (productConePoset_not_some_le_none (leOfHom g)).elim
        | some j =>
          have hij := productConePoset_some_eq (leOfHom g)
          subst hij; simp
    | some i =>
      cases y with
      | none => exact (productConePoset_not_some_le_none (leOfHom f)).elim
      | some j =>
        cases z with
        | none => exact (productConePoset_not_some_le_none (leOfHom g)).elim
        | some k =>
          have hij := productConePoset_some_eq (leOfHom f)
          have hjk := productConePoset_some_eq (leOfHom g)
          subst hij; subst hjk; simp

private def sectionSpace_discreteNerveIso {I : Type v} {E S : SSet.{v}} (p : E ⟶ S)
    (b : nerve (Discrete I) ⟶ S) :
    sectionSpace p b ≅ ∏ᶜ (fun i : I ↦ sectionSpace p (discreteNerveVertex I i ≫ b)) := by
  let e := discreteNerveIsoCoproduct I
  let F : Discrete I ⥤ SSet.{v} := Discrete.functor (fun _ : I ↦ (Δ[0] : SSet.{v}))
  let P := ∏ᶜ (fun i : I ↦ sectionSpace p (discreteNerveVertex I i ≫ b))
  let toProd : sectionSpace p b ⟶ P :=
    Pi.lift (fun i ↦ sectionSpaceRestriction (discreteNerveVertex I i) p b)
  let fromProd : P ⟶ sectionSpace p b := by
    refine (sectionSpaceHomEquiv p b P).symm ⟨?_, ?_⟩
    · let g : (∐ fun _ : I ↦ (Δ[0] : SSet.{v})) ⊗ P ⟶ E :=
        (preservesColimitIso (tensorRight P) F).hom ≫
          colimit.desc (F ⋙ tensorRight P)
            (Cocone.mk E
              { app := fun i ↦ (sectionSpaceHomEquiv p (discreteNerveVertex I i.as ≫ b) P (Pi.π _ i.as)).val
                naturality := fun i j f ↦ by
                  have h : i = j := Discrete.ext (Discrete.eq_of_hom f); subst h; simp })
      exact (e.hom ▷ P) ≫ g
    · apply (cancel_epi (e.inv ▷ P)).1
      dsimp only
      rw [Category.assoc, ← Category.assoc (e.inv ▷ P), ← comp_whiskerRight, e.inv_hom_id,
        id_whiskerRight, Category.id_comp]
      apply (cancel_epi (preservesColimitIso (tensorRight P) F).inv).1
      apply colimit.hom_ext
      rintro ⟨i⟩
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc (colimit.ι (F ⋙ tensorRight P) ⟨i⟩),
        colimit.ι_desc]
      have hprop := (sectionSpaceHomEquiv p (discreteNerveVertex I i ≫ b) P (Pi.π _ i)).property
      rw [hprop]
      have hi : (colimit.ι F ⟨i⟩ ▷ P) ≫ (e.inv ▷ P) = (discreteNerveVertex I i) ▷ P := by
        rw [← comp_whiskerRight]
        congr 1
        exact discreteNerveIsoCoproduct_inv_comp_ι I i
      have hInv : colimit.ι (F ⋙ tensorRight P) ⟨i⟩ ≫ (preservesColimitIso (tensorRight P) F).inv =
          colimit.ι F ⟨i⟩ ▷ P := by
        rw [Iso.comp_inv_eq]
        exact (ι_preservesColimitIso_hom (tensorRight P) F ⟨i⟩).symm
      rw [← Category.assoc, ← Category.assoc, hInv, ← Category.assoc, hi, ← Category.assoc,
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
  refine ⟨toProd, fromProd, ?_, ?_⟩
  · apply sectionSpace_hom_ext
    apply (cancel_epi (e.inv ▷ sectionSpace p b)).1
    apply (cancel_epi (preservesColimitIso (tensorRight (sectionSpace p b)) F).inv).1
    apply colimit.hom_ext
    rintro ⟨i⟩
    rw [sectionSpaceHomEquiv_comp_parameter]
    dsimp only [fromProd, toProd]
    rw [Equiv.apply_symm_apply]
    have hInv : colimit.ι (F ⋙ tensorRight (sectionSpace p b)) ⟨i⟩ ≫
        (preservesColimitIso (tensorRight (sectionSpace p b)) F).inv =
        colimit.ι F ⟨i⟩ ▷ sectionSpace p b := by
      rw [Iso.comp_inv_eq]
      exact (ι_preservesColimitIso_hom (tensorRight (sectionSpace p b)) F ⟨i⟩).symm
    have hi : (colimit.ι F ⟨i⟩ ▷ sectionSpace p b) ≫
        (e.inv ▷ sectionSpace p b) = (discreteNerveVertex I i) ▷ sectionSpace p b := by
      rw [← comp_whiskerRight]; congr 1; exact discreteNerveIsoCoproduct_inv_comp_ι I i
    have hi' : (discreteNerveVertex I i ▷ P) ≫ (e.hom ▷ P) = (colimit.ι F ⟨i⟩ ▷ P) := by
      rw [← comp_whiskerRight]; congr 1
      rw [← discreteNerveIsoCoproduct_inv_comp_ι I i, Category.assoc, e.inv_hom_id, Category.comp_id]
    have hHom : (colimit.ι F ⟨i⟩ ▷ P) ≫ (preservesColimitIso (tensorRight P) F).hom =
        colimit.ι (F ⋙ tensorRight P) ⟨i⟩ :=
      ι_preservesColimitIso_hom (tensorRight P) F ⟨i⟩
    rw [← Category.assoc (colimit.ι (F ⋙ tensorRight (sectionSpace p b)) ⟨i⟩), hInv,
      ← Category.assoc (colimit.ι F ⟨i⟩ ▷ sectionSpace p b), hi]
    rw [← Category.assoc (discreteNerveVertex I i ▷ sectionSpace p b),
      ← whisker_exchange (discreteNerveVertex I i) toProd,
      Category.assoc ((Δ[0] : SSet.{v}) ◁ toProd),
      ← Category.assoc (discreteNerveVertex I i ▷ P), hi',
      ← Category.assoc (colimit.ι F ⟨i⟩ ▷ P), hHom, colimit.ι_desc]
    rw [← sectionSpaceHomEquiv_comp_parameter, Pi.lift_comp_π,
      ← Category.id_comp (sectionSpaceRestriction (discreteNerveVertex I i) p b),
      sectionSpaceHomEquiv_comp_restriction,
      ← Category.assoc (colimit.ι (F ⋙ tensorRight (sectionSpace p b)) ⟨i⟩), hInv,
      ← Category.assoc (colimit.ι F ⟨i⟩ ▷ sectionSpace p b), hi]
  · apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_comp_restriction]
    dsimp only [fromProd]
    rw [Equiv.apply_symm_apply]
    have hi : (discreteNerveVertex I i ▷ P) ≫ (e.hom ▷ P) = (colimit.ι F ⟨i⟩ ▷ P) := by
      rw [← comp_whiskerRight]
      congr 1
      rw [← discreteNerveIsoCoproduct_inv_comp_ι I i, Category.assoc, e.inv_hom_id, Category.comp_id]
    have hHom : (colimit.ι F ⟨i⟩ ▷ P) ≫ (preservesColimitIso (tensorRight P) F).hom =
        colimit.ι (F ⋙ tensorRight P) ⟨i⟩ :=
      ι_preservesColimitIso_hom (tensorRight P) F ⟨i⟩
    rw [← Category.assoc, hi, ← Category.assoc, hHom, colimit.ι_desc]

private theorem sectionSpace_discreteNerveIso_hom_π {I : Type v} {E S : SSet.{v}} (p : E ⟶ S)
    (b : nerve (Discrete I) ⟶ S) (i : I) :
    (sectionSpace_discreteNerveIso p b).hom ≫
        Pi.π (fun j : I ↦ sectionSpace p (discreteNerveVertex I j ≫ b)) i =
      sectionSpaceRestriction (discreteNerveVertex I i) p b := by
  dsimp only [sectionSpace_discreteNerveIso]
  exact Pi.lift_comp_π _ i

@[reassoc]
private theorem piMapIso_hom_π {C : Type*} [Category C] {I : Type*} {F G : I → C}
    [HasProductsOfShape I C] (e : ∀ i, F i ≅ G i) (i : I) :
    (Limits.Pi.mapIso e).hom ≫ Limits.Pi.π G i = Limits.Pi.π F i ≫ (e i).hom := by
  simp [Limits.Pi.mapIso]

/-- **Strict products of Kan complexes are products in `spaces`.** -/
theorem isLimitDiagram_strictKanCone_product {I : Type v} (A : I → SSet.{v})
    (hA : ∀ i, (A i).KanComplex) :
    have hF : ∀ x : ProductConePoset I, ((strictProductPosetDiagram A).obj x).KanComplex := fun x ↦ by
      cases x with
      | none => exact kanComplex_pi A hA
      | some i => exact hA i
    IsLimitDiagram (strictKanCone (nerveLeftCone (productConeInPoset I))
      (strictProductPosetDiagram A) hF) := by
  intro hF
  rw [isLimitDiagram_strictKanCone_iff]
  let H := strictProductPosetDiagram A
  let κ := nerveLeftCone (productConeInPoset I)
  let p := relativeNerveProjection H
  have hp : leftFibrations p := leftFibrations_relativeNerveProjection H hF
  have hAbove : LiesAbove (none : ProductConePoset I) κ := fun _ _ _ ↦ Or.inl rfl
  let s : H.obj none ⟶ sectionSpace p κ := strictSection H none κ hAbove
  let rPt := sectionSpaceRestriction (simplicialLeftConePoint.app (nerve (Discrete I))) p κ
  let rDiag := sectionSpaceRestriction (simplicialLeftConeDiagram.app (nerve (Discrete I))) p κ
  have hPtEq : simplicialLeftConePoint.app (nerve (Discrete I)) ≫ κ =
      SSet.const (nerveEquiv.symm (none : ProductConePoset I)) := by
    rw [simplicialLeftConePoint_nerveLeftCone]; rfl
  have hrPt : HasSimplicialHomotopyInverse rPt :=
    (isLeftCofinal_of_leftAnodyne (leftAnodyneExtensions_simplicialJoinInl_point _)).hasSimplicialHomotopyInverse_restriction hp κ
  have hsPt : IsIso (s ≫ rPt) := by
    rw [strictSection_restriction]
    have hcomp : strictSection H none (simplicialLeftConePoint.app _ ≫ κ) (hAbove.comp _) ≫
        ((pointSectionSpaceIso p _).hom ≫
        (eqToIso (congrArg (fun t ↦ pullback p t) hPtEq)).hom ≫
        (relativeNerveFiberIso H none).hom) = 𝟙 (H.obj none) := by
      have hsub : ∀ (t : (Δ[0] : SSet.{v}) ⟶ nerve (ProductConePoset I))
          (ht : t = SSet.const (nerveEquiv.symm (none : ProductConePoset I)))
          (hab : LiesAbove (none : ProductConePoset I) t),
          strictSection H none t hab ≫ ((pointSectionSpaceIso p t).hom ≫
            (eqToIso (congrArg (fun u ↦ pullback p u) ht)).hom ≫
            (relativeNerveFiberIso H none).hom) = 𝟙 (H.obj none) := by
        rintro t rfl hab
        simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, ← Category.assoc]
        rw [strictSection_const_pointSectionSpaceIso, Iso.inv_hom_id]
      exact hsub _ hPtEq _
    have hIsoComp : IsIso (strictSection H none (simplicialLeftConePoint.app _ ≫ κ) (hAbove.comp _) ≫
        ((pointSectionSpaceIso p _).hom ≫
          (eqToIso (congrArg (fun t ↦ pullback p t) hPtEq)).hom ≫
          (relativeNerveFiberIso H none).hom)) := by
      rw [hcomp]; exact IsIso.id _
    exact IsIso.of_isIso_comp_right _
      ((pointSectionSpaceIso p _).hom ≫
        (eqToIso (congrArg (fun t ↦ pullback p t) hPtEq)).hom ≫
        (relativeNerveFiberIso H none).hom)
  have hs : HasSimplicialHomotopyInverse s := by
    let : (H.obj none).KanComplex := hF none
    let : (sectionSpace p κ).KanComplex := kanComplex_sectionSpace_left hp κ
    let : (sectionSpace p (simplicialLeftConePoint.app _ ≫ κ)).KanComplex :=
      kanComplex_sectionSpace_left hp _
    apply (geometric_iff_homotopyInverse s).1
    have h1 : simplicialGeometricWeakEquivalences (s ≫ rPt) :=
      simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance
    have h2 : simplicialGeometricWeakEquivalences rPt := (geometric_iff_homotopyInverse rPt).2 hrPt
    have h3 : simplicialGeometricWeakEquivalences.{v}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _ h2 h1
  have hsDiag : IsIso (s ≫ rDiag) := by
    rw [strictSection_restriction]
    let eDisc := sectionSpace_discreteNerveIso p (simplicialLeftConeDiagram.app (nerve (Discrete I)) ≫ κ)
    have hVert (i : I) : discreteNerveVertex I i ≫ simplicialLeftConeDiagram.app (nerve (Discrete I)) ≫ κ =
        SSet.const (nerveEquiv.symm (some i : ProductConePoset I)) := by
      rw [simplicialLeftConeDiagram_nerveLeftCone]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      exact ComposableArrows.ext₀ rfl
    let eCoord (i : I) :
        sectionSpace p (discreteNerveVertex I i ≫ simplicialLeftConeDiagram.app (nerve (Discrete I)) ≫ κ) ≅ A i :=
      pointSectionSpaceIso p _ ≪≫
        eqToIso (congrArg (fun t ↦ pullback p t) (hVert i)) ≪≫
        relativeNerveFiberIso H (some i)
    let eProd : sectionSpace p (simplicialLeftConeDiagram.app (nerve (Discrete I)) ≫ κ) ≅ ∏ᶜ A :=
      eDisc ≪≫ Limits.Pi.mapIso eCoord
    have hId : strictSection H none (simplicialLeftConeDiagram.app (nerve (Discrete I)) ≫ κ) (hAbove.comp _) ≫ eProd.hom =
        𝟙 (∏ᶜ A) := by
      apply Pi.hom_ext
      intro i
      rw [Category.assoc]
      change (strictSection H none (simplicialLeftConeDiagram.app _ ≫ κ) (hAbove.comp _) ≫
          eProd.hom) ≫ Pi.π A i = 𝟙 (∏ᶜ A) ≫ Pi.π A i
      rw [Category.id_comp, Category.assoc]
      dsimp only [eProd]
      rw [Iso.trans_hom, Category.assoc, piMapIso_hom_π eCoord i, ← Category.assoc eDisc.hom,
        sectionSpace_discreteNerveIso_hom_π, ← Category.assoc, strictSection_restriction]
      have hFactor : strictSection H none
          (discreteNerveVertex I i ≫ simplicialLeftConeDiagram.app (nerve (Discrete I)) ≫ κ)
          ((hAbove.comp _).comp _) =
          Pi.π A i ≫ strictSection H (some i)
            (discreteNerveVertex I i ≫ simplicialLeftConeDiagram.app (nerve (Discrete I)) ≫ κ)
            (fun d x j ↦ by
              have hx := ConcreteCategory.congr_hom (congr_app (hVert i) d) x
              change ((discreteNerveVertex I i ≫
                simplicialLeftConeDiagram.app (nerve (Discrete I)) ≫ κ).app d x) =
                (SSet.const (nerveEquiv.symm (some i : ProductConePoset I))).app d x at hx
              rw [hx]
              exact Or.inr rfl) :=
        (map_strictSection H (Or.inl rfl : (none : ProductConePoset I) ≤ some i) _ _).symm
      rw [hFactor, Category.assoc]
      have hStep : ∀ (t : (Δ[0] : SSet.{v}) ⟶ nerve (ProductConePoset I))
          (ht : t = SSet.const (nerveEquiv.symm (some i : ProductConePoset I)))
          (hab : LiesAbove (some i : ProductConePoset I) t),
          strictSection H (some i) t hab ≫
            ((pointSectionSpaceIso p t).hom ≫
              (eqToIso (congrArg (fun u ↦ pullback p u) ht)).hom ≫
              (relativeNerveFiberIso H (some i)).hom) = 𝟙 (A i) := by
        rintro t rfl hab
        simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, ← Category.assoc]
        rw [strictSection_const_pointSectionSpaceIso, Iso.inv_hom_id]
        rfl
      exact (congrArg (Pi.π A i ≫ ·) (hStep _ (hVert i) _)).trans (Category.comp_id _)
    have hIsoComp : IsIso (strictSection H none (simplicialLeftConeDiagram.app _ ≫ κ)
        (hAbove.comp _) ≫ eProd.hom) := by
      rw [hId]; exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ eProd.hom
  let : (H.obj none).KanComplex := hF none
  let : (sectionSpace p κ).KanComplex := kanComplex_sectionSpace_left hp κ
  let : (sectionSpace p (simplicialLeftConeDiagram.app _ ≫ κ)).KanComplex :=
    kanComplex_sectionSpace_left hp _
  apply (geometric_iff_homotopyInverse rDiag).1
  have h1 : simplicialGeometricWeakEquivalences (s ≫ rDiag) :=
    simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance
  have h2 : simplicialGeometricWeakEquivalences s := (geometric_iff_homotopyInverse s).2 hs
  have h3 : simplicialGeometricWeakEquivalences.{v}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
  exact simplicialGeometricWeakEquivalences.of_precomp _ _ h2 h1

/-! ### Small products in `largeCatInfinity.{u}` -/

private theorem invStruct_of_edge_eq {X : SSet.{v}} {x₀ x₁ y₀ y₁ : X _⦋0⦌}
    {e : Edge x₀ x₁} {e' : Edge y₀ y₁} (h : e.edge = e'.edge) :
    Nonempty e'.InvStruct → Nonempty e.InvStruct := by
  rcases e with ⟨edge, rfl, rfl⟩
  rcases e' with ⟨edge', rfl, rfl⟩
  dsimp only at h
  subst h
  exact id

private theorem mem_equivalenceCore_pi_iff {I : Type v} (C : I → SSet.{v})
    (hC : ∀ i, (C i).Quasicategory) {d : SimplexCategoryᵒᵖ} (σ : (∏ᶜ C).obj d) :
    σ ∈ (equivalenceCore (∏ᶜ C)).obj d ↔
      ∀ i : I, (Pi.π C i).app d σ ∈ (equivalenceCore (C i)).obj d := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors hC
  constructor
  · intro h i
    exact ((equivalenceCoreMap (Pi.π C i)).app d ⟨σ, h⟩).2
  · intro h e
    let ed := Edge.mk' ((∏ᶜ C).map e.op σ)
    have hInv : ∀ i : I, Nonempty (ed.map (Pi.π C i)).InvStruct := fun i ↦ by
      have hi : Nonempty (Edge.mk' ((C i).map e.op ((Pi.π C i).app d σ))).InvStruct := h i e
      have hNat : (ed.map (Pi.π C i)).edge = (Edge.mk' ((C i).map e.op ((Pi.π C i).app d σ))).edge := by
        cases d; exact NatTrans.naturality_apply (Pi.π C i) e.op σ
      exact invStruct_of_edge_eq hNat hi
    let invS : ∀ i : I, (ed.map (Pi.π C i)).InvStruct := fun i ↦ Classical.choice (hInv i)
    let evIso (m : ℕ) : (∏ᶜ C) _⦋m⦌ ≅ (∀ i : I, C i _⦋m⦌) :=
      PreservesProduct.iso ((evaluation SimplexCategoryᵒᵖ (Type v)).obj (op ⦋m⦌)) C ≪≫
        Types.productIso (fun i ↦ C i _⦋m⦌)
    let mkSimplex {m : ℕ} (f : ∀ i : I, (C i) _⦋m⦌) : (∏ᶜ C) _⦋m⦌ :=
      (evIso m).inv f
    have hEvApp {m : ℕ} (x : (∏ᶜ C) _⦋m⦌) (i : I) :
        (evIso m).hom x i = (Pi.π C i).app (op ⦋m⦌) x := by
      dsimp only [evIso, Iso.trans_hom, PreservesProduct.iso]
      exact ConcreteCategory.congr_hom
        (piComparison_comp_π ((evaluation SimplexCategoryᵒᵖ (Type v)).obj (op ⦋m⦌)) C i) x
    have hPiMk {m : ℕ} (f : ∀ i : I, (C i) _⦋m⦌) (i : I) :
        (Pi.π C i).app (op ⦋m⦌) (mkSimplex f) = f i := by
      rw [← hEvApp]
      change ((evIso m).inv ≫ (evIso m).hom) f i = f i
      rw [Iso.inv_hom_id]; rfl
    have hExt {m : ℕ} {x y : (∏ᶜ C) _⦋m⦌}
        (hxy : ∀ i : I, (Pi.π C i).app (op ⦋m⦌) x = (Pi.π C i).app (op ⦋m⦌) y) : x = y := by
      apply (evIso m).toEquiv.injective
      funext i
      rw [Iso.toEquiv_fun, hEvApp, hEvApp]
      exact hxy i
    have hPiDelta {m : ℕ} (k : Fin (m + 2)) (i : I) (x : (∏ᶜ C) _⦋m + 1⦌) :
        (Pi.π C i).app (op ⦋m⦌) ((∏ᶜ C).δ k x) = (C i).δ k ((Pi.π C i).app (op ⦋m + 1⦌) x) :=
      NatTrans.naturality_apply (Pi.π C i) (SimplexCategory.δ k).op x
    let invEdge : Edge ((∏ᶜ C).δ 0 ed.edge) ((∏ᶜ C).δ 1 ed.edge) :=
      Edge.mk (mkSimplex fun i ↦ (invS i).inv.edge)
        (hExt fun i ↦ by
          rw [hPiDelta, hPiMk]; exact (invS i).inv.src_eq)
        (hExt fun i ↦ by
          rw [hPiDelta, hPiMk]; exact (invS i).inv.tgt_eq)
    have hInvProd : Nonempty ed.InvStruct :=
      ⟨⟨invEdge,
        Edge.CompStruct.mk (mkSimplex fun i ↦ (invS i).homInvId.simplex)
          (hExt fun i ↦ by
            rw [hPiDelta, hPiMk]; exact (invS i).homInvId.d₂)
          (hExt fun i ↦ by
            rw [hPiDelta, hPiMk]
            change (C i).δ 0 (invS i).homInvId.simplex = (Pi.π C i).app (op ⦋1⦌) (mkSimplex fun j ↦ (invS j).inv.edge)
            rw [hPiMk]; exact (invS i).homInvId.d₀)
          (hExt fun i ↦ by
            rw [hPiDelta, hPiMk]
            exact (invS i).homInvId.d₁.trans
              (NatTrans.naturality_apply (Pi.π C i) (SimplexCategory.σ (0 : Fin 1)).op _).symm),
        Edge.CompStruct.mk (mkSimplex fun i ↦ (invS i).invHomId.simplex)
          (hExt fun i ↦ by
            rw [hPiDelta, hPiMk]
            change (C i).δ 2 (invS i).invHomId.simplex = (Pi.π C i).app (op ⦋1⦌) (mkSimplex fun j ↦ (invS j).inv.edge)
            rw [hPiMk]; exact (invS i).invHomId.d₂)
          (hExt fun i ↦ by
            rw [hPiDelta, hPiMk]; exact (invS i).invHomId.d₀)
          (hExt fun i ↦ by
            rw [hPiDelta, hPiMk]
            exact (invS i).invHomId.d₁.trans
              (NatTrans.naturality_apply (Pi.π C i) (SimplexCategory.σ (0 : Fin 1)).op _).symm)⟩⟩
    exact hInvProd

private theorem catInfinity_eHomWhiskerLeft_homInclusion {C D E : SmallQuasicategory.{u}}
    (f : D.1 ⟶ E.1) :
    eHomWhiskerLeft SSet.{u + 1}
        (show ForgetEnrichment SSet.{u + 1} catInfinitySimplicial.{u} from C)
        ((eHomEquiv SSet.{u + 1}).symm (catInfinity.homPointEquiv D E f)) ≫
      catInfinity.homInclusion C E =
      catInfinity.homInclusion C D ≫
        (ihom (catInfinity.lift C)).map ((SSet.uliftFunctor.{u + 1, u}).map f) := by
  change ((ρ_ _).inv ≫ (_ ◁ catInfinity.homPointEquiv D E f) ≫ eComp SSet.{u + 1} C D E) ≫
      catInfinity.homInclusion C E = _
  rw [Category.assoc, Category.assoc, catInfinity.eComp_homInclusion,
    ← Category.assoc (_ ◁ _), ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.id_comp, catInfinity.homPointEquiv_homInclusion]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
    MonoidalClosed.comp_eq, uncurry_curry, compTranspose_eq]
  have hRHS : uncurry ((ihom (catInfinity.lift C)).map ((SSet.uliftFunctor.{u + 1, u}).map f)) =
      (ihom.ev (catInfinity.lift C)).app (catInfinity.lift D) ≫
        (SSet.uliftFunctor.{u + 1, u}).map f := by
    rw [uncurry_eq]
    exact (ihom.ev (catInfinity.lift C)).naturality ((SSet.uliftFunctor.{u + 1, u}).map f)
  rw [hRHS, tensorHom_def, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [← uncurry_eq, curry', uncurry_curry]
  rw [associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← Category.assoc (catInfinity.lift C ◁ _),
    ← MonoidalCategory.rightUnitor_tensor_inv,
    rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  exact Category.assoc _ _ _

def equivalenceCorePiIso {I : Type v} (H : I → SSet.{v})
    (hH : ∀ i, (H i).Quasicategory) :
    (equivalenceCore (∏ᶜ H) : SSet.{v}) ≅ ∏ᶜ (fun i ↦ (equivalenceCore (H i) : SSet.{v})) := by
  let G : I → SSet.{v} := fun i ↦ (equivalenceCore (H i) : SSet.{v})
  let toP : (equivalenceCore (∏ᶜ H) : SSet.{v}) ⟶ ∏ᶜ G :=
    Pi.lift (fun i ↦ equivalenceCoreMap (Pi.π H i))
  let fromP : (∏ᶜ G) ⟶ (equivalenceCore (∏ᶜ H) : SSet.{v}) :=
    Subcomplex.lift (Limits.Pi.map (fun i ↦ (equivalenceCore (H i)).ι)) (by
      rintro d _ ⟨x, rfl⟩
      rw [mem_equivalenceCore_pi_iff H hH]
      intro i
      have hpi := ConcreteCategory.congr_hom (congr_app (Limits.Pi.map_π
        (fun j ↦ (equivalenceCore (H j)).ι) i) d) x
      change (Limits.Pi.π H i).app d ((Limits.Pi.map (fun j ↦ (equivalenceCore (H j)).ι)).app d x) =
        (equivalenceCore (H i)).ι.app d ((Limits.Pi.π G i).app d x) at hpi
      rw [hpi]
      exact ((Limits.Pi.π G i).app d x).property)
  refine ⟨toP, fromP, ?_, ?_⟩
  · apply (cancel_mono (equivalenceCore _).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    apply Limits.Pi.hom_ext; intro i
    rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, Limits.Pi.lift_comp_π, equivalenceCoreMap_ι]
  · apply Limits.Pi.hom_ext; intro i
    rw [Category.assoc, Limits.Pi.lift_comp_π, Category.id_comp]
    apply (cancel_mono (equivalenceCore _).ι).1
    rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc, Subcomplex.lift_ι, Limits.Pi.map_π]

private theorem equivalenceCorePiIso_hom_π {I : Type v} (H : I → SSet.{v})
    (hH : ∀ i, (H i).Quasicategory) (i : I) :
    (equivalenceCorePiIso H hH).hom ≫
        Limits.Pi.π (fun j ↦ (equivalenceCore (H j) : SSet.{v})) i =
      equivalenceCoreMap (Limits.Pi.π H i) :=
  Limits.Pi.lift_comp_π _ i

def uliftPiIso {I : Type (u + 1)} (F : I → SSet.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (∏ᶜ F) ≅
      ∏ᶜ (fun i ↦ (SSet.uliftFunctor.{u + 2, u + 1}).obj (F i)) := by
  let toP : (SSet.uliftFunctor.{u + 2, u + 1}).obj (∏ᶜ F) ⟶
      ∏ᶜ (fun i ↦ (SSet.uliftFunctor.{u + 2, u + 1}).obj (F i)) :=
    Limits.Pi.lift (fun i ↦ (SSet.uliftFunctor.{u + 2, u + 1}).map (Limits.Pi.π F i))
  have hIso : IsIso toP := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro d
    apply (CategoryTheory.isIso_iff_bijective _).2
    let evIso1 : (∏ᶜ F).obj d ≅ ∏ᶜ (fun i ↦ (F i).obj d) :=
      PreservesProduct.iso ((evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d) F
    let evIso2 : (∏ᶜ (fun i ↦ (SSet.uliftFunctor.{u + 2, u + 1}).obj (F i))).obj d ≅
        ∏ᶜ (fun i ↦ ULift.{u + 2, u + 1} ((F i).obj d)) :=
      PreservesProduct.iso ((evaluation SimplexCategoryᵒᵖ (Type (u + 2))).obj d)
        (fun i ↦ (SSet.uliftFunctor.{u + 2, u + 1}).obj (F i))
    let eL : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (∏ᶜ F)).obj d ≃ ∀ i, (F i).obj d :=
      Equiv.ulift.{u + 2, u + 1}.trans
        (evIso1.toEquiv.trans (Types.productIso.{u + 1, u + 1} (fun i ↦ (F i).obj d)).toEquiv)
    let eR : (∏ᶜ (fun i ↦ (SSet.uliftFunctor.{u + 2, u + 1}).obj (F i))).obj d ≃
        ∀ i, ULift.{u + 2, u + 1} ((F i).obj d) :=
      evIso2.toEquiv.trans
        (Types.productIso.{u + 1, u + 2} (fun i ↦ ULift.{u + 2, u + 1} ((F i).obj d))).toEquiv
    have hFun : (fun x ↦ eR (toP.app d x)) = (fun x i ↦ ULift.up.{u + 2, u + 1} (eL x i)) := by
      funext x i
      have h1 : eR (toP.app d x) i = (Limits.Pi.π (fun j ↦ (SSet.uliftFunctor.{u + 2, u + 1}).obj (F j)) i).app d (toP.app d x) := by
        dsimp only [eR, evIso2, PreservesProduct.iso]
        exact ConcreteCategory.congr_hom
          (piComparison_comp_π ((evaluation SimplexCategoryᵒᵖ (Type (u + 2))).obj d)
            (fun j ↦ (SSet.uliftFunctor.{u + 2, u + 1}).obj (F j)) i) (toP.app d x)
      have h2 : eL x i = (Limits.Pi.π F i).app d x.down := by
        dsimp only [eL, evIso1, PreservesProduct.iso]
        exact ConcreteCategory.congr_hom
          (piComparison_comp_π ((evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d) F i) x.down
      rw [h1, h2]
      exact ConcreteCategory.congr_hom (congr_app (Limits.Pi.lift_comp_π
        (fun j ↦ (SSet.uliftFunctor.{u + 2, u + 1}).map (Limits.Pi.π F j)) i) d) x
    have hBij : Function.Bijective (fun x ↦ eR (toP.app d x)) := by
      rw [hFun]
      exact (Equiv.piCongrRight (fun _ ↦ Equiv.ulift.{u + 2, u + 1}.symm)).bijective.comp eL.bijective
    exact (eR.bijective.of_comp_iff' _).1 hBij
  exact asIso toP

private theorem uliftPiIso_hom_π {I : Type (u + 1)} (F : I → SSet.{u + 1}) (i : I) :
    (uliftPiIso F).hom ≫ Limits.Pi.π (fun j ↦ (SSet.uliftFunctor.{u + 2, u + 1}).obj (F j)) i =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (Limits.Pi.π F i) := by
  exact Limits.Pi.lift_comp_π (fun j ↦ (SSet.uliftFunctor.{u + 2, u + 1}).map (Limits.Pi.π F j)) i

/-- In `catInfinitySimplicial.{u + 1}`, mapping into a product of quasicategories indexed by
`I : Type (u + 1)` is canonically isomorphic to the product of the enriched mapping Kan
complexes, commuting with enriched postcomposition along the strict projections. -/
def catInfinityProductHomIso {I : Type (u + 1)} (C : I → SmallQuasicategory.{u + 1})
    (Y : SmallQuasicategory.{u + 1}) :
    let P : SmallQuasicategory.{u + 1} :=
      ⟨∏ᶜ (fun i ↦ (C i).1), quasicategory_pi_of_factors (fun i ↦ (C i).2)⟩
    (Y ⟶[SSet.{u + 2}] P) ≅ ∏ᶜ (fun i : I ↦ Y ⟶[SSet.{u + 2}] C i) := by
  intro P
  let : PreservesLimits (ihom Y.1) := (ihom.adjunction Y.1).rightAdjoint_preservesLimits
  have hQ : ∀ i, ((ihom Y.1).obj (C i).1).Quasicategory := fun i ↦ by
    let := (C i).2; exact quasicategory_ihom Y.1 (C i).1
  exact catInfinity.homIsoULiftEquivalenceCore Y P ≪≫
    (SSet.uliftFunctor.{u + 2, u + 1}).mapIso
      (equivalenceCoreFunctor.mapIso (PreservesProduct.iso (ihom Y.1) (fun i ↦ (C i).1)) ≪≫
        equivalenceCorePiIso (fun i ↦ (ihom Y.1).obj (C i).1) hQ) ≪≫
    uliftPiIso (fun i ↦ (equivalenceCore ((ihom Y.1).obj (C i).1) : SSet.{u + 1})) ≪≫
    Limits.Pi.mapIso (fun i ↦ (catInfinity.homIsoULiftEquivalenceCore Y (C i)).symm)

theorem catInfinityProductHomIso_hom_π {I : Type (u + 1)} (C : I → SmallQuasicategory.{u + 1})
    (Y : SmallQuasicategory.{u + 1}) (i : I) :
    let P : SmallQuasicategory.{u + 1} :=
      ⟨∏ᶜ (fun j ↦ (C j).1), quasicategory_pi_of_factors (fun j ↦ (C j).2)⟩
    (catInfinityProductHomIso C Y).hom ≫ Pi.π (fun j ↦ Y ⟶[SSet.{u + 2}] C j) i =
      eHomWhiskerLeft SSet.{u + 2}
        (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from Y)
        ((eHomEquiv SSet.{u + 2}).symm
          (catInfinity.homPointEquiv P (C i) (Pi.π (fun j ↦ (C j).1) i))) := by
  intro P
  apply (cancel_mono (catInfinity.homInclusion Y (C i))).1
  rw [catInfinity_eHomWhiskerLeft_homInclusion]
  let : PreservesLimits (ihom Y.1) := (ihom.adjunction Y.1).rightAdjoint_preservesLimits
  have hQ : ∀ j, ((ihom Y.1).obj (C j).1).Quasicategory := fun j ↦ by
    let := (C j).2; exact quasicategory_ihom Y.1 (C j).1
  change (((catInfinity.homIsoULiftEquivalenceCore Y P).hom ≫
    (SSet.uliftFunctor.{u + 2, u + 1}).map
      ((equivalenceCoreFunctor.mapIso (PreservesProduct.iso (ihom Y.1) (fun j ↦ (C j).1))).hom ≫
        (equivalenceCorePiIso (fun j ↦ (ihom Y.1).obj (C j).1) hQ).hom) ≫
    (uliftPiIso (fun j ↦ (equivalenceCore ((ihom Y.1).obj (C j).1) : SSet.{u + 1}))).hom ≫
    (Limits.Pi.mapIso (fun j ↦ (catInfinity.homIsoULiftEquivalenceCore Y (C j)).symm)).hom) ≫
    Pi.π (fun j ↦ Y ⟶[SSet.{u + 2}] C j) i) ≫ catInfinity.homInclusion Y (C i) = _
  simp only [Category.assoc]
  rw [piMapIso_hom_π_assoc]
  rw [← Category.assoc (uliftPiIso _).hom, uliftPiIso_hom_π, ← Functor.map_comp_assoc]
  have hInner : ((equivalenceCoreFunctor.mapIso
      (PreservesProduct.iso (ihom Y.1) (fun j ↦ (C j).1))).hom ≫
      (equivalenceCorePiIso (fun j ↦ (ihom Y.1).obj (C j).1) hQ).hom) ≫
      Limits.Pi.π (fun j ↦ (equivalenceCore ((ihom Y.1).obj (C j).1) : SSet.{u + 1})) i =
      equivalenceCoreMap ((ihom Y.1).map (Pi.π (fun j ↦ (C j).1) i)) := by
    rw [Category.assoc, equivalenceCorePiIso_hom_π]
    apply (cancel_mono (equivalenceCore ((ihom Y.1).obj (C i).1)).ι).1
    change (equivalenceCoreMap (piComparison (ihom Y.1) (fun j ↦ (C j).1)) ≫
      equivalenceCoreMap (Pi.π _ i)) ≫ (equivalenceCore _).ι = _
    rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc, equivalenceCoreMap_ι,
      Category.assoc, piComparison_comp_π, equivalenceCoreMap_ι]
  rw [hInner]
  have hComm : (SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCoreMap ((ihom Y.1).map (Pi.π (fun j ↦ (C j).1) i))) ≫
      (catInfinity.homIsoULiftEquivalenceCore Y (C i)).inv ≫ catInfinity.homInclusion Y (C i) =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom Y.1).obj P.1)).ι ≫
        simplicialULiftExpComparison.{u + 1, u + 2} Y.1 P.1 ≫
        (ihom (catInfinity.lift Y)).map ((SSet.uliftFunctor.{u + 2, u + 1}).map (Pi.π (fun j ↦ (C j).1) i)) := by
    have hInv : (catInfinity.homIsoULiftEquivalenceCore Y (C i)).inv ≫ catInfinity.homInclusion Y (C i) =
        (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom Y.1).obj (C i).1)).ι ≫
          simplicialULiftExpComparison.{u + 1, u + 2} Y.1 (C i).1 := by
      rw [Iso.inv_comp_eq, catInfinity.homIsoULiftEquivalenceCore_hom_comp]
    rw [hInv, ← Category.assoc, ← Functor.map_comp, equivalenceCoreMap_ι, Functor.map_comp,
      Category.assoc]
    congr 1
    apply uncurry_injective
    have hNat : Y.1 ◁ (ihom Y.1).map (Pi.π (fun j ↦ (C j).1) i) ≫ (ihom.ev Y.1).app (C i).1 =
        (ihom.ev Y.1).app P.1 ≫ Pi.π (fun j ↦ (C j).1) i :=
      (ihom.ev Y.1).naturality (Pi.π (fun j ↦ (C j).1) i)
    rw [uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry,
      Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp, hNat, Functor.map_comp,
      ← Category.assoc]
    rw [uncurry_natural_left]
    have hEv : uncurry ((ihom (catInfinity.lift Y)).map
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (Pi.π (fun j ↦ (C j).1) i))) =
        (ihom.ev (catInfinity.lift Y)).app (catInfinity.lift P) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (Pi.π (fun j ↦ (C j).1) i) := by
      rw [uncurry_eq]
      exact (ihom.ev (catInfinity.lift Y)).naturality _
    rw [hEv, ← Category.assoc, ← uncurry_eq, simplicialULiftExpComparison, uncurry_curry]
  rw [Iso.symm_hom, hComm, ← Category.assoc, ← Category.assoc,
    Category.assoc (catInfinity.homIsoULiftEquivalenceCore Y P).hom,
    catInfinity.homIsoULiftEquivalenceCore_hom_comp]

/-- The ordinary functor `ProductConePoset I ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}`
associated to a family `C : I → SmallQuasicategory.{u + 1}` (`I : Type (u + 1)`). -/
def largeCatInfinityProductFunctor {I : Type (u + 1)} (C : I → SmallQuasicategory.{u + 1}) :
    ProductConePoset I ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} where
  obj
    | none => ⟨∏ᶜ (fun i ↦ (C i).1), quasicategory_pi_of_factors (fun i ↦ (C i).2)⟩
    | some i => C i
  map {x y} f :=
    match x, y, f with
    | none, none, _ => 𝟙 _
    | none, some i, _ =>
        (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv _ (C i) (Pi.π (fun j ↦ (C j).1) i))
    | some i, some j, h =>
        eqToHom (congrArg C (productConePoset_some_eq (leOfHom h)))
    | some _, none, h => (productConePoset_not_some_le_none (leOfHom h)).elim
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    cases x with
    | none =>
      cases y with
      | none => cases z <;> simp
      | some i =>
        cases z with
        | none => exact (productConePoset_not_some_le_none (leOfHom g)).elim
        | some j =>
          have hij := productConePoset_some_eq (leOfHom g)
          subst hij; simp
    | some i =>
      cases y with
      | none => exact (productConePoset_not_some_le_none (leOfHom f)).elim
      | some j =>
        cases z with
        | none => exact (productConePoset_not_some_le_none (leOfHom g)).elim
        | some k =>
          have hij := productConePoset_some_eq (leOfHom f)
          have hjk := productConePoset_some_eq (leOfHom g)
          subst hij; subst hjk; simp

def optionULiftDownFunctor (I : Type (u + 1)) :
    ProductConePoset (ULift.{u + 2} I) ⥤ ProductConePoset I :=
  Monotone.functor (f := Option.map ULift.down) fun _ _ h ↦ by
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The explicit strict product left cone in `largeCatInfinity.{u}` for a family
`C : I → SmallQuasicategory.{u + 1}` (`I : Type (u + 1)`). -/
def largeCatInfinityProductCone {I : Type (u + 1)} (C : I → SmallQuasicategory.{u + 1}) :
    simplicialLeftCone (nerve (Discrete (ULift.{u + 2} I))) ⟶ largeCatInfinity.{u} :=
  let F := optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C
  nerveLeftCone (productConeInPoset (ULift.{u + 2} I)) ≫ nerveMap F ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})

/-- The strict product cone in `largeCatInfinity.{u}` is a limit diagram. -/
theorem isLimitDiagram_largeCatInfinityProductCone {I : Type (u + 1)}
    (C : I → SmallQuasicategory.{u + 1}) :
    IsLimitDiagram (largeCatInfinityProductCone C) := by
  let F := optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C
  apply isLimitDiagram_strictCoherentCone_of_strictKanCone (B := catInfinitySimplicial.{u + 1})
    (fun x y ↦ catInfinity.kanComplex_hom x y) F
    (nerveLeftCone (productConeInPoset (ULift.{u + 2} I)))
  intro Y
  let A : ULift.{u + 2} I → SSet.{u + 2} := fun i ↦ (Y ⟶[SSet.{u + 2}] C i.down)
  have hA : ∀ i, (A i).KanComplex := fun i ↦ catInfinity.kanComplex_hom Y (C i.down)
  let hProd : ∀ x : ProductConePoset (ULift.{u + 2} I),
      ((strictProductPosetDiagram A).obj x).KanComplex := fun x ↦ by
    cases x with
    | none => exact kanComplex_pi A hA
    | some i => exact hA i
  have hNat : enrichedDiagramHomFunctor catInfinitySimplicial.{u + 1} F Y ≅ strictProductPosetDiagram A := by
    let eULift : (∏ᶜ fun i : I ↦ Y ⟶[SSet.{u + 2}] C i) ≅ ∏ᶜ A :=
      { hom := Pi.lift (fun i ↦ Pi.π _ i.down)
        inv := Pi.lift (fun i ↦ Pi.π _ (ULift.up i))
        hom_inv_id := by apply Pi.hom_ext; intro i; simp
        inv_hom_id := by apply Pi.hom_ext; intro i; simp }
    refine NatIso.ofComponents (fun x ↦ match x with
      | none => catInfinityProductHomIso C Y ≪≫ eULift
      | some _ => Iso.refl _) ?_
    intro x y f
    cases x with
    | none =>
      cases y with
      | none =>
        have hf : f = 𝟙 none := Subsingleton.elim _ _
        subst hf; simp
      | some i =>
        dsimp only [strictProductPosetDiagram, enrichedDiagramHomFunctor, eULift]
        simp only [Iso.trans_hom, Iso.refl_hom, Category.comp_id, Category.assoc, Pi.lift_comp_π]
        exact (catInfinityProductHomIso_hom_π C Y i.down).symm
    | some i =>
      cases y with
      | none => exact (productConePoset_not_some_le_none (leOfHom f)).elim
      | some j =>
        have hij := productConePoset_some_eq (leOfHom f)
        subst hij
        have hf : f = 𝟙 (some i) := Subsingleton.elim _ _
        subst hf; simp
  rw [isLimitDiagram_strictKanCone_iff]
  have hBase := (isLimitDiagram_strictKanCone_iff (nerveLeftCone (productConeInPoset (ULift.{u + 2} I)))
    (strictProductPosetDiagram A) hProd).1 (isLimitDiagram_strictKanCone_product A hA)
  let eRel : Over.mk (relativeNerveProjection (enrichedDiagramHomFunctor catInfinitySimplicial.{u + 1} F Y)) ≅
      Over.mk (relativeNerveProjection (strictProductPosetDiagram A)) :=
    Over.isoMk
      { hom := relativeNerveMap hNat.hom
        inv := relativeNerveMap hNat.inv
        hom_inv_id := by
          ext d x
          refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
          change (x.value j ≫ hNat.hom.app _) ≫ hNat.inv.app _ = x.value j
          rw [Category.assoc, hNat.hom_inv_id_app, Category.comp_id]
        inv_hom_id := by
          ext d x
          refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
          change (x.value j ≫ hNat.inv.app _) ≫ hNat.hom.app _ = x.value j
          rw [Category.assoc, hNat.inv_hom_id_app, Category.comp_id] }
      (relativeNerveMap_projection hNat.hom)
  exact ((LeftFibrationCovariantZigzag.of_iso eRel
    (leftFibrations_relativeNerveProjection (strictProductPosetDiagram A) hProd)).sectionRestriction_iff
    (nerveLeftCone (productConeInPoset (ULift.{u + 2} I)))
    (simplicialLeftConeDiagram.app _)).2 hBase

/-- The base of `largeCatInfinityProductCone C` is the discrete diagram of the factors `C`. -/
theorem largeCatInfinityProductCone_diagram {I : Type (u + 1)}
    (C : I → SmallQuasicategory.{u + 1}) :
    simplicialLeftConeDiagram.app (nerve (Discrete (ULift.{u + 2} I))) ≫
        largeCatInfinityProductCone C =
      discreteDiagram (fun i : ULift.{u + 2} I ↦ catInfinity.vertexEquiv.symm (C i.down)) := by
  let J := ULift.{u + 2} I
  apply (cancel_epi (discreteNerveIsoCoproduct J).inv).1
  apply Sigma.hom_ext
  intro j
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc (Sigma.ι _ j),
    discreteNerveIsoCoproduct_inv_comp_ι, discreteNerveVertex_comp_discreteDiagram]
  dsimp only [largeCatInfinityProductCone]
  rw [Category.assoc (discreteNerveVertex J j), ← Category.assoc (simplicialLeftConeDiagram.app _),
    simplicialLeftConeDiagram_nerveLeftCone]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply catInfinity.vertexEquiv.injective
  rw [Equiv.apply_symm_apply]
  rw [SSet.yonedaEquiv_comp]
  exact (coherentNerveVertexEquiv_eval _).trans
    (ordinaryChainSimplex_obj ((nerveMap (optionULiftDownFunctor I ⋙
      largeCatInfinityProductFunctor C)).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)

/-- The apex of `largeCatInfinityProductCone C` is the strict product `∏ᶜ C`. -/
theorem largeCatInfinityProductCone_point {I : Type (u + 1)}
    (C : I → SmallQuasicategory.{u + 1}) :
    simplicialLeftConePoint.app (nerve (Discrete (ULift.{u + 2} I))) ≫
        largeCatInfinityProductCone C =
      SSet.yonedaEquiv.symm (catInfinity.vertexEquiv.symm
        ⟨∏ᶜ (fun i ↦ (C i).1), quasicategory_pi_of_factors (fun i ↦ (C i).2)⟩) := by
  dsimp only [largeCatInfinityProductCone]
  rw [← Category.assoc, ← Category.assoc, simplicialLeftConePoint_nerveLeftCone]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply catInfinity.vertexEquiv.injective
  rw [Equiv.apply_symm_apply]
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  exact (coherentNerveVertexEquiv_eval _).trans
    (ordinaryChainSimplex_obj ((nerveMap (optionULiftDownFunctor I ⋙
      largeCatInfinityProductFunctor C)).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)

/-- Every cone edge of `largeCatInfinityProductCone C` represents the corresponding strict
projection `Pi.π _ i` in `largeCatInfinity.{u}`. -/
theorem largeCatInfinityProductCone_edge {I : Type (u + 1)}
    (C : I → SmallQuasicategory.{u + 1}) (k : (nerve (Discrete (ULift.{u + 2} I))) _⦋0⦌) :
    let P : SmallQuasicategory.{u + 1} :=
      ⟨∏ᶜ (fun j ↦ (C j).1), quasicategory_pi_of_factors (fun j ↦ (C j).2)⟩
    leftConeEdge (largeCatInfinityProductCone C) k =
      ((catInfinity.edgeEquiv P (C (k.obj 0).as.down)).symm
        (Pi.π (fun j ↦ (C j).1) (k.obj 0).as.down)).val := by
  intro P
  let J := ULift.{u + 2} I
  let i : J := (k.obj 0).as
  let F := optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C
  have hk : SSet.yonedaEquiv.symm k = discreteNerveVertex J i := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact ComposableArrows.ext₀ rfl
  let arr : ComposableArrows (ProductConePoset J) 1 :=
    ComposableArrows.mk₁ (homOfLE (Or.inl rfl : (none : ProductConePoset J) ≤ some i))
  let cEdge : (Δ[1] : SSet.{u + 2}) ⟶ nerve (ProductConePoset J) :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ discreteNerveVertex J i) ≫
      nerveLeftCone (productConeInPoset J)
  have hCone : cEdge = SSet.yonedaEquiv.symm arr := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin (C := ProductConePoset J)
    funext t
    fin_cases t
    · have hL : stdSimplex.δ (1 : Fin 2) ≫ cEdge = nervePoint (none : ProductConePoset J) := by
        dsimp only [cEdge]
        rw [← Category.assoc, ← Category.assoc, stdSimplex_δ_one_joinStdIso_inv,
          simplicialJoinInl_naturality, Category.id_comp]
        exact simplicialLeftConePoint_nerveLeftCone (productConeInPoset J)
      have h0' := congrArg (fun m : (Δ[0] : SSet.{u + 2}) ⟶ nerve (ProductConePoset J) ↦
        (SSet.yonedaEquiv m).obj 0) hL
      have hNat : ((nerve (ProductConePoset J)).map (SimplexCategory.δ (1 : Fin 2)).op
          (SSet.yonedaEquiv cEdge)) = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ cEdge) :=
        SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) cEdge
      rw [← hNat] at h0'
      exact h0'
    · have hL : stdSimplex.δ (0 : Fin 2) ≫ cEdge = nervePoint (some i : ProductConePoset J) := by
        dsimp only [cEdge]
        rw [← Category.assoc, ← Category.assoc, stdSimplex_δ_zero_joinStdIso_inv,
          simplicialJoinInr_naturality, Category.assoc]
        change discreteNerveVertex J i ≫ simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫
          nerveLeftCone (productConeInPoset J) = _
        rw [simplicialLeftConeDiagram_nerveLeftCone]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp]
        exact ComposableArrows.ext₀ rfl
      have h1' := congrArg (fun m : (Δ[0] : SSet.{u + 2}) ⟶ nerve (ProductConePoset J) ↦
        (SSet.yonedaEquiv m).obj 0) hL
      have hNat : ((nerve (ProductConePoset J)).map (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.yonedaEquiv cEdge)) = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ cEdge) :=
        SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) cEdge
      rw [← hNat] at h1'
      exact h1'
  have hEdge : leftConeEdge (largeCatInfinityProductCone C) k =
      SSet.yonedaEquiv.symm (ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr)) := by
    have hAssoc : leftConeEdge (largeCatInfinityProductCone C) k =
        cEdge ≫ nerveMap F ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
      dsimp only [leftConeEdge, largeCatInfinityProductCone, cEdge]
      rw [hk]
      simp only [Category.assoc]
      rfl
    rw [hAssoc, hCone]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := largeCatInfinity.{u}) (n := ⦋1⦌)) _).symm
  let e : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from P) (C i.down) :=
    ⟨leftConeEdge (largeCatInfinityProductCone C) k, by
      rw [hEdge, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋1⦌) arr) ⟨⟨0⟩⟩),
    by
      rw [hEdge, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋1⦌) arr) ⟨⟨1⟩⟩)⟩
  suffices h : catInfinity.edgeEquiv P (C i.down) e = Pi.π (fun j ↦ (C j).1) i.down by
    exact (congrArg Subtype.val ((Equiv.symm_apply_eq _).2 h.symm)).symm
  apply (catInfinity.homVertexEquiv P (C i.down)).symm.injective
  rw [catInfinity.edgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply (SSet.unitHomEquiv _).symm.injective
  rw [coherentNerveEdgeEquiv_apply, Equiv.symm_apply_apply]
  have hRHS : (SSet.unitHomEquiv _).symm
      ((catInfinity.homVertexEquiv P (C i.down)).symm (Pi.π (fun j ↦ (C j).1) i.down)) =
      catInfinity.homPointEquiv P (C i.down) (Pi.π (fun j ↦ (C j).1) i.down) := by
    simp [catInfinity.homVertexEquiv]
  rw [hRHS]
  have hYEdge : SSet.yonedaEquiv e.val = ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr) := by
    change SSet.yonedaEquiv (leftConeEdge (largeCatInfinityProductCone C) k) = _
    rw [hEdge, Equiv.apply_symm_apply]
  have hMap := ordinaryChainSimplex_map ((nerveMap F).app (op ⦋1⦌) arr)
    ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ (by decide : (0 : Fin 2) ≤ 1)
  have hHomMap : RightMappingComparison.homMap (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) (SSet.yonedaEquiv e.val)
      (by rw [hYEdge]; rfl) (by rw [hYEdge]; rfl) =
      SemiCartesianMonoidalCategory.toUnit _ ≫
        catInfinity.homPointEquiv P (C i.down) (Pi.π (fun j ↦ (C j).1) i.down) := by
    have hGen : ∀ (G : EnrichedFunctor SSet.{u + 2} (cosimplicialThickening.{u + 2}.obj ⦋1⦌)
        catInfinitySimplicial.{u + 1}) (hG : G = ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr))
        (h0 : G.obj ⟨⟨0⟩⟩ = P) (h1 : G.obj ⟨⟨1⟩⟩ = C i.down),
        RightMappingComparison.homMap G h0 h1 =
          SemiCartesianMonoidalCategory.toUnit _ ≫
            catInfinity.homPointEquiv P (C i.down) (Pi.π (fun j ↦ (C j).1) i.down) := by
      rintro G rfl h0 h1
      change (ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ 𝟙 _ = _
      rw [Category.comp_id, hMap]
      have hFMap : (((nerveMap F).app (op ⦋1⦌) arr).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
          (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv P (C i.down) (Pi.π (fun j ↦ (C j).1) i.down)) :=
        rfl
      rw [hFMap, Equiv.apply_symm_apply]
    exact hGen _ hYEdge _ _
  rw [hHomMap, ← Category.assoc,
    show coherentIntervalPathIso.hom ≫ SemiCartesianMonoidalCategory.toUnit _ = 𝟙 (𝟙_ SSet.{u + 2}) from
      SemiCartesianMonoidalCategory.toUnit_unique _ _, Category.id_comp]

/-- `largeCatInfinity.{u}` admits all `u`-small products. -/
theorem admitsSmallProducts_largeCatInfinity :
    AdmitsSmallProducts.{u, u + 2} largeCatInfinity.{u} := by
  intro A _ X
  let e : A ≃ ULift.{u + 2} (ULift.{u + 1} (Shrink.{u} A)) :=
    (equivShrink.{u} A).trans (Equiv.ulift.symm.trans Equiv.ulift.symm)
  let I : Type (u + 1) := ULift.{u + 1} (Shrink.{u} A)
  let eCat : Discrete A ≌ Discrete (ULift.{u + 2} I) := Discrete.equivalence e
  let eNerve : nerve (Discrete A) ≅ nerve (Discrete (ULift.{u + 2} I)) :=
    { hom := nerveMap eCat.functor
      inv := nerveMap eCat.inverse
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
        apply nerve.ext_of_isThin (C := Discrete A)
        funext i
        exact Discrete.ext (e.symm_apply_apply (c.obj i).as)
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
        apply nerve.ext_of_isThin (C := Discrete (ULift.{u + 2} I))
        funext i
        exact Discrete.ext (e.apply_symm_apply (c.obj i).as) }
  let C : I → SmallQuasicategory.{u + 1} := fun i ↦
    catInfinity.vertexEquiv (X (e.symm (ULift.up i)))
  let q : simplicialLeftCone (nerve (Discrete A)) ⟶ largeCatInfinity.{u} :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫
      largeCatInfinityProductCone C
  refine ⟨q, ?_, ?_⟩
  · dsimp only [q]
    rw [← Category.assoc]
    change (simplicialJoinInr (Δ[0] : SSet.{u + 2}) (nerve (Discrete A)) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom)) ≫
      largeCatInfinityProductCone C = _
    rw [simplicialJoinInr_naturality, Category.assoc]
    change eNerve.hom ≫ simplicialLeftConeDiagram.app (nerve (Discrete (ULift.{u + 2} I))) ≫
      largeCatInfinityProductCone C = _
    rw [largeCatInfinityProductCone_diagram]
    apply (cancel_epi (discreteNerveIsoCoproduct A).inv).1
    apply Sigma.hom_ext
    intro a
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc (Sigma.ι _ a),
      discreteNerveIsoCoproduct_inv_comp_ι, discreteNerveVertex_comp_discreteDiagram]
    have hV : discreteNerveVertex A a ≫ eNerve.hom =
        discreteNerveVertex (ULift.{u + 2} I) (e a) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      exact ComposableArrows.ext₀ rfl
    rw [hV, discreteNerveVertex_comp_discreteDiagram]
    dsimp only [C]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · let bA : nerve (Discrete A) ⟶ largeCatInfinity.{u} :=
      simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q
    let bJ : nerve (Discrete (ULift.{u + 2} I)) ⟶ largeCatInfinity.{u} :=
      simplicialLeftConeDiagram.app (nerve (Discrete (ULift.{u + 2} I))) ≫
        largeCatInfinityProductCone C
    have hb : bA = eNerve.hom ≫ bJ := by
      dsimp only [bA, bJ, q]
      rw [← Category.assoc]
      change (simplicialJoinInr (Δ[0] : SSet.{u + 2}) (nerve (Discrete A)) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom)) ≫
        largeCatInfinityProductCone C = _
      rw [simplicialJoinInr_naturality, Category.assoc]
      rfl
    let hHom : simplicialOvercategory bA ⟶ simplicialOvercategory bJ :=
      (simplicialOvercategoryHomEquiv bJ _).symm
        ⟨simplicialJoinBifunctor.map (𝟙 _ ×ₘ eNerve.inv) ≫
          (simplicialOvercategoryHomEquiv bA _ (𝟙 _)).val, by
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
            (simplicialOvercategoryHomEquiv bA _ (𝟙 _)).property, hb,
            ← Category.assoc, eNerve.inv_hom_id, Category.id_comp]⟩
    let hInv : simplicialOvercategory bJ ⟶ simplicialOvercategory bA :=
      (simplicialOvercategoryHomEquiv bA _).symm
        ⟨simplicialJoinBifunctor.map (𝟙 _ ×ₘ eNerve.hom) ≫
          (simplicialOvercategoryHomEquiv bJ _ (𝟙 _)).val, by
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
            (simplicialOvercategoryHomEquiv bJ _ (𝟙 _)).property, hb]⟩
    let hIso : simplicialOvercategory bA ≅ simplicialOvercategory bJ :=
      { hom := hHom
        inv := hInv
        hom_inv_id := by
          apply (simplicialOvercategoryHomEquiv bA _).injective
          apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_naturality]
          dsimp only [hInv]
          rw [Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hSwap : (hHom ×ₘ 𝟙 (nerve (Discrete A))) ≫
              (𝟙 (simplicialOvercategory bJ) ×ₘ eNerve.hom) =
              (𝟙 (simplicialOvercategory bA) ×ₘ eNerve.hom) ≫
                (hHom ×ₘ 𝟙 (nerve (Discrete (ULift.{u + 2} I)))) := by
            ext <;> simp
          rw [hSwap, Functor.map_comp, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
          dsimp only [hHom]
          rw [Category.comp_id, Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hCancel : (𝟙 (simplicialOvercategory bA) ×ₘ eNerve.hom) ≫
              (𝟙 (simplicialOvercategory bA) ×ₘ eNerve.inv) =
              𝟙 (simplicialOvercategory bA, nerve (Discrete A)) := by
            ext <;> simp
          rw [hCancel, simplicialJoinBifunctor.map_id, Category.id_comp]
        inv_hom_id := by
          apply (simplicialOvercategoryHomEquiv bJ _).injective
          apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_naturality]
          dsimp only [hHom]
          rw [Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hSwap : (hInv ×ₘ 𝟙 (nerve (Discrete (ULift.{u + 2} I)))) ≫
              (𝟙 (simplicialOvercategory bA) ×ₘ eNerve.inv) =
              (𝟙 (simplicialOvercategory bJ) ×ₘ eNerve.inv) ≫
                (hInv ×ₘ 𝟙 (nerve (Discrete A))) := by
            ext <;> simp
          rw [hSwap, Functor.map_comp, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
          dsimp only [hInv]
          rw [Category.comp_id, Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hCancel : (𝟙 (simplicialOvercategory bJ) ×ₘ eNerve.inv) ≫
              (𝟙 (simplicialOvercategory bJ) ×ₘ eNerve.hom) =
              𝟙 (simplicialOvercategory bJ, nerve (Discrete (ULift.{u + 2} I))) := by
            ext <;> simp
          rw [hCancel, simplicialJoinBifunctor.map_id, Category.id_comp] }
    let xJ : (simplicialOvercategory bJ) _⦋0⦌ :=
      (simplicialOvercategoryVertexEquiv bJ).symm ⟨largeCatInfinityProductCone C, rfl⟩
    let xA : (simplicialOvercategory bA) _⦋0⦌ :=
      (simplicialOvercategoryVertexEquiv bA).symm ⟨q, rfl⟩
    have hMap : hIso.inv.app (op ⦋0⦌) xJ = xA := by
      apply (simplicialOvercategoryVertexEquiv bA).injective
      apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val]
      have hY : SSet.yonedaEquiv.symm (hIso.inv.app (op ⦋0⦌) xJ) =
          SSet.yonedaEquiv.symm xJ ≫ hIso.inv := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hY, simplicialOvercategoryHomEquiv_naturality]
      dsimp only [hIso, hInv]
      rw [Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
      have hSwap : (SSet.yonedaEquiv.symm xJ ×ₘ 𝟙 (nerve (Discrete A))) ≫
          (𝟙 (simplicialOvercategory bJ) ×ₘ eNerve.hom) =
          (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫
            (SSet.yonedaEquiv.symm xJ ×ₘ 𝟙 (nerve (Discrete (ULift.{u + 2} I)))) := by
        ext <;> simp
      rw [hSwap, Functor.map_comp, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality,
        Category.comp_id]
      have hxJ : (simplicialOvercategoryHomEquiv bJ Δ[0] (SSet.yonedaEquiv.symm xJ)).val =
          largeCatInfinityProductCone C := by
        rw [← simplicialOvercategoryVertexEquiv_apply_val]
        exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hxA : (simplicialOvercategoryHomEquiv bA Δ[0] (SSet.yonedaEquiv.symm xA)).val = q := by
        rw [← simplicialOvercategoryVertexEquiv_apply_val]
        exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [hxJ, hxA]
    have hLimJ : IsFinal (simplicialOvercategory bJ) xJ :=
      (isInfinityLimit_iff_isLimitDiagram bJ xJ).2 (by
        rw [Equiv.apply_symm_apply]; exact isLimitDiagram_largeCatInfinityProductCone C)
    have hLimA : IsFinal (simplicialOvercategory bA) xA := by
      rw [← hMap]
      exact IsFinal.map_iso hLimJ hIso.symm
    have hRes := (isInfinityLimit_iff_isLimitDiagram bA xA).1 hLimA
    rwa [Equiv.apply_symm_apply] at hRes

end

end HigherToposTheory
