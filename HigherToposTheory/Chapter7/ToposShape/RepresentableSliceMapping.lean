module

public import HigherToposTheory.Chapter7.ToposShape.RepresentableSliceShape
public import HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
public import HigherToposTheory.Chapter7.ToposShape.LTopUniversalSections

import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.InverseImageFunctors
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.LTopRTopDuality
import HigherToposTheory.Chapter6.LTopSlicePushouts
import HigherToposTheory.Chapter6.PointedObjectsFibration
import HigherToposTheory.Chapter6.PresheafLeftExactness
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.SliceClassifyingTopos
import HigherToposTheory.Chapter6.SliceInverseImages
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCorePullbacks
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Representable slice mapping-space comparison over `(LTop.{u}).op`

For every space `K : spaces.{u} _⦋0⦌`, this module constructs:

1. The canonical Cartesian space section `lTopCartesianSpaceSection K : (LTop.{u}).op ⟶ Z_E` of
   `lTopMarkedFibration`, obtained by choosing a section of the trivial Kan fibration
   `lTopInverseImageCoeffProj spaces.{u}` and evaluating at `K`.
2. The strict section-comparison morphism `lTopSliceSectionComparison K` over `(LTop.{u}).op`,
   identifying the inverse-image coefficient right fibration `lTopInverseImageCoeffProj (spaceSliceTopos K)`
   with the pullback of `lTopArrowInitialEvalZero` along evaluation at `K` on
   `lTopInverseImageCoeffSub spaces.{u}` (via HTT Proposition 6.3.5.5,
   `SliceClassification.categoricalEquivalences_sectionComparison_slice`).
3. The assembled `RightFibrationZigzag` (`rightFibrationZigzag_lTopSlice_to_universalSections`)
   over `(LTop.{u}).op` connecting the representable overcategory
   `(LTop.{u}.op)_{/ lTopOpVertex (spaceSliceTopos K) _}` to the pullback of the universal
   overcategory projection `lTopOverInitialProj : (Z_E)_{/ u₀} ⟶ Z_E` along
   `lTopCartesianSpaceSection K`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp
  HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
  hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
  IsFinal IsInitial isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
  kanComplex_pullback_of_rightFibrations pointCotensorNatIso pointCotensorNatIso_hom_app
  quasicategory_ulift_iff rightFibrations)
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

/-! ### Section 1: The spaces coefficient section and Cartesian space section -/

private theorem exists_lTopSpacesCoeffSection :
    Nonempty (Over.mk (𝟙 (LTop.{u} : SSet.{u + 2}).op) ⟶
      Over.mk (lTopInverseImageCoeffProj spaces.{u})) := by
  let S := (LTop.{u} : SSet.{u + 2}).op
  have hTriv := trivialKanFibrations_lTopInverseImageCoeff_spaces.{u}
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  have hMono : MorphismProperty.monomorphisms SSet.{u + 2} (⊥ : S.Subcomplex).ι :=
    MorphismProperty.monomorphisms.infer_property _
  have sq : CommSq (Subcomplex.isInitialBot.to (lTopInverseImageCoeffSub spaces.{u} : SSet.{u + 2}))
      (⊥ : S.Subcomplex).ι (lTopInverseImageCoeffProj spaces.{u}) (𝟙 S) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨L⟩ := ((hTriv _ hMono).sq_hasLift sq).exists_lift
  exact ⟨Over.homMk L.l L.fac_right⟩

/-- A chosen section of the trivial Kan fibration
`lTopInverseImageCoeffProj spaces.{u} : lTopInverseImageCoeffSub spaces.{u} ⟶ (LTop.{u}).op`. -/
def lTopSpacesCoeffSection :
    Over.mk (𝟙 (LTop.{u} : SSet.{u + 2}).op) ⟶
      Over.mk (lTopInverseImageCoeffProj spaces.{u}) :=
  exists_lTopSpacesCoeffSection.{u}.some

/-- The lifted opposite vertex `ULift.up (opObjEquiv.symm K)` as a map `Δ[0] ⟶ U(spaces.{u}.op)`. -/
abbrev spaceOpPoint (K : spaces.{u} _⦋0⦌) :
    (Δ[0] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op :=
  SSet.const (ULift.up (SSet.opObjEquiv.symm K))

/-- Evaluation at `K` on `lTopInverseImageCoeffSub spaces.{u}`, landing in
`Coeff_0(lTopMarkedFibration)` over `(LTop.{u}).op`. -/
def lTopSpacesEvalAt (K : spaces.{u} _⦋0⦌) :
    Over.mk (lTopInverseImageCoeffProj spaces.{u}) ⟶
      Over.mk (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u}) :=
  Over.homMk
    ((lTopInverseImageCoeffSub spaces.{u}).ι ≫
      (coefficientProjectionPre (spaceOpPoint K) lTopMarkedFibration.{u}).left)
    (by
      change ((lTopInverseImageCoeffSub spaces.{u}).ι ≫ _) ≫ _ =
        (lTopInverseImageCoeffSub spaces.{u}).ι ≫ _
      rw [Category.assoc]
      exact congrArg ((lTopInverseImageCoeffSub spaces.{u}).ι ≫ ·)
        (Over.w (coefficientProjectionPre (spaceOpPoint K) lTopMarkedFibration.{u})))

/-- The section of `Coeff_0(lTopMarkedFibration) ⟶ (LTop.{u}).op` obtained by evaluating
`lTopSpacesCoeffSection` at `K`. -/
def lTopSpaceCoeffPointSection (K : spaces.{u} _⦋0⦌) :
    Over.mk (𝟙 (LTop.{u} : SSet.{u + 2}).op) ⟶
      Over.mk (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u}) :=
  lTopSpacesCoeffSection.{u} ≫ lTopSpacesEvalAt K

/-- The coefficient section is evaluation at the space along the universal
inverse-image section. -/
theorem lTopSpaceCoeffPointSection_left (K : spaces.{u} _⦋0⦌) :
    (lTopSpaceCoeffPointSection K).left =
      lTopSpacesCoeffSection.{u}.left ≫ (lTopInverseImageCoeffSub spaces.{u}).ι ≫
        (coefficientProjectionPre (spaceOpPoint K) lTopMarkedFibration.{u}).left := by
  unfold lTopSpaceCoeffPointSection lTopSpacesEvalAt
  rfl

/-- The Cartesian section `(LTop.{u}).op ⟶ lTopMarkedFibration.left.obj` associated to a space `K`,
sending each `∞`-topos `𝒳` to `q^* K ∈ 𝒳ᵒᵖ`. -/
@[expose] def lTopCartesianSpaceSection (K : spaces.{u} _⦋0⦌) :
    (LTop.{u} : SSet.{u + 2}).op ⟶ lTopMarkedFibration.{u}.left.obj :=
  (lTopSpaceCoeffPointSection K).left ≫
    (coefficientProjectionPointIso lTopMarkedFibration.{u}).hom.left ≫
    (MarkedSSet.markedCore lTopMarkedFibration.{u}.left).ι

theorem lTopCartesianSpaceSection_comp_proj (K : spaces.{u} _⦋0⦌) :
    lTopCartesianSpaceSection K ≫ lTopMarkedFibration.{u}.hom.hom =
      𝟙 (LTop.{u} : SSet.{u + 2}).op := by
  dsimp only [lTopCartesianSpaceSection]
  rw [Category.assoc, Category.assoc]
  have h1 : (coefficientProjectionPointIso lTopMarkedFibration.{u}).hom.left ≫
      (MarkedSSet.markedCore lTopMarkedFibration.{u}.left).ι ≫
      lTopMarkedFibration.{u}.hom.hom =
      MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u} :=
    Over.w (coefficientProjectionPointIso lTopMarkedFibration.{u}).hom
  rw [h1]
  exact Over.w (lTopSpaceCoeffPointSection K)

theorem lTopCartesianSpaceSection_map_mem (K : spaces.{u} _⦋0⦌)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op) :
    e ≫ lTopCartesianSpaceSection K ∈ lTopMarkedFibration.{u}.left.marked := by
  let f : (Δ[1] : SSet.{u + 2}) ⟶ (MarkedSSet.markedCore lTopMarkedFibration.{u}.left : SSet.{u + 2}) :=
    e ≫ (lTopSpaceCoeffPointSection K).left ≫
      (coefficientProjectionPointIso lTopMarkedFibration.{u}).hom.left
  have hEq : e ≫ lTopCartesianSpaceSection K = f ≫ (MarkedSSet.markedCore lTopMarkedFibration.{u}.left).ι := by
    simp [f, lTopCartesianSpaceSection, Category.assoc]
  rw [hEq]
  have hσ := (SSet.yonedaEquiv f).property (𝟙 ⦋1⦌)
  have hfEq : f ≫ (MarkedSSet.markedCore lTopMarkedFibration.{u}.left).ι =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv f).1 := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
  rw [hfEq]
  simpa using hσ

/-! ### Section 2: General `ihom` opposite / universe-lift isomorphisms & fiber comparisons -/

private theorem hasSimplicialHomotopyInverse_of_isIso_v {K L : SSet.{v}} [K.KanComplex] [L.KanComplex]
    (f : K ⟶ L) [IsIso f] : HasSimplicialHomotopyInverse f :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).1
    (SSet.categoricalEquivalences.of_isIso f)

private theorem hasSimplicialHomotopyInverse_of_comp_left_v {K L M : SSet.{v}}
    [K.KanComplex] [L.KanComplex] [M.KanComplex] {f : K ⟶ L} {g : L ⟶ M}
    (hf : HasSimplicialHomotopyInverse f) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse g :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (SSet.categoricalEquivalences.of_precomp _ _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hf)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hfg))

private theorem hasSimplicialHomotopyInverse_of_comp_right_v {K L M : SSet.{v}}
    [K.KanComplex] [L.KanComplex] [M.KanComplex] {f : K ⟶ L} {g : L ⟶ M}
    (hg : HasSimplicialHomotopyInverse g) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse f :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (SSet.categoricalEquivalences.of_postcomp _ _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hg)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hfg))

private theorem kanComplex_of_iso_v {A B : SSet.{v}} [A.KanComplex] (e : A ≅ B) : B.KanComplex := by
  change HomotopicalAlgebra.Fibration (terminal.from B)
  rw [show terminal.from B = e.inv ≫ terminal.from A from terminalIsTerminal.hom_ext _ _]
  infer_instance

private theorem isFinal_iff_isInitial_op {X : SSet.{v}} (x : X _⦋0⦌) :
    IsFinal X x ↔ IsInitial X.op (SSet.opObjEquiv.symm x) := by
  have h1 := isInitial_iff_isFinal_op (SSet.opObjEquiv.symm x)
  rw [h1]
  let he : X ≅ X.op.op := (SSet.opFunctorCompOpFunctorIso.app X).symm
  have hev : he.hom.app (op ⦋0⦌) x = SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x) := rfl
  refine ⟨fun h ↦ hev ▸ IsFinal.map_iso h he, fun h ↦ ?_⟩
  have h' : IsFinal X (he.inv.app (op ⦋0⦌) (he.hom.app (op ⦋0⦌) x)) :=
    IsFinal.map_iso (hev ▸ h) he.symm
  rwa [Iso.hom_inv_id_app_apply] at h'

private def uliftOpIsoLocal (A : SSet.{u + 1}) :
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj A).op ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj A.op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

private theorem yonedaEquiv_map_local {X : SSet.{v}} {m n : SimplexCategory} (φ : n ⟶ m)
    (f : Δ[m.len] ⟶ X) :
    X.map φ.op (SSet.yonedaEquiv f) = SSet.yonedaEquiv (stdSimplex.map φ ≫ f) := by
  have hNat := NatTrans.naturality_apply f φ.op (stdSimplex.objEquiv.symm (𝟙 m))
  rw [SSet.yonedaEquiv_comp]
  exact hNat.symm.trans (congrArg (f.app (op n)) (by apply stdSimplex.objEquiv.injective; ext i; rfl))

private theorem yonedaEquiv_symm_map_local {X : SSet.{v}} {m n : SimplexCategory} (φ : n ⟶ m)
    (σ : X.obj (op m)) :
    stdSimplex.map φ ≫ SSet.yonedaEquiv.symm σ = SSet.yonedaEquiv.symm (X.map φ.op σ) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← yonedaEquiv_map_local, Equiv.apply_symm_apply]

private theorem objEquiv_mk_local {X : SSet.{v}} (x : X _⦋0⦌) :
    HomotopyCategory.objEquiv (HomotopyCategory.mk x) = x := rfl

private def prodOpIsoLocal (X Y : SSet.{v}) : (X ⊗ Y).op ≅ X.op ⊗ Y.op :=
  NatIso.ofComponents (fun _ ↦
    { hom := TypeCat.ofHom fun p ↦
        ⟨SSet.opObjEquiv.symm (SSet.opObjEquiv p).1, SSet.opObjEquiv.symm (SSet.opObjEquiv p).2⟩
      inv := TypeCat.ofHom fun p ↦
        SSet.opObjEquiv.symm ⟨SSet.opObjEquiv p.1, SSet.opObjEquiv p.2⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ ↦ rfl)

private def prodUliftIsoLocal (X Y : SSet.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (X ⊗ Y) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⊗ (SSet.uliftFunctor.{u + 2, u + 1}).obj Y :=
  NatIso.ofComponents (fun _ ↦
    { hom := TypeCat.ofHom fun p ↦ ⟨ULift.up p.down.1, ULift.up p.down.2⟩
      inv := TypeCat.ofHom fun p ↦ ULift.up ⟨p.1.down, p.2.down⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ ↦ rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Canonical isomorphism `((ihom A).obj B).op ≅ (ihom A.op).obj B.op` in `SSet.{v}`. -/
private def ihomOpIso (A B : SSet.{v}) : ((ihom A).obj B).op ≅ (ihom A.op).obj B.op := by
  let homApp (n : SimplexCategory) (σ : ((ihom A).obj B).op.obj (op n)) :
      ((ihom A.op).obj B.op).obj (op n) :=
    let f : A ⊗ Δ[n.len] ⟶ B := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.opObjEquiv σ))
    SSet.yonedaEquiv (MonoidalClosed.curry
      ((A.op ◁ (stdSimplex.opIso n).inv) ≫ (prodOpIsoLocal A Δ[n.len]).inv ≫ SSet.opFunctor.map f))
  let invApp (n : SimplexCategory) (τ : ((ihom A.op).obj B.op).obj (op n)) :
      ((ihom A).obj B).op.obj (op n) :=
    let g : A.op ⊗ Δ[n.len] ⟶ B.op := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm τ)
    let fOp : SSet.opEquivalence.functor.obj (A ⊗ Δ[n.len]) ⟶ SSet.opEquivalence.functor.obj B :=
      (prodOpIsoLocal A Δ[n.len]).hom ≫ (A.op ◁ (stdSimplex.opIso n).hom) ≫ g
    SSet.opObjEquiv.symm (SSet.yonedaEquiv (MonoidalClosed.curry
      (SSet.opEquivalence.fullyFaithfulFunctor.preimage fOp)))
  refine NatIso.ofComponents (fun ⟨n⟩ ↦
    { hom := TypeCat.ofHom (homApp n)
      inv := TypeCat.ofHom (invApp n)
      hom_inv_id := by
        apply ConcreteCategory.hom_ext; intro σ
        change invApp n (homApp n σ) = σ
        dsimp only [homApp, invApp]
        rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
        have hEq : (prodOpIsoLocal A Δ[n.len]).hom ≫
            (A.op ◁ (stdSimplex.opIso n).hom) ≫
            (A.op ◁ (stdSimplex.opIso n).inv) ≫
            (prodOpIsoLocal A Δ[n.len]).inv ≫
            SSet.opEquivalence.functor.map (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.opObjEquiv σ))) =
            SSet.opEquivalence.functor.map (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.opObjEquiv σ))) := by
          rw [← Category.assoc (A.op ◁ _), ← MonoidalCategory.whiskerLeft_comp,
            Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]
        change SSet.opObjEquiv.symm (SSet.yonedaEquiv (MonoidalClosed.curry
          (SSet.opEquivalence.fullyFaithfulFunctor.preimage
            ((prodOpIsoLocal A Δ[n.len]).hom ≫ (A.op ◁ (stdSimplex.opIso n).hom) ≫
              (A.op ◁ (stdSimplex.opIso n).inv) ≫ (prodOpIsoLocal A Δ[n.len]).inv ≫
              SSet.opEquivalence.functor.map (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.opObjEquiv σ))))))) = σ
        rw [hEq, SSet.opEquivalence.fullyFaithfulFunctor.preimage_map, MonoidalClosed.curry_uncurry,
          Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      inv_hom_id := by
        apply ConcreteCategory.hom_ext; intro τ
        change homApp n (invApp n τ) = τ
        dsimp only [homApp, invApp]
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
        change SSet.yonedaEquiv (MonoidalClosed.curry
          ((A.op ◁ (stdSimplex.opIso n).inv) ≫ (prodOpIsoLocal A Δ[n.len]).inv ≫
            SSet.opEquivalence.functor.map (SSet.opEquivalence.fullyFaithfulFunctor.preimage
              ((prodOpIsoLocal A Δ[n.len]).hom ≫ (A.op ◁ (stdSimplex.opIso n).hom) ≫
                MonoidalClosed.uncurry (SSet.yonedaEquiv.symm τ))))) = τ
        rw [SSet.opEquivalence.fullyFaithfulFunctor.map_preimage, Iso.inv_hom_id_assoc,
          ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp, MonoidalClosed.curry_uncurry,
          Equiv.apply_symm_apply] }) ?_
  intro ⟨m⟩ ⟨n⟩ ⟨φ⟩
  apply ConcreteCategory.hom_ext; intro σ
  change homApp n (((ihom A).obj B).op.map φ.op σ) = ((ihom A.op).obj B.op).map φ.op (homApp m σ)
  dsimp only [homApp]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, ← yonedaEquiv_symm_map_local, Equiv.symm_apply_apply]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  have hOpMap : SSet.opObjEquiv (((ihom A).obj B).op.map φ.op σ) =
      ((ihom A).obj B).map (SimplexCategory.rev.map φ).op (SSet.opObjEquiv σ) := rfl
  let φ' : n ⟶ m := SimplexCategory.rev.map φ
  have hSymmMap : SSet.yonedaEquiv.symm (((ihom A).obj B).map φ'.op (SSet.opObjEquiv σ)) =
      stdSimplex.map φ' ≫ SSet.yonedaEquiv.symm (SSet.opObjEquiv σ) :=
    (yonedaEquiv_symm_map_local φ' (SSet.opObjEquiv σ)).symm
  rw [hOpMap]
  change A.op ◁ (stdSimplex.opIso n).inv ≫ (prodOpIsoLocal A Δ[n.len]).inv ≫
      SSet.opFunctor.map (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
        (((ihom A).obj B).map φ'.op (SSet.opObjEquiv σ)))) = _
  rw [hSymmMap, MonoidalClosed.uncurry_natural_left, Functor.map_comp, ← Category.assoc]
  have hNatProd : (A.op ◁ SSet.opFunctor.map (stdSimplex.map φ')) ≫ (prodOpIsoLocal A Δ[m.len]).inv =
      (prodOpIsoLocal A Δ[n.len]).inv ≫ SSet.opFunctor.map (A ◁ stdSimplex.map φ') := by
    apply SSet.hom_ext; rintro ⟨k⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩; rfl
  have hStdOp : stdSimplex.map φ ≫ (stdSimplex.opIso m).inv =
      (stdSimplex.opIso n).inv ≫ SSet.opFunctor.map (stdSimplex.map φ') := by
    cases m with | mk m => cases n with | mk n =>
    apply SSet.hom_ext; rintro ⟨⟨k⟩⟩; apply ConcreteCategory.hom_ext; intro x
    apply SSet.opObjEquiv.injective; refine stdSimplex.ext _ _ (fun i ↦ ?_)
    have hL : SSet.opObjEquiv ((stdSimplex.map φ ≫ (stdSimplex.opIso ⦋m⦌).inv).app (op ⦋k⦌) x) i =
        (φ.toOrderHom (x i.rev)).rev := rfl
    have hR : SSet.opObjEquiv (((stdSimplex.opIso ⦋n⦌).inv ≫ SSet.opFunctor.map (stdSimplex.map φ')).app (op ⦋k⦌) x) i =
        (φ.toOrderHom ((x i.rev).rev.rev)).rev := rfl
    rw [hL, hR, Fin.rev_rev]
  rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hStdOp,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (A.op ◁ SSet.opFunctor.map (stdSimplex.map φ')), hNatProd, Category.assoc]

private theorem ihomOpIso_hom_app (A B : SSet.{v}) (n : SimplexCategory)
    (σ : ((ihom A).obj B).op.obj (op n)) :
    (ihomOpIso A B).hom.app (op n) σ =
      SSet.yonedaEquiv (MonoidalClosed.curry
        ((A.op ◁ (stdSimplex.opIso n).inv) ≫ (prodOpIsoLocal A Δ[n.len]).inv ≫
          SSet.opFunctor.map (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.opObjEquiv σ))))) := by
  dsimp only [ihomOpIso, NatIso.ofComponents]; rfl

private theorem ihomOpIso_hom_evalAtVertex {A B : SSet.{v}} (a : A _⦋0⦌) :
    (ihomOpIso A B).hom ≫ evalAtVertex (SSet.opObjEquiv.symm a) B.op =
      SSet.opFunctor.map (evalAtVertex a B) := by
  apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro σ
  have hLHS : ((ihomOpIso A B).hom ≫ evalAtVertex (SSet.opObjEquiv.symm a) B.op).app (op n) σ =
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const (SSet.opObjEquiv.symm a)) (𝟙 Δ[n.len]) ≫
        (A.op ◁ (stdSimplex.opIso n).inv) ≫ (prodOpIsoLocal A Δ[n.len]).inv ≫
        SSet.opFunctor.map (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.opObjEquiv σ)))) := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
      show (evalAtVertex (SSet.opObjEquiv.symm a) B.op).app (op n) ((ihomOpIso A B).hom.app (op n) σ) =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm ((ihomOpIso A B).hom.app (op n) σ) ≫
          evalAtVertex (SSet.opObjEquiv.symm a) B.op) by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply],
      comp_evalAtVertex, ihomOpIso_hom_app, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  have hLift : (CartesianMonoidalCategory.lift (SSet.const (SSet.opObjEquiv.symm a)) (𝟙 Δ[n.len]) ≫
      (A.op ◁ (stdSimplex.opIso n).inv)) ≫ (prodOpIsoLocal A Δ[n.len]).inv =
      (stdSimplex.opIso n).inv ≫
        SSet.opFunctor.map (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 Δ[n.len])) := by
    apply SSet.hom_ext; rintro ⟨k⟩; apply ConcreteCategory.hom_ext; intro x; rfl
  have hRHS : (SSet.opFunctor.map (evalAtVertex a B)).app (op n) σ =
      SSet.opObjEquiv.symm (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 Δ[n.len]) ≫
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.opObjEquiv σ)))) := by
    change SSet.opObjEquiv.symm ((evalAtVertex a B).app (op n) (SSet.opObjEquiv σ)) = _
    apply congrArg SSet.opObjEquiv.symm
    rw [show (evalAtVertex a B).app (op n) (SSet.opObjEquiv σ) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm (SSet.opObjEquiv σ) ≫ evalAtVertex a B) by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply], comp_evalAtVertex]
  rw [hLHS, hRHS, ← Category.assoc, ← Category.assoc, hLift, Category.assoc, ← Functor.map_comp]
  generalize CartesianMonoidalCategory.lift (SSet.const a) (𝟙 Δ[n.len]) ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.opObjEquiv σ)) = g
  rw [SSet.yonedaEquiv_comp]
  change SSet.opObjEquiv.symm (g.app (op n) (SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso n).inv))) =
    SSet.opObjEquiv.symm (g.app (op n) (stdSimplex.objEquiv.symm (𝟙 n)))
  congr 2; cases n with | mk n =>
  refine stdSimplex.ext _ _ (fun i ↦ ?_)
  have hL : SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋n⦌).inv) i = i.rev.rev := rfl
  have hR : (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) : Δ[n] _⦋n⦌) i = i := rfl
  rw [hL, hR, Fin.rev_rev]

private theorem ihomOpIso_natural_pre {A₁ A₂ B : SSet.{v}} (k : A₁ ⟶ A₂) :
    SSet.opFunctor.map ((MonoidalClosed.pre k).app B) ≫ (ihomOpIso A₁ B).hom =
      (ihomOpIso A₂ B).hom ≫ (MonoidalClosed.pre (SSet.opFunctor.map k)).app B.op := by
  apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro σ
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ihomOpIso_hom_app, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry,
    ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_pre_app,
    ihomOpIso_hom_app, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  have hL : SSet.opObjEquiv ((SSet.opFunctor.map ((MonoidalClosed.pre k).app B)).app (op n) σ) =
      ((MonoidalClosed.pre k).app B).app (op n) (SSet.opObjEquiv σ) := rfl
  rw [hL, ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_pre_app, Functor.map_comp]
  have hComm : (A₁.op ◁ (stdSimplex.opIso n).inv) ≫ (prodOpIsoLocal A₁ Δ[n.len]).inv ≫
      SSet.opFunctor.map (k ▷ Δ[n.len]) =
      (SSet.opFunctor.map k ▷ Δ[n.len]) ≫ (A₂.op ◁ (stdSimplex.opIso n).inv) ≫
        (prodOpIsoLocal A₂ Δ[n.len]).inv := by
    apply SSet.hom_ext; rintro ⟨m⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩; rfl
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, Category.assoc (A₁.op ◁ _), hComm]
  simp only [Category.assoc]

/-- Explicit isomorphism `U(A ⟹ B) ≅ (U A ⟹ U B)` with transparent simplex formula. -/
private def uliftIhomIsoLocal (A B : SSet.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj ((ihom A).obj B) ≅
      (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj A)).obj ((SSet.uliftFunctor.{u + 2, u + 1}).obj B) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u + 1, u + 2}
  let homApp (n : SimplexCategory) (σ : (U.obj ((ihom A).obj B)).obj (op n)) :
      ((ihom (U.obj A)).obj (U.obj B)).obj (op n) :=
    let f : A ⊗ Δ[n.len] ⟶ B := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm σ.down)
    SSet.yonedaEquiv (MonoidalClosed.curry
      ((U.obj A ◁ (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} n).inv) ≫
        (prodUliftIsoLocal A Δ[n.len]).inv ≫ U.map f))
  let invApp (n : SimplexCategory) (τ : ((ihom (U.obj A)).obj (U.obj B)).obj (op n)) :
      (U.obj ((ihom A).obj B)).obj (op n) :=
    let g : U.obj A ⊗ Δ[n.len] ⟶ U.obj B := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm τ)
    let fU : U.obj (A ⊗ Δ[n.len]) ⟶ U.obj B :=
      (prodUliftIsoLocal A Δ[n.len]).hom ≫
        (U.obj A ◁ (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} n).hom) ≫ g
    ULift.up (SSet.yonedaEquiv (MonoidalClosed.curry (ff.preimage fU)))
  refine NatIso.ofComponents (fun ⟨n⟩ ↦
    { hom := TypeCat.ofHom (homApp n)
      inv := TypeCat.ofHom (invApp n)
      hom_inv_id := by
        apply ConcreteCategory.hom_ext; rintro ⟨σ⟩
        change invApp n (homApp n (ULift.up σ)) = ULift.up σ
        dsimp only [homApp, invApp]
        rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
        have hEq : (prodUliftIsoLocal A Δ[n.len]).hom ≫
            (U.obj A ◁ (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} n).hom) ≫
            (U.obj A ◁ (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} n).inv) ≫
            (prodUliftIsoLocal A Δ[n.len]).inv ≫
            U.map (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm σ)) =
            U.map (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm σ)) := by
          rw [← Category.assoc (U.obj A ◁ _), ← MonoidalCategory.whiskerLeft_comp,
            Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]
        apply congrArg ULift.up
        rw [hEq, ff.preimage_map, MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]
      inv_hom_id := by
        apply ConcreteCategory.hom_ext; intro τ
        change homApp n (invApp n τ) = τ
        dsimp only [homApp, invApp]
        rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, ff.map_preimage,
          Iso.inv_hom_id_assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
          Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
          MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply] }) ?_
  intro ⟨m⟩ ⟨n⟩ ⟨φ⟩
  apply ConcreteCategory.hom_ext; rintro ⟨σ⟩
  change homApp n (ULift.up (((ihom A).obj B).map φ.op σ)) =
    ((ihom (U.obj A)).obj (U.obj B)).map φ.op (homApp m (ULift.up σ))
  dsimp only [homApp]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply,
    ← yonedaEquiv_symm_map_local (X := (ihom (U.obj A)).obj (U.obj B)),
    Equiv.symm_apply_apply]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    ← yonedaEquiv_symm_map_local, MonoidalClosed.uncurry_natural_left, Functor.map_comp, ← Category.assoc]
  have hNatProd : (U.obj A ◁ U.map (stdSimplex.map φ)) ≫ (prodUliftIsoLocal A Δ[m.len]).inv =
      (prodUliftIsoLocal A Δ[n.len]).inv ≫ U.map (A ◁ stdSimplex.map φ) := by
    apply SSet.hom_ext; rintro ⟨k⟩; apply ConcreteCategory.hom_ext; rintro ⟨⟨a⟩, ⟨t⟩⟩; rfl
  have hStdU : stdSimplex.map φ ≫ (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} m).inv =
      (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} n).inv ≫ U.map (stdSimplex.map φ) := by
    apply SSet.hom_ext; rintro ⟨k⟩; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hStdU,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (U.obj A ◁ U.map (stdSimplex.map φ)), hNatProd, Category.assoc]

private theorem uliftIhomIsoLocal_hom_app (A B : SSet.{u + 1}) (n : SimplexCategory)
    (σ : ((ihom A).obj B).obj (op n)) :
    (uliftIhomIsoLocal A B).hom.app (op n) (ULift.up σ) =
      SSet.yonedaEquiv (MonoidalClosed.curry
        (((SSet.uliftFunctor.{u + 2, u + 1}).obj A ◁
            (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} n).inv) ≫
          (prodUliftIsoLocal A Δ[n.len]).inv ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm σ)))) := by
  dsimp only [uliftIhomIsoLocal, NatIso.ofComponents]; rfl

private theorem uliftIhomIsoLocal_hom_evalAtVertex {A B : SSet.{u + 1}} (a : A _⦋0⦌) :
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let aU : U.obj A _⦋0⦌ := ULift.up a
    (uliftIhomIsoLocal A B).hom ≫ evalAtVertex aU (U.obj B) = U.map (evalAtVertex a B) := by
  intro U aU
  apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro σu
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  cases σu with | up σ =>
  rw [show (evalAtVertex aU (U.obj B)).app (op n)
        ((uliftIhomIsoLocal A B).hom.app (op n) (ULift.up σ)) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm ((uliftIhomIsoLocal A B).hom.app (op n) (ULift.up σ)) ≫
        evalAtVertex aU (U.obj B)) by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply],
    comp_evalAtVertex, uliftIhomIsoLocal_hom_app, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  have hLift : (CartesianMonoidalCategory.lift (SSet.const aU) (𝟙 Δ[n.len]) ≫
      (U.obj A ◁ (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} n).inv)) ≫
      (prodUliftIsoLocal A Δ[n.len]).inv =
      (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} n).inv ≫
        U.map (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 Δ[n.len])) := by
    apply SSet.hom_ext; rintro ⟨k⟩; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [← Category.assoc, ← Category.assoc, hLift, Category.assoc, ← Functor.map_comp]
  have hL : SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} n).inv ≫
      U.map (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 Δ[n.len]) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm σ))) =
      ULift.up (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 Δ[n.len]) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm σ))) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  rw [hL]
  change ULift.up _ = ULift.up ((evalAtVertex a B).app (op n) σ)
  congr 1

private theorem uliftIhomIsoLocal_natural_pre {A₁ A₂ B : SSet.{u + 1}} (k : A₁ ⟶ A₂) :
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    U.map ((MonoidalClosed.pre k).app B) ≫ (uliftIhomIsoLocal A₁ B).hom =
      (uliftIhomIsoLocal A₂ B).hom ≫ (MonoidalClosed.pre (U.map k)).app (U.obj B) := by
  intro U
  apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro σu
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  cases σu with | up σ =>
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      ((uliftIhomIsoLocal A₁ B).hom.app (op n) (ULift.up (((MonoidalClosed.pre k).app B).app (op n) σ)))) =
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      (((MonoidalClosed.pre (U.map k)).app (U.obj B)).app (op n)
        ((uliftIhomIsoLocal A₂ B).hom.app (op n) (ULift.up σ))))
  rw [uliftIhomIsoLocal_hom_app, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry,
    ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_pre_app,
    ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_pre_app,
    uliftIhomIsoLocal_hom_app, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, Functor.map_comp]
  have hComm : (U.obj A₁ ◁ (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} n).inv) ≫
      (prodUliftIsoLocal A₁ Δ[n.len]).inv ≫ U.map (k ▷ Δ[n.len]) =
      (U.map k ▷ Δ[n.len]) ≫
        (U.obj A₂ ◁ (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} n).inv) ≫
        (prodUliftIsoLocal A₂ Δ[n.len]).inv := by
    apply SSet.hom_ext; rintro ⟨m⟩; apply ConcreteCategory.hom_ext; rintro ⟨⟨a⟩, t⟩; rfl
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, Category.assoc (U.obj A₁ ◁ _), hComm]
  simp only [Category.assoc]; rfl

private theorem evalAtVertex_postcomp_local {K X Y : SSet.{v}} (k : K _⦋0⦌) (f : X ⟶ Y) :
    (ihom K).map f ≫ evalAtVertex k Y = evalAtVertex k X ≫ f := by
  rw [comp_evalAtVertex, ← Category.id_comp ((ihom K).map f),
    MonoidalClosed.uncurry_natural_right, ← Category.assoc, ← comp_evalAtVertex, Category.id_comp]

/-! ### Section 3: Step B — Section-comparison morphism over `(LTop.{u}).op` -/

local instance (K : spaces.{u} _⦋0⦌) : (spaceSliceTopos K).Quasicategory :=
  (isInfinityTopos_spaceSliceTopos K).quasicategory

/-- The chosen adjunction unit transformation `η` for `π_! ⊣ π^*` on `spaceSliceTopos K`. -/
private def spaceSliceUnit (K : spaces.{u} _⦋0⦌) :
    AdjunctionUnitTransformation
      (simplicialOvercategoryProjection (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
      (spaceSliceMorphism K).inverseImage :=
  ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (isQuasicategoryLeftAdjoint_spaceSliceProjection K)).choose

private theorem spaceSliceUnit_isUnit (K : spaces.{u} _⦋0⦌) :
    (spaceSliceUnit K).IsUnit :=
  ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (isQuasicategoryLeftAdjoint_spaceSliceProjection K)).choose_spec

/-- The universal section edge `α_K : 1_K ⟶ π^*(K)` in `spaceSliceTopos K`. -/
private def spaceSliceUnitEdge (K : spaces.{u} _⦋0⦌) :
    (spaceSliceTopos K).Edge (overcategoryVertex (Edge.id K))
      ((spaceSliceMorphism K).inverseImage.app (op ⦋0⦌) K) :=
  sliceUnitSection (spaceSliceUnit K)

/-- Opposite of `spaceSliceUnitEdge K`, lifted to `U((spaceSliceTopos K).op)`. -/
private def spaceSliceUnitEdgeOp (K : spaces.{u} _⦋0⦌) :
    (Δ[1] : SSet.{u + 2}) ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj (spaceSliceTopos K).op :=
  (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
    (SSet.uliftFunctor.{u + 2, u + 1}).map
      (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm (spaceSliceUnitEdge K).edge))

/-- Lifted opposite of `(spaceSliceMorphism K).inverseImage`. -/
private def spaceSliceInverseImageOp (K : spaces.{u} _⦋0⦌) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj (spaceSliceTopos K).op :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map (spaceSliceMorphism K).inverseImage)

private theorem op_δ_one_symm {X : SSet.{v}} (e : X _⦋1⦌) :
    X.op.δ 1 (SSet.opObjEquiv.symm e) = SSet.opObjEquiv.symm (X.δ 0 e) := by
  rw [SSet.op_δ, Equiv.apply_symm_apply]; rfl

private theorem op_δ_zero_symm {X : SSet.{v}} (e : X _⦋1⦌) :
    X.op.δ 0 (SSet.opObjEquiv.symm e) = SSet.opObjEquiv.symm (X.δ 1 e) := by
  rw [SSet.op_δ, Equiv.apply_symm_apply]; rfl

private theorem yonedaEquiv_uliftStdIso_inv_comp {X : SSet.{u + 1}} {n : SimplexCategory}
    (x : X.obj (op n)) :
    SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} n).inv ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.yonedaEquiv.symm x)) = ULift.up x := by
  rw [SSet.yonedaEquiv_comp]
  change ULift.up ((SSet.yonedaEquiv.symm x).app (op n) (stdSimplex.objEquiv.symm (𝟙 n))) =
    ULift.up x
  congr 1
  rw [SSet.yonedaEquiv_symm_app, Equiv.apply_symm_apply, op_id, X.map_id]; rfl

private theorem eqToIso_subcomplex_ι {X : SSet.{v}} {A B : X.Subcomplex} (h : A = B) :
    (eqToIso (congrArg SSet.Subcomplex.toSSet h)).hom ≫ B.ι = A.ι := by
  cases h; exact Category.id_comp _

private theorem eqToIso_inv_subcomplex_ι {X : SSet.{v}} {A B : X.Subcomplex} (h : A = B) :
    (eqToIso (congrArg SSet.Subcomplex.toSSet h)).inv ≫ A.ι = B.ι := by
  cases h; exact Category.id_comp _

private theorem mem_range_yonedaEquiv_symm_local {X : SSet.{v}} {m : SimplexCategory}
    (σ : X.obj (op m)) :
    σ ∈ (Subcomplex.range (SSet.yonedaEquiv.symm σ)).obj (op m) :=
  ⟨stdSimplex.objEquiv.symm (𝟙 m), by
    rw [SSet.yonedaEquiv_symm_app]
    have hId : stdSimplex.objEquiv (stdSimplex.objEquiv.symm (𝟙 m)) = 𝟙 m :=
      Equiv.apply_symm_apply _ _
    rw [hId, op_id, X.map_id]; rfl⟩

private theorem spaceSliceUnitEdgeOp_zero (K : spaces.{u} _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ spaceSliceUnitEdgeOp K =
      spaceOpPoint K ≫ spaceSliceInverseImageOp K := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
  have hConst : SSet.yonedaEquiv (spaceOpPoint K) =
      (ULift.up (SSet.opObjEquiv.symm K) :
        (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op _⦋0⦌) :=
    SSet.yonedaEquiv_const (X := (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op)
      (ULift.up (SSet.opObjEquiv.symm K))
  rw [hConst]
  have h1 : (SSet.yonedaEquiv (spaceSliceUnitEdgeOp K)) =
      ULift.up (SSet.opObjEquiv.symm (spaceSliceUnitEdge K).edge) :=
    yonedaEquiv_uliftStdIso_inv_comp (SSet.opObjEquiv.symm (spaceSliceUnitEdge K).edge)
  rw [h1]
  change ULift.up ((spaceSliceTopos K).op.δ 1 (SSet.opObjEquiv.symm (spaceSliceUnitEdge K).edge)) =
    ULift.up (SSet.opObjEquiv.symm ((spaceSliceMorphism K).inverseImage.app (op ⦋0⦌) K))
  congr 1
  rw [op_δ_one_symm]
  exact congrArg SSet.opObjEquiv.symm (spaceSliceUnitEdge K).tgt_eq

private theorem spaceSliceUnitEdgeOp_one (K : spaces.{u} _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ spaceSliceUnitEdgeOp K =
      SSet.const (ULift.up (SSet.opObjEquiv.symm (overcategoryVertex (Edge.id K))) :
        (SSet.uliftFunctor.{u + 2, u + 1}).obj (spaceSliceTopos K).op _⦋0⦌) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp]
  let v0 : (SSet.uliftFunctor.{u + 2, u + 1}).obj (spaceSliceTopos K).op _⦋0⦌ :=
    ULift.up (SSet.opObjEquiv.symm (overcategoryVertex (Edge.id K)))
  have hConst : SSet.yonedaEquiv (SSet.const (X := (Δ[0] : SSet.{u + 2})) v0) = v0 :=
    SSet.yonedaEquiv_const v0
  rw [hConst]
  have h1 : (SSet.yonedaEquiv (spaceSliceUnitEdgeOp K)) =
      ULift.up (SSet.opObjEquiv.symm (spaceSliceUnitEdge K).edge) :=
    yonedaEquiv_uliftStdIso_inv_comp (SSet.opObjEquiv.symm (spaceSliceUnitEdge K).edge)
  rw [h1]
  change ULift.up ((spaceSliceTopos K).op.δ 0 (SSet.opObjEquiv.symm (spaceSliceUnitEdge K).edge)) = _
  congr 1
  rw [op_δ_zero_symm]
  exact congrArg SSet.opObjEquiv.symm (spaceSliceUnitEdge K).src_eq

private theorem coefficientVertexFunctor_pre_local {S C₁ C₂ : SSet.{v}} (k : C₁ ⟶ C₂)
    {Z : MarkedSSetOver S} (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (v : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor C₂ Z).left : SSet.{v}) _⦋0⦌) :
    let pv := (MarkedSSet.coefficientProjection C₂ Z).app (op ⦋0⦌) v
    let kv := (coefficientProjectionPre k Z).left.app (op ⦋0⦌) v
    let hbase : (MarkedSSet.coefficientProjection C₁ Z).app (op ⦋0⦌) kv = pv :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (coefficientProjectionPre k Z)) (op ⦋0⦌)) v
    coefficientVertexFunctor hZ kv ≫
        (eqToIso (congrArg (fun x ↦ pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{v})) x)) hbase)).hom =
      k ≫ coefficientVertexFunctor hZ v := by
  intro pv kv hbase
  let pt : (Δ[0] : SSet.{v}) ⟶ S := SSet.const pv
  have h1 := coefficientFiberCoreIso_natural_pre k Z hZ pt
  let vFib : (pullback (MarkedSSet.coefficientProjection C₂ Z) pt) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const v) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp]))
  let kvFib : (pullback (MarkedSSet.coefficientProjection C₁ Z) pt) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const kv) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp, hbase]))
  have hMapV : (((Over.pullback pt).map (coefficientProjectionPre k Z)).left).app
      (op ⦋0⦌) vFib = kvFib := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · have hPbFst : (((Over.pullback pt).map (coefficientProjectionPre k Z)).left) ≫
          pullback.fst (MarkedSSet.coefficientProjection C₁ Z) pt =
          pullback.fst (MarkedSSet.coefficientProjection C₂ Z) pt ≫
            (coefficientProjectionPre k Z).left :=
        pullback.lift_fst _ _ _
      have hLift1 : pullback.lift (SSet.const v) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp]) ≫
          pullback.fst (MarkedSSet.coefficientProjection C₂ Z) pt = SSet.const v :=
        pullback.lift_fst (SSet.const v) (𝟙 Δ[0]) _
      have hLift2 : pullback.lift (SSet.const kv) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp, hbase]) ≫
          pullback.fst (MarkedSSet.coefficientProjection C₁ Z) pt = SSet.const kv :=
        pullback.lift_fst (SSet.const kv) (𝟙 Δ[0]) _
      change _ ≫ _ ≫ pullback.fst (MarkedSSet.coefficientProjection C₁ Z) pt =
        _ ≫ pullback.fst (MarkedSSet.coefficientProjection C₁ Z) pt
      rw [hPbFst, ← Category.assoc, hLift1, hLift2, SSet.const_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) vFib
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    hMapV] at hApp
  have hVal := congrArg (fun x ↦ (SSet.equivalenceCore _).ι.app (op ⦋0⦌) x) hApp
  have hRight : (SSet.equivalenceCore _).ι.app (op ⦋0⦌)
      ((SSet.equivalenceCoreMap ((MonoidalClosed.pre k).app (pullback Z.hom.hom (SSet.const pv)))).app
        (op ⦋0⦌) ((coefficientFiberCoreIso C₂ Z hZ (SSet.const pv)).hom.app (op ⦋0⦌) vFib)) =
      functionSpaceVertexEquiv C₁ (pullback Z.hom.hom (SSet.const pv))
        (k ≫ coefficientVertexFunctor hZ v) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, SSet.equivalenceCoreMap_ι,
      NatTrans.comp_app, ConcreteCategory.comp_apply]
    have hV : ((SSet.equivalenceCore _).ι.app (op ⦋0⦌))
        ((coefficientFiberCoreIso C₂ Z hZ (SSet.const pv)).hom.app (op ⦋0⦌) vFib) =
        functionSpaceVertexEquiv C₂ (pullback Z.hom.hom (SSet.const pv)) (coefficientVertexFunctor hZ v) :=
      (functionSpaceVertexEquiv_coefficientVertexFunctor hZ v).symm
    rw [hV]
    exact functionSpaceVertexEquiv_pre k (coefficientVertexFunctor hZ v)
  have hLeft : (SSet.equivalenceCore _).ι.app (op ⦋0⦌)
      ((coefficientFiberCoreIso C₁ Z hZ (SSet.const pv)).hom.app (op ⦋0⦌) kvFib) =
      functionSpaceVertexEquiv C₁ (pullback Z.hom.hom (SSet.const pv))
        (coefficientVertexFunctor hZ kv ≫
          (eqToIso (congrArg (fun x ↦ pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{v})) x)) hbase)).hom) := by
    have hGen : ∀ {s₁ s₂ : S _⦋0⦌} (hs : s₁ = s₂)
        (v' : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor C₁ Z).left : SSet.{v}) _⦋0⦌)
        (hv' : (MarkedSSet.coefficientProjection C₁ Z).app (op ⦋0⦌) v' = s₁),
        (SSet.equivalenceCore _).ι.app (op ⦋0⦌)
          ((coefficientFiberCoreIso C₁ Z hZ (SSet.const s₂)).hom.app (op ⦋0⦌)
            (SSet.yonedaEquiv (pullback.lift (SSet.const v') (𝟙 Δ[0])
              (by rw [SSet.const_comp, Category.id_comp, hv', hs])))) =
          functionSpaceVertexEquiv C₁ (pullback Z.hom.hom (SSet.const s₂))
            (coefficientVertexFunctor hZ v' ≫
              (eqToIso (congrArg (fun x ↦ pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{v})) x))
                (hv'.trans hs))).hom) := by
      rintro _ _ rfl v' rfl
      simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
      exact (functionSpaceVertexEquiv_coefficientVertexFunctor hZ v').symm
    exact hGen hbase kv rfl
  exact (functionSpaceVertexEquiv C₁ _).injective (hLeft.symm.trans (hVal.trans hRight))

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isInverseImage_spaceSliceInverseImageOp (K : spaces.{u} _⦋0⦌) :
    PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map (spaceSliceInverseImageOp K)) ∧
      IsLeftExact (SSet.opFunctor.map (spaceSliceInverseImageOp K)) := by
  have hInv := IsInverseImageFunctor.of_geometricMorphism (spaceSliceMorphism K)
  have : (spaceSliceTopos K).Quasicategory := (isInfinityTopos_spaceSliceTopos K).quasicategory
  have : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
  let hIsoSrc : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op).op ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u} :=
    uliftOpIsoLocal spaces.{u}.op ≪≫
      (SSet.uliftFunctor.{u + 2, u + 1}).mapIso (SSet.opFunctorCompOpFunctorIso.app spaces.{u})
  let hIsoTgt : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (spaceSliceTopos K).op).op ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj (spaceSliceTopos K) :=
    uliftOpIsoLocal (spaceSliceTopos K).op ≪≫
      (SSet.uliftFunctor.{u + 2, u + 1}).mapIso (SSet.opFunctorCompOpFunctorIso.app (spaceSliceTopos K))
  have hNatOp : SSet.opFunctor.map (spaceSliceInverseImageOp K) ≫ hIsoTgt.hom =
      hIsoSrc.hom ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (spaceSliceMorphism K).inverseImage := by
    dsimp only [hIsoSrc, hIsoTgt, spaceSliceInverseImageOp, Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc,
      show SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map
        (SSet.opFunctor.map (spaceSliceMorphism K).inverseImage)) ≫
          (uliftOpIsoLocal (spaceSliceTopos K).op).hom =
        (uliftOpIsoLocal spaces.{u}.op).hom ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map
            (SSet.opFunctor.map (SSet.opFunctor.map (spaceSliceMorphism K).inverseImage)) from rfl,
      Category.assoc, Category.assoc (uliftOpIsoLocal spaces.{u}.op).hom,
      ← Functor.map_comp, ← Functor.map_comp]
    congr 1
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 quasicategory_op
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (spaceSliceTopos K).op).Quasicategory :=
    (quasicategory_ulift_iff _).2 quasicategory_op
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op).op.Quasicategory :=
    quasicategory_op
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (spaceSliceTopos K).op).op.Quasicategory :=
    quasicategory_op
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (spaceSliceTopos K)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have hEq : AreEquivalentFunctors (SSet.opFunctor.map (spaceSliceInverseImageOp K))
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (spaceSliceMorphism K).inverseImage) :=
    AreEquivalentFunctors.of_iso hIsoSrc hIsoTgt hNatOp
  exact ⟨(hEq.preservesSmallColimits_iff.{u}).2
      ((preservesSmallColimits_ulift_iff.{u, u + 1} _).2 hInv.1),
    hEq.isLeftExact_iff.2 ((isLeftExact_ulift_iff _).2 hInv.2)⟩

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private def lTopCoeffRestrictionAlong
    (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X)
    (η : (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
    (hF : PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map η) ∧
      IsLeftExact (SSet.opFunctor.map η)) :
    Over.mk (lTopInverseImageCoeffProj X) ⟶
      Over.mk (lTopInverseImageCoeffProj spaces.{u}) :=
  Over.homMk
    (Subcomplex.lift
      ((lTopInverseImageCoeffSub X).ι ≫
        (coefficientProjectionPre η lTopMarkedFibration.{u}).left)
      (by
        rintro ⟨n⟩ _ ⟨⟨σ, hσ⟩, rfl⟩ k
        have hNat := NatTrans.naturality_apply
          (coefficientProjectionPre η lTopMarkedFibration.{u}).left k.op σ
        change isInverseImageCoeffVertex spaces.{u}
          (((Over.mk (MarkedSSet.coefficientProjection _ lTopMarkedFibration.{u})).left.map k.op)
            ((coefficientProjectionPre η lTopMarkedFibration.{u}).left.app (op n) σ))
        rw [← hNat]
        let v := (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor _ lTopMarkedFibration.{u}).left :
          SSet.{u + 2}).map k.op σ
        have hv : isInverseImageCoeffVertex X v := hσ k
        -- `coefficientVertexFunctor` of `pre fOp v` equals `fOp ≫ coefficientVertexFunctor v` (up to fiber iso)!
        have hbase : (MarkedSSet.coefficientProjection _ lTopMarkedFibration.{u}).app (op ⦋0⦌)
            ((coefficientProjectionPre η lTopMarkedFibration.{u}).left.app (op ⦋0⦌) v) =
            (MarkedSSet.coefficientProjection _ lTopMarkedFibration.{u}).app (op ⦋0⦌) v :=
          ConcreteCategory.congr_hom (NatTrans.congr_app
            (Over.w (coefficientProjectionPre η lTopMarkedFibration.{u})) (op ⦋0⦌)) v
        have hComp := coefficientVertexFunctor_pre_local η
          rlp_lTopMarkedFibration.{u} v
        have : X.Quasicategory := hX.quasicategory
        have : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
        have hCart := isCartesianFibration_lTopMarkedFibration.{u}
        have : InnerFibration lTopMarkedFibration.{u}.hom.hom := hCart.innerFibration
        have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op).Quasicategory :=
          (quasicategory_ulift_iff _).2 quasicategory_op
        have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op).op.Quasicategory := quasicategory_op
        have : (pullback lTopMarkedFibration.{u}.hom.hom
            (SSet.const (X := (Δ[0] : SSet.{u + 2}))
              ((MarkedSSet.coefficientProjection _ lTopMarkedFibration.{u}).app (op ⦋0⦌)
                ((coefficientProjectionPre η lTopMarkedFibration.{u}).left.app
                  (op ⦋0⦌) v)))).Quasicategory :=
          quasicategory_of_innerFibration (pullback.snd _ _)
        have : (pullback lTopMarkedFibration.{u}.hom.hom
            (SSet.const (X := (Δ[0] : SSet.{u + 2}))
              ((MarkedSSet.coefficientProjection _ lTopMarkedFibration.{u}).app (op ⦋0⦌)
                ((coefficientProjectionPre η lTopMarkedFibration.{u}).left.app
                  (op ⦋0⦌) v)))).op.Quasicategory :=
          quasicategory_op
        have : (pullback lTopMarkedFibration.{u}.hom.hom
            (SSet.const (X := (Δ[0] : SSet.{u + 2}))
              ((MarkedSSet.coefficientProjection _ lTopMarkedFibration.{u}).app (op ⦋0⦌) v))).Quasicategory :=
          quasicategory_of_innerFibration (pullback.snd _ _)
        have : (pullback lTopMarkedFibration.{u}.hom.hom
            (SSet.const (X := (Δ[0] : SSet.{u + 2}))
              ((MarkedSSet.coefficientProjection _ lTopMarkedFibration.{u}).app (op ⦋0⦌) v))).op.Quasicategory :=
          quasicategory_op
        have hEqComp : AreEquivalentFunctors
            (SSet.opFunctor.map (coefficientVertexFunctor rlp_lTopMarkedFibration.{u}
              ((coefficientProjectionPre η lTopMarkedFibration.{u}).left.app (op ⦋0⦌) v)))
            (SSet.opFunctor.map η ≫
              SSet.opFunctor.map (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v)) := by
          refine AreEquivalentFunctors.of_iso (Iso.refl _)
            (SSet.opFunctor.mapIso (eqToIso (congrArg
              (fun x ↦ pullback lTopMarkedFibration.{u}.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) x)) hbase))) ?_
          rw [Iso.refl_hom, Category.id_comp, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
          exact congrArg SSet.opFunctor.map hComp
        dsimp only [isInverseImageCoeffVertex]
        exact ⟨(hEqComp.preservesSmallColimits_iff.{u}).2 (preservesSmallColimits_comp hF.1 hv.1),
          hEqComp.isLeftExact_iff.2 (LeftExactInfinityCategories.isLeftExact_comp hF.2 hv.2)⟩))
    (by
      change Subcomplex.lift _ _ ≫ (lTopInverseImageCoeffSub spaces.{u}).ι ≫ _ = _
      rw [Subcomplex.lift_ι_assoc, Category.assoc]
      exact congrArg ((lTopInverseImageCoeffSub X).ι ≫ ·)
        (Over.w (coefficientProjectionPre η lTopMarkedFibration.{u})))

/-- Precomposition with `π^*` induces a morphism
`lTopInverseImageCoeffSub (spaceSliceTopos K) ⟶ lTopInverseImageCoeffSub spaces.{u}` over `(LTop.{u}).op`. -/
def lTopSliceCoeffRestriction (K : spaces.{u} _⦋0⦌) :
    Over.mk (lTopInverseImageCoeffProj (spaceSliceTopos K)) ⟶
      Over.mk (lTopInverseImageCoeffProj spaces.{u}) :=
  lTopCoeffRestrictionAlong (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K)
    (spaceSliceInverseImageOp K) (isInverseImage_spaceSliceInverseImageOp K)

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private def lTopCoeffInitialArrowEvaluation
    (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X)
    (a : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
    (ha : IsInitial ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
      (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    Over.mk (lTopInverseImageCoeffProj X) ⟶
      Over.mk lTopArrowInitialProj.{u} :=
  Over.homMk
    (Subcomplex.lift
      ((lTopInverseImageCoeffSub X).ι ≫
        (coefficientProjectionPre a lTopMarkedFibration.{u}).left)
      (by
        rintro ⟨n⟩ _ ⟨⟨σ, hσ⟩, rfl⟩ k
        have hNat := NatTrans.naturality_apply
          (coefficientProjectionPre a lTopMarkedFibration.{u}).left k.op σ
        change isArrowInitialCoeffVertex.{u}
          (((Over.mk (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2})
            lTopMarkedFibration.{u})).left.map k.op)
            ((coefficientProjectionPre a lTopMarkedFibration.{u}).left.app (op n) σ))
        rw [← hNat]
        let v := (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor _ lTopMarkedFibration.{u}).left :
          SSet.{u + 2}).map k.op σ
        have hv : isInverseImageCoeffVertex X v := hσ k
        have hbase : (MarkedSSet.coefficientProjection _ lTopMarkedFibration.{u}).app (op ⦋0⦌)
            ((coefficientProjectionPre a lTopMarkedFibration.{u}).left.app (op ⦋0⦌) v) =
            (MarkedSSet.coefficientProjection _ lTopMarkedFibration.{u}).app (op ⦋0⦌) v :=
          ConcreteCategory.congr_hom (NatTrans.congr_app
            (Over.w (coefficientProjectionPre a lTopMarkedFibration.{u})) (op ⦋0⦌)) v
        have hComp := coefficientVertexFunctor_pre_local
          a rlp_lTopMarkedFibration.{u} v
        dsimp only [isArrowInitialCoeffVertex]
        have : X.Quasicategory := hX.quasicategory
        have : X.op.Quasicategory := quasicategory_op
        have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op).Quasicategory :=
          (quasicategory_ulift_iff _).2 quasicategory_op
        have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op).op.Quasicategory :=
          quasicategory_op
        have hCart := isCartesianFibration_lTopMarkedFibration.{u}
        have : InnerFibration lTopMarkedFibration.{u}.hom.hom := hCart.innerFibration
        have : (pullback lTopMarkedFibration.{u}.hom.hom
            (SSet.const (X := (Δ[0] : SSet.{u + 2}))
              ((MarkedSSet.coefficientProjection _ lTopMarkedFibration.{u}).app (op ⦋0⦌) v))).Quasicategory :=
          quasicategory_of_innerFibration (pullback.snd _ _)
        have : (pullback lTopMarkedFibration.{u}.hom.hom
            (SSet.const (X := (Δ[0] : SSet.{u + 2}))
              ((MarkedSSet.coefficientProjection _ lTopMarkedFibration.{u}).app (op ⦋0⦌) v))).op.Quasicategory :=
          quasicategory_op
        let v0 : (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op _⦋0⦌ :=
          a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
        have hInitU : IsInitial ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) v0 := ha
        rw [isInitial_iff_isFinal_op] at hInitU
        have hInitV : IsInitial
            (pullback lTopMarkedFibration.{u}.hom.hom
              (SSet.const (X := (Δ[0] : SSet.{u + 2}))
                ((MarkedSSet.coefficientProjection _ lTopMarkedFibration.{u}).app (op ⦋0⦌) v)))
            ((coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v).app (op ⦋0⦌) v0) := by
          rw [isInitial_iff_isFinal_op]
          exact SliceClassification.isFinal_app_of_isLeftExact hv.2 hInitU
        let eIso := eqToIso (congrArg
          (fun x ↦ pullback lTopMarkedFibration.{u}.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) x)) hbase)
        let kv := (coefficientProjectionPre a lTopMarkedFibration.{u}).left.app
          (op ⦋0⦌) v
        have hEqPt : eIso.hom.app (op ⦋0⦌)
            ((coefficientVertexFunctor rlp_lTopMarkedFibration.{u} kv).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 1)) =
            (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v).app (op ⦋0⦌) v0 := by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app hComp (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
          change eIso.hom.app (op ⦋0⦌)
              ((coefficientVertexFunctor rlp_lTopMarkedFibration.{u} kv).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm 1)) =
              (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v).app (op ⦋0⦌)
                (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) at h
          exact h
        have hInitOfEq : ∀ {s₁ s₂ : (LTop.{u} : SSet.{u + 2}).op _⦋0⦌} (hs : s₁ = s₂)
            (x : (pullback lTopMarkedFibration.{u}.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) s₁)) _⦋0⦌),
            IsInitial _ ((eqToIso (congrArg
              (fun t ↦ pullback lTopMarkedFibration.{u}.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) t)) hs)).hom.app
                (op ⦋0⦌) x) →
            IsInitial _ x := by
          rintro _ _ rfl x hx; exact hx
        change IsInitial _ ((coefficientVertexFunctor rlp_lTopMarkedFibration.{u} kv).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1))
        exact hInitOfEq hbase
          ((coefficientVertexFunctor rlp_lTopMarkedFibration.{u} kv).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
          (hEqPt.symm ▸ hInitV)))
    (by
      change Subcomplex.lift _ _ ≫ lTopArrowInitialSub.{u}.ι ≫ _ = _
      rw [Subcomplex.lift_ι_assoc, Category.assoc]
      exact congrArg ((lTopInverseImageCoeffSub X).ι ≫ ·)
        (Over.w (coefficientProjectionPre a lTopMarkedFibration.{u})))

set_option backward.isDefEq.respectTransparency false in
private theorem lTopCoeffInitialArrowEvaluation_left_comp
    (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X)
    (a : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
    (ha : IsInitial ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
      (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    (lTopCoeffInitialArrowEvaluation X hX a ha).left ≫ lTopArrowInitialSub.{u}.ι =
      (lTopInverseImageCoeffSub X).ι ≫ (coefficientProjectionPre a lTopMarkedFibration.{u}).left := by
  simp only [lTopCoeffInitialArrowEvaluation, Over.homMk_left, Subcomplex.lift_ι]

/-- Evaluation at `α_K` induces a morphism
`lTopInverseImageCoeffSub (spaceSliceTopos K) ⟶ lTopArrowInitialSub` over `(LTop.{u}).op`. -/
def lTopSliceCoeffPointedEval (K : spaces.{u} _⦋0⦌) :
    Over.mk (lTopInverseImageCoeffProj (spaceSliceTopos K)) ⟶
      Over.mk lTopArrowInitialProj.{u} :=
  lTopCoeffInitialArrowEvaluation (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K)
    (spaceSliceUnitEdgeOp K) (by
    have hOne : (spaceSliceUnitEdgeOp K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        ULift.up (SSet.opObjEquiv.symm (overcategoryVertex (Edge.id K))) := by
      let v0 : (SSet.uliftFunctor.{u + 2, u + 1}).obj (spaceSliceTopos K).op _⦋0⦌ :=
        ULift.up (SSet.opObjEquiv.symm (overcategoryVertex (Edge.id K)))
      have h := congrArg SSet.yonedaEquiv (spaceSliceUnitEdgeOp_one K)
      have hConst : SSet.yonedaEquiv (SSet.const (X := (Δ[0] : SSet.{u + 2})) v0) = v0 :=
        SSet.yonedaEquiv_const v0
      rw [SSet.yonedaEquiv_comp,
        show SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) =
          stdSimplex.obj₀Equiv.symm 1 from by ext i; fin_cases i; rfl, hConst] at h
      exact h
    rw [hOne, isInitial_ulift_iff, ← isFinal_iff_isInitial_op]
    exact isFinal_overcategoryVertex_id K)

/-- Strict commutativity of the section-comparison square over `(LTop.{u}).op`. -/
theorem lTopSliceCoeffPointedEval_comp_evalZero (K : spaces.{u} _⦋0⦌) :
    lTopSliceCoeffPointedEval K ≫ lTopArrowInitialEvalZero.{u} =
      lTopSliceCoeffRestriction K ≫ lTopSpacesEvalAt K := by
  apply Over.OverMorphism.ext
  have h1 : (lTopSliceCoeffPointedEval K).left ≫ lTopArrowInitialSub.{u}.ι =
      (lTopInverseImageCoeffSub (spaceSliceTopos K)).ι ≫
        (coefficientProjectionPre (spaceSliceUnitEdgeOp K) lTopMarkedFibration.{u}).left := by
    simp only [lTopSliceCoeffPointedEval, lTopCoeffInitialArrowEvaluation, Over.homMk_left, Subcomplex.lift_ι]
  have h2 : (lTopSliceCoeffRestriction K).left ≫ (lTopInverseImageCoeffSub spaces.{u}).ι =
      (lTopInverseImageCoeffSub (spaceSliceTopos K)).ι ≫
        (coefficientProjectionPre (spaceSliceInverseImageOp K) lTopMarkedFibration.{u}).left := by
    simp only [lTopSliceCoeffRestriction, lTopCoeffRestrictionAlong, Over.homMk_left, Subcomplex.lift_ι]
  change (lTopSliceCoeffPointedEval K).left ≫ lTopArrowInitialSub.{u}.ι ≫
      (coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) lTopMarkedFibration.{u}).left =
    (lTopSliceCoeffRestriction K).left ≫ (lTopInverseImageCoeffSub spaces.{u}).ι ≫
      (coefficientProjectionPre (spaceOpPoint K) lTopMarkedFibration.{u}).left
  rw [← Category.assoc, h1, ← Category.assoc, h2, Category.assoc, Category.assoc]
  congr 1
  have hc1 := congrArg Over.Hom.left (coefficientProjectionPre_comp (stdSimplex.δ (1 : Fin 2))
    (spaceSliceUnitEdgeOp K) lTopMarkedFibration.{u})
  have hc2 := congrArg Over.Hom.left (coefficientProjectionPre_comp (spaceOpPoint K)
    (spaceSliceInverseImageOp K) lTopMarkedFibration.{u})
  simp only [Over.comp_left] at hc1 hc2
  rw [← hc1, ← hc2, spaceSliceUnitEdgeOp_zero K]

/-- The strict section-comparison morphism over `(LTop.{u}).op`:
`lTopInverseImageCoeffSub (spaceSliceTopos K) ⟶ lTopArrowInitialSub ×_{Coeff_0(Z)} lTopInverseImageCoeffSub spaces`. -/
def lTopSliceSectionComparison (K : spaces.{u} _⦋0⦌) :
    Over.mk (lTopInverseImageCoeffProj (spaceSliceTopos K)) ⟶
      Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left ≫
        lTopInverseImageCoeffProj spaces.{u}) :=
  Over.homMk
    (pullback.lift (lTopSliceCoeffPointedEval K).left (lTopSliceCoeffRestriction K).left
      (congrArg Over.Hom.left (lTopSliceCoeffPointedEval_comp_evalZero K)))
    (by
      change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ _ = _
      rw [pullback.lift_snd_assoc]
      exact Over.w (lTopSliceCoeffRestriction K))

theorem rightFibrations_lTopSliceSectionPairsProj (K : spaces.{u} _⦋0⦌) :
    rightFibrations (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left ≫
      lTopInverseImageCoeffProj spaces.{u}) :=
  rightFibrations.comp_mem _ _
    (rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      rightFibrations_lTopArrowInitialEvalZero.{u})
    (rightFibrations_lTopInverseImageCoeffProj spaces.{u} isInfinityTopos_spaces.{u})

/-! ### Section 4: Fiberwise proof of `RightFibrationPointwiseEquivalence (lTopSliceSectionComparison K)` -/

/-- For a quasicategory `W` and an `∞`-topos `Y`, the full subcategory of `Fun(U(Yᵒᵖ), W)` spanned
by functors whose opposite preserves `u`-small colimits and is left exact. -/
private abbrev invImgOpSub (Y : SSet.{u + 1}) (W : SSet.{u + 2}) :
    ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj Y.op)).obj W).Subcomplex :=
  fullSubcategory ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj Y.op)).obj W) fun x ↦
    let F := (functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 2, u + 1}).obj Y.op) W).symm
      (HomotopyCategory.objEquiv x)
    PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map F) ∧
      IsLeftExact (SSet.opFunctor.map F)

/-- For a quasicategory `W`, the full subcategory of `Fun(Δ¹, W)` spanned by arrows with initial
target, realized as `arrowTargetPullback` of initial vertices of `W`. -/
private abbrev arrowInitSub (W : SSet.{u + 2}) : SSet.{u + 2} :=
  arrowTargetPullback (fullSubcategory W
    (fun x ↦ stronglyFinal W.op (HomotopyCategory.mk (SSet.opObjEquiv.symm (HomotopyCategory.objEquiv x))))).ι

/-- Source evaluation `arrowInitSub W ⟶ W`. -/
private abbrev arrowInitSource (W : SSet.{u + 2}) : arrowInitSub W ⟶ W :=
  arrowTargetPullbackSource (fullSubcategory W
    (fun x ↦ stronglyFinal W.op (HomotopyCategory.mk (SSet.opObjEquiv.symm (HomotopyCategory.objEquiv x))))).ι

/-- If `W` has an initial object, `arrowInitSource W : arrowInitSub W ⟶ W` is a right fibration. -/
private theorem isRightFibration_arrowInitSource {W : SSet.{u + 2}} [W.Quasicategory]
    (hInit : ∃ o : W _⦋0⦌, IsInitial W o) :
    IsRightFibration (arrowInitSource W) := by
  obtain ⟨o, ho⟩ := hInit
  have : W.op.Quasicategory := quasicategory_op
  let P : ObjectProperty W.HomotopyCategory :=
    fun x ↦ stronglyFinal W.op (HomotopyCategory.mk (SSet.opObjEquiv.symm (HomotopyCategory.objEquiv x)))
  let FSub := fullSubcategory W P
  let Fop : SSet.{u + 2} := fullSubcategory W.op (stronglyFinal W.op)
  have hFopCont := fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk (SSet.opObjEquiv.symm o),
      (stronglyFinal_iff_isFinal _).2 ((isInitial_iff_isFinal_op _).1 ho)⟩
  have : Fop.KanComplex := hFopCont.1
  have : Fop.op.KanComplex := kanComplex_op
  have hIso : FSub.toSSet ≅ Fop.op :=
    { hom :=
        { app := fun n ↦ TypeCat.ofHom (fun x : FSub.toSSet.obj n ↦
            (⟨SSet.opObjEquiv.symm x.1, fun k ↦ x.2 (SimplexCategory.rev.map k)⟩ : Fop.op.obj n))
          naturality := fun ⟨m⟩ ⟨n⟩ ⟨f⟩ ↦ by
            apply ConcreteCategory.hom_ext; rintro ⟨σ, hσ⟩
            simp only [CategoryTheory.types_comp_apply]
            apply Subtype.ext
            change SSet.opObjEquiv.symm (W.map f.op σ) =
              SSet.opObjEquiv.symm (W.map (SimplexCategory.rev.map (SimplexCategory.rev.map f)).op σ)
            exact congrArg (fun φ : n ⟶ m ↦ SSet.opObjEquiv.symm (W.map φ.op σ))
              (SimplexCategory.rev_map_rev_map f).symm }
      inv :=
        { app := fun n ↦ TypeCat.ofHom (fun x : Fop.op.obj n ↦
            (⟨SSet.opObjEquiv x.1, fun k ↦ by
              have hNat : W.op.map (SimplexCategory.rev.map k).op x.1 =
                  SSet.opObjEquiv.symm (W.map k.op (SSet.opObjEquiv x.1)) := by
                change SSet.opObjEquiv.symm (W.map (SimplexCategory.rev.map (SimplexCategory.rev.map k)).op
                  (SSet.opObjEquiv x.1)) = _
                congr 1; exact congrArg (fun φ : ⦋0⦌ ⟶ n.unop ↦ W.map φ.op (SSet.opObjEquiv x.1))
                  (SimplexCategory.rev_map_rev_map k)
              have h1 := x.2 (SimplexCategory.rev.map k)
              rwa [hNat] at h1⟩ : FSub.toSSet.obj n))
          naturality := fun ⟨m⟩ ⟨n⟩ ⟨f⟩ ↦ by
            apply ConcreteCategory.hom_ext; rintro ⟨σ, hσ⟩
            apply Subtype.ext
            change W.map (SimplexCategory.rev.map (SimplexCategory.rev.map f)).op (SSet.opObjEquiv σ) =
              W.map f.op (SSet.opObjEquiv σ)
            exact congrArg (fun φ : n ⟶ m ↦ W.map φ.op (SSet.opObjEquiv σ))
              (SimplexCategory.rev_map_rev_map f) }
      hom_inv_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨σ, hσ⟩
        apply Subtype.ext; exact Equiv.apply_symm_apply SSet.opObjEquiv σ
      inv_hom_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨σ, hσ⟩
        apply Subtype.ext; exact Equiv.symm_apply_apply SSet.opObjEquiv σ }
  have : FSub.toSSet.KanComplex := kanComplex_of_iso_v hIso.symm
  have : IsGroupoid FSub.toSSet.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  have hBif := isBifibration_arrowTargetPullbackProj (C := FSub.toSSet) (D := W) FSub.ι
  rw [isRightFibration_iff_isCartesianFibration_and_isCartesianEdge]
  refine ⟨hBif.isCartesianFibration_snd, fun e ↦ ?_⟩
  have he := (hBif.isCartesianEdge_snd_iff_isIso (Edge.mk' (SSet.yonedaEquiv e))).2 inferInstance
  rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at he

/-- Any categorical equivalence between quasicategories restricts to a categorical equivalence
between isomorphism-closed full subcategories with matching object predicates. -/
private theorem categoricalEquivalences_fullSubcategory_map {E E' : SSet.{v}} [E.Quasicategory] [E'.Quasicategory]
    {Φ : E ⟶ E'} (hΦ : SSet.categoricalEquivalences Φ)
    {P : ObjectProperty E.HomotopyCategory} {P' : ObjectProperty E'.HomotopyCategory}
    (_hP_iso : ∀ {x y : E.HomotopyCategory}, Nonempty (x ≅ y) → (P x ↔ P y))
    (hP'_iso : ∀ {x y : E'.HomotopyCategory}, Nonempty (x ≅ y) → (P' x ↔ P' y))
    (hMatch : ∀ x : E _⦋0⦌, P (HomotopyCategory.mk x) ↔ P' (HomotopyCategory.mk (Φ.app (op ⦋0⦌) x))) :
    SSet.categoricalEquivalences
      (Subcomplex.lift ((fullSubcategory E P).ι ≫ Φ) (by
        rintro ⟨n⟩ _ ⟨⟨σ, hσ⟩, rfl⟩ k
        have hNat := NatTrans.naturality_apply Φ k.op σ
        change P' (HomotopyCategory.mk (E'.map k.op (Φ.app (op n) σ)))
        rw [← hNat, ← hMatch]
        exact hσ k) : (fullSubcategory E P : SSet.{v}) ⟶ (fullSubcategory E' P' : SSet.{v})) := by
  let Φ_P : (fullSubcategory E P : SSet.{v}) ⟶ (fullSubcategory E' P' : SSet.{v}) :=
    Subcomplex.lift ((fullSubcategory E P).ι ≫ Φ) (by
      rintro ⟨n⟩ _ ⟨⟨σ, hσ⟩, rfl⟩ k
      have hNat := NatTrans.naturality_apply Φ k.op σ
      change P' (HomotopyCategory.mk (E'.map k.op (Φ.app (op n) σ)))
      rw [← hNat, ← hMatch]
      exact hσ k)
  have : (fullSubcategory E P : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  have : (fullSubcategory E' P' : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨Ψ, hΦΨ, hΨΦ⟩ := (categoricalEquivalences_iff_exists_inverse Φ).1 hΦ
  have h1 : AreHomotopic (Φ ≫ Ψ) (𝟙 E) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hΦΨ
  have h2 : AreHomotopic (Ψ ≫ Φ) (𝟙 E') := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hΨΦ
  have hΨ_mem : ∀ y : E' _⦋0⦌, P' (HomotopyCategory.mk y) → P (HomotopyCategory.mk (Ψ.app (op ⦋0⦌) y)) := by
    intro y hy
    rw [hMatch]
    obtain ⟨H, hH⟩ := h2.exists_homotopy
    have hIso : IsIso (HomotopyCategory.homMk
        (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy y)) := hH y
    exact (hP'_iso ⟨asIso (HomotopyCategory.homMk
      (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy y))⟩).2 hy
  let Ψ_P : (fullSubcategory E' P' : SSet.{v}) ⟶ (fullSubcategory E P : SSet.{v}) :=
    Subcomplex.lift ((fullSubcategory E' P').ι ≫ Ψ) (by
      rintro ⟨n⟩ _ ⟨⟨σ, hσ⟩, rfl⟩ k
      have hNat := NatTrans.naturality_apply Ψ k.op σ
      change P (HomotopyCategory.mk (E.map k.op (Ψ.app (op n) σ)))
      rw [← hNat]
      exact hΨ_mem _ (hσ k))
  refine (categoricalEquivalences_iff_exists_inverse Φ_P).2 ⟨Ψ_P, ?_, ?_⟩
  · refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (PresheafToposCotensors.areHomotopic_of_comp_fullSubcategory_ι P ?_)
    have hEq : (Φ_P ≫ Ψ_P) ≫ (fullSubcategory E P).ι = (fullSubcategory E P).ι ≫ (Φ ≫ Ψ) := by
      rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc]
    rw [hEq, Category.id_comp]
    exact (h1.comp_left (fullSubcategory E P).ι).trans (by rw [Category.comp_id]; exact AreHomotopic.refl _)
  · refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (PresheafToposCotensors.areHomotopic_of_comp_fullSubcategory_ι P' ?_)
    have hEq : (Ψ_P ≫ Φ_P) ≫ (fullSubcategory E' P').ι = (fullSubcategory E' P').ι ≫ (Ψ ≫ Φ) := by
      rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc]
    rw [hEq, Category.id_comp]
    exact (h2.comp_left (fullSubcategory E' P').ι).trans (by rw [Category.comp_id]; exact AreHomotopic.refl _)

/-- Equivalence core of a full subcategory equals the vertex subcomplex of the equivalence core. -/
private def equivalenceCoreFullSubcategoryIso {E : SSet.{v}} (P : ObjectProperty E.HomotopyCategory) :
    (SSet.equivalenceCore (fullSubcategory E P : SSet.{v}) : SSet.{v}) ≅
      (vertexSubcomplex (SSet.equivalenceCore E : SSet.{v}) (fun x ↦ P (HomotopyCategory.mk x.1)) :
        SSet.{v}) := by
  let D : SSet.{v} := fullSubcategory E P
  let j : D ⟶ E := (fullSubcategory E P).ι
  let V := vertexSubcomplex (SSet.equivalenceCore E : SSet.{v}) (fun x ↦ P (HomotopyCategory.mk x.1))
  let hom : (SSet.equivalenceCore D : SSet.{v}) ⟶ (V : SSet.{v}) :=
    Subcomplex.lift (SSet.equivalenceCoreMap j) (by
      rintro ⟨n⟩ _ ⟨⟨σ, hσ⟩, rfl⟩ k
      have hNat := NatTrans.naturality_apply j k.op σ
      change P (HomotopyCategory.mk (E.map k.op (j.app (op n) σ)))
      rw [← hNat]
      have hVal := (D.map k.op σ).property (𝟙 ⦋0⦌)
      simpa [j] using hVal)
  let toD : (V : SSet.{v}) ⟶ D :=
    Subcomplex.lift (V.ι ≫ (SSet.equivalenceCore E).ι) (by
      rintro ⟨n⟩ _ ⟨⟨⟨σ, hσ⟩, hV⟩, rfl⟩ k
      exact hV k)
  let inv : (V : SSet.{v}) ⟶ (SSet.equivalenceCore D : SSet.{v}) :=
    Subcomplex.lift toD (by
      rintro ⟨n⟩ _ ⟨⟨⟨σ, hσ⟩, hV⟩, rfl⟩ θ
      obtain ⟨I⟩ := hσ θ
      have hMemP (k : SimplexCategory) (τ : E.obj (op k))
          (hτ : ∀ i : Fin (k.len + 1),
            E.map (SimplexCategory.const ⦋0⦌ k i).op τ =
              E.map (SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 0)).op σ ∨
            E.map (SimplexCategory.const ⦋0⦌ k i).op τ =
              E.map (SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 1)).op σ) :
          τ ∈ (fullSubcategory E P).obj (op k) := by
        intro r
        have hc : r = SimplexCategory.const ⦋0⦌ k (r.toOrderHom 0) := by ext a; fin_cases a; rfl
        rw [hc]
        rcases hτ (r.toOrderHom 0) with h1 | h1 <;> rw [h1]
        · exact hV (SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 0))
        · exact hV (SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 1))
      have hSrcE : E.δ 1 (E.map θ.op σ) = E.map (SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 0)).op σ := by
        change E.map (SimplexCategory.δ (1 : Fin 2)).op (E.map θ.op σ) = _
        rw [← Functor.map_comp_apply, ← op_comp]
        exact congrArg (fun φ : ⦋0⦌ ⟶ n ↦ E.map φ.op σ) (by ext a; fin_cases a; rfl)
      have hTgtE : E.δ 0 (E.map θ.op σ) = E.map (SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 1)).op σ := by
        change E.map (SimplexCategory.δ (0 : Fin 2)).op (E.map θ.op σ) = _
        rw [← Functor.map_comp_apply, ← op_comp]
        exact congrArg (fun φ : ⦋0⦌ ⟶ n ↦ E.map φ.op σ) (by ext a; fin_cases a; rfl)
      have hInvMem : I.inv.edge ∈ (fullSubcategory E P).obj (op ⦋1⦌) :=
        hMemP ⦋1⦌ I.inv.edge (fun i ↦ by
          fin_cases i
          · right
            have h0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ ⟨0, by decide⟩ = SimplexCategory.δ (1 : Fin 2) := by
              ext a; fin_cases a; rfl
            rw [show (⟨0, _⟩ : Fin 2) = ⟨0, by decide⟩ from rfl, h0]; exact I.inv.src_eq.trans hTgtE
          · left
            have h1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ ⟨1, by decide⟩ = SimplexCategory.δ (0 : Fin 2) := by
              ext a; fin_cases a; rfl
            rw [show (⟨1, _⟩ : Fin 2) = ⟨1, by decide⟩ from rfl, h1]; exact I.inv.tgt_eq.trans hSrcE)
      have hS1Mem : I.homInvId.simplex ∈ (fullSubcategory E P).obj (op ⦋2⦌) :=
        hMemP ⦋2⦌ I.homInvId.simplex (fun i ↦ by
          fin_cases i
          · left
            have h0 : SimplexCategory.const ⦋0⦌ ⦋2⦌ ⟨0, by decide⟩ =
                SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by ext a; fin_cases a; rfl
            rw [show (⟨0, _⟩ : Fin 3) = ⟨0, by decide⟩ from rfl, h0, op_comp, Functor.map_comp_apply]
            change E.δ 1 (E.δ 2 I.homInvId.simplex) = _; rw [I.homInvId.d₂]; exact hSrcE
          · right
            have h1 : SimplexCategory.const ⦋0⦌ ⦋2⦌ ⟨1, by decide⟩ =
                SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by ext a; fin_cases a; rfl
            rw [show (⟨1, _⟩ : Fin 3) = ⟨1, by decide⟩ from rfl, h1, op_comp, Functor.map_comp_apply]
            change E.δ 0 (E.δ 2 I.homInvId.simplex) = _; rw [I.homInvId.d₂]; exact hTgtE
          · left
            have h2 : SimplexCategory.const ⦋0⦌ ⦋2⦌ ⟨2, by decide⟩ =
                SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by ext a; fin_cases a; rfl
            rw [show (⟨2, _⟩ : Fin 3) = ⟨2, by decide⟩ from rfl, h2, op_comp, Functor.map_comp_apply]
            change E.δ 0 (E.δ 0 I.homInvId.simplex) = _; rw [I.homInvId.d₀]; exact I.inv.tgt_eq.trans hSrcE)
      have hS2Mem : I.invHomId.simplex ∈ (fullSubcategory E P).obj (op ⦋2⦌) :=
        hMemP ⦋2⦌ I.invHomId.simplex (fun i ↦ by
          fin_cases i
          · right
            have h0 : SimplexCategory.const ⦋0⦌ ⦋2⦌ ⟨0, by decide⟩ =
                SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by ext a; fin_cases a; rfl
            rw [show (⟨0, _⟩ : Fin 3) = ⟨0, by decide⟩ from rfl, h0, op_comp, Functor.map_comp_apply]
            change E.δ 1 (E.δ 2 I.invHomId.simplex) = _; rw [I.invHomId.d₂]; exact I.inv.src_eq.trans hTgtE
          · left
            have h1 : SimplexCategory.const ⦋0⦌ ⦋2⦌ ⟨1, by decide⟩ =
                SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by ext a; fin_cases a; rfl
            rw [show (⟨1, _⟩ : Fin 3) = ⟨1, by decide⟩ from rfl, h1, op_comp, Functor.map_comp_apply]
            change E.δ 0 (E.δ 2 I.invHomId.simplex) = _; rw [I.invHomId.d₂]; exact I.inv.tgt_eq.trans hSrcE
          · right
            have h2 : SimplexCategory.const ⦋0⦌ ⦋2⦌ ⟨2, by decide⟩ =
                SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by ext a; fin_cases a; rfl
            rw [show (⟨2, _⟩ : Fin 3) = ⟨2, by decide⟩ from rfl, h2, op_comp, Functor.map_comp_apply]
            change E.δ 0 (E.δ 0 I.invHomId.simplex) = _; rw [I.invHomId.d₀]; exact hTgtE)
      let eD_raw := D.map θ.op (toD.app (op n) ⟨⟨σ, hσ⟩, hV⟩)
      let invD : D.Edge (D.δ 0 eD_raw) (D.δ 1 eD_raw) :=
        Edge.mk ⟨I.inv.edge, hInvMem⟩ (Subtype.ext I.inv.src_eq) (Subtype.ext I.inv.tgt_eq)
      exact ⟨⟨invD,
        Edge.CompStruct.mk ⟨I.homInvId.simplex, hS1Mem⟩
          (Subtype.ext I.homInvId.d₂) (Subtype.ext I.homInvId.d₀) (Subtype.ext I.homInvId.d₁),
        Edge.CompStruct.mk ⟨I.invHomId.simplex, hS2Mem⟩
          (Subtype.ext I.invHomId.d₂) (Subtype.ext I.invHomId.d₀) (Subtype.ext I.invHomId.d₁)⟩⟩)
  refine { hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply (cancel_mono (SSet.equivalenceCore D).ι).1
    apply (cancel_mono j).1
    dsimp only [hom, inv, toD]
    rw [Category.assoc, Category.assoc, Category.id_comp, Subcomplex.lift_ι_assoc,
      Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, SSet.equivalenceCoreMap_ι]
  · apply (cancel_mono V.ι).1
    apply (cancel_mono (SSet.equivalenceCore E).ι).1
    dsimp only [hom, inv, toD]
    rw [Category.assoc, Category.assoc, Category.id_comp, Subcomplex.lift_ι_assoc,
      SSet.equivalenceCoreMap_ι, ← Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]

private theorem equivalenceCoreFullSubcategoryIso_inv_ι {E : SSet.{v}}
    (P : ObjectProperty E.HomotopyCategory) :
    (equivalenceCoreFullSubcategoryIso P).inv ≫ (SSet.equivalenceCore (fullSubcategory E P : SSet.{v})).ι ≫
      (fullSubcategory E P).ι =
      (vertexSubcomplex (SSet.equivalenceCore E : SSet.{v}) (fun x ↦ P (HomotopyCategory.mk x.1))).ι ≫
        (SSet.equivalenceCore E).ι := by
  dsimp only [equivalenceCoreFullSubcategoryIso]
  rw [Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]

private def vertexSubcomplexFiberIso_local {S E K : SSet.{v}} (p : E ⟶ S) (P : E _⦋0⦌ → Prop)
    (s : (Δ[0] : SSet.{v}) ⟶ S) (e : pullback p s ≅ K) (Q : K _⦋0⦌ → Prop)
    (hMatch : ∀ v : (pullback p s) _⦋0⦌, P ((pullback.fst p s).app (op ⦋0⦌) v) ↔ Q (e.hom.app (op ⦋0⦌) v)) :
    pullback ((vertexSubcomplex E P).ι ≫ p) s ≅ (vertexSubcomplex K Q : SSet.{v}) := by
  let homF : pullback ((vertexSubcomplex E P).ι ≫ p) s ⟶ (vertexSubcomplex K Q : SSet.{v}) :=
    Subcomplex.lift
      (pullback.lift (pullback.fst _ s ≫ (vertexSubcomplex E P).ι) (pullback.snd _ s)
        (by rw [Category.assoc]; exact pullback.condition) ≫ e.hom)
      (by
        rintro ⟨n⟩ _ ⟨σ, rfl⟩ k
        let v := (pullback.lift (pullback.fst _ s ≫ (vertexSubcomplex E P).ι) (pullback.snd _ s)
          (by rw [Category.assoc]; exact pullback.condition)).app (op ⦋0⦌)
            ((pullback ((vertexSubcomplex E P).ι ≫ p) s).map k.op σ)
        have hNat := NatTrans.naturality_apply
          (pullback.lift (pullback.fst _ s ≫ (vertexSubcomplex E P).ι) (pullback.snd _ s)
            (by rw [Category.assoc]; exact pullback.condition) ≫ e.hom)
          k.op σ
        change Q (K.map k.op _)
        rw [← hNat]
        apply (hMatch v).1
        have hv : (pullback.fst p s).app (op ⦋0⦌) v =
            ((pullback.fst ((vertexSubcomplex E P).ι ≫ p) s).app (op ⦋0⦌)
              ((pullback ((vertexSubcomplex E P).ι ≫ p) s).map k.op σ)).1 := by
          dsimp only [v]; rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, pullback.lift_fst]; rfl
        rw [hv]
        simpa using ((pullback.fst ((vertexSubcomplex E P).ι ≫ p) s).app (op ⦋0⦌)
          ((pullback ((vertexSubcomplex E P).ι ≫ p) s).map k.op σ)).property (𝟙 ⦋0⦌))
  let invF : (vertexSubcomplex K Q : SSet.{v}) ⟶ pullback ((vertexSubcomplex E P).ι ≫ p) s :=
    pullback.lift
      (Subcomplex.lift ((vertexSubcomplex K Q).ι ≫ e.inv ≫ pullback.fst p s) (by
        rintro ⟨n⟩ _ ⟨⟨σ, hQ⟩, rfl⟩ k
        have hNat := NatTrans.naturality_apply ((vertexSubcomplex K Q).ι ≫ e.inv ≫ pullback.fst p s)
          k.op ⟨σ, hQ⟩
        change P _
        rw [← hNat]
        apply (hMatch (e.inv.app (op ⦋0⦌) (K.map k.op σ))).2
        have hCancel : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (K.map k.op σ)) = K.map k.op σ :=
          ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _
        rw [hCancel]; exact hQ k))
      ((vertexSubcomplex K Q).ι ≫ e.inv ≫ pullback.snd p s)
      (by rw [Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc, pullback.condition,
        Category.assoc, Category.assoc])
  have hHomI : homF ≫ (vertexSubcomplex K Q).ι =
      pullback.lift (pullback.fst _ s ≫ (vertexSubcomplex E P).ι) (pullback.snd _ s)
        (by rw [Category.assoc]; exact pullback.condition) ≫ e.hom := Subcomplex.lift_ι _ _
  have hInvFst : invF ≫ pullback.fst ((vertexSubcomplex E P).ι ≫ p) s =
      Subcomplex.lift ((vertexSubcomplex K Q).ι ≫ e.inv ≫ pullback.fst p s) _ := pullback.lift_fst _ _ _
  refine { hom := homF, inv := invF, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply pullback.hom_ext
    · apply (cancel_mono (vertexSubcomplex E P).ι).1
      rw [Category.assoc, Category.assoc, Category.id_comp, ← Category.assoc invF, hInvFst,
        Subcomplex.lift_ι, ← Category.assoc, hHomI, Category.assoc,
        Iso.hom_inv_id_assoc, pullback.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply (cancel_mono (vertexSubcomplex K Q).ι).1
    rw [Category.assoc, Category.id_comp, hHomI, ← Category.assoc]
    apply (cancel_mono e.inv).1
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hInvFst, Category.assoc, Subcomplex.lift_ι]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem vertexSubcomplexFiberIso_local_hom_ι {S E K : SSet.{v}} (p : E ⟶ S) (P : E _⦋0⦌ → Prop)
    (s : (Δ[0] : SSet.{v}) ⟶ S) (e : pullback p s ≅ K) (Q : K _⦋0⦌ → Prop)
    (hMatch : ∀ v : (pullback p s) _⦋0⦌, P ((pullback.fst p s).app (op ⦋0⦌) v) ↔ Q (e.hom.app (op ⦋0⦌) v)) :
    (vertexSubcomplexFiberIso_local p P s e Q hMatch).hom ≫ (vertexSubcomplex K Q).ι =
      pullback.lift (pullback.fst _ s ≫ (vertexSubcomplex E P).ι) (pullback.snd _ s)
        (by rw [Category.assoc]; exact pullback.condition) ≫ e.hom := by
  dsimp only [vertexSubcomplexFiberIso_local]
  exact Subcomplex.lift_ι _ _

private abbrev isoIhomOp (A X : SSet.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj ((ihom A).obj X).op ≅
      (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj A.op)).obj
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).mapIso (ihomOpIso A X) ≪≫ uliftIhomIsoLocal A.op X.op

private abbrev evK_Q (K : spaces.{u} _⦋0⦌) (Q : SSet.{u + 2}) :
    (invImgOpSub spaces.{u} Q : SSet.{u + 2}) ⟶ Q :=
  (invImgOpSub spaces.{u} Q).ι ≫ evalAtVertex (ULift.up (SSet.opObjEquiv.symm K)) Q

private def rest_Q (K : spaces.{u} _⦋0⦌) (Q : SSet.{u + 2}) [Q.Quasicategory] :
    (invImgOpSub (spaceSliceTopos K) Q : SSet.{u + 2}) ⟶
      (invImgOpSub spaces.{u} Q : SSet.{u + 2}) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let Y := spaceSliceTopos K
  have : Y.Quasicategory := (isInfinityTopos_spaceSliceTopos K).quasicategory
  have : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
  exact Subcomplex.lift ((invImgOpSub Y Q).ι ≫ (MonoidalClosed.pre (spaceSliceInverseImageOp K)).app Q) (by
    rintro ⟨n⟩ _ ⟨⟨σ, hσ⟩, rfl⟩ k
    have hNat := NatTrans.naturality_apply ((MonoidalClosed.pre (spaceSliceInverseImageOp K)).app Q) k.op σ
    change PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map
        ((functionSpaceVertexEquiv (U.obj spaces.{u}.op) Q).symm
          (((ihom (U.obj spaces.{u}.op)).obj Q).map k.op
            (((MonoidalClosed.pre (spaceSliceInverseImageOp K)).app Q).app (op n) σ)))) ∧
      IsLeftExact (SSet.opFunctor.map
        ((functionSpaceVertexEquiv (U.obj spaces.{u}.op) Q).symm
          (((ihom (U.obj spaces.{u}.op)).obj Q).map k.op
            (((MonoidalClosed.pre (spaceSliceInverseImageOp K)).app Q).app (op n) σ))))
    rw [← hNat]
    let F := (functionSpaceVertexEquiv (U.obj Y.op) Q).symm
      (((ihom (U.obj Y.op)).obj Q).map k.op σ)
    have hFv : PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map F) ∧
        IsLeftExact (SSet.opFunctor.map F) := hσ k
    have hEqF : (functionSpaceVertexEquiv (U.obj spaces.{u}.op) Q).symm
        (((MonoidalClosed.pre (spaceSliceInverseImageOp K)).app Q).app (op ⦋0⦌)
          (((ihom (U.obj Y.op)).obj Q).map k.op σ)) = spaceSliceInverseImageOp K ≫ F := by
      apply (functionSpaceVertexEquiv _ Q).injective
      rw [Equiv.apply_symm_apply]
      dsimp only [F, U, Y]
      have h := functionSpaceVertexEquiv_pre (spaceSliceInverseImageOp K)
        ((functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 2, u + 1}).obj (spaceSliceTopos K).op) Q).symm
          (((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj (spaceSliceTopos K).op)).obj Q).map k.op σ))
      simpa only [Equiv.apply_symm_apply] using h
    rw [hEqF, Functor.map_comp]
    have hInv := IsInverseImageFunctor.of_geometricMorphism (spaceSliceMorphism K)
    let hIsoSrc : (U.obj spaces.{u}.op).op ≅ U.obj spaces.{u} :=
      uliftOpIsoLocal spaces.{u}.op ≪≫ U.mapIso (SSet.opFunctorCompOpFunctorIso.app spaces.{u})
    let hIsoTgt : (U.obj Y.op).op ≅ U.obj Y :=
      uliftOpIsoLocal Y.op ≪≫ U.mapIso (SSet.opFunctorCompOpFunctorIso.app Y)
    have hNatOp : SSet.opFunctor.map (spaceSliceInverseImageOp K) ≫ hIsoTgt.hom =
        hIsoSrc.hom ≫ U.map (spaceSliceMorphism K).inverseImage := by
      dsimp only [hIsoSrc, hIsoTgt, spaceSliceInverseImageOp, Iso.trans_hom, Functor.mapIso_hom]
      rw [← Category.assoc,
        show SSet.opFunctor.map (U.map (SSet.opFunctor.map (spaceSliceMorphism K).inverseImage)) ≫
            (uliftOpIsoLocal Y.op).hom =
          (uliftOpIsoLocal spaces.{u}.op).hom ≫
            U.map (SSet.opFunctor.map (SSet.opFunctor.map (spaceSliceMorphism K).inverseImage)) from rfl,
        Category.assoc, Category.assoc (uliftOpIsoLocal spaces.{u}.op).hom,
        ← Functor.map_comp, ← Functor.map_comp]
      congr 1
    have : (U.obj spaces.{u}.op).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
    have : (U.obj Y.op).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
    have : (U.obj spaces.{u}.op).op.Quasicategory := quasicategory_op
    have : (U.obj Y.op).op.Quasicategory := quasicategory_op
    have : (U.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
    have : (U.obj Y).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
    have hEqInv : AreEquivalentFunctors (SSet.opFunctor.map (spaceSliceInverseImageOp K))
        (U.map (spaceSliceMorphism K).inverseImage) :=
      AreEquivalentFunctors.of_iso hIsoSrc hIsoTgt hNatOp
    exact ⟨preservesSmallColimits_comp
        ((hEqInv.preservesSmallColimits_iff.{u}).2
          ((preservesSmallColimits_ulift_iff.{u, u + 1} _).2 hInv.1))
        hFv.1,
      LeftExactInfinityCategories.isLeftExact_comp
        (hEqInv.isLeftExact_iff.2 ((isLeftExact_ulift_iff _).2 hInv.2))
        hFv.2⟩)

private theorem rest_Q_ι (K : spaces.{u} _⦋0⦌) (Q : SSet.{u + 2}) [Q.Quasicategory] :
    rest_Q K Q ≫ (invImgOpSub spaces.{u} Q).ι =
      (invImgOpSub (spaceSliceTopos K) Q).ι ≫ (MonoidalClosed.pre (spaceSliceInverseImageOp K)).app Q :=
  Subcomplex.lift_ι _ _

private def pEval_Q (K : spaces.{u} _⦋0⦌) (Q : SSet.{u + 2}) [Q.Quasicategory] :
    (invImgOpSub (spaceSliceTopos K) Q : SSet.{u + 2}) ⟶ arrowInitSub Q := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let Y := spaceSliceTopos K
  have : Y.Quasicategory := (isInfinityTopos_spaceSliceTopos K).quasicategory
  exact pullback.lift
    ((invImgOpSub Y Q).ι ≫ (MonoidalClosed.pre (spaceSliceUnitEdgeOp K)).app Q)
    (Subcomplex.lift ((invImgOpSub Y Q).ι ≫ (MonoidalClosed.pre (spaceSliceUnitEdgeOp K)).app Q ≫
        arrowEndpoint Q 1) (by
      rintro ⟨n⟩ _ ⟨⟨σ, hσ⟩, rfl⟩ k
      have hNat := NatTrans.naturality_apply
        ((MonoidalClosed.pre (spaceSliceUnitEdgeOp K)).app Q ≫ arrowEndpoint Q 1) k.op σ
      change stronglyFinal Q.op (HomotopyCategory.mk (SSet.opObjEquiv.symm
        (Q.map k.op (((MonoidalClosed.pre (spaceSliceUnitEdgeOp K)).app Q ≫ arrowEndpoint Q 1).app (op n) σ))))
      rw [← hNat, stronglyFinal_iff_isFinal]
      let F := (functionSpaceVertexEquiv (U.obj Y.op) Q).symm
        (((ihom (U.obj Y.op)).obj Q).map k.op σ)
      have hFv := (hσ k).2
      have hPt : ((MonoidalClosed.pre (spaceSliceUnitEdgeOp K)).app Q ≫ arrowEndpoint Q 1).app
          (op ⦋0⦌) (((ihom (U.obj Y.op)).obj Q).map k.op σ) =
          F.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm (overcategoryVertex (Edge.id K)))) := by
        have h1 : (MonoidalClosed.pre (spaceSliceUnitEdgeOp K)).app Q ≫ arrowEndpoint Q 1 =
            evalAtVertex (ULift.up (SSet.opObjEquiv.symm (overcategoryVertex (Edge.id K)))) Q := by
          let v0 : U.obj Y.op _⦋0⦌ := ULift.up (SSet.opObjEquiv.symm (overcategoryVertex (Edge.id K)))
          change (MonoidalClosed.pre (spaceSliceUnitEdgeOp K)).app Q ≫
            evalAtVertex (stdSimplex.obj₀Equiv.symm 1) Q = evalAtVertex v0 Q
          rw [SliceClassification.pre_evaluation]
          have hOne : (spaceSliceUnitEdgeOp K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v0 := by
            have h := congrArg SSet.yonedaEquiv (spaceSliceUnitEdgeOp_one K)
            have hConst : SSet.yonedaEquiv (SSet.const (X := (Δ[0] : SSet.{u + 2})) v0) = v0 :=
              SSet.yonedaEquiv_const v0
            rw [SSet.yonedaEquiv_comp,
              show SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) =
                stdSimplex.obj₀Equiv.symm 1 from by ext i; fin_cases i; rfl, hConst] at h
            exact h
          rw [hOne]
        rw [h1]
        have h2 := evalAtVertex_app_functionSpaceVertexEquiv F
          (ULift.up (SSet.opObjEquiv.symm (overcategoryVertex (Edge.id K))))
        simpa only [F, Equiv.apply_symm_apply] using h2
      rw [hPt]
      have : Y.op.Quasicategory := quasicategory_op
      have : (U.obj Y.op).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
      have : (U.obj Y.op).op.Quasicategory := quasicategory_op
      have : Q.op.Quasicategory := quasicategory_op
      let v0 : U.obj Y.op _⦋0⦌ := ULift.up (SSet.opObjEquiv.symm (overcategoryVertex (Edge.id K)))
      have hInitU : IsInitial (U.obj Y.op) v0 := by
        rw [isInitial_ulift_iff, ← isFinal_iff_isInitial_op]
        exact isFinal_overcategoryVertex_id K
      rw [isInitial_iff_isFinal_op] at hInitU
      exact SliceClassification.isFinal_app_of_isLeftExact hFv hInitU))
    (by rw [Subcomplex.lift_ι, Category.assoc])

private theorem pEval_Q_fst (K : spaces.{u} _⦋0⦌) (Q : SSet.{u + 2}) [Q.Quasicategory] :
    pEval_Q K Q ≫ pullback.fst (arrowEndpoint Q 1) _ =
      (invImgOpSub (spaceSliceTopos K) Q).ι ≫ (MonoidalClosed.pre (spaceSliceUnitEdgeOp K)).app Q :=
  pullback.lift_fst _ _ _

private def compOp (K : spaces.{u} _⦋0⦌) (Q : SSet.{u + 2}) [Q.Quasicategory] :
    (invImgOpSub (spaceSliceTopos K) Q : SSet.{u + 2}) ⟶
      pullback (arrowInitSource Q) (evK_Q K Q) :=
  pullback.lift (pEval_Q K Q) (rest_Q K Q) (by
    let kOp : (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op _⦋0⦌ :=
      ULift.up (SSet.opObjEquiv.symm K)
    change pEval_Q K Q ≫ pullback.fst (arrowEndpoint Q 1) _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) Q =
      rest_Q K Q ≫ (invImgOpSub spaces.{u} Q).ι ≫ evalAtVertex kOp Q
    rw [← Category.assoc, pEval_Q_fst, ← Category.assoc, rest_Q_ι,
      Category.assoc, Category.assoc,
      SliceClassification.pre_evaluation, SliceClassification.pre_evaluation]
    have hZero : (spaceSliceUnitEdgeOp K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (spaceSliceInverseImageOp K).app (op ⦋0⦌) kOp := by
      have h := congrArg SSet.yonedaEquiv (spaceSliceUnitEdgeOp_zero K)
      have hConst : SSet.yonedaEquiv (spaceOpPoint K) = kOp := SSet.yonedaEquiv_const kOp
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
        show SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) =
          stdSimplex.obj₀Equiv.symm 0 from by ext i; fin_cases i; rfl, hConst] at h
      exact h
    rw [hZero])

private def isoInvOp (A X : SSet.{u + 1}) [A.Quasicategory] [X.Quasicategory] :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (inverseImageFunctors A X : SSet.{u + 1}).op ≅
      (invImgOpSub A ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) : SSet.{u + 2}) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  have : X.op.Quasicategory := quasicategory_op
  have : (U.obj X).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have : (U.obj X.op).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  have : (U.obj X.op).op.Quasicategory := quasicategory_op
  have hMatchV : ∀ v : ((ihom A).obj X) _⦋0⦌,
      IsInverseImageFunctor ((functionSpaceVertexEquiv A X).symm v) ↔
        (let F := (functionSpaceVertexEquiv (U.obj A.op) (U.obj X.op)).symm
          ((isoIhomOp A X).hom.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm v) : U.obj ((ihom A).obj X).op _⦋0⦌))
         PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map F) ∧
           IsLeftExact (SSet.opFunctor.map F)) := by
    intro v
    let G := (functionSpaceVertexEquiv A X).symm v
    let F := (functionSpaceVertexEquiv (U.obj A.op) (U.obj X.op)).symm
      ((isoIhomOp A X).hom.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm v) : U.obj ((ihom A).obj X).op _⦋0⦌))
    have hFEq : F = U.map (SSet.opFunctor.map G) := by
      apply (functionSpaceVertexEquiv (U.obj A.op) (U.obj X.op)).injective
      rw [Equiv.apply_symm_apply]
      apply SSet.yonedaEquiv.symm.injective
      apply MonoidalClosed.uncurry_injective
      change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          ((uliftIhomIsoLocal A.op X.op).hom.app (op ⦋0⦌)
            (ULift.up ((ihomOpIso A X).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm v))))) =
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (functionSpaceVertexEquiv (U.obj A.op) (U.obj X.op) (U.map (SSet.opFunctor.map G))))
      rw [uliftIhomIsoLocal_hom_app, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry,
        ihomOpIso_hom_app, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry,
        Equiv.apply_symm_apply]
      have hG : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm v) =
          CartesianMonoidalCategory.fst A Δ[0] ≫ G := by
        have h1 : functionSpaceVertexEquiv A X G = v := Equiv.apply_symm_apply _ _
        rw [← h1]
        change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (SSet.yonedaEquiv (MonoidalClosed.curry (CartesianMonoidalCategory.fst A Δ[0] ≫ G)))) = _
        rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
      have hRHS : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (functionSpaceVertexEquiv (U.obj A.op) (U.obj X.op) (U.map (SSet.opFunctor.map G)))) =
          CartesianMonoidalCategory.fst (U.obj A.op) Δ[0] ≫ U.map (SSet.opFunctor.map G) := by
        change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (SSet.yonedaEquiv (MonoidalClosed.curry
            (CartesianMonoidalCategory.fst (U.obj A.op) Δ[0] ≫ U.map (SSet.opFunctor.map G))))) = _
        rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
      rw [hG, hRHS, Functor.map_comp, Functor.map_comp]
      apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; rintro ⟨⟨a⟩, t⟩
      rfl
    dsimp only
    change IsInverseImageFunctor G ↔
      PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map F) ∧
        IsLeftExact (SSet.opFunctor.map F)
    rw [hFEq]
    let hIsoSrc : (U.obj A.op).op ≅ U.obj A :=
      uliftOpIsoLocal A.op ≪≫ U.mapIso (SSet.opFunctorCompOpFunctorIso.app A)
    let hIsoTgt : (U.obj X.op).op ≅ U.obj X :=
      uliftOpIsoLocal X.op ≪≫ U.mapIso (SSet.opFunctorCompOpFunctorIso.app X)
    have hNatOp : SSet.opFunctor.map (U.map (SSet.opFunctor.map G)) ≫ hIsoTgt.hom =
        hIsoSrc.hom ≫ U.map G := by
      dsimp only [hIsoSrc, hIsoTgt, Iso.trans_hom, Functor.mapIso_hom]
      rw [← Category.assoc,
        show SSet.opFunctor.map (U.map (SSet.opFunctor.map G)) ≫ (uliftOpIsoLocal X.op).hom =
          (uliftOpIsoLocal A.op).hom ≫ U.map (SSet.opFunctor.map (SSet.opFunctor.map G)) from rfl,
        Category.assoc, Category.assoc (uliftOpIsoLocal A.op).hom,
        ← Functor.map_comp, ← Functor.map_comp]
      congr 1
    have : (U.obj A.op).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
    have : (U.obj A.op).op.Quasicategory := quasicategory_op
    have : (U.obj A).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
    have hEqOp : AreEquivalentFunctors (SSet.opFunctor.map (U.map (SSet.opFunctor.map G))) (U.map G) :=
      AreEquivalentFunctors.of_iso hIsoSrc hIsoTgt hNatOp
    exact ⟨fun hG ↦ ⟨(hEqOp.preservesSmallColimits_iff.{u}).2
          ((preservesSmallColimits_ulift_iff.{u, u + 1} G).2 hG.1),
        hEqOp.isLeftExact_iff.2 ((isLeftExact_ulift_iff G).2 hG.2)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(preservesSmallColimits_ulift_iff.{u, u + 1} G).1
          ((hEqOp.preservesSmallColimits_iff.{u}).1 h1),
        (isLeftExact_ulift_iff G).1 (hEqOp.isLeftExact_iff.1 h2)⟩⟩
  let homI : U.obj (inverseImageFunctors A X : SSet.{u + 1}).op ⟶
      (invImgOpSub A (U.obj X.op) : SSet.{u + 2}) :=
    Subcomplex.lift (U.map (SSet.opFunctor.map (inverseImageFunctors A X).ι) ≫ (isoIhomOp A X).hom) (by
      rintro ⟨n⟩ _ ⟨⟨⟨σ, hσ⟩⟩, rfl⟩ k
      have hNat := NatTrans.naturality_apply
        (U.map (SSet.opFunctor.map (inverseImageFunctors A X).ι) ≫ (isoIhomOp A X).hom) k.op ⟨⟨σ, hσ⟩⟩
      change PresheafAmbient.PreservesSmallColimits.{u} _ ∧ IsLeftExact _
      rw [← hNat]
      have hMem : IsInverseImageFunctor ((functionSpaceVertexEquiv A X).symm
          (((ihom A).obj X).map (SimplexCategory.rev.map k).op σ)) :=
        mem_inverseImageFunctors.1 ((inverseImageFunctors A X).map (SimplexCategory.rev.map k).op hσ)
      exact (hMatchV _).1 hMem)
  have hMemInv : ∀ {m : SimplexCategory} (σ0 : ((ihom A).obj X).obj (op m)),
      (∀ t : Δ[m.len] _⦋0⦌, IsInverseImageFunctor ((functionSpaceVertexEquiv A X).symm
        (((ihom A).obj X).map (SimplexCategory.const ⦋0⦌ m (stdSimplex.obj₀Equiv t)).op σ0))) →
      σ0 ∈ (inverseImageFunctors A X).obj (op m) := by
    intro m σ0 hσ0
    have hRange : Subcomplex.range (SSet.yonedaEquiv.symm σ0) ≤ inverseImageFunctors A X := by
      refine range_le_inverseImageFunctors _ fun t ↦ ?_
      have hEqMap : stdSimplex.objEquiv t = SimplexCategory.const ⦋0⦌ m (stdSimplex.obj₀Equiv t) := by
        ext i; fin_cases i; rfl
      rw [SSet.yonedaEquiv_symm_app, hEqMap]; exact hσ0 t
    exact hRange (op m) (mem_range_yonedaEquiv_symm_local σ0)
  let invI : (invImgOpSub A (U.obj X.op) : SSet.{u + 2}) ⟶
      U.obj (inverseImageFunctors A X : SSet.{u + 1}).op :=
    { app := fun n ↦ TypeCat.ofHom (fun x : (invImgOpSub A (U.obj X.op) : SSet.{u + 2}).obj n ↦
        let τ : ((ihom A).obj X).op.obj n := ((isoIhomOp A X).inv.app n x.1).down
        (ULift.up ⟨SSet.opObjEquiv τ, hMemInv (SSet.opObjEquiv τ) fun t ↦ by
          let k : ⦋0⦌ ⟶ n.unop := SimplexCategory.const ⦋0⦌ n.unop (stdSimplex.obj₀Equiv t)
          have h1 := x.2 (SimplexCategory.rev.map k)
          have hBack : (isoIhomOp A X).hom.app (op ⦋0⦌)
              (ULift.up (SSet.opObjEquiv.symm (((ihom A).obj X).map k.op (SSet.opObjEquiv τ))) :
                U.obj ((ihom A).obj X).op _⦋0⦌) =
              ((ihom (U.obj A.op)).obj (U.obj X.op)).map (SimplexCategory.rev.map k).op x.1 := by
            have hNat := NatTrans.naturality_apply (isoIhomOp A X).inv (SimplexCategory.rev.map k).op x.1
            have hCanc := ConcreteCategory.congr_hom (NatTrans.congr_app (isoIhomOp A X).inv_hom_id (op ⦋0⦌))
              (((ihom (U.obj A.op)).obj (U.obj X.op)).map (SimplexCategory.rev.map k).op x.1)
            rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hCanc
            have hNat' : (isoIhomOp A X).inv.app (op ⦋0⦌)
                (((ihom (U.obj A.op)).obj (U.obj X.op)).map (SimplexCategory.rev.map k).op x.1) =
                (ULift.up (SSet.opObjEquiv.symm (((ihom A).obj X).map k.op (SSet.opObjEquiv τ))) :
                  U.obj ((ihom A).obj X).op _⦋0⦌) := by
              refine hNat.trans ?_
              apply ULift.ext
              change SSet.opObjEquiv.symm (((ihom A).obj X).map
                (SimplexCategory.rev.map (SimplexCategory.rev.map k)).op (SSet.opObjEquiv τ)) = _
              congr 1
              exact congrArg (fun φ : ⦋0⦌ ⟶ n.unop ↦ ((ihom A).obj X).map φ.op (SSet.opObjEquiv τ))
                (SimplexCategory.rev_map_rev_map k)
            rw [hNat'] at hCanc
            exact hCanc
          exact (hMatchV _).2 (by rwa [hBack])⟩ :
          (U.obj (inverseImageFunctors A X : SSet.{u + 1}).op).obj n))
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨σ, hσ⟩
        simp only [CategoryTheory.types_comp_apply]
        apply ULift.ext; apply Subtype.ext
        have hNat := NatTrans.naturality_apply (isoIhomOp A X).inv f σ
        exact congrArg (fun x ↦ SSet.opObjEquiv x.down) hNat }
  have hHomI : homI ≫ (invImgOpSub A (U.obj X.op)).ι =
      U.map (SSet.opFunctor.map (inverseImageFunctors A X).ι) ≫ (isoIhomOp A X).hom :=
    Subcomplex.lift_ι _ _
  have hInvIι : invI ≫ U.map (SSet.opFunctor.map (inverseImageFunctors A X).ι) =
      (invImgOpSub A (U.obj X.op)).ι ≫ (isoIhomOp A X).inv := by
    apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; rintro ⟨σ, hσ⟩
    apply ULift.ext; exact Equiv.symm_apply_apply SSet.opObjEquiv _
  refine { hom := homI, inv := invI, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; rintro ⟨⟨σ, hσ⟩⟩
    apply ULift.ext; apply Subtype.ext
    have h1 : (homI ≫ invI ≫ U.map (SSet.opFunctor.map (inverseImageFunctors A X).ι)).app (op n)
        (ULift.up ⟨σ, hσ⟩ : (U.obj (inverseImageFunctors A X : SSet.{u + 1}).op).obj (op n)) =
        (U.map (SSet.opFunctor.map (inverseImageFunctors A X).ι)).app (op n)
          (ULift.up ⟨σ, hσ⟩ : (U.obj (inverseImageFunctors A X : SSet.{u + 1}).op).obj (op n)) := by
      rw [hInvIι, ← Category.assoc, hHomI, Category.assoc, (isoIhomOp A X).hom_inv_id, Category.comp_id]
    exact (congrArg (fun x ↦ SSet.opObjEquiv x.down) h1).trans (Equiv.apply_symm_apply _ _)
  · apply (cancel_mono (invImgOpSub A (U.obj X.op)).ι).1
    rw [Category.assoc, hHomI, ← Category.assoc, hInvIι, Category.assoc,
      (isoIhomOp A X).inv_hom_id, Category.comp_id, Category.id_comp]

private theorem isoInvOp_hom_ι (A X : SSet.{u + 1}) [A.Quasicategory] [X.Quasicategory] :
    (isoInvOp A X).hom ≫ (invImgOpSub A ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)).ι =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map (inverseImageFunctors A X).ι) ≫
        (isoIhomOp A X).hom := by
  dsimp only [isoInvOp]
  exact Subcomplex.lift_ι _ _

private def iso1Op (X : SSet.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj ((ihom (Δ[1] : SSet.{u + 1})).obj X).op ≅
      (ihom (Δ[1] : SSet.{u + 2})).obj ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) :=
  isoIhomOp Δ[1] X ≪≫
    { hom := (MonoidalClosed.pre
        ((LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (stdSimplex.opIso ⦋1⦌).inv)).app
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
      inv := (MonoidalClosed.pre
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (stdSimplex.opIso ⦋1⦌).hom ≫
          (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom)).app
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Category.assoc,
          Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, MonoidalClosed.pre_id, NatTrans.id_app]
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Category.assoc,
          ← Category.assoc ((SSet.uliftFunctor.{u + 2, u + 1}).map _),
          ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id,
          MonoidalClosed.pre_id, NatTrans.id_app] }

private theorem iso1Op_hom_arrowEndpoint_zero (X : SSet.{u + 1}) :
    (iso1Op X).hom ≫ arrowEndpoint ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) 0 =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map (arrowEndpoint X 1)) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  change (U.map (ihomOpIso Δ[1] X).hom ≫ (uliftIhomIsoLocal _ _).hom) ≫
      (MonoidalClosed.pre _).app (U.obj X.op) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) (U.obj X.op) = _
  rw [Category.assoc, SliceClassification.pre_evaluation]
  have hPt : ((LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
      U.map (stdSimplex.opIso ⦋1⦌).inv).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (ULift.up (SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1)) : U.obj (Δ[1] : SSet.{u + 1}).op _⦋0⦌) := by
    apply ULift.ext; apply SSet.opObjEquiv.injective; ext i; fin_cases i; rfl
  rw [hPt, uliftIhomIsoLocal_hom_evalAtVertex, ← Functor.map_comp, ihomOpIso_hom_evalAtVertex]; rfl

private theorem iso1Op_hom_arrowEndpoint_one (X : SSet.{u + 1}) :
    (iso1Op X).hom ≫ arrowEndpoint ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) 1 =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map (arrowEndpoint X 0)) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  change (U.map (ihomOpIso Δ[1] X).hom ≫ (uliftIhomIsoLocal _ _).hom) ≫
      (MonoidalClosed.pre _).app (U.obj X.op) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (U.obj X.op) = _
  rw [Category.assoc, SliceClassification.pre_evaluation]
  have hPt : ((LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
      U.map (stdSimplex.opIso ⦋1⦌).inv).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (ULift.up (SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) : U.obj (Δ[1] : SSet.{u + 1}).op _⦋0⦌) := by
    apply ULift.ext; apply SSet.opObjEquiv.injective; ext i; fin_cases i; rfl
  rw [hPt, uliftIhomIsoLocal_hom_evalAtVertex, ← Functor.map_comp, ihomOpIso_hom_evalAtVertex]; rfl

private theorem isoArrOp_range (X : SSet.{u + 1}) [X.Quasicategory] :
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    Subcomplex.range (U.map (SSet.opFunctor.map (pointedObjects X).ι) ≫ (iso1Op X).hom ≫
        arrowEndpoint (U.obj X.op) 1) ≤
      fullSubcategory (U.obj X.op)
        (fun x ↦ stronglyFinal (U.obj X.op).op
          (HomotopyCategory.mk (SSet.opObjEquiv.symm (HomotopyCategory.objEquiv x)))) := by
  intro U
  have : X.op.Quasicategory := quasicategory_op
  have : (U.obj X.op).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  have : (U.obj X.op).op.Quasicategory := quasicategory_op
  have hEnd1 := iso1Op_hom_arrowEndpoint_one X
  rintro ⟨n⟩ _ ⟨⟨⟨σ, hσ⟩⟩, rfl⟩ k
  have hNat := NatTrans.naturality_apply
    (U.map (SSet.opFunctor.map (pointedObjects X).ι) ≫ (iso1Op X).hom ≫
      arrowEndpoint (U.obj X.op) 1) k.op
    (ULift.up ⟨σ, hσ⟩ : (U.obj (pointedObjects X : SSet.{u + 1}).op).obj (op n))
  change stronglyFinal (U.obj X.op).op
    (HomotopyCategory.mk (SSet.opObjEquiv.symm (HomotopyCategory.objEquiv (HomotopyCategory.mk _))))
  rw [objEquiv_mk_local, stronglyFinal_iff_isFinal, objEquiv_mk_local, ← hNat]
  have hσ' : σ ∈ (fullSubcategory ((ihom (Δ[1] : SSet.{u + 1})).obj X)
      (fun f ↦ stronglyFinal X ((SSet.mapHomotopyCategory (arrowEndpoint X 0)).obj f))).obj
      (SimplexCategory.rev.op.obj (op n)) :=
    pointedObjects_eq_fullSubcategory X ▸ hσ
  have hMem := hσ' (SimplexCategory.rev.map k)
  change stronglyFinal X (HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌)
    (((ihom (Δ[1] : SSet.{u + 1})).obj X).map (SimplexCategory.rev.map k).op σ))) at hMem
  rw [stronglyFinal_iff_isFinal, objEquiv_mk_local] at hMem
  have hOp : IsFinal (U.obj X.op).op
      (SSet.opObjEquiv.symm ((U.map (SSet.opFunctor.map (arrowEndpoint X 0))).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm (((ihom Δ[1]).obj X).map (SimplexCategory.rev.map k).op σ)) :
          U.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X).op _⦋0⦌))) := by
    rw [← isInitial_iff_isFinal_op]
    change IsInitial (U.obj X.op)
      (ULift.up (SSet.opObjEquiv.symm ((arrowEndpoint X 0).app (op ⦋0⦌)
        (((ihom (Δ[1] : SSet.{u + 1})).obj X).map (SimplexCategory.rev.map k).op σ))))
    rw [isInitial_ulift_iff, ← isFinal_iff_isInitial_op]
    exact hMem
  have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hEnd1 (op ⦋0⦌))
    (ULift.up (SSet.opObjEquiv.symm (((ihom Δ[1]).obj X).map (SimplexCategory.rev.map k).op σ)) :
      U.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X).op _⦋0⦌)
  change IsFinal (U.obj X.op).op (SSet.opObjEquiv.symm
    (((iso1Op X).hom ≫ arrowEndpoint (U.obj X.op) 1).app (op ⦋0⦌)
      (ULift.up (SSet.opObjEquiv.symm (((ihom Δ[1]).obj X).map (SimplexCategory.rev.map k).op σ)))))
  rw [hApp]; exact hOp

private theorem isFinal_of_isFinal_uliftOp {X : SSet.{u + 1}} (x : X _⦋0⦌)
    (h : IsFinal ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op).op
      (SSet.opObjEquiv.symm (ULift.up (SSet.opObjEquiv.symm x)))) :
    IsFinal X x := by
  have h1 : IsFinal ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op.op)
      (ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x))) :=
    h.map_iso (uliftOpIsoLocal X.op)
  have h2 : IsFinal X.op.op (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x)) :=
    (isFinal_ulift_iff.{u + 1, u + 2}).1 h1
  exact h2.map_iso (SSet.opFunctorCompOpFunctorIso.app X)

private theorem mem_pointedObjects_of_vertex_isFinal (X : SSet.{u + 1}) [X.Quasicategory]
    (n : SimplexCategoryᵒᵖ) (σ₀ : ((ihom (Δ[1] : SSet.{u + 1})).obj X).obj n)
    (h : ∀ k : ⦋0⦌ ⟶ n.unop,
      IsFinal X ((arrowEndpoint X 0).app (op ⦋0⦌)
        (((ihom (Δ[1] : SSet.{u + 1})).obj X).map k.op σ₀))) :
    σ₀ ∈ (pointedObjects X).obj n := by
  rw [pointedObjects_eq_fullSubcategory X]
  intro k
  change stronglyFinal X (HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌)
    (((ihom (Δ[1] : SSet.{u + 1})).obj X).map k.op σ₀)))
  rw [stronglyFinal_iff_isFinal, objEquiv_mk_local]
  exact h k

private theorem isFinal_of_stronglyFinal_opMk {Y : SSet.{u + 2}} [Y.Quasicategory]
    {z : Y _⦋0⦌}
    (h : stronglyFinal Y.op
      (HomotopyCategory.mk (SSet.opObjEquiv.symm (HomotopyCategory.objEquiv (HomotopyCategory.mk z))))) :
    IsFinal Y.op (SSet.opObjEquiv.symm z) := by
  have : Y.op.Quasicategory := quasicategory_op
  rw [stronglyFinal_iff_isFinal, objEquiv_mk_local, objEquiv_mk_local] at h
  exact h

private theorem isoArrOp_inv_mem_aux (X : SSet.{u + 1}) [X.Quasicategory]
    (n : SimplexCategoryᵒᵖ)
    (τ : ((ihom (Δ[1] : SSet.{u + 1})).obj X).op.obj n)
    (v : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op).obj n)
    (hE : ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map (arrowEndpoint X 0))).app n
      (ULift.up τ : ((SSet.uliftFunctor.{u + 2, u + 1}).obj ((ihom (Δ[1] : SSet.{u + 1})).obj X).op).obj n) = v)
    (hP : ∀ k : ⦋0⦌ ⟶ (SimplexCategory.rev.op.obj n).unop,
      IsFinal ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op).op
        (SSet.opObjEquiv.symm (((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op).map (SimplexCategory.rev.map k).op v))) :
    SSet.opObjEquiv τ ∈ (pointedObjects X).obj (SimplexCategory.rev.op.obj n) := by
  rcases n with ⟨⟨m⟩⟩
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  refine mem_pointedObjects_of_vertex_isFinal X (SimplexCategory.rev.op.obj (op ⦋m⦌)) (SSet.opObjEquiv τ) fun k ↦ ?_
  have hV := congrArg (fun x ↦ (U.obj X.op).map (SimplexCategory.rev.map k).op x) hE
  have hNatE : (U.map (SSet.opFunctor.map (arrowEndpoint X 0))).app (op ⦋0⦌)
      ((U.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X).op).map (SimplexCategory.rev.map k).op
        (ULift.up τ : (U.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X).op).obj (op ⦋m⦌))) =
      (U.obj X.op).map (SimplexCategory.rev.map k).op
        ((U.map (SSet.opFunctor.map (arrowEndpoint X 0))).app (op ⦋m⦌)
          (ULift.up τ : (U.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X).op).obj (op ⦋m⦌))) :=
    NatTrans.naturality_apply (U.map (SSet.opFunctor.map (arrowEndpoint X 0)))
      (SimplexCategory.rev.map k).op
      (ULift.up τ : (U.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X).op).obj (op ⦋m⦌))
  change (U.obj X.op).map (SimplexCategory.rev.map k).op
      ((U.map (SSet.opFunctor.map (arrowEndpoint X 0))).app (op ⦋m⦌)
        (ULift.up τ : (U.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X).op).obj (op ⦋m⦌))) = _ at hV
  rw [← hNatE] at hV
  have hV' : ((arrowEndpoint X 0).app (op ⦋0⦌)
      (((ihom Δ[1]).obj X).map k.op (SSet.opObjEquiv τ))) =
      SSet.opObjEquiv ((U.obj X.op).map (SimplexCategory.rev.map k).op v).down := by
    have h2 := congrArg (fun u : (U.obj X.op) _⦋0⦌ ↦ SSet.opObjEquiv u.down) hV
    refine Eq.trans ?_ h2
    change (arrowEndpoint X 0).app (op ⦋0⦌) (((ihom Δ[1]).obj X).map k.op (SSet.opObjEquiv τ)) =
      (arrowEndpoint X 0).app (op ⦋0⦌)
        (((ihom Δ[1]).obj X).map (SimplexCategory.rev.map (SimplexCategory.rev.map k)).op (SSet.opObjEquiv τ))
    exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋m⦌ ↦
      (arrowEndpoint X 0).app (op ⦋0⦌) (((ihom Δ[1]).obj X).map φ.op (SSet.opObjEquiv τ)))
      (SimplexCategory.rev_map_rev_map k).symm
  rw [hV']
  have hEqU : (ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv
      ((U.obj X.op).map (SimplexCategory.rev.map k).op v).down)) : (U.obj X.op) _⦋0⦌) =
      (U.obj X.op).map (SimplexCategory.rev.map k).op v := by
    apply ULift.ext; exact Equiv.symm_apply_apply SSet.opObjEquiv _
  exact isFinal_of_isFinal_uliftOp _ (by rw [hEqU]; exact hP k)

private theorem isoArrOp_inv_mem (X : SSet.{u + 1}) [X.Quasicategory] (n : SimplexCategoryᵒᵖ)
    (σ : (arrowInitSub ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)).obj n) :
    SSet.opObjEquiv (((iso1Op X).inv.app n
      ((pullback.fst (arrowEndpoint ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) 1) _).app n σ)).down) ∈
      (pointedObjects X).obj (SimplexCategory.rev.op.obj n) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let initSubUX := fullSubcategory (U.obj X.op)
    (fun x ↦ stronglyFinal (U.obj X.op).op
      (HomotopyCategory.mk (SSet.opObjEquiv.symm (HomotopyCategory.objEquiv x))))
  let pArrFst : arrowInitSub (U.obj X.op) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj (U.obj X.op) :=
    pullback.fst (arrowEndpoint (U.obj X.op) 1) initSubUX.ι
  let pArrSnd : arrowInitSub (U.obj X.op) ⟶ (initSubUX : SSet.{u + 2}) :=
    pullback.snd (arrowEndpoint (U.obj X.op) 1) initSubUX.ι
  have : (U.obj X.op).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  have : (U.obj X.op).op.Quasicategory := quasicategory_op
  refine isoArrOp_inv_mem_aux X n (((iso1Op X).inv.app n (pArrFst.app n σ)).down) (pArrSnd.app n σ).1 ?_ ?_
  · have hCond : (arrowEndpoint (U.obj X.op) 1).app n (pArrFst.app n σ) = (pArrSnd.app n σ).1 := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := arrowEndpoint (U.obj X.op) 1) (g := initSubUX.ι)) n) σ
      rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
      exact h
    have hBack : (iso1Op X).hom.app n ((iso1Op X).inv.app n (pArrFst.app n σ)) = pArrFst.app n σ := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (iso1Op X).inv_hom_id n) (pArrFst.app n σ)
      simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app, ConcreteCategory.id_apply] using h
    have h1 : (U.map (SSet.opFunctor.map (arrowEndpoint X 0))).app n
        ((iso1Op X).inv.app n (pArrFst.app n σ)) =
        (arrowEndpoint (U.obj X.op) 1).app n
          ((iso1Op X).hom.app n ((iso1Op X).inv.app n (pArrFst.app n σ))) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (iso1Op_hom_arrowEndpoint_one X) n)
        ((iso1Op X).inv.app n (pArrFst.app n σ))
      simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using h.symm
    exact h1.trans ((congrArg ((arrowEndpoint (U.obj X.op) 1).app n) hBack).trans hCond)
  · intro k
    exact isFinal_of_stronglyFinal_opMk ((pArrSnd.app n σ).property (SimplexCategory.rev.map k))

private def isoArrOp (X : SSet.{u + 1}) [X.Quasicategory] :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (pointedObjects X : SSet.{u + 1}).op ≅
      arrowInitSub ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let homA : U.obj (pointedObjects X : SSet.{u + 1}).op ⟶ arrowInitSub (U.obj X.op) :=
    pullback.lift (U.map (SSet.opFunctor.map (pointedObjects X).ι) ≫ (iso1Op X).hom)
      (Subcomplex.lift (U.map (SSet.opFunctor.map (pointedObjects X).ι) ≫ (iso1Op X).hom ≫
          arrowEndpoint (U.obj X.op) 1) (isoArrOp_range X))
      (by rw [Subcomplex.lift_ι, Category.assoc])
  let initSubUX := fullSubcategory (U.obj X.op)
    (fun x ↦ stronglyFinal (U.obj X.op).op (HomotopyCategory.mk (SSet.opObjEquiv.symm (HomotopyCategory.objEquiv x))))
  let pArrFst : arrowInitSub (U.obj X.op) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj (U.obj X.op) :=
    pullback.fst (arrowEndpoint (U.obj X.op) 1) initSubUX.ι
  let pArrSnd : arrowInitSub (U.obj X.op) ⟶ (initSubUX : SSet.{u + 2}) :=
    pullback.snd (arrowEndpoint (U.obj X.op) 1) initSubUX.ι
  let invA : arrowInitSub (U.obj X.op) ⟶ U.obj (pointedObjects X : SSet.{u + 1}).op :=
    { app := fun n ↦ TypeCat.ofHom (fun σ : (arrowInitSub (U.obj X.op)).obj n ↦
        let τ : ((ihom (Δ[1] : SSet.{u + 1})).obj X).op.obj n := ((iso1Op X).inv.app n (pArrFst.app n σ)).down
        (ULift.up ⟨SSet.opObjEquiv τ, isoArrOp_inv_mem X n σ⟩ :
          (U.obj (pointedObjects X : SSet.{u + 1}).op).obj n))
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext; intro σ
        simp only [CategoryTheory.types_comp_apply]
        apply ULift.ext; apply Subtype.ext
        have hNat := NatTrans.naturality_apply (pArrFst ≫ (iso1Op X).inv) f σ
        exact congrArg (fun x ↦ SSet.opObjEquiv x.down) hNat }
  have hHomAFst : homA ≫ pArrFst = U.map (SSet.opFunctor.map (pointedObjects X).ι) ≫ (iso1Op X).hom :=
    pullback.lift_fst _ _ _
  have hInvAι : invA ≫ U.map (SSet.opFunctor.map (pointedObjects X).ι) = pArrFst ≫ (iso1Op X).inv := by
    apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro σ
    apply ULift.ext; exact Equiv.symm_apply_apply SSet.opObjEquiv _
  refine { hom := homA, inv := invA, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; rintro ⟨⟨σ, hσ⟩⟩
    apply ULift.ext; apply Subtype.ext
    have h1 : (homA ≫ invA ≫ U.map (SSet.opFunctor.map (pointedObjects X).ι)).app (op n)
        (ULift.up ⟨σ, hσ⟩ : (U.obj (pointedObjects X : SSet.{u + 1}).op).obj (op n)) =
        (U.map (SSet.opFunctor.map (pointedObjects X).ι)).app (op n)
          (ULift.up ⟨σ, hσ⟩ : (U.obj (pointedObjects X : SSet.{u + 1}).op).obj (op n)) := by
      rw [hInvAι, ← Category.assoc, hHomAFst, Category.assoc, (iso1Op X).hom_inv_id, Category.comp_id]
    exact (congrArg (fun x ↦ SSet.opObjEquiv x.down) h1).trans (Equiv.apply_symm_apply _ _)
  · apply pullback.hom_ext
    · change (invA ≫ homA) ≫ pArrFst = 𝟙 _ ≫ pArrFst
      rw [Category.assoc, hHomAFst, ← Category.assoc, hInvAι, Category.assoc, (iso1Op X).inv_hom_id,
        Category.comp_id, Category.id_comp]
    · apply (cancel_mono initSubUX.ι).1
      change ((invA ≫ homA) ≫ pArrSnd) ≫ initSubUX.ι = (𝟙 _ ≫ pArrSnd) ≫ initSubUX.ι
      rw [Category.assoc, Category.id_comp, ← pullback.condition, ← Category.assoc,
        Category.assoc invA, hHomAFst, ← Category.assoc, hInvAι, Category.assoc pArrFst,
        (iso1Op X).inv_hom_id, Category.comp_id]

private theorem isoArrOp_hom_fst (X : SSet.{u + 1}) [X.Quasicategory] :
    (isoArrOp X).hom ≫ pullback.fst (arrowEndpoint ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) 1) _ =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map (pointedObjects X).ι) ≫ (iso1Op X).hom :=
  pullback.lift_fst _ _ _

private theorem categoricalEquivalences_compOp_ulift (K : spaces.{u} _⦋0⦌)
    (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X) :
    let : X.Quasicategory := hX.quasicategory
    let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op).Quasicategory :=
      (quasicategory_ulift_iff _).2 quasicategory_op
    SSet.categoricalEquivalences (compOp K ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let Y := spaceSliceTopos K
  have : Y.Quasicategory := (isInfinityTopos_spaceSliceTopos K).quasicategory
  have : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
  have : X.Quasicategory := hX.quasicategory
  have : X.op.Quasicategory := quasicategory_op
  have : (U.obj X.op).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  have : (U.obj X.op).op.Quasicategory := quasicategory_op
  have hCatSlice : SSet.categoricalEquivalences
      (SliceClassification.sectionComparison
        (IsInverseImageFunctor.of_geometricMorphism (spaceSliceMorphism K))
        (spaceSliceUnitEdge K) (isFinal_overcategoryVertex_id K) X) :=
    categoricalEquivalences_sectionComparison_slice
      isInfinityTopos_spaces.{u} (spaceSliceMorphism K) (spaceSliceUnit K)
      (spaceSliceUnit_isUnit K) (spaceSliceUnitEdge K) rfl (isFinal_overcategoryVertex_id K) hX
  have hCatOpU : SSet.categoricalEquivalences
      (U.map (SSet.opFunctor.map (SliceClassification.sectionComparison
        (IsInverseImageFunctor.of_geometricMorphism (spaceSliceMorphism K))
        (spaceSliceUnitEdge K) (isFinal_overcategoryVertex_id K) X))) :=
    categoricalEquivalences_uliftFunctor_map ((SSet.categoricalEquivalences_op_iff _).2 hCatSlice)
  let _ : PreservesLimitsOfShape WalkingCospan U := by unfold U SSet.uliftFunctor; infer_instance
  let _ : PreservesLimits SSet.opFunctor.{u + 1} :=
    SSet.opEquivalence.{u + 1}.toAdjunction.rightAdjoint_preservesLimits
  have hPbPairs : IsPullback
      (U.map (SSet.opFunctor.map (pullback.fst (pointedObjectsTarget X) (inverseImageEvaluation K X))) ≫
        (isoArrOp X).hom)
      (U.map (SSet.opFunctor.map (pullback.snd (pointedObjectsTarget X) (inverseImageEvaluation K X))) ≫
        (isoInvOp spaces.{u} X).hom)
      (arrowInitSource (U.obj X.op)) (evK_Q K (U.obj X.op)) := by
    have hPb0 := ((IsPullback.of_hasPullback (pointedObjectsTarget X)
      (inverseImageEvaluation K X)).map SSet.opFunctor).map U
    refine hPb0.of_iso (Iso.refl _) (isoArrOp X) (isoInvOp spaces.{u} X) (Iso.refl _)
      (Category.id_comp _).symm (Category.id_comp _).symm ?_ ?_
    · rw [Iso.refl_hom, Category.comp_id]
      change U.map (SSet.opFunctor.map ((pointedObjects X).ι ≫ arrowEndpoint X 1)) =
        (isoArrOp X).hom ≫ pullback.fst (arrowEndpoint (U.obj X.op) 1) _ ≫ arrowEndpoint (U.obj X.op) 0
      rw [Functor.map_comp, Functor.map_comp, ← iso1Op_hom_arrowEndpoint_zero X, ← Category.assoc]
      exact (congrArg (· ≫ arrowEndpoint (U.obj X.op) 0) (isoArrOp_hom_fst X)).symm
    · rw [Iso.refl_hom, Category.comp_id]
      change U.map (SSet.opFunctor.map ((inverseImageFunctors spaces.{u} X).ι ≫ evalAtVertex K X)) =
        (isoInvOp spaces.{u} X).hom ≫ (invImgOpSub spaces.{u} (U.obj X.op)).ι ≫
          evalAtVertex (ULift.up (SSet.opObjEquiv.symm K)) (U.obj X.op)
      rw [← Category.assoc, isoInvOp_hom_ι, Category.assoc]
      dsimp only [isoIhomOp, Iso.trans_hom, Functor.mapIso_hom]
      rw [Category.assoc, uliftIhomIsoLocal_hom_evalAtVertex, ← Functor.map_comp,
        ihomOpIso_hom_evalAtVertex, ← Functor.map_comp, ← Functor.map_comp]
  have hIsoIhomPre : ∀ {A₁ A₂ : SSet.{u + 1}} (k : A₁ ⟶ A₂),
      U.map (SSet.opFunctor.map ((MonoidalClosed.pre k).app X)) ≫ (isoIhomOp A₁ X).hom =
        (isoIhomOp A₂ X).hom ≫ (MonoidalClosed.pre (U.map (SSet.opFunctor.map k))).app (U.obj X.op) := by
    intro A₁ A₂ k
    dsimp only [isoIhomOp, Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc, ← Functor.map_comp, ihomOpIso_natural_pre, Functor.map_comp,
      Category.assoc, uliftIhomIsoLocal_natural_pre, ← Category.assoc]
  have hSqUX : (isoInvOp Y X).hom ≫ compOp K (U.obj X.op) =
      U.map (SSet.opFunctor.map (SliceClassification.sectionComparison
        (IsInverseImageFunctor.of_geometricMorphism (spaceSliceMorphism K))
        (spaceSliceUnitEdge K) (isFinal_overcategoryVertex_id K) X)) ≫
      hPbPairs.isoPullback.hom := by
    have hSecFst : SliceClassification.sectionComparison
        (IsInverseImageFunctor.of_geometricMorphism (spaceSliceMorphism K))
        (spaceSliceUnitEdge K) (isFinal_overcategoryVertex_id K) X ≫
        pullback.fst (pointedObjectsTarget X) (inverseImageEvaluation K X) ≫
        (pointedObjects X).ι =
        (inverseImageFunctors Y X).ι ≫
          (MonoidalClosed.pre (SSet.yonedaEquiv.symm (spaceSliceUnitEdge K).edge)).app X := by
      rw [SliceClassification.sectionComparison_fst_assoc, inverseImagePointedEvaluation_ι]
    have hSecSnd : SliceClassification.sectionComparison
        (IsInverseImageFunctor.of_geometricMorphism (spaceSliceMorphism K))
        (spaceSliceUnitEdge K) (isFinal_overcategoryVertex_id K) X ≫
        pullback.snd (pointedObjectsTarget X) (inverseImageEvaluation K X) ≫
        (inverseImageFunctors spaces.{u} X).ι =
        (inverseImageFunctors Y X).ι ≫
          (MonoidalClosed.pre (spaceSliceMorphism K).inverseImage).app X := by
      rw [SliceClassification.sectionComparison_snd_assoc, inverseImageRestriction_ι]
    have hFstMatch : (isoInvOp Y X).hom ≫ pEval_Q K (U.obj X.op) ≫
        pullback.fst (arrowEndpoint (U.obj X.op) 1) _ =
        U.map (SSet.opFunctor.map (SliceClassification.sectionComparison
          (IsInverseImageFunctor.of_geometricMorphism (spaceSliceMorphism K))
          (spaceSliceUnitEdge K) (isFinal_overcategoryVertex_id K) X)) ≫
        U.map (SSet.opFunctor.map (pullback.fst (pointedObjectsTarget X) (inverseImageEvaluation K X))) ≫
        (isoArrOp X).hom ≫ pullback.fst (arrowEndpoint (U.obj X.op) 1) _ := by
      rw [pEval_Q_fst, ← Category.assoc, isoInvOp_hom_ι, Category.assoc,
        isoArrOp_hom_fst, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      have h1 : (iso1Op X).hom = (isoIhomOp Δ[1] X).hom ≫
          (MonoidalClosed.pre
            ((LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
              U.map (stdSimplex.opIso ⦋1⦌).inv)).app (U.obj X.op) := rfl
      rw [Category.assoc (SliceClassification.sectionComparison _ _ _ _), hSecFst,
        Functor.map_comp, Functor.map_comp, h1]
      conv_rhs =>
        rw [Category.assoc,
          ← Category.assoc (U.map (SSet.opFunctor.map ((MonoidalClosed.pre _).app X))),
          hIsoIhomPre, Category.assoc ((isoIhomOp Y X).hom)]
      rw [Category.assoc (U.map (SSet.opFunctor.map (inverseImageFunctors Y X).ι))]
      refine congrArg (U.map (SSet.opFunctor.map (inverseImageFunctors Y X).ι) ≫
        (isoIhomOp Y X).hom ≫ ·) ?_
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
      congr 2
    have hCompFst : compOp K (U.obj X.op) ≫ pullback.fst (arrowInitSource (U.obj X.op)) (evK_Q K (U.obj X.op)) =
        pEval_Q K (U.obj X.op) := pullback.lift_fst _ _ _
    have hCompSnd : compOp K (U.obj X.op) ≫ pullback.snd (arrowInitSource (U.obj X.op)) (evK_Q K (U.obj X.op)) =
        rest_Q K (U.obj X.op) := pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc, hCompFst, Category.assoc, hPbPairs.isoPullback_hom_fst]
      apply pullback.hom_ext
      · simpa only [Category.assoc] using hFstMatch
      · apply (cancel_mono (fullSubcategory _ _).ι).1
        rw [Category.assoc, Category.assoc, ← pullback.condition,
          Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc, ← Category.assoc]
        simpa only [Category.assoc] using congrArg (· ≫ arrowEndpoint (U.obj X.op) 1) hFstMatch
    · apply (cancel_mono (invImgOpSub spaces.{u} (U.obj X.op)).ι).1
      conv_lhs => rw [Category.assoc, Category.assoc, ← Category.assoc (compOp _ _), hCompSnd,
        rest_Q_ι, ← Category.assoc, isoInvOp_hom_ι, Category.assoc]
      conv_rhs => rw [Category.assoc, Category.assoc, ← Category.assoc hPbPairs.isoPullback.hom,
        hPbPairs.isoPullback_hom_snd, Category.assoc, isoInvOp_hom_ι,
        ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
        ← Functor.map_comp, ← Functor.map_comp,
        Category.assoc (SliceClassification.sectionComparison _ _ _ _), hSecSnd,
        Functor.map_comp, Functor.map_comp, Category.assoc, hIsoIhomPre]
      rfl
  have : IsIso (isoInvOp Y X).hom := Iso.isIso_hom (isoInvOp Y X)
  refine SSet.categoricalEquivalences.of_precomp (isoInvOp Y X).hom (compOp K (U.obj X.op))
    (SSet.categoricalEquivalences.of_isIso _) ?_
  rw [hSqUX]
  exact SSet.categoricalEquivalences.comp_mem _ _ hCatOpU (SSet.categoricalEquivalences.of_isIso _)

private theorem categoricalEquivalences_compOp_of_equiv (K : spaces.{u} _⦋0⦌)
    {W Q : SSet.{u + 2}} [W.Quasicategory] [Q.Quasicategory]
    (eW : W ⟶ Q) (heW : SSet.categoricalEquivalences eW)
    (hInitW : ∃ o : W _⦋0⦌, IsInitial W o) (hInitQ : ∃ o : Q _⦋0⦌, IsInitial Q o)
    (hCatQ : SSet.categoricalEquivalences (compOp K Q)) :
    SSet.categoricalEquivalences (compOp K W) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let Y := spaceSliceTopos K
  have : Y.Quasicategory := (isInfinityTopos_spaceSliceTopos K).quasicategory
  have : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
  have : W.op.Quasicategory := quasicategory_op
  have : Q.op.Quasicategory := quasicategory_op
  have hCat_ihom (A : SSet.{u + 2}) : SSet.categoricalEquivalences ((ihom A).map eW) :=
    PresheafToposCotensors.categoricalEquivalences_ihom_map (K := A) heW
  have hPresEq : ∀ (A : SSet.{u + 1}) [A.Quasicategory] (F : U.obj A.op ⟶ W),
      (PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map F) ∧
        IsLeftExact (SSet.opFunctor.map F)) ↔
      (PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map (F ≫ eW)) ∧
        IsLeftExact (SSet.opFunctor.map (F ≫ eW))) := by
    intro A _ F
    rw [Functor.map_comp]
    have heOp : SSet.categoricalEquivalences (SSet.opFunctor.map eW) :=
      (SSet.categoricalEquivalences_op_iff eW).2 heW
    have : (U.obj A.op).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
    have : (U.obj A.op).op.Quasicategory := quasicategory_op
    have hEq : AreEquivalentFunctors (SSet.opFunctor.map F)
        (SSet.opFunctor.map F ≫ SSet.opFunctor.map eW) :=
      ⟨𝟙 _, SSet.opFunctor.map eW, SSet.categoricalEquivalences.id_mem _, heOp,
        by rw [Category.id_comp]; exact AreHomotopic.refl _⟩
    exact and_congr (hEq.preservesSmallColimits_iff.{u}) hEq.isLeftExact_iff
  let mapInv (A : SSet.{u + 1}) [A.Quasicategory] :
      (invImgOpSub A W : SSet.{u + 2}) ⟶ (invImgOpSub A Q : SSet.{u + 2}) :=
    Subcomplex.lift ((invImgOpSub A W).ι ≫ (ihom (U.obj A.op)).map eW) (by
      rintro ⟨n⟩ _ ⟨⟨σ, hσ⟩, rfl⟩ k
      have hNat := NatTrans.naturality_apply ((ihom (U.obj A.op)).map eW) k.op σ
      change PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map
          ((functionSpaceVertexEquiv (U.obj A.op) Q).symm
            (((ihom (U.obj A.op)).obj Q).map k.op
              (((ihom (U.obj A.op)).map eW).app (op n) σ)))) ∧
        IsLeftExact (SSet.opFunctor.map
          ((functionSpaceVertexEquiv (U.obj A.op) Q).symm
            (((ihom (U.obj A.op)).obj Q).map k.op
              (((ihom (U.obj A.op)).map eW).app (op n) σ))))
      rw [← hNat]
      let F := (functionSpaceVertexEquiv (U.obj A.op) W).symm (((ihom (U.obj A.op)).obj W).map k.op σ)
      have hEqF : (functionSpaceVertexEquiv (U.obj A.op) Q).symm
          (((ihom (U.obj A.op)).map eW).app (op ⦋0⦌) (((ihom (U.obj A.op)).obj W).map k.op σ)) = F ≫ eW := by
        apply (functionSpaceVertexEquiv _ _).injective
        rw [Equiv.apply_symm_apply]
        have h := functionSpaceVertexEquiv_post F eW
        rwa [Equiv.apply_symm_apply] at h
      rw [hEqF]
      exact (hPresEq A F).1 (hσ k))
  have hCatInv (A : SSet.{u + 1}) [A.Quasicategory] : SSet.categoricalEquivalences (mapInv A) := by
    have : (U.obj A.op).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
    have : (U.obj A.op).op.Quasicategory := quasicategory_op
    have : ((ihom (U.obj A.op)).obj W).Quasicategory := functorSimplicialSet_quasicategory _ _
    have : ((ihom (U.obj A.op)).obj Q).Quasicategory := functorSimplicialSet_quasicategory _ _
    refine categoricalEquivalences_fullSubcategory_map (hCat_ihom (U.obj A.op)) ?_ ?_ ?_
    · intro x y ⟨e⟩
      have hHom : AreHomotopic
          ((functionSpaceVertexEquiv (U.obj A.op) W).symm (HomotopyCategory.objEquiv x))
          ((functionSpaceVertexEquiv (U.obj A.op) W).symm (HomotopyCategory.objEquiv y)) := by
        apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
        change Quotient.mk _ (HomotopyCategory.mk ((functionSpaceVertexEquiv _ _).toFun _)) =
          Quotient.mk _ (HomotopyCategory.mk ((functionSpaceVertexEquiv _ _).toFun _))
        rw [Equiv.toFun_as_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact Quotient.sound ⟨e⟩
      have hEq := AreEquivalentFunctors.of_areHomotopic hHom.op
      exact and_congr (hEq.preservesSmallColimits_iff.{u}) hEq.isLeftExact_iff
    · intro x y ⟨e⟩
      have hHom : AreHomotopic
          ((functionSpaceVertexEquiv (U.obj A.op) Q).symm (HomotopyCategory.objEquiv x))
          ((functionSpaceVertexEquiv (U.obj A.op) Q).symm (HomotopyCategory.objEquiv y)) := by
        apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
        change Quotient.mk _ (HomotopyCategory.mk ((functionSpaceVertexEquiv _ _).toFun _)) =
          Quotient.mk _ (HomotopyCategory.mk ((functionSpaceVertexEquiv _ _).toFun _))
        rw [Equiv.toFun_as_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact Quotient.sound ⟨e⟩
      have hEq := AreEquivalentFunctors.of_areHomotopic hHom.op
      exact and_congr (hEq.preservesSmallColimits_iff.{u}) hEq.isLeftExact_iff
    · intro x
      let F := (functionSpaceVertexEquiv (U.obj A.op) W).symm x
      have hEqF : (functionSpaceVertexEquiv (U.obj A.op) Q).symm
          (((ihom (U.obj A.op)).map eW).app (op ⦋0⦌) x) = F ≫ eW := by
        apply (functionSpaceVertexEquiv _ _).injective
        rw [Equiv.apply_symm_apply]
        have h := functionSpaceVertexEquiv_post F eW
        rwa [Equiv.apply_symm_apply] at h
      change (PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map F) ∧
          IsLeftExact (SSet.opFunctor.map F)) ↔
        (PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map
            ((functionSpaceVertexEquiv (U.obj A.op) Q).symm
              (((ihom (U.obj A.op)).map eW).app (op ⦋0⦌) x))) ∧
          IsLeftExact (SSet.opFunctor.map
            ((functionSpaceVertexEquiv (U.obj A.op) Q).symm
              (((ihom (U.obj A.op)).map eW).app (op ⦋0⦌) x))))
      rw [hEqF]
      exact hPresEq A F
  let initSubW := fullSubcategory W
    (fun x ↦ stronglyFinal W.op (HomotopyCategory.mk (SSet.opObjEquiv.symm (HomotopyCategory.objEquiv x))))
  let mapArr : arrowInitSub W ⟶ arrowInitSub Q :=
    pullback.lift
      (pullback.fst (arrowEndpoint W 1) initSubW.ι ≫ (ihom (Δ[1] : SSet.{u + 2})).map eW)
      (Subcomplex.lift (pullback.snd (arrowEndpoint W 1) initSubW.ι ≫ initSubW.ι ≫ eW) (by
        rintro ⟨n⟩ _ ⟨σ, rfl⟩ k
        have hNat := NatTrans.naturality_apply
          (pullback.snd (arrowEndpoint W 1) initSubW.ι ≫ initSubW.ι ≫ eW) k.op σ
        change stronglyFinal Q.op (HomotopyCategory.mk (SSet.opObjEquiv.symm _))
        rw [← hNat, stronglyFinal_iff_isFinal, objEquiv_mk_local, ← isInitial_iff_isFinal_op]
        have hNatSnd := NatTrans.naturality_apply
          (pullback.snd (arrowEndpoint W 1) initSubW.ι ≫ initSubW.ι) k.op σ
        have hW := ((pullback.snd (arrowEndpoint W 1) initSubW.ι).app (op n) σ).property k
        dsimp only at hW
        rw [stronglyFinal_iff_isFinal, objEquiv_mk_local, ← isInitial_iff_isFinal_op,
          objEquiv_mk_local] at hW
        have hW' : IsInitial W (((pullback.snd (arrowEndpoint W 1) initSubW.ι ≫ initSubW.ι).app (op ⦋0⦌))
            ((pullback (arrowEndpoint W 1) initSubW.ι).map k.op σ)) :=
          hNatSnd.symm ▸ hW
        exact (SimplicialMap.isHInitial_iff_isInitial _).1
          ((SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
            (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences eW heW) _).2
            ((SimplicialMap.isHInitial_iff_isInitial _).2 hW'))))
      (by rw [Subcomplex.lift_ι, Category.assoc, arrowEndpoint_postcomp, ← Category.assoc,
            pullback.condition, Category.assoc])
  have hCatArr : SSet.categoricalEquivalences mapArr := by
    let PArr (R : SSet.{u + 2}) : ObjectProperty ((ihom (Δ[1] : SSet.{u + 2})).obj R).HomotopyCategory :=
      fun f ↦ stronglyFinal R.op (HomotopyCategory.mk
        (SSet.opObjEquiv.symm ((arrowEndpoint R 1).app (op ⦋0⦌) (HomotopyCategory.objEquiv f))))
    let hPreEq (R : SSet.{u + 2}) :
        SSet.Subcomplex.preimage (fullSubcategory R
          (fun x ↦ stronglyFinal R.op (HomotopyCategory.mk (SSet.opObjEquiv.symm (HomotopyCategory.objEquiv x)))))
          (arrowEndpoint R 1) =
        fullSubcategory ((ihom (Δ[1] : SSet.{u + 2})).obj R) (PArr R) := by
      ext ⟨n⟩ σ
      constructor
      · intro h k
        have hNat := NatTrans.naturality_apply (arrowEndpoint R 1) k.op σ
        have h' := h k
        change stronglyFinal R.op (HomotopyCategory.mk (SSet.opObjEquiv.symm
          (HomotopyCategory.objEquiv (HomotopyCategory.mk _)))) at h'
        change stronglyFinal R.op (HomotopyCategory.mk (SSet.opObjEquiv.symm
          ((arrowEndpoint R 1).app (op ⦋0⦌) (HomotopyCategory.objEquiv (HomotopyCategory.mk _)))))
        rw [objEquiv_mk_local] at h' ⊢
        rwa [← hNat] at h'
      · intro h k
        have hNat := NatTrans.naturality_apply (arrowEndpoint R 1) k.op σ
        have h' := h k
        change stronglyFinal R.op (HomotopyCategory.mk (SSet.opObjEquiv.symm
          ((arrowEndpoint R 1).app (op ⦋0⦌) (HomotopyCategory.objEquiv (HomotopyCategory.mk _))))) at h'
        change stronglyFinal R.op (HomotopyCategory.mk (SSet.opObjEquiv.symm
          (HomotopyCategory.objEquiv (HomotopyCategory.mk _))))
        rw [objEquiv_mk_local] at h' ⊢
        rwa [hNat] at h'
    let isoArrFull (R : SSet.{u + 2}) : arrowInitSub R ≅ (fullSubcategory ((ihom (Δ[1] : SSet.{u + 2})).obj R) (PArr R) : SSet.{u + 2}) :=
      (IsPullback.of_hasPullback (arrowEndpoint R 1) _).isoIsPullback _ _
        (SSet.Subcomplex.isPullback_fromPreimage _ (arrowEndpoint R 1)).flip ≪≫
        eqToIso (congrArg SSet.Subcomplex.toSSet (hPreEq R))
    have hIsoQ : ∀ (R : SSet.{u + 2}) [R.Quasicategory] {x y : ((ihom (Δ[1] : SSet.{u + 2})).obj R).HomotopyCategory},
        Nonempty (x ≅ y) → (PArr R x ↔ PArr R y) := by
      intro R _ x y ⟨e⟩
      have : R.op.Quasicategory := quasicategory_op
      dsimp only [PArr]
      rw [stronglyFinal_iff_isFinal, stronglyFinal_iff_isFinal,
        objEquiv_mk_local, objEquiv_mk_local,
        ← isInitial_iff_isFinal_op, ← isInitial_iff_isFinal_op,
        ← SimplicialMap.isHInitial_iff_isInitial, ← SimplicialMap.isHInitial_iff_isInitial]
      exact SimplicialMap.isHInitial_iff_of_homotopyCategoryIso
        ((SSet.mapHomotopyCategory (arrowEndpoint R 1)).mapIso e)
    have hFullCat := categoricalEquivalences_fullSubcategory_map (hCat_ihom (Δ[1] : SSet.{u + 2}))
      (hIsoQ W) (hIsoQ Q) (fun f ↦ by
        simp only [PArr, stronglyFinal_iff_isFinal, objEquiv_mk_local, ← isInitial_iff_isFinal_op]
        have hNat := ConcreteCategory.congr_hom (NatTrans.congr_app (arrowEndpoint_postcomp 1 eW) (op ⦋0⦌)) f
        change IsInitial W _ ↔ IsInitial Q
          ((((ihom (Δ[1] : SSet.{u + 2})).map eW ≫ arrowEndpoint Q 1).app (op ⦋0⦌)) f)
        rw [hNat]
        rw [← SimplicialMap.isHInitial_iff_isInitial, ← SimplicialMap.isHInitial_iff_isInitial]
        exact (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
          (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences eW heW) _).symm)
    have hComp : SSet.categoricalEquivalences ((isoArrFull W).inv ≫ mapArr ≫ (isoArrFull Q).hom) := by
      convert hFullCat using 1
      apply (cancel_mono (fullSubcategory _ (PArr Q)).ι).1
      rw [Category.assoc, Category.assoc]
      have h1 (R : SSet.{u + 2}) :
          (isoArrFull R).hom ≫ (fullSubcategory _ (PArr R)).ι =
            pullback.fst (arrowEndpoint R 1) (fullSubcategory R _).ι := by
        dsimp only [isoArrFull, Iso.trans_hom]
        rw [Category.assoc, eqToIso_subcomplex_ι (hPreEq R), IsPullback.isoIsPullback_hom_fst]
      have h2 (R : SSet.{u + 2}) :
          (isoArrFull R).inv ≫ pullback.fst (arrowEndpoint R 1) (fullSubcategory R _).ι =
            (fullSubcategory _ (PArr R)).ι := by
        dsimp only [isoArrFull, Iso.trans_inv]
        rw [Category.assoc, IsPullback.isoIsPullback_inv_fst, eqToIso_inv_subcomplex_ι (hPreEq R)]
      rw [h1 Q, pullback.lift_fst, ← Category.assoc, h2 W, Subcomplex.lift_ι]
    exact SSet.categoricalEquivalences.of_postcomp mapArr (isoArrFull Q).hom
      (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.of_precomp (isoArrFull W).inv _
        (SSet.categoricalEquivalences.of_isIso _) hComp)
  have : (invImgOpSub spaces.{u} W : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  have : (invImgOpSub spaces.{u} Q : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  have hIsofW : quasicategoryIsofibrations (arrowInitSource W) :=
    quasicategoryIsofibrations_of_isRightFibration (isRightFibration_arrowInitSource hInitW)
  have hIsofQ : quasicategoryIsofibrations (arrowInitSource Q) :=
    quasicategoryIsofibrations_of_isRightFibration (isRightFibration_arrowInitSource hInitQ)
  have hMapArrSq : mapArr ≫ arrowInitSource Q = arrowInitSource W ≫ eW := by
    change mapArr ≫ pullback.fst _ _ ≫ arrowEndpoint _ 0 =
      pullback.fst _ _ ≫ arrowEndpoint _ 0 ≫ eW
    rw [pullback.lift_fst_assoc, Category.assoc, arrowEndpoint_postcomp]
  have hEvKSq : mapInv spaces.{u} ≫ evK_Q K Q = evK_Q K W ≫ eW := by
    let kOp : (U.obj spaces.{u}.op) _⦋0⦌ := ULift.up (SSet.opObjEquiv.symm K)
    change Subcomplex.lift _ _ ≫ (invImgOpSub spaces.{u} Q).ι ≫ evalAtVertex kOp Q =
      ((invImgOpSub spaces.{u} W).ι ≫ evalAtVertex kOp W) ≫ eW
    rw [Subcomplex.lift_ι_assoc, Category.assoc, evalAtVertex_postcomp_local, Category.assoc]
  let mapPb : pullback (arrowInitSource W) (evK_Q K W) ⟶
      pullback (arrowInitSource Q) (evK_Q K Q) :=
    pullback.map (arrowInitSource W) (evK_Q K W)
      (arrowInitSource Q) (evK_Q K Q)
      mapArr (mapInv spaces.{u}) eW hMapArrSq.symm hEvKSq.symm
  have hCatPb : SSet.categoricalEquivalences mapPb :=
    categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback (arrowInitSource W) (evK_Q K W)).flip
      (IsPullback.of_hasPullback (arrowInitSource Q) (evK_Q K Q)).flip
      hIsofW hIsofQ hEvKSq.symm hMapArrSq.symm
      (hCatInv spaces.{u}) heW hCatArr
      (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
  have hNatComp : compOp K W ≫ mapPb = mapInv Y ≫ compOp K Q := by
    have hPbFst : mapPb ≫ pullback.fst (arrowInitSource Q) (evK_Q K Q) =
        pullback.fst (arrowInitSource W) (evK_Q K W) ≫ mapArr := pullback.lift_fst _ _ _
    have hPbSnd : mapPb ≫ pullback.snd (arrowInitSource Q) (evK_Q K Q) =
        pullback.snd (arrowInitSource W) (evK_Q K W) ≫ mapInv spaces.{u} := pullback.lift_snd _ _ _
    have hCompFst (R : SSet.{u + 2}) [R.Quasicategory] :
        compOp K R ≫ pullback.fst (arrowInitSource R) (evK_Q K R) = pEval_Q K R := pullback.lift_fst _ _ _
    have hCompSnd (R : SSet.{u + 2}) [R.Quasicategory] :
        compOp K R ≫ pullback.snd (arrowInitSource R) (evK_Q K R) = rest_Q K R := pullback.lift_snd _ _ _
    have hMapArrFst : mapArr ≫ pullback.fst (arrowEndpoint Q 1) (fullSubcategory Q (fun x ↦
          stronglyFinal Q.op (HomotopyCategory.mk (SSet.opObjEquiv.symm (HomotopyCategory.objEquiv x))))).ι =
        pullback.fst (arrowEndpoint W 1) (fullSubcategory W (fun x ↦
          stronglyFinal W.op (HomotopyCategory.mk (SSet.opObjEquiv.symm (HomotopyCategory.objEquiv x))))).ι ≫
          (ihom (Δ[1] : SSet.{u + 2})).map eW :=
      pullback.lift_fst _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc, hPbFst, ← Category.assoc, hCompFst W, Category.assoc, hCompFst Q]
      apply pullback.hom_ext
      · rw [Category.assoc, hMapArrFst, ← Category.assoc (pEval_Q K W), pEval_Q_fst K W,
          Category.assoc (mapInv Y), pEval_Q_fst K Q, ← Category.assoc, Subcomplex.lift_ι, Category.assoc]
        exact congrArg ((invImgOpSub Y W).ι ≫ ·)
          ((MonoidalClosed.pre (spaceSliceUnitEdgeOp K)).naturality eW)
      · apply (cancel_mono (fullSubcategory _ _).ι).1
        conv_lhs =>
          rw [Category.assoc, Category.assoc, ← pullback.condition,
            ← Category.assoc mapArr, hMapArrFst, ← Category.assoc (pEval_Q K W),
            ← Category.assoc (pEval_Q K W), pEval_Q_fst K W, Category.assoc, Category.assoc,
            arrowEndpoint_postcomp]
        conv_rhs =>
          rw [Category.assoc, Category.assoc, ← pullback.condition,
            ← Category.assoc (pEval_Q K Q), pEval_Q_fst K Q,
            Category.assoc, ← Category.assoc (mapInv Y),
            show mapInv Y ≫ (invImgOpSub (spaceSliceTopos K) Q).ι =
              (invImgOpSub Y W).ι ≫ (ihom (U.obj Y.op)).map eW from Subcomplex.lift_ι _ _,
            Category.assoc]
        exact congrArg (fun g ↦ (invImgOpSub Y W).ι ≫ g ≫ arrowEndpoint Q 1)
          ((MonoidalClosed.pre (spaceSliceUnitEdgeOp K)).naturality eW)
    · apply (cancel_mono (invImgOpSub spaces.{u} Q).ι).1
      rw [Category.assoc, Category.assoc, ← Category.assoc mapPb, hPbSnd, Category.assoc,
        ← Category.assoc (compOp K W), hCompSnd W, Category.assoc (mapInv Y),
        hCompSnd Q, Category.assoc,
        Subcomplex.lift_ι, ← Category.assoc, rest_Q_ι, rest_Q_ι,
        ← Category.assoc (mapInv Y), Subcomplex.lift_ι, Category.assoc, Category.assoc]
      exact congrArg ((invImgOpSub Y W).ι ≫ ·)
        ((MonoidalClosed.pre (spaceSliceInverseImageOp K)).naturality eW)
  refine SSet.categoricalEquivalences.of_postcomp (compOp K W) mapPb hCatPb ?_
  rw [hNatComp]
  exact SSet.categoricalEquivalences.comp_mem _ _ (hCatInv Y) hCatQ

private def lTopInvFibIso (A : SSet.{u + 1})
    (s : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op) :
    let W := pullback lTopMarkedFibration.{u}.hom.hom s
    pullback (lTopInverseImageCoeffProj A) s ≅ (SSet.equivalenceCore (invImgOpSub A W) : SSet.{u + 2}) := by
  intro W
  let Z := lTopMarkedFibration.{u}
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let isoC := coefficientFiberCoreIso (U.obj A.op) Z rlp_lTopMarkedFibration.{u} s
  let P : ObjectProperty ((ihom (U.obj A.op)).obj W).HomotopyCategory := fun x ↦
    have F := (functionSpaceVertexEquiv (U.obj A.op) W).symm (HomotopyCategory.objEquiv x)
    PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map F) ∧
      IsLeftExact (SSet.opFunctor.map F)
  have hM : ∀ v : (pullback (MarkedSSet.coefficientProjection (U.obj A.op) Z) s) _⦋0⦌,
      isInverseImageCoeffVertex A ((pullback.fst _ s).app (op ⦋0⦌) v) ↔
        P (HomotopyCategory.mk (isoC.hom.app (op ⦋0⦌) v).1) := by
    intro v
    let v0 := (pullback.fst (MarkedSSet.coefficientProjection (U.obj A.op) Z) s).app (op ⦋0⦌) v
    have hM_gen : ∀ (s' : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)
        (hs' : SSet.const (X := (Δ[0] : SSet.{u + 2}))
          ((MarkedSSet.coefficientProjection (U.obj A.op) Z).app (op ⦋0⦌) v0) = s')
        (v' : (pullback (MarkedSSet.coefficientProjection (U.obj A.op) Z) s') _⦋0⦌)
        (hv' : (pullback.fst (MarkedSSet.coefficientProjection (U.obj A.op) Z) s').app (op ⦋0⦌) v' = v0),
        isInverseImageCoeffVertex A v0 ↔
          (let F := (functionSpaceVertexEquiv (U.obj A.op) (pullback Z.hom.hom s')).symm
            ((coefficientFiberCoreIso (U.obj A.op) Z rlp_lTopMarkedFibration.{u} s').hom.app (op ⦋0⦌) v').1
           PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map F) ∧
             IsLeftExact (SSet.opFunctor.map F)) := by
      rintro _ rfl v' hv'
      have hEqV : v' = SSet.yonedaEquiv (pullback.lift (SSet.const v0) (𝟙 Δ[0]) (by
          rw [SSet.const_comp, Category.id_comp])) := by
        apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
        apply pullback.hom_ext
        · rw [pullback.lift_fst, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, hv']
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hV : ((coefficientFiberCoreIso (U.obj A.op) Z rlp_lTopMarkedFibration.{u} _).hom.app (op ⦋0⦌) v').1 =
          functionSpaceVertexEquiv (U.obj A.op) _ (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v0) := by
        rw [hEqV]; exact (functionSpaceVertexEquiv_coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v0).symm
      dsimp only; rw [hV, Equiv.symm_apply_apply]; rfl
    have hsEq : SSet.const (X := (Δ[0] : SSet.{u + 2}))
        ((MarkedSSet.coefficientProjection (U.obj A.op) Z).app (op ⦋0⦌) v0) = s := by
      have h := congrArg (SSet.yonedaEquiv.symm v ≫ ·)
        (pullback.condition (f := MarkedSSet.coefficientProjection (U.obj A.op) Z) (g := s))
      rw [← Category.assoc (SSet.yonedaEquiv.symm v), ← Category.assoc (SSet.yonedaEquiv.symm v)] at h
      have h1 : SSet.yonedaEquiv.symm v ≫ pullback.snd _ s = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [h1, Category.id_comp, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
        SSet.const_comp] at h
      exact h
    exact hM_gen s hsEq v rfl
  exact (vertexSubcomplexFiberIso_local (MarkedSSet.coefficientProjection (U.obj A.op) Z)
    (isInverseImageCoeffVertex A) s isoC _ hM) ≪≫ (equivalenceCoreFullSubcategoryIso P).symm

set_option backward.isDefEq.respectTransparency false in
private theorem lTopInvFibIso_hom_ι (A : SSet.{u + 1})
    (s : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op) :
    let W := pullback lTopMarkedFibration.{u}.hom.hom s
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    (lTopInvFibIso A s).hom ≫ (SSet.equivalenceCore (invImgOpSub A W)).ι ≫ (invImgOpSub A W).ι =
      pullback.lift (pullback.fst _ s ≫ (lTopInverseImageCoeffSub A).ι) (pullback.snd _ s)
        (by rw [Category.assoc]; exact pullback.condition) ≫
        (coefficientFiberCoreIso (U.obj A.op) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
        (SSet.equivalenceCore ((ihom (U.obj A.op)).obj W)).ι := by
  intro W U
  unfold lTopInvFibIso
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, equivalenceCoreFullSubcategoryIso_inv_ι, ← Category.assoc,
    vertexSubcomplexFiberIso_local_hom_ι, Category.assoc]

private theorem arrowInitSub_preimage_eq (W : SSet.{u + 2}) :
    SSet.Subcomplex.preimage (fullSubcategory W
        (fun x ↦ stronglyFinal W.op (HomotopyCategory.mk (SSet.opObjEquiv.symm (HomotopyCategory.objEquiv x)))))
        (arrowEndpoint W 1) =
      fullSubcategory ((ihom (Δ[1] : SSet.{u + 2})).obj W)
        (fun f ↦ stronglyFinal W.op (HomotopyCategory.mk
          (SSet.opObjEquiv.symm ((arrowEndpoint W 1).app (op ⦋0⦌) (HomotopyCategory.objEquiv f))))) := by
  ext ⟨n⟩ σ
  constructor
  · intro h k
    have hNat := NatTrans.naturality_apply (arrowEndpoint W 1) k.op σ
    have h' := h k
    change stronglyFinal W.op (HomotopyCategory.mk (SSet.opObjEquiv.symm
      (HomotopyCategory.objEquiv (HomotopyCategory.mk _)))) at h'
    change stronglyFinal W.op (HomotopyCategory.mk (SSet.opObjEquiv.symm
      ((arrowEndpoint W 1).app (op ⦋0⦌) (HomotopyCategory.objEquiv (HomotopyCategory.mk _)))))
    rw [objEquiv_mk_local] at h' ⊢
    rwa [← hNat] at h'
  · intro h k
    have hNat := NatTrans.naturality_apply (arrowEndpoint W 1) k.op σ
    have h' := h k
    change stronglyFinal W.op (HomotopyCategory.mk (SSet.opObjEquiv.symm
      ((arrowEndpoint W 1).app (op ⦋0⦌) (HomotopyCategory.objEquiv (HomotopyCategory.mk _))))) at h'
    change stronglyFinal W.op (HomotopyCategory.mk (SSet.opObjEquiv.symm
      (HomotopyCategory.objEquiv (HomotopyCategory.mk _))))
    rw [objEquiv_mk_local] at h' ⊢
    rwa [hNat] at h'

private def arrowInitSubIsoFull (W : SSet.{u + 2}) :
    arrowInitSub W ≅ (fullSubcategory ((ihom (Δ[1] : SSet.{u + 2})).obj W)
      (fun f ↦ stronglyFinal W.op (HomotopyCategory.mk
        (SSet.opObjEquiv.symm ((arrowEndpoint W 1).app (op ⦋0⦌) (HomotopyCategory.objEquiv f))))) : SSet.{u + 2}) :=
  (IsPullback.of_hasPullback (arrowEndpoint W 1) _).isoIsPullback _ _
    (SSet.Subcomplex.isPullback_fromPreimage _ (arrowEndpoint W 1)).flip ≪≫
    eqToIso (congrArg SSet.Subcomplex.toSSet (arrowInitSub_preimage_eq W))

private theorem arrowInitSubIsoFull_inv_fst (W : SSet.{u + 2}) :
    (arrowInitSubIsoFull W).inv ≫ pullback.fst (arrowEndpoint W 1) _ =
      (fullSubcategory ((ihom (Δ[1] : SSet.{u + 2})).obj W) _).ι := by
  unfold arrowInitSubIsoFull
  dsimp only [Iso.trans_inv]
  rw [Category.assoc, IsPullback.isoIsPullback_inv_fst, eqToIso_inv_subcomplex_ι (arrowInitSub_preimage_eq W)]

private def lTopArrFibIso (s : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op) :
    let W := pullback lTopMarkedFibration.{u}.hom.hom s
    pullback lTopArrowInitialProj.{u} s ≅ (SSet.equivalenceCore (arrowInitSub W) : SSet.{u + 2}) := by
  intro W
  let Z := lTopMarkedFibration.{u}
  have : InnerFibration Z.hom.hom := isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  have : W.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z.hom.hom s)
  have : W.op.Quasicategory := quasicategory_op
  let PArrW : ObjectProperty ((ihom (Δ[1] : SSet.{u + 2})).obj W).HomotopyCategory :=
    fun f ↦ stronglyFinal W.op (HomotopyCategory.mk
      (SSet.opObjEquiv.symm ((arrowEndpoint W 1).app (op ⦋0⦌) (HomotopyCategory.objEquiv f))))
  let isoC := coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z rlp_lTopMarkedFibration.{u} s
  have hM : ∀ v : (pullback (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z) s) _⦋0⦌,
      isArrowInitialCoeffVertex.{u} ((pullback.fst _ s).app (op ⦋0⦌) v) ↔
        PArrW (HomotopyCategory.mk (isoC.hom.app (op ⦋0⦌) v).1) := by
    intro v
    dsimp only [PArrW]
    rw [stronglyFinal_iff_isFinal, objEquiv_mk_local, ← isInitial_iff_isFinal_op]
    let v0 := (pullback.fst (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z) s).app (op ⦋0⦌) v
    have hM_gen : ∀ (s' : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)
        (hs' : SSet.const (X := (Δ[0] : SSet.{u + 2}))
          ((MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z).app (op ⦋0⦌) v0) = s')
        (v' : (pullback (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z) s') _⦋0⦌)
        (hv' : (pullback.fst (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z) s').app (op ⦋0⦌) v' = v0),
        isArrowInitialCoeffVertex.{u} v0 ↔
          IsInitial (pullback Z.hom.hom s') ((arrowEndpoint (pullback Z.hom.hom s') 1).app (op ⦋0⦌)
            ((coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z rlp_lTopMarkedFibration.{u} s').hom.app (op ⦋0⦌) v').1) := by
      rintro _ rfl v' hv'
      have hEqV : v' = SSet.yonedaEquiv (pullback.lift (SSet.const v0) (𝟙 Δ[0]) (by
          rw [SSet.const_comp, Category.id_comp])) := by
        apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
        apply pullback.hom_ext
        · rw [pullback.lift_fst, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, hv']
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hV : ((coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z rlp_lTopMarkedFibration.{u} _).hom.app (op ⦋0⦌) v').1 =
          functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) _ (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v0) := by
        rw [hEqV]; exact (functionSpaceVertexEquiv_coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v0).symm
      have hEval : (arrowEndpoint _ 1).app (op ⦋0⦌)
          ((coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) Z rlp_lTopMarkedFibration.{u} _).hom.app (op ⦋0⦌) v').1 =
          (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v0).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
        rw [hV]
        exact evalAtVertex_app_functionSpaceVertexEquiv
          (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v0) (stdSimplex.obj₀Equiv.symm 1)
      rw [hEval]; rfl
    have hsEq : SSet.const (X := (Δ[0] : SSet.{u + 2}))
        ((MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z).app (op ⦋0⦌) v0) = s := by
      have h := congrArg (SSet.yonedaEquiv.symm v ≫ ·)
        (pullback.condition (f := MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z) (g := s))
      rw [← Category.assoc (SSet.yonedaEquiv.symm v), ← Category.assoc (SSet.yonedaEquiv.symm v)] at h
      have h1 : SSet.yonedaEquiv.symm v ≫ pullback.snd _ s = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [h1, Category.id_comp, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
        SSet.const_comp] at h
      exact h
    exact hM_gen s hsEq v rfl
  exact (vertexSubcomplexFiberIso_local (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z)
    isArrowInitialCoeffVertex.{u} s isoC _ hM) ≪≫
    (equivalenceCoreFullSubcategoryIso PArrW).symm ≪≫
    (SSet.equivalenceCoreFunctor.mapIso (arrowInitSubIsoFull W)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem lTopArrFibIso_hom_fst (s : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op) :
    let W := pullback lTopMarkedFibration.{u}.hom.hom s
    (lTopArrFibIso s).hom ≫ (SSet.equivalenceCore (arrowInitSub W)).ι ≫ pullback.fst (arrowEndpoint W 1) _ =
      pullback.lift (pullback.fst _ s ≫ lTopArrowInitialSub.{u}.ι) (pullback.snd _ s)
        (by rw [Category.assoc]; exact pullback.condition) ≫
        (coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
        (SSet.equivalenceCore ((ihom (Δ[1] : SSet.{u + 2})).obj W)).ι := by
  intro W
  unfold lTopArrFibIso
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
  simp only [Category.assoc]
  rw [show SSet.equivalenceCoreFunctor.map (arrowInitSubIsoFull W).inv =
      SSet.equivalenceCoreMap (arrowInitSubIsoFull W).inv from rfl,
    SSet.equivalenceCoreMap_ι_assoc, arrowInitSubIsoFull_inv_fst,
    equivalenceCoreFullSubcategoryIso_inv_ι, ← Category.assoc,
    vertexSubcomplexFiberIso_local_hom_ι, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_compOp_lTopFiber (K : spaces.{u} _⦋0⦌)
    (s : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op) :
    let W := pullback lTopMarkedFibration.{u}.hom.hom s
    haveI : (Δ[0] : SSet.{u + 2}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
    haveI : InnerFibration lTopMarkedFibration.{u}.hom.hom :=
      isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
    haveI : W.Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd lTopMarkedFibration.{u}.hom.hom s)
    (∃ o : W _⦋0⦌, IsInitial W o) ∧ SSet.categoricalEquivalences (compOp K W) := by
  let Z := lTopMarkedFibration.{u}
  let W := pullback Z.hom.hom s
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  have : (Δ[0] : SSet.{u + 2}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hCart := isCartesianFibration_lTopMarkedFibration.{u}
  have : InnerFibration Z.hom.hom := hCart.innerFibration
  have : W.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z.hom.hom s)
  have : W.op.Quasicategory := quasicategory_op
  let gId : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op := SSet.const (SSet.yonedaEquiv s)
  have hEdgeCart : IsCartesianFibration (pullback.snd Z.hom.hom gId) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ gId) hCart
  obtain ⟨gStar, hgStar⟩ := (IntervalCorrespondence.ofEdge Z.hom.hom gId).exists_isAssociatedRight hEdgeCart
  obtain ⟨X, _, _, hX, _, _, hEq⟩ := areEquivalentFunctors_op_associatedRight_lTopMarkedFibration gId hgStar
  obtain ⟨a, _, ha, _, _⟩ := hEq
  have hEnd1 : edgeEndpointPoint gId 1 = s := by
    rw [edgeEndpointPoint_one, SSet.comp_const]
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  let eFib : W.op ≅ (pullback Z.hom.hom (edgeEndpointPoint gId 1)).op :=
    SSet.opFunctor.mapIso (eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) hEnd1.symm))
  have : X.1.Quasicategory := hX.quasicategory
  have : X.1.op.Quasicategory := quasicategory_op
  have : (U.obj X.1).Quasicategory := (quasicategory_ulift_iff _).2 hX.quasicategory
  have : (U.obj X.1.op).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  have : (U.obj X.1.op).op.Quasicategory := quasicategory_op
  have : (pullback Z.hom.hom (edgeEndpointPoint gId 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  have : (pullback Z.hom.hom (edgeEndpointPoint gId 1)).op.Quasicategory := quasicategory_op
  let aW : W.op ⟶ U.obj X.1 := eFib.hom ≫ a
  have haW : SSet.categoricalEquivalences aW :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) ha
  let eW : W ⟶ U.obj X.1.op :=
    SSet.opFunctorCompOpFunctorIso.inv.app W ≫ SSet.opFunctor.map aW ≫ (ToposShape.uliftOpIso X.1).hom
  have heW : SSet.categoricalEquivalences eW :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ ((SSet.categoricalEquivalences_op_iff _).2 haW)
        (SSet.categoricalEquivalences.of_isIso _))
  obtain ⟨tX, htX⟩ := hX.connectivityAmbient.exists_isFinal
  have hInitUX : ∃ o : (U.obj X.1.op) _⦋0⦌, IsInitial (U.obj X.1.op) o :=
    ⟨ULift.up (SSet.opObjEquiv.symm tX), by
      rw [isInitial_ulift_iff, ← isFinal_iff_isInitial_op]; exact htX⟩
  have hInitW : ∃ o : W _⦋0⦌, IsInitial W o := by
    obtain ⟨invE, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse eW).1 heW
    have hInvE : SSet.categoricalEquivalences invE :=
      (categoricalEquivalences_iff_exists_inverse invE).2 ⟨eW, h2, h1⟩
    obtain ⟨oUX, hoUX⟩ := hInitUX
    exact ⟨invE.app (op ⦋0⦌) oUX,
      (SimplicialMap.isHInitial_iff_isInitial _).1
        ((SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
          (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences invE hInvE) oUX).2
          ((SimplicialMap.isHInitial_iff_isInitial oUX).2 hoUX))⟩
  exact ⟨hInitW, categoricalEquivalences_compOp_of_equiv K eW heW hInitW hInitUX
    (categoricalEquivalences_compOp_ulift K X.1 hX)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem rightFibrationPointwiseEquivalence_lTopSliceSectionComparison (K : spaces.{u} _⦋0⦌) :
    RightFibrationPointwiseEquivalence (lTopSliceSectionComparison K) := by
  intro s
  let Z := lTopMarkedFibration.{u}
  let W := pullback Z.hom.hom s
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let Y := spaceSliceTopos K
  have : Y.Quasicategory := (isInfinityTopos_spaceSliceTopos K).quasicategory
  have : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
  have : (Δ[0] : SSet.{u + 2}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hCart := isCartesianFibration_lTopMarkedFibration.{u}
  have : InnerFibration Z.hom.hom := hCart.innerFibration
  have : W.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z.hom.hom s)
  have : W.op.Quasicategory := quasicategory_op
  have : (pullback (lTopInverseImageCoeffProj Y) s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _
      (rightFibrations_lTopInverseImageCoeffProj Y (isInfinityTopos_spaceSliceTopos K)) s
  have : (pullback (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left ≫
      lTopInverseImageCoeffProj spaces.{u}) s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_lTopSliceSectionPairsProj K) s
  obtain ⟨hInitW, hCatW⟩ := categoricalEquivalences_compOp_lTopFiber K s
  let kOp : U.obj spaces.{u}.op _⦋0⦌ := ULift.up (SSet.opObjEquiv.symm K)
  -- Step (iii): Apply `equivalenceCoreMap` and transport to `((Over.pullback s).map (lTopSliceSectionComparison K)).left`!
  have : (invImgOpSub Y W : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  have : (invImgOpSub spaces.{u} W : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  have hIsofW : quasicategoryIsofibrations (arrowInitSource W) :=
    quasicategoryIsofibrations_of_isRightFibration (isRightFibration_arrowInitSource hInitW)
  have hRF_snd : IsRightFibration (pullback.snd (arrowInitSource W) (evK_Q K W)) :=
    (isRightFibration_iff_rightFibrations _).2
      (rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_arrowInitSource hInitW)))
  have : InnerFibration (pullback.snd (arrowInitSource W) (evK_Q K W)) := hRF_snd.innerFibration
  have : (pullback (arrowInitSource W) (evK_Q K W)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (arrowInitSource W) (evK_Q K W))
  have hCoreComp : HasSimplicialHomotopyInverse (SSet.equivalenceCoreMap (compOp K W)) :=
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hCatW
  -- Now connect `SSet.equivalenceCore (invImgOpSub Y W)` to `pullback (lTopInverseImageCoeffProj Y) s`
  -- and `SSet.equivalenceCore (pullback (arrowInitSource W) (evK_Q K W))` to the fiber of `sectionPairs`!
  have hCorePb : IsPullback
      (SSet.equivalenceCoreMap (pullback.fst (arrowInitSource W) (evK_Q K W)))
      (SSet.equivalenceCoreMap (pullback.snd (arrowInitSource W) (evK_Q K W)))
      (SSet.equivalenceCoreMap (arrowInitSource W))
      (SSet.equivalenceCoreMap (evK_Q K W)) :=
    (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
      (IsPullback.of_hasPullback (arrowInitSource W) (evK_Q K W)).flip hIsofW).flip
  -- Build the fiber isomorphisms via `coefficientFiberCoreIso` + `lTopInvFibIso` + `lTopArrFibIso`:
  let isoF0 : pullback (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) Z) s ≅
      (SSet.equivalenceCore W : SSet.{u + 2}) :=
    coefficientFiberCoreIso (Δ[0] : SSet.{u + 2}) Z rlp_lTopMarkedFibration.{u} s ≪≫
      SSet.equivalenceCoreFunctor.mapIso (pointCotensorNatIso.app W)
  let isoInvFib (A : SSet.{u + 1}) :
      pullback (lTopInverseImageCoeffProj A) s ≅ (SSet.equivalenceCore (invImgOpSub A W) : SSet.{u + 2}) :=
    lTopInvFibIso A s
  let isoArrFib : pullback lTopArrowInitialProj.{u} s ≅ (SSet.equivalenceCore (arrowInitSub W) : SSet.{u + 2}) :=
    lTopArrFibIso s
  -- Assemble the pullback isomorphism on fibers:
  have hPre0 : (MonoidalClosed.pre (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1])).app W ≫
      pointCotensorNatIso.hom.app W = arrowEndpoint W 0 := by
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
        ((ihom (Δ[1] : SSet.{u + 2})).obj W) ⟶ Δ[0]) ≫ stdSimplex.δ (1 : Fin 2) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by rw [SSet.const_comp]; congr 1
    have h' := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 0) (𝟙 ((ihom (Δ[1] : SSet.{u + 2})).obj W))
    rw [Category.id_comp, ← h0] at h'
    refine Eq.trans ?_ h'.symm
    rw [pointCotensorNatIso_hom_app]
    apply Eq.trans (b := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      Δ[0] ◁ (pre (stdSimplex.δ (1 : Fin 2))).app W ≫ (ihom.ev Δ[0]).app W)
    · rw [CartesianMonoidalCategory.lift_whiskerLeft_assoc, ← Category.assoc,
        CartesianMonoidalCategory.comp_lift, Category.id_comp, Category.comp_id, SSet.comp_const]
    · rw [id_tensor_pre_app_comp_ev, CartesianMonoidalCategory.lift_whiskerRight_assoc]; rfl
  have hPreK : (MonoidalClosed.pre (spaceOpPoint K)).app W ≫ pointCotensorNatIso.hom.app W =
      evalAtVertex kOp W := by
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
        ((ihom (U.obj spaces.{u}.op)).obj W) ⟶ Δ[0]) ≫ spaceOpPoint K =
        SSet.const kOp := by
      rw [SSet.const_comp]
      congr 1
      exact (SSet.yonedaEquiv_const kOp).symm.symm ▸ rfl
    have h' := comp_evalAtVertex kOp (𝟙 ((ihom (U.obj spaces.{u}.op)).obj W))
    rw [Category.id_comp, ← h0] at h'
    refine Eq.trans ?_ h'.symm
    rw [pointCotensorNatIso_hom_app]
    apply Eq.trans (b := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      Δ[0] ◁ (pre (spaceOpPoint K)).app W ≫ (ihom.ev Δ[0]).app W)
    · rw [CartesianMonoidalCategory.lift_whiskerLeft_assoc, ← Category.assoc,
        CartesianMonoidalCategory.comp_lift, Category.id_comp, Category.comp_id, SSet.comp_const]
    · rw [id_tensor_pre_app_comp_ev, CartesianMonoidalCategory.lift_whiskerRight_assoc]; rfl
  have hIsoInvι (A : SSet.{u + 1}) := lTopInvFibIso_hom_ι A s
  have hIsoArrι := lTopArrFibIso_hom_fst s
  have hNatArr : ((Over.pullback s).map lTopArrowInitialEvalZero.{u}).left ≫ isoF0.hom =
      isoArrFib.hom ≫ SSet.equivalenceCoreMap (arrowInitSource W) := by
    apply (cancel_mono (SSet.equivalenceCore W).ι).1
    rw [Category.assoc, Category.assoc, SSet.equivalenceCoreMap_ι]
    have hPre := coefficientFiberCoreIso_natural_pre (stdSimplex.δ (1 : Fin 2)) lTopMarkedFibration.{u}
      rlp_lTopMarkedFibration.{u} s
    have hIsoF0 : isoF0.hom =
        (coefficientFiberCoreIso (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
          SSet.equivalenceCoreMap (pointCotensorNatIso.hom.app W) := rfl
    rw [hIsoF0, Category.assoc, SSet.equivalenceCoreMap_ι]
    let liftArr : pullback lTopArrowInitialProj.{u} s ⟶
        pullback (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) lTopMarkedFibration.{u}) s :=
      pullback.lift (pullback.fst lTopArrowInitialProj.{u} s ≫ lTopArrowInitialSub.{u}.ι)
        (pullback.snd lTopArrowInitialProj.{u} s)
        (by rw [Category.assoc]; exact pullback.condition)
    have hFst : ((Over.pullback s).map lTopArrowInitialEvalZero.{u}).left =
        liftArr ≫
          ((Over.pullback s).map (coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) lTopMarkedFibration.{u})).left := by
      apply pullback.hom_ext
      · have h1 : ((Over.pullback s).map lTopArrowInitialEvalZero.{u}).left ≫ pullback.fst _ s =
            pullback.fst _ s ≫ lTopArrowInitialEvalZero.{u}.left := pullback.lift_fst _ _ _
        have h2 : ((Over.pullback s).map (coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) lTopMarkedFibration.{u})).left ≫
            pullback.fst _ s =
            pullback.fst _ s ≫ (coefficientProjectionPre (stdSimplex.δ (1 : Fin 2)) lTopMarkedFibration.{u}).left :=
          pullback.lift_fst _ _ _
        have hLiftFst : liftArr ≫
            pullback.fst (Over.mk (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) lTopMarkedFibration.{u})).hom s =
            pullback.fst lTopArrowInitialProj.{u} s ≫ lTopArrowInitialSub.{u}.ι :=
          pullback.lift_fst _ _ _
        rw [h1, Category.assoc, h2, ← Category.assoc, hLiftFst, Category.assoc]
        rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hLHS : ((Over.pullback s).map lTopArrowInitialEvalZero.{u}).left ≫
        (coefficientFiberCoreIso (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
        (SSet.equivalenceCore ((ihom (Δ[0] : SSet.{u + 2})).obj W)).ι ≫ pointCotensorNatIso.hom.app W =
        liftArr ≫
        (coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
        (SSet.equivalenceCore ((ihom (Δ[1] : SSet.{u + 2})).obj W)).ι ≫ arrowEndpoint W 0 := by
      rw [hFst, Category.assoc, ← Category.assoc _ (coefficientFiberCoreIso _ _ _ s).hom, hPre,
        Category.assoc, SSet.equivalenceCoreMap_ι_assoc, hPre0]
    refine hLHS.trans ?_
    change _ = (isoArrFib.hom ≫ (SSet.equivalenceCore (arrowInitSub W)).ι) ≫
      pullback.fst (arrowEndpoint W 1) _ ≫ arrowEndpoint W 0
    have hIsoArrι' : isoArrFib.hom ≫ (SSet.equivalenceCore (arrowInitSub W)).ι ≫
        pullback.fst (arrowEndpoint W 1) _ =
        liftArr ≫ (coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
          (SSet.equivalenceCore ((ihom (Δ[1] : SSet.{u + 2})).obj W)).ι := hIsoArrι
    simpa only [Category.assoc] using (congrArg (· ≫ arrowEndpoint W 0) hIsoArrι').symm
  have hNatEvK : ((Over.pullback s).map (lTopSpacesEvalAt K)).left ≫ isoF0.hom =
      (isoInvFib spaces.{u}).hom ≫ SSet.equivalenceCoreMap (evK_Q K W) := by
    apply (cancel_mono (SSet.equivalenceCore W).ι).1
    rw [Category.assoc, Category.assoc, SSet.equivalenceCoreMap_ι]
    have hPre := coefficientFiberCoreIso_natural_pre (spaceOpPoint K) lTopMarkedFibration.{u}
      rlp_lTopMarkedFibration.{u} s
    have hIsoF0 : isoF0.hom =
        (coefficientFiberCoreIso (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
          SSet.equivalenceCoreMap (pointCotensorNatIso.hom.app W) := rfl
    rw [hIsoF0, Category.assoc, SSet.equivalenceCoreMap_ι]
    let liftSp : pullback (lTopInverseImageCoeffProj spaces.{u}) s ⟶
        pullback (MarkedSSet.coefficientProjection (U.obj spaces.{u}.op) lTopMarkedFibration.{u}) s :=
      pullback.lift (pullback.fst (lTopInverseImageCoeffProj spaces.{u}) s ≫ (lTopInverseImageCoeffSub spaces.{u}).ι)
        (pullback.snd (lTopInverseImageCoeffProj spaces.{u}) s)
        (by rw [Category.assoc]; exact pullback.condition)
    have hFst : ((Over.pullback s).map (lTopSpacesEvalAt K)).left =
        liftSp ≫
          ((Over.pullback s).map (coefficientProjectionPre (spaceOpPoint K) lTopMarkedFibration.{u})).left := by
      apply pullback.hom_ext
      · have h1 : ((Over.pullback s).map (lTopSpacesEvalAt K)).left ≫ pullback.fst _ s =
            pullback.fst _ s ≫ (lTopSpacesEvalAt K).left := pullback.lift_fst _ _ _
        have h2 : ((Over.pullback s).map (coefficientProjectionPre (spaceOpPoint K) lTopMarkedFibration.{u})).left ≫
            pullback.fst _ s =
            pullback.fst _ s ≫ (coefficientProjectionPre (spaceOpPoint K) lTopMarkedFibration.{u}).left :=
          pullback.lift_fst _ _ _
        have hLiftFst : liftSp ≫
            pullback.fst (Over.mk (MarkedSSet.coefficientProjection (U.obj spaces.{u}.op) lTopMarkedFibration.{u})).hom s =
            pullback.fst (lTopInverseImageCoeffProj spaces.{u}) s ≫ (lTopInverseImageCoeffSub spaces.{u}).ι :=
          pullback.lift_fst _ _ _
        rw [h1, Category.assoc, h2, ← Category.assoc, hLiftFst, Category.assoc]
        rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hLHS : ((Over.pullback s).map (lTopSpacesEvalAt K)).left ≫
        (coefficientFiberCoreIso (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
        (SSet.equivalenceCore ((ihom (Δ[0] : SSet.{u + 2})).obj W)).ι ≫ pointCotensorNatIso.hom.app W =
        liftSp ≫
        (coefficientFiberCoreIso (U.obj spaces.{u}.op) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
        (SSet.equivalenceCore ((ihom (U.obj spaces.{u}.op)).obj W)).ι ≫ evalAtVertex kOp W := by
      rw [hFst, Category.assoc, ← Category.assoc _ (coefficientFiberCoreIso _ _ _ s).hom, hPre,
        Category.assoc, SSet.equivalenceCoreMap_ι_assoc, hPreK]
    refine hLHS.trans ?_
    change _ = ((isoInvFib spaces.{u}).hom ≫ (SSet.equivalenceCore (invImgOpSub spaces.{u} W)).ι) ≫
      (invImgOpSub spaces.{u} W).ι ≫ evalAtVertex kOp W
    have hIsoInvι' : (isoInvFib spaces.{u}).hom ≫ (SSet.equivalenceCore (invImgOpSub spaces.{u} W)).ι ≫
        (invImgOpSub spaces.{u} W).ι =
        liftSp ≫ (coefficientFiberCoreIso (U.obj spaces.{u}.op) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
          (SSet.equivalenceCore ((ihom (U.obj spaces.{u}.op)).obj W)).ι := hIsoInvι spaces.{u}
    simpa only [Category.assoc] using (congrArg (· ≫ evalAtVertex kOp W) hIsoInvι').symm
  -- Fiber of the target pullback is strictly isomorphic to `SSet.equivalenceCore (pullback (arrowInitSource W) (evK_Q W))`!
  let pInit := lTopArrowInitialEvalZero.{u}.left
  let evK := (lTopSpacesEvalAt K).left
  let pSp := lTopInverseImageCoeffProj spaces.{u}
  let fFib1 : pullback (pullback.snd pInit evK ≫ pSp) s ⟶ pullback lTopArrowInitialProj.{u} s :=
    pullback.lift
      (pullback.fst (pullback.snd pInit evK ≫ pSp) s ≫ pullback.fst pInit evK)
      (pullback.snd (pullback.snd pInit evK ≫ pSp) s)
      (by
        have hW1 : pInit ≫ MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) Z =
            lTopArrowInitialProj.{u} := Over.w lTopArrowInitialEvalZero.{u}
        have hW2 : evK ≫ MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) Z = pSp :=
          Over.w (lTopSpacesEvalAt K)
        rw [Category.assoc, ← hW1, ← Category.assoc (pullback.fst pInit evK),
          pullback.condition, Category.assoc, hW2]
        exact pullback.condition)
  let fFib2 : pullback (pullback.snd pInit evK ≫ pSp) s ⟶ pullback pSp s :=
    pullback.lift
      (pullback.fst (pullback.snd pInit evK ≫ pSp) s ≫ pullback.snd pInit evK)
      (pullback.snd (pullback.snd pInit evK ≫ pSp) s)
      (by rw [Category.assoc]; exact pullback.condition)
  have hPbFib : IsPullback
      (fFib1 ≫ isoArrFib.hom)
      (fFib2 ≫ (isoInvFib spaces.{u}).hom)
      (SSet.equivalenceCoreMap (arrowInitSource W))
      (SSet.equivalenceCoreMap (evK_Q K W)) := by
    have hPbRaw : IsPullback fFib1 fFib2
        ((Over.pullback s).map lTopArrowInitialEvalZero.{u}).left
        ((Over.pullback s).map (lTopSpacesEvalAt K)).left := by
      refine ⟨⟨by
        apply pullback.hom_ext
        · have h1 : ((Over.pullback s).map lTopArrowInitialEvalZero.{u}).left ≫
              pullback.fst (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u}) s =
              pullback.fst lTopArrowInitialProj.{u} s ≫ pInit := pullback.lift_fst _ _ _
          have h2 : ((Over.pullback s).map (lTopSpacesEvalAt K)).left ≫
              pullback.fst (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u}) s =
              pullback.fst pSp s ≫ evK := pullback.lift_fst _ _ _
          have hL1 : fFib1 ≫ pullback.fst lTopArrowInitialProj.{u} s =
              pullback.fst (pullback.snd pInit evK ≫ pSp) s ≫ pullback.fst pInit evK :=
            pullback.lift_fst _ _ _
          have hL2 : fFib2 ≫ pullback.fst pSp s =
              pullback.fst (pullback.snd pInit evK ≫ pSp) s ≫ pullback.snd pInit evK :=
            pullback.lift_fst _ _ _
          change (fFib1 ≫ ((Over.pullback s).map lTopArrowInitialEvalZero.{u}).left) ≫
              pullback.fst (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u}) s =
            (fFib2 ≫ ((Over.pullback s).map (lTopSpacesEvalAt K)).left) ≫
              pullback.fst (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u}) s
          rw [Category.assoc, h1, ← Category.assoc fFib1, hL1, Category.assoc,
            Category.assoc fFib2, h2, ← Category.assoc fFib2, hL2, Category.assoc,
            pullback.condition]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩, ⟨PullbackCone.IsLimit.mk _
        (fun c ↦ pullback.lift
          (pullback.lift (c.fst ≫ pullback.fst lTopArrowInitialProj.{u} s) (c.snd ≫ pullback.fst pSp s) (by
            have h := congrArg (· ≫ pullback.fst (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u}) s) c.condition
            have h1 : ((Over.pullback s).map lTopArrowInitialEvalZero.{u}).left ≫
                pullback.fst (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u}) s =
                pullback.fst lTopArrowInitialProj.{u} s ≫ pInit := pullback.lift_fst _ _ _
            have h2 : ((Over.pullback s).map (lTopSpacesEvalAt K)).left ≫
                pullback.fst (MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u}) s =
                pullback.fst pSp s ≫ evK := pullback.lift_fst _ _ _
            rw [Category.assoc, h1, Category.assoc, h2] at h
            simpa [Category.assoc] using h))
          (c.snd ≫ pullback.snd pSp s)
          (by rw [pullback.lift_snd_assoc, Category.assoc, pullback.condition, ← Category.assoc]))
        (fun c ↦ by
          apply pullback.hom_ext
          · simp [fFib1, Category.assoc]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
        (fun c ↦ by
          apply pullback.hom_ext
          · simp [fFib2, Category.assoc]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
        (fun c m h1 h2 ↦ by
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · simpa [fFib1, Category.assoc] using congrArg (· ≫ pullback.fst lTopArrowInitialProj.{u} s) h1
            · simpa [fFib2, Category.assoc] using congrArg (· ≫ pullback.fst pSp s) h2
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
    exact hPbRaw.of_iso (Iso.refl _) isoArrFib (isoInvFib spaces.{u}) isoF0
      (Category.id_comp _).symm (Category.id_comp _).symm hNatArr hNatEvK
  let isoPairsFib :
      pullback (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left ≫
        lTopInverseImageCoeffProj spaces.{u}) s ≅
      (SSet.equivalenceCore (pullback (arrowInitSource W) (evK_Q K W)) : SSet.{u + 2}) :=
    hPbFib.isoIsPullback _ _ hCorePb
  have hCommFinal : ((Over.pullback s).map (lTopSliceSectionComparison K)).left ≫ isoPairsFib.hom =
      (isoInvFib Y).hom ≫ SSet.equivalenceCoreMap (compOp K W) := by
    apply hCorePb.hom_ext
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, Category.assoc]
      have hCoreFst : SSet.equivalenceCoreMap (compOp K W) ≫
          SSet.equivalenceCoreMap (pullback.fst (arrowInitSource W) (evK_Q K W)) =
          SSet.equivalenceCoreMap (pEval_Q K W) := by
        apply (cancel_mono (SSet.equivalenceCore (arrowInitSub W)).ι).1
        rw [Category.assoc, SSet.equivalenceCoreMap_ι, SSet.equivalenceCoreMap_ι_assoc,
          SSet.equivalenceCoreMap_ι]
        unfold compOp
        rw [pullback.lift_fst]
      rw [hCoreFst]
      apply (cancel_mono (SSet.equivalenceCore (arrowInitSub W)).ι).1
      apply (cancel_mono (pullback.fst (arrowEndpoint W 1) _)).1
      simp only [Category.assoc]
      rw [SSet.equivalenceCoreMap_ι_assoc, pEval_Q_fst]
      have hPre := coefficientFiberCoreIso_natural_pre (spaceSliceUnitEdgeOp K) lTopMarkedFibration.{u}
        rlp_lTopMarkedFibration.{u} s
      rw [hIsoArrι]
      have hFst : ((Over.pullback s).map (lTopSliceSectionComparison K)).left ≫ fFib1 ≫
          pullback.lift (pullback.fst lTopArrowInitialProj.{u} s ≫ lTopArrowInitialSub.{u}.ι)
            (pullback.snd lTopArrowInitialProj.{u} s)
            (by rw [Category.assoc]; exact pullback.condition) =
          pullback.lift (pullback.fst (lTopInverseImageCoeffProj Y) s ≫ (lTopInverseImageCoeffSub Y).ι)
            (pullback.snd (lTopInverseImageCoeffProj Y) s)
            (by rw [Category.assoc]; exact pullback.condition) ≫
            ((Over.pullback s).map (coefficientProjectionPre (spaceSliceUnitEdgeOp K) lTopMarkedFibration.{u})).left := by
        apply pullback.hom_ext
        · have hSecFst : ((Over.pullback s).map (lTopSliceSectionComparison K)).left ≫
              pullback.fst (pullback.snd pInit evK ≫ pSp) s =
              pullback.fst (lTopInverseImageCoeffProj Y) s ≫ (lTopSliceSectionComparison K).left :=
            pullback.lift_fst _ _ _
          have hL1 : fFib1 ≫ pullback.fst lTopArrowInitialProj.{u} s =
              pullback.fst (pullback.snd pInit evK ≫ pSp) s ≫ pullback.fst pInit evK :=
            pullback.lift_fst _ _ _
          have hP1 : ((Over.pullback s).map (coefficientProjectionPre (spaceSliceUnitEdgeOp K) lTopMarkedFibration.{u})).left ≫
              pullback.fst (Over.mk (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) lTopMarkedFibration.{u})).hom s =
              pullback.fst (Over.mk (MarkedSSet.coefficientProjection (U.obj Y.op) lTopMarkedFibration.{u})).hom s ≫
                (coefficientProjectionPre (spaceSliceUnitEdgeOp K) lTopMarkedFibration.{u}).left :=
            pullback.lift_fst _ _ _
          have hCompLift : (lTopSliceSectionComparison K).left ≫ pullback.fst pInit evK ≫ lTopArrowInitialSub.{u}.ι =
              (lTopInverseImageCoeffSub Y).ι ≫
                (coefficientProjectionPre (spaceSliceUnitEdgeOp K) lTopMarkedFibration.{u}).left := by
            have h1 : (lTopSliceSectionComparison K).left ≫ pullback.fst pInit evK =
                (lTopSliceCoeffPointedEval K).left := by
              simp only [lTopSliceSectionComparison, Over.homMk_left]
              exact pullback.lift_fst _ _ _
            rw [← Category.assoc, h1]
            simp only [lTopSliceCoeffPointedEval, lTopCoeffInitialArrowEvaluation, Over.homMk_left, Subcomplex.lift_ι]; rfl
          conv_lhs =>
            rw [Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc fFib1, hL1,
              ← Category.assoc, ← Category.assoc, hSecFst, Category.assoc, Category.assoc, hCompLift]
          have hLiftYFst : pullback.lift (pullback.fst (lTopInverseImageCoeffProj Y) s ≫ (lTopInverseImageCoeffSub Y).ι)
              (pullback.snd (lTopInverseImageCoeffProj Y) s)
              (by rw [Category.assoc]; exact pullback.condition) ≫
              pullback.fst (Over.mk (MarkedSSet.coefficientProjection (U.obj Y.op) lTopMarkedFibration.{u})).hom s =
              pullback.fst (lTopInverseImageCoeffProj Y) s ≫ (lTopInverseImageCoeffSub Y).ι :=
            pullback.lift_fst _ _ _
          conv_rhs => rw [Category.assoc, hP1, ← Category.assoc, hLiftYFst, Category.assoc]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      let liftY : pullback (lTopInverseImageCoeffProj Y) s ⟶
          pullback (MarkedSSet.coefficientProjection (U.obj Y.op) lTopMarkedFibration.{u}) s :=
        pullback.lift (pullback.fst (lTopInverseImageCoeffProj Y) s ≫ (lTopInverseImageCoeffSub Y).ι)
          (pullback.snd (lTopInverseImageCoeffProj Y) s)
          (by rw [Category.assoc]; exact pullback.condition)
      calc
        ((Over.pullback s).map (lTopSliceSectionComparison K)).left ≫
            fFib1 ≫
              pullback.lift (pullback.fst lTopArrowInitialProj.{u} s ≫ lTopArrowInitialSub.{u}.ι)
                (pullback.snd lTopArrowInitialProj.{u} s)
                (by rw [Category.assoc]; exact pullback.condition) ≫
              (coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
              (SSet.equivalenceCore ((ihom (Δ[1] : SSet.{u + 2})).obj W)).ι
          = (((Over.pullback s).map (lTopSliceSectionComparison K)).left ≫ fFib1 ≫
              pullback.lift (pullback.fst lTopArrowInitialProj.{u} s ≫ lTopArrowInitialSub.{u}.ι)
                (pullback.snd lTopArrowInitialProj.{u} s)
                (by rw [Category.assoc]; exact pullback.condition)) ≫
              (coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
              (SSet.equivalenceCore ((ihom (Δ[1] : SSet.{u + 2})).obj W)).ι := by
            simp only [Category.assoc]
        _ = (liftY ≫
              ((Over.pullback s).map (coefficientProjectionPre (spaceSliceUnitEdgeOp K) lTopMarkedFibration.{u})).left) ≫
              (coefficientFiberCoreIso (Δ[1] : SSet.{u + 2}) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
              (SSet.equivalenceCore ((ihom (Δ[1] : SSet.{u + 2})).obj W)).ι :=
            congrArg (· ≫ _) hFst
        _ = liftY ≫
              (coefficientFiberCoreIso (U.obj Y.op) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
              (SSet.equivalenceCore ((ihom (U.obj Y.op)).obj W)).ι ≫
              (MonoidalClosed.pre (spaceSliceUnitEdgeOp K)).app W := by
            rw [Category.assoc, ← Category.assoc _ (coefficientFiberCoreIso _ _ _ s).hom, hPre,
              Category.assoc, SSet.equivalenceCoreMap_ι]
        _ = (isoInvFib Y).hom ≫ (SSet.equivalenceCore (invImgOpSub Y W)).ι ≫
              (invImgOpSub Y W).ι ≫ (MonoidalClosed.pre (spaceSliceUnitEdgeOp K)).app W := by
            have hI := congrArg (· ≫ (MonoidalClosed.pre (spaceSliceUnitEdgeOp K)).app W) (hIsoInvι Y)
            simpa only [Category.assoc] using hI.symm
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_snd, Category.assoc]
      have hCoreSnd : SSet.equivalenceCoreMap (compOp K W) ≫
          SSet.equivalenceCoreMap (pullback.snd (arrowInitSource W) (evK_Q K W)) =
          SSet.equivalenceCoreMap (rest_Q K W) := by
        apply (cancel_mono (SSet.equivalenceCore (invImgOpSub spaces.{u} W)).ι).1
        rw [Category.assoc, SSet.equivalenceCoreMap_ι, SSet.equivalenceCoreMap_ι_assoc,
          SSet.equivalenceCoreMap_ι]
        unfold compOp
        rw [pullback.lift_snd]
      rw [hCoreSnd]
      apply (cancel_mono (SSet.equivalenceCore (invImgOpSub spaces.{u} W)).ι).1
      apply (cancel_mono (invImgOpSub spaces.{u} W).ι).1
      simp only [Category.assoc]
      rw [SSet.equivalenceCoreMap_ι_assoc, rest_Q_ι]
      have hPre := coefficientFiberCoreIso_natural_pre (spaceSliceInverseImageOp K) lTopMarkedFibration.{u}
        rlp_lTopMarkedFibration.{u} s
      rw [hIsoInvι spaces.{u}]
      have hSnd : ((Over.pullback s).map (lTopSliceSectionComparison K)).left ≫ fFib2 ≫
          pullback.lift (pullback.fst (lTopInverseImageCoeffProj spaces.{u}) s ≫ (lTopInverseImageCoeffSub spaces.{u}).ι)
            (pullback.snd (lTopInverseImageCoeffProj spaces.{u}) s)
            (by rw [Category.assoc]; exact pullback.condition) =
          pullback.lift (pullback.fst (lTopInverseImageCoeffProj Y) s ≫ (lTopInverseImageCoeffSub Y).ι)
            (pullback.snd (lTopInverseImageCoeffProj Y) s)
            (by rw [Category.assoc]; exact pullback.condition) ≫
            ((Over.pullback s).map (coefficientProjectionPre (spaceSliceInverseImageOp K) lTopMarkedFibration.{u})).left := by
        apply pullback.hom_ext
        · have hSecFst : ((Over.pullback s).map (lTopSliceSectionComparison K)).left ≫
              pullback.fst (pullback.snd pInit evK ≫ pSp) s =
              pullback.fst (lTopInverseImageCoeffProj Y) s ≫ (lTopSliceSectionComparison K).left :=
            pullback.lift_fst _ _ _
          have hL2 : fFib2 ≫ pullback.fst (lTopInverseImageCoeffProj spaces.{u}) s =
              pullback.fst (pullback.snd pInit evK ≫ pSp) s ≫ pullback.snd pInit evK :=
            pullback.lift_fst _ _ _
          have hP2 : ((Over.pullback s).map (coefficientProjectionPre (spaceSliceInverseImageOp K) lTopMarkedFibration.{u})).left ≫
              pullback.fst (Over.mk (MarkedSSet.coefficientProjection (U.obj spaces.{u}.op) lTopMarkedFibration.{u})).hom s =
              pullback.fst (Over.mk (MarkedSSet.coefficientProjection (U.obj Y.op) lTopMarkedFibration.{u})).hom s ≫
                (coefficientProjectionPre (spaceSliceInverseImageOp K) lTopMarkedFibration.{u}).left :=
            pullback.lift_fst _ _ _
          have hCompLift : (lTopSliceSectionComparison K).left ≫ pullback.snd pInit evK ≫
                (lTopInverseImageCoeffSub spaces.{u}).ι =
              (lTopInverseImageCoeffSub Y).ι ≫
                (coefficientProjectionPre (spaceSliceInverseImageOp K) lTopMarkedFibration.{u}).left := by
            have h2 : (lTopSliceSectionComparison K).left ≫ pullback.snd pInit evK =
                (lTopSliceCoeffRestriction K).left := by
              simp only [lTopSliceSectionComparison, Over.homMk_left]
              exact pullback.lift_snd _ _ _
            rw [← Category.assoc, h2]
            simp only [lTopSliceCoeffRestriction, lTopCoeffRestrictionAlong, Over.homMk_left, Subcomplex.lift_ι]; rfl
          conv_lhs =>
            rw [Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc fFib2, hL2,
              ← Category.assoc, ← Category.assoc, hSecFst, Category.assoc, Category.assoc, hCompLift]
          have hLiftYFst : pullback.lift (pullback.fst (lTopInverseImageCoeffProj Y) s ≫ (lTopInverseImageCoeffSub Y).ι)
              (pullback.snd (lTopInverseImageCoeffProj Y) s)
              (by rw [Category.assoc]; exact pullback.condition) ≫
              pullback.fst (Over.mk (MarkedSSet.coefficientProjection (U.obj Y.op) lTopMarkedFibration.{u})).hom s =
              pullback.fst (lTopInverseImageCoeffProj Y) s ≫ (lTopInverseImageCoeffSub Y).ι :=
            pullback.lift_fst _ _ _
          conv_rhs => rw [Category.assoc, hP2, ← Category.assoc, hLiftYFst, Category.assoc]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      let liftY : pullback (lTopInverseImageCoeffProj Y) s ⟶
          pullback (MarkedSSet.coefficientProjection (U.obj Y.op) lTopMarkedFibration.{u}) s :=
        pullback.lift (pullback.fst (lTopInverseImageCoeffProj Y) s ≫ (lTopInverseImageCoeffSub Y).ι)
          (pullback.snd (lTopInverseImageCoeffProj Y) s)
          (by rw [Category.assoc]; exact pullback.condition)
      calc
        ((Over.pullback s).map (lTopSliceSectionComparison K)).left ≫
            fFib2 ≫
              pullback.lift (pullback.fst (lTopInverseImageCoeffProj spaces.{u}) s ≫ (lTopInverseImageCoeffSub spaces.{u}).ι)
                (pullback.snd (lTopInverseImageCoeffProj spaces.{u}) s)
                (by rw [Category.assoc]; exact pullback.condition) ≫
              (coefficientFiberCoreIso (U.obj spaces.{u}.op) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
              (SSet.equivalenceCore ((ihom (U.obj spaces.{u}.op)).obj W)).ι
          = (((Over.pullback s).map (lTopSliceSectionComparison K)).left ≫ fFib2 ≫
              pullback.lift (pullback.fst (lTopInverseImageCoeffProj spaces.{u}) s ≫ (lTopInverseImageCoeffSub spaces.{u}).ι)
                (pullback.snd (lTopInverseImageCoeffProj spaces.{u}) s)
                (by rw [Category.assoc]; exact pullback.condition)) ≫
              (coefficientFiberCoreIso (U.obj spaces.{u}.op) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
              (SSet.equivalenceCore ((ihom (U.obj spaces.{u}.op)).obj W)).ι := by
            simp only [Category.assoc]
        _ = (liftY ≫
              ((Over.pullback s).map (coefficientProjectionPre (spaceSliceInverseImageOp K) lTopMarkedFibration.{u})).left) ≫
              (coefficientFiberCoreIso (U.obj spaces.{u}.op) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
              (SSet.equivalenceCore ((ihom (U.obj spaces.{u}.op)).obj W)).ι :=
            congrArg (· ≫ _) hSnd
        _ = liftY ≫
              (coefficientFiberCoreIso (U.obj Y.op) lTopMarkedFibration.{u} rlp_lTopMarkedFibration.{u} s).hom ≫
              (SSet.equivalenceCore ((ihom (U.obj Y.op)).obj W)).ι ≫
              (MonoidalClosed.pre (spaceSliceInverseImageOp K)).app W := by
            rw [Category.assoc, ← Category.assoc _ (coefficientFiberCoreIso _ _ _ s).hom, hPre,
              Category.assoc, SSet.equivalenceCoreMap_ι]
        _ = (isoInvFib Y).hom ≫ (SSet.equivalenceCore (invImgOpSub Y W)).ι ≫
              (invImgOpSub Y W).ι ≫ (MonoidalClosed.pre (spaceSliceInverseImageOp K)).app W := by
            have hI := congrArg (· ≫ (MonoidalClosed.pre (spaceSliceInverseImageOp K)).app W) (hIsoInvι Y)
            simpa only [Category.assoc] using hI.symm
  have : ((Over.pullback s).obj (Over.mk (lTopInverseImageCoeffProj Y))).left.KanComplex :=
    kanComplex_pullback_of_rightFibrations _
      (rightFibrations_lTopInverseImageCoeffProj Y (isInfinityTopos_spaceSliceTopos K)) s
  have : ((Over.pullback s).obj
      (Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left ≫
        lTopInverseImageCoeffProj spaces.{u}))).left.KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_lTopSliceSectionPairsProj K) s
  have : (pullback (Over.mk (lTopInverseImageCoeffProj Y)).hom s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _
      (rightFibrations_lTopInverseImageCoeffProj Y (isInfinityTopos_spaceSliceTopos K)) s
  have : (pullback (Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left ≫
      lTopInverseImageCoeffProj spaces.{u})).hom s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_lTopSliceSectionPairsProj K) s
  have : (SSet.equivalenceCore (invImgOpSub Y W) : SSet.{u + 2}).KanComplex := equivalenceCore_kanComplex _
  have : (SSet.equivalenceCore (pullback (arrowInitSource W) (evK_Q K W)) : SSet.{u + 2}).KanComplex :=
    equivalenceCore_kanComplex _
  have hRHS : HasSimplicialHomotopyInverse
      (((Over.pullback s).map (lTopSliceSectionComparison K)).left ≫ isoPairsFib.hom) := by
    rw [hCommFinal]
    exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hCoreComp))
  exact hasSimplicialHomotopyInverse_of_comp_right_v
    (hasSimplicialHomotopyInverse_of_isIso_v isoPairsFib.hom) hRHS

/-- A pair using the canonical spaces section gives a pair using a varying spaces
coefficient by including that canonical section. -/
def lTopCanonicalSectionPairInclusion (K : spaces.{u} _⦋0⦌) : Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpaceCoeffPointSection K).left) ⟶
      Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left ≫
        lTopInverseImageCoeffProj spaces.{u}) :=
    Over.homMk
      (pullback.lift
        (pullback.fst lTopArrowInitialEvalZero.{u}.left (lTopSpaceCoeffPointSection K).left)
        (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpaceCoeffPointSection K).left ≫
          lTopSpacesCoeffSection.{u}.left)
        (by rw [Category.assoc]; exact pullback.condition))
      (by
        change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ _ = _
        rw [pullback.lift_snd_assoc, Category.assoc]
        have hW : lTopSpacesCoeffSection.{u}.left ≫ lTopInverseImageCoeffProj spaces.{u} =
            𝟙 (LTop.{u} : SSet.{u + 2}).op := Over.w lTopSpacesCoeffSection.{u}
        rw [hW]
        exact Category.comp_id _)

theorem rightFibrations_lTopCanonicalSectionPairProj (K : spaces.{u} _⦋0⦌) : rightFibrations
      (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpaceCoeffPointSection K).left) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      rightFibrations_lTopArrowInitialEvalZero.{u}

/-- Fixing the canonical spaces section preserves the strict vertex fibers up to
homotopy equivalence. -/
theorem rightFibrationPointwiseEquivalence_lTopCanonicalSectionPairInclusion
    (K : spaces.{u} _⦋0⦌) : RightFibrationPointwiseEquivalence (lTopCanonicalSectionPairInclusion K) := by
  let secPb := lTopCanonicalSectionPairInclusion K
  change RightFibrationPointwiseEquivalence secPb
  have hRF_secPb_dom := rightFibrations_lTopCanonicalSectionPairProj K
  intro s
  have hRF_cod := rightFibrations_lTopSliceSectionPairsProj K
  have : (Δ[0] : SSet.{u + 2}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : (pullback (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpaceCoeffPointSection K).left) s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hRF_secPb_dom s
  have : (pullback (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left ≫
      lTopInverseImageCoeffProj spaces.{u}) s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hRF_cod s
  -- Fiber of `secPb` over `s` is the pullback of the Kan fibration `(Arr^{init}_s ⟶ Coeff_0_s)` along
  -- `lTopSpacesCoeffSection_s : Δ[0] ⟶ (Coeff(𝒮)_s)` (a homotopy equivalence between Kan complexes)!
  let pInit := lTopArrowInitialEvalZero.{u}.left
  let evK := (lTopSpacesEvalAt K).left
  let pSp := lTopInverseImageCoeffProj spaces.{u}
  let q0 := MarkedSSet.coefficientProjection (Δ[0] : SSet.{u + 2}) lTopMarkedFibration.{u}
  let A_s := pullback lTopArrowInitialProj.{u} s
  let B_s := pullback q0 s
  let C_s := pullback pSp s
  have hRF_A : rightFibrations lTopArrowInitialProj.{u} := rightFibrations_lTopArrowInitialProj.{u}
  have hRF_B : rightFibrations q0 :=
    MarkedSSet.rightFibrations_coefficientProjection _ _ rlp_lTopMarkedFibration.{u}
  have hRF_C : rightFibrations pSp :=
    rightFibrations_lTopInverseImageCoeffProj spaces.{u} isInfinityTopos_spaces.{u}
  have : A_s.KanComplex := kanComplex_pullback_of_rightFibrations _ hRF_A s
  have : B_s.KanComplex := kanComplex_pullback_of_rightFibrations _ hRF_B s
  have : C_s.KanComplex := kanComplex_pullback_of_rightFibrations _ hRF_C s
  let pInit_s : A_s ⟶ B_s := ((Over.pullback s).map lTopArrowInitialEvalZero.{u}).left
  let evK_s : C_s ⟶ B_s := ((Over.pullback s).map (lTopSpacesEvalAt K)).left
  let sec_s : (Δ[0] : SSet.{u + 2}) ⟶ C_s :=
    pullback.lift (s ≫ lTopSpacesCoeffSection.{u}.left) (𝟙 Δ[0]) (by
      have hW : lTopSpacesCoeffSection.{u}.left ≫ pSp = 𝟙 (LTop.{u} : SSet.{u + 2}).op :=
        Over.w lTopSpacesCoeffSection.{u}
      rw [Category.assoc, hW]
      exact (Category.comp_id s).trans (Category.id_comp s).symm)
  have hRF_pInit_s : rightFibrations pInit_s :=
    rightFibrations.of_isPullback
      (IsPullback.of_bot
        (by
          have hW : lTopArrowInitialEvalZero.{u}.left ≫ q0 = lTopArrowInitialProj.{u} :=
            Over.w lTopArrowInitialEvalZero.{u}
          rw [show pInit_s ≫ pullback.snd q0 s = pullback.snd lTopArrowInitialProj.{u} s from
            pullback.lift_snd _ _ _, hW]
          exact IsPullback.of_hasPullback lTopArrowInitialProj.{u} s)
        (pullback.lift_fst _ _ _).symm
        (IsPullback.of_hasPullback q0 s))
      rightFibrations_lTopArrowInitialEvalZero.{u}
  have : HomotopicalAlgebra.Fibration pInit_s :=
    LeanFormalizations.Quasicategories.fibration_of_rightFibrations_of_kanComplex pInit_s hRF_pInit_s
  -- `sec_s : Δ[0] ⟶ C_s` is a homotopy equivalence because `pSp` is a trivial Kan fibration!
  have hSec_s : HasSimplicialHomotopyInverse sec_s := by
    have hTriv_s : trivialKanFibrations (pullback.snd pSp s) := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms]
      exact (MorphismProperty.monomorphisms SSet.{u + 2}).rlp.of_isPullback
        (IsPullback.of_hasPullback pSp s)
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations_lTopInverseImageCoeff_spaces.{u})
    have hSndInv : HasSimplicialHomotopyInverse (pullback.snd pSp s) :=
      (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
        (categoricalEquivalence_of_rlp_monomorphisms (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTriv_s))
    have hSecSnd : sec_s ≫ pullback.snd pSp s = 𝟙 Δ[0] := pullback.lift_snd _ _ _
    exact hasSimplicialHomotopyInverse_of_comp_right_v hSndInv
      (by rw [hSecSnd]; exact hasSimplicialHomotopyInverse_of_isIso_v (𝟙 Δ[0]))
  -- Apply `hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans` to `pInit_s` and `sec_s`!
  have hPbMap := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (p := pInit_s) (t := sec_s ≫ evK_s) (p' := pInit_s) (t' := evK_s)
    sec_s (𝟙 A_s) (𝟙 B_s)
    (by rw [Category.comp_id]) (by rw [Category.comp_id, Category.id_comp])
    hSec_s (hasSimplicialHomotopyInverse_of_isIso_v (𝟙 A_s))
    (hasSimplicialHomotopyInverse_of_isIso_v (𝟙 B_s))
  -- Identify the two fibers with the two pullbacks over `B_s`!
  have hWInit : pInit ≫ q0 = lTopArrowInitialProj.{u} := Over.w lTopArrowInitialEvalZero.{u}
  have hWSp : (lTopSpaceCoeffPointSection K).left ≫ q0 = 𝟙 (LTop.{u} : SSet.{u + 2}).op :=
    Over.w (lTopSpaceCoeffPointSection K)
  have hWEvK : evK ≫ q0 = pSp := Over.w (lTopSpacesEvalAt K)
  have hPInitFst : pInit_s ≫ pullback.fst q0 s = pullback.fst lTopArrowInitialProj.{u} s ≫ pInit :=
    pullback.lift_fst _ _ _
  have hEvKFst : evK_s ≫ pullback.fst q0 s = pullback.fst pSp s ≫ evK :=
    pullback.lift_fst _ _ _
  have hSecFst : sec_s ≫ pullback.fst pSp s = s ≫ lTopSpacesCoeffSection.{u}.left :=
    pullback.lift_fst _ _ _
  let fDom1 : pullback (pullback.snd pInit (lTopSpaceCoeffPointSection K).left) s ⟶ A_s :=
    pullback.lift
      (pullback.fst (pullback.snd pInit (lTopSpaceCoeffPointSection K).left) s ≫
        pullback.fst pInit (lTopSpaceCoeffPointSection K).left)
      (pullback.snd (pullback.snd pInit (lTopSpaceCoeffPointSection K).left) s)
      (by
        rw [Category.assoc, ← hWInit, ← Category.assoc (pullback.fst pInit _),
          pullback.condition, Category.assoc, hWSp]
        change pullback.fst (pullback.snd pInit (lTopSpaceCoeffPointSection K).left) s ≫
          pullback.snd pInit (lTopSpaceCoeffPointSection K).left ≫ 𝟙 _ = _
        rw [Category.comp_id]
        exact pullback.condition)
  have hLiftDom1 : fDom1 ≫ pullback.fst lTopArrowInitialProj.{u} s =
      pullback.fst (pullback.snd pInit (lTopSpaceCoeffPointSection K).left) s ≫
        pullback.fst pInit (lTopSpaceCoeffPointSection K).left :=
    pullback.lift_fst _ _ _
  have hPbDom : IsPullback fDom1
      (pullback.snd (pullback.snd pInit (lTopSpaceCoeffPointSection K).left) s) pInit_s (sec_s ≫ evK_s) := by
    refine ⟨⟨by
      apply pullback.hom_ext
      · rw [Category.assoc, hPInitFst, ← Category.assoc fDom1, hLiftDom1, Category.assoc,
          Category.assoc, Category.assoc sec_s, hEvKFst, ← Category.assoc sec_s, hSecFst,
          Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc]
        rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun c ↦ pullback.lift
        (pullback.lift (c.fst ≫ pullback.fst lTopArrowInitialProj.{u} s) (c.snd ≫ s) (by
          have h := congrArg (· ≫ pullback.fst q0 s) c.condition
          rw [Category.assoc, hPInitFst, Category.assoc, Category.assoc sec_s, hEvKFst,
            ← Category.assoc sec_s, hSecFst, ← Category.assoc c.fst, ← Category.assoc c.snd] at h
          simpa [lTopSpaceCoeffPointSection, Category.assoc] using h))
        c.snd (by rw [pullback.lift_snd]))
      (fun c ↦ by
        apply pullback.hom_ext
        · simp [fDom1, Category.assoc]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
      (fun c ↦ pullback.lift_snd _ _ _)
      (fun c m h1 h2 ↦ by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · have h := congrArg (· ≫ pullback.fst lTopArrowInitialProj.{u} s) h1
            simpa [fDom1, Category.assoc] using h
          · have hL : pullback.lift
                (pullback.lift (c.fst ≫ pullback.fst lTopArrowInitialProj.{u} s) (c.snd ≫ s)
                  (by
                    have h := congrArg (· ≫ pullback.fst q0 s) c.condition
                    rw [Category.assoc, hPInitFst, Category.assoc, Category.assoc sec_s, hEvKFst,
                      ← Category.assoc sec_s, hSecFst, ← Category.assoc c.fst, ← Category.assoc c.snd] at h
                    simpa [lTopSpaceCoeffPointSection, Category.assoc] using h))
                c.snd (by rw [pullback.lift_snd]) ≫
                pullback.fst (pullback.snd pInit (lTopSpaceCoeffPointSection K).left) s =
                pullback.lift (c.fst ≫ pullback.fst lTopArrowInitialProj.{u} s) (c.snd ≫ s) _ :=
              pullback.lift_fst _ _ _
            have hR : pullback.lift (c.fst ≫ pullback.fst lTopArrowInitialProj.{u} s) (c.snd ≫ s)
                (by
                  have h := congrArg (· ≫ pullback.fst q0 s) c.condition
                  rw [Category.assoc, hPInitFst, Category.assoc, Category.assoc sec_s, hEvKFst,
                    ← Category.assoc sec_s, hSecFst, ← Category.assoc c.fst, ← Category.assoc c.snd] at h
                  simpa [lTopSpaceCoeffPointSection, Category.assoc] using h) ≫
                pullback.snd pInit (lTopSpaceCoeffPointSection K).left = c.snd ≫ s :=
              pullback.lift_snd _ _ _
            rw [hL, hR, Category.assoc, pullback.condition, ← Category.assoc, h2]
        · rw [pullback.lift_snd]; exact h2)⟩⟩
  let fCod1 : pullback (pullback.snd pInit evK ≫ pSp) s ⟶ A_s :=
    pullback.lift
      (pullback.fst (pullback.snd pInit evK ≫ pSp) s ≫ pullback.fst pInit evK)
      (pullback.snd (pullback.snd pInit evK ≫ pSp) s)
      (by
        rw [Category.assoc, ← hWInit, ← Category.assoc (pullback.fst pInit _),
          pullback.condition, Category.assoc, hWEvK]
        exact pullback.condition)
  let fCod2 : pullback (pullback.snd pInit evK ≫ pSp) s ⟶ C_s :=
    pullback.lift
      (pullback.fst (pullback.snd pInit evK ≫ pSp) s ≫ pullback.snd pInit evK)
      (pullback.snd (pullback.snd pInit evK ≫ pSp) s)
      (by rw [Category.assoc]; exact pullback.condition)
  have hLiftCod1 : fCod1 ≫ pullback.fst lTopArrowInitialProj.{u} s =
      pullback.fst (pullback.snd pInit evK ≫ pSp) s ≫ pullback.fst pInit evK :=
    pullback.lift_fst _ _ _
  have hLiftCod2 : fCod2 ≫ pullback.fst pSp s =
      pullback.fst (pullback.snd pInit evK ≫ pSp) s ≫ pullback.snd pInit evK :=
    pullback.lift_fst _ _ _
  have hPbCod : IsPullback fCod1 fCod2 pInit_s evK_s := by
    refine ⟨⟨by
      apply pullback.hom_ext
      · rw [Category.assoc, hPInitFst, ← Category.assoc fCod1, hLiftCod1, Category.assoc,
          Category.assoc fCod2, hEvKFst, ← Category.assoc fCod2, hLiftCod2, Category.assoc,
          pullback.condition]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun c ↦ pullback.lift
        (pullback.lift (c.fst ≫ pullback.fst lTopArrowInitialProj.{u} s) (c.snd ≫ pullback.fst pSp s) (by
          have h := congrArg (· ≫ pullback.fst q0 s) c.condition
          rw [Category.assoc, hPInitFst, Category.assoc, hEvKFst] at h
          simpa [Category.assoc] using h))
        (c.snd ≫ pullback.snd pSp s) (by rw [pullback.lift_snd_assoc, Category.assoc, pullback.condition, ← Category.assoc]))
      (fun c ↦ by
        apply pullback.hom_ext
        · simp [fCod1, Category.assoc]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
      (fun c ↦ by
        apply pullback.hom_ext
        · simp [fCod2, Category.assoc]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
      (fun c m h1 h2 ↦ by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · have h := congrArg (· ≫ pullback.fst lTopArrowInitialProj.{u} s) h1
            simpa [fCod1, Category.assoc] using h
          · have h := congrArg (· ≫ pullback.fst pSp s) h2
            simpa [fCod2, Category.assoc] using h
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
  have : ((Over.pullback s).obj
      (Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpaceCoeffPointSection K).left))).left.KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hRF_secPb_dom s
  have : ((Over.pullback s).obj
      (Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left ≫
        lTopInverseImageCoeffProj spaces.{u}))).left.KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hRF_cod s
  have : (pullback (Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left
      (lTopSpaceCoeffPointSection K).left)).hom s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hRF_secPb_dom s
  have : (pullback (Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left ≫
      lTopInverseImageCoeffProj spaces.{u})).hom s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hRF_cod s
  have : (pullback pInit_s (sec_s ≫ evK_s)).KanComplex := kanComplex_of_iso_v hPbDom.isoPullback
  have : (pullback pInit_s evK_s).KanComplex := kanComplex_of_iso_v hPbCod.isoPullback
  have hComm : ((Over.pullback s).map secPb).left ≫ hPbCod.isoPullback.hom =
      hPbDom.isoPullback.hom ≫
        pullback.map pInit_s (sec_s ≫ evK_s) pInit_s evK_s (𝟙 A_s) sec_s (𝟙 B_s)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id]) := by
    have hSecPbFst : ((Over.pullback s).map secPb).left ≫
        pullback.fst (pullback.snd pInit evK ≫ pSp) s =
        pullback.fst (pullback.snd pInit (lTopSpaceCoeffPointSection K).left) s ≫ secPb.left :=
      pullback.lift_fst _ _ _
    have hSecLeftFst : secPb.left ≫ pullback.fst pInit evK =
        pullback.fst pInit (lTopSpaceCoeffPointSection K).left :=
      pullback.lift_fst _ _ _
    have hSecLeftSnd : secPb.left ≫ pullback.snd pInit evK =
        pullback.snd pInit (lTopSpaceCoeffPointSection K).left ≫ lTopSpacesCoeffSection.{u}.left :=
      pullback.lift_snd _ _ _
    have hCodFst := hPbCod.isoPullback_hom_fst
    have hCodSnd := hPbCod.isoPullback_hom_snd
    have hDomFst := hPbDom.isoPullback_hom_fst
    have hDomSnd := hPbDom.isoPullback_hom_snd
    apply pullback.hom_ext
    · rw [Category.assoc, hCodFst, Category.assoc, pullback.lift_fst, Category.comp_id, hDomFst]
      apply pullback.hom_ext
      · rw [Category.assoc, hLiftCod1, ← Category.assoc, hSecPbFst, Category.assoc,
          hSecLeftFst, hLiftDom1]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, hCodSnd, Category.assoc, pullback.lift_snd]
      conv_rhs => rw [← Category.assoc, hDomSnd]
      apply pullback.hom_ext
      · rw [Category.assoc, hLiftCod2, ← Category.assoc, hSecPbFst, Category.assoc,
          hSecLeftSnd, Category.assoc, hSecFst, ← Category.assoc, pullback.condition, Category.assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hR : HasSimplicialHomotopyInverse (((Over.pullback s).map secPb).left ≫ hPbCod.isoPullback.hom) := by
    rw [hComm]
    exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hPbMap))
  exact hasSimplicialHomotopyInverse_of_comp_right_v
    (hasSimplicialHomotopyInverse_of_isIso_v hPbCod.isoPullback.hom) hR

/-- The assembled zigzag over `(LTop.{u}).op` connecting `(LTop.{u}.op)_{/ lTopOpVertex (spaceSliceTopos K) _}`
to the pullback of `lTopOverInitialProj` along `lTopCartesianSpaceSection K`. -/
theorem rightFibrationZigzag_lTopSlice_to_universalSections (K : spaces.{u} _⦋0⦌) :
    RightFibrationZigzag
      (Over.mk (simplicialOvercategoryProjection
        (SSet.const (lTopOpVertex (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K)) :
          (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)))
      (Over.mk (pullback.snd lTopOverInitialProj.{u} (lTopCartesianSpaceSection K))) := by
  -- Step 1: Theorem A (`LTopSliceCoefficients`)
  have hA := rightFibrationZigzag_overcategory_lTopInverseImageCoeff
    (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K)
  -- Step 2: Section comparison (`RightFibrationPointwiseEquivalence (lTopSliceSectionComparison K)`)
  have hB : RightFibrationPointwiseEquivalence (lTopSliceSectionComparison K) :=
    rightFibrationPointwiseEquivalence_lTopSliceSectionComparison K
  -- Step 3: Pulling back `lTopArrowInitialEvalZero` along `lTopSpacesCoeffSection`

  let secPb := lTopCanonicalSectionPairInclusion K
  have hRF_secPb_dom := rightFibrations_lTopCanonicalSectionPairProj K
  have hSecPE := rightFibrationPointwiseEquivalence_lTopCanonicalSectionPairInclusion K
  -- Step 4: Universal sections zigzag (`LTopUniversalSections`)
  have hC := rightFibrationZigzag_arrowInitialPullback_overInitial (lTopSpaceCoeffPointSection K)
  exact ((hA.trans (RightFibrationZigzag.of_pointwise
      (rightFibrations_lTopInverseImageCoeffProj (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K))
      (rightFibrations_lTopSliceSectionPairsProj K) (lTopSliceSectionComparison K) hB)).trans
    (RightFibrationZigzag.of_pointwise hRF_secPb_dom (rightFibrations_lTopSliceSectionPairsProj K)
      secPb hSecPE).symm).trans hC

end

end HigherToposTheory.ToposShape
