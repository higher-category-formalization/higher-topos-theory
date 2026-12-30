module

public import HigherToposTheory.Chapter1.BousfieldLocalizationGenerators
import all HigherToposTheory.Chapter1.BousfieldLocalizationGenerators
public import HigherToposTheory.Chapter1.ReedyModelStructure
public import HigherToposTheory.Chapter1.SimplicialRelativeDegeneracies
public import HigherToposTheory.Chapter5.CombinatorialModelPresentability
import all HigherToposTheory.Chapter5.CombinatorialModelPresentability
import all HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
public import HigherToposTheory.Chapter5.PresheafPresentability
public import HigherToposTheory.Chapter5.ReflectiveBousfieldLocalizations
public import HigherToposTheory.Chapter5.SmallSetLocalizations
public import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
public import HigherToposTheory.Chapter6.LiteralAccessibility

import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import HigherToposTheory.Chapter1.QuillenAdjunctionMates
import HigherToposTheory.Chapter1.SimplicialQuillenAdjunctionCriterion
import all HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerProjectiveSimplicial
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerLatching
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerPresheaf
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerResolvedAdjunction
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerResolutions
import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping
import HigherToposTheory.Chapter5.ProductPreservingDiagramNerve
import HigherToposTheory.Chapter5.StrictDiagramFullyFaithful
import HigherToposTheory.Chapter5.StrictKanRectification
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# Unconditional `(2) ⇒ (1)` and sharp `(1) ⇒ (2)` reduction for HTT Proposition A.3.7.6

Advances [HTT Proposition A.3.7.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=929),
April 9, 2017, printed pp. 911–912 (PDF pp. 929–930), beyond
`HigherToposTheory.Chapter5.CombinatorialModelPresentability`:

> *Let `𝒞` be an ∞-category. The following conditions are equivalent:*
> *(1) The ∞-category `𝒞` is presentable.*
> *(2) There exists a combinatorial simplicial model category `𝐀` and an equivalence
>      `𝒞 ≃ N(𝐀°)`.*

## Attribution

The 6-step simplicial Dugger-adapter proof in Sections 1–2 implements the route sketched by
`@Yonoha` in
[Hub #3937 comment #8020171644](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3937#issuecomment-8020171644):
- **Reedy Brown comparison** (`cosimplicialHom_map_weakEquivalence_of_reedyCofibrant`): using
  `reedyModelCategory` (`Chapter1/ReedyModelStructure.lean`) and
  `SimplicialRelativeDegeneracies.mono_iff_mono_relativeLatchingMap`
  (`Chapter1/SimplicialRelativeDegeneracies.lean`).
- **Simplicial Dugger adapter** (`exists_simplicialDuggerEquivalence_of_combinatorialSimplicial`):
  comparing `Dugger.exists_homotopyDensePresentation` against the tensor frames
  `QY(c) ⊗ Δ[n]` via a projectively cofibrant zigzag `F ← H → G`, transferring derived full
  faithfulness of the right adjoint via Reedy Brown comparison, establishing the simplicial
  enrichment of `L_G ⊣ R_G` via `SimplicialTensorCotensor.isIso_cotensor`, and applying HTT
  Corollary A.3.7.10 (`exists_simplicialQuillenLocalization_nerveEquivalence`).

## Main results

1. **Reedy Brown comparison** (`cosimplicialHom_map_weakEquivalence_of_reedyCofibrant`): for any
   fibrant object `Z` in a model category with small limits and colimits, every degreewise weak
   equivalence between Reedy cofibrant cosimplicial objects induces a Kan–Quillen weak
   equivalence on cosimplicial mapping spaces `Hom(B•, Z) ⟶ Hom(A•, Z)`.
2. **Simplicial Dugger equivalence** (`exists_simplicialDuggerEquivalence_of_combinatorialSimplicial`):
   every combinatorial simplicial model category `A` admits a small ordinary category `C`, a left
   proper combinatorial simplicial left Bousfield localization `loc` of `Cᵒᵖ ⥤ SSet.{u}`, and a
   categorical equivalence between `N((WithModel (Cᵒᵖ ⥤ SSet.{u}) loc.model)°)` and `N(A°)`.
3. **Ordinary-category presheaf model equivalence**
   (`exists_categoricalEquivalence_projectivePresheafNerve_printedPresheaves`,
   `isPresentableQuasicategory_projectivePresheafBifibrantNerve`): for every small ordinary
   category `J`, the bifibrant coherent nerve of the projective Kan–Quillen model category
   `Jᵒᵖ ⥤ SSet.{u}` is categorically equivalent to `printedPresheaves (nerve J)`, hence
   presentable.
4. **Presentability of combinatorial left Bousfield localizations**
   (`isPresentableQuasicategory_bousfieldLocalization_bifibrantNerve`): combining HTT A.3.7.4
   (`bousfieldWeakEquivalences_eq_of_generatingTrivialCofibrations`),
   `BifibrantNerve.isLocal_iff_isFibrantMappingLocal`,
   HTT 5.5.4.2(3) (`IsLocalizationEndofunctor.isIndAccessible_tfae`), and HTT 5.5.1.6
   (`isIndAccessible_and_admitsSmallColimits_of_isLocalization`), every combinatorial simplicial
   left Bousfield localization of a left proper combinatorial simplicial model category with
   presentable nerve again has presentable nerve.
5. **Unconditional `(2) ⇒ (1)` of HTT Proposition A.3.7.6**
   (`isPresentableQuasicategory_bifibrantNerve_of_combinatorialSimplicial`,
   `isIndAccessible_and_admitsSmallColimits_bifibrantNerve_of_combinatorialSimplicial`,
   `isPresentableQuasicategory_of_combinatorialSimplicialModel`): for every combinatorial
   simplicial model category `A : Type (u + 1)`, `N(A°)` is presentable under both
   `IsPresentableQuasicategory` and literal HTT Definition 5.4.2.1 / 5.5.0.1
   (`IsIndAccessible ∧ AdmitsSmallColimits`).
6. **Sharp `(1) ⇒ (2)` reduction**
   (`exists_smallEdgeSet_presheafLocalization_of_isPresentable`,
   `exists_combinatorialSimplicialModel_of_presentable_ordinaryPresheafLocalization`): every
   presentable `𝒞 : SSet.{u + 1}` is categorically equivalent to `S₀⁻¹ printedPresheaves A` for a
   small quasicategory `A` and a `u`-small edge set `S₀`, giving `(1) ⇒ (2)` unconditionally
   whenever `printedPresheaves A` admits a combinatorial simplicial model presentation (in
   particular when `A = nerve J` for any small ordinary category `J`). General non-ordinary `A`
   awaits HTT Proposition 5.1.1.1 (`#1463`).
-/

public section

open CategoryTheory hiding nerve
open EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open HigherToposTheory.SplitUniverseQuillen
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open HigherToposTheory.ModelStructureChange
open HigherToposTheory.ReedyCategory
open HigherToposTheory.WeakExponentialLimit
open scoped Simplicial

noncomputable section

universe u v w

namespace HigherToposTheory.CombinatorialModelPresentability

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment SSet.{u}

/-! ### Section 1: Reedy Brown comparison lemma for cosimplicial mapping spaces -/

section ReedyBrownComparison

variable {M : Type v} [Category.{u} M]

/-- The cosimplicial mapping simplicial set `Hom_M(A•, Z)` into `Z : M`. -/
@[expose] def cosimplicialHom (Z : M) : (SimplexCategory ⥤ M)ᵒᵖ ⥤ SSet.{u} where
  obj A :=
    { obj n := ULift.{u} (A.unop.obj n.unop ⟶ Z)
      map α := ↾fun u ↦ ULift.up (A.unop.map α.unop ≫ u.down)
      map_id _ := by
        apply ConcreteCategory.hom_ext; intro u; apply ULift.down_injective; simp
      map_comp _ _ := by
        apply ConcreteCategory.hom_ext; intro u; apply ULift.down_injective; simp }
  map {A₁ A₂} φ :=
    { app n := ↾fun u ↦ ULift.up (φ.unop.app n.unop ≫ u.down)
      naturality _ _ α := by
        apply ConcreteCategory.hom_ext; intro u; apply ULift.down_injective
        dsimp
        rw [← Category.assoc, ← Category.assoc, φ.unop.naturality α.unop] }

section PowerFunctor

variable [HasProducts.{u} M]

/-- Component projection of `Pi.lift` for constant products. -/
private theorem pi_lift_π {ι : Type u} {Z A : M} (f : ι → (A ⟶ Z)) (i : ι) :
    Pi.lift f ≫ Pi.π (fun _ : ι ↦ Z) i = f i :=
  limit.lift_π (Fan.mk A f) ⟨i⟩

/-- Contravariant power functor `X ↦ ∏_{x ∈ X} Z` from `(Type u)ᵒᵖ` to `M`. -/
private abbrev powerFunctor (Z : M) : (Type u)ᵒᵖ ⥤ M where
  obj X := ∏ᶜ fun _ : X.unop ↦ Z
  map {X Y} f := Pi.lift fun y : Y.unop ↦ Pi.π (fun _ : X.unop ↦ Z) (f.unop y)
  map_id _ := by apply Pi.hom_ext; intro _; simp
  map_comp _ _ := by apply Pi.hom_ext; intro _; simp

/-- Left adjoint `A ↦ op (ULift (A ⟶ Z))` to `powerFunctor Z`. -/
private def powerLeftAdjoint (Z : M) : M ⥤ (Type u)ᵒᵖ where
  obj A := op (ULift.{u} (A ⟶ Z))
  map f := (↾fun u ↦ ULift.up (f ≫ u.down)).op
  map_id _ := by
    apply Quiver.Hom.unop_inj; apply ConcreteCategory.hom_ext; intro u
    apply ULift.down_injective; simp
  map_comp _ _ := by
    apply Quiver.Hom.unop_inj; apply ConcreteCategory.hom_ext; intro u
    apply ULift.down_injective; simp

private def powerAdjunction (Z : M) : powerLeftAdjoint.{u, v} Z ⊣ powerFunctor.{u, v} Z :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A X ↦
        { toFun := fun f ↦ Pi.lift fun x : X.unop ↦ (f.unop x).down
          invFun := fun g ↦ (↾fun x : X.unop ↦ ULift.up (g ≫ Pi.π _ x)).op
          left_inv := fun f ↦ by
            apply Quiver.Hom.unop_inj; apply ConcreteCategory.hom_ext; intro x
            apply ULift.down_injective
            change (Pi.lift (fun x : X.unop ↦ (f.unop x).down) ≫ Pi.π _ x) = (f.unop x).down
            exact limit.lift_π (Fan.mk A (fun x : X.unop ↦ (f.unop x).down)) ⟨x⟩
          right_inv := fun g ↦ by
            apply Pi.hom_ext; intro x
            exact limit.lift_π (Fan.mk A (fun x : X.unop ↦ g ≫ Pi.π _ x)) ⟨x⟩ }
      homEquiv_naturality_left_symm := fun {A B X} f g ↦ by
        apply Quiver.Hom.unop_inj; apply ConcreteCategory.hom_ext; intro x
        apply ULift.down_injective
        change (f ≫ g) ≫ Pi.π _ x = f ≫ (g ≫ Pi.π _ x)
        exact Category.assoc _ _ _
      homEquiv_naturality_right := fun {A X Y} f g ↦ by
        apply Pi.hom_ext; intro y
        change Pi.lift (fun y : Y.unop ↦ ((f ≫ g).unop y).down) ≫ Pi.π _ y =
          (Pi.lift (fun x : X.unop ↦ (f.unop x).down) ≫
            Pi.lift (fun y : Y.unop ↦ Pi.π _ (g.unop y))) ≫ Pi.π _ y
        rw [limit.lift_π, Fan.mk_π_app, Category.assoc, limit.lift_π, Fan.mk_π_app,
          limit.lift_π, Fan.mk_π_app]
        rfl }

private instance (Z : M) : (powerFunctor.{u, v} Z).IsRightAdjoint :=
  (powerAdjunction Z).isRightAdjoint

/-- The cosimplicial power `D_Z(H)^n = ∏_{H_n} Z`. -/
private abbrev cosimplicialPower (H : SSet.{u}) (Z : M) : SimplexCategory ⥤ M :=
  H.rightOp ⋙ powerFunctor.{u, v} Z

private def cosimplicialPowerRestrict {H₁ H₂ : SSet.{u}} (i : H₁ ⟶ H₂) (Z : M) :
    cosimplicialPower H₂ Z ⟶ cosimplicialPower H₁ Z :=
  Functor.whiskerRight (NatTrans.rightOp i) (powerFunctor.{u, v} Z)

private def toCosimplicialPower (A : SimplexCategory ⥤ M) {H : SSet.{u}} {Z : M}
    (a : H ⟶ (cosimplicialHom Z).obj (op A)) : A ⟶ cosimplicialPower H Z where
  app n := Pi.lift fun x : H.obj (op n) ↦ (a.app (op n) x).down
  naturality {n₁ n₂} f := by
    apply Pi.hom_ext; intro x
    have hnat : (a.app (op n₁) (H.map f.op x)).down =
        A.map f ≫ (a.app (op n₂) x).down :=
      congrArg ULift.down (a.naturality_apply f.op x)
    simp only [cosimplicialPower, Functor.comp_map, Functor.rightOp_map, powerFunctor,
      Category.assoc, limit.lift_π, Fan.mk_π_app]
    exact hnat.symm

private def fromCosimplicialPower (A : SimplexCategory ⥤ M) {H : SSet.{u}} {Z : M}
    (z : A ⟶ cosimplicialPower H Z) : H ⟶ (cosimplicialHom Z).obj (op A) where
  app n := ↾fun x ↦ ULift.up (z.app n.unop ≫ Pi.π _ x)
  naturality n₁ n₂ α := by
    apply ConcreteCategory.hom_ext; intro x; apply ULift.down_injective
    have hz := congrArg (· ≫ Pi.π (fun _ : H.obj n₁ ↦ Z) x) (z.naturality α.unop)
    change z.app n₂.unop ≫ Pi.π (fun _ : H.obj n₂ ↦ Z) (H.map α x) =
      A.map α.unop ≫ z.app n₁.unop ≫ Pi.π (fun _ : H.obj n₁ ↦ Z) x
    rw [Category.assoc] at hz
    have hpi : (cosimplicialPower H Z).map α.unop ≫ Pi.π (fun _ : H.obj n₁ ↦ Z) x =
        Pi.π (fun _ : H.obj n₂ ↦ Z) (H.map α x) :=
      pi_lift_π (fun y : H.obj n₁ ↦ Pi.π (fun _ : H.obj n₂ ↦ Z) (H.map α y)) x
    rw [Category.assoc, hpi] at hz
    exact hz.symm

/-- For fibrant `Z`, restriction of powers along an injective map of index types is a fibration. -/
private theorem powerFunctor_map_fibration [HasTerminal M] [ModelCategory M]
    (Z : M) [IsFibrant Z] {R S : Type u} (e : R ⟶ S) [Mono e] :
    fibrations M ((powerFunctor.{u, v} Z).map e.op) := by
  rw [← trivialCofibrations_rlp]
  intro X₁ X₂ f hf
  have hZ : fibrations M (terminal.from Z) :=
    (fibration_iff _).1 ((isFibrant_iff Z).1 inferInstance)
  have : HasLiftingProperty f (terminal.from Z) := hasLiftingProperty_of_wfs _ _ hf hZ
  refine ⟨fun {a b} sq ↦ ?_⟩
  have he : Function.Injective e := (CategoryTheory.mono_iff_injective e).1 inferInstance
  have aux (t : S) : ∃ g : X₂ ⟶ Z, f ≫ g = a ≫ Pi.π _ t ∧ ∀ s, e s = t → g = b ≫ Pi.π _ s := by
    by_cases h : ∃ s, e s = t
    · obtain ⟨s, rfl⟩ := h
      have hcomm : f ≫ b ≫ Pi.π (fun _ : R ↦ Z) s = a ≫ Pi.π (fun _ : S ↦ Z) (e s) := by
        have hsq := congrArg (· ≫ Pi.π (fun _ : R ↦ Z) s) sq.w
        rw [Category.assoc, Category.assoc] at hsq
        have hpi : (powerFunctor.{u, v} Z).map e.op ≫ Pi.π (fun _ : R ↦ Z) s =
            Pi.π (fun _ : S ↦ Z) (e s) :=
          pi_lift_π (fun y : R ↦ Pi.π (fun _ : S ↦ Z) (e y)) s
        rw [hpi] at hsq
        exact hsq.symm
      exact ⟨b ≫ Pi.π _ s, hcomm, fun s' hs' ↦ congrArg (b ≫ Pi.π _ ·) (he hs').symm⟩
    · let csq : CommSq (a ≫ Pi.π _ t) f (terminal.from Z) (terminal.from X₂) :=
        ⟨terminal.hom_ext _ _⟩
      exact ⟨csq.lift, csq.fac_left, fun s hs ↦ (h ⟨s, hs⟩).elim⟩
  choose l hl hle using aux
  refine ⟨⟨⟨Pi.lift l, ?_, ?_⟩⟩⟩
  · apply Pi.hom_ext; intro t
    rw [Category.assoc, pi_lift_π]
    exact hl t
  · apply Pi.hom_ext; intro s
    rw [Category.assoc,
      show (powerFunctor.{u, v} Z).map e.op ≫ Pi.π (fun _ : R ↦ Z) s =
        Pi.π (fun _ : S ↦ Z) (e s) from pi_lift_π _ s,
      pi_lift_π]
    exact hle (e s) s rfl

end PowerFunctor

section ReedyFibration

variable [HasLimitsOfSize.{u, u} M] [HasColimitsOfSize.{u, u} M] [ModelCategory M]

omit [HasColimitsOfSize.{u, u} M] [ModelCategory M] in
private theorem hasLimitsOfSize_zero_zero : HasLimitsOfSize.{0, 0} M :=
  hasLimitsOfSizeShrink.{0, 0, u, u} M

omit [HasLimitsOfSize.{u, u} M] [ModelCategory M] in
private theorem hasColimitsOfSize_zero_zero : HasColimitsOfSize.{0, 0} M :=
  hasColimitsOfSizeShrink.{0, 0, u, u} M

/-- The matching object of `cosimplicialPower H Z` at `⦋n⦌` is canonically isomorphic to
`powerFunctor Z` applied to the opposite of the latching object of `H` at `op ⦋n⦌`. -/
private def cosimplicialPower_matchingIso (H : SSet.{u}) (Z : M) (n : ℕ) :
    letI := hasLimitsOfSize_zero_zero (M := M)
    simplexReedyCategory.matchingObject (cosimplicialPower H Z) ⦋n⦌ ≅
      (powerFunctor.{u, v} Z).obj
        (op (colimit (rightSieveDiagram H (simplexReedyCategory.op.latchingObjects (op ⦋n⦌))))) := by
  let : HasLimitsOfSize.{0, 0} M := hasLimitsOfSize_zero_zero
  let R := simplexReedyCategory
  let D := rightSieveDiagram H (R.op.latchingObjects (op ⦋n⦌))
  have hdiag : R.matchingDiagram (cosimplicialPower H Z) ⦋n⦌ =
      (R.matchingIndexEquivOpLatching ⦋n⦌).functor ⋙ D.op ⋙ powerFunctor.{u, v} Z := rfl
  let cOp : LimitCone D.op :=
    ⟨(colimit.cocone D).op, (colimit.isColimit D).op⟩
  let hlim : IsLimit ((powerFunctor.{u, v} Z).mapCone cOp.cone) :=
    isLimitOfPreserves (powerFunctor.{u, v} Z) cOp.isLimit
  let hlim' : IsLimit (((powerFunctor.{u, v} Z).mapCone cOp.cone).whisker
      (R.matchingIndexEquivOpLatching ⦋n⦌).functor) :=
    IsLimit.whiskerEquivalence hlim (R.matchingIndexEquivOpLatching ⦋n⦌)
  exact limit.isoLimitCone ⟨_, hlim'⟩

omit [HasColimitsOfSize.{u, u} M] [ModelCategory M] in
@[reassoc]
private theorem cosimplicialPower_matchingIso_inv_π (H : SSet.{u}) (Z : M) (n : ℕ)
    (a : simplexReedyCategory.MatchingIndex ⦋n⦌) :
    letI := hasLimitsOfSize_zero_zero (M := M)
    (cosimplicialPower_matchingIso H Z n).inv ≫
        limit.π (simplexReedyCategory.matchingDiagram (cosimplicialPower H Z) ⦋n⦌) a =
      (powerFunctor.{u, v} Z).map
        (colimit.ι (rightSieveDiagram H (simplexReedyCategory.op.latchingObjects (op ⦋n⦌)))
          (simplexReedyCategory.matchingIndexOp ⦋n⦌ a)).op :=
  limit.isoLimitCone_inv_π _ a

omit [HasColimitsOfSize.{u, u} M] [ModelCategory M] in
set_option backward.isDefEq.respectTransparency false in
private theorem cosimplicialPower_matchingMap_comp_iso (H : SSet.{u}) (Z : M) (n : ℕ) :
    letI := hasLimitsOfSize_zero_zero (M := M)
    simplexReedyCategory.matchingMap (cosimplicialPower H Z) ⦋n⦌ ≫
        (cosimplicialPower_matchingIso H Z n).hom =
      (powerFunctor.{u, v} Z).map
        (latchingMap H simplexReedyCategory.op (op ⦋n⦌)).op := by
  let : HasLimitsOfSize.{0, 0} M := hasLimitsOfSize_zero_zero
  apply (cancel_mono (cosimplicialPower_matchingIso H Z n).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply limit.hom_ext
  intro a
  rw [matchingMap_π, Category.assoc, cosimplicialPower_matchingIso_inv_π,
    ← Functor.map_comp, ← op_comp, latchingMap_ι]
  rfl

omit [HasColimitsOfSize.{u, u} M] [ModelCategory M] in
set_option backward.isDefEq.respectTransparency false in
private theorem cosimplicialPower_matchingObjectMap_iso {H₁ H₂ : SSet.{u}} (i : H₁ ⟶ H₂)
    (Z : M) (n : ℕ) :
    letI := hasLimitsOfSize_zero_zero (M := M)
    simplexReedyCategory.matchingObjectMap (cosimplicialPowerRestrict i Z) ⦋n⦌ ≫
        (cosimplicialPower_matchingIso H₁ Z n).hom =
      (cosimplicialPower_matchingIso H₂ Z n).hom ≫
        (powerFunctor.{u, v} Z).map
          (rightSieveColimitMap i (simplexReedyCategory.op.latchingObjects (op ⦋n⦌))).op := by
  let : HasLimitsOfSize.{0, 0} M := hasLimitsOfSize_zero_zero
  apply (cancel_mono (cosimplicialPower_matchingIso H₁ Z n).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply limit.hom_ext
  intro a
  rw [matchingObjectMap_π, Category.assoc, Category.assoc,
    cosimplicialPower_matchingIso_inv_π, ← Functor.map_comp, ← op_comp,
    rightSieveColimitMap_ι, op_comp, Functor.map_comp]
  have h := cosimplicialPower_matchingIso_inv_π H₂ Z n a
  have h' : (cosimplicialPower_matchingIso H₂ Z n).hom ≫
      (powerFunctor.{u, v} Z).map
        (colimit.ι (rightSieveDiagram H₂ (simplexReedyCategory.op.latchingObjects (op ⦋n⦌)))
          (simplexReedyCategory.matchingIndexOp ⦋n⦌ a)).op =
      limit.π (simplexReedyCategory.matchingDiagram (cosimplicialPower H₂ Z) ⦋n⦌) a := by
    rw [← h, Iso.hom_inv_id_assoc]
  rw [← Category.assoc]
  exact (congrArg (· ≫ (cosimplicialPowerRestrict i Z).app a.obj.right) h').symm

set_option backward.isDefEq.respectTransparency false in
/-- The relative matching map of `cosimplicialPowerRestrict i Z` at `⦋n⦌` is isomorphic in
`Arrow M` to `(powerFunctor Z).map (relativeLatchingMap i simplexReedyCategory.op (op ⦋n⦌)).op`. -/
private def cosimplicialPowerRestrict_relativeMatching_arrowIso
    {H₁ H₂ : SSet.{u}} (i : H₁ ⟶ H₂) (Z : M) (n : ℕ) :
    letI := hasLimitsOfSize_zero_zero (M := M)
    Arrow.mk (simplexReedyCategory.relativeMatchingMap (cosimplicialPowerRestrict i Z) ⦋n⦌) ≅
      Arrow.mk ((powerFunctor.{u, v} Z).map
        (relativeLatchingMap i simplexReedyCategory.op (op ⦋n⦌)).op) := by
  let : HasLimitsOfSize.{0, 0} M := hasLimitsOfSize_zero_zero
  let R := simplexReedyCategory
  let hPush : IsPushout (latchingMap H₁ R.op (op ⦋n⦌))
      (rightSieveColimitMap i (R.op.latchingObjects (op ⦋n⦌)))
      (pushout.inl _ _) (pushout.inr _ _) := IsPushout.of_hasPushout _ _
  have hPbOp : IsPullback
      (pushout.inl (latchingMap H₁ R.op (op ⦋n⦌))
        (rightSieveColimitMap i (R.op.latchingObjects (op ⦋n⦌)))).op
      (pushout.inr (latchingMap H₁ R.op (op ⦋n⦌))
        (rightSieveColimitMap i (R.op.latchingObjects (op ⦋n⦌)))).op
      (latchingMap H₁ R.op (op ⦋n⦌)).op
      (rightSieveColimitMap i (R.op.latchingObjects (op ⦋n⦌))).op := hPush.op.flip
  have hPbM := hPbOp.map (powerFunctor.{u, v} Z)
  have hPbTarget : IsPullback
      ((powerFunctor.{u, v} Z).map (pushout.inl _ _).op)
      ((powerFunctor.{u, v} Z).map (pushout.inr _ _).op ≫
        (cosimplicialPower_matchingIso H₂ Z n).inv)
      (R.matchingMap (cosimplicialPower H₁ Z) ⦋n⦌)
      (R.matchingObjectMap (cosimplicialPowerRestrict i Z) ⦋n⦌) :=
    hPbM.of_iso (Iso.refl _) (Iso.refl _) (cosimplicialPower_matchingIso H₂ Z n).symm
      (cosimplicialPower_matchingIso H₁ Z n).symm
      (by simp) (by simp; rfl)
      (by
        simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
        rw [Iso.comp_inv_eq]
        exact (cosimplicialPower_matchingMap_comp_iso H₁ Z n).symm)
      (by
        simp only [Iso.symm_hom]
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
        exact (cosimplicialPower_matchingObjectMap_iso i Z n).symm)
  let ePb := hPbTarget.isoPullback
  refine Arrow.isoMk (Iso.refl _) ePb.symm ?_
  apply hPbTarget.hom_ext
  · change (𝟙 _ ≫ (powerFunctor.{u, v} Z).map (relativeLatchingMap i R.op (op ⦋n⦌)).op) ≫
        (powerFunctor.{u, v} Z).map (pushout.inl _ _).op =
      (R.relativeMatchingMap (cosimplicialPowerRestrict i Z) ⦋n⦌ ≫ ePb.symm.hom) ≫
        (powerFunctor.{u, v} Z).map (pushout.inl _ _).op
    have h1 : ePb.symm.hom ≫ (powerFunctor.{u, v} Z).map (pushout.inl _ _).op =
        pullback.fst _ _ := by
      change ePb.inv ≫ _ = _; rw [Iso.inv_comp_eq]; exact hPbTarget.isoPullback_hom_fst.symm
    rw [Category.id_comp, Category.assoc, h1, relativeMatchingMap_fst, ← Functor.map_comp,
      ← op_comp, show pushout.inl _ _ ≫ relativeLatchingMap i R.op (op ⦋n⦌) = i.app (op ⦋n⦌) from
        pushout.inl_desc _ _ _]
    rfl
  · change (𝟙 _ ≫ (powerFunctor.{u, v} Z).map (relativeLatchingMap i R.op (op ⦋n⦌)).op) ≫
        (powerFunctor.{u, v} Z).map (pushout.inr _ _).op ≫
          (cosimplicialPower_matchingIso H₂ Z n).inv =
      (R.relativeMatchingMap (cosimplicialPowerRestrict i Z) ⦋n⦌ ≫ ePb.symm.hom) ≫
        (powerFunctor.{u, v} Z).map (pushout.inr _ _).op ≫
          (cosimplicialPower_matchingIso H₂ Z n).inv
    have h2 : ePb.symm.hom ≫ (powerFunctor.{u, v} Z).map (pushout.inr _ _).op ≫
        (cosimplicialPower_matchingIso H₂ Z n).inv = pullback.snd _ _ := by
      change ePb.inv ≫ _ = _; rw [Iso.inv_comp_eq]; exact hPbTarget.isoPullback_hom_snd.symm
    rw [Category.id_comp, Category.assoc, h2, relativeMatchingMap_snd, ← Functor.map_comp_assoc,
      ← op_comp, show pushout.inr _ _ ≫ relativeLatchingMap i R.op (op ⦋n⦌) =
        latchingMap H₂ R.op (op ⦋n⦌) from pushout.inr_desc _ _ _,
      ← cosimplicialPower_matchingMap_comp_iso H₂ Z n, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

omit [HasColimitsOfSize.{u, u} M] in
private theorem cosimplicialPowerRestrict_reedyFibration {H₁ H₂ : SSet.{u}}
    (i : H₁ ⟶ H₂) [Mono i] (Z : M) [IsFibrant Z] :
    letI := hasLimitsOfSize_zero_zero (M := M)
    reedyFibrations simplexReedyCategory M (cosimplicialPowerRestrict i Z) := by
  let : HasLimitsOfSize.{0, 0} M := hasLimitsOfSize_zero_zero
  intro ⟨n⟩
  have hMono : Mono (relativeLatchingMap i simplexReedyCategory.op (op ⦋n⦌)) :=
    (SimplicialRelativeDegeneracies.mono_iff_mono_relativeLatchingMap i).1 inferInstance n
  exact ((fibrations M).arrow_mk_iso_iff
    (cosimplicialPowerRestrict_relativeMatching_arrowIso i Z n)).2
      (powerFunctor_map_fibration Z _)

/-- A Reedy trivial cofibration between cosimplicial objects maps under `cosimplicialHom Z`
(for fibrant `Z`) to a trivial Kan fibration. -/
private theorem cosimplicialHom_map_reedyTrivialCofibration (Z : M) [IsFibrant Z]
    {A₁ A₂ : SimplexCategory ⥤ M} (g : A₁ ⟶ A₂)
    (hg : letI := hasColimitsOfSize_zero_zero (M := M)
      reedyTrivialCofibrations simplexReedyCategory M g) :
    letI := kanQuillenModelCategory.{u}
    trivialFibrations SSet.{u} ((cosimplicialHom Z).map g.op) := by
  let : HasLimitsOfSize.{0, 0} M := hasLimitsOfSize_zero_zero
  let : HasColimitsOfSize.{0, 0} M := hasColimitsOfSize_zero_zero
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  rw [← cofibrations_rlp]
  intro H₁ H₂ i hi
  let : Mono i := (modelCategoryQuillen.cofibration_iff i).1 ((cofibration_iff i).2 hi)
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hcomm : toCosimplicialPower A₁ b ≫ cosimplicialPowerRestrict i Z =
      g ≫ toCosimplicialPower A₂ a := by
    apply NatTrans.ext; funext n; apply Pi.hom_ext; intro x
    have heq : (b.app (op n) (i.app (op n) x)).down =
        g.app n ≫ (a.app (op n) x).down :=
      (congrArg ULift.down
        (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op n)) x)).symm
    change ((toCosimplicialPower A₁ b).app n ≫ (cosimplicialPowerRestrict i Z).app n) ≫
        Pi.π (fun _ : H₁.obj (op n) ↦ Z) x =
      (g.app n ≫ (toCosimplicialPower A₂ a).app n) ≫ Pi.π (fun _ : H₁.obj (op n) ↦ Z) x
    rw [Category.assoc, Category.assoc,
      show (cosimplicialPowerRestrict i Z).app n ≫ Pi.π (fun _ : H₁.obj (op n) ↦ Z) x =
        Pi.π (fun _ : H₂.obj (op n) ↦ Z) (i.app (op n) x) from pi_lift_π _ x]
    change Pi.lift (fun y : H₂.obj (op n) ↦ (b.app (op n) y).down) ≫
        Pi.π (fun _ : H₂.obj (op n) ↦ Z) (i.app (op n) x) =
      g.app n ≫ Pi.lift (fun y : H₁.obj (op n) ↦ (a.app (op n) y).down) ≫
        Pi.π (fun _ : H₁.obj (op n) ↦ Z) x
    rw [pi_lift_π, pi_lift_π]
    exact heq
  have hfib := cosimplicialPowerRestrict_reedyFibration i Z
  have : HasLiftingProperty g (cosimplicialPowerRestrict i Z) :=
    hasLiftingProperty_of_reedyTrivialCofibration_reedyFibration
      simplexReedyCategory_hasTrivialEndomorphisms g (cosimplicialPowerRestrict i Z) hg hfib
  let dsq : CommSq (toCosimplicialPower A₁ b) g (cosimplicialPowerRestrict i Z)
      (toCosimplicialPower A₂ a) := ⟨hcomm⟩
  refine ⟨⟨⟨fromCosimplicialPower A₂ dsq.lift, ?_, ?_⟩⟩⟩
  · apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
    apply ULift.down_injective
    have he := congrArg (· ≫ Pi.π (fun _ : H₁.obj n ↦ Z) x)
      (NatTrans.congr_app dsq.fac_right n.unop)
    change dsq.lift.app n.unop ≫ Pi.π (fun _ : H₂.obj n ↦ Z) (i.app n x) = (a.app n x).down
    rw [NatTrans.comp_app, Category.assoc,
      show (cosimplicialPowerRestrict i Z).app n.unop ≫ Pi.π (fun _ : H₁.obj n ↦ Z) x =
        Pi.π (fun _ : H₂.obj n ↦ Z) (i.app n x) from pi_lift_π _ x] at he
    exact he.trans (pi_lift_π _ x)
  · apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
    apply ULift.down_injective
    have he := congrArg (· ≫ Pi.π (fun _ : H₂.obj n ↦ Z) x)
      (NatTrans.congr_app dsq.fac_left n.unop)
    change g.app n.unop ≫ dsq.lift.app n.unop ≫ Pi.π (fun _ : H₂.obj n ↦ Z) x = (b.app n x).down
    rw [NatTrans.comp_app, Category.assoc] at he
    exact he.trans (pi_lift_π _ x)

/-- **Reedy Brown comparison lemma for cosimplicial frames.**
For any fibrant object `Z` in a model category `M` with small limits and colimits, every
degreewise weak equivalence `φ : A ⟶ B` between Reedy cofibrant cosimplicial objects induces
a Kan–Quillen weak equivalence `Hom_M(B•, Z) ⟶ Hom_M(A•, Z)`. -/
theorem cosimplicialHom_map_weakEquivalence_of_reedyCofibrant (Z : M) [IsFibrant Z]
    {A B : SimplexCategory ⥤ M}
    (hA : letI := hasColimitsOfSizeShrink.{0, 0, u, u} M
      ∀ n : ℕ, cofibrations M (relativeLatchingMap (initial.to A) simplexReedyCategory ⦋n⦌))
    (hB : letI := hasColimitsOfSizeShrink.{0, 0, u, u} M
      ∀ n : ℕ, cofibrations M (relativeLatchingMap (initial.to B) simplexReedyCategory ⦋n⦌))
    (φ : A ⟶ B) (hφ : ∀ n : SimplexCategory, WeakEquivalence (φ.app n)) :
    simplicialGeometricWeakEquivalences ((cosimplicialHom Z).map φ.op) := by
  let : HasLimitsOfSize.{0, 0} M := hasLimitsOfSize_zero_zero
  let : HasColimitsOfSize.{0, 0} M := hasColimitsOfSize_zero_zero
  let : CategoryWithCofibrations (SimplexCategory ⥤ M) :=
    reedyCategoryWithCofibrations simplexReedyCategory M
  let : CategoryWithFibrations (SimplexCategory ⥤ M) :=
    reedyCategoryWithFibrations simplexReedyCategory M
  let : CategoryWithWeakEquivalences (SimplexCategory ⥤ M) :=
    reedyCategoryWithWeakEquivalences SimplexCategory M
  let : ModelCategory (SimplexCategory ⥤ M) :=
    reedyModelCategory simplexReedyCategory M simplexReedyCategory_hasTrivialEndomorphisms
  let : IsCofibrant A := (isCofibrant_iff A).2 ((cofibration_iff _).2 fun ⟨n⟩ ↦ hA n)
  let : IsCofibrant B := (isCofibrant_iff B).2 ((cofibration_iff _).2 fun ⟨n⟩ ↦ hB n)
  let : WeakEquivalence φ :=
    (weakEquivalence_iff φ).2 fun n ↦ (weakEquivalence_iff _).1 (hφ n)
  let fac := Classical.choice (inferInstance : Nonempty (CofibrantBrownFactorization φ))
  have htriv : ∀ {X Y : SimplexCategory ⥤ M} (g : X ⟶ Y),
      trivialCofibrations (SimplexCategory ⥤ M) g →
      reedyTrivialCofibrations simplexReedyCategory M g := fun g hg ↦
    (reedyTrivialCofibrations_iff (R := simplexReedyCategory)
      (fun _ _ he ↦ simplexReedyCategory_hasTrivialEndomorphisms.right_eq_id _ he) g).2 hg
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  have hi : trivialCofibrations (SimplexCategory ⥤ M) fac.i :=
    (mem_trivialCofibrations_iff _).2 ⟨(cofibration_iff _).2 fac.hi, inferInstance⟩
  have hs : trivialCofibrations (SimplexCategory ⥤ M) fac.s :=
    (mem_trivialCofibrations_iff _).2 ⟨inferInstance, inferInstance⟩
  have hwi : WeakEquivalence ((cosimplicialHom Z).map fac.i.op) :=
    (weakEquivalence_iff _).2 (cosimplicialHom_map_reedyTrivialCofibration Z fac.i (htriv _ hi)).2
  have hws : WeakEquivalence ((cosimplicialHom Z).map fac.s.op) :=
    (weakEquivalence_iff _).2 (cosimplicialHom_map_reedyTrivialCofibration Z fac.s (htriv _ hs)).2
  have hsp : (cosimplicialHom Z).map fac.p.op ≫ (cosimplicialHom Z).map fac.s.op = 𝟙 _ := by
    rw [← (cosimplicialHom Z).map_comp, ← op_comp, fac.s_p, op_id, (cosimplicialHom Z).map_id]
  have hwp : WeakEquivalence ((cosimplicialHom Z).map fac.p.op) :=
    (weakEquivalence_postcomp_iff _ ((cosimplicialHom Z).map fac.s.op)).1
      (by rw [hsp]; infer_instance)
  have hfac : (cosimplicialHom Z).map φ.op =
      (cosimplicialHom Z).map fac.p.op ≫ (cosimplicialHom Z).map fac.i.op := by
    rw [← (cosimplicialHom Z).map_comp, ← op_comp, fac.fac]
  have hres : WeakEquivalence ((cosimplicialHom Z).map φ.op) := by
    rw [hfac]; infer_instance
  exact (weakEquivalence_iff _).1 hres

end ReedyFibration

end ReedyBrownComparison

/-! ### Section 2: Simplicial Dugger adapter (`@Yonoha`'s `#3937#issuecomment-8020171644` route) -/

section SimplicialDuggerAdapter

local instance (priority := 2000) : EnrichedOrdinaryCategory V SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

/-- Every frame family `F : C × SimplexCategory ⥤ M` whose Dugger adjunction is Quillen has
Reedy-cofibrant fibers `F(c, -)`. -/
private theorem reedyCofibrant_of_duggerQuillen {C : Type u} [SmallCategory C]
    {M : Type v} [Category.{u} M] [HasColimits.{u} M] [ModelCategory M]
    (F : C × SimplexCategory ⥤ M)
    (q : letI := kanQuillenModelCategory.{u}; letI := projectiveKanQuillenModelCategory Cᵒᵖ;
      IsQuillenAdjunction (Dugger.adjunction F))
    (c : C) (n : ℕ) :
    letI := hasColimitsOfSizeShrink.{0, 0, u, u} M
    cofibrations M (relativeLatchingMap
      (initial.to (Prod.sectR c SimplexCategory ⋙ F)) simplexReedyCategory ⦋n⦌) := by
  let : HasColimitsOfSize.{0, 0} M := hasColimitsOfSizeShrink.{0, 0, u, u} M
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := projectiveKanQuillenModelCategory Cᵒᵖ
  have hFiber := ((Dugger.isQuillenAdjunction_iff_frames F).1 q).1 c
  let : (Dugger.fiberRealization F c).IsLeftAdjoint := (Dugger.fiberAdjunction F c).isLeftAdjoint
  rw [Dugger.relativeLatching_iff (cofibrations M) (initial.to (Prod.sectR c SimplexCategory ⋙ F))
    (fun k ↦ IsInitial.isInitialObj ((evaluation _ M).obj k) _ initialIsInitial) n]
  exact (Dugger.boundaryTest_iff_latching (Dugger.fiberRealization F c) (Dugger.frameIso F c)
    (cofibrations M)).1 hFiber n

/-- The simplicial tensor frame `G(c, [n]) = QY(c) ⊗ Δ[n]` associated to a functor `QY : C ⥤ U A`. -/
private def tensorFrame {C : Type u} [SmallCategory C]
    {A : Type v} [EnrichedCategory V A]
    (T : SimplicialTensorCotensor (C := U A)) (QY : C ⥤ U A) :
    C × SimplexCategory ⥤ U A :=
  Functor.uncurry.obj (QY ⋙ T.tensor ⋙ (Functor.whiskeringLeft _ _ (U A)).obj stdSimplex.{u})

/-- The fiber of `tensorFrame T QY` at `c : C` is naturally isomorphic to
`stdSimplex ⋙ T.tensor.obj (QY.obj c)`. -/
private def tensorFrameFiberIso {C : Type u} [SmallCategory C]
    {A : Type v} [EnrichedCategory V A]
    (T : SimplicialTensorCotensor (C := U A)) (QY : C ⥤ U A) (c : C) :
    Prod.sectR c SimplexCategory ⋙ tensorFrame T QY ≅
      stdSimplex.{u} ⋙ T.tensor.obj (QY.obj c) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {m n} f ↦ by
    change ((T.tensor.map (QY.map (𝟙 c))).app (stdSimplex.obj m) ≫
        (T.tensor.obj (QY.obj c)).map (stdSimplex.map f)) ≫ 𝟙 _ =
      𝟙 _ ≫ (T.tensor.obj (QY.obj c)).map (stdSimplex.map f)
    rw [QY.map_id, T.tensor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id])

/-- When every `QY(c)` is cofibrant, each fiber of `tensorFrame T QY` is Reedy cofibrant. -/
private theorem tensorFrame_reedyCofibrant {C : Type u} [SmallCategory C]
    {A : Type v} [EnrichedCategory V A] [ModelCategory (U A)] [HasColimits.{u} (U A)]
    (T : SimplicialTensorCotensor (C := U A)) (hT : T.IsModelCompatible)
    (QY : C ⥤ U A) (hQ : ∀ c, IsCofibrant (QY.obj c)) (c : C) (n : ℕ) :
    letI := hasColimitsOfSizeShrink.{0, 0, u, u} (U A)
    cofibrations (U A) (relativeLatchingMap
      (initial.to (Prod.sectR c SimplexCategory ⋙ tensorFrame T QY)) simplexReedyCategory ⦋n⦌) := by
  let : HasColimitsOfSize.{0, 0} (U A) := hasColimitsOfSizeShrink.{0, 0, u, u} (U A)
  let : IsCofibrant (QY.obj c) := hQ c
  rw [Dugger.relativeLatching_iff (cofibrations (U A))
    (initial.to (Prod.sectR c SimplexCategory ⋙ tensorFrame T QY))
    (fun k ↦ IsInitial.isInitialObj ((evaluation _ (U A)).obj k) _ initialIsInitial) n]
  refine (Dugger.boundaryTest_iff_latching (T.tensor.obj (QY.obj c))
    (tensorFrameFiberIso T QY c) (cofibrations (U A))).1 ?_ n
  rintro _ _ i ⟨m⟩
  exact (cofibration_iff _).1 (T.cofibration_tensorParameter hT.1 (QY.obj c) (boundary.{u} m).ι)

/-- Natural augmentation `tensorFrame T QY ⟶ Prod.fst ⋙ QY` via `T.simplexProjection` and
`T.tensorPointIso`. -/
private def tensorFrameAugmentation {C : Type u} [SmallCategory C]
    {A : Type v} [EnrichedCategory V A]
    (T : SimplicialTensorCotensor (C := U A)) (QY : C ⥤ U A) :
    tensorFrame T QY ⟶ CategoryTheory.Prod.fst C SimplexCategory ⋙ QY where
  app p := T.simplexProjection (QY.obj p.1) p.2.len ≫ (T.tensorPointIso (QY.obj p.1)).hom
  naturality {p q} f := by
    change ((T.tensor.map (QY.map f.1)).app (stdSimplex.obj p.2) ≫
        (T.tensor.obj (QY.obj q.1)).map (stdSimplex.map f.2)) ≫
      T.simplexProjection (QY.obj q.1) q.2.len ≫ (T.tensorPointIso (QY.obj q.1)).hom =
      (T.simplexProjection (QY.obj p.1) p.2.len ≫ (T.tensorPointIso (QY.obj p.1)).hom) ≫
        QY.map f.1
    have hpt : (T.tensorPointIso (QY.obj p.1)).hom ≫ QY.map f.1 =
        (T.tensor.map (QY.map f.1)).app Δ[0] ≫ (T.tensorPointIso (QY.obj q.1)).hom := by
      apply (cancel_mono (T.tensorPointIso (QY.obj q.1)).inv).1
      rw [Category.assoc, ← T.tensorPointIso_inv_naturality, Iso.hom_inv_id_assoc,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hterm : stdSimplex.map f.2 ≫ stdSimplex.isTerminalObj₀.from (Δ[q.2.len] : SSet.{u}) =
        stdSimplex.isTerminalObj₀.from (Δ[p.2.len] : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    dsimp only [SimplicialTensorCotensor.simplexProjection]
    rw [Category.assoc, Category.assoc, hpt,
      ← Category.assoc ((T.tensor.obj (QY.obj p.1)).map _)]
    have hnat : (T.tensor.obj (QY.obj p.1)).map (stdSimplex.isTerminalObj₀.from (Δ[p.2.len] : SSet.{u})) ≫
        (T.tensor.map (QY.map f.1)).app Δ[0] =
      (T.tensor.map (QY.map f.1)).app (stdSimplex.obj p.2) ≫
        (T.tensor.obj (QY.obj q.1)).map (stdSimplex.isTerminalObj₀.from (Δ[p.2.len] : SSet.{u})) :=
      (T.tensor.map (QY.map f.1)).naturality (stdSimplex.isTerminalObj₀.from (Δ[p.2.len] : SSet.{u}))
    rw [hnat, Category.assoc]
    congr 1
    rw [← Category.assoc, ← (T.tensor.obj (QY.obj q.1)).map_comp, hterm]

/-- Every component of `tensorFrameAugmentation` is a weak equivalence when `QY` is pointwise
cofibrant. -/
private theorem tensorFrameAugmentation_weakEquivalence {C : Type u} [SmallCategory C]
    {A : Type v} [EnrichedCategory V A] [ModelCategory (U A)]
    (T : SimplicialTensorCotensor (C := U A)) (hT : T.IsModelCompatible)
    (QY : C ⥤ U A) (hQ : ∀ c, IsCofibrant (QY.obj c)) (p : C × SimplexCategory) :
    WeakEquivalence ((tensorFrameAugmentation T QY).app p) := by
  let : IsCofibrant (QY.obj p.1) := hQ p.1
  let : WeakEquivalence (T.simplexProjection (QY.obj p.1) p.2.len) :=
    T.weakEquivalence_simplexProjection hT (QY.obj p.1) p.2.len
  exact inferInstanceAs (WeakEquivalence
    (T.simplexProjection (QY.obj p.1) p.2.len ≫ (T.tensorPointIso (QY.obj p.1)).hom))

/-- Elementwise associativity of `eComp` in `V = SSet.{u}`. -/
private theorem eComp_app_assoc {C : Type v} [EnrichedCategory V C]
    (a b c d : U C) (n : SimplexCategoryᵒᵖ)
    (f : (a ⟶[V] b).obj n) (g : (b ⟶[V] c).obj n) (h : (c ⟶[V] d).obj n) :
    (eComp V a b d).app n (f, (eComp V b c d).app n (g, h)) =
      (eComp V a c d).app n ((eComp V a b c).app n (f, g), h) :=
  congrArg (fun k : ((a ⟶[V] b) ⊗ (b ⟶[V] c)) ⊗ (c ⟶[V] d) ⟶ (a ⟶[V] d) ↦
    k.app n ((f, g), h)) (e_assoc' V a b c d)

/-- Elementwise left identity of `eComp` in `V = SSet.{u}`. -/
private theorem eId_app_comp {C : Type v} [EnrichedCategory V C]
    (a b : U C) (n : SimplexCategoryᵒᵖ) (f : (a ⟶[V] b).obj n) :
    (eComp V a a b).app n ((eId V a).app n PUnit.unit, f) = f :=
  congrArg (fun k : (a ⟶[V] b) ⟶ (a ⟶[V] b) ↦ k.app n f) (e_id_comp V a b)

/-- Elementwise right identity of `eComp` in `V = SSet.{u}`. -/
private theorem eComp_app_id {C : Type v} [EnrichedCategory V C]
    (a b : U C) (n : SimplexCategoryᵒᵖ) (f : (a ⟶[V] b).obj n) :
    (eComp V a b b).app n (f, (eId V b).app n PUnit.unit) = f :=
  congrArg (fun k : (a ⟶[V] b) ⟶ (a ⟶[V] b) ↦ k.app n f) (e_comp_id V a b)

/-- Associativity of enriched composition with precomposition (`eHomWhiskerRight`). -/
private theorem eComp_eHomWhiskerRight {C : Type v} [EnrichedCategory V C]
    {a b c d : U C} (f : a ⟶ b) :
    eComp V b c d ≫ eHomWhiskerRight V f d =
      (eHomWhiskerRight V f c ▷ (c ⟶[V] d)) ≫ eComp V a c d := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨g, h⟩
  exact eComp_app_assoc a b c d n ((eHomEquiv V f).app n PUnit.unit) g h

/-- Associativity of enriched composition with middle `eHomWhiskerLeft` / `eHomWhiskerRight`. -/
private theorem eHomWhiskerLeft_whiskerRight_eComp {C : Type v} [EnrichedCategory V C]
    {a b c d : U C} (f : b ⟶ c) :
    (eHomWhiskerLeft V a f ▷ (c ⟶[V] d)) ≫ eComp V a c d =
      ((a ⟶[V] b) ◁ eHomWhiskerRight V f d) ≫ eComp V a b d := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨g, h⟩
  exact (eComp_app_assoc a b c d n g ((eHomEquiv V f).app n PUnit.unit) h).symm

/-- Explicit `ForgetEnrichment`-clean formula for `enrichedAdjunctionHom`. -/
private theorem enrichedAdjunctionHom_eq {C : Type v} {D : Type w}
    [EnrichedCategory V C] [EnrichedCategory V D]
    {L : U C ⥤ U D} {R : EnrichedFunctor V D C} (adj : L ⊣ R.forget) (c : C) (d : D) :
    enrichedAdjunctionHom adj (ForgetEnrichment.of V c) (ForgetEnrichment.of V d) =
      R.map (ForgetEnrichment.to V (L.obj (ForgetEnrichment.of V c))) d ≫
        eHomWhiskerRight V (adj.unit.app (ForgetEnrichment.of V c)) (ForgetEnrichment.of V (R.obj d)) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Object function `Z ↦ (c ↦ (QY(c) ⟶[V] Z))` for `tensorSingularEnr`. -/
private def tensorSingularObj {C : Type u} [SmallCategory C]
    {A : Type v} [EnrichedCategory V A] (QY : C ⥤ U A) (Z : A) : Cᵒᵖ ⥤ SSet.{u} :=
  QY.op ⋙ (eHomFunctor V (U A)).flip.obj (ForgetEnrichment.of V Z)

set_option backward.isDefEq.respectTransparency false in
/-- Enriched hom map `(Z₁ ⟶[V] Z₂) ⟶ (tensorSingularObj QY Z₁ ⟶[V] tensorSingularObj QY Z₂)`. -/
private def tensorSingularMap {C : Type u} [SmallCategory C]
    {A : Type v} [EnrichedCategory V A] (QY : C ⥤ U A) (Z₁ Z₂ : A) :
    letI := Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
    (Z₁ ⟶[V] Z₂) ⟶ (tensorSingularObj QY Z₁ ⟶[V] tensorSingularObj QY Z₂) :=
  letI : EnrichedOrdinaryCategory V (Cᵒᵖ ⥤ SSet.{u}) :=
    Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
  letI : EnrichedOrdinaryCategory V SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
  end_.lift (F := Enriched.FunctorCategory.diagram V (tensorSingularObj QY Z₁)
      (tensorSingularObj QY Z₂))
    (fun c ↦ curry (eComp V (QY.obj c.unop) (ForgetEnrichment.of V Z₁)
      (ForgetEnrichment.of V Z₂)))
    (fun c₁ c₂ f ↦ by
      change curry (eComp V (QY.obj c₁.unop) (ForgetEnrichment.of V Z₁)
          (ForgetEnrichment.of V Z₂)) ≫
        eHomWhiskerLeft V ((tensorSingularObj QY Z₁).obj c₁) ((tensorSingularObj QY Z₂).map f) =
        curry (eComp V (QY.obj c₂.unop) (ForgetEnrichment.of V Z₁)
          (ForgetEnrichment.of V Z₂)) ≫
        eHomWhiskerRight V ((tensorSingularObj QY Z₁).map f) ((tensorSingularObj QY Z₂).obj c₂)
      rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
        MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, uncurry_pre_app, uncurry_curry]
      exact eComp_eHomWhiskerRight (QY.map f.unop))

set_option backward.isDefEq.respectTransparency false in
/-- Projection of `tensorSingularMap QY Z₁ Z₂` at `c : Cᵒᵖ` in the end. -/
private theorem tensorSingularMap_π {C : Type u} [SmallCategory C]
    {A : Type v} [EnrichedCategory V A] (QY : C ⥤ U A) (Z₁ Z₂ : A) (c : Cᵒᵖ) :
    letI := Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
    tensorSingularMap QY Z₁ Z₂ ≫
      end_.π (Enriched.FunctorCategory.diagram V (tensorSingularObj QY Z₁)
        (tensorSingularObj QY Z₂)) c =
      curry (eComp V (QY.obj c.unop) (ForgetEnrichment.of V Z₁) (ForgetEnrichment.of V Z₂)) :=
  letI : EnrichedOrdinaryCategory V (Cᵒᵖ ⥤ SSet.{u}) :=
    Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
  letI : EnrichedOrdinaryCategory V SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
  end_.lift_π _ _ c

set_option backward.isDefEq.respectTransparency false in
/-- The simplicially enriched right adjoint `Z ↦ (c ↦ (QY(c) ⟶[V] Z))` into `Cᵒᵖ ⥤ SSet.{u}`
with `Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ`. -/
private def tensorSingularEnr {C : Type u} [SmallCategory C]
    {A : Type v} [EnrichedCategory V A] (QY : C ⥤ U A) :
    letI := Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
    EnrichedFunctor V A (Cᵒᵖ ⥤ SSet.{u}) :=
  letI : EnrichedOrdinaryCategory V (Cᵒᵖ ⥤ SSet.{u}) :=
    Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
  letI : EnrichedOrdinaryCategory V SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
  { obj := tensorSingularObj QY
    map := tensorSingularMap QY
    map_id Z := by
      apply end_.hom_ext; intro c
      change (eId V Z ≫ tensorSingularMap QY Z Z) ≫ end_.π _ c =
        Enriched.FunctorCategory.enrichedId V (tensorSingularObj QY Z) ≫ end_.π _ c
      rw [Enriched.FunctorCategory.enrichedId_π, Category.assoc, tensorSingularMap_π QY Z Z c]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, ⟨⟩⟩
      exact eComp_app_id (QY.obj c.unop) (ForgetEnrichment.of V Z) n x
    map_comp Z₁ Z₂ Z₃ := by
      apply end_.hom_ext; intro c
      change (eComp V Z₁ Z₂ Z₃ ≫ tensorSingularMap QY Z₁ Z₃) ≫ end_.π _ c =
        ((tensorSingularMap QY Z₁ Z₂ ⊗ₘ tensorSingularMap QY Z₂ Z₃) ≫
          Enriched.FunctorCategory.enrichedComp V (tensorSingularObj QY Z₁)
            (tensorSingularObj QY Z₂) (tensorSingularObj QY Z₃)) ≫
          end_.π _ c
      rw [Category.assoc, Category.assoc, Enriched.FunctorCategory.enrichedComp_π]
      have hPair : (tensorSingularMap QY Z₁ Z₂ ⊗ₘ tensorSingularMap QY Z₂ Z₃) ≫
          (end_.π (Enriched.FunctorCategory.diagram V (tensorSingularObj QY Z₁)
              (tensorSingularObj QY Z₂)) c ⊗ₘ
            end_.π (Enriched.FunctorCategory.diagram V (tensorSingularObj QY Z₂)
              (tensorSingularObj QY Z₃)) c) =
          (tensorSingularMap QY Z₁ Z₂ ≫ end_.π (Enriched.FunctorCategory.diagram V
              (tensorSingularObj QY Z₁) (tensorSingularObj QY Z₂)) c) ⊗ₘ
          (tensorSingularMap QY Z₂ Z₃ ≫ end_.π (Enriched.FunctorCategory.diagram V
              (tensorSingularObj QY Z₂) (tensorSingularObj QY Z₃)) c) :=
        tensorHom_comp_tensorHom _ _ _ _
      rw [tensorSingularMap_π QY Z₁ Z₃ c, ← Category.assoc, hPair,
        tensorSingularMap_π QY Z₁ Z₂ c, tensorSingularMap_π QY Z₂ Z₃ c]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      change ((QY.obj c.unop ⟶[V] ForgetEnrichment.of V Z₁) ◁ eComp V Z₁ Z₂ Z₃) ≫
          eComp V (QY.obj c.unop) (ForgetEnrichment.of V Z₁) (ForgetEnrichment.of V Z₃) =
        uncurry ((curry (eComp V (QY.obj c.unop) (ForgetEnrichment.of V Z₁)
              (ForgetEnrichment.of V Z₂)) ⊗ₘ
            curry (eComp V (QY.obj c.unop) (ForgetEnrichment.of V Z₂)
              (ForgetEnrichment.of V Z₃))) ≫
          MonoidalClosed.comp _ _ _)
      rw [Dugger.uncurry_comp_tensor, uncurry_curry, tensorHom_def, Category.assoc, ← uncurry_eq,
        uncurry_curry, e_assoc]
      rfl }

set_option backward.isDefEq.respectTransparency false in
/-- Projection of `(tensorSingularEnr QY).map Z₁ Z₂` at `c : Cᵒᵖ` in the end. -/
private theorem tensorSingularEnr_map_π {C : Type u} [SmallCategory C]
    {A : Type v} [EnrichedCategory V A] (QY : C ⥤ U A) (Z₁ Z₂ : A) (c : Cᵒᵖ) :
    letI := Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
    (tensorSingularEnr QY).map Z₁ Z₂ ≫
      end_.π (Enriched.FunctorCategory.diagram V ((tensorSingularEnr QY).obj Z₁)
        ((tensorSingularEnr QY).obj Z₂)) c =
      curry (eComp V (QY.obj c.unop) (ForgetEnrichment.of V Z₁) (ForgetEnrichment.of V Z₂)) :=
  tensorSingularMap_π QY Z₁ Z₂ c

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of `(tensorSingularEnr QY).forget.map f` at `c : Cᵒᵖ` is `eHomWhiskerLeft V (QY c) f`. -/
private theorem tensorSingularEnr_forget_map_app {C : Type u} [SmallCategory C]
    {A : Type v} [EnrichedCategory V A] (QY : C ⥤ U A)
    {Z₁ Z₂ : U A} (f : Z₁ ⟶ Z₂) (c : Cᵒᵖ) :
    letI := Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
    ((forgetEnrichmentEquiv.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})).functor.map
      ((tensorSingularEnr QY).forget.map f)).app c =
      eHomWhiskerLeft V (QY.obj c.unop) f := by
  let : EnrichedOrdinaryCategory V (Cᵒᵖ ⥤ SSet.{u}) :=
    Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
  let : EnrichedOrdinaryCategory V SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
  let A₁ : A := ForgetEnrichment.to V Z₁
  let A₂ : A := ForgetEnrichment.to V Z₂
  let η : ((tensorSingularEnr QY).obj A₁) ⟶ ((tensorSingularEnr QY).obj A₂) :=
    (forgetEnrichmentEquiv.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})).functor.map
      ((tensorSingularEnr QY).forget.map f)
  have hπ : Enriched.FunctorCategory.homEquiv V η ≫
      Enriched.FunctorCategory.enrichedHomπ V ((tensorSingularEnr QY).obj A₁)
        ((tensorSingularEnr QY).obj A₂) c =
      curry (((QY.obj c.unop ⟶[V] Z₁) ◁ eHomEquiv V f) ≫
        eComp V (QY.obj c.unop) Z₁ Z₂) := by
    have h1 : Enriched.FunctorCategory.homEquiv V η =
        eHomEquiv V f ≫ (tensorSingularEnr QY).map A₁ A₂ :=
      (eHomEquiv V).apply_symm_apply _
    change Enriched.FunctorCategory.homEquiv V η ≫
        end_.π (Enriched.FunctorCategory.diagram V ((tensorSingularEnr QY).obj A₁)
          ((tensorSingularEnr QY).obj A₂)) c = _
    rw [h1, Category.assoc, tensorSingularEnr_map_π QY A₁ A₂ c]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
    rfl
  rw [Enriched.FunctorCategory.homEquiv_apply_π V η c] at hπ
  have h3 := congrArg uncurry hπ
  rw [uncurry_curry] at h3
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  exact congrArg (fun m : (QY.obj c.unop ⟶[V] Z₁) ⊗ 𝟙_ V ⟶ (QY.obj c.unop ⟶[V] Z₂) ↦
    m.app d (x, PUnit.unit)) h3

set_option backward.isDefEq.respectTransparency false in
/-- Natural isomorphism between `Dugger.singular (tensorFrame T QY)` and the underlying ordinary
functor of `tensorSingularEnr QY`. -/
private def singularTensorFrameIso {C : Type u} [SmallCategory C]
    {A : Type v} [EnrichedCategory V A]
    (T : SimplicialTensorCotensor (C := U A)) (QY : C ⥤ U A) :
    letI := Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
    Dugger.singular (tensorFrame T QY) ≅
      (tensorSingularEnr QY).forget ⋙ (forgetEnrichmentEquiv.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})).functor :=
  letI : EnrichedOrdinaryCategory V (Cᵒᵖ ⥤ SSet.{u}) :=
    Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
  letI : EnrichedOrdinaryCategory V SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
  NatIso.ofComponents
    (fun Z ↦ NatIso.ofComponents
      (fun c ↦ NatIso.ofComponents
        (fun n ↦ Equiv.toIso
          (Equiv.ulift.trans (((T.tensorHom.adj (QY.obj c.unop)).homEquiv
            (stdSimplex.obj n.unop) Z).trans SSet.yonedaEquiv)))
        (fun {n₁ n₂} α ↦ by
          apply ConcreteCategory.hom_ext; intro u
          let m : (c.unop, n₂.unop) ⟶ (c.unop, n₁.unop) := (𝟙 c.unop, α.unop)
          let v : (T.tensor.obj (QY.obj c.unop)).obj (stdSimplex.obj n₁.unop) ⟶ Z := u.down
          change SSet.yonedaEquiv (T.tensorHom.homEquiv ((tensorFrame T QY).map m ≫ v)) =
            (QY.obj c.unop ⟶[V] Z).map α (SSet.yonedaEquiv (T.tensorHom.homEquiv v))
          have hmap : (tensorFrame T QY).map m =
              (T.tensor.obj (QY.obj c.unop)).map (stdSimplex.map α.unop) := by
            change (T.tensor.map (QY.map (𝟙 c.unop))).app _ ≫ _ = _
            rw [QY.map_id, T.tensor.map_id, NatTrans.id_app, Category.id_comp]
            rfl
          rw [hmap, T.tensorHom.homEquiv_naturality_two]
          exact (SSet.yonedaEquiv_naturality α.unop (T.tensorHom.homEquiv v)).symm))
      (fun {c₁ c₂} g ↦ by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro u
        let m : (c₂.unop, n.unop) ⟶ (c₁.unop, n.unop) := (g.unop, 𝟙 n.unop)
        let v : (T.tensor.obj (QY.obj c₁.unop)).obj (stdSimplex.obj n.unop) ⟶ Z := u.down
        change SSet.yonedaEquiv (T.tensorHom.homEquiv ((tensorFrame T QY).map m ≫ v)) =
          (eHomWhiskerRight V (QY.map g.unop) Z).app n (SSet.yonedaEquiv (T.tensorHom.homEquiv v))
        have hmap : (tensorFrame T QY).map m =
            (T.tensor.map (QY.map g.unop)).app (stdSimplex.obj n.unop) := by
          change (T.tensor.map (QY.map g.unop)).app (stdSimplex.obj n.unop) ≫
              (T.tensor.obj (QY.obj c₁.unop)).map (stdSimplex.map (𝟙 n.unop)) = _
          rw [CategoryTheory.Functor.map_id stdSimplex n.unop, (T.tensor.obj _).map_id,
            Category.comp_id]
        rw [hmap, T.tensorHom.homEquiv_naturality_one, SSet.yonedaEquiv_comp]
        rfl))
    (fun {Z₁ Z₂} f ↦ by
      apply NatTrans.ext; funext c; apply NatTrans.ext; funext n
      apply ConcreteCategory.hom_ext; intro u
      let v : (T.tensor.obj (QY.obj c.unop)).obj (stdSimplex.obj n.unop) ⟶ Z₁ := u.down
      change SSet.yonedaEquiv (T.tensorHom.homEquiv (v ≫ f)) =
        (((forgetEnrichmentEquiv.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})).functor.map
          ((tensorSingularEnr QY).forget.map f)).app c).app n
          (SSet.yonedaEquiv (T.tensorHom.homEquiv v))
      rw [tensorSingularEnr_forget_map_app QY f c, T.tensorHom.homEquiv_naturality_three,
        SSet.yonedaEquiv_comp]
      rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Every adjunction `L ⊣ R.forget` whose enriched right adjoint `R` has `IsIso (enrichedAdjunctionHom adj X Y)`
lifts to an enriched left adjoint `L_enr` with `L_enr.forget = L` and an `ObjectPresentation.Adjunction`. -/
private def enrichedLeftAdjointOfIsIso {C : Type v} {D : Type w}
    [EnrichedCategory V C] [EnrichedCategory V D]
    {L : U C ⥤ U D} {R : EnrichedFunctor V D C} (adj : L ⊣ R.forget)
    (hIso : ∀ (X : U C) (Y : U D), IsIso (enrichedAdjunctionHom adj X Y)) :
    Σ (L_enr : EnrichedFunctor V C D),
      PProd (L_enr.forget = L) (SplitUniverseQuillen.ObjectPresentation.Adjunction L_enr R) := by
  haveI (X : U C) (Y : U D) : IsIso (enrichedAdjunctionHom adj X Y) := hIso X Y
  let L_obj (c : C) : D := ForgetEnrichment.to V (L.obj (ForgetEnrichment.of V c))
  let φ (c : C) (d : D) : (L_obj c ⟶[V] d) ⟶ (c ⟶[V] R.obj d) :=
    R.map (L_obj c) d ≫
      eHomWhiskerRight V (adj.unit.app (ForgetEnrichment.of V c)) (ForgetEnrichment.of V (R.obj d))
  haveI hφIso (c : C) (d : D) : IsIso (φ c d) := hIso (ForgetEnrichment.of V c) (ForgetEnrichment.of V d)
  let L_map (c₁ c₂ : C) : (c₁ ⟶[V] c₂) ⟶ (L_obj c₁ ⟶[V] L_obj c₂) :=
    eHomWhiskerLeft V (ForgetEnrichment.of V c₁) (adj.unit.app (ForgetEnrichment.of V c₂)) ≫
      inv (φ c₁ (L_obj c₂))
  have hL_map_spec (c₁ c₂ : C) :
      L_map c₁ c₂ ≫ φ c₁ (L_obj c₂) =
        eHomWhiskerLeft V (ForgetEnrichment.of V c₁) (adj.unit.app (ForgetEnrichment.of V c₂)) := by
    simp only [L_map, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hφ_comp (c : C) (a b : D) :
      eComp V (L_obj c) a b ≫ φ c b = (φ c a ⊗ₘ R.map a b) ≫ eComp V c (R.obj a) (R.obj b) := by
    dsimp only [φ]
    rw [← Category.assoc, R.map_comp, Category.assoc]
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
    exact eComp_app_assoc (ForgetEnrichment.of V c) (ForgetEnrichment.of V (R.obj (L_obj c)))
      (ForgetEnrichment.of V (R.obj a)) (ForgetEnrichment.of V (R.obj b)) n
      ((eHomEquiv V (adj.unit.app (ForgetEnrichment.of V c))).app n PUnit.unit)
      ((R.map (L_obj c) a).app n x) ((R.map a b).app n y)
  let L_enr : EnrichedFunctor V C D :=
    { obj := L_obj
      map := L_map
      map_id c := by
        apply (cancel_mono (φ c (L_obj c))).1
        rw [Category.assoc, hL_map_spec]
        dsimp only [φ]
        rw [R.map_id_assoc]
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro _
        change (eComp V (ForgetEnrichment.of V c) (ForgetEnrichment.of V c)
              (ForgetEnrichment.of V (R.obj (L_obj c)))).app n
            ((eId V (ForgetEnrichment.of V c)).app n PUnit.unit,
              (eHomEquiv V (adj.unit.app (ForgetEnrichment.of V c))).app n PUnit.unit) =
          (eComp V (ForgetEnrichment.of V c) (ForgetEnrichment.of V (R.obj (L_obj c)))
              (ForgetEnrichment.of V (R.obj (L_obj c)))).app n
            ((eHomEquiv V (adj.unit.app (ForgetEnrichment.of V c))).app n PUnit.unit,
              (eId V (ForgetEnrichment.of V (R.obj (L_obj c)))).app n PUnit.unit)
        rw [eId_app_comp, eComp_app_id]
      map_comp c₁ c₂ c₃ := by
        apply (cancel_mono (φ c₁ (L_obj c₃))).1
        rw [Category.assoc, hL_map_spec, Category.assoc, hφ_comp c₁ (L_obj c₂) (L_obj c₃)]
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
        have h1 := congrArg (fun k : (c₁ ⟶[V] c₂) ⟶ (c₁ ⟶[V] R.obj (L_obj c₂)) ↦ k.app n x)
          (hL_map_spec c₁ c₂)
        have h2 := congrArg (fun k : (c₂ ⟶[V] c₃) ⟶ (c₂ ⟶[V] R.obj (L_obj c₃)) ↦ k.app n y)
          (hL_map_spec c₂ c₃)
        change (eComp V (ForgetEnrichment.of V c₁) (ForgetEnrichment.of V c₃)
              (ForgetEnrichment.of V (R.obj (L_obj c₃)))).app n
            ((eComp V (ForgetEnrichment.of V c₁) (ForgetEnrichment.of V c₂)
              (ForgetEnrichment.of V c₃)).app n (x, y),
              (eHomEquiv V (adj.unit.app (ForgetEnrichment.of V c₃))).app n PUnit.unit) =
          (eComp V (ForgetEnrichment.of V c₁) (ForgetEnrichment.of V (R.obj (L_obj c₂)))
              (ForgetEnrichment.of V (R.obj (L_obj c₃)))).app n
            ((φ c₁ (L_obj c₂)).app n ((L_map c₁ c₂).app n x),
              (R.map (L_obj c₂) (L_obj c₃)).app n ((L_map c₂ c₃).app n y))
        change (φ c₁ (L_obj c₂)).app n ((L_map c₁ c₂).app n x) =
          (eComp V (ForgetEnrichment.of V c₁) (ForgetEnrichment.of V c₂)
            (ForgetEnrichment.of V (R.obj (L_obj c₂)))).app n
            (x, (eHomEquiv V (adj.unit.app (ForgetEnrichment.of V c₂))).app n PUnit.unit) at h1
        rw [h1, ← eComp_app_assoc, ← eComp_app_assoc]
        exact congrArg (fun z ↦ (eComp V (ForgetEnrichment.of V c₁) (ForgetEnrichment.of V c₂)
          (ForgetEnrichment.of V (R.obj (L_obj c₃)))).app n (x, z)) h2.symm }
  have hForget : L_enr.forget = L := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {X Y} f ↦ ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    let c₁ := ForgetEnrichment.to V X
    let c₂ := ForgetEnrichment.to V Y
    apply (eHomEquiv V).injective
    apply (cancel_mono (φ c₁ (L_obj c₂))).1
    change (eHomEquiv V f ≫ L_map c₁ c₂) ≫ φ c₁ (L_obj c₂) = eHomEquiv V (L.map f) ≫ φ c₁ (L_obj c₂)
    rw [Category.assoc, hL_map_spec c₁ c₂]
    dsimp only [φ]
    rw [← Category.assoc]
    have hRmap : eHomEquiv V (L.map f) ≫ R.map (L_obj c₁) (L_obj c₂) =
        eHomEquiv V (R.forget.map (L.map f)) := rfl
    rw [hRmap]
    have hL1 : eHomEquiv V f ≫ eHomWhiskerLeft V X (adj.unit.app Y) =
        eHomEquiv V (f ≫ adj.unit.app Y) := by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro _
      rw [eHomEquiv_comp]; rfl
    have hR1 : eHomEquiv V (R.forget.map (L.map f)) ≫
        eHomWhiskerRight V (adj.unit.app X) (R.forget.obj (L.obj Y)) =
        eHomEquiv V (adj.unit.app X ≫ R.forget.map (L.map f)) := by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro _
      rw [eHomEquiv_comp]; rfl
    exact (hL1.trans (congrArg (eHomEquiv V) (adj.unit.naturality f))).trans hR1.symm
  -- Naturality of `H c d := (asIso (φ c d)).symm` in source and target:
  let H (c : C) (d : D) : (c ⟶[V] R.obj d) ≅ (L_obj c ⟶[V] d) := (asIso (φ c d)).symm
  have hHcancel (c : C) (d : D) : (H c d).hom ≫ φ c d = 𝟙 (c ⟶[V] R.obj d) := IsIso.inv_hom_id _
  have hNaturalSource (a b : C) (d : D) :
      (L_map a b ⊗ₘ (H b d).hom) ≫ eComp V (L_obj a) (L_obj b) d =
        eComp V a b (R.obj d) ≫ (H a d).hom := by
    apply (cancel_mono (φ a d)).1
    rw [Category.assoc, Category.assoc, hHcancel a d, Category.comp_id, hφ_comp a (L_obj b) d]
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
    have h1 := congrArg (fun k : (a ⟶[V] b) ⟶ (a ⟶[V] R.obj (L_obj b)) ↦ k.app n x)
      (hL_map_spec a b)
    have hStep := congrArg (fun k : (b ⟶[V] R.obj d) ⟶ (b ⟶[V] R.obj d) ↦ k.app n y) (hHcancel b d)
    change (eComp V (ForgetEnrichment.of V a) (ForgetEnrichment.of V (R.obj (L_obj b)))
          (ForgetEnrichment.of V (R.obj d))).app n
        ((φ a (L_obj b)).app n ((L_map a b).app n x),
          (R.map (L_obj b) d).app n ((H b d).hom.app n y)) =
      (eComp V (ForgetEnrichment.of V a) (ForgetEnrichment.of V b)
          (ForgetEnrichment.of V (R.obj d))).app n (x, y)
    change (φ a (L_obj b)).app n ((L_map a b).app n x) =
      (eComp V (ForgetEnrichment.of V a) (ForgetEnrichment.of V b)
        (ForgetEnrichment.of V (R.obj (L_obj b)))).app n
        (x, (eHomEquiv V (adj.unit.app (ForgetEnrichment.of V b))).app n PUnit.unit) at h1
    rw [h1, ← eComp_app_assoc]
    exact congrArg (fun z ↦ (eComp V (ForgetEnrichment.of V a) (ForgetEnrichment.of V b)
      (ForgetEnrichment.of V (R.obj d))).app n (x, z)) hStep
  have hNaturalTarget (c : C) (a b : D) :
      ((H c a).hom ▷ (a ⟶[V] b)) ≫ eComp V (L_obj c) a b =
        ((c ⟶[V] R.obj a) ◁ R.map a b) ≫ eComp V c (R.obj a) (R.obj b) ≫ (H c b).hom := by
    apply (cancel_mono (φ c b)).1
    rw [Category.assoc, Category.assoc, Category.assoc, hHcancel c b, Category.comp_id,
      hφ_comp c a b, ← Category.assoc, tensorHom_def, ← Category.assoc, ← comp_whiskerRight,
      hHcancel c a, MonoidalCategory.id_whiskerRight, Category.id_comp]
  let ε (d : D) : 𝟙_ V ⟶ (L_obj (R.obj d) ⟶[V] d) := eId V (R.obj d) ≫ (H (R.obj d) d).hom
  have hMateEq (c : C) (d : D) :
      SplitUniverseQuillen.ObjectPresentation.mate L_enr R c d (ε d) = (H c d).hom := by
    dsimp only [SplitUniverseQuillen.ObjectPresentation.mate, eHomWhiskerLeft]
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro f
    have h := congrArg (fun k : ((c ⟶[V] R.obj d) ⊗ (R.obj d ⟶[V] R.obj d)) ⟶ (L_obj c ⟶[V] d) ↦
      k.app n (f, (eId V (R.obj d)).app n PUnit.unit)) (hNaturalSource c (R.obj d) d)
    have hId := congrArg (fun k : (c ⟶[V] R.obj d) ⟶ _ ↦ k.app n f) (e_comp_id V c (R.obj d))
    change (eComp V c (R.obj d) (R.obj d)).app n (f, (eId V (R.obj d)).app n PUnit.unit) = f at hId
    change _ = (H c d).hom.app n ((eComp V c (R.obj d) (R.obj d)).app n
      (f, (eId V (R.obj d)).app n PUnit.unit)) at h
    rw [hId] at h
    exact h
  let counitG : GradedNatTrans (𝟙_ (Center V)) (R.comp V L_enr) (EnrichedFunctor.id V D) :=
    { app := ε
      naturality a b := by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟨⟩, f⟩
        have h := congrArg (fun k : ((R.obj a ⟶[V] R.obj a) ⊗ (a ⟶[V] b)) ⟶
            (L_obj (R.obj a) ⟶[V] b) ↦ k.app n ((eId V (R.obj a)).app n PUnit.unit, f))
          (hNaturalTarget (R.obj a) a b)
        have hId := congrArg (fun k : (R.obj a ⟶[V] R.obj b) ⟶ _ ↦ k.app n ((R.map a b).app n f))
          (e_id_comp V (R.obj a) (R.obj b))
        change (eComp V (R.obj a) (R.obj a) (R.obj b)).app n
          ((eId V (R.obj a)).app n PUnit.unit, (R.map a b).app n f) = _ at hId
        change _ = (H (R.obj a) b).hom.app n ((eComp V (R.obj a) (R.obj a) (R.obj b)).app n
          ((eId V (R.obj a)).app n PUnit.unit, (R.map a b).app n f)) at h
        rw [hId] at h
        have hm := congrArg (fun k : (R.obj a ⟶[V] R.obj b) ⟶ _ ↦ k.app n ((R.map a b).app n f))
          (hMateEq (R.obj a) b)
        dsimp only [SplitUniverseQuillen.ObjectPresentation.mate, eHomWhiskerLeft] at hm
        exact hm.trans h.symm }
  have hMateIso (c : C) (d : D) :
      IsIso (SplitUniverseQuillen.ObjectPresentation.mate L_enr R c d (counitG.app d)) := by
    rw [hMateEq c d]
    infer_instance
  exact ⟨L_enr, ⟨hForget, ⟨counitG, hMateIso⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of `transportTensorCotensorToForgetEnrichment`'s `tensorHom` adjunction on
`Cᵒᵖ ⥤ SSet.{u}` at a projection `end_.π _ c`. -/
private theorem transportProjective_tensorHom_eπ {C : Type u} [SmallCategory C] :
    letI := Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
    letI : EnrichedOrdinaryCategory V SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
    ∀ {P G : U (Cᵒᵖ ⥤ SSet.{u})} {K : SSet.{u}}
      (β : ((transportTensorCotensorToForgetEnrichment.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})
        (Dugger.projectivePresheafTensorCotensor Cᵒᵖ)).tensor.obj P).obj K ⟶ G) (c : Cᵒᵖ),
    (((transportTensorCotensorToForgetEnrichment.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})
        (Dugger.projectivePresheafTensorCotensor Cᵒᵖ)).tensorHom.adj P).homEquiv K G β) ≫
      end_.π (Enriched.FunctorCategory.diagram V (ForgetEnrichment.to V P) (ForgetEnrichment.to V G)) c =
      curry (((forgetEnrichmentEquiv.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})).functor.map β).app c) := by
  let : EnrichedOrdinaryCategory V (Cᵒᵖ ⥤ SSet.{u}) :=
    Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
  let : EnrichedOrdinaryCategory V SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
  intro P G K β c
  change (ForgetEnrichmentModelTransport.transportTensorHomAdj (Cᵒᵖ ⥤ SSet.{u}) (Dugger.projectivePresheafTensorCotensor Cᵒᵖ) P).homEquiv
    K G β ≫ Dugger.eπ Cᵒᵖ c = _
  rw [ForgetEnrichmentModelTransport.transportTensorHomAdj, Adjunction.mkOfHomEquiv_homEquiv]
  change ((Dugger.projectivePresheafTensorHomAdj Cᵒᵖ (ForgetEnrichment.to V P)).homEquiv K
    (ForgetEnrichment.to V G) (forgetToHom (Cᵒᵖ ⥤ SSet.{u}) β)) ≫ Dugger.eπ Cᵒᵖ c = _
  rw [Dugger.projectivePresheafTensorHomAdj, Adjunction.mkOfHomEquiv_homEquiv]
  exact Dugger.tensorHomToFun_eπ Cᵒᵖ (forgetToHom (Cᵒᵖ ⥤ SSet.{u}) β) c

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise evaluation of `transportTensorCotensorToForgetEnrichment`'s `tensorCotensor`
adjunction inverse on `Cᵒᵖ ⥤ SSet.{u}`. -/
private theorem transportProjective_tensorCotensor_symm_app {C : Type u} [SmallCategory C] :
    letI := Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
    letI : EnrichedOrdinaryCategory V SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
    ∀ {P G : U (Cᵒᵖ ⥤ SSet.{u})} {K : SSet.{u}}
      (γ : P ⟶ ((transportTensorCotensorToForgetEnrichment.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})
        (Dugger.projectivePresheafTensorCotensor Cᵒᵖ)).cotensor.obj (op K)).obj G) (c : Cᵒᵖ),
    ((forgetEnrichmentEquiv.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})).functor.map
      ((((transportTensorCotensorToForgetEnrichment.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})
          (Dugger.projectivePresheafTensorCotensor Cᵒᵖ)).tensorCotensor.adj K).homEquiv P G).symm γ)).app c =
      (β_ ((ForgetEnrichment.to V P).obj c) K).hom ≫
        uncurry (((forgetEnrichmentEquiv.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})).functor.map γ).app c) := by
  let : EnrichedOrdinaryCategory V (Cᵒᵖ ⥤ SSet.{u}) :=
    Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
  let : EnrichedOrdinaryCategory V SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
  intro P G K γ c
  have hSymm : (((transportTensorCotensorToForgetEnrichment.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})
      (Dugger.projectivePresheafTensorCotensor Cᵒᵖ)).tensorCotensor.adj K).homEquiv P G).symm γ =
      forgetOfHom (Cᵒᵖ ⥤ SSet.{u})
        (((Dugger.projectivePresheafTensorCotensorAdj Cᵒᵖ K).homEquiv
          (ForgetEnrichment.to V P) (ForgetEnrichment.to V G)).symm
          (forgetToHom (Cᵒᵖ ⥤ SSet.{u}) γ)) := by
    rw [Equiv.symm_apply_eq]
    symm
    change (ForgetEnrichmentModelTransport.transportTensorCotensorAdj (Cᵒᵖ ⥤ SSet.{u})
      (Dugger.projectivePresheafTensorCotensor Cᵒᵖ) K).homEquiv P G _ = γ
    rw [ForgetEnrichmentModelTransport.transportTensorCotensorAdj, Adjunction.mkOfHomEquiv_homEquiv]
    change forgetOfHom (Cᵒᵖ ⥤ SSet.{u})
      (((Dugger.projectivePresheafTensorCotensorAdj Cᵒᵖ K).homEquiv
        (ForgetEnrichment.to V P) (ForgetEnrichment.to V G))
        (forgetToHom (Cᵒᵖ ⥤ SSet.{u}) (forgetOfHom (Cᵒᵖ ⥤ SSet.{u})
          (((Dugger.projectivePresheafTensorCotensorAdj Cᵒᵖ K).homEquiv
            (ForgetEnrichment.to V P) (ForgetEnrichment.to V G)).symm
            (forgetToHom (Cᵒᵖ ⥤ SSet.{u}) γ))))) = γ
    rw [forgetToHom_ofHom (Cᵒᵖ ⥤ SSet.{u}), Equiv.apply_symm_apply]
    exact ForgetEnrichmentModelTransport.forgetOfHom_toHom (Cᵒᵖ ⥤ SSet.{u}) γ
  rw [hSymm]
  change (forgetToHom (Cᵒᵖ ⥤ SSet.{u}) (forgetOfHom (Cᵒᵖ ⥤ SSet.{u}) _)).app c = _
  rw [forgetToHom_ofHom (Cᵒᵖ ⥤ SSet.{u})]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- For any simplicial tensor-cotensor structure `T` on `U A` and functor `QY : C ⥤ U A`,
the adjunction `L_G ⊣ tensorSingularEnr QY` has `IsIso (enrichedAdjunctionHom adj' P Z)` for
every `P` and `Z`, proved via the pointwise cotensor comparison `T.isIso_cotensor`. -/
private theorem isIso_enrichedAdjunctionHom_tensorSingular {C : Type u} [SmallCategory C]
    {A : Type v} [EnrichedCategory V A] [HasColimits.{u} (U A)]
    (T : SimplicialTensorCotensor (C := U A)) (QY : C ⥤ U A) :
    letI := Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
    let R := tensorSingularEnr QY
    let L : U (Cᵒᵖ ⥤ SSet.{u}) ⥤ U A :=
      (forgetEnrichmentEquiv.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})).functor ⋙
        Dugger.realization (tensorFrame T QY)
    let adj : L ⊣ R.forget :=
      ((forgetEnrichmentEquiv.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})).toAdjunction.comp
        (Dugger.adjunction (tensorFrame T QY))).ofNatIsoRight
          ((Functor.isoWhiskerRight (singularTensorFrameIso T QY)
              (forgetEnrichmentEquiv.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})).inverse).trans
            (Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft R.forget
                (forgetEnrichmentEquiv.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})).unitIso.symm ≪≫
              Functor.rightUnitor R.forget))
    ∀ (P : U (Cᵒᵖ ⥤ SSet.{u})) (Z : U A), IsIso (enrichedAdjunctionHom adj P Z) := by
  let : EnrichedOrdinaryCategory V (Cᵒᵖ ⥤ SSet.{u}) :=
    Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
  let : EnrichedOrdinaryCategory V SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
  let R := tensorSingularEnr QY
  let eF := forgetEnrichmentEquiv.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})
  let L : U (Cᵒᵖ ⥤ SSet.{u}) ⥤ U A := eF.functor ⋙ Dugger.realization (tensorFrame T QY)
  let adj : L ⊣ R.forget :=
    (eF.toAdjunction.comp (Dugger.adjunction (tensorFrame T QY))).ofNatIsoRight
      ((Functor.isoWhiskerRight (singularTensorFrameIso T QY) eF.inverse).trans
        (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft R.forget eF.unitIso.symm ≪≫
          Functor.rightUnitor R.forget))
  let TP : SimplicialTensorCotensor (C := U (Cᵒᵖ ⥤ SSet.{u})) :=
    transportTensorCotensorToForgetEnrichment.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})
      (Dugger.projectivePresheafTensorCotensor Cᵒᵖ)
  dsimp only
  intro P Z
  refine isIso_of_yoneda_map_bijective (enrichedAdjunctionHom adj P Z) fun K ↦ ?_
  -- Pointwise cotensor comparison isomorphism `R(K ⋔ Z) ≅ K ⋔ R(Z)`.
  let cotMap (c : Cᵒᵖ) : (QY.obj c.unop ⟶[V] (T.cotensor.obj (op K)).obj Z) ⟶
      (ihom K).obj (QY.obj c.unop ⟶[V] Z) :=
    curry ((β_ K (QY.obj c.unop ⟶[V] (T.cotensor.obj (op K)).obj Z)).hom ≫
      (QY.obj c.unop ⟶[V] (T.cotensor.obj (op K)).obj Z) ◁
        T.tensorHom.homEquiv ((T.tensorCotensor.adj K).counit.app Z) ≫
      eComp V (QY.obj c.unop) ((T.cotensor.obj (op K)).obj Z) Z)
  have hCotIso (c : Cᵒᵖ) : IsIso (cotMap c) := T.isIso_cotensor (QY.obj c.unop) Z K
  let cotNat : eF.functor.obj (R.forget.obj ((T.cotensor.obj (op K)).obj Z)) ⟶
      eF.functor.obj ((TP.cotensor.obj (op K)).obj (R.forget.obj Z)) :=
    { app c := cotMap c
      naturality {c₁ c₂} g := by
        change eHomWhiskerRight V (QY.map g.unop) ((T.cotensor.obj (op K)).obj Z) ≫ cotMap c₂ =
          cotMap c₁ ≫ (ihom K).map (eHomWhiskerRight V (QY.map g.unop) Z)
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_natural_right, uncurry_curry, uncurry_curry]
        change (K ◁ eHomWhiskerRight V (QY.map g.unop) ((T.cotensor.obj (op K)).obj Z)) ≫
            (β_ K _).hom ≫ _ ◁ T.tensorHom.homEquiv ((T.tensorCotensor.adj K).counit.app Z) ≫
            eComp V (QY.obj c₂.unop) ((T.cotensor.obj (op K)).obj Z) Z =
          ((β_ K _).hom ≫ _ ◁ T.tensorHom.homEquiv ((T.tensorCotensor.adj K).counit.app Z) ≫
            eComp V (QY.obj c₁.unop) ((T.cotensor.obj (op K)).obj Z) Z) ≫
            eHomWhiskerRight V (QY.map g.unop) Z
        rw [BraidedCategory.braiding_naturality_right_assoc]
        simp only [Category.assoc]
        congr 1
        rw [← whisker_exchange_assoc, eComp_eHomWhiskerRight (QY.map g.unop)]
        rfl }
  have : IsIso cotNat := NatIso.isIso_of_isIso_app cotNat
  let cotIsoU : R.forget.obj ((T.cotensor.obj (op K)).obj Z) ≅
      (TP.cotensor.obj (op K)).obj (R.forget.obj Z) :=
    eF.fullyFaithfulFunctor.preimageIso (asIso cotNat)
  -- The composite bijection `E : (K ⟶ (L P ⟶[V] Z)) ≃ (K ⟶ (P ⟶[V] R Z))`.
  let E : (K ⟶ (L.obj P ⟶[V] Z)) ≃ (K ⟶ (P ⟶[V] R.forget.obj Z)) :=
    ((T.tensorHom.adj (L.obj P)).homEquiv K Z).symm.trans <|
    ((T.tensorCotensor.adj K).homEquiv (L.obj P) Z).trans <|
    (adj.homEquiv P ((T.cotensor.obj (op K)).obj Z)).trans <|
    (Iso.homCongr (Iso.refl P) cotIsoU).trans <|
    ((TP.tensorCotensor.adj K).homEquiv P (R.forget.obj Z)).symm.trans <|
    (TP.tensorHom.adj P).homEquiv K (R.forget.obj Z)
  suffices hEq : (fun k : K ⟶ (L.obj P ⟶[V] Z) ↦ k ≫ enrichedAdjunctionHom adj P Z) = E by
    rw [hEq]; exact E.bijective
  funext k
  -- Verify equality in `K ⟶ (P ⟶[V] R Z)` by projecting to each `c : Cᵒᵖ` in the end.
  apply end_.hom_ext; intro c
  apply uncurry_injective
  -- Compare both sides on `(P.obj c) ⊗ K ⟶ (QY(c) ⟶[V] Z)`.
  let f : L.obj P ⟶ (T.cotensor.obj (op K)).obj Z :=
    (T.tensorCotensor.adj K).homEquiv (L.obj P) Z
      (((T.tensorHom.adj (L.obj P)).homEquiv K Z).symm k)
  have hfk : T.tensorHom.homEquiv ((T.tensorCotensor.adj K).counit.app Z) ≫
      eHomWhiskerRight V f Z = k := by
    have hnat := (T.tensorHom.homEquiv_naturality_one f ((T.tensorCotensor.adj K).counit.app Z)).symm
    refine hnat.trans ?_
    have h1 : (T.tensor.map f).app K ≫ (T.tensorCotensor.adj K).counit.app Z =
        ((T.tensorCotensor.adj K).homEquiv (L.obj P) Z).symm f := by
      rw [Adjunction.homEquiv_counit]
      rfl
    rw [h1]
    dsimp only [f]
    rw [Equiv.symm_apply_apply]
    exact ((T.tensorHom.adj (L.obj P)).homEquiv K Z).apply_symm_apply k
  have hRmap_f : (eF.functor.map (R.forget.map f)).app c = eHomWhiskerLeft V (QY.obj c.unop) f :=
    tensorSingularEnr_forget_map_app QY f c
  have hRHS : uncurry (E k ≫ end_.π (Enriched.FunctorCategory.diagram V (eF.functor.obj P)
        (eF.functor.obj (R.forget.obj Z))) c) =
      (β_ ((eF.functor.obj P).obj c) K).hom ≫
        uncurry ((eF.functor.map (adj.homEquiv P _ f)).app c ≫ cotMap c) := by
    let γ : P ⟶ (TP.cotensor.obj (op K)).obj (R.forget.obj Z) :=
      adj.homEquiv P _ f ≫ cotIsoU.hom
    let β : (TP.tensor.obj P).obj K ⟶ R.forget.obj Z :=
      ((TP.tensorCotensor.adj K).homEquiv P (R.forget.obj Z)).symm γ
    have hE : E k = ((TP.tensorHom.adj P).homEquiv K (R.forget.obj Z)) β := by
      dsimp only [E, β, γ, f, Equiv.trans_apply]
      simp only [Iso.homCongr_apply]
      exact congrArg _ (congrArg _ (Category.id_comp _))
    have h1 : E k ≫ end_.π (Enriched.FunctorCategory.diagram V (eF.functor.obj P)
          (eF.functor.obj (R.forget.obj Z))) c = curry ((eF.functor.map β).app c) := by
      rw [hE]
      exact transportProjective_tensorHom_eπ β c
    rw [h1, uncurry_curry]
    have h2 : (eF.functor.map β).app c = (β_ ((eF.functor.obj P).obj c) K).hom ≫
          uncurry ((eF.functor.map γ).app c) :=
      transportProjective_tensorCotensor_symm_app γ c
    rw [h2]
    dsimp only [γ]
    rw [Functor.map_comp, NatTrans.comp_app]
    have h3 : eF.functor.map cotIsoU.hom = cotNat := eF.fullyFaithfulFunctor.map_preimage _
    rw [h3]
  have hLHS : uncurry ((k ≫ enrichedAdjunctionHom adj P Z) ≫
        end_.π (Enriched.FunctorCategory.diagram V (eF.functor.obj P)
          (eF.functor.obj (R.forget.obj Z))) c) =
      ((eF.functor.map (adj.unit.app P)).app c ⊗ₘ k) ≫ eComp V (QY.obj c.unop) (L.obj P) Z := by
    change uncurry ((k ≫ R.map (ForgetEnrichment.to V (L.obj P)) (ForgetEnrichment.to V Z) ≫
        eHomWhiskerRight V (adj.unit.app P) (R.forget.obj Z)) ≫
        end_.π (Enriched.FunctorCategory.diagram V (eF.functor.obj P)
          (eF.functor.obj (R.forget.obj Z))) c) = _
    rw [Category.assoc, Category.assoc]
    have hWR : eHomWhiskerRight V (adj.unit.app P) (R.forget.obj Z) ≫
        end_.π (Enriched.FunctorCategory.diagram V (eF.functor.obj P)
          (eF.functor.obj (R.forget.obj Z))) c =
        end_.π (Enriched.FunctorCategory.diagram V (R.obj (ForgetEnrichment.to V (L.obj P)))
          (R.obj (ForgetEnrichment.to V Z))) c ≫
          (MonoidalClosed.pre ((eF.functor.map (adj.unit.app P)).app c)).app
            ((eF.functor.obj (R.forget.obj Z)).obj c) := by
      have hfw := forgetWhiskerRight (Cᵒᵖ ⥤ SSet.{u}) (adj.unit.app P) (R.forget.obj Z)
      change ((eHomFunctor V (U (Cᵒᵖ ⥤ SSet.{u}))).map (adj.unit.app P).op).app (R.forget.obj Z) ≫
        Dugger.eπ Cᵒᵖ c = _
      rw [hfw]
      exact Dugger.eHomWhiskerRight_eπ Cᵒᵖ (eF.functor.map (adj.unit.app P)) c
    rw [hWR, ← Category.assoc, ← Category.assoc, Category.assoc k]
    have hRπ := tensorSingularEnr_map_π QY (ForgetEnrichment.to V (L.obj P)) (ForgetEnrichment.to V Z) c
    rw [hRπ, uncurry_pre_app, uncurry_natural_left, uncurry_curry, ← Category.assoc, tensorHom_def]
    rfl
  change uncurry ((k ≫ enrichedAdjunctionHom adj P Z) ≫
      end_.π (Enriched.FunctorCategory.diagram V (eF.functor.obj P)
        (eF.functor.obj (R.forget.obj Z))) c) =
    uncurry (E k ≫ end_.π (Enriched.FunctorCategory.diagram V (eF.functor.obj P)
      (eF.functor.obj (R.forget.obj Z))) c)
  rw [hLHS, hRHS, Adjunction.homEquiv_unit, Functor.map_comp, NatTrans.comp_app, hRmap_f]
  dsimp only [cotMap]
  rw [uncurry_natural_left, uncurry_curry]
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
  have hfk_y := congrArg (fun m : K ⟶ (L.obj P ⟶[V] Z) ↦ m.app n y) hfk
  change (eComp V (QY.obj c.unop) (L.obj P) Z).app n
      (((eF.functor.map (adj.unit.app P)).app c).app n x, k.app n y) =
    (eComp V (QY.obj c.unop) ((T.cotensor.obj (op K)).obj Z) Z).app n
      ((eComp V (QY.obj c.unop) (L.obj P) ((T.cotensor.obj (op K)).obj Z)).app n
        (((eF.functor.map (adj.unit.app P)).app c).app n x, (eHomEquiv V f).app n PUnit.unit),
        (T.tensorHom.homEquiv ((T.tensorCotensor.adj K).counit.app Z)).app n y)
  rw [← eComp_app_assoc, ← hfk_y]
  rfl

/-- **Simplicial Dugger equivalence (HTT A.3.6.15 → A.3.7.6, `@Yonoha`'s `#3937#issuecomment-8020171644`).**
Every combinatorial simplicial model category `A : Type v` admits a small ordinary category
`C : Type u`, a left proper combinatorial simplicial left Bousfield localization `loc` of the
projective Kan–Quillen model category `Cᵒᵖ ⥤ SSet.{u}`, and a categorical equivalence between
the lifted bifibrant simplicial nerves of `WithModel (Cᵒᵖ ⥤ SSet.{u}) loc.model` and `A`. -/
theorem exists_simplicialDuggerEquivalence_of_combinatorialSimplicial
    (A : Type v) [EnrichedCategory V A] [ModelCategory (U A)]
    (hComb : IsCombinatorialModelCategory.{u} (U A))
    (hSimp : IsSimplicialModelCategory.{u} (U A)) :
    ∃ (C : Type u) (sC : SmallCategory C),
      letI := sC
      letI := Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
      letI := @transportModelToForgetEnrichment.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u}) _
        (Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ)
        (projectiveKanQuillenModelCategory Cᵒᵖ)
      ∃ loc : LeftBousfieldLocalization (U (Cᵒᵖ ⥤ SSet.{u})),
        IsCombinatorialModelCategory.{u} (U (WithModel (Cᵒᵖ ⥤ SSet.{u}) loc.model)) ∧
        IsSimplicialModelCategory.{u} (U (WithModel (Cᵒᵖ ⥤ SSet.{u}) loc.model)) ∧
        IsLeftProper (U (WithModel (Cᵒᵖ ⥤ SSet.{u}) loc.model)) ∧
        ∃ f : (SSet.uliftFunctor.{max u (u + 1) v, u + 1}).obj
            (nerve (BifibrantCategory (WithModel (Cᵒᵖ ⥤ SSet.{u}) loc.model))) ⟶
            (SSet.uliftFunctor.{max u (u + 1) v, max u v}).obj (nerve (BifibrantCategory A)),
          SSet.categoricalEquivalences f := by
  obtain ⟨T, hT⟩ := hSimp
  let : IsLocallyPresentable.{u} (U A) := hComb.isLocallyPresentable
  let : HasLimitsOfSize.{u, u} (U A) := hasLimitsOfSize_of_isLocallyPresentable
  obtain ⟨I, J₀, _, _, -, -, hI, hJ⟩ := hComb.exists_generators
  -- Step 1: Unconditional homotopy-dense Dugger presentation `F` on `U A`.
  obtain ⟨C, sC, Y, -, -, -, F, π, hπ, qF, -, hdF, -, -⟩ :=
    Dugger.exists_homotopyDensePresentation hI hJ (B := fun x : PEmpty.{u + 1} ↦ x.elim)
  let : SmallCategory C := sC
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := projectiveKanQuillenModelCategory Cᵒᵖ
  let : EnrichedOrdinaryCategory V (Cᵒᵖ ⥤ SSet.{u}) :=
    Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
  -- Step 2: Functorial cofibrant replacement `QY ⟶ Y` and simplicial tensor frame `G = QY ⊗ Δ[•]`.
  let QY : C ⥤ U A := Y ⋙ cofReplacement hI
  let pQ : QY ⟶ Y := Functor.whiskerLeft Y (cofProjection hI)
  have hQ (c : C) : IsCofibrant (QY.obj c) := cofReplacement_cofibrant hI (Y.obj c)
  have hpQ (c : C) : WeakEquivalence (pQ.app c) := (cofProjection_trivial hI (Y.obj c)).2
  let G : C × SimplexCategory ⥤ U A := tensorFrame T QY
  let πG : G ⟶ CategoryTheory.Prod.fst C SimplexCategory ⋙ Y :=
    tensorFrameAugmentation T QY ≫ Functor.whiskerLeft (CategoryTheory.Prod.fst C SimplexCategory) pQ
  have hπG (j : C × SimplexCategory) : WeakEquivalence (πG.app j) := by
    have := tensorFrameAugmentation_weakEquivalence T hT QY hQ j
    have := hpQ j.1
    change WeakEquivalence ((tensorFrameAugmentation T QY).app j ≫ pQ.app j.1)
    infer_instance
  have hGcof (c : C) (n : ℕ) := tensorFrame_reedyCofibrant T hT QY hQ c n
  have qG : IsQuillenAdjunction (Dugger.adjunction G) :=
    Dugger.isQuillenAdjunction_of_resolution G πG hπG hGcof
  -- Step 3: Projectively cofibrant replacement `H ↠ G` and lift `H ⟶ F` over `fst ⋙ Y`.
  let Kproj := projectiveGenerators (C × SimplexCategory) I
  let : IsLocallyPresentable.{u} (C × SimplexCategory ⥤ U A) :=
    projectiveDiagram_isLocallyPresentable (C × SimplexCategory) (U A)
  let : HasFunctorialFactorization (weakSaturation.{u} Kproj) Kproj.rlp :=
    hasFunctorialFactorization_smallObject Kproj
  let facH := factorizationData (weakSaturation.{u} Kproj) Kproj.rlp (initial.to G)
  have hKrlp : Kproj.rlp = (trivialFibrations (U A)).functorCategory (C × SimplexCategory) :=
    (projectiveGenerators_rlp (C × SimplexCategory) I).trans (by rw [hI])
  let H : C × SimplexCategory ⥤ U A := facH.Z
  let qHG : H ⟶ G := facH.p
  have hqHG : ∀ j, trivialFibrations (U A) (qHG.app j) := by
    have hp : Kproj.rlp qHG := facH.hp
    rw [hKrlp] at hp
    exact hp
  have hHproj : projectiveCofibrations (C × SimplexCategory) (U A) (initial.to H) := by
    rw [initial.hom_ext (initial.to H) facH.i]
    intro X Z p hp
    apply weakSaturation_le_llp_rlp Kproj _ facH.hi p
    rw [hKrlp]
    exact fun j ↦ ⟨hp.1 j, hp.2 j⟩
  have hHcof (c : C) (n : ℕ) := Dugger.relativeLatching_of_projective H hHproj c n
  -- Lift `qHG ≫ πG : H ⟶ fst ⋙ Y` through the pointwise trivial fibration `π : F ↠ fst ⋙ Y`.
  have : HasLiftingProperty (initial.to H) π :=
    hHproj π ⟨fun j ↦ (hπ j).1, fun j ↦ (hπ j).2⟩
  let liftSq : CommSq (initial.to F) (initial.to H) π (qHG ≫ πG) := ⟨initial.hom_ext _ _⟩
  let qHF : H ⟶ F := liftSq.lift
  have hqHF_fac : qHF ≫ π = qHG ≫ πG := liftSq.fac_right
  have hqHG_we (j : C × SimplexCategory) : WeakEquivalence (qHG.app j) :=
    (weakEquivalence_iff _).2 (hqHG j).2
  have hqHF_we (j : C × SimplexCategory) : WeakEquivalence (qHF.app j) := by
    have hcomp : qHF.app j ≫ π.app j = qHG.app j ≫ πG.app j := NatTrans.congr_app hqHF_fac j
    have : WeakEquivalence (π.app j) := (weakEquivalence_iff _).2 (hπ j).2
    have : WeakEquivalence (qHG.app j) := hqHG_we j
    have : WeakEquivalence (πG.app j) := hπG j
    have : WeakEquivalence (qHF.app j ≫ π.app j) := by rw [hcomp]; infer_instance
    exact weakEquivalence_of_postcomp (qHF.app j) (π.app j)
  have hπH (j : C × SimplexCategory) : WeakEquivalence ((qHG ≫ πG).app j) := by
    have : WeakEquivalence (qHG.app j) := hqHG_we j
    have : WeakEquivalence (πG.app j) := hπG j
    change WeakEquivalence (qHG.app j ≫ πG.app j); infer_instance
  have qH : IsQuillenAdjunction (Dugger.adjunction H) :=
    Dugger.isQuillenAdjunction_of_resolution H (qHG ≫ πG) hπH hHcof
  -- Step 4: Reedy Brown comparison gives natural weak equivalences `R_F Z → R_H Z ← R_G Z`
  -- on fibrant `Z`, identifying `qF.rightDerived ≅ qH.rightDerived ≅ qG.rightDerived`.
  have hFcof (c : C) (n : ℕ) := reedyCofibrant_of_duggerQuillen F qF c n
  let singMap {F₁ F₂ : C × SimplexCategory ⥤ U A} (α : F₁ ⟶ F₂) :
      Dugger.singular F₂ ⟶ Dugger.singular F₁ :=
    { app Z :=
        { app c := (cosimplicialHom Z).map (Functor.whiskerLeft (Prod.sectR c.unop SimplexCategory) α).op
          naturality {c₁ c₂} g := by
            apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro u
            apply ULift.down_injective
            let m : (c₂.unop, n.unop) ⟶ (c₁.unop, n.unop) := (g.unop, 𝟙 n.unop)
            change α.app (c₂.unop, n.unop) ≫ F₂.map m ≫ u.down =
              F₁.map m ≫ α.app (c₁.unop, n.unop) ≫ u.down
            rw [← Category.assoc, ← Category.assoc, α.naturality] }
      naturality {Z₁ Z₂} f := by
        apply NatTrans.ext; funext c; apply NatTrans.ext; funext n
        apply ConcreteCategory.hom_ext; intro u; apply ULift.down_injective
        change α.app (c.unop, n.unop) ≫ (u.down ≫ f) = (α.app (c.unop, n.unop) ≫ u.down) ≫ f
        exact (Category.assoc _ _ _).symm }
  have hSingHF (Z : U A) [IsFibrant Z] : WeakEquivalence ((singMap qHF).app Z) := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro c
    exact cosimplicialHom_map_weakEquivalence_of_reedyCofibrant Z (hHcof c.unop) (hFcof c.unop)
      (Functor.whiskerLeft (Prod.sectR c.unop SimplexCategory) qHF) (fun n ↦ hqHF_we (c.unop, n))
  have hSingHG (Z : U A) [IsFibrant Z] : WeakEquivalence ((singMap qHG).app Z) := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro c
    exact cosimplicialHom_map_weakEquivalence_of_reedyCofibrant Z (hHcof c.unop) (hGcof c.unop)
      (Functor.whiskerLeft (Prod.sectR c.unop SimplexCategory) qHG) (fun n ↦ hqHG_we (c.unop, n))
  -- From `hdF : HomotopyDense F`, deduce `qF.rightDerived.Full ∧ qF.rightDerived.Faithful`.
  have hRFF_F : qF.rightDerived.Full ∧ qF.rightDerived.Faithful := by
    let : IsLocallyPresentable.{u} (Cᵒᵖ ⥤ SSet.{u}) := Dugger.projectiveLocallyPresentable C
    let : IsSmall.{u} (projectiveGenerators Cᵒᵖ modelCategoryQuillen.I.{u}) := by
      let : IsSmall.{u} modelCategoryQuillen.I.{u} := KanModelStructure.combinatorial.{u}.2.1
      infer_instance
    refine qF.rightDerived_full_and_faithful_of_isIso_counit fun Y hY ↦ ?_
    let pY := (cofProjection (Dugger.projectiveBoundary_rlp C)).app ((Dugger.singular F).obj Y)
    let : IsCofibrant ((cofReplacement (Dugger.projectiveBoundary_rlp C)).obj
      ((Dugger.singular F).obj Y)) := cofReplacement_cofibrant _ _
    have hpY : trivialFibrations (Cᵒᵖ ⥤ SSet.{u}) pY :=
      (mem_trivialFibrations_iff _).2 (cofProjection_trivial _ _)
    have hdc : WeakEquivalence (Dugger.derivedCounit F pY) :=
      Dugger.derivedCounit_of_homotopyDense F qF hdF pY hpY
    -- Compare `qF.derivedAdjunction.counit.app (Q.obj Y)` with `Q.map (derivedCounit F pY)`.
    let QN := (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q
    let QM := (weakEquivalences (U A)).Q
    have hComp : qF.leftDerived.map (QN.map pY) ≫
        qF.leftDerived.map (qF.rightComparison.app Y) ≫
        qF.derivedAdjunction.counit.app (QM.obj Y) =
        qF.leftComparison.app _ ≫ QM.map (Dugger.derivedCounit F pY) :=
      qF.leftDerived_map_comp_counit pY
    have : IsIso (QN.map pY) := (weakEquivalence_iff_localization_isIso pY).1
      ((mem_trivialFibrations_iff pY).1 hpY).2
    have : IsIso (QM.map (Dugger.derivedCounit F pY)) :=
      (weakEquivalence_iff_localization_isIso _).1 hdc
    have hRHS : IsIso (qF.leftDerived.map (QN.map pY) ≫
        qF.leftDerived.map (qF.rightComparison.app Y) ≫
        qF.derivedAdjunction.counit.app (QM.obj Y)) := by
      rw [hComp]; infer_instance
    apply (isIso_comp_left_iff (qF.leftDerived.map (qF.rightComparison.app Y)) _).1
    apply (isIso_comp_left_iff (qF.leftDerived.map (QN.map pY)) _).1
    exact hRHS
  -- Transfer full faithfulness along `qF.rightDerived ≅ qH.rightDerived ≅ qG.rightDerived`.
  let eFH : qH.rightDerived ≅ qF.rightDerived :=
    IsQuillenAdjunction.rightDerivedIsoOfFibrant qH qF (singMap qHF) hSingHF
  let eGH : qH.rightDerived ≅ qG.rightDerived :=
    IsQuillenAdjunction.rightDerivedIsoOfFibrant qH qG (singMap qHG) hSingHG
  let eFG : qF.rightDerived ≅ qG.rightDerived := eFH.symm ≪≫ eGH
  -- Step 5: Transport to `U (Cᵒᵖ ⥤ SSet.{u})` and `tensorSingularEnr QY`, lifting to enriched adjunction.
  let : ModelCategory (U (Cᵒᵖ ⥤ SSet.{u})) :=
    transportModelToForgetEnrichment.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})
  let eF := forgetEnrichmentEquiv.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})
  let R := tensorSingularEnr QY
  let L₀ : U (Cᵒᵖ ⥤ SSet.{u}) ⥤ U A := eF.functor ⋙ Dugger.realization G
  let isoR : Dugger.singular G ⋙ eF.inverse ≅ R.forget :=
    (Functor.isoWhiskerRight (singularTensorFrameIso T QY) eF.inverse).trans
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft R.forget eF.unitIso.symm ≪≫
        Functor.rightUnitor R.forget)
  let adj₀ : L₀ ⊣ R.forget :=
    (eF.toAdjunction.comp (Dugger.adjunction G)).ofNatIsoRight isoR
  have hEnrIso : ∀ (P : U (Cᵒᵖ ⥤ SSet.{u})) (Z : U A), IsIso (enrichedAdjunctionHom adj₀ P Z) :=
    isIso_enrichedAdjunctionHom_tensorSingular T QY
  obtain ⟨L_enr, ⟨hLforget, Aenr⟩⟩ := enrichedLeftAdjointOfIsIso adj₀ hEnrIso
  let adjEnr : L_enr.forget ⊣ R.forget := adj₀.ofNatIsoLeft (eqToIso hLforget.symm)
  have hGeneral : ∀ {L₁ : U (Cᵒᵖ ⥤ SSet.{u}) ⥤ U A} (hEq : L₁ = L₀),
      let adj₁ : L₁ ⊣ R.forget := adj₀.ofNatIsoLeft (eqToIso hEq.symm)
      (∀ (P : U (Cᵒᵖ ⥤ SSet.{u})) (Z : U A), IsIso (enrichedAdjunctionHom adj₁ P Z)) ∧
        IsQuillenAdjunction adj₁ := by
    rintro _ rfl
    refine ⟨fun P Z ↦ ?_, ⟨fun _ _ f hf ↦ qG.map_cofibration (eF.functor.map f) hf,
      fun _ _ f hf ↦ qG.map_trivialCofibration (eF.functor.map f) hf⟩⟩
    have hUnitEq : (adj₀.ofNatIsoLeft (eqToIso rfl)).unit.app P = adj₀.unit.app P := by
      simp [Adjunction.ofNatIsoLeft]
    have hEqHom : enrichedAdjunctionHom (adj₀.ofNatIsoLeft (eqToIso rfl)) P Z =
        enrichedAdjunctionHom adj₀ P Z := by
      unfold enrichedAdjunctionHom
      rw [hUnitEq]
    rw [hEqHom]
    exact hEnrIso P Z
  obtain ⟨hEnrIso', qEnr⟩ := hGeneral hLforget
  -- Identify `qEnr.rightDerived` with `qG.rightDerived ⋙ qInv.rightDerived` to transfer full faithfulness.
  have hRFF_Enr : qEnr.rightDerived.Full ∧ qEnr.rightDerived.Faithful := by
    let : qF.rightDerived.Full := hRFF_F.1
    let : qF.rightDerived.Faithful := hRFF_F.2
    let : qG.rightDerived.Full := Functor.Full.of_iso eFG
    let : qG.rightDerived.Faithful := Functor.Faithful.of_iso eFG
    let qInv : IsQuillenAdjunction eF.toAdjunction :=
      ⟨fun _ _ _ hf ↦ hf, fun _ _ _ hf ↦ hf⟩
    let qComp : IsQuillenAdjunction (eF.toAdjunction.comp (Dugger.adjunction G)) :=
      ⟨fun _ _ f hf ↦ qG.map_cofibration (eF.functor.map f) hf,
       fun _ _ f hf ↦ qG.map_trivialCofibration (eF.functor.map f) hf⟩
    have hCompFF : qComp.rightDerived.Full ∧ qComp.rightDerived.Faithful := by
      have hInvEq : qInv.rightDerived.IsEquivalence :=
        (qInv.right_isEquivalence_iff_criterion).2 fun X Y _ _ f ↦ by
          have hf : (eF.toAdjunction.homEquiv X Y).symm f = eF.functor.map f := by
            rw [Adjunction.homEquiv_counit]
            exact Category.comp_id _
          rw [hf]
          exact (weakEquivalence_iff f).trans (weakEquivalence_iff (eF.functor.map f)).symm
      let Q_U := (weakEquivalences (U (Cᵒᵖ ⥤ SSet.{u}))).Q
      let Q_P := (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q
      let Q_A := (weakEquivalences (U A)).Q
      let a : (Dugger.singular G ⋙ eF.inverse) ⋙ Q_U ⟶
          Q_A ⋙ (qG.rightDerived ⋙ qInv.rightDerived) :=
        (Functor.associator (Dugger.singular G) eF.inverse Q_U).hom ≫
          Functor.whiskerLeft (Dugger.singular G) qInv.rightComparison ≫
          (Functor.associator (Dugger.singular G) Q_P qInv.rightDerived).inv ≫
          Functor.whiskerRight qG.rightComparison qInv.rightDerived ≫
          (Functor.associator Q_A qG.rightDerived qInv.rightDerived).hom
      have hD : (FibrantObject.localizerMorphism (U A)).Derives
          ((Dugger.singular G ⋙ eF.inverse) ⋙ Q_U) := by
        intro X Y f hf
        change IsIso (Q_U.map (eF.inverse.map ((Dugger.singular G).map f.hom)))
        have : WeakEquivalence f.hom := (weakEquivalence_iff f.hom).2 hf
        exact (weakEquivalence_iff_localization_isIso _).1
          (qComp.map_fibrant_weakEquivalence f.hom)
      let : (qG.rightDerived ⋙ qInv.rightDerived).IsRightDerivedFunctor a (weakEquivalences (U A)) :=
        hD.isRightDerivedFunctor_of_isIso a (fun Y ↦ by
          have : IsFibrant ((Dugger.singular G).obj Y.obj) := qG.isFibrant_obj Y.obj
          change IsIso (𝟙 _ ≫ qInv.rightComparison.app ((Dugger.singular G).obj Y.obj) ≫
            𝟙 _ ≫ qInv.rightDerived.map (qG.rightComparison.app Y.obj) ≫ 𝟙 _)
          infer_instance)
      let eComp : qComp.rightDerived ≅ qG.rightDerived ⋙ qInv.rightDerived :=
        Functor.rightDerivedUnique _ _ qComp.rightComparison a (weakEquivalences (U A))
      let : (qG.rightDerived ⋙ qInv.rightDerived).Full := inferInstance
      let : (qG.rightDerived ⋙ qInv.rightDerived).Faithful := inferInstance
      exact ⟨Functor.Full.of_iso eComp.symm, Functor.Faithful.of_iso eComp.symm⟩
    let eFinal : qEnr.rightDerived ≅ qComp.rightDerived :=
      IsQuillenAdjunction.rightDerivedIsoOfFibrant qEnr qComp isoR.hom
        (fun Y _ ↦ (weakEquivalence_iff _).2 ((weakEquivalences _).of_isIso (isoR.hom.app Y)))
    let : qComp.rightDerived.Full := hCompFF.1
    let : qComp.rightDerived.Faithful := hCompFF.2
    exact ⟨Functor.Full.of_iso eFinal.symm, Functor.Faithful.of_iso eFinal.symm⟩
  -- Step 6: Apply HTT Corollary A.3.7.10 (`exists_simplicialQuillenLocalization_nerveEquivalence`).
  obtain ⟨hCombC, hLC, -, -⟩ := exists_combinatorialSimplicialModel_of_smallDiagramLocalization C
  let TC := transportTensorCotensorToForgetEnrichment.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})
    (Dugger.projectivePresheafTensorCotensor Cᵒᵖ)
  have hTC : TC.IsModelCompatible :=
    transportTensorCotensorToForgetEnrichment_isModelCompatible (Cᵒᵖ ⥤ SSet.{u})
      (Dugger.projectivePresheafTensorCotensor Cᵒᵖ)
      (Dugger.projectivePresheafTensorCotensor_isModelCompatible Cᵒᵖ)
  obtain ⟨loc, hCombM, hSimpM, hLM, f, hf⟩ :=
    exists_simplicialQuillenLocalization_nerveEquivalence qEnr Aenr TC T hTC hT hLC hCombC hComb
      hEnrIso' hRFF_Enr
  exact ⟨C, sC, loc, hCombM, hSimpM, hLM, f, hf⟩

end SimplicialDuggerAdapter

/-! ### Section 3: Ordinary-category presheaf model equivalence (HTT 5.1.1.1 for `nerve J`) -/

section OrdinaryPresheafModel

open StrictDiagram ProductPreservingDiagramModel

attribute [local instance 3000] kanEnrichment kanEnriched

/-- For any small ordinary category `J`, the bifibrant coherent nerve of the projective
Kan–Quillen model category `Jᵒᵖ ⥤ SSet.{u}` is categorically equivalent to
`printedPresheaves (nerve J)`. -/
theorem exists_categoricalEquivalence_projectivePresheafNerve_printedPresheaves
    (J : Type u) [SmallCategory J] :
    letI := WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ
    letI := @transportModelToForgetEnrichment.{u, u + 1} (Jᵒᵖ ⥤ SSet.{u}) _
      (WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ)
      (projectiveKanQuillenModelCategory Jᵒᵖ)
    ∃ f : nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})) ⟶ printedPresheaves (CategoryTheory.nerve J),
      SSet.categoricalEquivalences f := by
  let : EnrichedOrdinaryCategory V (Jᵒᵖ ⥤ SSet.{u}) :=
    WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ
  let : ModelCategory (Jᵒᵖ ⥤ SSet.{u}) := projectiveKanQuillenModelCategory Jᵒᵖ
  let : ModelCategory (U (Jᵒᵖ ⥤ SSet.{u})) :=
    transportModelToForgetEnrichment.{u, u + 1} (Jᵒᵖ ⥤ SSet.{u})
  let : EnrichedOrdinaryCategory V SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
  let : EnrichedCategory V SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}
  let e := forgetEnrichmentEquiv.{u, u + 1} (Jᵒᵖ ⥤ SSet.{u})
  have hCofIff (X : Jᵒᵖ ⥤ SSet.{u}) :
      IsCofibrant (ForgetEnrichment.of V X) ↔ IsCofibrant X := by
    rw [HomotopicalAlgebra.isCofibrant_iff, HomotopicalAlgebra.isCofibrant_iff,
      cofibration_iff, cofibration_iff]
    let hInit : IsInitial (e.functor.obj (⊥_ (U (Jᵒᵖ ⥤ SSet.{u})))) :=
      initialIsInitial.isInitialObj e.functor
    have hEq : e.functor.map (initial.to (ForgetEnrichment.of V X)) =
        (hInit.uniqueUpToIso initialIsInitial).hom ≫ initial.to X := hInit.hom_ext _ _
    change cofibrations (Jᵒᵖ ⥤ SSet.{u}) (e.functor.map (initial.to (ForgetEnrichment.of V X))) ↔ _
    rw [hEq]
    exact (cofibrations (Jᵒᵖ ⥤ SSet.{u})).cancel_left_of_respectsIso _ _
  have hFibIff (X : Jᵒᵖ ⥤ SSet.{u}) :
      IsFibrant (ForgetEnrichment.of V X) ↔ IsFibrant X := by
    rw [HomotopicalAlgebra.isFibrant_iff, HomotopicalAlgebra.isFibrant_iff,
      fibration_iff, fibration_iff]
    let hTerm : IsTerminal (e.functor.obj (⊤_ (U (Jᵒᵖ ⥤ SSet.{u})))) :=
      terminalIsTerminal.isTerminalObj e.functor
    have hEq : e.functor.map (terminal.from (ForgetEnrichment.of V X)) =
        terminal.from X ≫ (terminalIsTerminal.uniqueUpToIso hTerm).hom := hTerm.hom_ext _ _
    change fibrations (Jᵒᵖ ⥤ SSet.{u}) (e.functor.map (terminal.from (ForgetEnrichment.of V X))) ↔ _
    rw [hEq]
    exact (fibrations (Jᵒᵖ ⥤ SSet.{u})).cancel_right_of_respectsIso _ _
  have hKan (D : BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})) (c : Jᵒᵖ) : (D.val.obj c).KanComplex :=
    (isFibrant_iff_kanComplex D.val).1 ((hFibIff D.val).1 D.property.2) c
  have hCofD (D : BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})) : IsCofDiagram D.val :=
    (isCofDiagram_iff D.val).2 ((hCofIff D.val).1 D.property.1)
  let toKan : EnrichedFunctor V (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})) (KanDiagram Jᵒᵖ) :=
    { obj D := ⟨D.val, hKan D⟩
      map _ _ := 𝟙 _
      map_id _ := Category.comp_id _
      map_comp D E F := by
        change eComp V D.val E.val F.val ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V D.val E.val F.val
        rw [tensorHom_id, id_whiskerRight, Category.comp_id, Category.id_comp] }
  let toKanNerve : nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})) ⟶ SimplicialNerve (KanDiagram Jᵒᵖ) :=
    { app _ := ↾fun s ↦ EnrichedFunctor.comp V s toKan
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext; intro s
        exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _ }
  let ev : nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})) ⟶
      functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (CategoryTheory.nerve Jᵒᵖ))
        spaces.{u} :=
    toKanNerve ≫ evalMap Jᵒᵖ
  have hSimp : IsSimplicialModelCategory.{u} (U (Jᵒᵖ ⥤ SSet.{u})) :=
    (exists_combinatorialSimplicialModel_of_smallDiagramLocalization J).2.2.1
  have : (nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}))).Quasicategory :=
    bifibrantNerve_quasicategory (Jᵒᵖ ⥤ SSet.{u}) hSimp
  have : (functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (CategoryTheory.nerve Jᵒᵖ))
      spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hEvVertex (D : BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})) :
      ev.app (op ⦋0⦌) ((simplicialNerveVertexEquiv (U (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})))).symm
        (ForgetEnrichment.of V D)) =
      (functorSimplicialSetVertexEquiv _ _).symm (strictKanDiagramNerve D.val (hKan D)) := by
    refine Eq.trans ?_ (evalMap_vertex (toKan.obj D))
    refine congrArg ((evalMap Jᵒᵖ).app (op ⦋0⦌)) ?_
    apply (simplicialNerveVertexEquiv (KanDiagram Jᵒᵖ)).injective
    rw [Equiv.apply_symm_apply]
    rfl
  have hFF : SimplicialMap.IsFullyFaithful ev := by
    apply isFullyFaithful_of_cover
    intro x y
    obtain ⟨D₀, rfl⟩ := (simplicialNerveVertexEquiv
      (U (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})))).symm.surjective x
    obtain ⟨E₀, rfl⟩ := (simplicialNerveVertexEquiv
      (U (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})))).symm.surjective y
    let D : BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}) := ForgetEnrichment.to V D₀
    let E : BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}) := ForgetEnrichment.to V E₀
    let f : ULift.{u} Bool → U (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})) :=
      fun b ↦ bif b.down then D₀ else E₀
    let ι : EnrichedFunctor V (family f) (U (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}))) :=
      familyInclusion f
    have hK (a b : family f) : (a ⟶[V] b).KanComplex := by
      let objA : BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}) := ForgetEnrichment.to V (f a)
      let objB : BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}) := ForgetEnrichment.to V (f b)
      let : IsCofibrant (ForgetEnrichment.of V objA.val) := objA.property.1
      let : IsFibrant (ForgetEnrichment.of V objB.val) := objB.property.2
      exact hSimp.kanComplex_eHom (ForgetEnrichment.of V objA.val) (ForgetEnrichment.of V objB.val)
    let v (b : ULift.{u} Bool) : ((SSet.uliftFunctor.{u + 1, u}).obj
        (simplicialNerveFunctor.obj (family f))) _⦋0⦌ :=
      ULift.up ((coherentNerveVertexEquiv (family f)).symm b)
    let j : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialNerveFunctor.obj (family f)) ⟶
        nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})) := liftedSimplicialNerveMap ι
    have hv (b : ULift.{u} Bool) :
        j.app (op ⦋0⦌) (v b) =
          (simplicialNerveVertexEquiv (U (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})))).symm (f b) := by
      apply (simplicialNerveVertexEquiv (U (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})))).injective
      rw [Equiv.apply_symm_apply]
      have h := coherentNerveVertexEquiv_eval ((coherentNerveVertexEquiv (family f)).symm b)
      exact congrArg f (((coherentNerveVertexEquiv (family f)).apply_symm_apply b).symm.trans h).symm
    have hq : (simplicialNerveFunctor.obj (family f)).Quasicategory := nerveQuasicategory _
    have : ((SSet.uliftFunctor.{u + 1, u}).obj
        (simplicialNerveFunctor.obj (family f))).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 hq
    have hj : SimplicialMap.IsFullyFaithful j := by
      rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap]
      intro a b
      have := isIso_rightMappingSpaceMap_liftedSimplicialNerveMap (F := ι) a b
        (inferInstanceAs (IsIso (𝟙 _)))
      exact hasSimplicialHomotopyInverse_of_isIso _
    refine ⟨_, j, v ⟨true⟩, v ⟨false⟩, hv _, hv _, hj, ?_⟩
    let toKanU : EnrichedFunctor V (U (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}))) (KanDiagram Jᵒᵖ) :=
      { obj D := toKan.obj (ForgetEnrichment.to V D)
        map _ _ := 𝟙 _
        map_id _ := Category.comp_id _
        map_comp D E F := by
          change eComp V (ForgetEnrichment.to V D).val (ForgetEnrichment.to V E).val
            (ForgetEnrichment.to V F).val ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
          rw [id_tensorHom_id, Category.id_comp, Category.comp_id]
          rfl }
    let σ : EnrichedFunctor V (family f) (KanDiagram Jᵒᵖ) :=
      EnrichedFunctor.comp V ι toKanU
    have hσ : j ≫ ev = liftedSimplicialNerveMap σ ≫ evalMap Jᵒᵖ := by
      rw [← Category.assoc]
      refine congrArg (· ≫ evalMap Jᵒᵖ) ?_
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _
    rw [hσ]
    refine isFullyFaithful_eval σ (fun a b ↦ ?_) (fun a b ↦ ?_)
    · have : IsIso (σ.map a b) := inferInstanceAs (IsIso (𝟙 _ ≫ 𝟙 _))
      exact MorphismProperty.of_isIso simplicialGeometricWeakEquivalences _
    · exact IsDerivedHom.of_isCofDiagram (hCofD (ForgetEnrichment.to V (f a)))
        (hKan (ForgetEnrichment.to V (f b)))
  have hEvCat : SSet.categoricalEquivalences ev := by
    refine categoricalEquivalences_of_isFullyFaithful hFF ⟨fun y ↦ ?_⟩
    let z := HomotopyCategory.objEquiv y
    let F := functorSimplicialSetVertexEquiv _ _ z
    obtain ⟨G, hG, hFG⟩ := exists_strictKanDiagramNerve_areHomotopic F
    have : IsFibrant G := (isFibrant_iff_kanComplex G).2 hG
    let Q := CofibrantObject.HoCat.resolutionObj G
    let p : Q ⟶ G := CofibrantObject.HoCat.pResolutionObj G
    have hQKan : ∀ c, (Q.obj c).KanComplex := (isFibrant_iff_kanComplex Q).1 inferInstance
    have hp : IsPointwise p := (weakEquivalence_iff_isPointwise p).1 inferInstance
    let D : BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}) :=
      ⟨Q, (hCofIff Q).2 inferInstance, (hFibIff Q).2 inferInstance⟩
    have hQD : AreHomotopic F (strictKanDiagramNerve D.val (hKan D)) :=
      hFG.trans (areHomotopic_strictKanDiagramNerve_of_isPointwise p hQKan hG hp).symm
    obtain ⟨i⟩ := hQD.symm
    rw [Equiv.symm_apply_apply, ← hEvVertex D] at i
    exact ⟨HomotopyCategory.mk
      ((simplicialNerveVertexEquiv (U (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})))).symm
        (ForgetEnrichment.of V D)), ⟨i⟩⟩
  let eOpHom : functorSimplicialSet
      ((SSet.uliftFunctor.{u + 1, u}).obj (CategoryTheory.nerve Jᵒᵖ)) spaces.{u} ⟶
      printedPresheaves (CategoryTheory.nerve J) :=
    (pre ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso J).inv)).app spaces.{u}
  let eOpInv : printedPresheaves (CategoryTheory.nerve J) ⟶
      functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (CategoryTheory.nerve Jᵒᵖ))
        spaces.{u} :=
    (pre ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso J).hom)).app spaces.{u}
  let eOp : functorSimplicialSet
      ((SSet.uliftFunctor.{u + 1, u}).obj (CategoryTheory.nerve Jᵒᵖ)) spaces.{u} ≅
      printedPresheaves (CategoryTheory.nerve J) :=
    { hom := eOpHom
      inv := eOpInv
      hom_inv_id := by
        change (pre _).app spaces.{u} ≫ (pre _).app spaces.{u} = 𝟙 _
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← CategoryTheory.Functor.map_comp,
          Iso.hom_inv_id, CategoryTheory.Functor.map_id, MonoidalClosed.pre_id]
        rfl
      inv_hom_id := by
        change (pre _).app spaces.{u} ≫ (pre _).app spaces.{u} = 𝟙 _
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← CategoryTheory.Functor.map_comp,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id, MonoidalClosed.pre_id]
        rfl }
  have : IsIso eOp.hom := eOp.isIso_hom
  exact ⟨ev ≫ eOp.hom, SSet.categoricalEquivalences.comp_mem _ _ hEvCat
    (SSet.categoricalEquivalences.of_isIso eOp.hom)⟩

/-- For every small ordinary category `J`, the bifibrant coherent nerve of the projective
Kan–Quillen model category `Jᵒᵖ ⥤ SSet.{u}` is presentable (`IsPresentableQuasicategory`). -/
theorem isPresentableQuasicategory_projectivePresheafBifibrantNerve
    (J : Type u) [SmallCategory J] :
    letI := WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ
    letI := @transportModelToForgetEnrichment.{u, u + 1} (Jᵒᵖ ⥤ SSet.{u}) _
      (WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ)
      (projectiveKanQuillenModelCategory Jᵒᵖ)
    IsPresentableQuasicategory.{u, u + 1} (nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}))) := by
  let : EnrichedOrdinaryCategory V (Jᵒᵖ ⥤ SSet.{u}) :=
    WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ
  let : ModelCategory (Jᵒᵖ ⥤ SSet.{u}) := projectiveKanQuillenModelCategory Jᵒᵖ
  let : ModelCategory (U (Jᵒᵖ ⥤ SSet.{u})) :=
    transportModelToForgetEnrichment.{u, u + 1} (Jᵒᵖ ⥤ SSet.{u})
  have hSimp : IsSimplicialModelCategory.{u} (U (Jᵒᵖ ⥤ SSet.{u})) :=
    (exists_combinatorialSimplicialModel_of_smallDiagramLocalization J).2.2.1
  have : (nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}))).Quasicategory :=
    bifibrantNerve_quasicategory (Jᵒᵖ ⥤ SSet.{u}) hSimp
  have : (printedPresheaves (CategoryTheory.nerve J)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨f, hf⟩ := exists_categoricalEquivalence_projectivePresheafNerve_printedPresheaves J
  obtain ⟨g, hfg, hgf⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg : SSet.categoricalEquivalences g :=
    (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩
  exact (isPresentableQuasicategory_printedPresheaves (CategoryTheory.nerve J)).of_categoricalEquivalences hg

end OrdinaryPresheafModel

/-! ### Section 4: Presentability of combinatorial simplicial left Bousfield localizations -/

section BousfieldLocalizationPresentability

/-- Two edges with the same underlying 1-simplex represent the same homotopy-category morphism
up to endpoint `eqToHom` conjugations. -/
private theorem homMk_eq_of_edge_eq {X : SSet.{v}} [X.Quasicategory]
    {x₁ y₁ x₂ y₂ : X _⦋0⦌} (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂) (h : e₁.edge = e₂.edge) :
    ∃ (hx : x₁ = x₂) (hy : y₁ = y₂),
      HomotopyCategory.homMk e₁ =
        eqToHom (congrArg HomotopyCategory.mk hx) ≫ HomotopyCategory.homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
  have hx : x₁ = x₂ := e₁.src_eq.symm.trans (h ▸ e₂.src_eq)
  have hy : y₁ = y₂ := e₁.tgt_eq.symm.trans (h ▸ e₂.tgt_eq)
  subst hx hy
  obtain rfl : e₁ = e₂ := Edge.ext h
  exact ⟨rfl, rfl, by simp⟩

/-- Strict simplicial isomorphism between `bifibrantNerve (U B)` (`SimplicialNerve (BifibrantObject (U B))`)
and `nerve (BifibrantCategory B)` (`SimplicialNerve (U (BifibrantCategory B))`). -/
private def bifibrantNerveIsoNerveBifibrantCategory
    (B : Type v) [EnrichedCategory V B] [ModelCategory (U B)] :
    bifibrantNerve (U B) ≅ nerve (BifibrantCategory B) := by
  let toCat : EnrichedFunctor V (BifibrantObject (U B)) (U (BifibrantCategory B)) :=
    { obj X := ForgetEnrichment.of V ⟨ForgetEnrichment.to V X.obj, X.property⟩
      map _ _ := 𝟙 _
      map_id _ := Category.comp_id _
      map_comp _ _ _ := by
        change eComp V _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V _ _ _
        simp only [id_tensorHom_id, Category.id_comp, Category.comp_id] }
  let ofCat : EnrichedFunctor V (U (BifibrantCategory B)) (BifibrantObject (U B)) :=
    { obj X := ⟨ForgetEnrichment.of V (ForgetEnrichment.to V X).val, (ForgetEnrichment.to V X).property⟩
      map _ _ := 𝟙 _
      map_id _ := Category.comp_id _
      map_comp _ _ _ := by
        change eComp V _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V _ _ _
        simp only [id_tensorHom_id, Category.id_comp, Category.comp_id] }
  exact
    { hom :=
        { app _ := ↾fun s ↦ s.comp V toCat
          naturality _ _ _ := by
            apply ConcreteCategory.hom_ext; intro s
            exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _ }
      inv :=
        { app _ := ↾fun s ↦ s.comp V ofCat
          naturality _ _ _ := by
            apply ConcreteCategory.hom_ext; intro s
            exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _ }
      hom_inv_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
        exact EnrichedFunctor.ext V (fun _ ↦ rfl) (fun _ _ ↦ by
          change ((s.map _ _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ eqToHom _ = s.map _ _
          simp)
      inv_hom_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
        exact EnrichedFunctor.ext V (fun _ ↦ rfl) (fun _ _ ↦ by
          change ((s.map _ _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ eqToHom _ = s.map _ _
          simp) }

/-- Transporting an edge `e0` of `bifibrantNerve (U B)` along `bifibrantNerveIsoNerveBifibrantCategory B`
preserves the underlying morphism in `U B`. -/
private theorem bifibrantInclusion_homOfNerveEdge_map_isoN
    (B : Type v) [EnrichedCategory V B] [ModelCategory (U B)]
    {x y : (bifibrantNerve (U B)) _⦋0⦌} (e0 : Edge x y) :
    (bifibrantInclusion B).forget.map
      (homOfNerveEdge (C := U (BifibrantCategory B))
        (e0.map (bifibrantNerveIsoNerveBifibrantCategory B).hom)) =
    BifibrantNerve.morphism e0 := by
  obtain ⟨s, hs⟩ : ∃ s : (bifibrantNerve (U B)) _⦋1⦌, s = e0.edge := ⟨_, rfl⟩
  have hx : (bifibrantNerve (U B)).δ 1 s = x := hs ▸ e0.src_eq
  have hy : (bifibrantNerve (U B)).δ 0 s = y := hs ▸ e0.tgt_eq
  subst hx hy
  obtain rfl : e0 = Edge.mk' s := Edge.ext hs.symm
  let s' : EnrichedFunctor V (SimplicialThickening (ULift.{u} (Fin 2))) (BifibrantObject (U B)) := s
  let toCat : EnrichedFunctor V (BifibrantObject (U B)) (U (BifibrantCategory B)) :=
    { obj X := ForgetEnrichment.of V ⟨ForgetEnrichment.to V X.obj, X.property⟩
      map _ _ := 𝟙 _
      map_id _ := Category.comp_id _
      map_comp _ _ _ := by
        change eComp V _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V _ _ _
        simp only [id_tensorHom_id, Category.id_comp, Category.comp_id] }
  apply (eHomEquiv V).injective
  have hLHS : eHomEquiv V ((bifibrantInclusion B).forget.map
      (homOfNerveEdge (C := U (BifibrantCategory B))
        ((Edge.mk' s).map (bifibrantNerveIsoNerveBifibrantCategory B).hom))) =
      eHomEquiv V thickenedIntervalPath ≫ s'.map _ _ := by
    have hId : homOfNerveEdge (C := U (BifibrantCategory B))
        ((Edge.mk' s).map (bifibrantNerveIsoNerveBifibrantCategory B).hom) =
        simplicialNerveEdgeHom (C := U (BifibrantCategory B)) (s'.comp V toCat) :=
      (Category.id_comp _).trans (Category.comp_id _)
    rw [hId]
    change eHomEquiv V (C := U (BifibrantCategory B))
      (thickeningFunctorHom (C := U (BifibrantCategory B)) (s'.comp V toCat)
        thickenedIntervalPath) ≫ 𝟙 _ = _
    rw [Category.comp_id, eHomEquiv_thickeningFunctorHom (C := U (BifibrantCategory B))
      (s'.comp V toCat) thickenedIntervalPath]
    change eHomEquiv V thickenedIntervalPath ≫ (s'.map _ _ ≫ 𝟙 _) = _
    rw [Category.comp_id]
  have hRHS : eHomEquiv V (BifibrantNerve.morphism (Edge.mk' s)) =
      eHomEquiv V thickenedIntervalPath ≫ s'.map _ _ := by
    have hId : homOfNerveEdge (C := BifibrantObject (U B)) (Edge.mk' s) =
        simplicialNerveEdgeHom (C := BifibrantObject (U B)) s :=
      (Category.id_comp _).trans (Category.comp_id _)
    change eHomEquiv V (C := BifibrantObject (U B))
      (homOfNerveEdge (C := BifibrantObject (U B)) (Edge.mk' s)) = _
    rw [hId]
    exact eHomEquiv_thickeningFunctorHom (C := BifibrantObject (U B)) s' thickenedIntervalPath
  exact hLHS.trans hRHS.symm

set_option backward.isDefEq.respectTransparency false in
/-- **Presentability of combinatorial simplicial left Bousfield localizations.**
Let `B : Type (u + 1)` be a left proper combinatorial simplicial model category whose underlying
∞-category `N(B°)` is presentable, and let `loc` be any combinatorial simplicial left Bousfield
localization of `U B`. Then `N((WithModel B loc.model)°)` is presentable (both
`IsPresentableQuasicategory` and literal `IsIndAccessible ∧ AdmitsSmallColimits`). -/
theorem isPresentableQuasicategory_bousfieldLocalization_bifibrantNerve
    (B : Type (u + 1)) [EnrichedCategory V B] [origB : ModelCategory (U B)]
    (hLP : IsLeftProper (U B))
    (hSimp : IsSimplicialModelCategory.{u} (U B))
    (hPresB : IsPresentableQuasicategory.{u, u + 1} (nerve (BifibrantCategory B)))
    (loc : LeftBousfieldLocalization (U B))
    (hCombM : IsCombinatorialModelCategory.{u} (U (WithModel B loc.model)))
    (hSimpM : IsSimplicialModelCategory.{u} (U (WithModel B loc.model))) :
    IsPresentableQuasicategory.{u, u + 1} (nerve (BifibrantCategory (WithModel B loc.model))) := by
  obtain ⟨T, hT⟩ := id hSimp
  have : (nerve (BifibrantCategory B)).Quasicategory := bifibrantNerve_quasicategory B hSimp
  have : (nerve (BifibrantCategory (WithModel B loc.model))).Quasicategory :=
    bifibrantNerve_quasicategory (WithModel B loc.model) hSimpM
  have : (bifibrantNerve (U B)).Quasicategory := BifibrantNerve.quasicategory hSimp
  -- Step 1: Small generating class `S` for `loc.model` via HTT A.3.7.4.
  obtain ⟨-, Jloc, -, hJlocSmall, -, -, -, hJloc⟩ := hCombM.exists_generators
  let S : MorphismProperty (U B) := Jloc
  have hSsmall : IsSmall.{u} S := hJlocSmall
  have hSrlp : S.rlp = loc.model.categoryWithFibrations.fibrations := hJloc
  have hBous : IsBousfieldLocalization origB loc.model :=
    ⟨loc.cofibrations_eq, loc.weakEquivalences_le⟩
  have hSw : bousfieldWeakEquivalences T hT S = modelWeakEquivalences loc.model :=
    bousfieldWeakEquivalences_eq_of_generatingTrivialCofibrations T hT hLP hBous hSrlp
  let : Small.{u} S.toSet := hSsmall.small_toSet
  -- Step 2: Transport `L ⊣ R` to `bifibrantNerve (U B)` via the strict isomorphism `isoN`.
  obtain ⟨L₀, R₀, hAdj₀, hRFF₀, -, hInvL₀, -, hEssR₀, -, -⟩ :=
    exists_bousfieldNerveLocalization B loc hSimp hSimpM
  let isoN := bifibrantNerveIsoNerveBifibrantCategory B
  have hPresBN : IsPresentableQuasicategory.{u, u + 1} (bifibrantNerve (U B)) :=
    hPresB.of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso isoN.inv)
  let L : bifibrantNerve (U B) ⟶ nerve (BifibrantCategory (WithModel B loc.model)) :=
    isoN.hom ≫ L₀
  let R : nerve (BifibrantCategory (WithModel B loc.model)) ⟶ bifibrantNerve (U B) :=
    R₀ ≫ isoN.inv
  have hIsoAdj : IsQuasicategoryLeftAdjoint isoN.hom isoN.inv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [Iso.hom_inv_id]; exact .refl _) (by rw [Iso.inv_hom_id]; exact .refl _)
  have hAdj : IsQuasicategoryLeftAdjoint L R :=
    isQuasicategoryLeftAdjoint_comp isoN.hom L₀ isoN.inv R₀ hIsoAdj hAdj₀
  have hRFF : SimplicialMap.IsFullyFaithful R :=
    hRFF₀.comp ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso isoN.inv)).1
  have hLocEndo : IsLocalizationEndofunctor (L ≫ R) :=
    ⟨_, inferInstance, L, R, hAdj, hRFF, NaturallyEquivalent.refl _⟩
  -- Step 3: Lift each `a ∈ S` to an edge in `bifibrantNerve (U B)` via `BifibrantNerve.toLocalization`.
  let Φ := BifibrantNerve.toLocalization hSimp
  let Q := (weakEquivalences (U B)).Q
  let idx := Shrink.{u} S.toSet
  let chosenEdge (a : idx) :=
    (exists_edge_simplicialNerve (Φ.inv.map (Q.map ((equivShrink S.toSet).symm a).1.hom))).choose
  let edgeOf (a : idx) : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve (U B) :=
    SSet.yonedaEquiv.symm (chosenEdge a).edge
  have hDerivedIff (a : idx) (Z : U B) [IsFibrant Z] :
      IsIso ((derivedMappingInto T hT Z).map
        (Q.map (BifibrantNerve.morphism (Edge.mk' (SSet.yonedaEquiv (edgeOf a))))).op) ↔
      IsIso ((derivedMappingInto T hT Z).map
        (Q.map ((equivShrink S.toSet).symm a).1.hom).op) := by
    let ar := (equivShrink S.toSet).symm a
    let e := chosenEdge a
    have he : HomotopyCategory.homMk e = Φ.inv.map (Q.map ar.1.hom) :=
      (exists_edge_simplicialNerve (Φ.inv.map (Q.map ar.1.hom))).choose_spec
    let e' := Edge.mk' (SSet.yonedaEquiv (edgeOf a))
    have heqEdge : e'.edge = e.edge := Equiv.apply_symm_apply SSet.yonedaEquiv e.edge
    obtain ⟨hSrc, hTgt, hHomEq⟩ := homMk_eq_of_edge_eq e' e heqEdge
    have hQeq : Q.map (BifibrantNerve.morphism e') =
        Φ.map (eqToHom (congrArg HomotopyCategory.mk hSrc)) ≫
        Φ.map (HomotopyCategory.homMk e) ≫
        Φ.map (eqToHom (congrArg HomotopyCategory.mk hTgt.symm)) := by
      rw [← BifibrantNerve.toLocalization_map_homMk hSimp e', hHomEq, Φ.map_comp, Φ.map_comp]
    have hIsoMid : IsIso ((derivedMappingInto T hT Z).map (Φ.map (HomotopyCategory.homMk e)).op) ↔
        IsIso ((derivedMappingInto T hT Z).map (Q.map ar.1.hom).op) := by
      have h1 : Φ.map (HomotopyCategory.homMk e) =
          Φ.map (Φ.inv.map (Q.map ar.1.hom)) := congrArg Φ.map he
      rw [h1]
      exact NatIso.isIso_map_iff (Functor.isoWhiskerRight
        (NatIso.op Φ.asEquivalence.counitIso.symm) (derivedMappingInto T hT Z))
        (Q.map ar.1.hom).op
    have hMapComp : (derivedMappingInto T hT Z).map (Q.map (BifibrantNerve.morphism e')).op =
        (derivedMappingInto T hT Z).map (Φ.map (eqToHom (congrArg HomotopyCategory.mk hTgt.symm))).op ≫
        (derivedMappingInto T hT Z).map (Φ.map (HomotopyCategory.homMk e)).op ≫
        (derivedMappingInto T hT Z).map (Φ.map (eqToHom (congrArg HomotopyCategory.mk hSrc))).op := by
      rw [hQeq, CategoryTheory.op_comp, CategoryTheory.op_comp,
        (derivedMappingInto T hT Z).map_comp, (derivedMappingInto T hT Z).map_comp,
        Category.assoc]
    rw [hMapComp]
    have : IsIso ((derivedMappingInto T hT Z).map
        (Φ.map (eqToHom (congrArg HomotopyCategory.mk hSrc))).op) := inferInstance
    have : IsIso ((derivedMappingInto T hT Z).map
        (Φ.map (eqToHom (congrArg HomotopyCategory.mk hTgt.symm))).op) := inferInstance
    rw [isIso_comp_left_iff, isIso_comp_right_iff]
    exact hIsoMid
  let E : Set ((Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve (U B)) := Set.range edgeOf
  have hSmallE : Small.{u} E := small_range edgeOf
  -- Step 4: Every edge in `E` is inverted by `L ≫ R`.
  have hEsub : E ⊆ invertedArrows (L ≫ R) := by
    rintro _ ⟨a, rfl⟩
    let e0 := Edge.mk' (SSet.yonedaEquiv (edgeOf a))
    have hMloc : modelWeakEquivalences loc.model (BifibrantNerve.morphism e0) := by
      rw [← hSw]
      intro Z _ hZ
      exact (hDerivedIff a Z).2
        (le_bousfieldWeakEquivalences T hT S _ ((equivShrink S.toSet).symm a).2 Z hZ)
    let eN := e0.map isoN.hom
    have hIsoL : IsIso (HomotopyCategory.homMk (e0.map L)) := by
      have hMapEq : e0.map L = eN.map L₀ := rfl
      rw [hMapEq, hInvL₀ eN]
      have hSame : (bifibrantInclusion B).forget.map (homOfNerveEdge eN) =
          BifibrantNerve.morphism e0 :=
        bifibrantInclusion_homOfNerveEdge_map_isoN B e0
      change modelWeakEquivalences loc.model ((bifibrantInclusion B).forget.map (homOfNerveEdge eN))
      rwa [hSame]
    have hLR : IsIso (HomotopyCategory.homMk (e0.map (L ≫ R))) := by
      have hcomp : HomotopyCategory.homMk (e0.map (L ≫ R)) =
          (mapHomotopyCategory R).map (HomotopyCategory.homMk (e0.map L)) := by
        rw [mapHomotopyCategory_map_homMk]; rfl
      rw [hcomp]
      exact (mapHomotopyCategory R).map_isIso _
    have hEdgeEq : (Edge.mk' (SSet.yonedaEquiv (edgeOf a ≫ L ≫ R))).edge =
        (e0.map (L ≫ R)).edge := SSet.yonedaEquiv_comp (edgeOf a) (L ≫ R)
    obtain ⟨h1, h2, hHom⟩ :=
      homMk_eq_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (edgeOf a ≫ L ≫ R))) (e0.map (L ≫ R)) hEdgeEq
    have hIsoMk : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (edgeOf a ≫ L ≫ R)))) := by
      rw [hHom]
      infer_instance
    exact (isIso_homMk_iff_nonempty_invStruct _).1 hIsoMk
  -- Step 5: Every `E`-local object is `invertedArrows (L ≫ R)`-local.
  have hEloc : ∀ z, LocalEquivalences.IsLocal E z →
      LocalEquivalences.IsLocal (invertedArrows (L ≫ R)) z := by
    intro z hz
    have hz' : LocalizationLeftAdjoints.IsLocal edgeOf z :=
      (isSLocalObject_range_iff_localizationLeftAdjoints edgeOf z).1 hz
    have hMapLoc : IsFibrantMappingLocal T hT
        (bousfieldGenerators (BifibrantNerve.underlyingMaps edgeOf))
        (BifibrantNerve.object z) :=
      (BifibrantNerve.isLocal_iff_isFibrantMappingLocal T hT edgeOf z).1 hz'
    have hSLoc : IsFibrantMappingLocal T hT (bousfieldGenerators S) (BifibrantNerve.object z) := by
      rw [isFibrantMappingLocal_bousfieldGenerators_iff]
      intro X Y f hf
      let a : idx := equivShrink S.toSet ⟨Arrow.mk f, hf⟩
      have hEa : IsIso ((derivedMappingInto T hT (BifibrantNerve.object z)).map
          (Q.map (BifibrantNerve.morphism (Edge.mk' (SSet.yonedaEquiv (edgeOf a))))).op) :=
        (isFibrantMappingLocal_bousfieldGenerators_iff T hT _ _).1 hMapLoc _
          (MorphismProperty.ofHoms.mk a)
      have hRes := (hDerivedIff a (BifibrantNerve.object z)).1 hEa
      have hEq : (equivShrink S.toSet).symm a = ⟨Arrow.mk f, hf⟩ :=
        Equiv.symm_apply_apply (equivShrink S.toSet) ⟨Arrow.mk f, hf⟩
      rw [hEq] at hRes
      exact hRes
    have hZfibLoc : modelIsFibrant loc.model (BifibrantNerve.object z) := by
      have hLocFib : loc.model.categoryWithFibrations.fibrations
          (terminal.from (BifibrantNerve.object z)) :=
        (isFibrantMappingLocal_iff_localized_fibrant T hT hLP hBous hSrlp
          (BifibrantNerve.object z) inferInstance).1 hSLoc
      let : ModelCategory (U B) := loc.model
      exact ⟨hLocFib⟩
    have hInEss₀ : essentialImageProperty R₀
        (HomotopyCategory.mk (isoN.hom.app (op ⦋0⦌) z)) := by
      rw [hEssR₀]
      exact ⟨BifibrantNerve.object z, hZfibLoc, ⟨Iso.refl _⟩⟩
    have hInEss : essentialImageProperty R (HomotopyCategory.mk z) := by
      obtain ⟨w, ⟨ew⟩⟩ := hInEss₀
      refine ⟨w, ⟨(mapHomotopyCategory isoN.inv).mapIso ew ≪≫ eqToIso ?_⟩⟩
      change HomotopyCategory.mk ((isoN.hom ≫ isoN.inv).app (op ⦋0⦌) z) = HomotopyCategory.mk z
      rw [Iso.hom_inv_id]; rfl
    rw [IsLocalizationEndofunctor.isLocal_invertedArrows_iff hLocEndo]
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 hAdj
    rwa [essentialImageProperty_comp_eq_of_adjoint hRFF η hη]
  -- Step 6: Apply HTT 5.5.4.2(3) and HTT 5.5.1.6.
  have hIndBN : IsIndAccessible.{u} (bifibrantNerve (U B)) :=
    (isPresentableQuasicategory_iff_isIndAccessible.1 hPresBN).1
  have hTfae32 : (∃ S₀ : Set ((Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve (U B)),
      S₀ ⊆ invertedArrows (L ≫ R) ∧ Small.{u} S₀ ∧
        ∀ z, LocalEquivalences.IsLocal S₀ z →
          LocalEquivalences.IsLocal (invertedArrows (L ≫ R)) z) ↔
      (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L ≫ R) κ) :=
    (IsLocalizationEndofunctor.isIndAccessible_tfae hLocEndo hIndBN).out 3 2
  have hAccL : ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L ≫ R) κ :=
    hTfae32.1 ⟨E, hEsub, hSmallE, hEloc⟩
  exact isPresentableQuasicategory_iff_isIndAccessible.2
    (isIndAccessible_and_admitsSmallColimits_of_isLocalization hAdj hRFF
      (isPresentableQuasicategory_iff_isIndAccessible.1 hPresBN) (Or.inr hAccL))

end BousfieldLocalizationPresentability

/-! ### Section 5: Unconditional `(2) ⇒ (1)` of HTT Proposition A.3.7.6 -/

section UnconditionalModelToPresentable

/-- **HTT Proposition A.3.7.6, unconditional `(2) ⇒ (1)` (`IsPresentableQuasicategory`).**
For every combinatorial simplicial model category `A : Type (u + 1)` enriched in `SSet.{u}`,
the underlying ∞-category `N(A°) = nerve (BifibrantCategory A)` is presentable. -/
theorem isPresentableQuasicategory_bifibrantNerve_of_combinatorialSimplicial
    (A : Type (u + 1)) [EnrichedCategory V A] [ModelCategory (U A)]
    (hComb : IsCombinatorialModelCategory.{u} (U A))
    (hSimp : IsSimplicialModelCategory.{u} (U A)) :
    IsPresentableQuasicategory.{u, u + 1} (nerve (BifibrantCategory A)) := by
  have : (nerve (BifibrantCategory A)).Quasicategory := bifibrantNerve_quasicategory A hSimp
  obtain ⟨C, sC, loc, hCombM, hSimpM, -, f, hf⟩ :=
    exists_simplicialDuggerEquivalence_of_combinatorialSimplicial A hComb hSimp
  let : SmallCategory C := sC
  let : EnrichedOrdinaryCategory V (Cᵒᵖ ⥤ SSet.{u}) :=
    Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := projectiveKanQuillenModelCategory Cᵒᵖ
  let : ModelCategory (U (Cᵒᵖ ⥤ SSet.{u})) :=
    transportModelToForgetEnrichment.{u, u + 1} (Cᵒᵖ ⥤ SSet.{u})
  obtain ⟨-, hLC, hSimpC, -⟩ := exists_combinatorialSimplicialModel_of_smallDiagramLocalization C
  have hPresC : IsPresentableQuasicategory.{u, u + 1} (nerve (BifibrantCategory (Cᵒᵖ ⥤ SSet.{u}))) :=
    isPresentableQuasicategory_projectivePresheafBifibrantNerve C
  have hPresM : IsPresentableQuasicategory.{u, u + 1}
      (nerve (BifibrantCategory (WithModel (Cᵒᵖ ⥤ SSet.{u}) loc.model))) :=
    isPresentableQuasicategory_bousfieldLocalization_bifibrantNerve (Cᵒᵖ ⥤ SSet.{u})
      hLC hSimpC hPresC loc hCombM hSimpM
  have : (nerve (BifibrantCategory (WithModel (Cᵒᵖ ⥤ SSet.{u}) loc.model))).Quasicategory :=
    bifibrantNerve_quasicategory (WithModel (Cᵒᵖ ⥤ SSet.{u}) loc.model) hSimpM
  let eM := uliftFunctorSelfIso.{u + 1}
    (nerve (BifibrantCategory (WithModel (Cᵒᵖ ⥤ SSet.{u}) loc.model)))
  let eA := uliftFunctorSelfIso.{u + 1} (nerve (BifibrantCategory A))
  have hf' : SSet.categoricalEquivalences (eM.inv ≫ f ≫ eA.hom) :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso eM.inv)
      (SSet.categoricalEquivalences.comp_mem _ _ hf (SSet.categoricalEquivalences.of_isIso eA.hom))
  exact hPresM.of_categoricalEquivalences hf'

/-- **HTT Proposition A.3.7.6, unconditional `(2) ⇒ (1)` (literal HTT Def. 5.4.2.1 / 5.5.0.1).**
For every combinatorial simplicial model category `A : Type (u + 1)` enriched in `SSet.{u}`,
`N(A°)` is accessible in the literal `Ind_κ` sense and admits all `u`-small colimits. -/
theorem isIndAccessible_and_admitsSmallColimits_bifibrantNerve_of_combinatorialSimplicial
    (A : Type (u + 1)) [EnrichedCategory V A] [ModelCategory (U A)]
    (hComb : IsCombinatorialModelCategory.{u} (U A))
    (hSimp : IsSimplicialModelCategory.{u} (U A)) :
    IsIndAccessible.{u} (nerve (BifibrantCategory A)) ∧
      PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (nerve (BifibrantCategory A)) := by
  have : (nerve (BifibrantCategory A)).Quasicategory := bifibrantNerve_quasicategory A hSimp
  exact isPresentableQuasicategory_iff_isIndAccessible.1
    (isPresentableQuasicategory_bifibrantNerve_of_combinatorialSimplicial A hComb hSimp)

/-- **HTT Proposition A.3.7.6, unconditional `(2) ⇒ (1)` for any ∞-category `𝒞 ≃ N(A°)`.**
If an ∞-category `𝒞 : SSet.{u + 1}` admits a categorical equivalence `𝒞 ⟶ N(A°)` for some
combinatorial simplicial model category `A : Type (u + 1)`, then `𝒞` is presentable (both
`IsPresentableQuasicategory` and literal `IsIndAccessible ∧ AdmitsSmallColimits`). -/
theorem isPresentableQuasicategory_of_combinatorialSimplicialModel
    {𝒞 : SSet.{u + 1}} [𝒞.Quasicategory]
    (A : Type (u + 1)) [EnrichedCategory V A] [ModelCategory (U A)]
    (hComb : IsCombinatorialModelCategory.{u} (U A))
    (hSimp : IsSimplicialModelCategory.{u} (U A))
    {e : 𝒞 ⟶ nerve (BifibrantCategory A)} (he : SSet.categoricalEquivalences e) :
    IsIndAccessible.{u} 𝒞 ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} 𝒞 := by
  have : (nerve (BifibrantCategory A)).Quasicategory := bifibrantNerve_quasicategory A hSimp
  obtain ⟨g, heg, hge⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 he
  have hg : SSet.categoricalEquivalences g :=
    (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨e, hge, heg⟩
  exact isPresentableQuasicategory_iff_isIndAccessible.1
    ((isPresentableQuasicategory_bifibrantNerve_of_combinatorialSimplicial A hComb hSimp).of_categoricalEquivalences hg)

end UnconditionalModelToPresentable

/-! ### Section 6: Sharp `(1) ⇒ (2)` reduction and ordinary-base equivalence -/

section PresentableToModelReduction

/-- **Unconditional `(1) ⇒ (2)` reduction (HTT 5.5.1.1 + 5.5.4.2(3)).**
Every presentable ∞-category `𝒞 : SSet.{u + 1}` (under literal `IsIndAccessible ∧ AdmitsSmallColimits`)
is categorically equivalent to the reflective full subcategory `S₀⁻¹ printedPresheaves A` of
`S₀`-local objects in `printedPresheaves A` for a small quasicategory `A : SSet.{u}` and a
`u`-small set `S₀` of edges in `printedPresheaves A`. -/
theorem exists_smallEdgeSet_presheafLocalization_of_isPresentable
    {𝒞 : SSet.{u + 1}} [𝒞.Quasicategory]
    (h𝒞 : IsIndAccessible.{u} 𝒞 ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} 𝒞) :
    ∃ (A : SSet.{u}) (_ : A.Quasicategory)
      (S₀ : Set ((Δ[1] : SSet.{u + 1}) ⟶ printedPresheaves A)) (_ : Small.{u} S₀)
      (e : 𝒞 ⟶ (localObjectsSubcategory S₀ : SSet.{u + 1})),
      SSet.categoricalEquivalences e := by
  have hP𝒞 : IsPresentableQuasicategory.{u, u + 1} 𝒞 :=
    isPresentableQuasicategory_iff_isIndAccessible.2 h𝒞
  obtain ⟨A, hAq, L, R, hAdj, hRFF, -⟩ :=
    ElementaryToposCartesianClosed.exists_presheafLocalization_of_isPresentable hP𝒞
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hLocEndo : IsLocalizationEndofunctor (L ≫ R) :=
    ⟨𝒞, inferInstance, L, R, hAdj, hRFF, NaturallyEquivalent.refl _⟩
  have hIndP : IsIndAccessible.{u} (printedPresheaves A) :=
    (isPresentableQuasicategory_iff_isIndAccessible.1
      (isPresentableQuasicategory_printedPresheaves A)).1
  have hTfae23 : (∃ (D : SSet.{u + 1}) (_ : D.Quasicategory) (f : printedPresheaves A ⟶ D)
      (g : D ⟶ printedPresheaves A), IsQuasicategoryLeftAdjoint f g ∧
        SimplicialMap.IsFullyFaithful g ∧ IsIndAccessible.{u} D ∧
        NaturallyEquivalent (f ≫ g) (L ≫ R)) ↔
      (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L ≫ R) κ) :=
    (isIndAccessible_essentialImageSubcategory_tfae hIndP (L ≫ R) hLocEndo).out 2 3
  have hAccLR : ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L ≫ R) κ :=
    hTfae23.1 ⟨𝒞, inferInstance, L, R, hAdj, hRFF, h𝒞.1, NaturallyEquivalent.refl _⟩
  have hS₀Ex : ∃ S₀ : Set ((Δ[1] : SSet.{u + 1}) ⟶ printedPresheaves A),
      S₀ ⊆ invertedArrows (L ≫ R) ∧ Small.{u} S₀ ∧
        ∀ z, LocalEquivalences.IsLocal S₀ z →
          LocalEquivalences.IsLocal (invertedArrows (L ≫ R)) z :=
    ((IsLocalizationEndofunctor.isIndAccessible_tfae hLocEndo hIndP).out 2 3).1 hAccLR
  obtain ⟨S₀, hS₀sub, hS₀small, hS₀loc⟩ := hS₀Ex
  have hPropEq : essentialImageProperty (L ≫ R) = localObjectProperty S₀ := by
    ext x
    induction x using HomotopyCategory.rec with | mk z =>
    change essentialImageProperty (L ≫ R) (HomotopyCategory.mk z) ↔
      LocalEquivalences.IsLocal S₀ z
    rw [← IsLocalizationEndofunctor.isLocal_invertedArrows_iff hLocEndo]
    exact ⟨fun hz ↦ by
      rw [LocalEquivalences.isLocal_iff_nativePrecomposition] at hz ⊢
      exact fun f hf ↦ hz f (hS₀sub hf), hS₀loc z⟩
  have hSubEq : essentialImageProperty R = essentialImageProperty (L ≫ R) := by
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 hAdj
    exact (essentialImageProperty_comp_eq_of_adjoint hRFF η hη).symm
  let eSub : (fullSubcategory (printedPresheaves A) (essentialImageProperty R) : SSet.{u + 1}) ≅
      (localObjectsSubcategory S₀ : SSet.{u + 1}) :=
    eqToIso (congrArg (fun P ↦ (fullSubcategory (printedPresheaves A) P : SSet.{u + 1}))
      (hSubEq.trans hPropEq))
  exact ⟨A, hAq, S₀, hS₀small, toEssentialImage R ≫ eSub.hom,
    SSet.categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_toEssentialImage hRFF)
      (SSet.categoricalEquivalences.of_isIso eSub.hom)⟩

/-- **Unconditional `(1) ⇒ (2)` for ordinary-base presheaf localizations.**
Let `J : Type u` be any small ordinary category and let `𝒞 : SSet.{u + 1}` be a presentable
∞-category admitting a reflective localization `L : printedPresheaves (nerve J) ⇄ 𝒞 : R`
(`R` fully faithful). Then there exists a left proper combinatorial simplicial left Bousfield
localization `loc` of the projective Kan–Quillen model category `Jᵒᵖ ⥤ SSet.{u}` such that
`𝒞` is categorically equivalent to `N((WithModel (Jᵒᵖ ⥤ SSet.{u}) loc.model)°)`. -/
theorem exists_combinatorialSimplicialModel_of_presentable_ordinaryPresheafLocalization
    (J : Type u) [SmallCategory J] {𝒞 : SSet.{u + 1}} [𝒞.Quasicategory]
    (h𝒞 : IsIndAccessible.{u} 𝒞 ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} 𝒞)
    {L : printedPresheaves (CategoryTheory.nerve J) ⟶ 𝒞}
    {R : 𝒞 ⟶ printedPresheaves (CategoryTheory.nerve J)}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hRFF : SimplicialMap.IsFullyFaithful R) :
    letI := WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ
    letI := @transportModelToForgetEnrichment.{u, u + 1} (Jᵒᵖ ⥤ SSet.{u}) _
      (WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ)
      (projectiveKanQuillenModelCategory Jᵒᵖ)
    ∃ loc : LeftBousfieldLocalization (U (Jᵒᵖ ⥤ SSet.{u})),
      IsCombinatorialModelCategory.{u} (U (WithModel (Jᵒᵖ ⥤ SSet.{u}) loc.model)) ∧
      IsSimplicialModelCategory.{u} (U (WithModel (Jᵒᵖ ⥤ SSet.{u}) loc.model)) ∧
      IsLeftProper (U (WithModel (Jᵒᵖ ⥤ SSet.{u}) loc.model)) ∧
      ∃ f : 𝒞 ⟶ nerve (BifibrantCategory (WithModel (Jᵒᵖ ⥤ SSet.{u}) loc.model)),
        SSet.categoricalEquivalences f := by
  let : EnrichedOrdinaryCategory V (Jᵒᵖ ⥤ SSet.{u}) :=
    WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ
  let : ModelCategory (Jᵒᵖ ⥤ SSet.{u}) := projectiveKanQuillenModelCategory Jᵒᵖ
  let : ModelCategory (U (Jᵒᵖ ⥤ SSet.{u})) :=
    transportModelToForgetEnrichment.{u, u + 1} (Jᵒᵖ ⥤ SSet.{u})
  obtain ⟨hComb, hLP, hSimp, hLocOfEdge⟩ :=
    exists_combinatorialSimplicialModel_of_smallDiagramLocalization J
  have : (nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}))).Quasicategory :=
    bifibrantNerve_quasicategory (Jᵒᵖ ⥤ SSet.{u}) hSimp
  have : (bifibrantNerve (U (Jᵒᵖ ⥤ SSet.{u}))).Quasicategory :=
    BifibrantNerve.quasicategory hSimp
  have : (printedPresheaves (CategoryTheory.nerve J)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  -- Transport `L ⊣ R` onto `bifibrantNerve (U (Jᵒᵖ ⥤ SSet.{u}))` via `isoN` and `N((Jᵒᵖ ⥤ SSet)°) ≃ P(N(J))`.
  let isoN := bifibrantNerveIsoNerveBifibrantCategory (Jᵒᵖ ⥤ SSet.{u})
  obtain ⟨p, hp⟩ := exists_categoricalEquivalence_projectivePresheafNerve_printedPresheaves J
  obtain ⟨q, hpq, hqp⟩ := (SSet.categoricalEquivalences_iff_exists_inverse p).1 hp
  have hpqH : AreHomotopic (p ≫ q) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hpq
  have hqpH : AreHomotopic (q ≫ p) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hqp
  have hpAdj : IsQuasicategoryLeftAdjoint p q :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id hpqH hqpH
  have hIsoAdj : IsQuasicategoryLeftAdjoint isoN.hom isoN.inv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [Iso.hom_inv_id]; exact .refl _) (by rw [Iso.inv_hom_id]; exact .refl _)
  have hqFF : SimplicialMap.IsFullyFaithful q :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences q
        ((SSet.categoricalEquivalences_iff_exists_inverse q).2 ⟨p, hqp, hpq⟩))).1
  have hIsoInvFF : SimplicialMap.IsFullyFaithful isoN.inv :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso isoN.inv)).1
  have hAdjN : IsQuasicategoryLeftAdjoint (p ≫ L) (R ≫ q) :=
    isQuasicategoryLeftAdjoint_comp p L q R hpAdj hAdj
  have hRFFN : SimplicialMap.IsFullyFaithful (R ≫ q) := hRFF.comp hqFF
  let L' : bifibrantNerve (U (Jᵒᵖ ⥤ SSet.{u})) ⟶ 𝒞 := isoN.hom ≫ p ≫ L
  let R' : 𝒞 ⟶ bifibrantNerve (U (Jᵒᵖ ⥤ SSet.{u})) := (R ≫ q) ≫ isoN.inv
  have hAdj' : IsQuasicategoryLeftAdjoint L' R' :=
    isQuasicategoryLeftAdjoint_comp isoN.hom (p ≫ L) isoN.inv (R ≫ q) hIsoAdj hAdjN
  have hRFF' : SimplicialMap.IsFullyFaithful R' := hRFFN.comp hIsoInvFF
  have hLocEndo : IsLocalizationEndofunctor (L' ≫ R') :=
    ⟨𝒞, inferInstance, L', R', hAdj', hRFF', NaturallyEquivalent.refl _⟩
  have hPresBN : IsPresentableQuasicategory.{u, u + 1} (bifibrantNerve (U (Jᵒᵖ ⥤ SSet.{u}))) :=
    (isPresentableQuasicategory_projectivePresheafBifibrantNerve J).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso isoN.inv)
  have hIndN : IsIndAccessible.{u} (bifibrantNerve (U (Jᵒᵖ ⥤ SSet.{u}))) :=
    (isPresentableQuasicategory_iff_isIndAccessible.1 hPresBN).1
  have hTfae23 : (∃ (D : SSet.{u + 1}) (_ : D.Quasicategory)
      (f : bifibrantNerve (U (Jᵒᵖ ⥤ SSet.{u})) ⟶ D)
      (g : D ⟶ bifibrantNerve (U (Jᵒᵖ ⥤ SSet.{u}))),
      IsQuasicategoryLeftAdjoint f g ∧ SimplicialMap.IsFullyFaithful g ∧
        IsIndAccessible.{u} D ∧ NaturallyEquivalent (f ≫ g) (L' ≫ R')) ↔
      (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L' ≫ R') κ) :=
    (isIndAccessible_essentialImageSubcategory_tfae hIndN _ hLocEndo).out 2 3
  have hAcc : ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L' ≫ R') κ :=
    hTfae23.1 ⟨𝒞, inferInstance, L', R', hAdj', hRFF', h𝒞.1, NaturallyEquivalent.refl _⟩
  have hS₀Ex : ∃ S₀ : Set ((Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve (U (Jᵒᵖ ⥤ SSet.{u}))),
      S₀ ⊆ invertedArrows (L' ≫ R') ∧ Small.{u} S₀ ∧
        ∀ z, LocalEquivalences.IsLocal S₀ z →
          LocalEquivalences.IsLocal (invertedArrows (L' ≫ R')) z :=
    ((IsLocalizationEndofunctor.isIndAccessible_tfae hLocEndo hIndN).out 2 3).1 hAcc
  obtain ⟨S₀, hS₀sub, hS₀small, hS₀loc⟩ := hS₀Ex
  -- Image `E` of `S₀` in `nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}))` via `isoN.hom`.
  let E : Set ((Δ[1] : SSet.{u + 1}) ⟶ nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}))) :=
    Set.range (fun s : S₀ ↦ s.1 ≫ isoN.hom)
  let : Small.{u} E := small_range (fun s : S₀ ↦ s.1 ≫ isoN.hom)
  let T := transportTensorCotensorToForgetEnrichment.{u, u + 1} (Jᵒᵖ ⥤ SSet.{u})
    (Dugger.projectivePresheafTensorCotensor Jᵒᵖ)
  have hT : T.IsModelCompatible :=
    transportTensorCotensorToForgetEnrichment_isModelCompatible (Jᵒᵖ ⥤ SSet.{u})
      (Dugger.projectivePresheafTensorCotensor Jᵒᵖ)
      (Dugger.projectivePresheafTensorCotensor_isModelCompatible Jᵒᵖ)
  obtain ⟨loc, hCombM, hSimpM, hLM, ⟨isoLoc⟩, -⟩ := hLocOfEdge E
  -- Identify `edgeMorphismProperty E` with `BifibrantNerve.underlyingMaps (Subtype.val : S₀ → _)`.
  have hMapsEq : edgeMorphismProperty (A := Jᵒᵖ ⥤ SSet.{u}) E =
      BifibrantNerve.underlyingMaps (fun s : S₀ ↦ s.1) := by
    have hArrowEdgeEq {x₁ y₁ x₂ y₂ : (nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}))) _⦋0⦌}
        (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂) (h : e₁.edge = e₂.edge) :
        Arrow.mk (homOfNerveEdge (C := U (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}))) e₁) =
          Arrow.mk (homOfNerveEdge (C := U (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}))) e₂) := by
      have hx : x₁ = x₂ := e₁.src_eq.symm.trans (h ▸ e₂.src_eq)
      have hy : y₁ = y₂ := e₁.tgt_eq.symm.trans (h ▸ e₂.tgt_eq)
      subst hx hy
      obtain rfl : e₁ = e₂ := Edge.ext h
      rfl
    have hArrowEq (s : S₀) :
        Arrow.mk (edgeUnderlyingHom (A := Jᵒᵖ ⥤ SSet.{u}) (s.1 ≫ isoN.hom)) =
          Arrow.mk (BifibrantNerve.morphism (Edge.mk' (SSet.yonedaEquiv s.1))) := by
      let e0 := Edge.mk' (SSet.yonedaEquiv s.1)
      let eN := edgeOfSimplicialMap (s.1 ≫ isoN.hom)
      have hEdge : eN.edge = (e0.map isoN.hom).edge := SSet.yonedaEquiv_comp s.1 isoN.hom
      have hHomEq := hArrowEdgeEq eN (e0.map isoN.hom) hEdge
      have hApply := congrArg ((bifibrantInclusion (Jᵒᵖ ⥤ SSet.{u})).forget.mapArrow.obj) hHomEq
      refine hApply.trans ?_
      change Arrow.mk ((bifibrantInclusion (Jᵒᵖ ⥤ SSet.{u})).forget.map
          (homOfNerveEdge (C := U (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}))) (e0.map isoN.hom))) = _
      rw [bifibrantInclusion_homOfNerveEdge_map_isoN (Jᵒᵖ ⥤ SSet.{u}) e0]
      rfl
    ext X Y f
    constructor
    · rintro ⟨⟨_, ⟨s, rfl⟩⟩⟩
      have hmem : Arrow.mk (BifibrantNerve.morphism (Edge.mk' (SSet.yonedaEquiv s.1))) ∈
          (BifibrantNerve.underlyingMaps (fun s : S₀ ↦ s.1)).toSet :=
        MorphismProperty.ofHoms.mk s
      rw [← hArrowEq s] at hmem
      exact hmem
    · rintro ⟨s⟩
      have hmem : Arrow.mk (edgeUnderlyingHom (A := Jᵒᵖ ⥤ SSet.{u}) (s.1 ≫ isoN.hom)) ∈
          (edgeMorphismProperty (A := Jᵒᵖ ⥤ SSet.{u}) E).toSet :=
        MorphismProperty.ofHoms.mk (f := fun a : E ↦ edgeUnderlyingHom (A := Jᵒᵖ ⥤ SSet.{u}) a.1)
          ⟨s.1 ≫ isoN.hom, ⟨s, rfl⟩⟩
      rw [hArrowEq s] at hmem
      exact hmem
  -- Identify `essentialImageProperty (R ≫ q)` with `edgeLocalObjectProperty E`.
  have hPropEq : essentialImageProperty (R ≫ q) = edgeLocalObjectProperty (A := Jᵒᵖ ⥤ SSet.{u}) E := by
    rw [← bousfieldLocalObjectProperty_edgeMorphismProperty T hT E, hMapsEq]
    ext x
    induction x using HomotopyCategory.rec with | mk z =>
    let z' := isoN.inv.app (op ⦋0⦌) z
    have hEssIff : essentialImageProperty (R ≫ q) (HomotopyCategory.mk z) ↔
        essentialImageProperty R' (HomotopyCategory.mk z') := by
      constructor
      · rintro ⟨w, ⟨ew⟩⟩
        exact ⟨w, ⟨(mapHomotopyCategory isoN.inv).mapIso ew⟩⟩
      · rintro ⟨w, ⟨ew⟩⟩
        induction w using HomotopyCategory.rec with | mk w =>
        refine ⟨HomotopyCategory.mk w, ⟨eqToIso ?_ ≪≫ (mapHomotopyCategory isoN.hom).mapIso ew ≪≫
          eqToIso ?_⟩⟩
        · change HomotopyCategory.mk ((R ≫ q).app (op ⦋0⦌) w) =
            HomotopyCategory.mk (((R ≫ q) ≫ isoN.inv ≫ isoN.hom).app (op ⦋0⦌) w)
          rw [Iso.inv_hom_id, Category.comp_id]
        · change HomotopyCategory.mk ((isoN.inv ≫ isoN.hom).app (op ⦋0⦌) z) = HomotopyCategory.mk z
          rw [Iso.inv_hom_id]; rfl
    have hEssLoc : essentialImageProperty R' (HomotopyCategory.mk z') ↔
        LocalEquivalences.IsLocal S₀ z' := by
      obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L' R').1 hAdj'
      rw [← essentialImageProperty_comp_eq_of_adjoint hRFF' η hη,
        ← IsLocalizationEndofunctor.isLocal_invertedArrows_iff hLocEndo]
      exact ⟨fun hz ↦ by
        rw [LocalEquivalences.isLocal_iff_nativePrecomposition] at hz ⊢
        exact fun f hf ↦ hz f (hS₀sub hf), hS₀loc z'⟩
    have hLocRange : LocalEquivalences.IsLocal S₀ z' ↔
        LocalizationLeftAdjoints.IsLocal (fun s : S₀ ↦ s.1) z' := by
      simpa only [Subtype.range_coe] using
        isSLocalObject_range_iff_localizationLeftAdjoints (fun s : S₀ ↦ s.1) z'
    have hLocFib : LocalEquivalences.IsLocal S₀ z' ↔
        IsFibrantMappingLocal T hT
          (bousfieldGenerators (BifibrantNerve.underlyingMaps (fun s : S₀ ↦ s.1)))
          (BifibrantNerve.object z') :=
      hLocRange.trans (BifibrantNerve.isLocal_iff_isFibrantMappingLocal T hT (fun s : S₀ ↦ s.1) z')
    exact hEssIff.trans (hEssLoc.trans (hLocFib.trans
      (bousfieldLocalObjectProperty_iff_isFibrantMappingLocal T hT _ z).symm))
  let eSub : (fullSubcategory (nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})))
        (essentialImageProperty (R ≫ q)) : SSet.{u + 1}) ≅
      (fullSubcategory (nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u})))
        (edgeLocalObjectProperty (A := Jᵒᵖ ⥤ SSet.{u}) E) : SSet.{u + 1}) :=
    eqToIso (congrArg (fun P ↦ (fullSubcategory (nerve (BifibrantCategory (Jᵒᵖ ⥤ SSet.{u}))) P :
      SSet.{u + 1})) hPropEq)
  exact ⟨loc, hCombM, hSimpM, hLM, toEssentialImage (R ≫ q) ≫ eSub.hom ≫ isoLoc.inv,
    SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_toEssentialImage hRFFN)
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso eSub.hom)
        (SSet.categoricalEquivalences.of_isIso isoLoc.inv))⟩

end PresentableToModelReduction

end HigherToposTheory.CombinatorialModelPresentability
