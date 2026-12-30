module

public import HigherToposTheory.Chapter7.LocalHomotopyDimensionHypercomplete
public import HigherToposTheory.Chapter7.NisnevichExcision
import all HigherToposTheory.Chapter7.NisnevichExcision
public import HigherToposTheory.Chapter7.NisnevichHomotopyDimension
public import HigherToposTheory.Chapter7.NisnevichSmallSite

import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.HomotopyReflection
import all HigherToposTheory.Chapter5.IndOrdinaryCategories
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.ProductPreservingLocalization
import HigherToposTheory.Chapter5.SpacesCotensorPoints
import HigherToposTheory.Chapter5.StrictKanRectification
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import all HigherToposTheory.Chapter6.RepresentedSiteLimits
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SphereHomotopyGroups
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.TopologicalStronglySaturated
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.YonedaPointClasses
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.LocalSurjectivityOnSections
import HigherToposTheory.Chapter7.OrdinarySiteInternalTruncation
import HigherToposTheory.Chapter7.OrdinarySiteSheaves
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter7.SheafSectionsMapClasses
import HigherToposTheory.Chapter7.SpacesConnectivity
import HigherToposTheory.Chapter7.SpacesPointClasses
import HigherToposTheory.Chapter7.YonedaPathComponents
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanHomotopyInverse

/-!
# Finite homotopy dimension and hypercompleteness of the Nisnevich ∞-topos

This module completes the Nisnevich variant of
[HTT Remark 7.2.4.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=767)
(April 9, 2017, printed p. 749; cf. DAG XI Theorem 2.19 and SAG Theorem 3.7.7.1):

Let `X : Scheme.{u}` be a Noetherian scheme of finite Krull dimension
`topologicalKrullDim X ≤ d`, and let `nisnevichSheaves X` be the small Nisnevich ∞-topos
`Shv_Nis(X)` on `SmallEtaleQc X`. We prove:
- `isLocallyOfHomotopyDimensionLE_nisnevichSheaves`: `nisnevichSheaves X` is locally of homotopy
  dimension `≤ d` (`IsLocallyOfHomotopyDimensionLE`), generated under small colimits by the
  sheafified representables `L(j(c))`.
- `hasHomotopyDimensionLE_nisnevichSheaves`: `nisnevichSheaves X` has global homotopy dimension
  `≤ d` (`HasHomotopyDimensionLE`) at every final object `t`.
- `hypercompletion_nisnevichSheaves_eq_top`: `nisnevichSheaves X` is hypercomplete
  (`hypercompletion (nisnevichSheaves X : SSet.{u + 1}) = ⊤`), by HTT Corollary 7.2.1.12.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.NisnevichDistinguishedSquare
open HigherToposTheory.NisnevichExcision
open HigherToposTheory.NisnevichHomotopyDimension
open HigherToposTheory.NisnevichSmallSite
open HigherToposTheory.OrdinarySiteInternalTruncation
open HigherToposTheory.OrdinarySiteSheaves
open HigherToposTheory.OrdinarySieveComparison
open HigherToposTheory.OrdinaryTruncatedPresheaves
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint boundaryLastVertex
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.NisnevichToposHypercomplete

noncomputable section

/-! ### Section 1: Field-point Nisnevich skyscraper sheaves and local surjectivity on `π₀` -/

section Skyscraper

variable (X : Scheme.{u})

/-- For a field `K : Type u` and a point `α : Spec(K) ⟶ X`, the presheaf on `EtaleQc X` assigning
to `V` the predicates on lifts `t : Spec(K) ⟶ V.scheme` over `X`. -/
def fieldSkyscraperSheaf (K : Type u) [Field K] (α : Spec (.of K) ⟶ X) :
    (EtaleQc X)ᵒᵖ ⥤ Type u where
  obj V := { t : Spec (.of K) ⟶ V.unop.scheme // t ≫ V.unop.hom = α } → ULift.{u} Prop
  map {U V} f := TypeCat.ofHom fun φ t ↦
    φ ⟨t.1 ≫ f.unop.hom.left, by rw [Category.assoc, EtaleQc.hom_w f.unop, t.2]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `fieldSkyscraperSheaf X K α` is a Nisnevich sheaf of sets on `EtaleQc X`. -/
theorem isSheaf_fieldSkyscraperSheaf [IsLocallyNoetherian X] (K : Type u) [Field K]
    (α : Spec (.of K) ⟶ X) :
    Presheaf.IsSheaf (nisnevichEtaleQcTopology X) (fieldSkyscraperSheaf X K α) := by
  rw [CategoryTheory.isSheaf_iff_isSheaf_of_type]
  intro U S hS fam hCompat
  have hLift : ∀ t : { t : Spec (.of K) ⟶ U.scheme // t ≫ U.hom = α },
      ∃ (V : EtaleQc X) (p : V ⟶ U) (_ : S p)
        (s : { s : Spec (.of K) ⟶ V.scheme // s ≫ V.hom = α }),
        s.1 ≫ p.hom.left = t.1 := by
    intro t
    obtain ⟨V, p, hp, s, hs⟩ := hS K inferInstance t.1
    refine ⟨V, p, hp, ⟨s, ?_⟩, hs⟩
    rw [← EtaleQc.hom_w p, ← Category.assoc, hs, t.2]
  choose V_t p_t hp_t s_t hs_t using hLift
  let φ : (fieldSkyscraperSheaf X K α).obj (op U) :=
    fun t ↦ (fam (p_t t) (hp_t t) : _ → ULift.{u} Prop) (s_t t)
  have hAgree : ∀ {V₁ V₂ : EtaleQc X} (p₁ : V₁ ⟶ U) (hp₁ : S p₁) (p₂ : V₂ ⟶ U) (hp₂ : S p₂)
      (s₁ : { s : Spec (.of K) ⟶ V₁.scheme // s ≫ V₁.hom = α })
      (s₂ : { s : Spec (.of K) ⟶ V₂.scheme // s ≫ V₂.hom = α }),
      s₁.1 ≫ p₁.hom.left = s₂.1 ≫ p₂.hom.left →
      (fam p₁ hp₁ : _ → ULift.{u} Prop) s₁ = (fam p₂ hp₂ : _ → ULift.{u} Prop) s₂ := by
    intro V₁ V₂ p₁ hp₁ p₂ hp₂ s₁ s₂ heq
    let P := EtaleQc.pb p₁ p₂
    let s₁₂ : Spec (.of K) ⟶ pullback p₁.hom.left p₂.hom.left :=
      pullback.lift s₁.1 s₂.1 heq
    have hs₁₂_fst : s₁₂ ≫ pullback.fst p₁.hom.left p₂.hom.left = s₁.1 :=
      pullback.lift_fst s₁.1 s₂.1 heq
    have hs₁₂_snd : s₁₂ ≫ pullback.snd p₁.hom.left p₂.hom.left = s₂.1 :=
      pullback.lift_snd s₁.1 s₂.1 heq
    have hs₁₂_hom : s₁₂ ≫ P.hom = α := by
      have h1 : (EtaleQc.pbFst p₁ p₂).hom.left ≫ V₁.hom = P.hom := EtaleQc.hom_w _
      rw [← h1]
      exact (Category.assoc s₁₂ (pullback.fst p₁.hom.left p₂.hom.left) V₁.hom).symm.trans
        ((congrArg (· ≫ V₁.hom) hs₁₂_fst).trans s₁.2)
    have hC := congrFun (hCompat (EtaleQc.pbFst p₁ p₂) (EtaleQc.pbSnd p₁ p₂) hp₁ hp₂
      (EtaleQc.pb_condition p₁ p₂)) ⟨s₁₂, hs₁₂_hom⟩
    change (fam p₁ hp₁ : _ → ULift.{u} Prop) ⟨s₁₂ ≫ pullback.fst p₁.hom.left p₂.hom.left, _⟩ =
      (fam p₂ hp₂ : _ → ULift.{u} Prop) ⟨s₁₂ ≫ pullback.snd p₁.hom.left p₂.hom.left, _⟩ at hC
    have hs1_eq : (⟨s₁₂ ≫ pullback.fst p₁.hom.left p₂.hom.left, by
        rw [hs₁₂_fst]; exact s₁.2⟩ : { s // s ≫ V₁.hom = α }) = s₁ :=
      Subtype.ext hs₁₂_fst
    have hs2_eq : (⟨s₁₂ ≫ pullback.snd p₁.hom.left p₂.hom.left, by
        rw [hs₁₂_snd]; exact s₂.2⟩ : { s // s ≫ V₂.hom = α }) = s₂ :=
      Subtype.ext hs₁₂_snd
    rw [hs1_eq, hs2_eq] at hC
    exact hC
  refine ⟨φ, fun V p hp ↦ ?_, fun ψ hψ ↦ ?_⟩
  · funext s
    let t : { t : Spec (.of K) ⟶ U.scheme // t ≫ U.hom = α } :=
      ⟨s.1 ≫ p.hom.left, by rw [Category.assoc, EtaleQc.hom_w p, s.2]⟩
    exact hAgree (p_t t) (hp_t t) p hp (s_t t) s (hs_t t)
  · funext t
    have h1 := congrFun (hψ (p_t t) (hp_t t)) (s_t t)
    change (ψ : _ → ULift.{u} Prop) ⟨(s_t t).1 ≫ (p_t t).hom.left, _⟩ =
      (fam (p_t t) (hp_t t) : _ → ULift.{u} Prop) (s_t t) at h1
    simpa only [hs_t t] using h1

variable [IsLocallyNoetherian X]

/-- Transport of `fieldSkyscraperSheaf X K α` to `SmallEtaleQc X` along `nisnevichStrictEquiv X`. -/
private abbrev smallFieldSkyscraperSheaf (K : Type u) [Field K] (α : Spec (.of K) ⟶ X) :
    (SmallEtaleQc X)ᵒᵖ ⥤ Type u :=
  (nisnevichStrictEquiv X).inverse.op ⋙ fieldSkyscraperSheaf X K α

/-- `discretePresheaf (smallFieldSkyscraperSheaf X K α)` is local for `nisnevichInfinityTopology X`. -/
private theorem isLocal_discretePresheaf_smallFieldSkyscraperSheaf (K : Type u) [Field K]
    (α : Spec (.of K) ⟶ X) :
    LocalEquivalences.IsLocal (SiteSheaves.coveringSubobjectMaps (nisnevichInfinityTopology X))
      (discretePresheaf (smallFieldSkyscraperSheaf X K α)) := by
  let I := SmallEtaleQc X
  let J := ordinaryTopologyOnHomotopy I (smallNisnevichTopology X)
  have hTop : nisnevichInfinityTopology X = topology I J := rfl
  rw [hTop]
  have hTr : IsTruncatedObject 0 (discretePresheaf (smallFieldSkyscraperSheaf X K α)) :=
    isTruncatedObject_discretePresheaf _
  apply (isLocal_iff_ordinarySheaf I J hTr).2
  -- Show `(ordinaryPresheaf I).obj ⟨mk (discretePresheaf _), hTr⟩` is isomorphic to
  -- `(equivNerveHo X).inverse.op ⋙ fieldSkyscraperSheaf X K α`, which is a `J`-sheaf.
  have hIso1 : (ordinaryPresheaf I).obj
      ⟨HomotopyCategory.mk (discretePresheaf (smallFieldSkyscraperSheaf X K α)), hTr⟩ ≅
      (coordinates I).op ⋙ smallFieldSkyscraperSheaf X K α :=
    Functor.isoWhiskerLeft (coordinates I).op
      (presheafπ₀DiscretePresheafIso (smallFieldSkyscraperSheaf X K α))
  have hIso2 : (coordinates I).op ⋙ smallFieldSkyscraperSheaf X K α ≅
      (equivNerveHo X).inverse.op ⋙ fieldSkyscraperSheaf X K α := by
    have hComp : (coordinates I).op ⋙ smallFieldSkyscraperSheaf X K α =
        ((coordinateEquivalence I).functor ⋙ (coordinateEquivalence I).inverse ⋙
          (equivNerveHo X).inverse).op ⋙ fieldSkyscraperSheaf X K α := by
      rw [coordinateEquivalence_functor]; rfl
    rw [hComp]
    refine Functor.isoWhiskerRight ?_ (fieldSkyscraperSheaf X K α)
    exact NatIso.op ((Functor.leftUnitor (equivNerveHo X).inverse).symm ≪≫
      Functor.isoWhiskerRight (coordinateEquivalence I).unitIso (equivNerveHo X).inverse ≪≫
      Functor.associator _ _ _)
  apply (Presheaf.isSheaf_of_iso_iff (hIso1 ≪≫ hIso2).symm).1
  -- `J` is the topology induced along `(equivNerveHo X).inverse` from `nisnevichEtaleQcTopology X`.
  have hJ : J = (equivNerveHo X).inverse.inducedTopology (nisnevichEtaleQcTopology X) := by
    dsimp only [J, ordinaryTopologyOnHomotopy, smallNisnevichTopology, equivNerveHo]
    rw [transportedTopology_eq_induced]
    ext c S
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense,
      Functor.mem_inducedTopology_iff_of_isCoverDense,
      Functor.mem_inducedTopology_iff_of_isCoverDense]
    have h1 : Sieve.functorPushforward ((nerveOrdinaryEquivalence I).functor ⋙
        (equivSmallEtaleQc X).inverse) S =
        Sieve.functorPushforward (equivSmallEtaleQc X).inverse
          (Sieve.functorPushforward (nerveOrdinaryEquivalence I).functor S) :=
      Sieve.functorPushforward_comp _ _ S
    change Sieve.functorPushforward (equivSmallEtaleQc X).inverse
        (Sieve.functorPushforward (nerveOrdinaryEquivalence I).functor S) ∈ _ ↔ _
    rw [← h1]
    rfl
  rw [hJ]
  have hSh := isSheaf_fieldSkyscraperSheaf X K α
  let e := (equivNerveHo X).symm
  have : e.functor.IsDenseSubsite (e.functor.inducedTopology (nisnevichEtaleQcTopology X))
      (nisnevichEtaleQcTopology X) := inferInstance
  exact (e.functor.sheafPushforwardContinuous (Type u)
    (e.functor.inducedTopology (nisnevichEtaleQcTopology X))
    (nisnevichEtaleQcTopology X) |>.obj ⟨fieldSkyscraperSheaf X K α, hSh⟩).property

/-- The internal `0`-truncated Nisnevich ∞-sheaf of predicates on `Spec(K)`-lifts over `α`. -/
def nisnevichSkyscraperObject (K : Type u) [Field K] (α : Spec (.of K) ⟶ X) :
    (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌ :=
  ⟨discretePresheaf (smallFieldSkyscraperSheaf X K α),
    (SiteSheaves.mem_sheavesOnSite_iff (nisnevichInfinityTopology X) _).2
      (isLocal_discretePresheaf_smallFieldSkyscraperSheaf X K α)⟩

/-- `nisnevichSkyscraperObject X K α` is internally `0`-truncated in `nisnevichSheaves X`. -/
theorem isTruncatedObject_nisnevichSkyscraperObject (K : Type u) [Field K]
    (α : Spec (.of K) ⟶ X) :
    IsTruncatedObject 0 (nisnevichSkyscraperObject X K α) := by
  let I := SmallEtaleQc X
  let J := ordinaryTopologyOnHomotopy I (smallNisnevichTopology X)
  exact (internal_truncated_iff_ambient I J (isSheafTopos_nisnevichInfinityTopology X)
    (nisnevichSkyscraperObject X K α)).2 (isTruncatedObject_discretePresheaf _)

/-- Inclusion of `nisnevichSheaves X` into `printedPresheaves (nerve (SmallEtaleQc X))`. -/
private abbrev nisnevichIncl :
    (nisnevichSheaves X : SSet.{u + 1}) ⟶ printedPresheaves (nerve (SmallEtaleQc X)) :=
  (nisnevichSheaves X).ι

/-- The `π₀`-presheaf of an object `E` of `nisnevichSheaves X`, transported to `(EtaleQc X)ᵒᵖ`
along `nisnevichStrictEquiv X`. -/
def nisnevichπ₀ (E : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌) : (EtaleQc X)ᵒᵖ ⥤ Type u :=
  (nisnevichStrictEquiv X).functor.op ⋙
    (presheafπ₀ (SmallEtaleQc X)).obj (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) E))

/-- The natural transformation on `nisnevichπ₀` induced by an edge `g : Edge P Q` in
`nisnevichSheaves X`. -/
def nisnevichπ₀Map {P Q : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌} (g : Edge P Q) :
    nisnevichπ₀ X P ⟶ nisnevichπ₀ X Q :=
  Functor.whiskerLeft (nisnevichStrictEquiv X).functor.op
    ((presheafπ₀ (SmallEtaleQc X)).map (homMk (g.map (nisnevichIncl X))))

/-- Universe-polymorphic bijection `(P ⟶ e.inverse.op ⋙ Q) ≃ (e.functor.op ⋙ P ⟶ Q)` for an
equivalence `e : A ≌ B`. -/
private def equivPrecompHomEquiv {A B : Type*} [Category A] [Category B] {C : Type*} [Category C]
    (e : A ≌ B) (P : Bᵒᵖ ⥤ C) (Q : Aᵒᵖ ⥤ C) :
    (P ⟶ e.inverse.op ⋙ Q) ≃ (e.functor.op ⋙ P ⟶ Q) where
  toFun η :=
    { app := fun a ↦ η.app (op (e.functor.obj a.unop)) ≫ Q.map (e.unitIso.hom.app a.unop).op
      naturality := fun {a₁ a₂} f ↦ by
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map]
        rw [← Category.assoc, η.naturality (e.functor.map f.unop).op, Category.assoc, Category.assoc]
        congr 1
        change Q.map (e.inverse.map (e.functor.map f.unop)).op ≫ Q.map (e.unitIso.hom.app a₂.unop).op =
          Q.map (e.unitIso.hom.app a₁.unop).op ≫ Q.map f.unop.op
        rw [← Q.map_comp, ← Q.map_comp, ← op_comp, ← op_comp]
        exact congrArg (fun m ↦ Q.map m.op) (e.unitIso.hom.naturality f.unop).symm }
  invFun θ :=
    { app := fun b ↦ P.map (e.counitIso.hom.app b.unop).op ≫ θ.app (op (e.inverse.obj b.unop))
      naturality := fun {b₁ b₂} f ↦ by
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map]
        rw [Category.assoc, ← θ.naturality (e.inverse.map f.unop).op, ← Category.assoc,
          ← Category.assoc]
        congr 1
        change P.map f.unop.op ≫ P.map (e.counitIso.hom.app b₂.unop).op =
          P.map (e.counitIso.hom.app b₁.unop).op ≫ P.map (e.functor.map (e.inverse.map f.unop)).op
        rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp]
        exact congrArg (fun m ↦ P.map m.op) (e.counitIso.hom.naturality f.unop).symm }
  left_inv η := by
    ext ⟨b⟩
    dsimp only [Functor.comp_obj, Functor.op_obj]
    have hnat := η.naturality (e.counitIso.hom.app b).op
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map] at hnat
    rw [← Category.assoc, hnat, Category.assoc, ← Q.map_comp, ← op_comp, e.unit_app_inverse]
    change η.app (op b) ≫ Q.map (e.inverse.map (e.counitIso.inv.app b) ≫
      e.inverse.map (e.counitIso.hom.app b)).op = η.app (op b)
    rw [← e.inverse.map_comp, Iso.inv_hom_id_app, e.inverse.map_id, op_id]
    exact (congrArg (η.app (op b) ≫ ·) (Q.map_id (op (e.inverse.obj b)))).trans
      (Category.comp_id _)
  right_inv θ := by
    ext ⟨a⟩
    dsimp only [Functor.comp_obj, Functor.op_obj]
    have hnat := θ.naturality (e.unitIso.hom.app a).op
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map] at hnat
    rw [Category.assoc, ← hnat, ← Category.assoc, ← P.map_comp, ← op_comp, e.counit_app_functor]
    change P.map (e.functor.map (e.unitIso.hom.app a) ≫
      e.functor.map (e.unitIso.inv.app a)).op ≫ θ.app (op a) = θ.app (op a)
    rw [← e.functor.map_comp, Iso.hom_inv_id_app, e.functor.map_id, op_id, P.map_id,
      Category.id_comp]

private theorem equivPrecompHomEquiv_comp {A B : Type*} [Category A] [Category B]
    {C : Type*} [Category C] (e : A ≌ B) {P₁ P₂ : Bᵒᵖ ⥤ C} (f : P₁ ⟶ P₂)
    (Q : Aᵒᵖ ⥤ C) (η : P₂ ⟶ e.inverse.op ⋙ Q) :
    equivPrecompHomEquiv e P₁ Q (f ≫ η) =
      Functor.whiskerLeft e.functor.op f ≫ equivPrecompHomEquiv e P₂ Q η := by
  ext ⟨a⟩
  simp [equivPrecompHomEquiv]

/-- Natural bijection between homotopy classes of morphisms `E ⟶ nisnevichSkyscraperObject X K α`
in `nisnevichSheaves X` and natural transformations `nisnevichπ₀ X E ⟶ fieldSkyscraperSheaf X K α`. -/
def nisnevichSkyscraperHomEquiv (K : Type u) [Field K] (α : Spec (.of K) ⟶ X)
    (E : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌) :
    (HomotopyCategory.mk E ⟶ HomotopyCategory.mk (nisnevichSkyscraperObject X K α)) ≃
      (nisnevichπ₀ X E ⟶ fieldSkyscraperSheaf X K α) := by
  let I := SmallEtaleQc X
  let : (nisnevichSheaves X : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_nisnevichSheaves X).connectivityAmbient.quasicategory
  let ffι : (mapHomotopyCategory (nisnevichIncl X)).FullyFaithful :=
    Classical.choice ((isFullyFaithful_fullSubcategory_ι
      (fun F ↦ LocalEquivalences.IsLocal (SiteSheaves.coveringSubobjectMaps
        (nisnevichInfinityTopology X)) (HomotopyCategory.objEquiv F))).ordinary)
  let e1 : (HomotopyCategory.mk E ⟶ HomotopyCategory.mk (nisnevichSkyscraperObject X K α)) ≃
      (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) E) ⟶
        HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) (nisnevichSkyscraperObject X K α))) :=
    ffι.homEquiv
  let e2 : (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) E) ⟶
        HomotopyCategory.mk (discretePresheaf (smallFieldSkyscraperSheaf X K α))) ≃
      ((presheafπ₀ I).obj (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) E)) ⟶
        (presheafπ₀ I).obj (HomotopyCategory.mk (discretePresheaf (smallFieldSkyscraperSheaf X K α)))) :=
    Equiv.ofBijective _ (bijective_presheafπ₀_map _ _ (isTruncatedObject_discretePresheaf _))
  let e3 : ((presheafπ₀ I).obj (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) E)) ⟶
        (presheafπ₀ I).obj (HomotopyCategory.mk (discretePresheaf (smallFieldSkyscraperSheaf X K α)))) ≃
      ((presheafπ₀ I).obj (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) E)) ⟶
        smallFieldSkyscraperSheaf X K α) :=
    (Iso.refl _).homCongr (presheafπ₀DiscretePresheafIso (smallFieldSkyscraperSheaf X K α))
  let e4 : ((presheafπ₀ I).obj (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) E)) ⟶
        (nisnevichStrictEquiv X).inverse.op ⋙ fieldSkyscraperSheaf X K α) ≃
      (nisnevichπ₀ X E ⟶ fieldSkyscraperSheaf X K α) :=
    equivPrecompHomEquiv (nisnevichStrictEquiv X) _ _
  exact e1.trans (e2.trans (e3.trans e4))

/-- Naturality of `nisnevichSkyscraperHomEquiv` with respect to precomposition by an edge `g`. -/
theorem nisnevichSkyscraperHomEquiv_comp (K : Type u) [Field K] (α : Spec (.of K) ⟶ X)
    {P Q : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌} (g : Edge P Q)
    (φ : HomotopyCategory.mk Q ⟶ HomotopyCategory.mk (nisnevichSkyscraperObject X K α)) :
    nisnevichSkyscraperHomEquiv X K α P (homMk g ≫ φ) =
      nisnevichπ₀Map X g ≫ nisnevichSkyscraperHomEquiv X K α Q φ := by
  let I := SmallEtaleQc X
  let : (nisnevichSheaves X : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_nisnevichSheaves X).connectivityAmbient.quasicategory
  dsimp only [nisnevichSkyscraperHomEquiv, Equiv.trans_apply, nisnevichπ₀Map]
  let T_val : (printedPresheaves (nerve I)) _⦋0⦌ :=
    discretePresheaf (smallFieldSkyscraperSheaf X K α)
  let φ₁ : HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) P) ⟶ HomotopyCategory.mk T_val :=
    (mapHomotopyCategory (nisnevichIncl X)).map (homMk g ≫ φ)
  let ψ : HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) Q) ⟶ HomotopyCategory.mk T_val :=
    (mapHomotopyCategory (nisnevichIncl X)).map φ
  have h1 : φ₁ = homMk (g.map (nisnevichIncl X)) ≫ ψ := by
    change (mapHomotopyCategory (nisnevichIncl X)).map (homMk g ≫ φ) =
      homMk (g.map (nisnevichIncl X)) ≫ (mapHomotopyCategory (nisnevichIncl X)).map φ
    rw [(mapHomotopyCategory (nisnevichIncl X)).map_comp, mapHomotopyCategory_map_homMk]
    rfl
  change equivPrecompHomEquiv (nisnevichStrictEquiv X) _ _
      ((presheafπ₀ I).map φ₁ ≫
        (presheafπ₀DiscretePresheafIso (smallFieldSkyscraperSheaf X K α)).hom) =
    Functor.whiskerLeft (nisnevichStrictEquiv X).functor.op
        ((presheafπ₀ I).map (homMk (g.map (nisnevichIncl X)))) ≫
      equivPrecompHomEquiv (nisnevichStrictEquiv X) _ _
        ((presheafπ₀ I).map ψ ≫
          (presheafπ₀DiscretePresheafIso (smallFieldSkyscraperSheaf X K α)).hom)
  rw [h1, (presheafπ₀ I).map_comp, Category.assoc]
  exact equivPrecompHomEquiv_comp (nisnevichStrictEquiv X) _ _ _

/-- **Nisnevich-local surjectivity on `π₀` tested on skyscraper sheaves.**
If precomposition by `g : P ⟶ Q` in `nisnevichSheaves X` is injective on morphisms to the
residue-field skyscraper sheaf at `x ∈ V`, then every class `y ∈ (nisnevichπ₀ X Q)(V)` lifts to
`P` on some étale neighborhood `W ⟶ V` lifting `Spec(κ(x))`. -/
theorem exists_etale_lift_of_injective_comp
    {P Q : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌} (g : Edge P Q)
    {V : EtaleQc X} (x : V.scheme)
    (hInj : Function.Injective fun φ : HomotopyCategory.mk Q ⟶
        HomotopyCategory.mk (nisnevichSkyscraperObject X (V.scheme.residueField x)
          (V.scheme.fromSpecResidueField x ≫ V.hom)) ↦ homMk g ≫ φ)
    (y : (nisnevichπ₀ X Q).obj (op V)) :
    ∃ (W : EtaleQc X) (f : W ⟶ V) (t : Spec (V.scheme.residueField x) ⟶ W.scheme),
      t ≫ f.hom.left = V.scheme.fromSpecResidueField x ∧
      ∃ z : (nisnevichπ₀ X P).obj (op W),
        (nisnevichπ₀Map X g).app (op W) z = (nisnevichπ₀ X Q).map f.op y := by
  let K := V.scheme.residueField x
  let α : Spec (.of K) ⟶ X := V.scheme.fromSpecResidueField x ≫ V.hom
  let R (U : EtaleQc X) (t : { t : Spec (.of K) ⟶ U.scheme // t ≫ U.hom = α })
      (c : (nisnevichπ₀ X Q).obj (op U)) : Prop :=
    ∃ (W : EtaleQc X) (f : W ⟶ U) (s : Spec (.of K) ⟶ W.scheme),
      s ≫ f.hom.left = t.1 ∧
      ∃ z : (nisnevichπ₀ X P).obj (op W),
        (nisnevichπ₀Map X g).app (op W) z = (nisnevichπ₀ X Q).map f.op c
  have hR_nat : ∀ {U₁ U₂ : EtaleQc X} (q : U₂ ⟶ U₁)
      (t : { t : Spec (.of K) ⟶ U₂.scheme // t ≫ U₂.hom = α })
      (c : (nisnevichπ₀ X Q).obj (op U₁)),
      R U₂ t ((nisnevichπ₀ X Q).map q.op c) ↔
      R U₁ ⟨t.1 ≫ q.hom.left, by rw [Category.assoc, EtaleQc.hom_w q, t.2]⟩ c := by
    intro U₁ U₂ q t c
    constructor
    · rintro ⟨W, f, s, hs, z, hz⟩
      refine ⟨W, f ≫ q, s, ?_, z, ?_⟩
      · change s ≫ f.hom.left ≫ q.hom.left = t.1 ≫ q.hom.left
        rw [← Category.assoc, hs]
      · rw [hz, op_comp, Functor.map_comp]; rfl
    · rintro ⟨W, f, s, hs, z, hz⟩
      let Pb := EtaleQc.pb q f
      let s' : Spec (.of K) ⟶ Pb.scheme := pullback.lift t.1 s hs.symm
      refine ⟨Pb, EtaleQc.pbFst q f, s', pullback.lift_fst t.1 s hs.symm,
        (nisnevichπ₀ X P).map (EtaleQc.pbSnd q f).op z, ?_⟩
      have hNat := ConcreteCategory.congr_hom ((nisnevichπ₀Map X g).naturality (EtaleQc.pbSnd q f).op) z
      change (nisnevichπ₀Map X g).app (op Pb) ((nisnevichπ₀ X P).map (EtaleQc.pbSnd q f).op z) =
        (nisnevichπ₀ X Q).map (EtaleQc.pbSnd q f).op ((nisnevichπ₀Map X g).app (op W) z) at hNat
      rw [hNat, hz]
      change ((nisnevichπ₀ X Q).map f.op ≫ (nisnevichπ₀ X Q).map (EtaleQc.pbSnd q f).op) c =
        ((nisnevichπ₀ X Q).map q.op ≫ (nisnevichπ₀ X Q).map (EtaleQc.pbFst q f).op) c
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, EtaleQc.pb_condition q f]
  let θR : nisnevichπ₀ X Q ⟶ fieldSkyscraperSheaf X K α :=
    { app := fun U ↦ TypeCat.ofHom fun c t ↦ ULift.up (R U.unop t c)
      naturality := fun {U₁ U₂} q ↦ ConcreteCategory.hom_ext _ _ fun c ↦ funext fun t ↦
        congrArg ULift.up (propext (hR_nat q.unop t c)) }
  let θT : nisnevichπ₀ X Q ⟶ fieldSkyscraperSheaf X K α :=
    { app := fun _ ↦ TypeCat.ofHom fun _ _ ↦ ULift.up True
      naturality := fun _ _ _ ↦ rfl }
  let eQ := nisnevichSkyscraperHomEquiv X K α Q
  let φR := eQ.symm θR
  let φT := eQ.symm θT
  have hcomp : homMk g ≫ φR = homMk g ≫ φT := by
    apply (nisnevichSkyscraperHomEquiv X K α P).injective
    rw [nisnevichSkyscraperHomEquiv_comp, nisnevichSkyscraperHomEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine NatTrans.ext (funext fun U ↦ ConcreteCategory.hom_ext _ _ fun z ↦ funext fun t ↦ ?_)
    change ULift.up (R U.unop t ((nisnevichπ₀Map X g).app U z)) = ULift.up True
    refine congrArg ULift.up (eq_true ⟨U.unop, 𝟙 U.unop, t.1, Category.comp_id t.1, z, ?_⟩)
    rw [op_id, (nisnevichπ₀ X Q).map_id]; rfl
  have hEq : θR = θT := by
    have := hInj hcomp
    simpa [φR, φT] using congrArg eQ this
  have hV := congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app hEq (op V)) y)
    ⟨V.scheme.fromSpecResidueField x, rfl⟩
  exact of_eq_true (congrArg ULift.down hV)

end Skyscraper

/-! ### Section 2: Presheaf restriction to `EtaleQc U₀.scheme` and Nisnevich fiber excision -/

section RestrictAndFiber

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- Helper: transporting `IsWeaklyContractible` across an isomorphism in `spaces.HomotopyCategory`. -/
private theorem isWeaklyContractible_of_spaces_iso {x y : spaces.{u} _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hx : IsWeaklyContractible (spaces.vertexEquiv x).obj) :
    IsWeaklyContractible (spaces.vertexEquiv y).obj := by
  obtain ⟨B₀, rfl⟩ : ∃ B₀ : KanCat.{u}, x = spaces.ofKan B₀ :=
    ⟨spaces.vertexEquiv x, (spaces.ofKan_vertexEquiv x).symm⟩
  obtain ⟨A₀, rfl⟩ : ∃ A₀ : KanCat.{u}, y = spaces.ofKan A₀ :=
    ⟨spaces.vertexEquiv y, (spaces.ofKan_vertexEquiv y).symm⟩
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom e.inv
  have hIso : IsIso (homMk f) := hf ▸ Iso.isIso_inv e
  let φ : A₀ ⟶ B₀ := spacesHom f
  have hInv : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse φ.hom := by
    refine hasSimplicialHomotopyInverse_of_isIso_homMk φ ?_
    have hEdge : (spacesEdgeOfHom φ).edge = f.edge :=
      congrArg Edge.edge (spacesEdgeOfHom_spacesHom (X := A₀) (Y := B₀) f)
    exact isIso_homMk_of_edge_eq f _ hEdge.symm hIso
  have : A₀.obj.KanComplex := A₀.property
  have : B₀.obj.KanComplex := B₀.property
  have : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hx' : IsWeaklyContractible B₀.obj := by rwa [spaces.vertexEquiv_ofKan] at hx
  have hB : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (stdSimplex.isTerminalObj₀.from B₀.obj) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan
      (stdSimplex.isTerminalObj₀.from B₀.obj)).1
      ((isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map B₀.obj).1 hx')
  let K_A : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} := ⟨A₀.obj, inferInstance⟩
  let K_B : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} := ⟨B₀.obj, inferInstance⟩
  let K_0 : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} :=
    ⟨Δ[0], LeanFormalizations.Quasicategories.kanComplex_standardPoint⟩
  have : IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
      (X := K_A) (Y := K_B) φ.hom) :=
    (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hInv
  have : IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
      (X := K_B) (Y := K_0) (stdSimplex.isTerminalObj₀.from B₀.obj)) :=
    (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hB
  have hEq : stdSimplex.isTerminalObj₀.from A₀.obj =
      φ.hom ≫ stdSimplex.isTerminalObj₀.from B₀.obj :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hA : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (stdSimplex.isTerminalObj₀.from A₀.obj) := by
    rw [hEq]
    exact (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := K_A) (Y := K_0) _).1
      (by rw [LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf_comp (Y := K_B)]; infer_instance)
  rw [spaces.vertexEquiv_ofKan]
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse hA

/-- The canonical isomorphism `onePointSpace.{u}.obj ≅ Δ[0]` in `SSet.{u}`. -/
private def onePointSpaceIsoStdZero : onePointSpace.{u}.obj ≅ (Δ[0] : SSet.{u}) where
  hom := stdSimplex.isTerminalObj₀.from _
  inv := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    ext n x
    cases x
    rfl
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A space is final in `spaces` iff its underlying Kan complex is weakly contractible. -/
private theorem isFinal_spaces_iff_isWeaklyContractible (x : spaces.{u} _⦋0⦌) :
    IsFinal spaces.{u} x ↔ IsWeaklyContractible (spaces.vertexEquiv x).obj := by
  constructor
  · intro hx
    obtain ⟨f, h₁, h₀⟩ := isFinal_onePointSpace.exists_hom x
    let eEdge : Edge x (spaces.ofKan onePointSpace.{u}) := Edge.mk f h₁ h₀
    have hIso : IsIso (homMk eEdge) :=
      (isTruncatedMorphism_neg_two_iff_isIso eEdge).1
        ((isTruncatedObject_source_iff_isTruncatedMorphism
          ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace) eEdge).1
          ((isTruncatedObject_neg_two_iff_isFinal _).2 hx))
    have hPt : IsWeaklyContractible (spaces.vertexEquiv (spaces.ofKan onePointSpace.{u})).obj := by
      rw [spaces.vertexEquiv_ofKan]
      exact simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_of_isIso onePointSpaceIsoStdZero.{u}.hom)
    exact isWeaklyContractible_of_spaces_iso (asIso (homMk eEdge)).symm hPt
  · intro hx
    obtain ⟨A₀, rfl⟩ : ∃ A₀ : KanCat.{u}, x = spaces.ofKan A₀ :=
      ⟨spaces.vertexEquiv x, (spaces.ofKan_vertexEquiv x).symm⟩
    rw [spaces.vertexEquiv_ofKan] at hx
    have : A₀.obj.KanComplex := A₀.property
    have : (Δ[0] : SSet.{u}).KanComplex :=
      LeanFormalizations.Quasicategories.kanComplex_standardPoint
    have hInv₀ : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
        (stdSimplex.isTerminalObj₀.from A₀.obj) :=
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan
        (stdSimplex.isTerminalObj₀.from A₀.obj)).1
        ((isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map A₀.obj).1 hx)
    let φ : A₀ ⟶ onePointSpace.{u} :=
      ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from A₀.obj ≫ onePointSpaceIsoStdZero.{u}.inv)
    have hInv : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse φ.hom := by
      have : onePointSpace.{u}.obj.KanComplex := onePointSpace.{u}.property
      let K_A : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} := ⟨A₀.obj, inferInstance⟩
      let K_0 : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} :=
        ⟨Δ[0], LeanFormalizations.Quasicategories.kanComplex_standardPoint⟩
      let K_1 : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} :=
        ⟨onePointSpace.{u}.obj, inferInstance⟩
      have : IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
          (X := K_A) (Y := K_0) (stdSimplex.isTerminalObj₀.from A₀.obj)) :=
        (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hInv₀
      have : IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
          (X := K_0) (Y := K_1) onePointSpaceIsoStdZero.{u}.inv) :=
        (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
          (hasSimplicialHomotopyInverse_of_isIso _)
      exact (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
        (X := K_A) (Y := K_1) φ.hom).1
        (by
          change IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf
            (X := K_A) (Y := K_1) (stdSimplex.isTerminalObj₀.from A₀.obj ≫
              onePointSpaceIsoStdZero.{u}.inv))
          rw [LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf_comp (Y := K_0)]
          infer_instance)
    have hIso : IsIso (homMk (spacesEdgeOfHom φ)) := isIso_homMk_spacesEdgeOfHom φ hInv
    exact (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedObject_iff_of_iso (asIso (homMk (spacesEdgeOfHom φ))) (-2)).2
        ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace))

/-- Helper functor `A × Fin 2 ⥤ B` realizing a natural isomorphism `θ : F₁ ≅ F₂`. -/
private def natIsoHomotopyFunctor {A B : Type u} [SmallCategory A] [SmallCategory B]
    {F₁ F₂ : A ⥤ B} (θ : F₁ ≅ F₂) : A × Fin 2 ⥤ B where
  obj := fun ⟨a, i⟩ ↦ if i = 0 then F₁.obj a else F₂.obj a
  map := fun {x y} f ↦
    match x, y, f with
    | (_, 0), (_, 0), (g, _) => F₁.map g
    | (_, 1), (_, 1), (g, _) => F₂.map g
    | (_, 0), (b, 1), (g, _) => F₁.map g ≫ θ.hom.app b
    | (_, 1), (_, 0), (_, h) => absurd (show (1 : Fin 2) ≤ 0 from leOfHom h) (by decide)
  map_id := fun ⟨_, i⟩ ↦ by fin_cases i <;> simp
  map_comp := fun {x y z} f g ↦ by
    obtain ⟨_, i⟩ := x; obtain ⟨_, j⟩ := y; obtain ⟨_, k⟩ := z
    obtain ⟨f₁, f₂⟩ := f; obtain ⟨g₁, g₂⟩ := g
    have hf₂ : i ≤ j := leOfHom f₂
    have hg₂ : j ≤ k := leOfHom g₂
    fin_cases i <;> fin_cases j <;> fin_cases k
    · exact F₁.map_comp f₁ g₁
    · simp [F₁.map_comp, Category.assoc]
    · exact absurd hg₂ (by decide)
    · simp [Category.assoc, θ.hom.naturality]
    · exact absurd hf₂ (by decide)
    · exact absurd hf₂ (by decide)
    · exact absurd hg₂ (by decide)
    · exact F₂.map_comp f₁ g₁

/-- Product-nerve inclusion `nerve A ⊗ Δ[1] ⟶ nerve (A × Fin 2)`. -/
private def nerveProdInterval (A : Type u) [SmallCategory A] :
    nerve A ⊗ (Δ[1] : SSet.{u}) ⟶ nerve (A × Fin 2) where
  app n := TypeCat.ofHom fun p ↦
    let c₁ : ComposableArrows A n.unop.len :=
      (CartesianMonoidalCategory.fst (nerve A) (Δ[1] : SSet.{u})).app n p
    let s₂ : (Δ[1] : SSet.{u}).obj n :=
      (CartesianMonoidalCategory.snd (nerve A) (Δ[1] : SSet.{u})).app n p
    { obj := fun i ↦ (c₁.obj i, stdSimplex.objEquiv s₂ i)
      map := fun h ↦
        (c₁.map h, homOfLE ((stdSimplex.objEquiv s₂).toOrderHom.monotone (leOfHom h)))
      map_id := fun i ↦ Prod.ext (c₁.map_id i) (Subsingleton.elim _ _)
      map_comp := fun h₁ h₂ ↦ Prod.ext (c₁.map_comp h₁ h₂) (Subsingleton.elim _ _) }
  naturality _ _ _ := rfl

/-- Generic zero-unification helper for evaluating a curried homotopy edge at a vertex `v`. -/
private theorem edge_map_evalAtVertex_curry {A B : SSet.{u}} {f g : A ⟶ B}
    (G : A ⊗ (Δ[1] : SSet.{u}) ⟶ B)
    (e : Edge (functionSpaceVertexEquiv A B f) (functionSpaceVertexEquiv A B g))
    (he : e.edge = SSet.yonedaEquiv (MonoidalClosed.curry G)) (v : A _⦋0⦌) :
    (e.map (evalAtVertex v B)).edge =
      SSet.yonedaEquiv (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ G) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  have hcomp : SSet.yonedaEquiv.symm (e.map (evalAtVertex v B)).edge =
      SSet.yonedaEquiv.symm e.edge ≫ evalAtVertex v B :=
    (SSet.yonedaEquiv_symm_comp e.edge (evalAtVertex v B)).symm
  rw [hcomp, he, Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry]

/-- Generic helper: `homMk (nerve.edgeMk f)` is an isomorphism whenever `f` is an isomorphism. -/
private theorem isIso_homMk_nerve_edgeMk {B : Type u} [SmallCategory B] {x y : B} (f : x ≅ y) :
    IsIso (homMk (nerve.edgeMk f.hom)) := by
  obtain ⟨c₁⟩ := (nerve.nonempty_compStruct_iff f.hom f.inv (𝟙 x)).2 f.hom_inv_id
  obtain ⟨c₂⟩ := (nerve.nonempty_compStruct_iff f.inv f.hom (𝟙 y)).2 f.inv_hom_id
  have hId (z : B) : homMk (nerve.edgeMk (𝟙 z)) = 𝟙 (HomotopyCategory.mk (nerveVertex z)) := by
    have hEq : (nerve.edgeMk (𝟙 z)).edge = (Edge.id (nerveVertex z)).edge := by
      refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      let z₀ : ComposableArrows B 0 := nerveVertex z
      change 𝟙 z = 𝟙 z ≫ ComposableArrows.map' z₀ 0 0 ≫ 𝟙 z
      have h0 : ComposableArrows.map' z₀ 0 0 = 𝟙 z := ComposableArrows.map'_self z₀ 0
      rw [h0]
      change 𝟙 z = 𝟙 z ≫ 𝟙 z ≫ 𝟙 z
      rw [Category.id_comp, Category.id_comp]
    exact (congrArg homMk (Edge.ext hEq)).trans (HomotopyCategory.homMk_id _)
  exact ⟨⟨homMk (nerve.edgeMk f.inv),
    (HomotopyCategory.homMk_comp_homMk c₁).trans (hId x),
    (HomotopyCategory.homMk_comp_homMk c₂).trans (hId y)⟩⟩

/-- Generic helper: lifting an isomorphism edge along `SSet.uliftFunctor.{u + 1, u}`. -/
private theorem isIso_homMk_ulift {B : SSet.{u}} [B.Quasicategory] {x y : B _⦋0⦌}
    (f₀ : Edge x y) (hf₀ : IsIso (homMk f₀)) :
    IsIso (homMk (Edge.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj B) (ULift.up f₀.edge)
      (congrArg ULift.up f₀.src_eq) (congrArg ULift.up f₀.tgt_eq))) := by
  let eB := asIso (homMk f₀)
  obtain ⟨g₀, hg₀⟩ := exists_edge_of_homotopyCategory_hom (x := HomotopyCategory.mk y)
    (y := HomotopyCategory.mk x) eB.inv
  let g₁ : Edge y x := g₀
  have hg₁ : homMk g₁ = eB.inv := hg₀
  obtain ⟨t₁⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show homMk f₀ ≫ homMk g₁ = homMk (Edge.id x) by
      rw [hg₁, show homMk f₀ = eB.hom from rfl, eB.hom_inv_id, HomotopyCategory.homMk_id])
  obtain ⟨t₂⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show homMk g₁ ≫ homMk f₀ = homMk (Edge.id y) by
      rw [hg₁, show homMk f₀ = eB.hom from rfl, eB.inv_hom_id, HomotopyCategory.homMk_id])
  let BU := (SSet.uliftFunctor.{u + 1, u}).obj B
  let fU : Edge (X := BU) (ULift.up x) (ULift.up y) :=
    Edge.mk (ULift.up f₀.edge) (congrArg ULift.up f₀.src_eq) (congrArg ULift.up f₀.tgt_eq)
  let gU : Edge (X := BU) (ULift.up y) (ULift.up x) :=
    Edge.mk (ULift.up g₁.edge) (congrArg ULift.up g₁.src_eq) (congrArg ULift.up g₁.tgt_eq)
  let c₁ : Edge.CompStruct fU gU (Edge.id (X := BU) (ULift.up x)) :=
    Edge.CompStruct.mk (ULift.up t₁.simplex) (congrArg ULift.up t₁.d₂)
      (congrArg ULift.up t₁.d₀) (congrArg ULift.up t₁.d₁)
  let c₂ : Edge.CompStruct gU fU (Edge.id (X := BU) (ULift.up y)) :=
    Edge.CompStruct.mk (ULift.up t₂.simplex) (congrArg ULift.up t₂.d₂)
      (congrArg ULift.up t₂.d₀) (congrArg ULift.up t₂.d₁)
  exact ⟨⟨homMk gU, (HomotopyCategory.homMk_comp_homMk c₁).trans (HomotopyCategory.homMk_id _),
    (HomotopyCategory.homMk_comp_homMk c₂).trans (HomotopyCategory.homMk_id _)⟩⟩

/-- Two naturally isomorphic functors `F₁ ≅ F₂ : A ⥤ B` induce homotopic maps on nerves
`AreHomotopic (nerveMap F₁) (nerveMap F₂)`. -/
private theorem areHomotopic_nerveMap_of_natIso {A B : Type u} [SmallCategory A] [SmallCategory B]
    {F₁ F₂ : A ⥤ B} (θ : F₁ ≅ F₂) :
    AreHomotopic (nerveMap F₁) (nerveMap F₂) := by
  let G : nerve A ⊗ (Δ[1] : SSet.{u}) ⟶ nerve B :=
    nerveProdInterval A ≫ nerveMap (natIsoHomotopyFunctor θ)
  let F_hom : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve A)).obj (nerve B) := MonoidalClosed.curry G
  let e : Edge (functionSpaceVertexEquiv (nerve A) (nerve B) (nerveMap F₁))
      (functionSpaceVertexEquiv (nerve A) (nerve B) (nerveMap F₂)) :=
    Edge.mk (SSet.yonedaEquiv F_hom)
      (by
        apply (functionSpaceVertexEquiv (nerve A) (nerve B)).symm.injective
        rw [Equiv.symm_apply_apply]
        have hEq : (functionSpaceVertexEquiv (nerve A) (nerve B)).symm
            (((ihom (nerve A)).obj (nerve B)).δ (1 : Fin 2) (SSet.yonedaEquiv F_hom)) =
            lift (𝟙 (nerve A)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ G := by
          change (functionSpaceVertexEquiv (nerve A) (nerve B)).symm
            (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F_hom)) = _
          rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
          exact curry_vertex G (stdSimplex.obj₀Equiv.symm 0)
        rw [hEq]
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
        refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
        change F₁.map (c.map' i (i + 1)) = 𝟙 _ ≫ F₁.map (c.map' i (i + 1)) ≫ 𝟙 _
        simp)
      (by
        apply (functionSpaceVertexEquiv (nerve A) (nerve B)).symm.injective
        rw [Equiv.symm_apply_apply]
        have hEq : (functionSpaceVertexEquiv (nerve A) (nerve B)).symm
            (((ihom (nerve A)).obj (nerve B)).δ (0 : Fin 2) (SSet.yonedaEquiv F_hom)) =
            lift (𝟙 (nerve A)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ G := by
          change (functionSpaceVertexEquiv (nerve A) (nerve B)).symm
            (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F_hom)) = _
          rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
          exact curry_vertex G (stdSimplex.obj₀Equiv.symm 1)
        rw [hEq]
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
        refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
        change F₂.map (c.map' i (i + 1)) = 𝟙 _ ≫ F₂.map (c.map' i (i + 1)) ≫ 𝟙 _
        simp)
  let : ((ihom (nerve A)).obj (nerve B)).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hIso : IsIso (homMk e) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff e).2 fun v ↦ ?_
    let a : A := v.obj 0
    have hEval : (e.map (evalAtVertex v (nerve B))).edge = (nerve.edgeMk (θ.hom.app a)).edge := by
      rw [edge_map_evalAtVertex_curry G e rfl v]
      refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      have hL : ComposableArrows.map'
          (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ G))
          0 1 = F₁.map (𝟙 a) ≫ θ.hom.app a := by
        let v₀ : ComposableArrows A 0 := v
        change (natIsoHomotopyFunctor θ).map (X := (a, (0 : Fin 2))) (Y := (a, (1 : Fin 2)))
          (ComposableArrows.map' v₀ 0 0, homOfLE (by decide : (0 : Fin 2) ≤ 1)) = _
        rw [ComposableArrows.map'_self v₀ 0]; rfl
      rw [hL, F₁.map_id, Category.id_comp]
      change θ.hom.app a = 𝟙 _ ≫ θ.hom.app a ≫ 𝟙 _
      simp
    exact isIso_homMk_of_edge_eq (nerve.edgeMk (θ.hom.app a)) (e.map (evalAtVertex v (nerve B)))
      hEval.symm (isIso_homMk_nerve_edgeMk (θ.app a))
  exact (areHomotopic_iff_nonempty_iso _ _).2 ⟨asIso (homMk e)⟩

/-- Small restriction functor `SmallEtaleQc U₀.scheme ⥤ SmallEtaleQc X` induced by
`EtaleQc.restrictBase U₀`. -/
def smallRestrictBase (U₀ : EtaleQc X) : SmallEtaleQc U₀.scheme ⥤ SmallEtaleQc X :=
  (equivSmallEtaleQc U₀.scheme).inverse ⋙
    EtaleQc.restrictBase U₀ ⋙ (equivSmallEtaleQc X).functor

/-- Induced map on lifted opposite nerves for `smallRestrictBase U₀`. -/
abbrev restrictBaseNerveMap (U₀ : EtaleQc X) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve (SmallEtaleQc U₀.scheme)).op ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (SmallEtaleQc X)).op :=
  (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (nerveMap (smallRestrictBase U₀)))

/-- Restriction of presheaves of spaces from `SmallEtaleQc X` to `SmallEtaleQc U₀.scheme`. -/
abbrev presheafRestrict (U₀ : EtaleQc X) :
    printedPresheaves (nerve (SmallEtaleQc X)) ⟶
      printedPresheaves (nerve (SmallEtaleQc U₀.scheme)) :=
  (MonoidalClosed.pre (restrictBaseNerveMap U₀)).app spaces.{u}

omit [IsLocallyNoetherian X] in
/-- Evaluating `presheafRestrict U₀` at a vertex `v` equals evaluating at
`(restrictBaseNerveMap U₀).app (op ⦋0⦌) v`. -/
theorem presheafRestrict_eval (U₀ : EtaleQc X)
    (v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (SmallEtaleQc U₀.scheme)).op) _⦋0⦌) :
    presheafRestrict U₀ ≫ evalAtVertex v spaces.{u} =
      evalAtVertex ((restrictBaseNerveMap U₀).app (op ⦋0⦌) v) spaces.{u} := by
  dsimp only [presheafRestrict]
  rw [comp_evalAtVertex]
  have hUnc : uncurry ((MonoidalClosed.pre (restrictBaseNerveMap U₀)).app spaces.{u}) =
      (restrictBaseNerveMap U₀ ▷ _) ≫ (ihom.ev _).app spaces.{u} := by
    simp [MonoidalClosed.pre, MonoidalClosed.uncurry_eq]
  rw [hUnc, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
  rfl

omit [IsLocallyNoetherian X] in
/-- `presheafRestrict U₀` preserves all small limit cones. -/
theorem isLimitDiagram_comp_presheafRestrict (U₀ : EtaleQc X) {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K]
    {q : simplicialLeftCone K ⟶ printedPresheaves (nerve (SmallEtaleQc X))}
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ presheafRestrict U₀) := by
  refine isLimitDiagram_functor_of_pointwise (q ≫ presheafRestrict U₀) fun a ↦ ?_
  have hEq : (q ≫ presheafRestrict U₀) ≫ evalAtVertex a spaces.{u} =
      q ≫ evalAtVertex ((restrictBaseNerveMap U₀).app (op ⦋0⦌) a) spaces.{u} :=
    (Category.assoc _ _ _).trans (congrArg (q ≫ ·) (presheafRestrict_eval U₀ a))
  have hLim : IsLimitDiagram (q ≫ evalAtVertex ((restrictBaseNerveMap U₀).app (op ⦋0⦌) a) spaces.{u}) := by
    refine (isLimitDiagram_functor_iff q fun b ↦ ?_).1 hq _
    have : FunctorToTypes.Small.{u} ((𝟭 SSet.{u + 1}).obj K) := ‹FunctorToTypes.Small.{u} K›
    obtain ⟨c, hc, _, hlim⟩ :=
      exists_limitDiagram_spaces ((simplicialLeftConeDiagram.app K ≫ q) ≫
        evalAtVertex b spaces.{u})
    exact ⟨c, hc, hlim⟩
  exact hEq.symm ▸ hLim

/-- `printedPresheaves (nerve I)` has all pullbacks (`IsCartesianFibration (arrowEndpoint _ 1)`). -/
theorem isCartesianFibration_arrowTarget_printedPresheaves (I : Type u) [SmallCategory I] :
    IsCartesianFibration (arrowEndpoint (printedPresheaves (nerve I)) 1) := by
  let : (printedPresheaves (nerve I)).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun p ↦ ?_
  have : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := by
    intro d
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ((Λ[2, 2] : SSet.{u + 1}).obj d)
    exact Small.mk' (e.trans (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).symm)
  obtain ⟨q, hq, hlim, _⟩ := exists_pointwiseLimitDiagram p fun a ↦ by
    obtain ⟨c, hc, _, hlim⟩ := exists_limitDiagram_spaces (p ≫ evalAtVertex a spaces.{u})
    exact ⟨c, hc, hlim⟩
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩
  refine ⟨c, (isInfinityLimit_iff_isLimitDiagram p c).2 ?_⟩
  simpa only [c, Equiv.apply_symm_apply] using hlim

/-- The constant terminal presheaf at the one-point space. -/
def terminalPresheaf (I : Type u) [SmallCategory I] : (printedPresheaves (nerve I)) _⦋0⦌ :=
  functionSpaceVertexEquiv _ spaces.{u} (SSet.const (spaces.ofKan onePointSpace.{u}))

/-- `terminalPresheaf I` is final in `printedPresheaves (nerve I)`. -/
theorem isFinal_terminalPresheaf (I : Type u) [SmallCategory I] :
    IsFinal (printedPresheaves (nerve I)) (terminalPresheaf I) :=
  isFinal_functionSpace_of_forall _ fun _ ↦ isFinal_onePointSpace

/-- Every constant cone at the one-point space in `spaces` is a limit cone (`IsLimitDiagram`). -/
private theorem isLimitDiagram_const_onePointSpace (K : SSet.{u + 1}) :
    IsLimitDiagram (SSet.const (spaces.ofKan onePointSpace.{u}) :
      simplicialLeftCone K ⟶ spaces.{u}) :=
  isLimitDiagram_of_all_isFinal _ fun _ ↦ isFinal_onePointSpace

/-- Canonical isomorphism `(EtaleQc.restrictBase U₀).obj (EtaleQc.pb j q) ≅ EtaleQc.pb (r j) (r q)`
in `EtaleQc X`. -/
private def restrictBasePbIso (U₀ : EtaleQc X) {U W V : EtaleQc U₀.scheme}
    (j : W ⟶ U) (q : V ⟶ U) :
    (EtaleQc.restrictBase U₀).obj (EtaleQc.pb j q) ≅
      EtaleQc.pb ((EtaleQc.restrictBase U₀).map j) ((EtaleQc.restrictBase U₀).map q) where
  hom := EtaleQc.homMk (𝟙 _) (by
    change 𝟙 _ ≫ pullback.fst j.hom.left q.hom.left ≫ W.hom ≫ U₀.hom =
      (pullback.fst j.hom.left q.hom.left ≫ W.hom) ≫ U₀.hom
    rw [Category.id_comp, Category.assoc])
  inv := EtaleQc.homMk (𝟙 _) (by
    change 𝟙 _ ≫ (pullback.fst j.hom.left q.hom.left ≫ W.hom) ≫ U₀.hom =
      pullback.fst j.hom.left q.hom.left ≫ W.hom ≫ U₀.hom
    rw [Category.id_comp, Category.assoc])
  hom_inv_id := EtaleQc.hom_ext (Category.id_comp _)
  inv_hom_id := EtaleQc.hom_ext (Category.id_comp _)

/-- `EtaleQc.restrictBase U₀` maps `EtaleQc.bot U₀.scheme` to an object isomorphic to `EtaleQc.bot X`. -/
private def restrictBaseBotIso (U₀ : EtaleQc X) :
    (EtaleQc.restrictBase U₀).obj (EtaleQc.bot U₀.scheme) ≅ EtaleQc.bot X where
  hom := EtaleQc.homMk (𝟙 _) (initial.hom_ext _ _)
  inv := EtaleQc.homMk (𝟙 _) (initial.hom_ext _ _)
  hom_inv_id := EtaleQc.hom_ext (Category.id_comp _)
  inv_hom_id := EtaleQc.hom_ext (Category.id_comp _)

omit [IsLocallyNoetherian X] in
/-- The diagram underlying `(presheafRestrict U₀).app (op ⦋0⦌) F` is
`restrictBaseNerveMap U₀ ≫ (functionSpaceVertexEquiv _ spaces.{u}).symm F`. -/
private theorem presheafRestrict_diagram (U₀ : EtaleQc X)
    (F : (printedPresheaves (nerve (SmallEtaleQc X))) _⦋0⦌) :
    (functionSpaceVertexEquiv _ spaces.{u}).symm ((presheafRestrict U₀).app (op ⦋0⦌) F) =
      restrictBaseNerveMap U₀ ≫ (functionSpaceVertexEquiv _ spaces.{u}).symm F := by
  obtain ⟨g, rfl⟩ := (functionSpaceVertexEquiv _ spaces.{u}).surjective F
  rw [Equiv.symm_apply_apply]
  apply (functionSpaceVertexEquiv _ spaces.{u}).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  apply uncurry_injective
  have h1 (A : SSet.{u + 1}) (h : A ⟶ spaces.{u}) :
      uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A spaces.{u} h)) =
        fst A (Δ[0] : SSet.{u + 1}) ≫ h := by
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [h0, Category.id_comp] using
      LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint h Δ[0]
  rw [h1]
  have hUnc : uncurry ((MonoidalClosed.pre (restrictBaseNerveMap U₀)).app spaces.{u}) =
      (restrictBaseNerveMap U₀ ▷ _) ≫ (ihom.ev _).app spaces.{u} := by
    simp [MonoidalClosed.pre, MonoidalClosed.uncurry_eq]
  change uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ spaces.{u} g) ≫
      (MonoidalClosed.pre (restrictBaseNerveMap U₀)).app spaces.{u}) = _
  rw [uncurry_natural_left, hUnc, ← Category.assoc, whisker_exchange, Category.assoc]
  have h2 : _ ◁ SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ spaces.{u} g) ≫
      (ihom.ev _).app spaces.{u} =
      uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ spaces.{u} g)) :=
    (uncurry_eq _).symm
  rw [h2, h1, whiskerRight_fst_assoc]

/-- Generic helper: transferring `IsWeaklyContractible` along an isomorphism in an arbitrary small
category `I` (avoids unfolding `SmallEtaleQc X`). -/
private theorem isWeaklyContractible_of_diagram_iso {I : Type u} [SmallCategory I]
    (D : (SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op ⟶ spaces.{u})
    {a b : I} (eObj : b ≅ a)
    (h : IsWeaklyContractible (spaces.vertexEquiv
      (D.app (op ⦋0⦌) (printedYonedaEvaluationVertex (nerveVertex a)))).obj) :
    IsWeaklyContractible (spaces.vertexEquiv
      (D.app (op ⦋0⦌) (printedYonedaEvaluationVertex (nerveVertex b)))).obj := by
  let eEdge : Edge (nerveVertex (op a)) (nerveVertex (op b)) := nerve.edgeMk eObj.hom.op
  have hIsoOp : IsIso (homMk eEdge) := isIso_homMk_nerve_edgeMk eObj.op
  let D_op : (SSet.uliftFunctor.{u + 1, u}).obj (nerve Iᵒᵖ) ⟶ spaces.{u} :=
    (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).hom ≫ D
  let eU : Edge (X := (SSet.uliftFunctor.{u + 1, u}).obj (nerve Iᵒᵖ))
      (ULift.up (nerveVertex (op a))) (ULift.up (nerveVertex (op b))) :=
    Edge.mk (ULift.up eEdge.edge) (congrArg ULift.up eEdge.src_eq) (congrArg ULift.up eEdge.tgt_eq)
  have hIsoU : IsIso (homMk eU) := isIso_homMk_ulift eEdge hIsoOp
  have hIsoSp : IsIso ((mapHomotopyCategory D_op).map (homMk eU)) :=
    Functor.map_isIso (mapHomotopyCategory D_op) (homMk eU)
  let eSp : HomotopyCategory.mk (D_op.app (op ⦋0⦌) (ULift.up (nerveVertex (op a)))) ≅
      HomotopyCategory.mk (D_op.app (op ⦋0⦌) (ULift.up (nerveVertex (op b)))) :=
    @asIso _ _ _ _ ((mapHomotopyCategory D_op).map (homMk eU)) hIsoSp
  have hSrc : D_op.app (op ⦋0⦌) (ULift.up (nerveVertex (op a))) =
      D.app (op ⦋0⦌) (printedYonedaEvaluationVertex (nerveVertex a)) := by
    change D.app (op ⦋0⦌) (((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).hom).app (op ⦋0⦌)
      (ULift.up (nerveVertex (op a)))) = _
    congr 1
  have hTgt : D_op.app (op ⦋0⦌) (ULift.up (nerveVertex (op b))) =
      D.app (op ⦋0⦌) (printedYonedaEvaluationVertex (nerveVertex b)) := by
    change D.app (op ⦋0⦌) (((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).hom).app (op ⦋0⦌)
      (ULift.up (nerveVertex (op b)))) = _
    congr 1
  rw [← hTgt]
  exact isWeaklyContractible_of_spaces_iso eSp (hSrc.symm ▸ h)

/-- Restricting a Nisnevich ∞-sheaf `M ∈ nisnevichSheaves X` along `presheafRestrict U₀` produces
a presheaf on `SmallEtaleQc U₀.scheme` whose value at `EtaleQc.bot U₀.scheme` is weakly contractible. -/
private theorem isWeaklyContractible_restrict_bot (U₀ : EtaleQc X)
    (M : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌) :
    let c₀ := (equivSmallEtaleQc U₀.scheme).functor.obj (EtaleQc.bot U₀.scheme)
    IsWeaklyContractible (spaces.vertexEquiv
      (((functionSpaceVertexEquiv _ spaces.{u}).symm
        ((presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) M))).app (op ⦋0⦌)
        (printedYonedaEvaluationVertex (nerveVertex c₀)))).obj := by
  intro c₀
  let I_X := SmallEtaleQc X
  let cX : I_X := (equivSmallEtaleQc X).functor.obj (EtaleQc.bot X)
  let r₀ : I_X := (smallRestrictBase U₀).obj c₀
  let eObj : r₀ ≅ cX :=
    (equivSmallEtaleQc X).functor.mapIso
      ((EtaleQc.restrictBase U₀).mapIso
        ((equivSmallEtaleQc U₀.scheme).unitIso.app (EtaleQc.bot U₀.scheme)).symm ≪≫
        restrictBaseBotIso U₀)
  let D := (functionSpaceVertexEquiv _ spaces.{u}).symm ((nisnevichIncl X).app (op ⦋0⦌) M)
  rw [presheafRestrict_diagram]
  have hEval : (restrictBaseNerveMap U₀ ≫ D).app (op ⦋0⦌)
      (printedYonedaEvaluationVertex (nerveVertex c₀)) =
      D.app (op ⦋0⦌) (printedYonedaEvaluationVertex (nerveVertex r₀)) := by
    change D.app (op ⦋0⦌) ((restrictBaseNerveMap U₀).app (op ⦋0⦌)
      (printedYonedaEvaluationVertex (nerveVertex c₀))) = _
    congr 1; apply ULift.ext; apply opObjEquiv.injective
    exact ComposableArrows.ext₀ rfl
  rw [hEval]
  refine isWeaklyContractible_of_diagram_iso D eObj ?_
  exact isWeaklyContractible_kanValue_bot M

/-- Postcomposing `commSquareDiagram` with a functor `F` equals `commSquareDiagram` on the
mapped morphisms. -/
private theorem commSquareDiagram_comp_functor {A B : Type*} [Category A] [Category B]
    (F : A ⥤ B) {P W V U : A} (fst : P ⟶ W) (snd : P ⟶ V) (j : W ⟶ U) (q : V ⟶ U)
    (w : fst ≫ j = snd ≫ q) :
    commSquareDiagram.{u} fst snd j q w ⋙ F =
      commSquareDiagram.{u} (F.map fst) (F.map snd) (F.map j) (F.map q)
        (by rw [← F.map_comp, ← F.map_comp, w]) := by
  refine CategoryTheory.Functor.ext (fun s ↦ by
    obtain ⟨⟨a, c⟩⟩ := s; fin_cases a <;> fin_cases c <;> rfl) (fun {s₁ s₂} m ↦ ?_)
  by_cases hEq : s₁ = s₂
  · subst hEq; obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
  · obtain ⟨⟨p₁, q₁⟩⟩ := s₁; obtain ⟨⟨p₂, q₂⟩⟩ := s₂
    have hle : (p₁, q₁) ≤ (p₂, q₂) := ULift.up_le.1 (leOfHom m)
    have hne : (p₁, q₁) ≠ (p₂, q₂) := fun h ↦ hEq (by rw [h])
    have hcases :
        ((p₁, q₁) = (0, 0) ∧ (p₂, q₂) = (1, 0)) ∨
        ((p₁, q₁) = (0, 0) ∧ (p₂, q₂) = (0, 1)) ∨
        ((p₁, q₁) = (1, 0) ∧ (p₂, q₂) = (1, 1)) ∨
        ((p₁, q₁) = (0, 1) ∧ (p₂, q₂) = (1, 1)) ∨
        ((p₁, q₁) = (0, 0) ∧ (p₂, q₂) = (1, 1)) := by
      revert hle hne; decide +revert
    rcases hcases with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · cases Prod.mk.inj h1' with | intro x1 x2 =>
        subst x1 x2; cases Prod.mk.inj h2' with | intro y1 y2 =>
          subst y1 y2
          change F.map ((commSquareDiagram.{u} fst snd j q w).map m) =
            eqToHom rfl ≫ (commSquareDiagram.{u} _ _ _ _ _).map m ≫ eqToHom rfl
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
          exact (congrArg F.map (commSquareDiagram_map₁ fst snd j q w m)).trans
            (commSquareDiagram_map₁ (F.map fst) (F.map snd) (F.map j) (F.map q) _ m).symm
    · cases Prod.mk.inj h1' with | intro x1 x2 =>
        subst x1 x2; cases Prod.mk.inj h2' with | intro y1 y2 =>
          subst y1 y2
          change F.map ((commSquareDiagram.{u} fst snd j q w).map m) =
            eqToHom rfl ≫ (commSquareDiagram.{u} _ _ _ _ _).map m ≫ eqToHom rfl
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
          exact (congrArg F.map (commSquareDiagram_map₂ fst snd j q w m)).trans
            (commSquareDiagram_map₂ (F.map fst) (F.map snd) (F.map j) (F.map q) _ m).symm
    · cases Prod.mk.inj h1' with | intro x1 x2 =>
        subst x1 x2; cases Prod.mk.inj h2' with | intro y1 y2 =>
          subst y1 y2
          change F.map ((commSquareDiagram.{u} fst snd j q w).map m) =
            eqToHom rfl ≫ (commSquareDiagram.{u} _ _ _ _ _).map m ≫ eqToHom rfl
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
          exact (congrArg F.map (commSquareDiagram_map₃ fst snd j q w m)).trans
            (commSquareDiagram_map₃ (F.map fst) (F.map snd) (F.map j) (F.map q) _ m).symm
    · cases Prod.mk.inj h1' with | intro x1 x2 =>
        subst x1 x2; cases Prod.mk.inj h2' with | intro y1 y2 =>
          subst y1 y2
          change F.map ((commSquareDiagram.{u} fst snd j q w).map m) =
            eqToHom rfl ≫ (commSquareDiagram.{u} _ _ _ _ _).map m ≫ eqToHom rfl
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
          exact (congrArg F.map (commSquareDiagram_map₄ fst snd j q w m)).trans
            (commSquareDiagram_map₄ (F.map fst) (F.map snd) (F.map j) (F.map q) _ m).symm
    · cases Prod.mk.inj h1' with | intro x1 x2 =>
        subst x1 x2; cases Prod.mk.inj h2' with | intro y1 y2 =>
          subst y1 y2
          let m₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩ :=
            homOfLE (ULift.up_le.2 (by decide : ((0 : Fin 2), (0 : Fin 2)) ≤ (1, 0)))
          let m₃ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ :=
            homOfLE (ULift.up_le.2 (by decide : ((1 : Fin 2), (0 : Fin 2)) ≤ (1, 1)))
          have hm : m = m₁ ≫ m₃ := Subsingleton.elim _ _
          change F.map ((commSquareDiagram.{u} fst snd j q w).map m) =
            eqToHom rfl ≫ (commSquareDiagram.{u} _ _ _ _ _).map m ≫ eqToHom rfl
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, hm,
            Functor.map_comp, Functor.map_comp, Functor.map_comp]
          have hw' : F.map fst ≫ F.map j = F.map snd ≫ F.map q := by
            rw [← F.map_comp, ← F.map_comp, w]
          have h1 := (congrArg F.map (commSquareDiagram_map₁ fst snd j q w m₁)).trans
            (commSquareDiagram_map₁ (F.map fst) (F.map snd) (F.map j) (F.map q) hw' m₁).symm
          have h3 := (congrArg F.map (commSquareDiagram_map₃ fst snd j q w m₃)).trans
            (commSquareDiagram_map₃ (F.map fst) (F.map snd) (F.map j) (F.map q) hw' m₃).symm
          exact congrArg₂ (· ≫ ·) h1 h3

/-- Generic helper: naturally isomorphic functors `F₁ ≅ F₂ : A ⥤ B` induce homotopic maps on
universe-lifted opposite nerves (isolated over generic small categories to avoid unfolding
`SmallEtaleQc X`). -/
private theorem areHomotopic_ulift_op_nerveMap_of_natIso {A B : Type u}
    [SmallCategory A] [SmallCategory B] {F₁ F₂ : A ⥤ B} (θ : F₁ ≅ F₂) :
    AreHomotopic
      ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (nerveMap F₁)))
      ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (nerveMap F₂))) := by
  have hHomOp : AreHomotopic (nerveMap F₁.op) (nerveMap F₂.op) :=
    areHomotopic_nerveMap_of_natIso (NatIso.op θ).symm
  let : ((nerve B).op).Quasicategory := quasicategory_op
  have hNatOp (F : A ⥤ B) :
      nerveMap F.op ≫ (nerveOpIso B).hom =
        (nerveOpIso A).hom ≫ SSet.opFunctor.map (nerveMap F) := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c
    rfl
  have hHomNerveOp : AreHomotopic
      (SSet.opFunctor.map (nerveMap F₁)) (SSet.opFunctor.map (nerveMap F₂)) := by
    have hL : SSet.opFunctor.map (nerveMap F₁) =
        (nerveOpIso A).inv ≫ nerveMap F₁.op ≫ (nerveOpIso B).hom :=
      (Iso.eq_inv_comp _).2 (hNatOp F₁).symm
    have hR : SSet.opFunctor.map (nerveMap F₂) =
        (nerveOpIso A).inv ≫ nerveMap F₂.op ≫ (nerveOpIso B).hom :=
      (Iso.eq_inv_comp _).2 (hNatOp F₂).symm
    rw [hL, hR]
    exact (hHomOp.comp_right (nerveOpIso B).hom).comp_left (nerveOpIso A).inv
  exact hHomNerveOp.uliftFunctor_map.{u, u + 1}

/-- Helper natural isomorphism comparing the restricted square in `SmallEtaleQc X` with the
square formed directly from the restricted morphisms `r.map j`, `r.map q`. -/
private def restrictSquareNatIso (U₀ : EtaleQc X)
    {U W V : EtaleQc U₀.scheme} (j : W ⟶ U) (q : V ⟶ U) :
    let eU := (equivSmallEtaleQc U₀.scheme).functor
    let eX := (equivSmallEtaleQc X).functor
    let r := EtaleQc.restrictBase U₀
    let sqU : SquarePoset.{u} ⥤ SmallEtaleQc U₀.scheme :=
      commSquareDiagram.{u} (eU.map (EtaleQc.pbFst j q)) (eU.map (EtaleQc.pbSnd j q))
        (eU.map j) (eU.map q)
        (by rw [← eU.map_comp, ← eU.map_comp, EtaleQc.pb_condition j q])
    let sqX : SquarePoset.{u} ⥤ SmallEtaleQc X :=
      commSquareDiagram.{u} (eX.map (EtaleQc.pbFst (r.map j) (r.map q)))
        (eX.map (EtaleQc.pbSnd (r.map j) (r.map q))) (eX.map (r.map j)) (eX.map (r.map q))
        (by rw [← eX.map_comp, ← eX.map_comp, EtaleQc.pb_condition (r.map j) (r.map q)])
    sqU ⋙ smallRestrictBase U₀ ≅ sqX := by
  intro eU eX r sqU sqX
  let sqE_U : SquarePoset.{u} ⥤ EtaleQc U₀.scheme :=
    commSquareDiagram.{u} (EtaleQc.pbFst j q) (EtaleQc.pbSnd j q) j q (EtaleQc.pb_condition j q)
  let sqE_X : SquarePoset.{u} ⥤ EtaleQc X :=
    commSquareDiagram.{u} (EtaleQc.pbFst (r.map j) (r.map q)) (EtaleQc.pbSnd (r.map j) (r.map q))
      (r.map j) (r.map q) (EtaleQc.pb_condition (r.map j) (r.map q))
  have h1 : sqU = sqE_U ⋙ eU := (commSquareDiagram_comp_functor eU _ _ _ _ _).symm
  have h2 : sqX = sqE_X ⋙ eX := (commSquareDiagram_comp_functor eX _ _ _ _ _).symm
  let h3 : sqE_U ⋙ r ≅ sqE_X :=
    NatIso.ofComponents (fun s ↦
      match s with
      | ⟨(0, 0)⟩ => restrictBasePbIso U₀ j q
      | ⟨(1, 0)⟩ => Iso.refl _
      | ⟨(0, 1)⟩ => Iso.refl _
      | ⟨(1, 1)⟩ => Iso.refl _) (fun {s₁ s₂} m ↦ by
      by_cases hEq : s₁ = s₂
      · subst hEq; obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _; simp
      · obtain ⟨⟨p₁, q₁⟩⟩ := s₁; obtain ⟨⟨p₂, q₂⟩⟩ := s₂
        have hle : (p₁, q₁) ≤ (p₂, q₂) := ULift.up_le.1 (leOfHom m)
        have hne : (p₁, q₁) ≠ (p₂, q₂) := fun h ↦ hEq (by rw [h])
        have hcases :
            ((p₁, q₁) = (0, 0) ∧ (p₂, q₂) = (1, 0)) ∨
            ((p₁, q₁) = (0, 0) ∧ (p₂, q₂) = (0, 1)) ∨
            ((p₁, q₁) = (1, 0) ∧ (p₂, q₂) = (1, 1)) ∨
            ((p₁, q₁) = (0, 1) ∧ (p₂, q₂) = (1, 1)) ∨
            ((p₁, q₁) = (0, 0) ∧ (p₂, q₂) = (1, 1)) := by
          revert hle hne; decide +revert
        rcases hcases with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · cases Prod.mk.inj h1' with | intro x1 x2 =>
            subst x1 x2; cases Prod.mk.inj h2' with | intro y1 y2 =>
              subst y1 y2; apply EtaleQc.hom_ext
              dsimp only [sqE_U, sqE_X, Functor.comp_map]
              rw [commSquareDiagram_map₁, commSquareDiagram_map₁]
              change ((r.map (EtaleQc.pbFst j q)).hom.left ≫ 𝟙 _) =
                (𝟙 _ ≫ (EtaleQc.pbFst (r.map j) (r.map q)).hom.left)
              rw [Category.comp_id, Category.id_comp]; rfl
        · cases Prod.mk.inj h1' with | intro x1 x2 =>
            subst x1 x2; cases Prod.mk.inj h2' with | intro y1 y2 =>
              subst y1 y2; apply EtaleQc.hom_ext
              dsimp only [sqE_U, sqE_X, Functor.comp_map]
              rw [commSquareDiagram_map₂, commSquareDiagram_map₂]
              change ((r.map (EtaleQc.pbSnd j q)).hom.left ≫ 𝟙 _) =
                (𝟙 _ ≫ (EtaleQc.pbSnd (r.map j) (r.map q)).hom.left)
              rw [Category.comp_id, Category.id_comp]; rfl
        · cases Prod.mk.inj h1' with | intro x1 x2 =>
            subst x1 x2; cases Prod.mk.inj h2' with | intro y1 y2 =>
              subst y1 y2; apply EtaleQc.hom_ext
              dsimp only [sqE_U, sqE_X, Functor.comp_map]
              rw [commSquareDiagram_map₃, commSquareDiagram_map₃]
              change ((r.map j).hom.left ≫ 𝟙 _) = (𝟙 _ ≫ (r.map j).hom.left)
              rw [Category.comp_id, Category.id_comp]
        · cases Prod.mk.inj h1' with | intro x1 x2 =>
            subst x1 x2; cases Prod.mk.inj h2' with | intro y1 y2 =>
              subst y1 y2; apply EtaleQc.hom_ext
              dsimp only [sqE_U, sqE_X, Functor.comp_map]
              rw [commSquareDiagram_map₄, commSquareDiagram_map₄]
              change ((r.map q).hom.left ≫ 𝟙 _) = (𝟙 _ ≫ (r.map q).hom.left)
              rw [Category.comp_id, Category.id_comp]
        · cases Prod.mk.inj h1' with | intro x1 x2 =>
            subst x1 x2; cases Prod.mk.inj h2' with | intro y1 y2 =>
              subst y1 y2
              let m₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩ :=
                homOfLE (ULift.up_le.2 (by decide : ((0 : Fin 2), (0 : Fin 2)) ≤ (1, 0)))
              let m₃ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ :=
                homOfLE (ULift.up_le.2 (by decide : ((1 : Fin 2), (0 : Fin 2)) ≤ (1, 1)))
              have hm : m = m₁ ≫ m₃ := Subsingleton.elim _ _
              rw [hm, Functor.map_comp, Functor.map_comp]
              apply EtaleQc.hom_ext
              dsimp only [sqE_U, sqE_X, Functor.comp_map]
              rw [commSquareDiagram_map₁, commSquareDiagram_map₁,
                commSquareDiagram_map₃, commSquareDiagram_map₃]
              change (((r.map (EtaleQc.pbFst j q)).hom.left ≫ (r.map j).hom.left) ≫ 𝟙 _) =
                (𝟙 _ ≫ (EtaleQc.pbFst (r.map j) (r.map q)).hom.left ≫ (r.map j).hom.left)
              rw [Category.comp_id, Category.id_comp]; rfl)
  exact eqToIso (by rw [h1]; rfl) ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerRight
        (Functor.isoWhiskerLeft sqE_U (equivSmallEtaleQc U₀.scheme).unitIso.symm) r) eX ≪≫
    Functor.isoWhiskerRight h3 eX ≪≫
    eqToIso h2.symm

/-- Generic helper: transferring `IsLimitDiagram` of a site presheaf cone along a functor
`F : I₁ ⥤ I₂` when `sq₁ ⋙ F ≅ sq₂` (isolated over generic small categories). -/
private theorem isLimitDiagram_sitePresheafCone_of_natIso {I₁ I₂ : Type u}
    [SmallCategory I₁] [SmallCategory I₂] (F : I₁ ⥤ I₂)
    (sq₁ : SquarePoset.{u} ⥤ I₁) (sq₂ : SquarePoset.{u} ⥤ I₂)
    (θ : sq₁ ⋙ F ≅ sq₂)
    (D : (SSet.uliftFunctor.{u + 1, u}).obj (nerve I₂).op ⟶ spaces.{u}) :
    let b₁ : simplicialRightCone (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⟶
        (SSet.uliftFunctor.{u + 1, u}).obj (nerve I₁) :=
      horn20RightConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom ≫
        squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq₁)
    let b₂ : simplicialRightCone (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⟶
        (SSet.uliftFunctor.{u + 1, u}).obj (nerve I₂) :=
      horn20RightConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom ≫
        squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sq₂)
    IsLimitDiagram (siteOppositeCocone b₂ ≫ D) →
    IsLimitDiagram (siteOppositeCocone b₁ ≫
      (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (nerveMap F)) ≫ D) := by
  intro b₁ b₂ hLim
  have hComp : nerveMap sq₁ ≫ nerveMap F = nerveMap (sq₁ ⋙ F) := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro c; rfl
  have hHomUlift : AreHomotopic
      ((SSet.uliftFunctor.{u + 1, u}).map
        (SSet.opFunctor.map (nerveMap sq₁) ≫ SSet.opFunctor.map (nerveMap F)))
      ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (nerveMap sq₂))) := by
    rw [← SSet.opFunctor.map_comp, hComp]
    exact areHomotopic_ulift_op_nerveMap_of_natIso θ
  let bBase : simplicialRightCone (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve SquarePoset.{u}) :=
    horn20RightConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom ≫ squareNerveLiftCat
  have hSoc₁ : siteOppositeCocone b₁ ≫
      (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (nerveMap F)) =
      siteOppositeCocone bBase ≫
      (SSet.uliftFunctor.{u + 1, u}).map
        (SSet.opFunctor.map (nerveMap sq₁) ≫ SSet.opFunctor.map (nerveMap F)) := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl
  have hSoc₂ : siteOppositeCocone b₂ =
      siteOppositeCocone bBase ≫
      (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (nerveMap sq₂)) := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl
  have hHomCone : AreHomotopic
      (siteOppositeCocone b₁ ≫
        (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (nerveMap F)) ≫ D)
      (siteOppositeCocone b₂ ≫ D) := by
    rw [← Category.assoc, hSoc₁, hSoc₂]
    exact (hHomUlift.comp_left _).comp_right D
  exact (isLimitDiagram_iff_of_areHomotopic hHomCone).2 hLim

/-- For any Nisnevich distinguished square `(j, q)` in `EtaleQc U₀.scheme` and any
`M ∈ nisnevichSheaves X`, the site presheaf cone of `presheafRestrict U₀ M` is a limit cone. -/
private theorem isLimitDiagram_sitePresheafCone_restrict (U₀ : EtaleQc X)
    {U W V : EtaleQc U₀.scheme} (j : W ⟶ U) (q : V ⟶ U)
    (hDist : IsNisnevichDistinguished j.hom.left q.hom.left)
    (M : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌) :
    let I_U := SmallEtaleQc U₀.scheme
    let eU := (equivSmallEtaleQc U₀.scheme).functor
    let sqU : SquarePoset.{u} ⥤ I_U :=
      commSquareDiagram.{u} (eU.map (EtaleQc.pbFst j q)) (eU.map (EtaleQc.pbSnd j q))
        (eU.map j) (eU.map q)
        (by rw [← eU.map_comp, ← eU.map_comp, EtaleQc.pb_condition j q])
    let bU : simplicialRightCone (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⟶
        (SSet.uliftFunctor.{u + 1, u}).obj (nerve I_U) :=
      horn20RightConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom ≫
        squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sqU)
    IsLimitDiagram (sitePresheafCone ((presheafRestrict U₀).app (op ⦋0⦌)
      ((nisnevichIncl X).app (op ⦋0⦌) M)) bU) := by
  intro I_U eU sqU bU
  let r := EtaleQc.restrictBase U₀
  let eX := (equivSmallEtaleQc X).functor
  let sqX : SquarePoset.{u} ⥤ SmallEtaleQc X :=
    commSquareDiagram.{u} (eX.map (EtaleQc.pbFst (r.map j) (r.map q)))
      (eX.map (EtaleQc.pbSnd (r.map j) (r.map q))) (eX.map (r.map j)) (eX.map (r.map q))
      (by rw [← eX.map_comp, ← eX.map_comp, EtaleQc.pb_condition (r.map j) (r.map q)])
  let D := (functionSpaceVertexEquiv _ spaces.{u}).symm ((nisnevichIncl X).app (op ⦋0⦌) M)
  have hConeL : sitePresheafCone ((presheafRestrict U₀).app (op ⦋0⦌)
      ((nisnevichIncl X).app (op ⦋0⦌) M)) bU =
      siteOppositeCocone bU ≫ restrictBaseNerveMap U₀ ≫ D := by
    dsimp only [sitePresheafCone]
    rw [presheafRestrict_diagram]
  rw [hConeL]
  exact isLimitDiagram_sitePresheafCone_of_natIso (smallRestrictBase U₀) sqU sqX
    (restrictSquareNatIso U₀ j q) D
    (isLimitDiagram_sitePresheafCone_of_mem_nisnevichSheaves (r.map j) (r.map q) hDist M)

/-! ### Section 2c: Basepoint edge, `SlicePullback` fiber `E`, and strictification -/

/-- `EtaleQc.base Y` is terminal in `EtaleQc Y`. -/
private def isTerminal_etaleQc_base (Y : Scheme.{u}) [CompactSpace Y] : IsTerminal (EtaleQc.base Y) :=
  IsTerminal.ofUniqueHom
    (fun V ↦ EtaleQc.homMk V.hom (Category.comp_id V.hom))
    (fun V m ↦ EtaleQc.hom_ext (by
      have h : m.hom.left ≫ 𝟙 Y = V.hom := EtaleQc.hom_w m
      exact (Category.comp_id m.hom.left).symm.trans h))

/-- The image of `EtaleQc.base Y` in `SmallEtaleQc Y` is terminal. -/
private def isTerminal_smallEtaleQc_base (Y : Scheme.{u}) [IsLocallyNoetherian Y]
    [CompactSpace Y] :
    IsTerminal ((equivSmallEtaleQc Y).functor.obj (EtaleQc.base Y)) :=
  IsTerminal.ofUniqueHom
    (fun c ↦ (equivSmallEtaleQc Y).counitIso.inv.app c ≫
      (equivSmallEtaleQc Y).functor.map
        ((isTerminal_etaleQc_base Y).from ((equivSmallEtaleQc Y).inverse.obj c)))
    (fun c m ↦ by
      apply (equivSmallEtaleQc Y).fullyFaithfulInverse.map_injective
      exact ((isTerminal_etaleQc_base Y).ofIso
        ((equivSmallEtaleQc Y).unitIso.app (EtaleQc.base Y))).hom_ext _ _)

/-- The vertex of `nerve (SmallEtaleQc Y)` corresponding to `EtaleQc.base Y` is final. -/
private theorem isFinal_smallEtaleQc_base (Y : Scheme.{u}) [IsLocallyNoetherian Y]
    [CompactSpace Y] :
    IsFinal (nerve (SmallEtaleQc Y))
      (nerveVertex ((equivSmallEtaleQc Y).functor.obj (EtaleQc.base Y))) :=
  (isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨isTerminal_smallEtaleQc_base Y⟩

/-- The Yoneda image of `EtaleQc.base Y`, which is a final presheaf on `SmallEtaleQc Y` and
corepresents evaluation at `EtaleQc.base Y`. -/
private abbrev baseTerminalPresheaf (Y : Scheme.{u}) [IsLocallyNoetherian Y] [CompactSpace Y] :
    (printedPresheaves (nerve (SmallEtaleQc Y))) _⦋0⦌ :=
  printedYonedaVertex (nerveVertex ((equivSmallEtaleQc Y).functor.obj (EtaleQc.base Y)))

/-- `baseTerminalPresheaf Y` is final in `printedPresheaves (nerve (SmallEtaleQc Y))`. -/
private theorem isFinal_baseTerminalPresheaf (Y : Scheme.{u}) [IsLocallyNoetherian Y]
    [CompactSpace Y] :
    IsFinal (printedPresheaves (nerve (SmallEtaleQc Y))) (baseTerminalPresheaf Y) :=
  isFinal_printedYonedaVertex (isFinal_smallEtaleQc_base Y)

/-- Every value of `baseTerminalPresheaf Y` is final in `spaces`. -/
private theorem isFinal_eval_baseTerminalPresheaf (Y : Scheme.{u}) [IsLocallyNoetherian Y]
    [CompactSpace Y]
    (v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (SmallEtaleQc Y)).op) _⦋0⦌) :
    IsFinal spaces.{u} ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) (baseTerminalPresheaf Y)) :=
  (presheaves.isLeftExact_value _ v).isFinal_image (isFinal_baseTerminalPresheaf Y)

/-- Any site presheaf cone of `baseTerminalPresheaf Y` is a limit cone (all values are final). -/
private theorem isLimitDiagram_sitePresheafCone_baseTerminal (Y : Scheme.{u})
    [IsLocallyNoetherian Y] [CompactSpace Y] {K : SSet.{u + 1}}
    (b : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve (SmallEtaleQc Y))) :
    IsLimitDiagram (sitePresheafCone (baseTerminalPresheaf Y) b) := by
  refine isLimitDiagram_of_all_isFinal _ fun v ↦ ?_
  have hEv : ((functionSpaceVertexEquiv _ spaces.{u}).symm (baseTerminalPresheaf Y)).app (op ⦋0⦌)
      ((siteOppositeCocone b).app (op ⦋0⦌) v) =
      (evalAtVertex ((siteOppositeCocone b).app (op ⦋0⦌) v) spaces.{u}).app (op ⦋0⦌)
        (baseTerminalPresheaf Y) :=
    (eval_vertex (baseTerminalPresheaf Y) _).symm
  change IsFinal spaces.{u} (((functionSpaceVertexEquiv _ spaces.{u}).symm
    (baseTerminalPresheaf Y)).app (op ⦋0⦌) ((siteOppositeCocone b).app (op ⦋0⦌) v))
  rw [hEv]
  exact isFinal_eval_baseTerminalPresheaf Y _

/-- Under `horn22LeftConeIsoSquare.hom`, the cone vertex maps to `(0, 0)` of `Δ[1] ⊗ Δ[1]`. -/
private theorem horn22LeftConeIsoSquare_hom_apex :
    (horn22LeftConeIsoSquare.{u + 1}.hom).app (op ⦋0⦌)
      (simplicialLeftConeVertex (horn 2 (2 : Fin 3) : SSet.{u + 1})) =
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
  have h := congrArg SSet.yonedaEquiv (bookCospanApexInSquare.{u + 1})
  rw [Equiv.apply_symm_apply] at h
  change SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1})
    (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫ horn22LeftConeIsoSquare.{u + 1}.hom) = _ at h
  rw [SSet.yonedaEquiv_comp] at h
  exact h.trans (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl))

/-- Evaluating a pullback square `s` of presheaves at the vertices of `horn22LeftConeIsoSquare`:
the cone vertex lands on the top-left corner `x`, and each base vertex lands on one of `{a, b, c}`. -/
private theorem isLimitDiagram_sitePresheafCone_pullback_vertex {I : Type u} [SmallCategory I]
    {K : SSet.{u + 1}}
    (c : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op)
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ printedPresheaves (nerve I)}
    (hs : IsPullbackSquare s)
    {x a b d : (printedPresheaves (nerve I)) _⦋0⦌}
    (hx : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) = x)
    (ha : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) = a)
    (hb : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) = b)
    (hd : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) = d)
    (hLimA : IsLimitDiagram (c ≫ (functionSpaceVertexEquiv _ spaces.{u}).symm a))
    (hLimB : IsLimitDiagram (c ≫ (functionSpaceVertexEquiv _ spaces.{u}).symm b))
    (hLimD : IsLimitDiagram (c ≫ (functionSpaceVertexEquiv _ spaces.{u}).symm d)) :
    IsLimitDiagram (c ≫ (functionSpaceVertexEquiv _ spaces.{u}).symm x) := by
  let q : simplicialLeftCone (horn 2 (2 : Fin 3) : SSet.{u + 1}) ⟶ printedPresheaves (nerve I) :=
    horn22LeftConeIsoSquare.{u + 1}.hom ≫ s
  have hqLim : IsLimitDiagram q := hs
  have hqPt : ∀ v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op) _⦋0⦌,
      IsLimitDiagram (q ≫ evalAtVertex v spaces.{u}) := by
    have hVal : ∀ v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op) _⦋0⦌,
        ∃ c' : simplicialLeftCone (horn 2 (2 : Fin 3) : SSet.{u + 1}) ⟶ spaces.{u},
          simplicialLeftConeDiagram.app _ ≫ c' =
            (simplicialLeftConeDiagram.app _ ≫ q) ≫ evalAtVertex v spaces.{u} ∧
          IsLimitDiagram c' := by
      intro v
      have : ((𝟭 SSet.{u + 1}).obj (horn 2 (2 : Fin 3) : SSet.{u + 1})).Finite :=
        inferInstanceAs ((horn 2 (2 : Fin 3) : SSet.{u + 1}).Finite)
      obtain ⟨c₀, hc₀⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
        admitsFiniteColimits_op_spaces (horn 2 (2 : Fin 3) : SSet.{u + 1})
        ((simplicialLeftConeDiagram.app _ ≫ q) ≫ evalAtVertex v spaces.{u})
      let r := (simplicialOvercategoryVertexEquiv _ c₀).val
      exact ⟨r, (simplicialOvercategoryVertexEquiv _ c₀).property,
        (isInfinityLimit_iff_isLimitDiagram _ c₀).1 hc₀⟩
    exact (isLimitDiagram_functor_iff q hVal).1 hqLim
  have hApex : q.app (op ⦋0⦌) (simplicialLeftConeVertex (horn 2 (2 : Fin 3) : SSet.{u + 1})) = x := by
    change s.app (op ⦋0⦌) ((horn22LeftConeIsoSquare.{u + 1}.hom).app (op ⦋0⦌)
      (simplicialLeftConeVertex (horn 2 (2 : Fin 3) : SSet.{u + 1}))) = x
    rw [horn22LeftConeIsoSquare_hom_apex, hx]
  have hBase : ∀ k : (horn 2 (2 : Fin 3) : SSet.{u + 1}) _⦋0⦌,
      IsLimitDiagram (c ≫ (functionSpaceVertexEquiv _ spaces.{u}).symm
        (q.app (op ⦋0⦌) (leftConeBaseVertex k))) := by
    intro k
    let pt := (horn22LeftConeIsoSquare.{u + 1}.hom).app (op ⦋0⦌) (leftConeBaseVertex k)
    have hne : pt ≠ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
      intro hEq
      have hInj : Function.Injective ((horn22LeftConeIsoSquare.{u + 1}.hom).app (op ⦋0⦌)) :=
        (isIso_iff_bijective _).1 (inferInstance : IsIso _) |>.1
      have hV : leftConeBaseVertex k =
          simplicialLeftConeVertex (horn 2 (2 : Fin 3) : SSet.{u + 1}) :=
        hInj (hEq.trans horn22LeftConeIsoSquare_hom_apex.symm)
      rw [simplicialLeftConeVertex_eq] at hV
      have h3 : (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
          DiagramDecomposition.concreteJoinComparison _ _).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) =
          (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
          DiagramDecomposition.concreteJoinComparison _ _).app (op ⦋0⦌) k :=
        congrArg ((DiagramDecomposition.concreteJoinComparison _ _).app (op ⦋0⦌)) hV.symm
      rw [DiagramDecomposition.simplicialJoinInl_concreteJoinComparison,
        DiagramDecomposition.simplicialJoinInr_concreteJoinComparison] at h3
      exact DiagramDecompositionRetraction.Assembly.Shape.noConfusion
        (DiagramDecomposition.CutFamily.Simplex.mk.inj h3).1
    obtain ⟨i₁, hi₁⟩ := stdSimplex.obj₀Equiv.symm.surjective pt.1
    obtain ⟨i₂, hi₂⟩ := stdSimplex.obj₀Equiv.symm.surjective pt.2
    have hpt : pt = (stdSimplex.obj₀Equiv.symm i₁, stdSimplex.obj₀Equiv.symm i₂) :=
      Prod.ext hi₁.symm hi₂.symm
    have hGoal : ∀ p : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌,
        p ≠ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) →
        p = (stdSimplex.obj₀Equiv.symm i₁, stdSimplex.obj₀Equiv.symm i₂) →
        IsLimitDiagram (c ≫ (functionSpaceVertexEquiv _ spaces.{u}).symm (s.app (op ⦋0⦌) p)) := by
      rintro _ hp rfl
      match i₁, i₂ with
      | 0, 0 => exact absurd rfl hp
      | 0, 1 => rw [hb]; exact hLimB
      | 1, 0 => rw [ha]; exact hLimA
      | 1, 1 => rw [hd]; exact hLimD
    exact hGoal pt hne hpt
  have hRes := isLimitDiagram_comp_of_pointwise c q (fun y ↦ hqPt _) hBase
  rwa [hApex] at hRes

/-- Corner values of a square `s : Δ[1] ⊗ Δ[1] ⟶ C` given `IsSquareWithSides s xa xb ac bc`. -/
private theorem isSquareWithSides_corners {C : SSet.{u}} {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {x a b d : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a d} {bc : Edge b d}
    (h : IsSquareWithSides s xa xb ac bc) :
    s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) = x ∧
    s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) = a ∧
    s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) = b ∧
    s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) = d := by
  have hEval (i j : Fin 2) :
      s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) =
        SSet.yonedaEquiv
          (SSet.const (stdSimplex.obj₀Equiv.symm i) ≫
            lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ s) := by
    let p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
      (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)
    have hL : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) =
        SSet.const p := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, SSet.const_comp]; rfl
      · rw [Category.assoc, lift_snd, SSet.comp_const, SSet.const_comp]; rfl
    rw [← Category.assoc, hL, SSet.const_comp, SSet.yonedaEquiv_const]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hEval 0 0, ← h.left, ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, xa.src_eq]
  · rw [hEval 1 0, ← h.left, ← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, xa.tgt_eq]
  · rw [hEval 0 1, ← h.right, ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, bc.src_eq]
  · rw [hEval 1 1, ← h.right, ← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, bc.tgt_eq]

/-- Generic strictification of an excision presheaf `E ∈ printedPresheaves (nerve (SmallEtaleQc Y))`
whose value at `EtaleQc.bot Y` is weakly contractible and which sends Nisnevich distinguished
squares to limit cones: `E` rectifies to a strict Kan-complex presheaf `G_E` whose pullback along
`(equivSmallEtaleQc Y).functor` satisfies `IsNisnevichKanSheaf`. -/
private theorem exists_strictNisnevichKanSheaf_of_excision {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (E : (printedPresheaves (nerve (SmallEtaleQc Y))) _⦋0⦌)
    (hBot : IsWeaklyContractible (spaces.vertexEquiv
      (((functionSpaceVertexEquiv _ spaces.{u}).symm E).app (op ⦋0⦌)
        (printedYonedaEvaluationVertex (nerveVertex
          ((equivSmallEtaleQc Y).functor.obj (EtaleQc.bot Y)))))).obj)
    (hSq : ∀ {U W V : EtaleQc Y} (j : W ⟶ U) (q : V ⟶ U),
      IsNisnevichDistinguished j.hom.left q.hom.left →
      let eY := (equivSmallEtaleQc Y).functor
      let sqY : SquarePoset.{u} ⥤ SmallEtaleQc Y :=
        commSquareDiagram.{u} (eY.map (EtaleQc.pbFst j q)) (eY.map (EtaleQc.pbSnd j q))
          (eY.map j) (eY.map q)
          (by rw [← eY.map_comp, ← eY.map_comp, EtaleQc.pb_condition j q])
      let bY : simplicialRightCone (horn 2 (0 : Fin 3) : SSet.{u + 1}) ⟶
          (SSet.uliftFunctor.{u + 1, u}).obj (nerve (SmallEtaleQc Y)) :=
        horn20RightConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom ≫
          squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map (nerveMap sqY)
      IsLimitDiagram (sitePresheafCone E bY)) :
    ∃ (G : (SmallEtaleQc Y)ᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex),
      AreHomotopic
        ((functionSpaceVertexEquiv _ spaces.{u}).symm E)
        ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso (SmallEtaleQc Y)).inv ≫
          strictKanDiagramNerve G hG) ∧
      IsNisnevichKanSheaf ((equivSmallEtaleQc Y).functor.op ⋙ G) := by
  let I := SmallEtaleQc Y
  let E₀ : (SSet.uliftFunctor.{u + 1, u}).obj (nerve Iᵒᵖ) ⟶ spaces.{u} :=
    (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).hom ≫
      (functionSpaceVertexEquiv _ spaces.{u}).symm E
  obtain ⟨G, hG, hHom₀⟩ := exists_strictKanDiagramNerve_areHomotopic E₀
  have hHom : AreHomotopic
      ((functionSpaceVertexEquiv _ spaces.{u}).symm E)
      ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫ strictKanDiagramNerve G hG) := by
    have h1 := hHom₀.comp_left ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv)
    have h2 : (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫ E₀ =
        (functionSpaceVertexEquiv _ spaces.{u}).symm E := by
      dsimp only [E₀]
      rw [← Category.assoc, ← (SSet.uliftFunctor.{u + 1, u}).map_comp, Iso.inv_hom_id,
        (SSet.uliftFunctor.{u + 1, u}).map_id, Category.id_comp]
    rwa [h2] at h1
  refine ⟨G, hG, hHom, ⟨fun U ↦ hG _, ?_, ?_⟩⟩
  · let c₀ : I := (equivSmallEtaleQc Y).functor.obj (EtaleQc.bot Y)
    let v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op) _⦋0⦌ :=
      printedYonedaEvaluationVertex (nerveVertex c₀)
    obtain ⟨eF⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hHom
    let ev := evalAtVertex v spaces.{u}
    have h1 : ev.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _
        ((functionSpaceVertexEquiv _ _).symm E)) =
        ((functionSpaceVertexEquiv _ _).symm E).app (op ⦋0⦌) v := by
      rw [eval_vertex, diagramOf, Equiv.symm_apply_apply]
    have h2 : ev.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _
        ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫ strictKanDiagramNerve G hG)) =
        ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫
          strictKanDiagramNerve G hG).app (op ⦋0⦌) v := by
      rw [eval_vertex, diagramOf, Equiv.symm_apply_apply]
    let eV := eqToIso (congrArg HomotopyCategory.mk h1.symm) ≪≫
      (mapHomotopyCategory ev).mapIso eF ≪≫ eqToIso (congrArg HomotopyCategory.mk h2)
    have hTgt : (spaces.vertexEquiv (((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫
        strictKanDiagramNerve G hG).app (op ⦋0⦌) v)).obj = G.obj (op c₀) := by
      have hv1 : ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv).app (op ⦋0⦌) v =
          ULift.up (nerveVertex (op c₀)) := by
        apply ULift.ext
        exact ComposableArrows.ext₀ rfl
      change (spaces.vertexEquiv ((strictKanDiagramNerve G hG).app (op ⦋0⦌)
        (((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv).app (op ⦋0⦌) v))).obj = _
      rw [hv1]
      exact congrArg ObjectProperty.FullSubcategory.obj
        (spaces.vertexEquiv_ofKan ⟨G.obj (op c₀), hG (op c₀)⟩)
    rw [← hTgt]
    exact isWeaklyContractible_of_spaces_iso eV hBot
  · intro U W V j q hDist
    let eY := (equivSmallEtaleQc Y).functor
    have hw : eY.map (EtaleQc.pbFst j q) ≫ eY.map j = eY.map (EtaleQc.pbSnd j q) ≫ eY.map q := by
      rw [← eY.map_comp, ← eY.map_comp, EtaleQc.pb_condition j q]
    let bY := horn20RightConeIsoSquare.{u + 1}.hom ≫ squareIsoNerve.{u + 1}.hom ≫
      squareNerveLiftCat ≫ (SSet.uliftFunctor.{u + 1, u}).map
        (nerveMap (commSquareDiagram.{u} (eY.map (EtaleQc.pbFst j q)) (eY.map (EtaleQc.pbSnd j q))
          (eY.map j) (eY.map q) hw))
    have hLimE : IsLimitDiagram (sitePresheafCone E bY) := hSq j q hDist
    have hLimG := (isLimitDiagram_iff_of_areHomotopic (hHom.comp_left (siteOppositeCocone bY))).1 hLimE
    exact isHomotopyCartesian_of_isLimitDiagram_strictSiteCone G hG
      (eY.map (EtaleQc.pbFst j q)) (eY.map (EtaleQc.pbSnd j q)) (eY.map j) (eY.map q) hw hLimG

/-- Generic helper: if `s : Δ[1] ⊗ Δ[1] ⟶ printedPresheaves (nerve I)` is a pullback square
with sides `xa, xb, ac, bc`, and at a vertex `v` the values `a(v)` and `d(v)` are final while
`b(v)` is weakly contractible, then `x(v)` is weakly contractible. -/
private theorem isWeaklyContractible_pullback_vertex {I : Type u} [SmallCategory I]
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ printedPresheaves (nerve I)}
    (hs : IsPullbackSquare s)
    {x a b d : (printedPresheaves (nerve I)) _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a d} {bc : Edge b d}
    (hSides : IsSquareWithSides s xa xb ac bc)
    (v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op) _⦋0⦌)
    (hFinA : IsFinal spaces.{u} ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) a))
    (hFinD : IsFinal spaces.{u} ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) d))
    (hWCB : IsWeaklyContractible (spaces.vertexEquiv
      ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) b)).obj) :
    IsWeaklyContractible (spaces.vertexEquiv
      ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) x)).obj := by
  let ev := evalAtVertex v spaces.{u}
  have hsV : IsPullbackSquare (s ≫ ev) := by
    change IsLimitDiagram (horn22LeftConeIsoSquare.{u + 1}.hom ≫ s ≫ ev)
    rw [← Category.assoc]
    have hVal : ∀ w : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op) _⦋0⦌,
        ∃ c' : simplicialLeftCone (horn 2 (2 : Fin 3) : SSet.{u + 1}) ⟶ spaces.{u},
          simplicialLeftConeDiagram.app _ ≫ c' =
            (simplicialLeftConeDiagram.app _ ≫ horn22LeftConeIsoSquare.{u + 1}.hom ≫ s) ≫
              evalAtVertex w spaces.{u} ∧
          IsLimitDiagram c' := by
      intro w
      have : ((𝟭 SSet.{u + 1}).obj (horn 2 (2 : Fin 3) : SSet.{u + 1})).Finite :=
        inferInstanceAs ((horn 2 (2 : Fin 3) : SSet.{u + 1}).Finite)
      obtain ⟨c₀', hc₀'⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
        admitsFiniteColimits_op_spaces (horn 2 (2 : Fin 3) : SSet.{u + 1})
        ((simplicialLeftConeDiagram.app _ ≫ horn22LeftConeIsoSquare.{u + 1}.hom ≫ s) ≫
          evalAtVertex w spaces.{u})
      exact ⟨(simplicialOvercategoryVertexEquiv _ c₀').val,
        (simplicialOvercategoryVertexEquiv _ c₀').property,
        (isInfinityLimit_iff_isLimitDiagram _ c₀').1 hc₀'⟩
    exact (isLimitDiagram_functor_iff (horn22LeftConeIsoSquare.{u + 1}.hom ≫ s) hVal).1 hs v
  have hSidesV : IsSquareWithSides (s ≫ ev) (xa.map ev) (xb.map ev) (ac.map ev) (bc.map ev) :=
    ⟨(SSet.yonedaEquiv_symm_comp xa.edge ev).symm.trans (by rw [hSides.left, Category.assoc]),
      (SSet.yonedaEquiv_symm_comp xb.edge ev).symm.trans (by rw [hSides.top, Category.assoc]),
      (SSet.yonedaEquiv_symm_comp ac.edge ev).symm.trans (by rw [hSides.bottom, Category.assoc]),
      (SSet.yonedaEquiv_symm_comp bc.edge ev).symm.trans (by rw [hSides.right, Category.assoc])⟩
  have hIsoBot : IsIso (homMk (ac.map ev)) :=
    (isTruncatedMorphism_neg_two_iff_isIso _).1
      ((isTruncatedObject_source_iff_isTruncatedMorphism
        ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinD) (ac.map ev)).1
        ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinA))
  have hIsoTop : IsIso (homMk (xb.map ev)) :=
    SliceClassification.isIso_top_of_isPullbackSquare hSidesV hsV hIsoBot
  exact isWeaklyContractible_of_spaces_iso (asIso (homMk (xb.map ev))).symm hWCB

/-- Given a morphism `p : Edge F B` in `nisnevichSheaves X`, a base object `U₀ : EtaleQc X`,
and a basepoint edge `u₀ : Edge (baseTerminalPresheaf U₀.scheme) ((presheafRestrict U₀)(B))`,
the fiber `E = t_U ×_{B'} F'` computed via `SlicePullback` rectifies to a `IsNisnevichKanSheaf`
on `EtaleQc U₀.scheme`. -/
private theorem isNisnevichKanSheaf_slicePullback_fiber (U₀ : EtaleQc X)
    {F B : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌} (p : Edge F B)
    (u₀ : Edge (baseTerminalPresheaf U₀.scheme)
      ((presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) B)))
    (P_slice : SlicePullback (SSet.const (baseTerminalPresheaf U₀.scheme))
      (SSet.const ((presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) B)))
      (SSet.yonedaEquiv.symm u₀.edge)) :
    let v_p := overcategoryVertex ((p.map (nisnevichIncl X)).map (presheafRestrict U₀))
    let E := (simplicialOvercategoryProjection
      (SSet.const (baseTerminalPresheaf U₀.scheme))).app (op ⦋0⦌)
        (P_slice.functor.app (op ⦋0⦌) v_p)
    ∃ (G : (SmallEtaleQc U₀.scheme)ᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex),
      AreHomotopic
        ((functionSpaceVertexEquiv _ spaces.{u}).symm E)
        ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso (SmallEtaleQc U₀.scheme)).inv ≫
          strictKanDiagramNerve G hG) ∧
      IsNisnevichKanSheaf ((equivSmallEtaleQc U₀.scheme).functor.op ⋙ G) := by
  intro v_p E
  let I_U := SmallEtaleQc U₀.scheme
  let t_U := baseTerminalPresheaf U₀.scheme
  let F' := (presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) F)
  let B' := (presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) B)
  let s := P_slice.objectSquare v_p
  have hsPb : IsPullbackSquare s := P_slice.isPullbackSquare_objectSquare v_p
  have hSides : IsSquareWithSides s
      (overVertexEdgeStruct t_U (P_slice.functor.app (op ⦋0⦌) v_p))
      (P_slice.edge v_p)
      u₀
      (overVertexEdgeStruct B' v_p) :=
    ⟨P_slice.yonedaEquiv_symm_overVertexEdgeStruct_functor v_p,
      (P_slice.objectSquare_zero v_p).symm,
      (P_slice.objectSquare_one v_p).symm,
      P_slice.yonedaEquiv_symm_overVertexEdgeStruct v_p⟩
  obtain ⟨h00, h10, h01, h11⟩ := isSquareWithSides_corners hSides
  have hProj_vp : (simplicialOvercategoryProjection (SSet.const B')).app (op ⦋0⦌) v_p = F' :=
    simplicialOvercategoryProjection_overcategoryVertex _
  have h01' : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) = F' :=
    h01.trans hProj_vp
  refine exists_strictNisnevichKanSheaf_of_excision E ?_ ?_
  · let c₀ : I_U := (equivSmallEtaleQc U₀.scheme).functor.obj (EtaleQc.bot U₀.scheme)
    let v_bot := printedYonedaEvaluationVertex (nerveVertex c₀)
    have hFinT : IsFinal spaces.{u} ((evalAtVertex v_bot spaces.{u}).app (op ⦋0⦌) t_U) :=
      isFinal_eval_baseTerminalPresheaf U₀.scheme v_bot
    have hFinB : IsFinal spaces.{u} ((evalAtVertex v_bot spaces.{u}).app (op ⦋0⦌) B') :=
      (isFinal_spaces_iff_isWeaklyContractible _).2 (by
        rw [eval_vertex]
        exact isWeaklyContractible_restrict_bot U₀ B)
    have hWCF : IsWeaklyContractible (spaces.vertexEquiv
        ((evalAtVertex v_bot spaces.{u}).app (op ⦋0⦌)
          ((simplicialOvercategoryProjection (SSet.const B')).app (op ⦋0⦌) v_p))).obj := by
      rw [hProj_vp, eval_vertex]
      exact isWeaklyContractible_restrict_bot U₀ F
    rw [← eval_vertex]
    exact isWeaklyContractible_pullback_vertex hsPb hSides v_bot hFinT hFinB hWCF
  · intro U W V j q hDist eU sqU bU
    dsimp only [sitePresheafCone]
    exact isLimitDiagram_sitePresheafCone_pullback_vertex (siteOppositeCocone bU) hsPb
      h00 h10 h01' h11
      (isLimitDiagram_sitePresheafCone_baseTerminal U₀.scheme bU)
      (isLimitDiagram_sitePresheafCone_restrict U₀ j q hDist F)
      (isLimitDiagram_sitePresheafCone_restrict U₀ j q hDist B)

end RestrictAndFiber

/-! ### Section 3: Local Nisnevich connectivity of the `SlicePullback` fiber -/

section LocalConnectivity

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- Helper: the edge in `(SSet.uliftFunctor.obj (nerve I).op)` induced by a morphism `f : c' ⟶ c`
in a small category `I`. -/
private def printedEvalOpEdge {I : Type u} [SmallCategory I] {c' c : I} (f : c' ⟶ c) :
    Edge (printedYonedaEvaluationVertex (nerveVertex c))
      (printedYonedaEvaluationVertex (nerveVertex c')) :=
  let eOp : Edge (X := (SSet.uliftFunctor.{u + 1, u}).obj (nerve Iᵒᵖ))
      (ULift.up (nerveVertex (op c))) (ULift.up (nerveVertex (op c'))) :=
    Edge.mk (ULift.up (nerve.edgeMk f.op).edge)
      (congrArg ULift.up (nerve.edgeMk f.op).src_eq)
      (congrArg ULift.up (nerve.edgeMk f.op).tgt_eq)
  (eOp.map ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).hom)).ofEq
    (by apply ULift.ext; apply opObjEquiv.injective; exact ComposableArrows.ext₀ rfl)
    (by apply ULift.ext; apply opObjEquiv.injective; exact ComposableArrows.ext₀ rfl)

/-- Helper: the strict Kan presheaf vertex in `printedPresheaves (nerve I)` corresponding to a
strict functor `G : Iᵒᵖ ⥤ SSet.{u}` into Kan complexes. -/
private abbrev strictKanPresheaf {I : Type u} [SmallCategory I]
    (G : Iᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex) :
    (printedPresheaves (nerve I)) _⦋0⦌ :=
  functionSpaceVertexEquiv _ spaces.{u}
    ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫ strictKanDiagramNerve G hG)

/-- Evaluating `strictKanPresheaf G hG` at `c` gives `spaces.ofKan ⟨G.obj (op c), hG (op c)⟩`. -/
private theorem eval_strictKanPresheaf_vertex {I : Type u} [SmallCategory I]
    (G : Iᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex) (c : I) :
    (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c)) spaces.{u}).app (op ⦋0⦌)
      (strictKanPresheaf G hG) = spaces.ofKan ⟨G.obj (op c), hG (op c)⟩ := by
  rw [eval_functionSpaceVertex]
  change (strictKanDiagramNerve G hG).app (op ⦋0⦌)
    (((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv).app (op ⦋0⦌)
      (printedYonedaEvaluationVertex (nerveVertex c))) = _
  have hv : ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv).app (op ⦋0⦌)
      (printedYonedaEvaluationVertex (nerveVertex c)) = ULift.up (nerveEquiv.symm (op c)) := by
    apply ULift.ext; exact ComposableArrows.ext₀ rfl
  rw [hv]
  exact strictKanDiagramNerve_vertex G hG (op c)

/-- Evaluating `diagramOf (strictKanPresheaf G hG)` on `printedEvalOpEdge f` produces the edge
`spacesEdgeOfHom (ObjectProperty.homMk (G.map f.op))`. -/
private theorem strictKanPresheaf_eval_edge {I : Type u} [SmallCategory I]
    (G : Iᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex) {c' c : I} (f : c' ⟶ c) :
    ((printedEvalOpEdge f).map (diagramOf (strictKanPresheaf G hG))).edge =
      (spacesEdgeOfHom (X := ⟨G.obj (op c), hG (op c)⟩)
        (Y := ⟨G.obj (op c'), hG (op c')⟩)
        (ObjectProperty.homMk (G.map f.op))).edge := by
  have hDiag : diagramOf (strictKanPresheaf G hG) =
      (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫ strictKanDiagramNerve G hG :=
    Equiv.symm_apply_apply _ _
  rw [hDiag]
  change (strictKanDiagramNerve G hG).app (op ⦋1⦌)
    (((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).hom ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv).app (op ⦋1⦌)
      (ULift.up (nerve.edgeMk f.op).edge)) = _
  rw [← (SSet.uliftFunctor.{u + 1, u}).map_comp, Iso.hom_inv_id,
    (SSet.uliftFunctor.{u + 1, u}).map_id]
  change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
    ((strictKanDiagramOrdinaryNerve G hG).app (op ⦋1⦌) (ULift.up (nerve.edgeMk f.op).edge)) =
    (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := (⟨G.obj (op c), hG (op c)⟩ : KanCat.{u}))
        (X₁ := (⟨G.obj (op c'), hG (op c')⟩ : KanCat.{u}))
        (ObjectProperty.homMk (G.map f.op)))
  congr 1
  refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  subst hi0
  change (ObjectProperty.homMk (G.map ((nerve.edgeMk f.op).edge.map' 0 1)) :
      (⟨G.obj (op c), hG (op c)⟩ : KanCat.{u}) ⟶ ⟨G.obj (op c'), hG (op c')⟩) =
    𝟙 _ ≫ (ObjectProperty.homMk (G.map f.op) :
      (⟨G.obj (op c), hG (op c)⟩ : KanCat.{u}) ⟶ ⟨G.obj (op c'), hG (op c')⟩) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  rfl

/-- Naturality in `spaces.HomotopyCategory` for an edge `α : Edge E₁ E₂` of presheaves evaluated
along an edge `e : Edge v₁ v₂` of the indexing simplicial set. -/
private theorem eval_edge_naturality_homMk {A : SSet.{u + 1}}
    {E₁ E₂ : ((ihom A).obj spaces.{u}) _⦋0⦌} (α : Edge E₁ E₂)
    {v₁ v₂ : A _⦋0⦌} (e : Edge v₁ v₂) :
    homMk (α.map (evalAtVertex v₁ spaces.{u})) ≫
      homMk ((e.map (diagramOf E₂)).ofEq (eval_vertex E₂ v₁).symm (eval_vertex E₂ v₂).symm) =
    homMk ((e.map (diagramOf E₁)).ofEq (eval_vertex E₁ v₁).symm (eval_vertex E₁ v₂).symm) ≫
      homMk (α.map (evalAtVertex v₂ spaces.{u})) := by
  let s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u} :=
    lift (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (fst _ _) ≫
      uncurry (SSet.yonedaEquiv.symm α.edge)
  have hDiag (i : Fin 2) (E : ((ihom A).obj spaces.{u}) _⦋0⦌)
      (hi : stdSimplex.δ (if i = 0 then 1 else 0) ≫ SSet.yonedaEquiv.symm α.edge =
        SSet.yonedaEquiv.symm E) :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ s =
        SSet.yonedaEquiv.symm e.edge ≫ diagramOf E := by
    have hL : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        lift (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (fst _ _) =
        lift (SSet.yonedaEquiv.symm e.edge) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hR : lift (SSet.yonedaEquiv.symm e.edge) (SSet.const (stdSimplex.obj₀Equiv.symm i)) =
        SSet.yonedaEquiv.symm e.edge ≫
          lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, hL, hR, Category.assoc]
    congr 1
    have hC : lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        uncurry (SSet.yonedaEquiv.symm α.edge) = diagramOf E := by
      rw [← curry_vertex (uncurry (SSet.yonedaEquiv.symm α.edge)) (stdSimplex.obj₀Equiv.symm i),
        curry_uncurry]
      match i with
      | 0 =>
        have hi' : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm α.edge =
            SSet.yonedaEquiv.symm E := hi
        have h0 : ((SSet.yonedaEquiv.symm α.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = E := by
          change SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫
            SSet.yonedaEquiv.symm α.edge) = E
          rw [← stdSimplex.δ_one_eq_const, hi', Equiv.apply_symm_apply]
        rw [h0]
      | 1 =>
        have hi' : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm α.edge =
            SSet.yonedaEquiv.symm E := hi
        have h1 : ((SSet.yonedaEquiv.symm α.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = E := by
          change SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫
            SSet.yonedaEquiv.symm α.edge) = E
          rw [← stdSimplex.δ_zero_eq_const, hi', Equiv.apply_symm_apply]
        rw [h1]
    exact hC
  have hEv (i : Fin 2) (v : A _⦋0⦌)
      (hv : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
        SSet.yonedaEquiv.symm e.edge = SSet.const v) :
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ s =
        SSet.yonedaEquiv.symm (α.map (evalAtVertex v spaces.{u})).edge := by
    have hL : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        lift (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (fst _ _) =
        lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc, lift_snd,
          ← SSet.comp_const (stdSimplex.isTerminalObj₀.from _), Category.assoc, hv,
          SSet.comp_const]
      · simp
    rw [← Category.assoc, hL, ← comp_evalAtVertex]
    exact SSet.yonedaEquiv_symm_comp α.edge (evalAtVertex v spaces.{u})
  have hα_src : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm α.edge =
      SSet.yonedaEquiv.symm E₁ := α.δ_one_yonedaEquiv_symm
  exact homMk_comp_eq_of_square (s := s)
    (hEv 0 v₁ (by
      rw [← stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])).symm
    ((SSet.yonedaEquiv_symm_comp e.edge (diagramOf E₁)).symm.trans (hDiag 0 E₁ hα_src).symm)
    ((SSet.yonedaEquiv_symm_comp e.edge (diagramOf E₂)).symm.trans
      (hDiag 1 E₂ α.δ_zero_yonedaEquiv_symm).symm)
    (hEv 1 v₂ (by
      rw [← stdSimplex.δ_zero_eq_const, e.δ_zero_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero])).symm

private theorem eval_edge_naturality_mapπ₀ {A : SSet.{u + 1}}
    {E₁ E₂ : ((ihom A).obj spaces.{u}) _⦋0⦌} (α : Edge E₁ E₂)
    {v₁ v₂ : A _⦋0⦌} (e : Edge v₁ v₂)
    (c : π₀ (spaces.vertexEquiv ((evalAtVertex v₁ spaces.{u}).app (op ⦋0⦌) E₁)).obj) :
    mapπ₀ (spacesHom ((e.map (diagramOf E₂)).ofEq (eval_vertex E₂ v₁).symm (eval_vertex E₂ v₂).symm)).hom
        (mapπ₀ (spacesHom (α.map (evalAtVertex v₁ spaces.{u}))).hom c) =
      mapπ₀ (spacesHom (α.map (evalAtVertex v₂ spaces.{u}))).hom
        (mapπ₀ (spacesHom ((e.map (diagramOf E₁)).ofEq (eval_vertex E₁ v₁).symm (eval_vertex E₁ v₂).symm)).hom c) := by
  let c' : spacesπ₀.obj (HomotopyCategory.mk ((evalAtVertex v₁ spaces.{u}).app (op ⦋0⦌) E₁)) := c
  have h1 := congrArg (fun m ↦ spacesπ₀.map m c') (eval_edge_naturality_homMk α e)
  simp only [Functor.map_comp, types_comp_apply] at h1
  exact h1

/-- For an equivalence `hHom : AreHomotopic (diagramOf E) (diagramOf (strictKanPresheaf G hG))`,
extract mutually inverse edges `α : Edge E (strictKanPresheaf G hG)` and
`β : Edge (strictKanPresheaf G hG) E` together with the boundary-class transport lemma:
if a boundary `ζ : ∂Δ[j + 1] ⟶ G(c)` becomes nullhomotopic after transporting along `β_c` and
restricting in `E` along `f : c' ⟶ c`, then `ζ ≫ G.map f.op` extends to `Δ[j + 1] ⟶ G(c')`. -/
private theorem exists_strictKan_edges_of_areHomotopic {I : Type u} [SmallCategory I]
    {E : (printedPresheaves (nerve I)) _⦋0⦌}
    {G : Iᵒᵖ ⥤ SSet.{u}} (hG : ∀ c, (G.obj c).KanComplex)
    (hHom : AreHomotopic (diagramOf E)
      ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫ strictKanDiagramNerve G hG)) :
    ∃ (α : Edge E (strictKanPresheaf G hG)) (β : Edge (strictKanPresheaf G hG) E),
      homMk α ≫ homMk β = 𝟙 _ ∧ homMk β ≫ homMk α = 𝟙 _ := by
  let E_s := strictKanPresheaf G hG
  have hHom' : AreHomotopic (diagramOf E) (diagramOf E_s) := by
    rwa [show diagramOf E_s =
      (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso I).inv ≫ strictKanDiagramNerve G hG from
      Equiv.symm_apply_apply _ _]
  obtain ⟨eIso⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hHom'
  have hSrc : functionSpaceVertexEquiv _ spaces.{u} (diagramOf E) = E :=
    Equiv.apply_symm_apply _ _
  have hTgt : functionSpaceVertexEquiv _ spaces.{u} (diagramOf E_s) = E_s :=
    Equiv.apply_symm_apply _ _
  let eIso' : HomotopyCategory.mk E ≅ HomotopyCategory.mk E_s :=
    eqToIso (congrArg HomotopyCategory.mk hSrc.symm) ≪≫ eIso ≪≫
      eqToIso (congrArg HomotopyCategory.mk hTgt)
  obtain ⟨α₀, hα₀⟩ := exists_edge_of_homotopyCategory_hom eIso'.hom
  obtain ⟨β₀, hβ₀⟩ := exists_edge_of_homotopyCategory_hom eIso'.inv
  let α : Edge E E_s := α₀
  let β : Edge E_s E := β₀
  have hα : homMk α = eIso'.hom := hα₀
  have hβ : homMk β = eIso'.inv := hβ₀
  exact ⟨α, β, by rw [hα, hβ, eIso'.hom_inv_id], by rw [hβ, hα, eIso'.inv_hom_id]⟩

/-- Generic zero-unification helper for `(spacesHom (spacesEdgeOfHom φ)).hom`. -/
private theorem spacesHom_spacesEdgeOfHom_hom {A B : KanCat.{u}} (φ : A ⟶ B) :
    (spacesHom (spacesEdgeOfHom φ)).hom = φ.hom :=
  congrArg (fun g : A ⟶ B ↦ g.hom) (spacesHom_spacesEdgeOfHom φ)

/-- Transporting boundary nullhomotopy from `E` to its strictification `G` along mutually inverse
edges `α, β`. -/
private theorem exists_boundary_extension_of_strictKan_nullhomotopic {I : Type u} [SmallCategory I]
    {E : (printedPresheaves (nerve I)) _⦋0⦌}
    {G : Iᵒᵖ ⥤ SSet.{u}} (hG : ∀ c, (G.obj c).KanComplex)
    (α : Edge E (strictKanPresheaf G hG)) (β : Edge (strictKanPresheaf G hG) E)
    (hβα : homMk β ≫ homMk α = 𝟙 _)
    {c' c : I} (f : c' ⟶ c) {j : ℕ} (ζ : (∂Δ[j + 1] : SSet.{u}) ⟶ G.obj (op c)) :
    let v_c := printedYonedaEvaluationVertex (nerveVertex c)
    let v_c' := printedYonedaEvaluationVertex (nerveVertex c')
    let β_c : Edge (spaces.ofKan ⟨G.obj (op c), hG (op c)⟩)
        ((evalAtVertex v_c spaces.{u}).app (op ⦋0⦌) E) :=
      (β.map (evalAtVertex v_c spaces.{u})).ofEq (eval_strictKanPresheaf_vertex G hG c) rfl
    let resE : Edge ((evalAtVertex v_c spaces.{u}).app (op ⦋0⦌) E)
        ((evalAtVertex v_c' spaces.{u}).app (op ⦋0⦌) E) :=
      ((printedEvalOpEdge f).map (diagramOf E)).ofEq (eval_vertex E v_c).symm (eval_vertex E v_c').symm
    let ζ_E : (∂Δ[j + 1] : SSet.{u}) ⟶
        (spaces.vertexEquiv ((evalAtVertex v_c spaces.{u}).app (op ⦋0⦌) E)).obj :=
      ζ ≫ eqToHom (congrArg ObjectProperty.FullSubcategory.obj
        (spaces.vertexEquiv_ofKan ⟨G.obj (op c), hG (op c)⟩)).symm ≫ (spacesHom β_c).hom
    (∃ p : (spaces.vertexEquiv ((evalAtVertex v_c' spaces.{u}).app (op ⦋0⦌) E)).obj _⦋0⦌,
      (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map (spacesHom resE).hom
        (simplicialMapClass ζ_E) = simplicialMapClass (SSet.const p)) →
    ∃ ψ : (Δ[j + 1] : SSet.{u}) ⟶ G.obj (op c'),
      (boundary (j + 1)).ι ≫ ψ = ζ ≫ G.map f.op := by
  intro v_c v_c' β_c resE ζ_E ⟨p, hp⟩
  let : (G.obj (op c)).KanComplex := hG (op c)
  let : (G.obj (op c')).KanComplex := hG (op c')
  let α_c : Edge ((evalAtVertex v_c spaces.{u}).app (op ⦋0⦌) E)
      (spaces.ofKan ⟨G.obj (op c), hG (op c)⟩) :=
    (α.map (evalAtVertex v_c spaces.{u})).ofEq rfl (eval_strictKanPresheaf_vertex G hG c)
  let α_c' : Edge ((evalAtVertex v_c' spaces.{u}).app (op ⦋0⦌) E)
      (spaces.ofKan ⟨G.obj (op c'), hG (op c')⟩) :=
    (α.map (evalAtVertex v_c' spaces.{u})).ofEq rfl (eval_strictKanPresheaf_vertex G hG c')
  let eG : Edge (spaces.ofKan ⟨G.obj (op c), hG (op c)⟩)
      (spaces.ofKan ⟨G.obj (op c'), hG (op c')⟩) :=
    spacesEdgeOfHom (X := ⟨G.obj (op c), hG (op c)⟩)
      (Y := ⟨G.obj (op c'), hG (op c')⟩) (ObjectProperty.homMk (G.map f.op))
  have hβα_c : homMk β_c ≫ homMk α_c = 𝟙 _ := by
    have h1 := congrArg (mapHomotopyCategory (evalAtVertex v_c spaces.{u})).map hβα
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h1
    have key {x₁ x₂ y : spaces.{u} _⦋0⦌} (h : x₁ = x₂)
        (b : Edge x₁ y) (a : Edge y x₁)
        (hab : homMk b ≫ homMk a = 𝟙 _) :
        homMk (b.ofEq h rfl) ≫ homMk (a.ofEq rfl h) = 𝟙 _ := by subst h; exact hab
    exact key (eval_strictKanPresheaf_vertex G hG c) _ _ h1
  have hNat : homMk α_c ≫ homMk eG = homMk resE ≫ homMk α_c' := by
    have h0 := eval_edge_naturality_homMk α (printedEvalOpEdge f)
    have hEdge : (((printedEvalOpEdge f).map (diagramOf (strictKanPresheaf G hG))).ofEq
        (eval_vertex _ v_c).symm (eval_vertex _ v_c').symm).edge = eG.edge :=
      strictKanPresheaf_eval_edge G hG f
    have key {x₁ x₂ y₁ y₂ z₁ z₂ : spaces.{u} _⦋0⦌}
        (h₁ : y₁ = z₁) (h₂ : y₂ = z₂)
        (a₁ : Edge x₁ y₁) (a₂ : Edge x₂ y₂) (r₁ : Edge x₁ x₂) (r₂ : Edge y₁ y₂)
        (g : Edge z₁ z₂) (hg : r₂.edge = g.edge)
        (hsq : homMk a₁ ≫ homMk r₂ = homMk r₁ ≫ homMk a₂) :
        homMk (a₁.ofEq rfl h₁) ≫ homMk g = homMk r₁ ≫ homMk (a₂.ofEq rfl h₂) := by
      subst h₁ h₂
      rwa [Edge.ext hg] at hsq
    exact key (eval_strictKanPresheaf_vertex G hG c) (eval_strictKanPresheaf_vertex G hG c')
      _ _ _ _ eG hEdge h0
  have hComp : homMk β_c ≫ homMk resE ≫ homMk α_c' = homMk eG := by
    rw [← hNat, ← Category.assoc, hβα_c, Category.id_comp]
  obtain ⟨e1₀, he1₀⟩ := exists_edge_of_homotopyCategory_hom (homMk β_c ≫ homMk resE)
  let e1 : Edge (spaces.ofKan ⟨G.obj (op c), hG (op c)⟩)
      ((evalAtVertex v_c' spaces.{u}).app (op ⦋0⦌) E) := e1₀
  have he1 : homMk e1 = homMk β_c ≫ homMk resE := he1₀
  have hComp1 : homMk e1 ≫ homMk α_c' = homMk eG := by
    rw [he1, Category.assoc, hComp]
  let ζ' : (∂Δ[j + 1] : SSet.{u}) ⟶
      (spaces.vertexEquiv (spaces.ofKan ⟨G.obj (op c), hG (op c)⟩)).obj := ζ
  have hStep : (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map (spacesHom eG).hom
      (simplicialMapClass ζ') =
      (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map (spacesHom α_c').hom
        (simplicialMapClass (SSet.const p)) := by
    rw [← hp, ← simplicialMapClasses_map_spacesHom_comp hComp1 (simplicialMapClass ζ'),
      ← simplicialMapClasses_map_spacesHom_comp he1.symm (simplicialMapClass ζ')]
    have hζE : (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map (spacesHom β_c).hom
        (simplicialMapClass ζ') = simplicialMapClass ζ_E := by
      have hId : eqToHom (congrArg ObjectProperty.FullSubcategory.obj
          (spaces.vertexEquiv_ofKan ⟨G.obj (op c), hG (op c)⟩)).symm = 𝟙 (G.obj (op c)) :=
        eqToHom_refl _ _
      have hEq : ζ' ≫ (spacesHom β_c).hom = ζ_E := by
        dsimp only [ζ_E, ζ']
        rw [← Category.assoc, hId]
        exact congrArg (· ≫ (spacesHom β_c).hom) (Category.comp_id ζ).symm
      exact (simplicialMapClasses_map_class _ _).trans (congrArg simplicialMapClass hEq)
    rw [hζE]
  have hEqKan : (spacesHom eG).hom = G.map f.op :=
    spacesHom_spacesEdgeOfHom_hom (A := ⟨G.obj (op c), hG (op c)⟩)
      (B := ⟨G.obj (op c'), hG (op c')⟩) (ObjectProperty.homMk (G.map f.op))
  have hLHS : (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map (spacesHom eG).hom
      (simplicialMapClass ζ') = simplicialMapClass (ζ ≫ G.map f.op) := by
    rw [simplicialMapClasses_map_class]
    exact congrArg simplicialMapClass (congrArg (ζ ≫ ·) hEqKan)
  let p' : (G.obj (op c')) _⦋0⦌ := (spacesHom α_c').hom.app (op ⦋0⦌) p
  have hConst : simplicialMapClass (ζ ≫ G.map f.op) =
      simplicialMapClass (SSet.const p') := by
    rw [← hLHS, hStep, simplicialMapClasses_map_class]
    exact congrArg simplicialMapClass (SSet.const_comp p (spacesHom α_c').hom)
  exact (exists_simplex_extension_iff_simplicialMapClass_eq_const (ζ ≫ G.map f.op)).2
    ⟨p', hConst⟩

/-- Identification of `(indexIso I).inv` at `AsSmall.up (op c)` with
`printedYonedaEvaluationVertex (nerveVertex c)`. -/
private theorem indexIso_inv_nerveVertex {I : Type u} [SmallCategory I] (c : I) :
    (indexIso I).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op c))) =
      printedYonedaEvaluationVertex (nerveVertex c) := by
  apply ULift.ext; apply opObjEquiv.injective; exact ComposableArrows.ext₀ rfl

/-- Evaluating `(presheafπ₀ I).obj (mk P)` at `op c` agrees with
`π₀ (spaces.vertexEquiv ((evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c)) spaces).app _ P)).obj`. -/
private def presheafπ₀EvalEquiv {I : Type u} [SmallCategory I]
    (P : (printedPresheaves (nerve I)) _⦋0⦌) (c : I) :
    ((presheafπ₀ I).obj (HomotopyCategory.mk P)).obj (op c) ≃
      π₀ (spaces.vertexEquiv ((evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
        spaces.{u}).app (op ⦋0⦌) P)).obj :=
  Equiv.cast (congrArg (fun v ↦ π₀ (spaces.vertexEquiv v).obj)
    ((congrArg ((diagramOf P).app (op ⦋0⦌)) (indexIso_inv_nerveVertex c)).trans
      (eval_vertex P _).symm))

/-- Naturality of `presheafπ₀EvalEquiv` with respect to an edge `φ : Edge P Q` in
`printedPresheaves (nerve I)`. -/
private theorem presheafπ₀EvalEquiv_map_edge {I : Type u} [SmallCategory I]
    {P Q : (printedPresheaves (nerve I)) _⦋0⦌} (φ : Edge P Q) (c : I)
    (x : ((presheafπ₀ I).obj (HomotopyCategory.mk P)).obj (op c)) :
    presheafπ₀EvalEquiv Q c (((presheafπ₀ I).map (homMk φ)).app (op c) x) =
      mapπ₀ (spacesHom (φ.map (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
        spaces.{u}))).hom (presheafπ₀EvalEquiv P c x) := by
  let v₀ := (indexIso I).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op c)))
  have hv : v₀ = printedYonedaEvaluationVertex (nerveVertex c) := indexIso_inv_nerveVertex c
  have key {v₁ v₂ : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op) _⦋0⦌} (h : v₁ = v₂)
      (y : π₀ (spaces.vertexEquiv ((diagramOf P).app (op ⦋0⦌) v₁)).obj) :
      Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj)
        ((congrArg ((diagramOf Q).app (op ⦋0⦌)) h).trans (eval_vertex Q v₂).symm))
        (spacesπ₀.map (((valuesFunctor _ _).map (homMk φ)).app (HomotopyCategory.mk v₁)) y) =
      mapπ₀ (spacesHom (φ.map (evalAtVertex v₂ spaces.{u}))).hom
        (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj)
          ((congrArg ((diagramOf P).app (op ⦋0⦌)) h).trans (eval_vertex P v₂).symm)) y) := by
    subst h
    have key2 {a a' b b' : spaces.{u} _⦋0⦌} (ha : a = a') (hb : b = b') (e : Edge a' b')
        (z : π₀ (spaces.vertexEquiv a).obj) :
        Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hb)
          (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk ha) ≫
            homMk e ≫
            eqToHom (congrArg HomotopyCategory.mk hb.symm)) z) =
        mapπ₀ (spacesHom e).hom
          (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) ha) z) := by
      subst ha hb
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Equiv.cast_refl, Equiv.refl_apply]
      exact spacesπ₀_map_homMk e z
    change Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) (eval_vertex Q v₁).symm)
        (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (eval_vertex P v₁).symm) ≫
          (mapHomotopyCategory (evalAtVertex v₁ spaces.{u})).map (homMk φ) ≫
          eqToHom (congrArg HomotopyCategory.mk (eval_vertex Q v₁))) y) = _
    rw [mapHomotopyCategory_map_homMk]
    exact key2 (eval_vertex P v₁).symm (eval_vertex Q v₁).symm (φ.map (evalAtVertex v₁ spaces.{u})) y
  exact key hv x

/-- Naturality of `presheafπ₀EvalEquiv` with respect to restriction along `f : c' ⟶ c` in `I`. -/
private theorem presheafπ₀EvalEquiv_map_mor {I : Type u} [SmallCategory I]
    (P : (printedPresheaves (nerve I)) _⦋0⦌) {c' c : I} (f : c' ⟶ c)
    (x : ((presheafπ₀ I).obj (HomotopyCategory.mk P)).obj (op c)) :
    presheafπ₀EvalEquiv P c' (((presheafπ₀ I).obj (HomotopyCategory.mk P)).map f.op x) =
      mapπ₀ (spacesHom (((printedEvalOpEdge f).map (diagramOf P)).ofEq
        (eval_vertex P _).symm (eval_vertex P _).symm)).hom
        (presheafπ₀EvalEquiv P c x) := by
  let v₀ := (indexIso I).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op c)))
  let v₁ := (indexIso I).inv.app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj (op c')))
  have hv₀ : v₀ = printedYonedaEvaluationVertex (nerveVertex c) := indexIso_inv_nerveVertex c
  have hv₁ : v₁ = printedYonedaEvaluationVertex (nerveVertex c') := indexIso_inv_nerveVertex c'
  let e_idx : Edge v₀ v₁ := (nerve.edgeMk (AsSmall.up.map f.op)).map (indexIso I).inv
  have hEdgeEq : e_idx.edge = (printedEvalOpEdge f).edge := by
    apply ULift.ext; apply opObjEquiv.injective
    refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    change f = 𝟙 _ ≫ f ≫ 𝟙 _
    simp
  have hMap : ((presheafπ₀ I).obj (HomotopyCategory.mk P)).map f.op =
      spacesπ₀.map (homMk (e_idx.map (diagramOf P))) := by
    let e_op : Edge (X := nerve (LiftedOp I)) (nerveVertex (AsSmall.up.obj (op c)))
        (nerveVertex (AsSmall.up.obj (op c'))) := nerve.edgeMk (AsSmall.up.map f.op)
    have h1 : (mapHomotopyCategory (indexIso I).inv ⋙ mapHomotopyCategory (diagramOf P)).map
        (homMk e_op) = homMk (e_idx.map (diagramOf P)) := by
      have h2 : (mapHomotopyCategory (indexIso I).inv).map (homMk e_op) = homMk e_idx :=
        mapHomotopyCategory_map_homMk (indexIso I).inv e_op
      change (mapHomotopyCategory (diagramOf P)).map
        ((mapHomotopyCategory (indexIso I).inv).map (homMk e_op)) = _
      rw [h2]
      exact mapHomotopyCategory_map_homMk (diagramOf P) e_idx
    exact congrArg spacesπ₀.map h1
  rw [hMap]
  have key {a₁ a₂ b₁ b₂ : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op) _⦋0⦌}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂) (he : e₁.edge = e₂.edge)
      (y : π₀ (spaces.vertexEquiv ((diagramOf P).app (op ⦋0⦌) a₁)).obj) :
      Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj)
        ((congrArg ((diagramOf P).app (op ⦋0⦌)) hb).trans (eval_vertex P b₂).symm))
        (spacesπ₀.map (homMk (e₁.map (diagramOf P))) y) =
      mapπ₀ (spacesHom ((e₂.map (diagramOf P)).ofEq
          (eval_vertex P a₂).symm (eval_vertex P b₂).symm)).hom
        (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj)
          ((congrArg ((diagramOf P).app (op ⦋0⦌)) ha).trans (eval_vertex P a₂).symm)) y) := by
    subst ha hb
    obtain rfl : e₁ = e₂ := Edge.ext he
    have key2 {x₁ x₂ y₁ y₂ : spaces.{u} _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂) (e : Edge x₁ y₁)
        (z : π₀ (spaces.vertexEquiv x₁).obj) :
        Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hy)
          (spacesπ₀.map (homMk e) z) =
        mapπ₀ (spacesHom (e.ofEq hx hy)).hom
          (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hx) z) := by
      subst hx hy
      exact spacesπ₀_map_homMk e z
    exact key2 (eval_vertex P a₁).symm (eval_vertex P b₁).symm (e₁.map (diagramOf P)) y
  exact key hv₀ hv₁ e_idx (printedEvalOpEdge f) hEdgeEq x

/-- Generic comparison between `((presheafπ₀ I).obj (mk P)).obj (op c)` and
`π₀ (presheaves.kanValue P (nerveVertex c)).obj` (avoiding unfolding `printedYonedaVertex`). -/
private def presheafπ₀KanValueEquiv {I : Type u} [SmallCategory I]
    (P : (presheaves (nerve I)) _⦋0⦌) (c : I) :
    ((presheafπ₀ I).obj (HomotopyCategory.mk P)).obj (op c) ≃
      π₀ (presheaves.kanValue P (nerveVertex c)).obj :=
  (presheafπ₀EvalEquiv P c).trans
    (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj)
      (eval_vertex P (printedYonedaEvaluationVertex (nerveVertex c)))))

private theorem presheafπ₀KanValueEquiv_map_mor {I : Type u} [SmallCategory I]
    (P : (presheaves (nerve I)) _⦋0⦌) {c' c : I} (g : c' ⟶ c)
    (x : ((presheafπ₀ I).obj (HomotopyCategory.mk P)).obj (op c)) :
    presheafπ₀KanValueEquiv P c' (((presheafπ₀ I).obj (HomotopyCategory.mk P)).map g.op x) =
      mapπ₀ (presheaves.kanRestriction P (nerve.edgeMk g)).hom (presheafπ₀KanValueEquiv P c x) := by
  dsimp only [presheafπ₀KanValueEquiv, Equiv.trans_apply]
  rw [presheafπ₀EvalEquiv_map_mor P g x]
  let eG : Edge (spaces.ofKan (presheaves.kanValue P (nerveVertex c)))
      (spaces.ofKan (presheaves.kanValue P (nerveVertex c'))) :=
    spacesEdgeOfHom (presheaves.kanRestriction P (nerve.edgeMk g))
  have hEdgeEq : (((printedEvalOpEdge g).map (diagramOf P)).ofEq
      (eval_vertex P _).symm (eval_vertex P _).symm).edge = eG.edge := by
    refine Eq.trans ?_ (presheaves.spacesEdgeOfHom_kanRestriction P (nerve.edgeMk g)).symm
    change (diagramOf P).app (op ⦋1⦌) (printedEvalOpEdge g).edge =
      (diagramOf P).app (op ⦋1⦌) (ULift.up (opEdge (nerve.edgeMk g)).edge)
    congr 1; apply ULift.ext; apply opObjEquiv.injective
    refine ComposableArrows.ext (fun m ↦ by fin_cases m <;> rfl) (fun m hm ↦ ?_)
    have hm0 : m = 0 := Nat.lt_one_iff.mp hm
    subst hm0; change g = 𝟙 _ ≫ g ≫ 𝟙 _; simp
  have hA : (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c)) spaces.{u}).app (op ⦋0⦌) P =
      spaces.ofKan (presheaves.kanValue P (nerveVertex c)) :=
    (eval_vertex P _).trans (spaces.ofKan_vertexEquiv _).symm
  have hB : (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c')) spaces.{u}).app (op ⦋0⦌) P =
      spaces.ofKan (presheaves.kanValue P (nerveVertex c')) :=
    (eval_vertex P _).trans (spaces.ofKan_vertexEquiv _).symm
  have hMap : (spacesHom eG).hom = (presheaves.kanRestriction P (nerve.edgeMk g)).hom :=
    spacesHom_spacesEdgeOfHom_hom (presheaves.kanRestriction P (nerve.edgeMk g))
  have key {a₁ a₂ b₁ b₂ : spaces.{u} _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂) (he : e₁.edge = e₂.edge)
      (z : π₀ (spaces.vertexEquiv a₁).obj) :
      Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hb)
        (mapπ₀ (spacesHom e₁).hom z) =
      mapπ₀ (spacesHom e₂).hom
        (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) ha) z) := by
    subst ha hb; rw [Edge.ext he]; rfl
  rw [← hMap]
  exact key hA hB _ eG hEdgeEq _

private theorem presheafπ₀KanValueEquiv_map_edge {I : Type u} [SmallCategory I]
    {P Q : (presheaves (nerve I)) _⦋0⦌} (p : Edge P Q) (c : I)
    (x : ((presheafπ₀ I).obj (HomotopyCategory.mk P)).obj (op c)) :
    presheafπ₀KanValueEquiv Q c (((presheafπ₀ I).map (homMk p)).app (op c) x) =
      mapπ₀ (presheaves.kanValueMap p (nerveVertex c)).hom (presheafπ₀KanValueEquiv P c x) := by
  dsimp only [presheafπ₀KanValueEquiv, Equiv.trans_apply]
  rw [presheafπ₀EvalEquiv_map_edge p c x]
  let eP : Edge (spaces.ofKan (presheaves.kanValue P (nerveVertex c)))
      (spaces.ofKan (presheaves.kanValue Q (nerveVertex c))) :=
    spacesEdgeOfHom (presheaves.kanValueMap p (nerveVertex c))
  have hEdgeEq : (p.map (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
      spaces.{u})).edge = eP.edge :=
    (presheaves.spacesEdgeOfHom_kanValueMap p (nerveVertex c)).symm
  have hA : (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c)) spaces.{u}).app (op ⦋0⦌) P =
      spaces.ofKan (presheaves.kanValue P (nerveVertex c)) :=
    (eval_vertex P _).trans (spaces.ofKan_vertexEquiv _).symm
  have hB : (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c)) spaces.{u}).app (op ⦋0⦌) Q =
      spaces.ofKan (presheaves.kanValue Q (nerveVertex c)) :=
    (eval_vertex Q _).trans (spaces.ofKan_vertexEquiv _).symm
  have hMap : (spacesHom eP).hom = (presheaves.kanValueMap p (nerveVertex c)).hom :=
    spacesHom_spacesEdgeOfHom_hom (presheaves.kanValueMap p (nerveVertex c))
  have key {a₁ a₂ b₁ b₂ : spaces.{u} _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂) (he : e₁.edge = e₂.edge)
      (z : π₀ (spaces.vertexEquiv a₁).obj) :
      Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hb)
        (mapπ₀ (spacesHom e₁).hom z) =
      mapπ₀ (spacesHom e₂).hom
        (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) ha) z) := by
    subst ha hb; rw [Edge.ext he]; rfl
  rw [← hMap]
  exact key hA hB _ eP hEdgeEq _

set_option backward.isDefEq.respectTransparency false in
/-- Object-level natural isomorphism `(toNerveHomotopyCategory I ⋙ representableComponents I).obj i ≅ yoneda.obj i`. -/
private def toNerveRepresentableComponentsObjIso (I : Type u) [SmallCategory I] (i : I) :
    (toNerveHomotopyCategory I ⋙ representableComponents I).obj i ≅ yoneda.obj i := by
  letI : (toNerveHomotopyCategory I).IsEquivalence :=
    Functor.isEquivalence_of_iso (toNerveHomotopyCategoryIso I).symm
  let ffTo : (toNerveHomotopyCategory I).FullyFaithful :=
    (toNerveHomotopyCategory I).asEquivalence.fullyFaithfulFunctor
  let P : (presheaves (nerve I)) _⦋0⦌ := printedYonedaVertex (nerveVertex i)
  let compEquiv (c : I) :
      ((toNerveHomotopyCategory I ⋙ representableComponents I).obj i).obj (op c) ≃ (c ⟶ i) :=
    (presheafπ₀KanValueEquiv P c).trans <|
    (presheaves.yonedaClassEquiv (nerveVertex c) P).symm.trans <|
    ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
      (X := HomotopyCategory.mk (nerveVertex c))
      (Y := HomotopyCategory.mk (nerveVertex i))).symm.trans <|
    (ffTo.homEquiv (X := c) (Y := i)).symm
  refine NatIso.ofComponents (fun c ↦ Equiv.toIso (compEquiv c.unop)) (fun {c₁ c₂} g ↦ ?_)
  apply ConcreteCategory.hom_ext; intro x
  let e_g : Edge (nerveVertex c₂.unop) (nerveVertex c₁.unop) := nerve.edgeMk g.unop
  apply (ffTo.homEquiv (X := c₂.unop) (Y := i)).injective
  apply ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
    (X := HomotopyCategory.mk (nerveVertex c₂.unop))
    (Y := HomotopyCategory.mk (nerveVertex i))).injective
  apply (presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P).injective
  change (presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P)
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c₂.unop))
        (Y := HomotopyCategory.mk (nerveVertex i)))
        ((ffTo.homEquiv (X := c₂.unop) (Y := i))
          (compEquiv c₂.unop (((presheafπ₀ I).obj (HomotopyCategory.mk P)).map g x)))) =
    (presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P)
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c₂.unop))
        (Y := HomotopyCategory.mk (nerveVertex i)))
        ((ffTo.homEquiv (X := c₂.unop) (Y := i)) (g.unop ≫ compEquiv c₁.unop x)))
  have hLHS : (presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P)
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c₂.unop))
        (Y := HomotopyCategory.mk (nerveVertex i)))
        ((ffTo.homEquiv (X := c₂.unop) (Y := i))
          (compEquiv c₂.unop (((presheafπ₀ I).obj (HomotopyCategory.mk P)).map g x)))) =
      presheafπ₀KanValueEquiv P c₂.unop (((presheafπ₀ I).obj (HomotopyCategory.mk P)).map g x) := by
    let z := presheafπ₀KanValueEquiv P c₂.unop
      (((presheafπ₀ I).obj (HomotopyCategory.mk P)).map g x)
    calc _ = (presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P)
              (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
                (X := HomotopyCategory.mk (nerveVertex c₂.unop))
                (Y := HomotopyCategory.mk (nerveVertex i)))
                (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
                  (X := HomotopyCategory.mk (nerveVertex c₂.unop))
                  (Y := HomotopyCategory.mk (nerveVertex i))).symm
                  ((presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P).symm z))) :=
            congrArg _ (congrArg _ (Equiv.apply_symm_apply _ _))
      _ = (presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P)
            ((presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P).symm z) :=
            congrArg _ (Equiv.apply_symm_apply _ _)
      _ = z := Equiv.apply_symm_apply _ _
  let k : HomotopyCategory.mk (X := presheaves (nerve I))
      (printedYonedaVertex (nerveVertex c₁.unop)) ⟶ HomotopyCategory.mk P :=
    (presheaves.yonedaClassEquiv (nerveVertex c₁.unop) P).symm
      (presheafπ₀KanValueEquiv P c₁.unop x)
  have hComp : ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
      (X := HomotopyCategory.mk (nerveVertex c₂.unop))
      (Y := HomotopyCategory.mk (nerveVertex i)))
      ((ffTo.homEquiv (X := c₂.unop) (Y := i)) (g.unop ≫ compEquiv c₁.unop x)) =
      homMk (SiteSheaves.yonedaEdge e_g) ≫ k := by
    have hToComp : (ffTo.homEquiv (X := c₂.unop) (Y := i))
        (g.unop ≫ (ffTo.homEquiv (X := c₁.unop) (Y := i)).symm
          (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
            (X := HomotopyCategory.mk (nerveVertex c₁.unop))
            (Y := HomotopyCategory.mk (nerveVertex i))).symm k)) =
        homMk e_g ≫ ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
          (X := HomotopyCategory.mk (nerveVertex c₁.unop))
          (Y := HomotopyCategory.mk (nerveVertex i))).symm k := by
      change (toNerveHomotopyCategory I).map (g.unop ≫ ffTo.preimage _) = _
      rw [Functor.map_comp, ffTo.map_preimage]; rfl
    change (homotopyYoneda (nerve I)).map ((ffTo.homEquiv (X := c₂.unop) (Y := i))
      (g.unop ≫ (ffTo.homEquiv (X := c₁.unop) (Y := i)).symm
        (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
          (X := HomotopyCategory.mk (nerveVertex c₁.unop))
          (Y := HomotopyCategory.mk (nerveVertex i))).symm k))) = _
    rw [hToComp, Functor.map_comp, homotopyYoneda_map_homMk]
    exact congrArg (homMk (SiteSheaves.yonedaEdge e_g) ≫ ·)
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c₁.unop))
        (Y := HomotopyCategory.mk (nerveVertex i))).apply_symm_apply k)
  have hRHS : (presheaves.yonedaClassEquiv (nerveVertex c₂.unop) P)
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c₂.unop))
        (Y := HomotopyCategory.mk (nerveVertex i)))
        ((ffTo.homEquiv (X := c₂.unop) (Y := i)) (g.unop ≫ compEquiv c₁.unop x))) =
      presheafπ₀KanValueEquiv P c₂.unop (((presheafπ₀ I).obj (HomotopyCategory.mk P)).map g x) := by
    have h1 : presheaves.yonedaClass (homMk (SiteSheaves.yonedaEdge e_g) ≫ k) =
        mapπ₀ (presheaves.kanRestriction P e_g).hom (presheaves.yonedaClass k) :=
      presheaves.yonedaClass_yonedaEdge_comp e_g k
    have hK : presheaves.yonedaClass k = presheafπ₀KanValueEquiv P c₁.unop x :=
      (presheaves.yonedaClassEquiv _ _).apply_symm_apply _
    rw [hComp, presheaves.yonedaClassEquiv_apply, h1, hK]
    exact (presheafπ₀KanValueEquiv_map_mor P g.unop x).symm
  exact hLHS.trans hRHS.symm

set_option backward.isDefEq.respectTransparency false in
/-- Natural isomorphism `toNerveHomotopyCategory I ⋙ representableComponents I ≅ yoneda`. -/
private def toNerveRepresentableComponentsIso (I : Type u) [SmallCategory I] :
    toNerveHomotopyCategory I ⋙ representableComponents I ≅ yoneda := by
  letI : (toNerveHomotopyCategory I).IsEquivalence :=
    Functor.isEquivalence_of_iso (toNerveHomotopyCategoryIso I).symm
  let ffTo : (toNerveHomotopyCategory I).FullyFaithful :=
    (toNerveHomotopyCategory I).asEquivalence.fullyFaithfulFunctor
  let P (i : I) : (presheaves (nerve I)) _⦋0⦌ := printedYonedaVertex (nerveVertex i)
  let compEquiv (i c : I) :
      ((toNerveHomotopyCategory I ⋙ representableComponents I).obj i).obj (op c) ≃ (c ⟶ i) :=
    (presheafπ₀KanValueEquiv (P i) c).trans <|
    (presheaves.yonedaClassEquiv (nerveVertex c) (P i)).symm.trans <|
    ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
      (X := HomotopyCategory.mk (nerveVertex c))
      (Y := HomotopyCategory.mk (nerveVertex i))).symm.trans <|
    (ffTo.homEquiv (X := c) (Y := i)).symm
  refine NatIso.ofComponents (toNerveRepresentableComponentsObjIso I) (fun {i₁ i₂} f ↦ ?_)
  ext c x
  let e_f : Edge (nerveVertex i₁) (nerveVertex i₂) := nerve.edgeMk f
  apply (ffTo.homEquiv (X := c.unop) (Y := i₂)).injective
  apply ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
    (X := HomotopyCategory.mk (nerveVertex c.unop))
    (Y := HomotopyCategory.mk (nerveVertex i₂))).injective
  apply (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂)).injective
  change (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂))
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c.unop))
        (Y := HomotopyCategory.mk (nerveVertex i₂)))
        ((ffTo.homEquiv (X := c.unop) (Y := i₂))
          (compEquiv i₂ c.unop
            (((presheafπ₀ I).map ((homotopyYoneda (nerve I)).map (homMk e_f))).app
              (op c.unop) x)))) =
    (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂))
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c.unop))
        (Y := HomotopyCategory.mk (nerveVertex i₂)))
        ((ffTo.homEquiv (X := c.unop) (Y := i₂)) (compEquiv i₁ c.unop x ≫ f)))
  have hLHS : (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂))
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c.unop))
        (Y := HomotopyCategory.mk (nerveVertex i₂)))
        ((ffTo.homEquiv (X := c.unop) (Y := i₂))
          (compEquiv i₂ c.unop
            (((presheafπ₀ I).map ((homotopyYoneda (nerve I)).map (homMk e_f))).app
              (op c.unop) x)))) =
      presheafπ₀KanValueEquiv (P i₂) c.unop
        (((presheafπ₀ I).map ((homotopyYoneda (nerve I)).map (homMk e_f))).app
          (op c.unop) x) := by
    let z := presheafπ₀KanValueEquiv (P i₂) c.unop
      (((presheafπ₀ I).map ((homotopyYoneda (nerve I)).map (homMk e_f))).app (op c.unop) x)
    calc _ = (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂))
              (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
                (X := HomotopyCategory.mk (nerveVertex c.unop))
                (Y := HomotopyCategory.mk (nerveVertex i₂)))
                (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
                  (X := HomotopyCategory.mk (nerveVertex c.unop))
                  (Y := HomotopyCategory.mk (nerveVertex i₂))).symm
                  ((presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂)).symm z))) :=
            congrArg _ (congrArg _ (Equiv.apply_symm_apply _ _))
      _ = (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂))
            ((presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂)).symm z) :=
            congrArg _ (Equiv.apply_symm_apply _ _)
      _ = z := Equiv.apply_symm_apply _ _
  let k : HomotopyCategory.mk (X := presheaves (nerve I))
      (printedYonedaVertex (nerveVertex c.unop)) ⟶ HomotopyCategory.mk (P i₁) :=
    (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₁)).symm
      (presheafπ₀KanValueEquiv (P i₁) c.unop x)
  let yf : Edge (P i₁) (P i₂) := SieveSubobjects.yonedaEdge e_f
  have hComp : ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
      (X := HomotopyCategory.mk (nerveVertex c.unop))
      (Y := HomotopyCategory.mk (nerveVertex i₂)))
      ((ffTo.homEquiv (X := c.unop) (Y := i₂)) (compEquiv i₁ c.unop x ≫ f)) =
      k ≫ homMk yf := by
    have hToComp : (ffTo.homEquiv (X := c.unop) (Y := i₂))
        ((ffTo.homEquiv (X := c.unop) (Y := i₁)).symm
          (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
            (X := HomotopyCategory.mk (nerveVertex c.unop))
            (Y := HomotopyCategory.mk (nerveVertex i₁))).symm k) ≫ f) =
        ((homotopyYonedaFullyFaithful (nerve I)).homEquiv
          (X := HomotopyCategory.mk (nerveVertex c.unop))
          (Y := HomotopyCategory.mk (nerveVertex i₁))).symm k ≫ homMk e_f := by
      change (toNerveHomotopyCategory I).map (ffTo.preimage _ ≫ f) = _
      rw [Functor.map_comp, ffTo.map_preimage]; rfl
    change (homotopyYoneda (nerve I)).map ((ffTo.homEquiv (X := c.unop) (Y := i₂))
      ((ffTo.homEquiv (X := c.unop) (Y := i₁)).symm
        (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
          (X := HomotopyCategory.mk (nerveVertex c.unop))
          (Y := HomotopyCategory.mk (nerveVertex i₁))).symm k) ≫ f)) = _
    rw [hToComp, Functor.map_comp, homotopyYoneda_map_homMk]
    exact congrArg (· ≫ homMk yf)
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c.unop))
        (Y := HomotopyCategory.mk (nerveVertex i₁))).apply_symm_apply k)
  have hRHS : (presheaves.yonedaClassEquiv (nerveVertex c.unop) (P i₂))
      (((homotopyYonedaFullyFaithful (nerve I)).homEquiv
        (X := HomotopyCategory.mk (nerveVertex c.unop))
        (Y := HomotopyCategory.mk (nerveVertex i₂)))
        ((ffTo.homEquiv (X := c.unop) (Y := i₂)) (compEquiv i₁ c.unop x ≫ f))) =
      presheafπ₀KanValueEquiv (P i₂) c.unop
        (((presheafπ₀ I).map ((homotopyYoneda (nerve I)).map (homMk e_f))).app
          (op c.unop) x) := by
    rw [hComp, presheaves.yonedaClassEquiv_apply, presheaves.yonedaClass_comp]
    have hK : presheaves.yonedaClass k = presheafπ₀KanValueEquiv (P i₁) c.unop x :=
      (presheaves.yonedaClassEquiv _ _).apply_symm_apply _
    rw [hK, homotopyYoneda_map_homMk]
    exact (presheafπ₀KanValueEquiv_map_edge yf c.unop x).symm
  exact hLHS.trans hRHS.symm

/-- Canonical natural isomorphism `toNerveHomotopyCategory I ⋙ coordinates I ≅ 𝟭 I` for any small
category `I`, obtained from `toNerveRepresentableComponentsIso` and
`OrdinaryTruncatedPresheaves.coordinateNatIso`. -/
private def toNerveHomotopyCategoryCompCoordinatesIso (I : Type u) [SmallCategory I] :
    toNerveHomotopyCategory I ⋙ coordinates I ≅ 𝟭 I := by
  let hYon : (toNerveHomotopyCategory I ⋙ coordinates I) ⋙ yoneda ≅ 𝟭 I ⋙ yoneda :=
    (Functor.associator _ _ _).trans <|
    (Functor.isoWhiskerLeft (toNerveHomotopyCategory I) (coordinateNatIso I).symm).trans
      (toNerveRepresentableComponentsIso I)
  exact NatIso.ofComponents (fun i ↦ yoneda.preimageIso (hYon.app i)) (fun {i₁ i₂} f ↦ by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
      Functor.map_preimage, Functor.map_preimage]
    exact hYon.hom.naturality f)

/-- Canonical natural isomorphism `(equivSmallEtaleQc X).functor ≅ (nisnevichStrictEquiv X).functor`. -/
private def equivSmallEtaleQcToStrictIso (X : Scheme.{u}) [IsLocallyNoetherian X] :
    (equivSmallEtaleQc X).functor ≅ (nisnevichStrictEquiv X).functor := by
  let I := SmallEtaleQc X
  have h1 : (nisnevichStrictEquiv X).functor =
      (equivSmallEtaleQc X).functor ⋙ (nerveOrdinaryEquivalence I).inverse ⋙ coordinates I := by
    dsimp only [nisnevichStrictEquiv, equivNerveHo, Equivalence.trans_functor, Equivalence.symm_functor]
    rw [coordinateEquivalence_functor]
    rfl
  exact (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft (equivSmallEtaleQc X).functor
      ((toNerveHomotopyCategoryCompCoordinatesIso I).symm ≪≫
        Functor.isoWhiskerRight (toNerveHomotopyCategoryIso I) (coordinates I)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    eqToIso h1.symm

/-- Generic zero-unification equivalence between `(mapHomotopyCategory (evalAtVertex v spaces) ⋙ spacesπ₀).obj (mk P)`
and `π₀ (spaces.vertexEquiv ((evalAtVertex v spaces).app (op ⦋0⦌) P)).obj` (for an opaque vertex `v`). -/
private def evalSpacesπ₀ObjEq {A : SSet.{u + 1}} (v : A _⦋0⦌) (P : ((ihom A).obj spaces.{u}) _⦋0⦌) :
    (mapHomotopyCategory (evalAtVertex v spaces.{u}) ⋙ spacesπ₀).obj (HomotopyCategory.mk P) ≃
      π₀ (spaces.vertexEquiv ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) P)).obj :=
  Equiv.refl _

/-- Generic zero-unification helper: converting morphisms out of `printedYonedaVertex (nerveVertex c)`
into elements of `presheafπ₀ I` at `op c`. -/
private def yonedaToPresheafπ₀ {I : Type u} [SmallCategory I] (c : I)
    (Y : (mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
      spaces.{u}) ⋙ spacesπ₀).CorepresentableBy
      (HomotopyCategory.mk (printedYonedaVertex (nerveVertex c))))
    (P : (printedPresheaves (nerve I)) _⦋0⦌) :
    (HomotopyCategory.mk (printedYonedaVertex (nerveVertex c)) ⟶ HomotopyCategory.mk P) ≃
      ((presheafπ₀ I).obj (HomotopyCategory.mk P)).obj (op c) :=
  (Y.homEquiv.trans (evalSpacesπ₀ObjEq (printedYonedaEvaluationVertex (nerveVertex c)) P)).trans
    (presheafπ₀EvalEquiv P c).symm

/-- Generic precomposition map on `printedPresheaves` induced by a functor `F : I₁ ⥤ I₂`. -/
private abbrev precompPresheafMap {I₁ I₂ : Type u} [SmallCategory I₁] [SmallCategory I₂]
    (F : I₁ ⥤ I₂) : printedPresheaves (nerve I₂) ⟶ printedPresheaves (nerve I₁) :=
  (MonoidalClosed.pre
    ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (nerveMap F)))).app spaces.{u}

private theorem precompPresheafMap_eval {I₁ I₂ : Type u} [SmallCategory I₁] [SmallCategory I₂]
    (F : I₁ ⥤ I₂) (c : I₁) :
    precompPresheafMap F ≫ evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c)) spaces.{u} =
      evalAtVertex (printedYonedaEvaluationVertex (nerveVertex (F.obj c))) spaces.{u} := by
  let rMap := (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (nerveMap F))
  rw [comp_evalAtVertex]
  have hUnc : uncurry (precompPresheafMap F) = (rMap ▷ _) ≫ (ihom.ev _).app spaces.{u} := by
    simp [precompPresheafMap, rMap, MonoidalClosed.pre, MonoidalClosed.uncurry_eq]
  rw [hUnc, lift_whiskerRight_assoc, SSet.const_comp]
  have hv : rMap.app (op ⦋0⦌) (printedYonedaEvaluationVertex (nerveVertex c)) =
      printedYonedaEvaluationVertex (nerveVertex (F.obj c)) := by
    apply ULift.ext; apply opObjEquiv.injective; exact ComposableArrows.ext₀ rfl
  change evalAtVertex (rMap.app (op ⦋0⦌) (printedYonedaEvaluationVertex (nerveVertex c)))
      spaces.{u} = _
  rw [hv]

private theorem precompPresheafMap_eval_vertex {I₁ I₂ : Type u} [SmallCategory I₁] [SmallCategory I₂]
    (F : I₁ ⥤ I₂) (P : (printedPresheaves (nerve I₂)) _⦋0⦌) (c : I₁) :
    (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c)) spaces.{u}).app (op ⦋0⦌)
        ((precompPresheafMap F).app (op ⦋0⦌) P) =
      (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex (F.obj c))) spaces.{u}).app
        (op ⦋0⦌) P :=
  congrArg (fun m : printedPresheaves (nerve I₂) ⟶ spaces.{u} ↦ m.app (op ⦋0⦌) P)
    (precompPresheafMap_eval F c)

/-- Generic helper: natural isomorphism comparing `presheafπ₀` of a precomposed presheaf
`(precompPresheafMap F) P` with `F.op ⋙ (presheafπ₀ I₂)(P)` (isolated over generic small
categories `I₁, I₂` to avoid unfolding `SmallEtaleQc`). -/
private def presheafπ₀PrecompIso {I₁ I₂ : Type u} [SmallCategory I₁] [SmallCategory I₂]
    (F : I₁ ⥤ I₂) (P : (printedPresheaves (nerve I₂)) _⦋0⦌) :
    (presheafπ₀ I₁).obj (HomotopyCategory.mk ((precompPresheafMap F).app (op ⦋0⦌) P)) ≅
      F.op ⋙ (presheafπ₀ I₂).obj (HomotopyCategory.mk P) := by
  let P' : (printedPresheaves (nerve I₁)) _⦋0⦌ := (precompPresheafMap F).app (op ⦋0⦌) P
  let rMap := (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (nerveMap F))
  have hDiag : diagramOf P' = rMap ≫ diagramOf P := by
    have hPre := functionSpaceVertexEquiv_pre (C := spaces.{u}) rMap (diagramOf P)
    rw [Equiv.apply_symm_apply] at hPre
    have hSymm := congrArg (functionSpaceVertexEquiv _ spaces.{u}).symm hPre
    rwa [Equiv.symm_apply_apply] at hSymm
  refine NatIso.ofComponents (fun c ↦
    Equiv.toIso <|
      (presheafπ₀EvalEquiv P' c.unop).trans <|
      (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj)
        (precompPresheafMap_eval_vertex F P c.unop))).trans <|
      (presheafπ₀EvalEquiv P (F.obj c.unop)).symm) (fun {c₁ c₂} f ↦ by
    apply ConcreteCategory.hom_ext; intro x
    apply (presheafπ₀EvalEquiv P (F.obj c₂.unop)).injective
    change (presheafπ₀EvalEquiv P (F.obj c₂.unop))
        ((presheafπ₀EvalEquiv P (F.obj c₂.unop)).symm
          (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj)
            (precompPresheafMap_eval_vertex F P c₂.unop))
            (presheafπ₀EvalEquiv P' c₂.unop
              (((presheafπ₀ I₁).obj (HomotopyCategory.mk P')).map f.unop.op x)))) =
      presheafπ₀EvalEquiv P (F.obj c₂.unop)
        (((presheafπ₀ I₂).obj (HomotopyCategory.mk P)).map (F.map f.unop).op
          ((presheafπ₀EvalEquiv P (F.obj c₁.unop)).symm
            (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj)
              (precompPresheafMap_eval_vertex F P c₁.unop))
              (presheafπ₀EvalEquiv P' c₁.unop x))))
    rw [Equiv.apply_symm_apply, presheafπ₀EvalEquiv_map_mor P' f.unop x,
      presheafπ₀EvalEquiv_map_mor P (F.map f.unop), Equiv.apply_symm_apply]
    have hEdge : (((printedEvalOpEdge f.unop).map (diagramOf P')).ofEq
        (eval_vertex P' _).symm (eval_vertex P' _).symm).edge =
        (((printedEvalOpEdge (F.map f.unop)).map (diagramOf P)).ofEq
          (eval_vertex P _).symm (eval_vertex P _).symm).edge := by
      change (diagramOf P').app (op ⦋1⦌) (printedEvalOpEdge f.unop).edge = _
      rw [hDiag]
      change (diagramOf P).app (op ⦋1⦌) (rMap.app (op ⦋1⦌) (printedEvalOpEdge f.unop).edge) = _
      congr 1; apply ULift.ext; apply opObjEquiv.injective
      refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      change F.map f.unop = 𝟙 _ ≫ F.map f.unop ≫ 𝟙 _
      simp
    have key {a₁ a₂ b₁ b₂ : spaces.{u} _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂) (he : e₁.edge = e₂.edge)
        (z : π₀ (spaces.vertexEquiv a₁).obj) :
        Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hb)
          (mapπ₀ (spacesHom e₁).hom z) =
        mapπ₀ (spacesHom e₂).hom
          (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) ha) z) := by
      subst ha hb; rw [Edge.ext he]; rfl
    exact key (precompPresheafMap_eval_vertex F P c₁.unop)
      (precompPresheafMap_eval_vertex F P c₂.unop) _ _ hEdge _)

/-- Generic naturality of `presheafπ₀PrecompIso` with respect to an edge `g : Edge P₁ P₂`. -/
private theorem presheafπ₀PrecompIso_naturality {I₁ I₂ : Type u} [SmallCategory I₁] [SmallCategory I₂]
    (F : I₁ ⥤ I₂) {P₁ P₂ : (printedPresheaves (nerve I₂)) _⦋0⦌} (g : Edge P₁ P₂) :
    (presheafπ₀PrecompIso F P₁).hom ≫
      Functor.whiskerLeft F.op ((presheafπ₀ I₂).map (homMk g)) =
    (presheafπ₀ I₁).map (homMk (g.map (precompPresheafMap F))) ≫ (presheafπ₀PrecompIso F P₂).hom := by
  ext c x
  apply (presheafπ₀EvalEquiv P₂ (F.obj c.unop)).injective
  let P₁' := (precompPresheafMap F).app (op ⦋0⦌) P₁
  let P₂' := (precompPresheafMap F).app (op ⦋0⦌) P₂
  change (presheafπ₀EvalEquiv P₂ (F.obj c.unop))
      (((presheafπ₀ I₂).map (homMk g)).app (op (F.obj c.unop))
        ((presheafπ₀EvalEquiv P₁ (F.obj c.unop)).symm
          (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj)
            (precompPresheafMap_eval_vertex F P₁ c.unop)) (presheafπ₀EvalEquiv P₁' c.unop x)))) =
    (presheafπ₀EvalEquiv P₂ (F.obj c.unop))
      ((presheafπ₀EvalEquiv P₂ (F.obj c.unop)).symm
        (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj)
          (precompPresheafMap_eval_vertex F P₂ c.unop))
          (presheafπ₀EvalEquiv P₂' c.unop
            (((presheafπ₀ I₁).map (homMk (g.map (precompPresheafMap F)))).app (op c.unop) x))))
  rw [Equiv.apply_symm_apply, presheafπ₀EvalEquiv_map_edge (g.map (precompPresheafMap F)) c.unop x,
    presheafπ₀EvalEquiv_map_edge g (F.obj c.unop), Equiv.apply_symm_apply]
  have hEdge : ((g.map (precompPresheafMap F)).map
      (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c.unop)) spaces.{u})).edge =
      (g.map (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex (F.obj c.unop)))
        spaces.{u})).edge := by
    change (precompPresheafMap F ≫ evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c.unop))
      spaces.{u}).app (op ⦋1⦌) g.edge = _
    rw [precompPresheafMap_eval F c.unop]
    rfl
  have key {a₁ a₂ b₁ b₂ : spaces.{u} _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂) (he : e₁.edge = e₂.edge)
      (z : π₀ (spaces.vertexEquiv a₁).obj) :
      Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hb)
        (mapπ₀ (spacesHom e₁).hom z) =
      mapπ₀ (spacesHom e₂).hom
        (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) ha) z) := by
    subst ha hb; rw [Edge.ext he]; rfl
  exact (key (precompPresheafMap_eval_vertex F P₁ c.unop)
    (precompPresheafMap_eval_vertex F P₂ c.unop) _ _ hEdge _).symm

/-- Restricted presheaf abbreviation with explicit `printedPresheaves` target type. -/
private abbrev restrictedPresheaf (U₀ : EtaleQc X)
    (M : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌) :
    (printedPresheaves (nerve (SmallEtaleQc U₀.scheme))) _⦋0⦌ :=
  (presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) M)

/-- Natural isomorphism comparing the restricted small site functor with `nisnevichStrictEquiv`. -/
private def restrictBaseObjNatIso (U₀ : EtaleQc X) :
    (equivSmallEtaleQc U₀.scheme).functor.op ⋙ (smallRestrictBase U₀).op ≅
      (EtaleQc.restrictBase U₀).op ⋙ (nisnevichStrictEquiv X).functor.op := by
  let hObjIso (U : EtaleQc U₀.scheme) :
      (smallRestrictBase U₀).obj ((equivSmallEtaleQc U₀.scheme).functor.obj U) ≅
        (nisnevichStrictEquiv X).functor.obj ((EtaleQc.restrictBase U₀).obj U) :=
    (equivSmallEtaleQc X).functor.mapIso
      ((EtaleQc.restrictBase U₀).mapIso ((equivSmallEtaleQc U₀.scheme).unitIso.app U).symm) ≪≫
      (equivSmallEtaleQcToStrictIso X).app ((EtaleQc.restrictBase U₀).obj U)
  let e2₀ : EtaleQc.restrictBase U₀ ⋙ (nisnevichStrictEquiv X).functor ≅
      (equivSmallEtaleQc U₀.scheme).functor ⋙ smallRestrictBase U₀ :=
    NatIso.ofComponents (fun U ↦ (hObjIso U).symm) (fun {U V} f ↦ by
      dsimp only [hObjIso, smallRestrictBase, Functor.comp_obj, Functor.comp_map,
        Iso.trans_symm, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_symm, Functor.mapIso_hom,
        Iso.symm_symm_eq]
      rw [Category.assoc]
      change (nisnevichStrictEquiv X).functor.map ((EtaleQc.restrictBase U₀).map f) ≫
          (equivSmallEtaleQcToStrictIso X).inv.app ((EtaleQc.restrictBase U₀).obj V) ≫ _ =
        (equivSmallEtaleQcToStrictIso X).inv.app ((EtaleQc.restrictBase U₀).obj U) ≫ _
      rw [(equivSmallEtaleQcToStrictIso X).inv.naturality_assoc,
        ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      congr 3
      exact (equivSmallEtaleQc U₀.scheme).unitIso.hom.naturality f)
  exact NatIso.op e2₀

/-- Natural isomorphism comparing `presheafπ₀` of a restricted Nisnevich sheaf
`presheafRestrict U₀ M` with `(EtaleQc.restrictBase U₀).op ⋙ nisnevichπ₀ X M`. -/
private def restrictπ₀Iso (U₀ : EtaleQc X) (M : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌) :
    (equivSmallEtaleQc U₀.scheme).functor.op ⋙
      (presheafπ₀ (SmallEtaleQc U₀.scheme)).obj
        (HomotopyCategory.mk (restrictedPresheaf U₀ M)) ≅
    (EtaleQc.restrictBase U₀).op ⋙ nisnevichπ₀ X M :=
  NatIso.ofComponents (fun U ↦
    (presheafπ₀PrecompIso (smallRestrictBase U₀) ((nisnevichIncl X).app (op ⦋0⦌) M)).app
        ((equivSmallEtaleQc U₀.scheme).functor.op.obj U) ≪≫
      ((presheafπ₀ (SmallEtaleQc X)).obj
        (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) M))).mapIso
        ((restrictBaseObjNatIso U₀).app U))
    (fun {U V} f ↦ by
      have h1 := (presheafπ₀PrecompIso (smallRestrictBase U₀)
        ((nisnevichIncl X).app (op ⦋0⦌) M)).hom.naturality
        ((equivSmallEtaleQc U₀.scheme).functor.op.map f)
      have h2 := congrArg (((presheafπ₀ (SmallEtaleQc X)).obj
        (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) M))).map)
        ((restrictBaseObjNatIso U₀).hom.naturality f)
      change ((presheafπ₀ (SmallEtaleQc U₀.scheme)).obj _).map
          ((equivSmallEtaleQc U₀.scheme).functor.op.map f) ≫
          ((presheafπ₀PrecompIso (smallRestrictBase U₀)
            ((nisnevichIncl X).app (op ⦋0⦌) M)).hom.app
              ((equivSmallEtaleQc U₀.scheme).functor.op.obj V) ≫
            ((presheafπ₀ (SmallEtaleQc X)).obj
              (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) M))).map
              ((restrictBaseObjNatIso U₀).hom.app V)) =
        ((presheafπ₀PrecompIso (smallRestrictBase U₀)
            ((nisnevichIncl X).app (op ⦋0⦌) M)).hom.app
              ((equivSmallEtaleQc U₀.scheme).functor.op.obj U) ≫
          ((presheafπ₀ (SmallEtaleQc X)).obj
            (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) M))).map
            ((restrictBaseObjNatIso U₀).hom.app U)) ≫
          ((presheafπ₀ (SmallEtaleQc X)).obj
            (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) M))).map
            ((EtaleQc.restrictBase U₀).op.map f |> (nisnevichStrictEquiv X).functor.op.map)
      rw [← Category.assoc, h1, Category.assoc, Category.assoc]
      congr 1
      dsimp only [Functor.comp_map] at h2 ⊢
      rw [← Functor.map_comp, ← Functor.map_comp, h2])

/-- Naturality of `restrictπ₀Iso` in the Nisnevich sheaf `M` along an edge `g : Edge M₁ M₂`. -/
private theorem restrictπ₀Iso_naturality (U₀ : EtaleQc X)
    {M₁ M₂ : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌} (g : Edge M₁ M₂) :
    (restrictπ₀Iso U₀ M₁).hom ≫
      Functor.whiskerLeft (EtaleQc.restrictBase U₀).op (nisnevichπ₀Map X g) =
    Functor.whiskerLeft (equivSmallEtaleQc U₀.scheme).functor.op
      ((presheafπ₀ (SmallEtaleQc U₀.scheme)).map
        (homMk ((g.map (nisnevichIncl X)).map (presheafRestrict U₀)))) ≫
      (restrictπ₀Iso U₀ M₂).hom := by
  apply NatTrans.ext
  funext U
  have h1 := NatTrans.congr_app
    (presheafπ₀PrecompIso_naturality (smallRestrictBase U₀) (g.map (nisnevichIncl X)))
    ((equivSmallEtaleQc U₀.scheme).functor.op.obj U)
  have h2 := ((presheafπ₀ (SmallEtaleQc X)).map (homMk (g.map (nisnevichIncl X)))).naturality
    ((restrictBaseObjNatIso U₀).hom.app U)
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h1
  dsimp only [Functor.comp_obj] at h2
  change ((presheafπ₀PrecompIso (smallRestrictBase U₀)
        ((nisnevichIncl X).app (op ⦋0⦌) M₁)).hom.app
          ((equivSmallEtaleQc U₀.scheme).functor.op.obj U) ≫
      ((presheafπ₀ (SmallEtaleQc X)).obj
        (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) M₁))).map
        ((restrictBaseObjNatIso U₀).hom.app U)) ≫
      ((presheafπ₀ (SmallEtaleQc X)).map (homMk (g.map (nisnevichIncl X)))).app
        ((nisnevichStrictEquiv X).functor.op.obj ((EtaleQc.restrictBase U₀).op.obj U)) =
    ((presheafπ₀ (SmallEtaleQc U₀.scheme)).map
        (homMk ((g.map (nisnevichIncl X)).map (precompPresheafMap (smallRestrictBase U₀))))).app
          ((equivSmallEtaleQc U₀.scheme).functor.op.obj U) ≫
      ((presheafπ₀PrecompIso (smallRestrictBase U₀)
          ((nisnevichIncl X).app (op ⦋0⦌) M₂)).hom.app
            ((equivSmallEtaleQc U₀.scheme).functor.op.obj U) ≫
        ((presheafπ₀ (SmallEtaleQc X)).obj
          (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) M₂))).map
          ((restrictBaseObjNatIso U₀).hom.app U))
  rw [Category.assoc, h2, ← Category.assoc, h1, Category.assoc]

/-- Generic zero-unification helper: `e.hom.app X (e.inv.app X y) = y` for `Type u`-valued functors. -/
private theorem natIso_hom_inv_apply {C : Type*} [Category C] {F G : C ⥤ Type u}
    (e : F ≅ G) (X : C) (y : G.obj X) :
    e.hom.app X (e.inv.app X y) = y := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id X) y
  simpa only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply] using h

/-- Generic zero-unification helper: pointwise naturality of a `NatTrans` between `Type u`-valued functors. -/
private theorem natTrans_naturality_apply {C : Type*} [Category C] {F G : C ⥤ Type u}
    (η : F ⟶ G) {X Y : C} (f : X ⟶ Y) (x : F.obj X) :
    η.app Y (F.map f x) = G.map f (η.app X x) := by
  have h := ConcreteCategory.congr_hom (η.naturality f) x
  simpa only [types_comp_apply] using h

/-- Generic zero-unification helper: `F.map e.inv.op (F.map e.hom.op y) = y`. -/
private theorem functor_map_inv_hom_apply {C : Type u} [SmallCategory C] (F : Cᵒᵖ ⥤ Type u)
    {a b : C} (e : a ≅ b) (y : F.obj (op b)) :
    F.map e.inv.op (F.map e.hom.op y) = y := by
  rw [← types_comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, e.inv_hom_id, op_id,
    CategoryTheory.Functor.map_id, types_id_apply]

/-- Pointwise naturality of `restrictπ₀Iso` in the exact `presheafπ₀` codomain type. -/
private theorem restrictπ₀Iso_naturality_apply (U₀ : EtaleQc X)
    {M₁ M₂ : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌} (g : Edge M₁ M₂)
    (U : EtaleQc U₀.scheme)
    (x : ((presheafπ₀ (SmallEtaleQc U₀.scheme)).obj
      (HomotopyCategory.mk (restrictedPresheaf U₀ M₁))).obj
      (op ((equivSmallEtaleQc U₀.scheme).functor.obj U))) :
    let cU := (nisnevichStrictEquiv X).functor.obj ((EtaleQc.restrictBase U₀).obj U)
    let lhs : ((presheafπ₀ (SmallEtaleQc X)).obj
        (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) M₂))).obj (op cU) :=
      ((presheafπ₀ (SmallEtaleQc X)).map (homMk (g.map (nisnevichIncl X)))).app (op cU)
        ((restrictπ₀Iso U₀ M₁).hom.app (op U) x)
    let rhs : ((presheafπ₀ (SmallEtaleQc X)).obj
        (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) M₂))).obj (op cU) :=
      (restrictπ₀Iso U₀ M₂).hom.app (op U)
        (((presheafπ₀ (SmallEtaleQc U₀.scheme)).map
          (homMk ((g.map (nisnevichIncl X)).map (presheafRestrict U₀)))).app
          (op ((equivSmallEtaleQc U₀.scheme).functor.obj U)) x)
    lhs = rhs := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (restrictπ₀Iso_naturality U₀ g) (op U)) x
  rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at h
  exact h

/-- Pointwise congruence for `(restrictπ₀Iso U₀ M).hom.app (op U)` in the `presheafπ₀` codomain. -/
private theorem restrictπ₀Iso_hom_congrArg (U₀ : EtaleQc X)
    (M : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌) (U : EtaleQc U₀.scheme)
    {x y : ((presheafπ₀ (SmallEtaleQc U₀.scheme)).obj
      (HomotopyCategory.mk ((presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) M)))).obj
      (op ((equivSmallEtaleQc U₀.scheme).functor.obj U))} (h : x = y) :
    ((restrictπ₀Iso U₀ M).hom.app (op U) x :
      ((presheafπ₀ (SmallEtaleQc X)).obj
        (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) M))).obj
        (op ((nisnevichStrictEquiv X).functor.obj ((EtaleQc.restrictBase U₀).obj U)))) =
    (restrictπ₀Iso U₀ M).hom.app (op U) y :=
  congrArg _ h

/-- Pointwise naturality of `restrictπ₀Iso` in the `nisnevichπ₀` codomain type. -/
private theorem restrictπ₀Iso_naturality_apply_nis (U₀ : EtaleQc X)
    {M₁ M₂ : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌} (g : Edge M₁ M₂)
    (U : EtaleQc U₀.scheme)
    (x : ((presheafπ₀ (SmallEtaleQc U₀.scheme)).obj
      (HomotopyCategory.mk ((presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) M₁)))).obj
      (op ((equivSmallEtaleQc U₀.scheme).functor.obj U))) :
    (nisnevichπ₀Map X g).app (op ((EtaleQc.restrictBase U₀).obj U))
        ((restrictπ₀Iso U₀ M₁).hom.app (op U) x) =
      (restrictπ₀Iso U₀ M₂).hom.app (op U)
        (((presheafπ₀ (SmallEtaleQc U₀.scheme)).map
          (homMk ((g.map (nisnevichIncl X)).map (presheafRestrict U₀)))).app
          (op ((equivSmallEtaleQc U₀.scheme).functor.obj U)) x) :=
  restrictπ₀Iso_naturality_apply U₀ g U x

/-- Lifting an étale neighborhood `q : W ⟶ (EtaleQc.restrictBase U₀).obj U` in `EtaleQc X` back
to `EtaleQc U₀.scheme`. -/
private def liftEtaleQcToRestrictBase (U₀ : EtaleQc X) (U : EtaleQc U₀.scheme)
    {W : EtaleQc X} (q : W ⟶ (EtaleQc.restrictBase U₀).obj U) :
    Σ (V : EtaleQc U₀.scheme) (f : V ⟶ U) (e : (EtaleQc.restrictBase U₀).obj V ≅ W),
      PLift (e.hom ≫ q = (EtaleQc.restrictBase U₀).map f) := by
  let q' : W.scheme ⟶ U.scheme := q.hom.left
  haveI : Etale q' := EtaleQc.instEtaleMor q
  haveI : Etale U.hom := EtaleQc.instEtaleHom U
  haveI : Etale (q' ≫ U.hom) := inferInstance
  let V : EtaleQc U₀.scheme := EtaleQc.mk (q' ≫ U.hom)
  let f : V ⟶ U := EtaleQc.homMk q' rfl
  have hW : ((EtaleQc.restrictBase U₀).obj V).hom = W.hom :=
    (Category.assoc q' U.hom U₀.hom).trans (EtaleQc.hom_w q)
  let e : (EtaleQc.restrictBase U₀).obj V ≅ W :=
    { hom := EtaleQc.homMk (𝟙 W.scheme) ((Category.id_comp W.hom).trans hW.symm)
      inv := EtaleQc.homMk (𝟙 W.scheme) ((Category.id_comp _).trans hW)
      hom_inv_id := EtaleQc.hom_ext (Category.comp_id _)
      inv_hom_id := EtaleQc.hom_ext (Category.comp_id _) }
  exact ⟨V, f, e, ⟨EtaleQc.hom_ext (Category.id_comp _)⟩⟩

/-- Every morphism `s : HomotopyCategory.mk (printedYonedaVertex (nerveVertex c)) ⟶ HomotopyCategory.mk P`
in `printedPresheaves (nerve I)` is determined by its image under `Y_c.homEquiv`, and postcomposing
with `homMk φ` corresponds to `presheafπ₀EvalEquiv` of `(presheafπ₀ I).map (homMk φ)`. -/
private theorem yoneda_corepresentable_comp_edge {I : Type u} [SmallCategory I] (c : I)
    (Y : (mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
      spaces.{u}) ⋙ spacesπ₀).CorepresentableBy
      (HomotopyCategory.mk (printedYonedaVertex (nerveVertex c))))
    {P Q : (printedPresheaves (nerve I)) _⦋0⦌}
    (f : HomotopyCategory.mk (printedYonedaVertex (nerveVertex c)) ⟶ HomotopyCategory.mk P)
    (φ : Edge P Q) :
    evalSpacesπ₀ObjEq _ Q (Y.homEquiv (f ≫ homMk φ)) =
      mapπ₀ (spacesHom (φ.map (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
        spaces.{u}))).hom (evalSpacesπ₀ObjEq _ P (Y.homEquiv f)) := by
  change Y.homEquiv (f ≫ homMk φ) = _
  rw [Y.homEquiv_comp]
  change spacesπ₀.map ((mapHomotopyCategory (evalAtVertex _ spaces.{u})).map (homMk φ))
    (evalSpacesπ₀ObjEq _ P (Y.homEquiv f)) = _
  rw [mapHomotopyCategory_map_homMk]
  exact spacesπ₀_map_homMk _ _

private theorem presheafπ₀EvalEquiv_yonedaToPresheafπ₀ {I : Type u} [SmallCategory I] (c : I)
    (Y : (mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
      spaces.{u}) ⋙ spacesπ₀).CorepresentableBy
      (HomotopyCategory.mk (printedYonedaVertex (nerveVertex c))))
    (P : (printedPresheaves (nerve I)) _⦋0⦌)
    (f : HomotopyCategory.mk (printedYonedaVertex (nerveVertex c)) ⟶ HomotopyCategory.mk P) :
    presheafπ₀EvalEquiv P c (yonedaToPresheafπ₀ c Y P f) = evalSpacesπ₀ObjEq _ P (Y.homEquiv f) :=
  (presheafπ₀EvalEquiv P c).apply_symm_apply _

/-- Generic zero-unification helper: action of `(presheafπ₀ I).map (homMk φ)` on `yonedaToPresheafπ₀`. -/
private theorem presheafπ₀_map_yonedaToPresheafπ₀ {I : Type u} [SmallCategory I] (c : I)
    (Y : (mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
      spaces.{u}) ⋙ spacesπ₀).CorepresentableBy
      (HomotopyCategory.mk (printedYonedaVertex (nerveVertex c))))
    {P Q : (printedPresheaves (nerve I)) _⦋0⦌} (φ : Edge P Q)
    (f : HomotopyCategory.mk (printedYonedaVertex (nerveVertex c)) ⟶ HomotopyCategory.mk P) :
    ((presheafπ₀ I).map (homMk φ)).app (op c) (yonedaToPresheafπ₀ c Y P f) =
      yonedaToPresheafπ₀ c Y Q (f ≫ homMk φ) := by
  apply (presheafπ₀EvalEquiv Q c).injective
  rw [presheafπ₀EvalEquiv_map_edge φ c, presheafπ₀EvalEquiv_yonedaToPresheafπ₀ c Y P f,
    presheafπ₀EvalEquiv_yonedaToPresheafπ₀ c Y Q (f ≫ homMk φ)]
  exact (yoneda_corepresentable_comp_edge c Y f φ).symm

/-- Generic zero-unification helper: postcomposing `yonedaToPresheafπ₀.symm` with `homMk φ`. -/
private theorem yonedaToPresheafπ₀_symm_comp {I : Type u} [SmallCategory I] (c : I)
    (Y : (mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
      spaces.{u}) ⋙ spacesπ₀).CorepresentableBy
      (HomotopyCategory.mk (printedYonedaVertex (nerveVertex c))))
    {P Q : (printedPresheaves (nerve I)) _⦋0⦌} (φ : Edge P Q)
    (x : ((presheafπ₀ I).obj (HomotopyCategory.mk P)).obj (op c)) :
    (yonedaToPresheafπ₀ c Y P).symm x ≫ homMk φ =
      (yonedaToPresheafπ₀ c Y Q).symm (((presheafπ₀ I).map (homMk φ)).app (op c) x) := by
  apply (yonedaToPresheafπ₀ c Y Q).injective
  rw [Equiv.apply_symm_apply, ← presheafπ₀_map_yonedaToPresheafπ₀ c Y φ, Equiv.apply_symm_apply]

/-- Generic zero-unification helper: restriction of a morphism factoring through a final presheaf `t`
agrees with any morphism from `j(c_V)` through `t`. -/
private theorem presheafπ₀_map_yonedaToPresheafπ₀_of_final {I : Type u} [SmallCategory I]
    {t B' : (printedPresheaves (nerve I)) _⦋0⦌}
    (ht : ∀ v, IsFinal spaces.{u} ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) t))
    (u₀ : Edge t B') {c_V c_U : I} (f : c_V ⟶ c_U)
    (Y_U : (mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c_U))
      spaces.{u}) ⋙ spacesπ₀).CorepresentableBy
      (HomotopyCategory.mk (printedYonedaVertex (nerveVertex c_U))))
    (Y_V : (mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c_V))
      spaces.{u}) ⋙ spacesπ₀).CorepresentableBy
      (HomotopyCategory.mk (printedYonedaVertex (nerveVertex c_V))))
    (φ_U : HomotopyCategory.mk (printedYonedaVertex (nerveVertex c_U)) ⟶ HomotopyCategory.mk t)
    (φ_V : HomotopyCategory.mk (printedYonedaVertex (nerveVertex c_V)) ⟶ HomotopyCategory.mk t) :
    ((presheafπ₀ I).obj (HomotopyCategory.mk B')).map f.op
        (yonedaToPresheafπ₀ c_U Y_U B' (φ_U ≫ homMk u₀)) =
      yonedaToPresheafπ₀ c_V Y_V B' (φ_V ≫ homMk u₀) := by
  let v_V := printedYonedaEvaluationVertex (nerveVertex c_V)
  have hSubT : Subsingleton (π₀ (spaces.vertexEquiv
      ((evalAtVertex v_V spaces.{u}).app (op ⦋0⦌) t)).obj) := by
    obtain ⟨hTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (ht v_V)).isTerminal_homotopyCategory
    refine ⟨fun c₁ c₂ ↦ ?_⟩
    exact (spacesπ₀CorepresentableBy.homEquiv (Y := HomotopyCategory.mk _)).symm.injective
      (hTerm.hom_ext _ _)
  apply (presheafπ₀EvalEquiv B' c_V).injective
  rw [presheafπ₀EvalEquiv_map_mor B' f, presheafπ₀EvalEquiv_yonedaToPresheafπ₀ c_U Y_U B',
    presheafπ₀EvalEquiv_yonedaToPresheafπ₀ c_V Y_V B',
    yoneda_corepresentable_comp_edge c_U Y_U, yoneda_corepresentable_comp_edge c_V Y_V]
  have hSq := eval_edge_naturality_homMk u₀ (printedEvalOpEdge f)
  have h1 := ConcreteCategory.congr_hom (congrArg spacesπ₀.map hSq)
    (evalSpacesπ₀ObjEq _ t (Y_U.homEquiv φ_U))
  rw [Functor.map_comp, Functor.map_comp] at h1
  exact h1.trans (congrArg (mapπ₀ (spacesHom (u₀.map (evalAtVertex v_V spaces.{u}))).hom)
    (Subsingleton.elim _ _))

/-- Generic zero-unification helper: extract a 0-simplex in `P(c)` from a morphism `j(c) ⟶ P`. -/
private theorem exists_eval_vertex_of_yonedaHom {I : Type u} [SmallCategory I] (c : I)
    (Y : (mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
      spaces.{u}) ⋙ spacesπ₀).CorepresentableBy
      (HomotopyCategory.mk (printedYonedaVertex (nerveVertex c))))
    (P : (printedPresheaves (nerve I)) _⦋0⦌)
    (χ : HomotopyCategory.mk (printedYonedaVertex (nerveVertex c)) ⟶ HomotopyCategory.mk P) :
    Nonempty ((spaces.vertexEquiv ((evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
      spaces.{u}).app (op ⦋0⦌) P)).obj _⦋0⦌) :=
  let ⟨e, _⟩ := π₀.mk_surjective (evalSpacesπ₀ObjEq _ P (Y.homEquiv χ))
  ⟨e⟩

/-- Generic zero-unification helper: extract a 0-simplex in `G(c)` from a morphism `j(c) ⟶ E`
and an edge `α : E ⟶ strictKanPresheaf G hG`. -/
private theorem exists_strictKan_vertex_of_yonedaHom {I : Type u} [SmallCategory I]
    {E : (printedPresheaves (nerve I)) _⦋0⦌}
    {G : Iᵒᵖ ⥤ SSet.{u}} (hG : ∀ c, (G.obj c).KanComplex)
    (α : Edge E (strictKanPresheaf G hG)) (c : I)
    (Y : (mapHomotopyCategory (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
      spaces.{u}) ⋙ spacesπ₀).CorepresentableBy
      (HomotopyCategory.mk (printedYonedaVertex (nerveVertex c))))
    (χ : HomotopyCategory.mk (printedYonedaVertex (nerveVertex c)) ⟶ HomotopyCategory.mk E) :
    Nonempty ((G.obj (op c)) _⦋0⦌) := by
  obtain ⟨e⟩ := exists_eval_vertex_of_yonedaHom c Y E χ
  let α_c : Edge ((evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c))
      spaces.{u}).app (op ⦋0⦌) E) (spaces.ofKan ⟨G.obj (op c), hG (op c)⟩) :=
    (α.map (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c)) spaces.{u})).ofEq
      rfl (eval_strictKanPresheaf_vertex G hG c)
  exact ⟨(spacesHom α_c).hom.app (op ⦋0⦌) e⟩

set_option backward.isDefEq.respectTransparency false in
/-- Generic zero-unification helper: lifting a morphism `x ⟶ R F` along `p.map R` to the adjunction
unit gives a section `L x ⟶ F` of `homMk p`. -/
private theorem exists_section_of_unit_lift {A B : SSet.{u + 1}} {L : A ⟶ B} {R : B ⟶ A}
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory R)
    (x : A _⦋0⦌) {F : B _⦋0⦌} (p : Edge F (L.app (op ⦋0⦌) x))
    (g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk (R.app (op ⦋0⦌) F))
    (hg : g ≫ homMk (p.map R) = adj.unit.app (HomotopyCategory.mk x)) :
    ∃ s : HomotopyCategory.mk (L.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk F, s ≫ homMk p = 𝟙 _ := by
  let g' : HomotopyCategory.mk x ⟶ (mapHomotopyCategory R).obj (HomotopyCategory.mk F) := g
  refine ⟨(adj.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk F)).symm g', ?_⟩
  apply (adj.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk (L.app (op ⦋0⦌) x))).injective
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, ← Adjunction.homEquiv_unit,
    Equiv.apply_symm_apply, mapHomotopyCategory_map_homMk, hg, Adjunction.homEquiv_unit]
  exact (Category.comp_id _).symm.trans
    (congrArg (adj.unit.app (HomotopyCategory.mk x) ≫ ·) ((mapHomotopyCategory R).map_id _).symm)

/-- Generic zero-unification helper for `congrArg` along `(presheafπ₀ I).obj (mk P) |>.map`. -/
private theorem presheafπ₀_map_congrArg {I : Type u} [SmallCategory I]
    {P : (printedPresheaves (nerve I)) _⦋0⦌} {c₁ c₂ : I} (f : c₂ ⟶ c₁)
    {a b : ((presheafπ₀ I).obj (HomotopyCategory.mk P)).obj (op c₁)} (h : a = b) :
    ((presheafπ₀ I).obj (HomotopyCategory.mk P)).map f.op a =
      ((presheafπ₀ I).obj (HomotopyCategory.mk P)).map f.op b :=
  congrArg _ h

/-- Generic helper for Step 4 of `exists_section_of_isNConnective_to_sheafifiedRepresentable`:
projecting a section of a slice-pullback fiber over a final object `t` gives a lift of `u₀`
along `p'`. -/
private theorem slicePullback_section_compat {I : Type u} [SmallCategory I]
    {t F' B' : (printedPresheaves (nerve I)) _⦋0⦌}
    (ht : IsFinal (printedPresheaves (nerve I)) t)
    (p' : Edge F' B') (u₀ : Edge t B')
    (P_slice : SlicePullback (SSet.const t) (SSet.const B') (SSet.yonedaEquiv.symm u₀.edge))
    (χ : HomotopyCategory.mk t ⟶
      HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌)
        (P_slice.functor.app (op ⦋0⦌) (overcategoryVertex p')))) :
    ∃ z : HomotopyCategory.mk t ⟶ HomotopyCategory.mk F', z ≫ homMk p' = homMk u₀ := by
  let v_p := overcategoryVertex p'
  have hProj_vp : (simplicialOvercategoryProjection (SSet.const B')).app (op ⦋0⦌) v_p = F' :=
    simplicialOvercategoryProjection_overcategoryVertex p'
  have hSqComm : homMk (overVertexEdgeStruct t (P_slice.functor.app (op ⦋0⦌) v_p)) ≫ homMk u₀ =
      homMk (P_slice.edge v_p) ≫ homMk (overVertexEdgeStruct B' v_p) :=
    homMk_comp_eq_of_square (P_slice.yonedaEquiv_symm_overVertexEdgeStruct_functor v_p)
      (P_slice.objectSquare_zero v_p).symm (P_slice.objectSquare_one v_p).symm
      (P_slice.yonedaEquiv_symm_overVertexEdgeStruct v_p)
  have hEndT : χ ≫ homMk (overVertexEdgeStruct t (P_slice.functor.app (op ⦋0⦌) v_p)) = 𝟙 _ := by
    obtain ⟨hTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
    exact hTerm.hom_ext _ _
  refine ⟨χ ≫ homMk (P_slice.edge v_p) ≫ eqToHom (congrArg HomotopyCategory.mk hProj_vp), ?_⟩
  have hOV : homMk (overVertexEdgeStruct B' v_p) =
      eqToHom (congrArg HomotopyCategory.mk hProj_vp) ≫ homMk p' := by
    have key {x₁ x₂ y : (printedPresheaves (nerve I)) _⦋0⦌} (hx : x₁ = x₂)
        (e₁ : Edge x₁ y) (e₂ : Edge x₂ y) (he : e₁.edge = e₂.edge) :
        homMk e₁ = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e₂ := by
      subst hx; rw [eqToHom_refl, Category.id_comp, Edge.ext he]
    exact key hProj_vp (overVertexEdgeStruct B' v_p) p' (overVertexEdgeStruct_overcategoryVertex p')
  calc (χ ≫ homMk (P_slice.edge v_p) ≫ eqToHom (congrArg HomotopyCategory.mk hProj_vp)) ≫ homMk p'
      = χ ≫ homMk (P_slice.edge v_p) ≫ homMk (overVertexEdgeStruct B' v_p) := by
        rw [Category.assoc, Category.assoc, ← hOV]
    _ = χ ≫ homMk (overVertexEdgeStruct t (P_slice.functor.app (op ⦋0⦌) v_p)) ≫ homMk u₀ := by
        rw [hSqComm]
    _ = homMk u₀ := by rw [← Category.assoc, hEndT, Category.id_comp]

private theorem eqToHom_comp_homMk_eq {C : SSet.{u + 1}} [C.Quasicategory]
    {x₁ x₂ y₁ y₂ : C _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂) (he : e₁.edge = e₂.edge) :
    eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk e₁ =
      homMk e₂ ≫ eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
  subst hx hy; simp [Edge.ext he]

private theorem eqToHom_comp_homMk_ofEq {C : SSet.{u + 1}} [C.Quasicategory]
    {x₁ x₂ y₁ y₂ : C _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂) (e : Edge x₂ y₁) :
    eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e =
      homMk (e.ofEq hx.symm hy) ≫ eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
  subst hx hy; simp; rfl

set_option maxHeartbeats 800000 in
/-- Generic `conePointClass` naturality step over an arbitrary small category `I`: if a boundary
sphere `ζ_E` in `E(c_U)` corresponds to `c_ζ ∈ π₀(E_A(c_U))` under a limit cone `q_E`, and the
restriction of `c_ζ` along `f : c_V ⟶ c_U` lies in the image of `hκ_E.apexEdge` at `p_V ∈ E(c_V)`,
then the restriction of `ζ_E` along `f` is homotopic to `SSet.const p_V`. -/
private theorem nullhomotopic_of_cone_apex_lift {I : Type u} [SmallCategory I] {j : ℕ}
    {E : (printedPresheaves (nerve I)) _⦋0⦌}
    {q_E : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
      printedPresheaves (nerve I)}
    {κ_E : simplicialJoin (Δ[1] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
      printedPresheaves (nerve I)}
    (hκ_E : IsConstantConeMorphism E q_E κ_E)
    (hq_E : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ≫ q_E =
      SSet.const E)
    (hq_E_pt : simplicialLeftConePoint.app (∂Δ[j + 1] : SSet.{u + 1}) ≫ q_E =
      SSet.const (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1})
        (∂Δ[j + 1] : SSet.{u + 1}) ≫ q_E)))
    {c_U c_V : I} (f : c_V ⟶ c_U)
    (ζ_E : (∂Δ[j + 1] : SSet.{u}) ⟶
      (spaces.vertexEquiv ((evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c_U))
        spaces.{u}).app (op ⦋0⦌) E)).obj)
    (c_ζ : π₀ (spaces.vertexEquiv ((evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c_U))
      spaces.{u}).app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1})
        (∂Δ[j + 1] : SSet.{u + 1}) ≫ q_E)))).obj)
    (hc_ζ : conePointClass (boundaryULiftIso.{u} (j + 1))
      (q_E ≫ evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c_U)) spaces.{u})
      ((Category.assoc _ q_E _).symm.trans ((congrArg (· ≫ _) hq_E_pt).trans (SSet.const_comp _ _)))
      ((Category.assoc _ q_E _).symm.trans ((congrArg (· ≫ _) hq_E).trans (SSet.const_comp _ _)))
      c_ζ = simplicialMapClass ζ_E)
    (p_V : (spaces.vertexEquiv ((evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c_V))
      spaces.{u}).app (op ⦋0⦌) E)).obj _⦋0⦌)
    (hp_img : mapπ₀ (spacesHom (hκ_E.apexEdge.map
        (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex c_V)) spaces.{u}))).hom
      (π₀.mk p_V) =
      mapπ₀ (spacesHom (((printedEvalOpEdge f).map (diagramOf (SSet.yonedaEquiv
        (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ≫ q_E)))).ofEq
        (eval_vertex _ (printedYonedaEvaluationVertex (nerveVertex c_U))).symm
        (eval_vertex _ (printedYonedaEvaluationVertex (nerveVertex c_V))).symm)).hom c_ζ) :
    (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map
      (spacesHom (((printedEvalOpEdge f).map (diagramOf E)).ofEq
        (eval_vertex E (printedYonedaEvaluationVertex (nerveVertex c_U))).symm
        (eval_vertex E (printedYonedaEvaluationVertex (nerveVertex c_V))).symm)).hom
      (simplicialMapClass ζ_E) = simplicialMapClass (SSet.const p_V) := by
  let E_A := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1})
    (∂Δ[j + 1] : SSet.{u + 1}) ≫ q_E)
  let v_U := printedYonedaEvaluationVertex (nerveVertex c_U)
  let v_V := printedYonedaEvaluationVertex (nerveVertex c_V)
  let c_ζV : π₀ (spaces.vertexEquiv ((evalAtVertex v_V spaces.{u}).app (op ⦋0⦌) E_A)).obj :=
    mapπ₀ (spacesHom (((printedEvalOpEdge f).map (diagramOf E_A)).ofEq
      (eval_vertex E_A v_U).symm (eval_vertex E_A v_V).symm)).hom c_ζ
  have hq_E_pt_val (v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op) _⦋0⦌) :
      simplicialLeftConePoint.app (∂Δ[j + 1] : SSet.{u + 1}) ≫
        (q_E ≫ evalAtVertex v spaces.{u}) =
      SSet.const ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) E_A) :=
    (Category.assoc _ q_E _).symm.trans ((congrArg (· ≫ _) hq_E_pt).trans (SSet.const_comp _ _))
  have hq_E_diag_val (v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I).op) _⦋0⦌) :
      simplicialLeftConeDiagram.app (∂Δ[j + 1] : SSet.{u + 1}) ≫
        (q_E ≫ evalAtVertex v spaces.{u}) =
      SSet.const ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) E) :=
    (Category.assoc _ q_E _).symm.trans ((congrArg (· ≫ _) hq_E).trans (SSet.const_comp _ _))
  have hApexEqV : (evalAtVertex v_V spaces.{u}).app (op ⦋0⦌) E_A =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ≫
        (q_E ≫ evalAtVertex v_V spaces.{u})) := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  have hConst_pV := (hκ_E.comp (evalAtVertex v_V spaces.{u})).conePointClass_apexEdge
    (boundaryULiftIso.{u} (j + 1))
    ((hq_E_pt_val v_V).trans (congrArg SSet.const hApexEqV))
    (hq_E_diag_val v_V) p_V
  rw [← mapπ₀_mk] at hConst_pV
  have hApexV : (hκ_E.comp (evalAtVertex v_V spaces.{u})).apexEdge =
      (hκ_E.apexEdge.map (evalAtVertex v_V spaces.{u})).ofEq rfl hApexEqV :=
    Edge.ext (hκ_E.apexEdge_comp_edge (evalAtVertex v_V spaces.{u}))
  have hq_E_pt_diag : simplicialLeftConePoint.app (∂Δ[j + 1] : SSet.{u + 1}) ≫ q_E =
      SSet.const (SSet.functionSpaceVertexEquiv _ _ (diagramOf E_A)) :=
    hq_E_pt.trans (congrArg SSet.const (Equiv.apply_symm_apply _ E_A).symm)
  have hq_E_diag_diag : simplicialLeftConeDiagram.app (∂Δ[j + 1] : SSet.{u + 1}) ≫ q_E =
      SSet.const (SSet.functionSpaceVertexEquiv _ _ (diagramOf E)) :=
    hq_E.trans (congrArg SSet.const (Equiv.apply_symm_apply _ E).symm)
  have hNatCone := conePointClass_evalAtVertex_naturality (boundaryULiftIso.{u} (j + 1))
    q_E (P := diagramOf E_A) (G := diagramOf E)
    hq_E_pt_diag hq_E_diag_diag
    (printedEvalOpEdge f)
    (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) (eval_vertex E_A v_U)) c_ζ)
  have hCastEq {a₁ a₂ y₁ y₂ : spaces.{u} _⦋0⦌}
      (q₀ : simplicialLeftCone (∂Δ[j + 1] : SSet.{u + 1}) ⟶ spaces.{u})
      (ha₁ : simplicialLeftConePoint.app _ ≫ q₀ = SSet.const a₁)
      (hy₁ : simplicialLeftConeDiagram.app _ ≫ q₀ = SSet.const y₁)
      (ha₂ : simplicialLeftConePoint.app _ ≫ q₀ = SSet.const a₂)
      (hy₂ : simplicialLeftConeDiagram.app _ ≫ q₀ = SSet.const y₂)
      (h_a : a₁ = a₂) (h_y : y₁ = y₂) (c₀ : π₀ (spaces.vertexEquiv a₁).obj) :
      Equiv.cast (congrArg (fun s ↦ (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).obj
        (spaces.vertexEquiv s).obj) h_y)
        (conePointClass (boundaryULiftIso.{u} (j + 1)) q₀ ha₁ hy₁ c₀) =
      conePointClass (boundaryULiftIso.{u} (j + 1)) q₀ ha₂ hy₂
        (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) h_a) c₀) := by
    subst h_a h_y; rfl
  have hStep1 := hCastEq (q_E ≫ evalAtVertex v_U spaces.{u})
    (hq_E_pt_val v_U) (hq_E_diag_val v_U)
    (comp_evalAtVertex_eq_const hq_E_pt_diag v_U)
    (comp_evalAtVertex_eq_const hq_E_diag_diag v_U)
    (eval_vertex E_A v_U) (eval_vertex E v_U) c_ζ
  have hStep2 := hCastEq (q_E ≫ evalAtVertex v_V spaces.{u})
    (hq_E_pt_val v_V) (hq_E_diag_val v_V)
    (comp_evalAtVertex_eq_const hq_E_pt_diag v_V)
    (comp_evalAtVertex_eq_const hq_E_diag_diag v_V)
    (eval_vertex E_A v_V) (eval_vertex E v_V) c_ζV
  have hStep3 := hCastEq (q_E ≫ evalAtVertex v_V spaces.{u})
    (hq_E_pt_val v_V) (hq_E_diag_val v_V)
    ((hq_E_pt_val v_V).trans (congrArg SSet.const hApexEqV))
    (hq_E_diag_val v_V)
    hApexEqV rfl c_ζV
  have hResE_cast :
      Equiv.cast (congrArg (fun s ↦ (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).obj
        (spaces.vertexEquiv s).obj) (eval_vertex E v_V))
        ((simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map
          (spacesHom (((printedEvalOpEdge f).map (diagramOf E)).ofEq
            (eval_vertex E v_U).symm (eval_vertex E v_V).symm)).hom
          (simplicialMapClass ζ_E)) =
      (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map
        (spacesHom ((printedEvalOpEdge f).map (diagramOf E))).hom
        (Equiv.cast (congrArg (fun s ↦ (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).obj
          (spaces.vertexEquiv s).obj) (eval_vertex E v_U)) (simplicialMapClass ζ_E)) := by
    have key {x₁ x₂ y₁ y₂ : spaces.{u} _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂) (e : Edge x₁ y₁)
        (w : (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).obj (spaces.vertexEquiv x₂).obj) :
        Equiv.cast (congrArg (fun s ↦ (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).obj
          (spaces.vertexEquiv s).obj) hy.symm)
          ((simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map
            (spacesHom (e.ofEq hx hy)).hom w) =
        (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map (spacesHom e).hom
          (Equiv.cast (congrArg (fun s ↦ (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).obj
            (spaces.vertexEquiv s).obj) hx.symm) w) := by
      subst hx hy; rfl
    exact key (eval_vertex E v_U).symm (eval_vertex E v_V).symm _ _
  have hResA_cast :
      Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) (eval_vertex E_A v_V)) c_ζV =
      mapπ₀ (spacesHom ((printedEvalOpEdge f).map (diagramOf E_A))).hom
        (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) (eval_vertex E_A v_U))
          c_ζ) := by
    have key {x₁ x₂ y₁ y₂ : spaces.{u} _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂) (e : Edge x₁ y₁)
        (w : π₀ (spaces.vertexEquiv x₂).obj) :
        Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hy.symm)
          (mapπ₀ (spacesHom (e.ofEq hx hy)).hom w) =
        mapπ₀ (spacesHom e).hom
          (Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hx.symm) w) := by
      subst hx hy; rfl
    exact key (eval_vertex E_A v_U).symm (eval_vertex E_A v_V).symm _ c_ζ
  have hApex_cast :
      Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hApexEqV) c_ζV =
      mapπ₀ (spacesHom (hκ_E.comp (evalAtVertex v_V spaces.{u})).apexEdge).hom (π₀.mk p_V) := by
    dsimp only [c_ζV]
    rw [← hp_img, hApexV]
    have key {x y₁ y₂ : spaces.{u} _⦋0⦌} (hy : y₁ = y₂) (e : Edge x y₁)
        (w : π₀ (spaces.vertexEquiv x).obj) :
        Equiv.cast (congrArg (fun s ↦ π₀ (spaces.vertexEquiv s).obj) hy)
          (mapπ₀ (spacesHom e).hom w) =
        mapπ₀ (spacesHom (e.ofEq rfl hy)).hom w := by
      subst hy; rfl
    exact key hApexEqV _ _
  apply (Equiv.cast (congrArg (fun s ↦ (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).obj
    (spaces.vertexEquiv s).obj) (eval_vertex E v_V))).injective
  rw [hResE_cast, ← hc_ζ, hStep1, ← hNatCone, ← hResA_cast, ← hStep2]
  congr 1
  have hEnd : conePointClass (boundaryULiftIso.{u} (j + 1)) (q_E ≫ evalAtVertex v_V spaces.{u})
      (hq_E_pt_val v_V) (hq_E_diag_val v_V) c_ζV =
      simplicialMapClass (SSet.const p_V) := by
    rw [hApex_cast] at hStep3
    simpa only [Equiv.cast_refl, Equiv.refl_apply] using hStep3.trans hConst_pV
  exact hEnd

set_option maxHeartbeats 400000 in
/-- Degree-`0` case of `isLocallyNisnevichConnective_slicePullback_fiber`. -/
private theorem isLocallyNisnevichConnective_slicePullback_fiber_zero (U₀ : EtaleQc X) (d : ℕ)
    {F B : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌} (p : Edge F B)
    (hp : IsNConnective ((d : WithTop ℕ) : WithBot (WithTop ℕ)) p)
    (u₀ : Edge (baseTerminalPresheaf U₀.scheme)
      ((presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) B)))
    (P_slice : SlicePullback (SSet.const (baseTerminalPresheaf U₀.scheme))
      (SSet.const ((presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) B)))
      (SSet.yonedaEquiv.symm u₀.edge))
    (G : (SmallEtaleQc U₀.scheme)ᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex)
    (hHomE : AreHomotopic
      ((functionSpaceVertexEquiv _ spaces.{u}).symm
        ((simplicialOvercategoryProjection
          (SSet.const (baseTerminalPresheaf U₀.scheme))).app (op ⦋0⦌)
          (P_slice.functor.app (op ⦋0⦌)
            (overcategoryVertex ((p.map (nisnevichIncl X)).map (presheafRestrict U₀))))))
      ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso (SmallEtaleQc U₀.scheme)).inv ≫
        strictKanDiagramNerve G hG))
    [CompactSpace X] (U : EtaleQc U₀.scheme) (x : U.scheme)
    (ζ : (∂Δ[0] : SSet.{u}) ⟶ ((equivSmallEtaleQc U₀.scheme).functor.op ⋙ G).obj (op U)) :
    ∃ (V : EtaleQc U₀.scheme) (f : V ⟶ U) (t : Spec (U.scheme.residueField x) ⟶ V.scheme),
      t ≫ f.hom.left = U.scheme.fromSpecResidueField x ∧
      ∃ ψ : (Δ[0] : SSet.{u}) ⟶ ((equivSmallEtaleQc U₀.scheme).functor.op ⋙ G).obj (op V),
        (boundary 0).ι ≫ ψ = ζ ≫ ((equivSmallEtaleQc U₀.scheme).functor.op ⋙ G).map f.op := by
  let : (nisnevichSheaves X : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_nisnevichSheaves X).quasicategory
  let I_U := SmallEtaleQc U₀.scheme
  let eU := (equivSmallEtaleQc U₀.scheme).functor
  let t_U : (printedPresheaves (nerve I_U)) _⦋0⦌ := baseTerminalPresheaf U₀.scheme
  let F' : (printedPresheaves (nerve I_U)) _⦋0⦌ :=
    (presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) F)
  let B' : (printedPresheaves (nerve I_U)) _⦋0⦌ :=
    (presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) B)
  let p' : Edge F' B' := (p.map (nisnevichIncl X)).map (presheafRestrict U₀)
  let v_p := overcategoryVertex p'
  obtain ⟨α, -, -, -⟩ := exists_strictKan_edges_of_areHomotopic hG hHomE
  let c_U : I_U := eU.obj U
  let U_X : EtaleQc X := (EtaleQc.restrictBase U₀).obj U
  -- Case `r = 0`: lift a component of `u₀` along the effective epimorphism `p`.
  obtain ⟨Y_U⟩ := nonempty_corepresentableBy_printedYonedaVertex (nerveVertex c_U)
  obtain ⟨u_arr, h1_u, h0_u⟩ :=
    (isFinal_baseTerminalPresheaf U₀.scheme).exists_hom (printedYonedaVertex (nerveVertex c_U))
  let φ_U : HomotopyCategory.mk (printedYonedaVertex (nerveVertex c_U)) ⟶
      HomotopyCategory.mk t_U := homMk (Edge.mk u_arr h1_u h0_u)
  let b_U : ((presheafπ₀ I_U).obj (HomotopyCategory.mk B')).obj (op c_U) :=
    yonedaToPresheafπ₀ c_U Y_U B' (φ_U ≫ homMk u₀)
  let b_UX : (nisnevichπ₀ X B).obj (op U_X) := (restrictπ₀Iso U₀ B).hom.app (op U) b_U
  let x' : U_X.scheme := x
  have hp_epi : IsEffectiveEpimorphism p :=
    (isNConnective_zero_iff p).1 (hp.mono (WithBot.coe_le_coe.2 (Nat.cast_nonneg d)))
  have hInj : Function.Injective fun φ : HomotopyCategory.mk B ⟶
      HomotopyCategory.mk (nisnevichSkyscraperObject X (U_X.scheme.residueField x')
        (U_X.scheme.fromSpecResidueField x' ≫ U_X.hom)) ↦ homMk p ≫ φ :=
    hp_epi.injective_homMk_comp (isTruncatedObject_nisnevichSkyscraperObject X _ _)
  obtain ⟨W, q, t, ht, a_W, ha_W⟩ := exists_etale_lift_of_injective_comp X p x' hInj b_UX
  obtain ⟨V, f, eVW, ⟨hf_eq⟩⟩ := liftEtaleQcToRestrictBase U₀ U q
  let c_V : I_U := eU.obj V
  let v_V := printedYonedaEvaluationVertex (nerveVertex c_V)
  obtain ⟨Y_V⟩ := nonempty_corepresentableBy_printedYonedaVertex (nerveVertex c_V)
  -- Pull `a_W` back along `eVW` and across `restrictπ₀Iso U₀ F` to get `ψ_V : j(c_V) ⟶ π(v_p)`.
  have hProj_vp : (simplicialOvercategoryProjection (SSet.const B')).app (op ⦋0⦌) v_p = F' :=
    simplicialOvercategoryProjection_overcategoryVertex p'
  let a_V : ((presheafπ₀ I_U).obj (HomotopyCategory.mk F')).obj (op c_V) :=
    (restrictπ₀Iso U₀ F).inv.app (op V) ((nisnevichπ₀ X F).map eVW.hom.op a_W)
  let ψ_V : HomotopyCategory.mk (printedYonedaVertex (nerveVertex c_V)) ⟶
      HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const B')).app (op ⦋0⦌) v_p) :=
    (yonedaToPresheafπ₀ c_V Y_V F').symm a_V ≫
      eqToHom (congrArg HomotopyCategory.mk hProj_vp.symm)
  obtain ⟨uV_arr, h1_uV, h0_uV⟩ :=
    (isFinal_baseTerminalPresheaf U₀.scheme).exists_hom (printedYonedaVertex (nerveVertex c_V))
  let φ_V : HomotopyCategory.mk (printedYonedaVertex (nerveVertex c_V)) ⟶
      HomotopyCategory.mk t_U := homMk (Edge.mk uV_arr h1_uV h0_uV)
  have hCompat : φ_V ≫ homMk u₀ = ψ_V ≫ homMk (overVertexEdgeStruct B' v_p) := by
    apply (yonedaToPresheafπ₀ c_V Y_V B').injective
    have hRHS : yonedaToPresheafπ₀ c_V Y_V B' (ψ_V ≫ homMk (overVertexEdgeStruct B' v_p)) =
        ((presheafπ₀ I_U).obj (HomotopyCategory.mk B')).map (eU.map f).op b_U := by
      have hEqEdge : eqToHom (congrArg HomotopyCategory.mk hProj_vp.symm) ≫
          homMk (overVertexEdgeStruct B' v_p) = homMk p' := by
        have key {x₁ x₂ y : (printedPresheaves (nerve I_U)) _⦋0⦌} (hx : x₁ = x₂)
            (e₁ : Edge x₁ y) (e₂ : Edge x₂ y) (he : e₁.edge = e₂.edge) :
            eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk e₁ = homMk e₂ := by
          subst hx; simp [Edge.ext he]
        exact key hProj_vp (overVertexEdgeStruct B' v_p) p'
          (overVertexEdgeStruct_overcategoryVertex p')
      dsimp only [ψ_V]
      rw [Category.assoc, hEqEdge, yonedaToPresheafπ₀_symm_comp c_V Y_V p' a_V,
        Equiv.apply_symm_apply]
      apply ((restrictπ₀Iso U₀ B).app (op V)).toEquiv.injective
      change (restrictπ₀Iso U₀ B).hom.app (op V) _ = (restrictπ₀Iso U₀ B).hom.app (op V) _
      have hNatP := (restrictπ₀Iso_naturality_apply_nis U₀ p V a_V).symm
      have hInvF : (restrictπ₀Iso U₀ F).hom.app (op V) a_V =
          (nisnevichπ₀ X F).map eVW.hom.op a_W :=
        natIso_hom_inv_apply (restrictπ₀Iso U₀ F) (op V) ((nisnevichπ₀ X F).map eVW.hom.op a_W)
      have hNatVW : (nisnevichπ₀Map X p).app (op ((EtaleQc.restrictBase U₀).obj V))
          ((nisnevichπ₀ X F).map eVW.hom.op a_W) =
          (nisnevichπ₀ X B).map eVW.hom.op ((nisnevichπ₀Map X p).app (op W) a_W) :=
        natTrans_naturality_apply (nisnevichπ₀Map X p) eVW.hom.op a_W
      have hComp : (nisnevichπ₀ X B).map eVW.hom.op ((nisnevichπ₀ X B).map q.op b_UX) =
          (nisnevichπ₀ X B).map ((EtaleQc.restrictBase U₀).map f).op b_UX := by
        rw [← types_comp_apply, ← Functor.map_comp, ← op_comp, hf_eq]
      exact hNatP.trans <|
        (congrArg ((nisnevichπ₀Map X p).app (op ((EtaleQc.restrictBase U₀).obj V))) hInvF).trans <|
        hNatVW.trans <|
        (congrArg ((nisnevichπ₀ X B).map eVW.hom.op) ha_W).trans <|
        hComp.trans (natTrans_naturality_apply (restrictπ₀Iso U₀ B).hom f.op b_U).symm
    have hLHS : yonedaToPresheafπ₀ c_V Y_V B' (φ_V ≫ homMk u₀) =
        ((presheafπ₀ I_U).obj (HomotopyCategory.mk B')).map (eU.map f).op b_U :=
      (presheafπ₀_map_yonedaToPresheafπ₀_of_final (isFinal_eval_baseTerminalPresheaf U₀.scheme)
        u₀ (eU.map f) Y_U Y_V φ_U φ_V).symm
    exact hLHS.trans hRHS.symm
  obtain ⟨χ, -, -⟩ := P_slice.exists_hom_object v_p φ_V ψ_V hCompat
  obtain ⟨g_V⟩ := exists_strictKan_vertex_of_yonedaHom hG α c_V Y_V χ
  let t' : Spec (U.scheme.residueField x) ⟶ V.scheme := t ≫ eVW.inv.hom.left
  have ht' : t' ≫ f.hom.left = U.scheme.fromSpecResidueField x := by
    have hLeft : eVW.inv.hom.left ≫ f.hom.left = q.hom.left := by
      have h1 : eVW.inv ≫ (EtaleQc.restrictBase U₀).map f = q := by
        rw [← hf_eq, Iso.inv_hom_id_assoc]
      exact congrArg (fun m : W ⟶ U_X ↦ m.hom.left) h1
    exact (Category.assoc t eVW.inv.hom.left f.hom.left).trans ((congrArg (t ≫ ·) hLeft).trans ht)
  refine ⟨V, f, t', ht', SSet.const g_V, ?_⟩
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro ⟨s, hs⟩
  exfalso
  rw [boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hs
  obtain ⟨j, hj⟩ := hs
  rw [stdSimplex.mem_face_iff] at hj
  have h0 : (stdSimplex.objEquiv s).toOrderHom (0 : Fin (n.unop.len + 1)) ≠ j :=
    Finset.notMem_singleton.mp (Finset.mem_compl.mp (hj 0))
  let : Subsingleton (Fin (⦋0⦌.len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  exact h0 (Subsingleton.elim _ _)

set_option maxHeartbeats 1200000 in
/-- Positive-degree case (`r = j + 1 ≤ d`) of `isLocallyNisnevichConnective_slicePullback_fiber`. -/
private theorem isLocallyNisnevichConnective_slicePullback_fiber_succ (U₀ : EtaleQc X) (d : ℕ)
    {F B : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌} (p : Edge F B)
    (hp : IsNConnective ((d : WithTop ℕ) : WithBot (WithTop ℕ)) p)
    (u₀ : Edge (baseTerminalPresheaf U₀.scheme)
      ((presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) B)))
    (P_slice : SlicePullback (SSet.const (baseTerminalPresheaf U₀.scheme))
      (SSet.const ((presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) B)))
      (SSet.yonedaEquiv.symm u₀.edge))
    (G : (SmallEtaleQc U₀.scheme)ᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex)
    (hHomE : AreHomotopic
      ((functionSpaceVertexEquiv _ spaces.{u}).symm
        ((simplicialOvercategoryProjection
          (SSet.const (baseTerminalPresheaf U₀.scheme))).app (op ⦋0⦌)
          (P_slice.functor.app (op ⦋0⦌)
            (overcategoryVertex ((p.map (nisnevichIncl X)).map (presheafRestrict U₀))))))
      ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso (SmallEtaleQc U₀.scheme)).inv ≫
        strictKanDiagramNerve G hG))
    [CompactSpace X] (U : EtaleQc U₀.scheme) (x : U.scheme) (j : ℕ) (hr : j + 1 ≤ d)
    (ζ : (∂Δ[j + 1] : SSet.{u}) ⟶ ((equivSmallEtaleQc U₀.scheme).functor.op ⋙ G).obj (op U)) :
    ∃ (V : EtaleQc U₀.scheme) (f : V ⟶ U) (t : Spec (U.scheme.residueField x) ⟶ V.scheme),
      t ≫ f.hom.left = U.scheme.fromSpecResidueField x ∧
      ∃ ψ : (Δ[j + 1] : SSet.{u}) ⟶ ((equivSmallEtaleQc U₀.scheme).functor.op ⋙ G).obj (op V),
        (boundary (j + 1)).ι ≫ ψ =
          ζ ≫ ((equivSmallEtaleQc U₀.scheme).functor.op ⋙ G).map f.op := by
  let : (nisnevichSheaves X : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_nisnevichSheaves X).quasicategory
  let I_U := SmallEtaleQc U₀.scheme
  let eU := (equivSmallEtaleQc U₀.scheme).functor
  let t_U : (printedPresheaves (nerve I_U)) _⦋0⦌ := baseTerminalPresheaf U₀.scheme
  let F' : (printedPresheaves (nerve I_U)) _⦋0⦌ :=
    (presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) F)
  let B' : (printedPresheaves (nerve I_U)) _⦋0⦌ :=
    (presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) B)
  let p' : Edge F' B' := (p.map (nisnevichIncl X)).map (presheafRestrict U₀)
  let v_p := overcategoryVertex p'
  let E := (simplicialOvercategoryProjection (SSet.const t_U)).app (op ⦋0⦌)
    (P_slice.functor.app (op ⦋0⦌) v_p)
  obtain ⟨α, β, -, hβα⟩ := exists_strictKan_edges_of_areHomotopic hG hHomE
  obtain ⟨L, hL, hLex⟩ := (isSheafTopos_nisnevichInfinityTopology X).isGeometricMorphism_ι
  have hCartShv : IsCartesianFibration (arrowEndpoint (nisnevichSheaves X : SSet.{u + 1}) 1) :=
    isCartesianFibration_arrowTarget_iff_cospanLimits.2
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
        (IsInfinityTopos.admitsFiniteColimits_op (isInfinityTopos_nisnevichSheaves X))
        (Λ[2, 2] : SSet.{u + 1}))
  have hFinShv : IsFinal (nisnevichSheaves X : SSet.{u + 1})
      (L.app (op ⦋0⦌) (baseTerminalPresheaf X)) :=
    hLex.isFinal_image (isFinal_baseTerminalPresheaf X)
  let c_U : I_U := eU.obj U
  let v_U := printedYonedaEvaluationVertex (nerveVertex c_U)
  let U_X : EtaleQc X := (EtaleQc.restrictBase U₀).obj U
  -- Case `r = j + 1 ≤ d` (so `j < d`).
  let : (simplicialOvercategory (SSet.const B :
      (Δ[0] : SSet.{u + 1}) ⟶ (nisnevichSheaves X : SSet.{u + 1}))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hj : ((j : WithTop ℕ) : WithBot (WithTop ℕ)) < ((d : WithTop ℕ) : WithBot (WithTop ℕ)) :=
    WithBot.coe_lt_coe.2 (WithTop.coe_lt_coe.2 (Nat.lt_of_succ_le hr))
  have hv : HasTrivialHomotopyGroup (overcategoryVertex p) j := hp.hasTrivialHomotopyGroup hj
  obtain ⟨q, κ, hq, hlim, hκ⟩ := hv.exists_isConstantConeMorphism
  -- Push `(q, κ)` along `pointSliceMap (nisnevichIncl X) B ≫ pointSliceMap (presheafRestrict U₀) _ ≫ P_slice.functor ≫ π_t`.
  let Φ₁ := pointSliceMap (nisnevichIncl X) B
  let Φ₂ := pointSliceMap (presheafRestrict U₀) ((nisnevichIncl X).app (op ⦋0⦌) B)
  let Φ_B := Φ₁ ≫ Φ₂
  let π_t := simplicialOvercategoryProjection (SSet.const t_U : (Δ[0] : SSet.{u + 1}) ⟶ _)
  let Φ_all := Φ_B ≫ P_slice.functor ≫ π_t
  have hlim₁ : IsLimitDiagram (q ≫ Φ₁) :=
    isLimitDiagram_comp_pointSliceMap (nisnevichIncl X) B hlim fun r hr' ↦
      hL.isLimitDiagram_comp r hr'
  have hlim₂ : IsLimitDiagram (q ≫ Φ_B) := by
    rw [← Category.assoc]
    refine isLimitDiagram_comp_pointSliceMap (presheafRestrict U₀) _ hlim₁ fun _ hr' ↦ ?_
    have hSmallBd : FunctorToTypes.Small.{u} (∂Δ[j + 1] : SSet.{u + 1}) := fun n ↦ by
      let : Small.{u} ((Δ[j + 1] : SSet.{u + 1}).obj n) := smallStdSimplex (j + 1) n
      exact small_of_injective Subtype.val_injective
    exact @isLimitDiagram_comp_presheafRestrict _ U₀
      (simplicialJoin (∂Δ[j + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}))
      (smallJoin hSmallBd (smallStdSimplex 0)) _ hr'
  have hlimE : IsLimitDiagram (q ≫ Φ_all) := by
    dsimp only [Φ_all]
    rw [← Category.assoc]
    exact P_slice.isLimitDiagram_comp_functor_projection (isFinal_baseTerminalPresheaf U₀.scheme)
      hlim₂
  -- Check that `Φ_B` sends `overcategoryVertex p` to `v_p = overcategoryVertex p'`.
  have hΦ_vp : Φ_B.app (op ⦋0⦌) (overcategoryVertex p) = v_p := by
    change (pointSliceMap (presheafRestrict U₀) _).app (op ⦋0⦌)
      ((pointSliceMap (nisnevichIncl X) B).app (op ⦋0⦌) (overcategoryVertex p)) = _
    rw [pointSliceMap_overcategoryVertex, pointSliceMap_overcategoryVertex]
  have hΦ_all_vp : Φ_all.app (op ⦋0⦌) (overcategoryVertex p) = E := by
    change π_t.app (op ⦋0⦌) (P_slice.functor.app (op ⦋0⦌)
      (Φ_B.app (op ⦋0⦌) (overcategoryVertex p))) = E
    rw [hΦ_vp]
  let q_E := q ≫ Φ_all
  let κ_E := κ ≫ Φ_all
  have hκ_E : IsConstantConeMorphism E q_E κ_E := hΦ_all_vp ▸ hκ.comp Φ_all
  have hq_E : simplicialJoinInr _ _ ≫ q_E = SSet.const E := by
    rw [← Category.assoc, hq, SSet.const_comp, hΦ_all_vp]
  let v_A := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ≫ q)
  let A := (simplicialOvercategoryProjection (SSet.const B : (Δ[0] : SSet.{u + 1}) ⟶ _)).app (op ⦋0⦌) v_A
  let v_A' := Φ_B.app (op ⦋0⦌) v_A
  let E_A := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ≫ q_E)
  have hE_A : E_A = π_t.app (op ⦋0⦌) (P_slice.functor.app (op ⦋0⦌) v_A') := by
    dsimp only [E_A, q_E, Φ_all]
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hq_E_pt : simplicialLeftConePoint.app (∂Δ[j + 1] : SSet.{u + 1}) ≫ q_E = SSet.const E_A := by
    apply SSet.yonedaEquiv.injective; exact (SSet.yonedaEquiv_const E_A).symm
  have hq_E_pt_val (v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I_U).op) _⦋0⦌) :
      simplicialLeftConePoint.app (∂Δ[j + 1] : SSet.{u + 1}) ≫
        (q_E ≫ evalAtVertex v spaces.{u}) =
      SSet.const ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) E_A) :=
    (Category.assoc _ q_E _).symm.trans ((congrArg (· ≫ _) hq_E_pt).trans (SSet.const_comp _ _))
  have hq_E_diag_val (v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I_U).op) _⦋0⦌) :
      simplicialLeftConeDiagram.app (∂Δ[j + 1] : SSet.{u + 1}) ≫
        (q_E ≫ evalAtVertex v spaces.{u}) =
      SSet.const ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) E) :=
    (Category.assoc _ q_E _).symm.trans ((congrArg (· ≫ _) hq_E).trans (SSet.const_comp _ _))
  -- Evaluate `q_E` at `v_U` (limit cone in `spaces`), lift `ζ_E` to `c_ζ ∈ π₀(E_A(v_U))`.
  have hq_E_val : ∀ v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I_U).op) _⦋0⦌,
      IsLimitDiagram (q_E ≫ evalAtVertex v spaces.{u}) := by
    have hEx : ∀ v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I_U).op) _⦋0⦌,
        ∃ c' : simplicialLeftCone (∂Δ[j + 1] : SSet.{u + 1}) ⟶ spaces.{u},
          simplicialLeftConeDiagram.app _ ≫ c' =
            (simplicialLeftConeDiagram.app _ ≫ q_E) ≫ evalAtVertex v spaces.{u} ∧
          IsLimitDiagram c' := by
      intro v
      have : ((𝟭 SSet.{u + 1}).obj (∂Δ[j + 1] : SSet.{u + 1})).Finite :=
        inferInstanceAs ((∂Δ[j + 1] : SSet.{u + 1}).Finite)
      obtain ⟨c₀', hc₀'⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
        admitsFiniteColimits_op_spaces (∂Δ[j + 1] : SSet.{u + 1})
        ((simplicialLeftConeDiagram.app _ ≫ q_E) ≫ evalAtVertex v spaces.{u})
      exact ⟨(simplicialOvercategoryVertexEquiv _ c₀').val,
        (simplicialOvercategoryVertexEquiv _ c₀').property,
        (isInfinityLimit_iff_isLimitDiagram _ c₀').1 hc₀'⟩
    exact (isLimitDiagram_functor_iff q_E hEx).1 hlimE
  let β_U : Edge (spaces.ofKan ⟨G.obj (op c_U), hG (op c_U)⟩)
      ((evalAtVertex v_U spaces.{u}).app (op ⦋0⦌) E) :=
    (β.map (evalAtVertex v_U spaces.{u})).ofEq (eval_strictKanPresheaf_vertex G hG c_U) rfl
  let ζ_E : (∂Δ[j + 1] : SSet.{u}) ⟶
      (spaces.vertexEquiv ((evalAtVertex v_U spaces.{u}).app (op ⦋0⦌) E)).obj :=
    ζ ≫ eqToHom (congrArg ObjectProperty.FullSubcategory.obj
      (spaces.vertexEquiv_ofKan ⟨G.obj (op c_U), hG (op c_U)⟩)).symm ≫ (spacesHom β_U).hom
  have hBijU := conePointClass_bijective (boundaryULiftIso.{u} (j + 1))
    (q_E ≫ evalAtVertex v_U spaces.{u})
    (hq_E_pt_val v_U)
    (hq_E_diag_val v_U)
    (hq_E_val v_U)
  obtain ⟨c_ζ, hc_ζ⟩ := hBijU.2 (simplicialMapClass ζ_E)
  -- Map `c_ζ ∈ π₀(E_A(v_U))` along `P_slice.edge v_A'` to `a_U ∈ π₀(A'(v_U))`, then to `nisnevichπ₀ X A`.
  have hProjComp : Φ_B ≫ simplicialOvercategoryProjection
      (SSet.const B' : (Δ[0] : SSet.{u + 1}) ⟶ _) =
      simplicialOvercategoryProjection (SSet.const B : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
        nisnevichIncl X ≫ presheafRestrict U₀ := by
    dsimp only [Φ_B, Φ₁, Φ₂]
    rw [Category.assoc, pointSliceMap_projection, ← Category.assoc, pointSliceMap_projection,
      Category.assoc]
  have hProj_vA' : (simplicialOvercategoryProjection
      (SSet.const B' : (Δ[0] : SSet.{u + 1}) ⟶ _)).app (op ⦋0⦌) v_A' =
      (presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) A) :=
    congrArg (fun F ↦ F.app (op ⦋0⦌) v_A) hProjComp
  let A' := (presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) A)
  let edge_A : Edge E_A A' := (P_slice.edge v_A').ofEq hE_A.symm hProj_vA'
  let a_U : ((presheafπ₀ I_U).obj (HomotopyCategory.mk A')).obj (op c_U) :=
    (presheafπ₀EvalEquiv A' c_U).symm
      (mapπ₀ (spacesHom (edge_A.map (evalAtVertex v_U spaces.{u}))).hom c_ζ)
  let a_UX : (nisnevichπ₀ X A).obj (op U_X) := (restrictπ₀Iso U₀ A).hom.app (op U) a_U
  -- Use `HasTrivialHomotopyGroup.injective_constantSpheres_comp` + `exists_etale_lift_of_injective_comp`.
  let g_const : Edge ((simplicialOvercategoryProjection
      (SSet.const B : (Δ[0] : SSet.{u + 1}) ⟶ _)).app (op ⦋0⦌)
      (overcategoryVertex p)) A :=
    hκ.apexEdge.map (simplicialOvercategoryProjection (SSet.const B : (Δ[0] : SSet.{u + 1}) ⟶ _))
  let x' : U_X.scheme := x
  have hInj_const : Function.Injective fun φ : HomotopyCategory.mk A ⟶
      HomotopyCategory.mk (nisnevichSkyscraperObject X (U_X.scheme.residueField x')
        (U_X.scheme.fromSpecResidueField x' ≫ U_X.hom)) ↦ homMk g_const ≫ φ :=
    hv.injective_constantSpheres_comp hCartShv hFinShv hq hlim hκ
      (isTruncatedObject_nisnevichSkyscraperObject X _ _)
  obtain ⟨W, qW, t, ht, z_W, hz_W⟩ :=
    exists_etale_lift_of_injective_comp X g_const x' hInj_const a_UX
  obtain ⟨V, f, eVW, ⟨hf_eq⟩⟩ := liftEtaleQcToRestrictBase U₀ U qW
  let c_V : I_U := eU.obj V
  let v_V := printedYonedaEvaluationVertex (nerveVertex c_V)
  obtain ⟨Y_V⟩ := nonempty_corepresentableBy_printedYonedaVertex (nerveVertex c_V)
  -- Pull `z_W` to `F'` at `V` and restrict `c_ζ` to `E_A` at `V`; then apply `P_slice.exists_hom`!
  let σ_B : Edge (Φ_B.app (op ⦋0⦌) (overcategoryVertex p)) v_A' := hκ.apexEdge.map Φ_B
  let F_src := (simplicialOvercategoryProjection
    (SSet.const B : (Δ[0] : SSet.{u + 1}) ⟶ _)).app (op ⦋0⦌) (overcategoryVertex p)
  let F_src' := (presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) F_src)
  have hProj_src : (simplicialOvercategoryProjection
      (SSet.const B' : (Δ[0] : SSet.{u + 1}) ⟶ _)).app (op ⦋0⦌)
      (Φ_B.app (op ⦋0⦌) (overcategoryVertex p)) = F_src' :=
    congrArg (fun F ↦ F.app (op ⦋0⦌) (overcategoryVertex p)) hProjComp
  let z_V : ((presheafπ₀ I_U).obj (HomotopyCategory.mk F_src')).obj (op c_V) :=
    (restrictπ₀Iso U₀ F_src).inv.app (op V) ((nisnevichπ₀ X F_src).map eVW.hom.op z_W)
  let φ_V : HomotopyCategory.mk (printedYonedaVertex (nerveVertex c_V)) ⟶
      HomotopyCategory.mk ((simplicialOvercategoryProjection
        (SSet.const B' : (Δ[0] : SSet.{u + 1}) ⟶ _)).app (op ⦋0⦌)
        (Φ_B.app (op ⦋0⦌) (overcategoryVertex p))) :=
    (yonedaToPresheafπ₀ c_V Y_V F_src').symm z_V ≫
      eqToHom (congrArg HomotopyCategory.mk hProj_src.symm)
  let c_ζV : π₀ (spaces.vertexEquiv ((evalAtVertex v_V spaces.{u}).app (op ⦋0⦌) E_A)).obj :=
    mapπ₀ (spacesHom (((printedEvalOpEdge (eU.map f)).map (diagramOf E_A)).ofEq
      (eval_vertex E_A v_U).symm (eval_vertex E_A v_V).symm)).hom c_ζ
  let ψ_V : HomotopyCategory.mk (printedYonedaVertex (nerveVertex c_V)) ⟶
      HomotopyCategory.mk (π_t.app (op ⦋0⦌) (P_slice.functor.app (op ⦋0⦌) v_A')) :=
    (Y_V.homEquiv.trans (evalSpacesπ₀ObjEq v_V E_A)).symm c_ζV ≫
      eqToHom (congrArg HomotopyCategory.mk hE_A)
  have hMatch : φ_V ≫ homMk (σ_B.map (simplicialOvercategoryProjection
      (SSet.const B' : (Δ[0] : SSet.{u + 1}) ⟶ _))) =
      ψ_V ≫ homMk (P_slice.edge v_A') := by
    have hEdge_σ : (σ_B.map (simplicialOvercategoryProjection
        (SSet.const B' : (Δ[0] : SSet.{u + 1}) ⟶ _))).edge =
        ((g_const.map (nisnevichIncl X)).map (presheafRestrict U₀)).edge :=
      congrArg (fun F ↦ F.app (op ⦋1⦌) hκ.apexEdge.edge) hProjComp
    have hEq1 : φ_V ≫ homMk (σ_B.map (simplicialOvercategoryProjection
        (SSet.const B' : (Δ[0] : SSet.{u + 1}) ⟶ _))) =
        ((yonedaToPresheafπ₀ c_V Y_V F_src').symm z_V ≫
          homMk ((g_const.map (nisnevichIncl X)).map (presheafRestrict U₀))) ≫
          eqToHom (congrArg HomotopyCategory.mk hProj_vA'.symm) := by
      dsimp only [φ_V]
      rw [Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (eqToHom_comp_homMk_eq hProj_src hProj_vA' _ _ hEdge_σ)
    have hEq2 : ψ_V ≫ homMk (P_slice.edge v_A') =
        ((Y_V.homEquiv.trans (evalSpacesπ₀ObjEq v_V E_A)).symm c_ζV ≫ homMk edge_A) ≫
          eqToHom (congrArg HomotopyCategory.mk hProj_vA'.symm) := by
      dsimp only [ψ_V, edge_A]
      rw [Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (eqToHom_comp_homMk_ofEq hE_A hProj_vA' (P_slice.edge v_A'))
    rw [hEq1, hEq2]
    congr 1
    apply (yonedaToPresheafπ₀ c_V Y_V A').injective
    rw [yonedaToPresheafπ₀_symm_comp c_V Y_V
      ((g_const.map (nisnevichIncl X)).map (presheafRestrict U₀)) z_V, Equiv.apply_symm_apply]
    have hApp : ((presheafπ₀ I_U).map
        (homMk ((g_const.map (nisnevichIncl X)).map (presheafRestrict U₀)))).app (op c_V) z_V =
        ((presheafπ₀ I_U).obj (HomotopyCategory.mk A')).map (eU.map f).op a_U := by
      apply ((restrictπ₀Iso U₀ A).app (op V)).toEquiv.injective
      change (restrictπ₀Iso U₀ A).hom.app (op V) _ = (restrictπ₀Iso U₀ A).hom.app (op V) _
      have hNatG := (restrictπ₀Iso_naturality_apply_nis U₀ g_const V z_V).symm
      have hInv : (restrictπ₀Iso U₀ F_src).hom.app (op V) z_V =
          (nisnevichπ₀ X F_src).map eVW.hom.op z_W :=
        natIso_hom_inv_apply (restrictπ₀Iso U₀ F_src) (op V)
          ((nisnevichπ₀ X F_src).map eVW.hom.op z_W)
      have hNatVW : (nisnevichπ₀Map X g_const).app (op ((EtaleQc.restrictBase U₀).obj V))
          ((nisnevichπ₀ X F_src).map eVW.hom.op z_W) =
          (nisnevichπ₀ X A).map eVW.hom.op ((nisnevichπ₀Map X g_const).app (op W) z_W) :=
        natTrans_naturality_apply (nisnevichπ₀Map X g_const) eVW.hom.op z_W
      have hComp : (nisnevichπ₀ X A).map eVW.hom.op ((nisnevichπ₀ X A).map qW.op a_UX) =
          (nisnevichπ₀ X A).map ((EtaleQc.restrictBase U₀).map f).op a_UX := by
        rw [← types_comp_apply, ← Functor.map_comp, ← op_comp, hf_eq]
      exact hNatG.trans <|
        (congrArg ((nisnevichπ₀Map X g_const).app (op ((EtaleQc.restrictBase U₀).obj V))) hInv).trans <|
        hNatVW.trans <|
        (congrArg ((nisnevichπ₀ X A).map eVW.hom.op) hz_W).trans <|
        hComp.trans (natTrans_naturality_apply (restrictπ₀Iso U₀ A).hom f.op a_U).symm
    rw [hApp]
    apply (presheafπ₀EvalEquiv A' c_V).injective
    have hSym : evalSpacesπ₀ObjEq v_V E_A
        (Y_V.homEquiv ((Y_V.homEquiv.trans (evalSpacesπ₀ObjEq v_V E_A)).symm c_ζV)) = c_ζV :=
      (Y_V.homEquiv.trans (evalSpacesπ₀ObjEq v_V E_A)).apply_symm_apply c_ζV
    rw [presheafπ₀EvalEquiv_yonedaToPresheafπ₀ c_V Y_V A',
      yoneda_corepresentable_comp_edge c_V Y_V _ edge_A, hSym,
      presheafπ₀EvalEquiv_map_mor A' (eU.map f) a_U]
    dsimp only [a_U, c_ζV]
    rw [Equiv.apply_symm_apply]
    exact eval_edge_naturality_mapπ₀ edge_A (printedEvalOpEdge (eU.map f)) c_ζ
  -- Pull back via `P_slice.exists_hom` to get `χ : j(c_V) ⟶ E` with `χ ≫ κ_E.apexEdge = ψ_V`!
  obtain ⟨χ, -, hχ_eq⟩ := P_slice.exists_hom σ_B φ_V ψ_V hMatch
  have hχ_E : (χ ≫ eqToHom (congrArg HomotopyCategory.mk hΦ_all_vp)) ≫
      homMk hκ_E.apexEdge = (Y_V.homEquiv.trans (evalSpacesπ₀ObjEq v_V E_A)).symm c_ζV := by
    have hApexEq : hκ_E.apexEdge.edge = ((σ_B.map P_slice.functor).map π_t).edge := by
      have key {x₁ x₂ : (printedPresheaves (nerve I_U)) _⦋0⦌} (hx : x₁ = x₂)
          (h : IsConstantConeMorphism x₁ q_E κ_E) :
          (hx ▸ h : IsConstantConeMorphism x₂ q_E κ_E).apexEdge.edge = h.apexEdge.edge := by
        subst hx; rfl
      exact (key hΦ_all_vp (hκ.comp Φ_all)).trans (hκ.apexEdge_comp_edge Φ_all)
    have h1 : homMk ((σ_B.map P_slice.functor).map π_t) =
        eqToHom (congrArg HomotopyCategory.mk hΦ_all_vp) ≫ homMk hκ_E.apexEdge ≫
          eqToHom (congrArg HomotopyCategory.mk hE_A) := by
      have key {x₁ x₂ y₁ y₂ : (printedPresheaves (nerve I_U)) _⦋0⦌}
          (hx : x₁ = x₂) (hy : y₁ = y₂) (e₁ : Edge x₁ y₂) (e₂ : Edge x₂ y₁) (he : e₂.edge = e₁.edge) :
          homMk e₁ = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e₂ ≫
            eqToHom (congrArg HomotopyCategory.mk hy) := by
        subst hx hy; simp [Edge.ext he]
      exact key hΦ_all_vp hE_A ((σ_B.map P_slice.functor).map π_t) hκ_E.apexEdge hApexEq
    rw [h1] at hχ_eq
    have h2 := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hE_A.symm)) hχ_eq
    simpa only [ψ_V, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h2
  -- Extract the vertex `p_V ∈ E(v_V)` whose image under `hκ_E.apexEdge` is `c_ζV`!
  obtain ⟨p_V, hp_V⟩ := π₀.mk_surjective
    (evalSpacesπ₀ObjEq v_V E (Y_V.homEquiv (χ ≫ eqToHom (congrArg HomotopyCategory.mk hΦ_all_vp))))
  have hp_img : mapπ₀ (spacesHom (hκ_E.apexEdge.map (evalAtVertex v_V spaces.{u}))).hom
      (π₀.mk p_V) = c_ζV := by
    rw [hp_V, ← yoneda_corepresentable_comp_edge c_V Y_V, hχ_E]
    exact (Y_V.homEquiv.trans (evalSpacesπ₀ObjEq v_V E_A)).apply_symm_apply c_ζV
  -- Apply `nullhomotopic_of_cone_apex_lift`!
  have hNullE : (simplicialMapClasses (∂Δ[j + 1] : SSet.{u})).map
      (spacesHom (((printedEvalOpEdge (eU.map f)).map (diagramOf E)).ofEq
        (eval_vertex E v_U).symm (eval_vertex E v_V).symm)).hom
      (simplicialMapClass ζ_E) = simplicialMapClass (SSet.const p_V) :=
    nullhomotopic_of_cone_apex_lift hκ_E hq_E hq_E_pt (eU.map f) ζ_E c_ζ hc_ζ p_V hp_img
  let t' : Spec (U.scheme.residueField x) ⟶ V.scheme := t ≫ eVW.inv.hom.left
  have ht' : t' ≫ f.hom.left = U.scheme.fromSpecResidueField x := by
    have hLeft : eVW.inv.hom.left ≫ f.hom.left = qW.hom.left := by
      have h1 : eVW.inv ≫ (EtaleQc.restrictBase U₀).map f = qW := by
        rw [← hf_eq, Iso.inv_hom_id_assoc]
      exact congrArg (fun m : W ⟶ U_X ↦ m.hom.left) h1
    exact (Category.assoc t eVW.inv.hom.left f.hom.left).trans ((congrArg (t ≫ ·) hLeft).trans ht)
  exact ⟨V, f, t', ht', exists_boundary_extension_of_strictKan_nullhomotopic hG α β hβα
    (eU.map f) ζ ⟨p_V, hNullE⟩⟩

/-- Pullback of a `d`-connective morphism `p : Edge F B` in `nisnevichSheaves X` along any
basepoint edge `u₀ : Edge (baseTerminalPresheaf U₀.scheme) (presheafRestrict U₀ B)` rectifies to
a `d`-locally Nisnevich-connective strict Kan sheaf on `EtaleQc U₀.scheme`. -/
private theorem isLocallyNisnevichConnective_slicePullback_fiber (U₀ : EtaleQc X) (d : ℕ)
    {F B : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌} (p : Edge F B)
    (hp : IsNConnective ((d : WithTop ℕ) : WithBot (WithTop ℕ)) p)
    (u₀ : Edge (baseTerminalPresheaf U₀.scheme)
      ((presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) B)))
    (P_slice : SlicePullback (SSet.const (baseTerminalPresheaf U₀.scheme))
      (SSet.const ((presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) B)))
      (SSet.yonedaEquiv.symm u₀.edge))
    (G : (SmallEtaleQc U₀.scheme)ᵒᵖ ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex)
    (hHomE : AreHomotopic
      ((functionSpaceVertexEquiv _ spaces.{u}).symm
        ((simplicialOvercategoryProjection
          (SSet.const (baseTerminalPresheaf U₀.scheme))).app (op ⦋0⦌)
          (P_slice.functor.app (op ⦋0⦌)
            (overcategoryVertex ((p.map (nisnevichIncl X)).map (presheafRestrict U₀))))))
      ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso (SmallEtaleQc U₀.scheme)).inv ≫
        strictKanDiagramNerve G hG))
    [CompactSpace X] :
    IsLocallyNisnevichConnective ((equivSmallEtaleQc U₀.scheme).functor.op ⋙ G) d := by
  intro U x r hr ζ
  cases r with
  | zero =>
    exact isLocallyNisnevichConnective_slicePullback_fiber_zero U₀ d p hp u₀ P_slice G hG hHomE
      U x ζ
  | succ j =>
    exact isLocallyNisnevichConnective_slicePullback_fiber_succ U₀ d p hp u₀ P_slice G hG hHomE
      U x j hr ζ

end LocalConnectivity

/-! ### Section 4: Finite homotopy dimension and hypercompleteness of `nisnevichSheaves X` -/

section MainTheorems

set_option maxHeartbeats 400000 in
/-- **Key section-existence theorem for sheafified representables.**
Let `X` be a Noetherian scheme of Krull dimension `≤ d`, let `L : P(SmallEtaleQc X) ⟶ Shv_Nis(X)`
be Nisnevich sheafification, and let `B = L(j(c))` be the sheafification of a representable
presheaf. Then every `d`-connective morphism `p : F ⟶ B` in `nisnevichSheaves X` admits a section
in the homotopy category. -/
theorem exists_section_of_isNConnective_to_sheafifiedRepresentable
    (X : Scheme.{u}) [IsNoetherian X] {d : ℕ} (hX : topologicalKrullDim X ≤ d)
    (L : printedPresheaves (nerve (SmallEtaleQc X)) ⟶ (nisnevichSheaves X : SSet.{u + 1}))
    (hL : IsQuasicategoryLeftAdjoint L (nisnevichSheaves X).ι)
    (c : (nerve (SmallEtaleQc X)) _⦋0⦌)
    {F : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌}
    (p : Edge F (L.app (op ⦋0⦌) (printedYonedaVertex c)))
    (hp : IsNConnective ((d : WithTop ℕ) : WithBot (WithTop ℕ)) p) :
    ∃ s : HomotopyCategory.mk (L.app (op ⦋0⦌) (printedYonedaVertex c)) ⟶ HomotopyCategory.mk F,
      s ≫ homMk p = 𝟙 _ := by
  let : (nisnevichSheaves X : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_nisnevichSheaves X).quasicategory
  let I_X := SmallEtaleQc X
  let c₀ : I_X := nerveEquiv c
  have hc_eq : nerveVertex c₀ = c := ComposableArrows.ext₀ rfl
  let U₀ : EtaleQc X := (equivSmallEtaleQc X).inverse.obj c₀
  let I_U := SmallEtaleQc U₀.scheme
  let d_base : I_U := (equivSmallEtaleQc U₀.scheme).functor.obj (EtaleQc.base U₀.scheme)
  let t_U : (printedPresheaves (nerve I_U)) _⦋0⦌ := baseTerminalPresheaf U₀.scheme
  let B := L.app (op ⦋0⦌) (printedYonedaVertex c)
  let F' : (printedPresheaves (nerve I_U)) _⦋0⦌ :=
    (presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) F)
  let B' : (printedPresheaves (nerve I_U)) _⦋0⦌ :=
    (presheafRestrict U₀).app (op ⦋0⦌) ((nisnevichIncl X).app (op ⦋0⦌) B)
  -- Step 1: Construct the basepoint edge `u₀ : t_U ⟶ B'` corresponding to the adjunction unit `η_c`.
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  let η_c : HomotopyCategory.mk (printedYonedaVertex c) ⟶
      HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) B) :=
    adj.unit.app (HomotopyCategory.mk (printedYonedaVertex c))
  obtain ⟨Y_c⟩ := nonempty_corepresentableBy_printedYonedaVertex (nerveVertex c₀)
  obtain ⟨Y_base⟩ := nonempty_corepresentableBy_printedYonedaVertex (nerveVertex d_base)
  let η_comp : ((presheafπ₀ I_X).obj (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) B))).obj
      (op c₀) :=
    yonedaToPresheafπ₀ c₀ Y_c ((nisnevichIncl X).app (op ⦋0⦌) B)
      (eqToHom (congrArg (fun x ↦ HomotopyCategory.mk (printedYonedaVertex x)) hc_eq) ≫ η_c)
  -- Canonical isomorphism `e_base : (nisnevichStrictEquiv X).functor.obj (restrictBase U₀ (base U₀)) ≅ c₀`.
  have hBaseObj : (EtaleQc.restrictBase U₀).obj (EtaleQc.base U₀.scheme) ≅ U₀ :=
    { hom := EtaleQc.homMk (𝟙 U₀.scheme) (Category.id_comp _)
      inv := EtaleQc.homMk (𝟙 U₀.scheme) (Category.id_comp _)
      hom_inv_id := EtaleQc.hom_ext (Category.comp_id _)
      inv_hom_id := EtaleQc.hom_ext (Category.comp_id _) }
  let e_base : (nisnevichStrictEquiv X).functor.obj
      ((EtaleQc.restrictBase U₀).obj (EtaleQc.base U₀.scheme)) ≅ c₀ :=
    ((equivSmallEtaleQcToStrictIso X).app _).symm ≪≫
    (equivSmallEtaleQc X).functor.mapIso hBaseObj ≪≫
    (equivSmallEtaleQc X).counitIso.app c₀
  let b₀_U : ((presheafπ₀ I_U).obj (HomotopyCategory.mk B')).obj (op d_base) :=
    (restrictπ₀Iso U₀ B).inv.app (op (EtaleQc.base U₀.scheme))
      (((presheafπ₀ I_X).obj (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) B))).map
        e_base.hom.op η_comp)
  obtain ⟨u₀_raw, hu₀⟩ := exists_edge_of_homotopyCategory_hom
    ((yonedaToPresheafπ₀ d_base Y_base B').symm b₀_U)
  let u₀ : Edge t_U B' := u₀_raw
  have hu₀' : homMk u₀ = (yonedaToPresheafπ₀ d_base Y_base B').symm b₀_U := hu₀
  -- Step 2: Form the `SlicePullback` fiber `E`, rectify to a `d`-locally Nisnevich-connective
  -- Nisnevich Kan sheaf `G` on `EtaleQc U₀.scheme`, and extract a global section!
  obtain ⟨P_slice⟩ := nonempty_slicePullback (isCartesianFibration_arrowTarget_printedPresheaves I_U) u₀
  let v_p := overcategoryVertex ((p.map (nisnevichIncl X)).map (presheafRestrict U₀))
  let E := (simplicialOvercategoryProjection (SSet.const t_U)).app (op ⦋0⦌)
    (P_slice.functor.app (op ⦋0⦌) v_p)
  obtain ⟨G, hG, hHomE, hKanShv⟩ := isNisnevichKanSheaf_slicePullback_fiber U₀ p u₀ P_slice
  have hLocConn : IsLocallyNisnevichConnective ((equivSmallEtaleQc U₀.scheme).functor.op ⋙ G) d :=
    isLocallyNisnevichConnective_slicePullback_fiber U₀ d p hp u₀ P_slice G hG hHomE
  have hDimU₀ : topologicalKrullDim U₀.scheme ≤ d :=
    (topologicalKrullDim_le_of_etale U₀.hom).trans hX
  obtain ⟨g₀⟩ := nonempty_globalSections_of_locallyNisnevichConnective hDimU₀ hKanShv hLocConn
  -- Step 3: Transport `g₀ ∈ G(d_base)` to `χ : t_U ⟶ E` via `β` and `Y_base`.
  obtain ⟨α, β, -, -⟩ := exists_strictKan_edges_of_areHomotopic hG hHomE
  let v_base := printedYonedaEvaluationVertex (nerveVertex d_base)
  let β_base : Edge (spaces.ofKan ⟨G.obj (op d_base), hG (op d_base)⟩)
      ((evalAtVertex v_base spaces.{u}).app (op ⦋0⦌) E) :=
    (β.map (evalAtVertex v_base spaces.{u})).ofEq (eval_strictKanPresheaf_vertex G hG d_base) rfl
  let g_E : (spaces.vertexEquiv ((evalAtVertex v_base spaces.{u}).app (op ⦋0⦌) E)).obj _⦋0⦌ :=
    ((spacesHom β_base).hom).app (op ⦋0⦌) g₀
  let χ : HomotopyCategory.mk t_U ⟶ HomotopyCategory.mk E := Y_base.homEquiv.symm (π₀.mk g_E)
  -- Step 4: Project `χ` to `F'` along `P_slice.edge v_p`; since `t_U` is final, its composite
  -- with `p'` equals `homMk u₀`!
  obtain ⟨z_F', hz_compat⟩ := slicePullback_section_compat
    (isFinal_baseTerminalPresheaf U₀.scheme) ((p.map (nisnevichIncl X)).map (presheafRestrict U₀))
    u₀ P_slice χ
  -- Step 5: Transport `z_F'` across `restrictπ₀Iso` and `e_base.inv.op` back to `c₀`, then
  -- apply `Y_c.homEquiv.symm` and the sheafification adjunction `adj` to get `s : B ⟶ F`!
  let z₀_U : ((presheafπ₀ I_U).obj (HomotopyCategory.mk F')).obj (op d_base) :=
    yonedaToPresheafπ₀ d_base Y_base F' z_F'
  let c_base : I_X := (nisnevichStrictEquiv X).functor.obj
    ((EtaleQc.restrictBase U₀).obj (EtaleQc.base U₀.scheme))
  let z_UX : ((presheafπ₀ I_X).obj (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) F))).obj
      (op c_base) :=
    (restrictπ₀Iso U₀ F).hom.app (op (EtaleQc.base U₀.scheme)) z₀_U
  let z_c₀ : ((presheafπ₀ I_X).obj (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) F))).obj
      (op c₀) :=
    ((presheafπ₀ I_X).obj (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) F))).map
      e_base.inv.op z_UX
  have hz_c₀_eq : ((presheafπ₀ I_X).map (homMk (p.map (nisnevichIncl X)))).app (op c₀) z_c₀ =
      η_comp := by
    have hNat1 := natTrans_naturality_apply
      ((presheafπ₀ I_X).map (homMk (p.map (nisnevichIncl X)))) e_base.inv.op z_UX
    have hNat2 := restrictπ₀Iso_naturality_apply U₀ p (EtaleQc.base U₀.scheme) z₀_U
    have hAct : ((presheafπ₀ I_U).map
        (homMk ((p.map (nisnevichIncl X)).map (presheafRestrict U₀)))).app (op d_base) z₀_U =
        b₀_U := by
      dsimp only [z₀_U]
      rw [presheafπ₀_map_yonedaToPresheafπ₀ d_base Y_base _ z_F', hz_compat, hu₀',
        Equiv.apply_symm_apply]
    have hInvB : (restrictπ₀Iso U₀ B).hom.app (op (EtaleQc.base U₀.scheme)) b₀_U =
        ((presheafπ₀ I_X).obj (HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) B))).map
          e_base.hom.op η_comp :=
      natIso_hom_inv_apply (restrictπ₀Iso U₀ B) (op (EtaleQc.base U₀.scheme)) _
    exact hNat1.trans <|
      (presheafπ₀_map_congrArg e_base.inv hNat2).trans <|
      (presheafπ₀_map_congrArg e_base.inv
        (restrictπ₀Iso_hom_congrArg U₀ B (EtaleQc.base U₀.scheme) hAct)).trans <|
      (presheafπ₀_map_congrArg e_base.inv hInvB).trans
        (functor_map_inv_hom_apply _ e_base η_comp)
  let g_lift : HomotopyCategory.mk (printedYonedaVertex c) ⟶
      HomotopyCategory.mk ((nisnevichIncl X).app (op ⦋0⦌) F) :=
    eqToHom (congrArg (fun x ↦ HomotopyCategory.mk (printedYonedaVertex x)) hc_eq.symm) ≫
      (yonedaToPresheafπ₀ c₀ Y_c ((nisnevichIncl X).app (op ⦋0⦌) F)).symm z_c₀
  have hg_lift : g_lift ≫ homMk (p.map (nisnevichIncl X)) = η_c := by
    dsimp only [g_lift]
    rw [Category.assoc, yonedaToPresheafπ₀_symm_comp c₀ Y_c (p.map (nisnevichIncl X)) z_c₀,
      hz_c₀_eq]
    dsimp only [η_comp]
    rw [Equiv.symm_apply_apply, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact exists_section_of_unit_lift adj (printedYonedaVertex c) p g_lift hg_lift

/-- **HTT Remark 7.2.4.22 (Nisnevich local homotopy dimension).**
Let `X` be a Noetherian scheme of Krull dimension `≤ d`. Then the small Nisnevich ∞-topos
`nisnevichSheaves X` is locally of homotopy dimension at most `d`, generated under small colimits
by the sheafified representables `L(j(c))`. -/
theorem isLocallyOfHomotopyDimensionLE_nisnevichSheaves
    (X : Scheme.{u}) [IsNoetherian X] {d : ℕ} (hX : topologicalKrullDim X ≤ d) :
    IsLocallyOfHomotopyDimensionLE.{u} (nisnevichSheaves X : SSet.{u + 1}) d := by
  let : (nisnevichSheaves X : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_nisnevichSheaves X).quasicategory
  obtain ⟨L, hL, -⟩ := (isSheafTopos_nisnevichInfinityTopology X).isGeometricMorphism_ι
  have hColim : ∀ p : (simplexCategoryNerve.{u + 1}).op ⟶ (nisnevichSheaves X : SSet.{u + 1}),
      ∃ c, IsInfinityColimit p c := fun p ↦ by
    have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op :=
      ProductPreservingLocalization.small_simplexCategoryNerve_op.{u}
    obtain ⟨q, hqBase, hqColim⟩ :=
      IsInfinityTopos.admitsSmallColimits (isInfinityTopos_nisnevichSheaves X) p
    let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, hqBase⟩
    exact ⟨c, (isInfinityColimit_iff_isColimitDiagram p c).2
      (by simpa only [c, Equiv.apply_symm_apply] using hqColim)⟩
  refine ⟨(nerve (SmallEtaleQc X)) _⦋0⦌,
    fun c ↦ L.app (op ⦋0⦌) (printedYonedaVertex c),
    generatesUnderSmallColimits_of_localization_printedPresheaves hL
      (isFullyFaithful_fullSubcategory_ι _),
    fun c ↦ hasHomotopyDimensionLE_slice_of_forall_section hColim _ d fun y p hp ↦
      exists_section_of_isNConnective_to_sheafifiedRepresentable X hX L hL c p hp⟩

/-- **HTT Remark 7.2.4.22 (Nisnevich global homotopy dimension).**
Let `X` be a Noetherian scheme of Krull dimension `≤ d`. Then the small Nisnevich ∞-topos
`nisnevichSheaves X` has homotopy dimension at most `d` at every final object `t`. -/
theorem hasHomotopyDimensionLE_nisnevichSheaves
    (X : Scheme.{u}) [IsNoetherian X] {d : ℕ} (hX : topologicalKrullDim X ≤ d)
    {t : (nisnevichSheaves X : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal (nisnevichSheaves X : SSet.{u + 1}) t) :
    HasHomotopyDimensionLE (nisnevichSheaves X : SSet.{u + 1}) t d := by
  let : (nisnevichSheaves X : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_nisnevichSheaves X).quasicategory
  obtain ⟨L, hL, hLex⟩ := (isSheafTopos_nisnevichInfinityTopology X).isGeometricMorphism_ι
  let c_top : (nerve (SmallEtaleQc X)) _⦋0⦌ :=
    nerveVertex ((equivSmallEtaleQc X).functor.obj (EtaleQc.base X))
  have ht₀ : IsFinal (nisnevichSheaves X : SSet.{u + 1})
      (L.app (op ⦋0⦌) (printedYonedaVertex c_top)) :=
    hLex.isFinal_image (isFinal_baseTerminalPresheaf X)
  refine (hasHomotopyDimensionLE_iff_of_isFinal ht₀ ht d).1 fun F p hp ↦ ?_
  obtain ⟨s, -⟩ := exists_section_of_isNConnective_to_sheafifiedRepresentable X hX L hL c_top p hp
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom s
  exact ⟨e⟩

/-- **HTT Remark 7.2.4.22 (hypercompleteness of the Nisnevich ∞-topos).**
Let `X` be a Noetherian scheme of finite Krull dimension `≤ d`. Then the small Nisnevich ∞-topos
`nisnevichSheaves X` is hypercomplete (by HTT Corollary 7.2.1.12). -/
theorem hypercompletion_nisnevichSheaves_eq_top
    (X : Scheme.{u}) [IsNoetherian X] {d : ℕ} (hX : topologicalKrullDim X ≤ d) :
    hypercompletion (nisnevichSheaves X : SSet.{u + 1}) = ⊤ :=
  (isLocallyOfHomotopyDimensionLE_nisnevichSheaves X hX).hypercompletion_eq_top
    (isInfinityTopos_nisnevichSheaves X)

end MainTheorems

end

end HigherToposTheory.NisnevichToposHypercomplete
