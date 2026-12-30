module

public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter6.ZeroTopoiLocales
public import HigherToposTheory.Chapter7.CellLikeShapeEquivalence
public import HigherToposTheory.Chapter7.ClosedComplementSubtopos
public import HigherToposTheory.Chapter7.InverseImageSheaves
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms

import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjointFunctorCategories
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter5.SmallLeftKanAdjoint
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.NTopoi
import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.ZeroTopoiGeometricMorphisms
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
import HigherToposTheory.Chapter7.ClosedSubtoposPullbackSheaves
import HigherToposTheory.Chapter7.ClosedSubtoposSubterminals
import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter7.RTopMappingSpaces
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import HigherToposTheory.Chapter7.ToposShape.PointInitiality
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.MappingSpaceDuality
import LeanFormalizations.Quasicategories.MappingSpacesKan
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter6.SubterminalPresheaves

/-!
# Pullback square of sheaf ∞-topoi for locally compact products (HTT Proposition 7.3.1.11)

Formalization of
[HTT Proposition 7.3.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=771)
(April 9, 2017 IAS edition, printed pp. 753–754, PDF pp. 771–772):
for topological spaces `X` and `Y` with `X` locally compact (`IsLocallyCompactHTT X`), the diagram
```
  Shv(X × Y)  ──(π_X)_*──▶  Shv(X)
       │                       │
   (π_Y)_*                 (Γ_X)_*
       ▼                       ▼
     Shv(Y)   ──(Γ_Y)_*──▶  Shv(*)
```
is a pullback square in the ∞-category `RTop` (`ProperGeometricMorphisms.rTop`) of ∞-topoi.

Builds on the locale/frame coproduct core mounted in
`HigherToposTheory/Chapter7/LocallyCompactLocales.lean` (`opensProdFrameDesc`,
`isPullback_opensProd_locale`). The meet-colimit cofinality proof for covering sieves in Section 4
is inspired by Yonoha's mathematical notes on Hub `#3372`
(`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3372#issuecomment-7941869111`
and
`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3372#issuecomment-8026403030`),
combined with a direct `MonotoneCollage` + `SieveSupport` left exact Kan extension avoiding any
dependency on HTT Proposition 6.1.5.2.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Order
  SSet TopologicalSpace
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.ClosedSubtoposPullback
open HigherToposTheory.CellLikeShapeEquivalence
open HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial leftMappingSpace HasSimplicialHomotopyInverse
    exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.LocallyCompactProductToposPullback

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Frame structure on `SubterminalClass` and induced frame homomorphisms -/

section SubterminalFrame

variable {Z : SSet.{u + 1}}

private theorem subterminalClass_le_iff_hom [Z.Quasicategory]
    (u v : SubterminalObject Z) :
    subterminalClassMk u ≤ subterminalClassMk v ↔
      Nonempty (HomotopyCategory.mk u.val ⟶ HomotopyCategory.mk v.val) :=
  (subterminalClassMk_le_iff u v).trans (nonempty_homotopyHom_iff_nonempty_edge u.val v.val).symm

/-- Build an `Order.Frame` on a `PartialOrder` satisfying `IsLocale` whose underlying
`PartialOrder` is definitionally equal to the given one. -/
@[instance_reducible]
private def frameOfIsLocale {P : Type*} [PartialOrder P] (h : IsLocale P) : Order.Frame P :=
  let sSupFn : Set P → P := fun s ↦ (h.1 s).choose
  let hsSup : ∀ s : Set P, IsLUB s (sSupFn s) := fun s ↦ (h.1 s).choose_spec
  let sInfFn : Set P → P := fun s ↦ sSupFn (lowerBounds s)
  let hsInf : ∀ s : Set P, IsGLB s (sInfFn s) := fun s ↦
    ⟨fun _ hx ↦ (hsSup (lowerBounds s)).2 fun _ hy ↦ hy hx,
     fun _ hx ↦ (hsSup (lowerBounds s)).1 hx⟩
  let L : CompleteLattice P :=
    { __ := ‹PartialOrder P›
      sup := fun a b ↦ sSupFn {a, b}
      le_sup_left := fun a b ↦ (hsSup {a, b}).1 (Set.mem_insert a {b})
      le_sup_right := fun a b ↦ (hsSup {a, b}).1 (Set.mem_insert_of_mem a rfl)
      sup_le := fun a b _ ha hb ↦ (hsSup {a, b}).2 (by rintro x (rfl | rfl) <;> assumption)
      inf := fun a b ↦ sInfFn {a, b}
      inf_le_left := fun a b ↦ (hsInf {a, b}).1 (Set.mem_insert a {b})
      inf_le_right := fun a b ↦ (hsInf {a, b}).1 (Set.mem_insert_of_mem a rfl)
      le_inf := fun _ b c ha hb ↦ (hsInf {b, c}).2 (by rintro x (rfl | rfl) <;> assumption)
      top := sSupFn Set.univ
      le_top := fun _ ↦ (hsSup Set.univ).1 trivial
      bot := sSupFn ∅
      bot_le := fun _ ↦ (hsSup ∅).2 fun _ h' ↦ h'.elim
      sSup := sSupFn
      isLUB_sSup := hsSup
      sInf := sInfFn
      isGLB_sInf := hsInf }
  let hDist : ∀ (s : Set P) (v : P), @sSup P L.toSupSet ((L.inf · v) '' s) =
      L.inf (@sSup P L.toSupSet s) v :=
    (@isLocale_iff_sSup_inf_eq P L).1 h
  { __ := L
    himp := fun a b ↦ @sSup P L.toSupSet (Set.ofPred fun c : P ↦ L.inf c a ≤ b)
    le_himp_iff := fun a b c ↦ by
      constructor
      · intro ha
        have hInfLe : L.inf a b ≤
            L.inf (@sSup P L.toSupSet (Set.ofPred fun d : P ↦ L.inf d b ≤ c)) b :=
          @inf_le_inf_right P L.toSemilatticeInf _ _ b ha
        have hEval : L.inf
            (@sSup P L.toSupSet (Set.ofPred fun d : P ↦ L.inf d b ≤ c)) b ≤ c := by
          rw [← hDist _ b]
          exact @sSup_le P L.toCompleteSemilatticeSup _ _ (by rintro _ ⟨d, hd, rfl⟩; exact hd)
        exact hInfLe.trans hEval
      · intro hab
        exact @le_sSup P L.toCompleteSemilatticeSup _ _ hab
    compl := fun a ↦ @sSup P L.toSupSet
      (Set.ofPred fun c : P ↦ L.inf c a ≤ @Bot.bot P L.toBot)
    himp_bot := fun _ ↦ rfl }

/-- For every ∞-topos `Z`, the poset `SubterminalClass Z` of subobjects of `1_Z` is a locale
(HTT 6.4.5.4 + 6.4.2.6). -/
theorem isLocale_subterminalClass (hZ : IsInfinityTopos.{u, u + 1} Z) :
    letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
    IsLocale (SubterminalClass Z) := by
  let : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
  have h0 : IsNTopos.{u, u + 1} 0 (truncatedObjects (-1) Z : SSet.{u + 1}) :=
    hZ.isNTopos_truncatedObjects 0
  obtain ⟨A, hA, e, he⟩ := h0.exists_frame_equivalence
  let : (truncatedObjects (-1) Z : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hff : SimplicialMap.IsFullyFaithful e :=
    ((SimplicialMap.isGeometricEquivalence_iff e).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)).1
  have hess : (mapHomotopyCategory e).EssSurj :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences e).2
      he).isEquivalence_mapHomotopyCategory.essSurj
  let toA : SubterminalClass Z → ULift.{u + 1} A :=
    Quotient.lift (fun u : SubterminalObject Z ↦
      posetNerveEval e ⟨u.val, (mem_fullSubcategory_obj_zero _ _).2 u.property⟩)
      (fun u v huv ↦ by
        obtain ⟨iso⟩ := huv
        let u' : (truncatedObjects (-1) Z : SSet.{u + 1}) _⦋0⦌ :=
          ⟨u.val, (mem_fullSubcategory_obj_zero _ _).2 u.property⟩
        let v' : (truncatedObjects (-1) Z : SSet.{u + 1}) _⦋0⦌ :=
          ⟨v.val, (mem_fullSubcategory_obj_zero _ _).2 v.property⟩
        obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty (-1) Z)).ordinary
        obtain ⟨f'⟩ := (nonempty_homotopyHom_iff_nonempty_edge u' v').1
          ⟨ff.preimage (X := HomotopyCategory.mk u') (Y := HomotopyCategory.mk v') iso.hom⟩
        obtain ⟨g'⟩ := (nonempty_homotopyHom_iff_nonempty_edge v' u').1
          ⟨ff.preimage (X := HomotopyCategory.mk v') (Y := HomotopyCategory.mk u') iso.inv⟩
        exact le_antisymm
          (leOfHom (CategoryTheory.nerve.homEquiv (f'.map e)))
          (leOfHom (CategoryTheory.nerve.homEquiv (g'.map e))))
  have hle : ∀ x y : SubterminalClass Z, x ≤ y ↔ toA x ≤ toA y := by
    intro x y
    induction x using Quotient.inductionOn with | h u =>
    induction y using Quotient.inductionOn with | h v =>
    let u' : (truncatedObjects (-1) Z : SSet.{u + 1}) _⦋0⦌ :=
      ⟨u.val, (mem_fullSubcategory_obj_zero _ _).2 u.property⟩
    let v' : (truncatedObjects (-1) Z : SSet.{u + 1}) _⦋0⦌ :=
      ⟨v.val, (mem_fullSubcategory_obj_zero _ _).2 v.property⟩
    obtain ⟨ffι⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty (-1) Z)).ordinary
    obtain ⟨ffe⟩ := hff.ordinary
    change subterminalClassMk u ≤ subterminalClassMk v ↔ _
    rw [subterminalClass_le_iff_hom]
    constructor
    · rintro ⟨f⟩
      obtain ⟨f'⟩ := (nonempty_homotopyHom_iff_nonempty_edge u' v').1
        ⟨ffι.preimage (X := HomotopyCategory.mk u') (Y := HomotopyCategory.mk v') f⟩
      exact leOfHom (CategoryTheory.nerve.homEquiv (f'.map e))
    · intro hleA
      let fN : (nerve (ULift.{u + 1} A)).Edge (e.app (op ⦋0⦌) u') (e.app (op ⦋0⦌) v') :=
        CategoryTheory.nerve.homEquiv.symm (homOfLE hleA)
      let f' : HomotopyCategory.mk u' ⟶ HomotopyCategory.mk v' :=
        ffe.preimage (X := HomotopyCategory.mk u') (Y := HomotopyCategory.mk v') (homMk fN)
      exact ⟨(mapHomotopyCategory (truncatedObjects (-1) Z).ι).map f'⟩
  have hSurj : Function.Surjective toA := by
    intro a
    obtain ⟨x, ⟨i⟩⟩ := hess.mem_essImage (HomotopyCategory.mk (nerveEquiv.symm a))
    induction x using HomotopyCategory.rec with | mk x =>
    have hx : IsTruncatedObject (-1) x.val := (mem_fullSubcategory_obj_zero _ _).1 x.property
    refine ⟨subterminalClassMk ⟨x.val, hx⟩, ?_⟩
    obtain ⟨f⟩ := (nonempty_homotopyHom_iff_nonempty_edge (e.app (op ⦋0⦌) x)
      (nerveEquiv.symm a)).1 ⟨i.hom⟩
    obtain ⟨g⟩ := (nonempty_homotopyHom_iff_nonempty_edge (nerveEquiv.symm a)
      (e.app (op ⦋0⦌) x)).1 ⟨i.inv⟩
    have hf : posetNerveEval e x ≤ a := by
      have := leOfHom (CategoryTheory.nerve.homEquiv f)
      simpa [posetNerveEval] using this
    have hg : a ≤ posetNerveEval e x := by
      have := leOfHom (CategoryTheory.nerve.homEquiv g)
      simpa [posetNerveEval] using this
    exact le_antisymm hf hg
  have hInj : Function.Injective toA := fun x y hxy ↦
    le_antisymm ((hle x y).2 hxy.le) ((hle y x).2 hxy.ge)
  let eqv := Equiv.ofBijective toA ⟨hInj, hSurj⟩
  let eOrd : ULift.{u + 1} A ≃o SubterminalClass Z :=
    { toEquiv := eqv.symm
      map_rel_iff' := by
        intro a b
        have h := hle (eqv.symm a) (eqv.symm b)
        have ha : toA (eqv.symm a) = a := eqv.apply_symm_apply a
        have hb : toA (eqv.symm b) = b := eqv.apply_symm_apply b
        rw [ha, hb] at h
        exact h }
  let : Order.Frame (ULift.{u + 1} A) :=
    { __ := ULift.instCompleteLattice
      himp := fun a b ↦ ULift.up (a.down ⇨ b.down)
      le_himp_iff := fun _ _ _ ↦ le_himp_iff (α := A)
      compl := fun a ↦ ULift.up a.downᶜ
      himp_bot := fun a ↦ congrArg ULift.up (himp_bot a.down) }
  exact (Order.Frame.isLocale (ULift.{u + 1} A)).of_orderIso eOrd

set_option warn.classDefReducibility false in
/-- The canonical `Order.Frame` structure on `SubterminalClass Z` whose underlying `PartialOrder`
is definitionally `subterminalClassPartialOrder`, for any ∞-topos `Z`. -/
def subterminalClassFrame (hZ : IsInfinityTopos.{u, u + 1} Z) :
    letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
    Order.Frame (SubterminalClass Z) :=
  letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
  frameOfIsLocale (isLocale_subterminalClass hZ)

/-- The order on `subterminalClassFrame hZ` agrees with `subterminalClassPartialOrder`. -/
theorem subterminalClassFrame_le_iff (hZ : IsInfinityTopos.{u, u + 1} Z)
    (a b : letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ; SubterminalClass Z) :
    letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
    @LE.le (SubterminalClass Z) (subterminalClassFrame hZ).toLE a b ↔ a ≤ b :=
  Iff.rfl

/-- A map of spaces whose target is empty is an equivalence. -/
private theorem isIso_homMk_spaces_of_isEmpty {x y : spaces.{u} _⦋0⦌} (e : SSet.Edge x y)
    (hy : IsEmpty ((spaces.vertexEquiv y).obj _⦋0⦌)) : IsIso (homMk e) := by
  have hx : IsEmpty ((spaces.vertexEquiv x).obj _⦋0⦌) :=
    not_nonempty_iff.1 fun h ↦ not_nonempty_iff.2 hy (presheaves.spaceNonempty_of_edge e h)
  have hSub {z : spaces.{u} _⦋0⦌} (hz : IsEmpty ((spaces.vertexEquiv z).obj _⦋0⦌)) :
      IsTruncatedObject (-1) z := by
    let : (spaces.vertexEquiv z).obj.KanComplex := (spaces.vertexEquiv z).property
    rw [← spaces.ofKan_vertexEquiv z]
    exact (isTruncatedObject_spaces_iff (-1) (spaces.vertexEquiv z).obj).2
      (isHomotopyTruncated_of_isEmpty (by decide))
  have hi : IsInitial spaces.{u} y := by
    rw [← spaces.ofKan_vertexEquiv y]
    refine spaces_initial_of_empty _ (Limits.IsInitial.ofUniqueHom (fun _ ↦
      { app := fun n ↦ TypeCat.ofHom fun a ↦
          (hy.false ((spaces.vertexEquiv y).obj.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a)).elim
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦ (hy.false
          ((spaces.vertexEquiv y).obj.map (SimplexCategory.const ⦋0⦌ _ 0).op a)).elim })
      fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦ (hy.false
        ((spaces.vertexEquiv y).obj.map (SimplexCategory.const ⦋0⦌ _ 0).op a)).elim)
  obtain ⟨d, h₁, h₀⟩ := hi.exists_hom x
  have hSubHom : ∀ {a b : spaces.{u} _⦋0⦌}, IsTruncatedObject (-1) b →
      Subsingleton (HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) := fun {a b} hb ↦ by
    have htr := (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber (-1) a b).1 (hb a)
    exact ((LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv a b).symm.trans
      (realizationComponentEquiv
        (LeanFormalizations.Quasicategories.cylinderMappingFiber a b))).subsingleton_congr.mpr
      (htr.1 (by decide))
  have : Subsingleton (HomotopyCategory.mk x ⟶ HomotopyCategory.mk x) := hSubHom (a := x) (hSub hx)
  have : Subsingleton (HomotopyCategory.mk y ⟶ HomotopyCategory.mk y) := hSubHom (a := y) (hSub hy)
  exact ⟨homMk (SSet.Edge.mk d h₁ h₀), Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The order isomorphism `Opens X ≃o SubterminalClass (Shv X)` sending `U` to
`openSubterminal U`. -/
def opensOrderIsoSubterminalClass (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    letI : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
      quasicategory_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace X)
    Opens X ≃o SubterminalClass (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) := by
  letI : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    quasicategory_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace X)
  let f : Opens X → SubterminalClass (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
    fun U ↦ subterminalClassMk ⟨openSubterminal U, isTruncatedObject_openSubterminal U⟩
  have hle : ∀ U V : Opens X, U ≤ V ↔ f U ≤ f V := by
    intro U V
    rw [subterminalClassMk_le_iff]
    constructor
    · intro hUV
      exact nonempty_edge_openSubterminal fun W hW ↦
        isFinal_sheafValue_openSubterminal (hW.trans hUV)
    · rintro ⟨e⟩
      exact nonempty_sheafSections_openSubterminal_iff.1
        (nonempty_sheafSections_of_edge e U (nonempty_sheafSections_openSubterminal_iff.2 le_rfl))
  have hSurj : Function.Surjective f := by
    intro c
    induction c using Quotient.inductionOn with | h u =>
    let W : Opens X := sSup (Set.ofPred fun V : Opens X ↦ Nonempty ((sheafSections u.val V) _⦋0⦌))
    have hFinalOn : ∀ V ≤ W, IsFinal spaces.{u} (sheafValue u.val V) := by
      intro V hV
      let S : Set (Opens X) := Set.ofPred fun V' : Opens X ↦
        V' ≤ V ∧ Nonempty ((sheafSections u.val V') _⦋0⦌)
      have hcov : IsCoveringSieve V S := by
        refine ⟨fun A B hAB ⟨hBV, hB⟩ ↦ ⟨hAB.trans hBV, nonempty_sheafSections_mono u.val hAB hB⟩,
          fun A hA ↦ hA.1, fun x hx ↦ ?_⟩
        obtain ⟨U', hU', hxU'⟩ := Opens.mem_sSup.1 (hV hx)
        exact Set.mem_iUnion₂.2 ⟨U' ⊓ V, ⟨inf_le_right,
          nonempty_sheafSections_mono u.val inf_le_left hU'⟩, ⟨hxU', hx⟩⟩
      have hLim := (isSheaf_sheafDiagram u.val) V S hcov
      have hFin : ∀ y : (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ) _⦋0⦌,
          IsFinal spaces.{u} ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫
            posetCone (· ∈ S) V ≫ sheafDiagram u.val).app (op ⦋0⦌) y) := by
        intro y
        obtain ⟨V', rfl⟩ : ∃ V', posetOpVertex V' = y :=
          ⟨(nerveEquiv y).unop, ComposableArrows.ext₀ rfl⟩
        have hEq : (simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫
            posetCone (· ∈ S) V ≫ sheafDiagram u.val).app (op ⦋0⦌) (posetOpVertex V') =
            sheafValue u.val V'.1 := by
          rw [← Category.assoc, posetCone_inr]
          change (sheafDiagram u.val).app (op ⦋0⦌) _ = _
          exact congrArg ((sheafDiagram u.val).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
        rw [hEq]
        exact isFinal_of_isTruncatedObject_neg_one
          (isTruncatedObject_sheafValue u.property V'.1) V'.2.2.2
      have hConeApex : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) _ ≫
          posetCone (· ∈ S) V ≫ sheafDiagram u.val) = sheafValue u.val V := by
        rw [← Category.assoc, posetCone_inl, SSet.const_comp, SSet.yonedaEquiv_const]
        rfl
      rw [← hConeApex]
      refine (isTruncatedObject_neg_two_iff_isFinal _).1 fun Z ↦ ?_
      exact hLim.isHomotopyTruncated_rightMappingSpace (d := Z) (k := -2) fun y ↦
        (isTruncatedObject_neg_two_iff_isFinal _).2 (hFin y) Z
    obtain ⟨e⟩ := nonempty_edge_openSubterminal (X := X) (U := W) (F := u.val) hFinalOn
    have heIso : IsIso (homMk e) := by
      refine isIso_homMk_of_forall_mem_basis (B := Set.univ)
        (Opens.isBasis_iff_cover.2 fun V ↦ ⟨{V}, Set.subset_univ _, sSup_singleton.symm⟩)
        (fun _ _ _ _ ↦ trivial) fun V _ ↦ ?_
      by_cases hVW : V ≤ W
      · have h1 : IsFinal spaces.{u} (sheafValue (openSubterminal W) V) :=
          isFinal_sheafValue_openSubterminal hVW
        have h2 : IsFinal spaces.{u} (sheafValue u.val V) := hFinalOn V hVW
        obtain ⟨iso⟩ := nonempty_iso_of_isFinal h1 h2
        have heq : homMk (sheafValueMap e V) = iso.hom := by
          have : Unique (HomotopyCategory.mk (sheafValue (openSubterminal W) V) ⟶
              HomotopyCategory.mk (sheafValue u.val V)) :=
            (nonempty_unique_hom_of_isWeaklyContractible
              (isWeaklyContractible_leftMappingSpace_of_isFinal
                (sheafValue (openSubterminal W) V) h2)).some
          exact Subsingleton.elim _ _
        rw [heq]
        exact inferInstance
      · have hEmpty : IsEmpty ((sheafSections u.val V) _⦋0⦌) :=
          not_nonempty_iff.1 fun h ↦ hVW (le_sSup (a := V) h)
        exact isIso_homMk_spaces_of_isEmpty (sheafValueMap e V) hEmpty
    exact ⟨W, (subterminalClassMk_eq_iff _ _).2 ⟨asIso (homMk e)⟩⟩
  have hInj : Function.Injective f := fun U V hUV ↦
    le_antisymm ((hle U V).2 hUV.le) ((hle V U).2 hUV.ge)
  exact { toEquiv := Equiv.ofBijective f ⟨hInj, hSurj⟩
          map_rel_iff' := fun {U V} ↦ (hle U V).symm }

private theorem opensOrderIsoSubterminalClass_apply (X : Type (u + 1)) [TopologicalSpace X]
    [Small.{u} X] (U : Opens X) :
    letI : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
      quasicategory_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace X)
    opensOrderIsoSubterminalClass X U =
      subterminalClassMk ⟨openSubterminal U, isTruncatedObject_openSubterminal U⟩ := rfl

private theorem finite_nerve_discrete_ulift_bool :
    SSet.Finite (nerve (Discrete (ULift.{u + 1} Bool))) := by
  let e : twoDiscrete.{u + 1} ≅ nerve (Discrete (ULift.{u + 1} Bool)) :=
    { hom := coprod.desc
        (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨false⟩)
        (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨true⟩)
      inv := Sigma.desc fun b ↦ if b.down then coprod.inr else coprod.inl
      hom_inv_id := by apply coprod.hom_ext <;> simp
      inv_hom_id := by
        apply Sigma.hom_ext
        rintro ⟨_ | _⟩ <;> simp } ≪≫ (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)).symm
  exact SSet.finite_of_iso e

set_option maxHeartbeats 400000 in
/-- The frame homomorphism `Opens X →_Frm SubterminalClass Z` induced by a geometric morphism
`p : Z ⟶ Shv(X)` via `U ↦ [p^* (openSubterminal U)]`. -/
def geometricMorphismFrameHom {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (p : GeometricMorphism.{u, u + 1} Z (sheavesOfSpace X spaces.{u} : SSet.{u + 1})) :
    letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
    letI : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
    FrameHom (Opens X) (SubterminalClass Z) := by
  letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
  letI : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    quasicategory_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace X)
  letI : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
  have hLimShv : AdmitsFiniteColimits (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).op :=
    IsInfinityTopos.admitsFiniteColimits_op (isInfinityTopos_sheavesOfSpace X)
  have hLimZ : AdmitsFiniteColimits Z.op := IsInfinityTopos.admitsFiniteColimits_op hZ
  have hLimShv' := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hLimShv
  have hLimZ' := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hLimZ
  have hPushLeft : IsLeftExact p.pushforward :=
    (isLeftExact_iff_preservesFiniteLimitDiagrams hLimZ p.pushforward).2 fun _ _ q hq ↦
      p.adjunction.isLimitDiagram_comp q hq
  let f : Opens X → SubterminalClass Z := fun U ↦
    subterminalClassMk ⟨p.inverseImage.app (op ⦋0⦌) (openSubterminal U),
      p.leftExact.isTruncatedObject_map hLimShv' (-1) (isTruncatedObject_openSubterminal U)⟩
  let g : SubterminalClass Z → Opens X := fun c ↦
    (opensOrderIsoSubterminalClass X).symm (Quotient.liftOn c
      (fun u : SubterminalObject Z ↦ subterminalClassMk ⟨p.pushforward.app (op ⦋0⦌) u.val,
        hPushLeft.isTruncatedObject_map hLimZ' (-1) u.property⟩)
      (fun u v huv ↦ by
        obtain ⟨iso⟩ := huv
        exact (subterminalClassMk_eq_iff _ _).2
          ⟨(mapHomotopyCategory p.pushforward).mapIso iso⟩))
  have hgc : GaloisConnection f g := by
    intro U c
    induction c using Quotient.inductionOn with | h u =>
    obtain ⟨adj⟩ := p.adjunction.nonempty_adjunction
    change f U ≤ subterminalClassMk u ↔ U ≤ g (subterminalClassMk u)
    rw [subterminalClass_le_iff_hom]
    have hEquiv := adj.homEquiv (HomotopyCategory.mk (openSubterminal U)) (HomotopyCategory.mk u.val)
    have hMap : (opensOrderIsoSubterminalClass X) U ≤
        subterminalClassMk ⟨p.pushforward.app (op ⦋0⦌) u.val,
          hPushLeft.isTruncatedObject_map hLimZ' (-1) u.property⟩ ↔
        U ≤ g (subterminalClassMk u) := by
      have := (opensOrderIsoSubterminalClass X).le_symm_apply (x := U)
        (y := subterminalClassMk ⟨p.pushforward.app (op ⦋0⦌) u.val,
          hPushLeft.isTruncatedObject_map hLimZ' (-1) u.property⟩)
      exact this.symm
    rw [← hMap, opensOrderIsoSubterminalClass_apply, subterminalClass_le_iff_hom]
    exact ⟨fun ⟨h⟩ ↦ ⟨hEquiv h⟩, fun ⟨h⟩ ↦ ⟨hEquiv.symm h⟩⟩
  have hTop : f ⊤ = ⊤ := by
    apply le_antisymm le_top
    have hFin : IsFinal Z (p.inverseImage.app (op ⦋0⦌) (openSubterminal (⊤ : Opens X))) :=
      (isTruncatedObject_neg_two_iff_isFinal _).1 <|
        p.leftExact.isTruncatedObject_map hLimShv' (-2)
          ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_openSubterminal_top)
    induction (⊤ : SubterminalClass Z) using Quotient.inductionOn with | h t =>
    change subterminalClassMk t ≤ f ⊤
    rw [subterminalClass_le_iff_hom]
    obtain ⟨e, h1, h0⟩ := hFin.exists_hom t.val
    exact ⟨homMk (SSet.Edge.mk e h1 h0)⟩
  have hInf : ∀ U V : Opens X, f (U ⊓ V) = f U ⊓ f V := by
    intro U V
    refine le_antisymm (le_inf (hgc.monotone_l inf_le_left) (hgc.monotone_l inf_le_right)) ?_
    let : SSet.Finite (nerve (Discrete (ULift.{u + 1} Bool))) :=
      finite_nerve_discrete_ulift_bool
    let d : nerve (Discrete (ULift.{u + 1} Bool)) ⟶
        (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
      (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)).hom ≫
        Sigma.desc fun b ↦
          if b.down then SSet.const (openSubterminal V) else SSet.const (openSubterminal U)
    have hd_false : d.app (op ⦋0⦌) (discreteVertex ⟨false⟩) = openSubterminal U := by
      have h1 : (SSet.const (discreteVertex (⟨false⟩ : ULift.{u + 1} Bool)) :
          (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫ d =
          SSet.const (openSubterminal U) := by
        dsimp only [d]
        rw [← Category.assoc]
        have hι : (SSet.const (discreteVertex (⟨false⟩ : ULift.{u + 1} Bool)) :
            (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
            (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)).hom =
            Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨false⟩ :=
          (Iso.eq_comp_inv _).1 ((SSet.yonedaEquiv_symm_zero _).symm.trans
            (discreteNerveIsoCoproduct_inv_comp_ι _ _).symm)
        rw [hι, colimit.ι_desc]
        rfl
      rw [SSet.const_comp] at h1
      simpa using congrArg (fun m : (Δ[0] : SSet.{u + 1}) ⟶ _ ↦
        m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h1
    have hd_true : d.app (op ⦋0⦌) (discreteVertex ⟨true⟩) = openSubterminal V := by
      have h1 : (SSet.const (discreteVertex (⟨true⟩ : ULift.{u + 1} Bool)) :
          (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫ d =
          SSet.const (openSubterminal V) := by
        dsimp only [d]
        rw [← Category.assoc]
        have hι : (SSet.const (discreteVertex (⟨true⟩ : ULift.{u + 1} Bool)) :
            (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
            (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)).hom =
            Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨true⟩ :=
          (Iso.eq_comp_inv _).1 ((SSet.yonedaEquiv_symm_zero _).symm.trans
            (discreteNerveIsoCoproduct_inv_comp_ι _ _).symm)
        rw [hι, colimit.ι_desc]
        rfl
      rw [SSet.const_comp] at h1
      simpa using congrArg (fun m : (Δ[0] : SSet.{u + 1}) ⟶ _ ↦
        m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h1
    obtain ⟨cObj, hcLim⟩ := hLimShv' (nerve (Discrete (ULift.{u + 1} Bool))) d
    let q := (simplicialOvercategoryVertexEquiv d cObj).val
    have hqbase : simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫ q = d :=
      (simplicialOvercategoryVertexEquiv d cObj).property
    have hqLim : IsProductDiagram q := (isInfinityLimit_iff_isLimitDiagram d cObj).1 hcLim
    have hqLim' : IsProductDiagram (q ≫ p.inverseImage) :=
      (isLeftExact_iff_preservesFiniteLimitDiagrams hLimShv p.inverseImage).1 p.leftExact _ q hqLim
    have hApexTrunc : IsTruncatedObject (-1) (limitConeApex q) := by
      intro w
      refine hqLim.isHomotopyTruncated_rightMappingSpace fun k ↦ ?_
      have hkv : (simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫ q).app (op ⦋0⦌) k =
          d.app (op ⦋0⦌) k := congrArg (fun m ↦ m.app (op ⦋0⦌) k) hqbase
      rw [hkv]
      obtain ⟨⟨b⟩, rfl⟩ : ∃ b : ULift.{u + 1} Bool, discreteVertex b = k :=
        ⟨(nerveEquiv k).as, ComposableArrows.ext₀ rfl⟩
      cases b
      · rw [hd_false]; exact isTruncatedObject_openSubterminal U w
      · rw [hd_true]; exact isTruncatedObject_openSubterminal V w
    have hApexIso : Nonempty (HomotopyCategory.mk (limitConeApex q) ≅
        HomotopyCategory.mk (openSubterminal (U ⊓ V))) := by
      have h1 : subterminalClassMk ⟨limitConeApex q, hApexTrunc⟩ =
          opensOrderIsoSubterminalClass X (U ⊓ V) := by
        apply le_antisymm
        · have hleU : subterminalClassMk ⟨limitConeApex q, hApexTrunc⟩ ≤
              opensOrderIsoSubterminalClass X U := by
            rw [opensOrderIsoSubterminalClass_apply, subterminalClass_le_iff_hom]
            have hTgt : (simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫ q).app (op ⦋0⦌)
                (discreteVertex ⟨false⟩) = openSubterminal U := by
              rw [hqbase, hd_false]
            exact ⟨homMk ((limitConeLeg q (discreteVertex ⟨false⟩)).ofEq rfl hTgt)⟩
          have hleV : subterminalClassMk ⟨limitConeApex q, hApexTrunc⟩ ≤
              opensOrderIsoSubterminalClass X V := by
            rw [opensOrderIsoSubterminalClass_apply, subterminalClass_le_iff_hom]
            have hTgt : (simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫ q).app (op ⦋0⦌)
                (discreteVertex ⟨true⟩) = openSubterminal V := by
              rw [hqbase, hd_true]
            exact ⟨homMk ((limitConeLeg q (discreteVertex ⟨true⟩)).ofEq rfl hTgt)⟩
          exact (opensOrderIsoSubterminalClass X).symm_apply_le.1 <|
            le_inf ((opensOrderIsoSubterminalClass X).symm_apply_le.2 hleU)
              ((opensOrderIsoSubterminalClass X).symm_apply_le.2 hleV)
        · rw [opensOrderIsoSubterminalClass_apply, subterminalClass_le_iff_hom]
          obtain ⟨φU⟩ := (subterminalClass_le_iff_hom _ _).1
            ((opensOrderIsoSubterminalClass X).monotone (inf_le_left (a := U) (b := V)))
          obtain ⟨φV⟩ := (subterminalClass_le_iff_hom _ _).1
            ((opensOrderIsoSubterminalClass X).monotone (inf_le_right (a := U) (b := V)))
          obtain ⟨χ, _⟩ := hqLim.exists_comp_leg (w := openSubterminal (U ⊓ V)) fun b ↦
            match b with
            | ⟨false⟩ => φU ≫ eqToHom (congrArg HomotopyCategory.mk (by rw [hqbase, hd_false]))
            | ⟨true⟩ => φV ≫ eqToHom (congrArg HomotopyCategory.mk (by rw [hqbase, hd_true]))
          exact ⟨χ⟩
      exact (subterminalClassMk_eq_iff _ _).1 h1
    induction hMeet : (f U ⊓ f V : SubterminalClass Z) using Quotient.inductionOn with | h w =>
    have hwU : subterminalClassMk w ≤ f U := by
      have : subterminalClassMk w = f U ⊓ f V := hMeet.symm
      rw [this]; exact inf_le_left
    have hwV : subterminalClassMk w ≤ f V := by
      have : subterminalClassMk w = f U ⊓ f V := hMeet.symm
      rw [this]; exact inf_le_right
    obtain ⟨ψU⟩ := (subterminalClass_le_iff_hom _ _).1 hwU
    obtain ⟨ψV⟩ := (subterminalClass_le_iff_hom _ _).1 hwV
    obtain ⟨χ, _⟩ := hqLim'.exists_comp_leg (w := w.val) fun b ↦
      match b with
      | ⟨false⟩ => ψU ≫ eqToHom (congrArg HomotopyCategory.mk (by
          change p.inverseImage.app (op ⦋0⦌) (openSubterminal U) =
            ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫ q) ≫ p.inverseImage).app (op ⦋0⦌)
              (discreteVertex ⟨false⟩)
          rw [hqbase]; change _ = p.inverseImage.app (op ⦋0⦌) (d.app (op ⦋0⦌) _); rw [hd_false]))
      | ⟨true⟩ => ψV ≫ eqToHom (congrArg HomotopyCategory.mk (by
          change p.inverseImage.app (op ⦋0⦌) (openSubterminal V) =
            ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫ q) ≫ p.inverseImage).app (op ⦋0⦌)
              (discreteVertex ⟨true⟩)
          rw [hqbase]; change _ = p.inverseImage.app (op ⦋0⦌) (d.app (op ⦋0⦌) _); rw [hd_true]))
    have hApexMap : limitConeApex (q ≫ p.inverseImage) =
        p.inverseImage.app (op ⦋0⦌) (limitConeApex q) := by
      dsimp only [limitConeApex]
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
    obtain ⟨iso⟩ := hApexIso
    change subterminalClassMk w ≤ f (U ⊓ V)
    rw [subterminalClass_le_iff_hom]
    exact ⟨χ ≫ eqToHom (congrArg HomotopyCategory.mk hApexMap) ≫
      (mapHomotopyCategory p.inverseImage).map iso.hom⟩
  exact
    { toFun := f
      map_inf' := hInf
      map_top' := hTop
      map_sSup' := fun S ↦ by
        rw [hgc.l_sSup, sSup_image] }

@[simp]
theorem geometricMorphismFrameHom_apply {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (p : GeometricMorphism.{u, u + 1} Z (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
    (U : Opens X) :
    letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
    letI : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
    geometricMorphismFrameHom hZ p U =
      subterminalClassMk ⟨p.inverseImage.app (op ⦋0⦌) (openSubterminal U),
        p.leftExact.isTruncatedObject_map
          (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
            (IsInfinityTopos.admitsFiniteColimits_op (isInfinityTopos_sheavesOfSpace X)))
          (-1) (isTruncatedObject_openSubterminal U)⟩ := by rfl

/-- Naturality of `geometricMorphismFrameHom` in a continuous map `f : C(X, Y)`: postcomposing
with `f_* : Shv(X) ⟶ Shv(Y)` precomposes the frame homomorphism with `Opens.comap f`. -/
theorem geometricMorphismFrameHom_comp_sheafGeometricMorphism
    {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y] [Small.{u} X] [Small.{u} Y]
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (p : GeometricMorphism.{u, u + 1} Z (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
    (f : C(X, Y)) :
    letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
    letI : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
    geometricMorphismFrameHom hZ (p.comp (sheafGeometricMorphism f)) =
      (geometricMorphismFrameHom hZ p).comp (Opens.comap f) := by
  let : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
  let : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
  ext U
  simp only [FrameHom.comp_apply, geometricMorphismFrameHom_apply]
  obtain ⟨iso⟩ := nonempty_iso_sheafPullback_openSubterminal f U
  exact (subterminalClassMk_eq_iff _ _).2 ⟨(mapHomotopyCategory p.inverseImage).mapIso iso⟩

/-- Homotopic geometric morphisms induce the same frame homomorphism. -/
theorem geometricMorphismFrameHom_eq_of_areHomotopic
    {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    {p q : GeometricMorphism.{u, u + 1} Z (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    (h : AreHomotopic p.pushforward q.pushforward) :
    letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
    letI : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
    geometricMorphismFrameHom hZ p = geometricMorphismFrameHom hZ q := by
  let : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
  let : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
  have hL : AreHomotopic p.inverseImage q.inverseImage :=
    (GeometricMorphism.areHomotopic_pushforward_iff_inverseImage p q).1 h
  obtain ⟨eIso⟩ := (areHomotopic_iff_nonempty_iso p.inverseImage q.inverseImage).1 hL
  ext U
  simp only [geometricMorphismFrameHom_apply]
  have hEv := (mapHomotopyCategory (evalAtVertex (openSubterminal U) Z)).mapIso eIso
  refine (subterminalClassMk_eq_iff _ _).2 ⟨?_⟩
  simpa [evalAtVertex_app_functionSpaceVertexEquiv] using hEv

end SubterminalFrame

/-! ### Section 2: Finality of `spaces` and `Shv(PUnit)` in `RTop` (HTT 6.3.4.1) -/

section FinalTopos

set_option backward.isDefEq.respectTransparency false in
theorem evalAtVertex_pre_local {I J C : SSet.{u + 1}} (i : J ⟶ I) (t : J _⦋0⦌) :
    (pre i).app C ≫ evalAtVertex t C = evalAtVertex (i.app (op ⦋0⦌) t) C := by
  let F := (ihom I).obj C
  have h : uncurry ((pre i).app C) = (i ▷ F) ≫ (ihom.ev I).app C := by
    rw [← Category.id_comp ((pre i).app C), uncurry_pre_app, uncurry_id_eq_ev]
  rw [comp_evalAtVertex, h, ← Category.id_comp (evalAtVertex (i.app (op ⦋0⦌) t) C),
    comp_evalAtVertex]
  simp only [uncurry_id_eq_ev, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
  · simp

theorem admitsFiniteColimits_op_functorSpaces (S : SSet.{u + 1}) :
    AdmitsFiniteColimits ((ihom S).obj spaces.{u}).op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨c, hc, hlim⟩ := exists_limitDiagram_functorSimplicialSet p fun a ↦ by
    obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      admitsFiniteColimits_op_spaces K (p ≫ evalAtVertex a spaces.{u})
    exact ⟨_, (simplicialOvercategoryVertexEquiv _ c).property,
      (isInfinityLimit_iff_isLimitDiagram _ c).1 hc⟩
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

private theorem isFinal_iff_forall_isWeaklyContractible_rightMappingSpace
    {D : SSet.{u}} [D.Quasicategory] (x : D _⦋0⦌) :
    IsFinal D x ↔ ∀ z : D _⦋0⦌,
      IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace z x) := by
  rw [isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection,
    trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace]
  refine forall_congr' fun z ↦ ?_
  let e : Arrow.mk (terminal.from (rightMappingSpace z x)) ≅
      Arrow.mk (stdSimplex.isTerminalObj₀.from
        (LeanFormalizations.Quasicategories.rightMappingSpace z x)) :=
    Arrow.isoMk (rightMappingSpaceIso z x)
      (terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [trivialKanFibrations.arrow_mk_iso_iff e]
  let : (LeanFormalizations.Quasicategories.rightMappingSpace z x).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z x
  exact trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex _

private theorem isHomotopyTruncated_rightMappingSpace_op_iff
    {C : SSet.{u}} [C.Quasicategory] (x y : C _⦋0⦌) (k : ℤ) :
    IsHomotopyTruncated k
        (rightMappingSpace (C := C.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) ↔
      IsHomotopyTruncated k (rightMappingSpace x y) := by
  have : (leftMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex x y
  let e1 := rightMappingSpaceIso (X := C.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)
  let e2 := LeanFormalizations.Quasicategories.leftMappingSpaceOpIso x y
  have h1 := isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso e1.hom) k
  have h2 := isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso e2.hom) k
  exact h1.trans (h2.symm.trans ((isHomotopyTruncated_op_iff k).trans
    (isHomotopyTruncated_leftMappingSpace_iff_rightMappingSpace x y k)))

set_option maxHeartbeats 400000 in
/-- Dualizing `SmallLeftKanAdjoint.exists_pointwiseLeftKanExtension_leftAdjoint`: precomposition
along any map `δ : A ⟶ B` of `u`-small simplicial sets in `SSet.{u + 1}` on `spaces`-valued
functors admits a right adjoint (pointwise right Kan extension). -/
theorem exists_rightAdjoint_pre_spaces {A B : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} A] [FunctorToTypes.Small.{u} B] (δ : A ⟶ B) :
    ∃ R : (ihom A).obj spaces.{u} ⟶ (ihom B).obj spaces.{u},
      IsQuasicategoryLeftAdjoint ((pre δ).app spaces.{u}) R := by
  let : FunctorToTypes.Small.{u} A.op := fun d ↦ inferInstanceAs (Small.{u} (A.obj d))
  let : FunctorToTypes.Small.{u} B.op := fun d ↦ inferInstanceAs (Small.{u} (B.obj d))
  let : spaces.{u}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : ((ihom A).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom A).obj spaces.{u}).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  let : ((ihom B).obj spaces.{u}).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  let : opFunctor.{u + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
  have hColOp : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} spaces.{u}.op := by
    intro K _ p
    let eK : K ≅ K.op.op := opEquivalence.unitIso.app K
    let p' : K.op ⟶ spaces.{u} := opFunctor.preimage (eK.inv ≫ p)
    have hp' : opFunctor.map p' = eK.inv ≫ p := Functor.map_preimage _ _
    let : FunctorToTypes.Small.{u} K.op := fun d ↦ inferInstanceAs (Small.{u} (K.obj d))
    obtain ⟨q, hq, _, hLim⟩ := exists_limitDiagram_spaces p'
    let eConeHom : simplicialRightCone K ⟶ simplicialRightCone K.op.op :=
      simplicialRightConeFunctor.map eK.hom
    have hdiag : simplicialRightConeDiagram.app K ≫ eConeHom =
        eK.hom ≫ simplicialRightConeDiagram.app K.op.op :=
      (simplicialRightConeDiagram.naturality eK.hom).symm
    refine ⟨eConeHom ≫ (simplicialLeftConeOpIso K.op).inv ≫ opFunctor.map q, ?_, ?_⟩
    · rw [← Category.assoc, hdiag, Category.assoc,
        ← Category.assoc (simplicialRightConeDiagram.app K.op.op),
        simplicialLeftConeOpIso_inv_diagram, ← opFunctor.map_comp, hq, hp', Iso.hom_inv_id_assoc]
    · have hCol : IsColimitDiagram ((simplicialLeftConeOpIso K.op).inv ≫ opFunctor.map q) :=
        (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hLim
      exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso eK.hom) _).1 hCol
  obtain ⟨L, hL, -⟩ := SmallLeftKanAdjoint.exists_pointwiseLeftKanExtension_leftAdjoint
    (opFunctor.map δ) hColOp
  let eA := functorOppositeIso A spaces.{u}
  let eB := functorOppositeIso B spaces.{u}
  have hRes : eB.hom ≫ (pre (opFunctor.map δ)).app spaces.{u}.op =
      opFunctor.map ((pre δ).app spaces.{u}) ≫ eA.hom :=
    congrArg (fun η ↦ η.app spaces.{u}) (expComparison_whiskerLeft opFunctor δ)
  let Rop := eA.hom ≫ L ≫ eB.inv
  let R := opFunctor.preimage Rop
  have hR : opFunctor.map R = Rop := Functor.map_preimage _ _
  have hOpp : IsQuasicategoryLeftAdjoint (opFunctor.map R)
      (opFunctor.map ((pre δ).app spaces.{u})) := by
    apply hL.of_endpointIso eA eB (by rw [hR]; simp [Rop]) hRes
  let uB := opEquivalence.unitIso.app ((ihom B).obj spaces.{u})
  let uA := opEquivalence.unitIso.app ((ihom A).obj spaces.{u})
  exact ⟨R, hOpp.op.of_endpointIso uB uA
    (opEquivalence.unitIso.hom.naturality ((pre δ).app spaces.{u})).symm
    (opEquivalence.unitIso.hom.naturality R).symm⟩

/-- Every ∞-topos `Z` admits a geometric morphism `Z ⟶ spaces.{u}`. -/
theorem exists_geometricMorphism_to_spaces {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    Nonempty (GeometricMorphism.{u, u + 1} Z spaces.{u}) := by
  have ⟨C, hC, L, R, hAdj, _, hLex, _, _⟩ := hZ
  let : C.Quasicategory := hC
  let : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
  let C' : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let : FunctorToTypes.Small.{u} C' := fun d ↦
    small_of_injective (f := ULift.down) ULift.down_injective
  let : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}) := fun d ↦
    small_of_injective (f := stdSimplex.objEquiv) stdSimplex.objEquiv.injective
  let : ((ihom C').obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (Δ[0] : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
    by obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  let δ : C' ⟶ (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.from C'
  obtain ⟨Rδ, hRδ⟩ := exists_rightAdjoint_pre_spaces δ
  have hPreLex : IsLeftExact ((pre δ).app spaces.{u}) := by
    refine (isLeftExact_iff_preservesFiniteLimitDiagrams
      (admitsFiniteColimits_op_functorSpaces (Δ[0] : SSet.{u + 1})) _).2 fun K _ q hq ↦ ?_
    refine isLimitDiagram_functor_of_pointwise _ fun a ↦ ?_
    rw [Category.assoc, evalAtVertex_pre_local]
    exact (isLimitDiagram_functor_iff q fun _ ↦
      (exists_limitDiagram_spaces _).imp fun _ h ↦ ⟨h.1, h.2.2⟩).1 hq _
  let hTermPt : IsTerminal ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}).op) :=
    IsTerminal.ofUniqueHom (fun _ ↦
      { app := fun n ↦ TypeCat.ofHom fun _ ↦ ULift.up (stdSimplex.objEquiv.symm
          (SimplexCategory.const (op n.unop).unop ⦋0⦌ 0))
        naturality := fun _ _ _ ↦ by
          ext _; exact ULift.ext (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) })
      fun _ _ ↦ by
        ext _ _; exact ULift.ext (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  let eDom : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}).op ≅ (Δ[0] : SSet.{u + 1}) :=
    hTermPt.uniqueUpToIso stdSimplex.isTerminalObj₀
  let ePt : spaces.{u} ≅ (ihom (Δ[0] : SSet.{u + 1})).obj spaces.{u} :=
    presheaves.pointIso.{u}.symm ≪≫
      { hom := (pre eDom.inv).app spaces.{u}
        inv := (pre eDom.hom).app spaces.{u}
        hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl
        inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl }
  let eP : (ihom C').obj spaces.{u} ≅ PresheafAmbient.presheaves.{u, u + 1} C :=
    (uliftFunctorSelfIso.{u + 1} (printedPresheaves C)).symm
  let Ltotal : spaces.{u} ⟶ Z := ePt.hom ≫ (pre δ).app spaces.{u} ≫ eP.hom ≫ L
  let Rtotal : Z ⟶ spaces.{u} := R ≫ eP.inv ≫ Rδ ≫ ePt.inv
  have hAdj1 : IsQuasicategoryLeftAdjoint (ePt.hom ≫ (pre δ).app spaces.{u}) (Rδ ≫ ePt.inv) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso ePt) hRδ
  have hAdj2 : IsQuasicategoryLeftAdjoint (eP.hom ≫ L) (R ≫ eP.inv) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso eP) hAdj
  have hAdjTot : IsQuasicategoryLeftAdjoint Ltotal Rtotal := by
    simpa only [Ltotal, Rtotal, Category.assoc] using
      isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj1 hAdj2
  have hLexIso : ∀ {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory] (e : A ≅ B),
      IsLeftExact e.hom := fun e ↦ isLeftExact_of_isIso e.hom
  have hLexTot : IsLeftExact Ltotal :=
    (hLexIso ePt).comp (hPreLex.comp ((hLexIso eP).comp hLex))
  exact ⟨⟨hZ, isInfinityTopos_spaces, Rtotal, Ltotal, hAdjTot, hLexTot⟩⟩

/-- Mapping-space truncation is preserved across the adjoint-functor equivalence
`FunLeft Y Z ≃ (FunRight Z Y)ᵒᵖ` (HTT 5.2.6.2): for any two adjunctions `f₁ ⊣ g₁` and `f₂ ⊣ g₂`,
the right mapping space from `g₂` to `g₁` in `Fun(Z, Y)` is `k`-truncated iff the left mapping
space from `f₁` to `f₂` in `Fun(Y, Z)` is `k`-truncated. -/
theorem isHomotopyTruncated_rightMappingSpace_adjunction_iff
    {Y Z : SSet.{u + 1}} [Y.Quasicategory] [Z.Quasicategory]
    {f₁ f₂ : Y ⟶ Z} {g₁ g₂ : Z ⟶ Y}
    (h₁ : IsQuasicategoryLeftAdjoint f₁ g₁) (h₂ : IsQuasicategoryLeftAdjoint f₂ g₂) (k : ℤ) :
    IsHomotopyTruncated k
      (rightMappingSpace (functionSpaceVertexEquiv Z Y g₂) (functionSpaceVertexEquiv Z Y g₁)) ↔
    IsHomotopyTruncated k
      (leftMappingSpace (functionSpaceVertexEquiv Y Z f₁) (functionSpaceVertexEquiv Y Z f₂)) := by
  let : (functorSimplicialSet Y Z).Quasicategory := functorSimplicialSet_quasicategory Y Z
  let : (functorSimplicialSet Z Y).Quasicategory := functorSimplicialSet_quasicategory Z Y
  let : ((ihom Y).obj Z).Quasicategory := functorSimplicialSet_quasicategory Y Z
  let : ((ihom Z).obj Y).Quasicategory := functorSimplicialSet_quasicategory Z Y
  let : (AdjointFunctorCategories.FunLeft Y Z : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (AdjointFunctorCategories.FunRight Z Y : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (AdjointFunctorCategories.FunRight Z Y : SSet.{u + 1}).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨hEpL, hEpR⟩ := AdjointFunctorCategories.TwistedAttachment.endpointFibrations (C := Y) (D := Z)
  have hCatL : categoricalEquivalences (AdjointFunctorCategories.leftEndpoint Y Z) :=
    categoricalEquivalence_of_rlp_monomorphisms hEpL
  have hCatR : categoricalEquivalences (AdjointFunctorCategories.rightEndpoint Y Z) :=
    categoricalEquivalence_of_rlp_monomorphisms hEpR
  have : InnerFibration (AdjointFunctorCategories.leftEndpoint Y Z) :=
    (innerFibration_iff _).2 fun _ _ _ hi ↦ by
      cases hi
      exact hEpL _ inferInstance
  let : (AdjointFunctorCategories.Paired Y Z).Quasicategory :=
    quasicategory_of_innerFibration (AdjointFunctorCategories.leftEndpoint Y Z)
  obtain ⟨p₁, hp₁L, hp₁R⟩ := AdjointFunctorCategories.lift_adjoint_pair h₁
  obtain ⟨p₂, hp₂L, hp₂R⟩ := AdjointFunctorCategories.lift_adjoint_pair h₂
  have hffL := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    (AdjointFunctorCategories.leftEndpoint Y Z)).1
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hCatL)).1 p₁ p₂
  have hffR := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    (AdjointFunctorCategories.rightEndpoint Y Z)).1
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hCatR)).1 p₁ p₂
  have hffιL := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    (AdjointFunctorCategories.FunLeft Y Z).ι).1
    (isFullyFaithful_fullSubcategory_ι _)
    ((AdjointFunctorCategories.leftEndpoint Y Z).app (op ⦋0⦌) p₁)
    ((AdjointFunctorCategories.leftEndpoint Y Z).app (op ⦋0⦌) p₂)
  have hLvert {f : Y ⟶ Z} {g : Z ⟶ Y} (_ : IsQuasicategoryLeftAdjoint f g)
      (p : (AdjointFunctorCategories.Paired Y Z) _⦋0⦌)
      (hp : p.val.left ≫ (AdjointFunctorCategories.FunLeft Y Z).ι =
        AdjointFunctorCategories.embed f) :
      ((AdjointFunctorCategories.FunLeft Y Z).ι.app (op ⦋0⦌)
        ((AdjointFunctorCategories.leftEndpoint Y Z).app (op ⦋0⦌) p)) =
        functionSpaceVertexEquiv Y Z f := by
    have h1 : (AdjointFunctorCategories.FunLeft Y Z).ι.app (op ⦋0⦌)
        ((AdjointFunctorCategories.leftEndpoint Y Z).app (op ⦋0⦌) p) =
        SSet.yonedaEquiv (AdjointFunctorCategories.embed f) := by
      rw [← hp, SSet.yonedaEquiv_comp]; rfl
    rw [h1]
    apply (functorSimplicialSetVertexEquiv Y Z).injective
    rw [AdjointFunctorCategories.vert_embed,
      ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      Equiv.apply_symm_apply]
  have hRvert {f : Y ⟶ Z} {g : Z ⟶ Y} (h : IsQuasicategoryLeftAdjoint f g)
      (p : (AdjointFunctorCategories.Paired Y Z) _⦋0⦌)
      (hp : p.val.right = AdjointFunctorCategories.rightPoint h) :
      (AdjointFunctorCategories.FunRight Z Y).ι.app (op ⦋0⦌)
        (SSet.opObjEquiv ((AdjointFunctorCategories.rightEndpoint Y Z).app (op ⦋0⦌) p)) =
        functionSpaceVertexEquiv Z Y g := by
    have h1 : SSet.opObjEquiv ((AdjointFunctorCategories.rightEndpoint Y Z).app (op ⦋0⦌) p) =
        SSet.yonedaEquiv (AdjointFunctorCategories.rightPointUnop h) := by
      change SSet.opObjEquiv (SSet.yonedaEquiv p.val.right) = _
      rw [hp, AdjointFunctorCategories.rightPoint_vertex]
    rw [h1]
    change (SSet.yonedaEquiv (AdjointFunctorCategories.rightPointUnop h)).val = _
    rw [AdjointFunctorCategories.rightPointUnop, Equiv.apply_symm_apply]
    apply (functorSimplicialSetVertexEquiv Z Y).injective
    rw [AdjointFunctorCategories.vert_embed,
      ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      Equiv.apply_symm_apply]
  let : (rightMappingSpace p₁ p₂).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace ((AdjointFunctorCategories.leftEndpoint Y Z).app (op ⦋0⦌) p₁)
      ((AdjointFunctorCategories.leftEndpoint Y Z).app (op ⦋0⦌) p₂)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace ((AdjointFunctorCategories.rightEndpoint Y Z).app (op ⦋0⦌) p₁)
      ((AdjointFunctorCategories.rightEndpoint Y Z).app (op ⦋0⦌) p₂)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace
      ((AdjointFunctorCategories.FunLeft Y Z).ι.app (op ⦋0⦌)
        ((AdjointFunctorCategories.leftEndpoint Y Z).app (op ⦋0⦌) p₁))
      ((AdjointFunctorCategories.FunLeft Y Z).ι.app (op ⦋0⦌)
        ((AdjointFunctorCategories.leftEndpoint Y Z).app (op ⦋0⦌) p₂))).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let r₁ := SSet.opObjEquiv ((AdjointFunctorCategories.rightEndpoint Y Z).app (op ⦋0⦌) p₁)
  let r₂ := SSet.opObjEquiv ((AdjointFunctorCategories.rightEndpoint Y Z).app (op ⦋0⦌) p₂)
  have hffιR := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    (AdjointFunctorCategories.FunRight Z Y).ι).1
    (isFullyFaithful_fullSubcategory_ι _) r₂ r₁
  let : (rightMappingSpace r₂ r₁).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace
      ((AdjointFunctorCategories.FunRight Z Y).ι.app (op ⦋0⦌) r₂)
      ((AdjointFunctorCategories.FunRight Z Y).ι.app (op ⦋0⦌) r₁)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have h1 : IsHomotopyTruncated k (rightMappingSpace p₁ p₂) ↔
      IsHomotopyTruncated k (rightMappingSpace (functionSpaceVertexEquiv Y Z f₁)
        (functionSpaceVertexEquiv Y Z f₂)) := by
    rw [isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hffL,
      isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hffιL,
      hLvert h₁ p₁ hp₁L, hLvert h₂ p₂ hp₂L]
  have h2 : IsHomotopyTruncated k (rightMappingSpace p₁ p₂) ↔
      IsHomotopyTruncated k (rightMappingSpace (functionSpaceVertexEquiv Z Y g₂)
        (functionSpaceVertexEquiv Z Y g₁)) := by
    rw [isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hffR]
    have hop : IsHomotopyTruncated k
        (rightMappingSpace ((AdjointFunctorCategories.rightEndpoint Y Z).app (op ⦋0⦌) p₁)
          ((AdjointFunctorCategories.rightEndpoint Y Z).app (op ⦋0⦌) p₂)) ↔
        IsHomotopyTruncated k (rightMappingSpace r₂ r₁) := by
      have h' := isHomotopyTruncated_rightMappingSpace_op_iff r₂ r₁ k
      simpa only [r₁, r₂, Equiv.symm_apply_apply] using h'
    rw [hop, isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hffιR,
      hRvert h₁ p₁ hp₁R, hRvert h₂ p₂ hp₂R]
  rw [← h2, h1, isHomotopyTruncated_leftMappingSpace_iff_rightMappingSpace]

/-- **HTT Proposition 6.3.4.1 (`spaces` is final in `RTop`).** For every ∞-topos `Z`, the
mapping space `Hom^R(Z, 𝒮)` in `rTop.{u}` is weakly contractible, so `spaces.{u}` is a final
object of `rTop.{u}`. -/
theorem isFinal_spaces_rTop :
    IsFinal (rTop.{u} : SSet.{u + 2}) (toposVertex isInfinityTopos_spaces.{u}) := by
  refine (isFinal_iff_forall_isWeaklyContractible_rightMappingSpace _).2 fun v ↦ ?_
  let Z := vertexCarrier v.1
  have hZ : IsInfinityTopos.{u, u + 1} Z := isInfinityTopos_of_mem_rTop v
  let : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
  obtain ⟨c, hc, -⟩ := exists_equivalence_geometricMorphismCore_rightMappingSpace v
    (toposVertex isInfinityTopos_spaces.{u})
  let G := (geometricMorphisms Z spaces.{u} : SSet.{u + 1})
  let : G.Quasicategory := fullSubcategory_quasicategory _
  let : (equivalenceCore G : SSet.{u + 1}).KanComplex := equivalenceCore_kanComplex G
  let : (geometricMorphismCore Z spaces.{u}).KanComplex := equivalenceCore_kanComplex G
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore Z spaces.{u})).KanComplex :=
    inferInstance
  have hEqSp : vertexCarrier (toposVertex isInfinityTopos_spaces.{u}).1 = spaces.{u} := by
    dsimp only [vertexCarrier, toposVertex]
    exact congrArg (·.1) (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _)
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (geometricMorphismCore Z (vertexCarrier (toposVertex isInfinityTopos_spaces.{u}).1))).KanComplex :=
    hEqSp.symm ▸ inferInstance
  let : (rightMappingSpace v (toposVertex isInfinityTopos_spaces.{u})).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace v
      (toposVertex isInfinityTopos_spaces.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let c' : (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore Z spaces.{u}) ⟶
      LeanFormalizations.Quasicategories.rightMappingSpace v
        (toposVertex isInfinityTopos_spaces.{u}) :=
    (SSet.uliftFunctor.{u + 2, u + 1}).map
      (eqToHom (congrArg (geometricMorphismCore Z) hEqSp.symm)) ≫ c ≫
      (rightMappingSpaceIso v (toposVertex isInfinityTopos_spaces.{u})).hom
  have hc' : HasSimplicialHomotopyInverse c' :=
    hasSimplicialHomotopyInverse_comp (hasSimplicialHomotopyInverse_of_isIso _)
      (hasSimplicialHomotopyInverse_comp hc (hasSimplicialHomotopyInverse_of_isIso _))
  have hNegTwo : ∀ (K : SSet.{u + 2}), IsHomotopyTruncated (-2) K ↔ IsWeaklyContractible K :=
    fun _ ↦ by simp [IsHomotopyTruncated]
  have hNegTwo' : ∀ (K : SSet.{u + 1}), IsHomotopyTruncated (-2) K ↔ IsWeaklyContractible K :=
    fun _ ↦ by simp [IsHomotopyTruncated]
  rw [← hNegTwo, ← isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hc',
    isHomotopyTruncated_ulift_iff]
  obtain ⟨p₀⟩ := exists_geometricMorphism_to_spaces hZ
  let x₀ : G _⦋0⦌ := (geometricMorphismCoreVertex p₀).val
  have hMapContr : ∀ x y : G _⦋0⦌, IsHomotopyTruncated (-2) (rightMappingSpace x y) := by
    intro x y
    let g₂ := (functionSpaceVertexEquiv Z spaces.{u}).symm x.val
    let g₁ := (functionSpaceVertexEquiv Z spaces.{u}).symm y.val
    obtain ⟨f₂, hf₂, hlex₂⟩ := isGeometricPushforward_vertex x
    obtain ⟨f₁, hf₁, hlex₁⟩ := isGeometricPushforward_vertex y
    have hffSub := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
      (geometricMorphisms Z spaces.{u}).ι).1
      (isFullyFaithful_fullSubcategory_ι _) x y
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace ((geometricMorphisms Z spaces.{u}).ι.app (op ⦋0⦌) x)
        ((geometricMorphisms Z spaces.{u}).ι.app (op ⦋0⦌) y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    rw [isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hffSub]
    have hx : (geometricMorphisms Z spaces.{u}).ι.app (op ⦋0⦌) x =
        functionSpaceVertexEquiv Z spaces.{u} g₂ := (Equiv.apply_symm_apply _ _).symm
    have hy : (geometricMorphisms Z spaces.{u}).ι.app (op ⦋0⦌) y =
        functionSpaceVertexEquiv Z spaces.{u} g₁ := (Equiv.apply_symm_apply _ _).symm
    rw [hx, hy, isHomotopyTruncated_rightMappingSpace_adjunction_iff hf₁ hf₂ (-2), hNegTwo']
    have hColZ : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} Z := fun {K} _ d ↦
      admitsSmallColimitsOfSize_of_isInfinityTopos hZ K d
    have hPres₁ : PresheafAmbient.PreservesSmallColimits.{u} f₁ :=
      fun {K} _ q hq ↦ hf₁.isColimitDiagram_comp q hq
    have hFin₂ : IsFinal Z (f₂.app (op ⦋0⦌) ToposShape.point) :=
      (isTruncatedObject_neg_two_iff_isFinal _).1 <|
        hlex₂.isTruncatedObject_map
          (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 admitsFiniteColimits_op_spaces)
          (-2) ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace)
    exact isWeaklyContractible_leftMappingSpace_of_preservesSmallColimits hColZ hPres₁ hFin₂
  -- Every edge of `G` is an equivalence, so `equivalenceCore G = ⊤` (hence `≃ G`).
  have hCoreTop : equivalenceCore G = ⊤ := by
    refine le_antisymm le_top ((isGreatest_equivalences_equivalenceCore G).2 ?_)
    intro e
    have hFinSrc : IsFinal G (G.δ 1 e.val) :=
      (isTruncatedObject_neg_two_iff_isFinal _).1 fun y ↦ hMapContr y _
    have hFinTgt : IsFinal G (G.δ 0 e.val) :=
      (isTruncatedObject_neg_two_iff_isFinal _).1 fun y ↦ hMapContr y _
    obtain ⟨iso⟩ := nonempty_iso_of_isFinal hFinSrc hFinTgt
    have : Unique (HomotopyCategory.mk (G.δ 1 e.val) ⟶ HomotopyCategory.mk (G.δ 0 e.val)) :=
      (nonempty_unique_hom_of_isWeaklyContractible
        (isWeaklyContractible_leftMappingSpace_of_isFinal _ hFinTgt)).some
    have heq : homMk (Edge.mk' e.val) = iso.hom := Subsingleton.elim _ _
    rw [heq]
    exact inferInstance
  let eCore : (equivalenceCore G : SSet.{u + 1}) ≅ G :=
    (eqToIso (congrArg Subcomplex.toSSet hCoreTop)) ≪≫ SSet.Subcomplex.topIso G
  have hFinX₀ : IsFinal G x₀ :=
    (isTruncatedObject_neg_two_iff_isFinal x₀).1 fun y ↦ hMapContr y x₀
  have hRight : IsRightAnodyne (SSet.const x₀ : (Δ[0] : SSet.{u + 1}) ⟶ G) :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2 hFinX₀.rightAnodyneExtensions_point
  have hGeom : simplicialGeometricWeakEquivalences (SSet.const x₀ : (Δ[0] : SSet.{u + 1}) ⟶ G) :=
    simplicialGeometricWeakEquivalences_of_isCofinal (isCofinal_of_isRightAnodyne hRight)
  have hPtContr : IsWeaklyContractible (Δ[0] : SSet.{u + 1}) :=
    (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map (Δ[0] : SSet.{u + 1})).2 (by
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _)]
      exact inferInstance)
  rw [hNegTwo']
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences.of_isIso eCore.hom)).2
    ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hGeom).1 hPtContr)

/-- `Shv(PUnit)` is a final object of `rTop.{u}` (since global sections
`Shv(PUnit) ⟶ spaces.{u}` is an equivalence of ∞-topoi). -/
theorem isFinal_sheavesOfSpace_punit_rTop :
    IsFinal (rTop.{u} : SSet.{u + 2})
      (toposVertex (isInfinityTopos_sheavesOfSpace PUnit.{u + 2})) := by
  let g := sheafGlobalSectionsGeometricMorphism PUnit.{u + 2}
  have heq : categoricalEquivalences g.pushforward :=
    (isCategoricalEquivalence_sheafGlobalSections (X := PUnit.{u + 2})).categoricalEquivalences
  let e : (rTop.{u} : SSet.{u + 2}) _⦋1⦌ := SSet.yonedaEquiv (geometricMorphismEdge g)
  have hiso : IsIso (homMk (Edge.mk' e)) := by
    rw [isIso_homMk_rTop_iff]
    have h1 : e.1 = SSet.yonedaEquiv (geometricMorphismEdge g ≫ rTop.ι) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    rw [h1]
    obtain ⟨_, _, hf⟩ := edgeFunctor_geometricMorphismEdge g
    rw [hf]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ heq (categoricalEquivalences.of_isIso _))
  have hsrc : (rTop.{u} : SSet.{u + 2}).δ 1 e =
      toposVertex (isInfinityTopos_sheavesOfSpace PUnit.{u + 2}) := by
    apply Subtype.ext; apply catInfinity.vertexEquiv.{u + 1}.injective
    obtain ⟨h1, -, -⟩ := edgeFunctor_geometricMorphismEdge g
    have he1 : e.1 = SSet.yonedaEquiv (geometricMorphismEdge g ≫ rTop.ι) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    change catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 e.1) = _
    rw [he1, h1]; exact (Equiv.apply_symm_apply _ _).symm
  have htgt : (rTop.{u} : SSet.{u + 2}).δ 0 e = toposVertex isInfinityTopos_spaces.{u} := by
    apply Subtype.ext; apply catInfinity.vertexEquiv.{u + 1}.injective
    obtain ⟨-, h0, -⟩ := edgeFunctor_geometricMorphismEdge g
    have he1 : e.1 = SSet.yonedaEquiv (geometricMorphismEdge g ≫ rTop.ι) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    change catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 e.1) = _
    rw [he1, h0]; exact (Equiv.apply_symm_apply _ _).symm
  have hIsoObj : Nonempty (HomotopyCategory.mk (toposVertex isInfinityTopos_spaces.{u}) ≅
      HomotopyCategory.mk (toposVertex (isInfinityTopos_sheavesOfSpace PUnit.{u + 2}))) := by
    let e' : Edge (toposVertex (isInfinityTopos_sheavesOfSpace PUnit.{u + 2}))
        (toposVertex isInfinityTopos_spaces.{u}) := Edge.mk e hsrc htgt
    have : IsIso (homMk e') := isIso_homMk_of_edge_eq (Edge.mk' e) e' rfl hiso
    exact ⟨(asIso (homMk e')).symm⟩
  exact isFinal_of_nonempty_iso isFinal_spaces_rTop hIsoObj

end FinalTopos

end

end HigherToposTheory.LocallyCompactProductToposPullback
