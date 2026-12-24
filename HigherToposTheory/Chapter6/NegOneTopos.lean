module

public import HigherToposTheory.Chapter2.NCategoryTruncation
public import HigherToposTheory.Chapter6.NTopoi
public import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
public import HigherToposTheory.Chapter6.TruncatedPresheafColimits

import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# `(-1)`-topoi

[HTT Remark 6.4.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=657) observes that
Definition 6.4.1.1 (`IsNTopos`) also makes sense in the case `n = -1`, where a `(-1)`-topos is an
accessible left exact localization of the ∞-category `𝒫_{≤-2}(C)` of `(-2)`-truncated presheaves
on a small ∞-category `C`, and that up to equivalence there is precisely one `(-1)`-topos: the
final ∞-category `Δ[0]`.

We formalize `IsNegOneTopos` using the exact same localization formula and smallness/presheaf
conventions as `IsNTopos` (`HigherToposTheory.Chapter6.NTopoi`) at `n - 1 = -2`, and establish:

1. `isNegOneTopos_stdSimplex_zero`: the final ∞-category `Δ[0]` is a `(-1)`-topos.
2. `IsNegOneTopos.trivialKanFibrations_toPoint`, `IsNegOneTopos.categoricalEquivalences_toPoint`,
   and `IsNegOneTopos.isCategoricalEquivalence_toPoint`: every `(-1)`-topos is a contractible Kan
   complex and its unique map to `Δ[0]` is a trivial Kan fibration (hence a categorical
   equivalence).
3. `isNegOneTopos_iff_categoricalEquivalences_toPoint`,
   `isNegOneTopos_iff_isCategoricalEquivalence_toPoint`, and
   `isNegOneTopos_iff_trivialKanFibrations_toPoint`: complete characterizations of `(-1)`-topoi.
4. `IsNegOneTopos.exists_categoricalEquivalences`, `IsNegOneTopos.exists_isCategoricalEquivalence`,
   and `IsNegOneTopos.categoricalEquivalences_of_hom`: uniqueness up to categorical equivalence
   (any two `(-1)`-topoi are categorically equivalent, and in fact every morphism between them is a
   categorical equivalence).
5. `isNegOneTopos_iff_exists_leftExactLocalization`: accessibility is automatic for `n = -1`
   (matching HTT Remark 6.4.1.2).
6. `IsInfinityTopos.isNegOneTopos_truncatedObjects` and `IsNTopos.isNegOneTopos_truncatedObjects`:
   `τ≤-2 Y` is a `(-1)`-topos for every `∞`-topos or `n`-topos `Y`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

-- The universe of the site is independent of the ambient universe, as in `IsNTopos`.
set_option linter.checkUnivs false in
/-- **`(-1)`-topoi** (HTT Remark 6.4.1.4). The `n = -1` case of HTT Definition 6.4.1.1
(`IsNTopos`): an ∞-category `X` is a `(-1)`-topos if there is a small ∞-category `C` and a left
exact localization `L : 𝒫_{≤-2}(C) ⟶ X`, with fully faithful right adjoint `R`, such that
`L ≫ R` preserves `κ`-filtered colimits for some small regular cardinal `κ`. The presheaves and the
smallness convention are those of `IsNTopos` and `IsInfinityTopos`. -/
@[expose] def IsNegOneTopos (X : SSet.{max (u + 1) v}) : Prop :=
  ∃ C : SSet.{u}, C.Quasicategory ∧
    ∃ (L : (truncatedObjects (-2) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶ X)
      (R : X ⟶ (truncatedObjects (-2) (PresheafAmbient.presheaves.{u, v} C)).toSSet),
      IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L ∧
        ∃ κ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ R) κ

/-! ### Internal localization and finality helpers -/

section Helpers

variable {P X Y : SSet.{w}} {κ : Cardinal.{u}}

private structure IsTopLocNegOne (L : P ⟶ X) (R : X ⟶ P) (κ : Cardinal.{u}) : Prop where
  adj : IsQuasicategoryLeftAdjoint L R
  ff : SimplicialMap.IsFullyFaithful R
  lex : IsLeftExact L
  cont : IsKappaContinuousOfSize (L ≫ R) κ

private theorem exists_homotopyInverse_negOne {A B : SSet.{w}} [A.Quasicategory] [B.Quasicategory]
    {e : A ⟶ B} (he : categoricalEquivalences e) :
    ∃ s : B ⟶ A, categoricalEquivalences s ∧ AreHomotopic (e ≫ s) (𝟙 A) ∧
      AreHomotopic (s ≫ e) (𝟙 B) := by
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨s, (categoricalEquivalences_iff_exists_inverse s).2 ⟨e, h₂, h₁⟩,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

private theorem isFullyFaithful_of_categoricalEquivalences_negOne {A B : SSet.{w}} {e : A ⟶ B}
    (he : categoricalEquivalences e) : SimplicialMap.IsFullyFaithful e :=
  ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)).1

private theorem isLeftExact_of_categoricalEquivalences_negOne {A B : SSet.{w}} [A.Quasicategory]
    [B.Quasicategory] {e : A ⟶ B} (he : categoricalEquivalences e) : IsLeftExact e := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2 (isKappaRightExact_of_isCategoricalEquivalence
    Cardinal.isRegular_aleph0
      (.of_categoricalEquivalences _ ((SSet.categoricalEquivalences_op_iff e).2 he)))

private theorem IsTopLocNegOne.comp_equivalence {L : P ⟶ X} {R : X ⟶ P}
    (h : IsTopLocNegOne L R κ) [Y.Quasicategory] {e : X ⟶ Y} (he : categoricalEquivalences e) :
    ∃ (L' : P ⟶ Y) (R' : Y ⟶ P), IsTopLocNegOne L' R' κ := by
  have : P.Quasicategory := h.lex.1
  have : X.Quasicategory := h.lex.2.1
  obtain ⟨s, hs, h₁, h₂⟩ := exists_homotopyInverse_negOne he
  refine ⟨L ≫ e, s ≫ R, isQuasicategoryLeftAdjoint_comp _ _ _ _ h.adj
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂),
    SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_of_categoricalEquivalences_negOne hs) h.ff,
    IsKappaLeftExact.comp h.lex (isLeftExact_of_categoricalEquivalences_negOne he),
    h.cont.1, h.cont.2, h.cont.3, h.cont.exists_colimit, fun hK c hc ↦ ?_⟩
  have hh : AreHomotopic ((L ≫ e) ≫ s ≫ R) (L ≫ R) := by
    have h' := (h₁.comp_left L).comp_right R
    simpa only [Category.assoc, Category.comp_id] using h'
  exact (isColimitDiagram_comp_iff_of_areHomotopic hh c).2 (h.cont.preserves_colimit hK c hc)

private theorem IsTopLocNegOne.admitsFiniteColimits_op {L : P ⟶ X} {R : X ⟶ P}
    (h : IsTopLocNegOne L R κ) (hP : AdmitsFiniteColimits P.op) :
    AdmitsFiniteColimits X.op := by
  have : P.Quasicategory := h.lex.1
  have : X.Quasicategory := h.lex.2.1
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨q, hq, hlim⟩ := h.adj.exists_isLimitDiagram_of_leftExact h.ff h.lex p
    (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hP K _)
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

private theorem IsTopLocNegOne.restrict {L : P ⟶ X} {R : X ⟶ P} (h : IsTopLocNegOne L R κ)
    (hP : AdmitsFiniteColimits P.op) (k : ℤ)
    (hk : TruncatedClosedUnderFilteredColimits.{u} P k κ) :
    ∃ (L' : (truncatedObjects k P).toSSet ⟶ (truncatedObjects k X).toSSet)
      (R' : (truncatedObjects k X).toSSet ⟶ (truncatedObjects k P).toSSet),
      IsTopLocNegOne L' R' κ := by
  obtain ⟨hLk, hRk, hadj, hff, hlex⟩ :=
    h.adj.restrict_truncatedObjects h.ff h.lex hP (h.admitsFiniteColimits_op hP) k
  have hLR (x : P _⦋0⦌) (hx : IsTruncatedObject k x) :
      IsTruncatedObject k ((L ≫ R).app (op ⦋0⦌) x) := hRk _ (hLk x hx)
  have e : truncatedObjectsMap L k hLk ≫ truncatedObjectsMap R k hRk =
      truncatedObjectsMap (L ≫ R) k hLR := by
    apply (cancel_mono (truncatedObjects k P).ι).1
    simp only [Category.assoc, truncatedObjectsMap_ι, truncatedObjectsMap_ι_assoc]
  exact ⟨_, _, hadj, hff, hlex, e ▸ h.cont.restrict_truncatedObjects hk hLR⟩

private theorem exists_isFinal_of_admitsFiniteColimits_op' {C : SSet.{w}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) :
    ∃ c₀ : C _⦋0⦌, LeanFormalizations.Quasicategories.IsFinal C c₀ := by
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨x, hx⟩ := ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C.op).1 hC).1
  refine ⟨SSet.opObjEquiv x, ?_⟩
  change LeanFormalizations.Quasicategories.IsFinal C.op.op (SSet.opObjEquiv.symm x) at hx
  let e := (SSet.opFunctorCompOpFunctorIso.app C).symm
  intro n f hf
  have hf' : (f ≫ e.hom).app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n) =
      SSet.opObjEquiv.symm x := by
    change e.hom.app (op ⦋0⦌) (f.app (op ⦋0⦌) _) = _
    rw [hf]
    change SSet.opObjEquiv.symm (SSet.opObjEquiv.symm (SSet.opObjEquiv x)) = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨g, hg⟩ := hx n (f ≫ e.hom) hf'
  refine ⟨g ≫ e.inv, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem isTruncatedObject_of_fullyFaithful_to_truncated {A B : SSet.{w}}
    [A.Quasicategory] [B.Quasicategory] {k : ℤ}
    {R : A ⟶ (truncatedObjects k B).toSSet} (hR : SimplicialMap.IsFullyFaithful R)
    (x : A _⦋0⦌) : IsTruncatedObject k x := by
  let : (truncatedObjects k B).toSSet.Quasicategory := fullSubcategory_quasicategory _
  have hff :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap R).1
      hR
  intro y
  have hRx : IsTruncatedObject k (R.app (op ⦋0⦌) x) :=
    .of_fullSubcategory (isTruncatedObject_val _)
  have h₁ := isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso y x).hom) k
  have h₂ := isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences_of_homotopyInverse (hff y x)) k
  have h₃ := isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso
      (rightMappingSpaceIso (R.app (op ⦋0⦌) y) (R.app (op ⦋0⦌) x)).hom) k
  exact (h₁.trans (h₂.trans h₃.symm)).2 (hRx _)

open SSet.modelCategoryQuillen in
private theorem contractibleKan_of_forall_isFinal {A : SSet.{w}}
    (hx₀ : Nonempty (A _⦋0⦌))
    (hfin : ∀ x : A _⦋0⦌, LeanFormalizations.Quasicategories.IsFinal A x) :
    A.KanComplex ∧ trivialKanFibrations (stdSimplex.isTerminalObj₀.from A) := by
  obtain ⟨x₀⟩ := hx₀
  obtain ⟨hKanF, hFibF⟩ := fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk x₀, (stronglyFinal_iff_isFinal _).2 (hfin x₀)⟩
  let e : (fullSubcategory A (stronglyFinal A) : SSet.{w}) ≅ A :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := Subtype.val
        invFun := fun σ ↦ ⟨σ, fun _ ↦ (stronglyFinal_iff_isFinal _).2 (hfin _)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (by intros; rfl)
  let tIso : (Δ[0] : SSet.{w}) ≅ (⊤_ SSet.{w}) :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  let arrIso : Arrow.mk (stdSimplex.isTerminalObj₀.from A) ≅
      Arrow.mk (terminal.from (fullSubcategory A (stronglyFinal A) : SSet.{w})) :=
    Arrow.isoMk e.symm tIso (terminalIsTerminal.hom_ext _ _)
  exact ⟨HomotopicalAlgebra.isFibrant_of_fibration e.inv,
    (trivialKanFibrations.arrow_mk_iso_iff arrIso).2 hFibF⟩

open SSet.modelCategoryQuillen in
private theorem quasicategory_and_kanComplex_of_trivialKanFibrations_toPoint {A : SSet.{w}}
    (h : trivialKanFibrations (stdSimplex.isTerminalObj₀.from A)) :
    A.KanComplex ∧ A.Quasicategory := by
  let tIso : (⊤_ SSet.{w}) ≅ (Δ[0] : SSet.{w}) :=
    terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
  let arrIso : Arrow.mk (terminal.from A) ≅ Arrow.mk (stdSimplex.isTerminalObj₀.from A) :=
    Arrow.isoMk (Iso.refl A) tIso (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hterm : trivialKanFibrations (terminal.from A) :=
    (trivialKanFibrations.arrow_mk_iso_iff arrIso).2 h
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hterm
  have hKan : A.KanComplex := by
    change HomotopicalAlgebra.Fibration (terminal.from A)
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro B C j hj
    exact hterm j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj)
  exact ⟨hKan, inferInstance⟩

end Helpers

/-! ### `(-2)`-truncated objects and presheaves -/

/-- If an ∞-category `C` has a final object, then `τ≤-2 C` is a contractible Kan complex whose
unique map to `Δ[0]` is a trivial Kan fibration. -/
theorem contractibleKan_truncatedObjects_neg_two {C : SSet.{w}} [C.Quasicategory]
    (hC : ∃ t : C _⦋0⦌, LeanFormalizations.Quasicategories.IsFinal C t) :
    (truncatedObjects (-2) C).toSSet.KanComplex ∧
      trivialKanFibrations (stdSimplex.isTerminalObj₀.from (truncatedObjects (-2) C).toSSet) := by
  let : (truncatedObjects (-2) C).toSSet.Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨t, ht⟩ := hC
  refine contractibleKan_of_forall_isFinal
    ⟨⟨t, (mem_fullSubcategory_obj_zero _ _).2 ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)⟩⟩
    fun x ↦ (isTruncatedObject_neg_two_iff_isFinal x).1
      (.of_fullSubcategory (isTruncatedObject_val x))

/-- If an ∞-category `C` has a final object, then the unique map `τ≤-2 C ⟶ Δ[0]` is a
categorical equivalence. -/
theorem categoricalEquivalences_from_truncatedObjects_neg_two {C : SSet.{w}} [C.Quasicategory]
    (hC : ∃ t : C _⦋0⦌, LeanFormalizations.Quasicategories.IsFinal C t) :
    categoricalEquivalences (stdSimplex.isTerminalObj₀.from (truncatedObjects (-2) C).toSSet) := by
  have h := (contractibleKan_truncatedObjects_neg_two hC).2
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact categoricalEquivalence_of_rlp_monomorphisms h

private theorem isNegOneTopos_iff_topLoc {X : SSet.{max (u + 1) v}} :
    IsNegOneTopos.{u, v} X ↔ ∃ C : SSet.{u}, C.Quasicategory ∧
      ∃ (L : (truncatedObjects (-2) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶ X)
        (R : _) (κ : Cardinal.{u}), IsTopLocNegOne L R κ :=
  ⟨fun ⟨C, hC, L, R, h₁, h₂, h₃, κ, h₄⟩ ↦ ⟨C, hC, L, R, κ, h₁, h₂, h₃, h₄⟩,
    fun ⟨C, hC, L, R, κ, h₁, h₂, h₃, h₄⟩ ↦ ⟨C, hC, L, R, h₁, h₂, h₃, κ, h₄⟩⟩

private theorem isInfinityTopos_presheaves_negOne (C : SSet.{u}) [hC : C.Quasicategory] :
    IsInfinityTopos.{u, v} (PresheafAmbient.presheaves.{u, v} C) := by
  have h := AreHomotopic.refl (𝟙 (PresheafAmbient.presheaves.{u, v} C) ≫ 𝟙 _)
  rw [Category.comp_id] at h
  refine ⟨C, hC, 𝟙 _, 𝟙 _, isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (by rwa [Category.comp_id]) (by rwa [Category.comp_id]),
    isFullyFaithful_of_categoricalEquivalences_negOne (categoricalEquivalences.of_isIso _),
    isLeftExact_of_categoricalEquivalences_negOne (categoricalEquivalences.of_isIso _),
    Cardinal.aleph0, inferInstance, inferInstance, Cardinal.isRegular_aleph0,
    fun _ p ↦ PresheafAmbient.exists_colimitDiagram_presheaves_of_small C p, fun {K} _ _ c hc ↦ ?_⟩
  exact (congrArg (IsColimitDiagram (K := K))
    ((congrArg (c ≫ ·) (Category.comp_id _)).trans (Category.comp_id c))).mpr hc

/-! ### Basic properties of `(-1)`-topoi -/

section Properties

variable {X Y : SSet.{max (u + 1) v}}

/-- A `(-1)`-topos is an ∞-category. -/
theorem IsNegOneTopos.quasicategory (h : IsNegOneTopos.{u, v} X) : X.Quasicategory := by
  obtain ⟨_, _, _, _, _, _, h, _⟩ := h
  exact h.2.1

/-- **Invariance.** An ∞-category which is equivalent to a `(-1)`-topos is a `(-1)`-topos. -/
theorem IsNegOneTopos.of_categoricalEquivalences [Y.Quasicategory] (h : IsNegOneTopos.{u, v} X)
    {e : X ⟶ Y} (he : categoricalEquivalences e) : IsNegOneTopos.{u, v} Y := by
  obtain ⟨C, hC, _, _, κ, h⟩ := isNegOneTopos_iff_topLoc.1 h
  obtain ⟨L, R, h'⟩ := h.comp_equivalence he
  exact isNegOneTopos_iff_topLoc.2 ⟨C, hC, L, R, κ, h'⟩

/-- Equivalent ∞-categories are `(-1)`-topoi together. -/
theorem isNegOneTopos_iff_of_categoricalEquivalences [X.Quasicategory] [Y.Quasicategory]
    {e : X ⟶ Y} (he : categoricalEquivalences e) :
    IsNegOneTopos.{u, v} X ↔ IsNegOneTopos.{u, v} Y := by
  obtain ⟨s, hs, -⟩ := exists_homotopyInverse_negOne he
  exact ⟨fun h ↦ h.of_categoricalEquivalences he, fun h ↦ h.of_categoricalEquivalences hs⟩

/-- A `(-1)`-topos has finite limits. -/
theorem IsNegOneTopos.admitsFiniteColimits_op (h : IsNegOneTopos.{u, v} X) :
    AdmitsFiniteColimits X.op := by
  obtain ⟨C, _, _, _, _, h⟩ := isNegOneTopos_iff_topLoc.1 h
  exact h.admitsFiniteColimits_op (admitsFiniteColimits_op_truncatedObjects
    (PresheafAmbient.admitsFiniteColimits_op_presheaves C) _)

/-- Every object of a `(-1)`-topos is `(-2)`-truncated. -/
theorem IsNegOneTopos.isTruncatedObject (h : IsNegOneTopos.{u, v} X) (x : X _⦋0⦌) :
    IsTruncatedObject (-2) x := by
  obtain ⟨C, _, _, R, _, h⟩ := isNegOneTopos_iff_topLoc.1 h
  have : X.Quasicategory := h.lex.2.1
  exact isTruncatedObject_of_fullyFaithful_to_truncated h.ff x

/-- Every object of a `(-1)`-topos is final. -/
theorem IsNegOneTopos.isFinal (h : IsNegOneTopos.{u, v} X) (x : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsFinal X x := by
  have : X.Quasicategory := h.quasicategory
  exact (isTruncatedObject_neg_two_iff_isFinal x).1 (h.isTruncatedObject x)

/-- Every `(-1)`-topos has at least one object. -/
theorem IsNegOneTopos.nonempty (h : IsNegOneTopos.{u, v} X) : Nonempty (X _⦋0⦌) := by
  have : X.Quasicategory := h.quasicategory
  obtain ⟨t, _⟩ := exists_isFinal_of_admitsFiniteColimits_op' h.admitsFiniteColimits_op
  exact ⟨t⟩

/-- If `Y` is an `∞`-topos, then `τ≤-2 Y` is a `(-1)`-topos. -/
theorem IsInfinityTopos.isNegOneTopos_truncatedObjects (h : IsInfinityTopos.{u, v} Y) :
    IsNegOneTopos.{u, v} (truncatedObjects (-2) Y).toSSet := by
  obtain ⟨C, hC, L, R, h₁, h₂, h₃, κ, h₄⟩ := h
  obtain ⟨L', R', h'⟩ := IsTopLocNegOne.restrict ⟨h₁, h₂, h₃, h₄⟩
    (PresheafAmbient.admitsFiniteColimits_op_presheaves C) (-2)
    (PresheafAmbient.truncatedClosedUnderFilteredColimits C (-2) κ)
  exact isNegOneTopos_iff_topLoc.2 ⟨C, hC, L', R', κ, h'⟩

/-- If `Y` is an `n`-topos (`n : ℕ`), then `τ≤-2 Y` is a `(-1)`-topos. -/
theorem IsNTopos.isNegOneTopos_truncatedObjects {n : ℕ} (h : IsNTopos.{u, v} n Y) :
    IsNegOneTopos.{u, v} (truncatedObjects (-2) Y).toSSet := by
  obtain ⟨C, hC, L, R, h₁, h₂, h₃, κ, h₄⟩ := h
  have hP := PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C
  have hc (k : ℤ) : TruncatedClosedUnderFilteredColimits.{u} (PresheafAmbient.presheaves.{u, v} C)
      k κ := PresheafAmbient.truncatedClosedUnderFilteredColimits C k κ
  obtain ⟨L', R', h'⟩ := IsTopLocNegOne.restrict ⟨h₁, h₂, h₃, h₄⟩
    (admitsFiniteColimits_op_truncatedObjects hP _) (-2)
    (TruncatedClosedUnderFilteredColimits.restrict_truncatedObjects hP (hc _) (hc _)
      fun _ p ↦ PresheafAmbient.exists_colimitDiagram_presheaves_of_small C p)
  have e : (truncatedObjects (-2)
      (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet).toSSet ≅
      (truncatedObjects (-2) (PresheafAmbient.presheaves.{u, v} C)).toSSet :=
    truncatedObjectsTruncatedIso hP (by omega)
  have he : categoricalEquivalences e.inv := categoricalEquivalences.of_isIso e.inv
  let : (truncatedObjects (-2) (PresheafAmbient.presheaves.{u, v} C)).toSSet.Quasicategory :=
    fullSubcategory_quasicategory _
  let : (truncatedObjects (-2)
      (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet).toSSet.Quasicategory :=
    fullSubcategory_quasicategory _
  have : Y.Quasicategory := h₃.2.1
  let : (truncatedObjects (-2) Y).toSSet.Quasicategory := fullSubcategory_quasicategory _
  refine isNegOneTopos_iff_topLoc.2 ⟨C, hC, e.inv ≫ L', R' ≫ e.hom, κ,
    IsQuasicategoryLeftAdjoint.of_endpointIso h'.adj e.symm (Iso.refl _) (Category.comp_id _).symm
      (by simp),
    SimplicialMap.IsFullyFaithful.comp h'.ff
      (isFullyFaithful_of_categoricalEquivalences_negOne (categoricalEquivalences.of_isIso _)),
    IsKappaLeftExact.comp (isLeftExact_of_categoricalEquivalences_negOne he) h'.lex,
    inferInstance, inferInstance, h'.cont.3, fun {K} _ hK d ↦ ?_, fun {K} _ hK c hc' ↦ ?_⟩
  · obtain ⟨c, hc'', hcolim⟩ := h'.cont.exists_colimit hK (d ≫ e.inv)
    exact ⟨c ≫ e.hom, by rw [← Category.assoc, hc'', Category.assoc, e.inv_hom_id, Category.comp_id],
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence (.of_isIso e.hom) c).2 hcolim⟩
  · have h'' := h'.cont.preserves_colimit hK (c ≫ e.inv)
      ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence (.of_isIso e.inv) c).2 hc')
    have hassoc : ((c ≫ e.inv) ≫ L' ≫ R') ≫ e.hom = c ≫ (e.inv ≫ L') ≫ R' ≫ e.hom := by
      simp only [Category.assoc]
    exact (congrArg (IsColimitDiagram (K := K)) hassoc).mp
      ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence (.of_isIso e.hom) _).2 h'')

/-- The ∞-category `𝒫_{≤-2}(C)` of `(-2)`-truncated presheaves on a small ∞-category `C` is a
`(-1)`-topos. -/
theorem isNegOneTopos_truncatedPresheaves (C : SSet.{u}) [C.Quasicategory] :
    IsNegOneTopos.{u, v}
      (truncatedObjects (-2) (PresheafAmbient.presheaves.{u, v} C)).toSSet :=
  (isInfinityTopos_presheaves_negOne C).isNegOneTopos_truncatedObjects

/-! ### HTT Remark 6.4.1.4: Classification and uniqueness of `(-1)`-topoi -/

/-- **Existence (HTT Remark 6.4.1.4).** The final ∞-category `Δ[0]` is a `(-1)`-topos. -/
theorem isNegOneTopos_stdSimplex_zero :
    IsNegOneTopos.{u, v} (Δ[0] : SSet.{max (u + 1) v}) := by
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : (Δ[0] : SSet.{max (u + 1) v}).Quasicategory := quasicategory_stdSimplex 0
  have hfin := exists_isFinal_of_admitsFiniteColimits_op'
    (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} (Δ[0] : SSet.{u}))
  exact (isNegOneTopos_truncatedPresheaves.{u, v} (Δ[0] : SSet.{u})).of_categoricalEquivalences
    (categoricalEquivalences_from_truncatedObjects_neg_two hfin)

/-- The terminal simplicial set `⊤_ SSet` is a `(-1)`-topos. -/
theorem isNegOneTopos_terminal :
    IsNegOneTopos.{u, v} (⊤_ SSet.{max (u + 1) v}) := by
  let e : (Δ[0] : SSet.{max (u + 1) v}) ≅ (⊤_ SSet.{max (u + 1) v}) :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  let : (Δ[0] : SSet.{max (u + 1) v}).Quasicategory := quasicategory_stdSimplex 0
  let : (⊤_ SSet.{max (u + 1) v}).Quasicategory := by
    let : InnerFibration e.inv := (isCartesianFibration_of_isIso e.inv).innerFibration
    exact SSet.quasicategory_of_innerFibration e.inv
  exact isNegOneTopos_stdSimplex_zero.of_categoricalEquivalences
    (categoricalEquivalences.of_isIso e.hom)

/-- Every `(-1)`-topos is a Kan complex. -/
theorem IsNegOneTopos.kanComplex (h : IsNegOneTopos.{u, v} X) : X.KanComplex :=
  (contractibleKan_of_forall_isFinal h.nonempty h.isFinal).1

/-- For every `(-1)`-topos `X`, the unique map `X ⟶ Δ[0]` is a trivial Kan fibration. -/
theorem IsNegOneTopos.trivialKanFibrations_toPoint (h : IsNegOneTopos.{u, v} X) :
    trivialKanFibrations (stdSimplex.isTerminalObj₀.from X) :=
  (contractibleKan_of_forall_isFinal h.nonempty h.isFinal).2

/-- **HTT Remark 6.4.1.4.** Every `(-1)`-topos `X` is categorically equivalent to the final
∞-category `Δ[0]` via the unique map `X ⟶ Δ[0]`. -/
theorem IsNegOneTopos.categoricalEquivalences_toPoint (h : IsNegOneTopos.{u, v} X) :
    categoricalEquivalences (stdSimplex.isTerminalObj₀.from X) := by
  have htriv := h.trivialKanFibrations_toPoint
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  exact categoricalEquivalence_of_rlp_monomorphisms htriv

/-- **HTT Remark 6.4.1.4** (in the Book's `SimplicialMap.IsCategoricalEquivalence` predicate).
For every `(-1)`-topos `X`, the unique map `X ⟶ Δ[0]` is a categorical equivalence. -/
theorem IsNegOneTopos.isCategoricalEquivalence_toPoint (h : IsNegOneTopos.{u, v} X) :
    SimplicialMap.IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from X) :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    h.categoricalEquivalences_toPoint

/-- **Characterization of `(-1)`-topoi (HTT Remark 6.4.1.4).** A simplicial set `X` is a
`(-1)`-topos if and only if it is a quasicategory whose unique map `X ⟶ Δ[0]` is a categorical
equivalence. -/
theorem isNegOneTopos_iff_categoricalEquivalences_toPoint :
    IsNegOneTopos.{u, v} X ↔
      X.Quasicategory ∧ categoricalEquivalences (stdSimplex.isTerminalObj₀.from X) := by
  constructor
  · intro h
    exact ⟨h.quasicategory, h.categoricalEquivalences_toPoint⟩
  · rintro ⟨hQ, he⟩
    let : X.Quasicategory := hQ
    let : (Δ[0] : SSet.{max (u + 1) v}).Quasicategory := quasicategory_stdSimplex 0
    exact (isNegOneTopos_iff_of_categoricalEquivalences he).2 isNegOneTopos_stdSimplex_zero

/-- **Characterization of `(-1)`-topoi (HTT Remark 6.4.1.4)** in terms of
`SimplicialMap.IsCategoricalEquivalence`. -/
theorem isNegOneTopos_iff_isCategoricalEquivalence_toPoint :
    IsNegOneTopos.{u, v} X ↔
      X.Quasicategory ∧ SimplicialMap.IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from X) := by
  rw [isNegOneTopos_iff_categoricalEquivalences_toPoint,
    SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]

/-- **Characterization of `(-1)`-topoi as contractible Kan complexes.** A simplicial set `X` is a
`(-1)`-topos if and only if its unique map `X ⟶ Δ[0]` is a trivial Kan fibration. -/
theorem isNegOneTopos_iff_trivialKanFibrations_toPoint :
    IsNegOneTopos.{u, v} X ↔ trivialKanFibrations (stdSimplex.isTerminalObj₀.from X) := by
  constructor
  · exact IsNegOneTopos.trivialKanFibrations_toPoint
  · intro h
    have ⟨_, hQ⟩ := quasicategory_and_kanComplex_of_trivialKanFibrations_toPoint h
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
    exact isNegOneTopos_iff_categoricalEquivalences_toPoint.2
      ⟨hQ, categoricalEquivalence_of_rlp_monomorphisms h⟩

/-- A simplicial set `X` is a `(-1)`-topos if and only if it is nonempty and every object is
final. -/
theorem isNegOneTopos_iff_nonempty_and_forall_isFinal :
    IsNegOneTopos.{u, v} X ↔
      Nonempty (X _⦋0⦌) ∧ ∀ x : X _⦋0⦌, LeanFormalizations.Quasicategories.IsFinal X x :=
  ⟨fun h ↦ ⟨h.nonempty, h.isFinal⟩, fun ⟨hne, hfin⟩ ↦
    isNegOneTopos_iff_trivialKanFibrations_toPoint.2
      (contractibleKan_of_forall_isFinal hne hfin).2⟩

/-- **Uniqueness of `(-1)`-topoi (HTT Remark 6.4.1.4).** Every morphism between two `(-1)`-topoi
is a categorical equivalence. -/
theorem IsNegOneTopos.categoricalEquivalences_of_hom
    (hX : IsNegOneTopos.{u, v} X) (hY : IsNegOneTopos.{u, v} Y) (f : X ⟶ Y) :
    categoricalEquivalences f := by
  apply categoricalEquivalences.of_postcomp f (stdSimplex.isTerminalObj₀.from Y)
    hY.categoricalEquivalences_toPoint
  rw [stdSimplex.isTerminalObj₀.hom_ext (f ≫ stdSimplex.isTerminalObj₀.from Y)
    (stdSimplex.isTerminalObj₀.from X)]
  exact hX.categoricalEquivalences_toPoint

/-- **Uniqueness of `(-1)`-topoi (HTT Remark 6.4.1.4).** Any two `(-1)`-topoi are categorically
equivalent. -/
theorem IsNegOneTopos.exists_categoricalEquivalences
    (hX : IsNegOneTopos.{u, v} X) (hY : IsNegOneTopos.{u, v} Y) :
    ∃ e : X ⟶ Y, categoricalEquivalences e := by
  obtain ⟨y⟩ := hY.nonempty
  exact ⟨stdSimplex.isTerminalObj₀.from X ≫ SSet.const y, hX.categoricalEquivalences_of_hom hY _⟩

/-- **Uniqueness of `(-1)`-topoi (HTT Remark 6.4.1.4)** in terms of
`SimplicialMap.IsCategoricalEquivalence`. -/
theorem IsNegOneTopos.exists_isCategoricalEquivalence
    (hX : IsNegOneTopos.{u, v} X) (hY : IsNegOneTopos.{u, v} Y) :
    ∃ e : X ⟶ Y, SimplicialMap.IsCategoricalEquivalence e := by
  obtain ⟨e, he⟩ := hX.exists_categoricalEquivalences hY
  exact ⟨e, SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he⟩

/-- **Automatic accessibility for `n = -1` (HTT Remarks 6.4.1.2 & 6.4.1.4).** Every left exact
localization of `𝒫_{≤-2}(C)` is automatically a `(-1)`-topos without assuming accessibility. -/
theorem isNegOneTopos_of_leftExactLocalization {C : SSet.{u}} [C.Quasicategory]
    (L : (truncatedObjects (-2) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶ X)
    (R : X ⟶ (truncatedObjects (-2) (PresheafAmbient.presheaves.{u, v} C)).toSSet)
    (_hadj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) :
    IsNegOneTopos.{u, v} X := by
  have : X.Quasicategory := hL.2.1
  obtain ⟨t, ht⟩ := exists_isFinal_of_admitsFiniteColimits_op'
    (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C)
  let t' : (truncatedObjects (-2) (PresheafAmbient.presheaves.{u, v} C)).toSSet _⦋0⦌ :=
    ⟨t, (mem_fullSubcategory_obj_zero _ _).2 ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)⟩
  have hfin : ∀ x : X _⦋0⦌, LeanFormalizations.Quasicategories.IsFinal X x := fun x ↦
    (isTruncatedObject_neg_two_iff_isFinal x).1 (isTruncatedObject_of_fullyFaithful_to_truncated hR x)
  exact isNegOneTopos_iff_trivialKanFibrations_toPoint.2
    (contractibleKan_of_forall_isFinal ⟨L.app (op ⦋0⦌) t'⟩ hfin).2

/-- Equivalence between accessible and arbitrary left exact localizations of `𝒫_{≤-2}(C)`. -/
theorem isNegOneTopos_iff_exists_leftExactLocalization :
    IsNegOneTopos.{u, v} X ↔
      ∃ C : SSet.{u}, C.Quasicategory ∧
        ∃ (L : (truncatedObjects (-2) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶ X)
          (R : X ⟶ (truncatedObjects (-2) (PresheafAmbient.presheaves.{u, v} C)).toSSet),
          IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L := by
  constructor
  · rintro ⟨C, hC, L, R, hadj, hR, hL, -⟩
    exact ⟨C, hC, L, R, hadj, hR, hL⟩
  · rintro ⟨C, hC, L, R, hadj, hR, hL⟩
    exact isNegOneTopos_of_leftExactLocalization L R hadj hR hL

end Properties

end

end HigherToposTheory
