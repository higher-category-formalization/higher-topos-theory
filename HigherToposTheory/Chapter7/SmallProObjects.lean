module

public import HigherToposTheory.Chapter5.SmallAccessibleIdempotentComplete
public import HigherToposTheory.Chapter5.ClassifiedRightExactness
public import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.SmallIdempotentCompletion
import HigherToposTheory.Chapter5.IndYonedaColimits
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.FilteredSpaceColimits
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Functors from a small ∞-category to spaces, and Pro-objects (HTT Remark 7.1.6.2)

Let `C` be a small ∞-category with finite limits. Remark 7.1.6.2 makes two assertions on functors
`f : C ⟶ spaces`.

**Left exactness.** `f` is left exact if and only if, as an object of `P(C.op)`, it belongs to
`Ind(C.op) = Pro(C).op`. This is `isIndObject_op_iff_isLeftExact`, and
`isIndObject_op_iff_preservesFiniteLimits` in terms of limit cones. For `κ`-small limits it is
`isIndObject_op_iff_isKappaLeftExact`, and `preimage_indObjects_op_eq_leftExactFunctorsToSpaces` is
the equality of full subcategories. The proof uses only the total space of the left fibration
classified by `f`, which is cofiltered in both cases.

**Accessibility.** The Remark says that every `f` is accessible. By HTT Definitions 5.3.4.5 and
5.4.2.5 an accessible functor has a source with small `κ`-filtered colimits for some `κ`, and such
an ∞-category is idempotent complete. Finite limits do not imply this
(`Examples/FiniteLimitsNotIdempotentComplete.lean`). Two corrections are proved here.

* `exists_isSmallKappaContinuous_spaces_iff_isIdempotentComplete`: for a small ∞-category `C`, a
  given functor `C ⟶ spaces` is accessible if and only if `C` is idempotent complete.
* `exists_regular_forall_isColimitDiagram_comp_of_small`: for every small ∞-category `C`, each
  functor out of `C` preserves, for some `τ`, all `τ`-filtered colimits which exist in `C`. Neither
  finite limits nor idempotent completeness is needed.

As elsewhere in the Book, finite limits in `C` are stated as finite colimits in `C.op`, and
`spaces.{u}` lives in the universe `u + 1`, so a small `C` is lifted by `SSet.uliftFunctor`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff IsKappaSmall)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Left exact functors to spaces -/

/-- Let `X` be an ∞-category whose opposite has `κ`-small colimits. A functor `G : X ⟶ spaces` is
`κ`-left exact if and only if the total space of the left fibration classified by `G` is
`κ`-cofiltered. This is the dual of HTT Remark 5.3.2.11. -/
theorem isKappaLeftExact_iff_isKappaCofiltered_pointedPullback {X : SSet.{u + 1}}
    {κ : Cardinal.{v}} (hX : IsKappaClosed X.op κ) (G : X ⟶ spaces.{u}) :
    IsKappaLeftExact G κ ↔ IsKappaCofiltered (pullback pointedSpacesProjection G) κ := by
  rw [isKappaLeftExact_iff_op, isKappaRightExact_iff_isKappaFiltered_classified hX]
  let O := SSet.opFunctor.{u + 1}
  have : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let U := universalRightFibrationOppositeIso.{u}
  have sq := ((IsPullback.of_hasPullback pointedSpacesProjection.{u} G).map O).flip
  refine isKappaFiltered_iff_of_iso (asIso (pullback.map _ _ (O.map G)
    (O.map pointedSpacesProjection) (𝟙 _) U.hom.left (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_) ≪≫
      sq.isoPullback.symm) κ
  rw [Category.comp_id]
  exact (Over.w U.hom).symm

/-- A colimit cone for the shape `J` in `C` gives one for every shape isomorphic to its lift. -/
private theorem exists_colimitDiagram_ulift {C J : SSet.{u}} [C.Quasicategory] {K : SSet.{u + 1}}
    (e : (SSet.uliftFunctor.{u + 1, u}).obj J ≅ K) (p : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
    (hC : ∀ q : J ⟶ C, ∃ c : simplicialRightCone J ⟶ C,
      simplicialRightConeDiagram.app J ≫ c = q ∧ IsColimitDiagram c) :
    ∃ c : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c := by
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  obtain ⟨c, hc, hcolim⟩ := hC (ff.preimage (e.hom ≫ p))
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, u + 1} c, ?_,
    ((isCofinal_of_isIso e.inv).isColimitDiagram_reindex_iff _).2
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c).2 hcolim)⟩
  have h : simplicialRightConeDiagram.app _ ≫ IndAmbient.liftCone.{u, u + 1} c = e.hom ≫ p :=
    (IndAmbient.liftCone_diagram.{u, u + 1} c).trans
      ((congrArg (SSet.uliftFunctor.{u + 1, u}).map hc).trans (ff.map_preimage _))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ IndAmbient.liftCone.{u, u + 1} c)
      (simplicialRightConeDiagram.naturality e.inv).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) h).trans (e.inv_hom_id_assoc p))))

/-- The lift of a `κ`-closed small ∞-category to the next universe is `κ`-closed. -/
theorem IsKappaClosed.uliftFunctor {C : SSet.{u}} {κ : Cardinal.{u}} (hC : IsKappaClosed C κ) :
    IsKappaClosed ((SSet.uliftFunctor.{u + 1, u}).obj C) κ := by
  have := hC.quasicategory
  refine ⟨(quasicategory_ulift_iff C).2 inferInstance, hC.isRegular, fun {K} hK p ↦ ?_⟩
  have : FunctorToTypes.Small.{u} K := small_simplicialSet_of_hasCardinalLT hK
  let e := IndAmbient.shrinkLiftIso.{u, u + 1} K
  have hJ : IsKappaSmall (FunctorToTypes.shrink.{u} K) κ := by
    rw [← LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff.{u, u + 1}]
    exact IsKappaSmall.of_mono hK e.hom
  obtain ⟨c, hc, hcolim⟩ := exists_colimitDiagram_ulift e p (hC.exists_colimitDiagram hJ)
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hc⟩, ?_⟩
  rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]

/-- The ∞-category `Fun(C, spaces)` is the ∞-category of presheaves on `C.op`. This is the
restriction along the canonical isomorphism of `C` with `C.op.op`. -/
@[expose] def functorsIsoPresheavesOp (C : SSet.{u}) :
    (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C)).obj spaces.{u} ≅ printedPresheaves C.op :=
  (internalHom.mapIso ((SSet.uliftFunctor.{u + 1, u}).mapIso
    (SSet.opFunctorCompOpFunctorIso.app C)).op).app spaces.{u}

/-- The presheaf on `C.op` given by a functor `f : C ⟶ spaces`. -/
abbrev presheafOpOfFunctor {C : SSet.{u}} (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u}) :
    (printedPresheaves C.op) _⦋0⦌ :=
  (functorsIsoPresheavesOp C).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ f)

private theorem iso_hom_app_inv_app {A B : SSet.{u}} (e : A ≅ B) {n : SimplexCategoryᵒᵖ}
    (x : B.obj n) : e.hom.app n (e.inv.app n x) = x :=
  ConcreteCategory.congr_hom (congr_app e.inv_hom_id n) x

/-- Every presheaf on `C.op` comes from a functor `C ⟶ spaces`. -/
theorem exists_presheafOpOfFunctor_eq {C : SSet.{u}} (F : (printedPresheaves C.op) _⦋0⦌) :
    ∃ f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u}, presheafOpOfFunctor f = F := by
  let e := functorsIsoPresheavesOp C
  refine ⟨(functionSpaceVertexEquiv _ _).symm (e.inv.app (op ⦋0⦌) F), ?_⟩
  rw [presheafOpOfFunctor, Equiv.apply_symm_apply]
  exact iso_hom_app_inv_app e F

/-- The functor on `L(C.op.op)` underlying the presheaf of `f` is `f` itself, up to the canonical
isomorphism of `C.op.op` with `C`. -/
theorem printedPresheafMap_presheafOpOfFunctor {C : SSet.{u}}
    (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u}) :
    printedPresheafMap C.op (presheafOpOfFunctor f) =
      (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctorCompOpFunctorIso.hom.app C) ≫ f := by
  apply (functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- **HTT Remark 7.1.6.2, second assertion, for `κ`-small limits.** Let `C` be a small ∞-category
with `κ`-small limits. A functor `f : C ⟶ spaces` is `κ`-left exact if and only if, as a presheaf
on `C.op`, it belongs to `Ind_κ(C.op)`. -/
theorem isIndObject_op_iff_isKappaLeftExact {C : SSet.{u}} {κ : Cardinal.{u}}
    (hC : IsKappaClosed C.op κ) (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u}) :
    IsIndObject C.op κ (presheafOpOfFunctor f) ↔ IsKappaLeftExact f κ := by
  have hX : IsKappaClosed ((SSet.uliftFunctor.{u + 1, u}).obj C).op κ := hC.uliftFunctor
  rw [isKappaLeftExact_iff_isKappaCofiltered_pointedPullback hX]
  let i := (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctorCompOpFunctorIso.hom.app C)
  exact isKappaFiltered_iff_of_iso (SSet.opFunctor.mapIso (asIso (pullback.map
    pointedSpacesProjection _ pointedSpacesProjection f (𝟙 _) i (𝟙 _) (by simp)
      ((Category.comp_id _).trans (printedPresheafMap_presheafOpOfFunctor f))))) κ

/-- The full subcategory of `Fun(C, spaces)` on the `κ`-left exact functors. -/
abbrev leftExactFunctorsToSpaces (C : SSet.{u}) (κ : Cardinal.{v}) :
    ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C)).obj spaces.{u}).Subcomplex :=
  fullSubcategory _ fun f ↦ IsKappaLeftExact
    ((functionSpaceVertexEquiv _ _).symm (HomotopyCategory.objEquiv f)) κ

private theorem preimage_fullSubcategory_eq {A B : SSet.{u}} (g : A ⟶ B)
    {P : ObjectProperty B.HomotopyCategory} {Q : ObjectProperty A.HomotopyCategory}
    (h : ∀ a : A _⦋0⦌, P (HomotopyCategory.mk (g.app (op ⦋0⦌) a)) ↔ Q (HomotopyCategory.mk a)) :
    (fullSubcategory B P).preimage g = fullSubcategory A Q := by
  ext d x
  refine forall_congr' fun v ↦ ?_
  rw [← h, NatTrans.naturality_apply]

/-- **HTT Remark 7.1.6.2, second assertion, for full subcategories.** Under the identification of
`Fun(C, spaces)` with the presheaves on `C.op`, the full subcategory of the `κ`-left exact functors
is `Ind_κ(C.op)`. -/
theorem preimage_indObjects_op_eq_leftExactFunctorsToSpaces {C : SSet.{u}} {κ : Cardinal.{u}}
    (hC : IsKappaClosed C.op κ) :
    (indObjects C.op κ).preimage (functorsIsoPresheavesOp C).hom =
      leftExactFunctorsToSpaces C κ := by
  refine preimage_fullSubcategory_eq _ fun a ↦ ?_
  have h := isIndObject_op_iff_isKappaLeftExact hC ((functionSpaceVertexEquiv _ _).symm a)
  rwa [presheafOpOfFunctor, Equiv.apply_symm_apply] at h

private theorem isKappaClosed_aleph0_iff_admitsFiniteColimits {C : SSet.{u}} [C.Quasicategory] :
    IsKappaClosed C Cardinal.aleph0.{v} ↔ AdmitsFiniteColimits C := by
  rw [admitsFiniteColimits_iff_exists_isInfinityColimit]
  exact ⟨fun h K hK p ↦ h.exists_colimit
      ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 hK) p,
    fun h ↦ ⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} hK p ↦
      have := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
      h K p⟩⟩

/-- **HTT Remark 7.1.6.2, second assertion.** Let `C` be a small ∞-category with finite limits. A
functor `f : C ⟶ spaces` is left exact if and only if, as a presheaf on `C.op`, it belongs to
`Ind(C.op)`. -/
theorem isIndObject_op_iff_isLeftExact {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u}) :
    IsIndObject C.op Cardinal.aleph0.{u} (presheafOpOfFunctor f) ↔ IsLeftExact f := by
  have : C.op.Quasicategory := quasicategory_op
  rw [isIndObject_op_iff_isKappaLeftExact (isKappaClosed_aleph0_iff_admitsFiniteColimits.2 hC),
    IsLeftExact, isKappaLeftExact_iff_op, isKappaLeftExact_iff_op,
    ← isKappaRightExact_lift_iff.{u + 1, u, u + 1} _ Cardinal.aleph0, Cardinal.lift_aleph0]

/-- **HTT Remark 7.1.6.2, second assertion, for limit cones.** Let `C` be a small ∞-category with
finite limits. A functor `f : C ⟶ spaces` belongs to `Ind(C.op)`, as a presheaf on `C.op`, if and
only if it carries the finite limit cones of `C` to limit cones. -/
theorem isIndObject_op_iff_preservesFiniteLimits {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u}) :
    IsIndObject C.op Cardinal.aleph0.{u} (presheafOpOfFunctor f) ↔
      ∀ (K : SSet.{u + 1}) [K.Finite]
        (q : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C),
        IsLimitDiagram q → IsLimitDiagram (q ≫ f) := by
  have : C.op.Quasicategory := quasicategory_op
  let X := (SSet.uliftFunctor.{u + 1, u}).obj C
  have : X.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have : X.op.Quasicategory := quasicategory_op
  have hX : IsKappaClosed X.op Cardinal.aleph0.{u} :=
    (isKappaClosed_aleph0_iff_admitsFiniteColimits.2 hC).uliftFunctor
  exact (isIndObject_op_iff_isLeftExact hC f).trans (isLeftExact_iff_preservesFiniteLimitDiagrams
    (isKappaClosed_aleph0_iff_admitsFiniteColimits.1 hX) f)

/-! ### Accessible functors on a small ∞-category -/

private theorem hasSmallFilteredColimits_spaces {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    HasSmallKappaFilteredColimits.{u + 1, u, u} spaces.{u} κ :=
  ⟨inferInstance, hκ, fun _ p ↦ exists_colimitDiagram_spaces p⟩

/-- For every small ∞-category `C` and every cardinal `μ` there is a regular cardinal `τ ≥ μ` such
that `C ⟶ Ind_τ(C)` is an idempotent completion. This is HTT Corollary 5.4.3.5 for some `τ`. -/
theorem exists_regular_isIdempotentCompletion_indYonedaEmbedding (C : SSet.{u}) [C.Quasicategory]
    (μ : Cardinal.{u}) : ∃ (τ : Cardinal.{u}) (hτ : τ.IsRegular), μ ≤ τ ∧
      IsIdempotentCompletion (indYonedaEmbedding C τ hτ) := by
  let c : Cardinal.{u} := max (max Cardinal.aleph0 μ) (max (Cardinal.mk C.N)
    (⨆ p : C _⦋0⦌ × C _⦋0⦌, Cardinal.mk (HigherToposTheory.rightMappingSpace p.1 p.2).N))
  have h₀ : Cardinal.aleph0 ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hκ := Cardinal.isRegular_succ h₀
  have h₁ : c < Order.succ c := Order.lt_succ c
  have h₂ : Order.succ c < Order.succ (Order.succ c) := Order.lt_succ _
  have hτ := Cardinal.isRegular_succ hκ.aleph0_le
  refine ⟨_, hτ, (((le_max_right _ _).trans (le_max_left _ _)).trans h₁.le).trans h₂.le,
    isIdempotentCompletion_indYonedaEmbedding hκ hτ (h₀.trans_lt h₁) h₂
      ((hasCardinalLT_iff_cardinal_mk_lt _ _).2
        ((((le_max_left _ _).trans (le_max_right _ _)).trans_lt h₁).trans h₂)) fun x y ↦
        ⟨_, rightMappingSpace_kanComplex x y, (hasCardinalLT_iff_cardinal_mk_lt _ _).2 ?_,
          ⟨Iso.refl _⟩⟩⟩
  exact ((le_ciSup (f := fun p : C _⦋0⦌ × C _⦋0⦌ ↦
    Cardinal.mk (HigherToposTheory.rightMappingSpace p.1 p.2).N) Cardinal.bddAbove_of_small
      (x, y)).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt h₁

/-- An idempotent completion of a small ∞-category preserves all small colimits which exist. -/
theorem IsIdempotentCompletion.isColimitDiagram_comp {C : SSet.{u}} [C.Quasicategory]
    {D : SSet.{u + 1}} [D.Quasicategory] {f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ D}
    (hf : IsIdempotentCompletion f) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    {c : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C} (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ f) := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  obtain ⟨τ, hτ, hKτ, hj⟩ := exists_regular_isIdempotentCompletion_indYonedaEmbedding C
    (Order.succ (Cardinal.mk (SSet.N (FunctorToTypes.shrink.{u} K))))
  have : (indObjects C τ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hK : IsKappaSmall K τ :=
    ((LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff.{u, u + 1} _ τ).2
      ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 (Order.succ_le_iff.1 hKτ))).of_mono
        (IndAmbient.shrinkLiftIso.{u, u + 1} K).inv
  obtain ⟨g, hg, hgf⟩ := hj.exists_comparison hf
  have h : IsColimitDiagram (c ≫ indYonedaEmbedding C τ hτ ≫ g) :=
    Category.assoc c _ g ▸ (isColimitDiagram_comp_iff_of_categoricalEquivalences hg _).2
      (isColimitDiagram_yoneda_indObjects_of_lift hτ (indYonedaEmbedding_ι C τ hτ) hK hc)
  exact (isColimitDiagram_iff_of_areHomotopic
    (((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgf).comp_left c)).1 h

/-- **HTT Remark 7.1.6.2, first assertion, for colimits which exist.** Let `C` be a small
∞-category and let `D` have small `κ`-filtered colimits for some regular cardinal `κ`. For every
functor `f : C ⟶ D` there is a regular cardinal `τ ≥ κ` such that `f` preserves all small
`τ`-filtered colimits which exist in `C`. No idempotent completeness is assumed. -/
theorem exists_regular_forall_isColimitDiagram_comp_of_small {C : SSet.{u}} [C.Quasicategory]
    {D : SSet.{u + 1}} {κ : Cardinal.{u}} (hD : HasSmallKappaFilteredColimits.{u + 1, u, u} D κ)
    (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ D) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ κ ≤ τ ∧ ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K],
      IsKappaFiltered K τ →
        ∀ c : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
          IsColimitDiagram c → IsColimitDiagram (c ≫ f) := by
  have : D.Quasicategory := hD.quasicategory
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  obtain ⟨τ, hτ, hκτ, hj⟩ := exists_regular_isIdempotentCompletion_indYonedaEmbedding C κ
  have : (indObjects C τ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hDτ : HasSmallKappaFilteredColimits.{u + 1, u, u} D τ :=
    ⟨hD.quasicategory, hτ, fun hK p ↦ hD.exists_colimit (hK.of_le hD.isRegular hκτ) p⟩
  obtain ⟨e, he, -⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    (categoricalEquivalences_toIndYonedaEssentialImage C τ hτ)
  obtain ⟨F, hF, hFkan⟩ := exists_isPointwiseLeftKan_indYonedaEssentialImage C hτ hDτ (e ≫ f)
  have hFcont := (isPointwiseLeftKan_indYonedaEssentialImage_iff_isSmallKappaContinuous C hτ F).1
    hFkan
  have hFf : AreHomotopic (indYonedaEmbedding C τ hτ ≫ F) f := by
    have h := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 he).comp_right f
    rwa [Category.id_comp, Category.assoc, ← hF, ← Category.assoc,
      toIndYonedaEssentialImage_ι] at h
  refine ⟨τ, hτ, hκτ, fun {K} _ hK c hc ↦ ?_⟩
  exact (isColimitDiagram_iff_of_areHomotopic (hFf.comp_left c)).1
    (Category.assoc c _ F ▸ hFcont.preserves_colimit hK _ (hj.isColimitDiagram_comp hc))

/-- **HTT Remark 7.1.6.2, first assertion, corrected, for general targets.** Let `C` be a small
∞-category and let `D` have small `κ`-filtered colimits for some regular cardinal `κ`, for example
let `D` be accessible. A functor `f : C ⟶ D` is accessible, that is, `C` has small `τ`-filtered
colimits and `f` preserves them for some regular cardinal `τ`, if and only if `C` is idempotent
complete. The condition does not depend on `f`. -/
theorem exists_isSmallKappaContinuous_iff_isIdempotentComplete {C : SSet.{u}} [C.Quasicategory]
    {D : SSet.{u + 1}} {κ : Cardinal.{u}} (hD : HasSmallKappaFilteredColimits.{u + 1, u, u} D κ)
    (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ D) :
    (∃ τ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} f τ) ↔ IsIdempotentComplete C :=
  ⟨fun ⟨_, h⟩ ↦ (isIdempotentComplete_ulift_iff C).1 h.domain.isIdempotentComplete, fun h ↦
    (exists_isSmallKappaContinuous_of_hasSmallKappaFilteredColimits h hD f).imp fun _ ↦ And.right⟩

/-- **HTT Remark 7.1.6.2, first assertion, corrected.** Let `C` be a small ∞-category. A functor
`f : C ⟶ spaces` is accessible if and only if `C` is idempotent complete. In particular every
functor `f : C ⟶ spaces` is accessible if `C` is idempotent complete, and no such functor is
accessible otherwise. -/
theorem exists_isSmallKappaContinuous_spaces_iff_isIdempotentComplete {C : SSet.{u}}
    [C.Quasicategory] (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u}) :
    (∃ τ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} f τ) ↔ IsIdempotentComplete C :=
  exists_isSmallKappaContinuous_iff_isIdempotentComplete (hasSmallFilteredColimits_spaces
    Cardinal.isRegular_aleph0) f

end

end HigherToposTheory
