module

public import HigherToposTheory.Chapter6.GiraudLeftExactness
public import HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.LocalizationUniversalProperty
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# The universal property of presheaves among left exact functors

[HTT Proposition 6.2.3.20, April 2017, p. 594](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=612)
in the case of the trivial topology, where `Shv(C) = P(C)` and `L` is the identity.

Let `C` be a small ∞-category and `X` an ∞-category with small colimits. Write
`Fun^*(P(C), X)` for the full subcategory of `Fun(P(C), X)` spanned by the left exact
functors which preserve small colimits. Composition with the Yoneda embedding
`j : C → P(C)` gives
`J : Fun^*(P(C), X) → Fun(C, X)`.

* `PresheafAmbient.isFullyFaithful_leftExactYonedaRestriction`: `J` is fully faithful.
  This needs only small colimits in `X` (Theorem 5.1.5.6).
* `PresheafAmbient.mem_essImage_leftExactYonedaRestriction_iff`: if `C` admits finite
  limits and `X` satisfies the Giraud axioms used in Proposition 6.1.5.2, then a functor
  `f : C → X` is in the essential image of `J` exactly when `f` is left exact.
* `PresheafAmbient.isCategoricalEquivalence_leftExactYonedaCorestriction`: in that case
  `J` corestricts to an equivalence `Fun^*(P(C), X) ≃ Fun^{lex}(C, X)`.

In the printed statement `X` is an ∞-topos. The proof uses only the four properties of
`X` that Proposition 6.1.5.2 uses: small colimits, universality of small colimits,
disjoint coproducts and effective groupoid objects. These are hypotheses here, and every
∞-topos satisfies them (HTT Theorem 6.1.0.6).
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.PresheafAmbient

noncomputable section

open DisjointCoproductPullback

/-! ### Fully faithful maps -/

private theorem isFullyFaithful_comp {X Y Z : SSet.{v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hf hg ⊢
  intro x y
  let : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl) := hf x y
  let : IsIso (homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) :=
    hg _ _
  change IsIso (homotopyHomMap (f ≫ g) (x := x) (y := y) rfl rfl)
  rw [← homotopyHomMap_comp f g _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
  infer_instance

private theorem isFullyFaithful_of_comp {X Y Z : SSet.{v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hfg hg ⊢
  intro x y
  change IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl)
  let : IsIso (homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) :=
    hg _ _
  have h : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl ≫
      homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) := by
    rw [homotopyHomMap_comp f g _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
    exact hfg x y
  exact (isIso_comp_right_iff _ _).1 h

/-! ### Left exactness of the Yoneda embedding -/

private theorem quasicategory_yonedaSource (A : SSet.{u}) [A.Quasicategory] :
    (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A)).Quasicategory :=
  (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff _).2 inferInstance)

/-- If `C` admits finite limits, so does its lift to the common ambient universe. -/
theorem admitsFiniteColimits_op_yonedaSource {A : SSet.{u}} [A.Quasicategory]
    (hA : AdmitsFiniteColimits A.op) :
    AdmitsFiniteColimits (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A)).op :=
  admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun _ _ p ↦ by
    obtain ⟨r, hr, hl, -⟩ := exists_limitDiagram_yoneda_with_image hA p
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨r, hr⟩,
      (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hl

/-- The Yoneda embedding of a small ∞-category with finite limits preserves every finite
limit diagram. -/
theorem isLimitDiagram_yoneda {A : SSet.{u}} [A.Quasicategory] (hA : AdmitsFiniteColimits A.op)
    {K : SSet.{max (u + 1) w}} [K.Finite]
    {q : simplicialLeftCone K ⟶ ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A)}
    (hq : IsLimitDiagram q) : IsLimitDiagram (q ≫ yoneda.{u, w} A) := by
  let := quasicategory_yonedaSource.{u, w} A
  obtain ⟨r, hr, hl, hy⟩ := exists_limitDiagram_yoneda_with_image (K := K) hA
    (simplicialLeftConeDiagram.app K ≫ q)
  have h : AreHomotopic r q :=
    areHomotopic_of_isLimitDiagram_of_areHomotopic_base hl hq (hr ▸ AreHomotopic.refl _)
  exact (isLimitDiagram_iff_of_areHomotopic (h.comp_right _)).1 hy

/-- The Yoneda embedding of a small ∞-category with finite limits is left exact. -/
theorem isLeftExact_yoneda {A : SSet.{u}} [A.Quasicategory] (hA : AdmitsFiniteColimits A.op) :
    IsLeftExact (yoneda.{u, w} A) := by
  let := quasicategory_yonedaSource.{u, w} A
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams (admitsFiniteColimits_op_yonedaSource hA)]
  intro K _ q hq
  exact isLimitDiagram_yoneda hA hq

/-- Composition with the Yoneda embedding preserves left exactness. -/
theorem isLeftExact_yoneda_comp {A : SSet.{u}} [A.Quasicategory] (hA : AdmitsFiniteColimits A.op)
    {X : SSet.{max (u + 1) w}} [X.Quasicategory] {F : presheaves.{u, w} A ⟶ X}
    (hF : IsLeftExact F) : IsLeftExact (yoneda.{u, w} A ≫ F) := by
  let := quasicategory_yonedaSource.{u, w} A
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams (admitsFiniteColimits_op_yonedaSource hA)]
  intro K hK q hq
  rw [← Category.assoc]
  exact hF.isLimitDiagram_postcomp hK (isLimitDiagram_yoneda hA hq)

private theorem isLeftExact_of_areHomotopic {B X : SSet.{v}} [B.Quasicategory] [X.Quasicategory]
    (hB : AdmitsFiniteColimits B.op) {f g : B ⟶ X} (h : AreHomotopic f g) (hf : IsLeftExact f) :
    IsLeftExact g := by
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hB] at hf ⊢
  exact fun K _ q hq ↦ (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).1 (hf K q hq)

/-! ### The functor `J` -/

/-- `Fun^*(B, X)`: the full subcategory of `Fun(B, X)` spanned by the left exact functors
which preserve colimits of `u`-small shape. For `B = P(C)` or `B = Shv(C)` these are the
functors of HTT Definition 6.3.1.10 appearing in Proposition 6.2.3.20. -/
def leftExactColimitFunctors (B X : SSet.{v}) : ((ihom B).obj X).Subcomplex :=
  fullSubcategory _ fun x ↦
    PreservesSmallColimits.{u} ((functionSpaceVertexEquiv _ _).symm (HomotopyCategory.objEquiv x)) ∧
      IsLeftExact ((functionSpaceVertexEquiv _ _).symm (HomotopyCategory.objEquiv x))

/-- The full subcategory of `Fun(B, X)` spanned by the left exact functors. -/
def leftExactFunctors (B X : SSet.{v}) : ((ihom B).obj X).Subcomplex :=
  fullSubcategory _ fun x ↦ IsLeftExact ((functionSpaceVertexEquiv _ _).symm (HomotopyCategory.objEquiv x))

theorem mem_leftExactColimitFunctors_iff (B X : SSet.{v}) (F : B ⟶ X) :
    functionSpaceVertexEquiv _ _ F ∈ (leftExactColimitFunctors.{u} B X).obj (op ⦋0⦌) ↔
      PreservesSmallColimits.{u} F ∧ IsLeftExact F := by
  rw [leftExactColimitFunctors, mem_fullSubcategory_obj_zero]
  change PreservesSmallColimits.{u} ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ F)) ∧
    IsLeftExact ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ F)) ↔ _
  rw [Equiv.symm_apply_apply]

theorem mem_leftExactFunctors_iff (B X : SSet.{v}) (f : B ⟶ X) :
    functionSpaceVertexEquiv _ _ f ∈ (leftExactFunctors B X).obj (op ⦋0⦌) ↔ IsLeftExact f := by
  rw [leftExactFunctors, mem_fullSubcategory_obj_zero]
  change IsLeftExact ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ f)) ↔ _
  rw [Equiv.symm_apply_apply]

/-- The printed functor `J : Fun^*(P(C), X) → Fun(C, X)`, composition with the Yoneda
embedding. -/
def leftExactYonedaRestriction (A : SSet.{u}) (X : SSet.{max (u + 1) w}) :
    (leftExactColimitFunctors.{u} (presheaves.{u, w} A) X : SSet.{max (u + 1) w}) ⟶
      (ihom (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A))).obj X :=
  (leftExactColimitFunctors.{u} (presheaves.{u, w} A) X).ι ≫ (pre (yoneda.{u, w} A)).app X

/-- On vertices, `J` is literal precomposition with the Yoneda embedding. -/
theorem leftExactYonedaRestriction_vertex (A : SSet.{u}) (X : SSet.{max (u + 1) w})
    (x : (leftExactColimitFunctors.{u} (presheaves.{u, w} A) X : SSet.{max (u + 1) w}) _⦋0⦌) :
    (leftExactYonedaRestriction A X).app (op ⦋0⦌) x =
      functionSpaceVertexEquiv _ _ (yoneda.{u, w} A ≫ (functionSpaceVertexEquiv _ _).symm x.val) := by
  rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
  rfl

/-- The inclusion of `Fun^*(P(C), X)` into the colimit-preserving functors. -/
private def toColimitPreserving (A : SSet.{u}) (X : SSet.{max (u + 1) w}) :
    (leftExactColimitFunctors.{u} (presheaves.{u, w} A) X : SSet.{max (u + 1) w}) ⟶
      (colimitPreservingFunctors.{u, w} A X : SSet.{max (u + 1) w}) :=
  Subcomplex.lift (leftExactColimitFunctors.{u} (presheaves.{u, w} A) X).ι
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      ((mem_fullSubcategory_obj_zero _ _).1 x.property).1)

private theorem toColimitPreserving_ι (A : SSet.{u}) (X : SSet.{max (u + 1) w}) :
    toColimitPreserving A X ≫ (colimitPreservingFunctors.{u, w} A X).ι =
      (leftExactColimitFunctors.{u} (presheaves.{u, w} A) X).ι :=
  Subcomplex.lift_ι _ _

private theorem leftExactYonedaRestriction_eq (A : SSet.{u}) (X : SSet.{max (u + 1) w}) :
    leftExactYonedaRestriction A X = toColimitPreserving A X ≫ yonedaRestriction A X := by
  unfold yonedaRestriction
  rw [← Category.assoc, toColimitPreserving_ι]
  rfl

/-- **HTT Proposition 6.2.3.20**, full faithfulness, for the trivial topology. Composition with
the Yoneda embedding is fully faithful on left exact small-colimit-preserving functors. Only
small colimits in `X` are used. -/
theorem isFullyFaithful_leftExactYonedaRestriction (A : SSet.{u})
    {X : SSet.{max (u + 1) w}} [X.Quasicategory] (hX : AdmitsSmallColimits.{u} X) :
    SimplicialMap.IsFullyFaithful (leftExactYonedaRestriction A X) := by
  let : (functorSimplicialSet (presheaves.{u, w} A) X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  rw [leftExactYonedaRestriction_eq]
  refine isFullyFaithful_comp ?_ ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_yonedaRestriction A hX))).1
  apply isFullyFaithful_of_comp (g := (colimitPreservingFunctors.{u, w} A X).ι)
  · rw [toColimitPreserving_ι]
    exact isFullyFaithful_fullSubcategory_ι _
  · exact isFullyFaithful_fullSubcategory_ι _

/-- **HTT Proposition 6.2.3.20**, essential image, for the trivial topology. If `C` admits
finite limits and `X` satisfies the Giraud axioms, then `f : C → X` is in the essential image
of `J` exactly when `f` is left exact. -/
theorem mem_essImage_leftExactYonedaRestriction_iff {A : SSet.{u}} [A.Quasicategory]
    (hA : AdmitsFiniteColimits A.op) {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (f : ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ X) :
    (mapHomotopyCategory (leftExactYonedaRestriction A X)).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f)) ↔ IsLeftExact f := by
  let := quasicategory_yonedaSource.{u, w} A
  have hA' := admitsFiniteColimits_op_yonedaSource.{u, w} hA
  constructor
  · rintro ⟨G, ⟨e⟩⟩
    induction G using HomotopyCategory.rec with
    | mk x =>
      let F := (functionSpaceVertexEquiv _ _).symm x.val
      have hF : IsLeftExact F := ((mem_fullSubcategory_obj_zero _ _).1 x.property).2
      have hJ : (mapHomotopyCategory (leftExactYonedaRestriction A X)).obj (HomotopyCategory.mk x) =
          HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (yoneda.{u, w} A ≫ F)) := by
        rw [mapHomotopyCategory_obj_mk, leftExactYonedaRestriction_vertex]
      have h : AreHomotopic (yoneda.{u, w} A ≫ F) f :=
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound ⟨eqToIso hJ.symm ≪≫ e⟩)
      exact isLeftExact_of_areHomotopic hA' h (isLeftExact_yoneda_comp hA hF)
  · intro hf
    have hEq := (SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences_yonedaRestriction A hColX))
    obtain ⟨G, ⟨e⟩⟩ := hEq.2.mem_essImage (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f))
    induction G using HomotopyCategory.rec with
    | mk x =>
      let F := (functionSpaceVertexEquiv _ _).symm x.val
      have hF : PreservesSmallColimits.{u} F := (mem_fullSubcategory_obj_zero _ _).1 x.property
      have hR : (mapHomotopyCategory (yonedaRestriction A X)).obj (HomotopyCategory.mk x) =
          HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (yoneda.{u, w} A ≫ F)) := by
        rw [mapHomotopyCategory_obj_mk]
        unfold yonedaRestriction
        change HomotopyCategory.mk (((pre (yoneda.{u, w} A)).app X).app (op ⦋0⦌) x.val) = _
        rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
      have h : AreHomotopic (yoneda.{u, w} A ≫ F) f :=
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound ⟨eqToIso hR.symm ≪≫ e⟩)
      have hYF : IsLeftExact (yoneda.{u, w} A ≫ F) := isLeftExact_of_areHomotopic hA' h.symm hf
      have hLex : IsLeftExact F :=
        isLeftExact_of_yoneda_giraud hA hColX hUnivX hDisX hEffX F hF hYF
      let y : (leftExactColimitFunctors.{u} (presheaves.{u, w} A) X : SSet.{max (u + 1) w}) _⦋0⦌ :=
        ⟨x.val, (mem_fullSubcategory_obj_zero _ _).2 ⟨hF, hLex⟩⟩
      have hJ : (mapHomotopyCategory (leftExactYonedaRestriction A X)).obj (HomotopyCategory.mk y) =
          (mapHomotopyCategory (yonedaRestriction A X)).obj (HomotopyCategory.mk x) := by
        rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, leftExactYonedaRestriction_eq]
        rfl
      exact ⟨HomotopyCategory.mk y, ⟨eqToIso hJ ≪≫ e⟩⟩

/-- `J` lands in the left exact functors when `C` admits finite limits. -/
def leftExactYonedaCorestriction {A : SSet.{u}} [A.Quasicategory] (hA : AdmitsFiniteColimits A.op)
    (X : SSet.{max (u + 1) w}) [X.Quasicategory] :
    (leftExactColimitFunctors.{u} (presheaves.{u, w} A) X : SSet.{max (u + 1) w}) ⟶
      (leftExactFunctors (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A)) X :
        SSet.{max (u + 1) w}) :=
  Subcomplex.lift (leftExactYonedaRestriction A X)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      rw [leftExactYonedaRestriction_vertex]
      change IsLeftExact ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ _))
      rw [Equiv.symm_apply_apply]
      exact isLeftExact_yoneda_comp hA ((mem_fullSubcategory_obj_zero _ _).1 x.property).2)

@[reassoc (attr := simp)]
theorem leftExactYonedaCorestriction_ι {A : SSet.{u}} [A.Quasicategory]
    (hA : AdmitsFiniteColimits A.op) (X : SSet.{max (u + 1) w}) [X.Quasicategory] :
    leftExactYonedaCorestriction hA X ≫ (leftExactFunctors _ X).ι = leftExactYonedaRestriction A X :=
  Subcomplex.lift_ι _ _

/-- **HTT Proposition 6.2.3.20** for the trivial topology, as an equivalence. If `C` admits
finite limits and `X` satisfies the Giraud axioms, composition with the Yoneda embedding is an
equivalence `Fun^*(P(C), X) ≃ Fun^{lex}(C, X)`. -/
theorem isCategoricalEquivalence_leftExactYonedaCorestriction {A : SSet.{u}} [A.Quasicategory]
    (hA : AdmitsFiniteColimits A.op) {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U) :
    SimplicialMap.IsCategoricalEquivalence (leftExactYonedaCorestriction.{u, w} hA X) := by
  let := quasicategory_yonedaSource.{u, w} A
  let : (functorSimplicialSet (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A)) X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let i := (leftExactFunctors (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A)) X).ι
  have hi : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι _
  refine (SimplicialMap.isGeometricEquivalence_iff _).2
    ⟨isFullyFaithful_of_comp (g := i) ?_ hi, ⟨fun z ↦ ?_⟩⟩
  · rw [leftExactYonedaCorestriction_ι]
    exact isFullyFaithful_leftExactYonedaRestriction A hColX
  · obtain ⟨ff⟩ := hi.ordinary
    induction z using HomotopyCategory.rec with
    | mk b =>
      let f := (functionSpaceVertexEquiv _ _).symm b.val
      have hf : IsLeftExact f := (mem_fullSubcategory_obj_zero _ _).1 b.property
      have hb : i.app (op ⦋0⦌) b = functionSpaceVertexEquiv _ _ f := (Equiv.apply_symm_apply _ _).symm
      obtain ⟨G, ⟨e⟩⟩ := (mem_essImage_leftExactYonedaRestriction_iff hA hColX hUnivX hDisX hEffX f).2 hf
      induction G using HomotopyCategory.rec with
      | mk y =>
        have hc : (mapHomotopyCategory i).obj
            ((mapHomotopyCategory (leftExactYonedaCorestriction hA X)).obj (HomotopyCategory.mk y)) =
            (mapHomotopyCategory (leftExactYonedaRestriction A X)).obj (HomotopyCategory.mk y) := by
          rfl
        have hz : HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f) =
            (mapHomotopyCategory i).obj (HomotopyCategory.mk b) := by
          rw [mapHomotopyCategory_obj_mk, hb]
        exact ⟨_, ⟨ff.preimageIso (eqToIso hc ≪≫ e ≪≫ eqToIso hz)⟩⟩

/-! ### An arbitrary topology

In the printed proof `J` factors as `J'' ∘ J'`, where `J' : Fun^*(Shv(C), X) → Fun^*(P(C), X)`
is composition with the sheafification `L` and `J''` is the case above. Full faithfulness uses
only that `Shv(C)` is a full subcategory of `P(C)` with a left adjoint `L` to the inclusion.
It is therefore stated for every such reflective subcategory. -/

section Topology

variable {A : SSet.{u}} {S : SSet.{max (u + 1) w}}

/-- The printed functor `J : Fun^*(Shv(C), X) → Fun(C, X)`, `F ↦ F ∘ L ∘ j`, for a
reflection `L : P(C) → S`. -/
def sheafYonedaRestriction (L : presheaves.{u, w} A ⟶ S) (X : SSet.{max (u + 1) w}) :
    (leftExactColimitFunctors.{u} S X : SSet.{max (u + 1) w}) ⟶
      (ihom (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A))).obj X :=
  (leftExactColimitFunctors.{u} S X).ι ≫ (pre (yoneda.{u, w} A ≫ L)).app X

/-- On vertices, `J` is literal precomposition with `L ∘ j`. -/
theorem sheafYonedaRestriction_vertex (L : presheaves.{u, w} A ⟶ S) (X : SSet.{max (u + 1) w})
    (x : (leftExactColimitFunctors.{u} S X : SSet.{max (u + 1) w}) _⦋0⦌) :
    (sheafYonedaRestriction L X).app (op ⦋0⦌) x =
      functionSpaceVertexEquiv _ _ (yoneda.{u, w} A ≫ L ≫ (functionSpaceVertexEquiv _ _).symm x.val) := by
  rw [← Category.assoc, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
  rfl

/-- Composition with a left adjoint `L` carries `Fun^*(S, X)` into the small-colimit-preserving
functors out of `P(C)`. -/
private def sheafToColimitPreserving {L : presheaves.{u, w} A ⟶ S} {G : S ⟶ presheaves.{u, w} A}
    (hL : IsQuasicategoryLeftAdjoint L G) (X : SSet.{max (u + 1) w}) :
    (leftExactColimitFunctors.{u} S X : SSet.{max (u + 1) w}) ⟶
      (colimitPreservingFunctors.{u, w} A X : SSet.{max (u + 1) w}) :=
  Subcomplex.lift ((leftExactColimitFunctors.{u} S X).ι ≫ (pre L).app X)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      have hx : PreservesSmallColimits.{u} ((functionSpaceVertexEquiv _ _).symm x.val) :=
        ((mem_fullSubcategory_obj_zero _ _).1 x.property).1
      change PreservesSmallColimits.{u}
        ((functionSpaceVertexEquiv _ _).symm (((pre L).app X).app (op ⦋0⦌) x.val))
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv S X) x.val, functionSpaceVertexEquiv_pre,
        Equiv.symm_apply_apply]
      intro K _ q hq
      exact (congrArg (fun z : simplicialRightCone K ⟶ X ↦ IsColimitDiagram z)
        (Category.assoc q L _)).mp (hx _ (hL.isColimitDiagram_comp q hq)))

private theorem sheafToColimitPreserving_ι {L : presheaves.{u, w} A ⟶ S}
    {G : S ⟶ presheaves.{u, w} A} (hL : IsQuasicategoryLeftAdjoint L G) (X : SSet.{max (u + 1) w}) :
    sheafToColimitPreserving hL X ≫ (colimitPreservingFunctors.{u, w} A X).ι =
      (leftExactColimitFunctors.{u} S X).ι ≫ (pre L).app X :=
  Subcomplex.lift_ι _ _

private theorem sheafYonedaRestriction_eq {L : presheaves.{u, w} A ⟶ S}
    {G : S ⟶ presheaves.{u, w} A} (hL : IsQuasicategoryLeftAdjoint L G) (X : SSet.{max (u + 1) w}) :
    sheafYonedaRestriction L X = sheafToColimitPreserving hL X ≫ yonedaRestriction A X := by
  unfold yonedaRestriction
  rw [← Category.assoc, sheafToColimitPreserving_ι, sheafYonedaRestriction,
    MonoidalClosed.pre_map, NatTrans.comp_app, Category.assoc]

/-- **HTT Proposition 6.2.3.20**, full faithfulness. Let `L : P(C) → S` be left adjoint to a
fully faithful `G : S → P(C)`, for instance the sheafification for a Grothendieck topology on
`C`. Then `J : Fun^*(S, X) → Fun(C, X)`, `F ↦ F ∘ L ∘ j`, is fully faithful. -/
theorem isFullyFaithful_sheafYonedaRestriction [S.Quasicategory] {L : presheaves.{u, w} A ⟶ S}
    {G : S ⟶ presheaves.{u, w} A} (hL : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G) {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hX : AdmitsSmallColimits.{u} X) :
    SimplicialMap.IsFullyFaithful (sheafYonedaRestriction L X) := by
  have hLoc : IsLocalizationFunctor L := ⟨G, hL, hG⟩
  let : (functorSimplicialSet (presheaves.{u, w} A) X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  rw [sheafYonedaRestriction_eq hL]
  refine isFullyFaithful_comp ?_ ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_yonedaRestriction A hX))).1
  apply isFullyFaithful_of_comp (g := (colimitPreservingFunctors.{u, w} A X).ι)
  · rw [sheafToColimitPreserving_ι]
    exact isFullyFaithful_comp (isFullyFaithful_fullSubcategory_ι _)
      (hLoc.precomposition_isFullyFaithful X)
  · exact isFullyFaithful_fullSubcategory_ι _

/-- **HTT Proposition 6.2.3.20**, essential image, reduced to the input of Lemma 6.2.3.19.
Let `C` admit finite limits, let `X` satisfy the Giraud axioms, and let the reflection
`L : P(C) → S` be left exact. Let `Q` be a condition on functors `C → X` which is invariant
under equivalence; in the printed statement `Q` is condition (2). The printed proof uses
Lemma 6.2.3.19 in the form `hReflect`: a left exact small-colimit-preserving
`u^* : P(C) → X` is in the essential image of `J'` exactly when `Q (u^* ∘ j)`. Then `f` is in
the essential image of `J` exactly when `f` is left exact and satisfies `Q`. -/
theorem mem_essImage_sheafYonedaRestriction_iff [A.Quasicategory] (hA : AdmitsFiniteColimits A.op)
    [S.Quasicategory] {L : presheaves.{u, w} A ⟶ S} {G : S ⟶ presheaves.{u, w} A}
    (hL : IsQuasicategoryLeftAdjoint L G) (hLex : IsLeftExact L)
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (Q : (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ X) → Prop)
    (hQ : ∀ {f g}, AreHomotopic f g → Q f → Q g)
    (hReflect : ∀ F : presheaves.{u, w} A ⟶ X, PreservesSmallColimits.{u} F → IsLeftExact F →
      ((∃ F' : S ⟶ X, PreservesSmallColimits.{u} F' ∧ IsLeftExact F' ∧ AreHomotopic (L ≫ F') F) ↔
        Q (yoneda.{u, w} A ≫ F)))
    (f : ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ X) :
    (mapHomotopyCategory (sheafYonedaRestriction L X)).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f)) ↔ IsLeftExact f ∧ Q f := by
  let := quasicategory_yonedaSource.{u, w} A
  have hA' := admitsFiniteColimits_op_yonedaSource.{u, w} hA
  have hColL : PreservesSmallColimits.{u} L := fun q hq ↦ hL.isColimitDiagram_comp q hq
  constructor
  · rintro ⟨H, ⟨e⟩⟩
    induction H using HomotopyCategory.rec with
    | mk x =>
      let F' := (functionSpaceVertexEquiv _ _).symm x.val
      have hF' := (mem_fullSubcategory_obj_zero _ _).1 x.property
      have hcol : PreservesSmallColimits.{u} (L ≫ F') := fun {K} _ q hq ↦
        (congrArg (fun z : simplicialRightCone K ⟶ X ↦ IsColimitDiagram z)
          (Category.assoc q L F')).mp (hF'.1 _ (hColL q hq))
      have hlex : IsLeftExact (L ≫ F') := IsKappaLeftExact.comp hLex hF'.2
      have hJ : (mapHomotopyCategory (sheafYonedaRestriction L X)).obj (HomotopyCategory.mk x) =
          HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (yoneda.{u, w} A ≫ L ≫ F')) := by
        rw [mapHomotopyCategory_obj_mk, sheafYonedaRestriction_vertex]
      have h : AreHomotopic (yoneda.{u, w} A ≫ L ≫ F') f :=
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound ⟨eqToIso hJ.symm ≪≫ e⟩)
      exact ⟨isLeftExact_of_areHomotopic hA' h (isLeftExact_yoneda_comp hA hlex),
        hQ h ((hReflect _ hcol hlex).1 ⟨F', hF'.1, hF'.2, AreHomotopic.refl _⟩)⟩
  · rintro ⟨hf, hQf⟩
    obtain ⟨H, ⟨e⟩⟩ := (mem_essImage_leftExactYonedaRestriction_iff hA hColX hUnivX hDisX hEffX f).2 hf
    induction H using HomotopyCategory.rec with
    | mk x =>
      let F := (functionSpaceVertexEquiv _ _).symm x.val
      have hF := (mem_fullSubcategory_obj_zero _ _).1 x.property
      have hJ : (mapHomotopyCategory (leftExactYonedaRestriction A X)).obj (HomotopyCategory.mk x) =
          HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (yoneda.{u, w} A ≫ F)) := by
        rw [mapHomotopyCategory_obj_mk, leftExactYonedaRestriction_vertex]
      have h : AreHomotopic (yoneda.{u, w} A ≫ F) f :=
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound ⟨eqToIso hJ.symm ≪≫ e⟩)
      obtain ⟨F', hF'col, hF'lex, hLF⟩ := (hReflect F hF.1 hF.2).2 (hQ h.symm hQf)
      let y : (leftExactColimitFunctors.{u} S X : SSet.{max (u + 1) w}) _⦋0⦌ :=
        ⟨functionSpaceVertexEquiv _ _ F', (mem_leftExactColimitFunctors_iff S X F').2 ⟨hF'col, hF'lex⟩⟩
      have hJ' : (mapHomotopyCategory (sheafYonedaRestriction L X)).obj (HomotopyCategory.mk y) =
          HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (yoneda.{u, w} A ≫ L ≫ F')) := by
        rw [mapHomotopyCategory_obj_mk, sheafYonedaRestriction_vertex]
        change HomotopyCategory.mk (functionSpaceVertexEquiv _ _
          (yoneda.{u, w} A ≫ L ≫ (functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ F'))) = _
        rw [Equiv.symm_apply_apply]
      have h' : AreHomotopic (yoneda.{u, w} A ≫ L ≫ F') f := by
        rw [← Category.assoc]
        exact (hLF.comp_left (yoneda.{u, w} A)).trans h
      obtain ⟨e'⟩ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h' |> Quotient.exact
      exact ⟨HomotopyCategory.mk y, ⟨eqToIso hJ' ≪≫ e'⟩⟩

end Topology

end

end HigherToposTheory.PresheafAmbient
