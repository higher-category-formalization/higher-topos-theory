module

import all HigherToposTheory.Chapter5.YonedaValueUniverse
public import HigherToposTheory.Chapter5.YonedaValueUniverse
public import HigherToposTheory.Chapter5.PrintedYoneda
public import HigherToposTheory.Chapter5.PresentableAdjointFunctor.Comma
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import LeanFormalizations.Quasicategories.KappaRightExactUniverse
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import HigherToposTheory.Chapter5.RepresentableSliceComparison
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import all LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence
import all LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import HigherToposTheory.Chapter2.BifibrationOpposite
public import LeanFormalizations.Quasicategories.MappingSpaceTransport
import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Descending a point classifier to small spaces

The essential-image factorization is applied to the whole simplicial label,
which retains its action on every simplex after a change of base.
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.PresentableAdjointFunctor

/-- A diagram whose vertices lie in the essential image of a fully faithful
map descends as a diagram, with an equivalence on the whole original base. -/
theorem exists_homotopic_factor_of_essentialImage
    {B X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory] (b : B ⟶ Y) (j : X ⟶ Y)
    (hj : SimplicialMap.IsFullyFaithful j)
    (hb : ∀ x : B _⦋0⦌, essentialImageProperty j
      (SSet.HomotopyCategory.mk (b.app (op ⦋0⦌) x))) :
    ∃ a : B ⟶ X, AreHomotopic (a ≫ j) b := by
  let I := essentialImageSubcategory j
  let q := toEssentialImage j
  let r : B ⟶ I.toSSet :=
    Subcomplex.lift b (range_le_fullSubcategory_of_vertices _ b hb)
  have hq : categoricalEquivalences q :=
    (toEssentialImage_isCategoricalEquivalence j hj).categoricalEquivalences
  obtain ⟨k, _, hk⟩ := (categoricalEquivalences_iff_exists_inverse q).1 hq
  have h : AreHomotopic (k ≫ q) (𝟙 I.toSSet) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hk
  refine ⟨r ≫ k, ?_⟩
  have hr : r ≫ I.ι = b := Subcomplex.lift_ι _ _
  have hh := (h.comp_left r).comp_right I.ι
  have hqi : q ≫ I.ι = j := toEssentialImage_ι j
  rwa [Category.assoc, Category.assoc, hqi, Category.comp_id, hr] at hh


open LeanFormalizations.Quasicategories
  (leftFibrations leftAnodyneExtensions toKanHomotopyCategory factors_leftFibration_comparison
    categoricalEquivalences_of_leftFibrations_of_vertexFibers)

set_option backward.isDefEq.respectTransparency false in
/-- A covariant zigzag of left fibrations supplies actual comparison maps in
both directions over the same base. -/
theorem covariantZigzag_exists_comparison {S : SSet.{v}} {P Q : Over S}
    (h : LeftFibrationCovariantZigzag P Q) :
    (∃ f : P ⟶ Q, categoricalEquivalences f.left) ∧
      (∃ g : Q ⟶ P, categoricalEquivalences g.left) := by
  induction h with
  | refl => exact ⟨⟨𝟙 _, categoricalEquivalences.of_isIso _⟩, ⟨𝟙 _, categoricalEquivalences.of_isIso _⟩⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨⟨f, hf⟩, ⟨f', hf'⟩⟩ := ih₁
    obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ := ih₂
    exact ⟨⟨f ≫ g, categoricalEquivalences.comp_mem _ _ hf hg⟩,
      ⟨g' ≫ f', categoricalEquivalences.comp_mem _ _ hg' hf'⟩⟩
  | rel P Q h =>
    obtain ⟨hp, hq, f, hf⟩ := h
    have hFib (x : (Δ[0] : SSet.{v}) ⟶ S) :
        IsIso (toKanHomotopyCategory.map ((Over.pullback x).map f).left) :=
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
        ((covariantHEquivalences_iff_geometric_vertexFibres f hp hq).1 hf x)
    refine ⟨⟨f, categoricalEquivalences_of_leftFibrations_of_vertexFibers f hp hq hFib⟩, ?_⟩
    obtain ⟨M, a, p, _, hm, ha, ht⟩ := factors_leftFibration_comparison f hp hq hFib
    have ha' : leftFibrations (a.left ≫ M.hom) := a.w.symm ▸ hp
    have hA := LeanFormalizations.Quasicategories.categoricalEquivalence_of_leftAnodyne_between_leftFibrations
      ha ha' hm
    have sq₁ : CommSq (𝟙 P.left) a.left P.hom M.hom := ⟨by simpa only [Category.id_comp] using a.w.symm⟩
    obtain ⟨r⟩ := ((ha _ hp).sq_hasLift sq₁).exists_lift
    have hR : categoricalEquivalences r.l :=
      categoricalEquivalences.of_precomp a.left r.l hA
        (r.fac_left.symm ▸ categoricalEquivalences.of_isIso (𝟙 P.left))
    have sq₂ : CommSq (initial.to M.left) (initial.to Q.left) p.left (𝟙 Q.left) :=
      ⟨initial.hom_ext _ _⟩
    obtain ⟨s⟩ :=
      ((ht _ (MorphismProperty.monomorphisms.infer_property _)).sq_hasLift sq₂).exists_lift
    have hS : categoricalEquivalences s.l :=
      categoricalEquivalences.of_postcomp s.l p.left
        (SSet.categoricalEquivalence_of_rlp_monomorphisms ht)
        (s.fac_right.symm ▸ categoricalEquivalences.of_isIso (𝟙 Q.left))
    exact ⟨Over.homMk (s.l ≫ r.l) (by rw [Category.assoc, r.fac_right, ← p.w, ← Category.assoc,
      s.fac_right, Category.id_comp]), categoricalEquivalences.comp_mem _ _ hS hR⟩


abbrev ClassifierBaseLift := SSet.uliftFunctor.{u + 2, u + 1}

open LeanFormalizations.Quasicategories
  (leftMappingSpace leftMappingSpaceMap leftMappingSpaceHomEquiv leftMappingSpaceMap_homEquiv
    hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap
    quasicategory_ulift_iff fullyFaithfulSSetULift joinExtensions joinExtensionsProjection
    joinExtensionsRestrict joinExtensionsRestrict_projection)

set_option backward.isDefEq.respectTransparency false in
/-- Enlarging Kan values induces an isomorphism of the left mapping spaces.
The proof lifts all standard-simplex probes with their two restrictions. -/
theorem isIso_leftMappingSpaceMap_spacesValueUniverseLift
    (x y : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) _⦋0⦌) :
    IsIso (leftMappingSpaceMap spacesValueUniverseLift x y) := by
  let J := spacesValueUniverseLift.{u}
  let e := ClassifierBaseLift.mapIso (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u})
  let j := liftedSimplicialNerveMap kanValueUniverseLift.{u}
  have he : e.inv ≫ j = J := rfl
  let m := leftMappingSpaceMap J x y
  have h (d : SimplexCategoryᵒᵖ) : IsIso (m.app d) := by
    rcases d with ⟨⟨n⟩⟩
    apply (isIso_iff_bijective _).2
    let T := (Δ[n] : SSet.{u + 2})
    let l := LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 2}) T
    let r := LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 2}) T
    let a := SSet.const (X := (Δ[0] : SSet.{u + 2})) x
    let b := SSet.const (X := T) y
    let A := leftMappingSpaceHomEquiv T x y
    let B := leftMappingSpaceHomEquiv T (J.app (op ⦋0⦌) x) (J.app (op ⦋0⦌) y)
    have hProbe (f : T ⟶ leftMappingSpace x y) :
        (B (f ≫ m)).val = (A f).val ≫ J := leftMappingSpaceMap_homEquiv J x y f
    have lifts (g : T ⟶ leftMappingSpace (J.app (op ⦋0⦌) x) (J.app (op ⦋0⦌) y)) :
        ∃! s, l ≫ s = a ≫ e.inv ∧ r ≫ s = b ≫ e.inv ∧ s ≫ j = (B g).val := by
      apply liftPointJoinSimplex
      · rw [Category.assoc, he, SSet.const_comp]
        exact (B g).property.1
      · rw [Category.assoc, he, SSet.const_comp]
        exact (B g).property.2
    have hb : Function.Bijective (fun f : T ⟶ leftMappingSpace x y ↦ f ≫ m) := by
      constructor
      · intro f g eq
        have fac (k : T ⟶ leftMappingSpace x y) :
            l ≫ ((A k).val ≫ e.inv) = a ≫ e.inv ∧ r ≫ ((A k).val ≫ e.inv) = b ≫ e.inv ∧
              ((A k).val ≫ e.inv) ≫ j = (B (k ≫ m)).val := by
          refine ⟨?_, ?_, ?_⟩
          · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.inv) (A k).property.1)
          · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.inv) (A k).property.2)
          · rw [Category.assoc, he, hProbe]
        change f ≫ m = g ≫ m at eq
        have p := (lifts (g ≫ m)).unique (eq ▸ fac f) (fac g)
        exact A.injective (Subtype.ext ((cancel_mono e.inv).1 p))
      · intro g
        obtain ⟨s, ⟨hl, hr, hs⟩, _⟩ := lifts g
        have c₀ : l ≫ (s ≫ e.hom) = a := by rw [← Category.assoc, hl, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        have c₁ : r ≫ (s ≫ e.hom) = b := by rw [← Category.assoc, hr, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        let f := A.symm ⟨s ≫ e.hom, c₀, c₁⟩
        refine ⟨f, B.injective (Subtype.ext ?_)⟩
        rw [hProbe, Equiv.apply_symm_apply]
        change (s ≫ e.hom) ≫ J = _
        have hE : e.hom ≫ J = j := by rw [← he, Iso.hom_inv_id_assoc]
        exact ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) hE)).trans hs
    have hm : (fun z ↦ m.app (op ⦋n⦌) z) =
        (SSet.yonedaEquiv : _ ≃ (leftMappingSpace (J.app (op ⦋0⦌) x) (J.app (op ⦋0⦌) y)) _⦋n⦌) ∘
          (fun f ↦ f ≫ m) ∘ SSet.yonedaEquiv.symm := by
      funext z
      change _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm z ≫ m)
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change Function.Bijective (fun z ↦ m.app (op ⦋n⦌) z)
    rw [hm]
    exact SSet.yonedaEquiv.bijective.comp (hb.comp SSet.yonedaEquiv.symm.bijective)
  exact NatIso.isIso_of_isIso_app m

/-- The native enlargement of the space values is fully faithful. -/
theorem spacesValueUniverseLift_isFullyFaithful :
    SimplicialMap.IsFullyFaithful spacesValueUniverseLift.{u} := by
  let : (ClassifierBaseLift.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
  intro x y
  let := isIso_leftMappingSpaceMap_spacesValueUniverseLift x y
  exact (hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap _ x y).1
    (hasSimplicialHomotopyInverse_of_isIso _)


/-- The small label is defined on the original base. The equivalence after
enlarging its values precomposes with any map on that base. -/
theorem exists_small_label_of_essentialImage {B : SSet.{u + 1}}
    (b : ClassifierBaseLift.obj B ⟶ spaces.{u + 1})
    (hb : ∀ x : (ClassifierBaseLift.obj B) _⦋0⦌, essentialImageProperty spacesValueUniverseLift.{u}
      (SSet.HomotopyCategory.mk (b.app (op ⦋0⦌) x))) :
    ∃ a : B ⟶ spaces.{u}, AreHomotopic (ClassifierBaseLift.map a ≫ spacesValueUniverseLift.{u}) b := by
  let : (ClassifierBaseLift.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨c, hc⟩ := exists_homotopic_factor_of_essentialImage b _ spacesValueUniverseLift_isFullyFaithful hb
  let ff := fullyFaithfulSSetULift.{u + 1, u + 2}
  exact ⟨ff.preimage c, by rwa [ff.map_preimage]⟩

set_option backward.isDefEq.respectTransparency false in
/-- The enlarged printed label classifies the actual point undercategory
over the lifted original base. -/
theorem printedPointUnder_zigzag {B : SSet.{u + 1}} [B.Quasicategory] (y : B _⦋0⦌)
    {b : (SSet.uliftFunctor.{u + 2, u + 1}).obj B ⟶ spaces.{u + 1}}
    (hb : AreHomotopic b (printedCovariantYonedaRestriction y)) :
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection (SSet.const (ULift.up y) :
        (Δ[0] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj B)))
      (Over.mk (pullback.snd pointedSpacesProjection b)) := by
  let i := realizationSingularCovariantPresentation B
  have hi := realizationSingularCovariantPresentation_isCategoricalEquivalence B
  let : (ClassifierBaseLift.obj B).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let C := (simplicialNerveFunctor.obj (coherentYonedaLift (realizationSingularCategory B.op))).op
  let W := coherentYonedaLift (realizationSingularCategory B.op)
  let hKan (x z : W) : (x ⟶[SSet.{u + 2}] z).KanComplex :=
    (LeanFormalizations.Quasicategories.kanComplex_ulift_iff _).2 (realizationSingularCategory_kan B.op x.down z.down)
  let : (simplicialNerveFunctor.obj W).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} W) _ _ hKan
  let : C.Quasicategory := HigherToposTheory.quasicategory_op
  let a := (ULift.up y : (ClassifierBaseLift.obj B) _⦋0⦌)
  have h₁ := pointUnderComparison_pullback_zigzag i a (𝟙 _) (fun x ↦ by
    change simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap i a x)
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap i).1
        ((SimplicialMap.isGeometricEquivalence_iff i).1 hi).1 a x))
  let p := simplicialUndercategoryProjection (SSet.const a : Δ[0] ⟶ ClassifierBaseLift.obj B)
  let e : Over.mk p ≅ (Over.pullback (𝟙 _)).obj (Over.mk p) :=
    (Over.pullbackId.app (Over.mk p)).symm
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hp' : leftFibrations ((Over.pullback (𝟙 _)).obj (Over.mk p)).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
  let Q := Over.mk (simplicialUndercategoryProjection
    (SSet.const (i.app (op ⦋0⦌) a) : Δ[0] ⟶ C))
  let eQ : (Over.pullback (𝟙 _ ≫ i)).obj Q ≅ (Over.pullback i).obj Q :=
    ((Over.pullbackComp (𝟙 _) i).app Q) ≪≫ Over.pullbackId.app _
  have hq : leftFibrations Q.hom := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hq' : leftFibrations ((Over.pullback i).obj Q).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hq
  have h₂ : LeftFibrationCovariantZigzag (Over.mk p) ((Over.pullback i).obj Q) :=
    Relation.EqvGen.trans _ _ _ (LeftFibrationCovariantZigzag.of_iso e hp')
      (Relation.EqvGen.trans _ _ _ h₁ (LeftFibrationCovariantZigzag.of_iso eQ hq'))
  have h₃ := printedCovariantYonedaRestriction_zigzag y hb
  change LeftFibrationCovariantZigzag _ ((Over.pullback i).obj Q) at h₃
  exact Relation.EqvGen.trans _ _ _ h₂ (Relation.EqvGen.symm _ _ h₃)


open LeanFormalizations.Quasicategories (uliftJoinIso_inr uliftJoinIso uliftJoinStdIso uliftStdIso)

set_option backward.isDefEq.respectTransparency false in
private theorem liftJoinExtensions_projection {K X : SSet.{v}} (p : K ⟶ X) :
    (LeanFormalizations.Quasicategories.uliftJoinExtensionsIso.{v,w} p).hom ≫ joinExtensionsProjection ((SSet.uliftFunctor.{w,v}).map p) =
      (SSet.uliftFunctor.{w,v}).map (joinExtensionsProjection p) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let e := uliftJoinStdIso.{v,w} K d.unop
  let T := SSet.stdSimplex.{v}.obj d.unop
  let δ := uliftStdIso.{v,w} d.unop
  have h : (SSet.uliftFunctor.{w,v}).map (simplicialJoinInr K T) ≫ e.hom =
      δ.hom ≫ simplicialJoinInr ((SSet.uliftFunctor.{w,v}).obj K) (SSet.stdSimplex.obj d.unop) := by
    change (SSet.uliftFunctor.{w,v}).map (simplicialJoinInr K T) ≫
      ((uliftJoinIso.{v,w} K T).hom ≫ simplicialJoinBifunctor.map ((𝟙 _) ×ₘ δ.hom)) = _
    rw [← Category.assoc]
    exact (congrArg (fun f ↦ f ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ δ.hom))
      (uliftJoinIso_inr.{v,w} K T)).trans
      (simplicialJoinInr_naturality (𝟙 _) δ.hom)
  change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ e.inv ≫ (SSet.uliftFunctor.{w,v}).map s.down.right) = _
  have h' : simplicialJoinInr _ _ ≫ e.inv = δ.inv ≫ (SSet.uliftFunctor.{w,v}).map (simplicialJoinInr K T) := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, h', Category.assoc, ← (SSet.uliftFunctor.{w,v}).map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private noncomputable def pointReindexJoinIso {A B X : SSet.{v}} (e : A ≅ B) (p : B ⟶ X) :
    joinExtensions p ≅ joinExtensions (e.hom ≫ p) := by
  let f := joinExtensionsRestrict e.hom p
  have : IsIso f := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro d
    apply (CategoryTheory.isIso_iff_bijective _).2
    let T := SSet.stdSimplex.{v}.obj d.unop
    let k := simplicialJoinBifunctor.mapIso (e.prod (Iso.refl T))
    refine ⟨?_, ?_⟩
    · intro x y h
      have h' : k.hom ≫ x.right = k.hom ≫ y.right :=
        congrArg (fun z : (joinExtensions (e.hom ≫ p)).obj d ↦ z.right) h
      exact Under.UnderMorphism.ext ((cancel_epi k.hom).mp h')
    · intro y
      have hy : simplicialJoinInl B T ≫ k.inv ≫ y.right = p := by
        rw [← Category.assoc, show simplicialJoinInl B T ≫ k.inv =
          e.inv ≫ simplicialJoinInl A T from simplicialJoinInl_naturality _ _,
          Category.assoc, show simplicialJoinInl A T ≫ y.right = e.hom ≫ p from Under.w y,
          Iso.inv_hom_id_assoc]
      refine ⟨Under.homMk (k.inv ≫ y.right) hy, Under.UnderMorphism.ext ?_⟩
      exact k.hom_inv_id_assoc y.right
  exact asIso f

private theorem pointCastJoinExtensions_projection {A X : SSet.{v}}
    {p q : A ⟶ X} (h : p = q) :
    (eqToIso (congrArg joinExtensions h)).hom ≫ joinExtensionsProjection q =
      joinExtensionsProjection p := by
  subst q
  simp


set_option backward.isDefEq.respectTransparency false in
noncomputable def liftPointUnderIso {B : SSet.{v}} (y : B _⦋0⦌) :
    Over.mk ((SSet.uliftFunctor.{w,v}).map (simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ B))) ≅
      Over.mk (simplicialUndercategoryProjection (SSet.const (ULift.up y) :
        (Δ[0] : SSet.{max v w}) ⟶ (SSet.uliftFunctor.{w,v}).obj B)) := by
  let q : (Δ[0] : SSet.{v}) ⟶ B := SSet.const y
  let e := LeanFormalizations.Quasicategories.uliftStdIso.{v,w} ⦋0⦌
  let q' : (Δ[0] : SSet.{max v w}) ⟶ (SSet.uliftFunctor.{w,v}).obj B := SSet.const (ULift.up y)
  have eq : e.inv ≫ (SSet.uliftFunctor.{w,v}).map q = q' := by
    apply SSet.yonedaEquiv.injective
    rfl
  let k := pointReindexJoinIso e.symm ((SSet.uliftFunctor.{w,v}).map q)
  let j := (SSet.uliftFunctor.{w,v}).mapIso (simplicialUndercategoryIsoShared q) ≪≫
    LeanFormalizations.Quasicategories.uliftJoinExtensionsIso.{v,w} q ≪≫
    k ≪≫ eqToIso (congrArg joinExtensions eq) ≪≫ (simplicialUndercategoryIsoShared q').symm
  refine Over.isoMk j ?_
  change j.hom ≫ simplicialUndercategoryProjection q' =
    (SSet.uliftFunctor.{w,v}).map (simplicialUndercategoryProjection q)
  have hq' := (simplicialUndercategoryIsoShared q').inv_comp_eq.2
    (simplicialUndercategoryIsoShared_projection q').symm
  have hEq := pointCastJoinExtensions_projection eq
  simp only [j, Iso.trans_hom, Category.assoc, Functor.mapIso_hom, Iso.symm_hom]
  rw [hq', hEq]
  change (SSet.uliftFunctor.{w,v}).map (simplicialUndercategoryIsoShared q).hom ≫
    (LeanFormalizations.Quasicategories.uliftJoinExtensionsIso q).hom ≫
    joinExtensionsRestrict e.inv ((SSet.uliftFunctor.{w,v}).map q) ≫
    joinExtensionsProjection (e.inv ≫ (SSet.uliftFunctor.{w,v}).map q) = _
  rw [joinExtensionsRestrict_projection, liftJoinExtensions_projection, ← (SSet.uliftFunctor.{w,v}).map_comp]
  exact congrArg (SSet.uliftFunctor.{w,v}).map (simplicialUndercategoryIsoShared_projection q)

set_option backward.isDefEq.respectTransparency false in
/-- An enlarged comparison with the printed point label yields an actual
comparison with the pointed small-space pullback over the original base.
The reflection argument is supplied by the ambient-universe comparison. -/
theorem originalPointUnderComparison {B : SSet.{u + 1}} [B.Quasicategory] (y : B _⦋0⦌)
    (b : B ⟶ spaces.{u})
    (hb : AreHomotopic (ClassifierBaseLift.map b ≫ spacesValueUniverseLift.{u})
      (printedCovariantYonedaRestriction y))
    (reflect : ∀ {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y),
      categoricalEquivalences (ClassifierBaseLift.map f) → categoricalEquivalences f) :
    (∃ m : Over.mk (simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ B)) ⟶
      Over.mk (pullback.snd pointedSpacesProjection b), categoricalEquivalences m.left) ∧
    (∃ m : Over.mk (pullback.snd pointedSpacesProjection b) ⟶
      Over.mk (simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ B)), categoricalEquivalences m.left) := by
  let p := simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ B)
  let q := pullback.snd pointedSpacesProjection b
  let P := (Over.post ClassifierBaseLift).obj (Over.mk p)
  let Q := (Over.post ClassifierBaseLift).obj (Over.mk q)
  let e := liftPointUnderIso.{u+1,u+2} y
  let d := pointedSpacesValueUniverseLiftPullbackIso b
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := covariantZigzag_exists_comparison (printedPointUnder_zigzag y hb)
  let f' : P ⟶ Q := e.hom ≫ f ≫ d.inv
  let g' : Q ⟶ P := d.hom ≫ g ≫ e.inv
  have hf' : categoricalEquivalences f'.left := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso e.hom.left)
    (categoricalEquivalences.comp_mem _ _ hf (categoricalEquivalences.of_isIso d.inv.left))
  have hg' : categoricalEquivalences g'.left := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso d.hom.left)
    (categoricalEquivalences.comp_mem _ _ hg (categoricalEquivalences.of_isIso e.inv.left))
  let ff := fullyFaithfulSSetULift.{u + 1, u + 2}
  have hp : HigherToposTheory.IsLeftFibration p := isLeftFibration_simplicialUndercategoryProjection _
  have hq : leftFibrations q := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback pointedSpacesProjection b) leftFibrations_pointedSpacesProjection
  let : InnerFibration p := ⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _
    ((isLeftFibration_iff_leftFibrations _).1 hp)⟩
  let : InnerFibration q := ⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _ hq⟩
  let : (simplicialUndercategory (SSet.const y : Δ[0] ⟶ B)).Quasicategory :=
    quasicategory_of_innerFibration p
  let : (pullback pointedSpacesProjection b).Quasicategory := quasicategory_of_innerFibration q
  have lower {A Z : SSet.{u + 1}} [A.Quasicategory] [Z.Quasicategory] {s : A ⟶ B} {t : Z ⟶ B}
      (m : Over.mk (ClassifierBaseLift.map s) ⟶ Over.mk (ClassifierBaseLift.map t))
      (hm : categoricalEquivalences m.left) :
      ∃ n : Over.mk s ⟶ Over.mk t, categoricalEquivalences n.left := by
    let n := ff.preimage m.left
    have hn : n ≫ t = s := by
      apply ff.map_injective
      rw [Functor.map_comp, ff.map_preimage]
      exact m.w
    exact ⟨Over.homMk n hn, reflect n (by rwa [ff.map_preimage])⟩
  exact ⟨lower f' hf', lower g' hg'⟩


/-- Regard a classifier on the opposite as a right-fibration classifier
on the original base. -/
abbrev pointRightLabel {B Ω : SSet.{v}} (a : B.op ⟶ Ω) : B ⟶ Ω.op :=
  (SSet.opFunctorCompOpFunctorIso.app B).inv ≫ SSet.opFunctor.map a

/-- The construction uses the original functor on every simplex. -/
theorem pointRightLabel_comp {A B Ω : SSet.{v}} (F : A ⟶ B) (a : B.op ⟶ Ω) :
    pointRightLabel (SSet.opFunctor.map F ≫ a) = F ≫ pointRightLabel a := by
  change (SSet.opFunctorCompOpFunctorIso.app A).inv ≫ SSet.opFunctor.map (SSet.opFunctor.map F ≫ a) =
    F ≫ (SSet.opFunctorCompOpFunctorIso.app B).inv ≫ SSet.opFunctor.map a
  have natural : F ≫ (SSet.opFunctorCompOpFunctorIso.app B).inv =
      (SSet.opFunctorCompOpFunctorIso.app A).inv ≫ SSet.opFunctor.map (SSet.opFunctor.map F) :=
    SSet.opFunctorCompOpFunctorIso.inv.naturality F
  rw [Functor.map_comp, ← Category.assoc, ← natural, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Reverse the actual comparison over the opposite base and identify its
source with the literal point overcategory. -/
theorem originalPointOverComparison {B : SSet.{u + 1}} [B.Quasicategory] (y : B _⦋0⦌)
    (a : B.op ⟶ spaces.{u})
    (ha : AreHomotopic (ClassifierBaseLift.map a ≫ spacesValueUniverseLift.{u})
      (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm y : B.op _⦋0⦌)))
    (reflect : ∀ {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y),
      categoricalEquivalences (ClassifierBaseLift.map f) → categoricalEquivalences f) :
    ∃ m : Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ B)) ⟶
      Over.mk (pullback.snd (SSet.opFunctor.map pointedSpacesProjection) (pointRightLabel a)),
      SimplicialMap.IsCategoricalEquivalence m.left := by
  let : B.op.Quasicategory := HigherToposTheory.quasicategory_op
  obtain ⟨⟨m, hm⟩, _⟩ := originalPointUnderComparison (SSet.opObjEquiv.symm y) a ha reflect
  let O := SSet.opFunctor.{u + 1}
  let E := SSet.opFunctorCompOpFunctorIso.app B
  let π := pointedSpacesProjection.{u}
  let p := simplicialUndercategoryProjection (SSet.const (SSet.opObjEquiv.symm y) : Δ[0] ⟶ B.op)
  let q := pullback.snd π a
  let s := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ B)
  let L := (overOpFunctor B.op) ⋙ Over.map E.hom
  let e : L.obj (Over.mk p) ≅ Over.mk s :=
    Over.isoMk (pointSliceOppositeIso y) (pointSliceOppositeIso_projection y)
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have base : O.map a = E.hom ≫ pointRightLabel a := by
    change O.map a = E.hom ≫ E.inv ≫ O.map a
    rw [Iso.hom_inv_id_assoc]
  have sq : IsPullback (O.map (pullback.fst π a)) (O.map q ≫ E.hom)
      (O.map π) (pointRightLabel a) :=
    (O.map_isPullback (IsPullback.of_hasPullback π a)).of_iso (Iso.refl _)
      (Iso.refl _) E (Iso.refl _) (by simp) (by simp only [Iso.refl_hom, Category.id_comp, q])
      (by simp) (by simpa only [Iso.refl_hom, Category.comp_id] using base)
  let d : L.obj (Over.mk q) ≅ Over.mk (pullback.snd (O.map π) (pointRightLabel a)) :=
    Over.isoMk sq.isoPullback sq.isoPullback_hom_snd
  refine ⟨e.inv ≫ L.map m ≫ d.hom, ?_⟩
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  change categoricalEquivalences (e.inv.left ≫ O.map m.left ≫ d.hom.left)
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ ((SSet.categoricalEquivalences_op_iff _).2 hm)
      (categoricalEquivalences.of_isIso _))

set_option backward.isDefEq.respectTransparency false in
/-- Reindex the small classifier along the original functor. Its total space
is the actual pulled-back point overcategory up to equivalence over the source. -/
theorem pulledPointOverComparison {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
    (F : A ⟶ B) (y : B _⦋0⦌) (a : B.op ⟶ spaces.{u})
    (ha : AreHomotopic (ClassifierBaseLift.map a ≫ spacesValueUniverseLift.{u})
      (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm y : B.op _⦋0⦌)))
    (reflect : ∀ {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y),
      categoricalEquivalences (ClassifierBaseLift.map f) → categoricalEquivalences f) :
    let p := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ B)
    let π := SSet.opFunctor.map pointedSpacesProjection.{u}
    ∃ m : Over.mk (pullback.snd p F) ⟶
      Over.mk (pullback.snd π (F ≫ pointRightLabel a)),
      SimplicialMap.IsCategoricalEquivalence m.left := by
  let p := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ B)
  let π := SSet.opFunctor.map pointedSpacesProjection.{u}
  obtain ⟨m, hm⟩ := originalPointOverComparison y a ha reflect
  have hp : IsRightFibration p := isRightFibration_simplicialOvercategoryProjection _
  have hπ : IsRightFibration π := (isLeftFibration_iff_op_isRightFibration _).1
    ((isLeftFibration_iff_leftFibrations _).2 leftFibrations_pointedSpacesProjection)
  have hClass : IsRightFibration (pullback.snd π (pointRightLabel a)) :=
    (isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((isRightFibration_iff_rightFibrations _).1 hπ))
  let sq := IsPullback.of_hasPullback p F
  exact ⟨restrictClassifyingComparison sq m, categoricalEquivalence_restrictClassifyingComparison sq m
    (quasicategoryIsofibrations_of_isRightFibration hp)
    (quasicategoryIsofibrations_of_isRightFibration hClass) hm⟩

end HigherToposTheory.PresentableAdjointFunctor
