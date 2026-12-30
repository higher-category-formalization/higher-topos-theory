module

public import HigherToposTheory.Chapter6.ColimitCompletion.LocalizationLift
public import HigherToposTheory.Chapter6.ColimitCompletion.Restriction
public import HigherToposTheory.Chapter6.ColimitCompletion.LiftComposition
public import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
public import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import all HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter5.IndEquivalenceCriterion
import all HigherToposTheory.Chapter5.PresheafEquivalenceCriterion

/-!
# The essential image in clause (3) of HTT Lemma 6.3.4.2

[HTT Lemma 6.3.4.2 (3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=628), April 9, 2017,
printed p. 610. Let `E` admit `κ`-small colimits and let `f : C → E` carry each `f̄_a` to a colimit
diagram. Following the printed proof, `f` lies in the essential image of
`θ : Fun⁰(D, E) → Fun(C, E)`:

* `E` embeds fully faithfully in an ∞-category `E'` with small colimits by a functor `i`
  preserving `κ`-small colimits (HTT Lemma 5.3.5.7, `exists_colimitCompleteEnlargement`);
* `i ∘ f` extends to a functor `H : P(C) → E'` preserving small colimits (HTT Theorem 5.1.5.6),
  which factors as `G ∘ L` through the localization `L : P(C) → X = S⁻¹ P(C)`
  (HTT Proposition 5.5.4.20); all of this is in `ColimitCompletion.LocalizationLift`;
* `G` preserves small colimits (`isColimitDiagram_liftCone_comp_of_areHomotopic`), so its
  restriction to `D ≃ D₀ ⊆ X` preserves `κ`-small colimits;
* every object of `D₀` is carried into the essential image of `i`, since that essential image is
  stable under `κ`-small colimits (`mem_essImage_colimitConeApex`) and contains each
  `G(L(j(c))) ≃ i(f(c))`. So the restriction descends to a functor `D → E` preserving `κ`-small
  colimits (`exists_areHomotopic_comp_of_mem_essImage`), whose composite with `F` is equivalent
  to `f` (`exists_preservesKappaSmallColimits_areHomotopic`).

The functor `f` lives in `SSet.{max u w}`, `X` in `SSet.{u + 1}` and `E'` in `SSet.{max u w + 1}`;
`uliftIso` compares the two lifts of `C` and `D` to `SSet.{max u w + 1}`, and
`liftCone_liftCone_comp_uliftIso_inv` compares the corresponding lifts of cones.

* `mem_essImage_colimitRestriction_completionFunctor_iff`: the essential image in clause (3), for
  the completion `F` of `ColimitCompletion.Construction`.
* `smallColimitCompletionStatement_of_isFullyFaithful`: `SmallColimitCompletionStatement` follows
  from the full faithfulness of `θ`, the only part of HTT Lemma 6.3.4.2 not proved here. It is
  proved in `ColimitCompletion.FullyFaithful`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (PreservesKappaSmallColimits IsKappaSmall
  isKappaSmall_ulift_iff quasicategory_ulift_iff fullyFaithfulSSetULift)
open HigherToposTheory.IndAmbient (lift liftCone isColimitDiagram_liftCone_iff shrinkLiftIso
  descendCone liftCone_descendCone liftCone_diagram)
open scoped Simplicial

universe u v w

namespace HigherToposTheory.ColimitCompletion

noncomputable section

private theorem isCategoricalEquivalence_iff_ff_essSurj {B D : SSet.{v}} (F : B ⟶ D) :
    SimplicialMap.IsCategoricalEquivalence F ↔
      SimplicialMap.IsFullyFaithful F ∧ SimplicialMap.IsEssentiallySurjective F :=
  SimplicialMap.isGeometricEquivalence_iff F

/-- The essential image of `mapHomotopyCategory F`, on vertices. -/
theorem essImage_vertex {B D : SSet.{v}} (F : B ⟶ D) (y : D _⦋0⦌) :
    (mapHomotopyCategory F).essImage (HomotopyCategory.mk y) ↔
      ∃ x : B _⦋0⦌, Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk y) := by
  constructor
  · rintro ⟨z, e⟩
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    exact ⟨x, e⟩
  · rintro ⟨x, e⟩
    exact ⟨HomotopyCategory.mk x, e⟩

/-- For an adjunction `L ⊣ R` with `R` fully faithful, the composite `R ≫ L` is homotopic to the
identity. -/
private theorem areHomotopic_right_comp_left_id {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {L : X ⟶ Y} {R : Y ⟶ X} (adj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) :
    AreHomotopic (R ≫ L) (𝟙 Y) := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  obtain ⟨ηop, hηop⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 adj.op
  have hε : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder ηop.opCounit.h := by
    simpa only [MonoidalCategory.id_whiskerRight, Category.id_comp] using
      ηop.isEquivalenceCylinder_whisker_opCounit hηop hR (𝟙 Y)
  have h := areHomotopic_of_isEquivalenceCylinder ηop.opCounit.h hε
  rwa [ηop.opCounit.h₀, ηop.opCounit.h₁] at h

/-! ### Small cones under the universe lift -/

section LiftedCones

/-- A `κ`-small simplicial set is degreewise small for the universe of `κ`. -/
private theorem small_of_isKappaSmall {K : SSet.{v}} {κ : Cardinal.{u}} (hK : IsKappaSmall K κ) :
    FunctorToTypes.Small.{u} K := by
  have : Small.{u} K.N := (show HasCardinalLT K.N κ from hK).small
  intro d
  let f : (Σ x : K.N, d.unop ⟶ ⦋x.dim⦌) → K.obj d := fun ⟨x, a⟩ ↦ K.map a.op x.simplex
  apply small_of_surjective (f := f)
  obtain ⟨⟨n⟩⟩ := d
  intro x
  obtain ⟨m, a, _, y, hy⟩ := K.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.val y.property, a⟩, hy.symm⟩

/-- A small cone in the universe lift of `A` is the lift of a cone in `A`, up to an isomorphism of
its shape. -/
theorem exists_liftCone_eq {A : SSet.{v}} {K : SSet.{max v w}} [FunctorToTypes.Small.{v} K]
    (c : simplicialRightCone K ⟶ lift.{v, w}.obj A) :
    ∃ (J : SSet.{v}) (e : lift.{v, w}.obj J ≅ K) (q : simplicialRightCone J ⟶ A),
      liftCone.{v, w} q = simplicialRightConeFunctor.map e.hom ≫ c :=
  ⟨_, shrinkLiftIso.{v, w} K, _, liftCone_descendCone _⟩

variable {κ : Cardinal.{u}}

/-- A functor out of the universe lift of `A` preserves `κ`-small colimits as soon as it carries
the lifts of the `κ`-small colimit diagrams of `A` to colimit diagrams. -/
theorem preservesKappaSmallColimits_of_liftCone {A : SSet.{v}} [A.Quasicategory]
    {Y : SSet.{max v w}} [Y.Quasicategory] (Φ : lift.{v, w}.obj A ⟶ Y)
    (hsmall : ∀ K : SSet.{max v w}, IsKappaSmall K κ → FunctorToTypes.Small.{v} K)
    (h : ∀ (J : SSet.{v}), IsKappaSmall J κ → ∀ q : simplicialRightCone J ⟶ A,
      IsColimitDiagram q → IsColimitDiagram (liftCone.{v, w} q ≫ Φ)) :
    PreservesKappaSmallColimits Φ κ := by
  let : (lift.{v, w}.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  rw [preservesKappaSmallColimits_iff_isColimitDiagram]
  intro K hK c hc
  have := hsmall K hK
  obtain ⟨J, e, q, hq⟩ := exists_liftCone_eq c
  have hJ : IsKappaSmall J κ := (isKappaSmall_ulift_iff J κ).1 (hK.of_mono e.hom)
  have hc' : IsColimitDiagram (liftCone.{v, w} q) := by
    rw [hq]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).1 hc
  have h' := h J hJ q ((isColimitDiagram_liftCone_iff q).1 hc')
  rw [hq] at h'
  refine (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) (c ≫ Φ)).2 ?_
  exact h'

/-- The universe lift of a functor preserving `κ`-small colimits preserves `κ`-small colimits. -/
theorem preservesKappaSmallColimits_lift_map {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : PreservesKappaSmallColimits f κ)
    (hsmall : ∀ K : SSet.{max v w}, IsKappaSmall K κ → FunctorToTypes.Small.{v} K) :
    PreservesKappaSmallColimits (lift.{v, w}.map f) κ := by
  let : (lift.{v, w}.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  refine preservesKappaSmallColimits_of_liftCone _ hsmall fun J hJ q hq ↦ ?_
  have h1 := (isColimitDiagram_liftCone_iff.{v, w} (q ≫ f)).2
    ((preservesKappaSmallColimits_iff_isColimitDiagram f κ).1 hf hJ q hq)
  rw [liftCone_comp] at h1
  exact h1

/-- The universe lift of a quasicategory with `κ`-small colimits has `κ`-small colimits. -/
theorem isKappaClosed_lift {E : SSet.{v}} (hE : IsKappaClosed E κ)
    (hsmall : ∀ K : SSet.{max v w}, IsKappaSmall K κ → FunctorToTypes.Small.{v} K) :
    IsKappaClosed (lift.{v, w}.obj E) κ := by
  let : E.Quasicategory := hE.quasicategory
  let : (lift.{v, w}.obj E).Quasicategory := (quasicategory_ulift_iff E).2 inferInstance
  refine ⟨inferInstance, hE.isRegular, fun {K} hK p ↦ ?_⟩
  have := hsmall K hK
  obtain ⟨J, ⟨e⟩⟩ : ∃ J : SSet.{v}, Nonempty (lift.{v, w}.obj J ≅ K) :=
    ⟨_, ⟨shrinkLiftIso.{v, w} K⟩⟩
  have hJ : IsKappaSmall J κ := (isKappaSmall_ulift_iff _ κ).1 (IsKappaSmall.of_mono hK e.hom)
  let p₀ := (fullyFaithfulSSetULift.{v, w}).preimage (e.hom ≫ p)
  obtain ⟨q, hq, hqc⟩ := hE.exists_colimitDiagram hJ p₀
  let c := simplicialRightConeFunctor.map e.inv ≫ liftCone.{v, w} q
  have hbase : simplicialRightConeDiagram.app K ≫ c = p := by
    have hn : e.inv ≫ simplicialRightConeDiagram.app (lift.{v, w}.obj J) =
        simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map e.inv :=
      simplicialRightConeDiagram.naturality e.inv
    have hq' : simplicialRightConeDiagram.app J ≫ q = p₀ := hq
    have h1 : simplicialRightConeDiagram.app (lift.{v, w}.obj J) ≫ liftCone.{v, w} q =
        e.hom ≫ p :=
      (liftCone_diagram q).trans ((congrArg lift.{v, w}.map hq').trans
        (Functor.FullyFaithful.map_preimage _ _))
    calc simplicialRightConeDiagram.app K ≫ c
        = (simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map e.inv) ≫
            liftCone.{v, w} q := (Category.assoc _ _ _).symm
      _ = e.inv ≫ (simplicialRightConeDiagram.app (lift.{v, w}.obj J) ≫ liftCone.{v, w} q) := by
            rw [← hn, Category.assoc]
      _ = p := by rw [h1, Iso.inv_hom_id_assoc]
  have h2 : simplicialRightConeFunctor.map e.hom ≫ c = liftCone.{v, w} q := by
    change simplicialRightConeFunctor.map e.hom ≫
      (simplicialRightConeFunctor.map e.inv ≫ liftCone.{v, w} q) = _
    rw [← Category.assoc, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hc : IsColimitDiagram c := by
    refine (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).2 ?_
    have h3 := (isColimitDiagram_liftCone_iff q).2 hqc
    rw [← h2] at h3
    exact h3
  exact ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hbase⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩

private theorem small_max_of_isKappaSmall {K : SSet.{v}} {κ : Cardinal.{u}}
    (hK : IsKappaSmall K κ) : FunctorToTypes.Small.{max u w} K := fun d ↦ by
  have := small_of_isKappaSmall hK d
  exact small_lift (K.obj d)

private theorem colimitConeApex_comp {K B D : SSet.{v}} (c : simplicialRightCone K ⟶ B)
    (g : B ⟶ D) : colimitConeApex (c ≫ g) = g.app (op ⦋0⦌) (colimitConeApex c) := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c ≫ g) = _
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

private theorem colimitConeApex_liftCone {K B : SSet.{v}} (q : simplicialRightCone K ⟶ B) :
    colimitConeApex (liftCone.{v, w} q) = ULift.up (colimitConeApex q) := by
  change SSet.yonedaEquiv (simplicialJoinInr (lift.{v, w}.obj K) Δ[0] ≫ liftCone.{v, w} q) = _
  rw [IndAmbient.liftCone_point.{v, w}]
  have h : simplicialJoinInr K Δ[0] ≫ q = SSet.const (colimitConeApex q) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  rw [h, IndAmbient.lift_const]
  exact SSet.yonedaEquiv_const _

end LiftedCones

/-! ### Fully faithful functors -/

section FullyFaithful

variable {B D : SSet.{v}} [B.Quasicategory] [D.Quasicategory] (F : B ⟶ D)

/-- The full subcategory of `D` spanned by the essential image of `F`. -/
abbrev essImageSubcategory : D.Subcomplex := fullSubcategory D (mapHomotopyCategory F).essImage

/-- The corestriction of `F` to its essential image. -/
def toEssImage : B ⟶ (essImageSubcategory F : SSet.{v}) :=
  Subcomplex.lift F (range_le_fullSubcategory_of_vertices _ F
    (fun x ↦ ⟨HomotopyCategory.mk x, ⟨Iso.refl _⟩⟩))

omit [B.Quasicategory] [D.Quasicategory] in
@[reassoc (attr := simp)]
theorem toEssImage_ι : toEssImage F ≫ (essImageSubcategory F).ι = F :=
  Subcomplex.lift_ι _ _

variable {F}

/-- A fully faithful functor is an equivalence onto its essential image. -/
theorem exists_inverse_toEssImage (hF : SimplicialMap.IsFullyFaithful F) :
    ∃ J : (essImageSubcategory F : SSet.{v}) ⟶ B, AreHomotopic (toEssImage F ≫ J) (𝟙 B) ∧
      AreHomotopic (J ≫ toEssImage F) (𝟙 _) := by
  let P := (mapHomotopyCategory F).essImage
  have hff : SimplicialMap.IsFullyFaithful (toEssImage F) :=
    isFullyFaithful_of_comp_fullSubcategory (by rw [toEssImage_ι]; exact hF)
  have hEss : (mapHomotopyCategory (toEssImage F)).EssSurj := ⟨by
    intro z
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    obtain ⟨x, ⟨e⟩⟩ :=
      (essImage_vertex F y.val).1 ((mem_fullSubcategory_obj_zero P _).1 y.property)
    let J := mapHomotopyCategory (essImageSubcategory F).ι
    obtain ⟨hj⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
    let := hj.full
    let := hj.faithful
    exact ⟨HomotopyCategory.mk x, ⟨J.preimageIso e⟩⟩⟩
  have he := (isCategoricalEquivalence_iff_ff_essSurj (toEssImage F)).2 ⟨hff, hEss⟩
  obtain ⟨J, h₁, h₂⟩ :=
    (SSet.categoricalEquivalences_iff_exists_inverse _).1 he.categoricalEquivalences
  exact ⟨J, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

/-- Postcomposition with a fully faithful functor reflects homotopies. -/
theorem areHomotopic_of_comp_isFullyFaithful (hF : SimplicialMap.IsFullyFaithful F)
    {A : SSet.{v}} {a b : A ⟶ B} (h : AreHomotopic (a ≫ F) (b ≫ F)) : AreHomotopic a b := by
  obtain ⟨J, hJ, -⟩ := exists_inverse_toEssImage hF
  have h' : AreHomotopic (a ≫ toEssImage F) (b ≫ toEssImage F) :=
    SliceClassification.areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩
      (by simpa only [Category.assoc, toEssImage_ι] using h)
  have ha := hJ.comp_left a
  have hb := hJ.comp_left b
  have hab := h'.comp_right J
  simp only [Category.comp_id, Category.assoc] at ha hb hab
  exact ha.symm.trans (hab.trans hb)

/-- A functor whose values lie in the essential image of a fully faithful functor `F` factors
through `F` up to homotopy. -/
theorem exists_areHomotopic_comp_of_mem_essImage (hF : SimplicialMap.IsFullyFaithful F)
    {A : SSet.{v}} (Φ : A ⟶ D)
    (hΦ : ∀ x : A _⦋0⦌,
      (mapHomotopyCategory F).essImage (HomotopyCategory.mk (Φ.app (op ⦋0⦌) x))) :
    ∃ ψ : A ⟶ B, AreHomotopic (ψ ≫ F) Φ := by
  obtain ⟨J, -, hJ⟩ := exists_inverse_toEssImage hF
  let Φ' : A ⟶ (essImageSubcategory F : SSet.{v}) :=
    Subcomplex.lift Φ (range_le_fullSubcategory_of_vertices _ Φ hΦ)
  have hΦ' : Φ' ≫ (essImageSubcategory F).ι = Φ := Subcomplex.lift_ι _ _
  refine ⟨Φ' ≫ J, ?_⟩
  have h := (hJ.comp_left Φ').comp_right (essImageSubcategory F).ι
  simpa only [Category.assoc, toEssImage_ι, Category.comp_id, hΦ'] using h

/-- The essential image of a fully faithful functor out of an ∞-category with `κ`-small colimits,
preserving them, is stable under `κ`-small colimits. -/
theorem mem_essImage_colimitConeApex (hF : SimplicialMap.IsFullyFaithful F)
    {κ : Cardinal.{w}} (hB : IsKappaClosed B κ) (hFκ : PreservesKappaSmallColimits F κ)
    {I : SSet.{v}} (hI : IsKappaSmall I κ) (c : simplicialRightCone I ⟶ D)
    (hc : IsColimitDiagram c)
    (hd : ∀ i : I _⦋0⦌, (mapHomotopyCategory F).essImage
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) i))) :
    (mapHomotopyCategory F).essImage (HomotopyCategory.mk (colimitConeApex c)) := by
  obtain ⟨J, -, hJ⟩ := exists_inverse_toEssImage hF
  let d := simplicialRightConeDiagram.app I ≫ c
  let d' : I ⟶ (essImageSubcategory F : SSet.{v}) :=
    Subcomplex.lift d (range_le_fullSubcategory_of_vertices _ d hd)
  have hd' : d' ≫ (essImageSubcategory F).ι = d := Subcomplex.lift_ι _ _
  have hdF : AreHomotopic (d' ≫ J ≫ F) d := by
    have h := (hJ.comp_left d').comp_right (essImageSubcategory F).ι
    simpa only [Category.assoc, toEssImage_ι, Category.comp_id, hd'] using h
  obtain ⟨x, hx⟩ := hB.exists_colimit hI (d' ≫ J)
  let q : simplicialRightCone I ⟶ B := (simplicialUndercategoryVertexEquiv (d' ≫ J) x).val
  have hq : IsColimitDiagram q := (isInfinityColimit_iff_isColimitDiagram _ _).1 hx
  have hbase : simplicialRightConeDiagram.app I ≫ q = d' ≫ J :=
    (simplicialUndercategoryVertexEquiv (d' ≫ J) x).property
  have h : AreHomotopic (simplicialRightConeDiagram.app I ≫ (q ≫ F)) d := by
    rw [← Category.assoc, hbase, Category.assoc]
    exact hdF
  have hqF : IsColimitDiagram (q ≫ F) :=
    (preservesKappaSmallColimits_iff_isColimitDiagram F κ).1 hFκ hI _ hq
  obtain ⟨e⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hqF hc h
  have hApex : colimitConeApex (q ≫ F) = F.app (op ⦋0⦌) (colimitConeApex q) := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ q ≫ F) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  exact (essImage_vertex F _).2 ⟨colimitConeApex q, ⟨hApex ▸ e⟩⟩

end FullyFaithful

/-! ### The factorization through the localization preserves small colimits -/

section Localization

variable {C : SSet.{u}} {ι : Type u} {shape : ι → SSet.{u}}
  (cone : ∀ a, simplicialRightCone (shape a) ⟶ C)
variable {Y : SSet.{max (u + 1) w}} [Y.Quasicategory]

/-- Let `H : P(C) → Y` preserve small colimits and invert the relations, and let `G : X → Y` with
`G ∘ L ≃ H`. Then `G` preserves small colimits: for a colimit `q` in `X` of a small diagram, the
comparison from a colimit in `P(C)` of the same diagram to `q` is inverted by `L`, hence by `H`. -/
theorem isColimitDiagram_liftCone_comp_of_areHomotopic
    (hY : PresheafAmbient.AdmitsSmallColimits.{u} Y)
    (H : liftedPresheaves.{u, w} C ⟶ Y) (hH : PresheafAmbient.PreservesSmallColimits.{u} H)
    (hS : ∀ a, IsEquivalenceEdge (liftedEdge.{u, w} (relation cone a) ≫ H))
    (G : (SSet.uliftFunctor.{w, u + 1}).obj (localPresheaves cone : SSet.{u + 1}) ⟶ Y)
    (hG : AreHomotopic ((SSet.uliftFunctor.{w, u + 1}).map (localization cone) ≫ G) H)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (q : simplicialRightCone K ⟶ (localPresheaves cone : SSet.{u + 1}))
    (hq : IsColimitDiagram q) :
    IsColimitDiagram (liftCone.{u + 1, w} q ≫ G) := by
  let L := localization cone
  let i := (localPresheaves cone).ι
  have hiL : AreHomotopic (i ≫ L) (𝟙 _) :=
    areHomotopic_right_comp_left_id (localization_isLeftAdjoint cone)
      (isFullyFaithful_fullSubcategory_ι _)
  let p : K ⟶ presheaves C := simplicialRightConeDiagram.app K ≫ (q ≫ i)
  obtain ⟨q₀, hq₀, hc₀⟩ := (exists_limitAndColimitDiagrams_presheaves p).2
  let c₀ := (simplicialUndercategoryVertexEquiv p).symm ⟨q₀, hq₀⟩
  have h₀ : IsInfinityColimit p c₀ := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hc₀
  let c₁ := (simplicialUndercategoryVertexEquiv p).symm ⟨q ≫ i, rfl⟩
  obtain ⟨e, he₁, he₀⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom h₀ c₁
  let t : Edge c₀ c₁ := Edge.mk e he₁ he₀
  let post := simplicialUndercategoryPostcomp p L
  have hval (c : (simplicialUndercategory p) _⦋0⦌) :
      (simplicialUndercategoryVertexEquiv (p ≫ L) (post.app (op ⦋0⦌) c)).val =
        (simplicialUndercategoryVertexEquiv p c).val ≫ L :=
    simplicialUndercategoryVertexEquiv_postcomp p L c
  have hL₀ : IsInfinityColimit (p ≫ L) (post.app (op ⦋0⦌) c₀) := by
    rw [isInfinityColimit_iff_isColimitDiagram, hval, Equiv.apply_symm_apply]
    exact (localization_isLeftAdjoint cone).isColimitDiagram_comp _ hc₀
  have hL₁ : IsInfinityColimit (p ≫ L) (post.app (op ⦋0⦌) c₁) := by
    rw [isInfinityColimit_iff_isColimitDiagram, hval, Equiv.apply_symm_apply]
    have h : AreHomotopic ((q ≫ i) ≫ L) q := by
      simpa only [Category.assoc, Category.comp_id] using hiL.comp_left q
    exact (isColimitDiagram_iff_of_areHomotopic h).2 hq
  have hproj : post ≫ simplicialUndercategoryProjection (p ≫ L) =
      simplicialUndercategoryProjection p ≫ L :=
    simplicialUndercategoryChange_projection _ _ _ _
  have hiso := (isInfinityColimit_iff_isIso_projection (t.map post) hL₀).1 hL₁
  let s := t.map (simplicialUndercategoryProjection p)
  have hedge : ((t.map post).map (simplicialUndercategoryProjection (p ≫ L))).edge =
      (s.map L).edge := by
    simp only [Edge.map_edge, s]
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hproj, NatTrans.comp_app,
      ConcreteCategory.comp_apply]
  have hmem : SSet.yonedaEquiv.symm s.edge ∈ invertedArrows L := by
    refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
    refine isIso_homMk_of_edge_eq _ _ ?_ hiso
    rw [hedge, Edge.mk'_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge]
  have hHe := isEquivalenceEdge_liftedEdge_of_mem_invertedArrows cone hY H hH hS hmem
  have hsmallK : FunctorToTypes.Small.{u} (IndAmbient.lift.{u + 1, w}.obj K) :=
    IndAmbient.small_lift K
  have hH₀ : IsColimitDiagram
      (liftCone.{u + 1, w} (simplicialUndercategoryVertexEquiv p c₀).val ≫ H) := by
    rw [Equiv.apply_symm_apply]
    exact @hH _ hsmallK _ ((isColimitDiagram_liftCone_iff _).2 hc₀)
  have h := isColimitDiagram_liftCone_undercategoryVertex_iff t H hH₀
  have hrel : liftEdge.{u + 1, w} (SSet.yonedaEquiv.symm s.edge) =
      liftedEdge.{u, w} (SSet.yonedaEquiv.symm s.edge) := by
    rw [liftedEdge, uliftStdMapEquiv_apply]
  rw [hrel, Equiv.apply_symm_apply] at h
  have h₁ : IsColimitDiagram (liftCone.{u + 1, w} (q ≫ i) ≫ H) := h.2 hHe
  have hGL : AreHomotopic ((SSet.uliftFunctor.{w, u + 1}).map (i ≫ L) ≫ G) G := by
    have h' : AreHomotopic ((SSet.uliftFunctor.{w, u + 1}).map (i ≫ L))
        ((SSet.uliftFunctor.{w, u + 1}).map (𝟙 _)) := areHomotopic_uliftFunctor_map hiL
    simpa only [CategoryTheory.Functor.map_id, Category.id_comp] using h'.comp_right G
  have h₂ : AreHomotopic (liftCone.{u + 1, w} (q ≫ i) ≫ H) (liftCone.{u + 1, w} q ≫ G) := by
    have e₁ := hG.symm.comp_left (liftCone.{u + 1, w} (q ≫ i))
    have e₂ := hGL.comp_left (liftCone.{u + 1, w} q)
    rw [liftCone_comp] at e₁
    simp only [Category.assoc, Functor.map_comp] at e₁ e₂
    exact e₁.trans e₂
  exact (isColimitDiagram_iff_of_areHomotopic h₂).1 h₁

end Localization

/-! ### The essential image -/

section Main

/-- The two lifts of a simplicial set `X : SSet.{u}` to `SSet.{max u w + 1}`, through
`SSet.{max u w}` and through `SSet.{u + 1}`, agree. -/
def uliftIso (X : SSet.{u}) :
    (SSet.uliftFunctor.{max u w + 1, max u w}).obj (lift.{u, w}.obj X) ≅
      (SSet.uliftFunctor.{max u w + 1, u + 1}).obj (lift.{u, u + 1}.obj X) :=
  uliftCompIso.{u, w, max u w + 1} X ≪≫ (uliftCompIso.{u, u + 1, max u w + 1} X).symm

@[reassoc]
theorem uliftIso_hom_naturality {X X' : SSet.{u}} (φ : X ⟶ X') :
    (SSet.uliftFunctor.{max u w + 1, max u w}).map (lift.{u, w}.map φ) ≫ (uliftIso.{u, w} X').hom =
      (uliftIso.{u, w} X).hom ≫
        (SSet.uliftFunctor.{max u w + 1, u + 1}).map (lift.{u, u + 1}.map φ) :=
  rfl

/-- Lifting cones along the two routes of `uliftIso` agrees. -/
@[reassoc]
theorem liftCone_liftCone_comp_uliftIso_inv {K B : SSet.{u}} (c : simplicialRightCone K ⟶ B) :
    liftCone.{u + 1, max u w + 1} (liftCone.{u, u + 1} c) ≫ (uliftIso.{u, w} B).inv =
      simplicialRightConeFunctor.map (uliftIso.{u, w} K).inv ≫
        liftCone.{max u w, max u w + 1} (liftCone.{u, w} c) := by
  have hA := liftCone_liftCone.{u, w, max u w + 1} c
  have hB := liftCone_liftCone.{u, u + 1, max u w + 1} c
  have hA' : IndAmbient.liftCone.{u, max u w + 1} c ≫ (uliftCompIso.{u, w, max u w + 1} B).inv =
      simplicialRightConeFunctor.map (uliftCompIso.{u, w, max u w + 1} K).inv ≫
        liftCone.{max u w, max u w + 1} (liftCone.{u, w} c) := by
    rw [Iso.comp_inv_eq, Category.assoc, hA, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [uliftIso, Iso.trans_inv, Iso.symm_inv, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hB, hA']

variable {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{u}} {ι : Type u}
  {shape : ι → SSet.{u}} (cone : ∀ a, simplicialRightCone (shape a) ⟶ C) (hκ : κ.IsRegular)
  (hshape : ∀ a, HasCardinalLT (shape a).N κ)

/-- The essential-image half of **HTT Lemma 6.3.4.2 (3)**, following the printed proof: a functor
`f : C → E` into an ∞-category with `κ`-small colimits which carries each `f̄_a` to a colimit
diagram extends along the completion `F : C → D` to a functor `D → E` preserving `κ`-small
colimits. -/
theorem exists_preservesKappaSmallColimits_areHomotopic {E : SSet.{max u w}}
    (hE : IsKappaClosed E κ) (f : lift.{u, w}.obj C ⟶ E)
    (hf : ∀ a, IsColimitDiagram (liftCone.{u, w} (cone a) ≫ f)) :
    ∃ g : lift.{u, w}.obj (smallModel cone hκ hshape) ⟶ E, PreservesKappaSmallColimits g κ ∧
      AreHomotopic (lift.{u, w}.map (completionFunctor cone hκ hshape) ≫ g) f := by
  let _ : E.Quasicategory := hE.quasicategory
  -- The enlargement `i : E → E'` of HTT Lemma 5.3.5.7.
  obtain ⟨E', i, hE'q, hi, hE', hiE⟩ := exists_colimitCompleteEnlargement E
  let _ : E'.Quasicategory := hE'q
  let _ : ((SSet.uliftFunctor.{max u w + 1, max u w}).obj E).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have hY : PresheafAmbient.AdmitsSmallColimits.{u} E' := fun {K} hK d ↦
    @hE' K (fun n ↦ small_lift (K.obj n)) d
  have hsmall {K : SSet.{max u w + 1}} (hK : IsKappaSmall K κ) :
      FunctorToTypes.Small.{max u w} K := small_max_of_isKappaSmall hK
  have hiκ : PreservesKappaSmallColimits i κ :=
    preservesKappaSmallColimits_of_liftCone i (fun _ hK ↦ hsmall hK)
      (fun _ _ q hq ↦ (hiE q).2 hq)
  have hEl : IsKappaClosed ((SSet.uliftFunctor.{max u w + 1, max u w}).obj E) κ :=
    isKappaClosed_lift hE (fun _ hK ↦ hsmall hK)
  -- `i ∘ f` extends to `H : P(C) → E'` preserving small colimits, which factors as `G ∘ L`.
  let g := (uliftIso.{u, w} C).inv ≫ (SSet.uliftFunctor.{max u w + 1, max u w}).map f ≫ i
  have hg (a : ι) : IsColimitDiagram
      (liftCone.{u + 1, max u w + 1} (liftCone.{u, u + 1} (cone a)) ≫ g) := by
    have h₁ : IsColimitDiagram
        (liftCone.{max u w, max u w + 1} (liftCone.{u, w} (cone a) ≫ f) ≫ i) := (hiE _).2 (hf a)
    rw [liftCone_comp] at h₁
    have h₂ : liftCone.{u + 1, max u w + 1} (liftCone.{u, u + 1} (cone a)) ≫ g =
        simplicialRightConeFunctor.map (uliftIso.{u, w} (shape a)).inv ≫
          (liftCone.{max u w, max u w + 1} (liftCone.{u, w} (cone a)) ≫
            lift.{max u w, max u w + 1}.map f) ≫ i := by
      simp only [g, Category.assoc]
      rw [liftCone_liftCone_comp_uliftIso_inv_assoc]
    refine (Iff.of_eq (congrArg (fun x ↦ IsColimitDiagram x) h₂)).2 ?_
    exact (isColimitDiagram_restrict_iff
      (isCofinal_of_isIso (uliftIso.{u, w} (shape a)).inv) _).1 h₁
  obtain ⟨H, hH, hHg⟩ := exists_preservesSmallColimits_yoneda_comp hY g
  have hcone (a : ι) :
      IsColimitDiagram (liftCone.{u + 1, max u w + 1} (yonedaCone cone a) ≫ H) := by
    have he : liftCone.{u + 1, max u w + 1} (yonedaCone cone a) ≫ H =
        liftCone.{u + 1, max u w + 1} (liftCone.{u, u + 1} (cone a)) ≫
          (PresheafAmbient.yoneda.{u, max u w + 1} C ≫ H) := by
      exact (congrArg (· ≫ H) (liftCone_comp (liftCone.{u, u + 1} (cone a))
        (printedYonedaEmbedding C))).trans (Category.assoc _ _ _)
    refine (Iff.of_eq (congrArg (fun x ↦ IsColimitDiagram x) he)).2 ?_
    exact (isColimitDiagram_iff_of_areHomotopic (hHg.comp_left _)).2 (hg a)
  have hS := isEquivalenceEdge_liftedEdge_relation cone H hH hcone
  obtain ⟨G, hG⟩ := exists_areHomotopic_lift_localization_comp cone hY H hH hcone
  -- The restriction `Φ` of `G` to `D ≃ D₀ ⊆ X` preserves `κ`-small colimits.
  let e := smallModelEquiv cone hκ hshape
  let ι₀ := (closureSubcategory κ cone).ι
  let _ : (lift.{u, u + 1}.obj (smallModel cone hκ hshape)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let Φ₀ := (SSet.uliftFunctor.{max u w + 1, u + 1}).map (e ≫ ι₀) ≫ G
  have hΦ₀ : PreservesKappaSmallColimits Φ₀ κ := by
    refine preservesKappaSmallColimits_of_liftCone Φ₀
      (fun _ hK ↦ small_max_of_isKappaSmall.{u, max (u + 1) (w + 1), u + 1} hK)
      (fun J hJ q hq ↦ ?_)
    have := small_of_isKappaSmall hJ
    have hqe : IsColimitDiagram (q ≫ e) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences_smallModelEquiv cone hκ hshape) q).2 hq
    have hq' : IsColimitDiagram ((q ≫ e) ≫ ι₀) :=
      (isColimitDiagram_comp_vertexSubcategory_ι_iff hκ (admitsSmallColimits_localPresheaves cone)
        (isStableUnderKappaSmallColimits_kappaColimitClosure _) hJ _).2 hqe
    have h := isColimitDiagram_liftCone_comp_of_areHomotopic cone hY H hH hS G hG (q ≫ e ≫ ι₀)
      ((Category.assoc q e ι₀) ▸ hq')
    have h₃ : liftCone.{u + 1, max u w + 1} (q ≫ e ≫ ι₀) ≫ G =
        liftCone.{u + 1, max u w + 1} q ≫ Φ₀ :=
      (congrArg (· ≫ G) (liftCone_comp q (e ≫ ι₀))).trans (Category.assoc _ _ _)
    exact (Iff.of_eq (congrArg (fun x ↦ IsColimitDiagram x) h₃)).1 h
  let eD := uliftIso.{u, w} (smallModel cone hκ hshape)
  let _ : ((SSet.uliftFunctor.{max u w + 1, max u w}).obj
      (lift.{u, w}.obj (smallModel cone hκ hshape))).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff _).2 inferInstance)
  let _ : ((SSet.uliftFunctor.{max u w + 1, u + 1}).obj
      (lift.{u, u + 1}.obj (smallModel cone hκ hshape))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let Φ := eD.hom ≫ Φ₀
  have hΦ : PreservesKappaSmallColimits Φ κ := by
    rw [preservesKappaSmallColimits_iff_isColimitDiagram] at hΦ₀ ⊢
    intro K hK c hc
    have h := hΦ₀ hK (c ≫ eD.hom) ((isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _) c).2 hc)
    convert h using 1
    exact (Category.assoc _ _ _).symm
  -- Every value of `G` on `D₀` lies in the essential image of `i`.
  have hGg : AreHomotopic (PresheafAmbient.yoneda.{u, max u w + 1} C ≫
      (SSet.uliftFunctor.{max u w + 1, u + 1}).map (localization cone) ≫ G) g :=
    (hG.comp_left _).trans hHg
  have hclosure (y : (localPresheaves cone : SSet.{u + 1}) _⦋0⦌)
      (hy : closureVertices κ cone y) :
      (mapHomotopyCategory i).essImage (HomotopyCategory.mk (G.app (op ⦋0⦌) (ULift.up y))) := by
    refine kappaColimitClosure_minimal (Q := fun y ↦ (mapHomotopyCategory i).essImage
      (HomotopyCategory.mk (G.app (op ⦋0⦌) (ULift.up y)))) ?_ ?_ hy
    · rintro _ ⟨c, rfl⟩
      obtain ⟨φ⟩ := nonempty_iso_homotopyCategory_of_areHomotopic hGg (ULift.up (ULift.up c))
      exact (essImage_vertex i _).2 ⟨ULift.up (f.app (op ⦋0⦌) (ULift.up c)), ⟨φ.symm⟩⟩
    · intro K hK c hc hk
      have := small_of_isKappaSmall hK
      have hcG := isColimitDiagram_liftCone_comp_of_areHomotopic cone hY H hH hS G hG c hc
      have h := mem_essImage_colimitConeApex hi hEl hiκ ((isKappaSmall_ulift_iff K κ).2 hK) _ hcG
        (fun k ↦ by
          erw [IndAmbient.liftCone_diagram_assoc]
          exact hk k.down)
      rwa [colimitConeApex_comp, colimitConeApex_liftCone] at h
  -- So `Φ` descends along `i` to a functor `D → E`.
  obtain ⟨ψ', hψ'⟩ := exists_areHomotopic_comp_of_mem_essImage hi Φ (fun x ↦ hclosure _
    ((mem_vertexSubcategory_obj_zero _ _).1
      (e.app (op ⦋0⦌) (eD.hom.app (op ⦋0⦌) x).down).property))
  let ψ := (fullyFaithfulSSetULift.{max u w, max u w + 1}).preimage ψ'
  have hψ : (SSet.uliftFunctor.{max u w + 1, max u w}).map ψ = ψ' :=
    (fullyFaithfulSSetULift.{max u w, max u w + 1}).map_preimage ψ'
  refine ⟨ψ, ?_, ?_⟩
  · rw [preservesKappaSmallColimits_iff_isColimitDiagram]
    intro K hK c hc
    apply (hiE (c ≫ ψ)).1
    have h₁ : IsColimitDiagram (liftCone.{max u w, max u w + 1} c ≫ Φ) :=
      (preservesKappaSmallColimits_iff_isColimitDiagram Φ κ).1 hΦ
        ((isKappaSmall_ulift_iff K κ).2 hK) _ ((isColimitDiagram_liftCone_iff c).2 hc)
    have h₂ : liftCone.{max u w, max u w + 1} (c ≫ ψ) ≫ i =
        liftCone.{max u w, max u w + 1} c ≫ ψ' ≫ i := by
      rw [liftCone_comp, Category.assoc, ← hψ]
    refine (Iff.of_eq (congrArg (fun x ↦ IsColimitDiagram x) h₂)).2 ?_
    exact (isColimitDiagram_iff_of_areHomotopic (hψ'.comp_left _)).2 h₁
  · apply areHomotopic_of_uliftFunctor_map
    apply areHomotopic_of_comp_isFullyFaithful hi
    rw [Functor.map_comp, Category.assoc, hψ]
    refine (hψ'.comp_left _).trans ?_
    have hre : AreHomotopic (smallModelRetraction cone hκ hshape ≫ e) (𝟙 _) :=
      (exists_inverse_categoricalEquivalences
        (categoricalEquivalences_smallModelEquiv cone hκ hshape)).choose_spec.2.2
    have h₁ : AreHomotopic (toClosure κ cone ≫ smallModelRetraction cone hκ hshape ≫ e ≫ ι₀)
        (printedYonedaEmbedding C ≫ localization cone) := by
      have h := (hre.comp_left (toClosure κ cone)).comp_right ι₀
      simpa only [Category.assoc, Category.comp_id, Category.id_comp, ι₀, toClosure_ι] using h
    have h₂ : AreHomotopic
        ((SSet.uliftFunctor.{max u w + 1, u + 1}).map
          (toClosure κ cone ≫ smallModelRetraction cone hκ hshape ≫ e ≫ ι₀))
        ((SSet.uliftFunctor.{max u w + 1, u + 1}).map
          (printedYonedaEmbedding C ≫ localization cone)) :=
      areHomotopic_uliftFunctor_map h₁
    have h₃ := (h₂.comp_right G).comp_left (uliftIso.{u, w} C).hom
    have h₄ := hGg.comp_left (uliftIso.{u, w} C).hom
    have hl : (SSet.uliftFunctor.{max u w + 1, max u w}).map
          (lift.{u, w}.map (completionFunctor cone hκ hshape)) ≫ Φ =
        (uliftIso.{u, w} C).hom ≫ (SSet.uliftFunctor.{max u w + 1, u + 1}).map
          (toClosure κ cone ≫ smallModelRetraction cone hκ hshape ≫ e ≫ ι₀) ≫ G := by
      simp only [Φ, Φ₀, eD]
      rw [uliftIso_hom_naturality_assoc, lift_map_completionFunctor]
      simp only [Functor.map_comp, Category.assoc]
    have hr : (uliftIso.{u, w} C).hom ≫ g =
        (SSet.uliftFunctor.{max u w + 1, max u w}).map f ≫ i := by
      simp only [g, Iso.hom_inv_id_assoc]
    rw [hl, ← hr]
    refine h₃.trans ?_
    convert h₄ using 2
    exact (congrArg (· ≫ G) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)

/-- The essential-image half of **HTT Lemma 6.3.4.2 (3)** for the completion `F : C → D`: every
functor `f : C → E` into an ∞-category with `κ`-small colimits which carries each `f̄_a` to a
colimit diagram is in the essential image of `θ : Fun⁰(D, E) → Fun(C, E)`. -/
theorem mem_essImage_colimitRestriction_completionFunctor {E : SSet.{max u w}}
    (hE : IsKappaClosed E κ) (f : lift.{u, w}.obj C ⟶ E)
    (hf : ∀ a, IsColimitDiagram (liftCone.{u, w} (cone a) ≫ f)) :
    let _ : E.Quasicategory := hE.quasicategory
    (mapHomotopyCategory (colimitRestriction
        (lift.{u, w}.map (completionFunctor cone hκ hshape)) E κ)).essImage
      (HomotopyCategory.mk (functionSpaceVertexEquiv (lift.{u, w}.obj C) E f)) := by
  let _ : E.Quasicategory := hE.quasicategory
  obtain ⟨g, hg, hgf⟩ := exists_preservesKappaSmallColimits_areHomotopic cone hκ hshape hE f hf
  let F := lift.{u, w}.map (completionFunctor cone hκ hshape)
  let y : (kappaColimitFunctors (lift.{u, w}.obj (smallModel cone hκ hshape)) E κ :
      SSet.{max u w}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ E g, (mem_kappaColimitFunctors_obj_zero _ _ κ _).2 (by
      rw [Equiv.symm_apply_apply]
      exact hg)⟩
  have hy : (colimitRestriction F E κ).app (op ⦋0⦌) y = functionSpaceVertexEquiv _ E (F ≫ g) := by
    change ((MonoidalClosed.pre F).app E).app (op ⦋0⦌) y.val = _
    rw [functionSpaceVertexEquiv_pre]
  obtain ⟨φ⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hgf
  exact ⟨HomotopyCategory.mk y, ⟨eqToIso (congrArg HomotopyCategory.mk hy) ≪≫ φ⟩⟩

/-- The essential image in clause (3) of **HTT Lemma 6.3.4.2** for the completion `F : C → D`:
a functor `f : C → E` is in the essential image of `θ : Fun⁰(D, E) → Fun(C, E)` exactly when it
carries each `f̄_a` to a colimit diagram. -/
theorem mem_essImage_colimitRestriction_completionFunctor_iff {E : SSet.{max u w}}
    (hE : IsKappaClosed E κ) (f : lift.{u, w}.obj C ⟶ E) :
    let _ : E.Quasicategory := hE.quasicategory
    (mapHomotopyCategory (colimitRestriction
        (lift.{u, w}.map (completionFunctor cone hκ hshape)) E κ)).essImage
      (HomotopyCategory.mk (functionSpaceVertexEquiv (lift.{u, w}.obj C) E f)) ↔
      ∀ a, IsColimitDiagram (liftCone.{u, w} (cone a) ≫ f) :=
  let _ : E.Quasicategory := hE.quasicategory
  ⟨fun hf a ↦ isColimitDiagram_of_mem_essImage_colimitRestriction cone hshape
      (isColimitDiagram_completionFunctor cone hκ hshape) f hf a,
    mem_essImage_colimitRestriction_completionFunctor cone hκ hshape hE f⟩

/-- Clause (3) of **HTT Lemma 6.3.4.2** for the completion holds as soon as `θ` is fully
faithful. -/
theorem remainingRestrictionClause_of_isFullyFaithful {E : SSet.{max u w}}
    (hE : IsKappaClosed E κ) :
    let _ : E.Quasicategory := hE.quasicategory
    SimplicialMap.IsFullyFaithful
        (colimitRestriction (lift.{u, w}.map (completionFunctor cone hκ hshape)) E κ) →
      RemainingRestrictionClause.{u, w} cone (completionFunctor cone hκ hshape) E κ :=
  fun hff ↦ ⟨hff, fun f hf ↦
    mem_essImage_colimitRestriction_completionFunctor cone hκ hshape hE f hf⟩

end Main

/-- **HTT Lemma 6.3.4.2** for the completion of `ColimitCompletion.Construction`, given the full
faithfulness of `θ : Fun⁰(D, E) → Fun(C, E)`, which is proved in `ColimitCompletion.FullyFaithful`
(`smallColimitCompletionStatement`). -/
theorem smallColimitCompletionStatement_of_isFullyFaithful
    (h : ∀ (C : SSet.{u}) [C.Quasicategory] (κ : Cardinal.{u}) (hκ : κ.IsRegular) (ι : Type u)
      (shape : ι → SSet.{u}) (hshape : ∀ a, HasCardinalLT (shape a).N κ)
      (cone : ∀ a, simplicialRightCone (shape a) ⟶ C) (E : SSet.{max u w})
      (hE : IsKappaClosed E κ),
      let _ : E.Quasicategory := hE.quasicategory
      SimplicialMap.IsFullyFaithful
        (colimitRestriction (lift.{u, w}.map (completionFunctor cone hκ hshape)) E κ)) :
    SmallColimitCompletionStatement.{u, w} :=
  smallColimitCompletionStatement_of_remainingRestrictionClause fun C _ κ hκ ι shape hshape cone E
    hE ↦ remainingRestrictionClause_of_isFullyFaithful cone hκ hshape hE
      (h C κ hκ ι shape hshape cone E hE)

end

end HigherToposTheory.ColimitCompletion
