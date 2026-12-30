module

public import HigherToposTheory.Chapter5.CompactIndIdempotentCompletion
public import HigherToposTheory.Chapter5.CompactSmallColimits
public import HigherToposTheory.Chapter5.IndSmallColimitCocompletion

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import HigherToposTheory.Chapter5.KappaClosedIdempotentComplete
import HigherToposTheory.Chapter5.SmallFilteredIdempotentCompleteness
import HigherToposTheory.Chapter5.SmallIdempotentCompletion
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.CompactSubobjectStability.SmallKanModel
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams

/-!
# `κ`-small colimits on idempotent completions and compact-object restriction (toward HTT 5.5.7.10)

Develops the core categorical ingredients for
[HTT Proposition 5.5.7.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=522)
(April 9, 2017, printed p. 504; Hub `#4063`):

1. **Idempotent-completion presentation of `Ind_κ(C₀)^κ`**: for any small quasicategory `C₀`
   and regular cardinal `κ`, the factored Yoneda map `indYonedaToCompact C₀ hκ : C₀↑ ⟶ Ind_κ(C₀)^κ`
   satisfies `IsIdempotentCompletion`.
2. **`κ`-small colimits on idempotent completions for ALL regular `κ` (including `κ = ω`)**:
   if `C` is essentially small and `κ`-closed (`IsKappaClosed C κ`), and `f : C ⟶ D` is an
   idempotent completion (`IsIdempotentCompletion f`), then `D` is `κ`-closed, `f` preserves
   `κ`-small colimits, and precomposition by `f` induces a categorical equivalence on
   `κ`-small-colimit-preserving functor categories into any essentially small idempotent-complete
   `κ`-closed target.
3. **`κ`-compactly generated quasicategories (`IsKappaCompactlyGenerated`)**: characterization
   via `Ind_κ(C₀)` with `C₀` small and `κ`-closed, and categorical equivalence of restriction
   `Fun^{L, κ}(C, D) ⟶ Fun^{Rex(κ)}(C^κ, D^κ)` to `κ`-compact subcategories.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory.CompactlyGeneratedLocalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Basic invariance lemmas -/

/-- A functor preserves `κ`-compact vertices. -/
@[expose]
def PreservesKappaCompactObjects {C D : SSet.{u}} (κ : Cardinal.{v}) (f : C ⟶ D) : Prop :=
  ∀ x : C _⦋0⦌, IsKappaCompactObject.{u, v, w} κ x →
    IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) x)

/-- Literal Ind-presentation accessibility (HTT Definition 5.4.2.1): `C : SSet.{u + 1}` is
categorically equivalent to `Ind_κ(C₀)` for some small quasicategory `C₀ : SSet.{u}`. -/
@[expose]
def IsIndKappaAccessible (C : SSet.{u + 1}) (κ : Cardinal.{v}) : Prop :=
  ∃ (C₀ : SSet.{u}) (_ : C₀.Quasicategory)
    (e : (indObjects C₀ κ : SSet.{u + 1}) ⟶ C), categoricalEquivalences e

/-- `κ`-compactly generated quasicategories (HTT Definition 5.5.7.1): admitting all `u`-small
colimits and `κ`-accessible at a `u`-small regular cardinal `κ`. -/
@[expose]
def IsKappaCompactlyGenerated (C : SSet.{u + 1}) (κ : Cardinal.{u}) : Prop :=
  AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C ∧ IsIndKappaAccessible.{u, u} C κ

/-- The subcomplex of `Fun(C, D)` whose vertices are functors preserving `κ`-small colimits. -/
abbrev rexFunctorCategory (κ : Cardinal.{u}) (C D : SSet.{u + 1}) :
    ((ihom C).obj D).Subcomplex :=
  functorsPreservingColimits (fun K ↦ IsKappaSmall K κ) C D

/-- The subcomplex of `Fun(C, D)` whose vertices are functors preserving `u`-small colimits and
`κ`-compact objects. -/
abbrev prLKappaFunctorCategory (κ : Cardinal.{u}) (C D : SSet.{u + 1}) :
    ((ihom C).obj D).Subcomplex :=
  fullSubcategory ((ihom C).obj D) fun v ↦
    let f := (functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv v)
    PreservesColimitsIndexedBy smallShapes.{u, u + 1} f ∧
      PreservesKappaCompactObjects.{u + 1, u, u} κ f

theorem isFullyFaithful_of_categoricalEquivalences {A B : SSet.{u}}
    {f : A ⟶ B} (hf : categoricalEquivalences f) :
    SimplicialMap.IsFullyFaithful f :=
  ((SimplicialFunctor.isGeometricEquivalence_iff (coherentRealization.map f)).1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).2 hf)).1

theorem isFullyFaithful_comp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  intro x y
  have : IsIso (simplicialGeometricWeakEquivalences.Q.map ((coherentRealization.map f).map x y)) :=
    hf x y
  have : IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y))) := hg _ _
  change IsIso (simplicialGeometricWeakEquivalences.Q.map ((coherentRealization.map (f ≫ g)).map x y))
  rw [coherentRealization.map_comp]
  change IsIso (simplicialGeometricWeakEquivalences.Q.map
    ((coherentRealization.map f).map x y ≫
      (coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y)))
  rw [Functor.map_comp]
  infer_instance

theorem isFullyFaithful_of_comp_right {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hg : SimplicialMap.IsFullyFaithful g) (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) :
    SimplicialMap.IsFullyFaithful f := by
  intro x y
  have h1 : IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map (f ≫ g)).map x y)) := hfg x y
  rw [coherentRealization.map_comp] at h1
  change IsIso (simplicialGeometricWeakEquivalences.Q.map
    ((coherentRealization.map f).map x y ≫
      (coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y))) at h1
  rw [Functor.map_comp] at h1
  have : IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y))) := hg _ _
  exact IsIso.of_isIso_comp_right _
    (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map g).map ((coherentRealization.map f).obj x)
        ((coherentRealization.map f).obj y)))

theorem isIdempotentComplete_of_categoricalEquivalences
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {e : C ⟶ D} (he : categoricalEquivalences e) (hC : IsIdempotentComplete C) :
    IsIdempotentComplete D := by
  have hColC := ((isIdempotentComplete_tfae (C := C)).out 1 2).1 hC
  exact ((isIdempotentComplete_tfae (C := D)).out 2 1).1 fun F ↦
    exists_colimitDiagram_of_categoricalEquivalences he hColC F

theorem isEssentiallySmallQuasicategory_of_categoricalEquivalences
    {C D : SSet.{u}} {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : IsEssentiallySmallQuasicategory.{v} C) :
    IsEssentiallySmallQuasicategory.{v} D := by
  obtain ⟨B, hSmall, hQ, f, hf⟩ := hC
  exact ⟨B, hSmall, hQ, f ≫ e, categoricalEquivalences.comp_mem _ _ hf he⟩

theorem hasSmallKappaFilteredColimits_isIdempotentComplete
    {C : SSet.{u + 1}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, v, u} C κ) :
    IsIdempotentComplete C := by
  let : C.Quasicategory := hC.quasicategory
  apply ((isIdempotentComplete_tfae (C := C)).out 2 1).1
  intro F
  have hSmallIdem : FunctorToTypes.Small.{u} Idem.{u + 1} := by
    intro d
    let e := (liftedIdemIso.{u + 1, u}.app d).toEquiv
    exact @small_of_surjective (Idem.{u}.obj d) _ _
      (fun x ↦ e (ULift.up x)) (fun y ↦ ⟨(e.symm y).down, e.apply_symm_apply y⟩)
  exact hC.exists_colimit (isKappaFiltered_idem hC.isRegular) F

theorem isIndKappaAccessible_hasSmallKappaFilteredColimits {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hC : IsIndKappaAccessible.{u, v} C κ) :
    HasSmallKappaFilteredColimits.{u + 1, v, u} C κ := by
  obtain ⟨C₀, _, e, he⟩ := hC
  exact hasSmallKappaFilteredColimits_of_categoricalEquivalences he
    (hasSmallKappaFilteredColimits_indObjects C₀ hκ)

theorem isIndKappaAccessible_isIdempotentComplete {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hC : IsIndKappaAccessible.{u, v} C κ) :
    IsIdempotentComplete C :=
  hasSmallKappaFilteredColimits_isIdempotentComplete
    (isIndKappaAccessible_hasSmallKappaFilteredColimits hκ hC)

theorem admitsColimitsIndexedBy_of_categoricalEquivalences
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {P : SSet.{u} → Prop} {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : AdmitsColimitsIndexedBy P C) : AdmitsColimitsIndexedBy P D := by
  intro K hK p
  exact exists_colimitDiagram_of_categoricalEquivalences he (hC hK) p

theorem preservesColimitsIndexedBy_comp {A B C : SSet.{u}} {P : SSet.{u} → Prop}
    {f : A ⟶ B} {g : B ⟶ C}
    (hf : PreservesColimitsIndexedBy P f) (hg : PreservesColimitsIndexedBy P g) :
    PreservesColimitsIndexedBy P (f ≫ g) := by
  intro K hK c hc
  rw [← Category.assoc]
  exact hg hK (c ≫ f) (hf hK c hc)

theorem preservesColimitsIndexedBy_of_categoricalEquivalences {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] (P : SSet.{u} → Prop)
    {e : A ⟶ B} (he : categoricalEquivalences e) :
    PreservesColimitsIndexedBy P e :=
  fun _ _ c hc ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc

theorem preservesColimitsIndexedBy_of_areHomotopic {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {P : SSet.{u} → Prop}
    {f g : A ⟶ B} (hfg : AreHomotopic f g) :
    PreservesColimitsIndexedBy P f ↔ PreservesColimitsIndexedBy P g :=
  ⟨fun hf _ hK c hc ↦ (isColimitDiagram_iff_of_areHomotopic (hfg.comp_left c)).1 (hf hK c hc),
   fun hg _ hK c hc ↦ (isColimitDiagram_iff_of_areHomotopic (hfg.symm.comp_left c)).1 (hg hK c hc)⟩

theorem areHomotopic_vertexIso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f g : C ⟶ D} (hfg : AreHomotopic f g) (x : C _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (g.app (op ⦋0⦌) x)) := by
  obtain ⟨iso⟩ := hfg
  let ev := evalAtVertex x D
  have hv (k : C ⟶ D) :
      ev.app (op ⦋0⦌) (functionSpaceVertexEquiv C D k) = k.app (op ⦋0⦌) x :=
    evalAtVertex_functionSpaceVertexEquiv k x
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hv f).symm) ≪≫
    (SSet.mapHomotopyCategory ev).mapIso iso ≪≫
    eqToIso (congrArg HomotopyCategory.mk (hv g))⟩

theorem isKappaCompactObject_of_iso {C : SSet.{u}} {κ : Cardinal.{v}}
    {x y : C _⦋0⦌} (h : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hy : IsKappaCompactObject.{u, v, w} κ y) :
    IsKappaCompactObject.{u, v, w} κ x :=
  IsKappaCompactObject.of_retract ⟨h.hom, h.inv, h.hom_inv_id⟩ hy

theorem preservesKappaCompactObjects_iff_of_areHomotopic
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    {f g : C ⟶ D} (hfg : AreHomotopic f g) :
    PreservesKappaCompactObjects.{u, v, w} κ f ↔ PreservesKappaCompactObjects.{u, v, w} κ g := by
  constructor
  · intro hf x hx
    obtain ⟨iso⟩ := areHomotopic_vertexIso hfg x
    exact isKappaCompactObject_of_iso iso.symm (hf x hx)
  · intro hg x hx
    obtain ⟨iso⟩ := areHomotopic_vertexIso hfg x
    exact isKappaCompactObject_of_iso iso (hg x hx)

theorem isKappaCompactObject_map_iff_of_categoricalEquivalences
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (x : C _⦋0⦌) :
    IsKappaCompactObject.{u, v, w} κ (e.app (op ⦋0⦌) x) ↔
      IsKappaCompactObject.{u, v, w} κ x := by
  have hD : HasSmallKappaFilteredColimits.{u, v, w} D κ :=
    hasSmallKappaFilteredColimits_of_categoricalEquivalences he hC
  obtain ⟨g, hge, heg⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨e, heg, hge⟩
  have hForward (A B : SSet.{u}) [A.Quasicategory] [B.Quasicategory]
      (f : A ⟶ B) (hf : categoricalEquivalences f)
      (hA : HasSmallKappaFilteredColimits.{u, v, w} A κ)
      (hB : HasSmallKappaFilteredColimits.{u, v, w} B κ)
      (a : A _⦋0⦌) (ha : IsKappaCompactObject.{u, v, w} κ a) :
      IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) a) := by
    obtain ⟨fInv, hif, hfi⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
    have hfInv : categoricalEquivalences fInv :=
      (categoricalEquivalences_iff_exists_inverse fInv).2 ⟨f, hfi, hif⟩
    have hAdj : IsQuasicategoryLeftAdjoint f fInv :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hif)
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfi)
    have hCont : IsSmallKappaContinuous.{u, v, w} fInv κ :=
      ⟨hB, inferInstance, fun _ c hc ↦
        (isColimitDiagram_comp_iff_of_categoricalEquivalences hfInv c).2 hc⟩
    exact hAdj.isKappaCompactObject_image hCont ha
  constructor
  · intro hex
    have hgx := hForward D C g hg hD hC (e.app (op ⦋0⦌) x) hex
    obtain ⟨iso⟩ := areHomotopic_vertexIso ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hge) x
    exact isKappaCompactObject_of_iso iso.symm hgx
  · exact hForward C D e he hC hD x

theorem preservesKappaCompactObjects_of_categoricalEquivalences
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    PreservesKappaCompactObjects.{u, v, w} κ e :=
  fun x hx ↦ (isKappaCompactObject_map_iff_of_categoricalEquivalences he hC x).2 hx

/-- Restrict a `κ`-compact-preserving functor `f : C ⟶ D` to `C^κ ⟶ D^κ`. -/
def kappaCompactMap {C D : SSet.{u}} {κ : Cardinal.{v}} (f : C ⟶ D)
    (hf : PreservesKappaCompactObjects.{u, v, w} κ f) :
    (kappaCompactObjectSubcategory.{u, v, w} C κ : SSet.{u}) ⟶
      (kappaCompactObjectSubcategory.{u, v, w} D κ : SSet.{u}) :=
  Subcomplex.lift ((kappaCompactObjectSubcategory.{u, v, w} C κ).ι ≫ f)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      hf x.val ((mem_fullSubcategory_obj_zero _ x.val).1 x.property))

@[reassoc (attr := simp)]
theorem kappaCompactMap_ι {C D : SSet.{u}} {κ : Cardinal.{v}} (f : C ⟶ D)
    (hf : PreservesKappaCompactObjects.{u, v, w} κ f) :
    kappaCompactMap.{u, v, w} f hf ≫ (kappaCompactObjectSubcategory.{u, v, w} D κ).ι =
      (kappaCompactObjectSubcategory.{u, v, w} C κ).ι ≫ f :=
  Subcomplex.lift_ι _ _

theorem categoricalEquivalences_kappaCompactMap
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    categoricalEquivalences (kappaCompactMap.{u, v, w} e
      (preservesKappaCompactObjects_of_categoricalEquivalences he hC)) := by
  let f := kappaCompactMap.{u, v, w} e
    (preservesKappaCompactObjects_of_categoricalEquivalences he hC)
  have hff : SimplicialMap.IsFullyFaithful f := by
    have hComp : SimplicialMap.IsFullyFaithful
        ((kappaCompactObjectSubcategory.{u, v, w} C κ).ι ≫ e) :=
      isFullyFaithful_comp (isFullyFaithful_fullSubcategory_ι _)
        (isFullyFaithful_of_categoricalEquivalences he)
    rw [← kappaCompactMap_ι e (preservesKappaCompactObjects_of_categoricalEquivalences he hC)] at hComp
    exact isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcategory_ι _) hComp
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse f).2
  refine ⟨⟨fun y ↦ ?_⟩,
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap f).1 hff⟩
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  have hesse := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse e).1 he).1
  obtain ⟨x₀, ⟨iso⟩⟩ := hesse.mem_essImage (HomotopyCategory.mk y.val)
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x₀
  have hx : IsKappaCompactObject.{u, v, w} κ x :=
    (isKappaCompactObject_map_iff_of_categoricalEquivalences he hC x).1
      (isKappaCompactObject_of_iso iso ((mem_fullSubcategory_obj_zero _ y.val).1 y.property))
  let x' : (kappaCompactObjectSubcategory.{u, v, w} C κ : SSet.{u}) _⦋0⦌ :=
    ⟨x, (mem_fullSubcategory_obj_zero _ x).2 hx⟩
  have hFull := (isFullyFaithful_fullSubcategory_ι (C := D)
    (fun X ↦ IsKappaCompactObject.{u, v, w} κ (HomotopyCategory.objEquiv X))).ordinary.some
  refine ⟨HomotopyCategory.mk x', ⟨hFull.preimageIso iso⟩⟩

/-! ### Section 2: `Ind_κ(C₀)^κ` as idempotent completion of `C₀↑` -/

private theorem indYonedaEmbedding_eq_printedIndYoneda (C₀ : SSet.{u}) [C₀.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    indYonedaEmbedding C₀ κ hκ = printedIndYoneda C₀ hκ := by
  apply (cancel_mono (indObjects C₀ κ).ι).1
  rw [indYonedaEmbedding_ι, printedIndYoneda_ι]

/-- Canonical factorization of `indYonedaEmbedding C₀ κ hκ : C₀↑ ⟶ Ind_κ(C₀)` through the full
subcategory `Ind_κ(C₀)^κ` of `κ`-compact objects. -/
def indYonedaToCompact (C₀ : SSet.{u}) [C₀.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    (SSet.uliftFunctor.{u + 1, u}).obj C₀ ⟶
      (kappaCompactObjectSubcategory.{u + 1, v, u} (indObjects C₀ κ : SSet.{u + 1}) κ : SSet.{u + 1}) :=
  Subcomplex.lift (indYonedaEmbedding C₀ κ hκ)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      rw [indYonedaEmbedding_eq_printedIndYoneda]
      exact isKappaCompactObject_printedIndYonedaVertex hκ x.down)

@[reassoc (attr := simp)]
theorem indYonedaToCompact_ι (C₀ : SSet.{u}) [C₀.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) :
    indYonedaToCompact C₀ hκ ≫
        (kappaCompactObjectSubcategory.{u + 1, v, u} (indObjects C₀ κ : SSet.{u + 1}) κ).ι =
      indYonedaEmbedding C₀ κ hκ :=
  Subcomplex.lift_ι _ _

/-- `indYonedaToCompact C₀ hκ` agrees with the literal corestricted Yoneda map
`HigherToposTheory.printedCompactIndYoneda C₀ hκ` of HTT Lemma 5.4.2.4. -/
theorem indYonedaToCompact_eq_printedCompactIndYoneda (C₀ : SSet.{u}) [C₀.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    indYonedaToCompact C₀ hκ = HigherToposTheory.printedCompactIndYoneda C₀ hκ := by
  apply (cancel_mono (HigherToposTheory.compactIndObjects C₀ κ).ι).1
  change indYonedaToCompact C₀ hκ ≫
      (kappaCompactObjectSubcategory.{u + 1, v, u} (indObjects C₀ κ : SSet.{u + 1}) κ).ι =
    HigherToposTheory.printedCompactIndYoneda C₀ hκ ≫
      (HigherToposTheory.compactIndObjects C₀ κ).ι
  rw [indYonedaToCompact_ι, HigherToposTheory.printedCompactIndYoneda_ι,
    indYonedaEmbedding_eq_printedIndYoneda]

private theorem isColimitDiagram_of_fullSubcategory_ι {K C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory)
    (q : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{u}))
    (hq : IsColimitDiagram (q ≫ (fullSubcategory C P).ι)) : IsColimitDiagram q := by
  let i := (fullSubcategory C P).ι
  let p := simplicialJoinInl K Δ[0] ≫ q
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let d := (simplicialUndercategoryPostcomp p i).app (op ⦋0⦌) c
  have hc : (simplicialUndercategoryVertexEquiv p c).val = q := by
    rw [Equiv.apply_symm_apply]
  have hd : (simplicialUndercategoryVertexEquiv (p ≫ i) d).val = q ≫ i := by
    have hy : SSet.yonedaEquiv.symm d =
        SSet.yonedaEquiv.symm c ≫ simplicialUndercategoryPostcomp p i := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialUndercategoryVertexEquiv_apply_val, hy, simplicialUndercategoryHomEquiv_postcomp,
      ← simplicialUndercategoryVertexEquiv_apply_val, hc]
  rw [← hc]
  apply (isInfinityColimit_iff_isColimitDiagram p c).1
  apply isInfinityColimit_of_fullSubcategory P p c
  change IsInfinityColimit (p ≫ i) d
  rw [isInfinityColimit_iff_isColimitDiagram (p ≫ i) d, hd]
  exact hq

/-- For every small quasicategory `C₀` and regular cardinal `κ`, the Yoneda map
`indYonedaToCompact C₀ hκ : C₀↑ ⟶ Ind_κ(C₀)^κ` is an idempotent completion
(via HTT Lemma 5.4.2.4, `HigherToposTheory.printedCompactIndYoneda_isIdempotentCompletion`). -/
theorem isIdempotentCompletion_indYonedaToCompact (C₀ : SSet.{u}) [C₀.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsIdempotentCompletion (indYonedaToCompact C₀ hκ) := by
  rw [indYonedaToCompact_eq_printedCompactIndYoneda]
  exact HigherToposTheory.printedCompactIndYoneda_isIdempotentCompletion C₀ hκ

/-- Every `κ`-accessible quasicategory has essentially `u`-small, idempotent-complete `C^κ`. -/
theorem isEssentiallySmall_and_isIdempotentComplete_kappaCompact
    {C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hC : IsIndKappaAccessible.{u, v} C κ) :
    IsEssentiallySmallQuasicategory.{u}
        (kappaCompactObjectSubcategory.{u + 1, v, u} C κ : SSet.{u + 1}) ∧
      IsIdempotentComplete
        (kappaCompactObjectSubcategory.{u + 1, v, u} C κ : SSet.{u + 1}) := by
  obtain ⟨C₀, _, e, he⟩ := hC
  have hIC := isIdempotentCompletion_indYonedaToCompact C₀ hκ
  have hSmallInd : IsEssentiallySmallQuasicategory.{u}
      (kappaCompactObjectSubcategory.{u + 1, v, u} (indObjects C₀ κ : SSet.{u + 1}) κ : SSet.{u + 1}) :=
    (hIC.locallySmall_and_essentiallySmall C₀).2
  have heK := categoricalEquivalences_kappaCompactMap.{u + 1, v, u} he
    (hasSmallKappaFilteredColimits_indObjects C₀ hκ)
  exact ⟨isEssentiallySmallQuasicategory_of_categoricalEquivalences heK hSmallInd,
    isIdempotentComplete_of_categoricalEquivalences heK hIC.isIdempotentComplete⟩

/-! ### Section 3: `κ`-small colimits on `X^κ` and on idempotent completions (all regular `κ`) -/

/-- If `X : SSet.{u + 1}` admits `u`-small colimits and `κ : Cardinal.{u}` is regular, then the
full subcategory `X^κ` of `κ`-compact objects is `κ`-closed and its inclusion `X^κ ↪ X` preserves
`κ`-small colimits. -/
theorem isKappaClosed_and_preserves_kappaCompactObjectSubcategory
    {X : SSet.{u + 1}} [X.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hX : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} X) :
    IsKappaClosed (kappaCompactObjectSubcategory.{u + 1, u, u} X κ : SSet.{u + 1}) κ ∧
      PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
        (kappaCompactObjectSubcategory.{u + 1, u, u} X κ).ι := by
  have hFilt : HasSmallKappaFilteredColimits.{u + 1, u, u} X κ :=
    ⟨inferInstance, hκ, fun {K} hK _ p ↦ hX hK p⟩
  refine ⟨⟨inferInstance, hκ, fun {K} hK p ↦ ?_⟩, fun {K} hK c hc ↦ ?_⟩
  · have hSmallK : FunctorToTypes.Small.{u} K := small_of_isKappaSmall hκ hK
    obtain ⟨q, hq, hqCol⟩ := hX hSmallK (p ≫ (kappaCompactObjectSubcategory.{u + 1, u, u} X κ).ι)
    have hV : ∀ x : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ
        ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x) := by
      intro x
      rw [hq]
      exact (mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) x).property
    obtain ⟨_, c, hcι, hcCol⟩ := hqCol.isKappaCompactObject_and_lift_of_vertexwise hFilt hK hV
    have hcBase : simplicialRightConeDiagram.app K ≫ c = p :=
      (cancel_mono (kappaCompactObjectSubcategory.{u + 1, u, u} X κ).ι).1 (by
        rw [Category.assoc, hcι, hq])
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hcBase⟩, ?_⟩
    rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  · have hSmallK : FunctorToTypes.Small.{u} K := small_of_isKappaSmall hκ hK
    let p := simplicialRightConeDiagram.app K ≫ c
    obtain ⟨q, hq, hqCol⟩ := hX hSmallK (p ≫ (kappaCompactObjectSubcategory.{u + 1, u, u} X κ).ι)
    have hV : ∀ x : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ
        ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x) := by
      intro x
      rw [hq]
      exact (mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) x).property
    obtain ⟨_, c', hc'ι, hc'Col⟩ := hqCol.isKappaCompactObject_and_lift_of_vertexwise hFilt hK hV
    have hc'Base : simplicialRightConeDiagram.app K ≫ c' = p :=
      (cancel_mono (kappaCompactObjectSubcategory.{u + 1, u, u} X κ).ι).1 (by
        rw [Category.assoc, hc'ι, hq])
    have hHom : AreHomotopic c' c := areHomotopic_of_isColimitDiagram_same_base hc'Col hc hc'Base
    exact (isColimitDiagram_iff_of_areHomotopic (hHom.comp_right _)).1 (hc'ι.symm ▸ hqCol)

theorem isKappaClosed_ulift_iff {C : SSet.{u}} {κ : Cardinal.{u}} :
    IsKappaClosed ((SSet.uliftFunctor.{u + 1, u}).obj C) κ ↔ IsKappaClosed C κ := by
  constructor
  · intro h
    refine ⟨(quasicategory_ulift_iff C).1 h.quasicategory, h.isRegular, fun {K} hK p ↦ ?_⟩
    have hK' : IsKappaSmall ((SSet.uliftFunctor.{u + 1, u}).obj K) κ :=
      (isKappaSmall_ulift_iff K κ).2 hK
    obtain ⟨c, hbase, hcol⟩ := h.exists_colimitDiagram hK' ((SSet.uliftFunctor.{u + 1, u}).map p)
    let e := uliftJoinStdIso.{u, u + 1} K ⦋0⦌
    obtain ⟨c₀, hc₀⟩ := (fullyFaithfulSSetULift.{u, u + 1}).map_surjective (e.hom ≫ c)
    have hc₀Base : simplicialRightConeDiagram.app K ≫ c₀ = p := by
      apply (fullyFaithfulSSetULift.{u, u + 1}).map_injective
      rw [Functor.map_comp, hc₀, ← Category.assoc]
      have hinl : (SSet.uliftFunctor.{u + 1, u}).map (simplicialRightConeDiagram.app K) ≫ e.hom =
          simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj K) :=
        uliftJoinStdIso_inl K ⦋0⦌
      rw [hinl]
      exact hbase
    have hc₀Col : IsColimitDiagram c₀ := by
      apply (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c₀).1
      have hLift : IndAmbient.liftCone.{u, u + 1} c₀ = c := by
        unfold IndAmbient.liftCone
        change e.inv ≫ (SSet.uliftFunctor.{u + 1, u}).map c₀ = c
        rw [hc₀, Iso.inv_hom_id_assoc]
      exact hLift.symm ▸ hcol
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c₀, hc₀Base⟩, ?_⟩
    rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  · intro h
    let : C.Quasicategory := h.quasicategory
    let : (IndAmbient.lift.{u, u + 1}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
    refine ⟨(quasicategory_ulift_iff C).2 inferInstance, h.isRegular, fun {K} hK p ↦ ?_⟩
    have : FunctorToTypes.Small.{u} K := small_of_isKappaSmall h.isRegular hK
    let eK := IndAmbient.shrinkLiftIso.{u, u + 1} K
    let K₀ : SSet.{u} := FunctorToTypes.shrink.{u} K
    have hK₀ : IsKappaSmall K₀ κ := by
      apply (isKappaSmall_ulift_iff K₀ κ).1
      refine hK.of_injective (fun x : ((SSet.uliftFunctor.{u + 1, u}).obj K₀).N ↦
        SSet.N.mk (eK.hom.app _ x.simplex) ?_) ?_
      · intro hdeg
        rcases hdeg with ⟨m, hm, f, y, hy⟩
        apply x.nonDegenerate
        refine ⟨m, hm, f, eK.inv.app _ y, ?_⟩
        have hnat := NatTrans.naturality_apply eK.inv f.op y
        rw [← hnat, hy]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app eK.hom_inv_id _) x.simplex
      · intro x y hxy
        have hdim : x.dim = y.dim := congrArg (fun z : K.N ↦ z.dim) hxy
        obtain ⟨n, ⟨sx, hsx⟩, rfl⟩ := x.mk_surjective
        obtain ⟨m, ⟨sy, hsy⟩, rfl⟩ := y.mk_surjective
        obtain rfl : n = m := hdim
        have hs : eK.hom.app (op ⦋n⦌) sx = eK.hom.app (op ⦋n⦌) sy := by
          have hSig := congrArg (fun z : K.N ↦ (⟨z.dim, z.simplex⟩ : Σ k : ℕ, K _⦋k⦌)) hxy
          exact eq_of_heq (Sigma.mk.inj hSig).2
        have hEq : sx = sy := by
          have := congrArg (eK.inv.app (op ⦋n⦌)) hs
          simpa [ConcreteCategory.congr_hom (NatTrans.congr_app eK.hom_inv_id (op ⦋n⦌))] using this
        subst hEq
        rfl
    obtain ⟨p₀, hp₀⟩ := (fullyFaithfulSSetULift.{u, u + 1}).map_surjective (eK.hom ≫ p)
    obtain ⟨c₀, hc₀Base, hc₀Col⟩ := h.exists_colimitDiagram hK₀ p₀
    let c : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C :=
      simplicialRightConeFunctor.map eK.inv ≫ IndAmbient.liftCone.{u, u + 1} c₀
    have hcBase : simplicialRightConeDiagram.app K ≫ c = p := by
      dsimp only [c]
      rw [← Category.assoc]
      have hNat : simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map eK.inv =
          eK.inv ≫ simplicialRightConeDiagram.app (IndAmbient.lift.{u, u + 1}.obj K₀) :=
        (simplicialRightConeDiagram.naturality eK.inv).symm
      rw [hNat, Category.assoc, IndAmbient.liftCone_diagram,
        show simplicialRightConeDiagram.app K₀ ≫ c₀ = p₀ from hc₀Base]
      change eK.inv ≫ (SSet.uliftFunctor.{u + 1, u}).map p₀ = p
      rw [hp₀, Iso.inv_hom_id_assoc]
    have hcCol : IsColimitDiagram c :=
      (isColimitDiagram_restrict_iff (isCofinal_of_isIso eK.inv)
        (IndAmbient.liftCone.{u, u + 1} c₀)).1
        ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c₀).2 hc₀Col)
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hcBase⟩, ?_⟩
    rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]

/-- Preservation of `κ`-small colimits commutes with the universe lift `SSet.{u} ⥤ SSet.{u + 1}`
for any regular cardinal `κ : Cardinal.{u}`. -/
theorem preservesColimitsIndexedBy_isKappaSmall_ulift_iff {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular) (f : C ⟶ D) :
    PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
        ((SSet.uliftFunctor.{u + 1, u}).map f) ↔
      PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) f := by
  let : (IndAmbient.lift.{u, u + 1}.obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let : (IndAmbient.lift.{u, u + 1}.obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  constructor
  · intro hf K hK c hc
    apply (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} (c ≫ f)).1
    have hLiftComp : IndAmbient.liftCone.{u, u + 1} (c ≫ f) =
        IndAmbient.liftCone.{u, u + 1} c ≫ (SSet.uliftFunctor.{u + 1, u}).map f := by
      unfold IndAmbient.liftCone
      rw [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [hLiftComp]
    exact hf ((isKappaSmall_ulift_iff K κ).2 hK) (IndAmbient.liftCone.{u, u + 1} c)
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c).2 hc)
  · intro hf K hK c hc
    have : FunctorToTypes.Small.{u} K := small_of_isKappaSmall hκ hK
    let eK := IndAmbient.shrinkLiftIso.{u, u + 1} K
    let K₀ : SSet.{u} := FunctorToTypes.shrink.{u} K
    have hK₀ : IsKappaSmall K₀ κ := by
      apply (isKappaSmall_ulift_iff K₀ κ).1
      refine hK.of_injective (fun x : ((SSet.uliftFunctor.{u + 1, u}).obj K₀).N ↦
        SSet.N.mk (eK.hom.app _ x.simplex) ?_) ?_
      · intro hdeg
        rcases hdeg with ⟨m, hm, g, y, hy⟩
        apply x.nonDegenerate
        refine ⟨m, hm, g, eK.inv.app _ y, ?_⟩
        have hnat := NatTrans.naturality_apply eK.inv g.op y
        rw [← hnat, hy]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app eK.hom_inv_id _) x.simplex
      · intro x y hxy
        have hdim : x.dim = y.dim := congrArg (fun z : K.N ↦ z.dim) hxy
        obtain ⟨n, ⟨sx, hsx⟩, rfl⟩ := x.mk_surjective
        obtain ⟨m, ⟨sy, hsy⟩, rfl⟩ := y.mk_surjective
        obtain rfl : n = m := hdim
        have hs : eK.hom.app (op ⦋n⦌) sx = eK.hom.app (op ⦋n⦌) sy := by
          have hSig := congrArg (fun z : K.N ↦ (⟨z.dim, z.simplex⟩ : Σ k : ℕ, K _⦋k⦌)) hxy
          exact eq_of_heq (Sigma.mk.inj hSig).2
        have hEq : sx = sy := by
          have := congrArg (eK.inv.app (op ⦋n⦌)) hs
          simpa [ConcreteCategory.congr_hom (NatTrans.congr_app eK.hom_inv_id (op ⦋n⦌))] using this
        subst hEq
        rfl
    let eJ := uliftJoinStdIso.{u, u + 1} K₀ ⦋0⦌
    obtain ⟨c₀, hc₀⟩ := (fullyFaithfulSSetULift.{u, u + 1}).map_surjective
      (eJ.hom ≫ simplicialRightConeFunctor.map eK.hom ≫ c)
    have hConeEq : simplicialRightConeFunctor.map eK.inv ≫ IndAmbient.liftCone.{u, u + 1} c₀ = c := by
      unfold IndAmbient.liftCone
      change simplicialRightConeFunctor.map eK.inv ≫ eJ.inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map c₀ = c
      rw [hc₀, Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp_assoc, eK.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have hc₀Col : IsColimitDiagram c₀ :=
      (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c₀).1
        ((isColimitDiagram_restrict_iff (isCofinal_of_isIso eK.inv)
          (IndAmbient.liftCone.{u, u + 1} c₀)).2 (hConeEq.symm ▸ hc))
    have hPostEq : c ≫ (SSet.uliftFunctor.{u + 1, u}).map f =
        simplicialRightConeFunctor.map eK.inv ≫ IndAmbient.liftCone.{u, u + 1} (c₀ ≫ f) := by
      rw [← hConeEq, Category.assoc]
      congr 1
    rw [hPostEq]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso eK.inv)
      (IndAmbient.liftCone.{u, u + 1} (c₀ ≫ f))).1
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} (c₀ ≫ f)).2 (hf hK₀ c₀ hc₀Col))

/-- **Key observation in the proof of HTT Proposition 5.5.7.10 (all regular `κ`, including `κ = ω`)**:
for a small `κ`-closed quasicategory `C₀ : SSet.{u}` and any idempotent completion `f : C₀↑ ⟶ D`,
`D` is `κ`-closed and `f` preserves `κ`-small colimits. -/
theorem IsIdempotentCompletion.isKappaClosed_and_preserves_of_small
    {C₀ : SSet.{u}} {D : SSet.{u + 1}} [D.Quasicategory] {κ : Cardinal.{u}}
    (hC₀ : IsKappaClosed C₀ κ)
    {f : (SSet.uliftFunctor.{u + 1, u}).obj C₀ ⟶ D} (hf : IsIdempotentCompletion f) :
    IsKappaClosed D κ ∧ PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) f := by
  let : C₀.Quasicategory := hC₀.quasicategory
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C₀
  let : U.Quasicategory := (quasicategory_ulift_iff C₀).2 inferInstance
  have hκ := hC₀.isRegular
  have hIndColim := admitsColimitsIndexedBy_smallShapes_indObjects hC₀
  have ⟨hIndKClosed, hIndKPres⟩ :=
    isKappaClosed_and_preserves_kappaCompactObjectSubcategory hκ hIndColim
  have hIC := isIdempotentCompletion_indYonedaToCompact C₀ hκ
  obtain ⟨g, hg, hfg⟩ := hIC.exists_comparison hf
  have hDClosed : IsKappaClosed D κ := hIndKClosed.of_categoricalEquivalences hg
  have hPresIndJ : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
      (indYonedaToCompact C₀ hκ) := by
    intro K hK c hc
    have hComp : IsColimitDiagram ((c ≫ indYonedaToCompact C₀ hκ) ≫
        (kappaCompactObjectSubcategory.{u + 1, u, u} (indObjects C₀ κ : SSet.{u + 1}) κ).ι) := by
      rw [Category.assoc, indYonedaToCompact_ι]
      exact preservesColimitsIndexedBy_indYonedaEmbedding hκ hK c hc
    exact isColimitDiagram_of_fullSubcategory_ι _ _ hComp
  have hHom : AreHomotopic (indYonedaToCompact C₀ hκ ≫ g) f :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfg
  have hPresF : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) f :=
    (preservesColimitsIndexedBy_of_areHomotopic hHom).1
      (preservesColimitsIndexedBy_comp hPresIndJ
        (preservesColimitsIndexedBy_of_categoricalEquivalences _ hg))
  exact ⟨hDClosed, hPresF⟩

/-- Generalization of `IsIdempotentCompletion.isKappaClosed_and_preserves_of_small` to any
essentially `u`-small `κ`-closed quasicategory `C : SSet.{u + 1}` (all regular `κ`, including
`κ = ω`). -/
theorem IsIdempotentCompletion.isKappaClosed_and_preserves
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{u}}
    (hSmall : IsEssentiallySmallQuasicategory.{u} C) (hC : IsKappaClosed C κ)
    {f : C ⟶ D} (hf : IsIdempotentCompletion f) :
    IsKappaClosed D κ ∧ PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) f := by
  obtain ⟨C₀, _, e, he⟩ := isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.1 hSmall
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C₀
  let : U.Quasicategory := (quasicategory_ulift_iff C₀).2 inferInstance
  obtain ⟨eInv, heInvE, heEInv⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have heInv : categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, heEInv, heInvE⟩
  have hC₀ : IsKappaClosed C₀ κ := isKappaClosed_ulift_iff.1 (hC.of_categoricalEquivalences heInv)
  have hef : IsIdempotentCompletion (e ≫ f) := by
    refine ⟨isFullyFaithful_comp (isFullyFaithful_of_categoricalEquivalences he) hf.isFullyFaithful,
      hf.isIdempotentComplete, fun y ↦ ?_⟩
    obtain ⟨x, ⟨r⟩⟩ := hf.retractDense y
    have hesse := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse e).1 he).1
    obtain ⟨x₀, ⟨iso⟩⟩ := hesse.mem_essImage (HomotopyCategory.mk x)
    obtain ⟨u₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x₀
    let iso' := (SSet.mapHomotopyCategory f).mapIso iso
    exact ⟨u₀, ⟨{
      i := r.i ≫ iso'.inv
      r := iso'.hom ≫ r.r
      retract := by rw [Category.assoc, Iso.inv_hom_id_assoc]; exact r.retract }⟩⟩
  obtain ⟨hD, hPresEF⟩ := IsIdempotentCompletion.isKappaClosed_and_preserves_of_small hC₀ hef
  have hHom : AreHomotopic (eInv ≫ (e ≫ f)) f := by
    rw [← Category.assoc]
    simpa only [Category.id_comp] using
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heEInv).comp_right f
  have hPresF : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) f :=
    (preservesColimitsIndexedBy_of_areHomotopic hHom).1
      (preservesColimitsIndexedBy_comp
        (preservesColimitsIndexedBy_of_categoricalEquivalences _ heInv) hPresEF)
  exact ⟨hD, hPresF⟩

/-- Given an idempotent completion `f : C ⟶ D` of an essentially `u`-small `κ`-closed quasicategory
`C` and an essentially `u`-small, idempotent-complete, `κ`-closed target `E`, a functor `g : D ⟶ E`
preserves `κ`-small colimits precisely when `f ≫ g` does. -/
theorem preservesKappaSmallColimits_comp_iff_of_isIdempotentCompletion
    {C D E : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {κ : Cardinal.{u}}
    (hSmallC : IsEssentiallySmallQuasicategory.{u} C) (hC : IsKappaClosed C κ)
    {f : C ⟶ D} (hf : IsIdempotentCompletion f)
    (hSmallE : IsEssentiallySmallQuasicategory.{u} E) (hIdemE : IsIdempotentComplete E)
    (hE : IsKappaClosed E κ) (g : D ⟶ E) :
    PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) g ↔
      PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) (f ≫ g) := by
  have ⟨_, hPresF⟩ := IsIdempotentCompletion.isKappaClosed_and_preserves hSmallC hC hf
  refine ⟨fun hg ↦ preservesColimitsIndexedBy_comp hPresF hg, fun hfg ↦ ?_⟩
  obtain ⟨C₀, _, eC, heC⟩ := isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.1 hSmallC
  obtain ⟨E₀, _, eE, heE⟩ := isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.1 hSmallE
  let UC := (SSet.uliftFunctor.{u + 1, u}).obj C₀
  let UE := (SSet.uliftFunctor.{u + 1, u}).obj E₀
  let : UC.Quasicategory := (quasicategory_ulift_iff C₀).2 inferInstance
  let : UE.Quasicategory := (quasicategory_ulift_iff E₀).2 inferInstance
  obtain ⟨eCInv, heCInv1, heCInv2⟩ := (categoricalEquivalences_iff_exists_inverse eC).1 heC
  have heCInv : categoricalEquivalences eCInv :=
    (categoricalEquivalences_iff_exists_inverse eCInv).2 ⟨eC, heCInv2, heCInv1⟩
  obtain ⟨eEInv, heEInv1, heEInv2⟩ := (categoricalEquivalences_iff_exists_inverse eE).1 heE
  have heEInv : categoricalEquivalences eEInv :=
    (categoricalEquivalences_iff_exists_inverse eEInv).2 ⟨eE, heEInv2, heEInv1⟩
  have hC₀ : IsKappaClosed C₀ κ := isKappaClosed_ulift_iff.1 (hC.of_categoricalEquivalences heCInv)
  have hE₀ : IsKappaClosed E₀ κ := isKappaClosed_ulift_iff.1 (hE.of_categoricalEquivalences heEInv)
  have hκ := hC.isRegular
  let IE := (indObjects E₀ κ : SSet.{u + 1})
  have hIEColim : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} IE :=
    admitsColimitsIndexedBy_smallShapes_indObjects hE₀
  have hIEIdem : IsIdempotentComplete IE :=
    hasSmallKappaFilteredColimits_isIdempotentComplete
      (hasSmallKappaFilteredColimits_indObjects E₀ hκ)
  -- Embed `E ⟶ IE` via `eEInv ≫ indYonedaEmbedding E₀ κ hκ` (fully faithful, preserves `κ`-small colimits).
  let jE : E ⟶ IE := eEInv ≫ indYonedaEmbedding E₀ κ hκ
  have hPresJE : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) jE :=
    preservesColimitsIndexedBy_comp
      (preservesColimitsIndexedBy_of_categoricalEquivalences _ heEInv)
      (fun _ hK c hc ↦ preservesColimitsIndexedBy_indYonedaEmbedding hκ hK c hc)
  -- Compare `D` with `Ind_κ(C₀)^κ` under `UC`.
  have hef : IsIdempotentCompletion (eC ≫ f) := by
    refine ⟨isFullyFaithful_comp (isFullyFaithful_of_categoricalEquivalences heC) hf.isFullyFaithful,
      hf.isIdempotentComplete, fun y ↦ ?_⟩
    obtain ⟨x, ⟨r⟩⟩ := hf.retractDense y
    have hesse := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse eC).1 heC).1
    obtain ⟨x₀, ⟨iso⟩⟩ := hesse.mem_essImage (HomotopyCategory.mk x)
    obtain ⟨u₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x₀
    let iso' := (SSet.mapHomotopyCategory f).mapIso iso
    exact ⟨u₀, ⟨{
      i := r.i ≫ iso'.inv
      r := iso'.hom ≫ r.r
      retract := by rw [Category.assoc, Iso.inv_hom_id_assoc]; exact r.retract }⟩⟩
  have hIC := isIdempotentCompletion_indYonedaToCompact C₀ hκ
  obtain ⟨φ, hφ, hφEq⟩ := hIC.exists_comparison hef
  obtain ⟨φInv, hφInv1, hφInv2⟩ := (categoricalEquivalences_iff_exists_inverse φ).1 hφ
  have hφInv : categoricalEquivalences φInv :=
    (categoricalEquivalences_iff_exists_inverse φInv).2 ⟨φ, hφInv2, hφInv1⟩
  -- Extend `eC ≫ (f ≫ g) ≫ jE : UC ⟶ IE` to a small-colimit-preserving functor `G : Ind_κ(C₀) ⟶ IE`.
  obtain ⟨r, hrι, hrCat⟩ := exists_smallColimit_restriction_equivalence hC₀ hIEColim
  have hBasePres : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
      (eC ≫ (f ≫ g) ≫ jE) :=
    preservesColimitsIndexedBy_comp
      (preservesColimitsIndexedBy_of_categoricalEquivalences _ heC)
      (preservesColimitsIndexedBy_comp hfg hPresJE)
  let baseV : (rexFunctorCategory κ UC IE : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv UC IE (eC ≫ (f ≫ g) ≫ jE),
      (functionSpaceVertexEquiv_mem_functorsPreservingColimits _).2 hBasePres⟩
  let : (functorsPreservingColimits smallShapes.{u, u + 1}
      (indObjects C₀ κ : SSet.{u + 1}) IE : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (functorsPreservingColimits (fun K ↦ IsKappaSmall K κ) UC IE : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hessR := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse r).1 hrCat).1
  obtain ⟨GV₀, ⟨isoG⟩⟩ := hessR.mem_essImage (HomotopyCategory.mk baseV)
  obtain ⟨GV, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective GV₀
  let G : (indObjects C₀ κ : SSet.{u + 1}) ⟶ IE :=
    (functionSpaceVertexEquiv _ IE).symm GV.val
  have hGPres : PreservesColimitsIndexedBy smallShapes.{u, u + 1} G := by
    have hv := GV.property
    rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv _ IE) GV.val,
      functionSpaceVertexEquiv_mem_functorsPreservingColimits] at hv
    exact hv
  have hGOnUC : AreHomotopic (indYonedaEmbedding C₀ κ hκ ≫ G) (eC ≫ (f ≫ g) ≫ jE) := by
    have hIsoAmb := (SSet.mapHomotopyCategory (rexFunctorCategory κ UC IE).ι).mapIso isoG
    have hL : (rexFunctorCategory κ UC IE).ι.app (op ⦋0⦌) (r.app (op ⦋0⦌) GV) =
        functionSpaceVertexEquiv UC IE (indYonedaEmbedding C₀ κ hκ ≫ G) := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hrι (op ⦋0⦌)) GV
      change (rexFunctorCategory κ UC IE).ι.app (op ⦋0⦌) (r.app (op ⦋0⦌) GV) =
        ((pre (indYonedaEmbedding C₀ κ hκ)).app IE).app (op ⦋0⦌) GV.val at h1
      rw [h1, ← Equiv.apply_symm_apply (functionSpaceVertexEquiv _ IE) GV.val,
        functionSpaceVertexEquiv_pre]
    have hR : (rexFunctorCategory κ UC IE).ι.app (op ⦋0⦌) baseV =
        functionSpaceVertexEquiv UC IE (eC ≫ (f ≫ g) ≫ jE) := rfl
    have hIso' : HomotopyCategory.mk (functionSpaceVertexEquiv UC IE (indYonedaEmbedding C₀ κ hκ ≫ G)) ≅
        HomotopyCategory.mk (functionSpaceVertexEquiv UC IE (eC ≫ (f ≫ g) ≫ jE)) :=
      eqToIso (congrArg HomotopyCategory.mk hL.symm) ≪≫ hIsoAmb ≪≫
        eqToIso (congrArg HomotopyCategory.mk hR)
    exact ⟨hIso'⟩
  -- Restrict `G` to `D` via `φInv ≫ Ind_κ(C₀)^κ.ι ≫ G`, which preserves `κ`-small colimits!
  let G_D : D ⟶ IE := φInv ≫ (kappaCompactObjectSubcategory.{u + 1, u, u} (indObjects C₀ κ : SSet.{u + 1}) κ).ι ≫ G
  have hG_DPres : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) G_D := by
    have ⟨_, hIndKPres⟩ := isKappaClosed_and_preserves_kappaCompactObjectSubcategory hκ
      (admitsColimitsIndexedBy_smallShapes_indObjects hC₀)
    have hG_Rex : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) G :=
      fun K hK c hc ↦ hGPres (small_of_isKappaSmall hκ hK) c hc
    exact preservesColimitsIndexedBy_comp
      (preservesColimitsIndexedBy_of_categoricalEquivalences _ hφInv)
      (preservesColimitsIndexedBy_comp hIndKPres hG_Rex)
  -- Show `AreHomotopic G_D (g ≫ jE)` using `isCategoricalEquivalence_pre_idempotentCompletion`!
  have hAgreeOnUC : AreHomotopic ((eC ≫ f) ≫ G_D) ((eC ≫ f) ≫ (g ≫ jE)) := by
    have hφH : AreHomotopic (indYonedaToCompact C₀ hκ ≫ φ) (eC ≫ f) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hφEq
    have hφInvH : AreHomotopic (φ ≫ φInv) (𝟙 _) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hφInv1
    have h1 : AreHomotopic ((eC ≫ f) ≫ G_D) (indYonedaEmbedding C₀ κ hκ ≫ G) := by
      have ha : AreHomotopic ((eC ≫ f) ≫ G_D) ((indYonedaToCompact C₀ hκ ≫ φ) ≫ G_D) :=
        hφH.symm.comp_right G_D
      have hb : ((indYonedaToCompact C₀ hκ ≫ φ) ≫ G_D) =
          indYonedaToCompact C₀ hκ ≫ (φ ≫ φInv) ≫
            (kappaCompactObjectSubcategory.{u + 1, u, u} (indObjects C₀ κ : SSet.{u + 1}) κ).ι ≫ G := by
        simp only [G_D, Category.assoc]
      have hc : AreHomotopic
          (indYonedaToCompact C₀ hκ ≫ (φ ≫ φInv) ≫
            (kappaCompactObjectSubcategory.{u + 1, u, u} (indObjects C₀ κ : SSet.{u + 1}) κ).ι ≫ G)
          (indYonedaToCompact C₀ hκ ≫
            (kappaCompactObjectSubcategory.{u + 1, u, u} (indObjects C₀ κ : SSet.{u + 1}) κ).ι ≫ G) := by
        simpa only [Category.id_comp] using (hφInvH.comp_right _).comp_left _
      have hd : indYonedaToCompact C₀ hκ ≫
            (kappaCompactObjectSubcategory.{u + 1, u, u} (indObjects C₀ κ : SSet.{u + 1}) κ).ι ≫ G =
          indYonedaEmbedding C₀ κ hκ ≫ G := by
        rw [← Category.assoc, indYonedaToCompact_ι]
      exact ha.trans ((hb ▸ hc).trans (hd ▸ AreHomotopic.refl _))
    exact h1.trans (hGOnUC.trans (by simp only [Category.assoc]; exact AreHomotopic.refl _))
  have hPreEq : categoricalEquivalences ((pre (eC ≫ f)).app IE) :=
    (isCategoricalEquivalence_pre_idempotentCompletion (eC ≫ f)
      hef.isFullyFaithful hef.isIdempotentComplete hIEIdem hef.retractDense).categoricalEquivalences
  have hPreFF := (isFullyFaithful_of_categoricalEquivalences hPreEq).ordinary.some
  have hGDEq : AreHomotopic G_D (g ≫ jE) := by
    have hPreIso : HomotopyCategory.mk (((pre (eC ≫ f)).app IE).app (op ⦋0⦌) (functionSpaceVertexEquiv D IE G_D)) ≅
        HomotopyCategory.mk (((pre (eC ≫ f)).app IE).app (op ⦋0⦌) (functionSpaceVertexEquiv D IE (g ≫ jE))) := by
      rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre]
      exact hAgreeOnUC.some
    exact ⟨hPreFF.preimageIso hPreIso⟩
  have hgjEPres : PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) (g ≫ jE) :=
    (preservesColimitsIndexedBy_of_areHomotopic hGDEq).1 hG_DPres
  -- Reflect `κ`-small colimits along `jE : E ⟶ IE` (which is fully faithful & preserves `κ`-small colimits).
  intro K hK c hc
  obtain ⟨q, hqBase, hqCol⟩ := hE.exists_colimitDiagram hK (simplicialRightConeDiagram.app K ≫ (c ≫ g))
  have hqJE : IsColimitDiagram (q ≫ jE) := hPresJE hK q hqCol
  have hcJE : IsColimitDiagram ((c ≫ g) ≫ jE) := by
    rw [Category.assoc]
    exact hgjEPres hK c hc
  have hSameBase : simplicialRightConeDiagram.app K ≫ (q ≫ jE) =
      simplicialRightConeDiagram.app K ≫ ((c ≫ g) ≫ jE) := by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ jE) hqBase
  have hJEHom : AreHomotopic (q ≫ jE) ((c ≫ g) ≫ jE) :=
    areHomotopic_of_isColimitDiagram_same_base hqJE hcJE hSameBase
  -- Since `jE` is fully faithful and `E` is idempotent complete, `jE` factors through `IE^κ` as an equivalence!
  have hjE_comp : jE = eEInv ≫ indYonedaToCompact E₀ hκ ≫
      (kappaCompactObjectSubcategory.{u + 1, u, u} IE κ).ι := by
    rw [← Category.assoc, Category.assoc eEInv, indYonedaToCompact_ι]
  have hIdemUE : IsIdempotentComplete UE :=
    isIdempotentComplete_of_categoricalEquivalences heEInv hIdemE
  have hICE := isIdempotentCompletion_indYonedaToCompact E₀ hκ
  have hJCompEq : categoricalEquivalences (indYonedaToCompact E₀ hκ) := by
    have hId : IsIdempotentCompletion (𝟙 UE) :=
      ⟨isFullyFaithful_of_categoricalEquivalences (categoricalEquivalences.id_mem UE), hIdemUE,
        fun y ↦ ⟨y, ⟨Retract.refl _⟩⟩⟩
    obtain ⟨w, hw, hEq⟩ := hId.exists_comparison hICE
    rw [Category.id_comp] at hEq
    obtain ⟨wInv, hw1, hw2⟩ := (categoricalEquivalences_iff_exists_inverse w).1 hw
    apply (categoricalEquivalences_iff_exists_inverse (indYonedaToCompact E₀ hκ)).2
    refine ⟨wInv, ?_, ?_⟩
    · rw [← post_functionSpaceIsoClass, ← hEq, post_functionSpaceIsoClass]; exact hw1
    · rw [← pre_functionSpaceIsoClass, ← hEq, pre_functionSpaceIsoClass]; exact hw2
  have hEtoIEK : categoricalEquivalences (eEInv ≫ indYonedaToCompact E₀ hκ) :=
    categoricalEquivalences.comp_mem _ _ heEInv hJCompEq
  have hConeIEK : IsColimitDiagram ((c ≫ g) ≫ (eEInv ≫ indYonedaToCompact E₀ hκ)) := by
    apply isColimitDiagram_of_fullSubcategory_ι
    rw [Category.assoc, Category.assoc]
    exact Eq.mpr (congrArg IsColimitDiagram (by simp only [jE, ← indYonedaToCompact_ι, Category.assoc])) hcJE
  exact (isColimitDiagram_comp_iff_of_categoricalEquivalences hEtoIEK (c ≫ g)).1 hConeIEK

/-- For a full subcategory `A ⊆ X` and a categorical equivalence `Φ : X ⟶ Y` between
quasicategories, if `B ⊆ Y` matches `A` on vertices (`x ∈ A ↔ Φ(x) ∈ B`), then the restriction
`A ⟶ B` is a categorical equivalence. -/
theorem categoricalEquivalences_fullSubcategory_of_iff
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory) (Q : ObjectProperty Y.HomotopyCategory)
    (Φ : X ⟶ Y) (hΦ : categoricalEquivalences Φ)
    (hPQ : ∀ x : X _⦋0⦌, P (HomotopyCategory.mk x) ↔ Q (HomotopyCategory.mk (Φ.app (op ⦋0⦌) x)))
    (hQiso : ∀ {y₁ y₂ : Y _⦋0⦌}, Nonempty (HomotopyCategory.mk y₁ ≅ HomotopyCategory.mk y₂) →
      (Q (HomotopyCategory.mk y₁) ↔ Q (HomotopyCategory.mk y₂))) :
    categoricalEquivalences (Subcomplex.lift ((fullSubcategory X P).ι ≫ Φ)
      (range_le_fullSubcategory_of_vertices Q _ fun x ↦
        (hPQ x.val).1 ((mem_fullSubcategory_obj_zero P x.val).1 x.property))) := by
  let ψ := Subcomplex.lift ((fullSubcategory X P).ι ≫ Φ)
    (range_le_fullSubcategory_of_vertices Q _ fun x ↦
      (hPQ x.val).1 ((mem_fullSubcategory_obj_zero P x.val).1 x.property))
  have hψι : ψ ≫ (fullSubcategory Y Q).ι = (fullSubcategory X P).ι ≫ Φ := Subcomplex.lift_ι _ _
  have hff : SimplicialMap.IsFullyFaithful ψ := by
    have hComp : SimplicialMap.IsFullyFaithful ((fullSubcategory X P).ι ≫ Φ) :=
      isFullyFaithful_comp (isFullyFaithful_fullSubcategory_ι P)
        (isFullyFaithful_of_categoricalEquivalences hΦ)
    rw [← hψι] at hComp
    exact isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcategory_ι Q) hComp
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse ψ).2
  refine ⟨⟨fun y ↦ ?_⟩,
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap ψ).1 hff⟩
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  have hess := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse Φ).1 hΦ).1
  obtain ⟨x₀, ⟨iso⟩⟩ := hess.mem_essImage (HomotopyCategory.mk y.val)
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x₀
  have hx : P (HomotopyCategory.mk x) :=
    (hPQ x).2 ((hQiso ⟨iso⟩).2 ((mem_fullSubcategory_obj_zero Q y.val).1 y.property))
  let x' : (fullSubcategory X P : SSet.{u}) _⦋0⦌ :=
    ⟨x, (mem_fullSubcategory_obj_zero P x).2 hx⟩
  have hFull := (isFullyFaithful_fullSubcategory_ι Q).ordinary.some
  refine ⟨HomotopyCategory.mk x', ⟨hFull.preimageIso iso⟩⟩

/-- Precomposition along an idempotent completion `f : C ⟶ D` between essentially `u`-small
`κ`-closed quasicategories induces a categorical equivalence `Fun^{Rex(κ)}(D, E) ⟶ Fun^{Rex(κ)}(C, E)`
for any essentially `u`-small, idempotent-complete, `κ`-closed target `E`. -/
theorem categoricalEquivalences_preRex_of_isIdempotentCompletion
    {C D E : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {κ : Cardinal.{u}}
    (hSmallC : IsEssentiallySmallQuasicategory.{u} C) (hC : IsKappaClosed C κ)
    {f : C ⟶ D} (hf : IsIdempotentCompletion f)
    (hSmallE : IsEssentiallySmallQuasicategory.{u} E) (hIdemE : IsIdempotentComplete E)
    (hE : IsKappaClosed E κ) :
    categoricalEquivalences (Subcomplex.lift ((rexFunctorCategory κ D E).ι ≫ (pre f).app E)
      (range_le_fullSubcategory_of_vertices
        (fun v ↦ PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
          ((functionSpaceVertexEquiv C E).symm (HomotopyCategory.objEquiv v))) _ fun v ↦ by
        change PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
          ((functionSpaceVertexEquiv C E).symm (((pre f).app E).app (op ⦋0⦌) v.val))
        rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv D E) v.val,
          functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
        exact (preservesKappaSmallColimits_comp_iff_of_isIdempotentCompletion hSmallC hC hf
          hSmallE hIdemE hE _).1 ((mem_fullSubcategory_obj_zero _ v.val).1 v.property))) := by
  have hPreEq : categoricalEquivalences ((pre f).app E) :=
    (isCategoricalEquivalence_pre_idempotentCompletion f
      hf.isFullyFaithful hf.isIdempotentComplete hIdemE hf.retractDense).categoricalEquivalences
  apply categoricalEquivalences_fullSubcategory_of_iff _ _ ((pre f).app E) hPreEq
  · intro x
    change PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) ((functionSpaceVertexEquiv D E).symm x) ↔
      PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
        ((functionSpaceVertexEquiv C E).symm (((pre f).app E).app (op ⦋0⦌) x))
    rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv D E) x,
      functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact preservesKappaSmallColimits_comp_iff_of_isIdempotentCompletion hSmallC hC hf
      hSmallE hIdemE hE _
  · intro y₁ y₂ hIso
    have hH : AreHomotopic ((functionSpaceVertexEquiv C E).symm y₁)
        ((functionSpaceVertexEquiv C E).symm y₂) := by
      have heq (y : ((ihom C).obj E) _⦋0⦌) :
          (functorSimplicialSetVertexEquiv C E).symm ((functionSpaceVertexEquiv C E).symm y) = y :=
        Equiv.apply_symm_apply (functionSpaceVertexEquiv C E) y
      unfold AreHomotopic
      rwa [heq y₁, heq y₂]
    exact preservesColimitsIndexedBy_of_areHomotopic hH

/-! ### Section 4: `κ`-compactly generated quasicategories and restriction `Fun^{L, κ}(C, D) ⟶ Fun^{Rex(κ)}(C^κ, D^κ)` -/

/-- Characterization of `κ`-compactly generated quasicategories (HTT §5.5.7): `C` admits small
colimits and is `κ`-accessible iff `C` is categorically equivalent to `Ind_κ(C₀)` for some small
`κ`-closed quasicategory `C₀`. -/
theorem isKappaCompactlyGenerated_iff_exists_isKappaClosed_indObjects
    {C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaCompactlyGenerated C κ ↔
      ∃ (C₀ : SSet.{u}) (_ : C₀.Quasicategory),
        IsKappaClosed C₀ κ ∧
          ∃ e : (indObjects C₀ κ : SSet.{u + 1}) ⟶ C, categoricalEquivalences e := by
  constructor
  · rintro ⟨hColim, hAcc⟩
    obtain ⟨hSmallK, hIdemK⟩ := isEssentiallySmall_and_isIdempotentComplete_kappaCompact hκ hAcc
    have ⟨hClosedK, _⟩ := isKappaClosed_and_preserves_kappaCompactObjectSubcategory hκ hColim
    obtain ⟨B₀, _, eB, heB⟩ := isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.1 hSmallK
    let UB := (SSet.uliftFunctor.{u + 1, u}).obj B₀
    let : UB.Quasicategory := (quasicategory_ulift_iff B₀).2 inferInstance
    obtain ⟨eBInv, heB1, heB2⟩ := (categoricalEquivalences_iff_exists_inverse eB).1 heB
    have heBInv : categoricalEquivalences eBInv :=
      (categoricalEquivalences_iff_exists_inverse eBInv).2 ⟨eB, heB2, heB1⟩
    have hB₀Closed : IsKappaClosed B₀ κ :=
      isKappaClosed_ulift_iff.1 (hClosedK.of_categoricalEquivalences heBInv)
    -- Also `C ≃ Ind_κ(C₀)` for some `C₀`, and `C₀↑ ⟶ Ind_κ(C₀)^κ ≃ C^κ ≃ B₀↑` is an idempotent completion!
    obtain ⟨C₀, _, e, he⟩ := hAcc
    have heK := categoricalEquivalences_kappaCompactMap.{u + 1, u, u} he
      (hasSmallKappaFilteredColimits_indObjects C₀ hκ)
    let : ((SSet.uliftFunctor.{u + 1, u}).obj C₀).Quasicategory :=
      (quasicategory_ulift_iff C₀).2 inferInstance
    let eKtoB := kappaCompactMap.{u + 1, u, u} e
        (preservesKappaCompactObjects_of_categoricalEquivalences he
          (hasSmallKappaFilteredColimits_indObjects C₀ hκ)) ≫ eBInv
    let f : (SSet.uliftFunctor.{u + 1, u}).obj C₀ ⟶ UB :=
      indYonedaToCompact C₀ hκ ≫ eKtoB
    have hfEquiv : categoricalEquivalences eKtoB :=
      categoricalEquivalences.comp_mem _ _ heK heBInv
    have hIC := isIdempotentCompletion_indYonedaToCompact C₀ hκ
    have hfIC : IsIdempotentCompletion f := by
      refine ⟨isFullyFaithful_comp hIC.isFullyFaithful
          (isFullyFaithful_of_categoricalEquivalences hfEquiv),
        isIdempotentComplete_of_categoricalEquivalences hfEquiv hIC.isIdempotentComplete,
        fun y ↦ ?_⟩
      have hess := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse eKtoB).1 hfEquiv).1
      obtain ⟨z₀, ⟨iso⟩⟩ := hess.mem_essImage (HomotopyCategory.mk y)
      obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z₀
      obtain ⟨u₀, ⟨r⟩⟩ := hIC.retractDense z
      let r' := r.map (SSet.mapHomotopyCategory eKtoB)
      exact ⟨u₀, ⟨{
        i := iso.inv ≫ r'.i
        r := r'.r ≫ iso.hom
        retract := by rw [Category.assoc, ← Category.assoc r'.i, r'.retract, Category.id_comp,
          Iso.inv_hom_id] }⟩⟩
    -- Build mutually inverse `κ`-continuous functors `F : Ind_κ(C₀) ⇄ Ind_κ(B₀) : G`.
    have hFreeC := isFreeCocompletion_indYonedaEmbedding C₀ hκ
    have hFreeB := isFreeCocompletion_indYonedaEmbedding B₀ hκ
    have hAdmC := admitsColimitsIndexedBy_indObjects C₀ hκ
    have hAdmB := admitsColimitsIndexedBy_indObjects B₀ hκ
    have hIdemIndC : IsIdempotentComplete (indObjects C₀ κ : SSet.{u + 1}) :=
      hasSmallKappaFilteredColimits_isIdempotentComplete (hasSmallKappaFilteredColimits_indObjects C₀ hκ)
    have hIdemIndB : IsIdempotentComplete (indObjects B₀ κ : SSet.{u + 1}) :=
      hasSmallKappaFilteredColimits_isIdempotentComplete (hasSmallKappaFilteredColimits_indObjects B₀ hκ)
    -- `F : Ind_κ(C₀) ⟶ Ind_κ(B₀)` extending `f ≫ j_B`.
    obtain ⟨F, hFCont, hFj⟩ := hFreeC.exists_extension (g := f ≫ indYonedaEmbedding B₀ κ hκ) hAdmB
      (fun _ _ h ↦ h.elim)
    -- Extend `j_C : UC ⟶ Ind_κ(C₀)` along the idempotent completion `f : UC ⟶ UB` to `g : UB ⟶ Ind_κ(C₀)`.
    have hPreC : categoricalEquivalences ((pre f).app (indObjects C₀ κ : SSet.{u + 1})) :=
      (isCategoricalEquivalence_pre_idempotentCompletion f
        hfIC.isFullyFaithful hfIC.isIdempotentComplete hIdemIndC hfIC.retractDense).categoricalEquivalences
    have hessPreC := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 hPreC).1
    obtain ⟨gV₀, ⟨isoG⟩⟩ := hessPreC.mem_essImage
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (indYonedaEmbedding C₀ κ hκ)))
    obtain ⟨gV, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective gV₀
    let g : UB ⟶ (indObjects C₀ κ : SSet.{u + 1}) := (functionSpaceVertexEquiv UB _).symm gV
    have hfg : AreHomotopic (f ≫ g) (indYonedaEmbedding C₀ κ hκ) := by
      have h1 : ((pre f).app _).app (op ⦋0⦌) gV = functionSpaceVertexEquiv _ _ (f ≫ g) := by
        rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv UB _) gV, functionSpaceVertexEquiv_pre]
      exact ⟨eqToIso (congrArg HomotopyCategory.mk h1.symm) ≪≫ isoG⟩
    -- `G : Ind_κ(B₀) ⟶ Ind_κ(C₀)` extending `g`.
    obtain ⟨G, hGCont, hGj⟩ := hFreeB.exists_extension (g := g) hAdmC (fun _ _ h ↦ h.elim)
    have hFG : AreHomotopic (F ≫ G) (𝟙 _) := by
      apply hFreeC.areHomotopic_of_comp hAdmC (preservesColimitsIndexedBy_comp hFCont hGCont)
        (PreservesColimitsIndexedBy.id _ _)
      rw [Category.comp_id, ← Category.assoc]
      have hMid : AreHomotopic ((f ≫ indYonedaEmbedding B₀ κ hκ) ≫ G) (f ≫ g) := by
        rw [Category.assoc]; exact hGj.comp_left f
      exact (hFj.comp_right G).trans (hMid.trans hfg)
    have hGF : AreHomotopic (G ≫ F) (𝟙 _) := by
      apply hFreeB.areHomotopic_of_comp hAdmB (preservesColimitsIndexedBy_comp hGCont hFCont)
        (PreservesColimitsIndexedBy.id _ _)
      rw [Category.comp_id, ← Category.assoc]
      have hPreB : categoricalEquivalences ((pre f).app (indObjects B₀ κ : SSet.{u + 1})) :=
        (isCategoricalEquivalence_pre_idempotentCompletion f
          hfIC.isFullyFaithful hfIC.isIdempotentComplete hIdemIndB hfIC.retractDense).categoricalEquivalences
      have hPreBFF := (isFullyFaithful_of_categoricalEquivalences hPreB).ordinary.some
      have hOnC : AreHomotopic (f ≫ (indYonedaEmbedding B₀ κ hκ ≫ G) ≫ F)
          (f ≫ indYonedaEmbedding B₀ κ hκ) := by
        have h1 : AreHomotopic (f ≫ (indYonedaEmbedding B₀ κ hκ ≫ G) ≫ F) ((f ≫ g) ≫ F) := by
          rw [← Category.assoc]
          exact (hGj.comp_left f).comp_right F
        exact h1.trans ((hfg.comp_right F).trans hFj)
      have hPreIso : HomotopyCategory.mk (((pre f).app _).app (op ⦋0⦌)
            (functionSpaceVertexEquiv UB _ ((indYonedaEmbedding B₀ κ hκ ≫ G) ≫ F))) ≅
          HomotopyCategory.mk (((pre f).app _).app (op ⦋0⦌)
            (functionSpaceVertexEquiv UB _ (indYonedaEmbedding B₀ κ hκ))) := by
        rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre]
        exact hOnC.some
      exact ⟨hPreBFF.preimageIso hPreIso⟩
    have hGEq : categoricalEquivalences G :=
      (categoricalEquivalences_iff_exists_inverse G).2
        ⟨F, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hGF,
          (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hFG⟩
    exact ⟨B₀, inferInstance, hB₀Closed, G ≫ e,
      categoricalEquivalences.comp_mem _ _ hGEq he⟩
  · rintro ⟨C₀, _, hC₀, e, he⟩
    exact ⟨admitsColimitsIndexedBy_of_categoricalEquivalences he
        (admitsColimitsIndexedBy_smallShapes_indObjects hC₀),
      ⟨C₀, inferInstance, e, he⟩⟩

private theorem uncurry_app_zero {A B C : SSet.{u}} (φ : C ⟶ (ihom A).obj B)
    (a : A _⦋0⦌) (c : C _⦋0⦌) :
    (uncurry φ).app (op ⦋0⦌) (a, c) =
      ((functionSpaceVertexEquiv A B).symm (φ.app (op ⦋0⦌) c)).app (op ⦋0⦌) a := by
  have h1 : SSet.const (X := (Δ[0] : SSet.{u})) (a, c) =
      lift (SSet.const (X := (Δ[0] : SSet.{u})) a) (SSet.const (X := (Δ[0] : SSet.{u})) c) := by
    apply SSet.yonedaEquiv.injective; rfl
  have h2 : lift (SSet.const (X := (Δ[0] : SSet.{u})) a) (SSet.const (X := (Δ[0] : SSet.{u})) c) ≫
      uncurry φ = SSet.const (X := (Δ[0] : SSet.{u})) (φ.app (op ⦋0⦌) c) ≫ evalAtVertex a B := by
    have hcomp := comp_evalAtVertex a (SSet.const (X := (Δ[0] : SSet.{u})) c ≫ φ)
    rw [← SSet.const_comp (X := (Δ[0] : SSet.{u})) c φ, hcomp,
      MonoidalClosed.uncurry_natural_left, ← Category.assoc]
    congr 1
  have h3 := congrArg SSet.yonedaEquiv (h1.symm ▸ h2)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const] at h3
  rw [h3]
  have h4 := evalAtVertex_functionSpaceVertexEquiv
    ((functionSpaceVertexEquiv A B).symm (φ.app (op ⦋0⦌) c)) a
  rw [Equiv.apply_symm_apply] at h4
  exact h4

private theorem pre_comp_app {A B C D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (pre (f ≫ g)).app D = (pre g).app D ≫ (pre f).app D := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_pre, ← MonoidalCategory.comp_whiskerRight_assoc]

private theorem pre_app_zero {A B D : SSet.{u}} (i : A ⟶ B) (v : ((ihom B).obj D) _⦋0⦌) :
    (functionSpaceVertexEquiv A D).symm (((pre i).app D).app (op ⦋0⦌) v) =
      i ≫ (functionSpaceVertexEquiv B D).symm v := by
  have hv : v = functionSpaceVertexEquiv B D ((functionSpaceVertexEquiv B D).symm v) :=
    (Equiv.apply_symm_apply _ v).symm
  conv_lhs => rw [hv]
  rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]

private theorem ihom_map_app_zero {A C D : SSet.{u}} (j : C ⟶ D) (v : ((ihom A).obj C) _⦋0⦌) :
    (functionSpaceVertexEquiv A D).symm (((ihom A).map j).app (op ⦋0⦌) v) =
      (functionSpaceVertexEquiv A C).symm v ≫ j := by
  apply (functionSpaceVertexEquiv A D).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right]
  have h := uncurry_functionSpaceDiagramPoint ((functionSpaceVertexEquiv A C).symm v) (Δ[0] : SSet.{u})
  have h' := uncurry_functionSpaceDiagramPoint ((functionSpaceVertexEquiv A C).symm v ≫ j) (Δ[0] : SSet.{u})
  have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simp only [hδ, Category.id_comp] at h h'
  have hv : SSet.yonedaEquiv.symm v =
      functionSpaceDiagramPoint ((functionSpaceVertexEquiv A C).symm v) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change v = functionSpaceVertexEquiv A C ((functionSpaceVertexEquiv A C).symm v)
    rw [Equiv.apply_symm_apply]
  have hv' : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A D ((functionSpaceVertexEquiv A C).symm v ≫ j)) =
      functionSpaceDiagramPoint ((functionSpaceVertexEquiv A C).symm v ≫ j) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
  rw [hv, hv', h, h', Category.assoc]

private def prLKappaRestrictRaw (κ : Cardinal.{u}) (C D : SSet.{u + 1}) :
    (prLKappaFunctorCategory κ C D : SSet.{u + 1}) ⟶
      (ihom (kappaCompactObjectSubcategory.{u + 1, u, u} C κ : SSet.{u + 1})).obj
        (kappaCompactObjectSubcategory.{u + 1, u, u} D κ : SSet.{u + 1}) :=
  curry (Subcomplex.lift
    (uncurry ((prLKappaFunctorCategory κ C D).ι ≫
      (pre (kappaCompactObjectSubcategory.{u + 1, u, u} C κ).ι).app D))
    (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
      rcases z with ⟨z1, z2⟩
      change IsKappaCompactObject.{u + 1, u, u} κ
        ((uncurry ((prLKappaFunctorCategory κ C D).ι ≫
          (pre (kappaCompactObjectSubcategory.{u + 1, u, u} C κ).ι).app D)).app (op ⦋0⦌) (z1, z2))
      rw [uncurry_app_zero]
      change IsKappaCompactObject.{u + 1, u, u} κ
        (((functionSpaceVertexEquiv _ D).symm
          (((pre (kappaCompactObjectSubcategory.{u + 1, u, u} C κ).ι).app D).app (op ⦋0⦌) z2.val)).app
          (op ⦋0⦌) z1)
      rw [pre_app_zero]
      exact ((mem_fullSubcategory_obj_zero _ z2.val).1 z2.property).2 z1.val
        ((mem_fullSubcategory_obj_zero _ z1.val).1 z1.property)))

private theorem prLKappaRestrictRaw_post (κ : Cardinal.{u}) (C D : SSet.{u + 1}) :
    prLKappaRestrictRaw κ C D ≫
        (ihom (kappaCompactObjectSubcategory.{u + 1, u, u} C κ : SSet.{u + 1})).map
          (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι =
      (prLKappaFunctorCategory κ C D).ι ≫
        (pre (kappaCompactObjectSubcategory.{u + 1, u, u} C κ).ι).app D := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, prLKappaRestrictRaw, MonoidalClosed.uncurry_curry,
    Subcomplex.lift_ι]

/-- Restriction of a small-colimit-preserving, `κ`-compact-preserving functor family `C ⟶ D`
to a `κ`-small-colimit-preserving functor family `C^κ ⟶ D^κ`. -/
def prLKappaRestrict (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (C D : SSet.{u + 1}) [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C) :
    (prLKappaFunctorCategory κ C D : SSet.{u + 1}) ⟶
      (rexFunctorCategory κ
        (kappaCompactObjectSubcategory.{u + 1, u, u} C κ : SSet.{u + 1})
        (kappaCompactObjectSubcategory.{u + 1, u, u} D κ : SSet.{u + 1}) : SSet.{u + 1}) :=
  Subcomplex.lift (prLKappaRestrictRaw κ C D) (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
    change PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
      ((functionSpaceVertexEquiv _ _).symm ((prLKappaRestrictRaw κ C D).app (op ⦋0⦌) v))
    have hF : (functionSpaceVertexEquiv _ _).symm ((prLKappaRestrictRaw κ C D).app (op ⦋0⦌) v) ≫
        (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι =
        (kappaCompactObjectSubcategory.{u + 1, u, u} C κ).ι ≫
          (functionSpaceVertexEquiv C D).symm v.val := by
      have h1 := ihom_map_app_zero
        (A := (kappaCompactObjectSubcategory.{u + 1, u, u} C κ : SSet.{u + 1}))
        (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι
        ((prLKappaRestrictRaw κ C D).app (op ⦋0⦌) v)
      have h2 := congrArg (functionSpaceVertexEquiv _ D).symm
        (ConcreteCategory.congr_hom (NatTrans.congr_app (prLKappaRestrictRaw_post κ C D) (op ⦋0⦌)) v)
      have h3 := pre_app_zero (D := D) (kappaCompactObjectSubcategory.{u + 1, u, u} C κ).ι v.val
      exact h1.symm.trans (h2.trans h3)
    intro K hK c hc
    apply isColimitDiagram_of_fullSubcategory_ι
    rw [Category.assoc, hF, ← Category.assoc]
    have ⟨_, hCKPres⟩ := isKappaClosed_and_preserves_kappaCompactObjectSubcategory hκ hC
    exact ((mem_fullSubcategory_obj_zero _ v.val).1 v.property).1 (small_of_isKappaSmall hκ hK)
      (c ≫ (kappaCompactObjectSubcategory.{u + 1, u, u} C κ).ι) (hCKPres hK c hc))

theorem prLKappaRestrict_post (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (C D : SSet.{u + 1}) [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C) :
    prLKappaRestrict κ hκ C D hC ≫ (rexFunctorCategory κ _ _).ι ≫
        (ihom (kappaCompactObjectSubcategory.{u + 1, u, u} C κ : SSet.{u + 1})).map
          (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι =
      (prLKappaFunctorCategory κ C D).ι ≫
        (pre (kappaCompactObjectSubcategory.{u + 1, u, u} C κ).ι).app D := by
  rw [← Category.assoc, prLKappaRestrict, Subcomplex.lift_ι, prLKappaRestrictRaw_post]

/-- On `Ind_κ(C₀)` with `C₀` small and `κ`-closed, restricting `Fun^{L, κ}(Ind_κ(C₀), D)` to
`Fun^{Rex(κ)}(Ind_κ(C₀)^κ, D^κ)` is a categorical equivalence for every `κ`-compactly generated `D`. -/
private theorem categoricalEquivalences_prLKappaRestrict_ind
    (C₀ : SSet.{u}) [C₀.Quasicategory] {κ : Cardinal.{u}} (hC₀ : IsKappaClosed C₀ κ)
    {D : SSet.{u + 1}} [D.Quasicategory] (hD : IsKappaCompactlyGenerated D κ) :
    categoricalEquivalences (prLKappaRestrict κ hC₀.isRegular (indObjects C₀ κ : SSet.{u + 1}) D
      (admitsColimitsIndexedBy_smallShapes_indObjects hC₀)) := by
  have hκ := hC₀.isRegular
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C₀
  let : U.Quasicategory := (quasicategory_ulift_iff C₀).2 inferInstance
  let I := (indObjects C₀ κ : SSet.{u + 1})
  let IK := (kappaCompactObjectSubcategory.{u + 1, u, u} I κ : SSet.{u + 1})
  let DK := (kappaCompactObjectSubcategory.{u + 1, u, u} D κ : SSet.{u + 1})
  have hIC := isIdempotentCompletion_indYonedaToCompact C₀ hκ
  obtain ⟨hSmallDK, hIdemDK⟩ := isEssentiallySmall_and_isIdempotentComplete_kappaCompact hκ hD.2
  have ⟨hClosedDK, hPresDKι⟩ := isKappaClosed_and_preserves_kappaCompactObjectSubcategory hκ hD.1
  have hSmallU : IsEssentiallySmallQuasicategory.{u} U :=
    isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.2
      ⟨C₀, inferInstance, 𝟙 U, categoricalEquivalences.id_mem U⟩
  have hClosedU : IsKappaClosed U κ := isKappaClosed_ulift_iff.2 hC₀
  let preToU : (rexFunctorCategory κ IK DK : SSet.{u + 1}) ⟶
      (rexFunctorCategory κ U DK : SSet.{u + 1}) :=
    Subcomplex.lift ((rexFunctorCategory κ IK DK).ι ≫ (pre (indYonedaToCompact C₀ hκ)).app DK)
      (range_le_fullSubcategory_of_vertices
        (fun v ↦ PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
          ((functionSpaceVertexEquiv U DK).symm (HomotopyCategory.objEquiv v))) _ fun v ↦ by
        change PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
          ((functionSpaceVertexEquiv U DK).symm (((pre (indYonedaToCompact C₀ hκ)).app DK).app (op ⦋0⦌) v.val))
        rw [pre_app_zero]
        exact (preservesKappaSmallColimits_comp_iff_of_isIdempotentCompletion hSmallU hClosedU hIC
          hSmallDK hIdemDK hClosedDK _).1 ((mem_fullSubcategory_obj_zero _ v.val).1 v.property))
  have hRight : categoricalEquivalences preToU :=
    categoricalEquivalences_preRex_of_isIdempotentCompletion hSmallU hClosedU hIC hSmallDK hIdemDK hClosedDK
  -- Identify `Fun^{Rex(κ)}(U, D^κ)` with the full subcategory of `Fun^{Rex(κ)}(U, D)` landing in `D^κ`.
  let Q : ObjectProperty (rexFunctorCategory κ U D : SSet.{u + 1}).HomotopyCategory :=
    fun v ↦ ∀ x : U _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ
      (((functionSpaceVertexEquiv U D).symm (HomotopyCategory.objEquiv v).val).app (op ⦋0⦌) x)
  let postIso : (rexFunctorCategory κ U DK : SSet.{u + 1}) ≅
      (fullSubcategory (rexFunctorCategory κ U D : SSet.{u + 1}) Q : SSet.{u + 1}) := by
    let fwdAmb : (rexFunctorCategory κ U DK : SSet.{u + 1}) ⟶ (rexFunctorCategory κ U D : SSet.{u + 1}) :=
      Subcomplex.lift ((rexFunctorCategory κ U DK).ι ≫ (ihom U).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι)
        (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
          change PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
            ((functionSpaceVertexEquiv U D).symm
              (((ihom U).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι).app (op ⦋0⦌) v.val))
          rw [ihom_map_app_zero]
          exact preservesColimitsIndexedBy_comp ((mem_fullSubcategory_obj_zero _ v.val).1 v.property) hPresDKι)
    let fwd : (rexFunctorCategory κ U DK : SSet.{u + 1}) ⟶
        (fullSubcategory (rexFunctorCategory κ U D : SSet.{u + 1}) Q : SSet.{u + 1}) :=
      Subcomplex.lift fwdAmb (range_le_fullSubcategory_of_vertices Q _ fun v x ↦ by
        change IsKappaCompactObject.{u + 1, u, u} κ
          (((functionSpaceVertexEquiv U D).symm
            (((ihom U).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι).app (op ⦋0⦌) v.val)).app (op ⦋0⦌) x)
        rw [ihom_map_app_zero]
        exact (mem_fullSubcategory_obj_zero _ _).1
          (((functionSpaceVertexEquiv U DK).symm v.val).app (op ⦋0⦌) x).property)
    let bwdRaw : (fullSubcategory (rexFunctorCategory κ U D : SSet.{u + 1}) Q : SSet.{u + 1}) ⟶
        (ihom U).obj DK :=
      curry (Subcomplex.lift (uncurry ((fullSubcategory _ Q).ι ≫ (rexFunctorCategory κ U D).ι))
        (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
          rcases z with ⟨z1, z2⟩
          change IsKappaCompactObject.{u + 1, u, u} κ
            ((uncurry ((fullSubcategory _ Q).ι ≫ (rexFunctorCategory κ U D).ι)).app (op ⦋0⦌) (z1, z2))
          rw [uncurry_app_zero]
          exact ((mem_fullSubcategory_obj_zero Q z2.val).1 z2.property) z1))
    have hbwdPost : bwdRaw ≫ (ihom U).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι =
        (fullSubcategory _ Q).ι ≫ (rexFunctorCategory κ U D).ι := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Subcomplex.lift_ι]
    let bwd : (fullSubcategory (rexFunctorCategory κ U D : SSet.{u + 1}) Q : SSet.{u + 1}) ⟶
        (rexFunctorCategory κ U DK : SSet.{u + 1}) :=
      Subcomplex.lift bwdRaw (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
        change PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
          ((functionSpaceVertexEquiv U DK).symm (bwdRaw.app (op ⦋0⦌) v))
        intro K hK c hc
        apply isColimitDiagram_of_fullSubcategory_ι
        have hEq : (functionSpaceVertexEquiv U DK).symm (bwdRaw.app (op ⦋0⦌) v) ≫
            (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι =
            (functionSpaceVertexEquiv U D).symm v.val.val := by
          have h1 := ihom_map_app_zero (A := U) (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι
            (bwdRaw.app (op ⦋0⦌) v)
          have h2 := congrArg (functionSpaceVertexEquiv U D).symm
            (ConcreteCategory.congr_hom (NatTrans.congr_app hbwdPost (op ⦋0⦌)) v)
          exact h1.symm.trans h2
        rw [Category.assoc, hEq]
        exact ((mem_fullSubcategory_obj_zero _ v.val.val).1 v.val.property) hK c hc)
    have hbwdι : bwd ≫ (rexFunctorCategory κ U DK).ι = bwdRaw := Subcomplex.lift_ι _ _
    have hfwdι : fwd ≫ (fullSubcategory _ Q).ι = fwdAmb := Subcomplex.lift_ι _ _
    have hfwdAmbι : fwdAmb ≫ (rexFunctorCategory κ U D).ι =
        (rexFunctorCategory κ U DK).ι ≫
          (ihom U).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι := Subcomplex.lift_ι _ _
    refine ⟨fwd, bwd, ?_, ?_⟩
    · apply (cancel_mono (rexFunctorCategory κ U DK).ι).1
      apply (cancel_mono ((ihom U).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι)).1
      rw [Category.assoc, Category.assoc, ← Category.assoc bwd, hbwdι, hbwdPost,
        ← Category.assoc fwd, hfwdι, hfwdAmbι, Category.id_comp]
    · apply (cancel_mono (fullSubcategory _ Q).ι).1
      apply (cancel_mono (rexFunctorCategory κ U D).ι).1
      rw [Category.assoc, Category.assoc, ← Category.assoc fwd, hfwdι, hfwdAmbι,
        ← Category.assoc bwd, hbwdι, hbwdPost, Category.id_comp]
  -- By `exists_smallColimit_restriction_equivalence`, `Fun^L(Ind_κ(C₀), D) ⟶ Fun^{Rex(κ)}(U, D)` is an equivalence!
  obtain ⟨r, hrι, hrCat⟩ := exists_smallColimit_restriction_equivalence hC₀ hD.1
  let FL := (functorsPreservingColimits smallShapes.{u, u + 1} I D : SSet.{u + 1})
  let PSub : ObjectProperty FL.HomotopyCategory :=
    fun v ↦ PreservesKappaCompactObjects.{u + 1, u, u} κ
      ((functionSpaceVertexEquiv I D).symm (HomotopyCategory.objEquiv v).val)
  have hPQ : ∀ v : FL _⦋0⦌, PSub (HomotopyCategory.mk v) ↔ Q (HomotopyCategory.mk (r.app (op ⦋0⦌) v)) := by
    intro v
    have hR : (rexFunctorCategory κ U D).ι.app (op ⦋0⦌) (r.app (op ⦋0⦌) v) =
        ((pre (indYonedaEmbedding C₀ κ hκ)).app D).app (op ⦋0⦌) v.val :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hrι (op ⦋0⦌)) v
    change PreservesKappaCompactObjects.{u + 1, u, u} κ ((functionSpaceVertexEquiv I D).symm v.val) ↔
      ∀ x : U _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ
        (((functionSpaceVertexEquiv U D).symm ((rexFunctorCategory κ U D).ι.app (op ⦋0⦌) (r.app (op ⦋0⦌) v))).app (op ⦋0⦌) x)
    rw [hR, pre_app_zero]
    let F := (functionSpaceVertexEquiv I D).symm v.val
    constructor
    · intro hF x
      exact hF _ (by
        rw [indYonedaEmbedding_eq_printedIndYoneda]
        exact isKappaCompactObject_printedIndYonedaVertex hκ x.down)
    · intro hFx y hy
      let y' : IK _⦋0⦌ := ⟨y, (mem_fullSubcategory_obj_zero _ y).2 hy⟩
      obtain ⟨x, ⟨ret⟩⟩ := hIC.retractDense y'
      let mapF := SSet.mapHomotopyCategory ((kappaCompactObjectSubcategory.{u + 1, u, u} I κ).ι ≫ F)
      have retI : Retract (mapF.obj (HomotopyCategory.mk y'))
          (mapF.obj (HomotopyCategory.mk ((indYonedaToCompact C₀ hκ).app (op ⦋0⦌) x))) :=
        { i := mapF.map ret.i
          r := mapF.map ret.r
          retract := by rw [← mapF.map_comp, ret.retract, mapF.map_id] }
      have hTarget : ((kappaCompactObjectSubcategory.{u + 1, u, u} I κ).ι ≫ F).app (op ⦋0⦌)
          ((indYonedaToCompact C₀ hκ).app (op ⦋0⦌) x) =
          (indYonedaEmbedding C₀ κ hκ ≫ F).app (op ⦋0⦌) x := by
        change (indYonedaToCompact C₀ hκ ≫
          (kappaCompactObjectSubcategory.{u + 1, u, u} I κ).ι ≫ F).app (op ⦋0⦌) x = _
        rw [← Category.assoc, indYonedaToCompact_ι]
      have hComp : IsKappaCompactObject.{u + 1, u, u} κ
          (((kappaCompactObjectSubcategory.{u + 1, u, u} I κ).ι ≫ F).app (op ⦋0⦌)
            ((indYonedaToCompact C₀ hκ).app (op ⦋0⦌) x)) := hTarget.symm ▸ hFx x
      exact IsKappaCompactObject.of_retract retI hComp
  have hQiso : ∀ {y₁ y₂ : (rexFunctorCategory κ U D : SSet.{u + 1}) _⦋0⦌},
      Nonempty (HomotopyCategory.mk y₁ ≅ HomotopyCategory.mk y₂) →
      (Q (HomotopyCategory.mk y₁) ↔ Q (HomotopyCategory.mk y₂)) := by
    intro y₁ y₂ ⟨iso⟩
    have hAmb := (SSet.mapHomotopyCategory (rexFunctorCategory κ U D).ι).mapIso iso
    have hH : AreHomotopic ((functionSpaceVertexEquiv U D).symm y₁.val)
        ((functionSpaceVertexEquiv U D).symm y₂.val) := by
      have heq (y : ((ihom U).obj D) _⦋0⦌) :
          (functorSimplicialSetVertexEquiv U D).symm ((functionSpaceVertexEquiv U D).symm y) = y :=
        Equiv.apply_symm_apply (functionSpaceVertexEquiv U D) y
      unfold AreHomotopic
      rw [heq y₁.val, heq y₂.val]
      exact ⟨hAmb⟩
    exact ⟨fun h1 x ↦ isKappaCompactObject_of_iso (areHomotopic_vertexIso hH x).some.symm (h1 x),
      fun h2 x ↦ isKappaCompactObject_of_iso (areHomotopic_vertexIso hH x).some (h2 x)⟩
  let : FL.Quasicategory := fullSubcategory_quasicategory _
  let : (rexFunctorCategory κ U D : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let subR : (fullSubcategory FL PSub : SSet.{u + 1}) ⟶
      (fullSubcategory (rexFunctorCategory κ U D : SSet.{u + 1}) Q : SSet.{u + 1}) :=
    Subcomplex.lift ((fullSubcategory FL PSub).ι ≫ r)
      (range_le_fullSubcategory_of_vertices Q _ fun x ↦
        (hPQ x.val).1 ((mem_fullSubcategory_obj_zero PSub x.val).1 x.property))
  have hsubRι : subR ≫ (fullSubcategory _ Q).ι = (fullSubcategory FL PSub).ι ≫ r :=
    Subcomplex.lift_ι _ _
  have hSubCat : categoricalEquivalences subR :=
    categoricalEquivalences_fullSubcategory_of_iff PSub Q r hrCat hPQ hQiso
  -- Identify `prLKappaFunctorCategory κ I D ≅ fullSubcategory FL PSub`.
  let prIso : (prLKappaFunctorCategory κ I D : SSet.{u + 1}) ≅ (fullSubcategory FL PSub : SSet.{u + 1}) :=
    { hom := Subcomplex.lift
        (Subcomplex.lift (prLKappaFunctorCategory κ I D).ι
          (range_le_fullSubcategory_of_vertices _ _ fun x ↦
            ((mem_fullSubcategory_obj_zero _ x.val).1 x.property).1))
        (range_le_fullSubcategory_of_vertices PSub _ fun x ↦
          ((mem_fullSubcategory_obj_zero _ x.val).1 x.property).2)
      inv := Subcomplex.lift ((fullSubcategory FL PSub).ι ≫
          (functorsPreservingColimits smallShapes.{u, u + 1} I D).ι)
        (range_le_fullSubcategory_of_vertices _ _ fun x ↦
          ⟨(mem_fullSubcategory_obj_zero _ x.val.val).1 x.val.property,
           (mem_fullSubcategory_obj_zero PSub x.val).1 x.property⟩)
      hom_inv_id := by ext n x; rfl
      inv_hom_id := by ext n x; rfl }
  -- Compare `prLKappaRestrict ≫ preToU` with `prIso.hom ≫ subR ≫ postIso.inv`.
  have hTri : prLKappaRestrict κ hκ I D (admitsColimitsIndexedBy_smallShapes_indObjects hC₀) ≫ preToU =
      prIso.hom ≫ subR ≫ postIso.inv := by
    apply (cancel_mono (rexFunctorCategory κ U DK).ι).1
    apply (cancel_mono ((ihom U).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι)).1
    have hPostInv : postIso.inv ≫ (rexFunctorCategory κ U DK).ι ≫
        (ihom U).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι =
        (fullSubcategory _ Q).ι ≫ (rexFunctorCategory κ U D).ι := by
      dsimp only [postIso]
      rw [← Category.assoc, Subcomplex.lift_ι]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Subcomplex.lift_ι]
    have hPreι : preToU ≫ (rexFunctorCategory κ U DK).ι =
        (rexFunctorCategory κ IK DK).ι ≫ (pre (indYonedaToCompact C₀ hκ)).app DK := Subcomplex.lift_ι _ _
    have hPreMap : (pre (indYonedaToCompact C₀ hκ)).app DK ≫
        (ihom U).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι =
        (ihom IK).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι ≫
          (pre (indYonedaToCompact C₀ hκ)).app D := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
        MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq,
        ← Category.id_comp ((ihom IK).map _), MonoidalClosed.uncurry_natural_right,
        MonoidalClosed.uncurry_id_eq_ev, Category.assoc]
    have hPrHom : prIso.hom ≫ (fullSubcategory FL PSub).ι ≫
        (functorsPreservingColimits smallShapes.{u, u + 1} I D).ι =
        (prLKappaFunctorCategory κ I D).ι := by
      ext n x; rfl
    calc
      (prLKappaRestrict κ hκ I D (admitsColimitsIndexedBy_smallShapes_indObjects hC₀) ≫ preToU) ≫
          (rexFunctorCategory κ U DK).ι ≫
          (ihom U).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι
        = prLKappaRestrict κ hκ I D (admitsColimitsIndexedBy_smallShapes_indObjects hC₀) ≫
            (rexFunctorCategory κ IK DK).ι ≫
            (ihom IK).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι ≫
            (pre (indYonedaToCompact C₀ hκ)).app D := by
          rw [Category.assoc, ← Category.assoc preToU, hPreι, Category.assoc, hPreMap]
      _ = ((prLKappaFunctorCategory κ I D).ι ≫
            (pre (kappaCompactObjectSubcategory.{u + 1, u, u} I κ).ι).app D) ≫
            (pre (indYonedaToCompact C₀ hκ)).app D := by
          rw [← Category.assoc (prLKappaRestrict _ _ _ _ _),
            ← Category.assoc _ ((ihom IK).map _),
            Category.assoc (prLKappaRestrict _ _ _ _ _),
            prLKappaRestrict_post κ hκ I D (admitsColimitsIndexedBy_smallShapes_indObjects hC₀)]
      _ = (prLKappaFunctorCategory κ I D).ι ≫ (pre (indYonedaEmbedding C₀ κ hκ)).app D := by
          rw [Category.assoc, ← pre_comp_app, indYonedaToCompact_ι]
      _ = (prIso.hom ≫ subR ≫ postIso.inv) ≫
            (rexFunctorCategory κ U DK).ι ≫
            (ihom U).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι := by
          simp only [Category.assoc]
          rw [hPostInv, ← Category.assoc subR, hsubRι, Category.assoc, hrι,
            ← hPrHom, Category.assoc, Category.assoc]
  have hLeft : categoricalEquivalences
      (prLKappaRestrict κ hκ I D (admitsColimitsIndexedBy_smallShapes_indObjects hC₀) ≫ preToU) := by
    rw [hTri]
    let : IsIso prIso.hom := prIso.isIso_hom
    let : IsIso postIso.inv := postIso.isIso_inv
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso prIso.hom)
      (categoricalEquivalences.comp_mem _ _ hSubCat (categoricalEquivalences.of_isIso postIso.inv))
  exact categoricalEquivalences.of_postcomp _ _ hRight hLeft

/-- For any two `κ`-compactly generated quasicategories `C` and `D`, restricting
`Fun^{L, κ}(C, D)` to `Fun^{Rex(κ)}(C^κ, D^κ)` is a categorical equivalence. -/
theorem categoricalEquivalences_prLKappaRestrict
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hC : IsKappaCompactlyGenerated C κ) (hD : IsKappaCompactlyGenerated D κ) :
    categoricalEquivalences (prLKappaRestrict κ hκ C D hC.1) := by
  obtain ⟨C₀, _, hC₀, e, he⟩ := (isKappaCompactlyGenerated_iff_exists_isKappaClosed_indObjects hκ).1 hC
  let I := (indObjects C₀ κ : SSet.{u + 1})
  let hI := hasSmallKappaFilteredColimits_indObjects C₀ hκ
  let IK := (kappaCompactObjectSubcategory.{u + 1, u, u} I κ : SSet.{u + 1})
  let CK := (kappaCompactObjectSubcategory.{u + 1, u, u} C κ : SSet.{u + 1})
  let DK := (kappaCompactObjectSubcategory.{u + 1, u, u} D κ : SSet.{u + 1})
  let hePres : PreservesKappaCompactObjects.{u + 1, u, u} κ e :=
    preservesKappaCompactObjects_of_categoricalEquivalences he hI
  let eK : IK ⟶ CK := kappaCompactMap.{u + 1, u, u} e hePres
  have heK : categoricalEquivalences eK := categoricalEquivalences_kappaCompactMap.{u + 1, u, u} he hI
  obtain ⟨g, hge, heg⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨e, heg, hge⟩
  obtain ⟨gK, hgKeK, heKgK⟩ := (categoricalEquivalences_iff_exists_inverse eK).1 heK
  have hgK : categoricalEquivalences gK :=
    (categoricalEquivalences_iff_exists_inverse gK).2 ⟨eK, heKgK, hgKeK⟩
  have hPreE : categoricalEquivalences ((pre e).app D) :=
    (SSet.categoricalEquivalences_iff_pre e).1 he D
  have hPreEK : categoricalEquivalences ((pre eK).app DK) :=
    (SSet.categoricalEquivalences_iff_pre eK).1 heK DK
  have hPQ : ∀ v : ((ihom C).obj D) _⦋0⦌,
      (let F := (functionSpaceVertexEquiv C D).symm v
       PreservesColimitsIndexedBy smallShapes.{u, u + 1} F ∧
         PreservesKappaCompactObjects.{u + 1, u, u} κ F) ↔
      (let G := (functionSpaceVertexEquiv I D).symm (((pre e).app D).app (op ⦋0⦌) v)
       PreservesColimitsIndexedBy smallShapes.{u, u + 1} G ∧
         PreservesKappaCompactObjects.{u + 1, u, u} κ G) := by
    intro v
    change (PreservesColimitsIndexedBy smallShapes.{u, u + 1} ((functionSpaceVertexEquiv C D).symm v) ∧
        PreservesKappaCompactObjects.{u + 1, u, u} κ ((functionSpaceVertexEquiv C D).symm v)) ↔
      (PreservesColimitsIndexedBy smallShapes.{u, u + 1}
          ((functionSpaceVertexEquiv I D).symm (((pre e).app D).app (op ⦋0⦌) v)) ∧
        PreservesKappaCompactObjects.{u + 1, u, u} κ
          ((functionSpaceVertexEquiv I D).symm (((pre e).app D).app (op ⦋0⦌) v)))
    rw [pre_app_zero]
    have hCCol := hasSmallKappaFilteredColimits_of_categoricalEquivalences he hI
    constructor
    · rintro ⟨hFcol, hFpres⟩
      exact ⟨preservesColimitsIndexedBy_comp
          (preservesColimitsIndexedBy_of_categoricalEquivalences _ he) hFcol,
        fun x hx ↦ hFpres _ (hePres x hx)⟩
    · rintro ⟨hEFcol, hEFpres⟩
      have hGEF : AreHomotopic (g ≫ (e ≫ (functionSpaceVertexEquiv C D).symm v))
          ((functionSpaceVertexEquiv C D).symm v) := by
        rw [← Category.assoc]
        simpa only [Category.id_comp] using
          ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heg).comp_right _
      exact ⟨(preservesColimitsIndexedBy_of_areHomotopic hGEF).1
          (preservesColimitsIndexedBy_comp
            (preservesColimitsIndexedBy_of_categoricalEquivalences _ hg) hEFcol),
        (preservesKappaCompactObjects_iff_of_areHomotopic hGEF).1
          (fun x hx ↦ hEFpres _ (preservesKappaCompactObjects_of_categoricalEquivalences hg hCCol x hx))⟩
  have hQiso : ∀ {y₁ y₂ : ((ihom I).obj D) _⦋0⦌},
      Nonempty (HomotopyCategory.mk y₁ ≅ HomotopyCategory.mk y₂) →
      ((let G := (functionSpaceVertexEquiv I D).symm y₁
        PreservesColimitsIndexedBy smallShapes.{u, u + 1} G ∧
          PreservesKappaCompactObjects.{u + 1, u, u} κ G) ↔
       (let G := (functionSpaceVertexEquiv I D).symm y₂
        PreservesColimitsIndexedBy smallShapes.{u, u + 1} G ∧
          PreservesKappaCompactObjects.{u + 1, u, u} κ G)) := by
    intro y₁ y₂ hIso
    have hH : AreHomotopic ((functionSpaceVertexEquiv I D).symm y₁)
        ((functionSpaceVertexEquiv I D).symm y₂) := by
      have heq (y : ((ihom I).obj D) _⦋0⦌) :
          (functorSimplicialSetVertexEquiv I D).symm ((functionSpaceVertexEquiv I D).symm y) = y :=
        Equiv.apply_symm_apply (functionSpaceVertexEquiv I D) y
      unfold AreHomotopic
      rwa [heq y₁, heq y₂]
    exact and_congr (preservesColimitsIndexedBy_of_areHomotopic hH)
      (preservesKappaCompactObjects_iff_of_areHomotopic hH)
  let prePrL : (prLKappaFunctorCategory κ C D : SSet.{u + 1}) ⟶
      (prLKappaFunctorCategory κ I D : SSet.{u + 1}) :=
    Subcomplex.lift ((prLKappaFunctorCategory κ C D).ι ≫ (pre e).app D)
      (range_le_fullSubcategory_of_vertices _ _ fun v ↦
        (hPQ v.val).1 ((mem_fullSubcategory_obj_zero _ v.val).1 v.property))
  have hPrePrL : categoricalEquivalences prePrL :=
    categoricalEquivalences_fullSubcategory_of_iff _ _ ((pre e).app D) hPreE hPQ hQiso
  have hPQK : ∀ v : ((ihom CK).obj DK) _⦋0⦌,
      PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) ((functionSpaceVertexEquiv CK DK).symm v) ↔
      PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
        ((functionSpaceVertexEquiv IK DK).symm (((pre eK).app DK).app (op ⦋0⦌) v)) := by
    intro v
    rw [pre_app_zero]
    constructor
    · intro hv
      exact preservesColimitsIndexedBy_comp
        (preservesColimitsIndexedBy_of_categoricalEquivalences _ heK) hv
    · intro hv
      have hH : AreHomotopic (gK ≫ (eK ≫ (functionSpaceVertexEquiv CK DK).symm v))
          ((functionSpaceVertexEquiv CK DK).symm v) := by
        rw [← Category.assoc]
        simpa only [Category.id_comp] using
          ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heKgK).comp_right _
      exact (preservesColimitsIndexedBy_of_areHomotopic hH).1
        (preservesColimitsIndexedBy_comp
          (preservesColimitsIndexedBy_of_categoricalEquivalences _ hgK) hv)
  have hQisoK : ∀ {y₁ y₂ : ((ihom IK).obj DK) _⦋0⦌},
      Nonempty (HomotopyCategory.mk y₁ ≅ HomotopyCategory.mk y₂) →
      (PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) ((functionSpaceVertexEquiv IK DK).symm y₁) ↔
       PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) ((functionSpaceVertexEquiv IK DK).symm y₂)) := by
    intro y₁ y₂ hIso
    have hH : AreHomotopic ((functionSpaceVertexEquiv IK DK).symm y₁)
        ((functionSpaceVertexEquiv IK DK).symm y₂) := by
      have heq (y : ((ihom IK).obj DK) _⦋0⦌) :
          (functorSimplicialSetVertexEquiv IK DK).symm ((functionSpaceVertexEquiv IK DK).symm y) = y :=
        Equiv.apply_symm_apply (functionSpaceVertexEquiv IK DK) y
      unfold AreHomotopic
      rwa [heq y₁, heq y₂]
    exact preservesColimitsIndexedBy_of_areHomotopic hH
  let preRexEK : (rexFunctorCategory κ CK DK : SSet.{u + 1}) ⟶
      (rexFunctorCategory κ IK DK : SSet.{u + 1}) :=
    Subcomplex.lift ((rexFunctorCategory κ CK DK).ι ≫ (pre eK).app DK)
      (range_le_fullSubcategory_of_vertices _ _ fun v ↦
        (hPQK v.val).1 ((mem_fullSubcategory_obj_zero _ v.val).1 v.property))
  have hPreRexEK : categoricalEquivalences preRexEK :=
    categoricalEquivalences_fullSubcategory_of_iff _ _ ((pre eK).app DK) hPreEK hPQK hQisoK
  have hSq : prLKappaRestrict κ hκ C D hC.1 ≫ preRexEK =
      prePrL ≫ prLKappaRestrict κ hκ I D (admitsColimitsIndexedBy_smallShapes_indObjects hC₀) := by
    apply (cancel_mono (rexFunctorCategory κ IK DK).ι).1
    have : Mono ((ihom IK).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι) :=
      CategoryTheory.Functor.map_mono _ _
    apply (cancel_mono ((ihom IK).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι)).1
    have hPreMap : (pre eK).app DK ≫ (ihom IK).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι =
        (ihom CK).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι ≫ (pre eK).app D := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
        MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq,
        ← Category.id_comp ((ihom CK).map _), MonoidalClosed.uncurry_natural_right,
        MonoidalClosed.uncurry_id_eq_ev, Category.assoc]
    have hPrePrLι : prePrL ≫ (prLKappaFunctorCategory κ I D).ι =
        (prLKappaFunctorCategory κ C D).ι ≫ (pre e).app D := Subcomplex.lift_ι _ _
    have hPreRexEKι : preRexEK ≫ (rexFunctorCategory κ IK DK).ι =
        (rexFunctorCategory κ CK DK).ι ≫ (pre eK).app DK := Subcomplex.lift_ι _ _
    calc
      (prLKappaRestrict κ hκ C D hC.1 ≫ preRexEK) ≫ (rexFunctorCategory κ IK DK).ι ≫
          (ihom IK).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι
        = (prLKappaRestrict κ hκ C D hC.1 ≫ (rexFunctorCategory κ CK DK).ι ≫
            (ihom CK).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι) ≫
            (pre eK).app D := by
          rw [Category.assoc, ← Category.assoc preRexEK, hPreRexEKι, Category.assoc, hPreMap,
            ← Category.assoc, ← Category.assoc, Category.assoc (prLKappaRestrict _ _ _ _ _)]
      _ = (prLKappaFunctorCategory κ C D).ι ≫ (pre (eK ≫ (kappaCompactObjectSubcategory.{u + 1, u, u} C κ).ι)).app D := by
          rw [prLKappaRestrict_post, Category.assoc, ← pre_comp_app]
      _ = ((prLKappaFunctorCategory κ C D).ι ≫ (pre e).app D) ≫
            (pre (kappaCompactObjectSubcategory.{u + 1, u, u} I κ).ι).app D := by
          rw [kappaCompactMap_ι, pre_comp_app, Category.assoc]
      _ = (prePrL ≫ prLKappaRestrict κ hκ I D (admitsColimitsIndexedBy_smallShapes_indObjects hC₀)) ≫
            (rexFunctorCategory κ IK DK).ι ≫
            (ihom IK).map (kappaCompactObjectSubcategory.{u + 1, u, u} D κ).ι := by
          rw [← hPrePrLι, Category.assoc, ← prLKappaRestrict_post, ← Category.assoc]
  have hInd := categoricalEquivalences_prLKappaRestrict_ind C₀ hC₀ hD
  have hComp : categoricalEquivalences (prLKappaRestrict κ hκ C D hC.1 ≫ preRexEK) := by
    rw [hSq]
    exact categoricalEquivalences.comp_mem _ _ hPrePrL hInd
  exact categoricalEquivalences.of_postcomp _ _ hPreRexEK hComp

end

end HigherToposTheory.CompactlyGeneratedLocalization
