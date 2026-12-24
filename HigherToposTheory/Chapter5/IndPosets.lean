module

public import HigherToposTheory.Chapter5.IndNCategories
public import HigherToposTheory.Chapter5.PosetNerveCompactObjects
import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter5.IndKanExtension

/-!
# Ind-objects of a poset

Let `P` be a small poset and `κ` a regular cardinal. The `∞`-category `Ind_κ(N(P))` of
[HTT Definition 5.3.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=421) is the nerve of
the poset of `κ`-ideals of `P`. A `κ`-ideal is a lower set `I` such that every subset of `I` with
fewer than `κ` elements has an upper bound in `I`.

* `KappaIdeal`: the poset of `κ`-ideals.
* `KappaIdeal.isLUB_sUnion`, `KappaIdeal.mem_iff_of_isLUB`: `κ`-directed least upper bounds of
  `κ`-ideals are unions.
* `exists_categoricalEquivalences_indObjects_nerve_kappaIdeal`: `Ind_κ(N(P))` is equivalent to the
  nerve of the poset of `κ`-ideals.

## The argument

By Remark 5.3.5.6, the case `n = 0`, there is an equivalence of `Ind_κ(N(P))` with `N(A)` for a
poset `A`. The Yoneda embedding gives an embedding `y` of `P` in `A` with `κ`-compact values. An
element `a` of `A` is sent to the set of all `p` with `y(p) ≤ a`. This is a `κ`-ideal with least
upper bound `a`, since `a` is a `κ`-filtered colimit of values of `y`. Every `κ`-ideal `I` occurs,
since the `κ`-directed diagram `I → A` has a colimit and the values of `y` are `κ`-compact.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- The `κ`-ideals of a poset `P`: the lower sets `I` such that every subset of `I` with fewer than
`κ` elements has an upper bound in `I`. For `κ > 0` a `κ`-ideal is nonempty. They are ordered by
inclusion. -/
@[expose] def KappaIdeal (P : Type u) [PartialOrder P] (κ : Cardinal.{v}) : Type u :=
  {I : LowerSet P // ∀ S : Set P, S ⊆ I → HasCardinalLT S κ → ∃ b ∈ I, ∀ a ∈ S, a ≤ b}

namespace KappaIdeal

variable {P : Type u} [PartialOrder P] {κ : Cardinal.{v}}

instance : PartialOrder (KappaIdeal P κ) :=
  Subtype.partialOrder _

instance : SetLike (KappaIdeal P κ) P where
  coe I := I.1
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

theorem le_iff {I J : KappaIdeal P κ} : I ≤ J ↔ ∀ p ∈ I, p ∈ J := Iff.rfl

theorem mem_of_le (I : KappaIdeal P κ) {p q : P} (h : p ≤ q) (hq : q ∈ I) : p ∈ I :=
  I.1.lower h hq

theorem exists_upperBound (I : KappaIdeal P κ) {S : Set P} (hS : ∀ a ∈ S, a ∈ I)
    (hκ : HasCardinalLT S κ) : ∃ b ∈ I, ∀ a ∈ S, a ≤ b :=
  I.2 S hS hκ

/-- The union of a `κ`-directed set of `κ`-ideals. -/
@[expose] def sUnion (D : Set (KappaIdeal P κ))
    (hD : ∀ S ⊆ D, HasCardinalLT S κ → ∃ I ∈ D, ∀ J ∈ S, J ≤ I) : KappaIdeal P κ :=
  ⟨⟨{p | ∃ I ∈ D, p ∈ I}, fun _ _ h ⟨I, hI, hp⟩ ↦ ⟨I, hI, I.mem_of_le h hp⟩⟩, fun S hS hκ ↦ by
    choose I hI hp using fun a : S ↦ hS a.2
    obtain ⟨J, hJ, hle⟩ := hD (Set.range I) (Set.range_subset_iff.2 hI)
      (hκ.of_surjective _ Set.rangeFactorization_surjective)
    obtain ⟨b, hb, hb'⟩ := J.exists_upperBound (S := S)
      (fun a ha ↦ hle _ ⟨⟨a, ha⟩, rfl⟩ (hp ⟨a, ha⟩)) hκ
    exact ⟨b, ⟨J, hJ, hb⟩, hb'⟩⟩

/-- The union of a `κ`-directed set of `κ`-ideals is its least upper bound. -/
theorem isLUB_sUnion (D : Set (KappaIdeal P κ))
    (hD : ∀ S ⊆ D, HasCardinalLT S κ → ∃ I ∈ D, ∀ J ∈ S, J ≤ I) : IsLUB D (sUnion D hD) :=
  ⟨fun I hI _ hp ↦ ⟨I, hI, hp⟩, fun _ hJ _ ⟨_, hI, hp⟩ ↦ hJ hI hp⟩

/-- An element belongs to the least upper bound of a `κ`-directed set of `κ`-ideals if and only if
it belongs to a member of the set. -/
theorem mem_iff_of_isLUB {D : Set (KappaIdeal P κ)}
    (hD : ∀ S ⊆ D, HasCardinalLT S κ → ∃ I ∈ D, ∀ J ∈ S, J ≤ I) {U : KappaIdeal P κ}
    (hU : IsLUB D U) {p : P} : p ∈ U ↔ ∃ I ∈ D, p ∈ I := by
  rw [hU.unique (isLUB_sUnion D hD)]
  rfl

end KappaIdeal

/-- The set of values of a `κ`-filtered diagram in the nerve of a poset is `κ`-directed. -/
theorem IsKappaFiltered.exists_upperBound_range_posetNerveEval {A : Type u} [PartialOrder A]
    {κ : Cardinal.{v}} {K : SSet.{u}} (hK : IsKappaFiltered K κ) (p : K ⟶ nerve A)
    (S : Set A) (hS : S ⊆ Set.range (posetNerveEval p)) (hκ : HasCardinalLT S κ) :
    ∃ b ∈ Set.range (posetNerveEval p), ∀ a ∈ S, a ≤ b := by
  choose k hk using fun a : S ↦ hS a.2
  obtain ⟨l, hl⟩ := ((isKappaFiltered_iff_shared K κ).1 hK).exists_commonTarget hκ k
  exact ⟨_, ⟨l, rfl⟩, fun a ha ↦ (hk ⟨a, ha⟩).symm.trans_le
    (posetNerveEval_le_of_nonempty_edge p (hl ⟨a, ha⟩))⟩

/-! ### An abstract recognition -/

section Recognition

variable {P : Type u} [PartialOrder P] {κ : Cardinal.{u}} {A : Type (u + 1)} [PartialOrder A]

/-- Let `y : P → A` be an order embedding of a small poset with `κ`-compact values, such that every
element of `A` is the least upper bound of a small `κ`-filtered diagram of values of `y`. If `N(A)`
has small `κ`-filtered colimits, then `A` is the poset of `κ`-ideals of `P`. -/
private theorem nonempty_orderIso_kappaIdeal (y : P ↪o A)
    (hcol : HasSmallKappaFilteredColimits.{u + 1, u, u} (nerve A) κ)
    (hy : ∀ p, IsKappaCompactObject.{u + 1, u, u} (C := nerve A) κ (nerveEquiv.symm (y p)))
    (hgen : ∀ a : A, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ) (q : K ⟶ nerve A), (∀ k, posetNerveEval q k ∈ Set.range y) ∧
        IsLUB (Set.range (posetNerveEval q)) a) :
    Nonempty (A ≃o KappaIdeal P κ) := by
  let Φ (a : A) : KappaIdeal P κ := ⟨⟨{p | y p ≤ a}, fun _ _ h hp ↦ (y.monotone h).trans hp⟩, by
    intro S hS hκ
    obtain ⟨K, _, hK, q, hq, ha⟩ := hgen a
    choose k hk using fun s : S ↦ (hy s).exists_le_posetNerveEval hK q ha (hS s.2)
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hK.exists_upperBound_range_posetNerveEval q
      (Set.range fun s ↦ posetNerveEval q (k s)) (by rintro _ ⟨s, rfl⟩; exact ⟨k s, rfl⟩)
      (hκ.of_surjective _ Set.rangeFactorization_surjective)
    obtain ⟨p, hp⟩ := hq l
    exact ⟨p, show y p ≤ a from hp ▸ ha.1 ⟨l, rfl⟩, fun s hs ↦
      y.le_iff_le.1 (((hk ⟨s, hs⟩).trans (hl _ ⟨⟨s, hs⟩, rfl⟩)).trans_eq hp.symm)⟩⟩
  have hΦ (a b : A) : Φ a ≤ Φ b ↔ a ≤ b := by
    refine ⟨fun h ↦ ?_, fun h p hp ↦ le_trans hp h⟩
    obtain ⟨K, _, hK, q, hq, ha⟩ := hgen a
    refine ha.2 ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨p, hp⟩ := hq k
    exact hp ▸ h (show y p ≤ a from hp ▸ ha.1 ⟨k, rfl⟩)
  have hsurj : Function.Surjective Φ := by
    intro I
    let F : ULift.{u + 1} {p // p ∈ I} →o A := ⟨fun p ↦ y p.down.1, fun _ _ h ↦ y.monotone h⟩
    have hJ (S : Set (ULift.{u + 1} {p // p ∈ I})) (hS : HasCardinalLT S κ) :
        ∃ b, ∀ j ∈ S, j ≤ b := by
      obtain ⟨b, hb, hb'⟩ := I.exists_upperBound (S := Set.range fun s : S ↦ s.1.down.1)
        (by rintro _ ⟨s, rfl⟩; exact s.1.down.2)
        (hS.of_surjective _ Set.rangeFactorization_surjective)
      exact ⟨⟨⟨b, hb⟩⟩, fun j hj ↦ hb' _ ⟨⟨j, hj⟩, rfl⟩⟩
    obtain ⟨a, ha⟩ := hcol.exists_isLUB_range hJ F
    refine ⟨a, SetLike.ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ha.1 ⟨⟨⟨p, hp⟩⟩, rfl⟩⟩⟩
    obtain ⟨j, hj⟩ := (hy p).exists_le_of_isLUB hJ F ha hp
    exact I.mem_of_le (y.le_iff_le.1 hj) j.down.2
  exact ⟨(OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff Φ hΦ) hsurj)⟩

end Recognition

/-! ### The equivalence -/

section Equivalence

private abbrev IndNerve (P : Type u) [PartialOrder P] (κ : Cardinal.{u}) : SSet.{u + 1} :=
  indObjects (nerve P) κ

private abbrev LiftedNerve (P : Type u) [PartialOrder P] : SSet.{u + 1} :=
  (SSet.uliftFunctor.{u + 1, u}).obj (nerve P)

variable {P : Type u} [PartialOrder P] {κ : Cardinal.{u}} {A : Type (u + 1)} [PartialOrder A]

private instance : (LiftedNerve P).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance

private abbrev liftedVertex (p : P) : (LiftedNerve P) _⦋0⦌ := ULift.up (nerveEquiv.symm p)

private theorem nonempty_hom_liftedVertex_iff {p q : P} :
    Nonempty (HomotopyCategory.mk (liftedVertex p) ⟶ HomotopyCategory.mk (liftedVertex q)) ↔
      p ≤ q := by
  constructor
  · rintro ⟨s⟩
    obtain ⟨s, -⟩ := exists_edge_of_homotopyCategory_hom s
    exact leOfHom (CategoryTheory.nerve.homEquiv
      (⟨s.edge.down, congrArg ULift.down s.src_eq, congrArg ULift.down s.tgt_eq⟩ :
        (nerve P).Edge (nerveEquiv.symm p) (nerveEquiv.symm q)))
  · intro h
    let s : (nerve P).Edge (nerveEquiv.symm p) (nerveEquiv.symm q) :=
      CategoryTheory.nerve.homEquiv.symm (homOfLE h)
    exact ⟨HomotopyCategory.homMk (⟨ULift.up s.edge, congrArg ULift.up s.src_eq,
      congrArg ULift.up s.tgt_eq⟩ : (LiftedNerve P).Edge (liftedVertex p) (liftedVertex q))⟩

private theorem nonempty_hom_nerve_iff {x y : (nerve A) _⦋0⦌} :
    Nonempty (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) ↔ nerveEquiv x ≤ nerveEquiv y :=
  ⟨fun ⟨s⟩ ↦ leOfHom (CategoryTheory.nerve.homEquiv
      (exists_edge_of_homotopyCategory_hom s).choose),
    fun h ↦ ⟨HomotopyCategory.homMk (CategoryTheory.nerve.homEquiv.symm (homOfLE h))⟩⟩

private theorem nonempty_hom_map_iff {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : Nonempty (mapHomotopyCategory f).FullyFaithful) {x y : X _⦋0⦌} :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk (f.app (op ⦋0⦌) y)) ↔
      Nonempty (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :=
  ⟨fun ⟨s⟩ ↦ ⟨hf.some.preimage s⟩, fun ⟨s⟩ ↦ ⟨(mapHomotopyCategory f).map s⟩⟩

private theorem fullyFaithful_of_categoricalEquivalences {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {f : X ⟶ Y} (hf : categoricalEquivalences f) :
    Nonempty (mapHomotopyCategory f).FullyFaithful := by
  have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f
    hf).isEquivalence_mapHomotopyCategory
  exact ⟨.ofFullyFaithful _⟩

/-- The Yoneda embedding of `P` in a poset whose nerve is equivalent to `Ind_κ(N(P))`. -/
private noncomputable def yonedaOrderEmbedding (hκ : κ.IsRegular) {e : IndNerve P κ ⟶ nerve A}
    (he : categoricalEquivalences e) : P ↪o A :=
  OrderEmbedding.ofMapLEIff
    (fun p ↦ nerveEquiv (e.app (op ⦋0⦌)
      (printedIndYonedaVertex (C := nerve P) hκ (nerveEquiv.symm p))))
    fun _ _ ↦ nonempty_hom_nerve_iff.symm.trans
      ((nonempty_hom_map_iff (fullyFaithful_of_categoricalEquivalences he)).trans
        ((nonempty_hom_map_iff (printedIndYoneda_isFullyFaithful (nerve P) hκ).ordinary).trans
          nonempty_hom_liftedVertex_iff))

set_option backward.isDefEq.respectTransparency false in
/-- Every object of `Ind_κ(C)` is the colimit of a small `κ`-filtered diagram of representable
presheaves. -/
private theorem exists_yoneda_colimitDiagram (C : SSet.{u}) [C.Quasicategory] (hκ : κ.IsRegular)
    (X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K) (_ : IsKappaFiltered K κ)
      (d : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
      (c : simplicialRightCone K ⟶ (indObjects C κ : SSet.{u + 1})),
      simplicialRightConeDiagram.app K ≫ c = d ≫ printedIndYoneda C hκ ∧ IsColimitDiagram c ∧
        simplicialRightConePoint.app K ≫ c = SSet.const X := by
  refine ⟨printedYonedaDensityIndex C X.val, printedYonedaDensityIndex_degreewiseSmall C X.val,
    (isKappaFiltered_printedYonedaDensityIndex_iff X.val).2
      ((mem_indObjects_obj_zero C κ X.val).1 X.property),
    PointwiseKanExtension.linkProjection (printedYonedaEmbedding C) (SSet.const X.val),
    indYonedaDensityCone C κ hκ X, ?_, isColimitDiagram_indYonedaDensityCone C κ hκ X, ?_⟩
  · apply (cancel_mono (indObjects C κ).ι).1
    rw [Category.assoc, indYonedaDensityCone_ι, Category.assoc, printedIndYoneda_ι]
    exact printedYonedaDensityCone_diagram C X.val
  · apply (cancel_mono (indObjects C κ).ι).1
    rw [Category.assoc, indYonedaDensityCone_ι, printedYonedaDensityCone_apex, SSet.const_comp]
    rfl

private theorem const_app_vertex {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  change Y.map _ y = y
  rw [← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌)]
  exact ConcreteCategory.congr_hom (Y.map_id _) y

private theorem exists_yoneda_isLUB (hκ : κ.IsRegular) {e : IndNerve P κ ⟶ nerve A}
    (he : categoricalEquivalences e) (a : A) :
    ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K) (_ : IsKappaFiltered K κ)
      (q : K ⟶ nerve A), (∀ k, posetNerveEval q k ∈ Set.range (yonedaOrderEmbedding hκ he)) ∧
        IsLUB (Set.range (posetNerveEval q)) a := by
  obtain ⟨X, ⟨i⟩⟩ :=
    ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse e).1 he).1.mem_essImage
      (HomotopyCategory.mk (nerveEquiv.symm a))
  obtain ⟨X, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective X
  have hX : nerveEquiv (e.app (op ⦋0⦌) X) = a :=
    le_antisymm (nonempty_hom_nerve_iff.1 ⟨i.hom⟩) (nonempty_hom_nerve_iff.1 ⟨i.inv⟩)
  obtain ⟨K, hK, hKf, d, c, hd, hc, hp⟩ := exists_yoneda_colimitDiagram (nerve P) hκ X
  refine ⟨K, hK, hKf, simplicialRightConeDiagram.app K ≫ c ≫ e, fun k ↦ ?_, ?_⟩
  · rw [← Category.assoc, hd]
    exact ⟨nerveEquiv (d.app (op ⦋0⦌) k).down, congrArg (fun z : (nerve P) _⦋0⦌ ↦
      nerveEquiv (e.app (op ⦋0⦌) (printedIndYonedaVertex hκ z))) (nerveEquiv.symm_apply_apply _)⟩
  · have hc' := (isColimitDiagram_nerve_iff (c ≫ e)).1
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc)
    have ha : rightConeApex (c ≫ e) = a := by
      refine Eq.trans (congrArg (fun f : (Δ[0] : SSet.{u + 1}) ⟶ IndNerve P κ ↦
        nerveEquiv (e.app (op ⦋0⦌) (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) hp) ?_
      rw [const_app_vertex, hX]
    exact ha ▸ hc'

/-- `Ind_κ(N(P))` is equivalent to the nerve of a poset. This is HTT Remark 5.3.5.6 for `n = 0`. -/
private theorem exists_poset_indNerve (P : Type u) [PartialOrder P] (κ : Cardinal.{u}) :
    ∃ (A : Type (u + 1)) (_ : PartialOrder A) (e : IndNerve P κ ⟶ nerve A),
      categoricalEquivalences e := by
  obtain ⟨D, f, hD, hf⟩ := exists_isNCategory_isCategoricalEquivalence_indObjects
    (C := nerve P) (n := 0) (by norm_num)
    ⟨nerve P, 𝟙 _, isNCategory_zero_nerve P, SimplicialMap.IsCategoricalEquivalence.id _⟩ κ
  have : D.Quasicategory := hD.quasicategory
  obtain ⟨A, _, ⟨i⟩⟩ := hD.exists_iso_nerve_partialOrder
  obtain ⟨g, hg₁, hg₂⟩ :=
    (categoricalEquivalences_iff_exists_inverse f).1 hf.categoricalEquivalences
  exact ⟨A, inferInstance, g ≫ i.hom, categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hg₂, hg₁⟩)
    (categoricalEquivalences.of_isIso _)⟩

private theorem nonempty_orderIso_of_indNerve (hκ : κ.IsRegular) {e : IndNerve P κ ⟶ nerve A}
    (he : categoricalEquivalences e) : Nonempty (A ≃o KappaIdeal P κ) := by
  have hcol : HasSmallKappaFilteredColimits.{u + 1, u, u} (nerve A) κ :=
    hasSmallKappaFilteredColimits_of_categoricalEquivalences he
      (hasSmallKappaFilteredColimits_indObjects _ hκ)
  refine nonempty_orderIso_kappaIdeal (yonedaOrderEmbedding hκ he) hcol (fun p ↦ ?_)
    (exists_yoneda_isLUB hκ he)
  have h : nerveEquiv.symm (yonedaOrderEmbedding hκ he p) =
      e.app (op ⦋0⦌) (printedIndYonedaVertex (C := nerve P) hκ (nerveEquiv.symm p)) :=
    nerveEquiv.symm_apply_apply _
  rw [h]
  exact isKappaCompactObject_of_categoricalEquivalences he
    (isKappaCompactObject_printedIndYonedaVertex (C := nerve P) hκ (nerveEquiv.symm p))

private def nerveIsoOfOrderIso {A B : Type u} [PartialOrder A] [PartialOrder B] (E : A ≃o B) :
    nerve A ≅ nerve B where
  hom := nerveMap E.monotone.functor
  inv := nerveMap E.symm.monotone.functor
  hom_inv_id := nerve_poset_hom_ext fun x ↦
    nerveEquiv.injective (E.symm_apply_apply (nerveEquiv x))
  inv_hom_id := nerve_poset_hom_ext fun x ↦
    nerveEquiv.injective (E.apply_symm_apply (nerveEquiv x))

/-- **`Ind_κ` of a poset.** Let `P` be a small poset and `κ` a small regular cardinal. The
`∞`-category `Ind_κ(N(P))` is equivalent to the nerve of the poset of `κ`-ideals of `P`. -/
theorem exists_categoricalEquivalences_indObjects_nerve_kappaIdeal (P : Type u) [PartialOrder P]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ∃ e : (indObjects (nerve P) κ : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} (KappaIdeal P κ)),
      categoricalEquivalences e := by
  obtain ⟨A, _, e, he⟩ := exists_poset_indNerve P κ
  obtain ⟨E⟩ := nonempty_orderIso_of_indNerve hκ he
  exact ⟨e ≫ (nerveIsoOfOrderIso (E.trans ULift.orderIso.symm)).hom,
    categoricalEquivalences.comp_mem _ _ he (categoricalEquivalences.of_isIso _)⟩

end Equivalence

end HigherToposTheory
