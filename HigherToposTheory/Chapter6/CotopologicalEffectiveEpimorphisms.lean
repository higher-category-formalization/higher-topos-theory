module

public import HigherToposTheory.Chapter6.CotopologicalLocalizations
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter7.HypercompleteSheaves
import all HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import all HigherToposTheory.Chapter7.InfinityToposConnectivity

/-!
# Cotopological localizations detect effective epimorphisms

HTT Remark 6.5.2.18,
[page 690 of the PDF](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=690)
(April 9, 2017, printed p. 672). Let `F = f^* : X ⟶ Y` be the inverse image of a geometric morphism
of ∞-topoi which satisfies the equivalent conditions of HTT Proposition 6.5.2.16: every monomorphism
of `X` that `F` inverts is an equivalence (`ReflectsIsoOnMonomorphisms`). Let `u : x → z` be a
morphism of `X` and `u = u'' ∘ u'` a factorization with `u'` an effective epimorphism and `u''` a
monomorphism.

* `u''` is an equivalence if and only if `F(u'')` is
  (`ReflectsIsoOnMonomorphisms.isIso_map_iff_of_isMonomorphism`).
* `u` is an effective epimorphism if and only if `F(u)` is
  (`GeometricMorphism.isEffectiveEpimorphism_inverseImage_iff`).

`GeometricMorphism.tfae_of_factorization` puts both together, for every factorization as above.

## Hypotheses

The remark holds for quasicategories `C` and `D` in place of `X` and `Y`.

* If `F(u)` is an effective epimorphism, then so is `u`
  (`ReflectsIsoOnMonomorphisms.isEffectiveEpimorphism_of_map`). Here `F` is left exact, and `D` has
  colimits of simplicial objects. Nothing else is used about `D`: neither pullbacks nor Čech nerves
  nor universality of colimits.
* The converse is HTT Remark 6.2.3.6. It uses that `F` preserves colimits of simplicial objects, and
  not the condition on monomorphisms.
* `reflectsIsoOnMonomorphisms_iff_forall_isEffectiveEpimorphism`: the first implication
  characterizes the functors with the condition on monomorphisms.

## Connective morphisms

An effective epimorphism is a `0`-connective morphism. The remark extends to all degrees: `u` is
`n`-connective if and only if `F(u)` is, for `-1 ≤ n ≤ ∞`
(`GeometricMorphism.isNConnective_inverseImage_iff`). This is not in the source. For a cotopological
localization `L` of `X` (HTT Definition 6.5.2.17) these are
`IsCotopologicalLocalization.isEffectiveEpimorphism_map_iff` and
`IsCotopologicalLocalization.isNConnective_map_iff`.

## Proof

Let `F(u)` be an effective epimorphism, and let `u` factor through a monomorphism `m`. Then `F(m)`
is a monomorphism through which `F(u)` factors, so it is an equivalence, and `m` is an equivalence
by assumption. Hence `u` is an effective epimorphism (`isEffectiveEpimorphism_of_forall_isIso`).
This argument does not choose a factorization of `u`. The source applies HTT Corollary 6.2.3.12 to
one. In `ReflectsIsoOnMonomorphisms.tfae_of_factorization` the factorization is given, and then the
Čech nerve of `u` is not needed either.

For connective morphisms we use induction on `n`: `F` takes the diagonal of `u` to the diagonal of
`F(u)`, and a morphism is `(n + 1)`-connective if and only if it is an effective epimorphism with
`n`-connective diagonal (HTT Proposition 6.5.1.18).
-/

public section

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{u}} [C.Quasicategory] {F : C ⟶ D}

/-! ### Monomorphisms and effective epimorphisms -/

/-- **HTT Remark 6.5.2.18, first assertion.** If `F` satisfies condition (1) of HTT Proposition
6.5.2.16, then a monomorphism `m` is an equivalence if and only if `F(m)` is. -/
theorem ReflectsIsoOnMonomorphisms.isIso_map_iff_of_isMonomorphism
    (h : ReflectsIsoOnMonomorphisms F) {y z : C _⦋0⦌} {m : Edge y z} (hm : IsMonomorphism m) :
    IsIso (homMk (m.map F)) ↔ IsIso (homMk m) :=
  ⟨h m hm, fun _ ↦ (mapHomotopyCategory F).map_isIso (homMk m)⟩

/-- Let `u = m ∘ e` with `e` an effective epimorphism and `m` a monomorphism. Then `u` is an
effective epimorphism if and only if `m` is an equivalence. -/
theorem IsEffectiveEpimorphism.comp_monomorphism_iff_isIso
    (hC : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    {x y z : C _⦋0⦌} {u : Edge x z} {e : Edge x y} {m : Edge y z} (he : IsEffectiveEpimorphism e)
    (hm : IsMonomorphism m) (w : homMk e ≫ homMk m = homMk u) :
    IsEffectiveEpimorphism u ↔ IsIso (homMk m) := by
  refine ⟨fun hu ↦ hu.isIso_of_isTruncatedMorphism hC hm _ w, fun _ ↦ ?_⟩
  exact (isEffectiveEpimorphism_iff_of_areHomotopic (areHomotopic_of_commSq (Iso.refl _)
    (asIso (homMk m)) (w.trans (Category.id_comp _).symm))).1 he

omit [C.Quasicategory] in
private theorem ConnectivityAmbient.exists_isInfinityLimit (hC : ConnectivityAmbient C)
    ⦃K : SSet.{u}⦄ (_ : K.Finite) (p : K ⟶ C) : ∃ c, IsInfinityLimit p c := by
  obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram K p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

/-- **`F` detects effective epimorphisms.** Let `F` be left exact and satisfy condition (1) of HTT
Proposition 6.5.2.16. If `F(s)` is an effective epimorphism, then so is `s`. Of the target `D` we
use only that it has colimits of simplicial objects. The case where `F(s)` is an equivalence is
`ReflectsIsoOnMonomorphisms.isEffectiveEpimorphism`; it needs no hypothesis on `D`. -/
theorem ReflectsIsoOnMonomorphisms.isEffectiveEpimorphism_of_map (hC : ConnectivityAmbient C)
    (hD : ∀ p : (simplexCategoryNerve.{u}).op ⟶ D, ∃ c, IsInfinityColimit p c)
    (hF : IsLeftExact F) (h : ReflectsIsoOnMonomorphisms F) {x y : C _⦋0⦌} {s : Edge x y}
    (hV : ∃ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V s)
    (hs : IsEffectiveEpimorphism (s.map F)) : IsEffectiveEpimorphism s := by
  let : D.Quasicategory := hF.2.1
  refine isEffectiveEpimorphism_of_forall_isIso hC.hasUniversalColimitsOfShape
    hC.exists_isInfinityColimit hV fun m hm k hk ↦ h m hm ?_
  exact hs.isIso_of_isTruncatedMorphism hD
    (hF.isTruncatedMorphism_map hC.exists_isInfinityLimit (-1) m hm)
    ((mapHomotopyCategory F).map k) (((mapHomotopyCategory F).map_comp k (homMk m)).symm.trans
      (congrArg (mapHomotopyCategory F).map hk))

/-- **HTT Remark 6.5.2.18, second assertion**, with the hypotheses its proof uses. Let `F` be left
exact, let it preserve colimits of simplicial objects and satisfy condition (1) of HTT Proposition
6.5.2.16. Then `s` is an effective epimorphism if and only if `F(s)` is. -/
theorem ReflectsIsoOnMonomorphisms.isEffectiveEpimorphism_map_iff (hC : ConnectivityAmbient C)
    (hD : ∀ p : (simplexCategoryNerve.{u}).op ⟶ D, ∃ c, IsInfinityColimit p c)
    (hF : IsLeftExact F)
    (hF' : ∀ q : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ C,
      IsColimitDiagram q → IsColimitDiagram (q ≫ F))
    (h : ReflectsIsoOnMonomorphisms F) {x y : C _⦋0⦌} {s : Edge x y}
    (hV : ∃ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V s) :
    IsEffectiveEpimorphism (s.map F) ↔ IsEffectiveEpimorphism s := by
  let : D.Quasicategory := hF.2.1
  exact ⟨h.isEffectiveEpimorphism_of_map hC hD hF hV,
    fun hs ↦ hs.map (hF.isLeftExactAt _) (hF.isLeftExactAt _) hF'⟩

/-- **A characterization of condition (1) of HTT Proposition 6.5.2.16.** A left exact functor `F`
inverts no monomorphism except equivalences if and only if every morphism `s` for which `F(s)` is an
effective epimorphism is itself an effective epimorphism. -/
theorem reflectsIsoOnMonomorphisms_iff_forall_isEffectiveEpimorphism (hC : ConnectivityAmbient C)
    (hD : ∀ p : (simplexCategoryNerve.{u}).op ⟶ D, ∃ c, IsInfinityColimit p c)
    (hV : ∀ {x y : C _⦋0⦌} (s : Edge x y), ∃ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V s)
    (hF : IsLeftExact F) :
    ReflectsIsoOnMonomorphisms F ↔ ∀ {x y : C _⦋0⦌} (s : Edge x y),
      IsEffectiveEpimorphism (s.map F) → IsEffectiveEpimorphism s := by
  let : D.Quasicategory := hF.2.1
  refine ⟨fun h _ _ s hs ↦ h.isEffectiveEpimorphism_of_map hC hD hF (hV s) hs,
    fun h _ _ m hm hm' ↦ ?_⟩
  exact (h m (isEffectiveEpimorphism_of_isIso _ hm')).isIso_of_isTruncatedMorphism
    hC.exists_isInfinityColimit hm (𝟙 _) (Category.id_comp _)

/-- **HTT Remark 6.5.2.18 for a given factorization.** Let `u = u'' ∘ u'` in the homotopy category,
with `u'` an effective epimorphism and `u''` a monomorphism. Then `u` is an effective epimorphism,
`u''` is an equivalence, `F(u'')` is an equivalence and `F(u)` is an effective epimorphism, or none
of this holds. The proof is the one of the source. -/
theorem ReflectsIsoOnMonomorphisms.tfae_of_factorization
    (hC : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    (hC' : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ C, ∃ c, IsInfinityLimit p c)
    (hD : ∀ p : (simplexCategoryNerve.{u}).op ⟶ D, ∃ c, IsInfinityColimit p c)
    (hF : IsLeftExact F)
    (hF' : ∀ q : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ C,
      IsColimitDiagram q → IsColimitDiagram (q ≫ F))
    (h : ReflectsIsoOnMonomorphisms F) {x y z : C _⦋0⦌} {u : Edge x z} {u' : Edge x y}
    {u'' : Edge y z} (hu' : IsEffectiveEpimorphism u') (hu'' : IsMonomorphism u'')
    (w : homMk u' ≫ homMk u'' = homMk u) :
    [IsEffectiveEpimorphism u, IsIso (homMk u''), IsIso (homMk (u''.map F)),
      IsEffectiveEpimorphism (u.map F)].TFAE := by
  let : D.Quasicategory := hF.2.1
  tfae_have 1 ↔ 2 := hu'.comp_monomorphism_iff_isIso hC hu'' w
  tfae_have 3 ↔ 2 := h.isIso_map_iff_of_isMonomorphism hu''
  tfae_have 4 ↔ 3 := (hu'.map (hF.isLeftExactAt _) (hF.isLeftExactAt _)
    hF').comp_monomorphism_iff_isIso hD (hF.isTruncatedMorphism_map hC' (-1) u'' hu'')
      (((mapHomotopyCategory F).map_comp (homMk u') (homMk u'')).symm.trans
        (congrArg (mapHomotopyCategory F).map w))
  tfae_finish

/-! ### Connective morphisms -/

/-- Every morphism `s` has a diagonal `δ`, and `F(δ)` is a diagonal of `F(s)`. Here this is
expressed through HTT Proposition 6.5.1.18 for `s` and for `F(s)`. -/
private theorem exists_diagonal_map (hC : ConnectivityAmbient C) (hD : ConnectivityAmbient D)
    (hF : IsLeftExact F) {x y : C _⦋0⦌} (s : Edge x y) :
    ∃ (d e : C _⦋0⦌) (δ : Edge d e), ∀ n : ℕ,
      (IsNConnective (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) s ↔
        IsEffectiveEpimorphism s ∧ IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) δ) ∧
      (IsNConnective (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (s.map F) ↔
        IsEffectiveEpimorphism (s.map F) ∧
          IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) (δ.map F)) := by
  let := hD.quasicategory
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let Ψ := pointSliceMap F y
  have : (twoPoints : SSet.{u}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram_overcategory y twoPoints
    (SSet.const (overcategoryVertex s))
  obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq
  have hκ' := hκ.comp Ψ
  rw [show Ψ.app (op ⦋0⦌) (overcategoryVertex s) = overcategoryVertex (s.map F) from
    pointSliceMap_overcategoryVertex F s] at hκ'
  have : (simplicialJoin twoPoints (Δ[0] : SSet.{u})).Finite := finite_rightCone twoPoints
  refine ⟨_, _, hκ.apexEdge.map π, fun n ↦ ⟨hC.isNConnective_succ_iff hκ hlim n,
    (hD.isNConnective_succ_iff hκ' (isLimitDiagram_comp_pointSliceMap F y hlim
      fun r hr ↦ hF.isLimitDiagram_postcomp this hr) n).trans
        (and_congr_right fun _ ↦ isNConnective_iff_of_edge_eq ?_ _)⟩⟩
  apply SSet.yonedaEquiv.symm.injective
  refine Eq.symm ((SSet.yonedaEquiv_symm_comp _ F).symm.trans (Eq.trans ?_
    (SSet.yonedaEquiv_symm_comp hκ'.apexEdge.edge (simplicialOvercategoryProjection _))))
  rw [hκ'.yonedaEquiv_symm_apexEdge_edge]
  refine (congrArg (· ≫ F) (SSet.yonedaEquiv_symm_comp hκ.apexEdge.edge π).symm).trans ?_
  rw [hκ.yonedaEquiv_symm_apexEdge_edge]
  simp only [Category.assoc]
  exact congrArg (fun f ↦ simplicialJoinInl (Δ[1] : SSet.{u}) _ ≫ κ ≫ f)
    (pointSliceMap_projection F y).symm

/-- **HTT Remark 6.5.2.18 in all degrees.** Let `F` be left exact, let it preserve colimits of
simplicial objects and satisfy condition (1) of HTT Proposition 6.5.2.16. Then `s` is
`n`-connective if and only if `F(s)` is, for every `n` with `-1 ≤ n ≤ ∞`. The case `n = 0` is
`ReflectsIsoOnMonomorphisms.isEffectiveEpimorphism_map_iff`. -/
theorem ReflectsIsoOnMonomorphisms.isNConnective_map_iff (hC : ConnectivityAmbient C)
    (hD : ConnectivityAmbient D)
    (hV : ∀ {x y : C _⦋0⦌} (s : Edge x y), ∃ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V s)
    (hF : IsLeftExact F)
    (hF' : ∀ q : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ C,
      IsColimitDiagram q → IsColimitDiagram (q ≫ F))
    (h : ReflectsIsoOnMonomorphisms F) (n : WithBot (WithTop ℕ)) {x y : C _⦋0⦌} (s : Edge x y) :
    IsNConnective n (s.map F) ↔ IsNConnective n s := by
  have h₀ {x y : C _⦋0⦌} (s : Edge x y) :
      IsEffectiveEpimorphism (s.map F) ↔ IsEffectiveEpimorphism s :=
    h.isEffectiveEpimorphism_map_iff hC hD.exists_isInfinityColimit hF hF' (hV s)
  have hfin (n : ℕ) : ∀ {x y : C _⦋0⦌} (s : Edge x y),
      IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) (s.map F) ↔
        IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) s := by
    induction n with
    | zero => exact fun s ↦ ⟨fun hs ↦ (isNConnective_zero_iff s).2
        ((h₀ s).1 ((isNConnective_zero_iff _).1 hs)),
        fun hs ↦ (isNConnective_zero_iff _).2 ((h₀ s).2 ((isNConnective_zero_iff s).1 hs))⟩
    | succ n ih =>
      intro x y s
      obtain ⟨_, _, δ, hδ⟩ := exists_diagonal_map hC hD hF s
      rw [(hδ n).1, (hδ n).2, h₀ s, ih δ]
  induction n using WithBot.recBotCoe with
  | bot => exact Iff.rfl
  | coe n =>
    induction n using WithTop.recTopCoe with
    | top => exact ⟨fun hs ↦ isNConnective_top_iff.2 fun n ↦
        (hfin n s).1 (isNConnective_top_iff.1 hs n),
        fun hs ↦ isNConnective_top_iff.2 fun n ↦ (hfin n s).2 (isNConnective_top_iff.1 hs n)⟩
    | coe n => exact hfin n s

end

/-! ### Geometric morphisms -/

section GeometricMorphism

variable {X Y : SSet.{u + 1}} [X.Quasicategory] (f : GeometricMorphism.{u, u + 1} Y X)

/-- **HTT Remark 6.5.2.18, second assertion.** Let `f : Y → X` be a geometric morphism of ∞-topoi
whose inverse image `f^*` satisfies the equivalent conditions of HTT Proposition 6.5.2.16. A
morphism `s` of `X` is an effective epimorphism if and only if `f^* s` is. -/
theorem GeometricMorphism.isEffectiveEpimorphism_inverseImage_iff
    (h : ReflectsIsoOnMonomorphisms f.inverseImage) {x y : X _⦋0⦌} (s : Edge x y) :
    IsEffectiveEpimorphism (s.map f.inverseImage) ↔ IsEffectiveEpimorphism s :=
  h.isEffectiveEpimorphism_map_iff f.targetTopos.connectivityAmbient
    f.sourceTopos.connectivityAmbient.exists_isInfinityColimit f.leftExact
    (fun q hq ↦ f.adjunction.isColimitDiagram_comp q hq) (f.targetTopos.exists_isCechNerveOf s)

/-- **HTT Remark 6.5.2.18.** Let `f : Y → X` be a geometric morphism of ∞-topoi whose inverse image
`f^*` satisfies the equivalent conditions of HTT Proposition 6.5.2.16. Let `t` be a triangle in `X`
with sides `u'`, `u''` and `u`, where `u'` is an effective epimorphism and `u''` is a monomorphism.
Then `u''` is an equivalence if and only if `f^* u''` is, and this holds if and only if `u` is an
effective epimorphism, and if and only if `f^* u` is one. -/
theorem GeometricMorphism.tfae_of_factorization (h : ReflectsIsoOnMonomorphisms f.inverseImage)
    {x y z : X _⦋0⦌} {u : Edge x z} {u' : Edge x y} {u'' : Edge y z} (t : Edge.CompStruct u' u'' u)
    (hu' : IsEffectiveEpimorphism u') (hu'' : IsMonomorphism u'') :
    [IsEffectiveEpimorphism u, IsIso (homMk u''), IsIso (homMk (u''.map f.inverseImage)),
      IsEffectiveEpimorphism (u.map f.inverseImage)].TFAE :=
  h.tfae_of_factorization f.targetTopos.connectivityAmbient.exists_isInfinityColimit
    f.targetTopos.connectivityAmbient.exists_isInfinityLimit
    f.sourceTopos.connectivityAmbient.exists_isInfinityColimit f.leftExact
    (fun q hq ↦ f.adjunction.isColimitDiagram_comp q hq) hu' hu''
    (HomotopyCategory.homMk_comp_homMk t)

/-- **HTT Remark 6.5.2.18 in all degrees.** Let `f : Y → X` be a geometric morphism of ∞-topoi whose
inverse image `f^*` satisfies the equivalent conditions of HTT Proposition 6.5.2.16. A morphism `s`
of `X` is `n`-connective if and only if `f^* s` is, for every `n` with `-1 ≤ n ≤ ∞`. -/
theorem GeometricMorphism.isNConnective_inverseImage_iff
    (h : ReflectsIsoOnMonomorphisms f.inverseImage) (n : WithBot (WithTop ℕ)) {x y : X _⦋0⦌}
    (s : Edge x y) : IsNConnective n (s.map f.inverseImage) ↔ IsNConnective n s :=
  h.isNConnective_map_iff f.targetTopos.connectivityAmbient f.sourceTopos.connectivityAmbient
    f.targetTopos.exists_isCechNerveOf f.leftExact
    (fun q hq ↦ f.adjunction.isColimitDiagram_comp q hq) n s

end GeometricMorphism

/-! ### Cotopological localizations -/

section Localization

variable {X : SSet.{u + 1}} [X.Quasicategory] {P : ObjectProperty X.HomotopyCategory}
  {L : X ⟶ (fullSubcategory X P : SSet.{u + 1})}

/-- A left exact localization of an ∞-topos has the exactness properties of an ∞-topos.
Accessibility is not used. -/
private theorem connectivityAmbient_fullSubcategory (hX : IsInfinityTopos.{u, u + 1} X)
    (hAdj : IsQuasicategoryLeftAdjoint L (fullSubcategory X P).ι) (hL : IsLeftExact L) :
    ConnectivityAmbient (fullSubcategory X P : SSet.{u + 1}) := by
  obtain ⟨A, hA, L₀, R₀, hAdj₀, hR₀, hL₀, -⟩ := hX
  let e : PresheafAmbient.presheaves.{u, u + 1} A ≅ printedPresheaves A :=
    uliftFunctorSelfIso.{u + 1} _
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj A.op
  let : A.op.Quasicategory := quasicategory_op
  let : K.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff A.op).2 inferInstance
  let E := (ihom K).obj spaces.{u}
  let : E.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (fullSubcategory X P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  let : (PresheafAmbient.presheaves.{u, u + 1} A).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj₀; exact M.sourceQuasicategory
  change PresheafAmbient.presheaves.{u, u + 1} A ≅ E at e
  refine connectivityAmbient_of_localization (K := K) (L := e.inv ≫ L₀ ≫ L)
    (R := ((fullSubcategory X P).ι ≫ R₀) ≫ e.hom)
    ((isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj₀ hAdj).of_endpointIso e.symm (Iso.refl _)
      (by simp) (by simp)) ?_ ((isLeftExact_of_isIso e.inv).comp (hL₀.comp hL))
  exact ((isFullyFaithful_fullSubcategory_ι P).comp hR₀).comp
    ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1

/-- **HTT Remark 6.5.2.18 for a cotopological localization** (HTT Definition 6.5.2.17) with left
adjoint `L`, in all degrees: a morphism `s` of `X` is `n`-connective if and only if `L(s)` is, for
every `n` with `-1 ≤ n ≤ ∞`. -/
theorem IsCotopologicalLocalization.isNConnective_map_iff (h : IsCotopologicalLocalization P)
    (hL : IsAccessibleLeftExactLocalization P L) (n : WithBot (WithTop ℕ)) {x y : X _⦋0⦌}
    (s : Edge x y) : IsNConnective n (s.map L) ↔ IsNConnective n s :=
  have hX := h.isInfinityTopos
  have h' : ReflectsIsoOnMonomorphisms L := (hL.isCotopologicalLocalization_iff hX).1 h
  h'.isNConnective_map_iff hX.connectivityAmbient
    (connectivityAmbient_fullSubcategory hX hL.adjunction hL.leftExact) hX.exists_isCechNerveOf
    hL.leftExact (fun q hq ↦ hL.adjunction.isColimitDiagram_comp q hq) n s

/-- **HTT Remark 6.5.2.18 for a cotopological localization** (HTT Definition 6.5.2.17) with left
adjoint `L`: a morphism `s` of `X` is an effective epimorphism if and only if `L(s)` is. -/
theorem IsCotopologicalLocalization.isEffectiveEpimorphism_map_iff
    (h : IsCotopologicalLocalization P) (hL : IsAccessibleLeftExactLocalization P L)
    {x y : X _⦋0⦌} (s : Edge x y) :
    IsEffectiveEpimorphism (s.map L) ↔ IsEffectiveEpimorphism s :=
  (isNConnective_zero_iff _).symm.trans
    ((h.isNConnective_map_iff hL 0 s).trans (isNConnective_zero_iff s))

end Localization

end HigherToposTheory
