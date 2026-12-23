module

public import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter6.CechShiftedSquares
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter7.HypercompleteSheaves
import all HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-!
# Cotopological localizations

HTT Proposition 6.5.2.16 and Definition 6.5.2.17,
[page 689 of the PDF](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=689)
(April 9, 2017, printed pp. 671-672). Let `F : X ⟶ Y` be a left exact functor on an ∞-topos `X`, in
the source the inverse image `f^*` of a geometric morphism. The following are equivalent.

1. Every monomorphism of `X` that `F` inverts is an equivalence (`ReflectsIsoOnMonomorphisms`).
2. Every morphism of `X` that `F` inverts is `∞`-connective.

The source prints the conclusion of (2) as "then `f` is ∞-connective". The proof shows that it means
the morphism `u` of `X`, and so do we.

* `IsInfinityTopos.reflectsIsoOnMonomorphisms_iff` is the proposition. The source also assumes that
  `Y` is an ∞-topos and that `F` preserves small colimits. Neither is needed.
* `IsAccessibleLeftExactLocalization` and `IsCotopologicalLocalization` are the definition, for a
  full subcategory of `X`. `IsAccessibleLeftExactLocalization.isCotopologicalLocalization_iff` and
  `IsAccessibleLeftExactLocalization.isCotopologicalLocalization_iff_isNConnective` give the two
  equivalent forms for an arbitrary left adjoint of the inclusion.

## Proof

(2) implies (1) because an effective epimorphism which is a monomorphism is an equivalence. For the
converse let `F` invert `s : x → y`. Let `m : V → y` be the monomorphism through which `s` factors
and whose source is the colimit of the Čech nerve of `s` (HTT Proposition 6.2.3.4). Since `F(s)` is
an equivalence, the monomorphism `F(m)` has a section, so it is an equivalence. By (1) `m` is an
equivalence, hence `s` is an effective epimorphism (`isEffectiveEpimorphism_of_forall_isIso`). The
source instead factors `s` as an effective epimorphism followed by a monomorphism, and uses HTT
Corollary 6.2.3.12 for `F(m)`. The higher degrees follow by induction as in the source: the diagonal
of `s` is again inverted by `F`, and `s` is `(n + 1)`-connective if it is an effective epimorphism
with `n`-connective diagonal (HTT Proposition 6.5.1.18). Where the source says that this allows us
to identify `δ` with the diagonal of `f^*u`, it means `f^*δ`.

## Universes

`X` lies in `SSet.{u + 1}` and is a localization of presheaves of `u`-small spaces, as in
`IsInfinityTopos.connectivityAmbient`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Čech nerves -/

/-- Left exact functors preserve Čech nerves. -/
theorem IsCechNerveOf.comp_of_isLeftExact {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {V : AugmentedSimplicialObjectIn C} {a b : C _⦋0⦌} {f : Edge a b} (hV : IsCechNerveOf V f)
    {F : C ⟶ D} (hF : IsLeftExact F) : IsCechNerveOf (V ≫ F) (f.map F) := by
  refine ⟨isCechNerve_comp_of_isLeftExactAt hV.1 (hF.isLeftExactAt _) (hF.isLeftExactAt _), ?_⟩
  change F.app (op ⦋1⦌) (V.app (op ⦋1⦌) augmentationEdge) = F.app (op ⦋1⦌) f.edge
  rw [hV.2]

/-- If every morphism of `A` has a Čech nerve, then so does every morphism of a left exact
localization of `A`. -/
theorem IsQuasicategoryLeftAdjoint.exists_isCechNerveOf_of_leftExact {A X : SSet.{u}}
    [A.Quasicategory] [X.Quasicategory] {L : A ⟶ X} {R : X ⟶ A}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L)
    (hA : ∀ {a b : A _⦋0⦌} (f : Edge a b), ∃ V : AugmentedSimplicialObjectIn A, IsCechNerveOf V f)
    {a b : X _⦋0⦌} (f : Edge a b) : ∃ V : AugmentedSimplicialObjectIn X, IsCechNerveOf V f := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj
  obtain ⟨ff⟩ := hR.ordinary
  let := ff.full
  let := ff.faithful
  let adj := ordinaryAdjunction η hη
  let i (x : X _⦋0⦌) : HomotopyCategory.mk (L.app _ (R.app _ x)) ≅ HomotopyCategory.mk x :=
    @asIso _ _ _ _ (adj.counit.app (HomotopyCategory.mk x))
      (show IsIso (adj.counit.app (HomotopyCategory.mk x)) from inferInstance)
  have hi : homMk ((f.map R).map L) ≫ (i b).hom = (i a).hom ≫ homMk f :=
    adj.counit.naturality (homMk f)
  obtain ⟨V, hV⟩ := hA (f.map R)
  obtain ⟨V', hV', -⟩ := (hV.comp_of_isLeftExact hL).exists_of_areHomotopic
    (areHomotopic_of_commSq (i a) (i b) hi)
  exact ⟨V', hV'⟩

private theorem exists_isCechNerveOf_functorSpaces {K : SSet.{u + 1}}
    {F G : ((ihom K).obj spaces.{u}) _⦋0⦌} (f : Edge F G) :
    ∃ V : AugmentedSimplicialObjectIn ((ihom K).obj spaces.{u}), IsCechNerveOf V f := by
  let : ((ihom K).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine exists_isCechNerveOf_of_hasZeroTruncationLimits
    (GroupoidResolution.hasZeroTruncationLimits_of_smallLimits fun J hJ D ↦ ?_) f
  let : FunctorToTypes.Small.{u} J := fun d ↦ by
    have := hJ d
    exact @small_lift (J.obj d) this
  exact exists_limitDiagram_functorSimplicialSet D fun a ↦ by
    obtain ⟨c, hc, _, hLim⟩ := exists_limitDiagram_spaces (D ≫ evalAtVertex a spaces.{u})
    exact ⟨c, hc, hLim⟩

/-- Every morphism of an ∞-topos has a Čech nerve. -/
theorem IsInfinityTopos.exists_isCechNerveOf {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {a b : X _⦋0⦌} (f : Edge a b) :
    ∃ V : AugmentedSimplicialObjectIn X, IsCechNerveOf V f := by
  obtain ⟨C, hC, L, R, hAdj, hR, hL, -⟩ := hX
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  let : X.Quasicategory := by obtain ⟨M, -, -⟩ := hAdj; exact M.targetQuasicategory
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have he : IsLeftExact e.inv := by
    let : (printedPresheaves C).op.Quasicategory := quasicategory_op
    let : (PresheafAmbient.presheaves.{u, u + 1} C).op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2
      (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map e.inv))
  refine hAdj.exists_isCechNerveOf_of_leftExact hR hL (fun {a b} g ↦ ?_) f
  obtain ⟨V, hV⟩ := exists_isCechNerveOf_functorSpaces (g.map e.hom)
  have hV' := hV.comp_of_isLeftExact he
  refine ⟨V ≫ e.inv, hV'.1, hV'.2.trans ?_⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋1⦌)) g.edge

/-! ### Extremal epimorphisms -/

/-- **Extremal epimorphisms are effective.** Let `C` have universal colimits of simplicial objects,
and let `f : a → b` be a morphism with a Čech nerve. If every monomorphism through which `f` factors
is an equivalence, then `f` is an effective epimorphism. The converse is
`IsEffectiveEpimorphism.isIso_of_isTruncatedMorphism`. The proof follows the one of
`isEffectiveEpimorphism_of_injective_pullback` by Dharmavati213 in
https://github.com/higher-category-formalization/higher-topos-theory/pull/1064, which proves HTT
Proposition 6.2.3.10. -/
theorem isEffectiveEpimorphism_of_forall_isIso {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    {a b : C _⦋0⦌} {f : Edge a b} (hf : ∃ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V f)
    (h : ∀ {M : C _⦋0⦌} (m : Edge M b), IsMonomorphism m →
      ∀ s : HomotopyCategory.mk a ⟶ HomotopyCategory.mk M, s ≫ homMk m = homMk f →
        IsIso (homMk m)) :
    IsEffectiveEpimorphism f := by
  obtain ⟨W, hW⟩ := hf
  let N := augmentedSimplicialObjectConeEquiv C W
  obtain ⟨v, hv⟩ := hColim (simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫ N)
  have hψ := (isInfinityColimit_iff_isColimitDiagram _ v).1 hv
  obtain ⟨Φ, hin, hout⟩ := CechTruncation.exists_of_isColimitDiagram hψ N
    (simplicialUndercategoryVertexEquiv _ v).property.symm
  have hΦ : IsColimitDiagram (simplicialJoinInl _ Δ[0] ≫ Φ) := hin ▸ hψ
  obtain ⟨htr, hiff⟩ := CechTruncation.isTruncation_of_isCechNerveOf hU hColim hW hΦ hout
  obtain ⟨hb, hbase⟩ :=
    CechTruncation.base_degreeVertex_zero_eq_overcategoryVertex_of_isCechNerveOf hW hout
  subst hb
  obtain ⟨e⟩ := (hiff htr).1 ⟨Edge.id _⟩
  rw [CechTruncation.apex_eq_overcategoryVertex] at htr
  rw [hbase, CechTruncation.apex_eq_overcategoryVertex] at e
  have hiso := h (CechTruncation.apexEdgeToTarget Φ)
    ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) _).2 htr)
    (sourceHom (homMk e)) (sourceHom_comp_homMk _)
  refine ⟨W, hW, ?_⟩
  have := isColimitDiagram_outer_of_isEquivalenceEdge_apexEdge hΦ
    (isIso_homMk_of_edge_eq (CechTruncation.apexEdgeToTarget Φ) _ rfl hiso)
  rwa [hout] at this

/-! ### Diagonals -/

/-- The constant map from a final object `v` to a cotensor `v ^ S` is an equivalence. -/
theorem IsConstantConeMorphism.isIso_apexEdge {C S : SSet.{u}} [C.Quasicategory] {v : C _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism v q κ) (hlim : IsLimitDiagram q) (hv : IsFinal C v) :
    IsIso (homMk h.apexEdge) := by
  have hv' := (isTruncatedObject_neg_two_iff_isFinal v).2 hv
  have hq := hlim.isTruncatedObject (k := -2) fun s ↦ by
    rw [h.inr_comp_target]
    change IsTruncatedObject (-2) (C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v)
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id, C.map_id]
    exact hv'
  obtain ⟨h₁⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 hv').isTerminal_homotopyCategory
  obtain ⟨h₂⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 hq).isTerminal_homotopyCategory
  exact isIso_of_isTerminal h₁ h₂ _

/-! ### HTT Proposition 6.5.2.16 -/

/-- **Condition (1) of HTT Proposition 6.5.2.16.** Every monomorphism that `F` inverts is an
equivalence. -/
@[expose] def ReflectsIsoOnMonomorphisms {X Y : SSet.{u}} [X.Quasicategory] (F : X ⟶ Y) : Prop :=
  ∀ {x y : X _⦋0⦌} (s : Edge x y), IsMonomorphism s → IsIso (homMk (s.map F)) → IsIso (homMk s)

section

variable {C D : SSet.{u}} [C.Quasicategory] {F : C ⟶ D}

/-- The implication (2) ⇒ (1) of HTT Proposition 6.5.2.16. It uses only colimits of simplicial
objects in `C`, and no property of `F`. -/
theorem reflectsIsoOnMonomorphisms_of_isNConnective
    (hC : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    (h : ∀ {x y : C _⦋0⦌} (s : Edge x y), IsIso (homMk (s.map F)) → IsNConnective ⊤ s) :
    ReflectsIsoOnMonomorphisms F := fun s hs hF ↦
  (h s hF).1.isIso_of_isTruncatedMorphism hC hs (𝟙 _) (Category.id_comp _)

/-- The induction start: a morphism that `F` inverts is an effective epimorphism. -/
theorem ReflectsIsoOnMonomorphisms.isEffectiveEpimorphism (hC : ConnectivityAmbient C)
    (hF : IsLeftExact F) (h : ReflectsIsoOnMonomorphisms F) {x y : C _⦋0⦌} (s : Edge x y)
    (hV : ∃ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V s)
    (hs : IsIso (homMk (s.map F))) : IsEffectiveEpimorphism s := by
  let : D.Quasicategory := hF.2.1
  refine isEffectiveEpimorphism_of_forall_isIso hC.hasUniversalColimitsOfShape
    hC.exists_isInfinityColimit hV fun {M} m hm k hk ↦ h m hm ?_
  have hlim : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ C, ∃ c, IsInfinityLimit p c := by
    intro K _ p
    obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram K p
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
      (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  have hmF := hF.isTruncatedMorphism_map hlim (-1) m hm
  obtain ⟨k', hk'⟩ : ∃ k' : HomotopyCategory.mk (F.app (op ⦋0⦌) x) ⟶
      HomotopyCategory.mk (F.app (op ⦋0⦌) M), k' ≫ homMk (m.map F) = homMk (s.map F) :=
    ⟨(mapHomotopyCategory F).map k, ((mapHomotopyCategory F).map_comp k (homMk m)).symm.trans
      (congrArg (mapHomotopyCategory F).map hk)⟩
  have hsec : (inv (homMk (s.map F)) ≫ k') ≫ homMk (m.map F) = 𝟙 _ := by
    rw [Category.assoc, hk', IsIso.inv_hom_id]
  exact ⟨_, hmF.homMk_cancel (by rw [Category.assoc, hsec, Category.comp_id, Category.id_comp]),
    hsec⟩

/-- **The induction.** A morphism that `F` inverts is `n`-connective for every natural number
`n`. -/
theorem ReflectsIsoOnMonomorphisms.isNConnective (hC : ConnectivityAmbient C)
    (hV : ∀ {x y : C _⦋0⦌} (s : Edge x y), ∃ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V s)
    (hF : IsLeftExact F) (h : ReflectsIsoOnMonomorphisms F) (n : ℕ) :
    ∀ {x y : C _⦋0⦌} (s : Edge x y), IsIso (homMk (s.map F)) →
      IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) s := by
  let : D.Quasicategory := hF.2.1
  induction n with
  | zero =>
    exact fun s hs ↦ (isNConnective_zero_iff s).2 (h.isEffectiveEpimorphism hC hF s (hV s) hs)
  | succ n ih =>
    intro x y s hs
    let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
    let Ψ := pointSliceMap F y
    have : (twoPoints : SSet.{u}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
    let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory
        (SSet.const (F.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram_overcategory y twoPoints
      (SSet.const (overcategoryVertex s))
    obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq
    refine (hC.isNConnective_succ_iff hκ hlim n).2 ⟨h.isEffectiveEpimorphism hC hF s (hV s) hs,
      ih _ ?_⟩
    -- `F` takes the diagonal of `s` to the diagonal of the equivalence `F(s)`.
    have hfin : IsFinal _ (Ψ.app (op ⦋0⦌) (overcategoryVertex s)) := by
      rw [show Ψ.app (op ⦋0⦌) (overcategoryVertex s) = overcategoryVertex (s.map F) from
        pointSliceMap_overcategoryVertex F s, ← isTruncatedObject_neg_two_iff_isFinal,
        ← isTruncatedMorphism_iff_isTruncatedObject_overcategory,
        isTruncatedMorphism_neg_two_iff_isIso]
      exact hs
    have : (simplicialJoin twoPoints (Δ[0] : SSet.{u})).Finite := finite_rightCone twoPoints
    have hiso := (hκ.comp Ψ).isIso_apexEdge (isLimitDiagram_comp_pointSliceMap F y hlim
      fun r hr ↦ hF.isLimitDiagram_postcomp this hr) hfin
    let π' := simplicialOvercategoryProjection
      (SSet.const (F.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ D)
    have hiso' : IsIso (homMk ((hκ.comp Ψ).apexEdge.map π')) :=
      (mapHomotopyCategory π').map_isIso (homMk (hκ.comp Ψ).apexEdge)
    refine isIso_homMk_of_edge_eq _ _ (Eq.symm ?_) hiso'
    apply SSet.yonedaEquiv.symm.injective
    refine (SSet.yonedaEquiv_symm_comp _ F).symm.trans (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp
      (hκ.comp Ψ).apexEdge.edge π'))
    rw [(hκ.comp Ψ).yonedaEquiv_symm_apexEdge_edge]
    refine (congrArg (· ≫ F) (SSet.yonedaEquiv_symm_comp hκ.apexEdge.edge π).symm).trans ?_
    rw [hκ.yonedaEquiv_symm_apexEdge_edge]
    simp only [Category.assoc]
    exact congrArg (fun f ↦ simplicialJoinInl (Δ[1] : SSet.{u}) _ ≫ κ ≫ f)
      (pointSliceMap_projection F y).symm

/-- HTT Proposition 6.5.2.16 in a quasicategory with the exactness properties of an ∞-topos in which
every morphism has a Čech nerve. -/
theorem ConnectivityAmbient.reflectsIsoOnMonomorphisms_iff (hC : ConnectivityAmbient C)
    (hV : ∀ {x y : C _⦋0⦌} (s : Edge x y), ∃ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V s)
    (hF : IsLeftExact F) :
    ReflectsIsoOnMonomorphisms F ↔
      ∀ {x y : C _⦋0⦌} (s : Edge x y), IsIso (homMk (s.map F)) → IsNConnective ⊤ s :=
  ⟨fun h _ _ s hs ↦ isNConnective_top_iff.2 fun n ↦ h.isNConnective hC hV hF n s hs,
    reflectsIsoOnMonomorphisms_of_isNConnective hC.exists_isInfinityColimit⟩

end

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- **HTT Proposition 6.5.2.16.** Let `X` be an ∞-topos and `F : X ⟶ Y` a left exact functor. Every
monomorphism that `F` inverts is an equivalence if and only if every morphism that `F` inverts is
`∞`-connective. The source assumes in addition that `Y` is an ∞-topos and that `F` preserves small
colimits. In its condition (2) it prints `f` for the morphism `s` of `X`. The instance on `X` is
implied by `hX`; it is needed to state (1). -/
theorem IsInfinityTopos.reflectsIsoOnMonomorphisms_iff (hX : IsInfinityTopos.{u, u + 1} X)
    {Y : SSet.{u + 1}} {F : X ⟶ Y} (hF : IsLeftExact F) :
    ReflectsIsoOnMonomorphisms F ↔
      ∀ {x y : X _⦋0⦌} (s : Edge x y), IsIso (homMk (s.map F)) → IsNConnective ⊤ s :=
  hX.connectivityAmbient.reflectsIsoOnMonomorphisms_iff hX.exists_isCechNerveOf hF

/-! ### HTT Definition 6.5.2.17 -/

omit [X.Quasicategory] in
/-- The functor `L` exhibits the full subcategory of `X` on the objects with the property `P` as an
accessible left exact localization of `X`: it is left adjoint to the inclusion, left exact, and the
localization, seen as an endofunctor of `X`, is accessible. This is the convention for accessibility
of `IsInfinityTopos`, see HTT Proposition 5.5.1.2(3). -/
structure IsAccessibleLeftExactLocalization (P : ObjectProperty X.HomotopyCategory)
    (L : X ⟶ (fullSubcategory X P : SSet.{u + 1})) : Prop where
  /-- `L` is left adjoint to the inclusion. -/
  adjunction : IsQuasicategoryLeftAdjoint L (fullSubcategory X P).ι
  /-- `L` is left exact. -/
  leftExact : IsLeftExact L
  /-- The localization is accessible. -/
  accessible : ∃ κ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ (fullSubcategory X P).ι) κ

/-- **HTT Definition 6.5.2.17.** The full subcategory of the ∞-topos `X` on the objects with the
property `P` is a cotopological localization of `X` if it is an accessible left exact localization
and the left adjoint `L` of the inclusion satisfies the equivalent conditions of HTT Proposition
6.5.2.16. Here we use condition (1). The choice of `L` does not matter, and (2) can be used instead:
see `IsAccessibleLeftExactLocalization.isCotopologicalLocalization_iff` and
`IsAccessibleLeftExactLocalization.isCotopologicalLocalization_iff_isNConnective`. -/
structure IsCotopologicalLocalization (P : ObjectProperty X.HomotopyCategory) : Prop where
  /-- `X` is an ∞-topos. -/
  isInfinityTopos : IsInfinityTopos.{u, u + 1} X
  /-- Some left adjoint of the inclusion satisfies condition (1) of HTT Proposition 6.5.2.16. -/
  exists_localization : ∃ L : X ⟶ (fullSubcategory X P : SSet.{u + 1}),
    IsAccessibleLeftExactLocalization P L ∧ ReflectsIsoOnMonomorphisms L

variable {P : ObjectProperty X.HomotopyCategory} {L : X ⟶ (fullSubcategory X P : SSet.{u + 1})}

/-- Two left adjoints of the same functor invert the same morphisms. -/
theorem IsQuasicategoryLeftAdjoint.isIso_homMk_map_iff {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {F F' : C ⟶ D} {G : D ⟶ C} (h : IsQuasicategoryLeftAdjoint F G)
    (h' : IsQuasicategoryLeftAdjoint F' G) {a b : C _⦋0⦌} (s : Edge a b) :
    IsIso (homMk (s.map F)) ↔ IsIso (homMk (s.map F')) :=
  (LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint h s).trans
    (LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint h' s).symm

/-- **HTT Definition 6.5.2.17 for a given left adjoint**, with condition (1) of HTT Proposition
6.5.2.16. -/
theorem IsAccessibleLeftExactLocalization.isCotopologicalLocalization_iff
    (hL : IsAccessibleLeftExactLocalization P L) (hX : IsInfinityTopos.{u, u + 1} X) :
    IsCotopologicalLocalization P ↔ ReflectsIsoOnMonomorphisms L := by
  let : (fullSubcategory X P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  refine ⟨fun ⟨_, L', hL', h⟩ ↦ fun s hs hs' ↦ h s hs ?_, fun h ↦ ⟨hX, L, hL, h⟩⟩
  exact (hL.adjunction.isIso_homMk_map_iff hL'.adjunction s).1 hs'

/-- **HTT Definition 6.5.2.17 for a given left adjoint**, with condition (2) of HTT Proposition
6.5.2.16: the localization is cotopological if and only if `L` inverts only `∞`-connective
morphisms. -/
theorem IsAccessibleLeftExactLocalization.isCotopologicalLocalization_iff_isNConnective
    (hL : IsAccessibleLeftExactLocalization P L) (hX : IsInfinityTopos.{u, u + 1} X) :
    IsCotopologicalLocalization P ↔
      ∀ {x y : X _⦋0⦌} (s : Edge x y), IsIso (homMk (s.map L)) → IsNConnective ⊤ s :=
  (hL.isCotopologicalLocalization_iff hX).trans (hX.reflectsIsoOnMonomorphisms_iff hL.leftExact)

end

end HigherToposTheory
