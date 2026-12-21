module

public import HigherToposTheory.Chapter4.DiagramDecompositionColimitComparison
public import HigherToposTheory.Chapter4.DiagramDecompositionRightAnodyne
public import HigherToposTheory.Chapter4.DiagramDecompositionSubcomplexLifts
public import HigherToposTheory.Chapter4.SmallSubcomplexIndex
public import HigherToposTheory.Chapter5.KappaClosed

/-!
# The small-subcomplex assembly for colimits

In [HTT Corollary 4.2.3.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=271),
printed p. 253, a small diagram is compared to the diagram of its colimits
on the actual filtered poset of smaller subcomplexes. Proposition 4.2.3.8
applies to the diagram by the two simplex-lift conditions.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Cardinal Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

open DiagramDecomposition

/-- The monotone family of all small subcomplexes of the ambient simplicial set. -/
abbrev smallSubcomplexFamily (K : SSet.{u}) (τ : Cardinal.{v}) :
    SmallSubcomplex K τ →o K.Subcomplex :=
  ⟨Subtype.val, fun _ _ h ↦ h⟩

/-- The two simplex-lift hypotheses of HTT 4.2.3.8 hold for the actual
small-subcomplex diagram used in the proof of HTT 4.2.3.11. -/
theorem smallSubcomplexFamily_simplexLiftConditions (K : SSet.{u}) {τ : Cardinal.{v}}
    (hτ : τ.IsRegular) :
    (∀ (n : ℕ) (σ : K _⦋n⦌), σ ∈ K.nonDegenerate n →
      IsWeaklyContractible (nerve (SimplexLiftCategory (subcomplexDiagram (smallSubcomplexFamily K τ)) σ))) ∧
    (∀ (n : ℕ) (σ : K _⦋n⦌), σ ∈ K.degenerate n →
      simplicialGeometricWeakEquivalences
        (nerveMap (degenerateLift (subcomplexDiagram (smallSubcomplexFamily K τ)) σ).ι)) := by
  let : IsDirectedOrder (SmallSubcomplex K τ) := ⟨fun a b ↦ by
    let s : Set (SmallSubcomplex K τ) := {a, b}
    let : Finite s := ((Set.finite_singleton b).insert a).to_subtype
    obtain ⟨c, hc⟩ := SmallSubcomplex.exists_upperBound hτ s
      (hasCardinalLT_of_finite _ _ hτ.aleph0_le)
    exact ⟨c, hc a (Set.mem_insert _ _), hc b (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩⟩
  apply (simplexLiftConditions_subcomplexDiagram_iff (smallSubcomplexFamily K τ)).2
  intro n σ
  exact isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram
    (smallSubcomplexFamily K τ) (SmallSubcomplex.iSup_eq_top K hτ) σ

/-- At an infinite bound, a poset is small exactly when its actual nerve is small. -/
theorem hasCardinalLT_nerve_iff_of_partialOrder {I : Type u} [PartialOrder I] {κ : Cardinal.{v}}
    (hκ : Cardinal.aleph0 ≤ κ) : HasCardinalLT (nerve I).N κ ↔ HasCardinalLT I κ := by
  refine ⟨fun h ↦ h.of_injective (fun i ↦ SSet.N.mk (nerveEquiv.symm i) (by
    rw [SSet.nonDegenerate_zero]
    trivial)) ?_, hasCardinalLT_nerve_of_partialOrder hκ⟩
  intro i j hij
  have heq := congrArg (fun x : (nerve I).N ↦
    (⟨x.dim, x.simplex⟩ : Σ n : ℕ, (nerve I) _⦋n⦌)) hij
  exact nerveEquiv.symm.injective (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)

/-- The colimit diagrams at the allowed filtered posets, with the size of
the indexing poset measured before taking its nerve. -/
@[expose]
def HasSmallFilteredPosetColimits (C : SSet.{u}) (τ κ : Cardinal.{v}) : Prop :=
  ∀ (I : Type u) [PartialOrder I], HasCardinalLT I κ → IsKappaFiltered (nerve I) τ →
    ∀ p : nerve I ⟶ C, ∃ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p c

set_option backward.isDefEq.respectTransparency false in
/-- Extend a diagram to the actual decomposition of its small subcomplexes,
with the stage cones colimiting and the original diagram fixed. -/
theorem exists_smallSubcomplexDecompositionExtension {K C : SSet.{u}} {τ : Cardinal.{v}}
    (hsmall : IsKappaClosed C τ) (p : K ⟶ C) :
    let F := subcomplexDiagram (smallSubcomplexFamily K τ)
    ∃ r : decompositionSSet F ⟶ C, prefixInclusion F ≫ r = p ∧
      ∀ A, IsColimitDiagram (coneMap F A ≫ r) := by
  dsimp only
  let := hsmall.quasicategory
  let F := subcomplexDiagram (smallSubcomplexFamily K τ)
  have hstage (A : SmallSubcomplex K τ) :
      ∃ q : simplicialRightCone (F.obj A).left ⟶ C,
        simplicialRightConeDiagram.app (F.obj A).left ≫ q = (F.obj A).hom ≫ p ∧ IsColimitDiagram q :=
    hsmall.exists_colimitDiagram A.property ((F.obj A).hom ≫ p)
  choose q hq hcolim using hstage
  obtain ⟨r, hprefix, hq'⟩ := exists_decomposition_extension F p q hq hcolim
  refine ⟨r, hprefix, fun A ↦ ?_⟩
  rw [hq' A]
  exact hcolim A

set_option backward.isDefEq.respectTransparency false in
/-- The cocompleteness equivalence of HTT 4.2.3.11, given the right-anodyne
conclusion of 4.2.3.8 for the small-subcomplex diagrams. -/
theorem isKappaClosed_iff_smallFilteredPosetColimits_of_rightAnodyne
    {C : SSet.{u}} {τ κ : Cardinal.{v}}
    (hτ : τ.IsRegular) (hκ : κ.IsRegular) (hpow : ∀ a < τ, ∀ b < κ, b ^ a < κ)
    (hRight : ∀ K : SSet.{u},
      IsRightAnodyne (nerveInclusion (subcomplexDiagram (smallSubcomplexFamily K τ)))) :
    IsKappaClosed C κ ↔ IsKappaClosed C τ ∧ HasSmallFilteredPosetColimits C τ κ := by
  constructor
  · intro h
    have hle : τ ≤ κ := by
      by_contra! hlt
      have htwo : (2 : Cardinal.{v}) < κ := (Cardinal.ofNat_lt_aleph0).trans_le hκ.aleph0_le
      exact (Cardinal.cantor κ).not_ge (hpow κ hlt 2 htwo).le
    exact ⟨⟨h.quasicategory, hτ, fun hK p ↦ h.exists_colimit (hK.of_le hle) p⟩,
      fun _ _ hI _ p ↦ h.exists_colimit (hasCardinalLT_nerve_of_partialOrder hκ.aleph0_le hI) p⟩
  · rintro ⟨hsmall, hposet⟩
    let := hsmall.quasicategory
    refine ⟨hsmall.quasicategory, hκ, fun {K} hK p ↦ ?_⟩
    let F := subcomplexDiagram (smallSubcomplexFamily K τ)
    obtain ⟨r, hprefix, hstageColimit⟩ := exists_smallSubcomplexDecompositionExtension hsmall p
    let d := nerveInclusion F ≫ r
    obtain ⟨c, hc⟩ := hposet (SmallSubcomplex K τ)
      (SmallSubcomplex.hasCardinalLT hτ hκ hK hpow) (SmallSubcomplex.isKappaFiltered_nerve hτ) d
    let x := (simplicialUndercategoryProjection d).app (op ⦋0⦌) c
    have hc' := (isInfinityColimit_iff_isHInitial d c).1 hc
    obtain ⟨b, _, hb⟩ := (exists_colimit_at_iff F p r hprefix hstageColimit (hRight K) x).2
      ⟨c, rfl, hc'⟩
    exact ⟨b, (isInfinityColimit_iff_isHInitial p b).2 hb⟩

/-- HTT Corollary 4.2.3.11. At the printed regular-cardinal bounds,
`κ`-small colimits are equivalent to `τ`-small colimits together with colimits
indexed by the nerves of `κ`-small `τ`-filtered posets. -/
theorem isKappaClosed_iff_smallFilteredPosetColimits
    {C : SSet.{u}} {τ κ : Cardinal.{v}}
    (hτ : τ.IsRegular) (hκ : κ.IsRegular) (hpow : ∀ a < τ, ∀ b < κ, b ^ a < κ) :
    IsKappaClosed C κ ↔ IsKappaClosed C τ ∧ HasSmallFilteredPosetColimits C τ κ := by
  apply isKappaClosed_iff_smallFilteredPosetColimits_of_rightAnodyne hτ hκ hpow
  intro K
  obtain ⟨hnondegenerate, hdegenerate⟩ := smallSubcomplexFamily_simplexLiftConditions K hτ
  exact isRightAnodyne_nerveInclusion (subcomplexDiagram (smallSubcomplexFamily K τ))
    hnondegenerate hdegenerate

end

end HigherToposTheory
