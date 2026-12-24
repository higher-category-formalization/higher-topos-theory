module

public import HigherToposTheory.Chapter1.WeakExponentialMappingPullback
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-!
# Weak exponentials in model categories

[HTT Definitions A.3.6.1 and A.3.6.5 and Proposition A.3.6.10, pp. 897–900]
(https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=915).

An exponential in a category is tested on every binary product cone with the fixed
argument; the homotopy category of a model category has all binary products, so this
is the universal property of the printed definition. A diagram `Z × Y ← P → X`
exhibits `Z` as a weak exponential of `X` by `Y` when its first leg presents a
homotopy product and the induced evaluation is an exponential in the homotopy
category. For standard diagrams this agrees with the localized evaluation criterion,
which gives Proposition A.3.6.10 for the general definition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomotopicalAlgebra
open MorphismProperty Opposite SSet LeanFormalizations.Quasicategories

namespace HigherToposTheory

universe s v u w w'

noncomputable section

/-! ### Exponentials in an ordinary category -/

section Exponential

variable {H : Type w} [Category.{w'} H]

/-- The exponential comparison `Hom(W, Z) → Hom(W × Y, Z × Y) → Hom(W × Y, X)`
computed on a product cone `d` of `W` and `Y`, using the product cone `c` of `Z` and
`Y` and an evaluation map `ev : Z × Y → X`. -/
def exponentialComparison {Z Y X W : H} {c : BinaryFan Z Y} (hc : IsLimit c)
    (ev : c.pt ⟶ X) (d : BinaryFan W Y) (f : W ⟶ Z) : d.pt ⟶ X :=
  hc.lift (BinaryFan.mk (d.fst ≫ f) d.snd) ≫ ev

/-- `ev` exhibits the vertex `Z` as an exponential of `X` by `Y`: for every object `W`
and every product `W × Y` the exponential comparison is bijective. -/
def IsExponentialEvaluation {Z Y X : H} {c : BinaryFan Z Y} (hc : IsLimit c)
    (ev : c.pt ⟶ X) : Prop :=
  ∀ ⦃W : H⦄ (d : BinaryFan W Y), IsLimit d →
    Function.Bijective (exponentialComparison hc ev d)

/-- The comparison on a product cone of `W` agrees, up to bijections, with the
comparison on a product cone of an isomorphic object. -/
theorem exponentialComparison_bijective_iff_of_iso {Z Y X W W' : H} {c : BinaryFan Z Y}
    (hc : IsLimit c) (ev : c.pt ⟶ X) {d : BinaryFan W Y} (hd : IsLimit d)
    {d' : BinaryFan W' Y} (hd' : IsLimit d') (i : W ≅ W') :
    Function.Bijective (exponentialComparison hc ev d) ↔
      Function.Bijective (exponentialComparison hc ev d') := by
  let k : d.pt ⟶ d'.pt := hd'.lift (BinaryFan.mk (d.fst ≫ i.hom) d.snd)
  let k' : d'.pt ⟶ d.pt := hd.lift (BinaryFan.mk (d'.fst ≫ i.inv) d'.snd)
  have hk₁ : k ≫ d'.fst = d.fst ≫ i.hom := BinaryFan.IsLimit.lift_fst hd' _ _
  have hk₂ : k ≫ d'.snd = d.snd := BinaryFan.IsLimit.lift_snd hd' _ _
  have hk₁' : k' ≫ d.fst = d'.fst ≫ i.inv := BinaryFan.IsLimit.lift_fst hd _ _
  have hk₂' : k' ≫ d.snd = d'.snd := BinaryFan.IsLimit.lift_snd hd _ _
  let e : d.pt ≅ d'.pt :=
    { hom := k
      inv := k'
      hom_inv_id := BinaryFan.IsLimit.hom_ext hd
        (by simp [hk₁', reassoc_of% hk₁]) (by simp [hk₂', hk₂])
      inv_hom_id := BinaryFan.IsLimit.hom_ext hd'
        (by simp [hk₁, reassoc_of% hk₁']) (by simp [hk₂, hk₂']) }
  have eq : exponentialComparison hc ev d =
      (Iso.homCongr e.symm (Iso.refl X)) ∘ exponentialComparison hc ev d' ∘
        (Iso.homCongr i (Iso.refl Z)) := by
    funext f
    simp only [Function.comp_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
      Category.comp_id, exponentialComparison, e]
    rw [← Category.assoc]
    congr 1
    apply BinaryFan.IsLimit.hom_ext hc
    · simp [reassoc_of% hk₁]
    · simp [hk₂]
  rw [eq, Function.Bijective.of_comp_iff' (Equiv.bijective _),
    Function.Bijective.of_comp_iff _ (Equiv.bijective _)]

/-- It suffices to test the exponential property on one product cone for one
representative of each isomorphism class. -/
theorem isExponentialEvaluation_of_cover {Z Y X : H} {c : BinaryFan Z Y} (hc : IsLimit c)
    (ev : c.pt ⟶ X)
    (h : ∀ W : H, ∃ (W' : H) (_ : W ≅ W') (d : BinaryFan W' Y) (_ : IsLimit d),
      Function.Bijective (exponentialComparison hc ev d)) :
    IsExponentialEvaluation hc ev := by
  intro W d hd
  obtain ⟨W', i, d', hd', hb⟩ := h W
  exact (exponentialComparison_bijective_iff_of_iso hc ev hd hd' i).2 hb

end Exponential

variable {C : Type u} [Category.{v} C] [ModelCategory C]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

private theorem iso_Q_map' {A B : C} (f : A ⟶ B) [WeakEquivalence f] :
    IsIso ((Q[C]).map f) :=
  (weakEquivalence_iff_localization_isIso f).1 inferInstance

/-- Every object of the homotopy category is the class of a fibrant object. -/
theorem exists_fibrant_iso_localization (D : (weakEquivalences C).Localization) :
    ∃ (X : C) (_ : IsFibrant X), Nonempty ((Q[C]).obj X ≅ D) := by
  let A := (Q[C]).objPreimage D
  have h := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C)
    (terminal.from A)
  have hX : IsFibrant h.Z := by
    rw [isFibrant_iff_of_isTerminal h.p terminalIsTerminal]
    infer_instance
  have := iso_Q_map' h.i
  exact ⟨h.Z, hX, ⟨(asIso ((Q[C]).map h.i)).symm ≪≫ (Q[C]).objObjPreimageIso D⟩⟩

/-- The homotopy category of a model category has binary products. In particular the
exponential condition of Definition A.3.6.1 is tested on the actual products
`[W] × [Y]`. -/
theorem hasBinaryProducts_localization :
    HasBinaryProducts (weakEquivalences C).Localization := by
  suffices ∀ A B : (weakEquivalences C).Localization, HasLimit (pair A B) from
    hasBinaryProducts_of_hasLimit_pair _
  intro A B
  obtain ⟨X, _, ⟨eX⟩⟩ := exists_fibrant_iso_localization A
  obtain ⟨Y, _, ⟨eY⟩⟩ := exists_fibrant_iso_localization B
  obtain ⟨h⟩ := fibrantProduct_isHomotopyProduct X Y
  have : HasLimit (pair ((Q[C]).obj X) ((Q[C]).obj Y)) :=
    ⟨⟨⟨_, (IsLimit.equivOfNatIsoOfIso (Iso.refl _) _ _ (BinaryFan.ext (Iso.refl _)
      (by simp) (by simp))).toFun h⟩⟩⟩
  exact hasLimit_of_iso
    (mapPairIso (F := pair ((Q[C]).obj X) ((Q[C]).obj Y)) (G := pair A B) eX eY)

/-- **HTT Definition A.3.6.1.** The diagram `Z × Y ←p– P –e→ X` exhibits `Z` as a weak
exponential of `X` by `Y`: (1) the classes of the two components of `p` make `[P]` a
product of `[Z]` and `[Y]` in the homotopy category, and (2) the class of `e` exhibits
`[Z]` as an exponential of `[X]` by `[Y]` on this product. -/
def ExhibitsWeakExponential {P X Y Z : C} (p : P ⟶ Z ⨯ Y) (e : P ⟶ X) : Prop :=
  ∃ h : IsLimit (BinaryFan.mk ((Q[C]).map (p ≫ prod.fst)) ((Q[C]).map (p ≫ prod.snd))),
    IsExponentialEvaluation h ((Q[C]).map e)

/-- **HTT Definition A.3.6.1**, second part. A map `Z × Y ⟶ X` exhibits `Z` as an
exponential of `X` by `Y` when the diagram with identity first leg satisfies (1) and
(2). -/
def ExhibitsExponential {X Y Z : C} (e : Z ⨯ Y ⟶ X) : Prop :=
  ExhibitsWeakExponential (𝟙 (Z ⨯ Y)) e

/-- Condition (1) of A.3.6.1 is the homotopy-product condition on the two legs. -/
theorem ExhibitsWeakExponential.presentsHomotopyProduct {P X Y Z : C} {p : P ⟶ Z ⨯ Y}
    {e : P ⟶ X} (h : ExhibitsWeakExponential p e) :
    PresentsHomotopyProduct (p ≫ prod.fst) (p ≫ prod.snd) :=
  ⟨h.choose⟩

/-- **HTT Definition A.3.6.5**, second part: multiplication in `C` preserves
homotopy colimits when condition (∗) (`MultiplicationPreservesHomotopyColimits`)
holds for every fibrant object. -/
def MultiplicationPreservesHomotopyColimitsForAll (C : Type u) [Category.{v} C]
    [ModelCategory C] [EnrichedOrdinaryCategory SSet.{s} C] [IsLocallyPresentable.{s} C] :
    Prop :=
  ∀ Y : C, IsFibrant Y → MultiplicationPreservesHomotopyColimits.{s} Y

namespace StandardWeakExponentialSpan

variable {X Y Z : C} (E : StandardWeakExponentialSpan X Y Z)

/-- For a standard diagram condition (1) of A.3.6.1 holds automatically. -/
theorem presentsHomotopyProduct_projection :
    PresentsHomotopyProduct (E.projection ≫ prod.fst) (E.projection ≫ prod.snd) := by
  let := E.fibrantY
  let := E.fibrantZ
  have : WeakEquivalence E.projection :=
    ((mem_trivialFibrations_iff _).1 E.trivialProjection).2
  have := iso_Q_map' E.projection
  obtain ⟨h⟩ := fibrantProduct_isHomotopyProduct Z Y
  refine ⟨BinaryFan.isLimitMk
    (fun c ↦ BinaryFan.IsLimit.lift h c.fst c.snd ≫ inv ((Q[C]).map E.projection))
    (fun c ↦ ?_) (fun c ↦ ?_) (fun c m h₁ h₂ ↦ ?_)⟩
  · simp only [Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]
    exact BinaryFan.IsLimit.lift_fst h _ _
  · simp only [Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]
    exact BinaryFan.IsLimit.lift_snd h _ _
  · rw [IsIso.eq_comp_inv]
    apply BinaryFan.IsLimit.hom_ext h
    · simp only [BinaryFan.mk_fst, Functor.map_comp, Category.assoc] at h₁ ⊢
      rw [h₁]
      exact (BinaryFan.IsLimit.lift_fst h _ _).symm
    · simp only [BinaryFan.mk_snd, Functor.map_comp, Category.assoc] at h₂ ⊢
      rw [h₂]
      exact (BinaryFan.IsLimit.lift_snd h _ _).symm

/-- For a standard diagram, Definition A.3.6.1 is the localized evaluation criterion
tested on homotopy-product presentations in the model category. -/
theorem exhibitsWeakExponential_iff_isWeakExponential :
    ExhibitsWeakExponential E.projection E.evaluation ↔ E.IsWeakExponential := by
  obtain ⟨hc⟩ := E.presentsHomotopyProduct_projection
  have key : ∀ ⦃W V : C⦄ (a : V ⟶ W) (b : V ⟶ Y),
      E.localizedEvaluation a b =
        exponentialComparison hc ((Q[C]).map E.evaluation)
          (BinaryFan.mk ((Q[C]).map a) ((Q[C]).map b)) := by
    intro W V a b
    funext f
    apply E.localizedEvaluation_of_lift
    · rw [← Functor.map_comp]
      exact BinaryFan.IsLimit.lift_fst hc _ _
    · rw [← Functor.map_comp]
      exact BinaryFan.IsLimit.lift_snd hc _ _
  constructor
  · rintro ⟨h, hev⟩ W V a b ⟨hab⟩
    have hh : h = hc := Subsingleton.elim _ _
    subst hh
    rw [key]
    exact hev _ hab
  · intro h
    refine ⟨hc, isExponentialEvaluation_of_cover hc _ fun D ↦ ?_⟩
    obtain ⟨W, _, ⟨i⟩⟩ := exists_fibrant_iso_localization D
    let := E.fibrantY
    obtain ⟨hW⟩ := fibrantProduct_isHomotopyProduct W Y
    refine ⟨_, i.symm, _, hW, ?_⟩
    rw [← key]
    exact h _ _ ⟨hW⟩

/-- **HTT Proposition A.3.6.10.** In a combinatorial simplicial model category, let
`Z × Y ← P → X` be a standard diagram and assume that multiplication by `Y` preserves
homotopy colimits. Then the diagram exhibits `Z` as a weak exponential of `X` by `Y`
(Definition A.3.6.1) if and only if, for all cofibrant `W` and `W'` and every map
`W' → W × Y` exhibiting `W'` as a homotopy product of `W` and `Y`, the induced map
`Map(W, Z) ×_{Map(W', Z × Y)} Map(W', P) → Map(W', X)` is a homotopy equivalence of
Kan complexes. -/
theorem exhibitsWeakExponential_iff_mappingPullback
    [EnrichedOrdinaryCategory SSet.{s} C]
    [IsLocallyPresentable.{s} C] (I G : MorphismProperty C) [IsSmall.{s} I] [IsSmall.{s} G]
    (hI : I.rlp = trivialFibrations C) (hG : G.rlp = fibrations C)
    (T : SimplicialTensorCotensor (C := C)) (hT : T.IsModelCompatible)
    (hY : MultiplicationPreservesHomotopyColimits Y) :
    ExhibitsWeakExponential E.projection E.evaluation ↔
      ∀ ⦃W V : C⦄ [IsCofibrant W] [IsCofibrant V] (q : V ⟶ W ⨯ Y),
        PresentsHomotopyProduct (q ≫ prod.fst) (q ≫ prod.snd) →
        HasSimplicialHomotopyInverse (E.mappingPullbackComparison T q) :=
  E.exhibitsWeakExponential_iff_isWeakExponential.trans
    (E.isWeakExponential_iff_mappingPullback I G hI hG T hT hY)

end StandardWeakExponentialSpan

end

end HigherToposTheory
