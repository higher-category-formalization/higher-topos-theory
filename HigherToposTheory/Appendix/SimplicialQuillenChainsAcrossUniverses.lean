module

public import HigherToposTheory.Appendix.ProjectiveYonedaAmbientQuillenChain

/-!
# Simplicial Quillen chains on the original carriers across object universes

[HTT Remark A.3.7.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=930) (printed p. 912)
says that two combinatorial simplicial model categories have equivalent underlying
∞-categories if and only if they are joined by a chain of simplicial Quillen equivalences.

The relation `SimplicialModelCat.IsJoinedTo` places all vertices of a chain in one object
universe. Here a simplicial Quillen equivalence is allowed to have its source and target in
different object universes, and a chain may start and end at such steps. The remark is then
proved for the original carriers `M : Type v` and `N : Type w` with no relation between `v`,
`w` and the size `u` of the simplicial enrichment.

In the converse direction the chain is a span. Its middle term is one combinatorial
simplicial model category with objects in `Type (u + 1)`, the localized weighted projective
presheaf model, and both left adjoints point from it to the original carriers.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory SSet
open HigherToposTheory.SplitUniverseQuillen
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open HigherToposTheory.EnrichedPresheafWeightedRealization
open HigherToposTheory.PresheafModels
open HigherToposTheory.CombinatorialModelPresentability
open scoped SimplicialSelfEnrichment

noncomputable section

universe u v w t a b

namespace HigherToposTheory

set_option hygiene false in
local notation "V" => SSet.{u}
set_option hygiene false in
local notation "U" => ForgetEnrichment V

namespace SimplicialModelCat

/-- There is a simplicial Quillen equivalence with left adjoint `X ⟶ Y`, where the objects of
`X` and `Y` may lie in different universes. The data are those of `IsQuillenEquivalentTo`. -/
@[expose] def IsQuillenEquivalentToAcross (X : SimplicialModelCat.{u, v})
    (Y : SimplicialModelCat.{u, w}) : Prop :=
  ∃ (F : EnrichedFunctor SSet.{u} X.carrier Y.carrier)
    (G : EnrichedFunctor SSet.{u} Y.carrier X.carrier) (adj : F.forget ⊣ G.forget)
    (q : IsQuillenAdjunction adj),
    Nonempty (ObjectPresentation.Adjunction F G) ∧ q.leftDerived.IsEquivalence

/-- Within one object universe the two notions of a simplicial Quillen equivalence agree. -/
theorem isQuillenEquivalentToAcross_iff {X Y : SimplicialModelCat.{u, v}} :
    X.IsQuillenEquivalentToAcross Y ↔ X.IsQuillenEquivalentTo Y :=
  Iff.rfl

/-- A simplicial Quillen equivalence across object universes gives a step of a bundled chain
between the object presentations in a common universe. -/
theorem IsQuillenEquivalentToAcross.liftObjects {X : SimplicialModelCat.{u, v}}
    {Y : SimplicialModelCat.{u, w}} (h : X.IsQuillenEquivalentToAcross Y) :
    (liftObjects.{u, v, max v w a} X).IsQuillenEquivalentTo
      (liftObjects.{u, w, max v w a} Y) := by
  obtain ⟨F, G, adj, q, ⟨A⟩, hq⟩ := h
  exact isQuillenEquivalentTo_liftObjects.{u, v, w, a} q A hq

set_option backward.isDefEq.respectTransparency false in
/-- A simplicial model category is simplicially Quillen equivalent to its object presentation
in any larger object universe, by the enriched inclusion and projection. Both functors are the
identity on simplicial Homs. -/
theorem isQuillenEquivalentToAcross_liftObjects (X : SimplicialModelCat.{u, v}) :
    X.IsQuillenEquivalentToAcross (liftObjects.{u, v, a} X) := by
  let F := up.{u, v, a} X.carrier
  let G := down.{u, v, a} X.carrier
  let : ModelCategory (U (Objects.{a} X.carrier)) := ObjectPresentation.model X.carrier
  have hF {x y : U X.carrier} (f : x ⟶ y) : F.forget.map f = f := by
    change ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f ≫ 𝟙 _) = f
    rw [Category.comp_id, ForgetEnrichment.homOf_homTo]
  have hG {x y : U (Objects.{a} X.carrier)} (f : x ⟶ y) : G.forget.map f = f := by
    change ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f ≫ 𝟙 _) = f
    rw [Category.comp_id, ForgetEnrichment.homOf_homTo]
  let adj : F.forget ⊣ G.forget := CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦ Equiv.refl _
      homEquiv_naturality_left_symm := by
        intros
        simp only [Equiv.refl_symm, hF]
        rfl
      homEquiv_naturality_right := by
        intros
        simp only [hG]
        rfl }
  have q : IsQuillenAdjunction adj := by
    constructor
    · intro _ _ i hi
      rw [hF]
      exact hi
    · intro _ _ i hi
      rw [hF]
      exact hi
  let A₀ := EnrichedAdjunction.ofHomIso (F := up.{u, v, v} X.carrier)
    (G := down.{u, v, v} X.carrier) (fun _ _ ↦ Iso.refl _)
    (by
      intros
      change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ = _ ≫ 𝟙 _
      simp
      rfl)
    (by
      intros
      change (𝟙 _ ▷ _) ≫ _ = (_ ◁ 𝟙 _) ≫ _ ≫ 𝟙 _
      simp
      rfl)
  let A : ObjectPresentation.Adjunction F G :=
    { counit := ⟨fun d ↦ A₀.counit.app ⟨d.down⟩,
        fun x y ↦ A₀.counit.naturality ⟨x.down⟩ ⟨y.down⟩⟩
      isIso_mate := fun c d ↦ A₀.isIso_mate c ⟨d.down⟩ }
  have hq : q.leftDerived.IsEquivalence := by
    apply q.left_isEquivalence_iff_criterion.2
    intro _ _ _ _ f
    simp only [adj, CategoryTheory.Adjunction.mkOfHomEquiv_homEquiv, Equiv.refl_symm]
    exact ⟨fun h ↦ ⟨h.1⟩, fun h ↦ ⟨h.1⟩⟩
  exact ⟨F, G, adj, q, ⟨A⟩, hq⟩

/-- `X` and `Y` are joined by a chain of simplicial Quillen equivalences whose interior vertices
have their objects in `Type t`. The objects of `X` and of `Y` lie in arbitrary universes, and
the left adjoint of each step may point in either direction. -/
@[expose] def IsJoinedToAcross (X : SimplicialModelCat.{u, v}) (Y : SimplicialModelCat.{u, w}) :
    Prop :=
  ∃ X' Y' : SimplicialModelCat.{u, t},
    (X.IsQuillenEquivalentToAcross X' ∨ X'.IsQuillenEquivalentToAcross X) ∧
      X'.IsJoinedTo Y' ∧
        (Y'.IsQuillenEquivalentToAcross Y ∨ Y.IsQuillenEquivalentToAcross Y')

/-- A span of simplicial Quillen equivalences out of one simplicial model category is a chain
across universes. -/
theorem IsJoinedToAcross.of_span {X : SimplicialModelCat.{u, v}} {Y : SimplicialModelCat.{u, w}}
    (P : SimplicialModelCat.{u, t}) (hX : P.IsQuillenEquivalentToAcross X)
    (hY : P.IsQuillenEquivalentToAcross Y) : IsJoinedToAcross.{u, v, w, t} X Y :=
  ⟨P, P, .inr hX, .refl P, .inl hY⟩

/-- The object presentations preserve bundled chains. -/
theorem IsJoinedTo.liftObjects {X Y : SimplicialModelCat.{u, v}} (h : X.IsJoinedTo Y) :
    (liftObjects.{u, v, max v a} X).IsJoinedTo (liftObjects.{u, v, max v a} Y) := by
  induction h with
  | rel X Y h =>
    exact (IsQuillenEquivalentToAcross.liftObjects.{u, v, v, a} h).isJoinedTo
  | refl X => exact .refl _
  | symm X Y _ ih => exact .symm _ _ ih
  | trans X Y Z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- A chain across universes gives a bundled chain between the object presentations of its
endpoints in one common universe. -/
theorem IsJoinedToAcross.liftObjects {X : SimplicialModelCat.{u, v}}
    {Y : SimplicialModelCat.{u, w}} (h : IsJoinedToAcross.{u, v, w, t} X Y) :
    (SimplicialModelCat.liftObjects.{u, v, max v w t} X).IsJoinedTo
      (SimplicialModelCat.liftObjects.{u, w, max v w t} Y) := by
  obtain ⟨X', Y', hX, hXY, hY⟩ := h
  have first : (SimplicialModelCat.liftObjects.{u, v, max v w t} X).IsJoinedTo
      (SimplicialModelCat.liftObjects.{u, t, max v w t} X') := by
    rcases hX with hX | hX
    · exact (IsQuillenEquivalentToAcross.liftObjects.{u, v, t, w} hX).isJoinedTo
    · exact .symm _ _ (IsQuillenEquivalentToAcross.liftObjects.{u, t, v, w} hX).isJoinedTo
  have middle : (SimplicialModelCat.liftObjects.{u, t, max v w t} X').IsJoinedTo
      (SimplicialModelCat.liftObjects.{u, t, max v w t} Y') :=
    IsJoinedTo.liftObjects.{u, t, max v w} hXY
  have last : (SimplicialModelCat.liftObjects.{u, t, max v w t} Y').IsJoinedTo
      (SimplicialModelCat.liftObjects.{u, w, max v w t} Y) := by
    rcases hY with hY | hY
    · exact (IsQuillenEquivalentToAcross.liftObjects.{u, t, w, v} hY).isJoinedTo
    · exact .symm _ _ (IsQuillenEquivalentToAcross.liftObjects.{u, w, t, v} hY).isJoinedTo
  exact .trans _ _ _ first (.trans _ _ _ middle last)

/-- **HTT Remark A.3.7.7, the "if" direction across object universes.** If two simplicial model
categories are joined by a chain of simplicial Quillen equivalences, then their underlying
∞-categories are equivalent after their simplices are placed in one universe. The model
categories are not assumed to be combinatorial. -/
theorem IsJoinedToAcross.exists_categoricalEquivalence {X : SimplicialModelCat.{u, v}}
    {Y : SimplicialModelCat.{u, w}} (h : IsJoinedToAcross.{u, v, w, t} X Y) :
    ∃ f : (SSet.uliftFunctor.{max u v w t, max u v}).obj X.bifibrantNerve ⟶
        (SSet.uliftFunctor.{max u v w t, max u w}).obj Y.bifibrantNerve,
      categoricalEquivalences f :=
  exists_categoricalEquivalence_of_liftObjects_isJoinedTo.{u, v, w, t} h.liftObjects

/-- A bundled chain between the object presentations of two simplicial model categories gives
a chain across universes between the original carriers. -/
theorem IsJoinedToAcross.of_liftObjects {X : SimplicialModelCat.{u, v}}
    {Y : SimplicialModelCat.{u, w}}
    (h : (SimplicialModelCat.liftObjects.{u, v, max v w t} X).IsJoinedTo
      (SimplicialModelCat.liftObjects.{u, w, max v w t} Y)) :
    IsJoinedToAcross.{u, v, w, max v w t} X Y :=
  ⟨_, _, .inl X.isQuillenEquivalentToAcross_liftObjects, h,
    .inr Y.isQuillenEquivalentToAcross_liftObjects⟩

/-- The original carriers are joined by a chain across universes exactly when their object
presentations in a common universe are joined by a bundled chain. -/
theorem isJoinedToAcross_iff_liftObjects_isJoinedTo {X : SimplicialModelCat.{u, v}}
    {Y : SimplicialModelCat.{u, w}} :
    IsJoinedToAcross.{u, v, w, max v w t} X Y ↔
      (SimplicialModelCat.liftObjects.{u, v, max v w t} X).IsJoinedTo
        (SimplicialModelCat.liftObjects.{u, w, max v w t} Y) :=
  ⟨fun h ↦ h.liftObjects, fun h ↦ IsJoinedToAcross.of_liftObjects.{u, v, w, t} h⟩

/-- Within one object universe, a bundled chain is a chain across universes with interior
vertices in the same universe. -/
theorem IsJoinedTo.isJoinedToAcross {X Y : SimplicialModelCat.{u, v}} (h : X.IsJoinedTo Y) :
    IsJoinedToAcross.{u, v, v, v} X Y :=
  ⟨SimplicialModelCat.liftObjects.{u, v, v} X, SimplicialModelCat.liftObjects.{u, v, v} Y,
    .inl X.isQuillenEquivalentTo_sameUniverseLift, IsJoinedTo.liftObjects.{u, v, v} h,
    .inr Y.isQuillenEquivalentTo_sameUniverseLift⟩

/-- Within one object universe the two notions of a chain agree. -/
theorem isJoinedToAcross_iff_isJoinedTo {X Y : SimplicialModelCat.{u, v}} :
    IsJoinedToAcross.{u, v, v, v} X Y ↔ X.IsJoinedTo Y := by
  refine ⟨?_, IsJoinedTo.isJoinedToAcross⟩
  rintro ⟨X', Y', hX, hXY, hY⟩
  have first : X.IsJoinedTo X' := by
    rcases hX with hX | hX
    · exact IsQuillenEquivalentTo.isJoinedTo hX
    · exact .symm _ _ (IsQuillenEquivalentTo.isJoinedTo hX)
  have last : Y'.IsJoinedTo Y := by
    rcases hY with hY | hY
    · exact IsQuillenEquivalentTo.isJoinedTo hY
    · exact .symm _ _ (IsQuillenEquivalentTo.isJoinedTo hY)
  exact .trans _ _ _ first (.trans _ _ _ hXY last)

end SimplicialModelCat

namespace ProjectiveYoneda

set_option hygiene false in
local notation "Index" => realizationSingularCategory
set_option hygiene false in
local notation "Pr" => EnrichedPresheaf V

attribute [local instance] kanQuillenModelCategory

section Span

variable (K : V)

local instance spanProjectiveModel : ModelCategory (Pr (Index K)) :=
  (strictPresheafModel (Index K)).model
local instance spanForgetProjectiveModel : ModelCategory (U (Pr (Index K))) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment (Pr (Index K))

variable {M : Type v} {N : Type w}
  [Category.{a} M] [EnrichedOrdinaryCategory V M] [ModelCategory (U M)]
  [Category.{b} N] [EnrichedOrdinaryCategory V N] [ModelCategory (U N)]
  [HasColimitsOfShape (Discrete (Index K)) M]
  [HasColimitsOfShape (Discrete (Index K × Index K)) M] [HasCoequalizers M]
  [HasColimitsOfShape (Discrete (Index K)) N]
  [HasColimitsOfShape (Discrete (Index K × Index K)) N] [HasCoequalizers N]

set_option backward.isDefEq.respectTransparency false in
/-- The localized weighted span on the original carriers. The middle term is the localized
projective presheaf model, with objects in `Type (u + 1)`, and the two left adjoints are the
original weighted realizations. No object presentation of `M` or `N` is taken. -/
theorem exists_quillenSpan_of_localizedWeightedRealizations
    (TM : EnrichedTensors V M) (SM : EnrichedCotensors V M) (gM : EnrichedFunctor V (Index K) M)
    (TN : EnrichedTensors V N) (SN : EnrichedCotensors V N) (gN : EnrichedFunctor V (Index K) N)
    (hM : IsSimplicialModelCategory.{u} (U M)) (hN : IsSimplicialModelCategory.{u} (U N))
    (loc : LeftBousfieldLocalization (U (Pr (Index K))))
    (hComb : letI := loc.model; IsCombinatorialModelCategory.{u} (U (Pr (Index K))))
    (hLoc : letI := loc.model; IsSimplicialModelCategory.{u} (U (Pr (Index K))))
    (hQuillen : letI := loc.model
      ∃ (qM : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TM SM gM))
        (qN : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TN SN gN)),
        qM.leftDerived.IsEquivalence ∧ qN.leftDerived.IsEquivalence) :
    ∃ P : SimplicialModelCat.{u, u + 1},
      IsCombinatorialModelCategory.{u} (U P.carrier) ∧
        P.IsQuillenEquivalentToAcross (show SimplicialModelCat.{u, v} from ⟨M, hM⟩) ∧
          P.IsQuillenEquivalentToAcross (show SimplicialModelCat.{u, w} from ⟨N, hN⟩) := by
  let source : SimplicialModelCat.{u, u + 1} :=
    { carrier := Pr (Index K), model := loc.model, isSimplicial := hLoc }
  obtain ⟨qM, qN, eM, eN⟩ := hQuillen
  exact ⟨source, hComb,
    ⟨realizationEnriched TM gM SM, coefficientEnriched gM, _, qM,
      ⟨realizationObjectAdjunction TM gM SM⟩, eM⟩,
    ⟨realizationEnriched TN gN SN, coefficientEnriched gN, _, qN,
      ⟨realizationObjectAdjunction TN gN SN⟩, eN⟩⟩

end Span

section OriginalCarriers

variable {M : Type v} {N : Type w}
  [Category.{a} M] [EnrichedOrdinaryCategory V M] [ModelCategory M]
  [Category.{b} N] [EnrichedOrdinaryCategory V N] [ModelCategory N]

local instance acrossFirstModel : ModelCategory (U M) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment M
local instance acrossSecondModel : ModelCategory (U N) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment N

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark A.3.7.7, the "only if" direction on the original carriers.** If the underlying
∞-categories of two combinatorial simplicial model categories are equivalent, then one
combinatorial simplicial model category `P` with objects in `Type (u + 1)` is the source of
simplicial Quillen equivalences to both. The objects of `M` and `N` lie in arbitrary
universes. -/
theorem exists_quillenSpan_of_categoricalEquivalence_of_combinatorial
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N)
    (h : ∃ e : (SSet.uliftFunctor.{max (u + 1) v w, max u v}).obj
          (SimplicialModelCat.ofEnrichedOrdinaryModel M hM).bifibrantNerve ⟶
        (SSet.uliftFunctor.{max (u + 1) v w, max u w}).obj
          (SimplicialModelCat.ofEnrichedOrdinaryModel N hN).bifibrantNerve,
      categoricalEquivalences e) :
    ∃ P : SimplicialModelCat.{u, u + 1},
      IsCombinatorialModelCategory.{u} (U P.carrier) ∧
        P.IsQuillenEquivalentToAcross (SimplicialModelCat.ofEnrichedOrdinaryModel M hM) ∧
          P.IsQuillenEquivalentToAcross (SimplicialModelCat.ofEnrichedOrdinaryModel N hN) := by
  obtain ⟨e, he⟩ := h
  let : IsLocallyPresentable.{u} M := hCombM.isLocallyPresentable
  let : IsLocallyPresentable.{u} N := hCombN.isLocallyPresentable
  obtain ⟨K, _, TM, SM, TN, SN, gM, gN, _, _, _, _, loc, _, _, _, hComb, hLoc, _,
      qM, qN, hqM, hqN, _⟩ :=
    exists_ambientCommonWeightedLocalization_of_equivalence (M := M) (N := N)
      hM hN hCombM hCombN he
  exact exists_quillenSpan_of_localizedWeightedRealizations K TM SM gM TN SN gN
    (SimplicialModelCat.ofEnrichedOrdinaryModel M hM).isSimplicial
    (SimplicialModelCat.ofEnrichedOrdinaryModel N hN).isSimplicial loc hComb hLoc
    ⟨qM, qN, hqM, hqN⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark A.3.7.7 as a span on the original carriers.** The underlying ∞-categories of
two combinatorial simplicial model categories are equivalent if and only if one simplicial
model category with objects in `Type (u + 1)` is the source of simplicial Quillen equivalences
to both. The object universes of `M` and `N` are independent. -/
theorem exists_categoricalEquivalence_iff_exists_quillenSpan_of_combinatorial
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N) :
    let A := SimplicialModelCat.ofEnrichedOrdinaryModel M hM
    let B := SimplicialModelCat.ofEnrichedOrdinaryModel N hN
    (∃ e : (SSet.uliftFunctor.{max (u + 1) v w, max u v}).obj A.bifibrantNerve ⟶
        (SSet.uliftFunctor.{max (u + 1) v w, max u w}).obj B.bifibrantNerve,
      categoricalEquivalences e) ↔
        ∃ P : SimplicialModelCat.{u, u + 1},
          P.IsQuillenEquivalentToAcross A ∧ P.IsQuillenEquivalentToAcross B := by
  dsimp only
  constructor
  · intro h
    obtain ⟨P, -, hA, hB⟩ :=
      exists_quillenSpan_of_categoricalEquivalence_of_combinatorial hM hN hCombM hCombN h
    exact ⟨P, hA, hB⟩
  · rintro ⟨P, hA, hB⟩
    exact (SimplicialModelCat.IsJoinedToAcross.of_span P hA hB).exists_categoricalEquivalence

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark A.3.7.7 on the original carriers.** The underlying ∞-categories of two
combinatorial simplicial model categories are equivalent if and only if the two model
categories are joined by a chain of simplicial Quillen equivalences. The endpoints of the
chain are the original carriers, whose object universes are independent of each other and
of the size `u` of the simplicial enrichment. The interior vertices have objects in
`Type (u + 1)`. -/
theorem exists_categoricalEquivalence_iff_isJoinedToAcross_of_combinatorial
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N) :
    let A := SimplicialModelCat.ofEnrichedOrdinaryModel M hM
    let B := SimplicialModelCat.ofEnrichedOrdinaryModel N hN
    (∃ e : (SSet.uliftFunctor.{max (u + 1) v w, max u v}).obj A.bifibrantNerve ⟶
        (SSet.uliftFunctor.{max (u + 1) v w, max u w}).obj B.bifibrantNerve,
      categoricalEquivalences e) ↔
        SimplicialModelCat.IsJoinedToAcross.{u, v, w, u + 1} A B := by
  dsimp only
  constructor
  · intro h
    obtain ⟨P, -, hA, hB⟩ :=
      exists_quillenSpan_of_categoricalEquivalence_of_combinatorial hM hN hCombM hCombN h
    exact .of_span P hA hB
  · exact fun h ↦ h.exists_categoricalEquivalence

end OriginalCarriers

end ProjectiveYoneda

end HigherToposTheory
