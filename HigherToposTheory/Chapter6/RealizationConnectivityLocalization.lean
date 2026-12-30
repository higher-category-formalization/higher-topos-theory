module

public import HigherToposTheory.Chapter6.ConnectivityLocalization
public import HigherToposTheory.Chapter6.ConnectivityUniverseLift
public import HigherToposTheory.Chapter6.PresheafPointwiseConnectivity
public import HigherToposTheory.Chapter6.RealizationLocalization
public import HigherToposTheory.Chapter6.RealizationConnectivitySpaces
public import HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.PresheafConnectivity
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

/-!
# The localization step for realization connectivity

[HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697),
printed pp. 679–680. The presheaves still take values in `u`-small spaces
when the target and the localization live in a larger ambient universe.
-/

@[expose] public section

open CategoryTheory MonoidalClosed Opposite SSet
open scoped CategoryTheory.Prod Simplicial
open LeanFormalizations.Quasicategories (fullyFaithfulSSetULift isKappaSmall_ulift_iff
  isKappaSmall_aleph0_iff)

universe u v

namespace HigherToposTheory

noncomputable section

open IndAmbient (lift liftCone shrinkLiftIso)

set_option backward.isDefEq.respectTransparency false in
/-- Enlarge the ambient universe without changing the finite shapes
admitted by a finitely cocomplete simplicial set. -/
theorem AdmitsFiniteColimits.ulift {C : SSet.{u}} (h : AdmitsFiniteColimits C) :
    AdmitsFiniteColimits (lift.{u,v}.obj C) := by
  intro K hK p
  let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  let J : SSet.{u} := FunctorToTypes.shrink.{u} K
  let i := shrinkLiftIso.{u,v} K
  have hJ : J.Finite := (isKappaSmall_aleph0_iff.{u,u} J).1
    ((isKappaSmall_ulift_iff J _).1 ((isKappaSmall_aleph0_iff _).2 (finite_of_iso i.symm)))
  let d := fullyFaithfulSSetULift.{u,v}.preimage (i.hom ≫ p)
  obtain ⟨q, hq, hc⟩ := h J d
  refine ⟨simplicialJoinBifunctor.map (i.inv ×ₘ 𝟙 Δ[0]) ≫ liftCone q, ?_,
    (isColimitDiagram_iff_of_iso i.symm _).1 ((IndAmbient.isColimitDiagram_liftCone_iff q).2 hc)⟩
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  have hd : lift.{u,v}.map d = i.hom ≫ p := fullyFaithfulSSetULift.map_preimage _
  have he := (IndAmbient.liftCone_diagram.{u,v} (K := J) q).trans
    ((congrArg (lift.{u,v}.map (X := J) (Y := C)) hq).trans hd)
  exact (congrArg (i.inv ≫ ·) he).trans (i.inv_hom_id_assoc p)

/-- The actual ambient presheaf category has the finite limits required
by the two successive point-slice constructions. -/
theorem PresheafAmbient.finiteLimits (C : SSet.{u}) {K : SSet.{max (u+1) v}}
    (hK : K.Finite) (p : K ⟶ PresheafAmbient.presheaves.{u,v} C) :
    ∃ c, IsInfinityLimit p c := by
  have h : AdmitsFiniteColimits (printedPresheaves C).op :=
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun _ h ↦
      presheaves.finiteLimits_functorSpace _ h
  apply (admitsFiniteColimits_op_iff_exists_isInfinityLimit (X := PresheafAmbient.presheaves.{u,v} C)).1 _ K p
  exact h.ulift

namespace RealizationLocalization

open RealizationConnectivity BisimplicialDiagonal

/-- The strict comparison at one given augmentation in spaces. The rows
are tested only through degree `n`, but the comparison at the apex is
an equivalence of *arrows*, not just two equivalences of objects. -/
def HasWeightedComparison (n : ℕ)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u})) : Prop :=
  ∃ (F G : Diagram.{u}) (g : F ⟶ G),
    (∀ k ≤ n, simplicialGeometricWeakEquivalences (g.app (op ⦋k⦌))) ∧
    AreHomotopic (SSet.yonedaEquiv.symm (realizationEdge g).edge) (augmentation a)

/-- The comparison still needed from strictification and homotopy colimit
recognition in spaces. -/
def RecognizesRealizations (n : ℕ) : Prop :=
  ∀ a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}),
    Realizes a → (∀ k ≤ n, IsEquivalenceEdge (term a k)) → HasWeightedComparison n a

/-- Transfer the weighted realization theorem to the actual component
of the specified augmentation in spaces, given the strict comparison. -/
theorem spaces_augmentation {n : ℕ}
    {a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u})}
    (ha : HasWeightedComparison n a) :
    IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap (augmentation a)) := by
  obtain ⟨F, G, g, hg, he⟩ := ha
  apply isNConnective_of_equivalent_realizationEdge g n hg
  change AreHomotopic _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (augmentation a)))
  rwa [Equiv.symm_apply_apply]

/-- Joint detection at vertices of the lifted opposite indexing category. -/
def DetectsConnectivity (n : ℕ) : Prop :=
  ∀ (C : SSet.{u}), C.Quasicategory →
    ∀ f : (Δ[1] : SSet.{u+1}) ⟶ printedPresheaves C,
      (∀ s, IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap (f ≫ evalAtVertex s spaces.{u}))) →
      IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap f)

/-- Evaluation at `x` maps the given presheaf edge to its component at
the lift of `xᵒᵖ`, precisely the vertex used by pointwise realization. -/
theorem detectsConnectivity (n : ℕ) : DetectsConnectivity.{u} n := by
  intro C _ f h
  apply presheaves.isNConnective_of_evaluation (C := C) (edgeOfMap f)
  intro x
  exact h (ULift.up (opObjEquiv.symm x))

/-- Joint detection for effective epimorphisms. -/
theorem detectsConnectivity_zero : DetectsConnectivity.{u} 0 := detectsConnectivity 0

/-- Transport along the universe lift at the presheaf arrows used here. -/
def LiftsConnectivity (n : ℕ) : Prop :=
  ∀ (C : SSet.{u}), C.Quasicategory →
    ∀ f : (Δ[1] : SSet.{u+1}) ⟶ printedPresheaves C,
      IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap f) →
      IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap (uliftStdMapEquiv.{u+1,v} ⦋1⦌ _ f))

/-- The lift changes only the ambient simplicial set of the presheaf category. -/
theorem liftsConnectivity (n : ℕ) : LiftsConnectivity.{u,v} n := by
  intro C _ f
  let : (printedPresheaves C).Quasicategory := presheaves.quasicategory C
  exact (IndAmbient.isNConnective_uliftStdMapEquiv_iff.{u+1,v} _ f).2

/-- Map a connective edge through the reflector and compare the result in
    the arrow category. This formulation uses simplex maps throughout. -/
theorem isNConnective_of_reflected {B X : SSet.{u}} {L : B ⟶ X} {R : X ⟶ B}
    (adj : IsQuasicategoryLeftAdjoint L R) (lex : IsLeftExact L)
    (limits : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ B, ∃ c, IsInfinityLimit p c)
    {f : Δ[1] ⟶ B} {g : Δ[1] ⟶ X} (he : AreHomotopic (f ≫ L) g)
    {n : WithBot (WithTop ℕ)} (hc : IsNConnective n (edgeOfMap f)) :
    IsNConnective n (edgeOfMap g) := by
  let := lex.2.1
  refine (isNConnective_iff_of_areHomotopic (f := (edgeOfMap f).map L) (g := edgeOfMap g)
    ?_ _).1 (hc.map_of_leftExact_leftAdjoint lex adj limits)
  change AreHomotopic (SSet.yonedaEquiv.symm (L.app (op ⦋1⦌) (SSet.yonedaEquiv f)))
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv g))
  rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact he

/-- The local form of the transfer, for one reflected replacement `p`.
Only evaluations of this replacement need strict comparison, and the
connectivity tests concern only its augmentation. -/
theorem isNConnective_augmentation_of_replacement {X : SSet.{max (u+1) v}}
    {C : SSet.{u}} {L : PresheafAmbient.presheaves.{u,v} C ⟶ X}
    {R : X ⟶ PresheafAmbient.presheaves.{u,v} C}
    (adj : IsQuasicategoryLeftAdjoint L R) (lex : IsLeftExact L)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u+1) v})).obj X))
    (p : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj (printedPresheaves C)))
    (he : AreHomotopic (uliftStdMapEquiv.{u+1,v} ⦋1⦌ _ (augmentation p) ≫ L) (augmentation a))
    (n : ℕ) (compare : ∀ s, HasWeightedComparison n (evaluate p s))
    (detect : (∀ s, IsNConnective (↑(n : WithTop ℕ))
      (edgeOfMap (augmentation p ≫ evalAtVertex s spaces.{u}))) →
      IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap (augmentation p)))
    (up : IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap (augmentation p)) →
      IsNConnective (↑(n : WithTop ℕ))
        (edgeOfMap (uliftStdMapEquiv.{u+1,v} ⦋1⦌ _ (augmentation p)))) :
    IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap (augmentation a)) := by
  have hc := up (detect fun s ↦ by
    have hs := spaces_augmentation (compare s)
    exact Eq.mp (congrArg (fun f ↦ IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap f))
      (augmentation_evaluate p s)) hs)
  exact isNConnective_of_reflected adj lex (fun _ ↦ PresheafAmbient.finiteLimits C) he hc

/-- Reduction of HTT 6.5.3.10 to recognition in spaces. Joint detection
by evaluations and the ambient universe lift are handled internally.
Neither colimit preservation by the inclusion nor a chosen strict model
for `X` is assumed. -/
theorem isNConnective_augmentation_of_comparison {X : SSet.{max (u+1) v}}
    (hX : IsInfinityTopos.{u,v} X) (n : ℕ) (recognize : RecognizesRealizations.{u} n)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u+1) v})).obj X))
    (ha : Realizes a) (h : ∀ k ≤ n, IsEquivalenceEdge (term a k)) :
    IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap (augmentation a)) := by
  obtain ⟨C, hC, L, R, adj, _, lex, p, hp, he⟩ := pointwise_replacement hX a ha n h
  exact isNConnective_augmentation_of_replacement adj lex a p he n
    (fun s ↦ recognize (evaluate p s) (hp s).1 (hp s).2)
    (detectsConnectivity n C hC _) (liftsConnectivity n C hC _)

end RealizationLocalization

end

end HigherToposTheory
