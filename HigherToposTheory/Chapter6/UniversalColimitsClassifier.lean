module

public import HigherToposTheory.Chapter6.UniversalColimitsLocalClass
public import HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter6.CartesianSectionDescent
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.UniversalColimitsUnconditional

/-!
# Universal colimits and the classifying functor of the codomain fibration

[HTT Theorem 6.1.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566), April 9, 2017: four
equivalent conditions on a presentable ∞-category `X`. Conditions (1), (2) and (4) are the printed
ones. Condition (3) concerns the functor `Xᵒᵖ ⟶ Cat_∞` that classifies the Cartesian fibration
`target : Fun(Δ¹, X) ⟶ X`. It is stated for the opposite functor `χ : X ⟶ Cat_∞ᵒᵖ`: it factors
through the opposite of `Pr^L` and preserves small colimits.

**Difference from the print.** The printed condition (3) asks for a limit-preserving functor
`Xᵒᵖ ⟶ Pr^L`, with limits taken in `Pr^L`. Here the limits are taken in the ∞-category `Cat_∞` of
large ∞-categories. The two agree by HTT Proposition 5.5.3.13: `Pr^L` has small limits and its
inclusion in `Cat_∞` preserves them, hence also reflects them. That proposition is not proved here.

## Main declarations

* `SmallColimitDescent.universalColimits_tfae`: the four conditions are equivalent, with (3) in the
  form just described.
* `ClassifiesCartesianFibration.preservesSmallColimits_of_descent`: if `X` satisfies descent for
  small colimits, then every functor that classifies the codomain fibration preserves small
  colimits.
* `ClassifiesCartesianFibration.descent_of_preservesSmallColimits`: the converse, when small
  colimits in `X` are universal.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.SmallColimitDescent

open MarkedSSet

/-! ### Change of universe -/

section UniverseLift

private theorem isCartesianEdge_of_uliftFunctor_map {E S : SSet.{v}} {p : E ⟶ S}
    {e : (Δ[1] : SSet.{v}) ⟶ E}
    (he : IsCartesianEdge ((SSet.uliftFunctor.{v + 1, v}).map p)
      ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e)) :
    IsCartesianEdge p e := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{v, v + 1}
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn p e).2
  intro n f g sq hLast
  let eH := uliftHornIso.{v, v + 1} (0 + n + 2) (Fin.last (0 + n + 2))
  let eS := uliftStdIso.{v, v + 1} ⦋0 + n + 2⦌
  let f' : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{v + 1}) ⟶ L.obj E := eH.inv ≫ L.map f
  let g' : (Δ[0 + n + 2] : SSet.{v + 1}) ⟶ L.obj S := eS.inv ≫ L.map g
  have hsq' : CommSq f' (horn.{v + 1} (0 + n + 2) (Fin.last (0 + n + 2))).ι (L.map p) g' := ⟨by
    dsimp only [f', g']
    rw [Category.assoc, ← L.map_comp, sq.w, L.map_comp]
    apply (cancel_epi eH.hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, uliftHornIso_ι (0 + n + 2) (Fin.last (0 + n + 2)),
      Category.assoc, Iso.hom_inv_id_assoc]⟩
  have hLast' : lastOuterHornFinalEdge.{v + 1} n ≫ f' =
      (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map e := by
    have hEdgeCompat : L.map (lastOuterHornFinalEdge.{v} n) ≫ eH.hom =
        (uliftStdIso.{v, v + 1} ⦋1⦌).hom ≫ lastOuterHornFinalEdge.{v + 1} n := by
      apply (cancel_mono (horn.{v + 1} (0 + n + 2) (Fin.last (0 + n + 2))).ι).1
      rw [Category.assoc, uliftHornIso_ι (0 + n + 2) (Fin.last (0 + n + 2)), ← Category.assoc]
      dsimp only [L]
      rw [← Functor.map_comp, lastOuterHornFinalEdge_comp_inclusion, Category.assoc,
        lastOuterHornFinalEdge_comp_inclusion]
      rfl
    have hEdgeInv : lastOuterHornFinalEdge.{v + 1} n ≫ eH.inv =
        (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map (lastOuterHornFinalEdge.{v} n) := by
      rw [Iso.comp_inv_eq, Category.assoc, hEdgeCompat, Iso.inv_hom_id_assoc]
    dsimp only [f']
    rw [← Category.assoc, hEdgeInv, Category.assoc, ← L.map_comp, hLast]
  obtain ⟨⟨l'⟩⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn (L.map p) _).1 he) n hsq' hLast'
  let l₀ : (Δ[0 + n + 2] : SSet.{v}) ⟶ E := ff.preimage (eS.hom ≫ l'.l)
  refine CommSq.HasLift.mk' ⟨l₀, ?_, ?_⟩
  · apply ff.map_injective
    change L.map ((horn.{v} (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ l₀) = L.map f
    rw [L.map_comp, ff.map_preimage, ← Category.assoc,
      ← uliftHornIso_ι (0 + n + 2) (Fin.last (0 + n + 2)), Category.assoc, l'.fac_left]
    dsimp only [f']
    rw [Iso.hom_inv_id_assoc]
  · apply ff.map_injective
    change L.map (l₀ ≫ p) = L.map g
    rw [L.map_comp, ff.map_preimage, Category.assoc, l'.fac_right]
    dsimp only [g']
    rw [Iso.hom_inv_id_assoc]

/-- The universe lift of a right cone is the right cone of the universe lift. -/
private noncomputable abbrev coneLift (K : SSet.{v}) :
    simplicialRightCone ((SSet.uliftFunctor.{v + 1, v}).obj K) ≅
      (SSet.uliftFunctor.{v + 1, v}).obj (simplicialRightCone K) :=
  (uliftJoinStdIso.{v, v + 1} K ⦋0⦌).symm

private theorem liftCone_eq {K B : SSet.{v}} (c : simplicialRightCone K ⟶ B) :
    IndAmbient.liftCone.{v, v + 1} c =
      (coneLift K).hom ≫ (SSet.uliftFunctor.{v + 1, v}).map c := rfl

private theorem exists_liftCone {K B : SSet.{v}}
    (c : simplicialRightCone ((SSet.uliftFunctor.{v + 1, v}).obj K) ⟶
      (SSet.uliftFunctor.{v + 1, v}).obj B) :
    ∃ c₀ : simplicialRightCone K ⟶ B, IndAmbient.liftCone.{v, v + 1} c₀ = c :=
  ⟨_, IndAmbient.liftCone_descendCone.{v, v + 1} c⟩

private theorem liftCone_comp {K B C : SSet.{v}} (c : simplicialRightCone K ⟶ B) (f : B ⟶ C) :
    IndAmbient.liftCone.{v, v + 1} c ≫ (SSet.uliftFunctor.{v + 1, v}).map f =
      IndAmbient.liftCone.{v, v + 1} (c ≫ f) := by
  rw [liftCone_eq, liftCone_eq, Category.assoc, Functor.map_comp]

private theorem liftCone_injective {K B : SSet.{v}} :
    Function.Injective (IndAmbient.liftCone.{v, v + 1} (K := K) (B := B)) := fun c c' h ↦ by
  rw [liftCone_eq, liftCone_eq] at h
  exact (fullyFaithfulSSetULift.{v, v + 1}).map_injective ((cancel_epi _).1 h)

private theorem exists_lift_edge {B : SSet.{v}}
    (e : (Δ[1] : SSet.{v + 1}) ⟶ (SSet.uliftFunctor.{v + 1, v}).obj B) :
    ∃ e₀ : (Δ[1] : SSet.{v}) ⟶ B,
      (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e₀ = e :=
  ⟨(fullyFaithfulSSetULift.{v, v + 1}).preimage ((uliftStdIso.{v, v + 1} ⦋1⦌).hom ≫ e), by
    rw [Functor.FullyFaithful.map_preimage, Iso.inv_hom_id_assoc]⟩

/-- A map to `E` carries all edges to `p`-Cartesian edges if and only if its universe lift does. -/
private theorem cartesianEdges_lift_iff {B E S : SSet.{v}} (p : E ⟶ S) (f : B ⟶ E) :
    (∀ e : (Δ[1] : SSet.{v + 1}) ⟶ (SSet.uliftFunctor.{v + 1, v}).obj B,
      IsCartesianEdge ((SSet.uliftFunctor.{v + 1, v}).map p)
        (e ≫ (SSet.uliftFunctor.{v + 1, v}).map f)) ↔
      ∀ e : (Δ[1] : SSet.{v}) ⟶ B, IsCartesianEdge p (e ≫ f) := by
  constructor
  · intro h e
    apply isCartesianEdge_of_uliftFunctor_map
    rw [Functor.map_comp, ← Category.assoc]
    exact h _
  · intro h e
    obtain ⟨e₀, rfl⟩ := exists_lift_edge e
    rw [Category.assoc, ← Functor.map_comp]
    exact isCartesianEdge_uliftFunctor_map (h e₀)

private theorem cartesianEdges_liftCone_iff {K E S : SSet.{v}} (p : E ⟶ S)
    (c : simplicialRightCone K ⟶ E) :
    (∀ e : (Δ[1] : SSet.{v + 1}) ⟶
        simplicialRightCone ((SSet.uliftFunctor.{v + 1, v}).obj K),
      IsCartesianEdge ((SSet.uliftFunctor.{v + 1, v}).map p)
        (e ≫ IndAmbient.liftCone.{v, v + 1} c)) ↔
      ∀ e : (Δ[1] : SSet.{v}) ⟶ simplicialRightCone K, IsCartesianEdge p (e ≫ c) := by
  refine Iff.trans ?_ (cartesianEdges_lift_iff p c)
  constructor
  · intro h e
    have h' := h (e ≫ (coneLift K).inv)
    rwa [liftCone_eq, Category.assoc, Iso.inv_hom_id_assoc] at h'
  · intro h e
    rw [liftCone_eq, ← Category.assoc]
    exact h _

private theorem exists_colimit_lift {K B : SSet.{v}}
    (h : ∀ d : K ⟶ B, ∃ c : simplicialRightCone K ⟶ B,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (d : (SSet.uliftFunctor.{v + 1, v}).obj K ⟶ (SSet.uliftFunctor.{v + 1, v}).obj B) :
    ∃ c, simplicialRightConeDiagram.app _ ≫ c = d ∧ IsColimitDiagram c := by
  obtain ⟨c, hd, hc⟩ := h ((fullyFaithfulSSetULift.{v, v + 1}).preimage d)
  exact ⟨IndAmbient.liftCone.{v, v + 1} c, (IndAmbient.liftCone_diagram.{v, v + 1} c).trans
    ((congrArg _ hd).trans ((fullyFaithfulSSetULift.{v, v + 1}).map_preimage d)),
    (IndAmbient.isColimitDiagram_liftCone_iff c).2 hc⟩

end UniverseLift

section Classifier

variable {X : SSet.{v}} [X.Quasicategory]

private theorem isColimitDiagram_arrow_iff {K : SSet.{v}}
    (hColim : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj X) :
    IsColimitDiagram α ↔ IsColimitDiagram (α ≫ arrowEndpoint X 0) ∧
      IsColimitDiagram (α ≫ arrowEndpoint X 1) := by
  refine (isColimitDiagram_functorSimplicialSet_iff (S := (Δ[1] : SSet.{v})) α
    fun _ ↦ hColim _).trans ⟨fun h ↦ ⟨h (stdSimplex.obj₀Equiv.symm 0),
      h (stdSimplex.obj₀Equiv.symm 1)⟩, fun h s ↦ ?_⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
  fin_cases i
  · exact h.1
  · exact h.2

private theorem isCartesianTransformation_edge_iff' (hp : IsCartesianFibration (arrowEndpoint X 1))
    (e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj X) :
    IsCartesianTransformation e ↔ IsCartesianEdge (arrowEndpoint X 1) e := by
  rw [isCartesianTransformation_iff_cartesianEdges]
  refine ⟨fun h ↦ by simpa only [Category.id_comp] using h (𝟙 _), fun h a ↦ ?_⟩
  rcases stdSimplex_one_edge_cases a with ha | rfl
  · exact hp.isCartesianEdge_comp_of_apply_eq a ha e
  · rwa [Category.id_comp]

private theorem isCartesianEdge_ulift_of_areHomotopic
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (e e' : (Δ[1] : SSet.{v + 1}) ⟶
      (SSet.uliftFunctor.{v + 1, v}).obj ((ihom (Δ[1] : SSet.{v})).obj X))
    (h : AreHomotopic e e')
    (he : IsCartesianEdge ((SSet.uliftFunctor.{v + 1, v}).map (arrowEndpoint X 1)) e) :
    IsCartesianEdge ((SSet.uliftFunctor.{v + 1, v}).map (arrowEndpoint X 1)) e' := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let : ((ihom (Δ[1] : SSet.{v})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨a, rfl⟩ := exists_lift_edge e
  obtain ⟨b, rfl⟩ := exists_lift_edge e'
  have hab : AreHomotopic a b := areHomotopic_of_uliftFunctor_map (by
    have h' := h.comp_left (uliftStdIso.{v, v + 1} ⦋1⦌).hom
    rwa [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc] at h')
  exact isCartesianEdge_uliftFunctor_map ((isCartesianTransformation_edge_iff' hp b).1
    (LocalMorphismClasses.isCartesianTransformation_of_areHomotopic hab
      ((isCartesianTransformation_edge_iff' hp a).2 (isCartesianEdge_of_uliftFunctor_map he))))

/-- Descent for cones of the shape `K`, as in condition (4) of HTT Theorem 6.1.3.9. -/
private abbrev DescentAt (K : SSet.{v}) (X : SSet.{v}) [X.Quasicategory] : Prop :=
  ∀ α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj X,
    IsColimitDiagram (α ≫ arrowEndpoint X 1) →
    IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
    (IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α)

variable {χ : (SSet.uliftFunctor.{v + 1, v}).obj X ⟶ ambientOppositeCatInfinity.{v}}
  (hχ : ClassifiesCartesianFibration (arrowEndpoint X 1) χ) {K : SSet.{v}}
  (hColim : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
    simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)

include hχ hColim in
private theorem isColimitDiagram_liftCone_comp_classifier (h : DescentAt K X)
    {q : simplicialRightCone K ⟶ X} (hq : IsColimitDiagram q) :
    IsColimitDiagram (IndAmbient.liftCone.{v, v + 1} q ≫ χ) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let O := (ihom (Δ[1] : SSet.{v})).obj X
  let p : O ⟶ X := arrowEndpoint X 1
  let : O.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (L.obj O).Quasicategory := (quasicategory_ulift_iff O).2 inferInstance
  let : (L.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have hO : ∀ d : K ⟶ O, ∃ c : simplicialRightCone K ⟶ O,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c := fun d ↦
    exists_colimitDiagram_functorSimplicialSet d fun _ ↦ hColim _
  refine CartesianSectionDescent.isColimitDiagram_comp_classifier
    (isCartesianFibration_uliftFunctor_map hχ.1) hχ.2
    (isCartesianEdge_ulift_of_areHomotopic hχ.1) (exists_colimit_lift hO)
    (exists_colimit_lift hColim) ?_ ((IndAmbient.isColimitDiagram_liftCone_iff q).2 hq) ?_ ?_
  · intro c hc
    obtain ⟨c, rfl⟩ := exists_liftCone c
    exact (congrArg IsColimitDiagram (liftCone_comp c p)).mpr
      ((IndAmbient.isColimitDiagram_liftCone_iff (c ≫ p)).2 ((isColimitDiagram_arrow_iff hColim c).1
        ((IndAmbient.isColimitDiagram_liftCone_iff c).1 hc)).2)
  · intro β hβ hβc
    obtain ⟨β, rfl⟩ := exists_liftCone β
    obtain rfl := liftCone_injective ((liftCone_comp β p).symm.trans hβ)
    have hβ' := (isCartesianTransformation_iff_cartesianEdges β).2
      ((cartesianEdges_liftCone_iff p β).1 hβc)
    exact (IndAmbient.isColimitDiagram_liftCone_iff β).2 ((isColimitDiagram_arrow_iff hColim β).2
      ⟨(h β hq (hβ'.precomp _)).2 hβ', hq⟩)
  · intro β hβ hβc hβK
    obtain ⟨β, rfl⟩ := exists_liftCone β
    rw [IndAmbient.liftCone_diagram] at hβK
    have hc := (isColimitDiagram_arrow_iff hColim β).1
      ((IndAmbient.isColimitDiagram_liftCone_iff β).1 hβc)
    exact (cartesianEdges_liftCone_iff p β).2 ((isCartesianTransformation_iff_cartesianEdges β).1
      ((h β hc.2 ((isCartesianTransformation_iff_cartesianEdges _).2
        ((cartesianEdges_lift_iff p _).1 hβK))).1 hc.1))

include hχ hColim in
private theorem isCartesianTransformation_of_classifier
    (hU : ∀ α : simplicialRightCone K ⟶ (ihom Δ[1]).obj X, IsCartesianTransformation α →
      IsColimitDiagram (α ≫ arrowEndpoint X 1) → IsColimitDiagram (α ≫ arrowEndpoint X 0))
    {α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj X}
    (hq : IsColimitDiagram (IndAmbient.liftCone.{v, v + 1} (α ≫ arrowEndpoint X 1) ≫ χ))
    (hα₁ : IsColimitDiagram (α ≫ arrowEndpoint X 1))
    (hαK : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α))
    (hα₀ : IsColimitDiagram (α ≫ arrowEndpoint X 0)) : IsCartesianTransformation α := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let O := (ihom (Δ[1] : SSet.{v})).obj X
  let p : O ⟶ X := arrowEndpoint X 1
  let : O.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (L.obj O).Quasicategory := (quasicategory_ulift_iff O).2 inferInstance
  refine (isCartesianTransformation_iff_cartesianEdges α).2 ((cartesianEdges_liftCone_iff p α).1
    (CartesianSectionDescent.isCartesianEdge_of_isColimitDiagram_comp_classifier
      (isCartesianFibration_uliftFunctor_map hχ.1) hχ.2
      (isCartesianEdge_ulift_of_areHomotopic hχ.1) hq ?_ (liftCone_comp α p)
      ((IndAmbient.isColimitDiagram_liftCone_iff α).2
        ((isColimitDiagram_arrow_iff hColim α).2 ⟨hα₀, hα₁⟩)) ?_))
  · intro β hβ hβc
    obtain ⟨β, rfl⟩ := exists_liftCone β
    have hβ := liftCone_injective ((liftCone_comp β p).symm.trans hβ)
    have hβ' := (isCartesianTransformation_iff_cartesianEdges β).2
      ((cartesianEdges_liftCone_iff p β).1 hβc)
    have hβ₁ : IsColimitDiagram (β ≫ arrowEndpoint X 1) := hβ ▸ hα₁
    exact (IndAmbient.isColimitDiagram_liftCone_iff β).2 ((isColimitDiagram_arrow_iff hColim β).2
      ⟨hU β hβ' hβ₁, hβ₁⟩)
  · rw [IndAmbient.liftCone_diagram]
    exact (cartesianEdges_lift_iff p _).2 ((isCartesianTransformation_iff_cartesianEdges _).1 hαK)

end Classifier

section SmallShapes

private noncomputable def shrinkIso (K : SSet.{max u v + 1}) [FunctorToTypes.Small.{u} K] :
    (SSet.uliftFunctor.{max u v + 1, max u v}).obj
      ((SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} K)) ≅ K :=
  NatIso.ofComponents (fun d ↦ (Equiv.ulift.trans
      (Equiv.ulift.trans (equivShrink.{u} (K.obj d)).symm)).toIso) fun {d e} f ↦ by
    ext x
    exact Equiv.symm_apply_apply (equivShrink (K.obj e)) _

private theorem small_shrink_ulift (K : SSet.{max u v + 1}) [FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u}
      ((SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} K)) :=
  fun _ ↦ Small.mk' Equiv.ulift

variable {X : SSet.{max u v}} [X.Quasicategory]
  {χ : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶ ambientOppositeCatInfinity.{max u v}}

/-- **HTT Theorem 6.1.3.9, (4) ⇒ (3), for an arbitrary classifying functor.** Let `X` be an
∞-category with small colimits that satisfies descent for small colimits. Then every functor
`χ : X ⟶ Cat_∞ᵒᵖ` that classifies the Cartesian fibration `target : Fun(Δ¹, X) ⟶ X` preserves
small colimits. In other words, the corresponding functor `Xᵒᵖ ⟶ Cat_∞` preserves small limits. -/
theorem _root_.HigherToposTheory.ClassifiesCartesianFibration.preservesSmallColimits_of_descent
    (hχ : ClassifiesCartesianFibration (arrowEndpoint X 1) χ)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (h : ∀ (K : SSet.{max u v}) [FunctorToTypes.Small.{u} K]
      (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{max u v})).obj X),
      IsColimitDiagram (α ≫ arrowEndpoint X 1) →
      IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
      (IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α)) :
    PresheafAmbient.PreservesSmallColimits.{u, max u v + 1} χ := by
  intro K _ q hq
  let K₀ := (SSet.uliftFunctor.{max u v, u}).obj (FunctorToTypes.shrink.{u} K)
  have : FunctorToTypes.Small.{u} K₀ := small_shrink_ulift.{u, v} K
  let e := shrinkIso.{u, v} K
  let j := simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{max u v + 1}))
  obtain ⟨q₀, hq₀⟩ := exists_liftCone.{max u v} (K := K₀) (j ≫ q)
  have h₀ : IsColimitDiagram q₀ :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1} q₀).1
      ((congrArg IsColimitDiagram hq₀).mpr ((isColimitDiagram_iff_of_iso e q).1 hq))
  refine (isColimitDiagram_iff_of_iso e (q ≫ χ)).2 ?_
  exact (congrArg IsColimitDiagram ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ χ) hq₀.symm))).mpr
      (isColimitDiagram_liftCone_comp_classifier hχ (fun d ↦ hColim d) (h K₀) h₀)

/-- **HTT Theorem 6.1.3.9, (3) ⇒ (4).** Let `X` be an ∞-category with small universal colimits. If
one functor `χ : X ⟶ Cat_∞ᵒᵖ` that classifies `target : Fun(Δ¹, X) ⟶ X` preserves small colimits,
then `X` satisfies descent for small colimits. -/
theorem _root_.HigherToposTheory.ClassifiesCartesianFibration.descent_of_preservesSmallColimits
    (hχ : ClassifiesCartesianFibration (arrowEndpoint X 1) χ)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{max u v, u} X)
    (h : PresheafAmbient.PreservesSmallColimits.{u, max u v + 1} χ)
    (K : SSet.{max u v}) [FunctorToTypes.Small.{u} K]
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{max u v})).obj X)
    (hα : IsColimitDiagram (α ≫ arrowEndpoint X 1))
    (hαK : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α)) :
    IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α := by
  have hU := (hasUniversalColimitsOfShape_iff_cartesianTransformation (K := K) hχ.1 fun d ↦ by
    obtain ⟨c, hd, hc⟩ := hColim d
    exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hd⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 (by rwa [Equiv.apply_symm_apply])⟩).1
    (hUniv K)
  refine ⟨isCartesianTransformation_of_classifier hχ (fun d ↦ hColim d) hU ?_ hα hαK,
    fun h' ↦ hU α h' hα⟩
  have : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{max u v + 1, max u v}).obj K) :=
    IndAmbient.small_lift.{max u v, max u v + 1, u} K
  exact h _ ((IndAmbient.isColimitDiagram_liftCone_iff.{max u v, max u v + 1} _).2 hα)

end SmallShapes

private theorem admitsFiniteLimits_of_isPresentable {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X) : AdmitsFiniteColimits X.op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ d ↦ ?_
  have : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  obtain ⟨q, hq, hlim⟩ := ElementaryToposCartesianClosed.admitsSmallLimits_of_isPresentable hX d
  exact ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram d _).2 (by simpa only [Equiv.apply_symm_apply] using hlim)⟩

/-- **HTT Theorem 6.1.3.9.** Let `X` be a presentable ∞-category. The following are equivalent.
1. Small colimits in `X` are universal, and Cartesian transformations are stable under pushouts in
   `Fun(Δ¹, X)`.
2. Small colimits in `X` are universal, and the class of all morphisms of `X` is local.
3. The Cartesian fibration `target : Fun(Δ¹, X) ⟶ X` is classified by a functor `Xᵒᵖ ⟶ Cat_∞` that
   factors through `Pr^L` and preserves small limits. The statement uses the opposite functor
   `χ : X ⟶ Cat_∞ᵒᵖ`, which preserves small colimits.
4. Descent: for every transformation `α : p ⟶ q` of cones `K^▷ ⟶ X` over a small `K`, with `q` a
   colimit cone and `α|K` Cartesian, `p` is a colimit cone if and only if `α` is Cartesian.

The limits in (3) are taken in the ∞-category `Cat_∞` of large ∞-categories and not, as in the
print, in `Pr^L`. The two readings agree by HTT Proposition 5.5.3.13, which is not proved here. -/
theorem universalColimits_tfae {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X) :
    List.TFAE
      [HasSmallUniversalColimits.{u + 1, u} X ∧ HasCartesianArrowPushouts X,
        HasSmallUniversalColimits.{u + 1, u} X ∧
          LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
            (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)),
        ∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ ambientOppositeCatInfinity.{u + 1},
          ClassifiesCartesianFibration (arrowEndpoint X 1) χ ∧ FactorsThroughPrLOp.{u, u + 1} χ ∧
            PresheafAmbient.PreservesSmallColimits.{u, u + 2} χ,
        ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
          (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X),
          IsColimitDiagram (α ≫ arrowEndpoint X 1) →
          IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
          (IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α)] := by
  have hLim := admitsFiniteLimits_of_isPresentable hX
  tfae_have 1 ↔ 2 := universal_and_cartesianArrowPushouts_iff_isLocalMorphismClass_univ hX
  tfae_have 1 ↔ 4 := universal_and_cartesianArrowPushouts_iff_descent
    (ElementaryToposCartesianClosed.isCartesianFibration_arrowTarget_of_isPresentable hX) hX.2
  tfae_have 4 → 3 := fun h ↦ by
    obtain ⟨χ, hχ, hPr⟩ := (presentable_and_universalColimits_iff_classified_by_largePrLOp hLim).1
      ⟨hX, (tfae_1_iff_4.2 h).1⟩
    exact ⟨χ, hχ, hPr, hχ.preservesSmallColimits_of_descent.{u, u + 1} hX.2 h⟩
  tfae_have 3 → 4 := fun ⟨χ, hχ, hPr, h⟩ ↦
    hχ.descent_of_preservesSmallColimits.{u, u + 1} hX.2
      ((presentable_and_universalColimits_iff_factorsThroughPrLOp.{u, u + 1} hLim hχ).2 hPr).2 h
  tfae_finish

end HigherToposTheory.SmallColimitDescent
