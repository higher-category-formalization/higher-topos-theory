module

public import HigherToposTheory.Chapter6.FiniteLimitCompletionOpposite
public import HigherToposTheory.Chapter6.ColimitCompletion
import all HigherToposTheory.Chapter6.FiniteLimitCompletionRestriction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.Presheaves

/-!
# Finite-limit completion from the original colimit relations

[HTT Lemma 6.3.4.4, pp. 611–612](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=629).
The printed proof applies HTT Lemma 6.3.4.2 (`ColimitCompletion.colimitCompletion_completionFunctor`)
to opposites, at `κ = ω`, so that the prescribed finite limit cones become limit cones. The
completion of HTT Lemma 6.3.4.2 tests targets after lifting to an arbitrary universe; here the
lift is to the same universe, and it is removed with `uliftFunctorSelfIso`. The full-restriction
equivalence then transports to finite-limit preservation.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (PreservesKappaSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

private theorem admitsFiniteColimits_iso {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (e : A ≅ B) (h : AdmitsFiniteColimits B) : AdmitsFiniteColimits A := by
  intro K _ p
  obtain ⟨c, hc, hcol⟩ := h K (p ≫ e.hom)
  refine ⟨c ≫ e.inv, ?_, ?_⟩
  · rw [← Category.assoc, hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · exact (isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso e.inv) c).2 hcol

private theorem preservesFiniteColimits_preIso {A B E : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (e : A ≅ B) (G : B ⟶ E) : PreservesFiniteColimits G ↔ PreservesFiniteColimits (e.hom ≫ G) := by
  constructor
  · intro h K _ c hc
    exact (congrArg (IsColimitDiagram (K := K)) (Category.assoc c e.hom G)).mp
      (h K _ ((isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso e.hom) c).2 hc))
  · intro h K _ c hc
    have hc' := (isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso e.inv) c).2 hc
    have he := h K (c ≫ e.inv) hc'
    rwa [Category.assoc, Iso.inv_hom_id_assoc] at he

private theorem uliftFunctorSelfIso_inv_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (uliftFunctorSelfIso X).inv ≫ IndAmbient.lift.{u, u}.map f = f ≫ (uliftFunctorSelfIso Y).inv := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem eq_lift_map_comp_uliftFunctorSelfIso {X Y : SSet.{u}}
    (G : IndAmbient.lift.{u, u}.obj X ⟶ Y) :
    G = IndAmbient.lift.{u, u}.map ((uliftFunctorSelfIso X).inv ≫ G) ≫ (uliftFunctorSelfIso Y).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

set_option maxHeartbeats 900000 in
/-- Clause (3) of HTT Lemma 6.3.4.2 at `κ = ℵ₀`, as an equivalence of the two literal full
functor subcategories. -/
private theorem categoricalEquivalences_finiteColimitRestriction
    {A B E : SSet.{u}} {F : A ⟶ B} [E.Quasicategory] {Q : (A ⟶ E) → Prop}
    (hFF : SimplicialMap.IsFullyFaithful
      (ColimitCompletion.colimitRestriction F E Cardinal.aleph0.{u}))
    (hImage : ∀ G : A ⟶ E,
      (mapHomotopyCategory (ColimitCompletion.colimitRestriction F E Cardinal.aleph0.{u})).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv A E G)) ↔ Q G)
    (h : ∀ G : B ⟶ E, PreservesFiniteColimits G → Q (F ≫ G)) :
    categoricalEquivalences (restrictFunctors F h) := by
  have hP : (fun G : B ⟶ E ↦ PreservesKappaSmallColimits G Cardinal.aleph0.{u}) =
      PreservesFiniteColimits :=
    funext fun G ↦ propext (preservesKappaSmallColimits_aleph0_iff G)
  have adapt (P : (B ⟶ E) → Prop)
      (he : (fun G : B ⟶ E ↦ PreservesKappaSmallColimits G Cardinal.aleph0.{u}) = P)
      (h' : ∀ G, P G → Q (F ≫ G)) :
      categoricalEquivalences (restrictFunctors F h') := by
    subst P
    exact categoricalEquivalences_restrictFunctors_of_essImage F h' hFF hImage
  exact adapt _ hP h

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The finite-rank dual completion input to HTT Lemma 6.3.4.4: HTT Lemma 6.3.4.2 at `κ = ℵ₀`,
applied to `Cᵒᵖ` and the opposites of the prescribed finite limit cones. -/
theorem hasFiniteLimitCompletionsWithRelations : HasFiniteLimitCompletionsWithRelations.{u} := by
  unfold HasFiniteLimitCompletionsWithRelations
  intro A hA I K hK r
  let : A.op.Quasicategory := quasicategory_op
  have hshape : ∀ i, HasCardinalLT (K i).N Cardinal.aleph0.{u} := fun i ↦
    (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff (K i)).2 (hK i)
  obtain ⟨B₀, F₀, hB₀, hF₀, hUP⟩ := ColimitCompletion.smallColimitCompletionStatement.{u, u}
    A.op Cardinal.aleph0.{u} Cardinal.isRegular_aleph0 I K hshape r
  let : B₀.Quasicategory := hB₀.quasicategory
  let B := B₀.op
  let hB : B.Quasicategory := quasicategory_op
  let : B.Quasicategory := hB
  let : B.op.Quasicategory := quasicategory_op
  let e : B.op ≅ B₀ := SSet.opFunctorCompOpFunctorIso.app B₀
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let F : A ⟶ B := SSet.opFunctor.preimage (F₀ ≫ e.inv)
  have hF : SSet.opFunctor.map F = F₀ ≫ e.inv := SSet.opFunctor.map_preimage _
  have hF' : SSet.opFunctor.map F ≫ e.hom = F₀ := by
    rw [hF, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hBColim : AdmitsFiniteColimits B.op :=
    admitsFiniteColimits_iso e ((isKappaClosed_aleph0_iff_admitsFiniteColimits B₀).1 hB₀)
  have hFR : SendsRelationsToLimits r F := by
    intro i
    rw [hF, ← Category.assoc]
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.inv) _).2 (hF₀ i)
  refine ⟨B, hB, F, hBColim, hFR, fun E hE hEColim ↦ ?_⟩
  let : E.Quasicategory := hE
  let : E.op.Quasicategory := quasicategory_op
  have hEκ := (isKappaClosed_aleph0_iff_admitsFiniteColimits E.op).2 hEColim
  obtain ⟨hFF, hImage⟩ := hUP E.op hEκ
  change SimplicialMap.IsFullyFaithful (ColimitCompletion.colimitRestriction
    (IndAmbient.lift.{u, u}.map F₀) E.op Cardinal.aleph0.{u}) at hFF
  change ∀ f, (mapHomotopyCategory (ColimitCompletion.colimitRestriction
    (IndAmbient.lift.{u, u}.map F₀) E.op Cardinal.aleph0.{u})).essImage _ ↔ _ at hImage
  let V := IndAmbient.lift.{u, u}
  let : (V.obj E.op).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  let : (V.obj B₀).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  let P₀ : (B₀ ⟶ E.op) → Prop := PreservesFiniteColimits
  let P' : (B.op ⟶ E.op) → Prop := PreservesFiniteColimits
  let Q' : (A.op ⟶ E.op) → Prop := fun g ↦ ∀ i, IsColimitDiagram (r i ≫ g)
  let QV : (V.obj A.op ⟶ E.op) → Prop :=
    fun g ↦ ∀ i, IsColimitDiagram (IndAmbient.liftCone.{u, u} (r i) ≫ g)
  have comp_preserving {X : SSet.{u}} {g : A.op ⟶ X} (hg : ∀ i, IsColimitDiagram (r i ≫ g))
      {G : X ⟶ E.op} (hG : PreservesFiniteColimits G) : Q' (g ≫ G) :=
    fun i ↦ (Category.assoc (r i) g G) ▸ hG (K i) _ (hg i)
  have h' : ∀ G, P' G → Q' (SSet.opFunctor.map F ≫ G) := fun G hG ↦ by
    have := comp_preserving (g := SSet.opFunctor.map F ≫ e.hom) (by rw [hF']; exact hF₀)
      (G := e.inv ≫ G) ((preservesFiniteColimits_preIso e.symm G).1 hG)
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using this
  have h₀ : ∀ G, P₀ G → Q' (F₀ ≫ G) := fun G hG ↦ comp_preserving hF₀ hG
  -- Remove the universe lift from clause (3) of HTT Lemma 6.3.4.2.
  let eA := (uliftFunctorSelfIso A.op).symm
  let eB := (uliftFunctorSelfIso B₀).symm
  have hw : eA.hom ≫ V.map F₀ = F₀ ≫ eB.hom := uliftFunctorSelfIso_inv_naturality F₀
  have hp : ∀ G : V.obj B₀ ⟶ E.op, PreservesFiniteColimits G ↔ P₀ (eB.hom ≫ G) :=
    fun G ↦ preservesFiniteColimits_preIso eB G
  have hq : ∀ G : V.obj A.op ⟶ E.op, QV G ↔ Q' (eA.hom ≫ G) := by
    intro G
    refine forall_congr' fun i ↦ ?_
    have hG := eq_lift_map_comp_uliftFunctorSelfIso G
    change IsColimitDiagram (IndAmbient.liftCone.{u, u} (r i) ≫ G) ↔
      IsColimitDiagram (r i ≫ (uliftFunctorSelfIso A.op).inv ≫ G)
    conv_lhs => rw [hG, ← Category.assoc, ← ColimitCompletion.liftCone_comp]
    rw [isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso _), IndAmbient.isColimitDiagram_liftCone_iff]
  have hV : ∀ G : V.obj B₀ ⟶ E.op, PreservesFiniteColimits G → QV (V.map F₀ ≫ G) := by
    intro G hG
    refine (hq _).2 ?_
    rw [← Category.assoc, hw, Category.assoc]
    exact h₀ _ ((hp G).1 hG)
  have hEqV := categoricalEquivalences_finiteColimitRestriction (F := V.map F₀) (E := E.op)
    (Q := QV) hFF hImage hV
  have hEq₀ : categoricalEquivalences (restrictFunctors F₀ h₀) :=
    categoricalEquivalences_restrictFunctors_of_isos (V.map F₀) F₀ eA eB hw hp hq hV h₀ hEqV
  have hEq' (g : A.op ⟶ B₀) (hg : g = F₀) (h'' : ∀ G, P₀ G → Q' (g ≫ G)) :
      categoricalEquivalences (restrictFunctors g h'') := by
    subst g
    exact hEq₀
  have hIso : ∀ G, P₀ G ↔ P' (e.hom ≫ G) := preservesFiniteColimits_preIso e
  have hTransport : ∀ G, P₀ G → Q' ((SSet.opFunctor.map F ≫ e.hom) ≫ G) :=
    fun G hG ↦ hF'.symm ▸ h₀ G hG
  have hEq : categoricalEquivalences (restrictFunctors (SSet.opFunctor.map F) h') :=
    categoricalEquivalences_restrictFunctors_of_sourceIso (E := E.op)
      (P := P₀) (P' := P') (Q := Q') (SSet.opFunctor.map F) e hIso hTransport h'
      (hEq' _ hF' hTransport)
  let P : (B ⟶ E) → Prop := PreservesFiniteLimitDiagrams
  let Q : (A ⟶ E) → Prop := SendsRelationsToLimits r
  have hP : ∀ G : B ⟶ E, P G ↔ P' (SSet.opFunctor.map G) :=
    fun G ↦ preservesFiniteLimitDiagrams_iff_op hBColim G
  have hQ : ∀ G : A ⟶ E, Q G ↔ Q' (SSet.opFunctor.map G) := fun _ ↦ Iff.rfl
  have hComp : ∀ G, P G → Q (F ≫ G) := fun _ hG ↦ SendsRelationsToLimits.comp r hFR hBColim hG
  exact categoricalEquivalences_restrictFunctors_of_opposite (E := E)
    (P := P) (P' := P') (Q := Q) (Q' := Q') F hP hQ hComp h' hEq

end

end HigherToposTheory.FiniteLimitColimit
