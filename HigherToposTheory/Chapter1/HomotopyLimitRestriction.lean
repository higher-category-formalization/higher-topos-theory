module

public import HigherToposTheory.Chapter1.DiagramModelStructures
public import Mathlib.CategoryTheory.Category.GaloisConnection

public import HigherToposTheory.Chapter1.PerfectModelRecognition
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Limits.Final

/-!
# Homotopy limits and lower retractions

[HTT Lemma A.3.6.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=919),
April 9, 2017, printed p. 901. The homotopy-limit predicate uses the
weak replacement of §A.2.8 and retains the supplied cone.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

namespace HigherToposTheory

universe u v w z

noncomputable section

variable {J : Type u} [Category.{v} J] {A : Type w} [Category.{z} A] [ModelCategory A]

/-- Injective fibrancy is the injective lifting property of the map to the
constant terminal diagram. -/
@[expose] def IsInjectivelyFibrant (F : J ⥤ A) : Prop :=
  injectiveFibrations J A ((Functor.isTerminalConst J terminalIsTerminal).from F)

/-- An objectwise weak equivalence from the original diagram to an injectively
fibrant diagram, as in HTT §A.2.8. -/
structure InjectiveFibrantReplacement (F : J ⥤ A) where
  diagram : J ⥤ A
  hom : F ⟶ diagram
  weakEquivalence : diagramWeakEquivalences J A hom
  fibrant : IsInjectivelyFibrant diagram

/-- The comparison of the supplied cone with the ordinary limit of a replacement. -/
@[expose] def InjectiveFibrantReplacement.comparison {F : J ⥤ A} (R : InjectiveFibrantReplacement F)
    (c : Cone F) [HasLimit R.diagram] : c.pt ⟶ limit R.diagram :=
  limit.lift _ ((Cone.postcompose R.hom).obj c)

/-- A supplied cone exhibits a homotopy limit if its comparison into the limit
of some weak replacement is a weak equivalence (HTT §A.2.8). -/
@[expose] def IsHomotopyLimit [HasLimitsOfShape J A] {F : J ⥤ A} (c : Cone F) : Prop :=
  ∃ R : InjectiveFibrantReplacement F, WeakEquivalence (R.comparison c)

private theorem isInjectivelyFibrant_iff [ModelCategory (J ⥤ A)]
    (hfib : fibrations (J ⥤ A) = injectiveFibrations J A) (F : J ⥤ A) :
    IsInjectivelyFibrant F ↔ IsFibrant F := by
  rw [isFibrant_iff_of_isTerminal _ (Functor.isTerminalConst J terminalIsTerminal),
    fibration_iff, hfib]
  rfl

section Replacements

variable {K : Type u} [SmallCategory K] [IsLocallyPresentable.{u} A]
  {I G : MorphismProperty A} [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations A) (hG : G.rlp = fibrations A)

include hI hG

/-- The mounted injective model structure gives a replacement by factoring the
map to the terminal diagram. -/
theorem exists_injectiveFibrantReplacement (F : K ⥤ A) :
    Nonempty (InjectiveFibrantReplacement F) := by
  obtain ⟨M, _, _, _, _, _, hweak, hfib, _⟩ :=
    exists_injectiveDiagramModelCategory K A I G hI hG
  let := M
  let d := factorizationData (trivialCofibrations (K ⥤ A)) (fibrations (K ⥤ A))
    (terminal.from F)
  exact ⟨⟨d.Z, d.i, hweak ▸ d.hi.2,
    (isInjectivelyFibrant_iff hfib d.Z).2 ((fibration_iff _).2 (by
      rw [Subsingleton.elim (terminal.from d.Z) d.p]
      exact d.hp))⟩⟩

/-- The weak equivalence test for the original cone is independent of its
injectively fibrant replacement. -/
theorem isHomotopyLimit_iff_of_injectiveReplacement [HasLimitsOfShape K A]
    {F : K ⥤ A} (c : Cone F) (R : InjectiveFibrantReplacement F) :
    IsHomotopyLimit c ↔ WeakEquivalence (R.comparison c) := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨M, _, _, _, _, hcof, hweak, hfib, _⟩ :=
      exists_injectiveDiagramModelCategory K A I G hI hG
    let := M
    have adj : IsQuillenAdjunction (constLimAdj (J := K) (C := A)) := by
      constructor
      · intro X Y f hf
        rw [hcof]
        exact fun _ ↦ hf
      · intro X Y f hf
        change cofibrations (K ⥤ A) _ ∧ weakEquivalences (K ⥤ A) _
        rw [hcof, hweak]
        exact ⟨fun _ ↦ hf.1, fun _ ↦ hf.2⟩
    let d := factorizationData (trivialCofibrations (K ⥤ A)) (fibrations (K ⥤ A))
      (terminal.from F)
    have hd : IsFibrant d.Z := (fibration_iff _).2 (by
      rw [Subsingleton.elim (terminal.from d.Z) d.p]
      exact d.hp)
    have : WeakEquivalence d.i := (weakEquivalence_iff _).2 d.hi.2
    have compare (T : InjectiveFibrantReplacement F) :
        WeakEquivalence (limit.lift d.Z ((Cone.postcompose d.i).obj c)) ↔
          WeakEquivalence (T.comparison c) := by
      have : IsFibrant T.diagram := (isInjectivelyFibrant_iff hfib _).1 T.fibrant
      have : HasLiftingProperty d.i (terminal.from T.diagram) :=
        hasLiftingProperty_of_wfs _ _ d.hi (mem_fibrations _)
      let sq : CommSq T.hom d.i (terminal.from T.diagram) (terminal.from d.Z) :=
        ⟨Subsingleton.elim _ _⟩
      have : WeakEquivalence T.hom := (weakEquivalence_iff _).2 (hweak ▸ T.weakEquivalence)
      have : WeakEquivalence sq.lift := weakEquivalence_of_precomp_of_fac sq.fac_left
      have : WeakEquivalence (limMap sq.lift) := adj.map_fibrant_weakEquivalence sq.lift
      have eq : limit.lift d.Z ((Cone.postcompose d.i).obj c) ≫ limMap sq.lift =
          T.comparison c := by
        apply limit.hom_ext
        intro j
        simp only [Category.assoc, limMap_π, limit.lift_π_assoc,
          InjectiveFibrantReplacement.comparison, limit.lift_π, Cone.postcompose_obj_π,
          NatTrans.comp_app]
        rw [← NatTrans.comp_app, sq.fac_left]
      rw [← eq, weakEquivalence_postcomp_iff]
    exact (compare R).1 ((compare S).2 hS)
  · exact fun h ↦ ⟨R, h⟩

end Replacements

section Restriction

/-- Restriction along the right member of the induced diagram adjunction
preserves injective fibrations, since its left adjoint preserves pointwise
trivial cofibrations. -/
theorem injectiveFibrations_whiskerLeft_of_adjunction {D : Type u} [Category.{v} D]
    {E : Type*} [Category* E] {L : D ⥤ E} {R : E ⥤ D} (adj : L ⊣ R)
    {F H : E ⥤ A} {p : F ⟶ H} (hp : injectiveFibrations E A p) :
    injectiveFibrations D A (Functor.whiskerLeft L p) := by
  intro X Y f hf
  apply ((adj.whiskerLeft A).hasLiftingProperty_iff f p).1
  exact hp (Functor.whiskerLeft R f) ⟨fun j ↦ hf.1 (R.obj j), fun j ↦ hf.2 (R.obj j)⟩

/-- Reindexing a supplied homotopy limit cone along an equivalence preserves
its apex and restricts its original legs. -/
theorem IsHomotopyLimit.whiskerEquivalence {D : Type*} [Category* D]
    [HasLimitsOfShape J A] [HasLimitsOfShape D A] {F : J ⥤ A} {c : Cone F}
    (h : IsHomotopyLimit c) (e : D ≌ J) : IsHomotopyLimit (c.whisker e.functor) := by
  obtain ⟨R, hR⟩ := h
  let : e.functor.IsEquivalence := e.isEquivalence_functor
  let T : InjectiveFibrantReplacement (e.functor ⋙ F) :=
    { diagram := e.functor ⋙ R.diagram
      hom := Functor.whiskerLeft e.functor R.hom
      weakEquivalence := fun d ↦ R.weakEquivalence (e.functor.obj d)
      fibrant := by
        change injectiveFibrations D A (Functor.whiskerLeft e.functor
          ((Functor.isTerminalConst J terminalIsTerminal).from R.diagram))
        exact injectiveFibrations_whiskerLeft_of_adjunction e.toAdjunction R.fibrant }
  have hc : T.comparison (c.whisker e.functor) =
      R.comparison c ≫ limit.pre R.diagram e.functor := by
    apply limit.hom_ext
    intro d
    simp only [InjectiveFibrantReplacement.comparison, limit.lift_π, Category.assoc]
    change c.π.app (e.functor.obj d) ≫ R.hom.app (e.functor.obj d) =
      limit.lift R.diagram ((Cone.postcompose R.hom).obj c) ≫
        limit.pre R.diagram e.functor ≫ limit.π (e.functor ⋙ R.diagram) d
    rw [limit.pre_π, limit.lift_π]
    rfl
  exact ⟨T, by rw [hc]; infer_instance⟩

/-- Restrict an injectively fibrant replacement along a left adjoint on the
indexing categories. Its map is the literal restriction of the original map. -/
@[expose] def InjectiveFibrantReplacement.whisker {D : Type u} [Category.{v} D]
    {E : Type*} [Category* E] {L : D ⥤ E} {R : E ⥤ D} (adj : L ⊣ R)
    {F : E ⥤ A} (T : InjectiveFibrantReplacement F) : InjectiveFibrantReplacement (L ⋙ F) where
  diagram := L ⋙ T.diagram
  hom := Functor.whiskerLeft L T.hom
  weakEquivalence j := T.weakEquivalence (L.obj j)
  fibrant := by
    change injectiveFibrations D A (Functor.whiskerLeft L
      ((Functor.isTerminalConst E terminalIsTerminal).from T.diagram))
    exact injectiveFibrations_whiskerLeft_of_adjunction adj T.fibrant

/-- On the original supplied cone, the map into the restricted replacement's
limit is the original comparison followed by the ordinary restriction map. -/
theorem InjectiveFibrantReplacement.comparison_whisker {D : Type u} [Category.{v} D]
    {E : Type*} [Category* E] {L : D ⥤ E} {R : E ⥤ D} (adj : L ⊣ R)
    {F : E ⥤ A} (T : InjectiveFibrantReplacement F) (c : Cone F)
    [HasLimitsOfShape D A] [HasLimitsOfShape E A] :
    (T.whisker adj).comparison (c.whisker L) =
      T.comparison c ≫ limit.pre T.diagram L := by
  apply limit.hom_ext
  intro j
  simp [InjectiveFibrantReplacement.comparison, InjectiveFibrantReplacement.whisker]
  exact limit.lift_π ((Cone.postcompose (Functor.whiskerLeft L T.hom)).obj (c.whisker L)) j

variable {B₀ B : Type u} [PartialOrder B₀] [PartialOrder B]
  (i : B₀ ↪o B) (r : B →o B₀)

/-- A monotone retraction below the identity gives the adjunction i ⊣ r. -/
def lowerRetractionAdjunction (hretract : ∀ a, r (i a) = a) (hlower : ∀ b, i (r b) ≤ b) :
    i.monotone.functor ⊣ r.toFunctor :=
  GaloisConnection.adjunction (l := i) (u := r) fun a b ↦
    ⟨fun h ↦ hretract a ▸ r.monotone h, fun h ↦ (i.monotone h).trans (hlower b)⟩

variable [IsLocallyPresentable.{u} A]
  {I G : MorphismProperty A} [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations A) (hG : G.rlp = fibrations A)
  (hretract : ∀ a, r (i a) = a) (hlower : ∀ b, i (r b) ≤ b)

include hI hG hretract hlower

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma A.3.6.12**, in its supplied-cone form. The required small
limits and injective model structures come from the combinatorial hypotheses. -/
theorem isHomotopyLimit_whisker_iff_of_lowerRetraction {F : B ⥤ A} (c : Cone F) :
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := A)
    IsHomotopyLimit c ↔ IsHomotopyLimit (c.whisker i.monotone.functor) := by
  let := hasLimitsOfSize_of_isLocallyPresentable (C := A)
  let adj := lowerRetractionAdjunction i r hretract hlower
  let : i.monotone.functor.IsLeftAdjoint := ⟨_, ⟨adj⟩⟩
  obtain ⟨T⟩ := exists_injectiveFibrantReplacement hI hG F
  rw [isHomotopyLimit_iff_of_injectiveReplacement hI hG c T,
    isHomotopyLimit_iff_of_injectiveReplacement hI hG _ (T.whisker adj),
    T.comparison_whisker adj, weakEquivalence_postcomp_iff]

/-- **HTT Lemma A.3.6.12** for the supplied map into the original ordinary
limit. The restricted map is its composite with the canonical comparison. -/
theorem isHomotopyLimit_limitMap_iff_of_lowerRetraction {F : B ⥤ A} {X : A} :
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := A)
    ∀ α : X ⟶ limit F,
      IsHomotopyLimit ((limit.cone F).extend α) ↔
        IsHomotopyLimit ((limit.cone (i.monotone.functor ⋙ F)).extend
          (α ≫ limit.pre F i.monotone.functor)) := by
  let := hasLimitsOfSize_of_isLocallyPresentable (C := A)
  intro α
  have eq : ((limit.cone F).extend α).whisker i.monotone.functor =
      (limit.cone (i.monotone.functor ⋙ F)).extend (α ≫ limit.pre F i.monotone.functor) := by
    change Cone.mk X _ = Cone.mk X _
    congr 1
    ext j
    simp [Category.assoc]
  rw [← eq]
  exact isHomotopyLimit_whisker_iff_of_lowerRetraction i r hI hG hretract hlower _

end Restriction

end

end HigherToposTheory
