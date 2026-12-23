module

public import HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
public import HigherToposTheory.Chapter3.EquivalentCartesianFibrations
public import HigherToposTheory.Chapter5.FixedShapeLimitCompletion
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter3.CartesianClassifierLimitSections
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter5.FixedShapeLimitCompletion
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback

/-!
# Cartesian sections over a colimit cone

Let `p : E ⟶ S` be a Cartesian fibration of ∞-categories that preserves `K`-colimits, let
`ψ : S ⟶ Cat_∞ᵒᵖ` classify `p`, and let `q : K^▷ ⟶ S` be a colimit cone. By
[HTT Proposition 3.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=232), April 9, 2017,
the cone `q ≫ ψ` is a colimit cone exactly when the restriction from the Cartesian sections of `p`
over `K^▷` to those over `K` is an equivalence. We compare this with descent. The cones in `E` over
`q` that are colimit cones and Cartesian on `K` restrict to the Cartesian sections over `K` by a
trivial Kan fibration, since a colimit cone is determined by its base. So the restriction of
Cartesian sections is an equivalence exactly when these cones are the Cartesian ones.

This is the step (3) ⇔ (4) in the proof of
[HTT Theorem 6.1.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566), for an arbitrary
Cartesian fibration. The codomain fibration is treated in `Chapter6/UniversalColimitsClassifier`.

## Main declarations

* `CartesianSectionDescent.isColimitDiagram_comp_classifier`: if the cones over `q` that are
  Cartesian on `K` are colimit cones exactly when they are Cartesian, then `ψ` preserves the
  colimit `q`.
* `CartesianSectionDescent.isCartesianEdge_of_isColimitDiagram_comp_classifier`: if `ψ` preserves
  the colimit `q` and Cartesian cones over `q` are colimit cones, then the colimit cones over `q`
  that are Cartesian on `K` are Cartesian.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (lift fst snd lift_fst lift_snd lift_fst_assoc)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace CartesianSectionDescent

open MarkedSSet

section Sections

private theorem functionSpaceVertexEquiv_symm_app {A T X : SSet.{u}} (G : T ⟶ (ihom A).obj X)
    (t : T _⦋0⦌) : (SSet.functionSpaceVertexEquiv A X).symm (G.app (op ⦋0⦌) t) =
      lift (𝟙 A) (SSet.const t) ≫ uncurry G := by
  apply (SSet.functionSpaceVertexEquiv A X).injective
  apply SSet.yonedaEquiv.symm.injective
  simp only [SSet.functionSpaceVertexEquiv, Equiv.apply_symm_apply, Equiv.trans_apply,
    curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry',
    ← curry_natural_left, CartesianMonoidalCategory.rightUnitor_hom,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc,
    Equiv.symm_apply_apply]
  rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
  congr 1

variable {A B T E S : SSet.{u}} {p : E ⟶ S} (hp : IsCartesianFibration p) (b : B ⟶ S)

/-- The Cartesian sections of `p` over `b`: maps `B ⟶ E` over `S` with Cartesian values. -/
private abbrev sections : SSet.{u} :=
  (flatMapOver (sharpDiagram b) (MarkedSSetOver.mk (natural p hp) p) : SSet.{u})

variable (B) in
/-- The maps `B ⟶ E` with Cartesian values. -/
private abbrev cartesianMaps : ((ihom B).obj E).Subcomplex :=
  ihomSubcomplex (sharp.obj B) (natural p hp)

private def toCartesianMaps : sections hp b ⟶ (cartesianMaps B hp : SSet.{u}) :=
  (flatMapOver (sharpDiagram b) (MarkedSSetOver.mk (natural p hp) p)).ι

private instance : Mono (toCartesianMaps hp b) :=
  inferInstanceAs (Mono (flatMapOver (sharpDiagram b) (MarkedSSetOver.mk (natural p hp) p)).ι)

private def sectionsι : sections hp b ⟶ (ihom B).obj E :=
  toCartesianMaps hp b ≫ (cartesianMaps B hp).ι

private instance : Mono (sectionsι hp b) :=
  inferInstanceAs (Mono (toCartesianMaps hp b ≫ (cartesianMaps B hp).ι))

private theorem uncurry_sectionsι_comp :
    uncurry (sectionsι hp b) ≫ p = fst _ _ ≫ b := by
  have h := (range_le_flatMapOver_iff (X := sharpDiagram b)
    (Y := MarkedSSetOver.mk (natural p hp) p)
    (flatMapOver (sharpDiagram b) (MarkedSSetOver.mk (natural p hp) p)).ι).1 (by simp)
  exact h

private theorem isCartesianEdge_sectionsι (v : (sections hp b) _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ B) :
    IsCartesianEdge p (lift e (SSet.const v) ≫ uncurry (sectionsι hp b)) := by
  have h := ((flatMapOver (sharpDiagram b) (MarkedSSetOver.mk (natural p hp) p)).ι.app _ v).2
  have h' := (mem_ihomSubcomplex_iff _ _ _).1 h
    (c := lift e (stdSimplex.isTerminalObj₀.from _)) trivial
    ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hE : lift e (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
      uncurry (SSet.yonedaEquiv.symm ((sectionsι hp b).app _ v)) =
        lift e (SSet.const v) ≫ uncurry (sectionsι hp b) := by
    rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, ← Category.assoc,
      CartesianMonoidalCategory.lift_whiskerLeft, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  exact hE ▸ h'

private theorem range_le_cartesianMaps (t : T ⟶ (ihom B).obj E)
    (h₂ : ∀ (v : T _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ B),
      IsCartesianEdge p (lift e (SSet.const v) ≫ uncurry t)) :
    Subcomplex.range t ≤ cartesianMaps B hp := by
  have hm : IsMarkedTensorHom (sharp.obj B) (flat.obj T) (natural p hp) (uncurry t) := by
    intro c _ hc
    obtain ⟨v, hv⟩ := hc
    have hc' : lift (c ≫ fst _ _) (SSet.const v) = c := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst]
      · rw [lift_snd]; exact hv
    exact hc' ▸ h₂ v (c ≫ fst _ _)
  exact le_of_eq_of_le (congrArg Subcomplex.range (curry_uncurry t).symm)
    (range_curry_le_ihomSubcomplex (sharp.obj B) (natural p hp) (K := T) (uncurry t) hm)

private theorem exists_sections (t : T ⟶ (ihom B).obj E) (h₁ : uncurry t ≫ p = fst B T ≫ b)
    (h₂ : ∀ (v : T _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ B),
      IsCartesianEdge p (lift e (SSet.const v) ≫ uncurry t)) :
    ∃ s : T ⟶ sections hp b, s ≫ sectionsι hp b = t := by
  let g : T ⟶ (cartesianMaps B hp : SSet.{u}) := Subcomplex.lift t (range_le_cartesianMaps hp t h₂)
  have hg : g ≫ (cartesianMaps B hp).ι = t := Subcomplex.lift_ι _ _
  have hr : Subcomplex.range g ≤
      flatMapOver (sharpDiagram b) (MarkedSSetOver.mk (natural p hp) p) :=
    (range_le_flatMapOver_iff (X := sharpDiagram b)
      (Y := MarkedSSetOver.mk (natural p hp) p) g).2 ((congrArg (uncurry · ≫ p) hg).trans h₁)
  refine ⟨Subcomplex.lift g hr, ?_⟩
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (cartesianMaps B hp).ι) (Subcomplex.lift_ι g hr)).trans hg)

private abbrev sectionsRestriction (i : A ⟶ B) : sections hp b ⟶ sections hp (i ≫ b) :=
  flatMapOverPrecomp (sharpDiagramRestriction i b) (MarkedSSetOver.mk (natural p hp) p)

private theorem sectionsRestriction_ι (i : A ⟶ B) :
    sectionsRestriction hp b i ≫ sectionsι hp (i ≫ b) = sectionsι hp b ≫ (pre i).app E := by
  rfl

end Sections

section Restriction

private theorem functionSpaceVertexEquiv_eq_curry {A D : SSet.{u}} (f : A ⟶ D) :
    functionSpaceVertexEquiv A D f = SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ f)) := by
  rfl

private theorem const_functionSpaceVertexEquiv {T B X : SSet.{u}} (b : B ⟶ X) :
    (SSet.const (functionSpaceVertexEquiv B X b) : T ⟶ (ihom B).obj X) =
      curry (fst B T ≫ b) := by
  have h : (SSet.const (functionSpaceVertexEquiv B X b) : T ⟶ (ihom B).obj X) =
      stdSimplex.isTerminalObj₀.from T ≫ curry (fst B (Δ[0] : SSet.{u}) ≫ b) := by
    rw [functionSpaceVertexEquiv_eq_curry, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from T),
      ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [h, ← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private theorem comp_ihomMap_eq_const_iff {T B E X : SSet.{u}} {p : E ⟶ X} {b : B ⟶ X}
    (t : T ⟶ (ihom B).obj E) :
    t ≫ (ihom B).map p = SSet.const (functionSpaceVertexEquiv B X b) ↔
      uncurry t ≫ p = fst B T ≫ b := by
  rw [const_functionSpaceVertexEquiv, ← uncurry_natural_right, ← uncurry_injective.eq_iff,
    uncurry_curry]

private def cartesianObjects (B : SSet.{u}) {E X : SSet.{u}} (p : E ⟶ X) :
    ObjectProperty ((ihom B).obj E).HomotopyCategory :=
  fun x ↦ ∀ e : (Δ[1] : SSet.{u}) ⟶ B,
    IsCartesianEdge p (e ≫ (functionSpaceVertexEquiv B E).symm (HomotopyCategory.objEquiv x))

private theorem cartesianObjects_app_iff {T B E X : SSet.{u}} {p : E ⟶ X}
    (t : T ⟶ (ihom B).obj E) (v : T _⦋0⦌) :
    cartesianObjects B p (HomotopyCategory.mk (t.app (op ⦋0⦌) v)) ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ B, IsCartesianEdge p (lift e (SSet.const v) ≫ uncurry t) := by
  refine forall_congr' fun e ↦ ?_
  have h : e ≫ (functionSpaceVertexEquiv B E).symm (t.app (op ⦋0⦌) v) =
      lift e (SSet.const v) ≫ uncurry t := by
    rw [functionSpaceVertexEquiv_symm_app, ← Category.assoc,
      CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
  exact Iff.of_eq (congrArg (IsCartesianEdge p) h)

private theorem rlp_ihomMap {B E X : SSet.{u}} {p : E ⟶ X} (hp : categoricalFibrations p) :
    categoricalFibrations ((ihom B).map p) := by
  intro U V j hj
  have : Mono j := hj.1
  have hj' : categoricalAnodyneExtensions (B ◁ j) :=
    ⟨inferInstanceAs (Mono ((tensorLeft B).map j)), hj.2.whiskerLeft B⟩
  exact ((ihom.adjunction B).hasLiftingProperty_iff j p).1 (hp _ hj')

private theorem categoricalFibrations_of_comp_mono {A B C : SSet.{u}} {f : A ⟶ B} {m : B ⟶ C}
    [Mono m] (h : categoricalFibrations (f ≫ m)) : categoricalFibrations f := by
  intro U V j hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  have := h _ hj
  have sq' : CommSq a j (f ≫ m) (b ≫ m) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  refine ⟨⟨sq'.lift, sq'.fac_left, ?_⟩⟩
  rw [← cancel_mono m, Category.assoc, sq'.fac_right]

private theorem isPullback_point {M A C : SSet.{u}} (φ : M ⟶ A) [Mono φ] (w : A ⟶ C) (c : C _⦋0⦌)
    (h : φ ≫ w = SSet.const c)
    (hs : ∀ {T : SSet.{u}} (t : T ⟶ A), t ≫ w = SSet.const c → ∃ s : T ⟶ M, s ≫ φ = t) :
    IsPullback (stdSimplex.isTerminalObj₀.from M) φ (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) w := by
  refine ⟨⟨by rw [SSet.comp_const, h]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ (hs s.snd (by rw [← s.condition, SSet.comp_const])).choose)
    (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun s ↦ (hs s.snd (by rw [← s.condition, SSet.comp_const])).choose_spec)
    (fun s m _ hm ↦ ?_)⟩⟩
  rw [← cancel_mono φ, hm]
  exact (hs s.snd (by rw [← s.condition, SSet.comp_const])).choose_spec.symm

variable {K E X : SSet.{u}} [E.Quasicategory] [X.Quasicategory] {p : E ⟶ X}
  (hp : IsCartesianFibration p)

omit [E.Quasicategory] [X.Quasicategory] in
private theorem symm_app_comp {T B : SSet.{u}} {b : B ⟶ X} {t : T ⟶ (ihom B).obj E}
    (h : uncurry t ≫ p = fst B T ≫ b) (v : T _⦋0⦌) :
    (functionSpaceVertexEquiv B E).symm (t.app (op ⦋0⦌) v) ≫ p = b := by
  rw [functionSpaceVertexEquiv_symm_app, Category.assoc, h, lift_fst_assoc,
    Category.id_comp]

omit [E.Quasicategory] [X.Quasicategory] in
private theorem symm_app_pre {T A B : SSet.{u}} (i : A ⟶ B) (t : T ⟶ (ihom B).obj E)
    (v : T _⦋0⦌) :
    (functionSpaceVertexEquiv A E).symm ((t ≫ (pre i).app E).app (op ⦋0⦌) v) =
      i ≫ (functionSpaceVertexEquiv B E).symm (t.app (op ⦋0⦌) v) := by
  rw [Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
  rfl

omit [E.Quasicategory] [X.Quasicategory] in
private theorem cartesianObjects_isClosed
    (hiso : ∀ e e' : (Δ[1] : SSet.{u}) ⟶ E, AreHomotopic e e' →
      IsCartesianEdge p e → IsCartesianEdge p e') (B : SSet.{u}) :
    (cartesianObjects B p).IsClosedUnderIsomorphisms := by
  constructor
  intro x y i hx e
  have h : AreHomotopic ((functionSpaceVertexEquiv B E).symm (HomotopyCategory.objEquiv x))
      ((functionSpaceVertexEquiv B E).symm (HomotopyCategory.objEquiv y)) := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    unfold functionSpaceIsoClass
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Quotient.sound ⟨i⟩
  exact hiso _ _ (h.comp_left e) (hx e)

set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_sectionsRestriction
    (hiso : ∀ e e' : (Δ[1] : SSet.{u}) ⟶ E, AreHomotopic e e' →
      IsCartesianEdge p e → IsCartesianEdge p e')
    (hE : ∀ d : K ⟶ E, ∃ c : simplicialRightCone K ⟶ E,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hX : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hpres : ∀ c : simplicialRightCone K ⟶ E, IsColimitDiagram c → IsColimitDiagram (c ≫ p))
    {q : simplicialRightCone K ⟶ X} (hq : IsColimitDiagram q)
    (h₁ : ∀ β : simplicialRightCone K ⟶ E, β ≫ p = q →
      (∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsCartesianEdge p (e ≫ β)) → IsColimitDiagram β)
    (h₂ : ∀ β : simplicialRightCone K ⟶ E, β ≫ p = q → IsColimitDiagram β →
      (∀ e : (Δ[1] : SSet.{u}) ⟶ K,
        IsCartesianEdge p (e ≫ simplicialRightConeDiagram.app K ≫ β)) →
      ∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsCartesianEdge p (e ≫ β)) :
    categoricalEquivalences (sectionsRestriction hp q (simplicialRightConeDiagram.app K)) := by
  let i := simplicialRightConeDiagram.app K
  let πB := (ihom (simplicialRightCone K)).map p
  let πK := (ihom K).map p
  let : ((ihom (simplicialRightCone K)).obj E).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (simplicialRightCone K)).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj E).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (Δ[0] : SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 ⟨innerFibrations.of_isIso _⟩
  have hπ := hp.categoricalFibrations_of_arbitrary_base
  have hpO (x : ((ihom (simplicialRightCone K)).obj E) _⦋0⦌) :
      colimitConeObjects K E (HomotopyCategory.mk x) →
        colimitConeObjects K X (HomotopyCategory.mk (πB.app (op ⦋0⦌) x)) := by
    obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv (simplicialRightCone K) E).surjective x
    intro hx
    have hx' : IsColimitDiagram f :=
      ((functionSpaceVertexEquiv (simplicialRightCone K) E).symm_apply_apply f) ▸ hx
    have hy : (functionSpaceVertexEquiv (simplicialRightCone K) X).symm (πB.app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplicialRightCone K) E f)) = f ≫ p := by
      rw [Equiv.symm_apply_eq]
      exact functionSpaceVertexEquiv_post f p
    unfold colimitConeObjects
    exact (congrArg (IsColimitDiagram (K := K)) hy).mpr (hpres f hx')
  let CE := colimitCones K E
  let CX := colimitCones K X
  let pC : (CE : SSet.{u}) ⟶ (CX : SSet.{u}) := restrictFullSubcategory πB hpO
  have hpC : pC ≫ CX.ι = CE.ι ≫ πB := restrictFullSubcategory_ι _ _
  let rE := completeColimitRestriction K E
  let rX := completeColimitRestriction K X
  obtain ⟨-, -, -, -, hrE⟩ := exists_colimitCompletion hE
  obtain ⟨-, -, -, -, hrX⟩ := exists_colimitCompletion hX
  have hN : pC ≫ rX = rE ≫ πK := by
    change pC ≫ CX.ι ≫ (pre i).app X = (CE.ι ≫ (pre i).app E) ≫ πK
    rw [← Category.assoc, hpC, Category.assoc, Category.assoc]
    exact congrArg (CE.ι ≫ ·) ((pre i).naturality p)
  let P := cartesianObjects K p
  have : P.IsClosedUnderIsomorphisms := cartesianObjects_isClosed hiso K
  have : (colimitConeObjects K E).IsClosedUnderIsomorphisms := colimitConeObjects_isClosed
  have : (colimitConeObjects K X).IsClosedUnderIsomorphisms := colimitConeObjects_isClosed
  let U := fullSubcategory ((ihom K).obj E) P
  let a₁ := pullback.fst rE U.ι
  let a₂ := pullback.snd rE U.ι
  have ha₁ : categoricalFibrations a₁ :=
    categoricalFibrations.of_isPullback (IsPullback.of_hasPullback rE U.ι).flip
      (categoricalFibrations_fullSubcategory P P.prop_of_iso)
  have ha₂ : trivialKanFibrations a₂ :=
    trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback rE U.ι) hrE
  have hpCf : categoricalFibrations pC := by
    apply categoricalFibrations_of_comp_mono (m := CX.ι)
    rw [hpC]
    exact categoricalFibrations.comp_mem _ _
      (categoricalFibrations_fullSubcategory _ colimitConeObjects_isClosed.of_iso)
      (rlp_ihomMap hπ)
  have hqm : functionSpaceVertexEquiv (simplicialRightCone K) X q ∈ CX.obj (op ⦋0⦌) := by
    rw [mem_fullSubcategory_obj_zero]
    exact ((functionSpaceVertexEquiv (simplicialRightCone K) X).symm_apply_apply q).symm ▸ hq
  let qv : (CX : SSet.{u}) _⦋0⦌ := ⟨_, hqm⟩
  have hqv {T : SSet.{u}} : (SSet.const qv : T ⟶ (CX : SSet.{u})) ≫ CX.ι =
      SSet.const (functionSpaceVertexEquiv (simplicialRightCone K) X q) := SSet.const_comp _ _
  -- The restricted sections are the fiber of `U ⟶ Fun(K, X)` over `q|K`.
  let ιN := sectionsι hp (i ≫ q)
  have hNU : Subcomplex.range ιN ≤ U := range_le_fullSubcategory_of_vertices P _ fun v ↦
    (cartesianObjects_app_iff ιN v).2 (isCartesianEdge_sectionsι hp (i ≫ q) v)
  let n₀ : sections hp (i ≫ q) ⟶ (U : SSet.{u}) := Subcomplex.lift ιN hNU
  have hn₀ : n₀ ≫ U.ι = ιN := Subcomplex.lift_ι _ _
  have : Mono n₀ := by
    have : Mono (n₀ ≫ U.ι) := hn₀ ▸ inferInstanceAs (Mono (sectionsι hp (i ≫ q)))
    exact mono_of_mono n₀ U.ι
  have sqN : IsPullback (stdSimplex.isTerminalObj₀.from (sections hp (i ≫ q))) n₀
      (SSet.const (functionSpaceVertexEquiv K X (i ≫ q))) (U.ι ≫ πK) := by
    refine isPullback_point n₀ _ _ ?_ fun {T} t ht ↦ ?_
    · rw [← Category.assoc, hn₀]
      exact (comp_ihomMap_eq_const_iff ιN).2 (uncurry_sectionsι_comp hp (i ≫ q))
    · obtain ⟨s, hs⟩ := exists_sections hp (i ≫ q) (t ≫ U.ι)
        ((comp_ihomMap_eq_const_iff _).1 ((Category.assoc _ _ _).trans ht)) fun v ↦
          (cartesianObjects_app_iff (p := p) (t ≫ U.ι) v).1
            ((mem_fullSubcategory_obj_zero P _).1 (t.app (op ⦋0⦌) v).2)
      refine ⟨s, ?_⟩
      rw [← cancel_mono U.ι, Category.assoc, hn₀]
      exact hs
  -- All Cartesian sections over the colimit cone are the fiber of the colimit cones with
  -- Cartesian base over `q`.
  let ιM := sectionsι hp q
  have hMq (v : (sections hp q) _⦋0⦌) := symm_app_comp (uncurry_sectionsι_comp hp q) v
  have hMc (v : (sections hp q) _⦋0⦌) : cartesianObjects (simplicialRightCone K) p
      (HomotopyCategory.mk (ιM.app (op ⦋0⦌) v)) :=
    (cartesianObjects_app_iff ιM v).2 (isCartesianEdge_sectionsι hp q v)
  have hMC : Subcomplex.range ιM ≤ CE := range_le_fullSubcategory_of_vertices _ _ fun v ↦
    h₁ _ (hMq v) (hMc v)
  let mC : sections hp q ⟶ (CE : SSet.{u}) := Subcomplex.lift ιM hMC
  have hmC : mC ≫ CE.ι = ιM := Subcomplex.lift_ι _ _
  let R := sectionsRestriction hp q i
  have hR : R ≫ ιN = ιM ≫ (pre i).app E := sectionsRestriction_ι hp q i
  let m₀ : sections hp q ⟶ pullback rE U.ι := pullback.lift mC (R ≫ n₀) (by
    rw [Category.assoc, hn₀, hR, ← hmC, Category.assoc]
    rfl)
  have hm₁ : m₀ ≫ a₁ = mC := pullback.lift_fst _ _ _
  have hm₂ : m₀ ≫ a₂ = R ≫ n₀ := pullback.lift_snd _ _ _
  have : Mono m₀ := by
    have : Mono (m₀ ≫ a₁ ≫ CE.ι) := by
      rw [← Category.assoc, hm₁, hmC]
      exact inferInstanceAs (Mono (sectionsι hp q))
    exact mono_of_mono m₀ (a₁ ≫ CE.ι)
  have : Mono a₁ := inferInstanceAs (Mono (pullback.fst rE U.ι))
  have sqM : IsPullback (stdSimplex.isTerminalObj₀.from (sections hp q)) m₀
      (SSet.const qv) (a₁ ≫ pC) := by
    refine isPullback_point m₀ _ _ ?_ fun {T} t ht ↦ ?_
    · rw [← cancel_mono CX.ι, hqv, Category.assoc, Category.assoc, hpC, ← Category.assoc a₁,
        ← Category.assoc, ← Category.assoc, hm₁, hmC]
      exact (comp_ihomMap_eq_const_iff ιM).2 (uncurry_sectionsι_comp hp q)
    · let t' : T ⟶ (ihom (simplicialRightCone K)).obj E := (t ≫ a₁) ≫ CE.ι
      have ht' : uncurry t' ≫ p = fst _ T ≫ q := by
        rw [← comp_ihomMap_eq_const_iff, ← hqv, ← ht]
        change ((t ≫ a₁) ≫ CE.ι) ≫ πB = _
        rw [Category.assoc, ← hpC]
        simp only [Category.assoc]
      have hK : t' ≫ (pre i).app E = (t ≫ a₂) ≫ U.ι := by
        change ((t ≫ a₁) ≫ CE.ι) ≫ (pre i).app E = _
        rw [Category.assoc, Category.assoc, Category.assoc, ← pullback.condition]
        rfl
      obtain ⟨s, hs⟩ := exists_sections hp q t' ht' fun v ↦
        (cartesianObjects_app_iff (p := p) t' v).1 <| h₂ _ (symm_app_comp ht' v)
          ((mem_fullSubcategory_obj_zero _ _).1 ((t ≫ a₁).app (op ⦋0⦌) v).2) fun e ↦ by
            have h := (mem_fullSubcategory_obj_zero P _).1 ((t ≫ a₂).app (op ⦋0⦌) v).2 e
            have h' := symm_app_pre i t' v
            rw [hK] at h'
            exact h' ▸ h
      refine ⟨s, ?_⟩
      rw [← cancel_mono a₁, ← cancel_mono CE.ι, Category.assoc s, hm₁, Category.assoc, hmC]
      exact hs
  exact categoricalEquivalences_of_pullbackMap sqM sqN
    (categoricalFibrations_le_quasicategoryIsofibrations _
      (categoricalFibrations.comp_mem _ _ ha₁ hpCf))
    (categoricalFibrations_le_quasicategoryIsofibrations _
      (categoricalFibrations.comp_mem _ _ (categoricalFibrations_fullSubcategory P P.prop_of_iso)
        (rlp_ihomMap hπ)))
    (r := 𝟙 _) (p := rX) (q := a₂) (by
      rw [Category.id_comp, SSet.const_comp]
      exact congrArg SSet.const (functionSpaceVertexEquiv_pre i q))
    (by rw [Category.assoc, hN, ← Category.assoc, ← Category.assoc, pullback.condition])
    (categoricalEquivalences.id_mem _)
    (categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ hrX))
    (categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ ha₂))
    (stdSimplex.isTerminalObj₀.hom_ext _ _) hm₂.symm

omit [X.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
/-- If restriction of Cartesian sections is an equivalence, a colimit cone over `q` with
Cartesian base is Cartesian. -/
private theorem isCartesianEdge_of_sectionsRestriction
    (hiso : ∀ e e' : (Δ[1] : SSet.{u}) ⟶ E, AreHomotopic e e' →
      IsCartesianEdge p e → IsCartesianEdge p e')
    {q : simplicialRightCone K ⟶ X}
    (h₁ : ∀ β : simplicialRightCone K ⟶ E, β ≫ p = q →
      (∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsCartesianEdge p (e ≫ β)) → IsColimitDiagram β)
    (hR : categoricalEquivalences (sectionsRestriction hp q (simplicialRightConeDiagram.app K)))
    {α : simplicialRightCone K ⟶ E} (hαq : α ≫ p = q) (hα : IsColimitDiagram α)
    (hαK : ∀ e : (Δ[1] : SSet.{u}) ⟶ K,
      IsCartesianEdge p (e ≫ simplicialRightConeDiagram.app K ≫ α))
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K) : IsCartesianEdge p (e ≫ α) := by
  let i := simplicialRightConeDiagram.app K
  let R := sectionsRestriction hp q i
  let : ((ihom (simplicialRightCone K)).obj E).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj E).Quasicategory := functorSimplicialSet_quasicategory _ _
  -- The vertex of the restricted sections given by `α|K`.
  let a : K ⟶ E := i ≫ α
  let b : K ⟶ X := i ≫ q
  let t : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj E := SSet.const (functionSpaceVertexEquiv K E a)
  have ht : uncurry t = fst K _ ≫ a := by
    rw [show t = _ from const_functionSpaceVertexEquiv a, uncurry_curry]
  have hab : a ≫ p = b := (Category.assoc _ _ _).trans (congrArg (i ≫ ·) hαq)
  obtain ⟨s, hs⟩ := exists_sections hp b t (by rw [ht, Category.assoc, hab]) fun v e' ↦ by
    rw [ht, lift_fst_assoc]
    exact hαK e'
  let : (sections hp q).Quasicategory := quasicategory_flatMapOver_natural _ hp
  let : (sections hp b).Quasicategory := quasicategory_flatMapOver_natural _ hp
  obtain ⟨g, -, hg⟩ := (categoricalEquivalences_iff_exists_inverse R).1 hR
  have hg' : AreHomotopic (g ≫ R) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg
  let ιM := sectionsι hp q
  let v := SSet.yonedaEquiv (s ≫ g)
  let β := (functionSpaceVertexEquiv (simplicialRightCone K) E).symm (ιM.app (op ⦋0⦌) v)
  have hβq : β ≫ p = q := symm_app_comp (uncurry_sectionsι_comp hp q) v
  have hβc : ∀ e : (Δ[1] : SSet.{u}) ⟶ _, IsCartesianEdge p (e ≫ β) :=
    (cartesianObjects_app_iff ιM v).2 (isCartesianEdge_sectionsι hp q v)
  have hh : AreHomotopic ((s ≫ g ≫ R) ≫ sectionsι hp b) t := by
    have h := (hg'.comp_left s).comp_right (sectionsι hp b)
    rw [Category.comp_id, hs] at h
    exact h
  have hv : SSet.yonedaEquiv ((s ≫ g ≫ R) ≫ sectionsι hp b) =
      functionSpaceVertexEquiv K E (i ≫ β) := by
    have h : (s ≫ g ≫ R) ≫ sectionsι hp b = (s ≫ g) ≫ ιM ≫ (pre i).app E := by
      rw [Category.assoc, Category.assoc, Category.assoc]
      exact congrArg (s ≫ g ≫ ·) (sectionsRestriction_ι hp q i)
    rw [h, ← Equiv.symm_apply_eq, SSet.yonedaEquiv_comp]
    exact symm_app_pre i ιM v
  obtain ⟨iso⟩ : Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv ((s ≫ g ≫ R) ≫ sectionsι hp b)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv t)) :=
    hh.nonempty_iso_app (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  rw [hv, SSet.yonedaEquiv_const] at iso
  have hK : AreHomotopic (i ≫ β) (i ≫ α) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound ⟨iso⟩)
  have : Mono i := LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  obtain ⟨β', hβ', hββ'⟩ := exists_homotopic_extension i β hK
  have hβ'' := (isColimitDiagram_iff_of_areHomotopic hββ').1 (h₁ β hβq hβc)
  exact hiso _ _ ((hββ'.trans
    (areHomotopic_of_isColimitDiagram_same_base hβ'' hα hβ')).comp_left e) (hβc e)

end Restriction

section BaseChange

variable {A B T E S : SSet.{u}} {p : E ⟶ S} (hp : IsCartesianFibration p) (q : T ⟶ S)

include hp in
private theorem isCartesianFibration_snd : IsCartesianFibration (pullback.snd p q) :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p q) hp

/-- Cartesian sections of the pullback of `p` along `q` are Cartesian sections of `p`. -/
private theorem exists_sectionsBaseChange (b : B ⟶ T) :
    ∃ φ : sections (isCartesianFibration_snd hp q) b ⟶ sections hp (b ≫ q), IsIso φ ∧
      φ ≫ sectionsι hp (b ≫ q) = sectionsι (isCartesianFibration_snd hp q) b ≫
        (ihom B).map (pullback.fst p q) := by
  let hp' := isCartesianFibration_snd hp q
  let j := sectionsι hp' b
  let m := j ≫ (ihom B).map (pullback.fst p q)
  have hum : uncurry m = uncurry j ≫ pullback.fst p q := uncurry_natural_right _ _
  have hj : uncurry j ≫ pullback.snd p q = fst _ _ ≫ b := uncurry_sectionsι_comp hp' b
  have hedge (e : (Δ[1] : SSet.{u}) ⟶ pullback p q) :
      IsCartesianEdge (pullback.snd p q) e ↔ IsCartesianEdge p (e ≫ pullback.fst p q) :=
    IsCartesianFibration.isCartesianEdge_iff_of_isPullback hp (IsPullback.of_hasPullback p q) e
  obtain ⟨φ, hφ⟩ := exists_sections hp (b ≫ q) m
    (by rw [hum, Category.assoc, pullback.condition, ← Category.assoc, hj, Category.assoc])
    fun v e ↦ by
      rw [hum, ← Category.assoc]
      exact (hedge _).1 (isCartesianEdge_sectionsι hp' b v e)
  have : Mono m := by
    refine ⟨fun {Z} g h hgh ↦ ?_⟩
    rw [← cancel_mono j]
    apply uncurry_injective
    apply pullback.hom_ext
    · have h' : uncurry (g ≫ m) = uncurry (h ≫ m) := congrArg uncurry hgh
      have hl (x : Z ⟶ sections hp' b) :
          uncurry (x ≫ j) ≫ pullback.fst p q = uncurry (x ≫ m) := by
        rw [← uncurry_natural_right, Category.assoc]
      exact (hl g).trans (h'.trans (hl h).symm)
    · rw [uncurry_natural_left, uncurry_natural_left, Category.assoc, Category.assoc, hj,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  let k := sectionsι hp (b ≫ q)
  let l : B ⊗ sections hp (b ≫ q) ⟶ pullback p q := pullback.lift (uncurry k) (fst _ _ ≫ b)
    (by rw [Category.assoc]; exact uncurry_sectionsι_comp hp (b ≫ q))
  obtain ⟨s, hs⟩ := exists_sections hp' b (curry l)
    (by rw [uncurry_curry]; exact pullback.lift_snd _ _ _) fun v e ↦ by
      rw [uncurry_curry, hedge, Category.assoc]
      exact (congrArg (fun x ↦ IsCartesianEdge p (_ ≫ x)) (pullback.lift_fst _ _ _)).mpr
        (isCartesianEdge_sectionsι hp (b ≫ q) v e)
  have hsm : s ≫ m = k := by
    change s ≫ j ≫ _ = k
    rw [← Category.assoc, hs, ← curry_natural_right]
    exact (congrArg curry (pullback.lift_fst _ _ _)).trans (curry_uncurry _)
  refine ⟨φ, ⟨s, ?_, ?_⟩, hφ⟩
  · rw [← cancel_mono m, Category.assoc, hsm, Category.id_comp]
    exact hφ
  · rw [← cancel_mono k, Category.assoc, Category.id_comp]
    exact (congrArg (s ≫ ·) hφ).trans hsm

private theorem categoricalEquivalences_sectionsRestriction_baseChange (i : A ⟶ B) (b : B ⟶ T) :
    categoricalEquivalences (sectionsRestriction (isCartesianFibration_snd hp q) b i) ↔
      categoricalEquivalences (sectionsRestriction hp (b ≫ q) i) := by
  obtain ⟨φ, _, hφ⟩ := exists_sectionsBaseChange hp q b
  obtain ⟨ψ, _, hψ⟩ := exists_sectionsBaseChange hp q (i ≫ b)
  have h : φ ≫ sectionsRestriction hp (b ≫ q) i =
      sectionsRestriction (isCartesianFibration_snd hp q) b i ≫ ψ := by
    have h' : (φ ≫ sectionsRestriction hp (b ≫ q) i) ≫ sectionsι hp (i ≫ b ≫ q) =
        (sectionsRestriction (isCartesianFibration_snd hp q) b i ≫ ψ) ≫
          sectionsι hp ((i ≫ b) ≫ q) := by
      let hp' := isCartesianFibration_snd hp q
      have h₁ : sectionsRestriction hp' b i ≫ sectionsι hp' (i ≫ b) =
        sectionsι hp' b ≫ (pre i).app _ := sectionsRestriction_ι hp' b i
      calc _ = φ ≫ sectionsι hp (b ≫ q) ≫ (pre i).app E := rfl
        _ = (sectionsι hp' b ≫ (ihom B).map (pullback.fst p q)) ≫ (pre i).app E :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pre i).app E) hφ)
        _ = sectionsι hp' b ≫ (pre i).app _ ≫ (ihom A).map (pullback.fst p q) :=
          (Category.assoc _ _ _).trans
            (congrArg (sectionsι hp' b ≫ ·) ((pre i).naturality (pullback.fst p q)))
        _ = sectionsRestriction hp' b i ≫ sectionsι hp' (i ≫ b) ≫
            (ihom A).map (pullback.fst p q) :=
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans
            (Category.assoc _ _ _))
        _ = _ := (congrArg (sectionsRestriction hp' b i ≫ ·) hψ.symm).trans
          (Category.assoc _ _ _).symm
    exact (cancel_mono (sectionsι hp ((i ≫ b) ≫ q))).1 h'
  rw [← categoricalEquivalences.cancel_right_of_respectsIso _ ψ, ← h,
    categoricalEquivalences.cancel_left_of_respectsIso φ]

end BaseChange

section Classifier

variable {K E S : SSet.{u + 1}} {p : E ⟶ S} (hp : IsCartesianFibration p)

private theorem cartesianFibrationClassifiedBy_natural (P : S ⟶ catInfinity.{u}.op)
    (h : CartesianFibrationsEquivalent p (pullback.snd ambientUniversalProjection.{u}.hom
      (P ≫ catInfinity.oppositeIso.hom))) :
    CartesianFibrationClassifiedBy (MarkedSSetOver.mk (natural p hp) p) P := by
  let W := cartesianClassifierPullback P
  let w : W.left.obj ⟶ S := W.hom.hom
  have hW : markedAnodyne.rlp ((sharpHomEquiv W.left S).symm w) := cartesianClassifierPullback_rlp P
  obtain ⟨hw, hm⟩ := (rlp_markedAnodyne_toSharp_iff W.left w).1 hW
  let : PreservesLimits MarkedSSet.forget.{u + 1} :=
    MarkedSSet.flatAdjunction.rightAdjoint_preservesLimits
  have sq := (IsPullback.of_hasPullback ambientMarkedUniversalProjection.{u}.hom
    (sharp.map (P ≫ catInfinity.oppositeIso.hom))).map MarkedSSet.forget
  let e : pullback ambientUniversalProjection.{u}.hom (P ≫ catInfinity.oppositeIso.hom) ≅
      W.left.obj := sq.isoPullback.symm
  have he : e.hom ≫ w = pullback.snd _ _ := sq.isoPullback_inv_snd
  obtain ⟨f, hf, hfe, hfc⟩ := h.trans (.of_iso e he)
  have hfm := ((cartesianFibrationEquivalence_tfae hp hw f hf hfe).out 1 3).1 hfc
  let g : MarkedSSetOver.mk (natural w hw) w ⟶ W :=
    Over.homMk ⟨𝟙 _, fun {e} he ↦ (Category.comp_id e).symm ▸ (hm e).2 he⟩
      (MarkedSSet.hom_ext (Category.id_comp _))
  let g' : W ⟶ MarkedSSetOver.mk (natural w hw) w :=
    Over.homMk ⟨𝟙 _, fun {e} he ↦ (Category.comp_id e).symm ▸ (hm e).1 he⟩
      (MarkedSSet.hom_ext (Category.id_comp _))
  have : IsIso g := ⟨g', by
    apply Over.OverMorphism.ext; apply MarkedSSet.hom_ext; exact Category.comp_id _, by
    apply Over.OverMorphism.ext; apply MarkedSSet.hom_ext; exact Category.comp_id _⟩
  exact .trans _ _ _ (.rel _ _ ⟨_, hfm⟩) (.rel _ _ ⟨g, isCartesianEquivalence_of_isIso g⟩)

private theorem isCartesianFibration_ambient :
    IsCartesianFibration ambientUniversalProjection.{u}.hom :=
  ((rlp_markedAnodyne_toSharp_iff ambientMarkedUniversalProjection.{u}.left
    ambientMarkedUniversalProjection.{u}.hom.hom).1
      rlp_markedAnodyne_ambientMarkedUniversalProjection).1

private theorem isColimitDiagram_comp_iso {K X Y : SSet.{u}} (e : X ≅ Y)
    (f : simplicialRightCone K ⟶ X) : IsColimitDiagram (f ≫ e.hom) ↔ IsColimitDiagram f := by
  refine (isColimitDiagram_iff_isLimitDiagram_opposite (K := K) _).trans
    (Iff.trans ?_ (isColimitDiagram_iff_isLimitDiagram_opposite (K := K) f).symm)
  have h : oppositeCoconeDiagram (K := K) (f ≫ e.hom) =
      oppositeCoconeDiagram (K := K) f ≫ (opFunctor.mapIso e).hom :=
    oppositeCoconeDiagram_postcomp (K := K) f e.hom
  rw [h]
  exact isLimitDiagram_comp_iso_iff _ _

/-- HTT Proposition 3.3.3.1 for a diagram in the base of a classified Cartesian fibration. -/
private theorem isColimitDiagram_classifier_iff {ψ : S ⟶ ambientOppositeCatInfinity.{u}}
    (hψ : CartesianFibrationsEquivalent p (pullback.snd ambientUniversalProjection.{u}.hom ψ))
    (q : simplicialRightCone K ⟶ S) :
    IsColimitDiagram (q ≫ ψ) ↔ categoricalEquivalences
      (sectionsRestriction hp q (simplicialRightConeDiagram.app K)) := by
  let P : simplicialRightCone K ⟶ catInfinity.{u}.op := q ≫ ψ ≫ catInfinity.oppositeIso.inv
  have hP : P ≫ catInfinity.oppositeIso.hom = q ≫ ψ := by
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let hp' := isCartesianFibration_snd hp q
  have sq := (IsPullback.of_hasPullback (pullback.snd ambientUniversalProjection.{u}.hom ψ)
    q).paste_horiz (IsPullback.of_hasPullback ambientUniversalProjection.{u}.hom ψ)
  rw [← hP] at sq
  have h : CartesianFibrationsEquivalent (pullback.snd p q)
      (pullback.snd ambientUniversalProjection.{u}.hom (P ≫ catInfinity.oppositeIso.hom)) :=
    (hψ.pullback_snd hp (isCartesianFibration_snd isCartesianFibration_ambient ψ) q).trans
      (.of_iso sq.isoPullback sq.isoPullback_hom_snd)
  have h' := categoricalEquivalences_sectionsRestriction_baseChange hp q
    (simplicialRightConeDiagram.app K) (𝟙 _)
  rw [Category.id_comp] at h'
  exact (iff_of_eq (congrArg (IsColimitDiagram (K := K)) hP.symm)).trans
    ((isColimitDiagram_comp_iso catInfinity.oppositeIso P).trans
      ((isColimitDiagram_iff_cartesianSectionRestriction P _
        (rlp_markedAnodyne_naturalHom hp')
        (cartesianFibrationClassifiedBy_natural hp' P h)).trans h'))

variable [E.Quasicategory] [S.Quasicategory]

include hp in
/-- Let `ψ` classify a Cartesian fibration `p : E ⟶ S` that preserves `K`-colimits, and let `q` be
a colimit cone in `S`. If every cone in `E` over `q` that is Cartesian on `K` is a colimit cone
exactly when it is Cartesian (hypotheses `h₁` and `h₂`), then `ψ` preserves the colimit `q`. -/
theorem isColimitDiagram_comp_classifier {ψ : S ⟶ ambientOppositeCatInfinity.{u}}
    (hψ : CartesianFibrationsEquivalent p (pullback.snd ambientUniversalProjection.{u}.hom ψ))
    (hiso : ∀ e e' : (Δ[1] : SSet.{u + 1}) ⟶ E, AreHomotopic e e' →
      IsCartesianEdge p e → IsCartesianEdge p e')
    (hE : ∀ d : K ⟶ E, ∃ c : simplicialRightCone K ⟶ E,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hS : ∀ d : K ⟶ S, ∃ c : simplicialRightCone K ⟶ S,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hpres : ∀ c : simplicialRightCone K ⟶ E, IsColimitDiagram c → IsColimitDiagram (c ≫ p))
    {q : simplicialRightCone K ⟶ S} (hq : IsColimitDiagram q)
    (h₁ : ∀ β : simplicialRightCone K ⟶ E, β ≫ p = q →
      (∀ e : (Δ[1] : SSet.{u + 1}) ⟶ _, IsCartesianEdge p (e ≫ β)) → IsColimitDiagram β)
    (h₂ : ∀ β : simplicialRightCone K ⟶ E, β ≫ p = q → IsColimitDiagram β →
      (∀ e : (Δ[1] : SSet.{u + 1}) ⟶ K,
        IsCartesianEdge p (e ≫ simplicialRightConeDiagram.app K ≫ β)) →
      ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ _, IsCartesianEdge p (e ≫ β)) :
    IsColimitDiagram (q ≫ ψ) :=
  (isColimitDiagram_classifier_iff hp hψ q).2
    (categoricalEquivalences_sectionsRestriction hp hiso hE hS hpres hq h₁ h₂)

include hp in
omit [S.Quasicategory] in
/-- A converse of `isColimitDiagram_comp_classifier`: if `ψ` classifies the Cartesian fibration
`p` and carries `q` to a colimit cone, and if every Cartesian cone over `q` is a colimit cone,
then every colimit cone `α` over `q` that is Cartesian on `K` is Cartesian. -/
theorem isCartesianEdge_of_isColimitDiagram_comp_classifier
    {ψ : S ⟶ ambientOppositeCatInfinity.{u}}
    (hψ : CartesianFibrationsEquivalent p (pullback.snd ambientUniversalProjection.{u}.hom ψ))
    (hiso : ∀ e e' : (Δ[1] : SSet.{u + 1}) ⟶ E, AreHomotopic e e' →
      IsCartesianEdge p e → IsCartesianEdge p e')
    {q : simplicialRightCone K ⟶ S} (hq : IsColimitDiagram (q ≫ ψ))
    (h₁ : ∀ β : simplicialRightCone K ⟶ E, β ≫ p = q →
      (∀ e : (Δ[1] : SSet.{u + 1}) ⟶ _, IsCartesianEdge p (e ≫ β)) → IsColimitDiagram β)
    {α : simplicialRightCone K ⟶ E} (hαq : α ≫ p = q) (hα : IsColimitDiagram α)
    (hαK : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ K,
      IsCartesianEdge p (e ≫ simplicialRightConeDiagram.app K ≫ α))
    (e : (Δ[1] : SSet.{u + 1}) ⟶ simplicialRightCone K) : IsCartesianEdge p (e ≫ α) :=
  isCartesianEdge_of_sectionsRestriction hp hiso h₁
    ((isColimitDiagram_classifier_iff hp hψ q).1 hq) hαq hα hαK e

end Classifier

end CartesianSectionDescent

end

end HigherToposTheory
