module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter1.WeakExponentialMappingPullback
public import HigherToposTheory.Chapter4.WeakExponentialLimit.Comparison
public import HigherToposTheory.Chapter4.OrdinaryNerveCocones

/-!
# Model diagrams in HTT Proposition A.3.6.15

The input retains the three ordinary functors, the constant target, and all
three natural transformations of the evaluation. The model criterion uses
the literal mapping pullback of A.3.6.10 for the standard diagonal.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w s

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {A : Type u} [PartialOrder A] {M : Type v} [Category.{w} M]

/-- The three diagrams and the original three arrows of each evaluation span. -/
structure ModelDiagram (A : Type u) [PartialOrder A] (M : Type v) [Category.{w} M] where
  X : M
  Y : A ⥤ M
  Z : Aᵒᵖ ⥤ M
  P : Index A ⥤ M
  fst : P ⟶ first ⋙ Z
  snd : P ⟶ second ⋙ Y
  eval : P ⟶ (Functor.const (Index A)).obj X

/-- The original index with its greatest element removed. -/
abbrev BelowTop (A : Type u) [PartialOrder A] [OrderTop A] := {a : A // a ≠ ⊤}

/-- Inclusion of the original vertices other than the greatest element. -/
@[expose] def belowTopInclusion [OrderTop A] : BelowTop A ⥤ A :=
  (show Monotone (Subtype.val : BelowTop A → A) from fun _ _ h ↦ h).functor

variable (d : ModelDiagram A M)

/-- The supplied evaluation diagram, as a cocone with the original apex. -/
@[expose] def ModelDiagram.evaluationCocone : Cocone d.P :=
  ⟨d.X, d.eval⟩

set_option backward.isDefEq.respectTransparency false in
/-- The supplied cocone obtained by evaluating `Y` at the greatest element. -/
def ModelDiagram.yCocone [OrderTop A] : Cocone (belowTopInclusion ⋙ d.Y) where
  pt := d.Y.obj ⊤
  ι :=
    { app := fun a ↦ d.Y.map (homOfLE (le_top : a.val ≤ ⊤))
      naturality := by
        intro a a' f
        let i : a.val ⟶ a'.val := homOfLE (leOfHom f)
        let j : a'.val ⟶ (⊤ : A) := homOfLE le_top
        let k : a.val ⟶ (⊤ : A) := homOfLE le_top
        change d.Y.map i ≫ d.Y.map j = d.Y.map k ≫ 𝟙 _
        exact (d.Y.map_comp i j).symm.trans
          ((congrArg d.Y.map (Subsingleton.elim (i ≫ j) k)).trans (Category.comp_id _).symm) }

set_option backward.isDefEq.respectTransparency false in
/-- The supplied cone obtained by evaluating `Z` at the greatest element. -/
def ModelDiagram.zCone [OrderTop A] : Cone (belowTopInclusion.op ⋙ d.Z) where
  pt := d.Z.obj (op ⊤)
  π :=
    { app := fun a ↦ d.Z.map ((homOfLE (le_top : a.unop.val ≤ ⊤)).op)
      naturality := by
        intro a a' f
        let i : op a.unop.val ⟶ op a'.unop.val := (homOfLE (leOfHom f.unop)).op
        let j : op (⊤ : A) ⟶ op a.unop.val := (homOfLE le_top).op
        let k : op (⊤ : A) ⟶ op a'.unop.val := (homOfLE le_top).op
        change 𝟙 _ ≫ d.Z.map k = d.Z.map j ≫ d.Z.map i
        exact (Category.id_comp _).trans
          ((congrArg d.Z.map (Subsingleton.elim k (j ≫ i))).trans (d.Z.map_comp j i)) }

variable [ModelCategory M]

local notation "Q[" M "]" => MorphismProperty.Q (weakEquivalences M)

/-- A model cocone exhibits a homotopy colimit when its comparison from
a projectively cofibrant weak replacement is a weak equivalence. -/
def ModelIsHomotopyColimit {J : Type u} [SmallCategory J] [HasColimitsOfShape J M]
    {F : J ⥤ M} (c : Cocone F) : Prop :=
  ∃ (R : J ⥤ M) (r : R ⟶ F), ProjectivelyCofibrant R ∧ diagramWeakEquivalences J M r ∧
    WeakEquivalence (colimit.desc R ((Cocone.precompose r).obj c))

/-- HTT A.3.6.1 on the given three arrows. The homotopy-product lift is
taken through the actual object of the span. -/
def ModelWeakExponential {P Z Y X : M} (p : P ⟶ Z) (q : P ⟶ Y) (e : P ⟶ X) : Prop :=
  ∃ h : IsLimit (BinaryFan.mk ((Q[M]).map p) ((Q[M]).map q)),
    ∀ ⦃W V : M⦄ (a : V ⟶ W) (b : V ⟶ Y), PresentsHomotopyProduct a b →
      Function.Bijective (fun f : (Q[M]).obj W ⟶ (Q[M]).obj Z ↦
        BinaryFan.IsLimit.lift h ((Q[M]).map a ≫ f) ((Q[M]).map b) ≫ (Q[M]).map e)

/-- The model hypotheses on the original diagrams. The multiplication
condition is the poset-diagram condition of A.3.6.5 used in A.3.6.10. -/
structure ModelHypotheses [OrderTop A] [IsLocallyPresentable.{s} M]
    [HasColimitsOfShape (BelowTop A) M] : Prop where
  generators : ∃ (I G : MorphismProperty M), IsSmall.{s} I ∧ IsSmall.{s} G ∧
    I.rlp = trivialFibrations M ∧ G.rlp = fibrations M
  product : ∀ a, PresentsHomotopyProduct (d.fst.app a) (d.snd.app a)
  weakExponential : ∀ a : A, ModelWeakExponential
    (d.fst.app (diagonal a)) (d.snd.app (diagonal a)) (d.eval.app (diagonal a))
  multiplication : ∀ Y : M, IsFibrant Y →
    MultiplicationPreservesHomotopyColimits.{s, w, v} Y
  colimit : ModelIsHomotopyColimit d.yCocone

/-- Standardness of a transported diagonal, stated using the original
product projection and evaluation. -/
structure StandardDiagonal (a : A) : Prop where
  xFibrant : IsFibrant d.X
  yFibrant : IsFibrant (d.Y.obj a)
  zFibrant : IsFibrant (d.Z.obj (op a))
  projection : trivialFibrations M (prod.lift (d.fst.app (diagonal a)) (d.snd.app (diagonal a)))

/-- The exact standard span with the labels and morphisms of the input. -/
def ModelDiagram.standardSpan (a : A) (h : StandardDiagonal d a) :
    StandardWeakExponentialSpan d.X (d.Y.obj a) (d.Z.obj (op a)) where
  P := d.P.obj (diagonal a)
  projection := prod.lift (d.fst.app (diagonal a)) (d.snd.app (diagonal a))
  evaluation := d.eval.app (diagonal a)
  fibrantX := h.xFibrant
  fibrantY := h.yFibrant
  fibrantZ := h.zFibrant
  trivialProjection := h.projection

/-- The diagonal weak exponential gives the weak-exponential test for the
same standard span. -/
theorem ModelDiagram.standardSpan_isWeakExponential (a : A) (h : StandardDiagonal d a)
    (hw : ModelWeakExponential (d.fst.app (diagonal a)) (d.snd.app (diagonal a))
      (d.eval.app (diagonal a))) : (d.standardSpan a h).IsWeakExponential := by
  obtain ⟨hp, hweak⟩ := hw
  intro W V l r hr
  have he (f : (Q[M]).obj W ⟶ (Q[M]).obj (d.Z.obj (op a))) :
      (d.standardSpan a h).localizedEvaluation l r f =
        BinaryFan.IsLimit.lift hp ((Q[M]).map l ≫ f) ((Q[M]).map r) ≫ (Q[M]).map (d.eval.app (diagonal a)) := by
    apply StandardWeakExponentialSpan.localizedEvaluation_of_lift
    · rw [← (Q[M]).map_comp]
      change _ ≫ (Q[M]).map (prod.lift (d.fst.app (diagonal a)) (d.snd.app (diagonal a)) ≫ prod.fst) = _
      rw [prod.lift_fst]
      exact BinaryFan.IsLimit.lift_fst hp _ _
    · rw [← (Q[M]).map_comp]
      change _ ≫ (Q[M]).map (prod.lift (d.fst.app (diagonal a)) (d.snd.app (diagonal a)) ≫ prod.snd) = _
      rw [prod.lift_snd]
      exact BinaryFan.IsLimit.lift_snd hp _ _
  rw [funext he]
  exact hweak l r hr

/-- The reviewed A.3.6.10 criterion on the literal pullback of the standard
diagonal, retaining the given homotopy-product representative. -/
theorem ModelDiagram.diagonal_mappingPullback
    [OrderTop A] [IsLocallyPresentable.{s} M] [HasColimitsOfShape (BelowTop A) M]
    [EnrichedOrdinaryCategory SSet.{s} M]
    (H : ModelHypotheses.{u,v,w,s} d) (a : A) (h : StandardDiagonal d a)
    (T : SimplicialTensorCotensor (C := M)) (hT : T.IsModelCompatible)
    {W V : M} [IsCofibrant W] [IsCofibrant V] (q : V ⟶ W ⨯ d.Y.obj a)
    (hq : PresentsHomotopyProduct (q ≫ prod.fst) (q ≫ prod.snd)) :
    HasSimplicialHomotopyInverse ((d.standardSpan a h).mappingPullbackComparison T q) := by
  obtain ⟨I, G, hSmallI, hSmallG, hI, hG⟩ := H.generators
  let := hSmallI
  let := hSmallG
  exact ((d.standardSpan a h).isWeakExponential_iff_mappingPullback I G hI hG T hT
    (H.multiplication _ h.yFibrant)).1 (d.standardSpan_isWeakExponential a h (H.weakExponential a)) q hq

end

end HigherToposTheory.WeakExponentialLimit
