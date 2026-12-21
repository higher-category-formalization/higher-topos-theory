module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingStageComparison
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingBoundaryIdentification
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingWordGluing

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel.RelativeWordStages HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X Y : Type w} {E : EnrichedCategory V X} {D : EnrichedCategory V Y} {k : X → Y}
  (F : Over E D k) {a b : X} {S T : V} (i : S ⟶ T) (h : S ⟶ E.Hom a b)
  [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]

set_option backward.isDefEq.respectTransparency false

noncomputable section

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorRight K) :=
  preservesSmallestColimits_of_preservesColimits (tensorRight K)

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorLeft K) :=
  preservesSmallestColimits_of_preservesColimits (tensorLeft K)

variable [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  (allCofibrant : ∀ K : V, IsCofibrant K)
  (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom → Cofibration (P □ Q).hom)
  [Cofibration i]

include allCofibrant productCof in
omit [(weakEquivalences V).IsMonoidal] in
theorem evalBoundary_cofibration (x y : X) (n : ℕ) :
    Cofibration (evalBoundary i h (homStage i h x n) y).hom := by
  let e := boundaryIso i h x n y (wordFactors (a := a) (b := b) x n y) (fun _ _ => rfl)
  exact (cofibration_iff _).mpr (((cofibrations V).arrow_mk_iso_iff e).mpr
    ((cofibration_iff _).mp (wordBoundary_cofibration allCofibrant productCof i _ n)))

include allCofibrant productCof in
omit [(weakEquivalences V).IsMonoidal] [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)] in
theorem rightTensorCof {U W : V} (f : U ⟶ W) [Cofibration f] (K : V) :
    Cofibration (f ▷ K) := by
  apply (cofibration_iff _).mpr
  apply whiskerRight_mem_of_pushoutProduct
  exact (cofibration_iff _).mp (productCof (Arrow.mk f) (Arrow.mk (initial.to K))
    (show Cofibration f from inferInstance) (allCofibrant K))

variable (weakF : ∀ x y, WeakEquivalence (F.map x y))

omit [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)] [(weakEquivalences V).IsMonoidal] [Cofibration i] in
private theorem faceSquare (s : Stage (letters i h)) (y : X) :
    IsPushout (((letters i h).inclusion.app s.B).app y)
      (((letters i h).restricted.map s.boundary).app y)
      (s.prefixFace.app y) (s.lastFace.app y) :=
  (ev y).map_isPushout (IsPushout.of_hasPushout ((letters i h).inclusion.app s.B)
    ((letters i h).restricted.map s.boundary))

omit [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)] [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)] in
private theorem tensorWeak {A A' B B' K : V} (f : A ⟶ A') (g : B ⟶ B')
    (hf : WeakEquivalence f) (hg : WeakEquivalence g) :
    WeakEquivalence ((f ▷ K) ⊗ₘ g) := by
  rw [weakEquivalence_iff] at hf hg ⊢
  exact (weakEquivalences V).tensorHom_mem _ _ ((weakEquivalences V).whiskerRight_mem _ hf _) hg

omit [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)] [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal] [Cofibration i] in
private theorem faceMap {s : Stage (letters i h)} {t : Stage (letters i (h ≫ F.map a b))}
    (g : s.B ⟶ (restrict F).obj t.B) (K : V) (y : X) :
    ((letter E a b K).map g ≫ (compareLetter (a := a) (b := b) F K).app t.B).app y =
      (g.app a ▷ K) ⊗ₘ F.map b y := by
  change ((g.app a ▷ K) ▷ E.Hom b y) ≫ _ = _
  rw [tensorHom_def]
  rfl

include allCofibrant productCof weakF in
theorem stageWeak (x : X) (n : ℕ) :
    (∀ y, WeakEquivalence ((homComparison F i h x n).B.app y)) ∧
    (∀ y, WeakEquivalence ((homComparison F i h x n).W.app y)) ∧
    (∀ y, WeakEquivalence ((homComparison F i h x n).P.app y)) := by
  induction n with
  | zero =>
    refine ⟨fun y => ?_, fun y => weakF x y, fun y => weakF x y⟩
    have e := initialIsInitial.isInitialObj (ev (E := E) y) _
    have e' := initialIsInitial.isInitialObj (ev (E := D) (k y)) _
    have : IsIso ((homComparison F i h x 0).B.app y) := isIso_of_isInitial e e' _
    infer_instance
  | succ n ih =>
    let s := homStage i h x n
    let t := homStage i (h ≫ F.map a b) (k x) n
    let g := homComparison F i h x n
    have hw (y : X) : WeakEquivalence (g.nextW.app y) := by
      erw [show g.nextW.app y = (g.W.app a ▷ T) ⊗ₘ F.map b y from by
        change (((g.W.app a ▷ T) ▷ E.Hom b y) ≫ _) = _
        rw [tensorHom_def]
        rfl]
      exact tensorWeak _ _ (ih.2.1 a) (weakF b y)
    have hb (y : X) : WeakEquivalence (g.nextB.app y) := by
      let G := restrict F
      let full := (compareLetters F i h).full
      let restricted := (compareLetters F i h).restricted
      let α := (letters i h).restricted.map g.B ≫ restricted.app t.B
      let β := (letters i h).restricted.map g.W ≫ restricted.app t.W
      let γ := (letters i h).full.map g.B ≫ full.app t.B
      have hα : WeakEquivalence (α.app y) := by
        erw [faceMap F i h g.B S y]
        exact tensorWeak _ _ (ih.1 a) (weakF b y)
      have hβ : WeakEquivalence (β.app y) := by
        change WeakEquivalence (((g.W.app a ▷ S) ▷ E.Hom b y) ≫
          ((t.W.obj (k a) ⊗ S) ◁ F.map b y))
        erw [← tensorHom_def]
        exact tensorWeak _ _ (ih.2.1 a) (weakF b y)
      have hγ : WeakEquivalence (γ.app y) := by
        erw [faceMap F i h g.B T y]
        exact tensorWeak _ _ (ih.1 a) (weakF b y)
      have hs : Cofibration (s.boundary.app a) :=
        evalBoundary_cofibration i h allCofibrant productCof x a n
      have ht : Cofibration (t.boundary.app (k a)) :=
        evalBoundary_cofibration i (h ≫ F.map a b) allCofibrant productCof (k x) (k a) n
      have hs' : Cofibration (s.boundary.app a ▷ S) := rightTensorCof allCofibrant productCof _ _
      have ht' : Cofibration (t.boundary.app (k a) ▷ S) := rightTensorCof allCofibrant productCof _ _
      have : Cofibration (((letters i h).restricted.map s.boundary).app y) :=
        rightTensorCof allCofibrant productCof (s.boundary.app a ▷ S) (E.Hom b y)
      have : Cofibration (((letters i (h ≫ F.map a b)).restricted.map t.boundary).app (k y)) :=
        rightTensorCof allCofibrant productCof (t.boundary.app (k a) ▷ S) (D.Hom (k b) (k y))
      refine WalkingWordGluing.compare (faceSquare i h s y).flip
        (faceSquare i (h ≫ F.map a b) t (k y)).flip
        (α.app y) (β.app y) (γ.app y) (g.nextB.app y) ?_ ?_ ?_ ?_ allCofibrant
      · have eq : (letters i h).restricted.map s.boundary ≫ β =
          α ≫ G.map ((letters i (h ≫ F.map a b)).restricted.map t.boundary) := by
          dsimp only [α, β]
          erw [← Functor.map_comp_assoc, g.boundary, Functor.map_comp_assoc,
            Category.assoc]
          exact congrArg (((letters i h).restricted.map g.B) ≫ ·)
            (restricted.naturality t.boundary)
        exact congrArg (fun f : (letters i h).restricted.obj s.B ⟶
          G.obj ((letters i (h ≫ F.map a b)).restricted.obj t.W) => f.app y) eq
      · have eq : (letters i h).inclusion.app s.B ≫ γ =
          α ≫ G.map ((letters i (h ≫ F.map a b)).inclusion.app t.B) := by
          dsimp only [α, γ]
          rw [← (letters i h).inclusion.naturality_assoc, (compareLetters F i h).incl,
            Category.assoc]
        exact congrArg (fun f : (letters i h).restricted.obj s.B ⟶
          G.obj ((letters i (h ≫ F.map a b)).full.obj t.B) => f.app y) eq
      · simpa only [comp_app, β, restrict, Category.assoc] using congrArg (fun f : (letters i h).restricted.obj s.W ⟶ G.obj t.nextBoundaryObj =>
          f.app y) g.last_nextB
      · simpa only [comp_app, γ, restrict, Category.assoc] using congrArg (fun f : (letters i h).full.obj s.B ⟶ G.obj t.nextBoundaryObj =>
          f.app y) g.prefix_nextB
    refine ⟨hb, hw, fun y => ?_⟩
    have := hb y
    have := hw y
    have := ih.2.2 y
    have : Cofibration (s.next.boundary.app y) :=
      evalBoundary_cofibration i h allCofibrant productCof x y (n + 1)
    have : Cofibration (t.next.boundary.app (k y)) :=
      evalBoundary_cofibration i (h ≫ F.map a b) allCofibrant productCof (k x) (k y) (n + 1)
    have p : IsPushout (s.next.boundary.app y) (s.next.reduce.app y)
        (s.next.word.app y) (s.next.old.app y) := homStage_square i h x y n
    have q : IsPushout (t.next.boundary.app (k y)) (t.next.reduce.app (k y))
        (t.next.word.app (k y)) (t.next.old.app (k y)) :=
      homStage_square i (h ≫ F.map a b) (k x) (k y) n
    refine WalkingWordGluing.compare p q
      (g.nextB.app y) (g.nextW.app y) (g.P.app y) (g.nextP.app y) ?_ ?_ ?_ ?_ allCofibrant
    · exact congrArg (fun f : s.next.B ⟶ (restrict F).obj t.next.W => f.app y) g.nextBoundary
    · exact congrArg (fun f : s.next.B ⟶ (restrict F).obj t.P => f.app y) g.nextReduce
    · exact congrArg (fun f : s.next.W ⟶ (restrict F).obj t.next.P => f.app y) g.nextWord_nextP
    · exact congrArg (fun f : s.P ⟶ (restrict F).obj t.next.P => f.app y) g.nextOld_nextP

variable [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}]

include allCofibrant productCof weakF in
/-- The actual sequential hom comparison is a weak equivalence. Lift the indexing
category to the size at which filtered-colimit stability is given. -/
theorem rowComparison_weak (x y : X) : WeakEquivalence ((rowComparison F i h x).app y) := by
  let e := (ULiftHomULiftCategory.equiv.{w,w} ℕ).symm
  have : IsFiltered (ULiftHom.{w} (ULift.{w} ℕ)) := IsFiltered.of_equivalence e.symm
  let A := representable E x
  let A' := representable D (k x)
  let D₁ := diagram (L := letters i h) A
  let D₂ := diagram (L := letters i (h ≫ F.map a b)) A'
  let c₁ := (ev y).mapCocone (colimit.cocone D₁)
  let c₂ := (ev (k y)).mapCocone (colimit.cocone D₂)
  let η : D₁ ⋙ ev y ⟶ D₂ ⋙ ev (k y) :=
    Functor.whiskerRight (compareDiagram (compareLetters F i h) (oldMap F x)) (ev y)
  refine (weakEquivalence_iff _).mpr (IsStableUnderColimitsOfShape.condition
    (J := ULiftHom.{w} (ULift.{w} ℕ)) (W := weakEquivalences V) _ _
    (c₁.whisker e.functor) (c₂.whisker e.functor)
    ((isColimitOfPreserves (ev y) (colimit.isColimit D₁)).whiskerEquivalence e)
    ((isColimitOfPreserves (ev (k y)) (colimit.isColimit D₂)).whiskerEquivalence e)
    (e.functor.whiskerLeft η) (fun n => (weakEquivalence_iff _).mp
      ((stageWeak F i h allCofibrant productCof weakF x (e.functor.obj n)).2.2 y))
    ((rowComparison F i h x).app y) ?_)
  intro n
  exact congrArg (fun f : (stage (L := letters i h) A (e.functor.obj n)).P ⟶
    (restrict F).obj (row i (h ≫ F.map a b) (k x)) => f.app y)
    (leg_compareResult (compareLetters F i h) (oldMap F x) (e.functor.obj n))

end

end HigherToposTheory.EnrichedModel.WalkingRightModule
