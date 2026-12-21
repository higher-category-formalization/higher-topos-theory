module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingHomStages

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.RelativeWordStages

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X : Type w} {E : EnrichedCategory V X}
  {a b : X} {S T : V} (i : S ⟶ T) (h : S ⟶ E.Hom a b)
  [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]

set_option backward.isDefEq.respectTransparency false

noncomputable abbrev evalBoundary (s : Stage (letters i h)) (y : X) : Arrow V :=
  Arrow.mk ((ev y).map s.boundary)

noncomputable def appendFunctor (A : V) : Arrow V ⥤ Arrow V where
  obj P := HigherToposTheory.EnrichedModel.appendHom P A
  map f := HigherToposTheory.EnrichedModel.appendHomMap f (𝟙 A)
  map_id P := by ext <;> simp [HigherToposTheory.EnrichedModel.appendHomMap, HigherToposTheory.EnrichedModel.appendHom]
  map_comp f g := by ext <;> simp [HigherToposTheory.EnrichedModel.appendHomMap, HigherToposTheory.EnrichedModel.appendHom]

variable {i h} (s : Stage (letters i h)) (y : X)

/-- The evaluated boundary is the pushout-product, whiskered by the final old hom.
This comparison identifies the actual two face inclusions. -/
noncomputable def evalNextBoundaryIso :
    evalBoundary i h s.next y ≅ appendHom (evalBoundary i h s a □ Arrow.mk i) (E.Hom b y) := by
  let p := (ev y).map_isPushout
    (IsPushout.of_hasPushout ((letters i h).inclusion.app s.B)
      ((letters i h).restricted.map s.boundary))
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor V) (evalBoundary i h s a).hom i
  let q := (tensorRight (E.Hom b y)).map_isPushout sq.isPushout.flip
  let e := p.isoIsPushout _ _ q
  have hp : (ev y).map s.prefixFace ≫ e.hom = sq.inr ▷ E.Hom b y :=
    IsPushout.inl_isoIsPushout_hom _ _ p q
  have hl : (ev y).map s.lastFace ≫ e.hom = sq.inl ▷ E.Hom b y :=
    IsPushout.inr_isoIsPushout_hom _ _ p q
  refine Arrow.isoMk e (Iso.refl _) ?_
  apply p.hom_ext
  · erw [reassoc_of% hp]
    change (sq.inr ▷ E.Hom b y) ≫ (sq.ι ▷ E.Hom b y) =
      (ev y).map s.prefixFace ≫ (ev y).map s.nextBoundary ≫ 𝟙 _
    erw [← comp_whiskerRight, sq.inr_ι, Category.comp_id, ← Functor.map_comp,
      s.prefixFace_nextBoundary]
    rfl
  · erw [reassoc_of% hl]
    change (sq.inl ▷ E.Hom b y) ≫ (sq.ι ▷ E.Hom b y) =
      (ev y).map s.lastFace ≫ (ev y).map s.nextBoundary ≫ 𝟙 _
    erw [← comp_whiskerRight, sq.inl_ι, Category.comp_id, ← Functor.map_comp,
      s.lastFace_nextBoundary]
    rfl

variable (i h)

/-- Fix the start and end hom factors, using the old hom from `b` to `a` at
each internal position. -/
def wordFactors (x : X) : ℕ → X → ℕ → V
  | 0, y, _ => E.Hom x y
  | n + 1, y, k => if k = n + 1 then E.Hom b y else wordFactors x n a k

/-- Match the evaluated boundary with the earlier tensor word construction.
Only old factors through the current length need to agree. -/
noncomputable def boundaryIso (x : X) :
    ∀ (n : ℕ) (y : X) (A : ℕ → V),
      (∀ k ≤ n, wordFactors (E := E) (a := a) (b := b) x n y k = A k) →
      (evalBoundary i h (homStage i h x n) y ≅ wordBoundary i A n)
  | 0, y, A, hA => by
    let ih := initialIsInitial.isInitialObj (ev (E := E) y) _
    have eq : E.Hom x y = A 0 := hA 0 (Nat.le_refl _)
    refine Arrow.isoMk (ih.uniqueUpToIso initialIsInitial) (eqToIso eq) ?_
    exact ih.hom_ext _ _
  | n + 1, y, A, hA => by
    have hPrefix (k : ℕ) (hk : k ≤ n) :
        wordFactors (E := E) (a := a) (b := b) x n a k = A k := by
      simpa [wordFactors, Nat.ne_of_lt (Nat.lt_succ_of_le hk)] using
        hA k (Nat.le_succ_of_le hk)
    have hLast : E.Hom b y = A (n + 1) := by
      simpa [wordFactors] using hA (n + 1) (Nat.le_refl _)
    let e := boundaryIso x n a A hPrefix
    let ep := (Arrow.pushoutProduct.flip.obj (Arrow.mk i)).mapIso e
    exact evalNextBoundaryIso (homStage i h x n) y ≪≫
      (appendFunctor (E.Hom b y)).mapIso ep ≪≫ eqToIso (congrArg (appendHom _) hLast)

end HigherToposTheory.EnrichedModel.WalkingRightModule
