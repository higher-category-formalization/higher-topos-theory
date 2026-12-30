module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingArrow
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # Connected gluings in the two-object enriched presentation

At fixed named vertices Y,X the surviving mapping object of HTT 1.2.14.3
is Hom(Y,X). When that object is built one cell at a time, the actual two-object
enriched categories glue along the same boundary maps. Test targets here are
arbitrary: it is compatibility of the enriched legs, not a chosen bipointing
of the target, which identifies their endpoint images. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.WalkingArrow

namespace HigherToposTheory.WalkingCellPresentation
universe o v u z
variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasInitial V]
  [∀ A : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft A)]
  [∀ A : V, PreservesColimit (Functor.empty.{0} V) (tensorRight A)]

/-- The formula defining the Book's walkingArrowMap, without any additional
model-structure or general enriched-colimit dependency. -/
noncomputable abbrev onParameter {A B : V} (f : A ⟶ B) :
    EnrichedFunctor V (Obj.{o} A) (Obj.{o} B) :=
  desc A (.source : Obj B) .target f

variable {Z : Type z} [EnrichedCategory V Z]

private abbrev Code (K : V) (Z : Type z) [EnrichedCategory V Z] :=
  Σ a : Z × Z, K ⟶ (a.1 ⟶[V] a.2)

private noncomputable def codeEquiv (K : V) : EnrichedFunctor V (Obj.{o} K) Z ≃ Code K Z where
  toFun F := ⟨(F.obj .source, F.obj .target), F.map .source .target⟩
  invFun p := desc K p.1.1 p.1.2 p.2
  left_inv F := HigherToposTheory.EnrichedModel.WalkingArrow.ext K rfl rfl (Category.comp_id _)
  right_inv := by rintro ⟨⟨x,y⟩,f⟩; rfl

private def pre {A B : V} (f : A ⟶ B) (c : Code B Z) : Code A Z :=
  ⟨c.1, f ≫ c.2⟩

omit [HasInitial V] [∀ A : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft A)]
    [∀ A : V, PreservesColimit (Functor.empty.{0} V) (tensorRight A)] in
private theorem pre_glue {S A B P : V} {i : S ⟶ A} {j : S ⟶ B}
    {l : A ⟶ P} {r : B ⟶ P} (h : IsPushout i j l r)
    (a : Code A Z) (b : Code B Z) (hab : pre i a = pre j b) :
    ∃! c : Code P Z, pre l c = a ∧ pre r c = b := by
  obtain ⟨ab,u⟩ := a
  obtain ⟨cd,v⟩ := b
  obtain rfl : ab = cd := (Sigma.mk.inj hab).1
  have w : i ≫ u = j ≫ v := eq_of_heq (Sigma.mk.inj hab).2
  refine ⟨⟨ab, h.desc u v w⟩, ⟨?_, ?_⟩, ?_⟩
  · exact congrArg (Sigma.mk ab) (h.inl_desc u v w)
  · exact congrArg (Sigma.mk ab) (h.inr_desc u v w)
  · rintro ⟨e,f⟩ ⟨hl,hr⟩
    obtain rfl : e = ab := (Sigma.mk.inj hl).1
    apply congrArg (Sigma.mk e)
    apply h.hom_ext
    · exact (eq_of_heq (Sigma.mk.inj hl).2).trans (h.inl_desc u v w).symm
    · exact (eq_of_heq (Sigma.mk.inj hr).2).trans (h.inr_desc u v w).symm

/-- The square of enriched maps on the four actual parameters commutes. -/
theorem map_square {S A B P : V} {i : S ⟶ A} {j : S ⟶ B}
    {l : A ⟶ P} {r : B ⟶ P} (h : i ≫ l = j ≫ r) :
    EnrichedFunctor.comp V (onParameter.{o} i) (onParameter l) =
      EnrichedFunctor.comp V (onParameter j) (onParameter r) := by
  apply (codeEquiv.{o} S).injective
  exact congrArg (Sigma.mk (Obj.source, Obj.target)) h

/-- In arbitrary enriched targets, without assuming their images of either
endpoint equal beforehand, a commuting pair extends uniquely as enriched
functors on the walking category of the actual pushout P. -/
theorem universal {S A B P : V} {i : S ⟶ A} {j : S ⟶ B}
    {l : A ⟶ P} {r : B ⟶ P} (h : IsPushout i j l r)
    (a : EnrichedFunctor V (Obj.{o} A) Z) (b : EnrichedFunctor V (Obj.{o} B) Z)
    (c : EnrichedFunctor.comp V (onParameter i) a = EnrichedFunctor.comp V (onParameter j) b) :
    ∃! f : EnrichedFunctor V (Obj.{o} P) Z,
      EnrichedFunctor.comp V (onParameter l) f = a ∧
        EnrichedFunctor.comp V (onParameter r) f = b := by
  have hc : pre i (codeEquiv.{o} A a) = pre j (codeEquiv.{o} B b) := congrArg (codeEquiv.{o} S) c
  obtain ⟨d, ⟨dl,dr⟩, un⟩ := pre_glue h (codeEquiv.{o} A a) (codeEquiv.{o} B b) hc
  refine ⟨(codeEquiv.{o} P).symm d, ⟨?_,?_⟩, ?_⟩
  · apply (codeEquiv.{o} A).injective
    change pre l ((codeEquiv.{o} P) ((codeEquiv.{o} P).symm d)) = _
    simpa only [Equiv.apply_symm_apply] using dl
  · apply (codeEquiv.{o} B).injective
    change pre r ((codeEquiv.{o} P) ((codeEquiv.{o} P).symm d)) = _
    simpa only [Equiv.apply_symm_apply] using dr
  · rintro g ⟨gl,gr⟩
    apply (codeEquiv.{o} P).injective
    rw [Equiv.apply_symm_apply]
    exact un _ ⟨congrArg (codeEquiv.{o} A) gl, congrArg (codeEquiv.{o} B) gr⟩

/-- Recover the original parameter pushout even when it is tested only on
walking targets. The enriched filler need not be supplied as bipointed: one
of its triangles forces its endpoint pair to be (source,target). -/
theorem reflects {S A B P : V} {i : S ⟶ A} {j : S ⟶ B}
    {l : A ⟶ P} {r : B ⟶ P}
    (hs : EnrichedFunctor.comp V (onParameter.{o} i) (onParameter l) =
      EnrichedFunctor.comp V (onParameter j) (onParameter r))
    (fill : ∀ (T : V) (u : A ⟶ T) (v : B ⟶ T), i ≫ u = j ≫ v →
      ∃! f : EnrichedFunctor V (Obj.{o} P) (Obj.{o} T),
        EnrichedFunctor.comp V (onParameter l) f = onParameter u ∧
        EnrichedFunctor.comp V (onParameter r) f = onParameter v) : IsPushout i j l r := by
  have w : i ≫ l = j ≫ r :=
    eq_of_heq (Sigma.mk.inj (congrArg (codeEquiv.{o} S) hs)).2
  have base (T : V) (u : A ⟶ T) (v : B ⟶ T) (c : i ≫ u = j ≫ v) :
      ∃! m : P ⟶ T, l ≫ m = u ∧ r ≫ m = v := by
    obtain ⟨F, ⟨hL,hR⟩, hu⟩ := fill T u v c
    have hl : pre l (codeEquiv.{o} P F) =
        ⟨(Obj.source, Obj.target), u⟩ := congrArg (codeEquiv.{o} A) hL
    have hr : pre r (codeEquiv.{o} P F) =
        ⟨(Obj.source, Obj.target), v⟩ := congrArg (codeEquiv.{o} B) hR
    rcases e : codeEquiv.{o} P F with ⟨p,m⟩
    rw [e] at hl hr
    obtain rfl : p = (Obj.source, Obj.target) := (Sigma.mk.inj hl).1
    refine ⟨m, ⟨eq_of_heq (Sigma.mk.inj hl).2, eq_of_heq (Sigma.mk.inj hr).2⟩, ?_⟩
    rintro m' ⟨hl',hr'⟩
    have f' : onParameter.{o} m' = F := by
      apply hu
      constructor
      · apply (codeEquiv.{o} A).injective
        exact congrArg (Sigma.mk (Obj.source, Obj.target)) hl'
      · apply (codeEquiv.{o} B).injective
        exact congrArg (Sigma.mk (Obj.source, Obj.target)) hr'
    have hcode := congrArg (codeEquiv.{o} P) f'
    rw [e] at hcode
    exact eq_of_heq (Sigma.mk.inj hcode).2
  exact ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ (base s.pt s.inl s.inr s.condition).exists.choose)
    (fun s ↦ (base s.pt s.inl s.inr s.condition).exists.choose_spec.1)
    (fun s ↦ (base s.pt s.inl s.inr s.condition).exists.choose_spec.2)
    (fun s m hl hr ↦ (base s.pt s.inl s.inr s.condition).unique
      ⟨hl,hr⟩ (base s.pt s.inl s.inr s.condition).exists.choose_spec)⟩⟩

end HigherToposTheory.WalkingCellPresentation
