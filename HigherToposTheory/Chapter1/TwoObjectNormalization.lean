module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingArrow
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves

/-! # The surviving mapping object of a two-object enriched category

The first assertion of HTT Example 1.2.14.3 (IAS edition, p. 49): Hom(X,Y)
is empty, so the surviving direction is from Y to X. The comparison is a
single enriched functor, not four unrelated equivalences of mapping spaces.
The finite-cell presentation claim is separate. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open HigherToposTheory.EnrichedModel.WalkingArrow

namespace HigherToposTheory.TwoObjectNormalization

universe o v u
variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasInitial V]
  [∀ A : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft A)]
  [∀ A : V, PreservesColimit (Functor.empty.{0} V) (tensorRight A)]
variable {C : Type*} [EnrichedCategory V C]
variable (Y X : C)

section Tests
variable {D : Type*} [Category* D] (L : V ⥤ D)

omit [HasInitial V] [∀ A : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft A)]
  [∀ A : V, PreservesColimit (Functor.empty.{0} V) (tensorRight A)] in
/-- Any chosen point of a contracting object becomes invertible under L if
the augmentation does. In the application the point is the original enriched identity. -/
theorem section_iso (t : IsTerminal (𝟙_ V)) {A : V} (i : 𝟙_ V ⟶ A)
    (h : IsIso (L.map (t.from A))) : IsIso (L.map i) := by
  apply IsIso.of_isIso_fac_right (f := L.map (t.from A)) (h := 𝟙 _)
  rw [← L.map_comp, t.hom_ext (i ≫ t.from A) (𝟙 _), L.map_id]

/-- With the other three corners already determined, testing all actual
hom maps of desc(q) is equivalent to testing the given q, even if q is not invertible. -/
theorem homwise_iso_iff (t : IsTerminal (𝟙_ V)) (rev : IsInitial (X ⟶[V] Y))
    (cY : IsIso (L.map (t.from (Y ⟶[V] Y))))
    (cX : IsIso (L.map (t.from (X ⟶[V] X))))
    {K : V} (q : K ⟶ (Y ⟶[V] X)) :
    (∀ a b : Obj.{o} K, IsIso (L.map ((desc K Y X q).map a b))) ↔ IsIso (L.map q) := by
  constructor
  · exact fun h ↦ h .source .target
  · intro h a b
    cases a <;> cases b
    · exact section_iso L t (eId V Y) cY
    · exact h
    · change IsIso (L.map (initial.to (X ⟶[V] Y)))
      rw [show initial.to (X ⟶[V] Y) = (initialIsoIsInitial rev).hom from
        initialIsInitial.hom_ext _ _]
      infer_instance
    · exact section_iso L t (eId V X) cX

end Tests

/-- Object image of the comparison, without replacing the original two objects.
Instantiate R by identity for strict coverage, or by isomorphism in a homotopy category. -/
theorem covers_iff {K : V} (q : K ⟶ (Y ⟶[V] X)) {T : Type*} (R : C → T → Prop) :
    (∀ z, ∃ a : Obj.{o} K, R ((desc K Y X q).obj a) z) ↔
      ∀ z, R Y z ∨ R X z := by
  constructor
  · intro h z
    obtain ⟨a, ha⟩ := h z
    cases a with
    | source => exact Or.inl ha
    | target => exact Or.inr ha
  · intro h z
    rcases h z with h | h
    · exact ⟨.source, h⟩
    · exact ⟨.target, h⟩

section Simplicial
variable {C' : Type*} [EnrichedCategory SSet.{u} C'] (y x : C')

/-- Use the actual geometric localization of simplicial sets and HTT's fully
faithful predicate; no fibrancy or abstract lifting oracle is assumed. -/
theorem fullyFaithful_iff (rev : IsInitial (x ⟶[SSet.{u}] y))
    (cy : simplicialGeometricWeakEquivalences (toUnit (y ⟶[SSet.{u}] y))) (cx : simplicialGeometricWeakEquivalences (toUnit (x ⟶[SSet.{u}] x)))
    {K : SSet.{u}} (q : K ⟶ (y ⟶[SSet.{u}] x)) :
    SimplicialFunctor.IsFullyFaithful (desc.{o} K y x q) ↔ IsIso (simplicialGeometricWeakEquivalences.Q.map q) :=
  homwise_iso_iff y x simplicialGeometricWeakEquivalences.Q isTerminalTensorUnit rev
    (simplicialGeometricWeakEquivalences.Q_inverts _ cy) (simplicialGeometricWeakEquivalences.Q_inverts _ cx) q

/-- The enriched comparison from the exact surviving Hom is geometrically
fully faithful and maps its two objects onto the original two. -/
theorem normalization (rev : IsInitial (x ⟶[SSet.{u}] y))
    (cy : simplicialGeometricWeakEquivalences (toUnit (y ⟶[SSet.{u}] y))) (cx : simplicialGeometricWeakEquivalences (toUnit (x ⟶[SSet.{u}] x)))
    (two : ∀ z : C', z = y ∨ z = x) :
    let F := desc.{o} (y ⟶[SSet.{u}] x) y x (𝟙 _)
    SimplicialFunctor.IsFullyFaithful F ∧ Function.Surjective F.obj := by
  dsimp only
  constructor
  · apply (fullyFaithful_iff y x rev cy cx _).2
    infer_instance
  · exact (covers_iff y x (𝟙 (y ⟶[SSet.{u}] x)) (· = ·)).2
      (fun z ↦ (two z).imp Eq.symm Eq.symm)

/-- For two categories with the printed shape, a geometric weak equivalence
between their surviving mapping spaces yields a common enriched presentation.
Both legs come from the same enriched category; the right leg induces exactly k. -/
theorem comparison_span {D' : Type*} [EnrichedCategory SSet.{u} D'] (y' x' : D')
    (rev : IsInitial (x ⟶[SSet.{u}] y)) (rev' : IsInitial (x' ⟶[SSet.{u}] y'))
    (cy : simplicialGeometricWeakEquivalences (toUnit (y ⟶[SSet.{u}] y)))
    (cx : simplicialGeometricWeakEquivalences (toUnit (x ⟶[SSet.{u}] x)))
    (cy' : simplicialGeometricWeakEquivalences (toUnit (y' ⟶[SSet.{u}] y')))
    (cx' : simplicialGeometricWeakEquivalences (toUnit (x' ⟶[SSet.{u}] x')))
    (two : ∀ z : C', z = y ∨ z = x) (two' : ∀ z : D', z = y' ∨ z = x')
    (k : (y ⟶[SSet.{u}] x) ⟶ (y' ⟶[SSet.{u}] x'))
    (hk : simplicialGeometricWeakEquivalences k) :
    let f := desc.{o} (y ⟶[SSet.{u}] x) y x (𝟙 _)
    let g := desc.{o} (y ⟶[SSet.{u}] x) y' x' k
    (SimplicialFunctor.IsFullyFaithful f ∧ Function.Surjective f.obj) ∧
      (SimplicialFunctor.IsFullyFaithful g ∧ Function.Surjective g.obj) ∧
      g.map .source .target = k := by
  refine ⟨normalization y x rev cy cx two, ⟨?_, ?_⟩, rfl⟩
  · exact (fullyFaithful_iff y' x' rev' cy' cx' k).2
      (simplicialGeometricWeakEquivalences.Q_inverts _ hk)
  · exact (covers_iff y' x' k (· = ·)).2 (fun z ↦ (two' z).imp Eq.symm Eq.symm)

end Simplicial
end HigherToposTheory.TwoObjectNormalization
