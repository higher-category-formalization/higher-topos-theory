module

public import HigherToposTheory.Chapter5.CoherentNerveHomFibers
public import HigherToposTheory.Chapter1.CoherentTriangleHom
import all HigherToposTheory.Chapter1.EnrichedOrdinalTail
import all HigherToposTheory.Chapter2.EnrichedCartesianSquares

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open EnrichedCategory
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

local notation "T" => cosimplicialThickening

/-! ### Functors between ordinal thickenings -/

/-- The vertices on the `l`-th path of a simplex of a Hom of an ordinal thickening. -/
private abbrev pathSet {J : Type u} [LinearOrder J] {i j : SimplicialThickening J} {k : ℕ}
    (x : (i ⟶[SSet.{u}] j) _⦋k⦌) (l : Fin (k + 1)) : Set J :=
  SimplicialThickening.Path.I (i := i.as) (j := j.as) (Functor.obj (C := Fin (k + 1)) (D := i ⟶ j) x l)

private theorem pathSet_ext {J : Type u} [LinearOrder J] {i j : SimplicialThickening J} {k : ℕ}
    {x y : (i ⟶[SSet.{u}] j) _⦋k⦌} (h : ∀ l, pathSet x l = pathSet y l) : x = y :=
  have : Quiver.IsThin (i ⟶ j) := inferInstanceAs (Quiver.IsThin (SimplicialThickening.Path _ _))
  nerve.ext_of_isThin (C := i ⟶ j) (n := op ⦋k⦌) (funext fun l ↦ SimplicialThickening.Path.ext (h l))

private theorem pathSet_eqToHom {J : Type u} [LinearOrder J] {i j i' j' : SimplicialThickening J}
    (hi : i = i') (hj : j = j') {k : ℕ} (x : (i ⟶[SSet.{u}] j) _⦋k⦌) (l : Fin (k + 1)) :
    pathSet ((eqToHom (by rw [hi, hj]) : (i ⟶[SSet.{u}] j) ⟶ (i' ⟶[SSet.{u}] j')).app
      (op ⦋k⦌) x) l = pathSet x l := by
  subst hi hj
  rfl

private theorem thickening_functor_ext {J K : Type u} [LinearOrder J] [LinearOrder K]
    {F G : EnrichedFunctor SSet.{u} (SimplicialThickening J) (SimplicialThickening K)}
    (h₀ : ∀ i, F.obj i = G.obj i)
    (h : ∀ (i j : SimplicialThickening J) (k : ℕ) (x : (i ⟶[SSet.{u}] j) _⦋k⦌) (l : Fin (k + 1)),
      pathSet ((F.map i j).app (op ⦋k⦌) x) l = pathSet ((G.map i j).app (op ⦋k⦌) x) l) : F = G := by
  refine EnrichedFunctor.ext _ h₀ fun i j ↦ ?_
  apply SSet.hom_ext
  rintro ⟨⟨k⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  refine pathSet_ext fun l ↦ ?_
  exact (pathSet_eqToHom (h₀ i) (h₀ j) _ l).trans (h i j k x l)

private theorem pathSet_map {m n : SimplexCategory} (f : m ⟶ n) {i j : (T).obj m} {k : ℕ}
    (x : (i ⟶[SSet.{u}] j) _⦋k⦌) (l : Fin (k + 1)) :
    pathSet ((((T).map f).map i j).app (op ⦋k⦌) x) l = f.toOrderHom.uliftMap '' pathSet x l := rfl

/-! ### The tetrahedron of a triangle -/

private abbrev firstCollapse : ULift.{u} (Fin 4) →o ULift.{u} (Fin 3) :=
  (SimplexCategory.σ (0 : Fin 3)).toOrderHom.uliftMap

/-- The image of a path in the tetrahedron. The vertices `0` and `1` go to `0`. A path through `1`
and `3` goes to the path through the middle vertex. -/
private def tetraPath {i j : SimplicialThickening (ULift.{u} (Fin 4))} (p : i ⟶ j) :
    (SimplicialThickening.mk (firstCollapse i.as)) ⟶ SimplicialThickening.mk (firstCollapse j.as) where
  I := firstCollapse '' p.I ∪ {t | t = ⟨1⟩ ∧ ⟨1⟩ ∈ p.I ∧ ⟨3⟩ ∈ p.I}
  left := Or.inl ⟨_, p.left, rfl⟩
  right := Or.inl ⟨_, p.right, rfl⟩
  left_le := by
    rintro _ (⟨k, hk, rfl⟩ | ⟨rfl, h, -⟩)
    · exact firstCollapse.monotone (p.left_le _ hk)
    · exact (firstCollapse.monotone (p.left_le _ h)).trans (by decide +revert)
  le_right := by
    rintro _ (⟨k, hk, rfl⟩ | ⟨rfl, -, h⟩)
    · exact firstCollapse.monotone (p.le_right _ hk)
    · exact le_trans (by decide +revert) (firstCollapse.monotone (p.le_right _ h))

private def tetraMap (i j : SimplicialThickening (ULift.{u} (Fin 4))) :
    (i ⟶ j) ⥤ (SimplicialThickening.mk (firstCollapse i.as) ⟶
      SimplicialThickening.mk (firstCollapse j.as)) where
  obj := tetraPath
  map f := ⟨⟨⟨Set.union_subset_union (Set.image_mono f.1.1.1)
    fun _ h ↦ ⟨h.1, f.1.1.1 h.2.1, f.1.1.1 h.2.2⟩⟩⟩⟩

private theorem tetraPath_comp {i j k : SimplicialThickening (ULift.{u} (Fin 4))}
    (p : i ⟶ j) (q : j ⟶ k) : tetraPath (p ≫ q) = tetraPath p ≫ tetraPath q := by
  apply SimplicialThickening.Path.ext
  change firstCollapse '' (p.I ∪ q.I) ∪ {t | t = ⟨1⟩ ∧ ⟨1⟩ ∈ p.I ∪ q.I ∧ ⟨3⟩ ∈ p.I ∪ q.I} =
    (firstCollapse '' p.I ∪ {t | t = ⟨1⟩ ∧ ⟨1⟩ ∈ p.I ∧ ⟨3⟩ ∈ p.I}) ∪
      (firstCollapse '' q.I ∪ {t | t = ⟨1⟩ ∧ ⟨1⟩ ∈ q.I ∧ ⟨3⟩ ∈ q.I})
  rw [Set.image_union]
  ext t
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ((h | h) | ⟨rfl, h | h, h' | h'⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr ⟨rfl, h, h'⟩)
    · have h₁ := p.le_right _ h
      have h₂ := q.left_le _ h'
      obtain ⟨⟨j⟩⟩ := j
      fin_cases j
      · exact absurd h₁ (by decide +revert)
      · exact Or.inr (Or.inr ⟨rfl, q.left, h'⟩)
      · exact Or.inr (Or.inl ⟨_, q.left, rfl⟩)
      · exact Or.inl (Or.inr ⟨rfl, h, p.right⟩)
    · have h₁ := q.left_le _ h
      have h₂ := p.le_right _ h'
      exact absurd (h₂.trans h₁) (by decide +revert)
    · exact Or.inr (Or.inr ⟨rfl, h, h'⟩)
  · rintro ((h | ⟨rfl, h, h'⟩) | (h | ⟨rfl, h, h'⟩))
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨rfl, Or.inl h, Or.inl h'⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨rfl, Or.inr h, Or.inr h'⟩

private theorem tetraPath_id (i : SimplicialThickening (ULift.{u} (Fin 4))) :
    tetraPath (𝟙 i) = 𝟙 _ := by
  apply SimplicialThickening.Path.ext
  change firstCollapse '' {i.as} ∪ {t | t = ⟨1⟩ ∧ ⟨1⟩ ∈ ({i.as} : Set _) ∧
    ⟨3⟩ ∈ ({i.as} : Set _)} = {firstCollapse i.as}
  rw [Set.image_singleton, Set.union_eq_left]
  rintro _ ⟨rfl, h, h'⟩
  exact absurd (h.trans h'.symm) (by simp)

/-- The simplicial functor from the tetrahedron to the triangle which collapses the edge from `0` to
`1` and sends each path through `1` and `3` to the path through the middle vertex. -/
private def tetraFunctor : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 4)))
    (SimplicialThickening (ULift.{u} (Fin 3))) where
  obj i := .mk (firstCollapse i.as)
  map i j := nerveMap (tetraMap i j)
  map_id i := by
    apply SSet.hom_ext
    rintro ⟨⟨k⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    exact pathSet_ext fun l ↦ congrArg SimplicialThickening.Path.I (tetraPath_id i)
  map_comp i j k := by
    apply SSet.hom_ext
    rintro ⟨⟨r⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    exact pathSet_ext fun l ↦ congrArg SimplicialThickening.Path.I (tetraPath_comp _ _)

private abbrev tetra : (T).obj ⦋3⦌ ⟶ (T).obj ⦋2⦌ := tetraFunctor

private theorem pathSet_tetra {i j : (T).obj ⦋3⦌} {k : ℕ}
    (x : (i ⟶[SSet.{u}] j) _⦋k⦌) (l : Fin (k + 1)) :
    pathSet ((tetra.map i j).app (op ⦋k⦌) x) l = firstCollapse '' pathSet x l ∪
      {t | t = ⟨1⟩ ∧ ⟨1⟩ ∈ pathSet x l ∧ ⟨3⟩ ∈ pathSet x l} := rfl

/-- The face opposite to `1` is the triangle itself. -/
private theorem face_one_tetra : (T).map (SimplexCategory.δ (1 : Fin 4)) ≫ tetra.{u} = 𝟙 _ := by
  refine thickening_functor_ext (fun ⟨⟨i⟩⟩ ↦ ?_) fun i j k x l ↦ ?_
  · fin_cases i <;> rfl
  · change firstCollapse '' ((SimplexCategory.δ (1 : Fin 4)).toOrderHom.uliftMap '' pathSet x l) ∪
      {t | t = ⟨1⟩ ∧ ⟨1⟩ ∈ ((SimplexCategory.δ (1 : Fin 4)).toOrderHom.uliftMap '' pathSet x l) ∧
        ⟨3⟩ ∈ ((SimplexCategory.δ (1 : Fin 4)).toOrderHom.uliftMap '' pathSet x l)} = pathSet x l
    generalize pathSet x l = I
    ext ⟨t⟩
    constructor
    · rintro (⟨_, ⟨⟨s⟩, hs, rfl⟩, h⟩ | ⟨-, ⟨⟨s⟩, -, h⟩, -⟩)
      · fin_cases s <;> (rw [← h]; exact hs)
      · fin_cases s <;> exact absurd (congrArg ULift.down h) (by decide)
    · intro h
      refine Or.inl ⟨_, ⟨_, h, rfl⟩, ?_⟩
      fin_cases t <;> rfl

end

end HigherToposTheory
