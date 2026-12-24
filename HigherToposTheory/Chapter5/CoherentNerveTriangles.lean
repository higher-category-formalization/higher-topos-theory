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

private theorem left_mem_pathSet {J : Type u} [LinearOrder J] {i j : SimplicialThickening J}
    {k : ℕ} (x : (i ⟶[SSet.{u}] j) _⦋k⦌) (l : Fin (k + 1)) : i.as ∈ pathSet x l :=
  SimplicialThickening.Path.left _

private theorem right_mem_pathSet {J : Type u} [LinearOrder J] {i j : SimplicialThickening J}
    {k : ℕ} (x : (i ⟶[SSet.{u}] j) _⦋k⦌) (l : Fin (k + 1)) : j.as ∈ pathSet x l :=
  SimplicialThickening.Path.right _

private theorem le_of_mem_pathSet {J : Type u} [LinearOrder J] {i j : SimplicialThickening J}
    {k : ℕ} {x : (i ⟶[SSet.{u}] j) _⦋k⦌} {l : Fin (k + 1)} {t : J} (h : t ∈ pathSet x l) :
    i.as ≤ t ∧ t ≤ j.as :=
  ⟨SimplicialThickening.Path.left_le _ _ h, SimplicialThickening.Path.le_right _ _ h⟩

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

/-- A path between equal or consecutive vertices. -/
private theorem pathSet_eq_pair {n : ℕ} {i j : (T).obj ⦋n⦌} {a b : Fin (n + 1)}
    (hi : i = ⟨⟨a⟩⟩) (hj : j = ⟨⟨b⟩⟩) (h : b.val ≤ a.val + 1) {k : ℕ}
    (x : (i ⟶[SSet.{u}] j) _⦋k⦌) (l : Fin (k + 1)) : pathSet x l = {⟨a⟩, ⟨b⟩} := by
  subst hi hj
  ext ⟨t⟩
  constructor
  · intro ht
    obtain ⟨h₁, h₂⟩ := le_of_mem_pathSet ht
    replace h₁ : a.val ≤ t.val := h₁
    replace h₂ : t.val ≤ b.val := h₂
    rcases (show t = a ∨ t = b by rw [Fin.ext_iff, Fin.ext_iff]; omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · rw [h]
      exact left_mem_pathSet x l
    · rw [Set.mem_singleton_iff.1 h]
      exact right_mem_pathSet x l

private theorem pathSet_comp {J : Type u} [LinearOrder J] {i j r : SimplicialThickening J} {k : ℕ}
    (x : (i ⟶[SSet.{u}] j) _⦋k⦌) (y : (j ⟶[SSet.{u}] r) _⦋k⦌) (l : Fin (k + 1)) :
    pathSet ((eComp SSet.{u} i j r).app (op ⦋k⦌) (x, y)) l = pathSet x l ∪ pathSet y l := rfl

private theorem mem_pathSet_whisker {J : Type u} [LinearOrder J] {i j r : SimplicialThickening J}
    {X : SSet.{u}} (f : X ⟶ (i ⟶[SSet.{u}] j)) {k : ℕ} (x : X _⦋k⦌)
    (e : ForgetEnrichment.of SSet.{u} j ⟶ ForgetEnrichment.of SSet.{u} r) (l : Fin (k + 1)) :
    j.as ∈ pathSet ((f ≫ eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} i) e).app
      (op ⦋k⦌) x) l :=
  Or.inl (right_mem_pathSet (f.app (op ⦋k⦌) x) l)

/-- The arrow from the vertex `1` to the vertex `2` of the triangle. -/
private abbrev lastArrow : 𝟙_ SSet.{u} ⟶
    ((⟨⟨1⟩⟩ : (T).obj ⦋2⦌) ⟶[SSet.{u}] (⟨⟨2⟩⟩ : (T).obj ⦋2⦌)) :=
  SimplicialThickening.pathVertex (by decide +revert)

private abbrev thinTriangle : (T).obj ⦋2⦌ ⟶ (T).obj ⦋2⦌ :=
  appendEnrichedOrdinalArrow ((T).map (SimplexCategory.δ (2 : Fin 3)))
    (ForgetEnrichment.homOf SSet.{u} lastArrow)

private theorem thinTriangle_obj (i : (T).obj ⦋2⦌) : thinTriangle.obj i = i := by
  obtain ⟨⟨i⟩⟩ := i
  by_cases h : i = 2
  · subst h
    exact appendEnrichedOrdinalArrow_last _ _
  · refine (appendEnrichedOrdinalArrow_obj_of_ne_last _ _ (fun h' ↦ h
      (congrArg (fun j : (T).obj ⦋2⦌ ↦ j.as.down) h'))).trans ?_
    fin_cases i
    · rfl
    · rfl
    · exact absurd rfl h

private theorem one_mem_thinTriangle {k : ℕ}
    (x : ((⟨⟨0⟩⟩ : (T).obj ⦋2⦌) ⟶[SSet.{u}] (⟨⟨2⟩⟩ : (T).obj ⦋2⦌)) _⦋k⦌) (l : Fin (k + 1)) :
    ⟨1⟩ ∈ pathSet ((thinTriangle.map _ _).app (op ⦋k⦌) x) l := by
  have h := appendEnrichedOrdinalArrow_map_last ((T).map (SimplexCategory.δ (2 : Fin 3)))
    (ForgetEnrichment.homOf SSet.{u} lastArrow) (i := ⟨⟨0⟩⟩)
    (fun h' ↦ absurd (congrArg (fun j : (T).obj ⦋2⦌ ↦ j.as.down) h') (by decide))
  replace h := h.trans (Category.assoc _ _ _).symm
  have h' := congrArg (fun f ↦ pathSet (f.app (op ⦋k⦌) x) l) h
  have h₁ := pathSet_eqToHom (thinTriangle_obj ⟨⟨0⟩⟩) (thinTriangle_obj ⟨⟨2⟩⟩)
    ((thinTriangle.map _ _).app (op ⦋k⦌) x) l
  rw [← h₁]
  refine (Set.ext_iff.1 h' ⟨1⟩).2 ?_
  exact mem_pathSet_whisker _ x _ l

/-- The face opposite to `0` only depends on the edges of the triangle. -/
private theorem face_zero_tetra : (T).map (SimplexCategory.δ (0 : Fin 4)) ≫ tetra.{u} =
    thinTriangle := by
  have h₀ (i : (T).obj ⦋2⦌) : ((T).map (SimplexCategory.δ (0 : Fin 4)) ≫ tetra.{u}).obj i = i := by
    obtain ⟨⟨i⟩⟩ := i
    fin_cases i <;> rfl
  refine thickening_functor_ext (fun i ↦ (h₀ i).trans (thinTriangle_obj i).symm) fun i j k x l ↦ ?_
  obtain ⟨⟨i⟩⟩ := i
  obtain ⟨⟨j⟩⟩ := j
  by_cases h : j.val ≤ i.val + 1
  · exact (pathSet_eq_pair (h₀ _) (h₀ _) h _ l).trans
      (pathSet_eq_pair (thinTriangle_obj _) (thinTriangle_obj _) h _ l).symm
  · obtain ⟨rfl, rfl⟩ := (by decide : ∀ i j : Fin 3, ¬j.val ≤ i.val + 1 → i = 0 ∧ j = 2) i j h
    have key (I : Set (ULift.{u} (Fin 3))) (h₀ : ⟨0⟩ ∈ I) (h₁ : ⟨1⟩ ∈ I) (h₂ : ⟨2⟩ ∈ I) :
        I = Set.univ := by
      refine Set.eq_univ_of_forall fun ⟨t⟩ ↦ ?_
      fin_cases t <;> assumption
    refine (key _ ?_ ?_ ?_).trans (key _ ?_ (one_mem_thinTriangle x l) ?_).symm
    · exact left_mem_pathSet _ l
    · exact Or.inr ⟨rfl, ⟨_, left_mem_pathSet _ l, rfl⟩, ⟨_, right_mem_pathSet _ l, rfl⟩⟩
    · exact right_mem_pathSet _ l
    · have h := left_mem_pathSet ((thinTriangle.map _ _).app (op ⦋k⦌) x) l
      rwa [congrArg SimplicialThickening.as (thinTriangle_obj ⟨⟨0⟩⟩)] at h
    · have h := right_mem_pathSet ((thinTriangle.map _ _).app (op ⦋k⦌) x) l
      rwa [congrArg SimplicialThickening.as (thinTriangle_obj ⟨⟨2⟩⟩)] at h

end

end HigherToposTheory
