module

public import HigherToposTheory.Chapter5.CoherentNerveHomFibers
public import HigherToposTheory.Chapter1.CoherentTriangleHom
import all HigherToposTheory.Chapter1.EnrichedOrdinalTail
import all HigherToposTheory.Chapter5.CoherentNerveHomFibers
import all HigherToposTheory.Chapter2.EnrichedCartesianSquares

/-!
# The homotopy of a triangle in a coherent nerve

A triangle in the coherent nerve of a simplicial category `A`, with edges `v : a ⟶ b`, `u : b ⟶ c`
and `w : a ⟶ c`, contains an edge of `Hom(a, c)` from `w` to `u ∘ v`. We call it the homotopy of the
triangle.

- `triangleHomotopy`: the homotopy of a triangle.
- `postcompositionTriangle`, `postcompositionHomotopy`: the triangle and the homotopy of a point of
  the postcomposition space of `u`.
- `exists_section_postcompositionHomotopy`: the postcomposition space of `u` has a section over the
  space of the arrows `v`, whose third edge is `u ∘ v`. Every point of the postcomposition space is
  joined with the value of the section at `v` by an edge over its homotopy. The edge is the
  tetrahedron with vertices `a`, `a`, `b`, `c` in which the path through the second `a` goes to the
  path through `b`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open EnrichedCategory
open LeanFormalizations.Quasicategories
  hiding rightMappingSpace rightMappingSpaceMap rightMappingSpaceHomEquiv
    rightMappingSpace_kanComplex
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
  SimplicialThickening.Path.I (i := i.as) (j := j.as)
    (Functor.obj (C := Fin (k + 1)) (D := i ⟶ j) x l)

private theorem pathSet_ext {J : Type u} [LinearOrder J] {i j : SimplicialThickening J} {k : ℕ}
    {x y : (i ⟶[SSet.{u}] j) _⦋k⦌} (h : ∀ l, pathSet x l = pathSet y l) : x = y :=
  have : Quiver.IsThin (i ⟶ j) := inferInstanceAs (Quiver.IsThin (SimplicialThickening.Path _ _))
  nerve.ext_of_isThin (C := i ⟶ j) (n := op ⦋k⦌)
    (funext fun l ↦ SimplicialThickening.Path.ext (h l))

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
    (SimplicialThickening.mk (firstCollapse i.as)) ⟶
      SimplicialThickening.mk (firstCollapse j.as) where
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

private theorem inL_tetra : (T).map (inL₁ 1) ≫ tetra.{u} =
    (T).map (SimplexCategory.σ (0 : Fin 1) ≫ inL₁ 0) := by
  refine thickening_functor_ext (fun ⟨⟨i⟩⟩ ↦ ?_) fun ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ k x l ↦ ?_
  · fin_cases i <;> rfl
  · refine (pathSet_eq_pair (a := 0) (b := 0) ?_ ?_ (Nat.zero_le _) _ l).trans
      (pathSet_eq_pair (a := 0) (b := 0) ?_ ?_ (Nat.zero_le _) _ l).symm
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl

private theorem inR_tetra : (T).map (inR₁ 1) ≫ tetra.{u} = (T).map (inR₁ 0) := by
  refine thickening_functor_ext (fun ⟨⟨i⟩⟩ ↦ ?_) fun ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ k x l ↦ ?_
  · fin_cases i <;> rfl
  · have hi : i.val + 1 < 3 := by
      have : i.val < 2 := i.isLt
      omega
    have hj : j.val + 1 < 3 := by
      have : j.val < 2 := j.isLt
      omega
    have hij : j.val + 1 ≤ i.val + 1 + 1 := by omega
    refine (pathSet_eq_pair (a := ⟨i.val + 1, hi⟩) (b := ⟨j.val + 1, hj⟩) ?_ ?_ hij _ l).trans
      (pathSet_eq_pair ?_ ?_ hij _ l).symm
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl

private theorem face_one_eq : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2))
    (𝟙 ⦋1⦌) = SimplexCategory.δ (1 : Fin 4) := by
  ext i : 3
  fin_cases i <;> rfl

private theorem face_zero_eq : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2))
    (𝟙 ⦋1⦌) = SimplexCategory.δ (0 : Fin 4) := by
  ext i : 3
  fin_cases i <;> rfl

private theorem targetFace_one_eq : targetFace 1 = SimplexCategory.δ (2 : Fin 4) := by
  ext i : 3
  fin_cases i <;> rfl

/-! ### The homotopy of a triangle -/

/-- The edge from the direct path to the path through the middle vertex. -/
private abbrev middleEdge : (Δ[1] : SSet.{u}) ⟶
    ((⟨⟨0⟩⟩ : (T).obj ⦋2⦌) ⟶[SSet.{u}] (⟨⟨2⟩⟩ : (T).obj ⦋2⦌)) :=
  thickeningTriangleEdge (x := triangleOrdinalVertex 0) (y := triangleOrdinalVertex 1)
    (z := triangleOrdinalVertex 2) (by decide +revert) (by decide +revert)

private theorem one_mem_middleEdge {k : ℕ} (y : (Δ[1] : SSet.{u}) _⦋k⦌) (l : Fin (k + 1)) :
    ⟨1⟩ ∈ pathSet (middleEdge.app (op ⦋k⦌) y) l ↔ y l = 1 := by
  have h (m : Fin 2) : ⟨1⟩ ∈ pathSet (SSet.yonedaEquiv middleEdge.{u}) m ↔ m = 1 := by
    fin_cases m
    · refine iff_of_false ?_ (by simp)
      rintro (h | h)
      · exact absurd (congrArg ULift.down h) (by decide)
      · exact absurd (congrArg ULift.down (Set.mem_singleton_iff.1 h)) (by decide)
    · exact iff_of_true (Or.inl (Or.inr rfl)) rfl
  exact h (y l)

private theorem chain_middleEdge :
    MixedPathQuotient.chain.{u} (0 : Fin 2) ≫ subdivisionLastVertex.app ⦋1⦌ ≫ middleEdge.{u} =
      𝟙 _ := by
  apply SSet.hom_ext
  rintro ⟨⟨k⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  refine pathSet_ext fun l ↦ ?_
  ext ⟨t⟩
  let y := (subdivisionLastVertex.app ⦋1⦌).app (op ⦋k⦌)
    ((MixedPathQuotient.chain (0 : Fin 2)).app (op ⦋k⦌) x)
  change _ ∈ pathSet (middleEdge.app (op ⦋k⦌) y) l ↔ _ ∈ pathSet x l
  fin_cases t
  · exact iff_of_true (left_mem_pathSet _ l) (left_mem_pathSet _ l)
  · refine (one_mem_middleEdge y l).trans (Iff.trans ?_
      (MixedPathQuotient.mem_prefix (Functor.obj (C := Fin (k + 1))
        (D := MixedPathQuotient.pt.{u} (0 : Fin 2) ⟶ MixedPathQuotient.tip 1) x l) 1))
    let s := MixedPathQuotient.pathPrefix (Functor.obj (C := Fin (k + 1))
      (D := MixedPathQuotient.pt.{u} (0 : Fin 2) ⟶ MixedPathQuotient.tip 1) x l)
    change (Finset.max' (α := ULift.{u} (Fin 2)) s.finset s.nonempty).down = 1 ↔ _
    constructor
    · intro h
      have h' := Finset.max'_mem (α := ULift.{u} (Fin 2)) s.finset s.nonempty
      rwa [show Finset.max' (α := ULift.{u} (Fin 2)) s.finset s.nonempty = ⟨1⟩ from
        ULift.down_injective h] at h'
    · intro h
      exact le_antisymm (Fin.le_last _) (Finset.le_max' (α := ULift.{u} (Fin 2)) s.finset _ h)
  · exact iff_of_true (right_mem_pathSet _ l) (right_mem_pathSet _ l)

private theorem projection_middleEdge {X : SSet.{u}}
    (g : ((⟨⟨0⟩⟩ : (T).obj ⦋2⦌) ⟶[SSet.{u}] (⟨⟨2⟩⟩ : (T).obj ⦋2⦌)) ⟶ X) :
    weightZeroLeg 1 ≫ (rightMappingCoherentWeightProjection coherentRealizationObjectsIso
      coherentRealizationStdSimplexIso coherentRightMapping_preserves).app ⦋1⦌ ≫ middleEdge ≫ g =
        g := by
  have h₂ := rightMappingCoherentWeightProjection_mixed coherentRealizationObjectsIso.{u}
    coherentRealizationStdSimplexIso coherentRightMapping_preserves (0 : Fin 2)
  have h₃ := congrArg (· ≫ g) chain_middleEdge.{u}
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ middleEdge ≫ g) h₂).trans ?_)
  exact (Category.assoc _ _ _).trans (h₃.trans (Category.id_comp g))

/-- The homotopy of a triangle of a coherent nerve. A simplicial functor `G` from the thickening of
the triangle to `A` has an arrow from `G(0)` to `G(2)` and a composite through `G(1)`. This is the
edge of `Hom(G(0), G(2))` from the first to the second. -/
def triangleHomotopy {A : SmallSimplicialCategory.{u}} (G : (T).obj ⦋2⦌ ⟶ A) {a c : A}
    (ha : G.obj ⟨⟨0⟩⟩ = a) (hc : G.obj ⟨⟨2⟩⟩ = c) : (Δ[1] : SSet.{u}) ⟶ (a ⟶[SSet.{u}] c) :=
  middleEdge ≫ homMap G ha hc

variable {A : SmallSimplicialCategory.{u}}

private theorem triangleHomotopy_face_two (G : (T).obj ⦋2⦌ ⟶ A) {a c : A}
    (ha : G.obj ⟨⟨0⟩⟩ = a) (hc : G.obj ⟨⟨2⟩⟩ = c) :
    triangleHomotopy (((T).map (SimplexCategory.δ (2 : Fin 4)) ≫ tetra) ≫ G) ha hc =
      triangleHomotopy G ha hc := by
  have h : middleEdge ≫ homMap ((T).map (SimplexCategory.δ (2 : Fin 4)) ≫ tetra.{u})
      (a := ⟨⟨0⟩⟩) (b := ⟨⟨2⟩⟩) (c := ⟨⟨0⟩⟩) (d := ⟨⟨2⟩⟩) rfl rfl = middleEdge := by
    apply SSet.hom_ext
    rintro ⟨⟨k⟩⟩
    apply ConcreteCategory.hom_ext
    intro y
    refine pathSet_ext fun l ↦ ?_
    ext ⟨t⟩
    fin_cases t
    · exact iff_of_true (left_mem_pathSet _ l) (left_mem_pathSet _ l)
    · have e₁ : ∀ s : Fin 3, (SimplexCategory.σ (0 : Fin 3)).toOrderHom
          ((SimplexCategory.δ (2 : Fin 4)).toOrderHom s) ≠ 1 := by decide
      have e₂ : ∀ s : Fin 3, (SimplexCategory.δ (2 : Fin 4)).toOrderHom s = 1 → s = 1 := by decide
      have key (I : Set (ULift.{u} (Fin 3))) (h₂ : ⟨2⟩ ∈ I) :
          ⟨1⟩ ∈ (firstCollapse '' ((SimplexCategory.δ (2 : Fin 4)).toOrderHom.uliftMap '' I) ∪
            {t | t = ⟨1⟩ ∧ ⟨1⟩ ∈ ((SimplexCategory.δ (2 : Fin 4)).toOrderHom.uliftMap '' I) ∧
              ⟨3⟩ ∈ ((SimplexCategory.δ (2 : Fin 4)).toOrderHom.uliftMap '' I)}) ↔ ⟨1⟩ ∈ I := by
        constructor
        · rintro (⟨_, ⟨⟨s⟩, -, rfl⟩, h⟩ | ⟨-, ⟨⟨s⟩, hs, h⟩, -⟩)
          · exact absurd (congrArg ULift.down h) (e₁ s)
          · obtain rfl := e₂ s (congrArg ULift.down h)
            exact hs
        · exact fun h ↦ Or.inr ⟨rfl, ⟨_, h, rfl⟩, ⟨_, h₂, rfl⟩⟩
      exact key _ (right_mem_pathSet (middleEdge.app (op ⦋k⦌) y) l)
    · exact iff_of_true (right_mem_pathSet _ l) (right_mem_pathSet _ l)
  have h' := homMap_comp (F := (T).map (SimplexCategory.δ (2 : Fin 4)) ≫ tetra.{u}) (G := G) rfl
    (a := ⟨⟨0⟩⟩) (b := ⟨⟨2⟩⟩) (c := ⟨⟨0⟩⟩) (d := ⟨⟨2⟩⟩) rfl rfl ha hc ha hc
  refine (congrArg (middleEdge ≫ ·) h').symm.trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ homMap G ha hc) h)

local notation "ν" => coherentNerveVertex

private theorem weightZeroLeg_mate {X : SSet.{u}} (κ : (Δ[1] : SSet.{u}) ⟶ X) :
    rightMappingSingularSimplexEquiv coherentRealizationObjectsIso X ⦋1⦌ (SSet.yonedaEquiv
        (κ ≫ (projectionMate coherentRightMappingAdjunction
          coherentRightMappingProjection).app X)) =
      (rightMappingCoherentWeightProjection coherentRealizationObjectsIso
        coherentRealizationStdSimplexIso coherentRightMapping_preserves).app ⦋1⦌ ≫ κ := by
  have h := rightMappingRealizationProjection_mate_app coherentRealizationObjectsIso.{u}
    coherentRealizationStdSimplexIso coherentRightMapping_preserves (SSet.yonedaEquiv κ)
  rw [Equiv.symm_apply_apply] at h
  refine Eq.trans ?_ h
  rw [← coherentRightMappingProjection_eq]
  exact congrArg _ (SSet.yonedaEquiv_comp _ _)

/-- An edge of a right mapping space of the coherent nerve is given by a triangle whose first edge
is degenerate. The canonical map from the enriched Hom sends the homotopy of this triangle to
the given edge. -/
private theorem triangleHomotopy_homToNerve {a c : A}
    (t : (Δ[1] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace (ν a) (ν c)) :
    triangleHomotopy (coneFunctor a c t) (coneFunctor_zero a c t) (coneFunctor_last a c t) ≫
      homToNerve a c = t := by
  rw [← cancel_mono (coherentNerveRightMappingIsoOfObjects a c).hom, Category.assoc, homToNerve,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply SSet.yonedaEquiv.injective
  apply (rightMappingSingularSimplexEquiv coherentRealizationObjectsIso _ ⦋1⦌).injective
  have := epi_weightZeroLeg.{u} 1
  apply (cancel_epi (weightZeroLeg 1)).1
  rw [weightZeroLeg_mate, SSet.yonedaEquiv_comp,
    coherentNerveRightMappingIsoOfObjects_coneFunctor]
  exact projection_middleEdge _

/-! ### The tetrahedron of a point of the postcomposition space -/

section

variable {a b c : A} {u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)}

/-- The simplicial functor of the triangle given by a point of the postcomposition space. -/
def postcompositionTriangle (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) :
    (T).obj ⦋2⦌ ⟶ A :=
  SSet.yonedaEquiv ((simplicialJoinStdIso 0 1).inv ≫
    (simplicialOvercategoryFiberHomEquiv _ _ _ t).val)

/-- The simplex of the coherent nerve given by a simplicial functor. -/
private def simplexOf {n : SimplexCategory} (G : (T).obj n ⟶ A) :
    stdSimplex.obj n ⟶ simplicialNerveFunctor.obj A :=
  (SSet.yonedaEquiv (X := simplicialNerveFunctor.obj A)).symm G

private theorem yonedaEquiv_simplexOf {n : SimplexCategory} (G : (T).obj n ⟶ A) :
    SSet.yonedaEquiv (simplexOf G) = G :=
  (SSet.yonedaEquiv (X := simplicialNerveFunctor.obj A)).apply_symm_apply G

private theorem map_simplexOf {m n : SimplexCategory} (k : m ⟶ n) (G : (T).obj n ⟶ A) :
    stdSimplex.map k ≫ simplexOf G = simplexOf ((T).map k ≫ G) := by
  apply SSet.yonedaEquiv.injective
  rw [nerveYoneda_pre, yonedaEquiv_simplexOf, yonedaEquiv_simplexOf]

private theorem simplexOf_triangle (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) :
    simplexOf (postcompositionTriangle t) =
      (join₁ 0).inv ≫ (simplicialOvercategoryFiberHomEquiv _ _ _ t).val :=
  SSet.yonedaEquiv.symm_apply_apply _

private theorem triangle_left (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) :
    stdSimplex.map (inL₁ 0) ≫ simplexOf (postcompositionTriangle t) = SSet.const (ν a) := by
  have h : stdSimplex.map (inL₁ 0) ≫ (join₁ 0).inv = simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] := by
    rw [← HigherToposTheory.simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [simplexOf_triangle, ← Category.assoc, h]
  exact (simplicialOvercategoryFiberHomEquiv _ _ _ t).property.1

private theorem triangle_right (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) :
    stdSimplex.map (inR₁ 0) ≫ simplexOf
      (postcompositionTriangle t) = (coherentNerveEdgeOfPoint u).val := by
  have h : stdSimplex.map (inR₁ 0) ≫ (join₁ 0).inv = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
    rw [← HigherToposTheory.simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [simplexOf_triangle, ← Category.assoc, h]
  exact (simplicialOvercategoryFiberHomEquiv _ _ _ t).property.2

/-- The edge of the postcomposition space given by the tetrahedron of a triangle. -/
private def tetraEdge (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) :
    (Δ[1] : SSet.{u}) ⟶ PostcompositionSpace a u :=
  (simplicialOvercategoryFiberHomEquiv _ _ _).symm
    ⟨(join₁ 1).hom ≫ simplexOf (tetra ≫ postcompositionTriangle t), by
      rw [← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inl, map_simplexOf,
        ← Category.assoc, inL_tetra, ← map_simplexOf, Functor.map_comp, Category.assoc,
        triangle_left, SSet.comp_const, SSet.comp_const], by
      rw [← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inr, map_simplexOf,
        ← Category.assoc, inR_tetra, ← map_simplexOf, triangle_right]⟩

private theorem join_restrict_left (i : Fin 2) :
    simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ (join₁ 1).hom =
      (join₁ 0).hom ≫ stdSimplex.map (AugmentedSimplexCategory.tensorHomOf
        (SimplexCategory.δ i) (𝟙 ⦋1⦌)) := by
  have h := HigherToposTheory.simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋1⦌)
  rw [CategoryTheory.Functor.map_id] at h
  exact h

private theorem δ_tetraEdge_val (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) (i : Fin 2) :
    (simplicialOvercategoryFiberHomEquiv _ _ _ (stdSimplex.δ i ≫ tetraEdge t)).val =
      (join₁ 0).hom ≫ simplexOf (((T).map (AugmentedSimplexCategory.tensorHomOf
        (SimplexCategory.δ i) (𝟙 ⦋1⦌)) ≫ tetra) ≫ postcompositionTriangle t) := by
  rw [simplicialOvercategoryFiberHomEquiv_naturality, tetraEdge, Equiv.apply_symm_apply,
    ← Category.assoc, join_restrict_left, Category.assoc, map_simplexOf, Category.assoc]

private theorem δ_one_tetraEdge (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) :
    stdSimplex.δ (1 : Fin 2) ≫ tetraEdge t = t := by
  apply simplicialOvercategoryFiber_hom_ext
  rw [δ_tetraEdge_val, face_one_eq, face_one_tetra]
  refine (congrArg (fun G ↦ (join₁ 0).hom ≫ simplexOf G) (Category.id_comp _)).trans ?_
  rw [simplexOf_triangle, Iso.hom_inv_id_assoc]

private theorem coneFunctor_tetraEdge (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) :
    coneFunctor a c (tetraEdge t ≫ postcompositionTarget a u) =
      ((T).map (SimplexCategory.δ (2 : Fin 4)) ≫ tetra) ≫ postcompositionTriangle t := by
  have h : (coneProbe a c (tetraEdge t ≫ postcompositionTarget a u)).val =
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ (join₁ 1).hom ≫
        simplexOf (tetra ≫ postcompositionTriangle t) := by
    rw [coneProbe, rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_restrict,
      tetraEdge, Equiv.apply_symm_apply]
  change SSet.yonedaEquiv ((join₀ 1).inv ≫ (coneProbe a c _).val) = _
  rw [h, ← Category.assoc (simplicialJoinBifunctor.map _) (join₁ 1).hom, join_restrict,
    ← Category.assoc, Iso.inv_hom_id_assoc, nerveYoneda_pre, ← targetFace_one_eq,
    yonedaEquiv_simplexOf, Category.assoc]

theorem postcompositionTriangle_zero (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) :
    (postcompositionTriangle t).obj ⟨⟨0⟩⟩ = a := by
  have h := congrArg (fun F : (T).obj ⦋2⦌ ⟶ A ↦ F.obj ⟨⟨0⟩⟩) (coneFunctor_tetraEdge t)
  exact h.symm.trans (coneFunctor_zero _ _ _)

theorem postcompositionTriangle_two (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) :
    (postcompositionTriangle t).obj ⟨⟨2⟩⟩ = c := by
  have h := congrArg (fun F : (T).obj ⦋2⦌ ⟶ A ↦ F.obj ⟨⟨2⟩⟩) (coneFunctor_tetraEdge t)
  exact h.symm.trans (coneFunctor_last _ _ _)

private theorem tetraEdge_target (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) :
    tetraEdge t ≫ postcompositionTarget a u =
      triangleHomotopy (postcompositionTriangle t) (postcompositionTriangle_zero t)
        (postcompositionTriangle_two t) ≫ homToNerve a c := by
  rw [← triangleHomotopy_homToNerve (tetraEdge t ≫ postcompositionTarget a u),
    ← triangleHomotopy_face_two (postcompositionTriangle t)]
  congr 1
  have key {G G' : (T).obj ⦋2⦌ ⟶ A} (h : G = G') (h₀ : G.obj ⟨⟨0⟩⟩ = a) (h₀' : G'.obj ⟨⟨0⟩⟩ = a)
      (h₂ : G.obj ⟨⟨2⟩⟩ = c) (h₂' : G'.obj ⟨⟨2⟩⟩ = c) :
      triangleHomotopy G h₀ h₂ = triangleHomotopy G' h₀' h₂' := by
    subst h
    rfl
  exact key (coneFunctor_tetraEdge t) _ _ _ _

private theorem face_zero_triangle (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) :
    (T).map (SimplexCategory.δ (2 : Fin 3)) ≫ postcompositionTriangle t =
      coneFunctor a b (t ≫ postcompositionSource a u) := by
  have h : (coneProbe a b (t ≫ postcompositionSource a u)).val =
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ (join₁ 0).hom ≫
        simplexOf (postcompositionTriangle t) := by
    rw [coneProbe, rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_restrict,
      simplexOf_triangle, Iso.hom_inv_id_assoc]
  symm
  change SSet.yonedaEquiv ((join₀ 0).inv ≫ (coneProbe a b _).val) = _
  rw [h, ← Category.assoc (simplicialJoinBifunctor.map _) (join₁ 0).hom, join_restrict_first,
    ← Category.assoc, Iso.inv_hom_id_assoc, nerveYoneda_pre, yonedaEquiv_simplexOf]
  rfl

private theorem postcompositionTriangle_one (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) :
    (postcompositionTriangle t).obj ⟨⟨1⟩⟩ = b := by
  have h := congrArg (fun F : (T).obj ⦋1⦌ ⟶ A ↦ F.obj ⟨⟨1⟩⟩) (face_zero_triangle t)
  exact h.trans (coneFunctor_last _ _ _)

/-- The last edge of the triangle is `u`. -/
private theorem lastArrow_triangle (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) :
    lastArrow ≫ homMap (postcompositionTriangle t) (postcompositionTriangle_one t)
      (postcompositionTriangle_two t) = u := by
  have h := triangle_right t
  rw [map_simplexOf] at h
  have hv := coherentNerveEdgeEquiv_apply (coherentNerveEdgeOfPoint u)
  rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply, ← coherentNerveEdgeOfPoint_eq] at hv
  replace hv := (SSet.unitHomEquiv _).injective hv
  refine Eq.trans ?_ hv.symm
  have e : (T).map (inR₁ 0) ≫ postcompositionTriangle t =
      SSet.yonedaEquiv (coherentNerveEdgeOfPoint u).val := by
    rw [← h, yonedaEquiv_simplexOf]
  have hcomp := homMap_comp e (map_inR₁_obj_source 0) (map_inR₁_obj_target 0)
    (postcompositionTriangle_one t) (postcompositionTriangle_two t)
    ((coherentNerveEdge_source _).symm.trans (coherentNerveEdgeOfPoint u).property.1)
    ((coherentNerveEdge_target _).symm.trans (coherentNerveEdgeOfPoint u).property.2)
  rw [← hcomp]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ homMap (postcompositionTriangle t) (postcompositionTriangle_one t)
    (postcompositionTriangle_two t)) (pathVertex_map_inR₁ 0).symm

private theorem append_congr {n : ℕ} {F F' : (T).obj ⦋n⦌ ⟶ A} (h : F = F') {x y y' : A}
    (hx : F'.obj (enrichedOrdinalLast n) = x) (hx' : F.obj (enrichedOrdinalLast n) = x)
    (hy : y' = y) (v : 𝟙_ SSet.{u} ⟶ (F.obj (enrichedOrdinalLast n) ⟶[SSet.{u}] y'))
    (w : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) (hv : v ≫ eqToHom (by rw [hx', hy]) = w) :
    appendEnrichedOrdinalArrow F (ForgetEnrichment.homOf SSet.{u} v) =
      appendEnrichedOrdinalArrow F' (eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) hx) ≫
        ForgetEnrichment.homOf SSet.{u} w) := by
  subst h hy hx
  subst hv
  simp

private theorem δ_zero_tetraEdge (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) :
    stdSimplex.δ (0 : Fin 2) ≫ tetraEdge t = (t ≫ postcompositionSource a u) ≫ coneSection a u := by
  apply simplicialOvercategoryFiber_hom_ext
  rw [δ_tetraEdge_val, face_zero_eq, face_zero_tetra, comp_coneSection, coneSectionProbe,
    Equiv.apply_symm_apply]
  refine congrArg (fun G ↦ (join₁ 0).hom ≫ simplexOf G) ?_
  refine (appendEnrichedOrdinalArrow_post _ _ (postcompositionTriangle t)).trans ?_
  exact append_congr (face_zero_triangle t) (coneFunctor_last _ _ _)
    (postcompositionTriangle_one t) (postcompositionTriangle_two t) _ u
    ((Category.assoc _ _ _).trans (lastArrow_triangle t))

/-- The homotopy of a point of the postcomposition space. -/
def postcompositionHomotopy (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) :
    (Δ[1] : SSet.{u}) ⟶ (a ⟶[SSet.{u}] c) :=
  triangleHomotopy (postcompositionTriangle t) (postcompositionTriangle_zero t)
    (postcompositionTriangle_two t)

end

/-- **The homotopy of a composition triangle.** Let `t` be a point of the fibre of `N(A)_{/u}` over
`a`, that is, a triangle of the coherent nerve with last edge `u`. The restriction to the source of
`u` has a section `s`, which is compatible with the composition with `u` as in
`exists_overcategoryFiber_section_postcompose`, such that each point `t` is connected with its
value of `s` by an edge over the homotopy of the triangle. -/
theorem exists_section_postcompositionHomotopy (a : A) {b c : A}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    ∃ s : HigherToposTheory.rightMappingSpace (ν a) (ν b) ⟶ PostcompositionSpace a u,
      s ≫ postcompositionSource a u = 𝟙 _ ∧
      (s ≫ postcompositionTarget a u) ≫ (coherentNerveRightMappingIsoOfObjects a c).hom =
        (coherentNerveRightMappingIsoOfObjects a b).hom ≫
          (rightMappingSingular coherentRealizationObjectsIso).map (enrichedHomPostcompose a u) ∧
      ∀ t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u,
        ∃ e : (Δ[1] : SSet.{u}) ⟶ PostcompositionSpace a u,
          stdSimplex.δ (1 : Fin 2) ≫ e = t ∧
          stdSimplex.δ (0 : Fin 2) ≫ e = (t ≫ postcompositionSource a u) ≫ s ∧
          e ≫ postcompositionTarget a u = postcompositionHomotopy t ≫ homToNerve a c :=
  ⟨coneSection a u, coneSection_comp_source a u, coneSectionPostcomp_compare a u, fun t ↦
    ⟨tetraEdge t, δ_one_tetraEdge t, δ_zero_tetraEdge t, tetraEdge_target t⟩⟩

/-- The strict composition triangles: an arrow `v : a ⟶ b` goes to the triangle of the coherent
nerve with edges `v`, `u` and `u ∘ v` in which the homotopy is constant. -/
def strictCompositionTriangle (a : A) {b c : A} (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    (a ⟶[SSet.{u}] b) ⟶ PostcompositionSpace a u :=
  homToNerve a b ≫ coneSection a u

end

end HigherToposTheory
