module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter1.SimplicialNerve

/-!
# Ordinary sets as discrete spaces

The constant Kan complex on a type gives the corresponding discrete space in
[HTT Definition 1.2.16.1 and Remark 1.2.16.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=69)
(April 2017, printed pp. 51–52). The comparison uses the actual ordinary and
simplicial nerves. On a composable chain of functions the interval Hom map is
constant at the function obtained by composing along that interval.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory EnrichedOrdinaryCategory
  MonoidalCategory Opposite
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- A type as a constant Kan complex. -/
abbrev discreteKan (A : Type u) : KanCat.{u} :=
  KanCat.of ((SimplicialObject.const (Type u)).obj A)

/-- The ordinary functor that takes a function to the map of constant Kan complexes. -/
def discreteKanFunctor : Type u ⥤ KanCat.{u} where
  obj := discreteKan
  map f := ObjectProperty.homMk ((SimplicialObject.const (Type u)).map f)
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev OrdinalThickening (n : ℕ) := SimplicialThickening (ULift.{v} (Fin (n + 1)))

private theorem eq_of_map_to_downwardHom {n : ℕ} {i j : OrdinalThickening.{v} n}
    (h : j.as < i.as) {X Y : SSet.{v}} (r : X ⟶ (i ⟶[SSet.{v}] j)) (f g : X ⟶ Y) : f = g := by
  ext d x
  exact (not_le_of_gt h (SimplicialThickening.Path.le
    (show SimplicialThickening.Path i.as j.as from (r.app d x).obj 0))).elim

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The map on each Hom of the thickened ordinal, classified by the chain's interval
composite when the Hom is nonempty. -/
def ordinaryChainHomMap {n : ℕ} (c : ComposableArrows C n)
    (i j : SimplicialThickening (ULift.{v} (Fin (n + 1)))) :
    (i ⟶[SSet.{v}] j) ⟶ (c.obj i.as.down ⟶[SSet.{v}] c.obj j.as.down) :=
  if h : i.as.down ≤ j.as.down then
    toUnit _ ≫ eHomEquiv SSet.{v} (c.map (homOfLE h))
  else
    (simplicialThickening_isInitial_of_lt i j (lt_of_not_ge h)).to _

private theorem chainHomMap_of_le {n : ℕ} (c : ComposableArrows C n)
    (i j : OrdinalThickening.{v} n) (h : i.as.down ≤ j.as.down) :
    ordinaryChainHomMap c i j = toUnit _ ≫ eHomEquiv SSet.{v} (c.map (homOfLE h)) :=
  dite_eq_left h

/-- An ordinary composable chain, viewed as a simplex of the simplicial nerve. -/
def ordinaryChainSimplex {n : ℕ} (c : ComposableArrows C n) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C where
  obj i := c.obj i.as.down
  map := ordinaryChainHomMap c
  map_id i := by
    rw [chainHomMap_of_le c i i le_rfl, comp_toUnit_assoc, toUnit_unit, Category.id_comp]
    rw [show homOfLE (le_rfl : i.as.down ≤ i.as.down) = 𝟙 i.as.down from Subsingleton.elim _ _,
      c.map_id, eHomEquiv_id]
  map_comp i j k := by
    by_cases hij : i.as.down ≤ j.as.down
    · by_cases hjk : j.as.down ≤ k.as.down
      · rw [chainHomMap_of_le c i j hij, chainHomMap_of_le c j k hjk,
          chainHomMap_of_le c i k (hij.trans hjk), comp_toUnit_assoc,
          show homOfLE (hij.trans hjk) = homOfLE hij ≫ homOfLE hjk from Subsingleton.elim _ _,
          c.map_comp, eHomEquiv_comp, ← tensorHom_comp_tensorHom_assoc]
        rw [show toUnit ((i ⟶[SSet.{v}] j) ⊗ (j ⟶[SSet.{v}] k)) =
          (toUnit _ ⊗ₘ toUnit _) ≫ (λ_ (𝟙_ SSet.{v})).hom from toUnit_unique _ _]
        simp
      · exact eq_of_map_to_downwardHom (i := j) (j := k) (lt_of_not_ge hjk) (snd _ _) _ _
    · exact eq_of_map_to_downwardHom (i := i) (j := j) (lt_of_not_ge hij) (fst _ _) _ _

/-- The vertices of the enriched simplex are the objects of the given chain. -/
theorem ordinaryChainSimplex_obj {n : ℕ} (c : ComposableArrows C n)
    (i : SimplicialThickening (ULift.{v} (Fin (n + 1)))) :
    (ordinaryChainSimplex c).obj i = c.obj i.as.down := by
  unfold ordinaryChainSimplex
  rfl

/-- The enriched Hom map is constant at the chain's composite on the interval. -/
theorem ordinaryChainSimplex_map {n : ℕ} (c : ComposableArrows C n)
    (i j : SimplicialThickening (ULift.{v} (Fin (n + 1)))) (h : i.as.down ≤ j.as.down) :
    (ordinaryChainSimplex c).map i j = toUnit _ ≫ eHomEquiv SSet.{v} (c.map (homOfLE h)) :=
  chainHomMap_of_le c i j h

private theorem ordinaryChainSimplex_whiskerLeft {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (c : ComposableArrows C n) :
    ordinaryChainSimplex (c.whiskerLeft (SimplexCategory.toCat.map α).toFunctor) =
      (SimplicialThickening.functor α.toOrderHom.uliftMap).comp SSet.{v}
        (ordinaryChainSimplex c) := by
  let T := SimplicialThickening.functor α.toOrderHom.uliftMap
  let d := c.whiskerLeft (SimplexCategory.toCat.map α).toFunctor
  change ordinaryChainSimplex d = T.comp SSet.{v} (ordinaryChainSimplex c)
  refine EnrichedFunctor.ext SSet.{v} (fun _ ↦ rfl) fun i j ↦ ?_
  change (ordinaryChainSimplex d).map i j ≫ 𝟙 _ =
    T.map i j ≫ (ordinaryChainSimplex c).map (T.obj i) (T.obj j)
  rw [Category.comp_id]
  by_cases h : i.as.down ≤ j.as.down
  · rw [ordinaryChainSimplex_map _ i j h,
        ordinaryChainSimplex_map c (T.obj i) (T.obj j) (α.toOrderHom.monotone h)]
    exact (comp_toUnit_assoc (T.map i j)
      (eHomEquiv SSet.{v} (c.map (homOfLE (α.toOrderHom.monotone h))))).symm
  · exact eq_of_map_to_downwardHom (i := i) (j := j) (lt_of_not_ge h) (𝟙 _) _ _

/-- The ordinary nerve maps to the simplicial nerve of the same enriched category.
Each simplex is sent to the enriched simplex determined by its ordinary chain. -/
def ordinaryToSimplicialNerve (C : Type u) [Category.{v} C] [SimplicialCategory C] :
    nerve C ⟶ SimplicialNerve C where
  app _ := ↾ordinaryChainSimplex
  naturality _ _ f := by
    ext c
    exact ordinaryChainSimplex_whiskerLeft f.unop c

theorem ordinaryToSimplicialNerve_app (n : SimplexCategoryᵒᵖ) (c : (nerve C).obj n) :
    (ordinaryToSimplicialNerve C).app n c = ordinaryChainSimplex c := by
  unfold ordinaryToSimplicialNerve
  rfl

/-- The actual functor from ordinary types to the ∞-category of spaces,
sending each type to its constant Kan complex. -/
def discreteSpaces : nerve (Type u) ⟶ spaces.{u} :=
  nerveMap discreteKanFunctor.{u} ≫ ordinaryToSimplicialNerve KanCat.{u}

theorem discreteSpaces_app (n : SimplexCategoryᵒᵖ) (c : (nerve (Type u)).obj n) :
    discreteSpaces.{u}.app n c = ordinaryChainSimplex ((nerveMap discreteKanFunctor.{u}).app n c) := by
  rw [discreteSpaces, NatTrans.comp_app]
  exact ordinaryToSimplicialNerve_app n _

/-- A type is sent to the vertex of its actual constant Kan complex. -/
theorem discreteSpaces_vertex (A : Type u) :
    discreteSpaces.{u}.app (op ⦋0⦌) (nerveEquiv.symm A) = spaces.ofKan (discreteKan A) := by
  apply spaces.vertexEquiv.injective
  calc
    spaces.vertexEquiv (discreteSpaces.{u}.app (op ⦋0⦌) (nerveEquiv.symm A)) = discreteKan A := rfl
    _ = spaces.vertexEquiv (spaces.ofKan (discreteKan A)) := (spaces.vertexEquiv_ofKan _).symm

/-- The Hom map from the two endpoints of the edge of a function is constant
at the actual map between its constant Kan complexes. -/
theorem discreteSpaces_edge {A B : Type u} (f : A ⟶ B) :
    (discreteSpaces.{u}.app (op ⦋1⦌) (ComposableArrows.mk₁ f)).map
      (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 1)) =
    toUnit _ ≫ eHomEquiv SSet.{u} (discreteKanFunctor.map f) := by
  let i : SimplicialThickening (ULift.{u} (Fin 2)) := ⟨⟨0⟩⟩
  let j : SimplicialThickening (ULift.{u} (Fin 2)) := ⟨⟨1⟩⟩
  let c : ComposableArrows KanCat.{u} 1 := ComposableArrows.mk₁ f ⋙ discreteKanFunctor
  change (ordinaryChainSimplex c).map i j = _
  exact ordinaryChainSimplex_map c i j (by decide)

/-- Evaluating the edge at the literal endpoint path recovers the ordinary
morphism of Kan complexes induced by the function. -/
theorem discreteSpaces_edge_endpoint {A B : Type u} (f : A ⟶ B) :
    SSet.const (nerveEquiv.symm
      (thickeningEndpointPath (ULift.up (0 : Fin 2) : ULift.{u} (Fin 2)) (ULift.up 1) (by decide))) ≫
    (discreteSpaces.{u}.app (op ⦋1⦌) (ComposableArrows.mk₁ f)).map
      (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 1)) =
    eHomEquiv SSet.{u} (discreteKanFunctor.map f) := by
  rw [discreteSpaces_edge]
  refine (comp_toUnit_assoc _ _).trans ?_
  simp only [toUnit_unit]
  exact Category.id_comp _

end

end HigherToposTheory
