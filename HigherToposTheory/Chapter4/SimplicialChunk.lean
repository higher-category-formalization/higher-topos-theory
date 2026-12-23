module

public import HigherToposTheory.Chapter4.SimplicialArrowFactorization
public import HigherToposTheory.Chapter1.EnrichedTensorConicalLimits

import all HigherToposTheory.Chapter1.EnrichedDiagramLimits

/-!
# HTT Definition A.3.4.1 and Example A.3.4.4

[HTT, April 2017, printed p. 885](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=903).
The finite product and coproduct clauses are expressed for enriched families
with an arbitrary simplicial parameter category. The two legs are enriched
natural transformations. Taking the indexing type to be `Fin 0` gives the
terminal and initial constructions.
-/

public section

open CategoryTheory CategoryTheory.Category Limits HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.StrictSimplicialDiagrams

universe s a h c

namespace HigherToposTheory.SimplicialArrowFactorization

noncomputable section

variable {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory SSet.{s} D]
  {C : Type c} [EnrichedCategory SSet.{s} C]

/-- A factorization of an enriched natural transformation, with pointwise
membership of the ordinary legs in the specified classes. -/
structure FamilyFactorization (P Q : MorphismProperty D)
    {X Y : EnrichedFunctorCategory SSet.{s} C D} (f : X ⟶ Y) where
  middle : EnrichedFunctorCategory SSet.{s} C D
  left : X ⟶ middle
  right : middle ⟶ Y
  factors : left ≫ right = f
  left_mem (x : C) : P (component left x)
  right_mem (x : C) : Q (component right x)

set_option backward.isDefEq.respectTransparency false in
/-- An enriched arrow factorization acts on any enriched family of arrows. -/
def EnrichedArrowFactorization.factorFamily {P Q : MorphismProperty D}
    (F : EnrichedArrowFactorization P Q)
    {X Y : EnrichedFunctorCategory SSet.{s} C D} (f : X ⟶ Y) :
    FamilyFactorization P Q f := by
  let m := (arrowFamily f).comp SSet.{s} F.middle
  let l : X ⟶ of m := homOfOrdinaryComponents (fun x ↦ F.left ((arrowFamily f).obj x))
    (fun x y ↦ by
      let H := arrowFamily f
      have h := congrArg (fun k ↦ H.map x y ≫ k) (F.left_natural (H.obj x) (H.obj y))
      simp only [← assoc] at h
      rw [arrowFamily_map_source f x y] at h
      exact h)
  let r : of m ⟶ Y := homOfOrdinaryComponents (fun x ↦ F.right ((arrowFamily f).obj x))
    (fun x y ↦ by
      let H := arrowFamily f
      have h := congrArg (fun k ↦ H.map x y ≫ k) (F.right_natural (H.obj x) (H.obj y))
      simp only [← assoc] at h
      rw [arrowFamily_map_target f x y] at h
      exact h)
  refine ⟨of m, l, r, ?_, ?_, ?_⟩
  · apply ordinaryComponent_ext
    intro x
    rw [component_comp]
    unfold l r
    erw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents, F.factors]
    exact originalArrow_arrowDiagram _
  · intro x
    unfold l
    erw [component_homOfOrdinaryComponents]
    exact F.left_mem _
  · intro x
    unfold r
    erw [component_homOfOrdinaryComponents]
    exact F.right_mem _

variable (T : EnrichedTensors SSet.{s} D) (R : EnrichedCotensors SSet.{s} D)
  (n : ℕ)


section Product

variable [HasFiniteProducts D] (Y : Fin n → EnrichedFunctorCategory SSet.{s} C D)

def productAt (x : C) : Cone (Discrete.functor Y ⋙ evaluation x) :=
  Cone.mk (∏ᶜ fun j ↦ (Y j).toEnrichedFunctor.obj x)
    (Discrete.natTrans fun j ↦ Pi.π (fun k ↦ (Y k).toEnrichedFunctor.obj x) j.as)

def productAtIsLimit (x : C) : IsLimit (productAt n Y x) where
  lift s := Pi.lift fun j ↦ s.π.app ⟨j⟩
  fac s j := Pi.lift_comp_π (fun k ↦ s.π.app ⟨k⟩) j.as
  uniq s f hf := Pi.hom_ext f _ fun j ↦ (hf ⟨j⟩).trans (Pi.lift_comp_π (fun k ↦ s.π.app ⟨k⟩) j).symm

include T in
/-- The enriched product with the chosen ordinary product as its value
at each parameter, including the terminal object for the empty family. -/
def familyProduct : LimitCone (Discrete.functor Y) := by
  let (x : C) (B : D) :=
    (T.hasConicalLimit (Discrete.functor Y ⋙ evaluation x)).preservesLimit_eCoyoneda B
  exact ⟨pointwiseLimitCone _ (productAt n Y) (productAtIsLimit n Y),
    pointwiseLimitIsLimit _ _ _⟩

/-- The chosen product map on an enriched family of cones. -/
def familyProductMap (X : EnrichedFunctorCategory SSet.{s} C D) (f : ∀ j, X ⟶ Y j) :
    X ⟶ (familyProduct T n Y).cone.pt :=
  (familyProduct T n Y).isLimit.lift (Cone.mk X (Discrete.natTrans fun j ↦ f j.as))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation recovers the actual ordinary product map used in the Book's
finite-fan closure. -/
theorem familyProductMap_arrow (X : EnrichedFunctorCategory SSet.{s} C D) (f : ∀ j, X ⟶ Y j) (x : C) :
    Arrow.mk (component (familyProductMap T n Y X f) x) =
      Arrow.mk (Pi.lift (fun j ↦ component (f j) x)) := by
  unfold familyProductMap familyProduct pointwiseLimitIsLimit
  simp only [component_homOfOrdinaryComponents]
  rfl

variable [ModelCategory D] (F : EnrichedChunkFactorizations D)

/-- The product clause of HTT Definition A.3.4.1 for a simplicially
parametrized finite family, with the actual conical product map. -/
def productClause (X : EnrichedFunctorCategory SSet.{s} C D) (f : ∀ j, X ⟶ Y j) :
    FamilyFactorization (trivialCofibrations D) (fibrations D)
      (familyProductMap T n Y X f) :=
  F.product.factorFamily (familyProductMap T n Y X f)

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary finite-fan closure restricts the enriched product choice to the
same stage, even when the family of branches is empty. -/
theorem productClause_middle_mem (U : ObjectProperty D)
    (hU : F.toChunkFactorizations.IsClosed U)
    (X : EnrichedFunctorCategory SSet.{s} C D) (f : ∀ j, X ⟶ Y j) (x : C)
    (hx : U (X.toEnrichedFunctor.obj x)) (hy : ∀ j, U ((Y j).toEnrichedFunctor.obj x)) :
    U ((productClause T n Y F X f).middle.toEnrichedFunctor.obj x) := by
  let p : FiniteFan D true :=
    ⟨n, X.toEnrichedFunctor.obj x, (fun j ↦ (Y j).toEnrichedFunctor.obj x),
      fun j ↦ component (f j) x⟩
  have h := hU true p hx hy
  have he := congrArg (fun a : Arrow D ↦ U (F.product.middle.obj (arrowDiagram a.hom)))
    (familyProductMap_arrow T n Y X f x)
  exact he.mpr h

end Product

section Coproduct

variable [HasFiniteCoproducts D] (Y : Fin n → EnrichedFunctorCategory SSet.{s} C D)

def coproductAt (x : C) : Cocone (Discrete.functor Y ⋙ evaluation x) :=
  Cocone.mk (∐ fun j ↦ (Y j).toEnrichedFunctor.obj x)
    (Discrete.natTrans fun j ↦ Sigma.ι (fun k ↦ (Y k).toEnrichedFunctor.obj x) j.as)

def coproductAtIsColimit (x : C) : IsColimit (coproductAt n Y x) where
  desc s := Sigma.desc fun j ↦ s.ι.app ⟨j⟩
  fac s j := Sigma.ι_comp_desc (fun k ↦ s.ι.app ⟨k⟩) j.as
  uniq s f hf := Sigma.hom_ext f _ fun j ↦ (hf ⟨j⟩).trans
    (Sigma.ι_comp_desc (fun k ↦ s.ι.app ⟨k⟩) j).symm

include R in
/-- The enriched coproduct with the chosen ordinary coproduct as its value
at each parameter, including the initial object for the empty family. -/
def familyCoproduct : ColimitCocone (Discrete.functor Y) := by
  let (x : C) (B : D) := R.preservesLimit_op (Discrete.functor Y ⋙ evaluation x) B
  exact ⟨pointwiseColimitCocone _ (coproductAt n Y) (coproductAtIsColimit n Y),
    pointwiseColimitIsColimit _ _ _⟩

/-- The chosen coproduct map on an enriched family of cocones. -/
def familyCoproductMap (X : EnrichedFunctorCategory SSet.{s} C D) (f : ∀ j, Y j ⟶ X) :
    (familyCoproduct R n Y).cocone.pt ⟶ X :=
  (familyCoproduct R n Y).isColimit.desc (Cocone.mk X (Discrete.natTrans fun j ↦ f j.as))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation recovers the actual ordinary coproduct map used in the Book's
finite-fan closure. -/
theorem familyCoproductMap_arrow (X : EnrichedFunctorCategory SSet.{s} C D) (f : ∀ j, Y j ⟶ X) (x : C) :
    Arrow.mk (component (familyCoproductMap R n Y X f) x) =
      Arrow.mk (Sigma.desc (fun j ↦ component (f j) x)) := by
  unfold familyCoproductMap familyCoproduct pointwiseColimitIsColimit
  simp only [component_homOfOrdinaryComponents]
  rfl

variable [ModelCategory D] (F : EnrichedChunkFactorizations D)

/-- The coproduct clause of HTT Definition A.3.4.1 for a simplicially
parametrized finite family, with the actual conical coproduct map. -/
def coproductClause (X : EnrichedFunctorCategory SSet.{s} C D) (f : ∀ j, Y j ⟶ X) :
    FamilyFactorization (cofibrations D) (trivialFibrations D)
      (familyCoproductMap R n Y X f) :=
  F.coproduct.factorFamily (familyCoproductMap R n Y X f)

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary finite-fan closure restricts the enriched coproduct choice to the
same stage, even when the family of branches is empty. -/
theorem coproductClause_middle_mem (U : ObjectProperty D)
    (hU : F.toChunkFactorizations.IsClosed U)
    (X : EnrichedFunctorCategory SSet.{s} C D) (f : ∀ j, Y j ⟶ X) (x : C)
    (hx : U (X.toEnrichedFunctor.obj x)) (hy : ∀ j, U ((Y j).toEnrichedFunctor.obj x)) :
    U ((coproductClause R n Y F X f).middle.toEnrichedFunctor.obj x) := by
  let p : FiniteFan D false :=
    ⟨n, X.toEnrichedFunctor.obj x, (fun j ↦ (Y j).toEnrichedFunctor.obj x),
      fun j ↦ component (f j) x⟩
  have h := hU false p hx hy
  have he := congrArg (fun a : Arrow D ↦ U (F.coproduct.middle.obj (arrowDiagram a.hom)))
    (familyCoproductMap_arrow R n Y X f x)
  exact he.mpr h

end Coproduct

end

end HigherToposTheory.SimplicialArrowFactorization
