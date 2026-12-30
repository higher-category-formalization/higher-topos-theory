module

public import Mathlib.CategoryTheory.PathCategory.MorphismProperty
public import Mathlib.CategoryTheory.Quotient
public import HigherToposTheory.Chapter4.StrictificationReedyCompletion

/-!
# Strictification after freely adjoining ordinary arrows

A factorization on the original indexing category supplies the relations
among its arrows. Each new generator takes one independent lift. The quotient
by the original identity and composition equations defines the middle
diagram and its natural comparisons.
-/

public section

open CategoryTheory CategoryTheory.Idempotents Limits HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory.OrdinaryCofibrantStrictification
open HigherToposTheory.OriginalOrdinaryStrictModelComparison HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories

namespace HigherToposTheory

universe u v w

namespace AdjoinArrows

variable {J : Type u} [SmallCategory J] (E : J → J → Type u)

/-- The quiver consisting of all arrows of the original category and a family
of new edges with prescribed endpoints. -/
structure Generators (_ : J → J → Type u) where
  as : J

instance : Quiver.{u} (Generators E) where
  Hom x y := (x.as ⟶ y.as) ⊕ E x.as y.as

abbrev originalPath {x y : J} (f : x ⟶ y) :
    (Paths.of (Generators E)).obj ⟨x⟩ ⟶ (Paths.of (Generators E)).obj ⟨y⟩ :=
  (Paths.of _).map (Sum.inl f)

abbrev newPath {x y : J} (e : E x y) :
    (Paths.of (Generators E)).obj ⟨x⟩ ⟶ (Paths.of (Generators E)).obj ⟨y⟩ :=
  (Paths.of _).map (Sum.inr e)

/-- Only the identities and compositions of the original category give
relations in the free extension. -/
inductive Relations : HomRel (Paths (Generators E))
  | id (x : J) : Relations (originalPath E (𝟙 x)) (𝟙 ((Paths.of (Generators E)).obj ⟨x⟩))
  | comp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) :
      Relations (originalPath E (f ≫ g)) (originalPath E f ≫ originalPath E g)

end AdjoinArrows

/-- The category obtained by freely adjoining the edges `E` to an ordinary
category. Its objects are the original objects. -/
abbrev AdjoinArrows {J : Type u} [SmallCategory J] (E : J → J → Type u) :=
  CategoryTheory.Quotient (AdjoinArrows.Relations E)

namespace AdjoinArrows

variable {J : Type u} [SmallCategory J] (E : J → J → Type u)

abbrev quotient := CategoryTheory.Quotient.functor (Relations E)

/-- The original category maps into the category with new generators. -/
@[expose] def of : J ⥤ AdjoinArrows E where
  obj x := (quotient E).obj ((Paths.of (Generators E)).obj ⟨x⟩)
  map f := (quotient E).map (originalPath E f)
  map_id x := (CategoryTheory.Quotient.sound _ (.id x)).trans ((quotient E).map_id _)
  map_comp f g := (CategoryTheory.Quotient.sound _ (.comp f g)).trans ((quotient E).map_comp _ _)

/-- A freely adjoined arrow between original objects. -/
@[expose] def edge {x y : J} (e : E x y) : (of E).obj x ⟶ (of E).obj y :=
  (quotient E).map (newPath E e)

variable {A : Type v} [Category.{w} A]

@[expose] def toPrefunctor (F : J ⥤ A) (act : ∀ {x y : J}, E x y → (F.obj x ⟶ F.obj y)) :
    Generators E ⥤q A where
  obj x := F.obj x.as
  map := Sum.elim (fun f ↦ F.map f) act

/-- A functor on the original category and a map for each new edge define
a functor on the category with adjoined arrows. -/
@[expose] def lift (F : J ⥤ A) (act : ∀ {x y : J}, E x y → (F.obj x ⟶ F.obj y)) :
    AdjoinArrows E ⥤ A := by
  let g := Paths.lift (toPrefunctor E F act)
  have hmap {x y : J} (f : x ⟶ y) : g.map (originalPath E f) = F.map f :=
    Paths.lift_toPath (toPrefunctor E F act)
      (show (⟨x⟩ : Generators E) ⟶ ⟨y⟩ from Sum.inl f)
  refine CategoryTheory.Quotient.lift _ g ?_
  intro x y f f' h
  cases h with
  | id j =>
    rw [hmap, g.map_id]
    exact F.map_id j
  | comp f f' =>
    rw [g.map_comp, hmap, hmap, hmap]
    exact F.map_comp f f'

@[simp] theorem lift_obj_of (F : J ⥤ A) (act : ∀ {x y : J}, E x y → (F.obj x ⟶ F.obj y)) (x : J) :
    (lift E F act).obj ((of E).obj x) = F.obj x := rfl

@[simp] theorem lift_map_of (F : J ⥤ A) (act : ∀ {x y : J}, E x y → (F.obj x ⟶ F.obj y))
    {x y : J} (f : x ⟶ y) : (lift E F act).map ((of E).map f) = F.map f :=
  Paths.lift_toPath _ _

@[simp] theorem lift_map_edge (F : J ⥤ A) (act : ∀ {x y : J}, E x y → (F.obj x ⟶ F.obj y))
    {x y : J} (e : E x y) : (lift E F act).map (edge E e) = act e :=
  Paths.lift_toPath _ _

variable [ModelCategory A]

set_option backward.isDefEq.respectTransparency false in
/-- A strict factorization by pointwise trivial cofibrations and fibrations
on the original category extends to the freely adjoined generators. -/
theorem exists_extendFactorization {X Y : AdjoinArrows E ⥤ A} (f : X ⟶ Y)
    {Q₀ : J ⥤ A} (a : of E ⋙ X ⟶ Q₀) (b : Q₀ ⟶ of E ⋙ Y)
    (fac : a ≫ b = Functor.whiskerLeft (of E) f)
    (hA : ∀ j, trivialCofibrations A (a.app j))
    (hB : ∀ j, Fibration (b.app j)) :
    ∃ (Q : AdjoinArrows E ⥤ A) (i : X ⟶ Q) (p : Q ⟶ Y),
      i ≫ p = f ∧ ∀ j, trivialCofibrations A (i.app j) ∧ Fibration (p.app j) := by
  have facApp (j : J) : a.app j ≫ b.app j = f.app ((of E).obj j) :=
    NatTrans.congr_app fac j
  let sq {j k : J} (e : E j k) :
      CommSq (X.map (edge E e) ≫ a.app k) (a.app j) (b.app k)
        (b.app j ≫ Y.map (edge E e)) :=
    ⟨by rw [Category.assoc, facApp, f.naturality, ← Category.assoc, facApp]⟩
  let hLift (j k : J) : HasLiftingProperty (a.app j) (b.app k) :=
    hasLiftingProperty_of_wfs _ _ (hA j) ((fibration_iff _).1 (hB k))
  let act {j k : J} (e : E j k) : Q₀.obj j ⟶ Q₀.obj k := by
    let := hLift j k
    exact (sq e).lift
  let Q := lift E Q₀ @act
  let i₀ : quotient E ⋙ X ⟶ quotient E ⋙ Q :=
    Paths.liftNatTrans (fun j ↦ a.app j.as) (by
      rintro ⟨j⟩ ⟨k⟩ (g | e)
      · change X.map ((of E).map g) ≫ a.app k = a.app j ≫ Q.map ((of E).map g)
        rw [lift_map_of E Q₀ @act]
        exact a.naturality g
      · change X.map (edge E e) ≫ a.app k = a.app j ≫ Q.map (edge E e)
        rw [lift_map_edge E Q₀ @act]
        let := hLift j k
        exact (sq e).fac_left.symm)
  let p₀ : quotient E ⋙ Q ⟶ quotient E ⋙ Y :=
    Paths.liftNatTrans (fun j ↦ b.app j.as) (by
      rintro ⟨j⟩ ⟨k⟩ (g | e)
      · change Q.map ((of E).map g) ≫ b.app k = b.app j ≫ Y.map ((of E).map g)
        rw [lift_map_of E Q₀ @act]
        exact b.naturality g
      · change Q.map (edge E e) ≫ b.app k = b.app j ≫ Y.map (edge E e)
        rw [lift_map_edge E Q₀ @act]
        let := hLift j k
        exact (sq e).fac_right)
  refine ⟨Q, CategoryTheory.Quotient.natTransLift _ i₀, CategoryTheory.Quotient.natTransLift _ p₀, ?_, ?_⟩
  · ext ⟨⟨j⟩⟩
    exact facApp j
  · rintro ⟨⟨j⟩⟩
    exact ⟨hA j, hB j⟩

end AdjoinArrows

namespace OriginalOrdinaryStrictification

/-- Freely adjoining arrows to an index with a Reedy Karoubi envelope admits
strictification in the original bifibrant nerve. -/
theorem exists_strict_of_adjoin_arrows {J : Type u} [SmallCategory J] (E : J → J → Type u)
    {A : Type v} [Category.{w} A] [ModelCategory A] [EnrichedOrdinaryCategory SSet.{u} A]
    [HasLimitsOfSize.{u,u} A] [HasColimitsOfSize.{u,u} A]
    {R : ReedyCategory (Karoubi J)} (hR : R.HasTrivialEndomorphisms)
    (hA : IsSimplicialModelCategory.{u} A)
    (f : (SSet.uliftFunctor.{v,u}).obj (nerve (AdjoinArrows E)) ⟶ modelBifibrantNerve.{u,v,w} A) :
    ∃ (Q : AdjoinArrows E ⥤ A) (hQ : ∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j)),
      AreHomotopic f (bifibrantDiagramNerve (pointwiseBifibrantDiagram Q hQ)) := by
  let g := cofibrantStrictification hA f
  let r := weakFibrantDiagramReplacement hA g.strict
  obtain ⟨Q₀, a, b, hab, h₀⟩ := ReedyCategory.exists_pointwiseFactorization_of_karoubi hR
    (Functor.whiskerLeft (AdjoinArrows.of E) r.η)
  obtain ⟨Q, i, p, fac, h⟩ := AdjoinArrows.exists_extendFactorization E r.η a b hab
    (fun j ↦ (h₀ j).1) (fun j ↦ (h₀ j).2)
  have hFib (j : AdjoinArrows E) : IsFibrant (Q.obj j) := by
    let := r.fibrant j
    let := (h j).2
    exact isFibrant_of_fibration (p.app j)
  exact exists_strict_of_compatibleReplacement hA f ⟨Q, i, hFib, fun j ↦ (h j).1⟩

end OriginalOrdinaryStrictification

end HigherToposTheory
