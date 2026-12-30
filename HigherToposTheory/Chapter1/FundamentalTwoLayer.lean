module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product

/-!
# The 2-morphism layer of the fundamental n-groupoid

For [HTT Example 1.1.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=21),
use the actual compact-open endpoint-fixed path spaces and their fundamental groupoids.
A square represents a 2-morphism; two squares give the same 2-morphism precisely when
a continuous cube interpolates between them fixing all four side faces. Horizontal
composition uses the standard product isomorphism of fundamental groupoids and the
continuous path-concatenation map, so interchange holds on classes, including identities.
Taking isomorphism classes of the hom-groupoids recovers the 1-morphisms of the
fundamental groupoid with their original composition. This is not a construction of all
coherence data for a bicategory or of the n-truncations in arbitrary degree.
-/

@[expose] public section

open CategoryTheory unitInterval
namespace HigherToposTheory.FundamentalTwoLayer
universe u
variable {X : Type u} [TopologicalSpace X] {x y z : X}

def squarePath {p q : Path x y} (H : p.Homotopy q) : Path p q where
  toFun := H.eval
  continuous_toFun := Path.continuous_uncurry_iff.mp H.continuous
  source' := H.eval_zero
  target' := H.eval_one

def pathSquare {p q : Path x y} (a : Path p q) : p.Homotopy q where
  toFun t := a t.1 t.2
  continuous_toFun := Path.continuous_uncurry_iff.mpr a.continuous
  map_zero_left t := congrArg (fun (b : Path x y) => b t) a.source
  map_one_left t := congrArg (fun (b : Path x y) => b t) a.target
  prop' s t ht := by
    rcases ht with ht | ht
    · subst t; simp
    · rw [Set.mem_singleton_iff] at ht; subst t; simp

def squaresEquivPaths (p q : Path x y) : p.Homotopy q ≃ Path p q where
  toFun := squarePath
  invFun := pathSquare
  left_inv _ := rfl
  right_inv _ := rfl

abbrev HomGroupoid (x y : X) := FundamentalGroupoid (Path x y)
abbrev TwoCell (p q : Path x y) := FundamentalGroupoid.mk p ⟶ FundamentalGroupoid.mk q

def squareClass {p q : Path x y} (H : p.Homotopy q) : TwoCell p q :=
  Path.Homotopic.Quotient.mk (squarePath H)

theorem squareClass_surjective (p q : Path x y) :
    Function.Surjective (@squareClass X _ x y p q) := by
  intro a
  obtain ⟨b,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  exact ⟨pathSquare b, rfl⟩

theorem nonempty_twoCell_iff {p q : Path x y} :
    Nonempty (TwoCell p q) ↔ Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := by
  rw [Path.Homotopic.Quotient.eq]
  constructor
  · rintro ⟨a⟩
    obtain ⟨H, _⟩ := squareClass_surjective p q a
    exact ⟨H⟩
  · rintro ⟨H⟩
    exact ⟨squareClass H⟩

/-- The six prescribed faces of a comparison of squares (cube variables: comparison,
vertical square time, horizontal path time). -/
structure BoundaryCube {p q : Path x y} (H K : p.Homotopy q) where
  fill : C((I × I) × I, X)
  front (s t : I) : fill ((0,s),t) = H (s,t)
  back (s t : I) : fill ((1,s),t) = K (s,t)
  bottom (r t : I) : fill ((r,0),t) = p t
  top (r t : I) : fill ((r,1),t) = q t
  left (r s : I) : fill ((r,s),0) = x
  right (r s : I) : fill ((r,s),1) = y

def cubeOfHomotopy {p q : Path x y} {H K : p.Homotopy q}
    (a : (squarePath H).Homotopy (squarePath K)) : BoundaryCube H K where
  fill := ⟨fun rst => a rst.1 rst.2, Path.continuous_uncurry_iff.mpr a.continuous⟩
  front s t := congrArg (fun (b : Path x y) => b t) (a.apply_zero s)
  back s t := congrArg (fun (b : Path x y) => b t) (a.apply_one s)
  bottom r t := congrArg (fun (b : Path x y) => b t) (a.source r)
  top r t := congrArg (fun (b : Path x y) => b t) (a.target r)
  left r s := (a (r,s)).source
  right r s := (a (r,s)).target

def homotopyOfCube {p q : Path x y} {H K : p.Homotopy q}
    (c : BoundaryCube H K) : (squarePath H).Homotopy (squarePath K) where
  toFun rs := {
    toFun := fun t => c.fill (rs,t)
    continuous_toFun := c.fill.continuous.comp (continuous_const.prodMk continuous_id)
    source' := c.left rs.1 rs.2
    target' := c.right rs.1 rs.2 }
  continuous_toFun := Path.continuous_uncurry_iff.mp c.fill.continuous
  map_zero_left s := by ext t; exact c.front s t
  map_one_left s := by ext t; exact c.back s t
  prop' r s hs := by
    rcases hs with hs | hs
    · subst s; ext t; exact (c.bottom r t).trans (congrArg (fun (b : Path x y) => b t) (squarePath H).source.symm)
    · rw [Set.mem_singleton_iff] at hs; subst s; ext t; exact (c.top r t).trans (congrArg (fun (b : Path x y) => b t) (squarePath H).target.symm)

theorem squareClass_eq_iff_boundaryCube {p q : Path x y} (H K : p.Homotopy q) :
    squareClass H = squareClass K ↔ Nonempty (BoundaryCube H K) := by
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _ ↔ _
  rw [Path.Homotopic.Quotient.eq]
  exact ⟨fun ⟨h⟩ => ⟨cubeOfHomotopy h⟩,fun ⟨h⟩ => ⟨homotopyOfCube h⟩⟩

noncomputable def horizontal (x y z : X) : HomGroupoid x y × HomGroupoid y z ⥤ HomGroupoid x z :=
  FundamentalGroupoidFunctor.prodToProdTop (TopCat.of (Path x y)) (TopCat.of (Path y z)) ⋙
    FundamentalGroupoid.map ⟨fun w => w.1.trans w.2, Path.continuous_trans⟩

theorem horizontal_square {p p' : Path x y} {q q' : Path y z}
    (H : p.Homotopy p') (K : q.Homotopy q') :
    (horizontal x y z).map (X := (FundamentalGroupoid.mk p, FundamentalGroupoid.mk q))
       (Y := (FundamentalGroupoid.mk p', FundamentalGroupoid.mk q')) (squareClass H, squareClass K) =
      squareClass (H.hcomp K) := rfl

noncomputable def hcomp {p p' : Path x y} {q q' : Path y z}
    (h : TwoCell p p') (k : TwoCell q q') : TwoCell (p.trans q) (p'.trans q') :=
  (horizontal x y z).map (X := (FundamentalGroupoid.mk p, FundamentalGroupoid.mk q))
    (Y := (FundamentalGroupoid.mk p', FundamentalGroupoid.mk q')) (h,k)

theorem horizontal_interchange {p₀ p₁ p₂ : Path x y} {q₀ q₁ q₂ : Path y z}
    (h : TwoCell p₀ p₁) (h' : TwoCell p₁ p₂) (k : TwoCell q₀ q₁) (k' : TwoCell q₁ q₂) :
    hcomp (h ≫ h') (k ≫ k') = hcomp h k ≫ hcomp h' k' :=
  (horizontal x y z).map_comp (X := (FundamentalGroupoid.mk p₀, FundamentalGroupoid.mk q₀))
      (Y := (FundamentalGroupoid.mk p₁, FundamentalGroupoid.mk q₁))
      (Z := (FundamentalGroupoid.mk p₂, FundamentalGroupoid.mk q₂)) (h,k) (h',k')

theorem horizontal_id (p : Path x y) (q : Path y z) :
    hcomp (𝟙 (FundamentalGroupoid.mk p)) (𝟙 (FundamentalGroupoid.mk q)) =
      𝟙 (FundamentalGroupoid.mk (p.trans q)) :=
  (horizontal x y z).map_id (FundamentalGroupoid.mk p, FundamentalGroupoid.mk q)

theorem refl_class (p : Path x y) : squareClass (Path.Homotopy.refl p) =
    𝟙 (FundamentalGroupoid.mk p) := rfl

theorem symm_class {p q : Path x y} (H : p.Homotopy q) :
    squareClass H.symm = inv (squareClass H) := by
  rw [← Groupoid.inv_eq_inv]
  rfl

theorem trans_class {p q r : Path x y} (H : p.Homotopy q) (K : q.Homotopy r) :
    squareClass (H.trans K) = squareClass H ≫ squareClass K := by
  apply congrArg Path.Homotopic.Quotient.mk
  ext s t
  change H.trans K (s,t) = ((squarePath H).trans (squarePath K) s) t
  rw [Path.Homotopy.trans_apply, Path.trans_apply]
  split <;> rfl

/-- Taking isomorphism classes in the hom-groupoids recovers precisely the original
fundamental groupoid hom-set; no components of the ambient space are collapsed. -/
noncomputable def truncateMap (x y : X) :
    Quotient (isIsomorphicSetoid (HomGroupoid x y)) → (FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :=
  Quotient.lift (fun p => Path.Homotopic.Quotient.mk p.as)
    (by rintro p q ⟨e⟩; exact nonempty_twoCell_iff.mp ⟨e.hom⟩)

noncomputable def truncation (x y : X) :
    Quotient (isIsomorphicSetoid (HomGroupoid x y)) ≃ (FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :=
  Equiv.ofBijective (truncateMap x y) ⟨by
    intro a b; induction a using Quotient.ind with | _ p =>
      induction b using Quotient.ind with | _ q =>
        intro h
        obtain ⟨f⟩ := nonempty_twoCell_iff.mpr h
        exact Quotient.sound ⟨asIso f⟩,
    by intro a; obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
       exact ⟨Quotient.mk _ (FundamentalGroupoid.mk p),rfl⟩⟩

theorem truncation_horizontal (p : Path x y) (q : Path y z) :
    truncation x z (Quotient.mk _ ((horizontal x y z).obj (FundamentalGroupoid.mk p, FundamentalGroupoid.mk q))) =
      truncation x y (Quotient.mk _ (FundamentalGroupoid.mk p)) ≫
      truncation y z (Quotient.mk _ (FundamentalGroupoid.mk q)) := rfl

end HigherToposTheory.FundamentalTwoLayer