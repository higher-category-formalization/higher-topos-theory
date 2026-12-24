module

public import HigherToposTheory.Chapter1.AbelianCrossedModules
public import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter1.GeometricKanComparison
import LeanFormalizations.Quasicategories.KanReplacement
public import Mathlib.Data.ZMod.Basic

/-!
# Two crossed modules with the same homotopy category

We compare two crossed modules of abelian groups.

* `split`: the zero homomorphism `ℤ/2 → ℤ/2`, with trivial action.
* `twisted`: multiplication by two `ℤ/4 → ℤ/4`, where `g` acts by the sign `(-1) ^ g`.

Both groupoids have two isomorphism classes of objects, forming the group `ℤ/2`, and all
automorphism groups are `ℤ/2`. The two monoidal groupoids are not equivalent, because the class in
`H³(ℤ/2, ℤ/2) = ℤ/2` given by the associator vanishes for `split` and not for `twisted`. The
homotopy category of spaces H does not see this class. The map `splitToTwisted` of nerves is a weak
homotopy equivalence, it preserves the unit, and it is multiplicative up to a homotopy, which need
not be compatible with associativity. So it gives an equivalence of H-enriched homotopy categories
(`splitToTwistedHomotopyFunctor`, `splitToTwistedHomotopyFunctor_isEquivalence`).

The two simplicial categories are the witness for the last assertion of
[HTT Remark 1.1.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=36), April 2017, printed
p. 18, see `HigherToposTheory.Chapter4.HomotopyCategoryCounterexample`.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace AbelianCrossedModule

/-- The crossed module with zero boundary `ℤ/2 → ℤ/2` and trivial action. -/
@[expose] def split : AbelianCrossedModule.{u} where
  Base := ULift.{u} (ZMod 2)
  Fiber := ULift.{u} (ZMod 2)
  boundary := 0
  act _ := AddMonoidHom.id _
  act_zero _ := rfl
  act_add _ _ _ := rfl
  boundary_act _ _ := rfl
  act_boundary _ _ := rfl

/-- The action of `g : ℤ/4` on `ℤ/4` by the sign `(-1) ^ g`. -/
@[expose] def signAct (g : ZMod 4) : ZMod 4 → ZMod 4 := fun x ↦ if g.val % 2 = 0 then x else -x

/-- The crossed module `2 : ℤ/4 → ℤ/4`, on which `g` acts by the sign `(-1) ^ g`. -/
@[expose] def twisted : AbelianCrossedModule.{u} where
  Base := ULift.{u} (ZMod 4)
  Fiber := ULift.{u} (ZMod 4)
  boundary := AddMonoidHom.mk' (fun x ↦ ⟨2 * x.down⟩) fun x y ↦
    congrArg ULift.up (mul_add 2 x.down y.down)
  act g := AddMonoidHom.mk' (fun x ↦ ⟨signAct g.down x.down⟩) fun x y ↦ by
    obtain ⟨g⟩ := g
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    exact congrArg ULift.up ((by decide : ∀ g x y, signAct g (x + y) = signAct g x + signAct g y)
      g x y)
  act_zero x := congrArg ULift.up ((by decide : ∀ x, signAct 0 x = x) x.down)
  act_add g h x := congrArg ULift.up
    ((by decide : ∀ g h x, signAct (g + h) x = signAct g (signAct h x)) g.down h.down x.down)
  boundary_act g x := congrArg ULift.up
    ((by decide : ∀ g x, 2 * signAct g x = 2 * x) g.down x.down)
  act_boundary x y := congrArg ULift.up
    ((by decide : ∀ x y, signAct (2 * x) y = y) x.down y.down)

/-- The representative `0` or `1`. -/
private def lift (g : ZMod 2) : ZMod 4 := g.val
/-- The inclusion of `ℤ/2` in `ℤ/4`. -/
private def double (x : ZMod 2) : ZMod 4 := 2 * x.val
/-- Reduction modulo two. -/
private def red (g : ZMod 4) : ZMod 2 := g.val
/-- The arrow from the representative of the class of `g` to `g`. -/
private def quot (g : ZMod 4) : ZMod 4 := (g.val / 2 : ℕ)
/-- The inverse of `double` on even elements. -/
private def half (x : ZMod 4) : ZMod 2 := (x.val / 2 : ℕ)
/-- The carry in the addition of representatives. -/
private def carry (g h : ZMod 2) : ZMod 4 := (g.val * h.val : ℕ)

/-- The comparison map of the nerves. On objects it takes representatives, and on arrows it is the
inclusion of `ℤ/2` in `ℤ/4`. It is an equivalence of groupoids but not a homomorphism. -/
def splitToTwisted : split.{u}.simplicialGroup ⟶ twisted.{u}.simplicialGroup where
  app n := ↾fun s ↦
    let s : split.{u}.Simplex (Fin (n.unop.len + 1)) := s
    { base := fun i ↦ ⟨lift (s.base i).down⟩
      fiber := fun i j ↦ ⟨double (s.fiber i j).down⟩
      base_eq := fun i j ↦ by
        rw [s.base_eq i j]
        exact congrArg ULift.up ((by decide : ∀ g x, lift (0 + g) = 2 * double x + lift g)
          (s.base i).down (s.fiber i j).down)
      cocycle := fun i j k ↦ by
        rw [← s.cocycle i j k]
        exact congrArg ULift.up ((by decide : ∀ x y, double x + double y = double (x + y))
          (s.fiber i j).down (s.fiber j k).down) }
  naturality _ _ _ := rfl

/-- An inverse equivalence of groupoids. -/
private def twistedToSplit : twisted.{u}.simplicialGroup ⟶ split.{u}.simplicialGroup where
  app n := ↾fun s ↦
    let s : twisted.{u}.Simplex (Fin (n.unop.len + 1)) := s
    { base := fun i ↦ ⟨red (s.base i).down⟩
      fiber := fun i j ↦
        ⟨half ((s.fiber i j).down - (quot (s.base j).down - quot (s.base i).down))⟩
      base_eq := fun i j ↦ by
        rw [s.base_eq i j]
        exact congrArg ULift.up ((by decide : ∀ g x, red (2 * x + g) = 0 + red g)
          (s.base i).down (s.fiber i j).down)
      cocycle := fun i j k ↦ by
        rw [← s.cocycle i j k, s.base_eq j k, s.base_eq i j]
        exact congrArg ULift.up ((by decide : ∀ g x y,
          half (x - (quot (2 * x + g) - quot g)) +
            half (y - (quot (2 * y + (2 * x + g)) - quot (2 * x + g))) =
          half (x + y - (quot (2 * y + (2 * x + g)) - quot g)))
          (s.base i).down (s.fiber i j).down (s.fiber j k).down) }
  naturality _ _ _ := rfl

private theorem splitToTwisted_twistedToSplit :
    splitToTwisted.{u} ≫ twistedToSplit = 𝟙 _ := by
  ext n s
  refine Simplex.ext (K := split) (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
  · exact congrArg ULift.up ((by decide : ∀ g, red (lift g) = g)
      (Simplex.base (K := split) s i).down)
  · exact congrArg ULift.up ((by decide : ∀ g h x,
      half (double x - (quot (lift h) - quot (lift g))) = x)
      (Simplex.base (K := split) s i).down (Simplex.base (K := split) s j).down
      (Simplex.fiber (K := split) s i j).down)

/-- The composite of the inverse with the comparison map is homotopic to the identity. -/
private noncomputable def twistedToSplitHomotopy :
    SSet.Homotopy (twistedToSplit.{u} ≫ splitToTwisted) (𝟙 _) :=
  homotopyOfGauge _ _ (fun s ↦ ⟨quot (Simplex.base (K := twisted) s 0).down⟩) fun n s ↦ by
    refine Simplex.ext (K := twisted) (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
    · exact congrArg ULift.up ((by decide : ∀ g, g = 2 * quot g + lift (red g))
        (Simplex.base (K := twisted) s i).down)
    · have h := congrArg ULift.down (Simplex.base_eq (K := twisted) s i j)
      refine congrArg ULift.up ((by decide : ∀ g h x, h = 2 * x + g →
        x = double (half (x - (quot h - quot g))) + (quot h - quot g))
        (Simplex.base (K := twisted) s i).down (Simplex.base (K := twisted) s j).down
        (Simplex.fiber (K := twisted) s i j).down h)

/-- The comparison map is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_splitToTwisted :
    simplicialGeometricWeakEquivalences splitToTwisted.{u} :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    ⟨twistedToSplit,
      ⟨RelativeMorphism.Homotopy.ofEq <| congrArg _ splitToTwisted_twistedToSplit⟩,
      ⟨twistedToSplitHomotopy⟩⟩

/-- The comparison map is multiplicative up to homotopy. The homotopy at `(g, h)` is the carry in
the addition of the representatives of `g` and `h`. -/
noncomputable def splitToTwistedMultiplicationHomotopy :
    SSet.Homotopy (split.{u}.multiplication ≫ splitToTwisted)
      ((splitToTwisted ⊗ₘ splitToTwisted) ≫ twisted.multiplication) :=
  homotopyOfGauge _ _ (fun s ↦ ⟨carry (Simplex.base (K := split) s.1 0).down
      (Simplex.base (K := split) s.2 0).down⟩) fun n s ↦ by
    refine Simplex.ext (K := twisted) (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
    · exact congrArg ULift.up ((by decide : ∀ g h,
        lift g + lift h = 2 * carry g h + lift (g + h))
        (Simplex.base (K := split) s.1 i).down (Simplex.base (K := split) s.2 i).down)
    · have h₁ := congrArg ULift.down (Simplex.base_eq (K := split) s.1 i j)
      have h₂ := congrArg ULift.down (Simplex.base_eq (K := split) s.2 i j)
      exact congrArg ULift.up ((by decide : ∀ g h x y g' h', g' = 0 + g → h' = 0 + h →
        double x + signAct (lift g) (double y) = double (x + y) + (carry g' h' - carry g h))
        (Simplex.base (K := split) s.1 i).down (Simplex.base (K := split) s.2 i).down
        (Simplex.fiber (K := split) s.1 i j).down (Simplex.fiber (K := split) s.2 i j).down
        (Simplex.base (K := split) s.1 j).down (Simplex.base (K := split) s.2 j).down h₁ h₂)

/-- Homotopic maps agree in the homotopy category of spaces. -/
private theorem localized_map_eq {X Y : SSet.{u}} {f g : X ⟶ Y} (h : SSet.Homotopy f g) :
    toSimplicialGeometricHomotopyCategory.map f = toSimplicialGeometricHomotopyCategory.map g :=
  map_eq_of_homotopy_of_inverts_anodyneExtensions _
    (fun _ _ _ hi ↦ Localization.inverts toSimplicialGeometricHomotopyCategory
      simplicialGeometricWeakEquivalences _
        (simplicialGeometricWeakEquivalences_of_anodyneExtensions hi)) h

/-- The equivalence of H-enriched homotopy categories from `split` to `twisted`. On the hom object
it is the class of the comparison map, which commutes with composition only in H. -/
@[expose] noncomputable def splitToTwistedHomotopyFunctor :
    EnrichedFunctor SimplicialGeometricHomotopyCategory.{u}
      (simplicialGeometricHomotopyEnrichment split.{u}.Delooping)
      (simplicialGeometricHomotopyEnrichment twisted.{u}.Delooping) where
  obj _ := (default : twisted.{u}.Delooping)
  map _ _ := toSimplicialGeometricHomotopyCategory.map splitToTwisted
  map_id x := by
    change (Functor.LaxMonoidal.ε toSimplicialGeometricHomotopyCategory ≫
      toSimplicialGeometricHomotopyCategory.map (eId SSet.{u} (default : split.{u}.Delooping))) ≫
        toSimplicialGeometricHomotopyCategory.map splitToTwisted =
      Functor.LaxMonoidal.ε toSimplicialGeometricHomotopyCategory ≫
        toSimplicialGeometricHomotopyCategory.map (eId SSet.{u} (default : twisted.{u}.Delooping))
    rw [Category.assoc, ← Functor.map_comp]
    rfl
  map_comp x y z := by
    change (Functor.LaxMonoidal.μ toSimplicialGeometricHomotopyCategory _ _ ≫
      toSimplicialGeometricHomotopyCategory.map split.{u}.multiplication) ≫
        toSimplicialGeometricHomotopyCategory.map splitToTwisted =
      (toSimplicialGeometricHomotopyCategory.map splitToTwisted ⊗ₘ
        toSimplicialGeometricHomotopyCategory.map splitToTwisted) ≫
      Functor.LaxMonoidal.μ toSimplicialGeometricHomotopyCategory _ _ ≫
        toSimplicialGeometricHomotopyCategory.map twisted.{u}.multiplication
    rw [Category.assoc, ← Functor.map_comp, localized_map_eq splitToTwistedMultiplicationHomotopy,
      Functor.map_comp, Functor.LaxMonoidal.μ_natural_assoc]

/-- The H-enriched homotopy categories of the simplicial categories of `split` and `twisted` are
equivalent. -/
theorem splitToTwistedHomotopyFunctor_isEquivalence :
    EnrichedEquivalence.IsEquivalence splitToTwistedHomotopyFunctor.{u} := by
  refine (EnrichedEquivalence.isEquivalence_iff _).2 ⟨fun _ _ ↦ ?_, ⟨fun y ↦ ?_⟩⟩
  · exact Localization.inverts toSimplicialGeometricHomotopyCategory
      simplicialGeometricWeakEquivalences _ simplicialGeometricWeakEquivalences_splitToTwisted
  · exact ⟨ForgetEnrichment.of _ (default : split.{u}.Delooping), ⟨Iso.refl y⟩⟩

end AbelianCrossedModule

end HigherToposTheory
