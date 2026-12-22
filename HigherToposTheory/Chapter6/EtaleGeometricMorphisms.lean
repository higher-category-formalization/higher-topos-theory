module

public import HigherToposTheory.Chapter5.ExponentialAdjunctions
public import HigherToposTheory.Chapter6.ArrowsOfRightFibrations
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.ProductFiniteLimits

import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.SliceAdjunction
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Étale geometric morphisms

A geometric morphism `π : Y ⟶ X` of ∞-topoi is *étale* if, up to an equivalence `Y ≃ X_{/U}`, its
inverse image `π^*` is right adjoint to the projection `X_{/U} ⟶ X`. This file proves the criterion
[HTT Proposition 6.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=640): `π` is étale if
and only if

1. `π^*` has a left adjoint `π_!`;
2. `π_!` is conservative;
3. for all `x ⟶ y` in `X`, `z` in `Y` and `π_! z ⟶ y`, the square with corners
   `π_!(π^* x ×_{π^* y} z)`, `π_! z`, `x` and `y` is a pullback square.

The criterion is not specific to ∞-topoi. For ∞-categories `C` and `D` with pullbacks, where `C` has
a final object, it describes the functors `g : D ⟶ C` which are right adjoint to a projection
`D_{/U} ⟶ D` up to an equivalence `C ≃ D_{/U}`.

## Condition (3)

Let `η` be the unit of an adjunction `f ⊣ g`. The third condition is stated for commutative squares,
which are the edges of the ∞-category `Fun(Δ¹, D)` of arrows. A square `τ` in `D` from the arrow
`f(p ⟶ z)` to an arrow `x ⟶ y` has an adjunct: the square `σ` in `C` from `p ⟶ z` to `g(x ⟶ y)`
which is the composite of `g(τ)` with the naturality square of `η` at `p ⟶ z`. This is
`AdjunctionUnitTransformation.IsAdjunctSquare η σ τ`. The condition
`AdjunctionUnitTransformation.AdjunctSquaresPreservePullbacks η` says that `τ` is a pullback square
if `σ` is. A pullback square `σ` is the same as an arrow `x ⟶ y` of `D`, a morphism `z ⟶ g y` (or
its adjunct `f z ⟶ y`) and a choice of the pullback `p = g x ×_{g y} z`, and `τ` is then the square
of the source. So no choice of pullbacks enters the statement.

## Main results

* `IsEtaleInverseImage`, `GeometricMorphism.IsEtale`: the definitions.
* `GeometricMorphism.isEtale_iff_pushforward`: the definition of the source, which is a
  factorization of the direct image.
* `IsEtaleInverseImage.reflectsIsomorphisms`, `IsEtaleInverseImage.adjunctSquaresPreservePullbacks`:
  the criterion is necessary.
* `AdjunctionUnitTransformation.isEtaleInverseImage`: the criterion is sufficient.
* `AdjunctionUnitTransformation.IsUnit.isEtaleInverseImage_iff`,
  `isEtaleInverseImage_iff_exists_leftAdjoint`: the criterion for ∞-categories.
* `GeometricMorphism.isEtale_iff`: HTT Proposition 6.3.5.11.
* `IsInfinityTopos.exists_isEtale_slice`: the geometric morphisms of slices are étale.
* `AdjunctionUnitTransformation.AdjunctSquaresPreservePullbacks.isLimitDiagram_productSpan`:
  `f(g x × z) ≃ x × f z`, [HTT Remark
  6.3.5.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=640).

## The proof

The source shows that `F : C ≃ C_{/1} ⟶ D_{/f(1)}` is an equivalence. It takes the right adjoint `G`
of `F`, which sends `x ⟶ f(1)` to `g x ×_{g f(1)} 1`. The counit of `F ⊣ G` is an equivalence by
(3), and then the unit is an equivalence by (2). Here the functor `G` is constructed as a single
pullback in the ∞-category `Fun(D_{/f(1)}, Fun(Δ¹, C))`, and the adjunction `F ⊣ G` is not needed:
the adjunct of this pullback square is the homotopy `F ∘ G ≃ 1`, and `G ∘ F ≃ 1` because the
naturality squares of the unit of `f ⊣ g` are pullback squares under (2) and (3). -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp
  exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial

universe u v v₁ v₂ v₃ u₁ u₂ u₃

namespace HigherToposTheory

noncomputable section

/-! ### Definitions -/

/-- A functor `g : X ⟶ Y` is an *étale inverse image* if there are an object `U` of `X` and an
equivalence `e : Y ≃ X_{/U}` such that `g ≫ e` is right adjoint to the projection `X_{/U} ⟶ X`. If
`X` has products, then `g` is the functor `x ↦ (x × U ⟶ U)` up to the equivalence `e`. -/
@[expose] def IsEtaleInverseImage {X Y : SSet.{u}} (g : X ⟶ Y) : Prop :=
  ∃ (U : (Δ[0] : SSet.{u}) ⟶ X) (e : Y ⟶ simplicialOvercategory U), categoricalEquivalences e ∧
    IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection U) (g ≫ e)

variable {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}

/-- Let `η` be a transformation `𝟙 ⟶ g ∘ f`. Let `τ` be a commutative square in `D` from the arrow
`f(w)` to the arrow `d`, for an arrow `w` of `C`. A square `σ` in `C` from `w` to `g(d)` is
*adjunct* to `τ` if it is the composite of the naturality square `w ⟶ g(f(w))` of `η` and of the
square `g(τ)`, as morphisms of `Fun(Δ¹, C)`. -/
@[expose] def AdjunctionUnitTransformation.IsAdjunctSquare (η : AdjunctionUnitTransformation f g)
    {w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {d : ((ihom (Δ[1] : SSet.{u})).obj D) _⦋0⦌}
    (σ : Edge w (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌) d))
    (τ : Edge (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) w) d) : Prop :=
  Nonempty (Edge.CompStruct ((η.postcompose Δ[1]).component w)
    (τ.map ((ihom (Δ[1] : SSet.{u})).map g)) σ)

/-- Condition (3) of [HTT Proposition
6.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=640), for the unit `η` of an
adjunction `f ⊣ g`: if a square `σ` from `p ⟶ z` to `g(x ⟶ y)` in `C` is a pullback square, then the
adjunct square from `f(p) ⟶ f(z)` to `x ⟶ y` in `D` is a pullback square.

This is the condition of the source. There one is given `x ⟶ y` in `D`, `z` in `C` and `f z ⟶ y`,
and `p` is the fibre product `g x ×_{g y} z` along the adjunct `z ⟶ g y`. The pullback square `σ`
consists of these data and of a choice of the fibre product, and the *induced diagram* of the source
is the square `τ` whose adjunct is `σ`. It exists by
`AdjunctionUnitTransformation.IsUnit.exists_isAdjunctSquare`. -/
@[expose] def AdjunctionUnitTransformation.AdjunctSquaresPreservePullbacks
    (η : AdjunctionUnitTransformation f g) : Prop :=
  ∀ ⦃w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌⦄ ⦃d : ((ihom (Δ[1] : SSet.{u})).obj D) _⦋0⦌⦄
    (σ : Edge w (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌) d))
    (τ : Edge (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) w) d), η.IsAdjunctSquare σ τ →
      IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm σ.edge)) →
        IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm τ.edge))

/-! ### Preliminaries on homotopy categories -/

section Ordinary

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {A' : Type u₃} [Category.{v₃} A'] {F : A ⥤ B} {G : B ⥤ A} {E : A ⥤ A'} {P : A' ⥤ B}

/-- Let `F` be left adjoint to `G` and let `P` be left adjoint to `G ⋙ E`, where `E` is fully
faithful. Then `F` is isomorphic to `E ⋙ P`, compatibly with the adjunctions. -/
private theorem exists_iso_of_adjunctions (adj : F ⊣ G) (adj' : P ⊣ G ⋙ E) (hE : E.FullyFaithful) :
    ∃ i : F ≅ E ⋙ P, ∀ (a : A) (b : B) (τ : F.obj a ⟶ b),
      τ = i.hom.app a ≫ P.map (E.map (adj.homEquiv a b τ)) ≫ adj'.counit.app b := by
  let adj₃ : E ⋙ P ⊣ G := adj'.restrictFullyFaithful hE (Functor.FullyFaithful.id B)
    (Functor.rightUnitor _).symm (Functor.leftUnitor _)
  let i := adj.leftAdjointUniq adj₃
  refine ⟨i, fun a b τ ↦ ?_⟩
  have h₁ : i.hom.app (G.obj b) ≫ adj'.counit.app b = adj.counit.app b := by
    have h := adj.leftAdjointUniq_hom_app_counit adj₃ b
    have h' : adj₃.counit.app b = adj'.counit.app b := by
      have := adj'.map_restrictFullyFaithful_counit_app hE (Functor.FullyFaithful.id B)
        (Functor.rightUnitor _).symm (Functor.leftUnitor _) b
      simpa using this
    rwa [h'] at h
  have h₂ : i.hom.app a ≫ P.map (E.map (adj.homEquiv a b τ)) =
      F.map (adj.homEquiv a b τ) ≫ i.hom.app (G.obj b) :=
    (i.hom.naturality (adj.homEquiv a b τ)).symm
  rw [← Category.assoc, h₂, Category.assoc, h₁]
  exact ((adj.homEquiv a b).symm_apply_apply τ).symm.trans (adj.homEquiv_counit ..)

/-- Let `ε : P(h) ⟶ d` have the uniqueness property of a counit, and let `ψ : h ⟶ w` be a morphism
such that `ε` factors as `P(ψ) ≫ κ`. If `T` inverts `P(ψ)` and an endomorphism `χ` of `w` is
invertible as soon as `P(χ) ≫ κ = κ` and `T` inverts `P(χ)`, then `ψ` is invertible. -/
private theorem isIso_of_counit_factorization {P : A ⥤ B} {T : B ⥤ A'} {h w : A} {d : B}
    {ε : P.obj h ⟶ d} {κ : P.obj w ⟶ d} {ψ : h ⟶ w} {φ : w ⟶ h} (hψ : P.map ψ ≫ κ = ε)
    (hφ : P.map φ ≫ ε = κ) (hun : ∀ φ : h ⟶ h, P.map φ ≫ ε = ε → φ = 𝟙 h)
    (hT : IsIso (T.map (P.map ψ)))
    (hw : ∀ χ : w ⟶ w, P.map χ ≫ κ = κ → IsIso (T.map (P.map χ)) → IsIso χ) : IsIso ψ := by
  have h₁ : ψ ≫ φ = 𝟙 h := hun _ (by rw [P.map_comp, Category.assoc, hφ, hψ])
  have hTφ : IsIso (T.map (P.map φ)) := by
    have h₂ : T.map (P.map ψ) ≫ T.map (P.map φ) = 𝟙 _ := by
      rw [← T.map_comp, ← P.map_comp, h₁, P.map_id, T.map_id]
    exact IsIso.of_isIso_fac_left h₂
  have h₂ : IsIso (φ ≫ ψ) := by
    refine hw _ (by rw [P.map_comp, Category.assoc, hψ, hφ]) ?_
    rw [P.map_comp, T.map_comp]
    infer_instance
  have : IsSplitEpi ψ := ⟨⟨inv (φ ≫ ψ) ≫ φ, by simp⟩⟩
  have : IsSplitMono ψ := ⟨⟨φ, h₁⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

end Ordinary

/-- Invertibility of the class of an edge depends only on the underlying simplex. -/
private theorem isIso_homMk_congr {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {a : Edge x y}
    {a' : Edge x' y'} (h : a.edge = a'.edge) : IsIso (homMk a) ↔ IsIso (homMk a') := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg (X.δ 1) h).trans a'.src_eq)
  obtain rfl : y = y' := a.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans a'.tgt_eq)
  rw [Edge.ext h]

private theorem exists_homMk_eq {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : ∃ e : Edge x y, homMk e = φ :=
  exists_edge_of_homotopyCategory_hom φ

private theorem mapHomotopyCategory_comp_eq {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    mapHomotopyCategory (a ≫ b) = mapHomotopyCategory a ⋙ mapHomotopyCategory b :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp a b)

/-- If `a ≫ b = c ≫ d`, then `b` inverts the image under `a` of a morphism if and only if `d`
inverts its image under `c`. -/
private theorem isIso_map_iff_of_comm {W X Y Z : SSet.{u}} [W.Quasicategory] {a : W ⟶ X}
    {b : X ⟶ Z} {c : W ⟶ Y} {d : Y ⟶ Z} (h : a ≫ b = c ≫ d) {x y : W.HomotopyCategory}
    (φ : x ⟶ y) :
    IsIso ((mapHomotopyCategory b).map ((mapHomotopyCategory a).map φ)) ↔
      IsIso ((mapHomotopyCategory d).map ((mapHomotopyCategory c).map φ)) := by
  induction x using HomotopyCategory.rec with | mk x => ?_
  induction y using HomotopyCategory.rec with | mk y => ?_
  obtain ⟨e, rfl⟩ := exists_homMk_eq φ
  exact isIso_homMk_congr (a := (e.map a).map b) (a' := (e.map c).map d)
    (ConcreteCategory.congr_hom (congr_app h (op ⦋1⦌)) e.edge)

/-- A right fibration is conservative. -/
private theorem reflectsIsomorphisms_of_isRightFibration {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {p : X ⟶ Y} (hp : IsRightFibration p) :
    (mapHomotopyCategory p).ReflectsIsomorphisms where
  reflects {x y} φ hφ := by
    induction x using HomotopyCategory.rec with | mk x => ?_
    induction y using HomotopyCategory.rec with | mk y => ?_
    obtain ⟨e, rfl⟩ := exists_homMk_eq φ
    exact isIso_homMk_of_isRightFibration p hp e hφ

/-- Postcomposition with a conservative functor is conservative. -/
private theorem reflectsIsomorphisms_ihom_map {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ Y} (hp : (mapHomotopyCategory p).ReflectsIsomorphisms) (K : SSet.{u}) :
    (mapHomotopyCategory ((ihom K).map p)).ReflectsIsomorphisms where
  reflects {x y} φ hφ := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).2 fun k ↦ ?_
    have h := (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).1 hφ k
    have := (isIso_map_iff_of_comm (ihom_map_comp_evalAtVertex k p) φ).1 h
    exact hp.reflects ((mapHomotopyCategory (evalAtVertex k X)).map φ)

/-! ### Étale morphisms satisfy the criterion -/

section Counit

variable {S X : SSet.{u}} [S.Quasicategory] [X.Quasicategory] {p : S ⟶ X}

private abbrev arr (h : C ⟶ D) : ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory ⥤
    ((ihom (Δ[1] : SSet.{u})).obj D).HomotopyCategory :=
  mapHomotopyCategory ((ihom (Δ[1] : SSet.{u})).map h)

omit [X.Quasicategory] in
/-- An edge between equal vertices whose underlying simplex is degenerate. -/
private theorem exists_edge_eq_id {x y : X _⦋0⦌} (h : x = y) :
    ∃ e : Edge x y, e.edge = (Edge.id x).edge ∧
      homMk e = eqToHom (congrArg HomotopyCategory.mk h) := by
  subst h
  exact ⟨Edge.id x, rfl, HomotopyCategory.homMk_id x⟩

omit [X.Quasicategory] in
private theorem eqToHom_comp_homMk {x x' z : X _⦋0⦌} (a : Edge x z) (b : Edge x' z)
    (h : a.edge = b.edge) (h' : HomotopyCategory.mk x = HomotopyCategory.mk x') :
    eqToHom h' ≫ homMk b = homMk a := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg (X.δ 1) h).trans b.src_eq)
  rw [Edge.ext h, eqToHom_refl, Category.id_comp]

/-- Let `p : S ⟶ X` be a right fibration, where `X` has pullbacks. Let `ε` be a morphism from the
image of an arrow `h` of `S` to an arrow `d` of `X`, with the universal property of a counit. Then
`ε` is a pullback square. -/
private theorem cartesianMorphisms_of_universal (hp : IsRightFibration p)
    (hX : IsCartesianFibration (arrowEndpoint X 1))
    {h : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌} {d : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌}
    (ε : (arr p).obj (HomotopyCategory.mk h) ⟶ HomotopyCategory.mk d)
    (hex : ∀ (w : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌)
      (κ : (arr p).obj (HomotopyCategory.mk w) ⟶ HomotopyCategory.mk d),
      ∃ φ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk h, (arr p).map φ ≫ ε = κ)
    (hun : ∀ φ : HomotopyCategory.mk h ⟶ HomotopyCategory.mk h, (arr p).map φ ≫ ε = ε → φ = 𝟙 _) :
    cartesianMorphisms (arrowEndpoint X 1) ε := by
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have hcomm (w : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌) :
      (arrowEndpoint X 1).app (op ⦋0⦌) (((ihom (Δ[1] : SSet.{u})).map p).app (op ⦋0⦌) w) =
        p.app (op ⦋0⦌) ((arrowEndpoint S 1).app (op ⦋0⦌) w) :=
    ConcreteCategory.congr_hom (congr_app (arrowEndpoint_postcomp 1 p) (op ⦋0⦌)) w
  obtain ⟨ε, rfl⟩ : ∃ e : Edge (((ihom (Δ[1] : SSet.{u})).map p).app (op ⦋0⦌) h) d,
    homMk e = ε := exists_homMk_eq ε
  -- Factor `ε` through a pullback square `κ` with the same targets.
  obtain ⟨k, κ, hk, hκt, hκ⟩ := hX.exists_cartesian_edge (ε.map (arrowEndpoint X 1))
  obtain ⟨w, rfl, hw⟩ := hp.exists_arrow k _ (hk.trans (hcomm h))
  obtain ⟨γ, hγ, -⟩ := exists_edge_eq_id hw.symm
  obtain ⟨β, hβ, hβ'⟩ := exists_edge_eq_id hk.symm
  obtain ⟨δ, hδ, hδt⟩ := ((cartesianMorphisms_homMk_iff κ).1 hκ).exists_edge_factorization ε β (by
    rw [hβ']
    exact eqToHom_comp_homMk _ _ hκt.symm _)
  obtain ⟨ψ, hψ, -⟩ := hp.exists_arrow_edge δ γ (by
    rw [hδt, hβ, Edge.map_edge, hγ, hcomm h]
    exact (congrArg Edge.edge (Edge.map_id _ p)).symm)
  obtain ⟨φ, hφ⟩ := hex w (homMk κ)
  have hPψ : (arr p).map (homMk ψ) = homMk δ := congrArg homMk hψ
  let κ' : (arr p).obj (HomotopyCategory.mk w) ⟶ HomotopyCategory.mk d := homMk κ
  have h₁ : IsIso (homMk ψ) := by
    refine isIso_of_counit_factorization (P := arr p)
      (T := mapHomotopyCategory (arrowEndpoint X 1)) (κ := κ') (φ := φ)
      ((congrArg (· ≫ κ') hPψ).trans hδ) hφ hun ?_ fun χ h₁ h₂ ↦ ?_
    · rw [hPψ]
      change IsIso (homMk (δ.map (arrowEndpoint X 1)))
      rw [hδt, hβ']
      exact (eqToIso (congrArg HomotopyCategory.mk hk.symm)).isIso_hom
    · have h₃ : IsIso ((arr p).map χ) := by
        refine (isIso_iff_cartesianMorphisms (p := arrowEndpoint X 1) _).2 ⟨?_, h₂⟩
        exact (cartesianMorphisms_comp_iff hκ).1 (h₁.symm ▸ hκ)
      exact (reflectsIsomorphisms_of_isRightFibration
        (isRightFibration_ihom_map (Δ[1] : SSet.{u}) hp)).reflects χ
  have h₂ : IsIso (homMk δ) := by
    rw [← hPψ]
    exact Functor.map_isIso (arr p) (homMk ψ)
  rw [← hδ]
  exact (cartesianMorphisms_isIso_comp_iff (p := arrowEndpoint X 1) (hφ := h₂) _ _).2 hκ

/-- Let `p : S ⟶ X` be a right fibration, where `X` has pullbacks. The naturality squares of a
counit of an adjunction with left adjoint `p` are pullback squares. -/
private theorem cartesianMorphisms_counit (hp : IsRightFibration p)
    (hX : IsCartesianFibration (arrowEndpoint X 1))
    {H : ((ihom (Δ[1] : SSet.{u})).obj X).HomotopyCategory ⥤
      ((ihom (Δ[1] : SSet.{u})).obj S).HomotopyCategory} (adj : arr p ⊣ H)
    (d : ((ihom (Δ[1] : SSet.{u})).obj X).HomotopyCategory) :
    cartesianMorphisms (arrowEndpoint X 1) (adj.counit.app d) := by
  refine cartesianMorphisms_of_universal (h := (H.obj d).as.as) (d := d.as.as) hp hX
    (adj.counit.app d) (fun w κ ↦ ⟨adj.homEquiv _ _ κ, ?_⟩) fun φ hφ ↦ ?_
  · exact (adj.homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)
  · refine (adj.homEquiv _ _).symm.injective ?_
    refine (adj.homEquiv_counit ..).trans (hφ.trans ?_)
    refine Eq.trans ?_ (adj.homEquiv_counit ..).symm
    exact ((congrArg (· ≫ adj.counit.app d) ((arr p).map_id (H.obj d))).trans
      (Category.id_comp _)).symm

end Counit

/-- The transpose of a square is its image under an ordinary adjunction. -/
private theorem isAdjunctSquare_iff [C.Quasicategory] (η : AdjunctionUnitTransformation f g)
    {adj : arr f ⊣ arr g}
    (hadj : ∀ w, adj.unit.app (HomotopyCategory.mk w) = homMk ((η.postcompose Δ[1]).component w))
    {w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {d : ((ihom (Δ[1] : SSet.{u})).obj D) _⦋0⦌}
    (σ : Edge w (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌) d))
    (τ : Edge (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) w) d) :
    η.IsAdjunctSquare σ τ ↔
      adj.homEquiv (HomotopyCategory.mk w) (HomotopyCategory.mk d) (homMk τ) = homMk σ := by
  have h : adj.homEquiv (HomotopyCategory.mk w) (HomotopyCategory.mk d) (homMk τ) =
      homMk ((η.postcompose Δ[1]).component w) ≫ homMk (τ.map ((ihom (Δ[1] : SSet.{u})).map g)) :=
    (adj.homEquiv_unit ..).trans (congrArg (· ≫ (arr g).map (homMk τ)) (hadj w))
  rw [h]
  exact ⟨fun ⟨t⟩ ↦ homMk_comp_homMk t, fun h ↦ compStruct_of_homMk_comp_eq h⟩

private theorem isPullbackSquare_uncurry_iff [C.Quasicategory]
    {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (e : Edge v w) :
    IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm e.edge)) ↔
      cartesianMorphisms (arrowEndpoint C 1) (homMk e) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  rw [cartesianMorphisms_homMk_iff, isCartesianEdge_arrowTarget_iff_isPullbackSquare]

/-- The squares adjunct to pullback squares are pullback squares if and only if the same holds for
the transposition of an ordinary adjunction with the same unit. -/
private theorem adjunctSquaresPreservePullbacks_iff [C.Quasicategory] [D.Quasicategory]
    (η : AdjunctionUnitTransformation f g) {adj : arr f ⊣ arr g}
    (hadj : ∀ w, adj.unit.app (HomotopyCategory.mk w) =
      homMk ((η.postcompose Δ[1]).component w)) :
    η.AdjunctSquaresPreservePullbacks ↔ ∀ w d (τ : (arr f).obj w ⟶ d),
      cartesianMorphisms (arrowEndpoint C 1) (adj.homEquiv w d τ) →
        cartesianMorphisms (arrowEndpoint D 1) τ := by
  constructor
  · intro h w d τ hτ
    induction w using HomotopyCategory.rec with | mk w => ?_
    induction d using HomotopyCategory.rec with | mk d => ?_
    obtain ⟨τ, rfl⟩ : ∃ e : Edge (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) w) d,
      homMk e = τ := exists_homMk_eq τ
    obtain ⟨σ, hσ⟩ : ∃ e : Edge w (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌) d),
      homMk e = adj.homEquiv (HomotopyCategory.mk w) (HomotopyCategory.mk d) (homMk τ) :=
      exists_homMk_eq _
    refine (isPullbackSquare_uncurry_iff τ).1 (h σ τ ((isAdjunctSquare_iff η hadj σ τ).2 hσ.symm)
      ((isPullbackSquare_uncurry_iff σ).2 ?_))
    exact hσ.symm ▸ hτ
  · intro h w d σ τ hστ hσ
    refine (isPullbackSquare_uncurry_iff τ).2
      (h (HomotopyCategory.mk w) (HomotopyCategory.mk d) _ ?_)
    exact ((isAdjunctSquare_iff η hadj σ τ).1 hστ).symm ▸ (isPullbackSquare_uncurry_iff σ).1 hσ

/-- Equivalences preserve pullback squares. -/
private theorem cartesianMorphisms_map_equivalence [C.Quasicategory] [D.Quasicategory]
    (hf : categoricalEquivalences f) {v w : ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory}
    {φ : v ⟶ w} (hφ : cartesianMorphisms (arrowEndpoint C 1) φ) :
    cartesianMorphisms (arrowEndpoint D 1) ((arr f).map φ) := by
  induction v using HomotopyCategory.rec with | mk v => ?_
  induction w using HomotopyCategory.rec with | mk w => ?_
  obtain ⟨e, rfl⟩ := exists_homMk_eq φ
  refine (isPullbackSquare_uncurry_iff (e.map ((ihom (Δ[1] : SSet.{u})).map f))).1 ?_
  have h := (isPullbackSquare_uncurry_iff e).2 hφ
  have h' := (isLimitDiagram_comp_iff_of_categoricalEquivalences hf _).2 h
  rw [Category.assoc, ← uncurry_natural_right, SSet.yonedaEquiv_symm_comp] at h'
  exact h'

/-- Every left adjoint of an étale inverse image is conservative: up to an equivalence it is the
projection of an overcategory, which is a right fibration. This is condition (2) of [HTT Proposition
6.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=640). -/
theorem IsEtaleInverseImage.reflectsIsomorphisms [C.Quasicategory] [D.Quasicategory]
    (hg : IsEtaleInverseImage g) (hf : IsQuasicategoryLeftAdjoint f g) :
    (mapHomotopyCategory f).ReflectsIsomorphisms := by
  obtain ⟨U, e, he, hU⟩ := hg
  let : (simplicialOvercategory U).Quasicategory := quasicategory_simplicialOvercategory U
  obtain ⟨adj⟩ := hf.nonempty_adjunction
  obtain ⟨adj'⟩ := hU.nonempty_adjunction
  let : (mapHomotopyCategory e).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he
      ).isEquivalence_mapHomotopyCategory
  obtain ⟨i, -⟩ := exists_iso_of_adjunctions adj
    (adj'.ofNatIsoRight (eqToIso (mapHomotopyCategory_comp_eq g e)))
    (Functor.FullyFaithful.ofFullyFaithful _)
  have := reflectsIsomorphisms_of_isRightFibration
    (isRightFibration_simplicialOvercategoryProjection U)
  exact reflectsIsomorphisms_of_iso i.symm

/-- For an étale inverse image `g`, the adjunct of a pullback square is a pullback square. This is
condition (3) of [HTT Proposition
6.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=640). For a projection
`p : D_{/U} ⟶ D`, a square over `p` is a pullback square if and only if its image in `D` is, and the
counit squares of `p` are pullback squares. -/
theorem IsEtaleInverseImage.adjunctSquaresPreservePullbacks [C.Quasicategory] [D.Quasicategory]
    (hg : IsEtaleInverseImage g) (hD : IsCartesianFibration (arrowEndpoint D 1))
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) :
    η.AdjunctSquaresPreservePullbacks := by
  have : InnerFibration (arrowEndpoint D 1) := arrowTarget_innerFibration
  obtain ⟨U, e, he, hU⟩ := hg
  let : (simplicialOvercategory U).Quasicategory := quasicategory_simplicialOvercategory U
  have hp := isRightFibration_simplicialOvercategoryProjection U
  obtain ⟨adj, hadj⟩ := η.exists_adjunction_postcompose hη Δ[1]
  obtain ⟨η', hη'⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hU
  obtain ⟨adj', -⟩ := η'.exists_adjunction_postcompose hη' Δ[1]
  have he' : ∀ K : SSet.{u}, SimplicialMap.IsCategoricalEquivalence ((ihom K).map e) :=
    ((categoricalEquivalence_functorSpaces_tfae e).out 1 2).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he)
  let : (arr e).IsEquivalence := (he' Δ[1]).isEquivalence_mapHomotopyCategory
  have hcomp : arr (g ≫ e) = arr g ⋙ arr e :=
    (congrArg mapHomotopyCategory ((ihom (Δ[1] : SSet.{u})).map_comp g e)).trans
      (mapHomotopyCategory_comp_eq _ _)
  let adj'' : arr (simplicialOvercategoryProjection U) ⊣ arr g ⋙ arr e :=
    adj'.ofNatIsoRight (eqToIso hcomp)
  obtain ⟨i, hi⟩ := exists_iso_of_adjunctions adj adj'' (Functor.FullyFaithful.ofFullyFaithful _)
  refine (adjunctSquaresPreservePullbacks_iff η hadj).2 fun w d τ hτ ↦ ?_
  rw [hi w d τ]
  refine (cartesianMorphisms_isIso_comp_iff _ _).2 ?_
  refine (cartesianMorphisms_comp_iff (cartesianMorphisms_counit hp hD adj'' d)).2 ?_
  exact (hp.cartesianMorphisms_arrows_iff hD _).2 (cartesianMorphisms_map_equivalence he hτ)

/-! ### The criterion is sufficient -/

/-- Every morphism factors as a morphism whose image under `p` is an isomorphism, followed by a
Cartesian morphism. -/
private theorem exists_cartesian_factorization {X S : SSet.{u}} [S.Quasicategory] {p : X ⟶ S}
    (hp : IsCartesianFibration p) {x z : X.HomotopyCategory} (χ : x ⟶ z) :
    ∃ (y : X.HomotopyCategory) (δ : x ⟶ y) (κ : y ⟶ z), δ ≫ κ = χ ∧ cartesianMorphisms p κ ∧
      IsIso ((mapHomotopyCategory p).map δ) := by
  have : InnerFibration p := hp.1
  have : X.Quasicategory := quasicategory_of_innerFibration p
  induction x using HomotopyCategory.rec with | mk x => ?_
  induction z using HomotopyCategory.rec with | mk z => ?_
  obtain ⟨c, rfl⟩ := exists_homMk_eq χ
  obtain ⟨y, κ, hy, hκt, hκ⟩ := hp.exists_cartesian_edge (c.map p)
  obtain ⟨β, -, hβ⟩ := exists_edge_eq_id hy.symm
  obtain ⟨δ, hδ, hδp⟩ := ((cartesianMorphisms_homMk_iff κ).1 hκ).exists_edge_factorization c β (by
    rw [hβ]
    exact eqToHom_comp_homMk _ _ hκt.symm _)
  refine ⟨_, homMk δ, homMk κ, hδ, hκ, ?_⟩
  change IsIso (homMk (δ.map p))
  rw [hδp, hβ]
  exact (eqToIso (congrArg HomotopyCategory.mk hy.symm)).isIso_hom

/-- Two Cartesian edges with the same target and the same image have isomorphic sources. -/
private theorem nonempty_iso_of_cartesian {X S : SSet.{u}} [S.Quasicategory] {p : X ⟶ S}
    [InnerFibration p] {x y z z' : X _⦋0⦌} (hz : z = z') (a : Edge x z) (b : Edge y z')
    (ha : cartesianMorphisms p (homMk a)) (hb : cartesianMorphisms p (homMk b))
    (h : (a.map p).edge = (b.map p).edge) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  subst hz
  have hxy : p.app (op ⦋0⦌) x = p.app (op ⦋0⦌) y := by
    rw [← (a.map p).src_eq, h, Edge.src_eq]
  obtain ⟨β, -, hβ⟩ := exists_edge_eq_id hxy
  obtain ⟨φ, hφ, hφp⟩ := ((cartesianMorphisms_homMk_iff b).1 hb).exists_edge_factorization a β (by
    rw [hβ]
    exact eqToHom_comp_homMk _ _ h _)
  have : IsIso (homMk φ) := by
    refine (isIso_iff_cartesianMorphisms (p := p) _).2
      ⟨(cartesianMorphisms_comp_iff hb).1 (hφ ▸ ha), ?_⟩
    change IsIso (homMk (φ.map p))
    rw [hφp, hβ]
    exact (eqToIso (congrArg HomotopyCategory.mk hxy)).isIso_hom
  exact ⟨asIso (homMk φ)⟩

/-- A categorical equivalence has an inverse up to homotopy. -/
private theorem exists_homotopyInverse {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {e : A ⟶ B} (he : categoricalEquivalences e) :
    ∃ e' : B ⟶ A, AreHomotopic (e ≫ e') (𝟙 A) ∧ AreHomotopic (e' ≫ e) (𝟙 B) := by
  obtain ⟨e', h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨e', (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

section Sufficiency

variable [C.Quasicategory] [D.Quasicategory]

/-- Under the conditions of the criterion, the naturality squares of the unit are pullback
squares. -/
private theorem cartesianMorphisms_unit (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : (mapHomotopyCategory f).ReflectsIsomorphisms) (η : AdjunctionUnitTransformation f g)
    (hη : η.IsUnit) (h : η.AdjunctSquaresPreservePullbacks)
    (w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    cartesianMorphisms (arrowEndpoint C 1) (homMk ((η.postcompose Δ[1]).component w)) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  have : InnerFibration (arrowEndpoint D 1) := arrowTarget_innerFibration
  obtain ⟨adj, hadj⟩ := η.exists_adjunction_postcompose hη Δ[1]
  have h' := (adjunctSquaresPreservePullbacks_iff η hadj).1 h
  suffices H : ∀ w, cartesianMorphisms (arrowEndpoint C 1) (adj.unit.app w) from hadj w ▸ H _
  intro w
  obtain ⟨y, δ, κ, hδκ, hκ, hδ⟩ := exists_cartesian_factorization hC (adj.unit.app w)
  let τ : (arr f).obj y ⟶ (arr f).obj w := (adj.homEquiv _ _).symm κ
  have hτ : cartesianMorphisms (arrowEndpoint D 1) τ :=
    h' _ _ _ (((adj.homEquiv _ _).apply_symm_apply κ).symm ▸ hκ)
  have hτ' : (arr f).map δ ≫ τ = 𝟙 _ := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
    exact hδκ.trans (adj.homEquiv_id _).symm
  have hδ' : IsIso ((mapHomotopyCategory (arrowEndpoint D 1)).map ((arr f).map δ)) := by
    refine (isIso_map_iff_of_comm (arrowEndpoint_postcomp 1 f) δ).2 ?_
    exact Functor.map_isIso (mapHomotopyCategory f) _
  have hτt : IsIso ((mapHomotopyCategory (arrowEndpoint D 1)).map τ) := by
    have h₁ : (mapHomotopyCategory (arrowEndpoint D 1)).map ((arr f).map δ) ≫
        (mapHomotopyCategory (arrowEndpoint D 1)).map τ = 𝟙 _ := by
      rw [← Functor.map_comp, hτ']
      exact CategoryTheory.Functor.map_id _ _
    exact IsIso.of_isIso_fac_left h₁
  have hτi : IsIso τ := (isIso_iff_cartesianMorphisms (p := arrowEndpoint D 1) τ).2 ⟨hτ, hτt⟩
  have hFδ : IsIso ((arr f).map δ) := IsIso.of_isIso_fac_right hτ'
  have hδi : IsIso δ := (reflectsIsomorphisms_ihom_map hf Δ[1]).reflects δ
  rw [← hδκ]
  exact (cartesianMorphisms_isIso_comp_iff _ _).2 hκ

omit [C.Quasicategory] in
private theorem homMk_eq_eqToHom {x y z : C _⦋0⦌} (a : Edge x y) (b : Edge z z)
    (h : a.edge = b.edge) (hb : homMk b = 𝟙 _)
    (hxy : HomotopyCategory.mk x = HomotopyCategory.mk y) : homMk a = eqToHom hxy := by
  obtain rfl : x = z := a.src_eq.symm.trans ((congrArg (C.δ 1) h).trans b.src_eq)
  obtain rfl : y = x := a.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans b.tgt_eq)
  rw [Edge.ext h, hb, eqToHom_refl]

omit [C.Quasicategory] [D.Quasicategory] in
private theorem app_eq_app {W X Y Z : SSet.{u}} {a : W ⟶ X} {b : X ⟶ Z} {c : W ⟶ Y} {d : Y ⟶ Z}
    (h : a ≫ b = c ≫ d) {n : ℕ} (x : W _⦋n⦌) :
    b.app (op ⦋n⦌) (a.app (op ⦋n⦌) x) = d.app (op ⦋n⦌) (c.app (op ⦋n⦌) x) :=
  ConcreteCategory.congr_hom (congr_app h (op ⦋n⦌)) x

/-- Edges with the same underlying simplices form triangles simultaneously. -/
private theorem nonempty_compStruct_congr {X : SSet.{u}} {x y z x' y' z' : X _⦋0⦌} {a : Edge x y}
    {b : Edge y z} {c : Edge x z} {a' : Edge x' y'} {b' : Edge y' z'} {c' : Edge x' z'}
    (t : Edge.CompStruct a b c) (ha : a.edge = a'.edge) (hb : b.edge = b'.edge)
    (hc : c.edge = c'.edge) : Nonempty (Edge.CompStruct a' b' c') :=
  ⟨Edge.CompStruct.mk t.simplex (t.d₂.trans ha) (t.d₀.trans hb) (t.d₁.trans hc)⟩

/-- Let `u` be a family of arrows of `D`, indexed by `K`, whose family of targets is `f(c)` for a
family `c` of objects of `C`. Let `κ : w ⟶ g(u)` be the pullback of `g(u)` along the unit
`c ⟶ g(f(c))`. Then the adjunct `τ : f(w) ⟶ u` of `κ` can be chosen over the identity of `f(c)`, and
it is an equivalence. -/
private theorem exists_adjunct_family (hC : IsCartesianFibration (arrowEndpoint C 1))
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) (h : η.AdjunctSquaresPreservePullbacks)
    {K : SSet.{u}} (u : ((ihom K).obj ((ihom (Δ[1] : SSet.{u})).obj D)) _⦋0⦌)
    (c : ((ihom K).obj C) _⦋0⦌)
    (hu : ((ihom K).map (arrowEndpoint D 1)).app (op ⦋0⦌) u = ((ihom K).map f).app (op ⦋0⦌) c) :
    ∃ (w : ((ihom K).obj ((ihom (Δ[1] : SSet.{u})).obj C)) _⦋0⦌)
      (κ : Edge w (((ihom K).map ((ihom (Δ[1] : SSet.{u})).map g)).app (op ⦋0⦌) u))
      (τ : Edge (((ihom K).map ((ihom (Δ[1] : SSet.{u})).map f)).app (op ⦋0⦌) w) u),
      ((ihom K).map (arrowEndpoint C 1)).app (op ⦋0⦌) w = c ∧
      (κ.map ((ihom K).map (arrowEndpoint C 1))).edge = ((η.postcompose K).component c).edge ∧
      cartesianMorphisms ((ihom K).map (arrowEndpoint C 1)) (homMk κ) ∧ IsIso (homMk τ) ∧
      (τ.map ((ihom K).map (arrowEndpoint D 1))).edge =
        (Edge.id (((ihom K).map (arrowEndpoint D 1)).app (op ⦋0⦌) u)).edge := by
  let p := (ihom K).map (arrowEndpoint C 1)
  let q := (ihom K).map (arrowEndpoint D 1)
  let η₁ := η.postcompose K
  let η₂ := (η.postcompose Δ[1]).postcompose K
  have : InnerFibration p := (isCartesianFibration_ihom_map hC K).1
  have : InnerFibration (arrowEndpoint D 1) := arrowTarget_innerFibration
  have : InnerFibration q := inferInstanceAs (InnerFibration ((ihom K).map (arrowEndpoint D 1)))
  have hcomm {X Y : SSet.{u}} (a : X ⟶ Y) :
      (ihom K).map ((ihom (Δ[1] : SSet.{u})).map a) ≫ (ihom K).map (arrowEndpoint Y 1) =
        (ihom K).map (arrowEndpoint X 1) ≫ (ihom K).map a := by
    rw [← Functor.map_comp, arrowEndpoint_postcomp, Functor.map_comp]
  obtain ⟨adj₁, hadj₁⟩ := (hη.hasPointwiseCounit.postcompose K).exists_adjunction
  obtain ⟨adj₂, hadj₂⟩ :=
    ((hη.hasPointwiseCounit.postcompose Δ[1]).postcompose K).exists_adjunction
  have hgu := (app_eq_app (hcomm g) u).trans (congrArg (((ihom K).map g).app (op ⦋0⦌)) hu)
  obtain ⟨w, κ, rfl, hκt, hκ⟩ := (isCartesianFibration_ihom_map hC K).exists_cartesian_edge
    (z := ((ihom K).map ((ihom (Δ[1] : SSet.{u})).map g)).app (op ⦋0⦌) u)
    (Edge.mk (η₁.component c).edge (η₁.component c).src_eq
      ((η₁.component c).tgt_eq.trans hgu.symm))
  -- The adjunct of `κ`.
  obtain ⟨τ₀, hτ₀⟩ : ∃ e : Edge (((ihom K).map ((ihom (Δ[1] : SSet.{u})).map f)).app (op ⦋0⦌) w) u,
      homMk e = (adj₂.homEquiv (HomotopyCategory.mk w) (HomotopyCategory.mk u)).symm (homMk κ) :=
    exists_homMk_eq _
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq
    (show homMk (η₂.component w) ≫
        homMk (τ₀.map ((ihom K).map ((ihom (Δ[1] : SSet.{u})).map g))) = homMk κ by
      rw [← hadj₂ w]
      refine (adj₂.homEquiv_unit (X := HomotopyCategory.mk w) (Y := HomotopyCategory.mk u)
        (f := homMk τ₀)).symm.trans ?_
      exact (congrArg (adj₂.homEquiv (HomotopyCategory.mk w) (HomotopyCategory.mk u)) hτ₀).trans
        (Equiv.apply_symm_apply _ _))
  -- Its target component is homotopic to the identity.
  let τ₁ : Edge (((ihom K).map f).app (op ⦋0⦌) (p.app (op ⦋0⦌) w))
      (((ihom K).map f).app (op ⦋0⦌) (p.app (op ⦋0⦌) w)) :=
    Edge.mk (τ₀.map q).edge ((τ₀.map q).src_eq.trans (app_eq_app (hcomm f) w))
      ((τ₀.map q).tgt_eq.trans hu)
  have hτ₁ : homMk τ₁ = 𝟙 _ := by
    obtain ⟨t₁⟩ := nonempty_compStruct_congr (t.map p) (a' := η₁.component (p.app (op ⦋0⦌) w))
      (b' := τ₁.map ((ihom K).map g)) (c' := η₁.component (p.app (op ⦋0⦌) w))
      (η.postcompose_postcompose_component w (stdSimplex.obj₀Equiv.symm 1))
      (app_eq_app (hcomm g) τ₀.edge) hκt
    apply (adj₁.homEquiv (HomotopyCategory.mk (p.app (op ⦋0⦌) w))
      (HomotopyCategory.mk (((ihom K).map f).app (op ⦋0⦌) (p.app (op ⦋0⦌) w)))).injective
    refine (adj₁.homEquiv_unit ..).trans (Eq.trans ?_ (adj₁.homEquiv_id _).symm)
    exact (congrArg (· ≫ homMk (τ₁.map ((ihom K).map g))) (hadj₁ _)).trans
      ((homMk_comp_homMk t₁).trans (hadj₁ _).symm)
  have hqt := (app_eq_app (hcomm f) w).trans hu.symm
  have hτ₀q : homMk (τ₀.map q) = eqToHom (congrArg HomotopyCategory.mk hqt) :=
    homMk_eq_eqToHom (τ₀.map q) τ₁ rfl hτ₁ _
  have hτ₀i : IsIso (homMk (τ₀.map q)) := by
    rw [hτ₀q]
    exact (eqToIso (congrArg HomotopyCategory.mk hqt)).isIso_hom
  obtain ⟨β, hβ, hβ'⟩ := exists_edge_eq_id hqt
  obtain ⟨τ, hτ, hτq⟩ := exists_edge_map_eq q τ₀ β (hβ'.trans hτ₀q.symm)
  refine ⟨w, κ, τ, rfl, hκt, hκ, ?_, ?_⟩
  · rw [hτ]
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2
      fun k ↦ ?_
    let evC := evalAtVertex k ((ihom (Δ[1] : SSet.{u})).obj C)
    let evD := evalAtVertex k ((ihom (Δ[1] : SSet.{u})).obj D)
    let σk : Edge (evC.app (op ⦋0⦌) w)
        (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌) (evD.app (op ⦋0⦌) u)) :=
      Edge.mk (κ.map evC).edge (κ.map evC).src_eq
        ((κ.map evC).tgt_eq.trans (app_eq_app (ihom_map_comp_evalAtVertex k _) u))
    let τk : Edge (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) (evC.app (op ⦋0⦌) w))
        (evD.app (op ⦋0⦌) u) :=
      Edge.mk (τ₀.map evD).edge
        ((τ₀.map evD).src_eq.trans (app_eq_app (ihom_map_comp_evalAtVertex k _) w))
        (τ₀.map evD).tgt_eq
    have hστ : η.IsAdjunctSquare σk τk := nonempty_compStruct_congr (t.map evC)
      ((η.postcompose Δ[1]).postcompose_component w k)
      (app_eq_app (ihom_map_comp_evalAtVertex k _) τ₀.edge) rfl
    have hσk : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm σk.edge)) := by
      rw [← isCartesianEdge_arrowTarget_iff_isPullbackSquare]
      have h₁ := (isCartesianEdge_ihom_map_iff hC K _).1 ((cartesianMorphisms_homMk_iff κ).1 hκ) k
      rwa [SSet.yonedaEquiv_symm_comp] at h₁
    have hτk := (isPullbackSquare_uncurry_iff τk).1 (h σk τk hστ hσk)
    refine (isIso_homMk_congr (a := τk) (a' := τ₀.map evD) rfl).1
      ((isIso_iff_cartesianMorphisms (p := arrowEndpoint D 1) _).2 ⟨hτk, ?_⟩)
    have h₂ := Functor.map_isIso (mapHomotopyCategory (evalAtVertex k D)) (homMk (τ₀.map q))
    have h₃ := (isIso_map_iff_of_comm (ihom_map_comp_evalAtVertex k (arrowEndpoint D 1))
      (homMk τ₀)).1 h₂
    exact (isIso_homMk_congr (a := τk.map (arrowEndpoint D 1))
      (a' := (τ₀.map evD).map (arrowEndpoint D 1)) rfl).2 h₃
  · change (τ.map q).edge = _
    rw [hτq, hβ, hqt]

omit [C.Quasicategory] [D.Quasicategory] in
private theorem δ_app {X Y : SSet.{u}} (a : X ⟶ Y) (i : Fin 2) (x : X _⦋1⦌) :
    a.app (op ⦋0⦌) (X.δ i x) = Y.δ i (a.app (op ⦋1⦌) x) :=
  ConcreteCategory.congr_hom (a.naturality (SimplexCategory.δ i).op) x

/-- Let `P` be the pullback of an inner fibration `p : X ⟶ S` along `s : T ⟶ S`. Let `a` and `b` be
families of objects of `P` with the same image in `T`. An equivalence between their images in `X`
which lies over the identity of `S` makes `a` and `b` equivalent. -/
private theorem areHomotopic_of_pullback {K P X S T : SSet.{u}} [S.Quasicategory]
    [T.Quasicategory] {fst' : P ⟶ X} {snd' : P ⟶ T} {p : X ⟶ S} {s : T ⟶ S} [InnerFibration p]
    (sq : IsPullback fst' snd' p s) {a b : K ⟶ P} (hab : a ≫ snd' = b ≫ snd')
    (τ : Edge (functionSpaceVertexEquiv K X (a ≫ fst')) (functionSpaceVertexEquiv K X (b ≫ fst')))
    [IsIso (homMk τ)]
    (hτ : (τ.map ((ihom K).map p)).edge = (Edge.id (((ihom K).map p).app (op ⦋0⦌)
      (functionSpaceVertexEquiv K X (b ≫ fst')))).edge) : AreHomotopic a b := by
  have hp : InnerFibration ((ihom K).map p) := inferInstance
  have sqK := sq.map (ihom K)
  have : InnerFibration ((ihom K).map snd') :=
    ⟨innerFibrations.of_isPullback sqK (mem_innerFibrations ((ihom K).map p))⟩
  have sq₀ := sqK.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
  have sq₁ := sqK.map ((CategoryTheory.evaluation _ _).obj (op ⦋1⦌))
  let v (x : K ⟶ P) := functionSpaceVertexEquiv K P x
  obtain ⟨θ, hθ₁, hθ₂⟩ := Types.exists_of_isPullback sq₁ τ.edge
    (Edge.id (((ihom K).map snd').app (op ⦋0⦌) (v b))).edge (by
      refine hτ.trans ?_
      have h₀ : ((ihom K).map p).app (op ⦋0⦌) (functionSpaceVertexEquiv K X (b ≫ fst')) =
          ((ihom K).map s).app (op ⦋0⦌) (((ihom K).map snd').app (op ⦋0⦌) (v b)) := by
        rw [← functionSpaceVertexEquiv_post]
        exact app_eq_app sqK.w _
      rw [h₀]
      exact (congrArg Edge.edge (Edge.map_id (((ihom K).map snd').app (op ⦋0⦌) (v b))
        ((ihom K).map s))).symm)
  have hs : ((ihom K).obj P).δ 1 θ = v a := by
    refine Types.ext_of_isPullback sq₀ ?_ ?_
    · refine (δ_app ((ihom K).map fst') 1 θ).trans ?_
      refine (congrArg (((ihom K).obj X).δ 1) hθ₁).trans (τ.src_eq.trans ?_)
      exact (functionSpaceVertexEquiv_post a fst').symm
    · refine (δ_app ((ihom K).map snd') 1 θ).trans ?_
      refine (congrArg (((ihom K).obj T).δ 1) hθ₂).trans ((Edge.src_eq _).trans ?_)
      refine (functionSpaceVertexEquiv_post b snd').trans ?_
      rw [← hab]
      exact (functionSpaceVertexEquiv_post a snd').symm
  have ht : ((ihom K).obj P).δ 0 θ = v b := by
    refine Types.ext_of_isPullback sq₀ ?_ ?_
    · refine (δ_app ((ihom K).map fst') 0 θ).trans ?_
      refine (congrArg (((ihom K).obj X).δ 0) hθ₁).trans (τ.tgt_eq.trans ?_)
      exact (functionSpaceVertexEquiv_post b fst').symm
    · refine (δ_app ((ihom K).map snd') 0 θ).trans ?_
      exact (congrArg (((ihom K).obj T).δ 0) hθ₂).trans (Edge.tgt_eq _)
  let e : Edge (v a) (v b) := Edge.mk θ hs ht
  have : IsIso (homMk e) := by
    refine (isIso_iff_cartesianMorphisms (p := (ihom K).map snd') _).2 ⟨?_, ?_⟩
    · refine (cartesianMorphisms_homMk_iff e).2 (isCartesianEdge_of_isPullback sqK _ ?_)
      have := (cartesianMorphisms_homMk_iff τ).1
        (cartesianMorphisms_of_isIso (p := (ihom K).map p) (homMk τ))
      rw [SSet.yonedaEquiv_symm_comp]
      exact (congrArg (fun x ↦ IsCartesianEdge ((ihom K).map p) (SSet.yonedaEquiv.symm x))
        hθ₁).mpr this
    · refine (isIso_homMk_congr (a := Edge.id (((ihom K).map snd').app (op ⦋0⦌) (v b)))
        (a' := e.map ((ihom K).map snd')) hθ₂.symm).1 ?_
      rw [HomotopyCategory.homMk_id]
      infer_instance
  exact (areHomotopic_iff_nonempty_iso a b).2 ⟨asIso (homMk e)⟩

/-- Restriction along `m : M ⟶ K` followed by evaluation at a vertex. -/
private theorem pre_evalAtVertex {M K X : SSet.{u}} (m : M ⟶ K) (k : M _⦋0⦌) :
    (pre m).app X ≫ evalAtVertex k X = evalAtVertex (m.app (op ⦋0⦌) k) X := by
  have he : lift (SSet.const k) (𝟙 ((ihom K).obj X)) ≫ (m ▷ _) =
      lift (SSet.const (m.app _ k)) (𝟙 ((ihom K).obj X)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc, he]
  rfl

/-- Let `M` be the category of arrows of `C` with target `c₀` and let `K` be the category of arrows
of `D` with target `f(c₀)`. Under the conditions of the criterion the functor `a : M ⟶ K` induced by
`f` has an inverse: it sends `u : d ⟶ f(c₀)` to the pullback of `g(u)` along the unit
`c₀ ⟶ g(f(c₀))`. -/
private theorem exists_inverse_arrows (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : (mapHomotopyCategory f).ReflectsIsomorphisms) (η : AdjunctionUnitTransformation f g)
    (hη : η.IsUnit) (h : η.AdjunctSquaresPreservePullbacks) {c₀ : (Δ[0] : SSet.{u}) ⟶ C}
    {M K : SSet.{u}} {iM : M ⟶ (ihom (Δ[1] : SSet.{u})).obj C} {sM : M ⟶ Δ[0]}
    (sqM : IsPullback iM sM (arrowEndpoint C 1) c₀)
    {iK : K ⟶ (ihom (Δ[1] : SSet.{u})).obj D} {sK : K ⟶ Δ[0]}
    (sqK : IsPullback iK sK (arrowEndpoint D 1) (c₀ ≫ f)) {a : M ⟶ K}
    (hai : a ≫ iK = iM ≫ (ihom (Δ[1] : SSet.{u})).map f) :
    ∃ r : K ⟶ M, AreHomotopic (r ≫ a) (𝟙 K) ∧ AreHomotopic (a ≫ r ≫ iM) iM := by
  have has : a ≫ sK = sM := stdSimplex.isTerminalObj₀.hom_ext _ _
  have : InnerFibration (arrowEndpoint C 1) := hC.1
  have : InnerFibration (arrowEndpoint D 1) := arrowTarget_innerFibration
  let u := functionSpaceVertexEquiv K _ iK
  let c := functionSpaceVertexEquiv K C (sK ≫ c₀)
  have hu : ((ihom K).map (arrowEndpoint D 1)).app (op ⦋0⦌) u =
      ((ihom K).map f).app (op ⦋0⦌) c := by
    rw [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post, Category.assoc]
    rw [sqK.w]
  obtain ⟨w, κ, τ, hw, hκt, hκ, hτ, hτt⟩ := exists_adjunct_family hC η hη h u c hu
  obtain ⟨W, rfl⟩ := (functionSpaceVertexEquiv K _).surjective w
  have hW : W ≫ arrowEndpoint C 1 = sK ≫ c₀ := by
    apply (functionSpaceVertexEquiv K C).injective
    rw [← functionSpaceVertexEquiv_post]
    exact hw
  let r : K ⟶ M := sqM.lift W sK hW
  have hr : r ≫ iM = W := sqM.lift_fst ..
  refine ⟨r, ?_, ?_⟩
  -- The composite `K ⟶ M ⟶ K` is homotopic to the identity through `τ`.
  · have e₁ : (r ≫ a) ≫ iK = W ≫ (ihom (Δ[1] : SSet.{u})).map f := by
      rw [Category.assoc, hai, ← Category.assoc, hr]
    let τ' : Edge (functionSpaceVertexEquiv K _ ((r ≫ a) ≫ iK))
        (functionSpaceVertexEquiv K _ (𝟙 K ≫ iK)) :=
      Edge.mk τ.edge (τ.src_eq.trans (by rw [functionSpaceVertexEquiv_post, e₁]))
        (τ.tgt_eq.trans (by rw [Category.id_comp]))
    have : IsIso (homMk τ') := (isIso_homMk_congr (a := τ) (a' := τ') rfl).1 hτ
    refine areHomotopic_of_pullback sqK
      (stdSimplex.isTerminalObj₀.hom_ext _ _) τ' (hτt.trans ?_)
    rw [Category.id_comp]
  -- The composite `M ⟶ K ⟶ M` agrees with the identity on the arrows of `C`.
  · rw [hr]
    refine (areHomotopic_iff_nonempty_iso _ _).2 ?_
    let ρ := (pre a).app ((ihom (Δ[1] : SSet.{u})).obj C)
    let κ' := κ.map ρ
    let υ := ((η.postcompose Δ[1]).postcompose M).component (functionSpaceVertexEquiv M _ iM)
    let κ'' : Edge (functionSpaceVertexEquiv M _ (a ≫ W))
        (((ihom M).map ((ihom (Δ[1] : SSet.{u})).map g)).app (op ⦋0⦌)
          (((pre a).app _).app (op ⦋0⦌) (functionSpaceVertexEquiv K _ iK))) :=
      Edge.mk κ'.edge (κ'.src_eq.trans (functionSpaceVertexEquiv_pre a W))
        (κ'.tgt_eq.trans (app_eq_app ((pre a).naturality _) _))
    refine nonempty_iso_of_cartesian (p := (ihom M).map (arrowEndpoint C 1)) ?_ κ'' υ ?_ ?_ ?_
    · exact congrArg _ (((functionSpaceVertexEquiv_pre a iK).trans (by rw [hai])).trans
        (functionSpaceVertexEquiv_post iM _).symm)
    · refine (cartesianMorphisms_homMk_iff κ'').2 ((isCartesianEdge_ihom_map_iff hC M _).2
        fun m ↦ ?_)
      have := (isCartesianEdge_ihom_map_iff hC K _).1 ((cartesianMorphisms_homMk_iff κ).1 hκ)
        (a.app (op ⦋0⦌) m)
      rw [← pre_evalAtVertex, ← Category.assoc, SSet.yonedaEquiv_symm_comp] at this
      exact this
    · refine (cartesianMorphisms_homMk_iff υ).2 ((isCartesianEdge_ihom_map_iff hC M _).2
        fun m ↦ ?_)
      rw [SSet.yonedaEquiv_symm_comp]
      have := (cartesianMorphisms_homMk_iff _).1 (cartesianMorphisms_unit hC hf η hη h
        ((evalAtVertex m _).app (op ⦋0⦌) (functionSpaceVertexEquiv M _ iM)))
      exact (congrArg (fun x ↦ IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm x))
        ((η.postcompose Δ[1]).postcompose_component _ m)).mpr this
    · have e₁ : (κ''.map ((ihom M).map (arrowEndpoint C 1))).edge =
          ((η.postcompose M).component (((pre a).app C).app (op ⦋0⦌) c)).edge :=
        ((app_eq_app ((pre a).naturality (arrowEndpoint C 1)) κ.edge).symm.trans
          (congrArg (((pre a).app C).app (op ⦋1⦌)) hκt)).trans (η.postcompose_component_pre a c)
      have e₂ : (υ.map ((ihom M).map (arrowEndpoint C 1))).edge =
          ((η.postcompose M).component (((ihom M).map (arrowEndpoint C 1)).app (op ⦋0⦌)
            (functionSpaceVertexEquiv M _ iM))).edge :=
        η.postcompose_postcompose_component _ (stdSimplex.obj₀Equiv.symm 1)
      have e₃ : ((pre a).app C).app (op ⦋0⦌) c = ((ihom M).map (arrowEndpoint C 1)).app (op ⦋0⦌)
          (functionSpaceVertexEquiv M _ iM) := by
        rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_post, ← Category.assoc, has]
        rw [sqM.w]
      rw [e₁, e₂, e₃]

/-- Under the conditions of the criterion, `f` identifies `C` with the overcategory of the image of
a final object. -/
private theorem categoricalEquivalences_arrowSliceMap
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {z : C _⦋0⦌} (hz : LeanFormalizations.Quasicategories.IsFinal C z)
    (hf : (mapHomotopyCategory f).ReflectsIsomorphisms) (η : AdjunctionUnitTransformation f g)
    (hη : η.IsUnit) (h : η.AdjunctSquaresPreservePullbacks) :
    categoricalEquivalences
      (SliceAdjunction.arrowSliceMap (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C) f) := by
  let c₀ : (Δ[0] : SSet.{u}) ⟶ C := SSet.const z
  let a := SliceAdjunction.arrowSliceMap c₀ f
  let M := SliceAdjunction.ArrowSlice c₀
  let K := SliceAdjunction.ArrowSlice (c₀ ≫ f)
  let iM : M ⟶ _ := pullback.fst (arrowEndpoint C 1) c₀
  let iK : K ⟶ _ := pullback.fst (arrowEndpoint D 1) (c₀ ≫ f)
  let sM : M ⟶ _ := pullback.snd (arrowEndpoint C 1) c₀
  let sK : K ⟶ _ := pullback.snd (arrowEndpoint D 1) (c₀ ≫ f)
  have hai : a ≫ iK = iM ≫ (ihom (Δ[1] : SSet.{u})).map f := SliceAdjunction.arrowSliceMap_fst c₀ f
  have : InnerFibration (arrowEndpoint C 1) := hC.1
  have : InnerFibration (arrowEndpoint D 1) := arrowTarget_innerFibration
  obtain ⟨r, h₁, h₂⟩ := exists_inverse_arrows hC hf η hη h
    (IsPullback.of_hasPullback (arrowEndpoint C 1) c₀)
    (IsPullback.of_hasPullback (arrowEndpoint D 1) (c₀ ≫ f)) hai
  -- The source functor `M ⟶ C` is an equivalence.
  let q := iM ≫ arrowEndpoint C 0
  have hj := SliceAdjunction.categoricalEquivalences_toArrowSlice c₀
  have hjq : SliceAdjunction.toArrowSlice c₀ ≫ q = simplicialOvercategoryProjection c₀ :=
    SliceAdjunction.toArrowSlice_projection c₀
  have hπ := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection z).1 hz
  have hq : categoricalEquivalences q := by
    refine categoricalEquivalences.of_precomp _ _ hj (hjq ▸ ?_)
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hπ
    exact categoricalEquivalence_of_rlp_monomorphisms hπ
  have : M.Quasicategory := quasicategory_of_innerFibration sM
  have : K.Quasicategory := quasicategory_of_innerFibration sK
  obtain ⟨t, ht₁, -⟩ := exists_homotopyInverse hq
  have h₃ : AreHomotopic ((a ≫ r) ≫ q) q := by
    have := h₂.comp_right (arrowEndpoint C 0)
    simpa only [Category.assoc] using this
  have h₄ : AreHomotopic (a ≫ r) (𝟙 M) := by
    have h₅ := h₃.comp_right t
    have h₆ := ht₁.comp_left (a ≫ r)
    rw [Category.assoc] at h₅
    rw [Category.comp_id] at h₆
    exact h₆.symm.trans (h₅.trans ht₁)
  exact (categoricalEquivalences_iff_exists_inverse a).2 ⟨r,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₄,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩

/-- **The criterion is sufficient.** Let `f` be left adjoint to `g : D ⟶ C`, where `C` has pullbacks
and a final object. If `f` is conservative and the adjunct of a pullback square is a pullback
square, then `g` is an étale inverse image. -/
theorem AdjunctionUnitTransformation.isEtaleInverseImage (η : AdjunctionUnitTransformation f g)
    (hη : η.IsUnit) (hC : IsCartesianFibration (arrowEndpoint C 1))
    {z : C _⦋0⦌} (hz : LeanFormalizations.Quasicategories.IsFinal C z)
    (hf : (mapHomotopyCategory f).ReflectsIsomorphisms)
    (h : η.AdjunctSquaresPreservePullbacks) : IsEtaleInverseImage g := by
  let c₀ : (Δ[0] : SSet.{u}) ⟶ C := SSet.const z
  let U := c₀ ≫ f
  have : (simplicialOvercategory c₀).Quasicategory := quasicategory_simplicialOvercategory c₀
  have : (simplicialOvercategory U).Quasicategory := quasicategory_simplicialOvercategory U
  let F := simplicialOvercategoryPostcomp c₀ f
  have hF : categoricalEquivalences F := by
    refine categoricalEquivalences.of_postcomp _ _
      (SliceAdjunction.categoricalEquivalences_toArrowSlice U) ?_
    rw [SliceAdjunction.toArrowSlice_natural]
    exact categoricalEquivalences.comp_mem _ _
      (SliceAdjunction.categoricalEquivalences_toArrowSlice c₀)
      (categoricalEquivalences_arrowSliceMap hC hz hf η hη h)
  have hπ := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection z).1 hz
  have hπ' : categoricalEquivalences (simplicialOvercategoryProjection c₀) := by
    have := hπ
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at this
    exact categoricalEquivalence_of_rlp_monomorphisms this
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hπ
  have hs' : categoricalEquivalences s :=
    categoricalEquivalences.of_postcomp _ _ hπ' (hs ▸ categoricalEquivalences.id_mem _)
  let e : C ⟶ simplicialOvercategory U := s ≫ F
  have he : categoricalEquivalences e := categoricalEquivalences.comp_mem _ _ hs' hF
  have hef : e ≫ simplicialOvercategoryProjection U = f := by
    rw [Category.assoc, simplicialOvercategoryPostcomp_projection, ← Category.assoc, hs,
      Category.id_comp]
  obtain ⟨e', h₁, h₂⟩ := exists_homotopyInverse he
  refine ⟨U, e, he, ?_⟩
  refine (isQuasicategoryLeftAdjoint_comp e' f e g
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁)
    ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).2
      ⟨η, hη⟩)).of_areHomotopic_left ?_
  have := h₂.comp_right (simplicialOvercategoryProjection U)
  rwa [Category.assoc, hef, Category.id_comp] at this

end Sufficiency

/-! ### The criterion -/

/-- Any two left adjoints of a functor are homotopic. -/
private theorem areHomotopic_of_leftAdjoints [C.Quasicategory] [D.Quasicategory] {f' : C ⟶ D}
    (h : IsQuasicategoryLeftAdjoint f g) (h' : IsQuasicategoryLeftAdjoint f' g) :
    AreHomotopic f f' := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  obtain ⟨η', hη'⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f' g).1 h'
  obtain ⟨adj, -⟩ := η.exists_adjunction_postcompose hη C
  obtain ⟨adj', -⟩ := η'.exists_adjunction_postcompose hη' C
  let i := (adj.leftAdjointUniq adj').app (HomotopyCategory.mk (functionSpaceVertexEquiv C C (𝟙 C)))
  have hv (a : C ⟶ D) : ((ihom C).map a).app (op ⦋0⦌) (functionSpaceVertexEquiv C C (𝟙 C)) =
      functionSpaceVertexEquiv C D a := by
    rw [functionSpaceVertexEquiv_post, Category.id_comp]
  exact (areHomotopic_iff_nonempty_iso _ _).2 ⟨eqToIso (congrArg HomotopyCategory.mk (hv f).symm) ≪≫
    i ≪≫ eqToIso (congrArg HomotopyCategory.mk (hv f'))⟩

/-- An étale inverse image has a left adjoint: the composite of the equivalence `Y ≃ X_{/U}` with
the projection to `X`. This is condition (1) of HTT Proposition 6.3.5.11. -/
theorem IsEtaleInverseImage.exists_leftAdjoint [C.Quasicategory] (hg : IsEtaleInverseImage g) :
    ∃ f : C ⟶ D, IsQuasicategoryLeftAdjoint f g := by
  obtain ⟨U, e, he, hU⟩ := hg
  have : D.Quasicategory := by obtain ⟨M, -, -⟩ := hU; exact M.targetQuasicategory
  have : (simplicialOvercategory U).Quasicategory := quasicategory_simplicialOvercategory U
  obtain ⟨e', h₁, h₂⟩ := exists_homotopyInverse he
  refine ⟨e ≫ simplicialOvercategoryProjection U, (isQuasicategoryLeftAdjoint_comp e _ e' _
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂) hU).of_areHomotopic_right ?_⟩
  have := h₁.comp_left g
  rwa [Category.comp_id, ← Category.assoc] at this

/-- Every square over `g` is adjunct to a square over `f`. -/
theorem AdjunctionUnitTransformation.IsUnit.exists_isAdjunctSquare [C.Quasicategory]
    [D.Quasicategory] {η : AdjunctionUnitTransformation f g} (hη : η.IsUnit)
    {w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {d : ((ihom (Δ[1] : SSet.{u})).obj D) _⦋0⦌}
    (σ : Edge w (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌) d)) :
    ∃ τ : Edge (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) w) d, η.IsAdjunctSquare σ τ := by
  obtain ⟨adj, hadj⟩ := η.exists_adjunction_postcompose hη Δ[1]
  obtain ⟨τ, hτ⟩ : ∃ e : Edge (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) w) d,
      homMk e = (adj.homEquiv (HomotopyCategory.mk w) (HomotopyCategory.mk d)).symm (homMk σ) :=
    exists_homMk_eq _
  exact ⟨τ, (isAdjunctSquare_iff η hadj σ τ).2
    ((congrArg (adj.homEquiv (HomotopyCategory.mk w) (HomotopyCategory.mk d)) hτ).trans
      (Equiv.apply_symm_apply _ _))⟩

/-- **The criterion for a given adjunction.** Let `C` and `D` have pullbacks, let `C` have a final
object and let `η` be the unit of an adjunction `f ⊣ g`. Then `g` is an étale inverse image if and
only if `f` is conservative and the adjuncts of pullback squares are pullback squares. -/
theorem AdjunctionUnitTransformation.IsUnit.isEtaleInverseImage_iff [C.Quasicategory]
    [D.Quasicategory] {η : AdjunctionUnitTransformation f g} (hη : η.IsUnit)
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {z : C _⦋0⦌}
    (hz : LeanFormalizations.Quasicategories.IsFinal C z)
    (hD : IsCartesianFibration (arrowEndpoint D 1)) :
    IsEtaleInverseImage g ↔ (mapHomotopyCategory f).ReflectsIsomorphisms ∧
      η.AdjunctSquaresPreservePullbacks :=
  ⟨fun hg ↦ ⟨hg.reflectsIsomorphisms
      ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).2 ⟨η, hη⟩),
    hg.adjunctSquaresPreservePullbacks hD η hη⟩,
  fun ⟨hf, h⟩ ↦ η.isEtaleInverseImage hη hC hz hf h⟩

/-- **The criterion for étale inverse images.** Let `C` and `D` have pullbacks and let `C` have a
final object. A functor `g : D ⟶ C` is right adjoint to a projection `D_{/U} ⟶ D`, up to an
equivalence `C ≃ D_{/U}`, if and only if it has a left adjoint `f` which is conservative and
satisfies the push-pull formula. For ∞-topoi this is [HTT Proposition
6.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=640). -/
theorem isEtaleInverseImage_iff_exists_leftAdjoint [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C) (hC : IsCartesianFibration (arrowEndpoint C 1)) {z : C _⦋0⦌}
    (hz : LeanFormalizations.Quasicategories.IsFinal C z)
    (hD : IsCartesianFibration (arrowEndpoint D 1)) :
    IsEtaleInverseImage g ↔ ∃ (f : C ⟶ D) (η : AdjunctionUnitTransformation f g), η.IsUnit ∧
      (mapHomotopyCategory f).ReflectsIsomorphisms ∧ η.AdjunctSquaresPreservePullbacks := by
  refine ⟨fun hg ↦ ?_, fun ⟨f, η, hη, h⟩ ↦ (hη.isEtaleInverseImage_iff hC hz hD).2 h⟩
  obtain ⟨f, hf⟩ := hg.exists_leftAdjoint
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 hf
  exact ⟨f, η, hη, (hη.isEtaleInverseImage_iff hC hz hD).1 hg⟩

/-! ### Étale geometric morphisms of ∞-topoi -/

section Topoi

variable {X Y : SSet.{max (u + 1) v}}

set_option linter.checkUnivs false in
/-- A geometric morphism `π : X ⟶ Y` is *étale* if its inverse image `Y ⟶ X` is, up to an
equivalence `X ≃ Y_{/U}`, right adjoint to the projection `Y_{/U} ⟶ Y`. The source defines étale
geometric morphisms after [HTT Proposition
6.3.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=635) by a factorization of the direct
image; see `GeometricMorphism.isEtale_iff_pushforward`. -/
@[expose] def GeometricMorphism.IsEtale (π : GeometricMorphism.{u, v} X Y) : Prop :=
  IsEtaleInverseImage π.inverseImage

set_option linter.checkUnivs false in
/-- The definition of the source: `π : X ⟶ Y` is étale if and only if its direct image factors, up
to homotopy, as `X ≃ Y_{/U} ⟶ Y`, where the second functor `q` is right adjoint to the pullback
functor `p : Y ⟶ Y_{/U}`. -/
theorem GeometricMorphism.isEtale_iff_pushforward (π : GeometricMorphism.{u, v} X Y) :
    π.IsEtale ↔ ∃ (U : (Δ[0] : SSet.{max (u + 1) v}) ⟶ Y) (e : X ⟶ simplicialOvercategory U)
      (p : Y ⟶ simplicialOvercategory U) (q : simplicialOvercategory U ⟶ Y),
      categoricalEquivalences e ∧
        IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection U) p ∧
        IsQuasicategoryLeftAdjoint p q ∧ AreHomotopic π.pushforward (e ≫ q) := by
  have hπ := π.adjunction
  have : Y.Quasicategory := by obtain ⟨M, -, -⟩ := hπ; exact M.sourceQuasicategory
  have : X.Quasicategory := by obtain ⟨M, -, -⟩ := hπ; exact M.targetQuasicategory
  constructor
  · rintro ⟨U, e, he, hU⟩
    have : (simplicialOvercategory U).Quasicategory := quasicategory_simplicialOvercategory U
    obtain ⟨e', h₁, h₂⟩ := exists_homotopyInverse he
    refine ⟨U, e, _, e' ≫ π.pushforward, he, hU, isQuasicategoryLeftAdjoint_comp _ _ _ _ hπ
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂), ?_⟩
    have := (h₁.comp_right π.pushforward).symm
    rwa [Category.assoc, Category.id_comp] at this
  · rintro ⟨U, e, p, q, he, hp, hq, h⟩
    have : (simplicialOvercategory U).Quasicategory := quasicategory_simplicialOvercategory U
    obtain ⟨e', h₁, h₂⟩ := exists_homotopyInverse he
    have h₃ : AreHomotopic (p ≫ e') π.inverseImage :=
      areHomotopic_of_leftAdjoints (isQuasicategoryLeftAdjoint_comp p e' q e hq
        (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁)) (hπ.of_areHomotopic_right h)
    refine ⟨U, e, he, hp.of_areHomotopic_right ?_⟩
    have h₄ := h₂.comp_left p
    have h₅ := h₃.comp_right e
    rw [Category.comp_id] at h₄
    rw [Category.assoc] at h₅
    exact h₄.symm.trans h₅

end Topoi

section Topoi

variable {X Y : SSet.{u + 1}}

/-- **[HTT Proposition 6.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=640).** A
geometric morphism `π : Y ⟶ X` of ∞-topoi is étale if and only if `π^*` has a left adjoint `π_!`,
the functor `π_!` is conservative, and `π_!(π^* x ×_{π^* y} z)` is the pullback of `x` and `π_! z`
over `y` for all `x ⟶ y` in `X` and `π_! z ⟶ y`. An ∞-topos is an ∞-category by
`IsInfinityTopos.quasicategory_ambient`; this is an instance argument because the conditions are
stated for ∞-categories. -/
theorem GeometricMorphism.isEtale_iff [X.Quasicategory] [Y.Quasicategory]
    (π : GeometricMorphism.{u, u + 1} Y X) :
    π.IsEtale ↔ ∃ (f : Y ⟶ X) (η : AdjunctionUnitTransformation f π.inverseImage), η.IsUnit ∧
      (mapHomotopyCategory f).ReflectsIsomorphisms ∧ η.AdjunctSquaresPreservePullbacks := by
  obtain ⟨z, hz⟩ := π.sourceTopos.connectivityAmbient.exists_isFinal
  exact isEtaleInverseImage_iff_exists_leftAdjoint _
    π.sourceTopos.connectivityAmbient.isCartesianFibration hz
    π.targetTopos.connectivityAmbient.isCartesianFibration

/-- The geometric morphism `X_{/x} ⟶ X` of HTT Proposition 6.3.5.1 is étale. -/
theorem IsInfinityTopos.exists_isEtale_slice (hX : IsInfinityTopos.{u, u + 1} X) (x : X _⦋0⦌) :
    ∃ π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) X,
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
          π.inverseImage ∧ π.IsEtale := by
  obtain ⟨π, hπ, -⟩ := hX.exists_geometricMorphism_slice x
  exact ⟨π, hπ, _, 𝟙 _, categoricalEquivalences.id_mem _, by rwa [Category.comp_id]⟩

end Topoi

/-! ### The push-pull formula for products -/

/-- **[HTT Remark 6.3.5.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=640).** Under
condition (3), `f(g x × z)` is the product of `x` and `f z`. Here `σ` and `τ` are adjunct squares
over an arrow `x ⟶ y` whose target is final. If `σ` exhibits `p` as the product of `g x` and `z`,
then `τ` exhibits `f p` as the product of `x` and `f z`. -/
theorem AdjunctionUnitTransformation.AdjunctSquaresPreservePullbacks.isLimitDiagram_productSpan
    [C.Quasicategory] [D.Quasicategory] {η : AdjunctionUnitTransformation f g} (hη : η.IsUnit)
    (h : η.AdjunctSquaresPreservePullbacks)
    {w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {d : ((ihom (Δ[1] : SSet.{u})).obj D) _⦋0⦌}
    {σ : Edge w (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌) d)}
    {τ : Edge (((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) w) d} (hστ : η.IsAdjunctSquare σ τ)
    (hd : LeanFormalizations.Quasicategories.IsFinal D ((arrowEndpoint D 1).app (op ⦋0⦌) d))
    (hσ : IsLimitDiagram (productSpanOfSquare (uncurry (SSet.yonedaEquiv.symm σ.edge)))) :
    IsLimitDiagram (productSpanOfSquare (uncurry (SSet.yonedaEquiv.symm τ.edge))) := by
  have hcorner {X : SSet.{u}} {v w : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌} (e : Edge v w) :
      (uncurry (SSet.yonedaEquiv.symm e.edge)).app (op ⦋0⦌) (squareShapeVertex 1 1) =
        (arrowEndpoint X 1).app (op ⦋0⦌) w := by
    have h₁ : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = w := by
      have h := congrArg SSet.yonedaEquiv
        (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero w))
      simpa only [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h
    have h₂ := ConcreteCategory.congr_hom (congr_app (arrowEndpoint_one_uncurry
      (SSet.yonedaEquiv.symm e.edge)) (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
    exact (Eq.trans rfl h₂).trans (congrArg ((arrowEndpoint X 1).app (op ⦋0⦌)) h₁)
  have hgd : LeanFormalizations.Quasicategories.IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌)
      (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌) d)) := by
    have := ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).2
      ⟨η, hη⟩).isFinal_map hd
    exact (app_eq_app (arrowEndpoint_postcomp 1 g) d).symm ▸ this
  exact (isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal _ (hcorner τ ▸ hd)).1
    (h σ τ hστ ((isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal _
      (hcorner σ ▸ hgd)).2 hσ))

end

end HigherToposTheory
