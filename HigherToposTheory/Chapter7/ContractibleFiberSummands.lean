module

public import HigherToposTheory.Chapter5.UndercategoryMappingFiber
public import LeanFormalizations.Quasicategories.ComponentSubcomplexComparison
import LeanFormalizations.Quasicategories.KanVertexFiberCriterion

/-!
# Summands of mapping spaces with contractible fibers (HTT Lemma 7.2.2.24, reduction)

[HTT Lemma 7.2.2.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=750)
(April 9, 2017, printed pp. 732–733) considers an Eilenberg-MacLane object `u : 1 ⟶ K(A, n)`, an
`n`-gerbe `X` with an isomorphism `φ : πₙ X ≃ X × A`, the summand `Map^φ(K(A, n), X)` of
`Map(K(A, n), X)` on the maps compatible with `φ`, and the map
`θ_φ : Map^φ(K(A, n), X) → Map(1, X)` given by composition with `u`.

The printed proof has two steps.

1. The homotopy fiber of `θ : Map(K(A, n), X) → Map(1, X)` over a point `f : 1 ⟶ X` is the mapping
   space `Map_{X_{1/}}(u, f)` of the undercategory. This is HTT Lemma 5.5.5.12
   (`UndercategoryMappingFiber.precompositionFiberIso`).
2. By HTT Proposition 7.2.2.12, this mapping space is the discrete set of endomorphisms `v` of `A`,
   and the fiber of `θ_φ` is the summand where `v = id_A`; so every fiber of `θ_φ` is
   contractible and `θ_φ` is a homotopy equivalence.

This module formalizes the first step and the conclusion for an arbitrary quasicategory, an
arbitrary arrow `u` and an arbitrary union of components `Map^P` of the space modeling
`Map(K, X)`: if, for every point `f`, the `P`-summand of `Map_{X_{1/}}(u, f)` is contractible,
then `θ_P` is a trivial Kan fibration
(`UndercategoryMappingFiber.rlp_monomorphisms_summandPrecompositionMap`).

The second step is reduced to the form of its input
(`UndercategoryMappingFiber.rlp_monomorphisms_summandPrecompositionMap_of_existsUnique`): it
suffices that every `Map_{X_{1/}}(u, f)` is homotopically discrete (every component is
contractible) and that exactly one of its components goes to a component selected by `P`. The
input itself is not formalized: the homotopy sheaf `πₙ X` as an abelian group object of
`Disc(X_{/X})`, the notion of an Eilenberg-MacLane object classified by `A`, and Proposition
7.2.2.12 are not available. These two conditions are therefore explicit hypotheses, and HTT
Lemma 7.2.2.24 itself is not claimed.

The space `CompositionSpace u y` models `Map(K, X)` through the trivial Kan fibration
`terminalComparison`, and `precompositionMap u y` is the Kan fibration modeling `θ`.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (componentSubcomplex componentSubcomplexMap
  componentSubcomplexMap_ι isPullback_componentSubcomplexMap componentSubcomplex_fibration
  leftMappingSpace rlp_monomorphisms_of_fibration_of_trivial_vertexFibers)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.UndercategoryMappingFiber

noncomputable section

/-- A union of components is carried by an isomorphism to the union of the corresponding
components. -/
private def componentSubcomplexIso {A B : SSet.{u}} (e : A ≅ B) (R : π₀ A → Prop) :
    (componentSubcomplex R : SSet.{u}) ≅
      (componentSubcomplex (fun c ↦ R (mapπ₀ e.inv c)) : SSet.{u}) where
  hom := componentSubcomplexMap e.hom R _ (fun c hc ↦ by
    rwa [← mapπ₀_comp_apply, e.hom_inv_id, mapπ₀_id_apply])
  inv := componentSubcomplexMap e.inv _ R (fun _ hc ↦ hc)
  hom_inv_id := (cancel_mono (componentSubcomplex R).ι).1 (by
    rw [Category.assoc, componentSubcomplexMap_ι, ← Category.assoc, componentSubcomplexMap_ι,
      Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp])
  inv_hom_id := (cancel_mono (componentSubcomplex _).ι).1 (by
    rw [Category.assoc, componentSubcomplexMap_ι, ← Category.assoc, componentSubcomplexMap_ι,
      Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp])

/-- Contractibility, in the form of the right lifting property against monomorphisms, is
invariant under isomorphism (`rlp` respects isomorphisms). -/
private theorem rlp_terminal_of_iso {A B : SSet.{u}} (e : A ≅ B)
    (h : (monomorphisms SSet.{u}).rlp (terminal.from A)) :
    (monomorphisms SSet.{u}).rlp (terminal.from B) := by
  rw [show terminal.from B = e.inv ≫ terminal.from A from terminal.hom_ext _ _]
  exact RespectsIso.precomp _ e.inv _ h

variable {C : SSet.{u}} (f : ArrowShape.{u} ⟶ C) (y : (Δ[0] : SSet.{u}) ⟶ C)

/-- The restriction `θ_P : Map^P(K, X) ⟶ Map(1, X)` of the Kan fibration modeling precomposition
with the arrow `f` to the union of components selected by `P`. -/
def summandPrecompositionMap (P : π₀ (CompositionSpace f y) → Prop) :
    (componentSubcomplex P : SSet.{u}) ⟶
      leftMappingSpace (SSet.yonedaEquiv (sourcePoint ≫ f)) (SSet.yonedaEquiv y) :=
  (componentSubcomplex P).ι ≫ precompositionMap f y

/-- The restriction of the precomposition fibration to a union of components is a Kan
fibration. -/
theorem fibration_summandPrecompositionMap [C.Quasicategory]
    (P : π₀ (CompositionSpace f y) → Prop) :
    Fibration (summandPrecompositionMap f y P) := by
  let := componentSubcomplex_fibration P
  let := fibration_precompositionMap f y
  unfold summandPrecompositionMap
  infer_instance

/-- The strict fiber of `θ_P` over a point `v` is the union of the components of the strict fiber
of `θ` over `v` which lie in `P`. -/
def summandFiberIso (P : π₀ (CompositionSpace f y) → Prop)
    (v : (Δ[0] : SSet.{u}) ⟶
      leftMappingSpace (SSet.yonedaEquiv (sourcePoint ≫ f)) (SSet.yonedaEquiv y)) :
    pullback (summandPrecompositionMap f y P) v ≅
      (componentSubcomplex (fun c ↦ P (mapπ₀ (pullback.fst (precompositionMap f y) v) c)) :
        SSet.{u}) :=
  let k := pullback.fst (precompositionMap f y) v
  have hTop := (isPullback_componentSubcomplexMap k (fun c ↦ P (mapπ₀ k c)) P
    (fun _ ↦ Iff.rfl)).flip
  have hBot := IsPullback.of_hasPullback (precompositionMap f y) v
  (hTop.paste_vert hBot).isoPullback.symm

/-- **HTT Lemma 5.5.5.12, applied to a summand.** Let `f` be an arrow with source `x` and
`g : x ⟶ y` an arrow to the fixed target. The union of components of the undercategory mapping
space `Map_{C_{x/}}(f, g)` corresponding to `P`: a component belongs to it if its image in the
space `CompositionSpace f y` modeling `Map(K, X)` lies in `P`. -/
def undercategorySummand (P : π₀ (CompositionSpace f y) → Prop) (g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) (hy : targetPoint ≫ g = y) :
    (leftMappingSpace (sliceArrow f f rfl) (sliceArrow f g h)).Subcomplex :=
  componentSubcomplex fun c ↦ P (mapπ₀ ((precompositionFiberIso f g h).inv ≫
    pullback.fst (precompositionMap f (targetPoint ≫ g)) (originalPoint f g h) ≫
      eqToHom (by rw [hy])) c)

/-- **HTT Lemma 7.2.2.24, homotopy-theoretic part.** Let `f : x ⟶ k` be an arrow of a
quasicategory (in the source: `u : 1 ⟶ K(A, n)`), let `y` be an object (the gerbe `X`), and
let `P` select a union of components of the space `CompositionSpace f y` modeling `Map(k, y)`
(the summand `Map^φ(K(A, n), X)`). Suppose that for every arrow `g : x ⟶ y` the summand of the
undercategory mapping space `Map_{C_{x/}}(f, g)` selected by `P` is contractible (in the source:
by Proposition 7.2.2.12 this mapping space is the discrete set of endomorphisms of `A`, and the
summand is the point `id_A`). Then precomposition with `f` restricted to the summand,
`θ_P : Map^P(k, y) ⟶ Map(x, y)`, is a trivial Kan fibration. -/
theorem rlp_monomorphisms_summandPrecompositionMap [C.Quasicategory]
    (P : π₀ (CompositionSpace f y) → Prop)
    (hP : ∀ (g : ArrowShape.{u} ⟶ C) (h : sourcePoint ≫ g = sourcePoint ≫ f)
      (hy : targetPoint ≫ g = y),
      (monomorphisms SSet.{u}).rlp
        (terminal.from (undercategorySummand f y P g h hy : SSet.{u}))) :
    (monomorphisms SSet.{u}).rlp (summandPrecompositionMap f y P) := by
  let := fibration_summandPrecompositionMap f y P
  refine rlp_monomorphisms_of_fibration_of_trivial_vertexFibers _ (fun v ↦ ?_)
  obtain ⟨g, h, hy, rfl⟩ := exists_eq_originalPoint f y v
  subst hy
  rw [eqToHom_refl, Category.comp_id]
  refine rlp_terminal_of_iso (summandFiberIso f _ P _).symm ?_
  refine rlp_terminal_of_iso
    (componentSubcomplexIso (precompositionFiberIso f g h) _).symm ?_
  have hsub : componentSubcomplex (fun c ↦ P (mapπ₀ (pullback.fst
      (precompositionMap f (targetPoint ≫ g)) (originalPoint f g h))
        (mapπ₀ (precompositionFiberIso f g h).inv c))) =
      undercategorySummand f _ P g h rfl := by
    unfold undercategorySummand
    congr 1
    funext c
    rw [eqToHom_refl, Category.comp_id, mapπ₀_comp_apply]
  rw [hsub]
  exact hP g h rfl

/-- **HTT Lemma 7.2.2.24, homotopy-theoretic part, as a homotopy equivalence.** Under the
hypotheses of `rlp_monomorphisms_summandPrecompositionMap`, `θ_P` has a simplicial homotopy
inverse. -/
theorem hasSimplicialHomotopyInverse_summandPrecompositionMap [C.Quasicategory]
    (P : π₀ (CompositionSpace f y) → Prop)
    (hP : ∀ (g : ArrowShape.{u} ⟶ C) (h : sourcePoint ≫ g = sourcePoint ≫ f)
      (hy : targetPoint ≫ g = y),
      (monomorphisms SSet.{u}).rlp
        (terminal.from (undercategorySummand f y P g h hy : SSet.{u}))) :
    LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (summandPrecompositionMap f y P) :=
  LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_monomorphisms_summandPrecompositionMap f y P hP)

/-- The map on components from the undercategory mapping space `Map_{C_{x/}}(f, g)` to the
space `CompositionSpace f y` modeling `Map(k, y)`, through the fiber of `θ` over `g`
(HTT Lemma 5.5.5.12). In the source, with `f = u : 1 ⟶ K(A, n)` and `g : 1 ⟶ X`, a component
of `Map_{X_*}(u, g) ≃ End(A)` (Proposition 7.2.2.12) goes to the component of the corresponding
map `K(A, n) ⟶ X`. -/
def undercategoryComponentMap (g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) (hy : targetPoint ≫ g = y) :
    π₀ (leftMappingSpace (sliceArrow f f rfl) (sliceArrow f g h)) → π₀ (CompositionSpace f y) :=
  mapπ₀ ((precompositionFiberIso f g h).inv ≫
    pullback.fst (precompositionMap f (targetPoint ≫ g)) (originalPoint f g h) ≫
      eqToHom (by rw [hy]))

/-- The summand `undercategorySummand f y P g h hy` is selected through
`undercategoryComponentMap`. -/
theorem undercategorySummand_eq (P : π₀ (CompositionSpace f y) → Prop)
    (g : ArrowShape.{u} ⟶ C) (h : sourcePoint ≫ g = sourcePoint ≫ f)
    (hy : targetPoint ≫ g = y) :
    undercategorySummand f y P g h hy =
      componentSubcomplex (fun c ↦ P (undercategoryComponentMap f y g h hy c)) :=
  rfl

/-- **HTT Lemma 7.2.2.24, reduction to the input of Proposition 7.2.2.12.** Suppose that for
every arrow `g : x ⟶ y` the undercategory mapping space `Map_{C_{x/}}(f, g)` is homotopically
discrete (every component is contractible) and exactly one of its components goes to a
component selected by `P`. Then `θ_P` is a trivial Kan fibration.

In the source, Proposition 7.2.2.12 makes `Map_{X_*}(u, g)` the discrete set `End(A)`, and the
`φ`-compatible summand `Map^φ(K(A, n), X)` meets it exactly in the component of `id_A`. -/
theorem rlp_monomorphisms_summandPrecompositionMap_of_existsUnique [C.Quasicategory]
    (P : π₀ (CompositionSpace f y) → Prop)
    (hdisc : ∀ (g : ArrowShape.{u} ⟶ C) (h : sourcePoint ≫ g = sourcePoint ≫ f),
      targetPoint ≫ g = y →
      ∀ c : π₀ (leftMappingSpace (sliceArrow f f rfl) (sliceArrow f g h)),
      (monomorphisms SSet.{u}).rlp (terminal.from (componentSubcomplex (· = c) : SSet.{u})))
    (huniq : ∀ (g : ArrowShape.{u} ⟶ C) (h : sourcePoint ≫ g = sourcePoint ≫ f)
      (hy : targetPoint ≫ g = y), ∃! c, P (undercategoryComponentMap f y g h hy c)) :
    (monomorphisms SSet.{u}).rlp (summandPrecompositionMap f y P) := by
  refine rlp_monomorphisms_summandPrecompositionMap f y P (fun g h hy ↦ ?_)
  obtain ⟨c, hc, hu⟩ := huniq g h hy
  have hsum : undercategorySummand f y P g h hy = componentSubcomplex (· = c) := by
    rw [undercategorySummand_eq]
    exact congrArg componentSubcomplex
      (funext fun d ↦ propext ⟨fun hd ↦ hu d hd, fun hd ↦ hd ▸ hc⟩)
  rw [hsum]
  exact hdisc g h hy c

/-- The same reduction, as a homotopy equivalence. -/
theorem hasSimplicialHomotopyInverse_summandPrecompositionMap_of_existsUnique [C.Quasicategory]
    (P : π₀ (CompositionSpace f y) → Prop)
    (hdisc : ∀ (g : ArrowShape.{u} ⟶ C) (h : sourcePoint ≫ g = sourcePoint ≫ f),
      targetPoint ≫ g = y →
      ∀ c : π₀ (leftMappingSpace (sliceArrow f f rfl) (sliceArrow f g h)),
      (monomorphisms SSet.{u}).rlp (terminal.from (componentSubcomplex (· = c) : SSet.{u})))
    (huniq : ∀ (g : ArrowShape.{u} ⟶ C) (h : sourcePoint ≫ g = sourcePoint ≫ f)
      (hy : targetPoint ≫ g = y), ∃! c, P (undercategoryComponentMap f y g h hy c)) :
    LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (summandPrecompositionMap f y P) :=
  LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_monomorphisms_summandPrecompositionMap_of_existsUnique f y P hdisc huniq)

end

end HigherToposTheory.UndercategoryMappingFiber
