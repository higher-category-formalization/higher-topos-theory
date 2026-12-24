module

public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter5.DiagonalCofinal
import HigherToposTheory.Chapter5.FilteredContractible
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.CategoryTheory.Distributive.Monoidal

/-!
# Sifted simplicial sets

HTT Definition 5.5.8.1, Example 5.5.8.3 and Proposition 5.5.8.7 (April 9, 2017, printed
pp. 506–507, [PDF pp. 524–525](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=524)).

A simplicial set is sifted when it has a vertex and its diagonal `K ⟶ K × K` is cofinal in
the sense of HTT Definition 4.1.1.1 (`IsSifted`). The product is the Cartesian product `⊗`
of simplicial sets and the diagonal is `lift (𝟙 K) (𝟙 K)`.

## Proposition 5.5.8.7

HTT compares homotopy groups at a vertex and invokes Whitehead's theorem. We argue in the
homotopy category of Kan complexes instead, through the localization `toKanHomotopyCategory`
that detects weak homotopy equivalences
(`isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map`). By HTT Proposition 4.1.1.3(3)
the diagonal `δ` becomes invertible there. Both projections `K × K ⟶ K` are left inverse to
`δ`, so they become equal. Fix a vertex `x` and write `t : K ⟶ Δ⁰`. The map
`(𝟙, t ≫ x) : K ⟶ K × K` then shows that `𝟙 K` and `t ≫ x` become equal, while `x ≫ t` is
the identity of `Δ⁰`. Hence `t` becomes invertible, which is weak contractibility.

## Example 5.5.8.3

HTT cites Proposition 5.3.1.22. For a filtered ∞-category `C`, that proposition makes the
map `C ⟶ Fun(K, C)` cofinal for each finite `K`. We take for `K` the coproduct of two
copies of the point. Evaluation at the two points identifies `Fun(K, C)` with `C × C` and
turns `C ⟶ Fun(K, C)` into the diagonal.
Isomorphisms are cofinal (HTT Proposition 4.1.1.3(1)), and cofinal maps compose, one
direction of the two-out-of-three property 4.1.1.3(2).
A filtered ∞-category is weakly contractible (HTT Lemma 5.3.1.20), so it has a vertex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial

universe u v

namespace HigherToposTheory

open SSet

/-- HTT Definition 5.5.8.1. A simplicial set `K` is sifted if it is nonempty and the diagonal
`K ⟶ K × K` is cofinal. Nonempty means that `K` has a vertex. Every simplex has vertices, so
this is the same as having a simplex in some dimension. -/
structure IsSifted (K : SSet.{u}) : Prop where
  /-- A sifted simplicial set has a vertex. -/
  nonempty : Nonempty (K _⦋0⦌)
  /-- The diagonal of a sifted simplicial set is cofinal. -/
  isCofinal_diag : IsCofinal (lift (𝟙 K) (𝟙 K) : K ⟶ K ⊗ K)

/-- HTT Proposition 5.5.8.7. A sifted simplicial set is weakly contractible. The proof works
in the homotopy category of Kan complexes; see the module documentation. -/
theorem IsSifted.isWeaklyContractible {K : SSet.{u}} (hK : IsSifted K) :
    IsWeaklyContractible K := by
  obtain ⟨x⟩ := hK.nonempty
  let F := toKanHomotopyCategory.{u}
  have : IsIso (F.map (lift (𝟙 K) (𝟙 K))) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_isCofinal hK.isCofinal_diag)
  have hpr : F.map (fst K K) = F.map (snd K K) := by
    rw [← cancel_epi (F.map (lift (𝟙 K) (𝟙 K))), ← F.map_comp, ← F.map_comp, lift_fst,
      lift_snd]
  let t := stdSimplex.isTerminalObj₀.from K
  let v : (Δ[0] : SSet.{u}) ⟶ K := SSet.const x
  have hc : F.map (t ≫ v) = 𝟙 _ := by
    rw [← lift_snd (𝟙 K) (t ≫ v), F.map_comp, ← hpr, ← F.map_comp, lift_fst, F.map_id]
  rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map]
  refine ⟨F.map v, by rw [← F.map_comp, hc], ?_⟩
  rw [← F.map_comp, stdSimplex.isTerminalObj₀.hom_ext (v ≫ t) (𝟙 _), F.map_id]

noncomputable section TwoPoints

variable (C : SSet.{u})

/-- The two-point discrete simplicial set, the coproduct of two copies of the point. -/
private abbrev twoPoints : SSet.{u} := 𝟙_ SSet.{u} ⨿ 𝟙_ SSet.{u}

/-- Evaluation `Fun(K, C) ⟶ C` at a point of `K`. -/
private def evalAt {K : SSet.{u}} (p : 𝟙_ SSet.{u} ⟶ K) : (ihom K).obj C ⟶ C :=
  (λ_ _).inv ≫ (p ▷ _) ≫ (ihom.ev K).app C

private theorem comp_evalAt {K T : SSet.{u}} (p : 𝟙_ SSet.{u} ⟶ K)
    (f : T ⟶ (ihom K).obj C) : f ≫ evalAt C p = (λ_ T).inv ≫ (p ▷ T) ≫ uncurry f := by
  rw [evalAt, uncurry_eq, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]

/-- Evaluation at the two points, `Fun(K, C) ⟶ C × C` for `K` the two-point set. -/
private def evalPair : (ihom twoPoints.{u}).obj C ⟶ C ⊗ C :=
  lift (evalAt C coprod.inl) (evalAt C coprod.inr)

/-- The inverse of `evalPair`: a pair of maps defines a diagram on two points. -/
private def evalPairInv : C ⊗ C ⟶ (ihom twoPoints.{u}).obj C :=
  curry ((rightDistrib (C ⊗ C) _ _).inv ≫
    coprod.desc (snd _ _ ≫ fst C C) (snd _ _ ≫ snd C C))

private instance : IsIso (evalPair C) := by
  refine ⟨evalPairInv C, ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, evalPairInv, uncurry_curry, uncurry_id_eq_ev,
      ← cancel_epi (rightDistrib _ _ _).hom]
    apply coprod.hom_ext
    · rw [coprod_inl_rightDistrib_hom_assoc, coprod_inl_rightDistrib_hom_assoc,
        ← whisker_exchange_assoc, whiskerRight_coprod_inl_rightDistrib_inv_assoc,
        coprod.inl_desc, CartesianMonoidalCategory.whiskerLeft_snd_assoc, evalPair, lift_fst,
        evalAt, ← CartesianMonoidalCategory.leftUnitor_hom, Iso.hom_inv_id_assoc]
    · rw [coprod_inr_rightDistrib_hom_assoc, coprod_inr_rightDistrib_hom_assoc,
        ← whisker_exchange_assoc, whiskerRight_coprod_inr_rightDistrib_inv_assoc,
        coprod.inr_desc, CartesianMonoidalCategory.whiskerLeft_snd_assoc, evalPair, lift_snd,
        evalAt, ← CartesianMonoidalCategory.leftUnitor_hom, Iso.hom_inv_id_assoc]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, evalPair, lift_fst, comp_evalAt, evalPairInv, uncurry_curry,
        whiskerRight_coprod_inl_rightDistrib_inv_assoc, coprod.inl_desc,
        ← CartesianMonoidalCategory.leftUnitor_hom, Iso.inv_hom_id_assoc, Category.id_comp]
    · rw [Category.assoc, evalPair, lift_snd, comp_evalAt, evalPairInv, uncurry_curry,
        whiskerRight_coprod_inr_rightDistrib_inv_assoc, coprod.inr_desc,
        ← CartesianMonoidalCategory.leftUnitor_hom, Iso.inv_hom_id_assoc, Category.id_comp]

private theorem functorDiagonal_comp_evalPair :
    functorDiagonal twoPoints.{u} C ≫ evalPair C = lift (𝟙 C) (𝟙 C) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, evalPair, lift_fst, lift_fst, comp_evalAt, uncurry_functorDiagonal,
      CartesianMonoidalCategory.whiskerRight_snd, ← CartesianMonoidalCategory.leftUnitor_hom,
      Iso.inv_hom_id]
  · rw [Category.assoc, evalPair, lift_snd, lift_snd, comp_evalAt, uncurry_functorDiagonal,
      CartesianMonoidalCategory.whiskerRight_snd, ← CartesianMonoidalCategory.leftUnitor_hom,
      Iso.inv_hom_id]

end TwoPoints

/-- A `κ`-filtered ∞-category is sifted, for every regular cardinal `κ`. Every `κ`-filtered
∞-category is filtered, so this is HTT Example 5.5.8.3 (the case `κ = ℵ₀`) restated for any
`κ`. -/
theorem IsKappaFiltered.isSifted {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaFiltered C κ) : IsSifted C where
  nonempty := hC.isWeaklyContractible.nonempty
  isCofinal_diag := by
    rw [← functorDiagonal_comp_evalPair]
    exact (isCofinal_functorDiagonal_of_isKappaFiltered hC
      (hasCardinalLT_of_finite _ _ hC.2.1.aleph0_le)).comp (isCofinal_of_isIso _)

/-- HTT Example 5.5.8.3. Filtered ∞-categories are sifted. -/
theorem IsFiltered.isSifted {C : SSet.{u}} (hC : IsFiltered C) : IsSifted C :=
  IsKappaFiltered.isSifted hC

end HigherToposTheory
