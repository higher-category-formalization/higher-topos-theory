module

public import HigherToposTheory.Chapter6.RealizationConnectivityCells
public import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter2.TruncatedKanComplexes
import HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting

/-!
# Connectivity of the realization map of a simplicial diagram

[HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697).
The comparison uses the original weighted realization and its natural
diagonal identification.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open HigherToposTheory.BisimplicialDiagonal
open scoped Simplicial

universe u

namespace HigherToposTheory.RealizationConnectivity

noncomputable section

local instance realizationConnectivityKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- The zero row maps to the diagonal using the original outer degeneracy in
each degree. -/
def zeroRowToDiagonal (F : Diagram.{u}) : F.obj (op ⦋0⦌) ⟶ diagonal.obj F where
  app d := (F.map (SimplexCategory.const d.unop ⦋0⦌ 0).op).app d
  naturality {d e} a := by
    let z (d : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ d :=
      (SimplexCategory.const d.unop ⦋0⦌ 0).op
    have h : z d ≫ a = z e := by
      apply Quiver.Hom.unop_inj
      exact SimplexCategory.eq_const_to_zero _
    change (F.obj (op ⦋0⦌)).map a ≫ (F.map (z e)).app e =
      (F.map (z d)).app d ≫ ((F.map a).app d ≫ (F.obj e).map a)
    rw [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, h]
    exact (F.map (z e)).naturality a

@[simp]
theorem zeroRowToDiagonal_app_zero (F : Diagram.{u}) :
    (zeroRowToDiagonal F).app (op ⦋0⦌) = 𝟙 _ := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by
    exact SimplexCategory.const_eq_id
  simp [zeroRowToDiagonal, h]

@[reassoc]
theorem zeroRowToDiagonal_naturality {F G : Diagram.{u}} (q : F ⟶ G) :
    q.app (op ⦋0⦌) ≫ zeroRowToDiagonal G = zeroRowToDiagonal F ≫ diagonal.map q := by
  apply NatTrans.ext
  funext d
  change (q.app (op ⦋0⦌) ≫ G.map (SimplexCategory.const d.unop ⦋0⦌ 0).op).app d =
    (F.map (SimplexCategory.const d.unop ⦋0⦌ 0).op ≫ q.app d).app d
  rw [q.naturality]

/-- The original diagonal is surjective on components if the zero row is
surjective on components. -/
theorem diagonal_surjective_components {F G : Diagram.{u}} (q : F ⟶ G)
    (h : Function.Surjective (mapπ₀ (q.app (op ⦋0⦌)))) :
    Function.Surjective (mapπ₀ (diagonal.map q)) := by
  intro t
  obtain ⟨v, rfl⟩ := π₀.mk_surjective t
  obtain ⟨s, hs⟩ := h (π₀.mk (show (G.obj (op ⦋0⦌)) _⦋0⦌ from v))
  refine ⟨mapπ₀ (zeroRowToDiagonal F) s, ?_⟩
  rw [← mapπ₀_comp_apply, ← zeroRowToDiagonal_naturality, mapπ₀_comp_apply, hs, mapπ₀_mk]
  rw [zeroRowToDiagonal_app_zero]
  rfl

/-- The degree-zero weak equivalence in the source lemma gives a surjection
on components for the actual weighted realization map. -/
theorem realization_surjective_components {F G : Diagram.{u}} (q : F ⟶ G)
    (h : simplicialGeometricWeakEquivalences (q.app (op ⦋0⦌))) :
    Function.Surjective (mapπ₀ (realizationMap q)) := by
  have h₀ : Function.Surjective (mapπ₀ (q.app (op ⦋0⦌))) :=
    ((isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components _ h)).surjective
  intro t
  obtain ⟨s, hs⟩ := diagonal_surjective_components q h₀ (mapπ₀ (realizationIso G).hom t)
  refine ⟨mapπ₀ (realizationIso F).inv s, ?_⟩
  have hq : (realizationIso F).inv ≫ realizationMap q =
      diagonal.map q ≫ (realizationIso G).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← realizationIso_natural, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [← mapπ₀_comp_apply, hq, mapπ₀_comp_apply, hs, ← mapπ₀_comp_apply, Iso.hom_inv_id]
  exact mapπ₀_id_apply t

/-- In the degree-zero case an actual Kan fibration representative has a
vertex over every vertex of the weakly equivalent target. -/
theorem realization_vertex_lifts_of_fibration {F G : Diagram.{u}} (q : F ⟶ G)
    (h : simplicialGeometricWeakEquivalences (q.app (op ⦋0⦌)))
    {A B : SSet.{u}} (p : A ⟶ B) [Fibration p]
    (s : realization F ⟶ A) (t : realization G ⟶ B)
    (ht : simplicialGeometricWeakEquivalences t) (hsq : s ≫ p = realizationMap q ≫ t)
    (y : B _⦋0⦌) : ∃ x : A _⦋0⦌, p.app (op ⦋0⦌) x = y := by
  have hT : Function.Surjective (mapπ₀ t) :=
    ((isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components _ ht)).surjective
  obtain ⟨b, hb⟩ := hT (π₀.mk y)
  obtain ⟨a, ha⟩ := realization_surjective_components q h b
  apply exists_vertex_of_mapπ₀_eq p (mapπ₀ s a)
  rw [← mapπ₀_comp_apply, hsq, mapπ₀_comp_apply, ha, hb]

/-- A rowwise monomorphism which is onto on the diagonal simplices through degree
`n` has the required relative lifting property on its actual weighted realization. -/
theorem realization_lifts_of_surjective_through {F G : Diagram.{u}} (q : F ⟶ G)
    (hq : ∀ d, Mono (q.app d)) (n : ℕ)
    (h : ∀ d : ℕ, d ≤ n → Function.Surjective ((q.app (op ⦋d⦌)).app (op ⦋d⦌)))
    {A B : SSet.{u}} (p : A ⟶ B) (hp : (boundaryAbove n).rlp p) :
    HasLiftingProperty (realizationMap q) p := by
  let hm : Mono (diagonal.map q) := (NatTrans.mono_iff_mono_app _).2 (fun d ↦ by
    change Mono ((q.app d).app d)
    let : Mono (q.app d) := hq d
    infer_instance)
  have hi := hasLiftingProperty_of_surjective_through (diagonal.map q) p n h
    ((boundaryAbove_rlp_iff p n).1 hp)
  let a : Arrow.mk (realizationMap q) ≅ Arrow.mk (diagonal.map q) :=
    Arrow.isoMk (realizationIso F) (realizationIso G) (realizationIso_natural q).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_left a p).2 hi

/-- In the strict low-degree case, the realization comparison lifts against
Kan fibrations with `(n - 1)`-truncated vertex fibers. The dimension test is
`n < d` on an attaching boundary of dimension `d`. -/
theorem realization_lifts_of_isIso_through {F G : Diagram.{u}} (q : F ⟶ G)
    (hm : ∀ d, Mono (q.app d)) (n : ℕ) (h : ∀ d : ℕ, d ≤ n → IsIso (q.app (op ⦋d⦌)))
    {A B : SSet.{u}} (p : A ⟶ B) [Fibration p]
    (hp : ∀ v : (Δ[0] : SSet.{u}) ⟶ B, IsHomotopyTruncated ((n : ℤ) - 1) (pullback p v)) :
    HasLiftingProperty (realizationMap q) p := by
  refine realization_lifts_of_surjective_through q hm n ?_ p ?_
  · intro d hd
    let : IsIso (q.app (op ⦋d⦌)) := h d hd
    exact ((isIso_iff_bijective _).1 (show IsIso ((q.app (op ⦋d⦌)).app (op ⦋d⦌)) from inferInstance)).surjective
  · apply (boundaryAbove_rlp_iff p n).2
    intro d hd
    apply hasLiftingProperty_boundary_of_fibration_of_truncated_vertexFibers p hp d
    simpa using (Int.ofNat_lt.mpr hd)

end

end HigherToposTheory.RealizationConnectivity
