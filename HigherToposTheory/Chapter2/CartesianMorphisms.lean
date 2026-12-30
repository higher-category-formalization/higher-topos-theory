module

public import HigherToposTheory.Chapter2.CartesianFibrations

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Cartesian morphisms in the homotopy category

Let `p : X ⟶ S` be an inner fibration over an ∞-category. Whether an edge of `X` is `p`-Cartesian
depends only on its class in the homotopy category of `X`. We record the resulting property of
morphisms (`cartesianMorphisms p`) and translate
[HTT Propositions 2.4.1.5 and 2.4.1.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=134)
into statements about composition in the homotopy category.
-/

public section

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {X S : SSet.{u}}

/-- The morphisms of the homotopy category of `X` that are represented by a `p`-Cartesian edge. -/
def cartesianMorphisms (p : X ⟶ S) : MorphismProperty X.HomotopyCategory := fun x y φ ↦
  ∃ e : Edge x.as.as y.as.as, homMk e = φ ∧ IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge)

variable [S.Quasicategory] {p : X ⟶ S} [InnerFibration p]

omit [S.Quasicategory] in
private theorem exists_homMk_eq [X.Quasicategory] {x y : X _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : ∃ e : Edge x y, homMk e = φ :=
  exists_edge_of_homotopyCategory_hom φ

private theorem isCartesianEdge_first_iff {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z}
    {c : Edge x z} (h : homMk a ≫ homMk b = homMk c)
    (hb : IsCartesianEdge p (SSet.yonedaEquiv.symm b.edge)) :
    IsCartesianEdge p (SSet.yonedaEquiv.symm a.edge) ↔
      IsCartesianEdge p (SSet.yonedaEquiv.symm c.edge) := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq h
  have key := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p
    (SSet.yonedaEquiv.symm t.simplex)
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
    stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, t.d₁, t.d₂] at key
  exact key hb

/-- Being `p`-Cartesian depends only on the class of the edge in the homotopy category. -/
theorem cartesianMorphisms_homMk_iff {x y : X _⦋0⦌} (e : Edge x y) :
    cartesianMorphisms p (homMk e) ↔ IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge) := by
  refine ⟨?_, fun h ↦ ⟨e, rfl, h⟩⟩
  rintro ⟨e', h, he'⟩
  have hid : IsIso (homMk (Edge.id x)) := by
    rw [HomotopyCategory.homMk_id]
    infer_instance
  refine (isCartesianEdge_first_iff (a := Edge.id x) (b := e') (c := e) ?_ he').1
    ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p _).1 hid).1
  rw [HomotopyCategory.homMk_id]
  exact (Category.id_comp _).trans h

/-- HTT Proposition 2.4.1.7 in the homotopy category: if `ψ` is Cartesian, then `φ` is Cartesian if
and only if `φ ≫ ψ` is. -/
theorem cartesianMorphisms_comp_iff {x y z : X.HomotopyCategory} {φ : x ⟶ y} {ψ : y ⟶ z}
    (hψ : cartesianMorphisms p ψ) :
    cartesianMorphisms p (φ ≫ ψ) ↔ cartesianMorphisms p φ := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  induction x using HomotopyCategory.rec with | mk x => ?_
  induction y using HomotopyCategory.rec with | mk y => ?_
  induction z using HomotopyCategory.rec with | mk z => ?_
  obtain ⟨a, rfl⟩ := exists_homMk_eq φ
  obtain ⟨b, rfl⟩ := exists_homMk_eq ψ
  obtain ⟨c, hc⟩ := exists_homMk_eq (homMk a ≫ homMk b)
  rw [← hc, cartesianMorphisms_homMk_iff, cartesianMorphisms_homMk_iff]
  exact (isCartesianEdge_first_iff hc.symm ((cartesianMorphisms_homMk_iff b).1 hψ)).symm

/-- HTT Proposition 2.4.1.5 in the homotopy category: a morphism is an isomorphism if and only if it
is Cartesian and its image under `p` is an isomorphism. -/
theorem isIso_iff_cartesianMorphisms {x y : X.HomotopyCategory} (φ : x ⟶ y) :
    IsIso φ ↔ cartesianMorphisms p φ ∧ IsIso ((mapHomotopyCategory p).map φ) := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  induction x using HomotopyCategory.rec with | mk x => ?_
  induction y using HomotopyCategory.rec with | mk y => ?_
  obtain ⟨e, rfl⟩ := exists_homMk_eq φ
  rw [cartesianMorphisms_homMk_iff]
  exact isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p e

/-- Isomorphisms are Cartesian. -/
theorem cartesianMorphisms_of_isIso {x y : X.HomotopyCategory} (φ : x ⟶ y) [hφ : IsIso φ] :
    cartesianMorphisms p φ :=
  ((isIso_iff_cartesianMorphisms φ).1 hφ).1

/-- Composition with an isomorphism on the left preserves and reflects Cartesian morphisms. -/
theorem cartesianMorphisms_isIso_comp_iff {x y z : X.HomotopyCategory} (φ : x ⟶ y) [hφ : IsIso φ]
    (ψ : y ⟶ z) : cartesianMorphisms p (φ ≫ ψ) ↔ cartesianMorphisms p ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (cartesianMorphisms_comp_iff h).2 (cartesianMorphisms_of_isIso φ)⟩
  have h' := (cartesianMorphisms_comp_iff h).2 (cartesianMorphisms_of_isIso (p := p) (inv φ))
  rwa [IsIso.inv_hom_id_assoc] at h'

omit [InnerFibration p] in
/-- Let `b` be a Cartesian edge and `c` an edge with the same target. For every edge `a` of `S` such
that `a ≫ p(b)` is homotopic to `p(c)`, there is an edge `φ` with `p(φ) = a` such that `φ ≫ b` is
homotopic to `c`. -/
theorem IsCartesianEdge.exists_edge_factorization {x y z : X _⦋0⦌} {b : Edge y z}
    (hb : IsCartesianEdge p (SSet.yonedaEquiv.symm b.edge)) (c : Edge x z)
    (a : Edge (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y))
    (h : homMk a ≫ homMk (b.map p) = homMk (c.map p)) :
    ∃ φ : Edge x y, homMk φ ≫ homMk b = homMk c ∧ φ.map p = a := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq h
  obtain ⟨σ, h₀, h₁, hσ⟩ := hb.exists_triangle
    (SSet.yonedaEquiv.symm c.edge)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, b.tgt_eq,
      c.tgt_eq])
    (SSet.yonedaEquiv.symm t.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]; exact (SSet.yonedaEquiv_symm_comp _ _).symm)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]; exact (SSet.yonedaEquiv_symm_comp _ _).symm)
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
  have hs (j : Fin 3) {e : X _⦋1⦌} (hj : stdSimplex.δ j ≫ SSet.yonedaEquiv.symm s =
      SSet.yonedaEquiv.symm e) : X.δ j s = e := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm] at hj
    exact SSet.yonedaEquiv.symm.injective hj
  have hsrc : X.δ 1 (X.δ 2 s) = x := by
    rw [← c.src_eq, ← hs 1 h₁]
    exact ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ X (show (1 : Fin 2) ≤ 1 from le_rfl)) s
  have htgt : X.δ 0 (X.δ 2 s) = y := by
    rw [← b.src_eq, ← hs 0 h₀]
    exact ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ X (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)) s
  let φ : Edge x y := Edge.mk (X.δ 2 s) hsrc htgt
  refine ⟨φ, homMk_comp_homMk (Edge.CompStruct.mk s rfl (hs 0 h₀) (hs 1 h₁)), ?_⟩
  apply Edge.ext
  have hσ' : p.app (op ⦋2⦌) s = t.simplex := SSet.yonedaEquiv.symm.injective
    ((SSet.yonedaEquiv_symm_comp _ _).symm.trans hσ)
  change p.app (op ⦋1⦌) (X.δ 2 s) = _
  rw [← t.d₂, ← hσ']
  exact ConcreteCategory.congr_hom (p.naturality _) s

/-- Morphisms into the target of a Cartesian morphism `ψ` factor through `ψ`, with a prescribed
image under `p`. The factorization need not be unique in the homotopy category. -/
theorem cartesianMorphisms.exists_factorization {x y z : X.HomotopyCategory} {ψ : y ⟶ z}
    (hψ : cartesianMorphisms p ψ) (χ : x ⟶ z)
    (β : (mapHomotopyCategory p).obj x ⟶ (mapHomotopyCategory p).obj y)
    (h : β ≫ (mapHomotopyCategory p).map ψ = (mapHomotopyCategory p).map χ) :
    ∃ φ : x ⟶ y, φ ≫ ψ = χ ∧ (mapHomotopyCategory p).map φ = β := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  induction x using HomotopyCategory.rec with | mk x => ?_
  induction y using HomotopyCategory.rec with | mk y => ?_
  induction z using HomotopyCategory.rec with | mk z => ?_
  obtain ⟨b, rfl⟩ := exists_homMk_eq ψ
  obtain ⟨c, rfl⟩ := exists_homMk_eq χ
  obtain ⟨a, rfl⟩ := exists_homMk_eq (x := p.app (op ⦋0⦌) x) (y := p.app (op ⦋0⦌) y) β
  obtain ⟨φ, hφ, hφp⟩ := ((cartesianMorphisms_homMk_iff b).1 hψ).exists_edge_factorization c a h
  exact ⟨homMk φ, hφ, congrArg homMk hφp⟩

/-- An edge of `X` can be replaced by a homotopic edge with a prescribed image in the homotopy class
of its image. -/
theorem exists_edge_map_eq (p : X ⟶ S) [InnerFibration p] {x y : X _⦋0⦌} (e : Edge x y)
    (a : Edge (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)) (h : homMk a = homMk (e.map p)) :
    ∃ φ : Edge x y, homMk φ = homMk e ∧ φ.map p = a := by
  have hid : cartesianMorphisms p (homMk (Edge.id y)) := by
    rw [HomotopyCategory.homMk_id]
    exact cartesianMorphisms_of_isIso _
  obtain ⟨φ, hφ, hφp⟩ := ((cartesianMorphisms_homMk_iff _).1 hid).exists_edge_factorization e a (by
    have h' : homMk ((Edge.id y).map p) = 𝟙 _ :=
      (congrArg (mapHomotopyCategory p).map (HomotopyCategory.homMk_id y)).trans
        ((mapHomotopyCategory p).map_id _)
    rw [h', h]
    exact Category.comp_id _)
  refine ⟨φ, ?_, hφp⟩
  rw [← hφ, HomotopyCategory.homMk_id]
  exact (Category.comp_id _).symm

/-- Let `p` be a Cartesian fibration and let `z` be a vertex of `X`. Every edge `a` into `p(z)`
lifts to a Cartesian edge into `z`. -/
theorem IsCartesianFibration.exists_cartesian_edge {p : X ⟶ S} (hp : IsCartesianFibration p)
    {s : S _⦋0⦌} {z : X _⦋0⦌} (a : Edge s (p.app (op ⦋0⦌) z)) :
    ∃ (y : X _⦋0⦌) (κ : Edge y z), p.app (op ⦋0⦌) y = s ∧ (κ.map p).edge = a.edge ∧
      cartesianMorphisms p (homMk κ) := by
  have : InnerFibration p := hp.1
  obtain ⟨κ, h₀, hκ, hc⟩ := hp.2 (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm z) (by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, a.tgt_eq, SSet.yonedaEquiv_symm_comp])
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective κ
  rw [stdSimplex.δ_comp_yonedaEquiv_symm] at h₀
  have hx := SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp _ _).symm.trans hκ)
  let κ : Edge (X.δ 1 x) z := Edge.mk x rfl (SSet.yonedaEquiv.symm.injective h₀)
  refine ⟨_, κ, ?_, hx, (cartesianMorphisms_homMk_iff κ).2 hc⟩
  rw [← (κ.map p).src_eq, ← a.src_eq]
  exact congrArg _ hx

end HigherToposTheory
