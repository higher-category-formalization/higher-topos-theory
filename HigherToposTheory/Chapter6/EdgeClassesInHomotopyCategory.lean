module

public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter5.FactorizationSystems
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Classes of morphisms in the homotopy category

Let `S` be a class of edges of an ∞-category `C`. A morphism of the homotopy category `hC` *lies in
`S`* (`EdgeClass.HomMem S`) if some edge representing it does. When `S` is the left or the right
class of a factorization system
([HTT Definition 5.2.8.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=390)), every edge
representing the morphism then belongs to `S`, and the cancellation properties of the two classes
become statements about composites in `hC`.

This is used in `PullbackStableSaturation`, where all the steps that do not involve diagrams are
carried out in the homotopy category of `C` and of `Fun(Δ¹, C)`.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace EdgeClass

variable {C : SSet.{u}}

/-- A morphism of the homotopy category lies in the class `S` if some edge of `S` represents it. -/
def HomMem (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) {x y : C _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : Prop :=
  ∃ f : Edge x y, homMk f = φ ∧ SSet.yonedaEquiv.symm f.edge ∈ S

theorem homMem_homMk {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {x y : C _⦋0⦌} {f : Edge x y}
    (h : SSet.yonedaEquiv.symm f.edge ∈ S) : HomMem S (homMk f) :=
  ⟨f, rfl, h⟩

variable [C.Quasicategory] {L R : Set ((Δ[1] : SSet.{u}) ⟶ C)}

omit [C.Quasicategory] in
private theorem face {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (t : Edge.CompStruct f g h) :
    stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex = SSet.yonedaEquiv.symm f.edge ∧
      stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex = SSet.yonedaEquiv.symm g.edge ∧
      stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex =
        SSet.yonedaEquiv.symm h.edge := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  · rw [t.d₂]
  · rw [t.d₀]
  · rw [t.d₁]

private theorem left_iff_edge (F : IsFactorizationSystem L R) {x y z : C _⦋0⦌} {f : Edge x y}
    {g : Edge y z} {h : Edge x z} (w : homMk f ≫ homMk g = homMk h)
    (hf : SSet.yonedaEquiv.symm f.edge ∈ L) :
    SSet.yonedaEquiv.symm g.edge ∈ L ↔ SSet.yonedaEquiv.symm h.edge ∈ L := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq w
  obtain ⟨h₂, h₀, h₁⟩ := face t
  rw [F.left_eq_leftOrthogonal] at hf ⊢
  rw [← h₀, ← h₁]
  exact mem_leftOrthogonal_triangle_iff _ (by rwa [h₂])

private theorem right_iff_edge (F : IsFactorizationSystem L R) {x y z : C _⦋0⦌} {f : Edge x y}
    {g : Edge y z} {h : Edge x z} (w : homMk f ≫ homMk g = homMk h)
    (hg : SSet.yonedaEquiv.symm g.edge ∈ R) :
    SSet.yonedaEquiv.symm f.edge ∈ R ↔ SSet.yonedaEquiv.symm h.edge ∈ R := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq w
  obtain ⟨h₂, h₀, h₁⟩ := face t
  rw [F.right_eq_rightOrthogonal] at hg ⊢
  rw [← h₂, ← h₁]
  exact mem_rightOrthogonal_triangle_iff _ (by rwa [h₀])

theorem isEquivalenceEdge_edge_iff {x y : C _⦋0⦌} (f : Edge x y) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm f.edge) ↔ IsIso (homMk f) :=
  ⟨isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _),
    isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm⟩

/-- Membership in the left class does not depend on the representing edge. -/
theorem homMem_left_iff (F : IsFactorizationSystem L R) {x y : C _⦋0⦌} (f : Edge x y) :
    HomMem L (homMk f) ↔ SSet.yonedaEquiv.symm f.edge ∈ L := by
  refine ⟨fun ⟨f', h, hf'⟩ ↦ ?_, homMem_homMk⟩
  refine (left_iff_edge F (f := Edge.id x) (g := f') ?_ ?_).1 hf'
  · rw [HomotopyCategory.homMk_id, Category.id_comp, h]
  · refine F.left_of_isEquivalenceEdge ((isEquivalenceEdge_edge_iff _).2 ?_)
    rw [HomotopyCategory.homMk_id]
    infer_instance

/-- Membership in the right class does not depend on the representing edge. -/
theorem homMem_right_iff (F : IsFactorizationSystem L R) {x y : C _⦋0⦌} (f : Edge x y) :
    HomMem R (homMk f) ↔ SSet.yonedaEquiv.symm f.edge ∈ R := by
  refine ⟨fun ⟨f', h, hf'⟩ ↦ ?_, homMem_homMk⟩
  refine (right_iff_edge F (g := Edge.id y) (f := f') ?_ ?_).1 hf'
  · rw [HomotopyCategory.homMk_id, Category.comp_id, h]
  · refine F.right_of_isEquivalenceEdge ((isEquivalenceEdge_edge_iff _).2 ?_)
    rw [HomotopyCategory.homMk_id]
    infer_instance

/-- If `φ` lies in the left class, then `ψ` does exactly when `ψ ∘ φ` does. -/
theorem HomMem.left_iff (F : IsFactorizationSystem L R) {x y z : C _⦋0⦌}
    {φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y} (hφ : HomMem L φ)
    (ψ : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z) : HomMem L ψ ↔ HomMem L (φ ≫ ψ) := by
  obtain ⟨f, rfl, hf⟩ := hφ
  obtain ⟨g, rfl⟩ := SliceClassification.exists_homMk_eq ψ
  obtain ⟨h, hh⟩ := SliceClassification.exists_homMk_eq (homMk f ≫ homMk g)
  rw [← hh, homMem_left_iff F, homMem_left_iff F]
  exact left_iff_edge F hh.symm hf

/-- If `ψ` lies in the right class, then `φ` does exactly when `ψ ∘ φ` does. -/
theorem HomMem.right_iff (F : IsFactorizationSystem L R) {x y z : C _⦋0⦌}
    {ψ : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z} (hψ : HomMem R ψ)
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : HomMem R φ ↔ HomMem R (φ ≫ ψ) := by
  obtain ⟨g, rfl, hg⟩ := hψ
  obtain ⟨f, rfl⟩ := SliceClassification.exists_homMk_eq φ
  obtain ⟨h, hh⟩ := SliceClassification.exists_homMk_eq (homMk f ≫ homMk g)
  rw [← hh, homMem_right_iff F, homMem_right_iff F]
  exact right_iff_edge F hh.symm hg

theorem homMem_left_of_isIso (F : IsFactorizationSystem L R) {x y : C _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) [IsIso φ] : HomMem L φ := by
  obtain ⟨f, rfl⟩ := SliceClassification.exists_homMk_eq φ
  exact homMem_homMk (F.left_of_isEquivalenceEdge ((isEquivalenceEdge_edge_iff f).2 ‹_›))

theorem homMem_right_of_isIso (F : IsFactorizationSystem L R) {x y : C _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) [IsIso φ] : HomMem R φ := by
  obtain ⟨f, rfl⟩ := SliceClassification.exists_homMk_eq φ
  exact homMem_homMk (F.right_of_isEquivalenceEdge ((isEquivalenceEdge_edge_iff f).2 ‹_›))

/-- Membership in the left class is not changed by a following isomorphism. -/
theorem homMem_left_comp_isIso_iff (F : IsFactorizationSystem L R) {x y z : C _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    (ψ : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z) [IsIso ψ] :
    HomMem L (φ ≫ ψ) ↔ HomMem L φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.left_iff F ψ).1 (homMem_left_of_isIso F ψ)⟩
  have := (h.left_iff F (inv ψ)).1 (homMem_left_of_isIso F _)
  rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at this

/-- Membership in the right class is not changed by a preceding isomorphism. -/
theorem homMem_right_isIso_comp_iff (F : IsFactorizationSystem L R) {x y z : C _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    (ψ : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z) [IsIso φ] :
    HomMem R (φ ≫ ψ) ↔ HomMem R ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.right_iff F φ).1 (homMem_right_of_isIso F φ)⟩
  have := (h.right_iff F (inv φ)).1 (homMem_right_of_isIso F _)
  rwa [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] at this

/-- A morphism which is orthogonal to itself is an equivalence. -/
private theorem isEquivalenceEdge_of_isOrthogonal_self {p : (Δ[1] : SSet.{u}) ⟶ C}
    (hp : IsOrthogonal p p) : IsEquivalenceEdge p := by
  have h₀ : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have h₁ : stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have h₂ : stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  obtain ⟨-, -, -, -, -, -, h⟩ := exists_retract_data_of_isOrthogonal
    (stdSimplex.σ (0 : Fin 2) ≫ p) (h := p) (by rw [← Category.assoc, h₁, Category.id_comp])
    (by rw [← Category.assoc, h₀, Category.id_comp]; exact hp)
  refine isEquivalenceEdge_of_isEdgeRetract h ?_
  rw [← Category.assoc, h₂, Category.assoc, delta_one_comp_eq_const_edgeSource]
  exact isIso_homMk_of_edge_eq (Edge.id (edgeSource p)) _ (by rw [yonedaEquiv_deg_const]; rfl)
    (by rw [HomotopyCategory.homMk_id]; infer_instance)

/-- A morphism in both classes of a factorization system is an isomorphism. -/
theorem HomMem.isIso (F : IsFactorizationSystem L R) {x y : C _⦋0⦌}
    {φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y} (hl : HomMem L φ) (hr : HomMem R φ) :
    IsIso φ := by
  obtain ⟨f, rfl⟩ := SliceClassification.exists_homMk_eq φ
  rw [homMem_left_iff F] at hl
  rw [homMem_right_iff F] at hr
  exact (isEquivalenceEdge_edge_iff f).1
    (isEquivalenceEdge_of_isOrthogonal_self (F.orthogonal hl hr))

/-- Every morphism of the homotopy category is a morphism of the left class followed by one of the
right class. -/
theorem exists_factorization (F : IsFactorizationSystem L R) {x y : C _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ (z : C _⦋0⦌) (l : HomotopyCategory.mk x ⟶ HomotopyCategory.mk z)
      (r : HomotopyCategory.mk z ⟶ HomotopyCategory.mk y),
      HomMem L l ∧ HomMem R r ∧ l ≫ r = φ := by
  obtain ⟨f, rfl⟩ := SliceClassification.exists_homMk_eq φ
  obtain ⟨σ, h₁, h₂, h₀⟩ := F.exists_factorization (SSet.yonedaEquiv.symm f.edge)
  have hf : C.δ (1 : Fin 3) (SSet.yonedaEquiv σ) = f.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  obtain ⟨z, l, r, hl, hr, w⟩ : ∃ (z : C _⦋0⦌) (l : Edge x z) (r : Edge z y),
      l.edge = C.δ (2 : Fin 3) (SSet.yonedaEquiv σ) ∧
      r.edge = C.δ (0 : Fin 3) (SSet.yonedaEquiv σ) ∧ homMk l ≫ homMk r = homMk f := by
    let s := SSet.yonedaEquiv σ
    let l : Edge x (C.δ (0 : Fin 2) (C.δ (2 : Fin 3) s)) := Edge.mk (C.δ (2 : Fin 3) s)
      ((C.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) s).trans
        ((congrArg _ hf).trans f.src_eq)) rfl
    let r : Edge (C.δ (0 : Fin 2) (C.δ (2 : Fin 3) s)) y := Edge.mk (C.δ (0 : Fin 3) s)
      (C.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) s).symm
      ((C.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) s).symm.trans
        ((congrArg _ hf).trans f.tgt_eq))
    exact ⟨_, l, r, rfl, rfl, HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (e₀₁ := l) (e₁₂ := r) (e₀₂ := f) s rfl rfl hf)⟩
  refine ⟨z, homMk l, homMk r, homMem_homMk ?_, homMem_homMk ?_, w⟩
  · rwa [hl, ← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
  · rwa [hr, ← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]

end EdgeClass

end

end HigherToposTheory
