module

public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The fundamental group and the homotopy category

Let `X` be a Kan complex and `x` a vertex. An element of `π₁(X, x)` is the class of an edge from
`x` to `x`. It is the same as an endomorphism of `x` in the homotopy category of `X`. The product of
`π₁(X, x)` is the composition of paths, so that `a * b` corresponds to `a ≫ b`.

- `SimplicialHomotopyGroup.loopHom`: the endomorphism given by an element of `π₁(X, x)`.
- `SimplicialHomotopyGroup.loopHom_mul`, `SimplicialHomotopyGroup.bijective_loopHom`,
  `SimplicialHomotopyGroup.loopHom_map`: it is multiplicative, bijective and natural.
-/

public section

open CategoryTheory SSet Opposite
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace SimplicialHomotopyGroup

variable {X Y : SSet.{u}} {x : X _⦋0⦌}

/-- The edge given by a pointed `1`-simplex. -/
@[expose] def loopEdge (p : X.PtSimplex 1 x) : Edge x x :=
  Edge.mk (SSet.yonedaEquiv p.map)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, PtSimplex.δ_map, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, PtSimplex.δ_map, SSet.yonedaEquiv_const])

private def compStructOfFaces {e₀₁ e₁₂ e₀₂ : Edge x x} (s : (Δ[2] : SSet.{u}) ⟶ X)
    (h₂ : SSet.yonedaEquiv (stdSimplex.δ 2 ≫ s) = e₀₁.edge)
    (h₀ : SSet.yonedaEquiv (stdSimplex.δ 0 ≫ s) = e₁₂.edge)
    (h₁ : SSet.yonedaEquiv (stdSimplex.δ 1 ≫ s) = e₀₂.edge) : Edge.CompStruct e₀₁ e₁₂ e₀₂ :=
  Edge.CompStruct.mk (SSet.yonedaEquiv s)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₂]) (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₀])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₁])

/-- A product of pointed `1`-simplices is a composition of edges. -/
def loopCompStruct {p q r : X.PtSimplex 1 x} (h : PtSimplex.MulStruct p q r 0) :
    Edge.CompStruct (loopEdge p) (loopEdge q) (loopEdge r) :=
  compStructOfFaces h.map (congrArg SSet.yonedaEquiv h.δ_succ_succ_map)
    (congrArg SSet.yonedaEquiv h.δ_castSucc_castSucc_map)
    (congrArg SSet.yonedaEquiv h.δ_succ_castSucc_map)

private theorem homMk_loopEdge_comp {p q r : X.PtSimplex 1 x} (h : PtSimplex.MulStruct p q r 0) :
    homMk (loopEdge p) ≫ homMk (loopEdge q) = homMk (loopEdge r) :=
  HomotopyCategory.homMk_comp_homMk (loopCompStruct h)

private theorem yonedaEquiv_const_edge :
    SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) = X.σ 0 x := by
  rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
    SSet.yonedaEquiv_const]

private theorem homMk_loopEdge_const : homMk (loopEdge (x := x) .const) = 𝟙 _ := by
  rw [← HomotopyCategory.homMk_id]
  refine congrArg homMk (Edge.ext yonedaEquiv_const_edge)

/-- The endomorphism of `x` in the homotopy category given by an element of `π₁(X, x)`. -/
def loopHom : SimplicialHomotopyGroup X 1 x → (HomotopyCategory.mk x ⟶ HomotopyCategory.mk x) :=
  Quot.lift (fun p ↦ homMk (loopEdge p)) fun p q ⟨h⟩ ↦ by
    have h' := homMk_loopEdge_comp (PtSimplex.relStructSuccEquivMulStruct (i := 0) h)
    rw [homMk_loopEdge_const, Category.comp_id] at h'
    exact h'.symm

/-- The endomorphism of the class of a loop is the class of its edge. -/
theorem loopHom_mk (p : X.PtSimplex 1 x) : loopHom (mk p) = homMk (loopEdge p) := by
  rfl

/-- `loopHom` takes products to compositions. -/
theorem loopHom_mul [X.KanComplex] (a b : SimplicialHomotopyGroup X 1 x) :
    loopHom (a * b) = loopHom a ≫ loopHom b := by
  induction a using induction_on with | h p => ?_
  induction b using induction_on with | h q => ?_
  rw [mk_mul_mk, loopHom_mk, loopHom_mk, loopHom_mk]
  exact (homMk_loopEdge_comp (mulStruct p q 0)).symm

private def ptSimplexOfEdge (e : Edge x x) : X.PtSimplex 1 x where
  map := SSet.yonedaEquiv.symm e.edge
  comm := boundary.hom_ext fun i ↦ by
    fin_cases i
    · exact e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero x)
    · exact e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero x)

private theorem loopEdge_ptSimplexOfEdge (e : Edge x x) : loopEdge (ptSimplexOfEdge e) = e :=
  Edge.ext (Equiv.apply_symm_apply _ _)

/-- Every endomorphism of `x` is given by a unique element of the fundamental group. -/
theorem bijective_loopHom [X.KanComplex] : Function.Bijective (loopHom (x := x)) := by
  refine ⟨fun a b hab ↦ ?_, fun φ ↦ ?_⟩
  · induction a using induction_on with | h p => ?_
    induction b using induction_on with | h q => ?_
    rw [loopHom_mk, loopHom_mk, ← Category.comp_id (homMk (loopEdge p)),
      ← homMk_loopEdge_const] at hab
    obtain ⟨h⟩ :=
      LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hab
    refine (mk_eq_mk_iff' p q).2 ⟨{
      map := SSet.yonedaEquiv.symm h.simplex
      δ_castSucc_castSucc_map := ?_
      δ_succ_castSucc_map := ?_
      δ_succ_succ_map := ?_
      δ_map_of_lt := fun j hj ↦ (Nat.not_lt_zero _ hj).elim
      δ_map_of_gt := fun j hj ↦ (by
        have := j.isLt
        have : 2 < j.val := hj
        omega) }⟩
    all_goals apply SSet.yonedaEquiv.injective
    all_goals rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    · exact h.d₀
    · exact h.d₁
    · exact h.d₂
  · obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
    exact ⟨mk (ptSimplexOfEdge e), (loopHom_mk _).trans
      (congrArg homMk (loopEdge_ptSimplexOfEdge (x := x) e))⟩

/-- `loopHom` is natural. -/
theorem loopHom_map (f : X ⟶ Y) (a : SimplicialHomotopyGroup X 1 x) :
    loopHom (map f _ rfl a) = (mapHomotopyCategory f).map (loopHom a) := by
  induction a using induction_on with | h p => ?_
  rfl

end SimplicialHomotopyGroup

end HigherToposTheory
