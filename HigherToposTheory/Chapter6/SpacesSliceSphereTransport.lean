module

public import HigherToposTheory.Chapter6.SpacesSliceRestrictionTest
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.UniversalColimits

/-!
# Transport of the sphere test from a Kan fibration replacement

For HTT Definition 6.5.1.1 the object at which the group is taken is a
vertex of the original slice, not its fibrant model in a strict slice.
Evaluation at either end of the walking isomorphism is a trivial Kan
fibration. This lets us transport the entire test, including the chosen
sphere cone and its localization edge, between isomorphic vertices.
-/

public section

noncomputable section

open CategoryTheory HomotopicalAlgebra Limits MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- Triviality of the homotopy group is invariant under equivalence of objects. -/
theorem hasTrivialHomotopyGroup_iff_of_iso {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) (n : ℕ) :
    HasTrivialHomotopyGroup x n ↔ HasTrivialHomotopyGroup y n := by
  obtain ⟨J, hx, hy⟩ := exists_coherentIso_of_isomorphic_vertices i
  let t := curry (fst coherentIso.{u} (Δ[0] : SSet.{u}) ≫ J)
  let := quasicategory_ihom coherentIso C
  have h (v : coherentIso.{u} _⦋0⦌) :
      HasTrivialHomotopyGroup (SSet.yonedaEquiv t) n ↔ HasTrivialHomotopyGroup (J.app _ v) n := by
    let a := (SSet.const v : (Δ[0] : SSet.{u}) ⟶ coherentIso)
    let : Mono a := stdSimplex.isTerminalObj₀.mono_from a
    let e := (pre a).app C ≫ (pointIhomIso C).hom
    have he : trivialKanFibrations e := by
      have hp : trivialKanFibrations ((pre a).app C) := by
        rw [trivialKanFibrations_eq_rlp_monomorphisms]
        exact (categoricalEquivalences_iff_rlp_monomorphisms_pre a).1
          (coherentIso_endpoint_categoricalEquivalence v) C
      exact trivialKanFibrations.comp_mem _ _ hp (trivialKanFibrations.of_isIso _)
    have ht : t ≫ e = SSet.const (J.app _ v) := by
      unfold e
      rw [← SSet.const_comp, ← Category.assoc]
      change lift (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _) ≫ uncurry (t ≫ (pre a).app C) = _
      unfold t
      rw [uncurry_pre_app, uncurry_curry, ← Category.assoc, ← Category.assoc]
      congr 1
    have H := hasTrivialHomotopyGroup_iff_of_trivialKanFibration he (SSet.yonedaEquiv t) n
    rw [← SSet.yonedaEquiv_comp, ht, SSet.yonedaEquiv_const] at H
    exact H
  rw [← hx, ← hy, ← h, ← h]

namespace SpacesSliceMapping

attribute [local instance] kanQuillenModelCategory

variable {X Y A : SSet.{u}} [X.KanComplex] [Y.KanComplex] [A.KanComplex]

/-- In the original slice, a trivial cofibration into the replacement
preserves and reflects the homotopy group condition at every degree. -/
theorem hasTrivialHomotopyGroup_spacesEdge_iff_of_replacement
    (f : A ⟶ Y) (j : A ⟶ X) (q : X ⟶ Y) [Mono j]
    (hj : simplicialGeometricWeakEquivalences j) (hf : j ≫ q = f) (k : ℕ) :
    HasTrivialHomotopyGroup (overcategoryVertex (spacesEdge f)) k ↔
      HasTrivialHomotopyGroup (overcategoryVertex (spacesEdge q)) k := by
  let := quasicategory_simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of Y)) :
    (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})
  obtain ⟨i⟩ := nonempty_iso_overcategoryVertex_spacesEdge_comp j q
    ((SSet.modelCategoryQuillen.cofibration_iff j).2 inferInstance) ((weakEquivalence_iff j).2 hj)
  rw [← hf]
  exact hasTrivialHomotopyGroup_iff_of_iso i k

open CartesianMonoidalCategory (snd)

/-- The evaluation leg itself has final relative zero-truncation in the
slice of spaces, before any limit recognition. Only the underlying projected
simplex is compared, so no equality of chosen endpoints is required. -/
theorem sphereLeg_hasFinalRelativeTruncation (q : X ⟶ Y) [Fibration q] (n : ℕ)
    (f : A ⟶ Y) (j : A ⟶ X) (hj : simplicialGeometricWeakEquivalences j) (hf : j ≫ q = f)
    (h : HasFinalRelativeTruncation ((n : ℤ) - 1) (spacesEdge f))
    (k : ℕ) (hk : k < n) [(leftFibrationCotensor q ∂Δ[k + 1]).KanComplex]
    (e : leftFibrationCotensor q ∂Δ[k + 1] ⟶ X)
    (he : e = lift (SSet.const (boundaryLastVertex k)) (𝟙 _) ≫ uncurry
      (pullback.fst ((ihom (∂Δ[k + 1] : SSet.{u})).map q) (curry (snd (∂Δ[k + 1] : SSet.{u}) Y))))
    {a b : (simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of Y)) :
      (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})) _⦋0⦌} (ev : Edge a b)
    (hev : (ev.map (simplicialOvercategoryProjection _)).edge = (spacesEdge e).edge) :
    HasFinalRelativeTruncation 0 ev := by
  rw [hasFinalRelativeTruncation_iff_map_sliceProjection, hasFinalRelativeTruncation_congr 0 _ _ hev]
  exact sphereEvaluation_hasFinalRelativeTruncation q n f j hj hf h k hk e he

open BisimplicialDiagonal RealizationConnectivity

/-- The original weighted realization square gives the input to the sphere
test for any Kan representative, with no limit recognition premise. -/
theorem hasFinalRelativeTruncation_spacesEdge_of_replacement {F G : Diagram.{u}}
    (g : F ⟶ G) (n : ℕ)
    (h : ∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (g.app (op ⦋d⦌)))
    (rF : realization F ⟶ X) (rG : realization G ⟶ Y) (f : X ⟶ Y)
    (hrF : simplicialGeometricWeakEquivalences rF) (hrG : simplicialGeometricWeakEquivalences rG)
    (hsq : rF ≫ f = realizationMap g ≫ rG) :
    HasFinalRelativeTruncation ((n : ℤ) - 1) (spacesEdge f) := by
  apply hasFinalRelativeTruncation_spacesEdge
  exact fun p _ hp ↦ replacement_slicePrecomp_weak g n h rF rG f hrF hrG hsq p hp

end SpacesSliceMapping

end HigherToposTheory
