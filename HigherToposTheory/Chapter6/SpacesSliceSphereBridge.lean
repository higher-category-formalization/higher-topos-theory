module

public import HigherToposTheory.Chapter6.SpacesSliceSphereTransport
public import HigherToposTheory.Chapter6.SpacesSliceSphereCone
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SpacesSliceMappingModel
import all HigherToposTheory.Chapter6.SpacesSliceSphereCotensor
import all HigherToposTheory.Chapter3.LeftFibrationCotensor

/-!
# The original sphere cone and the realization test

The cone, its last edge and the truncation assertion for that edge are
independent of recognition as a limit. Only the connectivity conclusions require it.
-/

public section

noncomputable section

open CategoryTheory HomotopicalAlgebra Limits MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.SpacesSliceMapping

attribute [local instance] kanQuillenModelCategory cotensor_kan cotensor_fibration

variable {X Y A : SSet.{u}} [X.KanComplex] [Y.KanComplex] [A.KanComplex]

omit [X.KanComplex] [Y.KanComplex] in
/-- Last-vertex evaluation in the cone is literal evaluation on the pullback. -/
theorem sphereEval_eq (q : X ⟶ Y) (k : ℕ) :
    sphereEval q k = lift (SSet.const (boundaryLastVertex k)) (𝟙 _) ≫ uncurry
      (pullback.fst ((ihom (∂Δ[k + 1] : SSet.{u})).map q) (curry (snd (∂Δ[k + 1] : SSet.{u}) Y))) := by
  change lift (SSet.const (boundaryLastVertex k)) (𝟙 _) ≫ uncurry (𝟙 _ ≫
    pullback.fst ((ihom (∂Δ[k + 1] : SSet.{u})).map q) (curry (snd (∂Δ[k + 1] : SSet.{u}) Y))) = _
  rw [Category.id_comp]

/-- The leg of the actual cone, including the finality of its relative 0-truncation. -/
theorem strictSphereCone_final_leg (q : X ⟶ Y) [Fibration q] (n : ℕ)
    (f : A ⟶ Y) (j : A ⟶ X) (hj : simplicialGeometricWeakEquivalences j) (hf : j ≫ q = f)
    (h : HasFinalRelativeTruncation ((n : ℤ) - 1) (spacesEdge f)) (k : ℕ) (hk : k < n) :
    simplicialJoinInr _ _ ≫ strictSphereCone q k ≫ strictSliceComparison Y =
        SSet.const (overcategoryVertex (spacesEdge q)) ∧
      ∃ ev : Edge (overcategoryVertex (spacesEdge (leftFibrationCotensorProjection q ∂Δ[k + 1])))
          (overcategoryVertex (spacesEdge q)),
        SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge k ≫ strictSphereCone q k ≫
          strictSliceComparison Y ∧
        (ev.map (simplicialOvercategoryProjection _)).edge = (spacesEdge (sphereEval q k)).edge ∧
        HasFinalRelativeTruncation 0 ev := by
  refine ⟨by rw [← Category.assoc, strictSphereCone_inr, SSet.const_comp,
    strictSliceComparison_vertex], ?_⟩
  let e := (strictSphereEdge q k).map (strictSliceComparison Y)
  refine ⟨Edge.mk e.edge (e.src_eq.trans (strictSliceComparison_vertex _))
    (e.tgt_eq.trans (strictSliceComparison_vertex _)), ?_, strictSphereEdge_projection q k, ?_⟩
  · rw [← Category.assoc, ← strictSphereCone_eval, SSet.yonedaEquiv_symm_comp]
    rfl
  · refine sphereLeg_hasFinalRelativeTruncation q n f j hj hf h k hk (sphereEval q k) ?_
      _ (strictSphereEdge_projection q k)
    exact sphereEval_eq q k

/-- It suffices to recognize the cones for a single chosen fibration replacement. -/
theorem isNConnective_of_replacement_limits (f : A ⟶ Y) (j : A ⟶ X) (q : X ⟶ Y)
    [Mono j] [Fibration q] (hj : simplicialGeometricWeakEquivalences j) (hf : j ≫ q = f)
    (n : ℕ) (h : HasFinalRelativeTruncation ((n : ℤ) - 1) (spacesEdge f))
    (hl : ∀ k : ℕ, k < n → IsLimitDiagram (strictSphereCone q k)) :
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ))) (spacesEdge f) := by
  refine isNConnective_spacesEdge_of_hasFinalRelativeTruncation f n h fun k hk ↦ ?_
  rw [hasTrivialHomotopyGroup_spacesEdge_iff_of_replacement f j q hj hf]
  obtain ⟨hc, ev, he, _, ht⟩ := strictSphereCone_final_leg q n f j hj hf h k hk
  let := strictSliceNerve_quasicategory Y
  let := quasicategory_simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of Y)) :
    (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})
  exact ⟨_, hc, (isLimitDiagram_comp_iff_of_categoricalEquivalences
    (strictSliceComparison_equivalence Y) _).2 (hl k hk), _, ev, he, ht⟩

/-- Only limit recognition of the actual strict cone is needed. -/
theorem isNConnective_of_strictSphereCone_limits (f : A ⟶ Y) (n : ℕ)
    (h : HasFinalRelativeTruncation ((n : ℤ) - 1) (spacesEdge f))
    (hl : ∀ {Z : SSet.{u}} [Z.KanComplex] (q : Z ⟶ Y) [Fibration q],
      ∀ k : ℕ, k < n → IsLimitDiagram (strictSphereCone q k)) :
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ))) (spacesEdge f) := by
  let M := MorphismProperty.factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) f
  obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff M.i).1 M.hi
  let : Mono M.i := (SSet.modelCategoryQuillen.cofibration_iff _).1 hc
  let : Fibration M.p := (fibration_iff _).2 M.hp
  let : M.Z.KanComplex := isFibrant_of_fibration M.p
  have hj : simplicialGeometricWeakEquivalences M.i := (weakEquivalence_iff _).1 hw
  exact isNConnective_of_replacement_limits f M.i M.p hj M.fac n h (hl M.p)

open HigherToposTheory.BisimplicialDiagonal

/-- HTT 6.5.3.10 for the represented realization arrow, pending only recognition. -/
theorem isNConnective_spacesEdge_of_replacement_of_strictSphereCone_limits {F G : Diagram.{u}}
    (g : F ⟶ G) (n : ℕ)
    (h : ∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (g.app (op ⦋d⦌)))
    (rF : realization F ⟶ X) (rG : realization G ⟶ Y) (f : X ⟶ Y)
    (hrF : simplicialGeometricWeakEquivalences rF) (hrG : simplicialGeometricWeakEquivalences rG)
    (hsq : rF ≫ f = realizationMap g ≫ rG)
    (hl : ∀ {Z : SSet.{u}} [Z.KanComplex] (q : Z ⟶ Y) [Fibration q],
      ∀ k : ℕ, k < n → IsLimitDiagram (strictSphereCone q k)) :
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ))) (spacesEdge f) :=
  isNConnective_of_strictSphereCone_limits f n
    (hasFinalRelativeTruncation_spacesEdge_of_replacement g n h rF rG f hrF hrG hsq) hl

end HigherToposTheory.SpacesSliceMapping
