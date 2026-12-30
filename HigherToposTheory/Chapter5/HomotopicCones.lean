module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter5.ProductPreservingLocalization
import all HigherToposTheory.Chapter5.SiftedColimitProducts
import all HigherToposTheory.Chapter5.SiftedPresheafGeneration
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Homotopic cones

Two limit cones with homotopic bases are homotopic, and so are two colimit cones. For the uniqueness
of colimits in HTT §1.2.13 this gives the comparison of the cones as functors. We also show that two
diagrams on a constant simplicial set are homotopic when their values are pairwise isomorphic.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (oppositeUnderJoinSimplexIso)
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Isomorphic objects of an ∞-category are isomorphic in the opposite ∞-category. -/
theorem nonempty_iso_op {X : SSet.{v}} [X.Quasicategory] {x y : X _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    Nonempty (HomotopyCategory.mk (X := X.op) (opObjEquiv.symm x) ≅
      HomotopyCategory.mk (X := X.op) (opObjEquiv.symm y)) := by
  obtain ⟨i, hi⟩ := exists_homMk_eq e.hom
  obtain ⟨r, hr⟩ := exists_homMk_eq e.inv
  have h {a b : X _⦋0⦌} {f : X.Edge a b} {g : X.Edge b a}
      (h : HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g = 𝟙 _) :
      HomotopyCategory.homMk (opEdge g) ≫ HomotopyCategory.homMk (opEdge f) = 𝟙 _ := by
    obtain ⟨t⟩ :=
      LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
      (h.trans (HomotopyCategory.homMk_id a).symm)
    refine (HomotopyCategory.homMk_comp_homMk (opTriangle t)).trans ?_
    rw [opEdge_id]
    exact HomotopyCategory.homMk_id _
  exact ⟨⟨HomotopyCategory.homMk (opEdge r), HomotopyCategory.homMk (opEdge i),
    h (by rw [hi, hr, e.hom_inv_id]), h (by rw [hi, hr, e.inv_hom_id])⟩⟩

/-- The opposites of homotopic functors are homotopic. -/
theorem AreHomotopic.opFunctor_map {K X : SSet.{v}} [X.Quasicategory] {f g : K ⟶ X}
    (h : AreHomotopic f g) : AreHomotopic (opFunctor.map f) (opFunctor.map g) := by
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory K X
  unfold AreHomotopic at h ⊢
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h ⊢
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := nonempty_iso_op (X := (ihom K).obj X) e
  let φ : ((ihom K).obj X).op ⟶ (ihom K.op).obj X.op := (oppositeFunctionSpace K X).hom
  have hv (f : K ⟶ X) : φ.app (op ⦋0⦌) (opObjEquiv.symm (functionSpaceVertexEquiv K X f)) =
      functionSpaceVertexEquiv K.op X.op (opFunctor.map f) := oppositeFunctionSpace_vertex f
  have e'' := (mapHomotopyCategory φ).mapIso e'
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hv f).symm) ≪≫ e'' ≪≫
    eqToIso (congrArg HomotopyCategory.mk (hv g))⟩

/-- Functors with homotopic opposites are homotopic. -/
theorem AreHomotopic.of_opFunctor_map {K X : SSet.{v}} [X.Quasicategory] {f g : K ⟶ X}
    (h : AreHomotopic (opFunctor.map f) (opFunctor.map g)) : AreHomotopic f g := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hn (f : K ⟶ X) : (opFunctorCompOpFunctorIso.app K).inv ≫ opFunctor.map (opFunctor.map f) ≫
      (opFunctorCompOpFunctorIso.app X).hom = f := by
    have := opFunctorCompOpFunctorIso.hom.naturality f
    exact (Iso.inv_comp_eq _).2 this
  have := (h.opFunctor_map.comp_right (opFunctorCompOpFunctorIso.app X).hom).comp_left
    (opFunctorCompOpFunctorIso.app K).inv
  rwa [hn, hn] at this

/-- Two limit cones with homotopic bases are homotopic. -/
theorem IsLimitDiagram.areHomotopic {K X : SSet.{v}} [X.Quasicategory]
    {a b : simplicialLeftCone K ⟶ X} (ha : IsLimitDiagram a) (hb : IsLimitDiagram b)
    (h : AreHomotopic (simplicialLeftConeDiagram.app K ≫ a) (simplicialLeftConeDiagram.app K ≫ b)) :
    AreHomotopic a b := by
  have : Mono (simplicialLeftConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_inr _ _
  obtain ⟨a', ha', haa⟩ := exists_homotopic_extension (simplicialLeftConeDiagram.app K) a h
  exact haa.trans (limit_cones_areHomotopic ha'
    ((isLimitDiagram_iff_of_areHomotopic haa).1 ha) hb)

/-- Two colimit cones with homotopic bases are homotopic. -/
theorem IsColimitDiagram.areHomotopic {K X : SSet.{v}} [X.Quasicategory]
    {a b : simplicialRightCone K ⟶ X} (ha : IsColimitDiagram a) (hb : IsColimitDiagram b)
    (h : AreHomotopic (simplicialRightConeDiagram.app K ≫ a)
      (simplicialRightConeDiagram.app K ≫ b)) : AreHomotopic a b := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have ha' := (isColimitDiagram_iff_isLimitDiagram_opposite a).1 ha
  have hb' := (isColimitDiagram_iff_isLimitDiagram_opposite b).1 hb
  have hc : AreHomotopic (oppositeCoconeDiagram a) (oppositeCoconeDiagram b) :=
    ha'.areHomotopic hb' (by
      have ea := oppositeCoconeDiagram_restrict a
      have eb := oppositeCoconeDiagram_restrict b
      exact (ea ▸ eb ▸ h.opFunctor_map :))
  have := hc.comp_left (oppositeUnderJoinSimplexIso K ⦋0⦌).hom
  have he (c : simplicialRightCone K ⟶ X) : (oppositeUnderJoinSimplexIso K ⦋0⦌).hom ≫
      oppositeCoconeDiagram c = opFunctor.map c := Iso.hom_inv_id_assoc _ _
  exact ((congrArg₂ AreHomotopic (he a) (he b)).mp this).of_opFunctor_map

/-- Two diagrams on a set are homotopic if their values are pairwise isomorphic. -/
theorem areHomotopic_of_discrete {A : Type v} {X : SSet.{v}} [X.Quasicategory]
    {f g : nerve (Discrete A) ⟶ X}
    (h : ∀ a, Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) a) ≅
      HomotopyCategory.mk (g.app (op ⦋0⦌) a))) : AreHomotopic f g := by
  have hk (a) : ∃ k : SSet.coherentIso.{v} ⟶ X, k.app (op ⦋0⦌) SSet.coherentIso.x₀ =
      f.app (op ⦋0⦌) a ∧ k.app (op ⦋0⦌) SSet.coherentIso.x₁ = g.app (op ⦋0⦌) a := by
    obtain ⟨e⟩ := h a
    exact LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices e
  choose k hk₀ hk₁ using hk
  let G : nerve (Discrete A) ⟶ (ihom SSet.coherentIso.{v}).obj X :=
    discreteDiagram fun a ↦ functionSpaceVertexEquiv _ _ (k ((Functor.const _).obj ⟨a⟩))
  have hG (x : SSet.coherentIso.{v} _⦋0⦌) (r : nerve (Discrete A) ⟶ X)
      (hr : ∀ a, (k a).app (op ⦋0⦌) x = r.app (op ⦋0⦌) a) :
      lift (𝟙 _) (SSet.const x) ≫ (β_ _ _).hom ≫ uncurry G = r := by
    have h₁ : lift (𝟙 (nerve (Discrete A))) (SSet.const x) ≫ (β_ _ _).hom ≫ uncurry G =
        G ≫ evalAtVertex x X := by
      rw [comp_evalAtVertex, ← Category.assoc]
      congr 1
    refine h₁.trans ((ProductPreservingLocalization.isConstant_nerve_discrete A).hom_ext fun y ↦ ?_)
    obtain ⟨a, rfl⟩ : ∃ a : A, (Functor.const _).obj ⟨a⟩ = y :=
      ⟨_, ProductPreservingLocalization.point_eq y⟩
    refine (congrArg ((evalAtVertex x X).app (op ⦋0⦌)) (discreteDiagram_app_zero _ a)).trans ?_
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    exact hr _
  let : SSet.coherentIso.{v}.KanComplex := coherentIso_kanComplex
  exact (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).2
      ⟨(β_ _ _).hom ≫ uncurry G, hG _ f hk₀, hG _ g hk₁⟩

end

end HigherToposTheory
