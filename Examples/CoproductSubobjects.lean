module

import all Examples.UniversalColimits
import all Examples.ColimitTransformations
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import Examples.SemitoposSlices
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.ProductPreservingLocalization
import HigherToposTheory.Chapter6.CoproductSubobjects
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.InitialSourceMonomorphisms
import HigherToposTheory.Chapter7.OpenSubsetSlices
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-! Witnesses and negative control for HTT Remark 6.2.3.9 and Corollary 6.2.3.11.

- **General pullback of `⊤`**: in any quasicategory with pullbacks and any diagram on `A`,
  `θ ⊤ = ⊤`.
- **Terminal quasicategory `Δ[0]`**: meets all hypotheses for `Bool`-indexed coproducts
  (private helpers of `Examples/ColimitTransformations` and `Examples/UniversalColimits`, reached
  through `import all`), witnessing decomposition, the order embedding, coproduct diagrams with
  prescribed summands, the printed and stronger forms of Corollary 6.2.3.11, and the
  transformation form.
- **Moving witness in `spaces.{0}` for HTT Remark 6.2.3.9 (including bijectivity of `θ`)**:
  for a separately supplied coproduct cone `d` of `Δ⁰ ⊔ Δ⁰` (two copies of the point),
  selecting the proper subobject `[∅ → Δ⁰] ≠ ⊤` on `false` and `⊤` on `true` yields a subobject
  `S₀` of the cone point of `d` whose pullbacks along `d`'s summand inclusions are literally
  `[∅ → Δ⁰]` (`≠ ⊤`) on `false` and `⊤` on `true`. (Unfolding
  `DisjointCoproductPullback.upperLeftCorner` uses
  `import all HigherToposTheory.Chapter6.DisjointCoproductPullback`.)
- **Nontrivial witness in `spaces.{0}` for HTT Corollary 6.2.3.11**: the coproduct of the
  effective epimorphisms `Bool → Unit` (a non-equivalence surjection) and `Unit → Unit` exists and
  is an effective epimorphism.
- **Negative control in the four-element Boolean locale semitopos (`Examples.SemitoposSlices.X`)**:
  small colimits exist and are universal, so `θ` is an order embedding for the coproduct
  `⊤ ⊔ ⊤`, yet `θ` is not surjective because coproducts in a nontrivial locale are not disjoint
  (both summand inclusions agree while `[∅ → ⊤] ≠ ⊤`). -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom
  IsInitial)
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-! ### General and `Δ[0]` witnesses -/

/-- In any quasicategory with pullbacks, `θ ⊤ = ⊤`: pulling the largest subobject back to each
summand gives the largest subobject. -/
example {C : SSet.{0}} [C.Quasicategory] (hp : IsCartesianFibration (arrowEndpoint C 1))
    {A : Type} (d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{0}) ⟶ C) :
    InfinitySubobject.pullbackSummands hp d ⊤ = ⊤ :=
  funext fun _ ↦ InfinitySubobject.pullback_top hp _

/-- Every diagram `N(A) ⋆ Δ⁰ ⟶ Δ[0]` is a coproduct diagram. -/
private theorem isCoproductDiagram_point {A : Type}
    (d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{0}) ⟶ Δ[0]) : IsCoproductDiagram d :=
  isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ d

/-- Remark 6.2.3.9 in `Δ[0]`, for a coproduct of two objects: a monomorphism into the coproduct
is the coproduct of monomorphisms into the summands. -/
example (d : simplicialJoin (nerve (Discrete Bool)) (Δ[0] : SSet.{0}) ⟶ Δ[0])
    (m : InfinityMonoOver (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d))) :
    ∃ β : simplicialJoin (nerve (Discrete Bool)) (Δ[0] : SSet.{0}) ⟶
        (ihom (Δ[1] : SSet.{0})).obj Δ[0],
      IsCartesianTransformation β ∧ β ≫ arrowEndpoint Δ[0] 1 = d ∧
        (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ β))).edge = m.hom.edge ∧
        IsColimitDiagram (β ≫ arrowEndpoint Δ[0] 0) ∧
        ∀ k, IsMonomorphism (arrowVertexEdge ((simplicialJoinInl _ Δ[0] ≫ β).app (op ⦋0⦌) k)) :=
  exists_isCartesianTransformation_of_isMonomorphism (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (isCoproductDiagram_point d) m

/-- Remark 6.2.3.9 in `Δ[0]`, for a coproduct of two objects: `θ` is an order embedding. -/
example (d : simplicialJoin (nerve (Discrete Bool)) (Δ[0] : SSet.{0}) ⟶ Δ[0])
    (S S' : InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d))) :
    InfinitySubobject.pullbackSummandsEmbedding (hasUniversalColimitsOfShape_point _)
        exists_isInfinityColimit_point (isCoproductDiagram_point d) S ≤
      InfinitySubobject.pullbackSummandsEmbedding (hasUniversalColimitsOfShape_point _)
        exists_isInfinityColimit_point (isCoproductDiagram_point d) S' ↔ S ≤ S' :=
  OrderEmbedding.le_iff_le _

/-- Any two vertices of `Δ[0]` are equal. -/
private theorem point_eq (x y : (Δ[0] : SSet.{0}) _⦋0⦌) : x = y :=
  stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

/-- Corollary 6.2.3.11 in `Δ[0]`, as printed, for coproducts of two objects: the summands are
joined by equivalences, so the induced map of coproducts exists and is an effective
epimorphism. -/
example (dX dY : simplicialJoin (nerve (Discrete Bool)) (Δ[0] : SSet.{0}) ⟶ Δ[0]) :
    ∃ φ : SSet.Edge (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ dX))
      (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ dY)), IsEffectiveEpimorphism φ :=
  (exists_coproductMap_isEffectiveEpimorphism (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (isCoproductDiagram_point dX) (isCoproductDiagram_point dY)
    (fun _ ↦ (SSet.Edge.id _).ofEq rfl (point_eq _ _))
    fun _ ↦ isEffectiveEpimorphism_of_isIso _ (isIso_homMk_point _)).imp fun _ h ↦ h.2

/-- In `Δ[0]`, every family indexed by `Bool` has a coproduct diagram with those summands. -/
example (X : Bool → (Δ[0] : SSet.{0}) _⦋0⦌) :
    ∃ d : simplicialJoin (nerve (Discrete Bool)) (Δ[0] : SSet.{0}) ⟶ Δ[0],
      simplicialJoinInl _ Δ[0] ≫ d = discreteDiagram X ∧ IsCoproductDiagram d ∧
      ∀ a, (simplicialJoinInl _ Δ[0] ≫ d).app _ (SSet.yonedaEquiv (discreteNerveVertex Bool a)) =
        X a :=
  exists_isCoproductDiagram exists_isInfinityColimit_point X

/-- Corollary 6.2.3.11 in `Δ[0]`, in the homotopy-category form, for a coproduct of two objects:
the identity of the coproduct restricts on each summand to the inclusion after the identity, an
effective epimorphism. -/
example (q : simplicialJoin (nerve (Discrete Bool)) (Δ[0] : SSet.{0}) ⟶ Δ[0]) :
    IsEffectiveEpimorphism (SSet.Edge.id (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ q))) :=
  isEffectiveEpimorphism_of_isCoproductDiagram (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (isCoproductDiagram_point q) _ _ (fun _ ↦ SSet.Edge.id _)
    (fun _ ↦ isEffectiveEpimorphism_id _)
    (fun _ ↦ SSet.HomotopyCategory.homMk (joinConeLeg q _)) fun _ ↦ by
      rw [SSet.HomotopyCategory.homMk_id, SSet.HomotopyCategory.homMk_id, Category.comp_id,
        Category.id_comp]

/-- Corollary 6.2.3.11 in `Δ[0]`, for a transformation onto a coproduct of two objects. -/
example (α : simplicialJoin (nerve (Discrete Bool)) (Δ[0] : SSet.{0}) ⟶
    (ihom (Δ[1] : SSet.{0})).obj Δ[0]) :
    IsEffectiveEpimorphism
      (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ α))) :=
  isEffectiveEpimorphism_apex_of_isCoproductDiagram (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point α (isCoproductDiagram_point _)
    fun _ ↦ isEffectiveEpimorphism_of_isIso _ (isIso_homMk_point _)

/-! ### Moving witnesses in `spaces.{0}` -/

private theorem isInitial_src_of_edge {C : SSet.{u}} [C.Quasicategory]
    (hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u}) C) {x y : C _⦋0⦌}
    (e : SSet.Edge x y) (hy : IsInitial C y) : IsInitial C x := by
  have h1 : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
    have hδ : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) = y := by
      rw [e.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply]
    simpa [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const] using hδ
  have h0 : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    have hδ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) = x := by
      rw [e.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
    simpa [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const] using hδ
  rw [← h0]
  exact isInitial_of_edge_to_isInitial hUniv (SSet.yonedaEquiv.symm e.edge) (h1.symm ▸ hy)

private abbrev TwoSpaceShape : SSet.{1} := nerve (Discrete (ULift.{1} Bool))

private instance : FunctorToTypes.Small.{0} TwoSpaceShape := fun d ↦ by
  change Small.{0} (ComposableArrows (Discrete (ULift.{1} Bool)) d.unop.len)
  refine small_of_injective (β := Fin (d.unop.len + 1) → Bool)
    (f := fun F i ↦ (F.obj i).as.down) fun F G h ↦ ?_
  exact CategoryTheory.Functor.ext
    (fun i ↦ Discrete.ext (ULift.down_injective (congrFun h i))) fun _ _ _ ↦ Subsingleton.elim _ _

private instance : FunctorToTypes.Small.{0} (⊥_ SSet.{1}) := fun d ↦
  let : IsEmpty ((⊥_ SSet.{1}).obj d) :=
    ⟨fun x ↦ ((Limits.initial.to ((Functor.const _).obj PEmpty.{2})).app d x).elim⟩
  small_of_injective (f := (isEmptyElim : (⊥_ SSet.{1}).obj d → PEmpty.{1})) fun x ↦
    isEmptyElim x

private instance : FunctorToTypes.Small.{0} (Λ[2, 0] : SSet.{1}) := fun d ↦
  small_of_injective (f := fun v : (Λ[2, 0] : SSet.{1}).obj d ↦ SSet.stdSimplex.objEquiv v.val)
    fun _ _ h ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective h)

private instance : FunctorToTypes.Small.{0} (simplexCategoryNerve.{1}).op :=
  ProductPreservingLocalization.small_simplexCategoryNerve_op.{0}

private theorem spaces_colimOfShape (K : SSet.{1}) [FunctorToTypes.Small.{0} K]
    (f : K ⟶ spaces.{0}) : ∃ c, IsInfinityColimit f c := by
  obtain ⟨c, hbase, hc⟩ :=
    (InfinityToposIsSemitopos.isSemitopos_spaces.{0}).isPresentable.2 f
  refine ⟨(simplicialUndercategoryVertexEquiv f).symm ⟨c, hbase⟩, ?_⟩
  rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]

private theorem spaces_hasInitial : HasInitialObject spaces.{0} := by
  obtain ⟨c, _, hc⟩ :=
    (InfinityToposIsSemitopos.isSemitopos_spaces.{0}).isPresentable.2 (initial.to spaces.{0})
  exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial
    (initialIsInitial (C := SSet.{1})) c).1 hc⟩

private theorem spaces_admitsPushouts : AdmitsPushouts spaces.{0} :=
  fun f ↦ (InfinityToposIsSemitopos.isSemitopos_spaces.{0}).isPresentable.2 f

private theorem spaces_hasSmallUniv : HasSmallUniversalColimits.{1, 0} spaces.{0} :=
  InfinityToposIsSemitopos.hasSmallUniversalColimits_of_isInfinityTopos isInfinityTopos_spaces.{0}

private theorem spaces_hasDisjointCoproducts :
    DisjointCoproductPullback.HasDisjointCoproducts spaces.{0} := by
  intro σ hInit hPush
  have hUL : DisjointCoproductPullback.upperLeftCorner σ =
      σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
    dsimp only [DisjointCoproductPullback.upperLeftCorner]
    rw [SSet.yonedaEquiv_comp]
    congr 1
    apply Prod.ext <;> apply stdSimplex.obj₀Equiv.injective <;> rfl
  exact (TruncatedSubcategoryLocalMorphisms.isInfinityTopos_hasDisjointCoproducts
    isInfinityTopos_spaces.{0} σ hPush (hUL ▸ hInit)).1

private def emptyVertex : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan Empty)

private def pointVertex : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan Unit)

private def boolVertex : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan Bool)

private theorem isInitial_emptyVertex : IsInitial spaces.{0} emptyVertex := by
  rw [isInitial_spaces_iff_isEmpty, emptyVertex, spaces.vertexEquiv_ofKan]
  exact ⟨Empty.elim⟩

private theorem not_isInitial_pointVertex : ¬ IsInitial spaces.{0} pointVertex := by
  rw [isInitial_spaces_iff_isEmpty, pointVertex, spaces.vertexEquiv_ofKan]
  intro h
  exact h.false ()

private def emptyToPoint : SSet.Edge emptyVertex pointVertex :=
  spacesEdge ((SimplicialObject.const (Type 0)).map (↾(Empty.elim : Empty → Unit)))

/-- **Moving witness for HTT Remark 6.2.3.9 (including bijectivity of `θ`) in `spaces.{0}`.**
For a separately supplied coproduct cone `d` of `Δ⁰ ⊔ Δ⁰`, choosing the proper subobject
`[∅ → Δ⁰] ≠ ⊤` on `false` and `⊤` on `true` produces a subobject `S₀` of the cone point of `d`
whose pullbacks along `d`'s summand inclusions are `[∅ → Δ⁰]` (`≠ ⊤`) and `⊤`. -/
example : ∃ d : simplicialJoin TwoSpaceShape (Δ[0] : SSet.{1}) ⟶ spaces.{0},
    IsCoproductDiagram d ∧
      ∃ S₀ : InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d)),
        InfinitySubobject.pullbackSummands
            (spaces_hasSmallUniv TwoSpaceShape).1 d S₀ ⟨false⟩ ≠ ⊤ ∧
        InfinitySubobject.pullbackSummands
            (spaces_hasSmallUniv TwoSpaceShape).1 d S₀ ⟨true⟩ = ⊤ := by
  obtain ⟨d, _, hd, hX⟩ := exists_isCoproductDiagram (spaces_colimOfShape TwoSpaceShape)
    (fun _ : ULift.{1} Bool ↦ pointVertex)
  let eF : SSet.Edge emptyVertex
      ((simplicialJoinInl TwoSpaceShape Δ[0] ≫ d).app (op ⦋0⦌)
        (SSet.yonedaEquiv (discreteNerveVertex (ULift.{1} Bool) ⟨false⟩))) :=
    emptyToPoint.ofEq rfl (hX ⟨false⟩).symm
  let mF : InfinityMonoOver ((simplicialJoinInl TwoSpaceShape Δ[0] ≫ d).app (op ⦋0⦌)
      (SSet.yonedaEquiv (discreteNerveVertex (ULift.{1} Bool) ⟨false⟩))) :=
    ⟨emptyVertex, eF, isMonomorphism_of_isInitialSource (spaces_hasSmallUniv (⊥_ SSet.{1}))
      eF isInitial_emptyVertex⟩
  let S : (b : ULift.{1} Bool) → InfinitySubobject
      ((simplicialJoinInl TwoSpaceShape Δ[0] ≫ d).app (op ⦋0⦌)
        (SSet.yonedaEquiv (discreteNerveVertex (ULift.{1} Bool) b))) := fun b ↦
    match b with
    | ⟨false⟩ => InfinitySubobject.mk mF
    | ⟨true⟩ => ⊤
  let eIso := InfinitySubobject.pullbackSummandsOrderIso (spaces_colimOfShape TwoSpaceShape)
    spaces_hasInitial spaces_admitsPushouts (spaces_hasSmallUniv (⊥_ SSet.{1}))
    (spaces_hasSmallUniv TwoSpaceShape) spaces_hasDisjointCoproducts hd
  refine ⟨d, hd, eIso.symm S, ?_, ?_⟩
  · have hEq := congrFun (eIso.apply_symm_apply S) ⟨false⟩
    rw [InfinitySubobject.pullbackSummandsOrderIso_apply] at hEq
    rw [hEq]
    change InfinitySubobject.mk mF ≠ ⊤
    intro htop
    have hle : (⊤ : InfinitySubobject _) ≤ InfinitySubobject.mk mF := htop.symm.le
    rw [InfinitySubobject.top_eq, InfinitySubobject.mk_le_mk] at hle
    have : IsIso (SSet.HomotopyCategory.homMk mF.hom) :=
      InfinityMonoOver.isIso_of_id_le (spaces_hasSmallUniv TwoSpaceShape).1 mF hle
    obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom (inv (SSet.HomotopyCategory.homMk mF.hom))
    have hInit := isInitial_src_of_edge (spaces_hasSmallUniv (⊥_ SSet.{1})) e isInitial_emptyVertex
    exact not_isInitial_pointVertex (hX ⟨false⟩ ▸ hInit)
  · have hEq := congrFun (eIso.apply_symm_apply S) ⟨true⟩
    rw [InfinitySubobject.pullbackSummandsOrderIso_apply] at hEq
    exact hEq

/-- **Nontrivial witness for HTT Corollary 6.2.3.11 in `spaces.{0}`.**
The coproduct of the effective epimorphisms `Bool → Unit` (a non-equivalence surjection) and
`Unit → Unit` exists and is an effective epimorphism. -/
example : ∃ dX dY : simplicialJoin TwoSpaceShape (Δ[0] : SSet.{1}) ⟶ spaces.{0},
    IsCoproductDiagram dX ∧ IsCoproductDiagram dY ∧
      ∃ φ : SSet.Edge (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ dX))
          (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ dY)),
        IsEffectiveEpimorphism φ := by
  let X : ULift.{1} Bool → spaces.{0} _⦋0⦌ := fun b ↦
    match b with
    | ⟨false⟩ => boolVertex
    | ⟨true⟩ => pointVertex
  let Y : ULift.{1} Bool → spaces.{0} _⦋0⦌ := fun _ ↦ pointVertex
  obtain ⟨dX, _, hdX, hX⟩ := exists_isCoproductDiagram (spaces_colimOfShape TwoSpaceShape) X
  obtain ⟨dY, _, hdY, hY⟩ := exists_isCoproductDiagram (spaces_colimOfShape TwoSpaceShape) Y
  let boolToPointHom : (discreteKan Bool).obj ⟶ (discreteKan Unit).obj :=
    (SimplicialObject.const (Type 0)).map (↾(fun _ : Bool ↦ ()))
  have hBoolEpi : IsEffectiveEpimorphism (spacesEdge boolToPointHom) := by
    rw [isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀]
    intro y
    obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective y
    exact ⟨SSet.π₀.mk true, rfl⟩
  let f : ∀ a : ULift.{1} Bool, SSet.Edge
      ((simplicialJoinInl TwoSpaceShape Δ[0] ≫ dX).app (op ⦋0⦌)
        (SSet.yonedaEquiv (discreteNerveVertex (ULift.{1} Bool) a)))
      ((simplicialJoinInl TwoSpaceShape Δ[0] ≫ dY).app (op ⦋0⦌)
        (SSet.yonedaEquiv (discreteNerveVertex (ULift.{1} Bool) a))) := fun a ↦
    match a with
    | ⟨false⟩ => (spacesEdge boolToPointHom).ofEq (hX ⟨false⟩).symm (hY ⟨false⟩).symm
    | ⟨true⟩ => (SSet.Edge.id pointVertex).ofEq (hX ⟨true⟩).symm (hY ⟨true⟩).symm
  have hf : ∀ a : ULift.{1} Bool, IsEffectiveEpimorphism (f a) := fun a ↦
    match a with
    | ⟨false⟩ =>
      (isEffectiveEpimorphism_iff_of_areHomotopic (AreHomotopic.refl _)).1 hBoolEpi
    | ⟨true⟩ =>
      (isEffectiveEpimorphism_iff_of_areHomotopic (AreHomotopic.refl _)).1
        (isEffectiveEpimorphism_id pointVertex)
  obtain ⟨φ, _, hφ⟩ := exists_coproductMap_isEffectiveEpimorphism
    (spaces_hasSmallUniv (simplexCategoryNerve.{1}).op)
    (spaces_colimOfShape (simplexCategoryNerve.{1}).op)
    (spaces_hasSmallUniv TwoSpaceShape) (spaces_colimOfShape TwoSpaceShape) hdX hdY f hf
  exact ⟨dX, dY, hdX, hdY, φ, hφ⟩

/-! ### Negative control in a nontrivial Boolean locale semitopos: disjointness cannot be dropped -/

private theorem boolLocale_edge_eq {x y : Examples.SemitoposSlices.X _⦋0⦌}
    (e₁ e₂ : SSet.Edge x y) : e₁ = e₂ := by
  have h : e₁.edge = e₂.edge := by
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    fin_cases i
    · exact congrArg (fun F : ComposableArrows Examples.SemitoposSlices.BoolLocale 0 ↦ F.obj 0)
        (e₁.src_eq.trans e₂.src_eq.symm)
    · exact congrArg (fun F : ComposableArrows Examples.SemitoposSlices.BoolLocale 0 ↦ F.obj 0)
        (e₁.tgt_eq.trans e₂.tgt_eq.symm)
  cases e₁; cases e₂; cases h; rfl

/-- **Negative control for HTT Remark 6.2.3.9(3).** In the four-element Boolean locale semitopos
`Examples.SemitoposSlices.X`, all `0`-small colimits exist and are universal, so `θ` is an order
embedding for the coproduct `⊤ ⊔ ⊤`, yet `θ` is not surjective because coproducts in `X` are not
disjoint. -/
example : ∃ d : simplicialJoin TwoSpaceShape (Δ[0] : SSet.{1}) ⟶ Examples.SemitoposSlices.X,
    IsCoproductDiagram d ∧
      Function.Injective
          (InfinitySubobject.pullbackSummands
            (Examples.SemitoposSlices.hasSmallUniversalColimits_X TwoSpaceShape).1 d) ∧
      ¬ Function.Surjective
          (InfinitySubobject.pullbackSummands
            (Examples.SemitoposSlices.hasSmallUniversalColimits_X TwoSpaceShape).1 d) := by
  let hSemi := Examples.SemitoposSlices.isSemitopos_boolLocale
  have hColimTwo : ∀ f : TwoSpaceShape ⟶ Examples.SemitoposSlices.X, ∃ c, IsInfinityColimit f c :=
    fun f ↦ by
      obtain ⟨c, hbase, hc⟩ := hSemi.isPresentable.2 f
      refine ⟨(simplicialUndercategoryVertexEquiv f).symm ⟨c, hbase⟩, ?_⟩
      rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have hUnivTwo := Examples.SemitoposSlices.hasSmallUniversalColimits_X TwoSpaceShape
  have hUnivEmpty := Examples.SemitoposSlices.hasSmallUniversalColimits_X (⊥_ SSet.{1})
  obtain ⟨d, _, hd, hX⟩ := exists_isCoproductDiagram hColimTwo
    (fun _ : ULift.{1} Bool ↦ Examples.SemitoposSlices.vUniv)
  refine ⟨d, hd,
    InfinitySubobject.injective_pullbackSummands hUnivTwo hColimTwo hd,
    fun hSurj ↦ ?_⟩
  have hInitEmpty : IsInitial Examples.SemitoposSlices.X Examples.SemitoposSlices.vEmpty :=
    (isInitial_nerve_iff_nonempty_isInitial (ULift.up (∅ : Set (Fin 2)))).2
      ⟨Limits.IsInitial.ofUniqueHom (fun _ ↦ homOfLE (fun _ h ↦ h.elim))
        fun _ _ ↦ Subsingleton.elim _ _⟩
  have hNotInitUniv : ¬ IsInitial Examples.SemitoposSlices.X Examples.SemitoposSlices.vUniv :=
    fun h ↦ by
      obtain ⟨t⟩ := (isInitial_nerve_iff_nonempty_isInitial (ULift.up (Set.univ : Set (Fin 2)))).1 h
      have hsub : ULift.up (Set.univ : Set (Fin 2)) ≤ ULift.up (∅ : Set (Fin 2)) :=
        leOfHom (t.to (ULift.up (∅ : Set (Fin 2))))
      exact (show (Set.univ : Set (Fin 2)) ⊆ ∅ from hsub) (Set.mem_univ (0 : Fin 2))
  let emptyToUniv : SSet.Edge Examples.SemitoposSlices.vEmpty Examples.SemitoposSlices.vUniv :=
    SSet.Edge.mk
      (ComposableArrows.mk₁ (homOfLE (fun _ h ↦ h.elim :
        ULift.up (∅ : Set (Fin 2)) ≤ ULift.up (Set.univ : Set (Fin 2)))))
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  let eF : SSet.Edge Examples.SemitoposSlices.vEmpty
      ((simplicialJoinInl TwoSpaceShape Δ[0] ≫ d).app (op ⦋0⦌)
        (SSet.yonedaEquiv (discreteNerveVertex (ULift.{1} Bool) ⟨false⟩))) :=
    emptyToUniv.ofEq rfl (hX ⟨false⟩).symm
  let mF : InfinityMonoOver ((simplicialJoinInl TwoSpaceShape Δ[0] ≫ d).app (op ⦋0⦌)
      (SSet.yonedaEquiv (discreteNerveVertex (ULift.{1} Bool) ⟨false⟩))) :=
    ⟨Examples.SemitoposSlices.vEmpty, eF,
      isMonomorphism_of_isInitialSource hUnivEmpty eF hInitEmpty⟩
  let S : (b : ULift.{1} Bool) → InfinitySubobject
      ((simplicialJoinInl TwoSpaceShape Δ[0] ≫ d).app (op ⦋0⦌)
        (SSet.yonedaEquiv (discreteNerveVertex (ULift.{1} Bool) b))) := fun b ↦
    match b with
    | ⟨false⟩ => InfinitySubobject.mk mF
    | ⟨true⟩ => ⊤
  obtain ⟨S₀, hS₀⟩ := hSurj S
  have hF := congrFun hS₀ ⟨false⟩
  have hT := congrFun hS₀ ⟨true⟩
  rw [InfinitySubobject.pullbackSummands_apply] at hF hT
  let idFT : SSet.Edge
      ((simplicialJoinInl TwoSpaceShape Δ[0] ≫ d).app (op ⦋0⦌)
        (SSet.yonedaEquiv (discreteNerveVertex (ULift.{1} Bool) ⟨false⟩)))
      ((simplicialJoinInl TwoSpaceShape Δ[0] ≫ d).app (op ⦋0⦌)
        (SSet.yonedaEquiv (discreteNerveVertex (ULift.{1} Bool) ⟨true⟩))) :=
    (SSet.Edge.id Examples.SemitoposSlices.vUniv).ofEq (hX ⟨false⟩).symm (hX ⟨true⟩).symm
  have hcomp : SSet.HomotopyCategory.homMk idFT ≫
      SSet.HomotopyCategory.homMk
        (joinConeLeg d (SSet.yonedaEquiv (discreteNerveVertex (ULift.{1} Bool) ⟨true⟩))) =
      SSet.HomotopyCategory.homMk
        (joinConeLeg d (SSet.yonedaEquiv (discreteNerveVertex (ULift.{1} Bool) ⟨false⟩))) := by
    rw [SSet.HomotopyCategory.homMk_comp_homMk (SSet.Edge.compStruct idFT _)]
    congr 1
    exact boolLocale_edge_eq _ _
  have hTop : InfinitySubobject.mk mF = ⊤ := by
    calc InfinitySubobject.mk mF
        = InfinitySubobject.pullback hUnivTwo.1
            (joinConeLeg d (SSet.yonedaEquiv (discreteNerveVertex (ULift.{1} Bool) ⟨false⟩))) S₀ :=
          hF.symm
      _ = InfinitySubobject.pullback hUnivTwo.1 idFT
            (InfinitySubobject.pullback hUnivTwo.1
              (joinConeLeg d (SSet.yonedaEquiv (discreteNerveVertex (ULift.{1} Bool) ⟨true⟩)))
              S₀) :=
          DFunLike.congr_fun (InfinitySubobject.pullback_comp hUnivTwo.1 hcomp) S₀
      _ = InfinitySubobject.pullback hUnivTwo.1 idFT ⊤ := congrArg _ hT
      _ = ⊤ := InfinitySubobject.pullback_top hUnivTwo.1 idFT
  have hle : (⊤ : InfinitySubobject _) ≤ InfinitySubobject.mk mF := hTop.symm.le
  rw [InfinitySubobject.top_eq, InfinitySubobject.mk_le_mk] at hle
  have : IsIso (SSet.HomotopyCategory.homMk mF.hom) :=
    InfinityMonoOver.isIso_of_id_le hUnivTwo.1 mF hle
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom (inv (SSet.HomotopyCategory.homMk mF.hom))
  have hInit := isInitial_src_of_edge hUnivEmpty e hInitEmpty
  exact hNotInitUniv (hX ⟨false⟩ ▸ hInit)

end

end HigherToposTheory.Examples
