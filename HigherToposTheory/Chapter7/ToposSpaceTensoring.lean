module

public import HigherToposTheory.Chapter5.Presheaves
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.SiftedColimitProducts
public import HigherToposTheory.Chapter6.ArrowSquares
public import HigherToposTheory.Chapter6.CartesianTransformations
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.ProductDiagramLegs
public import HigherToposTheory.Chapter6.SmallUniversalColimits

import HigherToposTheory.Chapter2.OvercategoryChange
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceCounitSquares
import all HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.ProductFiniteLimits
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Space tensoring on an ∞-topos and induced presheaf tensoring (HTT Notation 7.3.3.6)

Formalization of **HTT Notation 7.3.3.6** (Lurie, *Higher Topos Theory*, April 9, 2017,
[PDF p. 784](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=784), printed p. 766).

Let `X` be an ∞-topos and let `p : X ⟶ S` be a geometric morphism to the ∞-category `S = spaces`
of small spaces, with inverse image `p^* : S ⟶ X` (essentially unique by Proposition 6.3.4.1;
our results apply to every geometric morphism `p : GeometricMorphism.{u, u + 1} X spaces.{u}`).
Let `π_X : X ⊗ S ⟶ X` and `π_S : X ⊗ S ⟶ S` denote the projection functors.

1. **Tensoring functor `⊗ : X ⊗ S ⟶ X`**:
   Defined as the cone point of a binary product cone `c` (`IsTensoringCone p.inverseImage c`) for
   the pair `(π_X, p^* ∘ π_S)` in the functor ∞-category `Fun(X ⊗ S, X)`. We prove existence
   (`exists_isTensoringCone`, `exists_isTensoringCone_geometricMorphism`), uniqueness up to
   equivalence (`IsTensoringCone.areHomotopic_tensoringFunctor`), and that the natural
   transformations `X ← X ⊗ S → p^* S` (`leftProjectionArrow`, `rightProjectionArrow`) exhibit
   `X ⊗ S` as a binary product of `X` and `p^* S` for every `X ∈ X` and `S ∈ S`
   (`IsTensoringCone.isLimit_eval`, `IsTensoringCone.isHoProduct_eval`).
2. **Separate colimit preservation**:
   For every fixed `S ∈ S` and fixed `X ∈ X`, the single-variable functors `(- ⊗ S) : X ⟶ X`
   and `(X ⊗ -) : S ⟶ X` preserve all small colimits
   (`preservesSmallColimits_tensorRight_geometricMorphism`,
   `preservesSmallColimits_tensorLeft_geometricMorphism`). The proof shows that the projections
   `(- ⊗ S) ⟶ id_X` and `(X ⊗ -) ⟶ p^*` restrict to Cartesian transformations on every diagram
   and invokes HTT Lemma 6.1.3.3 (`universalColimitsOfShape_tfae`) together with small-colimit
   preservation of the left adjoint `p^*` (HTT Proposition 5.2.3.5).
3. **Induced presheaf tensoring `⊗_C`**:
   For every small simplicial set (in particular, small ∞-category) `C`, we define the composite
   `P(C; X) ⊗ P(C) ≅ P(C; X ⊗ S) ⟶ P(C; X)` (`presheavesTensoring`) and prove that for every
   `F ∈ P(C; X)` and `G ∈ P(C)`, `F ⊗_C G` is exhibited as a binary product of `F` and `p^* ∘ G`
   in `P(C; X)` (`isLimit_presheavesTensoringProductCone_geometricMorphism`), that `⊗_C` itself
   is a tensoring cone for `p^* ∘ -` (`IsTensoringCone.isTensoringCone_presheafTensoringCone`),
   and that `⊗_C` preserves small colimits separately in each variable
   (`preservesSmallColimits_presheavesTensoringRight_geometricMorphism`,
   `preservesSmallColimits_presheavesTensoringLeft_geometricMorphism`).

The private Book declarations `isLimitDiagram_iff_of_iso` (`Chapter4/PushoutPasting`),
`limitDiagram_of_pointwise` (`Chapter5/PrintedYonedaLimits`), `swapDiagrams` and its lemmas
(`Chapter5/SiftedColimitProducts`), and `exists_isInfinityColimit_of_admitsSmallColimits`
(`Chapter6/SliceGeometricMorphism`) are reused through `import all`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open HigherToposTheory.SliceClassification
  (IsHoProduct exists_square_of_comp_eq isPullbackSquare_of_isHoProduct
    isPullbackSquare_of_comp_isHoProduct)
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

namespace ToposSpaceTensoring

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Pointwise limit detection, transposition, and uniqueness of limit cones -/

private theorem yonedaEquiv_δ_one_comp {X : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) =
      e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
  rw [SSet.yonedaEquiv_comp]
  congr 1
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i
  rfl

private theorem yonedaEquiv_δ_zero_comp {X : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e) =
      e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  rw [SSet.yonedaEquiv_comp]
  congr 1
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i
  rfl

private theorem δ_one_comp_simplicialJoinStdIso_inv :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}) := by
  rw [Iso.comp_inv_eq]
  refine Eq.trans ?_ (simplicialJoinStdIso_inl 0 0).symm
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) =
    stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)
  congr 1
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  fin_cases i
  rfl

private theorem δ_zero_comp_simplicialJoinStdIso_inv :
    stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}) := by
  rw [Iso.comp_inv_eq]
  refine Eq.trans ?_ (simplicialJoinStdIso_inr 0 0).symm
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) =
    stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)
  congr 1
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  fin_cases i
  rfl

/-- Dual of HTT Corollary 5.1.2.3 (`isColimitDiagram_functorSimplicialSet_iff`): when all vertex
evaluations of a diagram in `Fun(S, D)` admit limits, a left cone is a limit diagram if and only
if every vertex evaluation is a limit diagram in `D`. -/
theorem isLimitDiagram_functorSimplicialSet_iff {K S D : SSet.{v}} [D.Quasicategory]
    (c : simplicialLeftCone K ⟶ functorSimplicialSet S D)
    (h : ∀ s : S _⦋0⦌, ∃ c' : simplicialLeftCone K ⟶ D,
      simplicialLeftConeDiagram.app K ≫ c' =
        (simplicialLeftConeDiagram.app K ≫ c) ≫ evalAtVertex s D ∧ IsLimitDiagram c') :
    IsLimitDiagram c ↔ ∀ s : S _⦋0⦌, IsLimitDiagram (c ≫ evalAtVertex s D) := by
  let e := functorSimplicialSetOpIso S D
  let : D.op.Quasicategory := quasicategory_op
  let : (functorSimplicialSet S D).Quasicategory := functorSimplicialSet_quasicategory S D
  let : (functorSimplicialSet S D).op.Quasicategory := quasicategory_op
  let : (functorSimplicialSet S.op D.op).Quasicategory :=
    functorSimplicialSet_quasicategory S.op D.op
  have hOp (s : S.op _⦋0⦌) : ∃ c' : simplicialRightCone K.op ⟶ D.op,
      simplicialRightConeDiagram.app K.op ≫ c' =
        (simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram c ≫ e.hom) ≫
          evalAtVertex s D.op ∧ IsColimitDiagram c' := by
    obtain ⟨c', hc', hLim⟩ := h (opObjEquiv s)
    refine ⟨oppositeLimitConeDiagram c', ?_, (isLimitDiagram_iff_isColimitDiagram_opposite c').1 hLim⟩
    have hs : e.hom ≫ evalAtVertex s D.op = opFunctor.map (evalAtVertex (opObjEquiv s) D) := by
      simpa only [e, Equiv.symm_apply_apply] using
        functorSimplicialSetOpIso_hom_evalAtVertex (opObjEquiv s) D
    rw [oppositeLimitConeDiagram, ← Category.assoc, simplicialLeftConeOpIso_inv_diagram,
      ← opFunctor.map_comp, hc', opFunctor.map_comp, opFunctor.map_comp]
    rw [Category.assoc (simplicialRightConeDiagram.app K.op),
      Category.assoc (oppositeLimitConeDiagram c), hs,
      ← Category.assoc (simplicialRightConeDiagram.app K.op),
      oppositeLimitConeDiagram, ← Category.assoc, simplicialLeftConeOpIso_inv_diagram,
      Category.assoc]
  calc
    IsLimitDiagram c ↔ IsColimitDiagram (oppositeLimitConeDiagram c) :=
      isLimitDiagram_iff_isColimitDiagram_opposite c
    _ ↔ IsColimitDiagram (oppositeLimitConeDiagram c ≫ e.hom) :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) _).symm
    _ ↔ ∀ s : S.op _⦋0⦌,
        IsColimitDiagram ((oppositeLimitConeDiagram c ≫ e.hom) ≫ evalAtVertex s D.op) :=
      isColimitDiagram_functorSimplicialSet_iff (oppositeLimitConeDiagram c ≫ e.hom) hOp
    _ ↔ ∀ s : S _⦋0⦌, IsLimitDiagram (c ≫ evalAtVertex s D) := by
      constructor
      · intro hAll s
        have hs' := hAll (opObjEquiv.symm s)
        have hs : e.hom ≫ evalAtVertex (opObjEquiv.symm s) D.op =
            opFunctor.map (evalAtVertex s D) :=
          functorSimplicialSetOpIso_hom_evalAtVertex s D
        rw [Category.assoc, hs, oppositeLimitConeDiagram, Category.assoc,
          ← opFunctor.map_comp] at hs'
        exact (isLimitDiagram_iff_isColimitDiagram_opposite (c ≫ evalAtVertex s D)).2 hs'
      · intro hAll s
        have hs : e.hom ≫ evalAtVertex s D.op =
            opFunctor.map (evalAtVertex (opObjEquiv s) D) := by
          simpa only [e, Equiv.symm_apply_apply] using
            functorSimplicialSetOpIso_hom_evalAtVertex (opObjEquiv s) D
        rw [Category.assoc, hs, oppositeLimitConeDiagram, Category.assoc, ← opFunctor.map_comp]
        exact (isLimitDiagram_iff_isColimitDiagram_opposite _).1 (hAll (opObjEquiv s))

/-- Convenience form of `isLimitDiagram_functorSimplicialSet_iff`: if every vertex evaluation of a
cone in `Fun(S, D)` is a limit diagram in `D`, then the cone itself is a limit diagram. -/
theorem isLimitDiagram_functorSimplicialSet_of_pointwise {K S D : SSet.{v}} [D.Quasicategory]
    (c : simplicialLeftCone K ⟶ functorSimplicialSet S D)
    (h : ∀ s : S _⦋0⦌, IsLimitDiagram (c ≫ evalAtVertex s D)) :
    IsLimitDiagram c :=
  limitDiagram_of_pointwise c h

/-- Two limit cones over the same diagram in a quasicategory have isomorphic cone points in the
homotopy category. -/
theorem limitConeApex_nonempty_iso {K C : SSet.{v}} [C.Quasicategory]
    {c₁ c₂ : simplicialLeftCone K ⟶ C}
    (hbase : simplicialLeftConeDiagram.app K ≫ c₁ = simplicialLeftConeDiagram.app K ≫ c₂)
    (h₁ : IsLimitDiagram c₁) (h₂ : IsLimitDiagram c₂) :
    Nonempty (HomotopyCategory.mk (limitConeApex c₁) ≅ HomotopyCategory.mk (limitConeApex c₂)) := by
  let p := simplicialLeftConeDiagram.app K ≫ c₁
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let v₁ : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨c₁, rfl⟩
  let v₂ : (simplicialOvercategory p) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv p).symm ⟨c₂, hbase.symm⟩
  have hv₁ : SimplicialMap.IsHFinal v₁ := by
    rw [← isInfinityLimit_iff_isHFinal, isInfinityLimit_iff_isLimitDiagram]
    simpa only [v₁, Equiv.apply_symm_apply] using h₁
  have hv₂ : SimplicialMap.IsHFinal v₂ := by
    rw [← isInfinityLimit_iff_isHFinal, isInfinityLimit_iff_isLimitDiagram]
    simpa only [v₂, Equiv.apply_symm_apply] using h₂
  obtain ⟨t₁⟩ := hv₁.isTerminal_homotopyCategory
  obtain ⟨t₂⟩ := hv₂.isTerminal_homotopyCategory
  let F := mapHomotopyCategory (simplicialOvercategoryProjection p)
  have hproj (c : simplicialLeftCone K ⟶ C) (hc : simplicialLeftConeDiagram.app K ≫ c = p) :
      F.obj (HomotopyCategory.mk ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩)) =
        HomotopyCategory.mk (limitConeApex c) := by
    change HomotopyCategory.mk ((simplicialOvercategoryProjection p).app (op ⦋0⦌)
      ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩)) = _
    congr 1
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_homEquiv,
      ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  exact ⟨(eqToIso (hproj c₁ rfl)).symm ≪≫ F.mapIso (t₁.uniqueUpToIso t₂) ≪≫
    eqToIso (hproj c₂ hbase.symm)⟩

/-- Helper: transposing a map `A ⟶ (ihom B).obj X` to `B ⟶ (ihom A).obj X`. -/
@[expose] def transposeMap {A B X : SSet.{v}} (g : A ⟶ (ihom B).obj X) :
    B ⟶ (ihom A).obj X :=
  curry ((β_ A B).hom ≫ uncurry g)

theorem transposeMap_evalAtVertex {A B X : SSet.{v}} (g : A ⟶ (ihom B).obj X) (a : A _⦋0⦌) :
    transposeMap g ≫ evalAtVertex a X = functorSimplicialSetVertexEquiv B X (g.app (op ⦋0⦌) a) :=
  swapDiagrams_evaluation g a

theorem precomp_transposeMap {A A' B X : SSet.{v}} (i : A' ⟶ A) (g : A ⟶ (ihom B).obj X) :
    transposeMap (i ≫ g) = transposeMap g ≫ (pre i).app X := by
  have h := precomp_swapDiagrams i (swapDiagrams g)
  rw [swapDiagrams_swapDiagrams] at h
  exact (congrArg swapDiagrams h).trans (swapDiagrams_swapDiagrams _)

theorem transposeMap_transposeMap {A B X : SSet.{v}} (g : A ⟶ (ihom B).obj X) :
    transposeMap (transposeMap g) = g :=
  swapDiagrams_swapDiagrams g

theorem transposeMap_vertex {A B X : SSet.{v}} (g : A ⟶ (ihom B).obj X) (b : B _⦋0⦌) :
    functorSimplicialSetVertexEquiv A X ((transposeMap g).app (op ⦋0⦌) b) =
      g ≫ evalAtVertex b X :=
  swapDiagrams_point g b

theorem uncurry_const_functorVertex {A X : SSet.{v}} (g : A ⟶ X) :
    uncurry (SSet.const ((functorSimplicialSetVertexEquiv A X).symm g) :
      (Δ[0] : SSet.{v}) ⟶ (ihom A).obj X) = fst A Δ[0] ≫ g := by
  have h2 := transposeMap_evalAtVertex (A := (Δ[0] : SSet.{v})) (B := A) (X := X)
    (SSet.const ((functorSimplicialSetVertexEquiv A X).symm g)) (stdSimplex.obj₀Equiv.symm 0)
  change transposeMap (SSet.const ((functorSimplicialSetVertexEquiv A X).symm g)) ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X =
      functorSimplicialSetVertexEquiv A X ((functorSimplicialSetVertexEquiv A X).symm g) at h2
  rw [Equiv.apply_symm_apply] at h2
  have h3 : (transposeMap (SSet.const ((functorSimplicialSetVertexEquiv A X).symm g) :
      (Δ[0] : SSet.{v}) ⟶ (ihom A).obj X)) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X =
      lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
        uncurry (SSet.const ((functorSimplicialSetVertexEquiv A X).symm g)) := by
    rw [transposeMap, comp_evalAtVertex, uncurry_curry, ← Category.assoc]
    congr 1
  rw [h3] at h2
  have h4 : fst A (Δ[0] : SSet.{v}) ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  calc
    uncurry (SSet.const ((functorSimplicialSetVertexEquiv A X).symm g))
        = (fst A Δ[0] ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)) ≫
            uncurry (SSet.const ((functorSimplicialSetVertexEquiv A X).symm g)) := by
          rw [h4, Category.id_comp]
    _ = fst A Δ[0] ≫ g := by rw [Category.assoc, h2]

/-- Evaluating a constant map `SSet.const v : K ⟶ (ihom A).obj X` at a vertex `a : A _⦋0⦌`. -/
theorem const_functorVertex_comp_evalAtVertex {K A X : SSet.{v}} (g : A ⟶ X) (a : A _⦋0⦌) :
    (SSet.const ((functorSimplicialSetVertexEquiv A X).symm g) : K ⟶ (ihom A).obj X) ≫
      evalAtVertex a X = SSet.const (g.app (op ⦋0⦌) a) := by
  rw [SSet.const_comp]
  congr 1
  have h := congrArg SSet.yonedaEquiv (comp_evalAtVertex a
    (SSet.const ((functorSimplicialSetVertexEquiv A X).symm g) :
      (Δ[0] : SSet.{v}) ⟶ (ihom A).obj X))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  rw [h, uncurry_const_functorVertex, ← Category.assoc, lift_fst, SSet.const_comp,
    SSet.yonedaEquiv_const]

theorem evalAtVertex_functorVertex {A X : SSet.{v}} (g : A ⟶ X) (a : A _⦋0⦌) :
    (evalAtVertex a X).app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv A X).symm g) =
      g.app (op ⦋0⦌) a := by
  have h := congrArg SSet.yonedaEquiv
    (const_functorVertex_comp_evalAtVertex (K := (Δ[0] : SSet.{v})) g a)
  rw [SSet.yonedaEquiv_comp] at h
  simpa only [SSet.yonedaEquiv_const] using h

theorem pre_comp_evalAtVertex {A B X : SSet.{v}} (h : A ⟶ B) (a : A _⦋0⦌) :
    (pre h).app X ≫ evalAtVertex a X = evalAtVertex (h.app (op ⦋0⦌) a) X := by
  rw [comp_evalAtVertex, ← Category.id_comp ((pre h).app X), uncurry_pre_app, ← Category.assoc]
  rw [show lift (SSet.const a) (𝟙 ((ihom B).obj X)) ≫ (h ▷ (ihom B).obj X) =
      lift (SSet.const (h.app (op ⦋0⦌) a)) (𝟙 ((ihom B).obj X)) from by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]]
  rw [← comp_evalAtVertex, Category.id_comp]

/-- Isomorphism `Δ⁰ ⨿ Δ⁰ ≅ N(Discrete (ULift Bool))`. -/
private def binaryProductShapeIsoNerveBool :
    binaryProductShape.{v} ≅ nerve (Discrete (ULift.{v} Bool)) :=
  { hom := coprod.desc
      (Sigma.ι (fun _ : ULift.{v} Bool ↦ (Δ[0] : SSet.{v})) (ULift.up false))
      (Sigma.ι (fun _ : ULift.{v} Bool ↦ (Δ[0] : SSet.{v})) (ULift.up true))
    inv := Sigma.desc fun b : ULift.{v} Bool ↦
      if b.down then (coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v})
      else (coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v})
    hom_inv_id := by
      apply coprod.hom_ext
      · rw [← Category.assoc, coprod.inl_desc, colimit.ι_desc, Category.comp_id]; rfl
      · rw [← Category.assoc, coprod.inr_desc, colimit.ι_desc, Category.comp_id]; rfl
    inv_hom_id := by
      apply Sigma.hom_ext
      rintro ⟨b⟩
      cases b
      · rw [← Category.assoc, colimit.ι_desc, Category.comp_id]
        exact coprod.inl_desc _ _
      · rw [← Category.assoc, colimit.ι_desc, Category.comp_id]
        exact coprod.inr_desc _ _ } ≪≫ (discreteNerveIsoCoproduct (ULift.{v} Bool)).symm

private theorem binaryProductShapeIsoNerveBool_inv_const_false :
    (SSet.const (discreteVertex (ULift.up false)) :
        (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool))) ≫
      binaryProductShapeIsoNerveBool.{v}.inv =
      (coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) := by
  dsimp only [binaryProductShapeIsoNerveBool, Iso.trans_inv, Iso.symm_inv]
  rw [← Category.assoc, show (SSet.const (discreteVertex (ULift.up false)) :
      (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool))) ≫
      (discreteNerveIsoCoproduct (ULift.{v} Bool)).hom =
      Sigma.ι (fun _ : ULift.{v} Bool ↦ (Δ[0] : SSet.{v})) (ULift.up false) from
    ((Iso.eq_comp_inv _).1
      (discreteNerveIsoCoproduct_inv_comp_ι (ULift.{v} Bool) (ULift.up false)).symm)]
  exact colimit.ι_desc _ _

private theorem binaryProductShapeIsoNerveBool_inv_const_true :
    (SSet.const (discreteVertex (ULift.up true)) :
        (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool))) ≫
      binaryProductShapeIsoNerveBool.{v}.inv =
      (coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) := by
  dsimp only [binaryProductShapeIsoNerveBool, Iso.trans_inv, Iso.symm_inv]
  rw [← Category.assoc, show (SSet.const (discreteVertex (ULift.up true)) :
      (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool))) ≫
      (discreteNerveIsoCoproduct (ULift.{v} Bool)).hom =
      Sigma.ι (fun _ : ULift.{v} Bool ↦ (Δ[0] : SSet.{v})) (ULift.up true) from
    ((Iso.eq_comp_inv _).1
      (discreteNerveIsoCoproduct_inv_comp_ι (ULift.{v} Bool) (ULift.up true)).symm)]
  exact colimit.ι_desc _ _

/-! ### Section 2: Space tensoring functor `⊗ : X ⊗ S ⟶ X` -/

/-- The binary diagram `Δ⁰ ⨿ Δ⁰ ⟶ Fun(X ⊗ S, X)` selecting the two functors `π_X` and `f ∘ π_S`. -/
@[expose] def tensorPairDiagram {X S : SSet.{v}} (f : S ⟶ X) :
    binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X :=
  coprod.desc
    (SSet.const ((functorSimplicialSetVertexEquiv (X ⊗ S) X).symm (fst X S)))
    (SSet.const ((functorSimplicialSetVertexEquiv (X ⊗ S) X).symm (snd X S ≫ f)))

/-- Specification of a tensoring cone for `f : S ⟶ X` (HTT Notation 7.3.3.6): a limit cone in
`Fun(X ⊗ S, X)` exhibiting its cone point `⊗ : X ⊗ S ⟶ X` as a binary product of `π_X` and
`f ∘ π_S`. -/
structure IsTensoringCone {X S : SSet.{v}} (f : S ⟶ X)
    (c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X) : Prop where
  /-- The base of the cone is the pair `(π_X, f ∘ π_S)`. -/
  diagram_eq : simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ c = tensorPairDiagram f
  /-- The cone is a limit diagram in `Fun(X ⊗ S, X)`. -/
  isLimit : IsLimitDiagram c

/-- The tensoring functor `⊗ : X ⊗ S ⟶ X` extracted as the cone point of a tensoring cone. -/
@[expose] def tensoringFunctor {X S : SSet.{v}}
    (c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X) :
    X ⊗ S ⟶ X :=
  functorSimplicialSetVertexEquiv (X ⊗ S) X (limitConeApex c)

/-- The radial edge of `Δ⁰ ⋆ (Δ⁰ ⨿ Δ⁰)` from the cone vertex to the left summand `coprod.inl`. -/
@[expose] def leftProjectionConeEdge :
    (Δ[1] : SSet.{v}) ⟶ simplicialLeftCone binaryProductShape.{v} :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{v}) ×ₘ (coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}))

/-- The radial edge of `Δ⁰ ⋆ (Δ⁰ ⨿ Δ⁰)` from the cone vertex to the right summand `coprod.inr`. -/
@[expose] def rightProjectionConeEdge :
    (Δ[1] : SSet.{v}) ⟶ simplicialLeftCone binaryProductShape.{v} :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{v}) ×ₘ (coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}))

theorem δ_one_comp_leftProjectionConeEdge :
    stdSimplex.δ (1 : Fin 2) ≫ leftProjectionConeEdge.{v} =
      simplicialLeftConePoint.app binaryProductShape.{v} := by
  rw [leftProjectionConeEdge, ← Category.assoc, δ_one_comp_simplicialJoinStdIso_inv]
  exact (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{v}))
    (coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v})).trans (Category.id_comp _)

theorem δ_zero_comp_leftProjectionConeEdge :
    stdSimplex.δ (0 : Fin 2) ≫ leftProjectionConeEdge.{v} =
      (coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
        simplicialLeftConeDiagram.app binaryProductShape.{v} := by
  rw [leftProjectionConeEdge, ← Category.assoc, δ_zero_comp_simplicialJoinStdIso_inv]
  exact simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{v}))
    (coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v})

theorem δ_one_comp_rightProjectionConeEdge :
    stdSimplex.δ (1 : Fin 2) ≫ rightProjectionConeEdge.{v} =
      simplicialLeftConePoint.app binaryProductShape.{v} := by
  rw [rightProjectionConeEdge, ← Category.assoc, δ_one_comp_simplicialJoinStdIso_inv]
  exact (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{v}))
    (coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v})).trans (Category.id_comp _)

theorem δ_zero_comp_rightProjectionConeEdge :
    stdSimplex.δ (0 : Fin 2) ≫ rightProjectionConeEdge.{v} =
      (coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
        simplicialLeftConeDiagram.app binaryProductShape.{v} := by
  rw [rightProjectionConeEdge, ← Category.assoc, δ_zero_comp_simplicialJoinStdIso_inv]
  exact simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{v}))
    (coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v})

/-- The natural transformation `X ⊗ S ⟶ X` as an edge in `Fun(X ⊗ S, X)`. -/
@[expose] def leftProjectionNatTrans {X S : SSet.{v}}
    (c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X) :
    (Δ[1] : SSet.{v}) ⟶ functorSimplicialSet (X ⊗ S) X :=
  leftProjectionConeEdge ≫ c

/-- The natural transformation `X ⊗ S ⟶ f S` as an edge in `Fun(X ⊗ S, X)`. -/
@[expose] def rightProjectionNatTrans {X S : SSet.{v}}
    (c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X) :
    (Δ[1] : SSet.{v}) ⟶ functorSimplicialSet (X ⊗ S) X :=
  rightProjectionConeEdge ≫ c

/-- The natural transformation `X ⊗ S ⟶ X` as a functor `X ⊗ S ⟶ Fun(Δ¹, X)`. -/
@[expose] def leftProjectionArrow {X S : SSet.{v}}
    (c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X) :
    X ⊗ S ⟶ (ihom (Δ[1] : SSet.{v})).obj X :=
  transposeMap (leftProjectionNatTrans c)

/-- The natural transformation `X ⊗ S ⟶ f S` as a functor `X ⊗ S ⟶ Fun(Δ¹, X)`. -/
@[expose] def rightProjectionArrow {X S : SSet.{v}}
    (c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X) :
    X ⊗ S ⟶ (ihom (Δ[1] : SSet.{v})).obj X :=
  transposeMap (rightProjectionNatTrans c)

private theorem arrowEndpoint_eq_evalAtVertex_obj₀ (X : SSet.{v}) (i : Fin 2) :
    arrowEndpoint X i = evalAtVertex (stdSimplex.obj₀Equiv.symm i) X :=
  arrowEndpoint_eq_evalAtVertex X i

private theorem transposeMap_comp_arrowEndpoint {A X : SSet.{v}}
    (g : (Δ[1] : SSet.{v}) ⟶ (ihom A).obj X) (i : Fin 2) :
    transposeMap g ≫ arrowEndpoint X i =
      functorSimplicialSetVertexEquiv A X (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
  rw [arrowEndpoint_eq_evalAtVertex_obj₀]
  exact transposeMap_evalAtVertex g (stdSimplex.obj₀Equiv.symm i)

/-- The source of the natural transformation `leftProjectionArrow c` is `tensoringFunctor c`. -/
theorem leftProjectionArrow_source {X S : SSet.{v}}
    (c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X) :
    leftProjectionArrow c ≫ arrowEndpoint X 0 = tensoringFunctor c := by
  rw [leftProjectionArrow, transposeMap_comp_arrowEndpoint]
  congr 1
  rw [← yonedaEquiv_δ_one_comp, leftProjectionNatTrans, ← Category.assoc,
    δ_one_comp_leftProjectionConeEdge]
  rfl

/-- The target of the natural transformation `leftProjectionArrow c` is `π_X`. -/
theorem IsTensoringCone.leftProjectionArrow_target {X S : SSet.{v}} {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) :
    leftProjectionArrow c ≫ arrowEndpoint X 1 = fst X S := by
  rw [leftProjectionArrow, transposeMap_comp_arrowEndpoint]
  have h1 : (leftProjectionNatTrans c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (functorSimplicialSetVertexEquiv (X ⊗ S) X).symm (fst X S) := by
    rw [← yonedaEquiv_δ_zero_comp, leftProjectionNatTrans, ← Category.assoc,
      δ_zero_comp_leftProjectionConeEdge, Category.assoc, hc.diagram_eq,
      tensorPairDiagram, coprod.inl_desc, SSet.yonedaEquiv_const]
  exact (congrArg (functorSimplicialSetVertexEquiv (X ⊗ S) X) h1).trans (Equiv.apply_symm_apply _ _)

/-- The source of the natural transformation `rightProjectionArrow c` is `tensoringFunctor c`. -/
theorem rightProjectionArrow_source {X S : SSet.{v}}
    (c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X) :
    rightProjectionArrow c ≫ arrowEndpoint X 0 = tensoringFunctor c := by
  rw [rightProjectionArrow, transposeMap_comp_arrowEndpoint]
  congr 1
  rw [← yonedaEquiv_δ_one_comp, rightProjectionNatTrans, ← Category.assoc,
    δ_one_comp_rightProjectionConeEdge]
  rfl

/-- The target of the natural transformation `rightProjectionArrow c` is `f ∘ π_S`. -/
theorem IsTensoringCone.rightProjectionArrow_target {X S : SSet.{v}} {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) :
    rightProjectionArrow c ≫ arrowEndpoint X 1 = snd X S ≫ f := by
  rw [rightProjectionArrow, transposeMap_comp_arrowEndpoint]
  have h1 : (rightProjectionNatTrans c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (functorSimplicialSetVertexEquiv (X ⊗ S) X).symm (snd X S ≫ f) := by
    rw [← yonedaEquiv_δ_zero_comp, rightProjectionNatTrans, ← Category.assoc,
      δ_zero_comp_rightProjectionConeEdge, Category.assoc, hc.diagram_eq,
      tensorPairDiagram, coprod.inr_desc, SSet.yonedaEquiv_const]
  exact (congrArg (functorSimplicialSetVertexEquiv (X ⊗ S) X) h1).trans (Equiv.apply_symm_apply _ _)

/-- General existence of a tensoring cone whenever `X` admits binary products. -/
theorem exists_isTensoringCone {X S : SSet.{v}} [X.Quasicategory]
    (hprod : ∀ d : binaryProductShape.{v} ⟶ X,
      ∃ c : simplicialLeftCone binaryProductShape.{v} ⟶ X,
        simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ c = d ∧ IsLimitDiagram c)
    (f : S ⟶ X) :
    ∃ c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X,
      IsTensoringCone f c := by
  obtain ⟨c, hdiag, hlim⟩ := exists_limitDiagram_functorSimplicialSet (tensorPairDiagram f)
    (fun z ↦ hprod (tensorPairDiagram f ≫ evalAtVertex z X))
  exact ⟨c, hdiag, hlim⟩

/-- Existence of a tensoring cone whenever `X` admits finite limits (`AdmitsFiniteColimits X.op`). -/
theorem exists_isTensoringCone_of_admitsFiniteColimits_op {X S : SSet.{v}} [X.Quasicategory]
    (hX : AdmitsFiniteColimits X.op) (f : S ⟶ X) :
    ∃ c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X,
      IsTensoringCone f c := by
  refine exists_isTensoringCone (fun d ↦ ?_) f
  obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hX binaryProductShape.{v} d
  exact ⟨(simplicialOvercategoryVertexEquiv d c).val,
    (simplicialOvercategoryVertexEquiv d c).property,
    (isInfinityLimit_iff_isLimitDiagram d c).1 hc⟩

/-- **HTT Notation 7.3.3.6 (Existence for an ∞-topos)**: for every ∞-topos `X` and every geometric
morphism `p : X ⟶ spaces`, a tensoring cone for `p^* : spaces ⟶ X` exists. -/
theorem exists_isTensoringCone_geometricMorphism {X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    ∃ c : simplicialLeftCone binaryProductShape.{u + 1} ⟶
        functorSimplicialSet (X ⊗ spaces.{u}) X,
      IsTensoringCone p.inverseImage c := by
  have := p.sourceTopos.quasicategory_ambient
  exact exists_isTensoringCone_of_admitsFiniteColimits_op p.sourceTopos.admitsFiniteColimits_op
    p.inverseImage

/-- Chosen tensoring cone for a geometric morphism `p : X ⟶ spaces`. -/
@[expose] def tensoringCone_geometricMorphism {X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    simplicialLeftCone binaryProductShape.{u + 1} ⟶
      functorSimplicialSet (X ⊗ spaces.{u}) X :=
  (exists_isTensoringCone_geometricMorphism p).choose

theorem isTensoringCone_tensoringCone_geometricMorphism {X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    IsTensoringCone p.inverseImage (tensoringCone_geometricMorphism p) :=
  (exists_isTensoringCone_geometricMorphism p).choose_spec

/-- **HTT Notation 7.3.3.6 (`⊗ : X ⊗ S ⟶ X`)**: the chosen space tensoring functor associated to
a geometric morphism `p : X ⟶ spaces`. -/
@[expose] def tensoringFunctor_geometricMorphism {X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    X ⊗ spaces.{u} ⟶ X :=
  tensoringFunctor (tensoringCone_geometricMorphism p)

/-- **HTT Notation 7.3.3.6 (Uniqueness up to equivalence)**: any two tensoring cones for `f : S ⟶ X`
yield equivalent tensoring functors in `Fun(X ⊗ S, X)`. -/
theorem IsTensoringCone.areHomotopic_tensoringFunctor {X S : SSet.{v}} [X.Quasicategory]
    {f : S ⟶ X}
    {c₁ c₂ : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (h₁ : IsTensoringCone f c₁) (h₂ : IsTensoringCone f c₂) :
    AreHomotopic (tensoringFunctor c₁) (tensoringFunctor c₂) := by
  let : (functorSimplicialSet (X ⊗ S) X).Quasicategory :=
    functorSimplicialSet_quasicategory (X ⊗ S) X
  unfold AreHomotopic tensoringFunctor
  simp only [Equiv.symm_apply_apply]
  exact limitConeApex_nonempty_iso (h₁.diagram_eq.trans h₂.diagram_eq.symm) h₁.isLimit h₂.isLimit

/-- **HTT Notation 7.3.3.6 (Pointwise binary product)**: if `X` admits binary products and `c` is a
tensoring cone for `f : S ⟶ X`, then evaluating `c` at every pair `(x, s)` yields a binary product
limit cone in `X` exhibiting `x ⊗ s` as a product of `x` and `f(s)`. -/
theorem IsTensoringCone.isLimit_eval {X S : SSet.{v}} [X.Quasicategory]
    (hprod : ∀ d : binaryProductShape.{v} ⟶ X,
      ∃ c' : simplicialLeftCone binaryProductShape.{v} ⟶ X,
        simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ c' = d ∧ IsLimitDiagram c')
    {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) (x : X _⦋0⦌) (s : S _⦋0⦌) :
    IsLimitDiagram (c ≫ evalAtVertex (x, s) X) :=
  (isLimitDiagram_functorSimplicialSet_iff c fun _ ↦ hprod _).1 hc.isLimit (x, s)

/-- Unconditional pointwise binary product theorem for an ∞-topos `X` and geometric morphism
`p : X ⟶ spaces`. -/
theorem isLimit_eval_geometricMorphism {X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X spaces.{u})
    {c : simplicialLeftCone binaryProductShape.{u + 1} ⟶
      functorSimplicialSet (X ⊗ spaces.{u}) X}
    (hc : IsTensoringCone p.inverseImage c) (x : X _⦋0⦌) (s : spaces.{u} _⦋0⦌) :
    IsLimitDiagram (c ≫ evalAtVertex (x, s) X) := by
  have := p.sourceTopos.quasicategory_ambient
  refine hc.isLimit_eval (fun d ↦ ?_) x s
  obtain ⟨c', hc'⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
    p.sourceTopos.admitsFiniteColimits_op binaryProductShape.{u + 1} d
  exact ⟨(simplicialOvercategoryVertexEquiv d c').val,
    (simplicialOvercategoryVertexEquiv d c').property,
    (isInfinityLimit_iff_isLimitDiagram d c').1 hc'⟩

/-- The apex of the evaluated cone `c ≫ evalAtVertex (x, s) X` is `(tensoringFunctor c)(x, s)`. -/
theorem eval_apex {X S : SSet.{v}}
    (c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X)
    (x : X _⦋0⦌) (s : S _⦋0⦌) :
    limitConeApex (c ≫ evalAtVertex (x, s) X) =
      (tensoringFunctor c).app (op ⦋0⦌) (x, s) := by
  dsimp only [limitConeApex, tensoringFunctor]
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  have h := evalAtVertex_functorVertex (functorSimplicialSetVertexEquiv (X ⊗ S) X (limitConeApex c))
    (x, s)
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- The left base vertex of `c ≫ evalAtVertex (x, s) X` is `x`. -/
theorem IsTensoringCone.eval_diagram_inl {X S : SSet.{v}} {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) (x : X _⦋0⦌) (s : S _⦋0⦌) :
    (coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
      simplicialLeftConeDiagram.app binaryProductShape.{v} ≫
      (c ≫ evalAtVertex (x, s) X) = SSet.const x := by
  dsimp only [functorSimplicialSet] at c hc ⊢
  rw [← Category.assoc _ c, hc.diagram_eq, tensorPairDiagram, ← Category.assoc,
    coprod.inl_desc, const_functorVertex_comp_evalAtVertex]
  rfl

/-- The right base vertex of `c ≫ evalAtVertex (x, s) X` is `f(s)`. -/
theorem IsTensoringCone.eval_diagram_inr {X S : SSet.{v}} {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) (x : X _⦋0⦌) (s : S _⦋0⦌) :
    (coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
      simplicialLeftConeDiagram.app binaryProductShape.{v} ≫
      (c ≫ evalAtVertex (x, s) X) = SSet.const (f.app (op ⦋0⦌) s) := by
  dsimp only [functorSimplicialSet] at c hc ⊢
  rw [← Category.assoc _ c, hc.diagram_eq, tensorPairDiagram, ← Category.assoc,
    coprod.inr_desc, const_functorVertex_comp_evalAtVertex]
  rfl

/-- Component edge `x ⊗ s ⟶ x` of the left projection natural transformation at `(x, s)`. -/
@[expose] def leftProjectionEdge {X S : SSet.{v}} {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) (x : X _⦋0⦌) (s : S _⦋0⦌) :
    Edge ((tensoringFunctor c).app (op ⦋0⦌) (x, s)) x :=
  Edge.mk
    (SSet.yonedaEquiv (leftProjectionConeEdge ≫ c ≫ evalAtVertex (x, s) X))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_comp_leftProjectionConeEdge]
      exact eval_apex c x s)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_comp_leftProjectionConeEdge,
        Category.assoc, hc.eval_diagram_inl x s, SSet.yonedaEquiv_const])

/-- Component edge `x ⊗ s ⟶ f(s)` of the right projection natural transformation at `(x, s)`. -/
@[expose] def rightProjectionEdge {X S : SSet.{v}} {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) (x : X _⦋0⦌) (s : S _⦋0⦌) :
    Edge ((tensoringFunctor c).app (op ⦋0⦌) (x, s)) (f.app (op ⦋0⦌) s) :=
  Edge.mk
    (SSet.yonedaEquiv (rightProjectionConeEdge ≫ c ≫ evalAtVertex (x, s) X))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_comp_rightProjectionConeEdge]
      exact eval_apex c x s)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_comp_rightProjectionConeEdge,
        Category.assoc, hc.eval_diagram_inr x s, SSet.yonedaEquiv_const])

/-- At each pair `(x, s)`, the two projection edges `x ⊗ s ⟶ x` and `x ⊗ s ⟶ f(s)` exhibit
`x ⊗ s` as a binary product in the homotopy category `hX`. -/
theorem IsTensoringCone.isHoProduct_eval {X S : SSet.{v}} [X.Quasicategory]
    (hprod : ∀ d : binaryProductShape.{v} ⟶ X,
      ∃ c' : simplicialLeftCone binaryProductShape.{v} ⟶ X,
        simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ c' = d ∧ IsLimitDiagram c')
    {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) (x : X _⦋0⦌) (s : S _⦋0⦌) :
    IsHoProduct (homMk (leftProjectionEdge hc x s)) (homMk (rightProjectionEdge hc x s)) := by
  let d : simplicialLeftCone binaryProductShape.{v} ⟶ X := c ≫ evalAtVertex (x, s) X
  have hd : IsLimitDiagram d := hc.isLimit_eval hprod x s
  let e := binaryProductShapeIsoNerveBool.{v}
  let q : simplicialJoin (Δ[0] : SSet.{v}) (nerve (Discrete (ULift.{v} Bool))) ⟶ X :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ e.inv) ≫ d
  have hq : IsProductDiagram q := (isLimitDiagram_iff_of_iso e.symm d).1 hd
  have hApex : limitConeApex q = (tensoringFunctor c).app (op ⦋0⦌) (x, s) := by
    dsimp only [limitConeApex, q]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    exact eval_apex c x s
  have hVal0 : (simplicialJoinInr (Δ[0] : SSet.{v}) (nerve (Discrete (ULift.{v} Bool))) ≫ q).app
      (op ⦋0⦌) (discreteVertex (ULift.up false)) = x := by
    have h1 := congrArg SSet.yonedaEquiv (show (SSet.const (discreteVertex (ULift.up false)) :
        (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool))) ≫
        (simplicialJoinInr (Δ[0] : SSet.{v}) _ ≫ q) = SSet.const x from by
      dsimp only [q]
      rw [← Category.assoc _ _ d, ← Category.assoc _ _ d,
        Category.assoc (SSet.const _), simplicialJoinInr_naturality,
        ← Category.assoc _ _ d, ← Category.assoc (SSet.const _) e.inv,
        binaryProductShapeIsoNerveBool_inv_const_false]
      change (coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
          simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ d = SSet.const x
      exact hc.eval_diagram_inl x s)
    simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h1
  have hVal1 : (simplicialJoinInr (Δ[0] : SSet.{v}) (nerve (Discrete (ULift.{v} Bool))) ≫ q).app
      (op ⦋0⦌) (discreteVertex (ULift.up true)) = f.app (op ⦋0⦌) s := by
    have h1 := congrArg SSet.yonedaEquiv (show (SSet.const (discreteVertex (ULift.up true)) :
        (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool))) ≫
        (simplicialJoinInr (Δ[0] : SSet.{v}) _ ≫ q) = SSet.const (f.app (op ⦋0⦌) s) from by
      dsimp only [q]
      rw [← Category.assoc _ _ d, ← Category.assoc _ _ d,
        Category.assoc (SSet.const _), simplicialJoinInr_naturality,
        ← Category.assoc _ _ d, ← Category.assoc (SSet.const _) e.inv,
        binaryProductShapeIsoNerveBool_inv_const_true]
      change (coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
          simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ d = SSet.const (f.app (op ⦋0⦌) s)
      exact hc.eval_diagram_inr x s)
    simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h1
  have hLeg0 : (limitConeLeg q (discreteVertex (ULift.up false))).edge =
      (leftProjectionEdge hc x s).edge := by
    rw [limitConeLeg_edge]
    dsimp only [leftProjectionEdge, leftProjectionConeEdge, q, d]
    congr 1
    rw [← Category.assoc, ← Category.assoc, Category.assoc ((simplicialJoinStdIso 0 0).inv),
      ← Functor.map_comp, show (𝟙 (Δ[0] : SSet.{v}) ×ₘ
        (SSet.const (discreteVertex (ULift.up false)) :
          (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool)))) ≫ (𝟙 (Δ[0] : SSet.{v}) ×ₘ e.inv) =
        𝟙 (Δ[0] : SSet.{v}) ×ₘ (coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) from
      Prod.ext (Category.id_comp _) binaryProductShapeIsoNerveBool_inv_const_false, Category.assoc]
  have hLeg1 : (limitConeLeg q (discreteVertex (ULift.up true))).edge =
      (rightProjectionEdge hc x s).edge := by
    rw [limitConeLeg_edge]
    dsimp only [rightProjectionEdge, rightProjectionConeEdge, q, d]
    congr 1
    rw [← Category.assoc, ← Category.assoc, Category.assoc ((simplicialJoinStdIso 0 0).inv),
      ← Functor.map_comp, show (𝟙 (Δ[0] : SSet.{v}) ×ₘ
        (SSet.const (discreteVertex (ULift.up true)) :
          (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool)))) ≫ (𝟙 (Δ[0] : SSet.{v}) ×ₘ e.inv) =
        𝟙 (Δ[0] : SSet.{v}) ×ₘ (coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) from
      Prod.ext (Category.id_comp _) binaryProductShapeIsoNerveBool_inv_const_true, Category.assoc]
  have hTrans : ∀ {a a' b b' : X _⦋0⦌} (ha : a = a') (hb : b = b')
      (u : Edge a b) (u' : Edge a' b'), u.edge = u'.edge →
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk u ≫
        eqToHom (congrArg HomotopyCategory.mk hb) = homMk u' := by
    intro a a' b b' ha hb u u' hu
    subst ha hb
    rw [Edge.ext hu, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hEq0 := hTrans hApex hVal0 (limitConeLeg q (discreteVertex (ULift.up false)))
    (leftProjectionEdge hc x s) hLeg0
  have hEq1 := hTrans hApex hVal1 (limitConeLeg q (discreteVertex (ULift.up true)))
    (rightProjectionEdge hc x s) hLeg1
  intro w
  constructor
  · intro g₁ g₂ hg
    have hg0 : (g₁ ≫ eqToHom (congrArg HomotopyCategory.mk hApex.symm)) ≫
        homMk (limitConeLeg q (discreteVertex (ULift.up false))) =
        (g₂ ≫ eqToHom (congrArg HomotopyCategory.mk hApex.symm)) ≫
        homMk (limitConeLeg q (discreteVertex (ULift.up false))) := by
      have := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hVal0.symm)) (congrArg Prod.fst hg)
      simpa only [← hEq0, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using this
    have hg1 : (g₁ ≫ eqToHom (congrArg HomotopyCategory.mk hApex.symm)) ≫
        homMk (limitConeLeg q (discreteVertex (ULift.up true))) =
        (g₂ ≫ eqToHom (congrArg HomotopyCategory.mk hApex.symm)) ≫
        homMk (limitConeLeg q (discreteVertex (ULift.up true))) := by
      have := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hVal1.symm)) (congrArg Prod.snd hg)
      simpa only [← hEq1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using this
    have huniq := hq.hom_ext fun a ↦ by
      rcases a with ⟨b⟩
      cases b
      · exact hg0
      · exact hg1
    have := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hApex)) huniq
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using this
  · rintro ⟨φ₀, φ₁⟩
    obtain ⟨χ, hχ⟩ := hq.exists_comp_leg fun a ↦
      match a with
      | ULift.up false => φ₀ ≫ eqToHom (congrArg HomotopyCategory.mk hVal0.symm)
      | ULift.up true => φ₁ ≫ eqToHom (congrArg HomotopyCategory.mk hVal1.symm)
    refine ⟨χ ≫ eqToHom (congrArg HomotopyCategory.mk hApex), Prod.ext ?_ ?_⟩
    · dsimp only
      rw [← hEq0, ← Category.assoc, ← Category.assoc, Category.assoc χ, eqToHom_trans,
        eqToHom_refl, Category.comp_id, hχ (ULift.up false), Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
    · dsimp only
      rw [← hEq1, ← Category.assoc, ← Category.assoc, Category.assoc χ, eqToHom_trans,
        eqToHom_refl, Category.comp_id, hχ (ULift.up true), Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]

/-! ### Section 3: Separate colimit preservation of `⊗` -/

/-- Fixing the second variable `s : S _⦋0⦌`, the single-variable functor `(- ⊗ s) : X ⟶ X`. -/
@[expose] def tensorRight {X S : SSet.{v}} (t : X ⊗ S ⟶ X) (s : S _⦋0⦌) : X ⟶ X :=
  lift (𝟙 X) (SSet.const s) ≫ t

/-- Fixing the first variable `x : X _⦋0⦌`, the single-variable functor `(x ⊗ -) : S ⟶ X`. -/
@[expose] def tensorLeft {X S : SSet.{v}} (t : X ⊗ S ⟶ X) (x : X _⦋0⦌) : S ⟶ X :=
  lift (SSet.const x) (𝟙 S) ≫ t

private theorem isSquareWithSides_uncurry {C : SSet.{v}} (F : (Δ[1] : SSet.{v}) ⟶ (ihom Δ[1]).obj C)
    {x a b c : C _⦋0⦌} (xa : Edge x a) (xb : Edge x b) (ac : Edge a c) (bc : Edge b c)
    (hleft : SSet.yonedaEquiv.symm xa.edge =
      functorSimplicialSetVertexEquiv Δ[1] C (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (htop : SSet.yonedaEquiv.symm xb.edge = F ≫ arrowEndpoint C 0)
    (hbot : SSet.yonedaEquiv.symm ac.edge = F ≫ arrowEndpoint C 1)
    (hright : SSet.yonedaEquiv.symm bc.edge =
      functorSimplicialSetVertexEquiv Δ[1] C (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsSquareWithSides (uncurry F) xa xb ac bc := by
  have hEdge (i : Fin 2) :
      lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry F =
        functorSimplicialSetVertexEquiv Δ[1] C (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
    rw [← transposeMap_evalAtVertex F (stdSimplex.obj₀Equiv.symm i), transposeMap,
      comp_evalAtVertex, uncurry_curry, ← Category.assoc]
    congr 1
  have hEnd (i : Fin 2) :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{v})) ≫ uncurry F =
        F ≫ arrowEndpoint C i := by
    rw [arrowEndpoint_eq_evalAtVertex_obj₀, comp_evalAtVertex]
  exact ⟨hleft.trans (hEdge 0).symm, htop.trans (hEnd 0).symm,
    hbot.trans (hEnd 1).symm, hright.trans (hEdge 1).symm⟩

private theorem const_app_zero {K Y : SSet.{v}} (y : Y _⦋0⦌) (k : K _⦋0⦌) :
    (SSet.const y : K ⟶ Y).app (op ⦋0⦌) k = y := by
  have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.const k : (Δ[0] : SSet.{v}) ⟶ K) y)
  simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h

private theorem edge_id_eq_yonedaEquiv_const {Y : SSet.{v}} (y : Y _⦋0⦌) :
    (Edge.id y).edge = SSet.yonedaEquiv (SSet.const y : (Δ[1] : SSet.{v}) ⟶ Y) := by
  change Y.map (SimplexCategory.σ (0 : Fin 1)).op y =
    Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y
  have h : (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact Subsingleton.elim (α := Fin 1) _ _
  rw [h]

/-- For any morphism `q : K ⟶ X` and fixed `s : S _⦋0⦌`, the natural transformation
`q(k) ⊗ s ⟶ q(k)` is Cartesian. -/
theorem IsTensoringCone.isCartesianTransformation_leftProjection_fixRight {K X S : SSet.{v}}
    [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hFin : ∃ t, IsFinal X t)
    (hprod : ∀ d : binaryProductShape.{v} ⟶ X,
      ∃ c' : simplicialLeftCone binaryProductShape.{v} ⟶ X,
        simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ c' = d ∧ IsLimitDiagram c')
    {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) (q : K ⟶ X) (s : S _⦋0⦌) :
    IsCartesianTransformation (lift q (SSet.const s) ≫ leftProjectionArrow c) := by
  intro e
  rw [← isCartesianEdge_arrowTarget_iff_isLimitDiagram,
    isCartesianEdge_arrowTarget_iff_isPullbackSquare]
  obtain ⟨t, ht⟩ := hFin
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  let eX : (Δ[1] : SSet.{v}) ⟶ X := e ≫ q
  let x₀ : X _⦋0⦌ := eX.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let x₁ : X _⦋0⦌ := eX.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let ePair : (Δ[1] : SSet.{v}) ⟶ X ⊗ S := lift eX (SSet.const s)
  have hPairEq : e ≫ lift q (SSet.const s) = ePair := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [ePair, eX, SSet.comp_const]
  rw [← Category.assoc, hPairEq]
  let xa : Edge ((tensoringFunctor c).app (op ⦋0⦌) (x₀, s)) x₀ := leftProjectionEdge hc x₀ s
  let bc : Edge ((tensoringFunctor c).app (op ⦋0⦌) (x₁, s)) x₁ := leftProjectionEdge hc x₁ s
  let r₀ : Edge ((tensoringFunctor c).app (op ⦋0⦌) (x₀, s)) (f.app (op ⦋0⦌) s) :=
    rightProjectionEdge hc x₀ s
  let r₁ : Edge ((tensoringFunctor c).app (op ⦋0⦌) (x₁, s)) (f.app (op ⦋0⦌) s) :=
    rightProjectionEdge hc x₁ s
  let ac : Edge x₀ x₁ := Edge.mk (SSet.yonedaEquiv eX)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_δ_one_comp])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_δ_zero_comp])
  have hePair0 : ePair.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = (x₀, s) := by
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (congr_app (lift_fst eX (SSet.const s)) (op ⦋0⦌)) _
    · exact (ConcreteCategory.congr_hom (congr_app (lift_snd eX (SSet.const s)) (op ⦋0⦌)) _).trans
        (const_app_zero s _)
  have hePair1 : ePair.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = (x₁, s) := by
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (congr_app (lift_fst eX (SSet.const s)) (op ⦋0⦌)) _
    · exact (ConcreteCategory.congr_hom (congr_app (lift_snd eX (SSet.const s)) (op ⦋0⦌)) _).trans
        (const_app_zero s _)
  let xb : Edge ((tensoringFunctor c).app (op ⦋0⦌) (x₀, s))
      ((tensoringFunctor c).app (op ⦋0⦌) (x₁, s)) :=
    Edge.mk (SSet.yonedaEquiv (ePair ≫ tensoringFunctor c))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_δ_one_comp]
        exact congrArg ((tensoringFunctor c).app (op ⦋0⦌)) hePair0)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_δ_zero_comp]
        exact congrArg ((tensoringFunctor c).app (op ⦋0⦌)) hePair1)
  have hL : IsSquareWithSides (uncurry (ePair ≫ leftProjectionArrow c)) xa xb ac bc := by
    refine isSquareWithSides_uncurry (ePair ≫ leftProjectionArrow c) xa xb ac bc ?_ ?_ ?_ ?_
    · change SSet.yonedaEquiv.symm
        (SSet.yonedaEquiv (leftProjectionConeEdge ≫ c ≫ evalAtVertex (x₀, s) X)) = _
      rw [Equiv.symm_apply_apply, ← Category.assoc]
      change leftProjectionNatTrans c ≫ evalAtVertex (x₀, s) X = _
      rw [← transposeMap_vertex (leftProjectionNatTrans c) (x₀, s)]
      exact congrArg (functorSimplicialSetVertexEquiv Δ[1] X)
        (congrArg ((leftProjectionArrow c).app (op ⦋0⦌)) hePair0.symm)
    · rw [Category.assoc, leftProjectionArrow_source]
      exact Equiv.symm_apply_apply _ _
    · rw [Category.assoc, hc.leftProjectionArrow_target, lift_fst]
      exact Equiv.symm_apply_apply _ _
    · change SSet.yonedaEquiv.symm
        (SSet.yonedaEquiv (leftProjectionConeEdge ≫ c ≫ evalAtVertex (x₁, s) X)) = _
      rw [Equiv.symm_apply_apply, ← Category.assoc]
      change leftProjectionNatTrans c ≫ evalAtVertex (x₁, s) X = _
      rw [← transposeMap_vertex (leftProjectionNatTrans c) (x₁, s)]
      exact congrArg (functorSimplicialSetVertexEquiv Δ[1] X)
        (congrArg ((leftProjectionArrow c).app (op ⦋0⦌)) hePair1.symm)
  have hR : IsSquareWithSides (uncurry (ePair ≫ rightProjectionArrow c))
      r₀ xb (Edge.id (f.app (op ⦋0⦌) s)) r₁ := by
    refine isSquareWithSides_uncurry (ePair ≫ rightProjectionArrow c)
      r₀ xb (Edge.id (f.app (op ⦋0⦌) s)) r₁ ?_ ?_ ?_ ?_
    · change SSet.yonedaEquiv.symm
        (SSet.yonedaEquiv (rightProjectionConeEdge ≫ c ≫ evalAtVertex (x₀, s) X)) = _
      rw [Equiv.symm_apply_apply, ← Category.assoc]
      change rightProjectionNatTrans c ≫ evalAtVertex (x₀, s) X = _
      rw [← transposeMap_vertex (rightProjectionNatTrans c) (x₀, s)]
      exact congrArg (functorSimplicialSetVertexEquiv Δ[1] X)
        (congrArg ((rightProjectionArrow c).app (op ⦋0⦌)) hePair0.symm)
    · rw [Category.assoc, rightProjectionArrow_source]
      exact Equiv.symm_apply_apply _ _
    · rw [Category.assoc, hc.rightProjectionArrow_target, lift_snd_assoc, SSet.const_comp]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact edge_id_eq_yonedaEquiv_const _
    · change SSet.yonedaEquiv.symm
        (SSet.yonedaEquiv (rightProjectionConeEdge ≫ c ≫ evalAtVertex (x₁, s) X)) = _
      rw [Equiv.symm_apply_apply, ← Category.assoc]
      change rightProjectionNatTrans c ≫ evalAtVertex (x₁, s) X = _
      rw [← transposeMap_vertex (rightProjectionNatTrans c) (x₁, s)]
      exact congrArg (functorSimplicialSetVertexEquiv Δ[1] X)
        (congrArg ((rightProjectionArrow c).app (op ⦋0⦌)) hePair1.symm)
  have hCommR : homMk xb ≫ homMk r₁ = homMk r₀ := by
    have := hR.homMk_comp_eq.symm
    rwa [HomotopyCategory.homMk_id, Category.comp_id] at this
  obtain ⟨cd, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk x₁))
  obtain ⟨yd, -⟩ := exists_edge_of_homotopyCategory_hom
    (ht'.from (HomotopyCategory.mk (f.app (op ⦋0⦌) s)))
  obtain ⟨s₂, hs₂⟩ := exists_square_of_comp_eq bc r₁ cd yd (ht'.hom_ext _ _)
  have hs₂Pb : IsPullbackSquare s₂ :=
    isPullbackSquare_of_isHoProduct hPb hs₂ ht (hc.isHoProduct_eval hprod x₁ s)
  refine isPullbackSquare_of_comp_isHoProduct hPb hL hs₂ hs₂Pb ht ?_
  rw [hCommR]
  exact hc.isHoProduct_eval hprod x₀ s

/-- For any morphism `q : K ⟶ S` and fixed `x : X _⦋0⦌`, the natural transformation
`x ⊗ q(k) ⟶ f(q(k))` is Cartesian. -/
theorem IsTensoringCone.isCartesianTransformation_rightProjection_fixLeft {K X S : SSet.{v}}
    [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hFin : ∃ t, IsFinal X t)
    (hprod : ∀ d : binaryProductShape.{v} ⟶ X,
      ∃ c' : simplicialLeftCone binaryProductShape.{v} ⟶ X,
        simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ c' = d ∧ IsLimitDiagram c')
    {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) (x : X _⦋0⦌) (q : K ⟶ S) :
    IsCartesianTransformation (lift (SSet.const x) q ≫ rightProjectionArrow c) := by
  intro e
  rw [← isCartesianEdge_arrowTarget_iff_isLimitDiagram,
    isCartesianEdge_arrowTarget_iff_isPullbackSquare]
  obtain ⟨t, ht⟩ := hFin
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  let eS : (Δ[1] : SSet.{v}) ⟶ S := e ≫ q
  let s₀ : S _⦋0⦌ := eS.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let s₁ : S _⦋0⦌ := eS.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let ePair : (Δ[1] : SSet.{v}) ⟶ X ⊗ S := lift (SSet.const x) eS
  have hPairEq : e ≫ lift (SSet.const x) q = ePair := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [ePair, eS, SSet.comp_const]
  rw [← Category.assoc, hPairEq]
  let l₀ : Edge ((tensoringFunctor c).app (op ⦋0⦌) (x, s₀)) x := leftProjectionEdge hc x s₀
  let l₁ : Edge ((tensoringFunctor c).app (op ⦋0⦌) (x, s₁)) x := leftProjectionEdge hc x s₁
  let xa : Edge ((tensoringFunctor c).app (op ⦋0⦌) (x, s₀)) (f.app (op ⦋0⦌) s₀) :=
    rightProjectionEdge hc x s₀
  let bc : Edge ((tensoringFunctor c).app (op ⦋0⦌) (x, s₁)) (f.app (op ⦋0⦌) s₁) :=
    rightProjectionEdge hc x s₁
  let ac : Edge (f.app (op ⦋0⦌) s₀) (f.app (op ⦋0⦌) s₁) :=
    Edge.mk (SSet.yonedaEquiv (eS ≫ f))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_δ_one_comp]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_δ_zero_comp]; rfl)
  have hePair0 : ePair.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = (x, s₀) := by
    apply Prod.ext
    · exact (ConcreteCategory.congr_hom (congr_app (lift_fst (SSet.const x) eS) (op ⦋0⦌)) _).trans
        (const_app_zero x _)
    · exact ConcreteCategory.congr_hom (congr_app (lift_snd (SSet.const x) eS) (op ⦋0⦌)) _
  have hePair1 : ePair.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = (x, s₁) := by
    apply Prod.ext
    · exact (ConcreteCategory.congr_hom (congr_app (lift_fst (SSet.const x) eS) (op ⦋0⦌)) _).trans
        (const_app_zero x _)
    · exact ConcreteCategory.congr_hom (congr_app (lift_snd (SSet.const x) eS) (op ⦋0⦌)) _
  let xb : Edge ((tensoringFunctor c).app (op ⦋0⦌) (x, s₀))
      ((tensoringFunctor c).app (op ⦋0⦌) (x, s₁)) :=
    Edge.mk (SSet.yonedaEquiv (ePair ≫ tensoringFunctor c))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_δ_one_comp]
        exact congrArg ((tensoringFunctor c).app (op ⦋0⦌)) hePair0)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_δ_zero_comp]
        exact congrArg ((tensoringFunctor c).app (op ⦋0⦌)) hePair1)
  have hR : IsSquareWithSides (uncurry (ePair ≫ rightProjectionArrow c)) xa xb ac bc := by
    refine isSquareWithSides_uncurry (ePair ≫ rightProjectionArrow c) xa xb ac bc ?_ ?_ ?_ ?_
    · change SSet.yonedaEquiv.symm
        (SSet.yonedaEquiv (rightProjectionConeEdge ≫ c ≫ evalAtVertex (x, s₀) X)) = _
      rw [Equiv.symm_apply_apply, ← Category.assoc]
      change rightProjectionNatTrans c ≫ evalAtVertex (x, s₀) X = _
      rw [← transposeMap_vertex (rightProjectionNatTrans c) (x, s₀)]
      exact congrArg (functorSimplicialSetVertexEquiv Δ[1] X)
        (congrArg ((rightProjectionArrow c).app (op ⦋0⦌)) hePair0.symm)
    · rw [Category.assoc, rightProjectionArrow_source]
      exact Equiv.symm_apply_apply _ _
    · rw [Category.assoc, hc.rightProjectionArrow_target, lift_snd_assoc]
      exact Equiv.symm_apply_apply _ _
    · change SSet.yonedaEquiv.symm
        (SSet.yonedaEquiv (rightProjectionConeEdge ≫ c ≫ evalAtVertex (x, s₁) X)) = _
      rw [Equiv.symm_apply_apply, ← Category.assoc]
      change rightProjectionNatTrans c ≫ evalAtVertex (x, s₁) X = _
      rw [← transposeMap_vertex (rightProjectionNatTrans c) (x, s₁)]
      exact congrArg (functorSimplicialSetVertexEquiv Δ[1] X)
        (congrArg ((rightProjectionArrow c).app (op ⦋0⦌)) hePair1.symm)
  have hL : IsSquareWithSides (uncurry (ePair ≫ leftProjectionArrow c))
      l₀ xb (Edge.id x) l₁ := by
    refine isSquareWithSides_uncurry (ePair ≫ leftProjectionArrow c)
      l₀ xb (Edge.id x) l₁ ?_ ?_ ?_ ?_
    · change SSet.yonedaEquiv.symm
        (SSet.yonedaEquiv (leftProjectionConeEdge ≫ c ≫ evalAtVertex (x, s₀) X)) = _
      rw [Equiv.symm_apply_apply, ← Category.assoc]
      change leftProjectionNatTrans c ≫ evalAtVertex (x, s₀) X = _
      rw [← transposeMap_vertex (leftProjectionNatTrans c) (x, s₀)]
      exact congrArg (functorSimplicialSetVertexEquiv Δ[1] X)
        (congrArg ((leftProjectionArrow c).app (op ⦋0⦌)) hePair0.symm)
    · rw [Category.assoc, leftProjectionArrow_source]
      exact Equiv.symm_apply_apply _ _
    · rw [Category.assoc, hc.leftProjectionArrow_target, lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact edge_id_eq_yonedaEquiv_const _
    · change SSet.yonedaEquiv.symm
        (SSet.yonedaEquiv (leftProjectionConeEdge ≫ c ≫ evalAtVertex (x, s₁) X)) = _
      rw [Equiv.symm_apply_apply, ← Category.assoc]
      change leftProjectionNatTrans c ≫ evalAtVertex (x, s₁) X = _
      rw [← transposeMap_vertex (leftProjectionNatTrans c) (x, s₁)]
      exact congrArg (functorSimplicialSetVertexEquiv Δ[1] X)
        (congrArg ((leftProjectionArrow c).app (op ⦋0⦌)) hePair1.symm)
  have hCommL : homMk xb ≫ homMk l₁ = homMk l₀ := by
    have := hL.homMk_comp_eq.symm
    rwa [HomotopyCategory.homMk_id, Category.comp_id] at this
  obtain ⟨cd, -⟩ := exists_edge_of_homotopyCategory_hom
    (ht'.from (HomotopyCategory.mk (f.app (op ⦋0⦌) s₁)))
  obtain ⟨yd, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk x))
  obtain ⟨s₂, hs₂⟩ := exists_square_of_comp_eq bc l₁ cd yd (ht'.hom_ext _ _)
  have hs₂Pb : IsPullbackSquare s₂ :=
    isPullbackSquare_of_isHoProduct hPb hs₂ ht (hc.isHoProduct_eval hprod x s₁).symm
  refine isPullbackSquare_of_comp_isHoProduct hPb hR hs₂ hs₂Pb ht ?_
  rw [hCommL]
  exact (hc.isHoProduct_eval hprod x s₀).symm

/-- General preservation of colimits of shape `K` in the first variable `(- ⊗ s)`. -/
theorem IsTensoringCone.preservesColimits_tensorRight {K X S : SSet.{v}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hFin : ∃ t, IsFinal X t)
    (hprod : ∀ d : binaryProductShape.{v} ⟶ X,
      ∃ c' : simplicialLeftCone binaryProductShape.{v} ⟶ X,
        simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ c' = d ∧ IsLimitDiagram c')
    (hColimK : ∀ d : K ⟶ X, ∃ q, IsInfinityColimit d q)
    (hUnivK : HasUniversalColimitsOfShape K X)
    {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) (s : S _⦋0⦌)
    (d : simplicialRightCone K ⟶ X) (hd : IsColimitDiagram d) :
    IsColimitDiagram (d ≫ tensorRight (tensoringFunctor c) s) := by
  let α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj X :=
    lift d (SSet.const s) ≫ leftProjectionArrow c
  have hCart : IsCartesianTransformation α :=
    hc.isCartesianTransformation_leftProjection_fixRight hPb hFin hprod d s
  have h1 : α ≫ arrowEndpoint X 1 = d := by
    rw [Category.assoc, hc.leftProjectionArrow_target, lift_fst]
  have h0 : α ≫ arrowEndpoint X 0 = d ≫ tensorRight (tensoringFunctor c) s := by
    rw [Category.assoc, leftProjectionArrow_source, tensorRight, ← Category.assoc]
    congr 1
  rw [← h0]
  exact (hasUniversalColimitsOfShape_iff_cartesianTransformation hPb hColimK).1 hUnivK α hCart
    (h1.symm ▸ hd)

/-- General preservation of colimits of shape `K` in the second variable `(x ⊗ -)` whenever `f`
preserves colimits of shape `K`. -/
theorem IsTensoringCone.preservesColimits_tensorLeft {K X S : SSet.{v}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hFin : ∃ t, IsFinal X t)
    (hprod : ∀ d : binaryProductShape.{v} ⟶ X,
      ∃ c' : simplicialLeftCone binaryProductShape.{v} ⟶ X,
        simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ c' = d ∧ IsLimitDiagram c')
    (hColimK : ∀ d : K ⟶ X, ∃ q, IsInfinityColimit d q)
    (hUnivK : HasUniversalColimitsOfShape K X)
    {f : S ⟶ X}
    (hf : ∀ d : simplicialRightCone K ⟶ S, IsColimitDiagram d → IsColimitDiagram (d ≫ f))
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) (x : X _⦋0⦌)
    (d : simplicialRightCone K ⟶ S) (hd : IsColimitDiagram d) :
    IsColimitDiagram (d ≫ tensorLeft (tensoringFunctor c) x) := by
  let α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj X :=
    lift (SSet.const x) d ≫ rightProjectionArrow c
  have hCart : IsCartesianTransformation α :=
    hc.isCartesianTransformation_rightProjection_fixLeft hPb hFin hprod x d
  have h1 : α ≫ arrowEndpoint X 1 = d ≫ f := by
    rw [Category.assoc, hc.rightProjectionArrow_target, lift_snd_assoc]
  have h0 : α ≫ arrowEndpoint X 0 = d ≫ tensorLeft (tensoringFunctor c) x := by
    rw [Category.assoc, rightProjectionArrow_source, tensorLeft, ← Category.assoc]
    congr 1
  rw [← h0]
  exact (hasUniversalColimitsOfShape_iff_cartesianTransformation hPb hColimK).1 hUnivK α hCart
    (h1.symm ▸ hf d hd)

/-- **HTT Notation 7.3.3.6 (Separate colimit preservation, first variable)**: for every ∞-topos `X`,
every geometric morphism `p : X ⟶ spaces`, every tensoring cone `c` for `p^*`, and every `s ∈ S`,
the functor `(- ⊗ s) : X ⟶ X` preserves all small colimits. -/
theorem preservesSmallColimits_tensorRight_geometricMorphism {X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X spaces.{u})
    {c : simplicialLeftCone binaryProductShape.{u + 1} ⟶
      functorSimplicialSet (X ⊗ spaces.{u}) X}
    (hc : IsTensoringCone p.inverseImage c) (s : spaces.{u} _⦋0⦌) :
    PreservesSmallColimits.{u} (tensorRight (tensoringFunctor c) s) := by
  have := p.sourceTopos.quasicategory_ambient
  have hA := p.sourceTopos.connectivityAmbient
  intro K _ d hd
  refine hc.preservesColimits_tensorRight hA.isCartesianFibration hA.exists_isFinal
    (fun b ↦ ?_)
    (exists_isInfinityColimit_of_admitsSmallColimits p.sourceTopos.admitsSmallColimits K)
    (p.sourceTopos.hasSmallUniversalColimits K) s d hd
  obtain ⟨c', hc'⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
    p.sourceTopos.admitsFiniteColimits_op binaryProductShape.{u + 1} b
  exact ⟨(simplicialOvercategoryVertexEquiv b c').val,
    (simplicialOvercategoryVertexEquiv b c').property,
    (isInfinityLimit_iff_isLimitDiagram b c').1 hc'⟩

/-- **HTT Notation 7.3.3.6 (Separate colimit preservation, second variable)**: for every ∞-topos
`X`, every geometric morphism `p : X ⟶ spaces`, every tensoring cone `c` for `p^*`, and every
`x ∈ X`, the functor `(x ⊗ -) : S ⟶ X` preserves all small colimits. -/
theorem preservesSmallColimits_tensorLeft_geometricMorphism {X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X spaces.{u})
    {c : simplicialLeftCone binaryProductShape.{u + 1} ⟶
      functorSimplicialSet (X ⊗ spaces.{u}) X}
    (hc : IsTensoringCone p.inverseImage c) (x : X _⦋0⦌) :
    PreservesSmallColimits.{u} (tensorLeft (tensoringFunctor c) x) := by
  have := p.sourceTopos.quasicategory_ambient
  have hA := p.sourceTopos.connectivityAmbient
  intro K _ d hd
  refine hc.preservesColimits_tensorLeft hA.isCartesianFibration hA.exists_isFinal
    (fun b ↦ ?_)
    (exists_isInfinityColimit_of_admitsSmallColimits p.sourceTopos.admitsSmallColimits K)
    (p.sourceTopos.hasSmallUniversalColimits K)
    (fun q hq ↦ p.adjunction.isColimitDiagram_comp q hq) x d hd
  obtain ⟨c', hc'⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
    p.sourceTopos.admitsFiniteColimits_op binaryProductShape.{u + 1} b
  exact ⟨(simplicialOvercategoryVertexEquiv b c').val,
    (simplicialOvercategoryVertexEquiv b c').property,
    (isInfinityLimit_iff_isLimitDiagram b c').1 hc'⟩

/-! ### Section 4: Induced presheaf tensoring `⊗_C` -/

private theorem functorVertex_pre (A B X : SSet.{v}) (h : A ⟶ B) (g : B ⟶ X) :
    ((pre h).app X).app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv B X).symm g) =
      (functorSimplicialSetVertexEquiv A X).symm (h ≫ g) := by
  apply (functorSimplicialSetVertexEquiv A X).injective
  rw [Equiv.apply_symm_apply]
  have h1 := transposeMap_evalAtVertex (A := (Δ[0] : SSet.{v})) (B := A) (X := X)
    ((SSet.const ((functorSimplicialSetVertexEquiv B X).symm g) : (Δ[0] : SSet.{v}) ⟶ (ihom B).obj X) ≫
      (pre h).app X) (stdSimplex.obj₀Equiv.symm 0)
  change transposeMap ((SSet.const ((functorSimplicialSetVertexEquiv B X).symm g) :
      (Δ[0] : SSet.{v}) ⟶ (ihom B).obj X) ≫ (pre h).app X) ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X =
      functorSimplicialSetVertexEquiv A X
        (((pre h).app X).app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv B X).symm g)) at h1
  rw [← h1, transposeMap, comp_evalAtVertex, uncurry_curry, ← Category.assoc,
    uncurry_pre_app, ← Category.assoc, uncurry_const_functorVertex, ← Category.assoc]
  congr 1

private theorem functorVertex_ihom_map (A X Y : SSet.{v}) (f : X ⟶ Y) (g : A ⟶ X) :
    ((ihom A).map f).app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv A X).symm g) =
      (functorSimplicialSetVertexEquiv A Y).symm (g ≫ f) := by
  apply (functorSimplicialSetVertexEquiv A Y).injective
  rw [Equiv.apply_symm_apply]
  have h1 := transposeMap_evalAtVertex (A := (Δ[0] : SSet.{v})) (B := A) (X := Y)
    ((SSet.const ((functorSimplicialSetVertexEquiv A X).symm g) : (Δ[0] : SSet.{v}) ⟶ (ihom A).obj X) ≫
      (ihom A).map f) (stdSimplex.obj₀Equiv.symm 0)
  change transposeMap ((SSet.const ((functorSimplicialSetVertexEquiv A X).symm g) :
      (Δ[0] : SSet.{v}) ⟶ (ihom A).obj X) ≫ (ihom A).map f) ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 0) Y =
      functorSimplicialSetVertexEquiv A Y
        (((ihom A).map f).app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv A X).symm g)) at h1
  rw [← h1, transposeMap, comp_evalAtVertex, uncurry_curry, ← Category.assoc,
    uncurry_natural_right, uncurry_const_functorVertex, ← Category.assoc]
  have hId : (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫
      (β_ (Δ[0] : SSet.{v}) A).hom) ≫ fst A Δ[0] = 𝟙 A := by
    simp
  rw [← Category.assoc, hId, Category.id_comp]

/-- Internal-hom presentation of `functorProdIso`. -/
@[expose] def ihomProdIso (A X S : SSet.{v}) :
    (ihom A).obj X ⊗ (ihom A).obj S ≅ (ihom A).obj (X ⊗ S) where
  hom := curry (lift
    (A ◁ fst ((ihom A).obj X) ((ihom A).obj S) ≫ (ihom.ev A).app X)
    (A ◁ snd ((ihom A).obj X) ((ihom A).obj S) ≫ (ihom.ev A).app S))
  inv := lift ((ihom A).map (fst X S)) ((ihom A).map (snd X S))
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, lift_fst, uncurry_eq]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, lift_snd, uncurry_eq]
  inv_hom_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, comp_lift, uncurry_id_eq_ev]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, ← Category.assoc, ← whiskerLeft_comp, lift_fst]
      exact (ihom.ev A).naturality (fst X S)
    · rw [lift_snd, ← Category.assoc, ← whiskerLeft_comp, lift_snd]
      exact (ihom.ev A).naturality (snd X S)

/-- Canonical isomorphism `Fun(A, X) ⊗ Fun(A, S) ≅ Fun(A, X ⊗ S)`. -/
@[expose] def functorProdIso (A X S : SSet.{v}) :
    functorSimplicialSet A X ⊗ functorSimplicialSet A S ≅ functorSimplicialSet A (X ⊗ S) :=
  ihomProdIso A X S

theorem functorProdIso_hom_vertex (A X S : SSet.{v})
    (F : (functorSimplicialSet A X) _⦋0⦌) (G : (functorSimplicialSet A S) _⦋0⦌) :
    functorSimplicialSetVertexEquiv A (X ⊗ S) ((functorProdIso A X S).hom.app (op ⦋0⦌) (F, G)) =
      lift (functorSimplicialSetVertexEquiv A X F) (functorSimplicialSetVertexEquiv A S G) := by
  let fg := (functorSimplicialSetVertexEquiv A (X ⊗ S)).symm
    (lift (functorSimplicialSetVertexEquiv A X F) (functorSimplicialSetVertexEquiv A S G))
  have hInv : (functorProdIso A X S).inv.app (op ⦋0⦌) fg = (F, G) := by
    apply Prod.ext
    · have h1 := ConcreteCategory.congr_hom
        (congr_app (lift_fst ((ihom A).map (fst X S)) ((ihom A).map (snd X S))) (op ⦋0⦌)) fg
      exact h1.trans (by
        rw [functorVertex_ihom_map A (X ⊗ S) X (fst X S), lift_fst, Equiv.symm_apply_apply])
    · have h2 := ConcreteCategory.congr_hom
        (congr_app (lift_snd ((ihom A).map (fst X S)) ((ihom A).map (snd X S))) (op ⦋0⦌)) fg
      exact h2.trans (by
        rw [functorVertex_ihom_map A (X ⊗ S) S (snd X S), lift_snd, Equiv.symm_apply_apply])
  have := congrArg ((functorProdIso A X S).hom.app (op ⦋0⦌)) hInv
  rw [show (functorProdIso A X S).hom.app (op ⦋0⦌) ((functorProdIso A X S).inv.app (op ⦋0⦌) fg) =
      ((functorProdIso A X S).inv ≫ (functorProdIso A X S).hom).app (op ⦋0⦌) fg from rfl,
    (functorProdIso A X S).inv_hom_id] at this
  change functorSimplicialSetVertexEquiv A (X ⊗ S) ((functorProdIso A X S).hom.app (op ⦋0⦌) (F, G)) = _
  rw [← this]
  exact Equiv.apply_symm_apply _ _

/-- Canonical isomorphism `P(C; X) ⊗ P(C) ≅ P(C; X ⊗ S)` for a small simplicial set `C`. -/
@[expose] def presheavesProdIso (C : SSet.{u}) (X : SSet.{u + 1}) :
    presheavesWith.{u + 1, u} X C ⊗ presheaves C ≅
      presheavesWith.{u + 1, u} (X ⊗ spaces.{u}) C :=
  functorProdIso ((SSet.uliftFunctor.{u + 1, u}).obj C.op) X spaces.{u}

/-- General induced functor-category tensoring `⊗_A : Fun(A, X) ⊗ Fun(A, S) ⟶ Fun(A, X)`. -/
@[expose] def presheafTensoring (A : SSet.{v}) {X S : SSet.{v}} (t : X ⊗ S ⟶ X) :
    functorSimplicialSet A X ⊗ functorSimplicialSet A S ⟶ functorSimplicialSet A X :=
  (functorProdIso A X S).hom ≫ (ihom A).map t

/-- **HTT Notation 7.3.3.6 (`⊗_C`)**: induced presheaf tensoring
`P(C; X) ⊗ P(C) ≅ P(C; X ⊗ S) ⟶ P(C; X)` for a small simplicial set `C`. -/
@[expose] def presheavesTensoring (C : SSet.{u}) {X : SSet.{u + 1}} (t : X ⊗ spaces.{u} ⟶ X) :
    presheavesWith.{u + 1, u} X C ⊗ presheaves C ⟶ presheavesWith.{u + 1, u} X C :=
  presheafTensoring ((SSet.uliftFunctor.{u + 1, u}).obj C.op) t

/-- Chosen presheaf tensoring `⊗_C` for a geometric morphism `p : X ⟶ spaces`. -/
@[expose] def presheavesTensoring_geometricMorphism (C : SSet.{u}) {X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    presheavesWith.{u + 1, u} X C ⊗ presheaves C ⟶ presheavesWith.{u + 1, u} X C :=
  presheavesTensoring C (tensoringFunctor_geometricMorphism p)

/-- The binary product cone in `Fun(A, X)` exhibiting `F ⊗_A G` as a product of `F` and `f ∘ G`. -/
@[expose] def presheafTensoringProductCone (A : SSet.{v}) {X S : SSet.{v}}
    (c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X)
    (F : (functorSimplicialSet A X) _⦋0⦌) (G : (functorSimplicialSet A S) _⦋0⦌) :
    simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet A X :=
  c ≫ (pre (lift (functorSimplicialSetVertexEquiv A X F)
                 (functorSimplicialSetVertexEquiv A S G))).app X

/-- The binary product cone in `P(C; X)` exhibiting `F ⊗_C G` as a product of `F` and `p^* ∘ G`. -/
@[expose] def presheavesTensoringProductCone (C : SSet.{u}) {X : SSet.{u + 1}}
    (c : simplicialLeftCone binaryProductShape.{u + 1} ⟶
      functorSimplicialSet (X ⊗ spaces.{u}) X)
    (F : (presheavesWith.{u + 1, u} X C) _⦋0⦌) (G : (presheaves C) _⦋0⦌) :
    simplicialLeftCone binaryProductShape.{u + 1} ⟶ presheavesWith.{u + 1, u} X C :=
  presheafTensoringProductCone ((SSet.uliftFunctor.{u + 1, u}).obj C.op) c F G

/-- Evaluation of `presheafTensoringProductCone A c F G` at `a : A _⦋0⦌` is the pointwise
evaluation of `c` at `(F(a), G(a))`. -/
theorem presheafTensoringProductCone_eval (A : SSet.{v}) {X S : SSet.{v}}
    (c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X)
    (F : (functorSimplicialSet A X) _⦋0⦌) (G : (functorSimplicialSet A S) _⦋0⦌)
    (a : A _⦋0⦌) :
    presheafTensoringProductCone A c F G ≫ evalAtVertex a X =
      c ≫ evalAtVertex
        ((functorSimplicialSetVertexEquiv A X F).app (op ⦋0⦌) a,
         (functorSimplicialSetVertexEquiv A S G).app (op ⦋0⦌) a) X := by
  dsimp only [presheafTensoringProductCone, functorSimplicialSet] at c F G ⊢
  rw [Category.assoc, pre_comp_evalAtVertex]
  rfl

/-- **HTT Notation 7.3.3.6 (Presheaf product identification, general)**: `presheafTensoringProductCone`
is a limit cone in `Fun(A, X)`. -/
theorem IsTensoringCone.isLimit_presheafTensoringProductCone (A : SSet.{v}) {X S : SSet.{v}}
    [X.Quasicategory]
    (hprod : ∀ d : binaryProductShape.{v} ⟶ X,
      ∃ c' : simplicialLeftCone binaryProductShape.{v} ⟶ X,
        simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ c' = d ∧ IsLimitDiagram c')
    {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c)
    (F : (functorSimplicialSet A X) _⦋0⦌) (G : (functorSimplicialSet A S) _⦋0⦌) :
    IsLimitDiagram (presheafTensoringProductCone A c F G) := by
  apply isLimitDiagram_functorSimplicialSet_of_pointwise
  intro a
  rw [presheafTensoringProductCone_eval]
  exact hc.isLimit_eval hprod _ _

/-- **HTT Notation 7.3.3.6 (Presheaf product identification for an ∞-topos)**: for every small `C`,
every `F ∈ P(C; X)`, and every `G ∈ P(C)`, `presheavesTensoringProductCone` is a binary product
limit cone in `P(C; X)`. -/
theorem isLimit_presheavesTensoringProductCone_geometricMorphism (C : SSet.{u}) {X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X spaces.{u})
    {c : simplicialLeftCone binaryProductShape.{u + 1} ⟶
      functorSimplicialSet (X ⊗ spaces.{u}) X}
    (hc : IsTensoringCone p.inverseImage c)
    (F : (presheavesWith.{u + 1, u} X C) _⦋0⦌) (G : (presheaves C) _⦋0⦌) :
    IsLimitDiagram (presheavesTensoringProductCone C c F G) := by
  have := p.sourceTopos.quasicategory_ambient
  refine hc.isLimit_presheafTensoringProductCone _ (fun b ↦ ?_) F G
  obtain ⟨c', hc'⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
    p.sourceTopos.admitsFiniteColimits_op binaryProductShape.{u + 1} b
  exact ⟨(simplicialOvercategoryVertexEquiv b c').val,
    (simplicialOvercategoryVertexEquiv b c').property,
    (isInfinityLimit_iff_isLimitDiagram b c').1 hc'⟩

/-- The cone point of `presheafTensoringProductCone A c F G` is literally `F ⊗_A G`. -/
theorem presheafTensoringProductCone_apex (A : SSet.{v}) {X S : SSet.{v}}
    (c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X)
    (F : (functorSimplicialSet A X) _⦋0⦌) (G : (functorSimplicialSet A S) _⦋0⦌) :
    limitConeApex (presheafTensoringProductCone A c F G) =
      (presheafTensoring A (tensoringFunctor c)).app (op ⦋0⦌) (F, G) := by
  dsimp only [limitConeApex, presheafTensoringProductCone, presheafTensoring,
    functorSimplicialSet] at c F G ⊢
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  change ((pre (lift (functorSimplicialSetVertexEquiv A X F)
      (functorSimplicialSetVertexEquiv A S G))).app X).app (op ⦋0⦌) (limitConeApex c) =
    ((ihom A).map (tensoringFunctor c)).app (op ⦋0⦌)
      ((functorProdIso A X S).hom.app (op ⦋0⦌) (F, G))
  have hL : limitConeApex c =
      (functorSimplicialSetVertexEquiv (X ⊗ S) X).symm (tensoringFunctor c) :=
    (Equiv.symm_apply_apply _ _).symm
  have hR : (functorProdIso A X S).hom.app (op ⦋0⦌) (F, G) =
      (functorSimplicialSetVertexEquiv A (X ⊗ S)).symm
        (lift (functorSimplicialSetVertexEquiv A X F) (functorSimplicialSetVertexEquiv A S G)) :=
    (functorSimplicialSetVertexEquiv A (X ⊗ S)).injective (by
      rw [Equiv.apply_symm_apply, functorProdIso_hom_vertex])
  rw [hL, hR, functorVertex_pre, functorVertex_ihom_map]

/-- The left base vertex of `presheafTensoringProductCone A c F G` is `F`. -/
theorem IsTensoringCone.presheafTensoringProductCone_diagram_inl (A : SSet.{v}) {X S : SSet.{v}}
    {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c)
    (F : (functorSimplicialSet A X) _⦋0⦌) (G : (functorSimplicialSet A S) _⦋0⦌) :
    (coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
      simplicialLeftConeDiagram.app binaryProductShape.{v} ≫
      presheafTensoringProductCone A c F G = SSet.const F := by
  dsimp only [presheafTensoringProductCone, functorSimplicialSet] at c hc F G ⊢
  rw [← Category.assoc _ c, hc.diagram_eq, tensorPairDiagram, ← Category.assoc,
    coprod.inl_desc, SSet.const_comp, functorVertex_pre, lift_fst]
  congr 1
  exact Equiv.symm_apply_apply (functorSimplicialSetVertexEquiv A X) F

/-- The right base vertex of `presheafTensoringProductCone A c F G` is `f ∘ G`. -/
theorem IsTensoringCone.presheafTensoringProductCone_diagram_inr (A : SSet.{v}) {X S : SSet.{v}}
    {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c)
    (F : (functorSimplicialSet A X) _⦋0⦌) (G : (functorSimplicialSet A S) _⦋0⦌) :
    (coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
      simplicialLeftConeDiagram.app binaryProductShape.{v} ≫
      presheafTensoringProductCone A c F G = SSet.const (((ihom A).map f).app (op ⦋0⦌) G) := by
  dsimp only [presheafTensoringProductCone, functorSimplicialSet] at c hc F G ⊢
  rw [← Category.assoc _ c, hc.diagram_eq, tensorPairDiagram, ← Category.assoc,
    coprod.inr_desc, SSet.const_comp, functorVertex_pre, lift_snd_assoc]
  congr 1
  have hG : G = (functorSimplicialSetVertexEquiv A S).symm
      (functorSimplicialSetVertexEquiv A S G) := (Equiv.symm_apply_apply _ _).symm
  conv_rhs => rw [hG]
  exact (functorVertex_ihom_map A S X f (functorSimplicialSetVertexEquiv A S G)).symm

private theorem uncurry_ihomProdIso_hom (A X S : SSet.{v}) :
    uncurry (ihomProdIso A X S).hom =
      lift
        (A ◁ fst ((ihom A).obj X) ((ihom A).obj S) ≫ (ihom.ev A).app X)
        (A ◁ snd ((ihom A).obj X) ((ihom A).obj S) ≫ (ihom.ev A).app S) :=
  uncurry_curry _

private theorem ihomProdIso_hom_comp_fst (A X S : SSet.{v}) :
    (ihomProdIso A X S).hom ≫ (ihom A).map (fst X S) =
      fst ((ihom A).obj X) ((ihom A).obj S) := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_ihomProdIso_hom, uncurry_eq]
  exact lift_fst _ _

private theorem ihomProdIso_hom_comp_snd (A X S : SSet.{v}) :
    (ihomProdIso A X S).hom ≫ (ihom A).map (snd X S) =
      snd ((ihom A).obj X) ((ihom A).obj S) := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_ihomProdIso_hom, uncurry_eq]
  exact lift_snd _ _

/-- Functor-level binary product cone in `Fun(Fun(A, X) ⊗ Fun(A, S), Fun(A, X))` whose cone point
is `presheafTensoring A (tensoringFunctor c)`. -/
@[expose] def presheafTensoringCone (A : SSet.{v}) {X S : SSet.{v}}
    (c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X) :
    simplicialLeftCone binaryProductShape.{v} ⟶
      functorSimplicialSet (functorSimplicialSet A X ⊗ functorSimplicialSet A S)
        (functorSimplicialSet A X) :=
  curry (curry (lift
    (lift (fst A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ simplicialLeftCone binaryProductShape.{v}))
      (snd A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ simplicialLeftCone binaryProductShape.{v}) ≫
        fst ((ihom A).obj X ⊗ (ihom A).obj S) (simplicialLeftCone binaryProductShape.{v})) ≫
      uncurry (ihomProdIso A X S).hom)
    (snd A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ simplicialLeftCone binaryProductShape.{v}) ≫
      snd ((ihom A).obj X ⊗ (ihom A).obj S) (simplicialLeftCone binaryProductShape.{v})) ≫
    uncurry (c : simplicialLeftCone binaryProductShape.{v} ⟶ (ihom (X ⊗ S)).obj X)))

theorem presheafTensoringCone_eval (A : SSet.{v}) {X S : SSet.{v}}
    (c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X)
    (F : (functorSimplicialSet A X) _⦋0⦌) (G : (functorSimplicialSet A S) _⦋0⦌) :
    presheafTensoringCone A c ≫ evalAtVertex (F, G) (functorSimplicialSet A X) =
      presheafTensoringProductCone A c F G := by
  let c' : simplicialLeftCone binaryProductShape.{v} ⟶ (ihom (X ⊗ S)).obj X := c
  let fX : A ⟶ X := functorSimplicialSetVertexEquiv A X F
  let fS : A ⟶ S := functorSimplicialSetVertexEquiv A S G
  let F' : ((ihom A).obj X) _⦋0⦌ := F
  let G' : ((ihom A).obj S) _⦋0⦌ := G
  let pFG : ((ihom A).obj X ⊗ (ihom A).obj S) _⦋0⦌ := (F', G')
  change (presheafTensoringCone A c' :
      simplicialLeftCone binaryProductShape.{v} ⟶
        (ihom ((ihom A).obj X ⊗ (ihom A).obj S)).obj ((ihom A).obj X)) ≫
      evalAtVertex pFG ((ihom A).obj X) =
    c' ≫ (pre (lift fX fS)).app X
  dsimp only [presheafTensoringCone]
  apply uncurry_injective
  rw [comp_evalAtVertex, uncurry_curry, uncurry_natural_left, uncurry_curry,
    uncurry_pre_app, ← Category.assoc]
  congr 1

/-- The tensoring functor of `presheafTensoringCone A c` is literally
`presheafTensoring A (tensoringFunctor c)`. -/
theorem tensoringFunctor_presheafTensoringCone (A : SSet.{v}) {X S : SSet.{v}}
    (c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X) :
    tensoringFunctor (presheafTensoringCone A c) = presheafTensoring A (tensoringFunctor c) := by
  let c' : simplicialLeftCone binaryProductShape.{v} ⟶ (ihom (X ⊗ S)).obj X := c
  let pCone : simplicialLeftCone binaryProductShape.{v} ⟶
      (ihom ((ihom A).obj X ⊗ (ihom A).obj S)).obj ((ihom A).obj X) :=
    presheafTensoringCone A c
  let apex : (Δ[0] : SSet.{v}) ⟶ simplicialLeftCone binaryProductShape.{v} :=
    simplicialJoinInl (Δ[0] : SSet.{v}) binaryProductShape.{v}
  have hApp : (apex ≫ pCone).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      SSet.yonedaEquiv (apex ≫ pCone) := by
    have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have h0 := congrArg SSet.yonedaEquiv (congrArg (· ≫ (apex ≫ pCone)) hconst)
    rw [Category.id_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h0
    exact h0
  have h1 := transposeMap_evalAtVertex (A := (Δ[0] : SSet.{v}))
    (B := (ihom A).obj X ⊗ (ihom A).obj S)
    (X := (ihom A).obj X)
    (apex ≫ pCone)
    (stdSimplex.obj₀Equiv.symm 0)
  have hLHS : tensoringFunctor (presheafTensoringCone A c) =
      transposeMap (apex ≫ pCone) ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 0) ((ihom A).obj X) := by
    change functorSimplicialSetVertexEquiv ((ihom A).obj X ⊗ (ihom A).obj S) ((ihom A).obj X)
        (SSet.yonedaEquiv (apex ≫ pCone)) = _
    exact hApp ▸ h1.symm
  have hapex : uncurry (apex ≫ c') = fst (X ⊗ S) Δ[0] ≫ tensoringFunctor c := by
    have h0 : apex ≫ c' =
        SSet.const ((functorSimplicialSetVertexEquiv (X ⊗ S) X).symm (tensoringFunctor c)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      exact (Equiv.symm_apply_apply (functorSimplicialSetVertexEquiv (X ⊗ S) X) _).symm
    rw [h0, uncurry_const_functorVertex]
  change tensoringFunctor (presheafTensoringCone A c) =
    (ihomProdIso A X S).hom ≫ (ihom A).map (tensoringFunctor c)
  rw [hLHS]
  apply uncurry_injective
  rw [transposeMap, comp_evalAtVertex, uncurry_curry, ← Category.assoc,
    uncurry_natural_left, uncurry_natural_left, uncurry_natural_left]
  dsimp only [pCone, presheafTensoringCone]
  rw [uncurry_curry, uncurry_curry, uncurry_natural_right, ← Category.assoc, ← Category.assoc]
  have hMid :
      (A ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        A ◁ (β_ (Δ[0] : SSet.{v}) ((ihom A).obj X ⊗ (ihom A).obj S)).hom) ≫
        (A ◁ (((ihom A).obj X ⊗ (ihom A).obj S) ◁ apex)) ≫
        lift (lift (fst A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ simplicialLeftCone binaryProductShape.{v}))
          (snd A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ simplicialLeftCone binaryProductShape.{v}) ≫
            fst ((ihom A).obj X ⊗ (ihom A).obj S) (simplicialLeftCone binaryProductShape.{v})) ≫
          uncurry (ihomProdIso A X S).hom)
          (snd A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ simplicialLeftCone binaryProductShape.{v}) ≫
            snd ((ihom A).obj X ⊗ (ihom A).obj S) (simplicialLeftCone binaryProductShape.{v})) =
      lift (uncurry (ihomProdIso A X S).hom) (stdSimplex.isTerminalObj₀.from _) ≫
        ((X ⊗ S) ◁ apex) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      rw [whiskerLeft_fst, lift_fst, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        comp_lift]
      have hid : lift
          (((A ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
            A ◁ (β_ (Δ[0] : SSet.{v}) ((ihom A).obj X ⊗ (ihom A).obj S)).hom) ≫
            A ◁ (((ihom A).obj X ⊗ (ihom A).obj S) ◁ apex)) ≫ fst A _)
          (((A ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
            A ◁ (β_ (Δ[0] : SSet.{v}) ((ihom A).obj X ⊗ (ihom A).obj S)).hom) ≫
            A ◁ (((ihom A).obj X ⊗ (ihom A).obj S) ◁ apex)) ≫ snd A _ ≫ fst _ _) =
          𝟙 (A ⊗ ((ihom A).obj X ⊗ (ihom A).obj S)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, Category.id_comp, whiskerLeft_fst]
        · simp only [Category.assoc, lift_snd, Category.id_comp, whiskerLeft_snd_assoc,
            whiskerLeft_fst, braiding_hom_fst, Category.comp_id]
      rw [show (lift _ _ ≫ uncurry (ihomProdIso A X S).hom) =
          𝟙 (A ⊗ ((ihom A).obj X ⊗ (ihom A).obj S)) ≫ uncurry (ihomProdIso A X S).hom from
        congrArg (· ≫ uncurry (ihomProdIso A X S).hom) hid]
      exact Category.id_comp _
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd, whiskerLeft_snd_assoc]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ apex) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [whiskerLeft_comp, Category.assoc _ _ (lift _ _),
    hMid, Category.assoc, ← uncurry_natural_left, hapex, ← Category.assoc, lift_fst]

/-- Functor-level product property for `⊗_A`: `presheafTensoringCone A c` is a tensoring cone for
`(ihom A).map f` in `Fun(Fun(A, X) ⊗ Fun(A, S), Fun(A, X))`. -/
theorem IsTensoringCone.isTensoringCone_presheafTensoringCone (A : SSet.{v}) {X S : SSet.{v}}
    [X.Quasicategory]
    (hprod : ∀ d : binaryProductShape.{v} ⟶ X,
      ∃ c' : simplicialLeftCone binaryProductShape.{v} ⟶ X,
        simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ c' = d ∧ IsLimitDiagram c')
    {f : S ⟶ X}
    {c : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet (X ⊗ S) X}
    (hc : IsTensoringCone f c) :
    IsTensoringCone ((ihom A).map f) (presheafTensoringCone A c) := by
  let : (functorSimplicialSet A X).Quasicategory := functorSimplicialSet_quasicategory A X
  refine ⟨?_, ?_⟩
  · let c' : simplicialLeftCone binaryProductShape.{v} ⟶ (ihom (X ⊗ S)).obj X := c
    let pCone : simplicialLeftCone binaryProductShape.{v} ⟶
        (ihom ((ihom A).obj X ⊗ (ihom A).obj S)).obj ((ihom A).obj X) :=
      presheafTensoringCone A c
    change simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ pCone =
      tensorPairDiagram ((ihom A).map f)
    apply coprod.hom_ext
    · rw [← Category.assoc, tensorPairDiagram, coprod.inl_desc]
      apply uncurry_injective
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_const_functorVertex]
      dsimp only [pCone, presheafTensoringCone]
      rw [uncurry_curry, uncurry_curry]
      have hinl : (coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
          simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ c' =
          SSet.const ((functorSimplicialSetVertexEquiv (X ⊗ S) X).symm (fst X S)) := by
        rw [hc.diagram_eq, tensorPairDiagram, coprod.inl_desc]
      have hfactor :
          (A ◁ (((ihom A).obj X ⊗ (ihom A).obj S) ◁
            ((coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
              simplicialLeftConeDiagram.app binaryProductShape.{v}))) ≫
          lift (lift (fst A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ simplicialLeftCone binaryProductShape.{v}))
            (snd A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ simplicialLeftCone binaryProductShape.{v}) ≫
              fst ((ihom A).obj X ⊗ (ihom A).obj S) (simplicialLeftCone binaryProductShape.{v})) ≫
            uncurry (ihomProdIso A X S).hom)
            (snd A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ simplicialLeftCone binaryProductShape.{v}) ≫
              snd ((ihom A).obj X ⊗ (ihom A).obj S) (simplicialLeftCone binaryProductShape.{v})) ≫
          uncurry c' =
          lift (lift (fst A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ Δ[0]))
            (snd A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ Δ[0]) ≫
              fst ((ihom A).obj X ⊗ (ihom A).obj S) Δ[0]) ≫
            uncurry (ihomProdIso A X S).hom)
            (snd A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ Δ[0]) ≫
              snd ((ihom A).obj X ⊗ (ihom A).obj S) Δ[0]) ≫
          ((X ⊗ S) ◁ ((coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
            simplicialLeftConeDiagram.app binaryProductShape.{v})) ≫ uncurry c' := by
        rw [← Category.assoc, ← Category.assoc]
        congr 1
      rw [hfactor, ← uncurry_natural_left, Category.assoc coprod.inl, hinl,
        uncurry_const_functorVertex, ← Category.assoc, lift_fst, Category.assoc,
        ← uncurry_natural_right, ihomProdIso_hom_comp_fst, uncurry_natural_left, uncurry_eq,
        ← Category.assoc, ← Category.assoc]
      congr 1
    · rw [← Category.assoc, tensorPairDiagram, coprod.inr_desc]
      apply uncurry_injective
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_const_functorVertex]
      dsimp only [pCone, presheafTensoringCone]
      rw [uncurry_curry, uncurry_curry]
      have hinr : (coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
          simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ c' =
          SSet.const ((functorSimplicialSetVertexEquiv (X ⊗ S) X).symm (snd X S ≫ f)) := by
        rw [hc.diagram_eq, tensorPairDiagram, coprod.inr_desc]
      have hfactor :
          (A ◁ (((ihom A).obj X ⊗ (ihom A).obj S) ◁
            ((coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
              simplicialLeftConeDiagram.app binaryProductShape.{v}))) ≫
          lift (lift (fst A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ simplicialLeftCone binaryProductShape.{v}))
            (snd A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ simplicialLeftCone binaryProductShape.{v}) ≫
              fst ((ihom A).obj X ⊗ (ihom A).obj S) (simplicialLeftCone binaryProductShape.{v})) ≫
            uncurry (ihomProdIso A X S).hom)
            (snd A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ simplicialLeftCone binaryProductShape.{v}) ≫
              snd ((ihom A).obj X ⊗ (ihom A).obj S) (simplicialLeftCone binaryProductShape.{v})) ≫
          uncurry c' =
          lift (lift (fst A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ Δ[0]))
            (snd A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ Δ[0]) ≫
              fst ((ihom A).obj X ⊗ (ihom A).obj S) Δ[0]) ≫
            uncurry (ihomProdIso A X S).hom)
            (snd A (((ihom A).obj X ⊗ (ihom A).obj S) ⊗ Δ[0]) ≫
              snd ((ihom A).obj X ⊗ (ihom A).obj S) Δ[0]) ≫
          ((X ⊗ S) ◁ ((coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
            simplicialLeftConeDiagram.app binaryProductShape.{v})) ≫ uncurry c' := by
        rw [← Category.assoc, ← Category.assoc]
        congr 1
      rw [hfactor, ← uncurry_natural_left, Category.assoc coprod.inr, hinr,
        uncurry_const_functorVertex, ← Category.assoc, lift_fst, Category.assoc,
        ← Category.assoc (uncurry (ihomProdIso A X S).hom), ← uncurry_natural_right,
        ihomProdIso_hom_comp_snd, uncurry_natural_left, uncurry_natural_right, uncurry_eq,
        ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1
  · apply isLimitDiagram_functorSimplicialSet_of_pointwise
    rintro ⟨F, G⟩
    rw [presheafTensoringCone_eval]
    exact hc.isLimit_presheafTensoringProductCone A hprod F G

/-- Separate small-colimit preservation in the first variable for `⊗_C` on an ∞-topos `X`. -/
theorem preservesSmallColimits_presheavesTensoringRight_geometricMorphism (C : SSet.{u})
    {X : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X spaces.{u})
    {c : simplicialLeftCone binaryProductShape.{u + 1} ⟶
      functorSimplicialSet (X ⊗ spaces.{u}) X}
    (hc : IsTensoringCone p.inverseImage c) (G : (presheaves C) _⦋0⦌) :
    PreservesSmallColimits.{u} (tensorRight (presheavesTensoring C (tensoringFunctor c)) G) := by
  have := p.sourceTopos.quasicategory_ambient
  let A : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let g : A ⟶ spaces.{u} := functorSimplicialSetVertexEquiv A spaces.{u} G
  let G' : ((ihom A).obj spaces.{u}) _⦋0⦌ := G
  have hG : G' = (functorSimplicialSetVertexEquiv A spaces.{u}).symm g :=
    (Equiv.symm_apply_apply _ G).symm
  intro K _ d hd
  have hcolimX (a : A _⦋0⦌) :
      ∃ c' : simplicialRightCone K ⟶ X,
        simplicialRightConeDiagram.app K ≫ c' =
          (simplicialRightConeDiagram.app K ≫
            (d ≫ tensorRight (presheavesTensoring C (tensoringFunctor c)) G)) ≫
            evalAtVertex a X ∧ IsColimitDiagram c' :=
    p.sourceTopos.admitsSmallColimits _
  refine (isColimitDiagram_functorSimplicialSet_iff _ hcolimX).2 fun a ↦ ?_
  have hd_a : IsColimitDiagram (d ≫ evalAtVertex a X) :=
    (isColimitDiagram_functorSimplicialSet_iff d fun b ↦
      p.sourceTopos.admitsSmallColimits _).1 hd a
  have hEval : (d ≫ tensorRight (presheavesTensoring C (tensoringFunctor c)) G) ≫ evalAtVertex a X =
      (d ≫ evalAtVertex a X) ≫ tensorRight (tensoringFunctor c) (g.app (op ⦋0⦌) a) := by
    let d' : simplicialRightCone K ⟶ (ihom A).obj X := d
    change d' ≫ lift (𝟙 ((ihom A).obj X)) (SSet.const G') ≫
        ((ihomProdIso A X spaces.{u}).hom ≫ (ihom A).map (tensoringFunctor c)) ≫
          evalAtVertex a X =
      (d' ≫ evalAtVertex a X) ≫ lift (𝟙 X) (SSet.const (g.app (op ⦋0⦌) a)) ≫ tensoringFunctor c
    rw [Category.assoc ((ihomProdIso A X spaces.{u}).hom), ihom_map_comp_evalAtVertex,
      ← Category.assoc, ← Category.assoc, ← Category.assoc,
      ← Category.assoc (d' ≫ evalAtVertex a X)]
    refine congrArg (· ≫ tensoringFunctor c) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, ← ihom_map_comp_evalAtVertex,
        ← Category.assoc (ihomProdIso A X spaces.{u}).hom, ihomProdIso_hom_comp_fst,
        ← Category.assoc (lift _ _), lift_fst, Category.id_comp,
        Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, Category.assoc, ← ihom_map_comp_evalAtVertex,
        ← Category.assoc (ihomProdIso A X spaces.{u}).hom, ihomProdIso_hom_comp_snd,
        ← Category.assoc (lift _ _), lift_snd, Category.assoc (d' ≫ _), lift_snd,
        SSet.comp_const, ← Category.assoc d',
        show d' ≫ SSet.const G' = SSet.const G' from SSet.comp_const _ _,
        show SSet.const G' ≫ evalAtVertex a spaces.{u} =
            SSet.const (g.app (op ⦋0⦌) a) from by
          rw [hG, const_functorVertex_comp_evalAtVertex]]
  rw [hEval]
  exact preservesSmallColimits_tensorRight_geometricMorphism p hc _ _ hd_a

/-- Separate small-colimit preservation in the second variable for `⊗_C` on an ∞-topos `X`. -/
theorem preservesSmallColimits_presheavesTensoringLeft_geometricMorphism (C : SSet.{u})
    {X : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X spaces.{u})
    {c : simplicialLeftCone binaryProductShape.{u + 1} ⟶
      functorSimplicialSet (X ⊗ spaces.{u}) X}
    (hc : IsTensoringCone p.inverseImage c) (F : (presheavesWith.{u + 1, u} X C) _⦋0⦌) :
    PreservesSmallColimits.{u} (tensorLeft (presheavesTensoring C (tensoringFunctor c)) F) := by
  have := p.sourceTopos.quasicategory_ambient
  let A : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let fX : A ⟶ X := functorSimplicialSetVertexEquiv A X F
  let F' : ((ihom A).obj X) _⦋0⦌ := F
  have hF : F' = (functorSimplicialSetVertexEquiv A X).symm fX :=
    (Equiv.symm_apply_apply _ F).symm
  intro K _ d hd
  have hcolimX (a : A _⦋0⦌) :
      ∃ c' : simplicialRightCone K ⟶ X,
        simplicialRightConeDiagram.app K ≫ c' =
          (simplicialRightConeDiagram.app K ≫
            (d ≫ tensorLeft (presheavesTensoring C (tensoringFunctor c)) F)) ≫
            evalAtVertex a X ∧ IsColimitDiagram c' :=
    p.sourceTopos.admitsSmallColimits _
  refine (isColimitDiagram_functorSimplicialSet_iff _ hcolimX).2 fun a ↦ ?_
  have hd_a : IsColimitDiagram (d ≫ evalAtVertex a spaces.{u}) :=
    (isColimitDiagram_functorSpaces_iff d).1 hd a
  have hEval : (d ≫ tensorLeft (presheavesTensoring C (tensoringFunctor c)) F) ≫ evalAtVertex a X =
      (d ≫ evalAtVertex a spaces.{u}) ≫ tensorLeft (tensoringFunctor c) (fX.app (op ⦋0⦌) a) := by
    let d' : simplicialRightCone K ⟶ (ihom A).obj spaces.{u} := d
    change d' ≫ lift (SSet.const F') (𝟙 ((ihom A).obj spaces.{u})) ≫
        ((ihomProdIso A X spaces.{u}).hom ≫ (ihom A).map (tensoringFunctor c)) ≫
          evalAtVertex a X =
      (d' ≫ evalAtVertex a spaces.{u}) ≫ lift (SSet.const (fX.app (op ⦋0⦌) a)) (𝟙 spaces.{u}) ≫
        tensoringFunctor c
    rw [Category.assoc ((ihomProdIso A X spaces.{u}).hom), ihom_map_comp_evalAtVertex,
      ← Category.assoc, ← Category.assoc, ← Category.assoc,
      ← Category.assoc (d' ≫ evalAtVertex a spaces.{u})]
    refine congrArg (· ≫ tensoringFunctor c) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, ← ihom_map_comp_evalAtVertex,
        ← Category.assoc (ihomProdIso A X spaces.{u}).hom, ihomProdIso_hom_comp_fst,
        ← Category.assoc (lift _ _), lift_fst, Category.assoc (d' ≫ _), lift_fst,
        SSet.comp_const, ← Category.assoc d',
        show d' ≫ SSet.const F' = SSet.const F' from SSet.comp_const _ _,
        show SSet.const F' ≫ evalAtVertex a X =
            SSet.const (fX.app (op ⦋0⦌) a) from by
          rw [hF, const_functorVertex_comp_evalAtVertex]]
    · rw [Category.assoc, Category.assoc, Category.assoc, ← ihom_map_comp_evalAtVertex,
        ← Category.assoc (ihomProdIso A X spaces.{u}).hom, ihomProdIso_hom_comp_snd,
        ← Category.assoc (lift _ _), lift_snd, Category.id_comp,
        Category.assoc, lift_snd, Category.comp_id]
  rw [hEval]
  exact preservesSmallColimits_tensorLeft_geometricMorphism p hc _ _ hd_a

end

end ToposSpaceTensoring

end HigherToposTheory
