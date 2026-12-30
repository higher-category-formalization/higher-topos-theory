module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.HomotopicCones
public import HigherToposTheory.Chapter5.SiftedSimplicialSets
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.ProductPreservingLocalization
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter5.ColimitConeRetracts
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.SiftedSpaceLimits
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Corepresented functors, coproducts and sifted colimits

Let `c` be a cone in an ∞-category `C`, indexed by a sifted simplicial set. The objects `x` for
which the functor `Map(x, -)` carries `c` to a colimit cone of spaces are stable under the finite
coproducts which exist in `C` (`isColimitDiagram_compactTestCone_coproduct`). This is the content of
[HTT Remark 5.5.8.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=530), April 2017, printed
p. 512.

The functors `Map(x, -)` on the cone form a functor from `Cᵒᵖ` to the ∞-category of space-valued
functors on the cone. It carries a coproduct of `C` to a product, by HTT Proposition 5.1.3.2.
Finite products commute with sifted colimits of spaces, so the cones which are colimit cones are
stable under finite products.

These objects are also stable under retracts (`isColimitDiagram_compactTestCone_of_retract`), for
a cone of any shape.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (exists_edge_of_homotopyCategory_hom oppositeUnderJoinSimplexIso uliftJoinStdIso)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SiftedCorepresentables

private theorem rightCone_vertex_cases {K : SSet.{u}} (v : (simplicialRightCone K) _⦋0⦌) :
    (∃ k, (simplicialRightConeDiagram.app K).app (op ⦋0⦌) k = v) ∨
      SSet.yonedaEquiv (simplicialRightConePoint.app K) = v := by
  rcases simplicialJoin_vertex_mem_range K Δ[0] v with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact Or.inl ⟨w, hw⟩
  · refine Or.inr ?_
    have : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = w :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    exact (congrArg SSet.yonedaEquiv (Category.id_comp (simplicialJoinInr K Δ[0])).symm).trans
      ((SSet.yonedaEquiv_comp _ _).trans ((congrArg _ this).trans hw))

private theorem nonempty_iso_iff {K X : SSet.{u}} (a b : ((ihom K).obj X) _⦋0⦌) :
    Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk b) ↔
      AreHomotopic ((functionSpaceVertexEquiv K X).symm a)
        ((functionSpaceVertexEquiv K X).symm b) := by
  rw [areHomotopic_iff_nonempty_iso, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

section Extension

variable (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I]

/-- The functor which extends a small diagram of spaces to a colimit cone. -/
private def colimitExtension :
    (ihom I).obj spaces.{u} ⟶ (ihom (simplicialRightCone I)).obj spaces.{u} :=
  transposeFamily (spaceColimitCone I)

private theorem colimitExtension_restrict :
    colimitExtension I ≫ (pre (simplicialRightConeDiagram.app I)).app spaces.{u} = 𝟙 _ := by
  rw [colimitExtension, ← transposeFamily_pre, spaceColimitCone_base]
  exact transposeFamily_twice _

private theorem colimitExtension_base (k : I _⦋0⦌) :
    colimitExtension I ≫ evalAtVertex ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) k)
      spaces.{u} = evalAtVertex k spaces.{u} := by
  rw [← evalAtVertex_pre, ← Category.assoc, colimitExtension_restrict, Category.id_comp]

private theorem colimitExtension_apex :
    colimitExtension I ≫ evalAtVertex (SSet.yonedaEquiv (simplicialRightConePoint.app I))
      spaces.{u} = spaceColimitFunctor I := by
  rw [colimitExtension, transposeFamily_apply, ← SSet.yonedaEquiv_comp]
  rfl

private theorem colimitExtension_vertex (b : I ⟶ spaces.{u}) :
    ∃ q : simplicialRightCone I ⟶ spaces.{u}, IsColimitDiagram q ∧
      simplicialRightConeDiagram.app I ≫ q = b ∧
        (colimitExtension I).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ b) =
          functionSpaceVertexEquiv _ _ q := by
  obtain ⟨h₁, h₂, -⟩ := spaceColimitFunctor_vertex b
  refine ⟨_, h₂, h₁, ?_⟩
  apply (functionSpaceVertexEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, ← transposeFamily_apply, colimitExtension, transposeFamily_twice]

end Extension

private abbrev U := SSet.uliftFunctor.{u + 1, u}

private theorem isLimitDiagram_pre {J A B : SSet.{u + 1}} (i : A ⟶ B)
    {t : simplicialLeftCone J ⟶ (ihom B).obj spaces.{u}}
    (ht : ∀ b, IsLimitDiagram (t ≫ evalAtVertex b spaces.{u})) :
    IsLimitDiagram (t ≫ (pre i).app spaces.{u}) :=
  isLimitDiagram_functor_of_pointwise _ fun a ↦ by
    rw [Category.assoc, evalAtVertex_pre]
    exact ht _

/-- Finite products of spaces commute with colimits of a sifted shape, for cones on a set in any
of its presentations. -/
private theorem isLimitDiagram_spaceColimitFunctor {I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] (hI : IsSifted I) {J : SSet.{u + 1}} {A : Type (u + 1)} [Finite A]
    (e : J ≅ nerve (Discrete A)) {t : simplicialLeftCone J ⟶ (ihom I).obj spaces.{u}}
    (ht : IsLimitDiagram t) : IsLimitDiagram (t ≫ spaceColimitFunctor I) := by
  have h₁ := (isLimitDiagram_iff_of_iso e.symm t).1 ht
  have h₂ := isProductDiagram_spaceColimitFunctor_of_sifted hI.nonempty hI.isCofinal_diag _ h₁
  refine (isLimitDiagram_iff_of_iso e.symm _).2 ?_
  rwa [← Category.assoc]

/-- In the ∞-category of cones of spaces of a sifted shape, the colimit cones are stable under
finite products. -/
private theorem isColimitDiagram_of_product {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (hI : IsSifted I) {J : SSet.{u + 1}} {A : Type (u + 1)} [Finite A]
    (e : J ≅ nerve (Discrete A))
    {t : simplicialLeftCone J ⟶ (ihom (simplicialRightCone I)).obj spaces.{u}}
    (ht : ∀ b, IsLimitDiagram (t ≫ evalAtVertex b spaces.{u}))
    (hj : ∀ j, IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm
      ((simplicialLeftConeDiagram.app J ≫ t).app (op ⦋0⦌) j)))
    (x : (simplicialLeftCone J) _⦋0⦌) :
    IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm (t.app (op ⦋0⦌) x)) := by
  let ρ := (pre (simplicialRightConeDiagram.app I)).app spaces.{u}
  let t' := t ≫ ρ ≫ colimitExtension I
  have hρ : IsLimitDiagram (t ≫ ρ) := isLimitDiagram_pre _ ht
  have h : IsLimitDiagram t := isLimitDiagram_functor_of_pointwise _ ht
  have h' : IsLimitDiagram t' := isLimitDiagram_functor_of_pointwise _ fun b ↦ by
    rcases rightCone_vertex_cases b with ⟨k, rfl⟩ | rfl
    · have he : ρ ≫ colimitExtension I ≫ evalAtVertex
          ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) k) spaces.{u} =
            evalAtVertex _ spaces.{u} :=
        (congrArg (ρ ≫ ·) (colimitExtension_base I k)).trans (evalAtVertex_pre _ _)
      exact (congrArg (fun f ↦ IsLimitDiagram (t ≫ f)) he).mpr (ht _)
    · change IsLimitDiagram (t ≫ ρ ≫ colimitExtension I ≫ evalAtVertex _ spaces.{u})
      rw [colimitExtension_apex, ← Category.assoc]
      exact isLimitDiagram_spaceColimitFunctor hI e hρ
  -- The value of `t'` at a vertex is a colimit cone with the same base as the value of `t`.
  have hv (y) : ∃ q : simplicialRightCone I ⟶ spaces.{u}, IsColimitDiagram q ∧
      simplicialRightConeDiagram.app I ≫ q = simplicialRightConeDiagram.app I ≫
        (functionSpaceVertexEquiv _ _).symm (t.app (op ⦋0⦌) y) ∧
        t'.app (op ⦋0⦌) y = functionSpaceVertexEquiv _ _ q := by
    obtain ⟨f, hf⟩ := (functionSpaceVertexEquiv _ _).surjective (t.app (op ⦋0⦌) y)
    obtain ⟨q, hq, hqb, hqe⟩ := colimitExtension_vertex I (simplicialRightConeDiagram.app I ≫ f)
    refine ⟨q, hq, by rw [hqb, ← hf, Equiv.symm_apply_apply], ?_⟩
    rw [← hqe, ← functionSpaceVertexEquiv_pre, hf]
    rfl
  let : ((ihom (simplicialRightCone I)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hiso (y) (hy : IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm
      (t.app (op ⦋0⦌) y))) : Nonempty (HomotopyCategory.mk (t.app (op ⦋0⦌) y) ≅
        HomotopyCategory.mk (t'.app (op ⦋0⦌) y)) := by
    obtain ⟨q, hq, hqb, hqe⟩ := hv y
    refine (nonempty_iso_iff (X := spaces.{u}) _ _).2 ?_
    rw [hqe, Equiv.symm_apply_apply]
    exact hy.areHomotopic hq (hqb ▸ AreHomotopic.refl _)
  have hb : AreHomotopic (simplicialLeftConeDiagram.app J ≫ t)
      (simplicialLeftConeDiagram.app J ≫ t') := by
    have := (areHomotopic_of_discrete (f := e.inv ≫ simplicialLeftConeDiagram.app J ≫ t)
      (g := e.inv ≫ simplicialLeftConeDiagram.app J ≫ t') fun a ↦ hiso _ (hj _)).comp_left e.hom
    rwa [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc] at this
  obtain ⟨i⟩ := (h.areHomotopic h' hb).nonempty_vertex_iso x
  obtain ⟨q, hq, -, hqe⟩ := hv x
  have hx := (nonempty_iso_iff (X := spaces.{u}) _ _).1 ⟨i⟩
  rw [hqe, Equiv.symm_apply_apply] at hx
  exact (isColimitDiagram_iff_of_areHomotopic hx).2 hq

/-- The lift of a constant simplicial set on a finite set is of the same kind. -/
private theorem exists_iso_discrete (A : Type u) [Finite A] :
    ∃ (T : Type (u + 1)) (_ : Finite T),
      Nonempty (U.obj (nerve (Discrete A)).op ≅ nerve (Discrete T)) := by
  let Y := U.{u}.obj (nerve (Discrete A))
  have hY : ProductPreservingLocalization.IsConstant Y := fun n s ↦
    ULift.ext (ProductPreservingLocalization.isConstant_nerve_discrete A n s.down)
  have := ProductPreservingLocalization.isIso_discreteDiagram hY (X := id) Function.bijective_id
  have hf : Finite (Y _⦋0⦌) := by
    have : Finite ((nerve (Discrete A)) _⦋0⦌) :=
      Finite.of_injective (fun v ↦ (v.obj 0).as) fun v w h ↦ by
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
        exact Discrete.ext h
    exact inferInstanceAs (Finite (ULift _))
  exact ⟨_, hf, ⟨U.mapIso (discreteNerveOpIso A) ≪≫
    (asIso (discreteDiagram (id : Y _⦋0⦌ → Y _⦋0⦌))).symm⟩⟩

private theorem isSifted_ulift {K : SSet.{u}} (hK : IsSifted K) : IsSifted (U.obj K) where
  nonempty := let ⟨x⟩ := hK.nonempty; ⟨ULift.up x⟩
  isCofinal_diag := by
    let φ : U.obj (K ⊗ K) ⟶ U.obj K ⊗ U.obj K := lift (U.map (fst K K)) (U.map (snd K K))
    have (n : SimplexCategoryᵒᵖ) : IsIso (φ.app n) := (isIso_iff_bijective _).2
      ⟨fun x y h ↦ ULift.ext (Prod.ext (congrArg (fun z ↦ z.1.down) h)
        (congrArg (fun z ↦ z.2.down) h)), fun y ↦ ⟨ULift.up (y.1.down, y.2.down), rfl⟩⟩
    have : IsIso φ := NatIso.isIso_of_isIso_app φ
    have hφ : U.map (lift (𝟙 K) (𝟙 K)) ≫ φ = lift (𝟙 (U.obj K)) (𝟙 (U.obj K)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, ← U.map_comp, lift_fst, U.map_id]
      · rw [Category.assoc, lift_snd, lift_snd, ← U.map_comp, lift_snd, U.map_id]
    rw [← hφ]
    exact ((isCofinal_cofinalLift_iff.{u, u + 1} (lift (𝟙 K) (𝟙 K))).2 hK.isCofinal_diag).comp
      (isCofinal_of_isIso φ)

/-- The lift of a cone, in the form used by `compactTestCone`. -/
private abbrev liftedCone {K C : SSet.{u}} (c : simplicialRightCone K ⟶ C) :
    simplicialRightCone (U.obj K) ⟶ U.obj C :=
  (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ U.map c

/-- The functor which carries an object `x` to the cone `Map(x, c)` of spaces. -/
private def testConeFamily {K C : SSet.{u}} (c : simplicialRightCone K ⟶ C) :
    U.obj C.op ⟶ (ihom (simplicialRightCone (U.obj K))).obj spaces.{u} :=
  covariantYonedaFamily C ≫ (pre (liftedCone c)).app spaces.{u}

private theorem testConeFamily_vertex {K C : SSet.{u}} (c : simplicialRightCone K ⟶ C)
    (x : C _⦋0⦌) : (testConeFamily c).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm x)) =
      functionSpaceVertexEquiv _ _ (compactTestCone x c) := by
  change ((pre (liftedCone c)).app spaces.{u}).app (op ⦋0⦌)
    ((covariantYonedaFamily C).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm x))) = _
  rw [covariantYonedaFamily_vertex, functionSpaceVertexEquiv_pre]
  rfl

private theorem testConeFamily_colimit_iff {K C : SSet.{u}} (c : simplicialRightCone K ⟶ C)
    {v : (U.obj C.op) _⦋0⦌} {x : C _⦋0⦌} (hv : v = ULift.up (opObjEquiv.symm x)) :
    IsColimitDiagram ((functionSpaceVertexEquiv (simplicialRightCone (U.obj K)) spaces.{u}).symm
      ((testConeFamily c).app (op ⦋0⦌) v)) ↔ IsColimitDiagram (compactTestCone x c) := by
  subst hv
  rw [testConeFamily_vertex, Equiv.symm_apply_apply]

private theorem isLimitDiagram_testConeFamily {K C : SSet.{u}} [C.Quasicategory]
    (c : simplicialRightCone K ⟶ C) {J : SSet.{u + 1}} {p : simplicialLeftCone J ⟶ U.obj C.op}
    (hp : IsLimitDiagram p) (b) :
    IsLimitDiagram ((p ≫ testConeFamily c) ≫ evalAtVertex b spaces.{u}) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  rw [testConeFamily, covariantYonedaFamily]
  simp only [Category.assoc, evalAtVertex_pre]
  exact isLimitDiagram_printedYoneda_evaluation p hp _

/-- The opposite of a cone in `C`, in the lift of `Cᵒᵖ`. -/
private def oppositeCone {N C : SSet.{u}} (q : simplicialRightCone N ⟶ C) :
    simplicialLeftCone (U.obj N.op) ⟶ U.obj C.op :=
  (printedYonedaLiftedConeIso N.op).inv ≫ U.map (oppositeCoconeDiagram q)

private theorem isLimitDiagram_oppositeCone {N C : SSet.{u}} {q : simplicialRightCone N ⟶ C}
    (hq : IsColimitDiagram q) : IsLimitDiagram (oppositeCone q) :=
  isLimitDiagram_printedYonedaLiftedCone _ ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 hq)

private theorem oppositeCone_base {N C : SSet.{u}} (q : simplicialRightCone N ⟶ C)
    (j : (U.obj N.op) _⦋0⦌) :
    (simplicialLeftConeDiagram.app (U.obj N.op) ≫ oppositeCone q).app (op ⦋0⦌) j =
      ULift.up (opObjEquiv.symm ((simplicialRightConeDiagram.app N ≫ q).app (op ⦋0⦌)
        (opObjEquiv j.down))) := by
  have hb : simplicialLeftConeDiagram.app (U.obj N.op) ≫ oppositeCone q =
      U.map (opFunctor.map (simplicialRightConeDiagram.app N ≫ q)) := by
    have h₁ := printedYonedaLiftedConeIso_diagram N.op
    refine ((reassoc_of% h₁) (U.map (oppositeCoconeDiagram q))).trans
      ((U.map_comp _ _).symm.trans ?_)
    exact congrArg U.map (oppositeCoconeDiagram_restrict q)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hb (op ⦋0⦌)) j

private theorem exists_oppositeCone_apex {N C : SSet.{u}} (q : simplicialRightCone N ⟶ C) :
    ∃ x, (oppositeCone q).app (op ⦋0⦌) x = ULift.up (opObjEquiv.symm (colimitConeApex q)) := by
  let v := SSet.yonedaEquiv (simplicialRightConePoint.app N)
  let δ := oppositeUnderJoinSimplexIso N ⦋0⦌
  let ε := printedYonedaLiftedConeIso N.op
  have hv : q.app (op ⦋0⦌) v = colimitConeApex q := (SSet.yonedaEquiv_comp _ q).symm
  refine ⟨ε.hom.app (op ⦋0⦌) (ULift.up (δ.hom.app (op ⦋0⦌) (opObjEquiv.symm v))), ?_⟩
  refine (congrArg ((U.map (oppositeCoconeDiagram q)).app (op ⦋0⦌))
    (Iso.hom_inv_id_app_apply ε (op ⦋0⦌) _)).trans (ULift.ext ?_)
  exact (congrArg ((opFunctor.map q).app (op ⦋0⦌)) (Iso.hom_inv_id_app_apply δ (op ⦋0⦌) _)).trans
    (congrArg opObjEquiv.symm hv)

end SiftedCorepresentables

open SiftedCorepresentables

/-- Let `c` be a cone in an ∞-category `C`, indexed by a sifted simplicial set. If the functors
corepresented by finitely many objects carry `c` to a colimit cone of spaces, then so does the
functor corepresented by their coproduct. -/
theorem isColimitDiagram_compactTestCone_coproduct {C K : SSet.{u}} [C.Quasicategory]
    (hK : IsSifted K) (c : simplicialRightCone K ⟶ C) {A : Type u} [Finite A]
    {q : simplicialRightCone (nerve (Discrete A)) ⟶ C} (hq : IsCoproductDiagram q)
    (h : ∀ a, IsColimitDiagram
      (compactTestCone ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) a) c)) :
    IsColimitDiagram (compactTestCone (colimitConeApex q) c) := by
  obtain ⟨T, _, ⟨e⟩⟩ := exists_iso_discrete A
  have : FunctorToTypes.Small.{u} (U.obj K) := IndAmbient.small_lift.{u, u + 1, u} K
  obtain ⟨x, hx⟩ := exists_oppositeCone_apex q
  have key := isColimitDiagram_of_product (isSifted_ulift hK) e
    (isLimitDiagram_testConeFamily c (isLimitDiagram_oppositeCone hq))
      (fun j ↦ (testConeFamily_colimit_iff c (oppositeCone_base q j)).2 (h _)) x
  exact (testConeFamily_colimit_iff c hx).1 key

/-- If the functor corepresented by `y` carries a cone to a colimit cone of spaces, then so does the
functor corepresented by a retract of `y`. -/
theorem isColimitDiagram_compactTestCone_of_retract {K C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (h : Retract (HomotopyCategory.mk x) (HomotopyCategory.mk y))
    {c : simplicialRightCone K ⟶ C} (hy : IsColimitDiagram (compactTestCone y c)) :
    IsColimitDiagram (compactTestCone x c) := by
  obtain ⟨(i : C.Edge x y), hi⟩ := exists_edge_of_homotopyCategory_hom h.i
  obtain ⟨(r : C.Edge y x), hr⟩ := exists_edge_of_homotopyCategory_hom h.r
  have hComp : HomotopyCategory.homMk i ≫ HomotopyCategory.homMk r =
      HomotopyCategory.homMk (Edge.id x) :=
    (congrArg₂ (· ≫ ·) hi hr).trans (h.retract.trans (HomotopyCategory.homMk_id x).symm)
  obtain ⟨t⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hComp
  let f := testConeFamily c
  let up {z w : C.op _⦋0⦌} (e : C.op.Edge z w) : (U.obj C.op).Edge (ULift.up z) (ULift.up w) :=
    Edge.mk (ULift.up e.edge) (ULift.ext e.src_eq) (ULift.ext e.tgt_eq)
  let t' : Edge.CompStruct (up (opEdge r)) (up (opEdge i)) (up (opEdge (Edge.id x))) :=
    ⟨ULift.up (opTriangle t).simplex, ULift.ext (opTriangle t).d₂,
      ULift.ext (opTriangle t).d₀, ULift.ext (opTriangle t).d₁⟩
  have hid : up (opEdge (Edge.id x)) =
      Edge.id (X := U.obj C.op) (ULift.up (opObjEquiv.symm x)) := by
    rw [opEdge_id]
    exact Edge.ext rfl
  have hret := HomotopyCategory.homMk_comp_homMk (t'.map f)
  rw [hid, Edge.map_id, HomotopyCategory.homMk_id] at hret
  have ht : Nonempty (Retract
      (HomotopyCategory.mk (f.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm x))))
      (HomotopyCategory.mk (f.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm y))))) :=
    ⟨⟨HomotopyCategory.homMk ((up (opEdge r)).map f),
      HomotopyCategory.homMk ((up (opEdge i)).map f), hret⟩⟩
  rw [testConeFamily_vertex, testConeFamily_vertex] at ht
  exact isColimitDiagram_of_functorRetract ht hy

/-- Whether the functor corepresented by `x` carries a cone to a colimit cone of spaces depends only
on the cone up to homotopy. -/
theorem isColimitDiagram_compactTestCone_iff_of_areHomotopic {K C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) {c c' : simplicialRightCone K ⟶ C} (h : AreHomotopic c c') :
    IsColimitDiagram (compactTestCone x c) ↔ IsColimitDiagram (compactTestCone x c') := by
  let : (U.obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  exact isColimitDiagram_iff_of_areHomotopic
    ((h.uliftFunctor_map.{u, u + 1}.comp_right (printedCovariantYonedaRestriction x)).comp_left
      (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv)

end

end HigherToposTheory
