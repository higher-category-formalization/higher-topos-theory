module

public import HigherToposTheory.Chapter6.DisjointCoproductPullback
public import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.ColimitTransformations
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter2.CartesianVerticalCancellation
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import all LeanFormalizations.Quasicategories.CategoricalAnodyneSequential

/-!
# Truncated morphisms and coproducts

[HTT Lemma 6.4.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=668)
(April 2017, printed p. 650). Disjointness makes the off-diagonal
intersections initial and the original summand squares Cartesian.
Universality then assembles the pointwise self-pullbacks into a coproduct
and the pointwise diagonals into the diagonal of the coproduct arrow.
-/

public section

universe u

open CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod CartesianMonoidalCategory

namespace HigherToposTheory.TruncatedCoproductMorphisms

open DisjointCoproductPullback MonomorphismCriteria

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {I : Type u} {C : SSet.{u}}

/-- The shape of a small discrete family with its coproduct apex. -/
abbrev CoproductShape (I : Type u) := simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u})

/-- The original diagram of arrows and its coproduct arrow. -/
abbrev CoproductArrow (I : Type u) (C : SSet.{u}) :=
  CoproductShape I ⟶ (ihom (Δ[1] : SSet.{u})).obj C

/-- The literal vertex in the original arrow diagram corresponding to a summand. -/
@[expose] def summandVertex (q : CoproductArrow I C) (i : I) : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ :=
  SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ summand q i)

/-- The literal coproduct arrow, at the cone point. -/
@[expose] def apexVertex (q : CoproductArrow I C) : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ q)

private theorem summandVertex_eq (q : CoproductArrow I C) (i : I) :
    summandVertex q i = ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌))
      (nerveVertex (Discrete.mk i)) := by
  rw [summandVertex, summand_source, SSet.yonedaEquiv_comp]
  rfl

/-- The original apex arrow is an equivalence when every summand is an
equivalence and both original cocones are colimits. -/
theorem isIso_apexVertex [C.Quasicategory] (q : CoproductArrow I C)
    (h₀ : IsColimitDiagram (q ≫ arrowEndpoint C 0))
    (h₁ : IsColimitDiagram (q ≫ arrowEndpoint C 1))
    (h : ∀ i, IsIso (SSet.HomotopyCategory.homMk (arrowVertexEdge (summandVertex q i)))) :
    IsIso (SSet.HomotopyCategory.homMk (arrowVertexEdge (apexVertex q))) := by
  apply isIso_apex_of_isColimitDiagram q h₀ h₁
  intro k
  obtain ⟨⟨i⟩, rfl⟩ := nerveVertex_surjective k
  exact (summandVertex_eq q i) ▸ h i

/-! ### Pointwise Cartesian lifts of transformations -/

open scoped MonoidalCategory in
private theorem transpose_postcomp {A B E S : SSet.{u}}
    (g : A ⟶ (ihom B).obj E) (p : E ⟶ S) :
    SSet.transposeCylinder (g ≫ (ihom B).map p) =
      SSet.transposeCylinder g ≫ (ihom A).map p := by
  apply uncurry_injective
  dsimp only [SSet.transposeCylinder]
  rw [uncurry_curry, uncurry_natural_right, uncurry_natural_right, uncurry_curry, Category.assoc]

private def diagramPoint {A E : SSet.{u}} (f : A ⟶ E) :
    (Δ[0] : SSet.{u}) ⟶ (ihom A).obj E :=
  curry (CartesianMonoidalCategory.fst A Δ[0] ≫ f)

private theorem transpose_at_face {A E : SSet.{u}} (g : A ⟶ (ihom (Δ[1] : SSet.{u})).obj E)
    (i : Fin 2) :
    stdSimplex.δ i ≫ SSet.transposeCylinder g =
      diagramPoint (g ≫ arrowEndpoint E (1 - i)) := by
  apply uncurry_injective
  rw [uncurry_natural_left, SSet.transposeCylinder, uncurry_curry, diagramPoint, uncurry_curry]
  have he := curry_arrowEndpoint (X := E) (1 - i) (uncurry g)
  rw [curry_uncurry] at he
  rw [he, ← Category.assoc]
  have hg : (A ◁ stdSimplex.δ i) ≫ (β_ A (Δ[1] : SSet.{u})).hom =
      CartesianMonoidalCategory.fst A Δ[0] ≫ leftCylinderEndpoint (1 - i) A := by
    apply CartesianMonoidalCategory.hom_ext
    · fin_cases i <;>
        simp [leftCylinderEndpoint, Category.assoc, stdSimplex.δ_zero_eq_const,
          stdSimplex.δ_one_eq_const]
    · simp [leftCylinderEndpoint, Category.assoc]
  rw [hg, Category.assoc]

private theorem transpose_at_vertex {A E : SSet.{u}}
    (g : A ⟶ (ihom (Δ[1] : SSet.{u})).obj E) (x : A _⦋0⦌) :
    SSet.transposeCylinder g ≫ evalAtVertex x E =
      arrowVertexEquiv E (g.app (op ⦋0⦌) x) := by
  rw [comp_evalAtVertex, SSet.transposeCylinder, uncurry_curry,
    CartesianMonoidalCategory.lift_braiding_hom_assoc]
  have hx : SSet.yonedaEquiv ((SSet.const x : Δ[0] ⟶ A) ≫ g) = g.app (op ⦋0⦌) x := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have he : (SSet.const x : Δ[0] ⟶ A) ≫ g =
      curry (((Δ[1] : SSet.{u}) ◁ SSet.const x) ≫ uncurry g) := by
    rw [curry_natural_left, curry_uncurry]
  rw [← hx, he, arrowVertexEquiv_yonedaEquiv_curry, ← Category.assoc]
  have h : lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫
      ((Δ[1] : SSet.{u}) ◁ (SSet.const x : Δ[0] ⟶ A)) = lift (𝟙 _) (SSet.const x) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  rw [h]

private theorem isCartesian_component_of_transformationLift {A E S : SSet.{u}}
    {p : E ⟶ S} (hp : IsCartesianFibration p)
    (g : A ⟶ (ihom (Δ[1] : SSet.{u})).obj E)
    (hg : IsCartesianEdge ((ihom A).map p) (SSet.transposeCylinder g)) (x : A _⦋0⦌) :
    IsCartesianEdge p (arrowVertexEquiv E (g.app (op ⦋0⦌) x)) := by
  rw [← transpose_at_vertex]
  exact (isCartesianEdge_ihom_map_iff hp A _).1 hg x

private theorem diagramPoint_injective {A E : SSet.{u}} :
    Function.Injective (diagramPoint (A := A) (E := E)) := by
  intro a b h
  have h' := congrArg uncurry h
  simp only [diagramPoint, uncurry_curry] at h'
  have hh := congrArg (lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫ ·) h'
  simpa only [← Category.assoc, lift_fst, Category.id_comp] using hh

private theorem diagramPoint_postcomp {A E S : SSet.{u}} (q : A ⟶ E) (p : E ⟶ S) :
    diagramPoint q ≫ (ihom A).map p = diagramPoint (q ≫ p) := by
  apply uncurry_injective
  rw [uncurry_natural_right, diagramPoint, diagramPoint, uncurry_curry, uncurry_curry,
    Category.assoc]

/-- Lift a transformation of diagrams against a Cartesian fibration with
the actual target diagram fixed. Each component of the lift is Cartesian. -/
private theorem exists_pointwiseCartesianLift {A E S : SSet.{u}}
    {p : E ⟶ S} (hp : IsCartesianFibration p)
    (t : A ⟶ E) (b : A ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
    (ht : t ≫ p = b ≫ arrowEndpoint S 1) :
    ∃ g : A ⟶ (ihom (Δ[1] : SSet.{u})).obj E,
      g ≫ (ihom (Δ[1] : SSet.{u})).map p = b ∧ g ≫ arrowEndpoint E 1 = t ∧
        ∀ x : A _⦋0⦌, IsCartesianEdge p (arrowVertexEquiv E (g.app (op ⦋0⦌) x)) := by
  have ht' : diagramPoint t ≫ (ihom A).map p = stdSimplex.δ 0 ≫ SSet.transposeCylinder b := by
    rw [diagramPoint_postcomp, ht, transpose_at_face]
    rfl
  obtain ⟨c, hc₀, hc₁, hc⟩ :=
    (isCartesianFibration_ihom_map hp A).2 (SSet.transposeCylinder b) (diagramPoint t) ht'
  let g := SSet.transposeCylinder c
  refine ⟨g, ?_, ?_, fun x ↦ ?_⟩
  · have h : c ≫ (ihom A).map p = SSet.transposeCylinder b := hc₁
    rw [← SSet.transposeCylinder_twice b, ← h, transpose_postcomp]
  · have h := transpose_at_face g (0 : Fin 2)
    change stdSimplex.δ 0 ≫ SSet.transposeCylinder (SSet.transposeCylinder c) = _ at h
    rw [SSet.transposeCylinder_twice, hc₀] at h
    exact diagramPoint_injective h.symm
  · apply isCartesian_component_of_transformationLift hp g _ x
    change IsCartesianEdge _ (SSet.transposeCylinder (SSet.transposeCylinder c))
    rw [SSet.transposeCylinder_twice]
    exact hc

private abbrev Interval := (Δ[1] : SSet.{u})

/-- Read a cube as a square whose objects are the vertical arrows. The
coordinates in the original cube are the component, transform and leg. -/
private def cubeColumns (g : Interval ⟶ (ihom Interval).obj ((ihom Interval).obj C)) :
    Interval ⊗ Interval ⟶ (ihom Interval).obj C :=
  curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ uncurry (uncurry g))

private theorem cubeColumns_vertical (g : Interval ⟶ (ihom Interval).obj ((ihom Interval).obj C))
    (i : Fin 2) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ cubeColumns g =
      g ≫ (ihom Interval).map (arrowEndpoint C i) := by
  apply uncurry_injective
  rw [uncurry_natural_left, cubeColumns, uncurry_curry, uncurry_natural_right]
  have he := curry_arrowEndpoint (X := C) i (uncurry (uncurry g))
  rw [curry_uncurry] at he
  rw [he, ← Category.assoc]
  congr 1

private theorem cubeColumns_horizontal (g : Interval ⟶ (ihom Interval).obj ((ihom Interval).obj C))
    (i : Fin 2) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ cubeColumns g =
      arrowTranspose (arrowVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ (1 - i) ≫ g))) := by
  apply uncurry_injective
  rw [uncurry_natural_left, cubeColumns, uncurry_curry, arrowTranspose, uncurry_curry,
    arrowVertexEquiv_δ_comp, ← Category.assoc, uncurry_natural_left,
    ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
      fin_cases i <;> rfl

private theorem three_faces [C.Quasicategory] (hp : IsCartesianFibration (arrowEndpoint C 1))
    (g : Interval ⟶ (ihom Interval).obj ((ihom Interval).obj C))
    (h₀ : IsCartesianEdge (arrowEndpoint C 1)
      (arrowVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g))))
    (h₁ : IsCartesianEdge (arrowEndpoint C 1)
      (arrowVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g))))
    (hT : IsCartesianEdge (arrowEndpoint C 1) (g ≫ (ihom Interval).map (arrowEndpoint C 1))) :
    IsCartesianEdge (arrowEndpoint C 1) (g ≫ (ihom Interval).map (arrowEndpoint C 0)) := by
  have hU : IsCartesianEdge (arrowEndpoint C 1) (upperSide ≫ cubeColumns g) := by
    rw [upperSide, cubeColumns_horizontal]
    exact (isCartesianEdge_arrowTranspose_iff _).2 h₀
  have hB : IsCartesianEdge (arrowEndpoint C 1) (bottomSide ≫ cubeColumns g) := by
    rw [bottomSide, cubeColumns_horizontal]
    exact (isCartesianEdge_arrowTranspose_iff _).2 h₁
  have hR : IsCartesianEdge (arrowEndpoint C 1) (rightSide ≫ cubeColumns g) := by
    rwa [rightSide, cubeColumns_vertical]
  have hL := hp.isCartesianEdge_first_iff_long (squareTriangle 0 ≫ cubeColumns g) (by
    rw [← Category.assoc, squareTriangle_last_zero]
    exact hB)
  have hD := hp.isCartesianEdge_first_iff_long (squareTriangle 1 ≫ cubeColumns g) (by
    rw [← Category.assoc, squareTriangle_last_one]
    exact hR)
  rw [← Category.assoc, squareTriangle_first_one] at hD
  rw [← Category.assoc, squareTriangle_first_zero] at hL
  have h := hL.2 (by
    have h := hD.1 hU
    rw [← Category.assoc, triangle_diagonal] at h ⊢
    exact h)
  simpa only [leftSide, cubeColumns_vertical] using h

/-! ### Pullback squares of the original inclusions -/

private theorem cartesianTransformation_of_summands [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1)) (g : CoproductArrow I C) (i₀ : I)
    (h : ∀ i, IsCartesianEdge (arrowEndpoint C 1) (summand g i)) :
    IsCartesianTransformation g := by
  let P := cartesianEdgeSubcomplex (arrowEndpoint C 1)
  have hRange (i : I) : Subcomplex.range (summand g i) ≤ P :=
    range_le_cartesianEdgeSubcomplex (summand g i) (fun a ↦ by
      rcases stdSimplex_one_edge_cases a with ha | rfl
      · exact hp.isCartesianEdge_comp_of_apply_eq a ha _
      · simpa only [Category.id_comp] using h i)
  let f (i : I) : Interval ⟶ P := Subcomplex.lift (summand g i) (hRange i)
  let a := stdSimplex.δ (0 : Fin 2) ≫ f i₀
  have hf (i : I) : stdSimplex.δ (0 : Fin 2) ≫ f i = a := by
    apply (cancel_mono P.ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    change _ = (stdSimplex.δ (0 : Fin 2) ≫ f i₀) ≫ P.ι
    rw [Category.assoc, Subcomplex.lift_ι, summand_target, summand_target]
  obtain ⟨b, _, hb⟩ := exists_cone_of_legs a f hf
  have hg : b ≫ P.ι = g := by
    apply cone_ext_of_legs i₀
    intro i
    rw [summand_comp, hb, Subcomplex.lift_ι]
  refine (isCartesianTransformation_iff_cartesianEdges _).2 (fun e ↦ ?_)
  rw [← hg, ← Category.assoc]
  exact isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (e ≫ b)

private theorem isCartesianTransformation_source [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1))
    (g : CoproductShape I ⟶ (ihom Interval).obj ((ihom Interval).obj C)) (i₀ : I)
    (h : ∀ x : CoproductShape I _⦋0⦌, IsCartesianEdge (arrowEndpoint C 1)
      (arrowVertexEquiv _ (g.app (op ⦋0⦌) x)))
    (htgt : IsCartesianTransformation (g ≫ (ihom Interval).map (arrowEndpoint C 1))) :
    IsCartesianTransformation (g ≫ (ihom Interval).map (arrowEndpoint C 0)) := by
  apply cartesianTransformation_of_summands hp _ i₀
  intro i
  rw [summand_comp]
  have hLeg : summand g i = summand (𝟙 (CoproductShape I)) i ≫ g := by
    simp only [summand, Category.assoc, Category.id_comp]
  apply three_faces hp (summand g i)
  · rw [hLeg, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact h _
  · rw [hLeg, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact h _
  · rw [hLeg, Category.assoc]
    exact (isCartesianTransformation_iff_cartesianEdges _).1 htgt (summand (𝟙 _) i)

private theorem isColimitDiagram_source [C.Quasicategory]
    (hExist : ∀ d : nerve (Discrete I) ⟶ C, ∃ c, IsInfinityColimit d c)
    (hUniv : HasUniversalColimitsOfShape (nerve (Discrete I)) C)
    (g : CoproductArrow I C) (hg : IsCartesianTransformation g)
    (ht : IsColimitDiagram (g ≫ arrowEndpoint C 1)) :
    IsColimitDiagram (g ≫ arrowEndpoint C 0) :=
  (hasUniversalColimitsOfShape_iff_cartesianTransformation hUniv.1 hExist).1 hUniv g hg ht

private theorem minSquare_cartesian_of_coproduct [C.Quasicategory]
    (hExist : ∀ d : nerve (Discrete I) ⟶ C, ∃ c, IsInfinityColimit d c)
    (hInitial : HasInitialObject C) (hPushouts : AdmitsPushouts C)
    (hUnivInitial : HasUniversalColimitsOfShape (⊥_ SSet.{u}) C)
    (hUniv : HasUniversalColimitsOfShape (nerve (Discrete I)) C)
    (hDis : HasDisjointCoproducts C) (q : CoproductShape I ⟶ C)
    (hq : IsColimitDiagram q) (i : I) :
    IsCartesianEdge (arrowEndpoint C 1) (minSquare (summand q i)) := by
  let f := summand q i
  let S := minSquare f
  have hR : rightSide ≫ asCylinder S = f := by
    rw [rightSide, cylinder_vertical]
    exact arrowVertexEquiv_δ_zero_minSquare f
  have hB : bottomSide ≫ asCylinder S = f := by
    rw [bottomSide, cylinder_horizontal]
    exact minSquare_comp_arrowEndpoint_one f
  have hU : IsEquivalenceEdge (upperSide ≫ asCylinder S) := by
    rw [upperSide, cylinder_horizontal]
    change IsEquivalenceEdge (minSquare f ≫ arrowEndpoint C 0)
    rw [MonomorphismCriteria.curry_arrowEndpoint_eq, minSquare, uncurry_curry, ← Category.assoc]
    have hm : leftCylinderEndpoint (0 : Fin 2) Interval ≫ squareMin =
        stdSimplex.isTerminalObj₀.from Interval ≫ stdSimplex.δ 1 := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro j
      fin_cases j <;> (with_unfolding_all rfl)
    change IsEquivalenceEdge ((leftCylinderEndpoint 0 Interval ≫ squareMin) ≫ f)
    rw [hm, Category.assoc]
    exact isEquivalenceEdge_comp_const _ _
  apply (isPullback_cylinder_iff S).1
  apply (isPullbackSquare_iff_isLimitDiagram_cospan _).1
  exact ((coproduct_square_isPullback_iff hExist hInitial hPushouts hUnivInitial hUniv
    hDis q hq i i (asCylinder S) hR hB).2 rfl).2 hU

private theorem exists_cartesian_coproduct_cone_distinguished [C.Quasicategory]
    (q : CoproductShape I ⟶ C) (i : I) (hp : IsCartesianFibration (arrowEndpoint C 1))
    (hi : IsCartesianEdge (arrowEndpoint C 1) (minSquare (summand q i))) :
    ∃ b : CoproductArrow I C,
      b ≫ arrowEndpoint C 1 = q ∧ IsCartesianTransformation b ∧
      simplicialJoinInr _ _ ≫ b = summandArrowPoint q i ∧
      summand b i = minSquare (summand q i) := by
  have hLift (j : I) := hp.2 (summand q j) (summandArrowPoint q i)
    ((summandArrowPoint_target q i).trans (summand_target q j).symm)
  choose f hEnd hImage hCart using hLift
  classical
  let g (j : I) : Interval ⟶ (ihom Interval).obj C :=
    if j = i then minSquare (summand q i) else f j
  have hMin : stdSimplex.δ (0 : Fin 2) ≫ minSquare (summand q i) = summandArrowPoint q i := by
    apply SSet.yonedaEquiv.injective
    rw [summandArrowPoint, SSet.yonedaEquiv_const]
    exact (arrowVertexEquiv C).injective (by rw [Equiv.apply_symm_apply,
      arrowVertexEquiv_δ_zero_minSquare])
  have hEnds (j : I) : stdSimplex.δ (0 : Fin 2) ≫ g j = summandArrowPoint q i := by
    by_cases hj : j = i
    · simp only [g, ite_eq_left hj, hMin]
    · simpa only [g, ite_eq_right hj] using hEnd j
  obtain ⟨b, hbApex, hbLeg⟩ := exists_cone_of_legs (summandArrowPoint q i) g hEnds
  refine ⟨b, ?_, cartesianTransformation_of_summands hp b i ?_, hbApex, ?_⟩
  · apply cone_ext_of_legs i
    intro j
    rw [summand_comp, hbLeg]
    by_cases hj : j = i
    · subst j
      simpa only [g, ite_eq_left rfl] using minSquare_comp_arrowEndpoint_one (summand q i)
    · simpa only [g, ite_eq_right hj] using hImage j
  · intro j
    rw [hbLeg]
    by_cases hj : j = i
    · simpa only [g, ite_eq_left hj] using hi
    · simpa only [g, ite_eq_right hj] using hCart j
  · simp only [hbLeg, g, ite_eq_left rfl]

private theorem arrowEndpoint_map {X Y : SSet.{u}} (f : X ⟶ Y) (i : Fin 2) :
    (ihom Interval).map f ≫ arrowEndpoint Y i = arrowEndpoint X i ≫ f := by
  exact ihom_map_comp_evalAtVertex (stdSimplex.obj₀Equiv.symm i) f

private theorem source_initial_of_target_initial [C.Quasicategory]
    (hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u}) C)
    (x : (Δ[0] : SSet.{u}) ⟶ (ihom Interval).obj C)
    (ht : IsInitial C (SSet.yonedaEquiv (x ≫ arrowEndpoint C 1))) :
    IsInitial C (SSet.yonedaEquiv (x ≫ arrowEndpoint C 0)) := by
  let f := arrowVertexEquiv C (SSet.yonedaEquiv x)
  rw [arrowEndpoint_of_point, edgeEndpointPoint_one, edge_endpoint] at ht
  have hs := isInitial_of_edge_to_isInitial hUniv f ht
  rw [arrowEndpoint_of_point, edgeEndpointPoint_zero, edge_endpoint]
  exact hs

/-- When the original source and target diagrams are coproducts, the original
summand inclusions form pullback squares with the coproduct map. -/
theorem isCartesian_summand [C.Quasicategory]
    (hExist : ∀ d : nerve (Discrete I) ⟶ C, ∃ c, IsInfinityColimit d c)
    (hInitial : HasInitialObject C) (hPushouts : AdmitsPushouts C)
    (hUnivInitial : HasUniversalColimitsOfShape (⊥_ SSet.{u}) C)
    (hUniv : HasUniversalColimitsOfShape (nerve (Discrete I)) C)
    (hDis : HasDisjointCoproducts C) (q : CoproductArrow I C)
    (h₀ : IsColimitDiagram (q ≫ arrowEndpoint C 0))
    (h₁ : IsColimitDiagram (q ≫ arrowEndpoint C 1)) (i : I) :
    IsCartesianEdge (arrowEndpoint C 1) (summand q i) := by
  let p := arrowEndpoint C 1
  let qY := q ≫ p
  have hp : IsCartesianFibration p := hUniv.1
  have hMin := minSquare_cartesian_of_coproduct hExist hInitial hPushouts hUnivInitial hUniv
    hDis qY h₁ i
  obtain ⟨b, hb, hbCart, hbApex, hbI⟩ := exists_cartesian_coproduct_cone_distinguished qY i hp hMin
  obtain ⟨g, hgP, hgT, hgC⟩ := exists_pointwiseCartesianLift hp q b hb.symm
  let r := g ≫ arrowEndpoint ((ihom Interval).obj C) 0
  let rX := r ≫ arrowEndpoint C 0
  let rY := r ≫ p
  have hrY : rY = b ≫ arrowEndpoint C 0 := by
    change (g ≫ arrowEndpoint _ 0) ≫ p = b ≫ arrowEndpoint C 0
    rw [← hgP, Category.assoc g, Category.assoc g, arrowEndpoint_map]
  have hColimY : IsColimitDiagram rY := by
    rw [hrY]
    exact isColimitDiagram_source hExist hUniv b hbCart (hb.symm ▸ h₁)
  let bX := g ≫ (ihom Interval).map (arrowEndpoint C 0)
  have hbX : IsCartesianTransformation bX :=
    isCartesianTransformation_source hp g i hgC (hgP.symm ▸ hbCart)
  have hbXT : bX ≫ arrowEndpoint C 1 = q ≫ arrowEndpoint C 0 := by
    change (g ≫ (ihom Interval).map (arrowEndpoint C 0)) ≫ arrowEndpoint C 1 = _
    rw [Category.assoc, arrowEndpoint_map, ← Category.assoc, hgT]
  have hbXS : bX ≫ arrowEndpoint C 0 = rX := by
    simp only [bX, rX, r, Category.assoc, arrowEndpoint_map]
  have hColimX : IsColimitDiagram rX := hbXS ▸ isColimitDiagram_source hExist hUniv bX hbX (hbXT.symm ▸ h₀)
  have hInitialY (j : I) (hj : j ≠ i) :
      IsInitial C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ summand rY j)) := by
    have hR : rightSide ≫ asCylinder (summand b j) = summand qY i :=
      (cylinder_right_eq_iff _ qY i).2 (by rw [summand_target, hbApex])
    have hB : bottomSide ≫ asCylinder (summand b j) = summand qY j := by
      rw [cylinder_horizontal 1, ← summand_comp, hb]
    have hI := initial_of_off_diagonal_square hInitial hPushouts hUnivInitial hDis qY h₁ (Ne.symm hj)
      (asCylinder (summand b j)) hR hB
    change IsInitial C (SSet.yonedaEquiv (cornerPoint ≫ asCylinder (summand b j))) at hI
    rw [← upperSide_source, Category.assoc, cylinder_horizontal 0, ← summand_comp, ← hrY] at hI
    exact hI
  have hInitialX (j : I) (hj : j ≠ i) :
      IsInitial C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ summand rX j)) := by
    rw [summand_comp, ← Category.assoc]
    apply source_initial_of_target_initial hUnivInitial
    rw [Category.assoc, ← summand_comp]
    exact hInitialY j hj
  let G := summand g i
  let S := asCylinder G
  have hU : IsCartesianEdge p (upperSide ≫ S) := by
    change IsCartesianEdge p (upperSide ≫ asCylinder G)
    rw [cylinder_horizontal 0]
    change IsCartesianEdge p (summand g i ≫ arrowEndpoint _ 0)
    rw [← summand_comp]
    apply (isCartesianEdge_arrowTarget_iff_isEquivalenceEdge _ ?_).2
    · rw [← summand_comp]
      exact summand_isEquivalence_of_other_initial rX hColimX i hInitialX
    · rw [← summand_comp]
      exact summand_isEquivalence_of_other_initial rY hColimY i hInitialY
  have hR : IsCartesianEdge p (rightSide ≫ S) := by
    change IsCartesianEdge p (rightSide ≫ asCylinder G)
    rw [cylinder_vertical 1]
    change IsCartesianEdge p (arrowVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ summand g i)))
    rw [summand_target, SSet.yonedaEquiv_comp]
    exact hgC _
  have hL : IsCartesianEdge p (leftSide ≫ S) := by
    change IsCartesianEdge p (leftSide ≫ asCylinder G)
    rw [cylinder_vertical 0]
    change IsCartesianEdge p (arrowVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ summand g i)))
    rw [summand_source, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact hgC _
  have hB : bottomSide ≫ S = summand q i := by
    change bottomSide ≫ asCylinder G = _
    rw [cylinder_horizontal 1, ← summand_comp, hgT]
  have hBaseSq : S ≫ p = squareMin ≫ summand qY i := by
    change asCylinder (summand g i) ≫ p = _
    rw [← asCylinder_postcomp, ← summand_comp, hgP, hbI]
    rw [asCylinder, minSquare, uncurry_curry, ← Category.assoc,
      MonomorphismCriteria.braiding_squareMin]
  have hLong : IsCartesianEdge p (stdSimplex.δ 1 ≫ squareTriangle 0 ≫ S) := by
    rw [← Category.assoc, triangle_diagonal]
    have hLong₁ := (hp.isCartesianEdge_first_iff_long (squareTriangle 1 ≫ S) (by
      rwa [← Category.assoc, squareTriangle_last_one])).1 (by
      rwa [← Category.assoc, squareTriangle_first_one])
    simpa only [← Category.assoc, triangle_diagonal] using hLong₁
  have hBase : (squareTriangle 0 ≫ S) ≫ p =
      stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ (squareTriangle 0 ≫ S) ≫ p := by
    have hLast : stdSimplex.δ (0 : Fin 3) ≫ ((squareTriangle 0 ≫ S) ≫ p) = summand qY i := by
      simp only [← Category.assoc, squareTriangle_last_zero, hB, qY, summand_comp]
    calc
      _ = stdSimplex.σ 0 ≫ summand qY i := by
        rw [Category.assoc, hBaseSq, ← Category.assoc, squareTriangle_squareMin]
      _ = _ := by rw [← hLast, Category.assoc]
  rw [← hB, ← squareTriangle_last_zero, Category.assoc]
  exact hp.isCartesianEdge_last_of_vertical_first_of_long (squareTriangle 0 ≫ S) hBase
    (by rwa [← Category.assoc, squareTriangle_first_zero]) hLong

/-! ### Diagonals from the original pointwise self-pullbacks -/

private abbrev Ar (X : SSet.{u}) := (ihom (Δ[1] : SSet.{u})).obj X

/-- The square of diagrams whose component squares are specified by `g`. -/
private def diagramSquare {A : SSet.{u}} (g : A ⟶ Ar (Ar C)) :
    Interval ⟶ Ar ((ihom A).obj C) :=
  curry (curry (lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _)) ≫ uncurry (uncurry g)))

private theorem diagramSquare_eval {A : SSet.{u}} (g : A ⟶ Ar (Ar C)) (x : A _⦋0⦌) :
    diagramSquare g ≫ (ihom Interval).map (evalAtVertex x C) =
      arrowVertexEquiv _ (g.app (op ⦋0⦌) x) := by
  apply uncurry_injective
  rw [uncurry_natural_right, ← transpose_at_vertex, comp_evalAtVertex, diagramSquare,
    uncurry_curry, comp_evalAtVertex, uncurry_curry, SSet.transposeCylinder, uncurry_curry,
    uncurry_natural_left, uncurry_natural_left]
  simp only [← Category.assoc]
  congr 1

private theorem diagramSquare_endpoint {A : SSet.{u}} (g : A ⟶ Ar (Ar C)) (i : Fin 2) :
    diagramSquare g ≫ arrowEndpoint ((ihom A).obj C) i =
      SSet.transposeCylinder (g ≫ (ihom Interval).map (arrowEndpoint C i)) := by
  apply uncurry_injective
  rw [diagramSquare, curry_arrowEndpoint, uncurry_natural_left, uncurry_curry,
    SSet.transposeCylinder, uncurry_curry, uncurry_natural_right]
  have he := curry_arrowEndpoint (X := C) i (uncurry (uncurry g))
  rw [curry_uncurry] at he
  rw [he, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem diagramSquare_target {A : SSet.{u}} (g : A ⟶ Ar (Ar C)) :
    arrowVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ diagramSquare g)) =
      SSet.transposeCylinder (g ≫ arrowEndpoint (Ar C) 1) := by
  apply uncurry_injective
  rw [arrowVertexEquiv_δ_comp, diagramSquare, uncurry_curry, uncurry_natural_left,
    uncurry_curry, SSet.transposeCylinder, uncurry_curry]
  have he := curry_arrowEndpoint (X := Ar C) (1 : Fin 2) (uncurry g)
  rw [curry_uncurry] at he
  rw [he, uncurry_natural_left]
  simp only [← Category.assoc]
  congr 1

private theorem coherentSquare_apex {X : SSet.{u}} (F : Interval ⟶ Ar X) :
    LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
        arrowCoherentSquare F =
      stdSimplex.δ (1 : Fin 2) ≫ F ≫ arrowEndpoint X 0 := by
  rw [arrowCoherentSquare, ← Category.assoc, squareCospan_apex,
    ← upperSide_source, Category.assoc, cylinder_horizontal 0]

private theorem coherentSquare_cospan {X : SSet.{u}} (F : Interval ⟶ Ar X)
    {x y : X _⦋0⦌} (f : X.Edge x y)
    (hB : F ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm f.edge)
    (hR : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) =
      SSet.yonedaEquiv.symm f.edge) :
    LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
      arrowCoherentSquare F = cospanDiag f := by
  rw [arrowCoherentSquare, ← Category.assoc, productSquareCospan_eq]
  apply horn₂₂.isPushout.hom_ext
  · rw [← Category.assoc, productSquareCospan_first, asCylinder_arrowEndpoint, hB,
      horn₂₂_ι₀₂_comp_cospanDiag]
  · rw [← Category.assoc, productSquareCospan_second, cylinder_vertical 1,
      horn₂₂_ι₁₂_comp_cospanDiag]
    exact hR

private theorem cospanDiag_comp {X Y : SSet.{u}} {x y : X _⦋0⦌} (f : X.Edge x y)
    (r : X ⟶ Y) : cospanDiag f ≫ r = cospanDiag (f.map r) := by
  apply horn₂₂.isPushout.hom_ext
  · rw [← Category.assoc, horn₂₂_ι₀₂_comp_cospanDiag, horn₂₂_ι₀₂_comp_cospanDiag,
      SSet.Edge.map_edge, SSet.yonedaEquiv_symm_comp]
  · rw [← Category.assoc, horn₂₂_ι₁₂_comp_cospanDiag, horn₂₂_ι₁₂_comp_cospanDiag,
      SSet.Edge.map_edge, SSet.yonedaEquiv_symm_comp]

private theorem selfPullbackCone_comp {X Y : SSet.{u}} {x y : X _⦋0⦌} (f : X.Edge x y)
    (r : X ⟶ Y) : selfPullbackCone f ≫ r = selfPullbackCone (f.map r) := by
  have he : minSquare (SSet.yonedaEquiv.symm (f.map r).edge) =
      minSquare (SSet.yonedaEquiv.symm f.edge) ≫ (ihom Interval).map r := by
    apply uncurry_injective
    rw [minSquare, uncurry_curry, uncurry_natural_right, minSquare, uncurry_curry,
      SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
  rw [← arrowCoherentSquare_minSquare, ← arrowCoherentSquare_minSquare, he]
  simp only [arrowCoherentSquare_eq, uncurry_natural_right, Category.assoc]

private def mapOvercategory {K X Y : SSet.{u}} {p : K ⟶ X} {q : K ⟶ Y}
    {r : X ⟶ Y} (h : p ≫ r = q) : simplicialOvercategory p ⟶ simplicialOvercategory q :=
  simplicialOvercategoryPostcomp p r ≫ eqToHom (congrArg simplicialOvercategory h)

private theorem mapOvercategory_projection {K X Y : SSet.{u}} {p : K ⟶ X} {q : K ⟶ Y}
    {r : X ⟶ Y} (h : p ≫ r = q) :
    mapOvercategory h ≫ simplicialOvercategoryProjection q = simplicialOvercategoryProjection p ≫ r := by
  subst q
  simp only [mapOvercategory, eqToHom_refl, Category.comp_id, simplicialOvercategoryPostcomp_projection]

private theorem mapOvercategory_vertex {K X Y : SSet.{u}} {p : K ⟶ X} {q : K ⟶ Y}
    {r : X ⟶ Y} (h : p ≫ r = q)
    (c : simplicialLeftCone K ⟶ X)
    (hc : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c = p)
    (hd : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ (c ≫ r) = q) :
    (mapOvercategory h).app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩) =
      (simplicialOvercategoryVertexEquiv q).symm ⟨c ≫ r, hd⟩ := by
  subst q
  simp only [mapOvercategory, eqToHom_refl, Category.comp_id]
  apply (simplicialOvercategoryVertexEquiv (p ≫ r)).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem coneVertex_projection {K X : SSet.{u}} {p : K ⟶ X}
    (c : simplicialLeftCone K ⟶ X)
    (hc : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ c = p) :
    SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩) ≫
      simplicialOvercategoryProjection p =
      LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K ≫ c := by
  rw [simplicialOvercategoryProjection_homEquiv, ← simplicialOvercategoryVertexEquiv_apply_val,
    Equiv.apply_symm_apply]
  rfl

private def TruncatedEdge {X : SSet.{u}} [X.Quasicategory] (k : ℤ) (e : Interval ⟶ X) : Prop :=
  IsTruncatedMorphism k (SSet.Edge.mk' (SSet.yonedaEquiv e))

private theorem truncatedEdge_edge {X : SSet.{u}} [X.Quasicategory]
    (k : ℤ) {x y : X _⦋0⦌} (e : X.Edge x y) :
    TruncatedEdge k (SSet.yonedaEquiv.symm e.edge) ↔ IsTruncatedMorphism k e := by
  obtain ⟨e, rfl, rfl⟩ := e
  change IsTruncatedMorphism k (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e))) ↔ _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem truncatedEdge_arrowVertex {X : SSet.{u}} [X.Quasicategory]
    (k : ℤ) (v : (Ar X) _⦋0⦌) :
    TruncatedEdge k (arrowVertexEquiv X v) ↔ IsTruncatedMorphism k (arrowVertexEdge v) := by
  have h : SSet.yonedaEquiv.symm (arrowVertexEdge v).edge = arrowVertexEquiv X v := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _
    exact Equiv.symm_apply_apply _ _
  rw [← h, truncatedEdge_edge k (arrowVertexEdge v)]

private theorem exists_diagonalTransformation [C.Quasicategory] {A : SSet.{u}}
    (q : A ⟶ Ar C) (g : A ⟶ Ar (Ar C))
    (hgP : g ≫ (ihom Interval).map (arrowEndpoint C 1) = q)
    (hgT : g ≫ arrowEndpoint (Ar C) 1 = q)
    (hgC : ∀ x : A _⦋0⦌,
      IsCartesianEdge (arrowEndpoint C 1) (arrowVertexEquiv (Ar C) (g.app (op ⦋0⦌) x))) :
    ∃ d : A ⟶ Ar C,
      d ≫ arrowEndpoint C 0 = q ≫ arrowEndpoint C 0 ∧
      d ≫ arrowEndpoint C 1 = (g ≫ arrowEndpoint (Ar C) 0) ≫ arrowEndpoint C 0 ∧
      ∀ (k : ℤ) (_ : -1 ≤ k) (x : A _⦋0⦌),
        IsTruncatedMorphism k (arrowVertexEdge (q.app (op ⦋0⦌) x)) ↔
          IsTruncatedMorphism (k - 1) (arrowVertexEdge (d.app (op ⦋0⦌) x)) := by
  let D := (ihom A).obj C
  let : D.Quasicategory := functorSimplicialSet_quasicategory A C
  let F := diagramSquare g
  let s := arrowCoherentSquare F
  let f := SSet.Edge.mk' (SSet.yonedaEquiv (SSet.transposeCylinder q))
  have hf : SSet.yonedaEquiv.symm f.edge = SSet.transposeCylinder q :=
    (congrArg SSet.yonedaEquiv.symm (SSet.Edge.mk'_edge _)).trans (Equiv.symm_apply_apply _ _)
  have hs : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Λ[2, 2] ≫ s = cospanDiag f :=
    coherentSquare_cospan F f (by rw [hf, diagramSquare_endpoint, hgP])
      (by rw [hf, diagramSquare_target, hgT])
  have hsx (x : A _⦋0⦌) : IsLimitDiagram (s ≫ evalAtVertex x C) := by
    have he : arrowCoherentSquare (F ≫ (ihom Interval).map (evalAtVertex x C)) =
        s ≫ evalAtVertex x C := by
      simp only [s, arrowCoherentSquare_eq, uncurry_natural_right, Category.assoc]
    rw [← he, diagramSquare_eval]
    exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 (hgC x)
  let v := (simplicialOvercategoryVertexEquiv (cospanDiag f)).symm ⟨s, hs⟩
  have hv : IsInfinityLimit (cospanDiag f) v := by
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact limitDiagram_of_pointwise s hsx
  obtain ⟨e, he₀, he₁⟩ := IsFinal.exists_hom hv (selfPullbackVertex f)
  let E : (simplicialOvercategory (cospanDiag f)).Edge (selfPullbackVertex f) v :=
    SSet.Edge.mk e he₀ he₁
  let π := simplicialOvercategoryProjection (cospanDiag f)
  let d := SSet.yonedaEquiv.symm (E.map π).edge
  have hd₀ : stdSimplex.δ (1 : Fin 2) ≫ d = diagramPoint (q ≫ arrowEndpoint C 0) := by
    change stdSimplex.δ (1 : Fin 2) ≫ (SSet.yonedaEquiv.symm (E.map π).edge) = _
    rw [(E.map π).δ_one_yonedaEquiv_symm]
    rw [selfPullbackVertex_projection, ← f.δ_one_yonedaEquiv_symm,
      hf, transpose_at_face]
    rfl
  have hd₁ : stdSimplex.δ (0 : Fin 2) ≫ d =
      diagramPoint ((g ≫ arrowEndpoint (Ar C) 0) ≫ arrowEndpoint C 0) := by
    change stdSimplex.δ (0 : Fin 2) ≫ (SSet.yonedaEquiv.symm (E.map π).edge) = _
    rw [(E.map π).δ_zero_yonedaEquiv_symm]
    rw [← SSet.yonedaEquiv_symm_comp]
    have hV : SSet.yonedaEquiv.symm v ≫ π =
        LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Λ[2, 2] ≫ s :=
      coneVertex_projection s hs
    rw [hV]
    change _ ≫ arrowCoherentSquare (diagramSquare g) = _
    rw [coherentSquare_apex, diagramSquare_endpoint, transpose_at_face, Category.assoc,
      arrowEndpoint_map, ← Category.assoc]
    rfl
  let d' := SSet.transposeCylinder d
  have hd (i : Fin 2) : stdSimplex.δ i ≫ d = diagramPoint (d' ≫ arrowEndpoint C (1 - i)) := by
    have he := transpose_at_face d' i
    rw [SSet.transposeCylinder_twice] at he
    exact he
  refine ⟨d', diagramPoint_injective ((hd 1).symm.trans hd₀),
    diagramPoint_injective ((hd 0).symm.trans hd₁), ?_⟩
  intro k hk x
  let r := evalAtVertex x C
  let f' := f.map r
  let P := mapOvercategory (cospanDiag_comp f r)
  have hs' : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Λ[2, 2] ≫ (s ≫ r) =
      cospanDiag f' := by rw [← Category.assoc, hs, cospanDiag_comp]
  let v' := (simplicialOvercategoryVertexEquiv (cospanDiag f')).symm ⟨s ≫ r, hs'⟩
  have hv' : IsInfinityLimit (cospanDiag f') v' := by
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hsx x
  have hP₀ : P.app (op ⦋0⦌) (selfPullbackVertex f) = selfPullbackVertex f' := by
    unfold selfPullbackVertex
    rw [mapOvercategory_vertex (cospanDiag_comp f r) (selfPullbackCone f)
      (simplicialJoinInr_selfPullbackCone f) (by
        rw [← Category.assoc]
        exact (congrArg (· ≫ r) (simplicialJoinInr_selfPullbackCone f)).trans (cospanDiag_comp f r))]
    congr 1
    exact Subtype.ext (selfPullbackCone_comp f r)
  have hP₁ : P.app (op ⦋0⦌) v = v' := mapOvercategory_vertex (cospanDiag_comp f r) s hs hs'
  let E' : (simplicialOvercategory (cospanDiag f')).Edge (selfPullbackVertex f') v' :=
    SSet.Edge.mk (E.map P).edge ((E.map P).src_eq.trans hP₀) ((E.map P).tgt_eq.trans hP₁)
  have hFP : SSet.yonedaEquiv.symm f'.edge = arrowVertexEquiv C (q.app (op ⦋0⦌) x) := by
    change SSet.yonedaEquiv.symm (f.map r).edge = _
    rw [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hf, transpose_at_vertex]
  have hEP : SSet.yonedaEquiv.symm (E'.map (simplicialOvercategoryProjection (cospanDiag f'))).edge =
      arrowVertexEquiv C (d'.app (op ⦋0⦌) x) := by
    change SSet.yonedaEquiv.symm ((E.map P).map (simplicialOvercategoryProjection (cospanDiag f'))).edge = _
    rw [SSet.Edge.map_edge, SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      Category.assoc, mapOvercategory_projection, ← Category.assoc]
    have hD : SSet.yonedaEquiv.symm E.edge ≫ π = d := by
      change _ = SSet.yonedaEquiv.symm (E.map π).edge
      rw [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    rw [hD, ← transpose_at_vertex]
    change d ≫ r = SSet.transposeCylinder (SSet.transposeCylinder d) ≫ r
    rw [SSet.transposeCylinder_twice]
  rw [← truncatedEdge_arrowVertex, ← truncatedEdge_arrowVertex, ← hFP, ← hEP,
    truncatedEdge_edge, truncatedEdge_edge]
  exact isTruncatedMorphism_iff_diagonal hk f' hv' E'

/-! ### Induction on the truncation degree -/

private theorem summandVertex_apply (q : CoproductArrow I C) (i : I) :
    summandVertex q i = q.app (op ⦋0⦌)
      (SSet.yonedaEquiv (discreteNerveVertex I i ≫ simplicialJoinInl _ _)) := by
  rw [summandVertex, summand_source, ← Category.assoc, SSet.yonedaEquiv_comp]

private theorem apexVertex_apply (q : CoproductArrow I C) :
    apexVertex q = q.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app _)) := by
  rw [apexVertex, SSet.yonedaEquiv_comp]
  rfl

private theorem exists_coproductDiagonal [C.Quasicategory]
    (hExist : ∀ d : nerve (Discrete I) ⟶ C, ∃ c, IsInfinityColimit d c)
    (hInitial : HasInitialObject C) (hPushouts : AdmitsPushouts C)
    (hUnivInitial : HasUniversalColimitsOfShape (⊥_ SSet.{u}) C)
    (hUniv : HasUniversalColimitsOfShape (nerve (Discrete I)) C)
    (hDis : HasDisjointCoproducts C) (q : CoproductArrow I C)
    (h₀ : IsColimitDiagram (q ≫ arrowEndpoint C 0))
    (h₁ : IsColimitDiagram (q ≫ arrowEndpoint C 1)) (i₀ : I) :
    ∃ d : CoproductArrow I C,
      IsColimitDiagram (d ≫ arrowEndpoint C 0) ∧ IsColimitDiagram (d ≫ arrowEndpoint C 1) ∧
      ∀ (k : ℤ) (_ : -1 ≤ k) (x : CoproductShape I _⦋0⦌),
        IsTruncatedMorphism k (arrowVertexEdge (q.app (op ⦋0⦌) x)) ↔
          IsTruncatedMorphism (k - 1) (arrowVertexEdge (d.app (op ⦋0⦌) x)) := by
  have hp := hUniv.1
  have hq := cartesianTransformation_of_summands hp q i₀
    (isCartesian_summand hExist hInitial hPushouts hUnivInitial hUniv hDis q h₀ h₁)
  obtain ⟨g, hgP, hgT, hgC⟩ := exists_pointwiseCartesianLift hp q q rfl
  let a := g ≫ (ihom Interval).map (arrowEndpoint C 0)
  have ha : IsCartesianTransformation a :=
    isCartesianTransformation_source hp g i₀ hgC (hgP.symm ▸ hq)
  have haT : a ≫ arrowEndpoint C 1 = q ≫ arrowEndpoint C 0 := by
    change (g ≫ (ihom Interval).map (arrowEndpoint C 0)) ≫ arrowEndpoint C 1 = _
    rw [Category.assoc, arrowEndpoint_map, ← Category.assoc, hgT]
  have haS : a ≫ arrowEndpoint C 0 = (g ≫ arrowEndpoint (Ar C) 0) ≫ arrowEndpoint C 0 := by
    change (g ≫ (ihom Interval).map (arrowEndpoint C 0)) ≫ arrowEndpoint C 0 = _
    rw [Category.assoc, arrowEndpoint_map, ← Category.assoc]
  obtain ⟨d, hd₀, hd₁, hd⟩ := exists_diagonalTransformation q g hgP hgT hgC
  refine ⟨d, hd₀.symm ▸ h₀, ?_, hd⟩
  rw [hd₁, ← haS]
  exact isColimitDiagram_source hExist hUniv a ha (haT.symm ▸ h₀)

/-- **HTT Lemma 6.4.4.4.** Small coproducts preserve `k`-truncated morphisms.
The hypothesis tests the original source and target coproduct cocones, and
the conclusion concerns their actual coproduct arrow. Colimit universality
is used only for the discrete indexing shape and the empty shape. -/
theorem isTruncatedMorphism_coproduct [C.Quasicategory]
    (hExist : ∀ d : nerve (Discrete I) ⟶ C, ∃ c, IsInfinityColimit d c)
    (hInitial : HasInitialObject C) (hPushouts : AdmitsPushouts C)
    (hUnivInitial : HasUniversalColimitsOfShape (⊥_ SSet.{u}) C)
    (hUniv : HasUniversalColimitsOfShape (nerve (Discrete I)) C)
    (hDis : HasDisjointCoproducts C) {k : ℤ} (hk : -2 ≤ k) (q : CoproductArrow I C)
    (h₀ : IsColimitDiagram (q ≫ arrowEndpoint C 0))
    (h₁ : IsColimitDiagram (q ≫ arrowEndpoint C 1))
    (h : ∀ i : I, IsTruncatedMorphism k (arrowVertexEdge (summandVertex q i))) :
    IsTruncatedMorphism k (arrowVertexEdge (apexVertex q)) := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · have hEq := isIso_apexVertex q h₀ h₁ (fun i ↦ isEmptyElim i)
    exact ((isTruncatedMorphism_neg_two_iff_isIso _).2 hEq).mono hk
  obtain ⟨i₀⟩ := hNonempty
  have aux (n : ℕ) (p : CoproductArrow I C)
      (hp₀ : IsColimitDiagram (p ≫ arrowEndpoint C 0))
      (hp₁ : IsColimitDiagram (p ≫ arrowEndpoint C 1))
      (hp : ∀ i : I, IsTruncatedMorphism ((n : ℤ) - 2) (arrowVertexEdge (summandVertex p i))) :
      IsTruncatedMorphism ((n : ℤ) - 2) (arrowVertexEdge (apexVertex p)) := by
    induction n generalizing p with
    | zero =>
      apply (isTruncatedMorphism_neg_two_iff_isIso _).2
      exact isIso_apexVertex p hp₀ hp₁ (fun i ↦ (isTruncatedMorphism_neg_two_iff_isIso _).1 (hp i))
    | succ n ih =>
      obtain ⟨d, hd₀, hd₁, hd⟩ :=
        exists_coproductDiagonal hExist hInitial hPushouts hUnivInitial hUniv hDis p hp₀ hp₁ i₀
      have hDegree : (↑(n + 1) : ℤ) - 2 - 1 = (n : ℤ) - 2 := by omega
      rw [apexVertex_apply]
      refine (hd _ (by omega) _).2 ?_
      rw [hDegree, ← apexVertex_apply]
      refine ih d hd₀ hd₁ (fun i ↦ ?_)
      rw [summandVertex_apply, ← hDegree]
      exact (hd _ (by omega) _).1 (summandVertex_apply p i ▸ hp i)
  have hIndex : ((k + 2).toNat : ℤ) - 2 = k := by omega
  rw [← hIndex] at h ⊢
  exact aux _ q h₀ h₁ h

/-- The same coproduct theorem under the general small-colimit and universality
hypotheses of HTT Lemma 6.4.4.4. -/
theorem isTruncatedMorphism_coproduct_of_universal_colimits [C.Quasicategory]
    (hColim : HasSmallColimits C) (hUniv : HasUniversalColimits C) (hDis : HasDisjointCoproducts C)
    {k : ℤ} (hk : -2 ≤ k) (q : CoproductArrow I C)
    (h₀ : IsColimitDiagram (q ≫ arrowEndpoint C 0))
    (h₁ : IsColimitDiagram (q ≫ arrowEndpoint C 1))
    (h : ∀ i : I, IsTruncatedMorphism k (arrowVertexEdge (summandVertex q i))) :
    IsTruncatedMorphism k (arrowVertexEdge (apexVertex q)) := by
  have hExist (d : nerve (Discrete I) ⟶ C) : ∃ c, IsInfinityColimit d c := by
    obtain ⟨c, hBase, hc⟩ := hColim (nerve (Discrete I)) d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hBase⟩, ?_⟩
    rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have hInitial : HasInitialObject C := by
    obtain ⟨c, _, hc⟩ := hColim (⊥_ SSet.{u}) (initial.to C)
    exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial
      (initialIsInitial (C := SSet.{u})) c).1 hc⟩
  exact isTruncatedMorphism_coproduct hExist hInitial (hColim (Λ[2, 0] : SSet.{u}))
    (hUniv (⊥_ SSet.{u})) (hUniv (nerve (Discrete I))) hDis hk q h₀ h₁ h

end

end HigherToposTheory.TruncatedCoproductMorphisms
