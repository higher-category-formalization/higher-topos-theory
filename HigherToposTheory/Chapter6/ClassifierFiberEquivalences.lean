module

public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter6.CartesianCylinderPullback
import HigherToposTheory.Chapter6.UniversalFiberTransport
import HigherToposTheory.Chapter6.ConservativeLimitLegs
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter6.ConservativeLimitLegs
import all HigherToposTheory.Chapter6.UniversalCartesianTransport

/-!
# The values of a classifying functor

Let `χ : S ⟶ Cat∞ᵒᵖ` classify a Cartesian fibration `p : E ⟶ S`. The fiber of `p` over `s` is
equivalent to `χ(s)`. `ClassifiesCartesianFibration.exists_fiberEquivalences` chooses one
equivalence for each object `s`, such that they identify, up to homotopy, the pullback functor along
every edge with the functor that `χ` assigns to the edge. The version for functors with values in
the opposite of `catInfinity` is `ClassifiesCartesianFibration.exists_fiberEquivalences_op`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

open LeftExactInfinityCategories

noncomputable section

/-! ### Universe lifts of cylinders -/

section

private theorem uliftTensor_app {X Y : SSet.{v}} (d : SimplexCategoryᵒᵖ)
    (a : ((SSet.uliftFunctor.{v + 1, v}).obj X).obj d)
    (b : ((SSet.uliftFunctor.{v + 1, v}).obj Y).obj d) :
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} X Y).app d ⟨a, b⟩ = ⟨⟨a.down, b.down⟩⟩ := by
  apply ULift.ext
  apply Prod.ext
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.uliftFunctor.{v + 1, v} X Y) d) ⟨a, b⟩)
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.uliftFunctor.{v + 1, v} X Y) d) ⟨a, b⟩)

variable {A E S : SSet.{v}}

/-- The lift of a cylinder `A × Δ¹ ⟶ E` to the next universe. -/
private def uliftCylinder (K : A ⊗ (Δ[1] : SSet.{v}) ⟶ E) :
    (SSet.uliftFunctor.{v + 1, v}).obj A ⊗ (Δ[1] : SSet.{v + 1}) ⟶
      (SSet.uliftFunctor.{v + 1, v}).obj E :=
  (_ ◁ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫
    Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} A (Δ[1] : SSet.{v}) ≫
      (SSet.uliftFunctor.{v + 1, v}).map K

private theorem uliftCylinder_comp (K : A ⊗ (Δ[1] : SSet.{v}) ⟶ E) {p : E ⟶ S}
    {e : (Δ[1] : SSet.{v}) ⟶ S} (h : K ≫ p = snd _ _ ≫ e) :
    uliftCylinder K ≫ (SSet.uliftFunctor.{v + 1, v}).map p =
      snd _ _ ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e := by
  dsimp only [uliftCylinder]
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, h, Functor.map_comp]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩
  change ((SSet.uliftFunctor.{v + 1, v}).map e).app d
    (((SSet.uliftFunctor.{v + 1, v}).map (snd A (Δ[1] : SSet.{v}))).app d
      ((Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} A (Δ[1] : SSet.{v})).app d
        ⟨a, (uliftStdIso.{v, v + 1} ⦋1⦌).inv.app d t⟩)) = _
  rw [uliftTensor_app]
  rfl

private theorem intervalFace_uliftCylinder (K : A ⊗ (Δ[1] : SSet.{v}) ⟶ E) (i : Fin 2) :
    IntervalCorrespondence.intervalFace _ i ≫ uliftCylinder K =
      (SSet.uliftFunctor.{v + 1, v}).map (IntervalCorrespondence.intervalFace A i ≫ K) := by
  have h : IntervalCorrespondence.intervalFace ((SSet.uliftFunctor.{v + 1, v}).obj A) i ≫
      (_ ◁ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫
        Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} A (Δ[1] : SSet.{v}) =
      (SSet.uliftFunctor.{v + 1, v}).map (IntervalCorrespondence.intervalFace A i) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} A (Δ[1] : SSet.{v})).app d
      ⟨a, (uliftStdIso.{v, v + 1} ⦋1⦌).inv.app d
        ((SSet.const (stdSimplex.obj₀Equiv.symm i) : _ ⟶ (Δ[1] : SSet.{v + 1})).app d a)⟩ = _
    rw [uliftTensor_app]
    apply ULift.ext
    apply Prod.ext
    · rfl
    · apply SSet.stdSimplex.objEquiv.injective; ext j; rfl
  rw [Functor.map_comp, ← h]
  simp only [uliftCylinder, Category.assoc]

private theorem intervalEdge_uliftCylinder (K : A ⊗ (Δ[1] : SSet.{v}) ⟶ E)
    (x : ((SSet.uliftFunctor.{v + 1, v}).obj A) _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ uliftCylinder K =
      (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map (IntervalCorrespondence.intervalEdge x.down ≫ K) := by
  have h : IntervalCorrespondence.intervalEdge x ≫ (_ ◁ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫
        Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} A (Δ[1] : SSet.{v}) =
      (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map (IntervalCorrespondence.intervalEdge x.down) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} A (Δ[1] : SSet.{v})).app d
      ⟨(SSet.const x : (Δ[1] : SSet.{v + 1}) ⟶ _).app d a,
        (uliftStdIso.{v, v + 1} ⦋1⦌).inv.app d a⟩ = _
    rw [uliftTensor_app]
    rfl
  rw [Functor.map_comp, ← reassoc_of% h]
  rfl

end

/-! ### The universal fibration along an edge of `Cat∞` -/

section

private abbrev vertexOf (x : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v}) :
    ambientOppositeQuasicategories.{v} :=
  coherentNerveVertexEquiv ambientOppositeQuasicategories.{v} (SSet.yonedaEquiv x)

/-- The map `universalFiberInclusion x`, for an ∞-category `C` that is known to be the one that `x`
represents. -/
private def valueInclusion (x : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v})
    {C : SmallQuasicategory.{v}} (h : vertexOf x = op C) :
    (SSet.uliftFunctor.{v + 1, v}).obj C.1 ⟶ ambientUniversalProjection.{v}.left :=
  eqToHom (congrArg (fun D : ambientOppositeQuasicategories.{v} ↦
    (SSet.uliftFunctor.{v + 1, v}).obj D.unop.1) h.symm) ≫ universalFiberInclusion x

private theorem valueInclusion_comp (x : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v})
    {C : SmallQuasicategory.{v}} (h : vertexOf x = op C) :
    valueInclusion x h ≫ ambientUniversalProjection.{v}.hom =
      stdSimplex.isTerminalObj₀.from _ ≫ x := by
  dsimp only [valueInclusion]
  rw [Category.assoc, universalFiberInclusion_comp, ← Category.assoc]
  exact congrArg (· ≫ x) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem categoricalEquivalences_lift_valueInclusion
    (x : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v})
    {C : SmallQuasicategory.{v}} (h : vertexOf x = op C) :
    categoricalEquivalences (pullback.lift (valueInclusion x h)
      (stdSimplex.isTerminalObj₀.from _) (valueInclusion_comp x h)) := by
  have he : pullback.lift (valueInclusion x h) (stdSimplex.isTerminalObj₀.from _)
      (valueInclusion_comp x h) = eqToHom (congrArg (fun D : ambientOppositeQuasicategories.{v} ↦
        (SSet.uliftFunctor.{v + 1, v}).obj D.unop.1) h.symm) ≫
        pullback.lift (universalFiberInclusion x) (stdSimplex.isTerminalObj₀.from _)
          (universalFiberInclusion_comp x) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [he]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_lift_universalFiberInclusion x)

private theorem valueInclusion_congr
    {x y : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v}} (hxy : x = y)
    {C : SmallQuasicategory.{v}} (h : vertexOf x = op C) :
    valueInclusion x h = valueInclusion y (hxy ▸ h) := by
  subst hxy
  rfl

/-- The property that `H` is a cylinder over the edge `e` with Cartesian edges and with the given
faces. -/
private def IsCylinderOver (e : (Δ[1] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v})
    {C D : SmallQuasicategory.{v}} (h₁ : vertexOf (edgeEndpointPoint e 1) = op C)
    (h₀ : vertexOf (edgeEndpointPoint e 0) = op D) (F : C.1 ⟶ D.1) : Prop :=
  ∃ H : (SSet.uliftFunctor.{v + 1, v}).obj C.1 ⊗ (Δ[1] : SSet.{v + 1}) ⟶
      ambientUniversalProjection.{v}.left,
    H ≫ ambientUniversalProjection.{v}.hom = snd _ _ ≫ e ∧
    (∀ x, IsCartesianEdge ambientUniversalProjection.{v}.hom
      (IntervalCorrespondence.intervalEdge x ≫ H)) ∧
    IntervalCorrespondence.intervalFace _ 1 ≫ H = valueInclusion _ h₁ ∧
    IntervalCorrespondence.intervalFace _ 0 ≫ H =
      (SSet.uliftFunctor.{v + 1, v}).map F ≫ valueInclusion _ h₀

private theorem exists_isCylinderOver {C D : SmallQuasicategory.{v}}
    (n : CoherentNerveEdge (C := ambientOppositeQuasicategories.{v}) (op D) (op C)) :
    ∃ (h₁ : vertexOf (edgeEndpointPoint n.val 1) = op C)
      (h₀ : vertexOf (edgeEndpointPoint n.val 0) = op D),
      IsCylinderOver n.val h₁ h₀
        (catInfinity.homVertexEquiv C D (coherentNerveEdgeEquiv
          (C := ambientOppositeQuasicategories.{v}) (op D) (op C) n)) := by
  have h₁ : vertexOf (edgeEndpointPoint n.val 1) = op C := by
    rw [edgeEndpointPoint_one]; exact n.property.2
  have h₀ : vertexOf (edgeEndpointPoint n.val 0) = op D := by
    rw [edgeEndpointPoint_zero]; exact n.property.1
  refine ⟨h₁, h₀, ?_⟩
  obtain ⟨e, he⟩ := n
  dsimp only at h₁ h₀ ⊢
  obtain rfl : C = ambientOppositeEdgeTarget e := congrArg unop h₁.symm
  obtain rfl : D = ambientOppositeEdgeSource e := congrArg unop h₀.symm
  obtain ⟨H, hH, hC, hf₁, hf₀⟩ := exists_cartesianCylinder_universalFiberInclusion e
  exact ⟨H, hH, hC, hf₁.trans (Category.id_comp _).symm,
    hf₀.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)⟩

/-- The edge of `ambientOppositeCatInfinity` that is opposite to an edge `ε` of `Cat∞`. -/
private def oppositeEdge {A B : catInfinity.{v} _⦋0⦌} (ε : Edge A B) :
    (Δ[1] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v} :=
  (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (SSet.yonedaEquiv.symm ε.edge) ≫
    catInfinity.oppositeIso.{v}.hom

private theorem exists_isCylinderOver_oppositeEdge {A B : catInfinity.{v} _⦋0⦌} (ε : Edge A B) :
    ∃ (h₁ : vertexOf (edgeEndpointPoint (oppositeEdge ε) 1) = op (catInfinity.vertexEquiv A))
      (h₀ : vertexOf (edgeEndpointPoint (oppositeEdge ε) 0) = op (catInfinity.vertexEquiv B)),
      IsCylinderOver (oppositeEdge ε) h₁ h₀ (edgeFunctor ε) := by
  let C := catInfinity.vertexEquiv A
  let D := catInfinity.vertexEquiv B
  let n := coherentNerveEdgeOfPoint (C := ambientOppositeQuasicategories.{v}) (b := op D)
    (c := op C) (catInfinity.homPointEquiv C D (edgeFunctor ε))
  have hn : oppositeEdge ε = n.val := by
    have h := oppositeIso_edge (C := C) (D := D) (edgeFunctor ε)
    rw [show (catInfinity.edgeEquiv C D).symm (edgeFunctor ε) = edgeToCoherent ε from
      Equiv.symm_apply_apply _ _] at h
    exact h
  have hF : catInfinity.homVertexEquiv C D (coherentNerveEdgeEquiv
          (C := ambientOppositeQuasicategories.{v}) (op D) (op C) n) =
      edgeFunctor ε := by
    have h : coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{v}) (op D) (op C) n =
        SSet.unitHomEquiv _ (catInfinity.homPointEquiv C D (edgeFunctor ε)) :=
      (congrArg _ (coherentNerveEdgeOfPoint_eq _)).trans (Equiv.apply_symm_apply _ _)
    exact (congrArg (catInfinity.homVertexEquiv C D) h).trans
      ((congrArg (catInfinity.homPointEquiv C D).symm (Equiv.symm_apply_apply _ _)).trans
        (Equiv.symm_apply_apply _ _))
  rw [hn]
  have h := exists_isCylinderOver n
  rw [hF] at h
  exact h

end

/-! ### The values of a classifying functor -/

section

/-- The faces of the simplex of `Y` that corresponds to an edge of `Yᵒᵖ`. -/
theorem δ_opObjEquiv {Y : SSet.{v}} (τ : Y.op _⦋1⦌) (i : Fin 2) :
    Y.δ i (opObjEquiv τ) = opObjEquiv (Y.op.δ i.rev τ) := by
  change Y.map (SimplexCategory.δ i).op (opObjEquiv τ) =
    opObjEquiv (Y.op.map (SimplexCategory.δ i.rev).op τ)
  rw [SSet.op_map, Equiv.apply_symm_apply, Quiver.Hom.unop_op, SimplexCategory.rev_map_δ,
    Fin.rev_rev]

/-- The edge `z ⟶ y` of `Y` that is given by an edge `y ⟶ z` of `Yᵒᵖ`. -/
@[expose] def edgeOfOpEdge {Y : SSet.{v}} {y z : Y.op _⦋0⦌} (c : Edge y z) :
    Edge (opObjEquiv z) (opObjEquiv y) :=
  Edge.mk (opObjEquiv c.edge) ((δ_opObjEquiv c.edge 1).trans (congrArg opObjEquiv c.tgt_eq))
    ((δ_opObjEquiv c.edge 0).trans (congrArg opObjEquiv c.src_eq))

/-- The ∞-category that a functor `χ : S ⟶ Cat∞ᵒᵖ` assigns to an object of `S`, as an object of
`Cat∞`. -/
@[expose] def classifyingFunctorObject {S : SSet.{v}}
    (χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v}) (s : S _⦋0⦌) :
    catInfinity.{v} _⦋0⦌ :=
  opObjEquiv ((χ ≫ catInfinity.oppositeIso.{v}.inv).app (op ⦋0⦌) (ULift.up s))

/-- The faces of the edge of `Cat∞` that `χ` assigns to an edge of `S`. -/
theorem classifyingFunctor_δ {S : SSet.{v}}
    (χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v})
    (e : (Δ[1] : SSet.{v}) ⟶ S) (i : Fin 2) :
    catInfinity.{v}.δ i (opObjEquiv ((χ ≫ catInfinity.oppositeIso.{v}.inv).app (op ⦋1⦌)
      (ULift.up (SSet.yonedaEquiv e)))) = classifyingFunctorObject χ (edgeVertex e i) := by
  rw [δ_opObjEquiv]
  refine congrArg opObjEquiv ?_
  refine (NatTrans.naturality_apply (χ ≫ catInfinity.oppositeIso.{v}.inv)
    (SimplexCategory.δ i.rev).op _).symm.trans ?_
  refine congrArg _ (ULift.ext ?_)
  refine (NatTrans.naturality_apply e (SimplexCategory.δ i.rev).op _).symm.trans ?_
  refine congrArg _ ?_
  apply stdSimplex.objEquiv.injective
  ext j
  fin_cases i <;> fin_cases j <;> rfl

/-- The morphism `χ(t) ⟶ χ(s)` of `Cat∞` that a functor `χ : S ⟶ Cat∞ᵒᵖ` assigns to a morphism
`e : s ⟶ t` of `S`. -/
@[expose] def classifyingFunctorEdge {S : SSet.{v}}
    (χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v})
    (e : (Δ[1] : SSet.{v}) ⟶ S) :
    Edge (classifyingFunctorObject χ (edgeVertex e 1))
      (classifyingFunctorObject χ (edgeVertex e 0)) :=
  Edge.mk (opObjEquiv ((χ ≫ catInfinity.oppositeIso.{v}.inv).app (op ⦋1⦌)
    (ULift.up (SSet.yonedaEquiv e)))) (classifyingFunctor_δ χ e 1) (classifyingFunctor_δ χ e 0)

variable {S : SSet.{v}} (χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v})

/-- The vertex of `ambientOppositeCatInfinity` to which `χ` sends `s`. -/
private def valueVertex (s : S _⦋0⦌) : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v} :=
  SSet.yonedaEquiv.symm (χ.app (op ⦋0⦌) (ULift.up s))

private theorem vertexOf_valueVertex (s : S _⦋0⦌) :
    vertexOf (valueVertex χ s) = op (catInfinity.vertexEquiv (classifyingFunctorObject χ s)) := by
  have h := catInfinity.oppositeIso_vertex (classifyingFunctorObject χ s)
  refine Eq.trans ?_ h
  refine congrArg (coherentNerveVertexEquiv ambientOppositeQuasicategories.{v}) ?_
  refine (Equiv.apply_symm_apply _ _).trans ?_
  dsimp only [classifyingFunctorObject]
  rw [Equiv.symm_apply_apply]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app catInfinity.oppositeIso.{v}.inv_hom_id _)
    _).symm

private theorem valueVertex_eq (s : S _⦋0⦌) :
    valueVertex χ s = ((uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫
      (SSet.uliftFunctor.{v + 1, v}).map (SSet.const s)) ≫ χ := by
  apply SSet.yonedaEquiv.injective
  refine (Equiv.apply_symm_apply _ _).trans ?_
  exact congrArg (χ.app (op ⦋0⦌)) (ULift.ext (SSet.yonedaEquiv_const s).symm)

private theorem valueVertex_edgeVertex (e : (Δ[1] : SSet.{v}) ⟶ S) (i : Fin 2) :
    valueVertex χ (edgeVertex e i) = edgeEndpointPoint (((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
      (SSet.uliftFunctor.{v + 1, v}).map e) ≫ χ) i := by
  apply SSet.yonedaEquiv.injective
  refine (Equiv.apply_symm_apply _ _).trans ?_
  refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
  refine congrArg (χ.app (op ⦋0⦌)) (ULift.ext (congrArg (e.app (op ⦋0⦌)) ?_))
  apply stdSimplex.objEquiv.injective
  ext j
  rfl

private theorem oppositeEdge_classifyingFunctorEdge (e : (Δ[1] : SSet.{v}) ⟶ S) :
    oppositeEdge (classifyingFunctorEdge χ e) = ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
      (SSet.uliftFunctor.{v + 1, v}).map e) ≫ χ := by
  apply SSet.yonedaEquiv.injective
  dsimp only [oppositeEdge]
  rw [← Category.assoc, SSet.yonedaEquiv_comp, ← opObjEquiv_symm_yonedaEquiv,
    Equiv.apply_symm_apply]
  refine (congrArg (catInfinity.oppositeIso.{v}.hom.app (op ⦋1⦌))
    (Equiv.symm_apply_apply opObjEquiv _)).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app catInfinity.oppositeIso.{v}.inv_hom_id _) _

end

section

variable {E S : SSet.{v}} {p : E ⟶ S}
  {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v}}
  {f : (SSet.uliftFunctor.{v + 1, v}).obj E ⟶ pullback ambientUniversalProjection.{v}.hom χ}

private theorem categoricalEquivalences_lift_congr {A T B : SSet.{u}} {q : T ⟶ B} {a : A ⟶ T}
    {y y' : (Δ[0] : SSet.{u}) ⟶ B} (h : y = y')
    (w : a ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ y)
    (w' : a ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ y')
    (hw : categoricalEquivalences (pullback.lift _ _ w)) :
    categoricalEquivalences (pullback.lift _ _ w') := by
  subst h
  exact hw

private theorem areHomotopic_lift_congr {A C T B : SSet.{u}} {q : T ⟶ B} {a : A ⟶ T} {b : C ⟶ T}
    {φ : A ⟶ C} {y y' : (Δ[0] : SSet.{u}) ⟶ B} (h : y = y')
    (w : a ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ y)
    (w' : a ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ y')
    (z : b ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ y)
    (z' : b ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ y')
    (hw : AreHomotopic (φ ≫ pullback.lift _ _ z) (pullback.lift _ _ w)) :
    AreHomotopic (φ ≫ pullback.lift _ _ z') (pullback.lift _ _ w') := by
  subst h
  exact hw

private theorem exists_inverse {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {e : A ⟶ B} (he : categoricalEquivalences e) :
    ∃ s : B ⟶ A, categoricalEquivalences s ∧ AreHomotopic (e ≫ s) (𝟙 A) ∧
      AreHomotopic (s ≫ e) (𝟙 B) := by
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨s, (categoricalEquivalences_iff_exists_inverse s).2 ⟨e, h₂, h₁⟩,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

private theorem areHomotopic_of_comp_equivalence {A B C : SSet.{u}} [B.Quasicategory]
    [C.Quasicategory] {e : B ⟶ C} (he : categoricalEquivalences e) {f g : A ⟶ B}
    (h : AreHomotopic (f ≫ e) (g ≫ e)) : AreHomotopic f g := by
  obtain ⟨s, -, h₁, -⟩ := exists_inverse he
  have key (f : A ⟶ B) : AreHomotopic ((f ≫ e) ≫ s) f := by
    simpa only [Category.assoc, Category.comp_id] using h₁.comp_left f
  exact (key f).symm.trans ((h.comp_right s).trans (key g))

private theorem categoricalEquivalences_of_ulift {A B : SSet.{v}} [A.Quasicategory]
    [B.Quasicategory] {w : A ⟶ B}
    (h : categoricalEquivalences ((SSet.uliftFunctor.{v + 1, v}).map w)) :
    categoricalEquivalences w := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let ff := fullyFaithfulSSetULift.{v, v + 1}
  have : (L.obj A).Quasicategory := (quasicategory_ulift_iff A).2 ‹_›
  have : (L.obj B).Quasicategory := (quasicategory_ulift_iff B).2 ‹_›
  obtain ⟨s, -, h₁, h₂⟩ := exists_inverse h
  obtain ⟨s, rfl⟩ := ff.map_surjective s
  rw [← Functor.map_comp, ← L.map_id] at h₁ h₂
  exact (categoricalEquivalences_iff_exists_inverse w).2 ⟨s,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_of_uliftFunctor_map h₁),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_of_uliftFunctor_map h₂)⟩

/-- The fiber of `p` over `s` maps to the total space of the universal fibration, over the value of
`χ` at `s`. -/
private theorem fiberInclusion_comp
    (hw : f ≫ pullback.snd ambientUniversalProjection.{v}.hom χ =
      (SSet.uliftFunctor.{v + 1, v}).map p) (s : S _⦋0⦌) :
    ((SSet.uliftFunctor.{v + 1, v}).map (pullback.fst p (SSet.const s : (Δ[0] : SSet.{v}) ⟶ S)) ≫
      f ≫ pullback.fst _ χ) ≫ ambientUniversalProjection.{v}.hom =
        stdSimplex.isTerminalObj₀.from _ ≫ valueVertex χ s := by
  rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hw, ← Category.assoc,
    ← Functor.map_comp, pullback.condition, Functor.map_comp, valueVertex_eq, Category.assoc]
  have h : (SSet.uliftFunctor.{v + 1, v}).map (pullback.snd p (SSet.const s)) =
      stdSimplex.isTerminalObj₀.from _ ≫ (uliftStdIso.{v, v + 1} ⦋0⦌).inv := by
    rw [← cancel_mono (uliftStdIso.{v, v + 1} ⦋0⦌).hom]
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h]
  simp only [Category.assoc]

private theorem categoricalEquivalences_lift_fiberInclusion (hp : IsCartesianFibration p)
    (hw : f ≫ pullback.snd ambientUniversalProjection.{v}.hom χ =
      (SSet.uliftFunctor.{v + 1, v}).map p)
    (hf : ∀ e : (Δ[1] : SSet.{v + 1}) ⟶ (SSet.uliftFunctor.{v + 1, v}).obj E,
      IsCartesianEdge ((SSet.uliftFunctor.{v + 1, v}).map p) e →
        IsCartesianEdge (pullback.snd ambientUniversalProjection.{v}.hom χ) (e ≫ f))
    (hfe : SimplicialMap.IsCategoricalEquivalence f) (s : S _⦋0⦌) :
    categoricalEquivalences (pullback.lift _ _ (fiberInclusion_comp hw s)) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let q := ambientUniversalProjection.{v}.hom
  let t := (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ L.map (SSet.const s)
  have : PreservesLimitsOfShape WalkingCospan L := by
    dsimp only [L]
    unfold SSet.uliftFunctor
    infer_instance
  have P₁ : IsPullback (L.map (pullback.fst p (SSet.const s : (Δ[0] : SSet.{v}) ⟶ S)))
      (L.map (pullback.snd p _) ≫ (uliftStdIso.{v, v + 1} ⦋0⦌).hom) (L.map p) t :=
    ((IsPullback.of_hasPullback p _).map L).of_iso
      (Iso.refl _) (Iso.refl _) (uliftStdIso.{v, v + 1} ⦋0⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by
        change L.map (SSet.const s) ≫ 𝟙 _ = _ ≫ _ ≫ _
        rw [Iso.hom_inv_id_assoc, Category.comp_id])
  have P₂ : IsPullback (pullback.fst (pullback.snd q χ) t ≫ pullback.fst q χ) (pullback.snd _ t) q
      (t ≫ χ) :=
    ((IsPullback.of_hasPullback (pullback.snd q χ) t).flip.paste_vert
      (IsPullback.of_hasPullback q χ).flip).flip
  have hq : IsCartesianFibration q := isCartesianFibration_ambientUniversalProjection.{v}
  have hB : ∀ t : (Δ[0] : SSet.{v + 1}) ⟶ L.obj S,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap hw t) :=
    ((cartesianFibrationEquivalence_tfae (isCartesianFibration_uliftFunctor_map hp)
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q χ) hq) f hw hf).out 1 2).1
        hfe
  refine categoricalEquivalences_lift_congr (valueVertex_eq χ s).symm
    (valueVertex_eq χ s ▸ fiberInclusion_comp hw s) _ ?_
  have h : pullback.lift _ _ (valueVertex_eq χ s ▸ fiberInclusion_comp hw s) =
      P₁.isoPullback.hom ≫ baseChangeMap hw t ≫ P₂.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, Category.assoc, P₂.isoPullback_hom_fst,
        baseChangeMap_fst_assoc, P₁.isoPullback_hom_fst_assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ (hB t).categoricalEquivalences
      (categoricalEquivalences.of_isIso _))

end

/-- **The fibers of a Cartesian fibration are the values of the functor that classifies it.** Let
`χ` classify the Cartesian fibration `p : E ⟶ S`. There are equivalences `w s` between the fibers
`E_s` and the ∞-categories `χ(s)`, one for every object `s` of `S`, that identify the pullback
functor `E_t ⟶ E_s` along each edge `e : s ⟶ t` with the functor `χ(e) : χ(t) ⟶ χ(s)`. -/
theorem ClassifiesCartesianFibration.exists_fiberEquivalences {E S : SSet.{v}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v}}
    (hχ : ClassifiesCartesianFibration p χ) :
    ∃ w : ∀ s : S _⦋0⦌, pullback p (SSet.const s : (Δ[0] : SSet.{v}) ⟶ S) ⟶
        (catInfinity.vertexEquiv (classifyingFunctorObject χ s)).1,
      (∀ s, categoricalEquivalences (w s)) ∧ ∀ (e : (Δ[1] : SSet.{v}) ⟶ S)
        (g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)),
        (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g →
          AreHomotopic (g ≫ w (edgeVertex e 0))
            (w (edgeVertex e 1) ≫ edgeFunctor (classifyingFunctorEdge χ e)) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let ff := fullyFaithfulSSetULift.{v, v + 1}
  let q := ambientUniversalProjection.{v}.hom
  obtain ⟨hp, f, hw, hfc, hfe⟩ := hχ
  have hq : IsCartesianFibration q := isCartesianFibration_ambientUniversalProjection.{v}
  have : InnerFibration q := hq.innerFibration
  have : InnerFibration p := hp.innerFibration
  have (y : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v}) :
      (pullback q y).Quasicategory := quasicategory_of_innerFibration (pullback.snd q y)
  have (s : (Δ[0] : SSet.{v}) ⟶ S) : (pullback p s).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p s)
  have (C : SmallQuasicategory.{v}) : C.1.Quasicategory := C.2
  have hL {A : SSet.{v}} [A.Quasicategory] : (L.obj A).Quasicategory :=
    (quasicategory_ulift_iff A).2 ‹_›
  -- The two maps to the fiber of the universal fibration over the value of `χ` at `s`.
  let a (s : S _⦋0⦌) : L.obj (pullback p (SSet.const s : (Δ[0] : SSet.{v}) ⟶ S)) ⟶
      ambientUniversalProjection.{v}.left := L.map (pullback.fst p _) ≫ f ≫ pullback.fst _ χ
  have ha (s : S _⦋0⦌) : a s ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ valueVertex χ s :=
    fiberInclusion_comp hw s
  let b (s : S _⦋0⦌) := valueInclusion (valueVertex χ s) (vertexOf_valueVertex χ s)
  have hb (s : S _⦋0⦌) : b s ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ valueVertex χ s :=
    valueInclusion_comp _ _
  have hae (s : S _⦋0⦌) : categoricalEquivalences (pullback.lift _ _ (ha s)) :=
    categoricalEquivalences_lift_fiberInclusion hp hw hfc hfe s
  have hbe (s : S _⦋0⦌) : categoricalEquivalences (pullback.lift _ _ (hb s)) :=
    categoricalEquivalences_lift_valueInclusion _ _
  have key (s : S _⦋0⦌) : ∃ w : pullback p (SSet.const s : (Δ[0] : SSet.{v}) ⟶ S) ⟶
      (catInfinity.vertexEquiv (classifyingFunctorObject χ s)).1, categoricalEquivalences w ∧
        AreHomotopic (L.map w ≫ pullback.lift _ _ (hb s)) (pullback.lift _ _ (ha s)) := by
    obtain ⟨r, hr, -, hr'⟩ := exists_inverse (hbe s)
    let w := ff.preimage (pullback.lift _ _ (ha s) ≫ r)
    have hw : L.map w = pullback.lift _ _ (ha s) ≫ r := ff.map_preimage _
    refine ⟨w, categoricalEquivalences_of_ulift ?_, ?_⟩
    · change categoricalEquivalences (L.map w)
      rw [hw]
      exact categoricalEquivalences.comp_mem _ _ (hae s) hr
    · rw [hw]
      simpa only [Category.assoc, Category.comp_id] using hr'.comp_left (pullback.lift _ _ (ha s))
  choose w hwe hwh using key
  refine ⟨w, hwe, fun e g hg ↦ ?_⟩
  let e' : (Δ[1] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v} :=
    ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map e) ≫ χ
  -- The two maps, as maps to the fiber over an end of `e'`.
  have hy (i : Fin 2) : valueVertex χ (edgeVertex e i) = edgeEndpointPoint e' i :=
    valueVertex_edgeVertex χ e i
  have hA (i : Fin 2) : a (edgeVertex e i) ≫ q =
      stdSimplex.isTerminalObj₀.from _ ≫ edgeEndpointPoint e' i := hy i ▸ ha _
  have hB (i : Fin 2) : b (edgeVertex e i) ≫ q =
      stdSimplex.isTerminalObj₀.from _ ≫ edgeEndpointPoint e' i := hy i ▸ hb _
  have hBe (i : Fin 2) : categoricalEquivalences (pullback.lift _ _ (hB i)) :=
    categoricalEquivalences_lift_congr (hy i) _ _ (hbe _)
  have hW (i : Fin 2) : AreHomotopic (L.map (w (edgeVertex e i)) ≫ pullback.lift _ _ (hB i))
      (pullback.lift _ _ (hA i)) :=
    areHomotopic_lift_congr (hy i) _ _ _ _ (hwh _)
  have hqe : IsCartesianFibration (pullback.snd q e') :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q e') hq
  obtain ⟨G, hG⟩ := (IntervalCorrespondence.ofEdge q e').exists_isAssociatedRight hqe
  have h₁ : AreHomotopic (pullback.lift _ _ (hA 1) ≫ G) (L.map g ≫ pullback.lift _ _ (hA 0)) := by
    obtain ⟨K, hK⟩ := hg
    let κ : pullback p (edgeEndpointPoint e 1) ⊗ (Δ[1] : SSet.{v}) ⟶ pullback p e := K.hom
    have hκ : κ ≫ pullback.snd p e = snd _ _ := K.over
    have hinc (i : Fin 2) : ((SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
        pullback.fst (pullback.snd p e) _) ≫ pullback.fst p e = pullback.fst p _ := by
      rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
        Iso.inv_hom_id_assoc]
    have hκ₁ : IntervalCorrespondence.intervalFace _ 1 ≫ κ ≫ pullback.fst p e =
        pullback.fst p _ := by
      rw [← Category.assoc]
      exact (congrArg (· ≫ pullback.fst p e) K.atTarget).trans (hinc 1)
    have hκ₀ : IntervalCorrespondence.intervalFace _ 0 ≫ κ ≫ pullback.fst p e =
        g ≫ pullback.fst p _ := by
      rw [← Category.assoc]
      exact (congrArg (· ≫ pullback.fst p e) K.atSource).trans
        ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (hinc 0)))
    have hκp : (κ ≫ pullback.fst p e) ≫ p = snd _ _ ≫ e := by
      rw [Category.assoc, pullback.condition, reassoc_of% hκ]
    refine areHomotopic_comp_of_cartesianCylinder hq e' hG
      (uliftCylinder (κ ≫ pullback.fst p e) ≫ f ≫ pullback.fst q χ) ?_ (fun x ↦ ?_) _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hw,
        ← Category.assoc, uliftCylinder_comp _ hκp, Category.assoc]
    · have hx : IsCartesianEdge p
          (IntervalCorrespondence.intervalEdge x.down ≫ κ ≫ pullback.fst p e) := by
        rw [← Category.assoc]
        exact (hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p e) _).1
          (hK x.down)
      have hx' := hfc _ (isCartesianEdge_uliftFunctor_map hx)
      rw [← intervalEdge_uliftCylinder] at hx'
      have hx'' := (hq.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback q χ) _).1 hx'
      simpa only [Category.assoc] using hx''
    · rw [pullback.lift_fst, ← Category.assoc, intervalFace_uliftCylinder, hκ₁]
    · rw [Category.assoc, pullback.lift_fst]
      exact ((congrArg (· ≫ f ≫ pullback.fst q χ) ((intervalFace_uliftCylinder _ 0).trans
        ((congrArg L.map hκ₀).trans (L.map_comp _ _)))).trans (Category.assoc _ _ _)).symm.trans
          (Category.assoc _ _ _)
  have h₂ : AreHomotopic (pullback.lift _ _ (hB 1) ≫ G)
      (L.map (edgeFunctor (classifyingFunctorEdge χ e)) ≫ pullback.lift _ _ (hB 0)) := by
    have h := exists_isCylinderOver_oppositeEdge (classifyingFunctorEdge χ e)
    rw [oppositeEdge_classifyingFunctorEdge χ e] at h
    obtain ⟨k₁, k₀, H, hH, hC, hf₁, hf₀⟩ := h
    refine areHomotopic_comp_of_cartesianCylinder hq e' hG H hH hC _ _ ?_ ?_
    · rw [pullback.lift_fst, hf₁]
      exact valueInclusion_congr (hy 1) _
    · rw [Category.assoc, pullback.lift_fst, hf₀]
      exact congrArg (_ ≫ ·) (valueInclusion_congr (hy 0) _)
  apply areHomotopic_of_uliftFunctor_map
  refine areHomotopic_of_comp_equivalence (hBe 0) ?_
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  refine ((hW 0).comp_left _).trans (h₁.symm.trans ?_)
  refine ((hW 1).symm.comp_right G).trans ?_
  rw [Category.assoc]
  exact h₂.comp_left _

/-- The statement of `ClassifiesCartesianFibration.exists_fiberEquivalences` for a functor `ψ` with
values in `Cat∞ᵒᵖ` itself: it corresponds to `χ` under the isomorphism of `Cat∞ᵒᵖ` with
`ambientOppositeCatInfinity`. -/
theorem ClassifiesCartesianFibration.exists_fiberEquivalences_op {E S : SSet.{v}} {p : E ⟶ S}
    {ψ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}.op}
    (hψ : ClassifiesCartesianFibration p (ψ ≫ catInfinity.oppositeIso.{v}.hom)) :
    ∃ w : ∀ s : S _⦋0⦌, pullback p (SSet.const s : (Δ[0] : SSet.{v}) ⟶ S) ⟶
        (catInfinity.vertexEquiv (opObjEquiv (ψ.app (op ⦋0⦌) (ULift.up s)))).1,
      (∀ s, categoricalEquivalences (w s)) ∧ ∀ (e : (Δ[1] : SSet.{v}) ⟶ S)
        (g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)),
        (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g →
          ∀ a : Edge (X := (SSet.uliftFunctor.{v + 1, v}).obj S) (ULift.up (edgeVertex e 0))
            (ULift.up (edgeVertex e 1)), a.edge = ULift.up (SSet.yonedaEquiv e) →
            AreHomotopic (g ≫ w (edgeVertex e 0))
              (w (edgeVertex e 1) ≫ edgeFunctor (edgeOfOpEdge (a.map ψ))) := by
  obtain ⟨χ, hχ, hψχ⟩ : ∃ χ, ClassifiesCartesianFibration p χ ∧
      ψ = χ ≫ catInfinity.oppositeIso.{v}.inv :=
    ⟨_, hψ, by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  subst hψχ
  obtain ⟨w, hw, h⟩ := hχ.exists_fiberEquivalences
  refine ⟨w, hw, fun e g hg a ha ↦ ?_⟩
  have hE : classifyingFunctorEdge χ e =
      edgeOfOpEdge (a.map (χ ≫ catInfinity.oppositeIso.{v}.inv)) :=
    Edge.ext (congrArg (fun τ ↦ opObjEquiv
      ((χ ≫ catInfinity.oppositeIso.{v}.inv).app (op ⦋1⦌) τ)) ha.symm)
  exact hE ▸ h e g hg

end

end HigherToposTheory
