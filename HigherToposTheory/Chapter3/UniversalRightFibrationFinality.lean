module

public import HigherToposTheory.Chapter3.CoherentPointedSpacesClassifier
public import LeanFormalizations.Quasicategories.FinalObjects
import all HigherToposTheory.Chapter3.CoherentPointedSpacesClassifier
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter2.InfinityColimits
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import LeanFormalizations.Quasicategories.KanProjectionCounit

/-!
# The final vertex of the universal right fibration

[HTT Proposition 3.3.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=230)
(April 9, 2017, printed pp. 211–212, PDF pp. 229–230).
On restricting the universal diagram to Kan complexes, the value at `K` is
`K` with maximal marking. The printed correspondence adjoins an apex to the
opposite Kan enrichment. A Hom into the apex has value `K` and the mixed
composition is evaluation of maps of Kan complexes. Here the one-point
representable gives this same diagram by its unit-Hom isomorphisms and the
evaluation equation. The marked right-adjoint property identifies the
unstraightening of this restricted diagram over the original base.

The distinguished vertex lies over the one-point Kan complex. In the point
slice it is the identity of that complex. The strict fibre there is terminal
and the identity's boundary lifting transports along the slice isomorphism.
-/

public section

open CategoryTheory BraidedCategory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeNerve (rightSpacesPoint pointedSpacesRightProjection
  pointedSpacesSliceOppositeIso pointedSpacesSliceOppositeIso_projection
  rightFibrations_pointedSpacesRightProjection)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private abbrev liftSpaces := SSet.uliftFunctor.{u + 1, u}

private theorem unitHom_inv (K : SSet.{u}) :
    (MonoidalClosed.unitNatIso.app K).inv = (λ_ ((ihom (𝟙_ SSet.{u})).obj K)).inv ≫
      (ihom.ev (𝟙_ SSet.{u})).app K := by
  have h := conjugateEquiv_counit (ihom.adjunction (𝟙_ SSet.{u}))
    (Adjunction.id (C := SSet.{u})) (leftUnitorNatIso SSet.{u}).inv K
  exact (Category.comp_id _).symm.trans h

private theorem comp_unitHom_inv (K L : SSet.{u}) :
    MonoidalClosed.comp (𝟙_ SSet.{u}) K L ≫ (MonoidalClosed.unitNatIso.app L).inv =
      (MonoidalClosed.unitNatIso.app K).inv ▷ ((ihom K).obj L) ≫ (ihom.ev K).app L := by
  rw [unitHom_inv, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
    MonoidalClosed.comp_eq, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
    MonoidalClosed.compTranspose_eq, leftUnitor_tensor_inv', Category.assoc, Iso.hom_inv_id_assoc,
    unitHom_inv, comp_whiskerRight, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeKanComp_evaluation (x y : KanCat.{u}ᵒᵖ) :
    eComp SSet.{u} x y (op onePointSpace) ≫ (MonoidalClosed.unitNatIso.app x.unop.obj).inv =
      (x ⟶[SSet.{u}] y) ◁ (MonoidalClosed.unitNatIso.app y.unop.obj).inv ≫
        (β_ _ _).hom ≫ (ihom.ev y.unop.obj).app x.unop.obj := by
  rw [eComp_op_eq]
  with_unfolding_all change
    ((β_ _ _).hom ≫ MonoidalClosed.comp (𝟙_ SSet.{u}) y.unop.obj x.unop.obj) ≫
      (MonoidalClosed.unitNatIso.app x.unop.obj).inv =
    ((ihom y.unop.obj).obj x.unop.obj) ◁ (MonoidalClosed.unitNatIso.app y.unop.obj).inv ≫
      (β_ _ _).hom ≫ (ihom.ev y.unop.obj).app x.unop.obj
  rw [Category.assoc, comp_unitHom_inv, ← BraidedCategory.braiding_naturality_right_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The diagram defining the printed right fibration assigns each Kan complex
its simplicial set of points. On the whole enriched Hom it acts by evaluation
of maps of Kan complexes, with the reversal of the opposite enrichment. -/
theorem coherentPointedRepresentable_evaluation (x y : coherentOppositeSpaces.{u}) :
    (coherentRepresentableDiagram coherentOppositeSpacesPoint.{u}).presheaf.action x y ≫
      (coherentPointedRepresentableValueIso x).hom =
    (x ⟶[SSet.{u + 1}] y) ◁ (coherentPointedRepresentableValueIso y).hom ≫
      Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) _ _ ≫
      (SSet.uliftFunctor.{u + 1, u}).map
        ((β_ _ _).hom ≫ (ihom.ev (show KanCat.{u}ᵒᵖ from y).unop.obj).app
          (show KanCat.{u}ᵒᵖ from x).unop.obj) := by
  let a : KanCat.{u}ᵒᵖ := x
  let b : KanCat.{u}ᵒᵖ := y
  have hAction : (coherentRepresentableDiagram coherentOppositeSpacesPoint.{u}).presheaf.action x y =
      eComp SSet.{u + 1} x y coherentOppositeSpacesPoint.{u} := by
    change (enrichedHomPresheaf (𝟙 coherentOppositeSpaces.{u}) coherentOppositeSpacesPoint.{u}).action x y = _
    rw [enrichedHomPresheaf_action]
    change (𝟙 (x ⟶[SSet.{u + 1}] y)) ▷ _ ≫ _ = _
    rw [id_whiskerRight, Category.id_comp]
    rfl
  rw [hAction]
  change (Functor.LaxMonoidal.μ liftSpaces.{u} _ _ ≫
      liftSpaces.{u}.map (eComp SSet.{u} a b (op onePointSpace))) ≫
      liftSpaces.{u}.map (MonoidalClosed.unitNatIso.app a.unop.obj).inv =
    (liftSpaces.{u}.obj (a ⟶[SSet.{u}] b)) ◁
      liftSpaces.{u}.map (MonoidalClosed.unitNatIso.app b.unop.obj).inv ≫
      Functor.LaxMonoidal.μ liftSpaces.{u} _ _ ≫
      liftSpaces.{u}.map ((β_ _ _).hom ≫ (ihom.ev b.unop.obj).app a.unop.obj)
  rw [Category.assoc, ← Functor.map_comp, oppositeKanComp_evaluation,
    Functor.map_comp, Functor.LaxMonoidal.μ_natural_right_assoc]
  with_unfolding_all rfl

/-- The coherent universal right fibration over the opposite of the Book's spaces. -/
abbrev universalRightFibration : Over spaces.{u}.op :=
  coherentPointedRightUnstraightening (𝟙 spaces.{u}.op)

/-- On the whole Kan enrichment the universal right fibration is the
marked right adjoint applied to the fully marked Kan diagram. -/
def universalRightFibrationMarkedHomEquiv (X : MarkedSSetOver spaces.{u}.op) :
    ((coherentMarkedStraighteningFunctor (coherentOppositeSpacesLabel (𝟙 spaces.{u}.op))).obj X ⟶
      MarkedSimplicialPresheafDiagram.sharp.obj (coherentRepresentableDiagram coherentOppositeSpacesPoint.{u})) ≃
      (X ⟶ (MarkedSSet.sharpOver spaces.{u}.op).obj universalRightFibration.{u}) :=
  sharpCoherentUnstraighteningHomEquiv _ _ _

private abbrev oppositeNerveIso := simplicialNerveOppositeIso KanCat.{u}

/-- The projection of the point slice, expressed over the opposite of spaces. -/
abbrev universalRightFibrationSliceProjection :
    simplicialOvercategory rightSpacesPoint.{u} ⟶ spaces.{u}.op :=
  pointedSpacesRightProjection ≫ (simplicialNerveOppositeIso KanCat.{u}).inv

set_option backward.isDefEq.respectTransparency false in
/-- The comparison is an isomorphism over the original classifying base. -/
def universalRightFibrationSliceIso :
    universalRightFibration.{u} ≅ Over.mk universalRightFibrationSliceProjection.{u} := by
  let p := SSet.opFunctor.map pointedSpacesProjection.{u}
  let e := pointedSpacesSliceOppositeIso.{u}
  have he : e.hom ≫ universalRightFibrationSliceProjection = p := by
    rw [universalRightFibrationSliceProjection, ← Category.assoc,
      pointedSpacesSliceOppositeIso_projection, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine coherentPointedRightUnstraighteningIso (𝟙 spaces.{u}.op) ≪≫
    Over.isoMk (asIso (pullback.fst p (𝟙 spaces.{u}.op)) ≪≫ e) ?_
  change (pullback.fst p (𝟙 spaces.{u}.op) ≫ e.hom) ≫ universalRightFibrationSliceProjection =
    pullback.snd p (𝟙 spaces.{u}.op)
  rw [Category.assoc, he, pullback.condition, Category.comp_id]

/-- The actual universal projection is a right fibration. -/
theorem rightFibrations_universalRightFibration : rightFibrations universalRightFibration.{u}.hom := by
  let e := universalRightFibrationSliceIso.{u}
  let a : Arrow.mk universalRightFibration.{u}.hom ≅ Arrow.mk pointedSpacesRightProjection.{u} :=
    Arrow.isoMk ((Over.forget _).mapIso e) oppositeNerveIso.{u} (by
      change e.hom.left ≫ pointedSpacesRightProjection =
        universalRightFibration.{u}.hom ≫ oppositeNerveIso.{u}.hom
      rw [← Over.w e.hom, Category.assoc]
      change _ = e.hom.left ≫ pointedSpacesRightProjection ≫ oppositeNerveIso.{u}.inv ≫ oppositeNerveIso.{u}.hom
      rw [Iso.inv_hom_id, Category.comp_id])
  exact (rightFibrations.arrow_mk_iso_iff a).2 rightFibrations_pointedSpacesRightProjection

/-- The total space of the universal right fibration is a quasicategory. -/
theorem quasicategory_universalRightFibration : universalRightFibration.{u}.left.Quasicategory := by
  let : spaces.{u}.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hp := (isRightFibration_iff_rightFibrations _).2 rightFibrations_universalRightFibration.{u}
  let : InnerFibration universalRightFibration.{u}.hom := ⟨by
    rintro _ _ _ @⟨n, i, hi, _⟩
    exact hp (n + 1) i hi⟩
  exact quasicategory_of_innerFibration universalRightFibration.{u}.hom

/-- The vertex of the opposite Kan nerve that represents the one-point space. -/
abbrev universalRightFibrationSliceBasePoint :=
  (simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ)).symm (op onePointSpace.{u})

private theorem slicePoint_const :
    (SSet.const universalRightFibrationSliceBasePoint.{u} : Δ[0] ⟶ _) = rightSpacesPoint.{u} := by
  rfl

/-- The identity of the one-point space as a vertex of its actual overcategory.
Its joined edge is the constant edge of the one-point space. -/
def universalRightFibrationSliceIdentity : (simplicialOvercategory rightSpacesPoint.{u}) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv rightSpacesPoint).symm
    ⟨SSet.const universalRightFibrationSliceBasePoint, by rw [SSet.comp_const, slicePoint_const]⟩

/-- The literal joined edge of the identity vertex is constant. -/
theorem universalRightFibrationSliceIdentity_edge :
    (simplicialOvercategoryVertexEquiv rightSpacesPoint.{u}
      universalRightFibrationSliceIdentity.{u}).val = SSet.const universalRightFibrationSliceBasePoint.{u} := by
  rw [universalRightFibrationSliceIdentity, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The identity of the one-point object is strongly final in the point slice. -/
theorem isFinal_universalRightFibrationSliceIdentity :
    IsFinal _ universalRightFibrationSliceIdentity.{u} := by
  let B := SimplicialNerve (KanCat.{u}ᵒᵖ)
  let (x y : KanCat.{u}ᵒᵖ) : (x ⟶[SSet.{u}] y).KanComplex :=
    inferInstanceAs ((y.unop ⟶[SSet.{u}] x.unop).KanComplex)
  let : B.Quasicategory := SimplicialNerve.quasicategory _
  let e := simplicialOvercategoryIsoShared rightSpacesPoint.{u}
  let y := universalRightFibrationSliceBasePoint.{u}
  have h : e.hom.app (op ⦋0⦌) universalRightFibrationSliceIdentity.{u} =
      pointOvercategoryIdentity y := by
    let t := SSet.yonedaEquiv.symm universalRightFibrationSliceIdentity.{u}
    have hJoin := simplicialOvercategoryIsoShared_homEquiv rightSpacesPoint t
    rw [← simplicialOvercategoryVertexEquiv_apply_val, universalRightFibrationSliceIdentity_edge] at hJoin
    apply Under.UnderMorphism.ext
    rw [pointOvercategoryIdentity_right]
    let adj := simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u + 1})
    let f := (adj.homEquiv Δ[0] (Under.mk rightSpacesPoint.{u})).symm (t ≫ e.hom)
    have hEval := simplicialJoinUnderRight_homEquiv_app_right f (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))
    rw [show adj.homEquiv Δ[0] (Under.mk rightSpacesPoint.{u}) f = t ≫ e.hom from
        Equiv.apply_symm_apply _ _, Equiv.symm_apply_apply] at hEval
    change f.right = SSet.const y at hJoin
    change (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}) ≫ (t ≫ e.hom))).right =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ f.right at hEval
    rw [Category.id_comp, ← prod_id, LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id,
      Category.id_comp, hJoin, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hEval
    exact hEval
  let iso := (e.app (op ⦋0⦌)).toEquiv
  have hh : e.inv.app (op ⦋0⦌) (pointOvercategoryIdentity y) =
      universalRightFibrationSliceIdentity.{u} := iso.symm_apply_eq.mpr h.symm
  rw [← hh]
  exact IsFinal.map_iso (isFinal_pointOvercategoryIdentity y) e.symm

private theorem sliceIdentity_projection :
    pointedSpacesRightProjection.{u}.app (op ⦋0⦌) universalRightFibrationSliceIdentity.{u} =
      universalRightFibrationSliceBasePoint.{u} := by
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv universalRightFibrationSliceIdentity.{u},
    ← SSet.yonedaEquiv_comp, simplicialOvercategoryProjection_homEquiv,
    ← simplicialOvercategoryVertexEquiv_apply_val, universalRightFibrationSliceIdentity_edge,
    SSet.comp_const, SSet.yonedaEquiv_const]

private def slicePointFiberIsTerminal :
    IsTerminal (rightMappingSpace universalRightFibrationSliceBasePoint.{u}
      universalRightFibrationSliceBasePoint.{u}) := by
  let K := onePointSpace.{u}.obj
  let e := simplicialNerveRightMappingULiftIso.{u, u + 1} (KanCat.{u}ᵒᵖ)
    (op onePointSpace.{u}) (op onePointSpace.{u})
  let sing := rightMappingSingular.{u + 1} coherentRealizationObjectsIso
  let e' : rightMappingSpace universalRightFibrationSliceBasePoint.{u}
      universalRightFibrationSliceBasePoint.{u} ≅ sing.obj (liftSpaces.obj K) :=
    e ≪≫ sing.mapIso (liftSpaces.mapIso (MonoidalClosed.unitNatIso.app K).symm)
  let h : IsTerminal (liftSpaces.obj K) :=
    Functor.isTerminalConst _ ((Types.isTerminalEquivUnique (ULift.{u + 1} PUnit.{u + 1})).symm inferInstance)
  letI := (rightMappingAdjunction coherentRealizationObjectsIso).isRightAdjoint
  exact (h.isTerminalObj sing _).ofIso e'.symm

set_option backward.isDefEq.respectTransparency false in
private theorem sliceIdentity_unique
    (z : (simplicialOvercategory rightSpacesPoint.{u}) _⦋0⦌)
    (hz : pointedSpacesRightProjection.{u}.app (op ⦋0⦌) z = universalRightFibrationSliceBasePoint.{u}) :
    z = universalRightFibrationSliceIdentity.{u} := by
  let p := pointedSpacesRightProjection.{u}
  let v := rightSpacesPoint.{u}
  let g (x : (simplicialOvercategory v) _⦋0⦌) (hx : p.app (op ⦋0⦌) x = universalRightFibrationSliceBasePoint) :
      (Δ[0] : SSet.{u + 1}) ⟶ pullback p v :=
    pullback.lift (SSet.const x) (𝟙 _) (by rw [SSet.const_comp, hx, slicePoint_const, Category.id_comp])
  have he := slicePointFiberIsTerminal.{u}.hom_ext (g z hz)
    (g universalRightFibrationSliceIdentity.{u} sliceIdentity_projection)
  have h := congrArg (fun a : (Δ[0] : SSet.{u + 1}) ⟶ pullback p v ↦ a ≫ pullback.fst p v) he
  rw [pullback.lift_fst, pullback.lift_fst] at h
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h

/-- The original vertex over the one-point space in coherent unstraightening. -/
def universalRightFibrationPoint : universalRightFibration.{u}.left _⦋0⦌ :=
  universalRightFibrationSliceIso.{u}.inv.left.app (op ⦋0⦌)
    universalRightFibrationSliceIdentity.{u}

/-- The designated vertex goes to the literal identity under the slice comparison. -/
@[simp]
theorem universalRightFibrationSliceIso_point :
    universalRightFibrationSliceIso.{u}.hom.left.app (op ⦋0⦌) universalRightFibrationPoint.{u} =
      universalRightFibrationSliceIdentity.{u} := by
  let e := (Over.forget _).mapIso universalRightFibrationSliceIso.{u}
  exact (e.app (op ⦋0⦌)).toEquiv.apply_symm_apply universalRightFibrationSliceIdentity.{u}

/-- The vertex of the original base represented by the one-point Kan complex. -/
abbrev universalRightFibrationBasePoint : spaces.{u}.op _⦋0⦌ :=
  (simplicialNerveOppositeIso KanCat.{u}).inv.app (op ⦋0⦌) universalRightFibrationSliceBasePoint.{u}

/-- On reversing the base, the selected point is the original one-point Kan complex. -/
theorem universalRightFibrationBasePoint_unop :
    SSet.opObjEquiv universalRightFibrationBasePoint.{u} = spaces.ofKan onePointSpace.{u} := by
  let e := ((simplicialNerveOppositeIso KanCat.{u}).app (op ⦋0⦌)).toEquiv
  apply SSet.opObjEquiv.symm.injective
  apply e.injective
  change e (e.symm universalRightFibrationSliceBasePoint.{u}) = _
  rw [Equiv.apply_symm_apply]
  apply (simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ)).injective
  rfl

/-- The designated vertex is over the original one-point vertex. -/
theorem universalRightFibrationPoint_projection :
    universalRightFibration.{u}.hom.app (op ⦋0⦌) universalRightFibrationPoint.{u} =
      universalRightFibrationBasePoint.{u} := by
  let e := universalRightFibrationSliceIso.{u}
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Over.w e.inv) (op ⦋0⦌)) universalRightFibrationSliceIdentity.{u}
  change universalRightFibration.{u}.hom.app (op ⦋0⦌) universalRightFibrationPoint.{u} =
    universalRightFibrationSliceProjection.{u}.app (op ⦋0⦌) universalRightFibrationSliceIdentity.{u} at h
  rw [h]
  change (simplicialNerveOppositeIso KanCat.{u}).inv.app (op ⦋0⦌)
    (pointedSpacesRightProjection.{u}.app (op ⦋0⦌) universalRightFibrationSliceIdentity.{u}) = _
  rw [sliceIdentity_projection]

/-- The distinguished vertex `∗Z` is the unique vertex over the one-point
space, as in the printed identification. -/
theorem universalRightFibrationPoint_unique (z : universalRightFibration.{u}.left _⦋0⦌)
    (hz : universalRightFibration.{u}.hom.app (op ⦋0⦌) z = universalRightFibrationBasePoint.{u}) :
    z = universalRightFibrationPoint.{u} := by
  let e := universalRightFibrationSliceIso.{u}
  let b := (oppositeNerveIso.{u}.symm.app (op ⦋0⦌)).toEquiv
  have he := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Over.w e.hom) (op ⦋0⦌)) z
  change b (pointedSpacesRightProjection.{u}.app (op ⦋0⦌) (e.hom.left.app (op ⦋0⦌) z)) = _ at he
  rw [hz] at he
  apply ((Over.forget _).mapIso e).app (op ⦋0⦌) |>.toEquiv.injective
  change e.hom.left.app (op ⦋0⦌) z =
    universalRightFibrationSliceIso.{u}.hom.left.app (op ⦋0⦌) universalRightFibrationPoint.{u}
  rw [universalRightFibrationSliceIso_point]
  exact sliceIdentity_unique _ (b.injective he)

/-- HTT Proposition 3.3.2.6. The designated vertex is strongly final in the
actual universal right fibration. -/
theorem isFinal_universalRightFibrationPoint :
    IsFinal universalRightFibration.{u}.left universalRightFibrationPoint.{u} :=
  IsFinal.map_iso isFinal_universalRightFibrationSliceIdentity
    ((Over.forget _).mapIso universalRightFibrationSliceIso.symm)

end

end HigherToposTheory
