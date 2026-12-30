module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelInput
public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter4.OrdinaryNerveUniverse

/-!
# Realizing the model input of HTT Proposition A.3.6.15

The only change of indices is a universe lift. The ordinary nerve keeps
the given diagram arrows before the map to the underlying quasicategory.
The map into a simplicial nerve can be built from the chosen ordinary
replacement functor on the model category.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite OrderDual SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w b

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {A : Type u} [PartialOrder A] {M : Type v} [Category.{w} M]
  {C : SSet.{max u v w b}}

/-- The index poset in the common simplicial universe. -/
abbrev Raised (A : Type u) := ULift.{b} A

/-- The lowering functor on the original poset labels. -/
@[expose] def lower : Raised.{u,b} A ⥤ A :=
  (show Monotone (ULift.down : Raised.{u,b} A → A) from fun _ _ h ↦ h).functor

/-- The lowering functor on the printed evaluation index. -/
@[expose] def lowerIndex : Index (Raised.{u,b} A) ⥤ Index A :=
  (show Monotone (fun p : Index (Raised.{u,b} A) ↦
    (⟨(toDual (ofDual p.val.1).down, p.val.2.down), p.property⟩ : Index A)) from
    fun _ _ h ↦ h).functor

/-- The ordinary nerve of the actual model, with its objects and Hom sets raised
to one common simplicial universe. -/
abbrev ModelNerve (M : Type v) [Category.{w} M] :=
  nerve (AsSmall.{max v w b} M)

/-- A strict model diagram maps into the supplied underlying realization. -/
@[expose] def realizeFunctor {J : Type (max v w b)} [SmallCategory J]
    (F : J ⥤ M) {D : SSet.{max v w b}}
    (r : ModelNerve.{v,w,b} M ⟶ D) : nerve J ⟶ D :=
  nerveMap (F ⋙ AsSmall.up) ≫ r

/-- The simultaneous nerve map for the original natural transformation. -/
def realizeNatTrans {J : Type (max v w b)} [SmallCategory J] {F G : J ⥤ M}
    (α : F ⟶ G) {D : SSet.{max v w b}}
    (r : ModelNerve.{v,w,b} M ⟶ D) : nerve J ⊗ Δ[1] ⟶ D :=
  nerveNatTransCylinder (Functor.whiskerRight α AsSmall.up) ≫ r

/-- A strict model cocone in the supplied realization. -/
def realizeCocone {J : Type (max v w b)} [SmallCategory J] {F : J ⥤ M}
    (c : Cocone F) {D : SSet.{max v w b}}
    (r : ModelNerve.{v,w,b} M ⟶ D) :
    simplicialJoin (nerve J) (Δ[0] : SSet.{max v w b}) ⟶ D :=
  nerveCoconeDiagram ((AsSmall.up : M ⥤ AsSmall.{max v w b} M).mapCocone c) ≫ r

/-- The realized cocone has the given diagram as its base. -/
theorem realizeCocone_inl {J : Type (max v w b)} [SmallCategory J] {F : J ⥤ M}
    (c : Cocone F) {D : SSet.{max v w b}}
    (r : ModelNerve.{v,w,b} M ⟶ D) :
    simplicialJoinInl (nerve J) Δ[0] ≫ realizeCocone.{v,w,b} c r = realizeFunctor.{v,w,b} F r := by
  rw [realizeCocone, nerveCoconeDiagram_inl_assoc]
  rfl

/-- The realized cocone has the original vertex as its tip. -/
theorem realizeCocone_inr {J : Type (max v w b)} [SmallCategory J] {F : J ⥤ M}
    (c : Cocone F) {D : SSet.{max v w b}}
    (r : ModelNerve.{v,w,b} M ⟶ D) :
    simplicialJoinInr (nerve J) Δ[0] ≫ realizeCocone.{v,w,b} c r =
      SSet.const (r.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj c.pt))) := by
  rw [realizeCocone, nerveCoconeDiagram_inr_assoc]
  let x : (ModelNerve.{v,w,b} M) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj c.pt)
  change SSet.yonedaEquiv.symm x ≫ r = SSet.const (r.app (op ⦋0⦌) x)
  exact (SSet.yonedaEquiv_symm_comp x r).trans (SSet.yonedaEquiv_symm_zero _)

/-- Reading a realized cocone on an original leg gives the image of the
actual ordinary arrow. -/
theorem realizeCocone_leg {J : Type (max v w b)} [SmallCategory J] {F : J ⥤ M}
    (c : Cocone F) {D : SSet.{max v w b}}
    (r : ModelNerve.{v,w,b} M ⟶ D) (j : J) :
    SSet.yonedaEquiv (ordinaryNerveCoconeLeg j ≫ realizeCocone.{v,w,b} c r) =
      r.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map (c.ι.app j))) := by
  rw [realizeCocone, ← Category.assoc, SSet.yonedaEquiv_comp, nerveCoconeDiagram_leg]
  rfl

/-- The realization induced by a concrete functor into a simplicial category.
For the model application the functor takes values in the full subcategory
of fibrant-cofibrant objects. -/
def realizeViaSimplicialNerve {D : Type w} [Category.{b} D] [SimplicialCategory D]
    (R : M ⥤ D) :
    ModelNerve.{v,w,b} M ⟶
      (SSet.uliftFunctor.{max v w b, max w b}).obj (SimplicialNerve D) :=
  nerveMap (AsSmall.down ⋙ R ⋙ AsSmall.up) ≫
    (nerveAsSmallIso.{w,b,max v w b} D).inv ≫
    SSet.uliftFunctor.map (ordinaryToSimplicialNerve D)

variable (d : ModelDiagram A M) (r : ModelNerve.{v,w,max u b} M ⟶ C)

/-- Realization of the original covariant diagram. -/
def ModelDiagram.realizedY : nerve (Raised.{u,max v w b} A) ⟶ C :=
  realizeFunctor.{v,w,max u b} (lower ⋙ d.Y) r

/-- Realization of the original contravariant diagram. -/
def ModelDiagram.realizedZ : nerve (Raised.{u,max v w b} A)ᵒᵖ ⟶ C :=
  realizeFunctor.{v,w,max u b} (lower.op ⋙ d.Z) r

/-- Realization of the original homotopy products. -/
def ModelDiagram.realizedP : nerve (Index (Raised.{u,max v w b} A)) ⟶ C :=
  realizeFunctor.{v,w,max u b} (lowerIndex ⋙ d.P) r

/-- Realization of the original first product projections. -/
def ModelDiagram.realizedFst : nerve (Index (Raised.{u,max v w b} A)) ⊗ Δ[1] ⟶ C :=
  realizeNatTrans.{v,w,max u b} (Functor.whiskerLeft lowerIndex d.fst) r

/-- Realization of the original second product projections. -/
def ModelDiagram.realizedSnd : nerve (Index (Raised.{u,max v w b} A)) ⊗ Δ[1] ⟶ C :=
  realizeNatTrans.{v,w,max u b} (Functor.whiskerLeft lowerIndex d.snd) r


/-- The first projection has the original two endpoint diagrams. -/
theorem ModelDiagram.realizedFst_endpoints :
    SSet.ι₀ ≫ ModelDiagram.realizedFst.{u,v,w,b} d r = ModelDiagram.realizedP.{u,v,w,b} d r ∧
    SSet.ι₁ ≫ ModelDiagram.realizedFst.{u,v,w,b} d r =
      nerveMap first ≫ ModelDiagram.realizedZ.{u,v,w,b} d r := by
  constructor
  · rw [realizedFst, realizeNatTrans, ← Category.assoc, ι₀_nerveNatTransCylinder]
    rfl
  · rw [realizedFst, realizeNatTrans, ← Category.assoc, ι₁_nerveNatTransCylinder]
    rfl

/-- The second projection has the original two endpoint diagrams. -/
theorem ModelDiagram.realizedSnd_endpoints :
    SSet.ι₀ ≫ ModelDiagram.realizedSnd.{u,v,w,b} d r = ModelDiagram.realizedP.{u,v,w,b} d r ∧
    SSet.ι₁ ≫ ModelDiagram.realizedSnd.{u,v,w,b} d r =
      nerveMap second ≫ ModelDiagram.realizedY.{u,v,w,b} d r := by
  constructor
  · rw [realizedSnd, realizeNatTrans, ← Category.assoc, ι₀_nerveNatTransCylinder]
    rfl
  · rw [realizedSnd, realizeNatTrans, ← Category.assoc, ι₁_nerveNatTransCylinder]
    rfl

/-- The literal vertex of the original evaluation target. -/
@[expose] def ModelDiagram.realizedX : C _⦋0⦌ :=
  r.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj d.X))

/-- The original evaluated arrows, in the slice over the original `X`. -/
def ModelDiagram.realizedEvaluation : nerve (Index (Raised.{u,max v w b} A)) ⟶
    PointSlice (ModelDiagram.realizedX.{u,v,w,b} d r) :=
  let c := (Cocone.whisker lowerIndex d.evaluationCocone)
  evaluationSlice (ModelDiagram.realizedX.{u,v,w,b} d r) (realizeCocone.{v,w,max u b} c r) (realizeCocone_inr.{v,w,max u b} c r)

set_option backward.isDefEq.respectTransparency false in
theorem ModelDiagram.realizedEvaluation_source :
    ModelDiagram.realizedEvaluation.{u,v,w,b} d r ≫ sliceSource (ModelDiagram.realizedX.{u,v,w,b} d r) = ModelDiagram.realizedP.{u,v,w,b} d r := by
  rw [realizedEvaluation, evaluationSlice_source, realizeCocone_inl]
  rfl

/-- The original poset chart of the supplied colimit cocone. -/
def topChart [OrderTop A] :
    simplicialJoin (nerve (Raised.{u,b} (BelowTop A))) Δ[0] ⟶
      nerve (Raised.{u,b} A) :=
  let inclusion : Raised.{u,b} (BelowTop A) ⥤ Raised.{u,b} A :=
    (show Monotone (fun a : Raised.{u,b} (BelowTop A) ↦
      (ULift.up a.down.val : Raised.{u,b} A)) from fun _ _ h ↦ h).functor
  let c : Cocone inclusion :=
    { pt := ULift.up ⊤
      ι :=
        { app := fun a ↦ homOfLE (le_top : a.down.val ≤ ⊤)
          naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } }
  nerveCoconeDiagram c

/-- The same chart in opposite variance, for the supplied limit cone. -/
def topChartOp [OrderTop A] :
    simplicialJoin (Δ[0] : SSet.{max u b}) (nerve (Raised.{u,b} (BelowTop A))).op ⟶
      nerve (Raised.{u,b} A)ᵒᵖ :=
  oppositeCoconeDiagram (topChart.{u,b} (A := A)) ≫ (nerveOpIso (Raised.{u,b} A)).inv

/-- The exponential diagram at the original labels, given the fixed-target
contravariant exponential functor. -/
def ModelDiagram.exponentialDiagram (R : C.op ⟶ C) :
    nerve (Raised.{u,max v w b} A)ᵒᵖ ⟶ C :=
  (nerveOpIso (Raised.{u,max v w b} A)).hom ≫ opFunctor.map (ModelDiagram.realizedY.{u,v,w,b} d r) ≫ R

set_option backward.isDefEq.respectTransparency false in
/-- The same supplied colimit cocone, sent through the contravariant exponential. -/
theorem ModelDiagram.exponentialDiagram_isLimit [OrderTop A] (R : C.op ⟶ C)
    (hR : IsQuasicategoryLeftAdjoint (opFunctorCompOpFunctorIso.inv.app C ≫ opFunctor.map R) R)
    (hy : IsColimitDiagram (topChart.{u,max v w b} ≫ ModelDiagram.realizedY.{u,v,w,b} d r)) :
    IsLimitDiagram (topChartOp.{u,max v w b} ≫ ModelDiagram.exponentialDiagram.{u,v,w,b} d r R) := by
  have h := isLimitDiagram_exponential_of_isColimit _ hy R hR
  unfold oppositeCoconeDiagram at h
  rw [Functor.map_comp] at h
  simpa only [topChartOp, exponentialDiagram, oppositeCoconeDiagram, Category.assoc,
    Iso.inv_hom_id_assoc] using h

end

end HigherToposTheory.WeakExponentialLimit
