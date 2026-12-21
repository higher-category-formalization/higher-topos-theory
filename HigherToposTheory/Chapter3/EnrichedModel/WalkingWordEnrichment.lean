module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingWordLinear

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.RelativeWordStages

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X : Type w} {E : EnrichedCategory V X}
  {a b : X} {S T : V} (i : S ⟶ T) (h : S ⟶ E.Hom a b)
  [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]

set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev rowHom (x y : X) : V := (row i h x).obj y

abbrev oldHom (x y : X) : E.Hom x y ⟶ rowHom i h x y := (rowOld i h x).app y

def rowId (x : X) : 𝟙_ V ⟶ rowHom i h x x := E.id x ≫ oldHom i h x x

abbrev eval {K : V} {M : WalkingRightModule E} (m : Action (letters i h) M)
    {x : X} (f : K ⟶ M.obj x) := evaluateRow i h x m f

@[reassoc] theorem oldHom_eval {K : V} {M : WalkingRightModule E} (m : Action (letters i h) M)
    {x : X} (f : K ⟶ M.obj x) (y : X) :
    (K ◁ oldHom i h x y) ≫ (eval i h m f).app y = (f ▷ E.Hom x y) ≫ M.act x y :=
  congrArg (fun t : tensorObj K (representable E x) ⟶ M => t.app y)
    (rowOld_evaluateRow i h x m f)

@[reassoc] theorem id_eval {K : V} {M : WalkingRightModule E} (m : Action (letters i h) M)
    {x : X} (f : K ⟶ M.obj x) :
    (K ◁ rowId i h x) ≫ (eval i h m f).app x = (ρ_ K).hom ≫ f := by
  rw [rowId, whiskerLeft_comp, Category.assoc, oldHom_eval,
    whisker_exchange_assoc, M.unit, rightUnitor_naturality]

theorem linear_eval {K : V} {M : WalkingRightModule E} (m : Action (letters i h) M)
    {x : X} (f : K ⟶ M.obj x) : Linear (rowAction i h x) m (eval i h m f) :=
  rowAction_evaluateRow i h x m f

/-- A parameterized evaluation is determined by its restriction to the identity
element of the original row. -/
theorem eval_unique {K : V} {M : WalkingRightModule E} (m : Action (letters i h) M)
    {x : X} (f : K ⟶ M.obj x) (g : tensorObj K (row i h x) ⟶ M)
    (linear : Linear (rowAction i h x) m g)
    (atId : (K ◁ rowId i h x) ≫ g.app x = (ρ_ K).hom ≫ f) :
    g = eval i h m f := by
  apply evaluateRow_unique i h x m f g _ linear
  let g' : freeObj E x K ⟶ M := (tensorModule K).map (rowOld i h x) ≫ g
  change g' = extend f
  rw [← extend_freeIn g']
  congr 1
  change ((ρ_ K).inv ≫ K ◁ E.id x) ≫ (K ◁ oldHom i h x x) ≫ g.app x = f
  rw [Category.assoc, ← whiskerLeft_comp_assoc, ← rowId, atId, Iso.inv_hom_id_assoc]

noncomputable abbrev compRow (x y : X) : tensorObj (rowHom i h x y) (row i h y) ⟶ row i h x :=
  eval i h (rowAction i h x) (𝟙 (rowHom i h x y))

noncomputable abbrev rowComp (x y z : X) :
    rowHom i h x y ⊗ rowHom i h y z ⟶ rowHom i h x z :=
  (compRow i h x y).app z

@[reassoc] theorem rowComp_id (x y : X) :
    rowHom i h x y ◁ rowId i h y ≫ rowComp i h x y y = (ρ_ _).hom := by
  simpa only [Category.comp_id] using id_eval i h (rowAction i h x) (𝟙 (rowHom i h x y))

theorem row_idComp (x y : X) :
    rowId i h x ▷ rowHom i h x y ≫ rowComp i h x x y = (λ_ _).hom := by
  let K := rowHom i h x x
  let c := compRow i h x x
  let m := rowAction i h x
  have h₁ : tensorParam (rowId i h x) (row i h x) ≫ c = eval i h m (rowId i h x) := by
    apply eval_unique i h m
    · exact Linear.param _ (linear_eval i h m (𝟙 K))
    · change (𝟙_ V) ◁ rowId i h x ≫ rowId i h x ▷ K ≫ rowComp i h x x x = _
      rw [whisker_exchange_assoc, rowComp_id, rightUnitor_naturality]
  have h₂ : tensorUnit (row i h x) = eval i h m (rowId i h x) := by
    apply eval_unique i h m _ _ (Linear.unit m)
    change (𝟙_ V) ◁ rowId i h x ≫ (λ_ K).hom = _
    rw [leftUnitor_naturality, unitors_equal]
  exact congrArg (fun g : tensorObj (𝟙_ V) (row i h x) ⟶ row i h x => g.app y) (h₁.trans h₂.symm)

theorem rowComp_assoc (x y z t : X) :
    (α_ _ _ _).hom ≫ rowHom i h x y ◁ rowComp i h y z t ≫ rowComp i h x y t =
      rowComp i h x y z ▷ rowHom i h z t ≫ rowComp i h x z t := by
  let K := rowHom i h x y
  let L := rowHom i h y z
  let f := rowComp i h x y z
  let m := rowAction i h x
  let p := eval i h m f
  have h₁ : tensorAssoc K L (row i h z) ≫ (tensorModule K).map (compRow i h y z) ≫
      compRow i h x y = p := by
    apply eval_unique i h m f
    · exact Linear.comp (linear_eval i h m (𝟙 K)) (linear_eval i h (rowAction i h y) (𝟙 L))
    · change (K ⊗ L) ◁ rowId i h z ≫ (α_ K L _).hom ≫
        K ◁ rowComp i h y z z ≫ f = (ρ_ (K ⊗ L)).hom ≫ f
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, rowComp_id,
        rightUnitor_tensor_hom, Category.assoc]
  have h₂ : tensorParam f (row i h z) ≫ compRow i h x z = p := by
    apply eval_unique i h m f
    · exact Linear.param f (linear_eval i h m (𝟙 (rowHom i h x z)))
    · change (K ⊗ L) ◁ rowId i h z ≫ f ▷ rowHom i h z z ≫ rowComp i h x z z = _
      rw [whisker_exchange_assoc, rowComp_id, rightUnitor_naturality]
  exact congrArg (fun g : tensorObj (K ⊗ L) (row i h z) ⟶ row i h x => g.app t) (h₁.trans h₂.symm)

/-- The hom objects are the sequential colimits of the actual attachment stages. -/
@[instance_reducible] def enrichment : EnrichedCategory V X where
  Hom := rowHom i h
  id := rowId i h
  comp := rowComp i h
  id_comp x y := by rw [row_idComp, Iso.inv_hom_id]
  comp_id x y := by rw [rowComp_id, Iso.inv_hom_id]
  assoc x y z t := by rw [← rowComp_assoc, Iso.inv_hom_id_assoc]

@[reassoc] theorem comp_old_right (x y z : X) :
    rowHom i h x y ◁ oldHom i h y z ≫ rowComp i h x y z = (row i h x).act y z := by
  simpa only [id_whiskerRight, Category.id_comp] using
    oldHom_eval i h (rowAction i h x) (𝟙 (rowHom i h x y)) z

@[reassoc] theorem oldHom_comp (x y z : X) :
    (oldHom i h x y ⊗ₘ oldHom i h y z) ≫ rowComp i h x y z =
      E.comp x y z ≫ oldHom i h x z := by
  rw [tensorHom_def, Category.assoc, comp_old_right]
  exact (rowOld i h x).comm y z

end

end HigherToposTheory.EnrichedModel.WalkingRightModule
