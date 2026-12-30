module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDecoratedFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers

public section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite SSet
open scoped Simplicial

universe u w

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MarkedBarFamily

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D)
  (x : D) (d : SimplexCategoryᵒᵖ) (v : (F.diagram.presheaf.value x).obj d)


/-- The decorations at a prescribed full label over an actual evaluated
simplex. The initial connector and last coefficient compute that simplex. -/
@[ext]
structure Decoration (b : degreeCat D d) where
  connector : (show degreeCat D d from x) ⟶ b
  coefficient : (F.diagram.presheaf.value b).obj d
  augmentation : barValueAct F connector coefficient = v

/-- A lift of one full label arrow is specified by an initial connector
and a final coefficient computing the prescribed simplex. -/
@[ext]
structure ArrowDecoration {b c : degreeCat D d} (g : b ⟶ c) where
  connector : (show degreeCat D d from x) ⟶ b
  coefficient : (F.diagram.presheaf.value c).obj d
  augmentation : barValueAct F connector (barValueAct F g coefficient) = v

variable {F x d v} {a b c : degreeCat D d} {g : a ⟶ b}

namespace ArrowDecoration

/-- The source decoration of a lifted arrow is induced by the rightPart action. -/
def source (z : ArrowDecoration F x d v g) : Decoration F x d v a :=
  ⟨z.connector, barValueAct F g z.coefficient, z.augmentation⟩

/-- The target decoration of a lifted arrow uses the composite connector. -/
def target (z : ArrowDecoration F x d v g) : Decoration F x d v b :=
  ⟨z.connector ≫ g, z.coefficient,
    (MarkedBarEvaluationFiber.barAct_comp z.connector g z.coefficient).trans z.augmentation⟩

/-- The first part of a subdivided original decorated arrow. -/
def leftPart (g : a ⟶ b) (h : b ⟶ c) (z : ArrowDecoration F x d v (g ≫ h)) :
    ArrowDecoration F x d v g :=
  ⟨z.connector, barValueAct F h z.coefficient,
    ((congrArg (barValueAct F z.connector) (MarkedBarEvaluationFiber.barAct_comp g h z.coefficient)).symm).trans
      z.augmentation⟩

/-- The last part of a subdivided original decorated arrow. -/
def rightPart (g : a ⟶ b) (h : b ⟶ c) (z : ArrowDecoration F x d v (g ≫ h)) :
    ArrowDecoration F x d v h :=
  ⟨z.connector ≫ g, z.coefficient,
    (MarkedBarEvaluationFiber.barAct_comp z.connector g (barValueAct F h z.coefficient)).trans
      (leftPart g h z).augmentation⟩

@[simp]
theorem source_prefix (g : a ⟶ b) (h : b ⟶ c) (z : ArrowDecoration F x d v (g ≫ h)) :
    (leftPart g h z).source = z.source :=
  Decoration.ext rfl (MarkedBarEvaluationFiber.barAct_comp g h z.coefficient).symm

@[simp]
theorem target_suffix (g : a ⟶ b) (h : b ⟶ c) (z : ArrowDecoration F x d v (g ≫ h)) :
    (rightPart g h z).target = z.target :=
  Decoration.ext (Category.assoc z.connector g h) rfl

/-- The two parts of the subdivision have exactly the same middle decoration. -/
theorem target_prefix_eq_source_suffix (g : a ⟶ b) (h : b ⟶ c) (z : ArrowDecoration F x d v (g ≫ h)) :
    (leftPart g h z).target = (rightPart g h z).source := Decoration.ext rfl rfl

@[simp]
theorem source_id (z : ArrowDecoration F x d v (𝟙 a)) :
    z.source = z.target :=
  Decoration.ext (Category.comp_id z.connector).symm
    (MarkedBarEvaluationFiber.barAct_id a z.coefficient)

private def changeArrow {h : a ⟶ b} (e : g = h) (z : ArrowDecoration F x d v g) :
    ArrowDecoration F x d v h where
  connector := z.connector
  coefficient := z.coefficient
  augmentation := e ▸ z.augmentation

private theorem source_changeArrow {h : a ⟶ b} (e : g = h) (z : ArrowDecoration F x d v g) :
    (changeArrow e z).source = z.source := by
  cases e
  rfl

private theorem target_changeArrow {h : a ⟶ b} (e : g = h) (z : ArrowDecoration F x d v g) :
    (changeArrow e z).target = z.target := by
  cases e
  rfl

private theorem rightPart_id_left (g : a ⟶ b) (z : ArrowDecoration F x d v (𝟙 a ≫ g)) :
    rightPart (𝟙 a) g z = changeArrow (Category.id_comp g) z :=
  ArrowDecoration.ext (Category.comp_id z.connector) rfl

private theorem leftPart_id_right (g : a ⟶ b) (z : ArrowDecoration F x d v (g ≫ 𝟙 b)) :
    leftPart g (𝟙 b) z = changeArrow (Category.comp_id g) z :=
  ArrowDecoration.ext rfl (MarkedBarEvaluationFiber.barAct_id b z.coefficient)


end ArrowDecoration

variable (F x d v) (Z : Type u)

/-- A family of target objects, one at each possible decoration of the
specified full label. -/
structure Family where
  label : degreeCat D d
  obj : Decoration F x d v label → Z

variable {F x d v Z} [Category.{w} Z]

namespace Family

/-- An arrow of families above a full label arrow. Its components are
indexed by the original lifts of that particular arrow. -/
@[expose]
def Hom (P Q : Family F x d v Z) :=
  Σ g : P.label ⟶ Q.label,
    ∀ z : ArrowDecoration F x d v g, P.obj z.source ⟶ Q.obj z.target

/-- The original label identity acted on a family of decorations. -/
def id (P : Family F x d v Z) : Hom P P :=
  ⟨𝟙 P.label, fun z ↦ eqToHom (congrArg P.obj z.source_id)⟩

/-- Composition of families is obtained by the actual subdivision of
the decorated arrow, with the matching intermediate decoration. -/
def comp {P Q R : Family F x d v Z} (f : Hom P Q) (g : Hom Q R) : Hom P R :=
  ⟨f.1 ≫ g.1, fun z ↦
    eqToHom (congrArg P.obj (ArrowDecoration.source_prefix f.1 g.1 z).symm) ≫
      f.2 (ArrowDecoration.leftPart f.1 g.1 z) ≫ g.2 (ArrowDecoration.rightPart f.1 g.1 z) ≫
      eqToHom (congrArg R.obj (ArrowDecoration.target_suffix f.1 g.1 z))⟩

private theorem hom_ext {P Q : Family F x d v Z} {f g : Hom P Q}
    (e : f.1 = g.1)
    (h : ∀ z, eqToHom (congrArg P.obj (ArrowDecoration.source_changeArrow e z)) ≫ f.2 z ≫
      eqToHom (congrArg Q.obj (ArrowDecoration.target_changeArrow e z).symm) =
        g.2 (ArrowDecoration.changeArrow e z)) : f = g := by
  rcases f with ⟨f, k⟩
  rcases g with ⟨g, l⟩
  change f = g at e
  subst g
  apply congrArg (Sigma.mk f)
  funext z
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm.trans (h z)

private theorem hom_apply_congr {P Q : Family F x d v Z} (f : Hom P Q)
    {z w : ArrowDecoration F x d v f.1} (e : z = w) :
    f.2 z = eqToHom (congrArg (P.obj ∘ ArrowDecoration.source) e) ≫ f.2 w ≫
      eqToHom (congrArg (Q.obj ∘ ArrowDecoration.target) e.symm) := by
  subst w
  simp

theorem comp_id_left {P Q : Family F x d v Z} (f : Hom P Q) :
    comp (id P) f = f := by
  apply hom_ext (Category.id_comp f.1)
  intro z
  let k := ArrowDecoration.leftPart (𝟙 P.label) f.1 z
  let r := ArrowDecoration.rightPart (𝟙 P.label) f.1 z
  let w := ArrowDecoration.changeArrow (Category.id_comp f.1) z
  change eqToHom (congrArg P.obj (ArrowDecoration.source_changeArrow (Category.id_comp f.1) z)) ≫
    (eqToHom (congrArg P.obj (ArrowDecoration.source_prefix (𝟙 P.label) f.1 z).symm) ≫
      eqToHom (congrArg P.obj k.source_id) ≫ f.2 r ≫
      eqToHom (congrArg Q.obj (ArrowDecoration.target_suffix (𝟙 P.label) f.1 z))) ≫
        eqToHom (congrArg Q.obj (ArrowDecoration.target_changeArrow (Category.id_comp f.1) z).symm) = f.2 w
  rw [hom_apply_congr f (ArrowDecoration.rightPart_id_left f.1 z)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  rfl

theorem comp_id_right {P Q : Family F x d v Z} (f : Hom P Q) :
    comp f (id Q) = f := by
  apply hom_ext (Category.comp_id f.1)
  intro z
  let l := ArrowDecoration.leftPart f.1 (𝟙 Q.label) z
  let k := ArrowDecoration.rightPart f.1 (𝟙 Q.label) z
  let w := ArrowDecoration.changeArrow (Category.comp_id f.1) z
  change eqToHom (congrArg P.obj (ArrowDecoration.source_changeArrow (Category.comp_id f.1) z)) ≫
    (eqToHom (congrArg P.obj (ArrowDecoration.source_prefix f.1 (𝟙 Q.label) z).symm) ≫
      f.2 l ≫ eqToHom (congrArg Q.obj k.source_id) ≫
      eqToHom (congrArg Q.obj (ArrowDecoration.target_suffix f.1 (𝟙 Q.label) z))) ≫
        eqToHom (congrArg Q.obj (ArrowDecoration.target_changeArrow (Category.comp_id f.1) z).symm) = f.2 w
  rw [hom_apply_congr f (ArrowDecoration.leftPart_id_right f.1 z)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  rfl

theorem comp_assoc {P Q R S : Family F x d v Z} (f : Hom P Q) (g : Hom Q R) (h : Hom R S) :
    comp (comp f g) h = comp f (comp g h) := by
  apply hom_ext (Category.assoc f.1 g.1 h.1)
  intro z
  let z' := ArrowDecoration.changeArrow (Category.assoc f.1 g.1 h.1) z
  let ℓ := ArrowDecoration.leftPart (f.1 ≫ g.1) h.1 z
  let t := ArrowDecoration.rightPart f.1 (g.1 ≫ h.1) z'
  let l₁ := ArrowDecoration.leftPart f.1 g.1 ℓ
  let l₂ := ArrowDecoration.rightPart f.1 g.1 ℓ
  let l₃ := ArrowDecoration.rightPart (f.1 ≫ g.1) h.1 z
  let r₁ := ArrowDecoration.leftPart f.1 (g.1 ≫ h.1) z'
  let r₂ := ArrowDecoration.leftPart g.1 h.1 t
  let r₃ := ArrowDecoration.rightPart g.1 h.1 t
  have e₁ : l₁ = r₁ := ArrowDecoration.ext rfl
    (MarkedBarEvaluationFiber.barAct_comp g.1 h.1 z.coefficient).symm
  have e₂ : l₂ = r₂ := ArrowDecoration.ext rfl rfl
  have e₃ : l₃ = r₃ := ArrowDecoration.ext (Category.assoc z.connector f.1 g.1).symm rfl
  change eqToHom (congrArg P.obj (ArrowDecoration.source_changeArrow (Category.assoc f.1 g.1 h.1) z)) ≫
    (eqToHom (congrArg P.obj (ArrowDecoration.source_prefix (f.1 ≫ g.1) h.1 z).symm) ≫
      (eqToHom (congrArg P.obj (ArrowDecoration.source_prefix f.1 g.1 ℓ).symm) ≫
        f.2 l₁ ≫ g.2 l₂ ≫ eqToHom (congrArg R.obj (ArrowDecoration.target_suffix f.1 g.1 ℓ))) ≫
      h.2 l₃ ≫ eqToHom (congrArg S.obj (ArrowDecoration.target_suffix (f.1 ≫ g.1) h.1 z))) ≫
      eqToHom (congrArg S.obj (ArrowDecoration.target_changeArrow (Category.assoc f.1 g.1 h.1) z).symm) =
    eqToHom (congrArg P.obj (ArrowDecoration.source_prefix f.1 (g.1 ≫ h.1) z').symm) ≫
      f.2 r₁ ≫
      (eqToHom (congrArg Q.obj (ArrowDecoration.source_prefix g.1 h.1 t).symm) ≫
        g.2 r₂ ≫ h.2 r₃ ≫ eqToHom (congrArg S.obj (ArrowDecoration.target_suffix g.1 h.1 t))) ≫
      eqToHom (congrArg S.obj (ArrowDecoration.target_suffix f.1 (g.1 ≫ h.1) z'))
  rw [hom_apply_congr f e₁, hom_apply_congr g e₂, hom_apply_congr h e₃]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]

instance : Category.{max u w} (Family F x d v Z) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := comp_id_left
  comp_id := comp_id_right
  assoc := comp_assoc

/-- The family category records the original degreewise label arrow. -/
def labelFunctor : Family F x d v Z ⥤ degreeCat D d where
  obj := Family.label
  map {P Q} f := (show Hom P Q from f).1
  map_id _ := rfl
  map_comp _ _ := rfl

end Family

end MarkedBarFamily

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
