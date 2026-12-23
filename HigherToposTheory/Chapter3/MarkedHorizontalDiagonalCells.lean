module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDiagonalCore
public import Mathlib.CategoryTheory.Limits.Shapes.End
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonalCore
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonal
import all HigherToposTheory.Chapter3.MarkedMappingSpaces

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (H : SimplexCategoryᵒᵖ ⥤ MarkedSSet.{u})

private def diagonalCellUnderlying (q : SimplexCategory) :
    SSet.stdSimplex.obj q ⊗ (H.obj (op q)).obj ⟶
      markedBarDiagonalFunctor.obj (H ⋙ MarkedSSet.forget) where
  app d := ↾fun a ↦ (H.map (SSet.stdSimplex.objEquiv a.1).op).hom.app d a.2
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    rintro ⟨t, a⟩
    let θ : d.unop ⟶ q := SSet.stdSimplex.objEquiv t
    change (H.map (k.unop ≫ θ).op).hom.app e ((H.obj (op q)).obj.map k a) =
      (H.obj e).obj.map k ((H.map k).hom.app d ((H.map θ.op).hom.app d a))
    rw [op_comp, Quiver.Hom.op_unop, H.map_comp, MarkedSSet.comp_hom, NatTrans.comp_app]
    change (H.map k).hom.app e ((H.map θ.op).hom.app e ((H.obj (op q)).obj.map k a)) =
      (H.obj e).obj.map k ((H.map k).hom.app d ((H.map θ.op).hom.app d a))
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]

/-- The diagonal chart with horizontal sharp simplex weight. A simplex
of the weight selects the actual horizontal operator of the diagram. -/
def markedHorizontalDiagonalCell (q : SimplexCategory) :
    sharp.obj (SSet.stdSimplex.obj q) ⊗ H.obj (op q) ⟶
      markSubcomplex (markedHorizontalCoreDiagonal H) where
  hom := diagonalCellUnderlying H q
  map_mem {e} he := by
    apply (markedHorizontalCoreDiagonal_mem H _).2
    let a := SSet.yonedaEquiv e
    let θ := SSet.stdSimplex.objEquiv a.1
    let h := H.map θ.op
    have hm := h.map_mem he.2
    rw [SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv.symm (h.hom.app (op ⦋1⦌) a.2) ∈ (H.obj (op ⦋1⦌)).marked
    have heq :
        SSet.yonedaEquiv ((e ≫ (snd (sharp.obj (SSet.stdSimplex.obj q)) (H.obj (op q))).hom) ≫ h.hom) =
          h.hom.app (op ⦋1⦌) a.2 := by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      rfl
    rw [← heq, Equiv.symm_apply_apply]
    exact hm

/-- The original horizontal comparison relation for the sharp weights,
using every simplex operator in the ordinary simplex category. -/
theorem markedHorizontalDiagonalCell_dinatural {p q : SimplexCategory} (f : p ⟶ q) :
    sharp.obj (SSet.stdSimplex.obj p) ◁ H.map f.op ≫ markedHorizontalDiagonalCell H p =
      sharp.map (SSet.stdSimplex.map f) ▷ H.obj (op q) ≫ markedHorizontalDiagonalCell H q := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨t, a⟩
  let θ : d.unop ⟶ p := SSet.stdSimplex.objEquiv t
  change (H.map θ.op).hom.app d ((H.map f.op).hom.app d a) =
    (H.map (θ ≫ f).op).hom.app d a
  rw [op_comp, H.map_comp, MarkedSSet.comp_hom, NatTrans.comp_app]
  rfl

/-- The exact marked cocone data for the thin horizontal realization. -/
structure SharpHorizontalCellFamily (Z : MarkedSSet.{u}) where
  cell (q : SimplexCategory) : sharp.obj (stdSimplex.obj q) ⊗ H.obj (op q) ⟶ Z
  dinatural {p q : SimplexCategory} (f : p ⟶ q) :
    sharp.obj (stdSimplex.obj p) ◁ H.map f.op ≫ cell p =
      sharp.map (stdSimplex.map f) ▷ H.obj (op q) ≫ cell q

private def identitySimplex (d : SimplexCategoryᵒᵖ) : (stdSimplex.{u}.obj d.unop).obj d :=
  stdSimplex.objEquiv.symm (𝟙 d.unop)

private theorem identitySimplex_naturality {d e : SimplexCategoryᵒᵖ} (k : d ⟶ e) :
    (stdSimplex.{u}.obj d.unop).map k (identitySimplex d) =
      (stdSimplex.{u}.map k.unop).app e (identitySimplex e) := by
  apply stdSimplex.objEquiv.injective
  change k.unop ≫ stdSimplex.objEquiv.{u} (identitySimplex.{u} d) =
    stdSimplex.objEquiv.{u} (identitySimplex.{u} e) ≫ k.unop
  rw [show stdSimplex.objEquiv.{u} (identitySimplex.{u} d) = 𝟙 _ from Equiv.apply_symm_apply _ _,
    show stdSimplex.objEquiv.{u} (identitySimplex.{u} e) = 𝟙 _ from Equiv.apply_symm_apply _ _,
    Category.id_comp, Category.comp_id]

variable {Z : MarkedSSet.{u}} (s : SharpHorizontalCellFamily H Z)

private def markedHorizontalDiagonalDescUnderlying :
    markedBarDiagonalFunctor.obj (H ⋙ MarkedSSet.forget) ⟶ Z.obj where
  app d := ↾fun a ↦ (s.cell d.unop).hom.app d (identitySimplex d, a)
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    intro a
    let a' := (H.obj d).obj.map k a
    have hh := congrArg (fun m : _ ⟶ Z ↦ m.hom.app e (identitySimplex e, a')) (s.dinatural k.unop)
    change (s.cell e.unop).hom.app e (identitySimplex e, (H.map k).hom.app e a') =
      (s.cell d.unop).hom.app e ((stdSimplex.map k.unop).app e (identitySimplex e), a') at hh
    change (s.cell e.unop).hom.app e (identitySimplex e,
      (H.obj e).obj.map k ((H.map k).hom.app d a)) =
      Z.obj.map k ((s.cell d.unop).hom.app d (identitySimplex d, a))
    rw [← NatTrans.naturality_apply (H.map k).hom, hh, ← identitySimplex_naturality]
    let v : (sharp.obj (stdSimplex.obj d.unop) ⊗ H.obj (op d.unop)).obj.obj d :=
      ⟨identitySimplex d, a⟩
    have hv := (s.cell d.unop).hom.naturality_apply k v
    exact hv

/-- Descend a family respecting the original horizontal labels by evaluating
the chart on the identity simplex. -/
def markedHorizontalDiagonalDesc : markSubcomplex (markedHorizontalCoreDiagonal H) ⟶ Z where
  hom := markedHorizontalDiagonalDescUnderlying H s
  map_mem {e} he := by
    let d := op ⦋1⦌
    let a : (H.obj d).obj.obj d := SSet.yonedaEquiv
      (X := markedBarDiagonalFunctor.obj (H ⋙ MarkedSSet.forget)) e
    have ha := (markedHorizontalCoreDiagonal_mem H e).1 he
    let z : (Δ[1] : SSet.{u}) ⟶ (sharp.obj (stdSimplex.obj d.unop) ⊗ H.obj d).obj :=
      SSet.yonedaEquiv.symm (identitySimplex d, a)
    have hz : z ∈ (sharp.obj (stdSimplex.obj d.unop) ⊗ H.obj d).marked := by
      apply (mem_tensorObj_marked_iff _ _ _).2
      refine ⟨trivial, ?_⟩
      change z ≫ (snd (sharp.obj (stdSimplex.obj d.unop)) (H.obj d)).hom ∈ (H.obj d).marked
      unfold z
      rw [SSet.yonedaEquiv_symm_comp]
      exact ha
    have heq : e ≫ markedHorizontalDiagonalDescUnderlying H s = z ≫ (s.cell d.unop).hom := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      change (s.cell d.unop).hom.app d (identitySimplex d, a) =
        (s.cell d.unop).hom.app d (SSet.yonedaEquiv z)
      unfold z
      rw [Equiv.apply_symm_apply]
    exact heq.symm ▸ (s.cell d.unop).map_mem hz

/-- The descent acts on each chart by the originally specified map. -/
theorem markedHorizontalDiagonalCell_desc (q : SimplexCategory) :
    markedHorizontalDiagonalCell H q ≫ markedHorizontalDiagonalDesc H s = s.cell q := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨t, a⟩
  let θ : d.unop ⟶ q := stdSimplex.objEquiv t
  have h := congrArg (fun m : _ ⟶ Z ↦ m.hom.app d (identitySimplex d, a)) (s.dinatural θ)
  change (s.cell d.unop).hom.app d (identitySimplex d, (H.map θ.op).hom.app d a) =
    (s.cell q).hom.app d ((stdSimplex.map θ).app d (identitySimplex d), a) at h
  have ht : (stdSimplex.map θ).app d (identitySimplex d) = t := by
    apply stdSimplex.objEquiv.injective
    change stdSimplex.objEquiv.{u} (identitySimplex.{u} d) ≫ θ = θ
    rw [show stdSimplex.objEquiv.{u} (identitySimplex.{u} d) = 𝟙 _ from Equiv.apply_symm_apply _ _,
      Category.id_comp]
  rw [ht] at h
  exact h

/-- Diagonal maps are determined by their exact horizontal charts. -/
theorem markedHorizontalDiagonalCell_hom_ext
    {f g : markSubcomplex (markedHorizontalCoreDiagonal H) ⟶ Z}
    (h : ∀ q, markedHorizontalDiagonalCell H q ≫ f = markedHorizontalDiagonalCell H q ≫ g) :
    f = g := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  have w := congrArg (fun m : _ ⟶ Z ↦ m.hom.app d (identitySimplex d, a)) (h d.unop)
  change f.hom.app d ((H.map (stdSimplex.objEquiv.{u} (identitySimplex.{u} d)).op).hom.app d a) =
    g.hom.app d ((H.map (stdSimplex.objEquiv.{u} (identitySimplex.{u} d)).op).hom.app d a) at w
  rw [show stdSimplex.objEquiv.{u} (identitySimplex.{u} d) = 𝟙 _ from Equiv.apply_symm_apply _ _,
    op_id, H.map_id, MarkedSSet.id_hom, NatTrans.id_app] at w
  exact w

private def sharpWeightAt (X : MarkedSSet.{u}) : SimplexCategory ⥤ MarkedSSet.{u} where
  obj q := sharp.obj (stdSimplex.obj q) ⊗ X
  map f := sharp.map (stdSimplex.map f) ▷ X
  map_id q := by rw [CategoryTheory.Functor.map_id stdSimplex, sharp.map_id, id_whiskerRight]
  map_comp f g := by rw [stdSimplex.map_comp, sharp.map_comp, comp_whiskerRight]

/-- The tensor with the original sharp standard-simplex weights. -/
def sharpHorizontalRealizationBifunctor :
    SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ MarkedSSet.{u} where
  obj q := sharpWeightAt (H.obj q)
  map k :=
    { app q := sharp.obj (stdSimplex.obj q) ◁ H.map k
      naturality p q f := (whisker_exchange (sharp.map (stdSimplex.map f)) (H.map k)).symm }
  map_id q := by
    apply NatTrans.ext
    funext n
    change sharp.obj (stdSimplex.obj n) ◁ H.map (𝟙 q) = _
    rw [H.map_id, whiskerLeft_id]
    rfl
  map_comp f g := by
    apply NatTrans.ext
    funext n
    change sharp.obj (stdSimplex.obj n) ◁ H.map (f ≫ g) = _
    rw [H.map_comp, whiskerLeft_comp]
    rfl

/-- Realization with the sharp standard-simplex weights over all
horizontal simplex operators gives exactly the marked diagonal
whose marks come from the horizontal coefficient cores. -/
def sharpHorizontalRealizationIso :
    coend (sharpHorizontalRealizationBifunctor H) ≅ markSubcomplex (markedHorizontalCoreDiagonal H) := by
  let W := sharpHorizontalRealizationBifunctor H
  let s : SharpHorizontalCellFamily H (coend W) :=
    { cell := coend.ι W
      dinatural := fun f ↦ coend.condition W f }
  let a := coend.desc (F := W) (markedHorizontalDiagonalCell H) (fun {_ _} k ↦ markedHorizontalDiagonalCell_dinatural H k)
  let b := markedHorizontalDiagonalDesc H s
  refine ⟨a, b, ?_, ?_⟩
  · apply coend.hom_ext (F := W)
    intro q
    rw [← Category.assoc, coend.ι_desc, Category.comp_id]
    exact markedHorizontalDiagonalCell_desc H s q
  · apply markedHorizontalDiagonalCell_hom_ext H
    intro q
    rw [← Category.assoc, markedHorizontalDiagonalCell_desc, Category.comp_id]
    exact coend.ι_desc _ _ _

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
