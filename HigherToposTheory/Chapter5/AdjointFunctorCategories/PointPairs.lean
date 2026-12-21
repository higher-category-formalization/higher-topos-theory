module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C D : SSet.{u}}

abbrev Pt : SSet.{u} := Δ[0]

private def δ₀ (X : SSet.{u}) : X ⟶ X ⊗ Pt := atPoint X (𝟙 _)

private theorem fst_δ₀ (X : SSet.{u}) : fst X Pt ≫ δ₀ X = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [δ₀, Category.assoc, atPoint_fst, Category.comp_id, Category.id_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem vert_decode {X Y : SSet.{u}} (p : Pt ⟶ functorSimplicialSet X Y) :
    functorSimplicialSetVertexEquiv X Y (SSet.yonedaEquiv p) = δ₀ X ≫ uncurry p := by
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso
    (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u}))
  let i := (Iso.refl X ⊗ᵢ e) ≪≫ ρ_ X
  change i.inv ≫ uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv p)) ≫ 𝟙 Y = _
  rw [Equiv.symm_apply_apply, Category.comp_id]
  suffices i.inv = δ₀ X by rw [this]
  suffices i.hom = fst X Pt by
    apply (cancel_mono i.hom).1
    rw [i.inv_hom_id]
    exact (atPoint_fst X (𝟙 Pt)).symm.trans (congrArg (δ₀ X ≫ ·) this.symm)
  change (Iso.refl X ⊗ᵢ e).hom ≫ (ρ_ X).hom = fst X Pt
  rw [CartesianMonoidalCategory.fst_def]
  rfl

private def embed {X Y : SSet.{u}} (f : X ⟶ Y) : Pt ⟶ functorSimplicialSet X Y :=
  curry (fst X Pt ≫ f)

private theorem vert_embed {X Y : SSet.{u}} (f : X ⟶ Y) :
    functorSimplicialSetVertexEquiv X Y (SSet.yonedaEquiv (embed f)) = f := by
  rw [vert_decode, embed, uncurry_curry, δ₀, ← Category.assoc, atPoint_fst, Category.id_comp]

private def leftPoint {f : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g) :
    Pt ⟶ (FunLeft C D : SSet) :=
  SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv (embed f),
    (mem_fullSubcategory_obj_zero _ _).2 ⟨g, by
      change IsQuasicategoryLeftAdjoint
        (functorSimplicialSetVertexEquiv C D (SSet.yonedaEquiv (embed f))) g
      rwa [vert_embed]⟩⟩

private def rightPointUnop {f : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g) :
    Pt ⟶ (FunRight D C : SSet) :=
  SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv (embed g),
    (mem_fullSubcategory_obj_zero _ _).2 ⟨f, by
      change IsQuasicategoryLeftAdjoint f
        (functorSimplicialSetVertexEquiv D C (SSet.yonedaEquiv (embed g)))
      rwa [vert_embed]⟩⟩

private def rightPoint {f : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g) :
    Pt ⟶ (FunRight D C : SSet).op :=
  (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (rightPointUnop h)

private theorem leftPoint_inclusion {f : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g) :
    leftPoint h ≫ (FunLeft C D).ι = embed f := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, leftPoint, Equiv.apply_symm_apply]
  rfl

private theorem rightPointUnop_inclusion {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) :
    rightPointUnop h ≫ (FunRight D C).ι = embed g := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, rightPointUnop, Equiv.apply_symm_apply]
  rfl

private theorem leftFamily_leftPoint {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) :
    leftFamily (leftPoint h) = fst C Pt ≫ f := by
  rw [leftFamily, leftPoint_inclusion, embed, uncurry_curry]

private theorem rightFamily_rightPoint {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) :
    rightFamily (rightPoint h) = fst D Pt.op ≫ g := by
  unfold rightFamily rightPoint
  rw [Functor.map_comp, Category.assoc, ← Functor.comp_map,
    opFunctorCompOpFunctorIso.hom.naturality_assoc, Functor.id_map, rightPointUnop_inclusion]
  simp only [embed, uncurry_natural_left, uncurry_curry]
  rw [← Category.assoc (D ◁ _) (D ◁ _) (fst D Pt ≫ g), ← MonoidalCategory.whiskerLeft_comp,
    ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]

private theorem composite_points {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) :
    composite (leftPoint h) (rightPoint h) = fst C (T Pt) ≫ f ≫ g := by
  rw [composite, rightFamily_rightPoint, CartesianMonoidalCategory.lift_fst_assoc,
    leftFamily_leftPoint, CartesianMonoidalCategory.whiskerLeft_fst_assoc, Category.assoc]

private def pointFamilies {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) (η : AdjunctionUnitTransformation f g) :
    Families C D Pt where
  left := leftPoint h
  right := rightPoint h
  unitFamily :=
    { h := (fst C (T Pt) ▷ (Δ[1] : SSet.{u})) ≫ η.h
      h₀ := by
        change IntervalCorrespondence.intervalFace (C ⊗ T Pt) 0 ≫ _ = _
        rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
        exact (congrArg (fst C (T Pt) ≫ ·) η.h₀).trans (Category.comp_id _)
      h₁ := by
        change IntervalCorrespondence.intervalFace (C ⊗ T Pt) 1 ≫ _ = _
        rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc, composite_points]
        exact congrArg (fst C (T Pt) ≫ ·) η.h₁
      rel := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨_, h⟩, _⟩
        exact False.elim h }

variable [C.Quasicategory]

private theorem pointFamilies_pointwise {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) (η : AdjunctionUnitTransformation f g)
    (hu : η.IsUnit) : (pointFamilies h η).IsPointwiseUnit := by
  intro a
  have h₀ : leftAt (leftPoint h) a = f := by
    rw [leftAt, leftFamily_leftPoint, ← Category.assoc, atPoint_fst, Category.id_comp]
  have h₁ : rightAt (rightPoint h) a = g := by
    rw [rightAt, rightFamily_rightPoint, ← Category.assoc, atPoint_fst, Category.id_comp]
  change IsUniversalUnit (leftAt (leftPoint h) a) (rightAt (rightPoint h) a)
    ((pointFamilies h η).unit a).h
  have hb : ((pointFamilies h η).unit a).h = η.h := by
    change (_ ▷ (Δ[1] : SSet.{u})) ≫ (fst C (T Pt) ▷ _) ≫ η.h = η.h
    rw [← comp_whiskerRight_assoc, atPoint_fst, id_whiskerRight, Category.id_comp]
  rw [h₀, h₁, hb]
  exact ⟨η, rfl, hu⟩

variable [D.Quasicategory]

theorem lift_adjoint_pair {f : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g) :
    ∃ p : (Paired C D) _⦋0⦌,
      p.val.left ≫ (FunLeft C D).ι = embed f ∧
        p.val.right = rightPoint h := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  exact ⟨⟨pointFamilies h η, pointFamilies_pointwise h η hη⟩,
    leftPoint_inclusion h, rfl⟩

omit [C.Quasicategory] [D.Quasicategory] in
private theorem rightPoint_vertex {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) :
    SSet.opObjEquiv (SSet.yonedaEquiv (rightPoint h)) = SSet.yonedaEquiv (rightPointUnop h) := by
  rw [rightPoint, SSet.yonedaEquiv_comp, opFunctor_map, Equiv.apply_symm_apply]
  have hp : SSet.opObjEquiv (SSet.yonedaEquiv ((stdSimplex.opIso.{u} ⦋0⦌).inv)) =
      SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
    apply SSet.yonedaEquiv.symm.injective
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hp, ← SSet.yonedaEquiv_comp, Category.id_comp]

theorem leftEndpoint_surj_vertices :
    Function.Surjective ((leftEndpoint C D).app (op ⦋0⦌)) := by
  intro x
  let f := functorSimplicialSetVertexEquiv C D x.val
  have hx := (mem_fullSubcategory_obj_zero _ x.val).1 x.property
  obtain ⟨g, h⟩ : ∃ g, IsQuasicategoryLeftAdjoint f g := hx
  obtain ⟨p, hp, _⟩ := lift_adjoint_pair h
  refine ⟨p, ?_⟩
  apply Subtype.ext
  apply (functorSimplicialSetVertexEquiv C D).injective
  change functorSimplicialSetVertexEquiv C D (SSet.yonedaEquiv p.val.left).val = f
  calc
    _ = functorSimplicialSetVertexEquiv C D
        (SSet.yonedaEquiv (p.val.left ≫ (FunLeft C D).ι)) :=
      congrArg _ (SSet.yonedaEquiv_comp p.val.left (FunLeft C D).ι).symm
    _ = f := by rw [hp, vert_embed]

theorem rightEndpoint_surj_vertices :
    Function.Surjective ((rightEndpoint C D).app (op ⦋0⦌)) := by
  intro x
  let v := SSet.opObjEquiv x
  let g := functorSimplicialSetVertexEquiv D C v.val
  have hx := (mem_fullSubcategory_obj_zero _ v.val).1 v.property
  obtain ⟨f, h⟩ : ∃ f, IsQuasicategoryLeftAdjoint f g := hx
  obtain ⟨p, _, hp⟩ := lift_adjoint_pair h
  refine ⟨p, ?_⟩
  apply SSet.opObjEquiv.injective
  change SSet.opObjEquiv (SSet.yonedaEquiv p.val.right) = v
  rw [hp, rightPoint_vertex]
  apply Subtype.ext
  apply (functorSimplicialSetVertexEquiv D C).injective
  change functorSimplicialSetVertexEquiv D C (SSet.yonedaEquiv (rightPointUnop h)).val = g
  calc
    _ = functorSimplicialSetVertexEquiv D C
        (SSet.yonedaEquiv (rightPointUnop h ≫ (FunRight D C).ι)) :=
      congrArg _ (SSet.yonedaEquiv_comp (rightPointUnop h) (FunRight D C).ι).symm
    _ = g := by rw [rightPointUnop_inclusion, vert_embed]

end

end HigherToposTheory.AdjointFunctorCategories
