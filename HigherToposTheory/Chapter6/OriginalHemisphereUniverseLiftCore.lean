module

public import HigherToposTheory.Chapter6.OriginalHemispherePresheafExactness
import all HigherToposTheory.Chapter6.OriginalHemispherePresheafExactness
public import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import all HigherToposTheory.Chapter5.AccessiblePresheafLocalization
public import HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.IndAmbientCones
public import HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter6.SquareShapeComparison

/-!
# Universe-lift transport of pointed exactness (HTT Remark 6.5.1.5)

This module proves that the universe-lift functor `SSet.uliftFunctor.{w, u}`
(`IndAmbient.lift.{u, w}`) preserves and reflects:
- limit diagrams (`isLimitDiagram_liftLeftCone_iff`),
- simplicial resolutions (`isSimplicialResolution_liftAugmented_iff`),
- Čech nerves (`isCechNerve_liftAugmented_iff`, `isCechNerveOf_liftAugmented_iff`),
- effective epimorphisms (`isEffectiveEpimorphism_liftEdge_iff`),
- kernel squares (`liftKernelSquare`, `descendKernelSquare`),
- exact pointed pairs (`isExactPointedPair_lift_iff`),

yielding pointwise exactness detection in `PresheafAmbient.presheaves.{u, w} A`
via evaluation in `spaces.{u}` (`isExactPointedPair_presheafAmbient_iff`,
`isExactPointedPair_presheafAmbient_of_pointwise_pointSurjective`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

section UniverseLift

open IndAmbient (lift liftCone isColimitDiagram_liftCone_iff)

/-- Degreewise universe lift commutes strictly with `SSet.opFunctor`. -/
def uliftOpIso (X : SSet.{u}) :
    (lift.{u, w}.obj X).op ≅ lift.{u, w}.obj X.op :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up x.down
      invFun := fun x ↦ ULift.up x.down
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

/-- `uliftOpIso` is natural in `X`. -/
theorem uliftOpIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.opFunctor.map (lift.{u, w}.map f) ≫ (uliftOpIso.{u, w} Y).hom =
      (uliftOpIso.{u, w} X).hom ≫ lift.{u, w}.map (SSet.opFunctor.map f) := by
  rfl

/-- Lift a left cone `Δ⁰ ★ K ⟶ B` to `Δ⁰ ★ lift(K) ⟶ lift(B)` via opposite cones. -/
def liftLeftCone {K B : SSet.{u}} (c : simplicialLeftCone K ⟶ B) :
    simplicialLeftCone (lift.{u, w}.obj K) ⟶ lift.{u, w}.obj B :=
  (SSet.opFunctorCompOpFunctorIso.app _).inv ≫
    SSet.opFunctor.map
      ((simplicialLeftConeOpIso (lift.{u, w}.obj K)).hom ≫
        simplicialRightConeFunctor.map (uliftOpIso.{u, w} K).hom ≫
        liftCone.{u, w} (oppositeLimitConeDiagram c) ≫
        (uliftOpIso.{u, w} B).inv) ≫
    (SSet.opFunctorCompOpFunctorIso.app _).hom

/-- `oppositeLimitConeDiagram (liftLeftCone c)` equals the transported `liftCone` of
`oppositeLimitConeDiagram c`. -/
theorem oppositeLimitConeDiagram_liftLeftCone {K B : SSet.{u}} (c : simplicialLeftCone K ⟶ B) :
    oppositeLimitConeDiagram (liftLeftCone.{u, w} c) =
      simplicialRightConeFunctor.map (uliftOpIso.{u, w} K).hom ≫
        liftCone.{u, w} (oppositeLimitConeDiagram c) ≫ (uliftOpIso.{u, w} B).inv := by
  let g : (simplicialLeftCone (lift.{u, w}.obj K)).op ⟶ (lift.{u, w}.obj B).op :=
    (simplicialLeftConeOpIso (lift.{u, w}.obj K)).hom ≫
      simplicialRightConeFunctor.map (uliftOpIso.{u, w} K).hom ≫
      liftCone.{u, w} (oppositeLimitConeDiagram c) ≫ (uliftOpIso.{u, w} B).inv
  have hOp : SSet.opFunctor.map (liftLeftCone.{u, w} c) = g := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  unfold oppositeLimitConeDiagram
  rw [hOp]
  dsimp only [g]
  rw [Iso.inv_hom_id_assoc]
  rfl

/-- A left cone is limiting iff its universe lift `liftLeftCone` is limiting. -/
theorem isLimitDiagram_liftLeftCone_iff {K B : SSet.{u}} [B.Quasicategory]
    (c : simplicialLeftCone K ⟶ B) :
    IsLimitDiagram (liftLeftCone.{u, w} c) ↔ IsLimitDiagram c := by
  let : (lift.{u, w}.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  let : B.op.Quasicategory := quasicategory_op
  let : (lift.{u, w}.obj B).op.Quasicategory := quasicategory_op
  let : (lift.{u, w}.obj B.op).Quasicategory := (quasicategory_ulift_iff B.op).2 inferInstance
  rw [isLimitDiagram_iff_isColimitDiagram_opposite, isLimitDiagram_iff_isColimitDiagram_opposite,
    oppositeLimitConeDiagram_liftLeftCone]
  calc IsColimitDiagram (simplicialRightConeFunctor.map (uliftOpIso.{u, w} K).hom ≫
          liftCone.{u, w} (oppositeLimitConeDiagram c) ≫ (uliftOpIso.{u, w} B).inv)
      ↔ IsColimitDiagram ((simplicialRightConeFunctor.map (uliftOpIso.{u, w} K).hom ≫
          liftCone.{u, w} (oppositeLimitConeDiagram c)) ≫ (uliftOpIso.{u, w} B).inv) := by
        simp only [Category.assoc]
    _ ↔ IsColimitDiagram (simplicialRightConeFunctor.map (uliftOpIso.{u, w} K).hom ≫
          liftCone.{u, w} (oppositeLimitConeDiagram c)) :=
        isColimitDiagram_comp_iff_of_isCategoricalEquivalence
          (SimplicialMap.IsCategoricalEquivalence.of_isIso (uliftOpIso.{u, w} B).inv) _
    _ ↔ IsColimitDiagram (liftCone.{u, w} (oppositeLimitConeDiagram c)) :=
        (isColimitDiagram_restrict_iff (isCofinal_of_isIso (uliftOpIso.{u, w} K).hom) _).symm
    _ ↔ IsColimitDiagram (oppositeLimitConeDiagram c) :=
        isColimitDiagram_liftCone_iff (oppositeLimitConeDiagram c)

/-- Lift an edge `e : Edge a b` in `C` to an edge in `lift.{u, w}.obj C`. -/
def liftEdge {C : SSet.{u}} {a b : C _⦋0⦌} (e : Edge a b) :
    Edge (X := lift.{u, w}.obj C) (ULift.up a) (ULift.up b) where
  edge := ULift.up e.edge
  src_eq := congrArg ULift.up e.src_eq
  tgt_eq := congrArg ULift.up e.tgt_eq

/-- Descend an edge in `lift.{u, w}.obj C` back to `C`. -/
def descendEdge {C : SSet.{u}} {a b : (lift.{u, w}.obj C) _⦋0⦌} (e : Edge a b) :
    Edge (X := C) a.down b.down where
  edge := e.edge.down
  src_eq := congrArg ULift.down e.src_eq
  tgt_eq := congrArg ULift.down e.tgt_eq

theorem liftEdge_descendEdge {C : SSet.{u}} {a b : (lift.{u, w}.obj C) _⦋0⦌} (e : Edge a b) :
    liftEdge.{u, w} (descendEdge e) = e :=
  Edge.ext rfl

/-- Lift a `PointedVertex` along `SSet.uliftFunctor.{w, u}`. -/
def liftPointedVertex {C : SSet.{u}} {t : C _⦋0⦌} (A : PointedVertex C t) :
    PointedVertex (lift.{u, w}.obj C) (ULift.up t) where
  obj := ULift.up A.obj
  point := liftEdge.{u, w} A.point

/-- Descend a `PointedVertex` from `lift.{u, w}.obj C` to `C`. -/
def descendPointedVertex {C : SSet.{u}} {t : (lift.{u, w}.obj C) _⦋0⦌}
    (A : PointedVertex (lift.{u, w}.obj C) t) :
    PointedVertex C t.down where
  obj := A.obj.down
  point := descendEdge A.point

/-- Composition of edges in `HomotopyCategory` is preserved and reflected by `liftEdge`. -/
theorem homMk_liftEdge_comp_eq_iff {C : SSet.{u}} [C.Quasicategory]
    {a b c : C _⦋0⦌} (e₁ : Edge a b) (e₂ : Edge b c) (e₃ : Edge a c) :
    HomotopyCategory.homMk (liftEdge.{u, w} e₁) ≫ HomotopyCategory.homMk (liftEdge.{u, w} e₂) =
        HomotopyCategory.homMk (liftEdge.{u, w} e₃) ↔
      HomotopyCategory.homMk e₁ ≫ HomotopyCategory.homMk e₂ = HomotopyCategory.homMk e₃ := by
  let : (lift.{u, w}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  constructor
  · intro h
    obtain ⟨σ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
    exact HomotopyCategory.homMk_comp_homMk
      { simplex := σ.simplex.down
        d₂ := congrArg ULift.down σ.d₂
        d₀ := congrArg ULift.down σ.d₀
        d₁ := congrArg ULift.down σ.d₁ }
  · intro h
    obtain ⟨σ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
    exact HomotopyCategory.homMk_comp_homMk
      { simplex := ULift.up σ.simplex
        d₂ := congrArg ULift.up σ.d₂
        d₀ := congrArg ULift.up σ.d₀
        d₁ := congrArg ULift.up σ.d₁ }

/-- Lift a `PointedMorphism` along `SSet.uliftFunctor.{w, u}`. -/
def liftPointedMorphism {C : SSet.{u}} [C.Quasicategory] {t : C _⦋0⦌}
    {A B : PointedVertex C t} (α : PointedMorphism A B) :
    PointedMorphism (liftPointedVertex.{u, w} A) (liftPointedVertex.{u, w} B) where
  edge := liftEdge.{u, w} α.edge
  pointed := (homMk_liftEdge_comp_eq_iff A.point α.edge B.point).2 α.pointed

/-- Descend a `PointedMorphism` from `lift.{u, w}.obj C` to `C`. -/
def descendPointedMorphism {C : SSet.{u}} [C.Quasicategory]
    {t : (lift.{u, w}.obj C) _⦋0⦌} {A B : PointedVertex (lift.{u, w}.obj C) t}
    (α : PointedMorphism A B) :
    PointedMorphism (descendPointedVertex A) (descendPointedVertex B) where
  edge := descendEdge α.edge
  pointed := (homMk_liftEdge_comp_eq_iff (descendEdge A.point) (descendEdge α.edge)
    (descendEdge B.point)).1 (by
      rcases t with ⟨t⟩
      rcases A with ⟨⟨a⟩, pa⟩
      rcases B with ⟨⟨b⟩, pb⟩
      have hpa : liftEdge.{u, w} (descendEdge pa) = pa := Edge.ext rfl
      have hα : liftEdge.{u, w} (descendEdge α.edge) = α.edge := Edge.ext rfl
      have hpb : liftEdge.{u, w} (descendEdge pb) = pb := Edge.ext rfl
      rw [hpa, hα, hpb]
      exact α.pointed)

/-- Canonical isomorphism between `lift(N(Δ_+)ᵒᵖ)` and `N(Δ_+)ᵒᵖ` in the larger universe. -/
def uliftAugmentedIndexIso :
    lift.{u, w}.obj augmentedSimplicialObjectIndex.{u} ≅
      augmentedSimplicialObjectIndex.{max u w} :=
  let F : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ ⥤
      (AsSmall.{max u w} AugmentedSimplexCategory)ᵒᵖ :=
    (AsSmall.down ⋙ AsSmall.up).op
  let G : (AsSmall.{max u w} AugmentedSimplexCategory)ᵒᵖ ⥤
      (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
    (AsSmall.down ⋙ AsSmall.up).op
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ x.down ⋙ F
      invFun := fun x ↦ ULift.up (x ⋙ G)
      left_inv := fun x ↦ by
        apply ULift.ext
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
      right_inv := fun x ↦
        ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl) })
    (by
      intro d₁ d₂ f
      ext x
      exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl))

/-- Canonical isomorphism between `lift(N(Δ)ᵒᵖ)` and `N(Δ)ᵒᵖ` in the larger universe. -/
def uliftSimplexIndexIso :
    lift.{u, w}.obj (simplexCategoryNerve.{u}).op ≅
      (simplexCategoryNerve.{max u w}).op :=
  let F : AsSmall.{u} SimplexCategory ⥤ AsSmall.{max u w} SimplexCategory :=
    AsSmall.down ⋙ AsSmall.up
  let G : AsSmall.{max u w} SimplexCategory ⥤ AsSmall.{u} SimplexCategory :=
    AsSmall.down ⋙ AsSmall.up
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ x.down ⋙ F
      invFun := fun x ↦ ULift.up (x ⋙ G)
      left_inv := fun x ↦ by
        apply ULift.ext
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
      right_inv := fun x ↦
        ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl) })
    (by
      intro d₁ d₂ f
      ext x
      exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl))

/-- Canonical isomorphism between `lift(N(FaceCospan))` and `N(FaceCospan)` in the larger universe. -/
def uliftFaceCospanIso :
    lift.{u, w}.obj (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≅
      nerve SimplicialObjectRestriction.FaceCospan.{max u w} :=
  let F : SimplicialObjectRestriction.FaceCospan.{u} ⥤
      SimplicialObjectRestriction.FaceCospan.{max u w} :=
    AsSmall.down ⋙ AsSmall.up
  let G : SimplicialObjectRestriction.FaceCospan.{max u w} ⥤
      SimplicialObjectRestriction.FaceCospan.{u} :=
    AsSmall.down ⋙ AsSmall.up
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ x.down ⋙ F
      invFun := fun x ↦ ULift.up (x ⋙ G)
      left_inv := fun x ↦ by
        apply ULift.ext
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
      right_inv := fun x ↦
        ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl) })
    (by
      intro d₁ d₂ f
      apply ConcreteCategory.hom_ext
      intro x
      exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))

/-- Canonical isomorphism between `lift(Λ[2, 2])` and `Λ[2, 2]` in the larger universe. -/
def uliftHorn22Iso :
    lift.{u, w}.obj (Λ[2, 2] : SSet.{u}) ≅ (Λ[2, 2] : SSet.{max u w}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

/-- Canonical isomorphism between `Δ[1] ⊗ Δ[1]` in `max u w` and `lift(Δ[1] ⊗ Δ[1])`. -/
def uliftSquareIso :
    ((Δ[1] : SSet.{max u w}) ⊗ Δ[1]) ≅ lift.{u, w}.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun p ↦ ULift.up (stdSimplex.objEquiv.symm (stdSimplex.objEquiv p.1),
        stdSimplex.objEquiv.symm (stdSimplex.objEquiv p.2))
      invFun := fun p ↦ (stdSimplex.objEquiv.symm (stdSimplex.objEquiv p.down.1),
        stdSimplex.objEquiv.symm (stdSimplex.objEquiv p.down.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

/-- Two simplicial maps into the nerve of a thin category are equal iff they agree on vertices. -/
private theorem nerve_hom_ext_of_isThin {C : Type u} [Category.{v} C] [Quiver.IsThin C]
    {X : SSet.{max u v}} {f g : X ⟶ nerve C}
    (h : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    apply ConcreteCategory.hom_ext
    intro x
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    have hf := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) x
    have hg := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) x
    exact congrArg (fun (y : ComposableArrows C 0) ↦ y.obj 0) (hf.symm.trans ((h _).trans hg))

set_option maxHeartbeats 600000 in
/-- An endomorphism of `augmentedSimplicialObjectIndex` that fixes `simplicialObjectAugmentationInclusion`
and `simplicialObjectAugmentationPoint` is the identity. -/
private theorem augmentedIndex_endo_eq_id
    (φ : augmentedSimplicialObjectIndex.{u} ⟶ augmentedSimplicialObjectIndex.{u})
    (hInl : simplicialObjectAugmentationInclusion ≫ φ = simplicialObjectAugmentationInclusion)
    (hInr : simplicialObjectAugmentationPoint ≫ φ = simplicialObjectAugmentationPoint) :
    φ = 𝟙 _ := by
  have hStar : φ.app (op ⦋0⦌) (nerveVertex (op (AsSmall.up.obj WithInitial.star))) =
      nerveVertex (op (AsSmall.up.obj WithInitial.star)) := by
    have h := congrArg SSet.yonedaEquiv hInr
    rw [simplicialObjectAugmentationPoint, SSet.const_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h
    exact h
  have hOfObj (m : SimplexCategory) :
      φ.app (op ⦋0⦌) (nerveVertex (op (AsSmall.up.obj (WithInitial.of m)))) =
        nerveVertex (op (AsSmall.up.obj (WithInitial.of m))) := by
    let v : (simplexCategoryNerve.{u}).op _⦋0⦌ :=
      SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj m))
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hInl (op ⦋0⦌)) v
    have hVal : simplicialObjectAugmentationInclusion.app (op ⦋0⦌) v =
        nerveVertex (op (AsSmall.up.obj (WithInitial.of m))) := by
      rw [simplicialObjectAugmentationInclusion_eq]
      apply ComposableArrows.ext₀
      change op (AsSmall.up.obj (WithInitial.of (AsSmall.down.obj
        (((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌) v).obj 0).unop))) = _
      have : (((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌) v).obj 0).unop =
          AsSmall.up.obj m := by
        have h1 := nerveOpIso_hom_app_obj (AsSmall.{u} SimplexCategory)
          (nerveVertex (op (AsSmall.up.obj m))) 0
        have h2 : (nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌) v =
            nerveVertex (op (AsSmall.up.obj m)) := by
          apply ((nerveOpIso (AsSmall.{u} SimplexCategory)).app (op ⦋0⦌)).toEquiv.injective
          change ((nerveOpIso _).inv ≫ (nerveOpIso _).hom).app (op ⦋0⦌) v = _
          rw [Iso.inv_hom_id]
          apply SSet.opObjEquiv.injective
          apply ComposableArrows.ext₀
          exact h1.symm
        rw [h2]; rfl
      rw [this]; rfl
    rw [← hVal]
    exact hv
  have hOfEdge {m₁ m₂ : SimplexCategory} (f : m₂ ⟶ m₁) :
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁
        ((AsSmall.up.map (WithInitial.incl.map f)).op :
          (op (AsSmall.up.obj (WithInitial.of m₁)) : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) ⟶
            op (AsSmall.up.obj (WithInitial.of m₂)))) =
        ComposableArrows.mk₁ ((AsSmall.up.map (WithInitial.incl.map f)).op) := by
    let eN : (nerve (AsSmall.{u} SimplexCategory)ᵒᵖ) _⦋1⦌ :=
      ComposableArrows.mk₁ (AsSmall.up.map f).op
    let e : (simplexCategoryNerve.{u}).op _⦋1⦌ :=
      (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋1⦌) eN
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app hInl (op ⦋1⦌)) e
    have hVal : simplicialObjectAugmentationInclusion.app (op ⦋1⦌) e =
        ComposableArrows.mk₁ ((AsSmall.up.map (WithInitial.incl.map f)).op) := by
      rw [simplicialObjectAugmentationInclusion_eq]
      have hInv : (nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋1⦌) e = eN := by
        dsimp only [e]
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (nerveOpIso (AsSmall.{u} SimplexCategory)).hom_inv_id (op ⦋1⦌)) eN
      change (nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op).app
        (op ⦋1⦌) ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋1⦌) e) = _
      rw [hInv]
      refine ComposableArrows.ext₁ rfl rfl ?_
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
    rw [← hVal]
    exact he
  apply SSet.hom_ext
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    apply ConcreteCategory.hom_ext
    intro x
    have hObj (i : Fin (n + 1)) : (φ.app (op ⦋n⦌) x).obj i = x.obj i := by
      have hNat := ConcreteCategory.congr_hom
        (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) x
      have h0 : augmentedSimplicialObjectIndex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x =
          nerveVertex (x.obj i) := ComposableArrows.ext₀ rfl
      have h1 : (φ.app (op ⦋n⦌) x).obj i =
          (φ.app (op ⦋0⦌) (nerveVertex (x.obj i))).obj 0 := by
        change (augmentedSimplicialObjectIndex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
          (φ.app (op ⦋n⦌) x)).obj 0 = _
        have hN : augmentedSimplicialObjectIndex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
            (φ.app (op ⦋n⦌) x) = φ.app (op ⦋0⦌) (nerveVertex (x.obj i)) := by
          rw [← h0]; exact hNat.symm
        exact congrArg (fun z : ComposableArrows _ 0 ↦ z.obj 0) hN
      rw [h1]
      rcases x.obj i with ⟨⟨y⟩⟩
      cases y with
      | star => exact congrArg (fun z : ComposableArrows _ 0 ↦ z.obj 0) hStar
      | of m => exact congrArg (fun z : ComposableArrows _ 0 ↦ z.obj 0) (hOfObj m)
    refine ComposableArrows.ext hObj fun i hi ↦ ?_
    change i < n at hi
    let i0 : Fin (n + 1) := ⟨i, Nat.lt_succ_of_lt hi⟩
    let i1 : Fin (n + 1) := ⟨i + 1, Nat.succ_lt_succ hi⟩
    let stepHom : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨fun j : Fin 2 ↦
      if j = 0 then i0 else i1, by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact le_rfl
        · exact Nat.le_succ i
        · exact absurd hab (by decide)
        · exact le_rfl⟩
    have hNat := ConcreteCategory.congr_hom (φ.naturality stepHom.op) x
    let g := x.map' i (i + 1)
    have hEdgeEq : augmentedSimplicialObjectIndex.{u}.map stepHom.op x = ComposableArrows.mk₁ g := by
      refine ComposableArrows.ext₁ rfl rfl ?_
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
    rcases hB : x.obj i1 with ⟨⟨y₁⟩⟩
    cases y₁ with
    | star =>
      have hStarEnd : (φ.app (op ⦋n⦌) x).obj i1 = op (AsSmall.up.obj WithInitial.star) :=
        (hObj i1).trans hB
      have hSub : ∀ (u v : (φ.app (op ⦋n⦌) x).obj i0 ⟶ (φ.app (op ⦋n⦌) x).obj i1), u = v := by
        intro u v
        apply Quiver.Hom.unop_inj
        have h1 : (u ≫ eqToHom hStarEnd).unop = (v ≫ eqToHom hStarEnd).unop := by
          apply ULift.ext
          exact WithInitial.starInitial.hom_ext _ _
        have h2 : u ≫ eqToHom hStarEnd = v ≫ eqToHom hStarEnd := Quiver.Hom.unop_inj h1
        exact congrArg Quiver.Hom.unop ((cancel_mono (eqToHom hStarEnd)).1 h2)
      exact hSub _ _
    | of m₂ =>
      rcases hA : x.obj i0 with ⟨⟨y₀⟩⟩
      cases y₀ with
      | star =>
        exfalso
        exact WithInitial.false_of_to_star (eqToHom hA.symm ≫ g ≫ eqToHom hB).unop.down
      | of m₁ =>
        let g' : op (AsSmall.up.obj (WithInitial.of m₁)) ⟶
            op (AsSmall.up.obj (WithInitial.of m₂)) :=
          eqToHom hA.symm ≫ g ≫ eqToHom hB
        have hEqMk : ComposableArrows.mk₁ g = ComposableArrows.mk₁ g' := by
          refine ComposableArrows.ext₁ hA hB ?_
          simp [g']
        have hFix := hOfEdge g'.unop.down
        have hFix' : φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g) = ComposableArrows.mk₁ g := by
          rw [hEqMk]; exact hFix
        have hComp : augmentedSimplicialObjectIndex.{u}.map stepHom.op (φ.app (op ⦋n⦌) x) =
            ComposableArrows.mk₁ g := by
          have h1 : augmentedSimplicialObjectIndex.{u}.map stepHom.op (φ.app (op ⦋n⦌) x) =
              φ.app (op ⦋1⦌) (augmentedSimplicialObjectIndex.{u}.map stepHom.op x) := hNat.symm
          rw [h1, hEdgeEq, hFix']
        have hMapEq : ∀ (u v : ComposableArrows (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ 1)
            (huv : u = v),
            u.map' 0 1 = eqToHom (congrArg (fun z ↦ z.obj 0) huv) ≫ v.map' 0 1 ≫
              eqToHom (congrArg (fun z ↦ z.obj 1) huv).symm := by
          rintro u _ rfl; simp
        exact hMapEq _ _ hComp

/-- Lift an augmented simplicial object along `SSet.uliftFunctor.{w, u}`. -/
def liftAugmented {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    AugmentedSimplicialObjectIn (lift.{u, w}.obj C) :=
  uliftAugmentedIndexIso.{u, w}.inv ≫ lift.{u, w}.map V

/-- Descend an augmented simplicial object from `lift.{u, w}.obj C` to `C`. -/
def descendAugmented {C : SSet.{u}} (V : AugmentedSimplicialObjectIn (lift.{u, w}.obj C)) :
    AugmentedSimplicialObjectIn C :=
  (fullyFaithfulSSetULift.{u, w}).preimage (uliftAugmentedIndexIso.{u, w}.hom ≫ V)

theorem liftAugmented_descendAugmented {C : SSet.{u}}
    (V : AugmentedSimplicialObjectIn (lift.{u, w}.obj C)) :
    liftAugmented.{u, w} (descendAugmented V) = V := by
  unfold liftAugmented descendAugmented
  rw [(fullyFaithfulSSetULift.{u, w}).map_preimage, Iso.inv_hom_id_assoc]

private theorem liftCone_inl {K B : SSet.{u}} (c : simplicialRightCone K ⟶ B) :
    simplicialJoinInl (lift.{u, w}.obj K) Δ[0] ≫ IndAmbient.liftCone.{u, w} c =
      lift.{u, w}.map (simplicialJoinInl K Δ[0] ≫ c) :=
  IndAmbient.liftCone_diagram c

private theorem liftCone_postcomp {K B D : SSet.{u}} (c : simplicialRightCone K ⟶ B) (g : B ⟶ D) :
    IndAmbient.liftCone.{u, w} (c ≫ g) = IndAmbient.liftCone.{u, w} c ≫ lift.{u, w}.map g := by
  unfold IndAmbient.liftCone
  rw [Functor.map_comp, Category.assoc]

private theorem ulift_augmentationInclusion :
    uliftSimplexIndexIso.{u, w}.inv ≫
      lift.{u, w}.map simplicialObjectAugmentationInclusion ≫
      uliftAugmentedIndexIso.{u, w}.hom =
      simplicialObjectAugmentationInclusion := by
  rw [simplicialObjectAugmentationInclusion_eq, simplicialObjectAugmentationInclusion_eq]
  apply SSet.hom_ext; rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    apply ConcreteCategory.hom_ext; intro x
    let y : (nerve (AsSmall.{max u w} SimplexCategory)) _⦋n⦌ := SSet.opObjEquiv x
    have hx : x = SSet.opObjEquiv.symm y := (Equiv.symm_apply_apply SSet.opObjEquiv x).symm
    rw [hx]
    let y₀ : (nerve (AsSmall.{u} SimplexCategory)) _⦋n⦌ := y ⋙ (AsSmall.down ⋙ AsSmall.up)
    have h1 : (uliftSimplexIndexIso.{u, w}.inv.app (op ⦋n⦌) (SSet.opObjEquiv.symm y)).down =
        SSet.opObjEquiv.symm y₀ := rfl
    change ((nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op).app (op ⦋n⦌)
        ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋n⦌)
          (uliftSimplexIndexIso.{u, w}.inv.app (op ⦋n⦌) (SSet.opObjEquiv.symm y)).down)) ⋙ _ =
      (nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op).app (op ⦋n⦌)
        ((nerveOpIso (AsSmall.{max u w} SimplexCategory)).inv.app (op ⦋n⦌)
          (SSet.opObjEquiv.symm y))
    rw [h1, nerveOpIso_inv_app (AsSmall.{u} SimplexCategory) y₀,
      nerveOpIso_inv_app (AsSmall.{max u w} SimplexCategory) y]
    refine ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

private theorem ulift_augmentationIso_eq :
    simplicialObjectAugmentationIso.{max u w}.hom ≫ uliftAugmentedIndexIso.{u, w}.inv =
      simplicialJoinBifunctor.map
        (uliftSimplexIndexIso.{u, w}.inv ×ₘ 𝟙 (Δ[0] : SSet.{max u w})) ≫
        liftCone.{u, w} simplicialObjectAugmentationIso.{u}.hom := by
  let mInv : simplicialJoin (simplexCategoryNerve.{max u w}).op (Δ[0] : SSet.{max u w}) ⟶
      simplicialJoin (lift.{u, w}.obj (simplexCategoryNerve.{u}).op) (Δ[0] : SSet.{max u w}) :=
    simplicialJoinBifunctor.map (uliftSimplexIndexIso.{u, w}.inv ×ₘ 𝟙 (Δ[0] : SSet.{max u w}))
  let φ : augmentedSimplicialObjectIndex.{max u w} ⟶ augmentedSimplicialObjectIndex.{max u w} :=
    simplicialObjectAugmentationIso.inv ≫
      mInv ≫
      liftCone.{u, w} simplicialObjectAugmentationIso.hom ≫
      uliftAugmentedIndexIso.{u, w}.hom
  have hφ : φ = 𝟙 _ := by
    apply augmentedIndex_endo_eq_id
    · dsimp only [φ, mInv]
      conv_lhs => rw [← simplicialObjectAugmentationIso_inl]
      rw [Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInl _ _), liftCone_inl,
        simplicialObjectAugmentationIso_inl]
      exact ulift_augmentationInclusion
    · dsimp only [φ, mInv]
      conv_lhs => rw [← simplicialObjectAugmentationIso_inr]
      rw [Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
        ← Category.assoc (simplicialJoinInr _ _), IndAmbient.liftCone_point,
        simplicialObjectAugmentationIso_inr, Category.assoc, simplicialObjectAugmentationPoint,
        ← Category.assoc, IndAmbient.lift_const, SSet.const_comp]
      congr 1
  have h1 : simplicialObjectAugmentationIso.{max u w}.hom ≫ φ ≫ uliftAugmentedIndexIso.{u, w}.inv =
      simplicialObjectAugmentationIso.{max u w}.hom ≫ uliftAugmentedIndexIso.{u, w}.inv := by
    rw [hφ, Category.id_comp]
  rw [← h1]
  dsimp only [φ, mInv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- Lifting an augmented simplicial object preserves and reflects `IsSimplicialResolution`. -/
theorem isSimplicialResolution_liftAugmented_iff {C : SSet.{u}} [C.Quasicategory]
    (V : AugmentedSimplicialObjectIn C) :
    IsSimplicialResolution (liftAugmented.{u, w} V) ↔ IsSimplicialResolution V := by
  let : (lift.{u, w}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  unfold IsSimplicialResolution
  rw [augmentedSimplicialObjectConeEquiv_apply, augmentedSimplicialObjectConeEquiv_apply]
  have hCone : simplicialObjectAugmentationIso.hom ≫ liftAugmented.{u, w} V =
      simplicialJoinBifunctor.map
        (uliftSimplexIndexIso.{u, w}.inv ×ₘ 𝟙 (Δ[0] : SSet.{max u w})) ≫
        liftCone.{u, w} (simplicialObjectAugmentationIso.hom ≫ V) := by
    rw [liftAugmented, ← Category.assoc, ulift_augmentationIso_eq, Category.assoc,
      ← liftCone_postcomp]
  rw [hCone]
  exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso uliftSimplexIndexIso.{u, w}.inv) _).symm.trans
    (isColimitDiagram_liftCone_iff _)

end UniverseLift

end

end HigherToposTheory.RelativeHomotopyBoundary
