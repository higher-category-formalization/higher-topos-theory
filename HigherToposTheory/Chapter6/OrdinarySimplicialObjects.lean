module

public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Category.Cat.AsSmall

/-!
# Simplicial objects in the nerve of an ordinary category

[HTT Remark 6.1.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=555).
The simplicial function object out of the opposite nerve
of the simplex category is the nerve of the ordinary category of simplicial
objects. The comparison comes from ordinary evaluation.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet

open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {A D E P : Type u} [SmallCategory A] [SmallCategory D] [SmallCategory E]
  [SmallCategory P]

/-- The ordinary evaluation functor with its argument in the first factor. -/
@[expose]
def ordinaryDiagramEvaluation (A D : Type u) [SmallCategory A] [SmallCategory D] :
    A × (A ⥤ D) ⥤ D :=
  Functor.curryingFlipEquiv (𝟭 (A ⥤ D))

/-- Evaluation on the pair of a natural transformation and an argument arrow. -/
theorem ordinaryDiagramEvaluation_map {a a' : A} {F G : A ⥤ D}
    (f : a ⟶ a') (α : F ⟶ G) :
    (ordinaryDiagramEvaluation A D).map (X := (a, F)) (Y := (a', G)) (f, α) = F.map f ≫ α.app a' :=
  rfl

/-- The comparison is the transpose of the nerve of ordinary evaluation. -/
def nerveFunctorCategoryComparison (A D : Type u) [SmallCategory A] [SmallCategory D] :
    nerve (A ⥤ D) ⟶ ((ihom (nerve A)).obj (nerve D)) :=
  MonoidalClosed.curry (nerveProdComparison A (A ⥤ D) ≫
    nerveMap (ordinaryDiagramEvaluation A D))

/-- Uncurrying the comparison gives the actual evaluation on pairs of nerve simplices. -/
theorem uncurry_nerveFunctorCategoryComparison (A D : Type u)
    [SmallCategory A] [SmallCategory D] :
    MonoidalClosed.uncurry (nerveFunctorCategoryComparison A D) =
      nerveProdComparison A (A ⥤ D) ≫ nerveMap (ordinaryDiagramEvaluation A D) :=
  MonoidalClosed.uncurry_curry _

/-- At a vertex, the comparison represents the nerve of the original functor. -/
theorem nerveFunctorCategoryComparison_vertex (F : A ⥤ D) :
    (SSet.functionSpaceVertexEquiv (nerve A) (nerve D)).symm
      ((nerveFunctorCategoryComparison A D).app (op ⦋0⦌) (nerveEquiv.symm F)) =
        nerveMap F := by
  let x : (nerve (A ⥤ D)) _⦋0⦌ := nerveEquiv.symm F
  have hc {X K Y : SSet.{u}} (f : X ⊗ K ⟶ Y) (v : K _⦋0⦌) :
      (SSet.functionSpaceVertexEquiv X Y).symm ((MonoidalClosed.curry f).app (op ⦋0⦌) v) =
        CartesianMonoidalCategory.lift (𝟙 X) (SSet.const v) ≫ f := by
    have hv : SSet.yonedaEquiv (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) = v :=
      SSet.yonedaEquiv_const _
    apply (SSet.functionSpaceVertexEquiv X Y).injective
    rw [Equiv.apply_symm_apply, ← hv, ← SSet.yonedaEquiv_comp,
      ← MonoidalClosed.curry_natural_left, SSet.functionSpaceVertexEquiv, Equiv.trans_apply,
      Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
      MonoidalClosed.curryHomEquiv'_apply, MonoidalClosed.curry',
      ← MonoidalClosed.curry_natural_left]
    rw [hv]
    congr 2
  change (SSet.functionSpaceVertexEquiv (nerve A) (nerve D)).symm
    ((MonoidalClosed.curry (nerveProdComparison A (A ⥤ D) ≫
      nerveMap (ordinaryDiagramEvaluation A D))).app (op ⦋0⦌) x) = _
  rw [hc]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app, nerveMap_app]
  change ((z.prod' ((nerve (A ⥤ D)).map (n.unop.const _ 0).op x)) ⋙
    ordinaryDiagramEvaluation A D) = z ⋙ F
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  dsimp [x, nerveEquiv, nerve, CategoryTheory.Functor.prod']
  let t := (SimplexCategory.toCat.map (n.unop.const ⦋0⦌ 0)).toFunctor
  change (ordinaryDiagramEvaluation A D).map (X := (z.obj i, F)) (Y := (z.obj j, F))
    (z.map f, (ComposableArrows.mk₀ F).map (t.map f)) = _
  have ht : (ComposableArrows.mk₀ F).map (t.map f) = 𝟙 F := by
    have h : t.map f = 𝟙 (t.obj i) := by
      change (show (0 : Fin 1) ⟶ 0 from t.map f) = 𝟙 (0 : Fin 1)
      exact Subsingleton.elim _ _
    rw [h]
    change (ComposableArrows.mk₀ F).map (𝟙 (0 : Fin 1)) = 𝟙 F
    exact CategoryTheory.Functor.map_id _ _
  rw [ht, ordinaryDiagramEvaluation_map]
  simp only [NatTrans.id_app, Category.comp_id]
  change F.map (z.map f) = 𝟙 _ ≫ F.map (z.map f) ≫ 𝟙 _
  simp


private theorem nerveProdComparison_natural (F : A ⥤ D) (G : P ⥤ E) :
    (nerveMap F ⊗ₘ nerveMap G) ≫ nerveProdComparison D E =
      nerveProdComparison A P ≫ nerveMap (F.prod G) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app, nerveMap_app]
  rfl

private def nerveProductIso (A P : Type u) [SmallCategory A] [SmallCategory P] :
    nerve A ⊗ nerve P ≅ nerve (A × P) where
  hom := nerveProdComparison A P
  inv :=
    { app := fun _ => ↾fun x => ⟨x ⋙ CategoryTheory.Prod.fst A P, x ⋙ CategoryTheory.Prod.snd A P⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app,
      NatTrans.id_app, ConcreteCategory.id_apply]
    rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app,
      NatTrans.id_app, ConcreteCategory.id_apply]
    rfl

private theorem nerveMap_comp_eq (F : A ⥤ D) (G : D ⥤ E) :
    nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G :=
  nerveFunctor.map_comp F.toCatHom G.toCatHom

private def nerveHomEquiv (A D : Type u) [SmallCategory A] [SmallCategory D] :
    (A ⥤ D) ≃ (nerve A ⟶ nerve D) :=
  (Cat.Hom.equivFunctor (Cat.of A) (Cat.of D)).symm.trans nerveFunctor.fullyfaithful.homEquiv

private def nerveDiagramProbeEquiv (A D P : Type u)
    [SmallCategory A] [SmallCategory D] [SmallCategory P] :
    (nerve P ⟶ nerve (A ⥤ D)) ≃ (nerve P ⟶ ((ihom (nerve A)).obj (nerve D))) :=
  (nerveHomEquiv P (A ⥤ D)).symm.trans <|
    (Functor.curryingFlipEquiv : (P ⥤ A ⥤ D) ≃ (A × P ⥤ D)).trans <|
      (nerveHomEquiv (A × P) D).trans <|
        (Iso.homCongr (nerveProductIso A P).symm (Iso.refl _)).trans <|
          (ihom.adjunction (nerve A)).homEquiv _ _

private theorem nerveDiagramProbeEquiv_apply (A D P : Type u)
    [SmallCategory A] [SmallCategory D] [SmallCategory P] (f : nerve P ⟶ nerve (A ⥤ D)) :
    nerveDiagramProbeEquiv A D P f = f ≫ nerveFunctorCategoryComparison A D := by
  obtain ⟨F, rfl⟩ := (nerveHomEquiv P (A ⥤ D)).surjective f
  change _ = nerveMap F ≫ _
  simp only [nerveDiagramProbeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  change MonoidalClosed.curry
      (nerveProdComparison A P ≫ nerveMap (Functor.curryingFlipEquiv F) ≫ 𝟙 _) =
    nerveMap F ≫ nerveFunctorCategoryComparison A D
  rw [Category.comp_id, nerveFunctorCategoryComparison, ← MonoidalClosed.curry_natural_left]
  congr 1
  rw [← Category.assoc]
  change _ = (nerveMap (𝟭 A) ⊗ₘ nerveMap F) ≫ nerveProdComparison A (A ⥤ D) ≫
    nerveMap (ordinaryDiagramEvaluation A D)
  rw [← Category.assoc, nerveProdComparison_natural, Category.assoc]
  rfl

instance (A D : Type u) [SmallCategory A] [SmallCategory D] :
    IsIso (nerveFunctorCategoryComparison A D) := by
  have h : ∀ n, IsIso ((nerveFunctorCategoryComparison A D).app n) := by
    rintro ⟨⟨n⟩⟩
    apply (isIso_iff_bijective _).2
    let e := stdSimplex.isoNerve.{u} n
    let b :=
      yonedaEquiv.symm.trans ((Iso.homCongr e (Iso.refl _)).trans
        ((nerveDiagramProbeEquiv A D (ULift.{u} (Fin (n + 1)))).trans
          ((Iso.homCongr e.symm (Iso.refl _)).trans yonedaEquiv)))
    convert b.bijective using 1
    funext x
    simp [b, Iso.homCongr, nerveDiagramProbeEquiv_apply, yonedaEquiv_symm_comp]
  exact NatIso.isIso_of_isIso_app _

/-- The canonical nerve comparison for ordinary functor categories. -/
@[expose]
def nerveFunctorCategoryIso (A D : Type u) [SmallCategory A] [SmallCategory D] :
    nerve (A ⥤ D) ≅ ((ihom (nerve A)).obj (nerve D)) :=
  asIso (nerveFunctorCategoryComparison A D)

/-- The forward map of the isomorphism is the comparison coming from evaluation. -/
theorem nerveFunctorCategoryIso_hom (A D : Type u) [SmallCategory A] [SmallCategory D] :
    (nerveFunctorCategoryIso A D).hom = nerveFunctorCategoryComparison A D :=
  rfl

private theorem ordinaryDiagramEvaluation_natural (G : D ⥤ E) :
    ((𝟭 A).prod ((Functor.whiskeringRight A D E).obj G)) ⋙ ordinaryDiagramEvaluation A E =
      ordinaryDiagramEvaluation A D ⋙ G := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  rintro ⟨a, F⟩ ⟨a', F'⟩ ⟨f, α⟩
  change G.map (F.map f) ≫ G.map (α.app a') =
    eqToHom (rfl : G.obj (F.obj a) = _) ≫ G.map (F.map f ≫ α.app a') ≫
      eqToHom (rfl : G.obj (F'.obj a') = _)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_comp]

/-- The comparison is natural under postcomposition of ordinary diagrams. -/
@[reassoc]
theorem nerveFunctorCategoryComparison_natural (G : D ⥤ E) :
    nerveMap ((Functor.whiskeringRight A D E).obj G) ≫ nerveFunctorCategoryComparison A E =
      nerveFunctorCategoryComparison A D ≫ (ihom (nerve A)).map (nerveMap G) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
    uncurry_nerveFunctorCategoryComparison, uncurry_nerveFunctorCategoryComparison]
  rw [← Category.assoc]
  rw [show nerve A ◁ nerveMap ((Functor.whiskeringRight A D E).obj G) =
    nerveMap (𝟭 A) ⊗ₘ nerveMap ((Functor.whiskeringRight A D E).obj G) from rfl]
  rw [nerveProdComparison_natural, Category.assoc, Category.assoc]
  rw [← nerveMap_comp_eq, ← nerveMap_comp_eq, ordinaryDiagramEvaluation_natural]

/-- A universe-`u` nerve of the simplex category, obtained by raising objects and arrows
with Mathlib's `AsSmall`. -/
@[expose]
def simplexCategoryNerve : SSet.{u} :=
  nerve (AsSmall.{u} SimplexCategory)

private abbrev RaisedSimplexCategory := (AsSmall.{u} SimplexCategory)ᵒᵖ

private def simplicialObjectRaise (D : Type u) [SmallCategory D] :
    SimplicialObject D ⥤ (RaisedSimplexCategory.{u} ⥤ D) :=
  (Functor.whiskeringLeft _ _ _).obj (AsSmall.down (C := SimplexCategory)).op

private def simplicialObjectLower (D : Type u) [SmallCategory D] :
    (RaisedSimplexCategory.{u} ⥤ D) ⥤ SimplicialObject D :=
  (Functor.whiskeringLeft _ _ _).obj (AsSmall.up (C := SimplexCategory)).op

private def simplicialObjectRaiseIso (D : Type u) [SmallCategory D] :
    Cat.of (SimplicialObject D) ≅ Cat.of (RaisedSimplexCategory.{u} ⥤ D) where
  hom := (simplicialObjectRaise D).toCatHom
  inv := (simplicialObjectLower D).toCatHom
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Evaluation of a simplicial object on the raised simplex category uses the original
object or arrow obtained by lowering its simplex argument. -/
@[expose]
def ordinarySimplicialObjectEvaluation (D : Type u) [SmallCategory D] :
    (AsSmall.{u} SimplexCategory)ᵒᵖ × SimplicialObject D ⥤ D :=
  ((AsSmall.down (C := SimplexCategory)).op.prod (𝟭 _)) ⋙
    Functor.curryingFlipEquiv (𝟭 (SimplicialObject D))

/-- Evaluation uses the literal component of a natural transformation and the
diagram's map of the original simplex arrow. -/
theorem ordinarySimplicialObjectEvaluation_map
    {a a' : (AsSmall.{u} SimplexCategory)ᵒᵖ} {F G : SimplicialObject D}
    (f : a ⟶ a') (α : F ⟶ G) :
    (ordinarySimplicialObjectEvaluation D).map (X := (a, F)) (Y := (a', G)) (f, α) =
      F.map ((AsSmall.down (C := SimplexCategory)).op.map f) ≫
        α.app ((AsSmall.down (C := SimplexCategory)).op.obj a') :=
  rfl

private def ihomPreIso {X Y Z : SSet.{u}} (e : X ≅ Y) :
    (ihom X).obj Z ≅ (ihom Y).obj Z where
  hom := (MonoidalClosed.pre e.inv).app Z
  inv := (MonoidalClosed.pre e.hom).app Z
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.hom_inv_id,
      MonoidalClosed.pre_id, NatTrans.id_app]
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id,
      MonoidalClosed.pre_id, NatTrans.id_app]

/-- HTT Remark 6.1.2.3. The simplicial function object from the opposite nerve
of the simplex category to the ordinary nerve of `D` is canonically the nerve
of Mathlib's category of simplicial objects of `D`. -/
def ordinarySimplicialObjectNerveIso (D : Type u) [SmallCategory D] :
    nerve (SimplicialObject D) ≅ (ihom (simplexCategoryNerve.{u}).op).obj (nerve D) :=
  nerveFunctor.mapIso (simplicialObjectRaiseIso D) ≪≫
    nerveFunctorCategoryIso RaisedSimplexCategory.{u} D ≪≫
    ihomPreIso (nerveOpIso (AsSmall.{u} SimplexCategory))

/-- The uncurried comparison is the actual nerve of simplicial-object evaluation,
after the product and opposite-nerve identifications. -/
theorem uncurry_ordinarySimplicialObjectNerveIso (D : Type u) [SmallCategory D] :
    MonoidalClosed.uncurry (ordinarySimplicialObjectNerveIso D).hom =
      (nerveOpIso (AsSmall.{u} SimplexCategory)).inv ▷ nerve (SimplicialObject D) ≫
        nerveProdComparison (AsSmall.{u} SimplexCategory)ᵒᵖ (SimplicialObject D) ≫
          nerveMap (ordinarySimplicialObjectEvaluation D) := by
  change MonoidalClosed.uncurry
    ((nerveMap (simplicialObjectRaise D) ≫ nerveFunctorCategoryComparison _ D) ≫
      (MonoidalClosed.pre (nerveOpIso (AsSmall.{u} SimplexCategory)).inv).app (nerve D)) = _
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
    uncurry_nerveFunctorCategoryComparison]
  congr 1
  rw [← Category.assoc]
  rw [show nerve RaisedSimplexCategory.{u} ◁ nerveMap (simplicialObjectRaise D) =
    nerveMap (𝟭 _) ⊗ₘ nerveMap (simplicialObjectRaise D) from rfl]
  rw [nerveProdComparison_natural, Category.assoc, ← nerveMap_comp_eq]
  rfl

/-- The HTT isomorphism commutes with the actual functor of postcomposition
of ordinary simplicial objects. -/
theorem ordinarySimplicialObjectNerveIso_natural (G : D ⥤ E) :
    nerveMap ((Functor.whiskeringRight SimplexCategoryᵒᵖ D E).obj G) ≫
      (ordinarySimplicialObjectNerveIso E).hom =
        (ordinarySimplicialObjectNerveIso D).hom ≫
          (ihom (simplexCategoryNerve.{u}).op).map (nerveMap G) := by
  change _ ≫ (nerveMap (simplicialObjectRaise E) ≫ nerveFunctorCategoryComparison _ E) ≫
      (MonoidalClosed.pre (nerveOpIso (AsSmall.{u} SimplexCategory)).inv).app (nerve E) =
    ((nerveMap (simplicialObjectRaise D) ≫ nerveFunctorCategoryComparison _ D) ≫
      (MonoidalClosed.pre (nerveOpIso (AsSmall.{u} SimplexCategory)).inv).app (nerve D)) ≫ _
  unfold simplexCategoryNerve
  simp only [Category.assoc]
  slice_lhs 1 2 => rw [← nerveMap_comp_eq]
  have h :
      (Functor.whiskeringRight SimplexCategoryᵒᵖ D E).obj G ⋙ simplicialObjectRaise E =
        simplicialObjectRaise D ⋙ (Functor.whiskeringRight RaisedSimplexCategory.{u} D E).obj G :=
    rfl
  rw [h, nerveMap_comp_eq]
  simp only [Category.assoc, nerveFunctorCategoryComparison_natural_assoc]
  rw [MonoidalClosed.pre_comm_ihom_map]

end

end HigherToposTheory
