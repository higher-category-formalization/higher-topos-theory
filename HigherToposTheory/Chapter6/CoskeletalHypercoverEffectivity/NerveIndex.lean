module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Index
public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-!
# Opposite nerves of the indexing transformations

The nerve of ordinary evaluation sends the indexing square and its chosen
projection to the homotopy category of diagrams in the ambient quasicategory.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (fst snd lift comp_lift)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The indexing simplicial set of the augmented bisimplicial Čech object. -/
abbrev CechNerveIndex : SSet.{u} := nerve (AsSmall.{u} CechIndex)ᵒᵖ

/-- Raise an ordinary indexing functor and take its opposite. -/
abbrev liftedOp {A B : Type} [SmallCategory A] [SmallCategory B] (F : A ⥤ B) :
    (AsSmall.{u} A)ᵒᵖ ⥤ (AsSmall.{u} B)ᵒᵖ :=
  (AsSmall.down ⋙ F ⋙ AsSmall.up).op

/-- Raise a transformation and take its opposite, reversing its direction. -/
abbrev liftedOpTrans {A B : Type} [SmallCategory A] [SmallCategory B]
    {F G : A ⥤ B} (α : F ⟶ G) : liftedOp.{u} G ⟶ liftedOp.{u} F where
  app x := (AsSmall.up.map (α.app (AsSmall.down.obj x.unop))).op
  naturality x y f := by
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    exact (α.naturality (AsSmall.down.map f.unop)).symm

variable {A B P : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory P]
  {X : SSet.{u}}

private def nerveToHo (A : Type u) [SmallCategory A] : A ⥤ (nerve A).HomotopyCategory where
  obj a := HomotopyCategory.mk (nerveEquiv.symm a)
  map f := HomotopyCategory.homMk (nerve.edgeMk f)
  map_id a := by rw [nerve.edgeMk_id, HomotopyCategory.homMk_id]
  map_comp f g := by
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
    exact (HomotopyCategory.homMk_comp_homMk t).symm

private theorem homMk_heq {Y : SSet.{u}} {x y x' y' : Y _⦋0⦌}
    (hx : x = x') (hy : y = y') (a : Y.Edge x y) (b : Y.Edge x' y')
    (h : a.edge = b.edge) : HomotopyCategory.homMk a ≍ HomotopyCategory.homMk b := by
  subst x'
  subst y'
  exact heq_of_eq (congrArg HomotopyCategory.homMk (SSet.Edge.ext h))

private theorem nerveToHo_natural (F : A ⥤ B) :
    nerveToHo A ⋙ mapHomotopyCategory (nerveMap F) = F ⋙ nerveToHo B := by
  apply CategoryTheory.Functor.hext
  · intro a
    exact congrArg HomotopyCategory.mk (nerveMap_app_mk₀ F a)
  · intro a b f
    apply homMk_heq (nerveMap_app_mk₀ F a) (nerveMap_app_mk₀ F b)
    exact nerveMap_app_mk₁ F f

private abbrev diagrams (A : Type u) [SmallCategory A] (W : nerve B ⟶ X) :
    nerve (A ⥤ B) ⟶ (ihom (nerve A)).obj X :=
  nerveFunctorCategoryComparison A B ≫ (ihom (nerve A)).map W

/-- The functor induced by ordinary reindexing of a fixed simplicial diagram. -/
def diagramHo (A : Type u) [SmallCategory A] (W : nerve B ⟶ X) :
    (A ⥤ B) ⥤ ((ihom (nerve A)).obj X).HomotopyCategory :=
  nerveToHo (A ⥤ B) ⋙ mapHomotopyCategory (diagrams A W)

private theorem uncurry_diagrams (W : nerve B ⟶ X) :
    uncurry (diagrams A W) =
      nerveProdComparison A (A ⥤ B) ≫ nerveMap (ordinaryDiagramEvaluation A B) ≫ W := by
  rw [MonoidalClosed.uncurry_natural_right, uncurry_nerveFunctorCategoryComparison, Category.assoc]

private theorem mapHo_comp {K L M : SSet.{u}} (f : K ⟶ L) (g : L ⟶ M) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)

private theorem diagram_naturality (i : P ⥤ A) (W : nerve B ⟶ X) :
    diagrams A W ≫ (pre (nerveMap i)).app X =
      nerveMap ((Functor.whiskeringLeft P A B).obj i) ≫ diagrams P W := by
  apply uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app X (diagrams A W) (nerveMap i),
    uncurry_diagrams, MonoidalClosed.uncurry_natural_left, uncurry_diagrams]
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app, nerveMap_app]
  rfl

/-- Restriction commutes with passing a reindexing transformation to the
homotopy category of diagrams. -/
theorem diagramHo_whisker (i : P ⥤ A) (W : nerve B ⟶ X) :
    diagramHo A W ⋙ mapHomotopyCategory ((pre (nerveMap i)).app X) =
      (Functor.whiskeringLeft P A B).obj i ⋙ diagramHo P W := by
  unfold diagramHo
  rw [Functor.assoc, ← mapHo_comp, diagram_naturality, mapHo_comp, ← Functor.assoc,
    nerveToHo_natural, Functor.assoc]

private theorem diagrams_vertex (W : nerve B ⟶ X) (F : A ⥤ B) :
    (diagrams A W).app (op ⦋0⦌) (nerveEquiv.symm F) =
      functionSpaceVertexEquiv _ _ (nerveMap F ≫ W) := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_comp]
  have he := SSet.yonedaEquiv_symm_zero (X := nerve (A ⥤ B)) (nerveEquiv.symm F)
  rw [he]
  apply uncurry_injective
  change _ = uncurry (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint (nerveMap F ≫ W))
  have hc := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
    (nerveMap F ≫ W) (Δ[0] : SSet.{u})
  rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ from
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at hc
  rw [hc, MonoidalClosed.uncurry_natural_left, uncurry_diagrams]
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app, nerveMap_app]
  change (nerve A _⦋n⦌) × ((Δ[0] : SSet.{u}) _⦋n⦌) at x
  apply congrArg ((W.app (op ⦋n⦌)) : (nerve B _⦋n⦌) → X _⦋n⦌)
  change (x.1.prod' ((Functor.const _).obj F)) ⋙ ordinaryDiagramEvaluation A B = x.1 ⋙ F
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
  rw [Functor.comp_map, Functor.prod'_map, ordinaryDiagramEvaluation_map]
  simp only [Functor.const_obj_map, NatTrans.id_app, Category.comp_id, eqToHom_refl,
    Category.id_comp]
  exact Category.comp_id _

/-- Reindexing acts on the actual vertices represented by the diagrams. -/
theorem diagramHo_obj (W : nerve B ⟶ X) (F : A ⥤ B) :
    (diagramHo A W).obj F =
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (nerveMap F ≫ W)) :=
  congrArg HomotopyCategory.mk (diagrams_vertex W F)

private theorem diagrams_eval (W : nerve B ⟶ X) (a : A) :
    diagrams A W ≫ PointwiseIsomorphisms.evaluation _ _ (nerveEquiv.symm a) =
      nerveMap ((evaluation A B).obj a) ≫ W := by
  rw [PointwiseIsomorphisms.evaluation, ← Category.assoc, comp_lift]
  change lift (SSet.const (nerveEquiv.symm a)) (diagrams A W) ≫ (ihom.ev _).app X = _
  have h : lift (SSet.const (nerveEquiv.symm a)) (diagrams A W) =
      lift (SSet.const (nerveEquiv.symm a)) (𝟙 (nerve (A ⥤ B))) ≫
        (nerve A ◁ diagrams A W) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h, Category.assoc, ← uncurry_eq, uncurry_diagrams]
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app, nerveMap_app]
  apply congrArg ((W.app (op ⦋n⦌)) : (nerve B _⦋n⦌) → X _⦋n⦌)
  change (((Functor.const _).obj a).prod' x) ⋙ ordinaryDiagramEvaluation A B =
    x ⋙ (evaluation A B).obj a
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
  rw [Functor.comp_map, Functor.prod'_map, ordinaryDiagramEvaluation_map]
  simp only [Functor.const_obj_map, Category.id_comp, eqToHom_refl, Category.comp_id]
  change (x.obj i).map (𝟙 a) ≫ (x.map f).app a = (x.map f).app a
  rw [(x.obj i).map_id, Category.id_comp]

/-- A transformation of the ordinary indices gives an equivalence of
diagrams if the ambient diagram takes its components to equivalences. -/
theorem isIso_diagramHo_map_of_components [X.Quasicategory] (W : nerve B ⟶ X)
    {F G : A ⥤ B} (α : F ⟶ G)
    (h : ∀ a, IsIso (HomotopyCategory.homMk ((nerve.edgeMk (α.app a)).map W))) :
    IsIso ((diagramHo A W).map α) := by
  apply (PointwiseIsomorphisms.isIso_iff _).2
  intro a
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  have he :
      diagramHo A W ⋙ mapHomotopyCategory
        (PointwiseIsomorphisms.evaluation _ _ (nerveEquiv.symm a)) =
        (evaluation A B).obj a ⋙ nerveToHo B ⋙ mapHomotopyCategory W := by
    unfold diagramHo
    rw [Functor.assoc, ← mapHo_comp, diagrams_eval, mapHo_comp, ← Functor.assoc,
      nerveToHo_natural, Functor.assoc]
  change IsIso ((diagramHo A W ⋙ mapHomotopyCategory
    (PointwiseIsomorphisms.evaluation _ _ (nerveEquiv.symm a))).map α)
  rw [he]
  exact h a

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
