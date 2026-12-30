module

public import HigherToposTheory.Chapter1.DiagramModelStructures
public import HigherToposTheory.Chapter1.EnrichedModelLiftingCriteria
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

import all HigherToposTheory.Chapter1.ProjectiveDiagramModel
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Constructions.WeaklyInitial
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Presentable.Dense

/-!
# The projective–injective coend Quillen bifunctor

[HTT Remark A.2.9.27](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=866)
(April 9, 2017, printed p. 848). The coend is formed from the original
bifunctor by its ordinary coequalizer. The free projective maps test the
Quillen conditions through evaluation of the original injective maps.
-/

public section

open CategoryTheory Functor Limits HomotopicalAlgebra MorphismProperty Opposite

namespace HigherToposTheory

universe u a b c

section Adjoints

variable {A : Type a} [Category.{u} A] {B : Type b} [Category.{u} B]
  {C : Type c} [Category.{u} C]

-- The colimit of the small category of generator maps supplies a weak terminal
-- object in the comma category. Its wide coequalizer gives the right adjoint.
private theorem locallyPresentable_isLeftAdjoint [IsLocallyPresentable.{u} A]
    (L : A ⥤ C) [PreservesColimitsOfSize.{u, u} L] : L.IsLeftAdjoint := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} A
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_generator A κ
  have hTerminal (Y : C) : HasTerminal (CostructuredArrow L Y) := by
    let D := CostructuredArrow (P.ι ⋙ L) Y
    let E : D ⥤ CostructuredArrow L Y := CostructuredArrow.pre P.ι L Y
    have : HasColimitsOfShape D (CostructuredArrow L Y) :=
      hasColimitsOfShape_of_equivalence (equivSmallModel.{u} D).symm
    have hWeak (X : CostructuredArrow L Y) : Nonempty (X ⟶ colimit E) := by
      obtain ⟨I, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape X.left
      let F : I ⥤ P.FullSubcategory := p.toCostructuredArrow ⋙ CostructuredArrow.proj _ _
      let d : I ⥤ D := F.toCostructuredArrow (P.ι ⋙ L) Y
        (fun j ↦ L.map (p.ι.app j) ≫ X.hom) (by
          intro j k f
          change L.map (p.diag.map f) ≫ L.map (p.ι.app k) ≫ X.hom =
            L.map (p.ι.app j) ≫ X.hom
          rw [← Category.assoc, ← Functor.map_comp, p.cocone.w f])
      let t : Cocone (d ⋙ E) :=
        { pt := X
          ι :=
            { app j := CostructuredArrow.homMk (p.ι.app j)
              naturality j k f := by
                ext
                exact (p.cocone.w f).trans (Category.comp_id _).symm } }
      have ht : IsColimit t :=
        isColimitOfReflects (CostructuredArrow.proj L Y) p.isColimit
      exact ⟨ht.desc ((colimit.cocone E).whisker d)⟩
    have : HasInitial (CostructuredArrow L Y)ᵒᵖ :=
      hasInitial_of_weakly_initial_and_hasWideEqualizers.{u} (T := op (colimit E))
        (fun X ↦ ⟨(hWeak (unop X)).some.op⟩)
    exact hasTerminal_of_hasInitial_op
  exact isLeftAdjoint_of_costructuredArrowTerminals L

variable (F : B ⥤ A ⥤ C) (h : ∀ Y : B, (F.obj Y).IsLeftAdjoint)

include h in
private noncomputable def rightMateBifunctor : Bᵒᵖ ⥤ C ⥤ A where
  obj Y := let := h (unop Y); (F.obj (unop Y)).rightAdjoint
  map {Y Z} f :=
    let := h (unop Y)
    let := h (unop Z)
    conjugateEquiv (Adjunction.ofIsLeftAdjoint (F.obj (unop Y)))
      (Adjunction.ofIsLeftAdjoint (F.obj (unop Z))) (F.map f.unop)
  map_id Y := by simp
  map_comp f g := by simp [conjugateEquiv_comp]

include h in
private noncomputable def coendParametrizedAdjunction :
    F ⊣₂ rightMateBifunctor F h := by
  refine ⟨fun Y ↦ let := h Y; Adjunction.ofIsLeftAdjoint (F.obj Y), ?_⟩
  intro X Y f
  ext Z
  exact (unit_conjugateEquiv
    (let := h Y; Adjunction.ofIsLeftAdjoint (F.obj Y))
    (let := h X; Adjunction.ofIsLeftAdjoint (F.obj X)) (F.map f) Z).symm

end Adjoints

section Coend

variable {J : Type u} [SmallCategory J]
  {A : Type a} [Category.{u} A] {B : Type b} [Category.{u} B]
  {C : Type c} [Category.{u} C]

variable (T : A ⥤ B ⥤ C)

/-- The ordinary bifunctor on the index category used by the coend. -/
abbrev coendPairDiagram (F : J ⥤ A) (G : Jᵒᵖ ⥤ B) : Jᵒᵖ ⥤ J ⥤ C where
  obj i := F ⋙ T.flip.obj (G.obj i)
  map f := whiskerLeft F (T.flip.map (G.map f))
  map_id i := by simp
  map_comp f g := by simp

/-- The map of coend diagrams induced by a map in the covariant variable. -/
@[expose] def coendPairDiagramMapLeft {F F' : J ⥤ A}
    (f : F ⟶ F') (G : Jᵒᵖ ⥤ B) :
    coendPairDiagram T F G ⟶ coendPairDiagram T F' G where
  app i := whiskerRight f (T.flip.obj (G.obj i))
  naturality _ _ g := by
    ext j
    simp [coendPairDiagram]

/-- The map of coend diagrams induced by a map in the contravariant variable. -/
@[expose] def coendPairDiagramMapRight (F : J ⥤ A) {G G' : Jᵒᵖ ⥤ B}
    (g : G ⟶ G') : coendPairDiagram T F G ⟶ coendPairDiagram T F G' where
  app i := whiskerLeft F (T.flip.map (g.app i))
  naturality _ _ f := by
    ext j
    change (T.obj (F.obj j)).map (G.map f) ≫ (T.obj (F.obj j)).map (g.app _) =
      (T.obj (F.obj j)).map (g.app _) ≫ (T.obj (F.obj j)).map (G'.map f)
    simp only [← Functor.map_comp, g.naturality]

/-- The coend diagrams as a functor of both diagram variables. -/
@[expose] def coendPairDiagramBifunctor :
    (J ⥤ A) ⥤ (Jᵒᵖ ⥤ B) ⥤ Jᵒᵖ ⥤ J ⥤ C where
  obj F :=
    { obj := coendPairDiagram T F
      map := coendPairDiagramMapRight T F
      map_id G := by ext i j; simp [coendPairDiagramMapRight, coendPairDiagram]
      map_comp f g := by ext i j; simp [coendPairDiagramMapRight, coendPairDiagram] }
  map f :=
    { app := coendPairDiagramMapLeft T f
      naturality G G' g := by
        ext i j
        change (T.obj _).map (g.app i) ≫ (T.map (f.app j)).app (G'.obj i) =
          (T.map (f.app j)).app (G.obj i) ≫ (T.obj _).map (g.app i)
        exact (T.map (f.app j)).naturality (g.app i) }
  map_id F := by ext G i j; simp [coendPairDiagramMapLeft, coendPairDiagram]
  map_comp f g := by ext G i j; simp [coendPairDiagramMapLeft, coendPairDiagram]

variable [HasColimitsOfSize.{u, u} C]

/-- The actual coend, contravariant in the index of the second diagram. -/
noncomputable abbrev diagramCoend : (J ⥤ A) ⥤ (Jᵒᵖ ⥤ B) ⥤ C :=
  coendPairDiagramBifunctor (J := J) T ⋙
    (whiskeringRight (Jᵒᵖ ⥤ B) (Jᵒᵖ ⥤ J ⥤ C) C).obj (coendFunctor J C)

private abbrev CoendShape := WalkingMultispan (multispanShapeCoend J)

private def coendMultispanFunctor : (Jᵒᵖ ⥤ J ⥤ C) ⥤ CoendShape (J := J) ⥤ C where
  obj F := (multispanIndexCoend F).multispan
  map α :=
    { app i := match i with
      | .left f => (α.app (op f.right)).app f.left
      | .right i => (α.app (op i)).app i
      naturality i j f := by
        change WalkingMultispan.Hom i j at f
        cases f with
        | id => simp
        | fst t => exact NatTrans.congr_app (α.naturality t.hom.op) t.left
        | snd t => exact (α.app (op t.right)).naturality t.hom }
  map_id F := by ext (f | i) <;> rfl
  map_comp α β := by ext (f | i) <;> rfl

private noncomputable def coendMultispanIso :
    coendFunctor J C ≅ (coendMultispanFunctor (J := J) (C := C)) ⋙ colim :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro F G α
    change coend.map α ≫ 𝟙 _ = 𝟙 _ ≫ colim.map ((coendMultispanFunctor (J := J)).map α)
    rw [Category.comp_id, Category.id_comp]
    apply coend.hom_ext
    intro j
    rw [coend.ι_map]
    exact (ι_colimMap ((coendMultispanFunctor (J := J)).map α)
      (WalkingMultispan.right j)).symm)

private instance (K : Type u) [SmallCategory K] :
    PreservesColimitsOfShape K (coendMultispanFunctor (J := J) (C := C)) := by
  apply preservesColimitsOfShape_of_evaluation
  intro i
  cases i with
  | left t =>
      exact inferInstanceAs (PreservesColimitsOfShape K
        ((evaluation Jᵒᵖ (J ⥤ C)).obj (op t.right) ⋙ (evaluation J C).obj t.left))
  | right j =>
      let j' : J := j
      exact inferInstanceAs (PreservesColimitsOfShape K
        ((evaluation Jᵒᵖ (J ⥤ C)).obj (op j') ⋙ (evaluation J C).obj j'))

private instance (K : Type u) [SmallCategory K] :
    PreservesColimitsOfShape K (coendFunctor J C) :=
  preservesColimitsOfShape_of_natIso coendMultispanIso.symm

private lemma diagramCoend_preservesColimits_left [HasColimitsOfSize.{u, u} A] (G : Jᵒᵖ ⥤ B)
    (h : ∀ Y, PreservesColimitsOfSize.{u, u} (T.flip.obj Y)) :
    PreservesColimitsOfSize.{u, u} ((diagramCoend T).flip.obj G) where
  preservesColimitsOfShape := by
    intro K instK
    have : PreservesColimitsOfShape K ((coendPairDiagramBifunctor T).flip.obj G) := by
      apply preservesColimitsOfShape_of_evaluation
      intro i
      apply preservesColimitsOfShape_of_evaluation
      intro j
      let := h (G.obj i)
      exact inferInstanceAs (PreservesColimitsOfShape K
        ((evaluation J A).obj j ⋙ T.flip.obj (G.obj i)))
    exact inferInstanceAs (PreservesColimitsOfShape K
      (((coendPairDiagramBifunctor T).flip.obj G) ⋙ coendFunctor J C))

private lemma diagramCoend_preservesColimits_right [HasColimitsOfSize.{u, u} B] (F : J ⥤ A)
    (h : ∀ X, PreservesColimitsOfSize.{u, u} (T.obj X)) :
    PreservesColimitsOfSize.{u, u} ((diagramCoend T).obj F) where
  preservesColimitsOfShape := by
    intro K instK
    have : PreservesColimitsOfShape K ((coendPairDiagramBifunctor T).obj F) := by
      apply preservesColimitsOfShape_of_evaluation
      intro i
      apply preservesColimitsOfShape_of_evaluation
      intro j
      let := h (F.obj j)
      exact inferInstanceAs (PreservesColimitsOfShape K
        ((evaluation Jᵒᵖ B).obj i ⋙ T.obj (F.obj j)))
    exact inferInstanceAs (PreservesColimitsOfShape K
      ((coendPairDiagramBifunctor T).obj F ⋙ coendFunctor J C))

section FreeComparison

variable [HasColimitsOfSize.{u, u} A]
  (h : ∀ Y : B, PreservesColimitsOfSize.{u, u} (T.flip.obj Y))
  (j : J) (X : A) (G : Jᵒᵖ ⥤ B)

local notation "Free[" j "]" => evaluationLeftAdjoint A j
local notation "W[" j "]" => coendPairDiagram T (Functor.obj (Free[j]) X) G

private noncomputable abbrev freeInclusion (k : J) (f : j ⟶ k) :
    X ⟶ (Free[j].obj X).obj k :=
  Sigma.ι (fun _ : j ⟶ k ↦ X) f

private noncomputable def freeTensorIsColimit (k i : J) : IsColimit (Cofan.mk ((T.obj ((Free[j].obj X).obj k)).obj (G.obj (op i)))
      (fun f : j ⟶ k ↦ (T.map (freeInclusion j X k f)).app (G.obj (op i)))) := by
  let L := T.flip.obj (G.obj (op i))
  let := h (G.obj (op i))
  let D := Discrete.functor (fun _ : j ⟶ k ↦ X)
  let e : D ⋙ L ≅ Discrete.functor (fun _ : j ⟶ k ↦ L.obj X) :=
    Discrete.natIso (fun _ ↦ Iso.refl _)
  let c₁ : Cofan (fun _ : j ⟶ k ↦ L.obj X) := Cofan.mk
    (L.obj ((Free[j].obj X).obj k))
    (fun f ↦ L.map (freeInclusion j X k f))
  change IsColimit c₁
  refine (IsColimit.equivOfNatIsoOfIso e (L.mapCocone (colimit.cocone D)) c₁
    (Cocone.ext (Iso.refl _) (by rintro ⟨f⟩; simp [e, c₁, freeInclusion, D]; exact Category.comp_id _))).1 ?_
  exact isColimitOfPreserves L (colimit.isColimit D)

private noncomputable def freeEvaluationLeg (k : J) :
    (W[j].obj (op k)).obj k ⟶ (T.obj X).obj (G.obj (op j)) :=
  (freeTensorIsColimit T h j X G k k).desc
    (Cofan.mk _ (fun f ↦ (T.obj X).map (G.map f.op)))

omit [HasColimitsOfSize.{u, u} C] in
private lemma freeEvaluationLeg_ι (k : J) (f : j ⟶ k) :
    (T.map (freeInclusion j X k f)).app (G.obj (op k)) ≫
      freeEvaluationLeg T h j X G k = (T.obj X).map (G.map f.op) :=
  (freeTensorIsColimit T h j X G k k).fac _ ⟨f⟩

private lemma freeInclusion_map {k k' : J} (f : j ⟶ k) (g : k ⟶ k') :
    freeInclusion j X k f ≫ (Free[j].obj X).map g = freeInclusion j X k' (f ≫ g) := by
  simp [freeInclusion, evaluationLeftAdjoint]

omit [HasColimitsOfSize.{u, u} C] in
include h in
private lemma freeEvaluationLeg_dinatural {k k' : J} (g : k ⟶ k') :
    (W[j].map g.op).app k ≫ freeEvaluationLeg T h j X G k =
      (W[j].obj (op k')).map g ≫ freeEvaluationLeg T h j X G k' := by
  apply (freeTensorIsColimit T h j X G k k').hom_ext
  rintro ⟨f⟩
  change (T.map (freeInclusion j X k f)).app (G.obj (op k')) ≫
      (T.obj ((Free[j].obj X).obj k)).map (G.map g.op) ≫
      freeEvaluationLeg T h j X G k =
    (T.map (freeInclusion j X k f)).app (G.obj (op k')) ≫
      (T.map ((Free[j].obj X).map g)).app (G.obj (op k')) ≫
      freeEvaluationLeg T h j X G k'
  calc
    _ = (T.obj X).map (G.map g.op) ≫ (T.obj X).map (G.map f.op) := by
      rw [← NatTrans.naturality_assoc, freeEvaluationLeg_ι]
    _ = (T.obj X).map (G.map (f ≫ g).op) := by simp [op_comp]
    _ = _ := by
      rw [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, freeInclusion_map,
        freeEvaluationLeg_ι]

private noncomputable def coendFreeEvaluation :
    coend W[j] ⟶ (T.obj X).obj (G.obj (op j)) :=
  coend.desc (freeEvaluationLeg T h j X G) (fun {_ _} f ↦ freeEvaluationLeg_dinatural T h j X G f)

private noncomputable def coendFreeInclusion :
    (T.obj X).obj (G.obj (op j)) ⟶ coend W[j] :=
  (T.map (freeInclusion j X j (𝟙 j))).app (G.obj (op j)) ≫ coend.ι W[j] j

include h in
private theorem coendFreeInclusion_evaluation :
    coendFreeInclusion T j X G ≫ coendFreeEvaluation T h j X G = 𝟙 _ := by
  unfold coendFreeInclusion coendFreeEvaluation
  rw [Category.assoc, coend.ι_desc, freeEvaluationLeg_ι]
  simp

include h in
private theorem coendFreeEvaluation_inclusion :
    coendFreeEvaluation T h j X G ≫ coendFreeInclusion T j X G = 𝟙 _ := by
  apply coend.hom_ext
  intro k
  rw [Category.comp_id, ← Category.assoc]
  unfold coendFreeEvaluation
  rw [coend.ι_desc]
  apply (freeTensorIsColimit T h j X G k k).hom_ext
  rintro ⟨f⟩
  change (T.map (freeInclusion j X k f)).app (G.obj (op k)) ≫
    freeEvaluationLeg T h j X G k ≫ coendFreeInclusion T j X G =
      (T.map (freeInclusion j X k f)).app (G.obj (op k)) ≫ coend.ι W[j] k
  rw [← Category.assoc, freeEvaluationLeg_ι]
  unfold coendFreeInclusion
  rw [NatTrans.naturality_assoc]
  have hdin := coend.condition W[j] f
  change (T.obj ((Free[j].obj X).obj j)).map (G.map f.op) ≫ coend.ι W[j] j =
    (T.map ((Free[j].obj X).map f)).app (G.obj (op k)) ≫ coend.ι W[j] k at hdin
  rw [hdin, ← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, freeInclusion_map,
    Category.id_comp]

private noncomputable def coendFreeIsoAt :
    (T.obj X).obj (G.obj (op j)) ≅ coend W[j] where
  hom := coendFreeInclusion T j X G
  inv := coendFreeEvaluation T h j X G
  hom_inv_id := coendFreeInclusion_evaluation T h j X G
  inv_hom_id := coendFreeEvaluation_inclusion T h j X G

private def evalTensor (j : J) : A ⥤ (Jᵒᵖ ⥤ B) ⥤ C where
  obj X := (evaluation Jᵒᵖ B).obj (op j) ⋙ T.obj X
  map f := whiskerLeft _ (T.map f)
  map_id X := by simp
  map_comp f g := by simp

/-- The free-diagram comparison is the co-Yoneda isomorphism. Its forward
map inserts the summand labelled by the identity at the evaluation object. -/
private noncomputable def freeCoendIso :
    evalTensor T j ≅ Free[j] ⋙ diagramCoend T :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents (fun G ↦ coendFreeIsoAt T h j X G)
    (by
      intro G G' g
      change (T.obj X).map (g.app (op j)) ≫ coendFreeInclusion T j X G' =
        coendFreeInclusion T j X G ≫ ((diagramCoend T).obj (Free[j].obj X)).map g
      unfold coendFreeInclusion
      change _ = (_ ≫ coend.ι _ j) ≫ coend.map (coendPairDiagramMapRight T (Free[j].obj X) g)
      rw [Category.assoc, coend.ι_map]
      exact ((T.map (freeInclusion j X j (𝟙 j))).naturality_assoc (g.app (op j)) _)))
    (by
      intro X X' f
      ext G
      change (T.map f).app (G.obj (op j)) ≫ coendFreeInclusion T j X' G =
        coendFreeInclusion T j X G ≫ ((diagramCoend T).map (Free[j].map f)).app G
      unfold coendFreeInclusion
      change _ = (_ ≫ coend.ι _ j) ≫ coend.map (coendPairDiagramMapLeft T (Free[j].map f) G)
      rw [Category.assoc, coend.ι_map]
      change _ = _ ≫ (T.map ((Free[j].map f).app j)).app (G.obj (op j)) ≫
        coend.ι (coendPairDiagram T (Free[j].obj X') G) j
      rw [← Category.assoc, ← Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app,
        ← T.map_comp, ← T.map_comp]
      congr 2
      exact congrArg T.map ((Sigma.ι_comp_desc (f := fun _ : j ⟶ j ↦ X)
        (fun w ↦ f ≫ Sigma.ι (fun _ : j ⟶ j ↦ X') w) (𝟙 j)).symm))

private noncomputable def chosenPushoutProductIso {F : A ⥤ B ⥤ C}
    {X X' : A} {Y Y' : B} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (p q : F.PushoutObjObj f g) :
    Arrow.mk p.ι ≅ Arrow.mk q.ι := by
  refine Arrow.isoMk (p.isPushout.isoIsPushout _ _ q.isPushout) (Iso.refl _) ?_
  apply p.hom_ext <;> simp

/-- The comparison of the actual coend pushout-product of a free diagram map
with the tensor pushout-product of the evaluated second diagram map. -/
noncomputable def freeCoendPushoutProductIso {X X' : A} (f : X ⟶ X')
    {G G' : Jᵒᵖ ⥤ B} (g : G ⟶ G') :
    Arrow.mk (Functor.PushoutObjObj.ofHasPushout T f (g.app (op j))).ι ≅
      Arrow.mk (Functor.PushoutObjObj.ofHasPushout (diagramCoend T) (Free[j].map f) g).ι := by
  let p := Functor.PushoutObjObj.ofHasPushout (evalTensor T j) f g
  let q := Functor.PushoutObjObj.ofHasPushout (Free[j] ⋙ diagramCoend T) f g
  change Arrow.mk p.ι ≅ Arrow.mk q.ι
  let e := freeCoendIso T h j
  let p' := p.ofNatIso e
  refine (Arrow.isoMk (f := Arrow.mk p.ι) (g := Arrow.mk p'.ι)
    (Iso.refl _) ((e.app X').app G') ?_) ≪≫ chosenPushoutProductIso p' q
  change (𝟙 _) ≫ p'.ι = p.ι ≫ ((e.app X').app G').hom
  exact Category.id_comp _

end FreeComparison

section Quillen

variable [ModelCategory A] [ModelCategory B] [ModelCategory C]
  [IsLocallyPresentable.{u} A] [IsLocallyPresentable.{u} B]

omit [IsLocallyPresentable.{u} B] in
private theorem diagramCoend_hasLiftingProperty_of_projectiveGenerators
    (h : IsLeftQuillenBifunctor T) (S : MorphismProperty A)
    {F F' : J ⥤ A} {G G' : Jᵒᵖ ⥤ B} {Z Z' : C}
    (f : F ⟶ F') (g : G ⟶ G') (p : Z ⟶ Z')
    (P : (diagramCoend T).PushoutObjObj f g)
    (hf : (projectiveGenerators J S).rlp.llp f)
    (hGen : ∀ (j : J) ⦃X Y : A⦄ (i : X ⟶ Y), S i →
      HasLiftingProperty
        (Functor.PushoutObjObj.ofHasPushout (diagramCoend T) ((evaluationLeftAdjoint A j).map i) g).ι p) :
    HasLiftingProperty P.ι p := by
  let := projectiveDiagram_isLocallyPresentable J A
  let L := (diagramCoend (J := J) T).flip
  have hAdj (D : Jᵒᵖ ⥤ B) : (L.obj D).IsLeftAdjoint := by
    have := diagramCoend_preservesColimits_left T D h.2.1
    exact locallyPresentable_isLeftAdjoint (L.obj D)
  let R := rightMateBifunctor L hAdj
  let adj := coendParametrizedAdjunction L hAdj
  let residual := Functor.PullbackObjObj.ofHasPullback R g p
  apply (adj.hasLiftingProperty_iff P.flip residual).2
  apply hf
  intro U V i hi
  change (ofHoms (fun a : J × S.toSet ↦
    (evaluationLeftAdjoint A a.1).map (S.homFamily a.2))) i at hi
  obtain ⟨⟨j, k⟩⟩ := hi
  exact (adj.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (diagramCoend T)
      ((evaluationLeftAdjoint A j).map (S.homFamily k)) g).flip residual).1
    (hGen j (S.homFamily k) k.prop)

section ChosenModels

variable [ModelCategory (J ⥤ A)] [ModelCategory (Jᵒᵖ ⥤ B)]

/-- The left Quillen assertion of A.2.9.27 for the actual projective and
injective diagram model categories. -/
theorem diagramCoend_isLeftQuillenBifunctor (h : IsLeftQuillenBifunctor T)
    (hPf : fibrations (J ⥤ A) = projectiveFibrations J A)
    (hPw : weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A)
    (hIc : cofibrations (Jᵒᵖ ⥤ B) = injectiveCofibrations Jᵒᵖ B)
    (hIw : weakEquivalences (Jᵒᵖ ⥤ B) = diagramWeakEquivalences Jᵒᵖ B) :
    IsLeftQuillenBifunctor (diagramCoend (J := J) T) := by
  have hProjectiveCof :
      (projectiveGenerators J (cofibrations A)).rlp.llp = cofibrations (J ⥤ A) := by
    rw [projectiveGenerators_rlp, cofibrations_rlp, ← trivialFibrations_llp]
    congr 1
    change (fibrations A ⊓ weakEquivalences A).functorCategory J =
      fibrations (J ⥤ A) ⊓ weakEquivalences (J ⥤ A)
    rw [hPf, hPw]
    ext U V m
    constructor
    · intro hm
      exact ⟨fun j ↦ (hm j).1, fun j ↦ (hm j).2⟩
    · intro hm j
      exact ⟨hm.1 j, hm.2 j⟩
  have hProjectiveTrivial :
      (projectiveGenerators J (trivialCofibrations A)).rlp.llp = trivialCofibrations (J ⥤ A) := by
    rw [projectiveGenerators_rlp, trivialCofibrations_rlp, ← fibrations_llp, hPf]
    rfl
  have hInjective : ∀ ⦃G G' : Jᵒᵖ ⥤ B⦄ (g : G ⟶ G'),
      cofibrations (Jᵒᵖ ⥤ B) g → ∀ j : J, cofibrations B (g.app (op j)) := by
    rw [hIc]
    exact fun {_ _} _ hg j ↦ hg (op j)
  have hInjectiveTrivial : ∀ ⦃G G' : Jᵒᵖ ⥤ B⦄ (g : G ⟶ G'),
      trivialCofibrations (Jᵒᵖ ⥤ B) g → ∀ j : J, trivialCofibrations B (g.app (op j)) := by
    rw [trivialCofibrations, hIc, hIw]
    exact fun {_ _} _ hg j ↦ ⟨hg.1 (op j), hg.2 (op j)⟩
  refine ⟨fun F ↦ diagramCoend_preservesColimits_right T F h.1,
    fun D ↦ diagramCoend_preservesColimits_left T D h.2.1, ?_⟩
  intro F F' G G' f g P hf hg
  have hf' := (cofibration_iff _).mp hf
  have hg' := (cofibration_iff _).mp hg
  refine ⟨(cofibration_iff _).mpr ?_, fun hTrivial ↦ ?_⟩
  · rw [← trivialFibrations_llp]
    intro Z Z' p hp
    apply diagramCoend_hasLiftingProperty_of_projectiveGenerators T h (cofibrations A)
      f g p P (hProjectiveCof.symm ▸ hf')
    intro j X Y i hi
    let Q := Functor.PushoutObjObj.ofHasPushout T i (g.app (op j))
    have hc := (h.2.2 i (g.app (op j)) Q ((cofibration_iff _).mpr hi)
      ((cofibration_iff _).mpr (hInjective g hg' j))).1
    have hc' := ((cofibrations C).arrow_iso_iff
      (freeCoendPushoutProductIso T h.2.1 j i g)).1 ((cofibration_iff _).mp hc)
    exact (show (trivialFibrations C).llp _ from (trivialFibrations_llp C).symm ▸ hc') p hp
  · rw [← fibrations_llp]
    intro Z Z' p hp
    rcases hTrivial with hfw | hgw
    · have hfTriv := (mem_trivialCofibrations_iff f).mpr ⟨hf, hfw⟩
      apply diagramCoend_hasLiftingProperty_of_projectiveGenerators T h (trivialCofibrations A)
        f g p P (hProjectiveTrivial.symm ▸ hfTriv)
      intro j X Y i hi
      let Q := Functor.PushoutObjObj.ofHasPushout T i (g.app (op j))
      obtain ⟨hic, hiw⟩ := (mem_trivialCofibrations_iff i).mp hi
      have hc := (h.2.2 i (g.app (op j)) Q hic
        ((cofibration_iff _).mpr (hInjective g hg' j))).2 (.inl hiw)
      have hc' := ((trivialCofibrations C).arrow_iso_iff
        (freeCoendPushoutProductIso T h.2.1 j i g)).1 hc
      exact (show (fibrations C).llp _ from (fibrations_llp C).symm ▸ hc') p hp
    · have hgTriv := (mem_trivialCofibrations_iff g).mpr ⟨hg, hgw⟩
      apply diagramCoend_hasLiftingProperty_of_projectiveGenerators T h (cofibrations A)
        f g p P (hProjectiveCof.symm ▸ hf')
      intro j X Y i hi
      let Q := Functor.PushoutObjObj.ofHasPushout T i (g.app (op j))
      obtain ⟨hgc, hgw⟩ := (mem_trivialCofibrations_iff _).mp (hInjectiveTrivial g hgTriv j)
      have hc := (h.2.2 i (g.app (op j)) Q ((cofibration_iff _).mpr hi) hgc).2 (.inr hgw)
      have hc' := ((trivialCofibrations C).arrow_iso_iff
        (freeCoendPushoutProductIso T h.2.1 j i g)).1 hc
      exact (show (fibrations C).llp _ from (fibrations_llp C).symm ▸ hc') p hp

end ChosenModels

/-- The coend is left Quillen with the native projective and injective models
constructed from the original combinatorial model categories. -/
theorem exists_diagramCoend_leftQuillenBifunctor (h : IsLeftQuillenBifunctor T)
    (IA JA : MorphismProperty A) [IsSmall.{u} IA] [IsSmall.{u} JA]
    (hIA : IA.rlp = trivialFibrations A) (hJA : JA.rlp = fibrations A)
    (IB JB : MorphismProperty B) [IsSmall.{u} IB] [IsSmall.{u} JB]
    (hIB : IB.rlp = trivialFibrations B) (hJB : JB.rlp = fibrations B) :
    ∃ MI : ModelCategory (Jᵒᵖ ⥤ B),
      letI := projectiveDiagramModelCategory J A IA JA hIA hJA
      letI := MI
      cofibrations (Jᵒᵖ ⥤ B) = injectiveCofibrations Jᵒᵖ B ∧
        weakEquivalences (Jᵒᵖ ⥤ B) = diagramWeakEquivalences Jᵒᵖ B ∧
        fibrations (Jᵒᵖ ⥤ B) = injectiveFibrations Jᵒᵖ B ∧
        IsLeftQuillenBifunctor (diagramCoend (J := J) T) := by
  obtain ⟨MI, _, _, _, _, hc, hw, hf, _, _, _⟩ :=
    exists_injectiveDiagramModelCategory Jᵒᵖ B IB JB hIB hJB
  let := projectiveDiagramModelCategory J A IA JA hIA hJA
  let := MI
  obtain ⟨hPf, hPw, _⟩ :=
    projectiveDiagramModelCategory_classes (J := J) IA JA hIA hJA
  exact ⟨MI, hc, hw, hf, diagramCoend_isLeftQuillenBifunctor T h hPf hPw hc hw⟩

end Quillen

end Coend

end HigherToposTheory
