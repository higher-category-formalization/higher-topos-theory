module

public import HigherToposTheory.Chapter1.EnrichedDiagramHomGraded
public import HigherToposTheory.Chapter4.StrictEnrichedCoconeHomPresheaf
import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import all HigherToposTheory.Chapter1.EnrichedDiagramTensors
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open scoped Simplicial

namespace HigherToposTheory.SimplicialPresheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

local instance (priority := 2000) yonedaOrdinaryEnrichment : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) yonedaEnrichment : EnrichedCategory SSet.{u} SSet.{u} :=
  enrichedCategorySelf SSet.{u}

variable {B : SmallSimplicialCategory.{u}}

local notation "Psh" => StrictEnrichedCocone.Presheaves

private abbrev rep (b : B) : Psh B := EnrichedFunctorCategory.of (enrichedHomPresheaf (𝟙 B) b)

private abbrev asPresheaf (P : Psh B) : SimplicialPresheaf B := P.toEnrichedFunctor

private theorem action_at (P : Psh B) (x y : B) (d : SimplexCategoryᵒᵖ)
    (f : (x ⟶[SSet.{u}] y).obj d) (v : ((asPresheaf P).value y).obj d) :
    ((ihom.ev ((asPresheaf P).value y)).app ((asPresheaf P).value x)).app d
      (v, ((asPresheaf P).map (op y) (op x)).app d f) =
      ((asPresheaf P).action x y).app d (f, v) := rfl

private theorem representable_action (a x y : B) :
    (asPresheaf (rep a)).action x y = eComp SSet.{u} x y a :=
  (enrichedHomPresheaf_action (𝟙 B) a x y).trans (by
    change 𝟙 (x ⟶[SSet.{u}] y) ▷ (y ⟶[SSet.{u}] a) ≫ eComp SSet.{u} x y a = _
    rw [id_whiskerRight, Category.id_comp])

private theorem representable_action_at (a x y : B) (d : SimplexCategoryᵒᵖ)
    (f : (x ⟶[SSet.{u}] y).obj d) (g : (y ⟶[SSet.{u}] a).obj d) :
    ((asPresheaf (rep a)).action x y).app d (f, g) = (eComp SSet.{u} x y a).app d (f, g) := by
  rw [representable_action]
  rfl

private abbrev componentEvaluation (P Q : Psh B) (x : B) :
    (asPresheaf P).value x ⊗ diagramEnrichedHom P.toEnrichedFunctor Q.toEnrichedFunctor ⟶
        (asPresheaf Q).value x :=
  uncurry (diagramEnrichedHomProjection P.toEnrichedFunctor Q.toEnrichedFunctor (op x))

private theorem componentEvaluation_naturality (P Q : Psh B) (x y : B)
    (d : SimplexCategoryᵒᵖ) (f : (x ⟶[SSet.{u}] y).obj d)
    (v : ((asPresheaf P).value y).obj d) (g : (diagramEnrichedHom P.toEnrichedFunctor
        Q.toEnrichedFunctor).obj d) :
    (componentEvaluation P Q x).app d (((asPresheaf P).action x y).app d (f, v), g) =
      ((asPresheaf Q).action x y).app d (f, (componentEvaluation P Q y).app d (v, g)) := by
  have h := (diagramHomGraded P.toEnrichedFunctor Q.toEnrichedFunctor).naturality (op y) (op x)
  change (β_ _ _).hom ≫ (((asPresheaf P).map (op y) (op x) ⊗ₘ diagramEnrichedHomProjection
      P.toEnrichedFunctor Q.toEnrichedFunctor (op x)) ≫
      MonoidalClosed.comp _ _ _) =
    (diagramEnrichedHomProjection P.toEnrichedFunctor Q.toEnrichedFunctor (op y) ⊗ₘ (asPresheaf
        Q).map (op y) (op x)) ≫ MonoidalClosed.comp _ _ _ at h
  have hu := congrArg (fun m ↦ uncurry m) h
  simp only [uncurry_natural_left, MonoidalClosed.comp_eq, uncurry_curry] at hu
  let t : ((asPresheaf P).value y ⊗ (diagramEnrichedHom P.toEnrichedFunctor Q.toEnrichedFunctor ⊗
      (x ⟶[SSet.{u}] y))).obj d := (v, g, f)
  have ht := ConcreteCategory.congr_hom (congr_app hu d) t
  exact ht

/-- Evaluate the enriched Hom out of the literal representable at its
original identity. -/
def nativeYonedaEval (a : B) (P : Psh B) :
    diagramEnrichedHom (rep a).toEnrichedFunctor P.toEnrichedFunctor ⟶ (asPresheaf P).value a :=
  (λ_ _).inv ≫ eId SSet.{u} a ▷ _ ≫ componentEvaluation (rep a) P a

private def nativeYonedaGrade (a : B) (P : Psh B) :
    GradedNatTrans ((Center.ofBraided SSet.{u}).obj ((asPresheaf P).value a)) (rep
        a).toEnrichedFunctor P.toEnrichedFunctor where
  app x := curry ((asPresheaf P).action x.unop a)
  naturality x y := by
    apply uncurry_injective
    change uncurry ((β_ _ _).hom ≫
      (((asPresheaf (rep a)).map x y ⊗ₘ curry ((asPresheaf P).action y.unop a)) ≫
        MonoidalClosed.comp _ _ _)) =
      uncurry ((curry ((asPresheaf P).action x.unop a) ⊗ₘ (asPresheaf P).map x y) ≫
        MonoidalClosed.comp _ _ _)
    simp only [uncurry_natural_left, MonoidalClosed.comp_eq, uncurry_curry]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨v, g, f⟩
    change ((ihom.ev ((asPresheaf (rep a)).value y.unop)).app ((asPresheaf P).value y.unop)).app d
      ((((ihom.ev ((asPresheaf (rep a)).value x.unop)).app ((asPresheaf (rep a)).value y.unop)).app d
        (v, ((asPresheaf (rep a)).map x y).app d f)), (curry ((asPresheaf P).action y.unop a)).app d g) =
      ((ihom.ev ((asPresheaf P).value x.unop)).app ((asPresheaf P).value y.unop)).app d
        ((((ihom.ev ((asPresheaf (rep a)).value x.unop)).app ((asPresheaf P).value x.unop)).app d
          (v, (curry ((asPresheaf P).action x.unop a)).app d g)), ((asPresheaf P).map x y).app d f)
    rw [action_at, action_at]
    calc
      _ = ((asPresheaf P).action y.unop a).app d
          (((asPresheaf (rep a)).action y.unop x.unop).app d (f, v), g) :=
        evaluation_curry_app _ _ _
      _ = ((asPresheaf P).action y.unop x.unop).app d
          (f, ((asPresheaf P).action x.unop a).app d (v, g)) := by
        have hr := representable_action_at a y.unop x.unop d f v
        rw [hr]
        let t : ((y.unop ⟶[SSet.{u}] x.unop) ⊗
          ((x.unop ⟶[SSet.{u}] a) ⊗ (asPresheaf P).value a)).obj d := (f, v, g)
        have he := ConcreteCategory.congr_hom (congr_app ((asPresheaf P).action_comp y.unop x.unop a) d) t
        exact he
      _ = _ := congrArg (fun k ↦ ((asPresheaf P).action y.unop x.unop).app d (f, k))
        (evaluation_curry_app ((asPresheaf P).action x.unop a) v g).symm

/-- The actual inverse extends each family by the original action. -/
def nativeYonedaLift (a : B) (P : Psh B) :
    (asPresheaf P).value a ⟶ diagramEnrichedHom (rep a).toEnrichedFunctor P.toEnrichedFunctor :=
  (diagramEnrichedHomEquiv _ _ _).symm (nativeYonedaGrade a P)

private theorem nativeYonedaLift_component (a : B) (P : Psh B) (x : B) :
    uncurry (nativeYonedaLift a P ≫ diagramEnrichedHomProjection (rep a).toEnrichedFunctor
        P.toEnrichedFunctor (op x)) = (asPresheaf P).action x a := by
  rw [nativeYonedaLift, diagramEnrichedHomEquiv_symm_projection]
  exact uncurry_curry _

private theorem nativeYonedaLift_eval (a : B) (P : Psh B) :
    nativeYonedaLift a P ≫ nativeYonedaEval a P = 𝟙 _ := by
  rw [nativeYonedaEval, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  change (λ_ _).inv ≫ eId SSet.{u} a ▷ _ ≫
    (a ⟶[SSet.{u}] a) ◁ nativeYonedaLift a P ≫ uncurry (diagramEnrichedHomProjection _ _ _) = _
  rw [← uncurry_natural_left, nativeYonedaLift_component, (asPresheaf P).action_id]

private theorem nativeYonedaEval_lift (a : B) (P : Psh B) :
    nativeYonedaEval a P ≫ nativeYonedaLift a P = 𝟙 _ := by
  apply diagramEnrichedHom_ext
  intro x
  apply uncurry_injective
  rw [Category.assoc, uncurry_natural_left, nativeYonedaLift_component, Category.id_comp]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, g⟩
  have h := componentEvaluation_naturality (rep a) P x.unop a d f (eId SSet.{u} a |>.app d PUnit.unit) g
  rw [representable_action_at] at h
  have he := ConcreteCategory.congr_hom (congr_app (e_comp_id SSet.{u} x.unop a) d) f
  change (eComp SSet.{u} x.unop a a).app d (f, (eId SSet.{u} a).app d PUnit.unit) = f at he
  rw [he] at h
  exact h.symm

/-- Enriched Yoneda for the literal native representable and any supplied
presheaf, with evaluation at its original identity. -/
def nativeYonedaIso (a : B) (P : Psh B) :
    diagramEnrichedHom (rep a).toEnrichedFunctor P.toEnrichedFunctor ≅ (asPresheaf P).value a :=
  ⟨nativeYonedaEval a P, nativeYonedaLift a P, nativeYonedaEval_lift a P, nativeYonedaLift_eval a P⟩

/-- The enriched Yoneda functor on the original presheaf index. -/
def nativeYoneda (B : SmallSimplicialCategory.{u}) :
    EnrichedFunctor SSet.{u} B (Psh B) where
  obj := rep
  map a b := nativeYonedaLift a (rep b)
  map_id a := by
    apply diagramEnrichedHom_ext
    intro x
    apply uncurry_injective
    rw [Category.assoc, uncurry_natural_left, nativeYonedaLift_component, diagram_eId_π,
      enrichedCategorySelf_id, MonoidalClosed.id_eq, uncurry_curry]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, ⟨⟩⟩
    rw [representable_action]
    exact ConcreteCategory.congr_hom (congr_app (e_comp_id SSet.{u} x.unop a) d) f
  map_comp a b c := by
    apply diagramEnrichedHom_ext
    intro x
    apply uncurry_injective
    rw [Category.assoc, uncurry_natural_left, nativeYonedaLift_component,
      Category.assoc, diagram_eComp_π, tensorHom_comp_tensorHom_assoc, enrichedCategorySelf_comp,
      MonoidalClosed.comp_eq, uncurry_natural_left, uncurry_curry]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g, h⟩
    change ((asPresheaf (rep c)).action x.unop a).app d (f, (eComp SSet.{u} a b c).app d (g, h)) =
      ((ihom.ev ((asPresheaf (rep b)).value x.unop)).app ((asPresheaf (rep c)).value x.unop)).app d
        (((ihom.ev ((asPresheaf (rep a)).value x.unop)).app ((asPresheaf (rep b)).value x.unop)).app d
          (f, (nativeYonedaLift a (rep b) ≫ diagramEnrichedHomProjection (rep a).toEnrichedFunctor
              (rep b).toEnrichedFunctor x).app d g),
          (nativeYonedaLift b (rep c) ≫ diagramEnrichedHomProjection (rep b).toEnrichedFunctor (rep
              c).toEnrichedFunctor x).app d h)
    change _ = (uncurry (nativeYonedaLift b (rep c) ≫ diagramEnrichedHomProjection (rep
        b).toEnrichedFunctor (rep c).toEnrichedFunctor (op x.unop))).app d
      ((uncurry (nativeYonedaLift a (rep b) ≫ diagramEnrichedHomProjection (rep
          a).toEnrichedFunctor (rep b).toEnrichedFunctor (op x.unop))).app d (f, g), h)
    rw [nativeYonedaLift_component, nativeYonedaLift_component, representable_action,
      representable_action, representable_action]
    let t : ((x.unop ⟶[SSet.{u}] a) ⊗
      ((a ⟶[SSet.{u}] b) ⊗ (b ⟶[SSet.{u}] c))).obj d := (f, g, h)
    have he := ConcreteCategory.congr_hom (congr_app (e_assoc SSet.{u} x.unop a b c) d) t
    exact he.symm

/-- The map on each original enriched Hom is inverse to evaluation at the
identity. -/
theorem nativeYoneda_map_isIso (a b : B) : IsIso ((nativeYoneda B).map a b) :=
  inferInstanceAs (IsIso (nativeYonedaIso a (rep b)).inv)


local instance yonedaKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

private def ordinaryYoneda (a : B) (P : Psh B) : (rep a ⟶ P) ≃ (𝟙_ SSet.{u} ⟶ (asPresheaf P).value a) :=
  (eHomEquiv SSet.{u}).trans ((Iso.refl _).homCongr (nativeYonedaIso a P))

private theorem ordinaryYoneda_apply (a : B) (P : Psh B) (f : rep a ⟶ P) :
    ordinaryYoneda a P f = eId SSet.{u} a ≫ component f (op a) := by
  change 𝟙 _ ≫ eHomEquiv SSet.{u} f ≫ nativeYonedaEval a P = _
  rw [Category.id_comp]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  have hk := congrArg (fun k ↦ uncurry k) (diagram_eHomEquiv_π f (op a))
  rw [uncurry_natural_left] at hk
  let t : ((a ⟶[SSet.{u}] a) ⊗ (𝟙_ SSet.{u})).obj d := ((eId SSet.{u} a).app d PUnit.unit, PUnit.unit)
  have ht := ConcreteCategory.congr_hom (congr_app hk d) t
  exact ht

private theorem ordinaryYoneda_naturality (a : B) {P Q : Psh B} (f : rep a ⟶ P) (g : P ⟶ Q) :
    ordinaryYoneda a Q (f ≫ g) = ordinaryYoneda a P f ≫ component g (op a) := by
  rw [ordinaryYoneda_apply, ordinaryYoneda_apply, component_comp, Category.assoc]

/-- The literal enriched representable is projectively cofibrant. -/
theorem nativeYoneda_projectiveCofibrant [ModelCategory (Psh B)]
    (hc : cofibrations (Psh B) = EnrichedFunctorCategory.projectiveCofibrations) (a : B) :
    IsCofibrant (rep a) := by
  rw [isCofibrant_iff_of_isInitial (initial.to (rep a)) initialIsInitial, cofibration_iff, hc]
  intro P Q p hp
  constructor
  intro f g sq
  let j := initial.to (𝟙_ SSet.{u})
  let pp := component p (op a)
  let hl : HasLiftingProperty j pp :=
    hasLiftingProperty_of_wfs (W₂ := trivialFibrations SSet.{u}) j pp
      ((modelCategoryQuillen.cofibration_iff _).2 inferInstance |> (cofibration_iff _).1)
      ⟨hp.1 (op a), hp.2 (op a)⟩
  let s : CommSq (initial.to ((asPresheaf P).value a)) j pp (ordinaryYoneda a Q g) :=
    ⟨initial.hom_ext _ _⟩
  let : s.HasLift := hl.sq_hasLift s
  let l := (ordinaryYoneda a P).symm s.lift
  refine CommSq.HasLift.mk' ⟨l, initial.hom_ext _ _, ?_⟩
  apply (ordinaryYoneda a Q).injective
  rw [ordinaryYoneda_naturality, show ordinaryYoneda a P l = s.lift from Equiv.apply_symm_apply _ _]
  exact s.fac_right

/-- Kan values of the original Hom functor give projective fibrancy of
the literal enriched representable. -/
theorem nativeYoneda_projectiveFibrant [ModelCategory (Psh B)]
    (hf : fibrations (Psh B) = EnrichedFunctorCategory.projectiveFibrations) (a : B)
    (h : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex) :
    IsFibrant (rep a) := by
  rw [isFibrant_iff_of_isTerminal (terminal.from (rep a)) terminalIsTerminal, fibration_iff, hf]
  intro b
  let E := evaluation (V := SSet.{u}) (A := SSet.{u}) b
  let : E.IsRightAdjoint := (kanEnrichedTensors.freeEvaluationAdjunction b).isRightAdjoint
  let tt : IsTerminal (E.obj (terminal (Psh B))) := IsTerminal.isTerminalObj E _ terminalIsTerminal
  have : IsFibrant (E.obj (rep a)) := h b.unop
  exact (fibration_iff _).1 ((isFibrant_iff_of_isTerminal (E.map (terminal.from (rep a))) tt).1 inferInstance)

end

end HigherToposTheory.SimplicialPresheaf
