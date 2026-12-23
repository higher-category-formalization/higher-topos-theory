module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingAttachmentProjectiveUnit
public import HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility
public import Mathlib.CategoryTheory.Enriched.Opposite

/-!
# The enriched Yoneda embedding

For a symmetric monoidal closed category `V` and a `V`-enriched category `X`, the
covariant representable `Hom(x, -)` is an object of the `V`-enriched category of
enriched diagrams `X → V` (with the enrichment of HTT Remark A.3.3.4). Graded
transformations out of a representable are determined by their value at the
enriched identity: this is the enriched Yoneda lemma at every grade.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory BraidedCategory MonoidalClosed Opposite
open HomotopicalAlgebra

namespace HigherToposTheory.EnrichedModel.EnrichedYoneda

universe w u

open WalkingRightModule EnrichedFunctorCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  [MonoidalClosed V] {X : Type w} [E : EnrichedCategory V X]

local notation "Dg" => EnrichedFunctorCategory V X V

private theorem uncurry_tensor_comp {A B C K L : V}
    (f : K ⟶ (ihom A).obj B) (g : L ⟶ (ihom B).obj C) :
    uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp A B C) =
      (α_ A K L).inv ≫ uncurry f ▷ L ≫ uncurry g := by
  rw [uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq,
    ← id_tensorHom, associator_inv_naturality_assoc, id_tensorHom,
    tensorHom_def, Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
    ← uncurry_eq]
  rfl

private theorem uncurry_tensor_eComp {A B C K L : V}
    (f : K ⟶ (ihom A).obj B) (g : L ⟶ (ihom B).obj C) :
    uncurry ((f ⊗ₘ g) ≫ eComp V A B C) = (α_ A K L).inv ≫ uncurry f ▷ L ≫ uncurry g :=
  uncurry_tensor_comp f g

/-- The covariant enriched representable `Hom(x, -)`. -/
abbrev rep (x : X) : Dg := enrichedDiagram (representable E x)

/-- The action of an enriched diagram, uncurried. -/
abbrev act (G : Dg) (y z : X) :
    G.toEnrichedFunctor.obj y ⊗ (y ⟶[V] z) ⟶ G.toEnrichedFunctor.obj z :=
  uncurry (G.toEnrichedFunctor.map y z)

theorem act_assoc (G : Dg) (y z t : X) :
    (α_ _ _ _).hom ≫ _ ◁ eComp V y z t ≫ act G y t = act G y z ▷ _ ≫ act G z t :=
  (ofEnrichedDiagram G).assoc y z t

theorem act_unit (G : Dg) (y : X) : (_ ◁ eId V y) ≫ act G y y = (ρ_ _).hom :=
  (ofEnrichedDiagram G).unit y

variable [SymmetricCategory V]

omit [MonoidalClosed V] in
private theorem center_β (K H : V) :
    (((Center.ofBraided V).obj K).2.β H).hom = (β_ K H).hom := rfl

omit [SymmetricCategory V] in
theorem act_rep (x y z : X) : act (rep x) y z = eComp V x y z :=
  uncurry_curry _

/-- Naturality of a graded transformation, uncurried. -/
private theorem graded_uncurry {K : V} {F G : Dg}
    (p : GradedNatTrans ((Center.ofBraided V).obj K) F.toEnrichedFunctor G.toEnrichedFunctor)
    (y z : X) :
    _ ◁ (β_ K (y ⟶[V] z)).hom ≫ (α_ _ _ _).inv ≫ act F y z ▷ K ≫ uncurry (p.app z) =
      (α_ (F.toEnrichedFunctor.obj y) K (y ⟶[V] z)).inv ≫ uncurry (p.app y) ▷ _ ≫
        act G y z := by
  have h := congrArg uncurry (p.naturality y z)
  rw [center_β, uncurry_natural_left, uncurry_tensor_eComp, uncurry_tensor_eComp] at h
  exact h

/-- A graded transformation from its uncurried components and uncurried naturality. -/
def mkGraded {K : V} {F G : Dg}
    (app : ∀ y, F.toEnrichedFunctor.obj y ⊗ K ⟶ G.toEnrichedFunctor.obj y)
    (h : ∀ y z : X, _ ◁ (β_ K (y ⟶[V] z)).hom ≫ (α_ _ _ _).inv ≫ act F y z ▷ K ≫ app z =
      (α_ _ _ _).inv ≫ app y ▷ _ ≫ act G y z) :
    GradedNatTrans ((Center.ofBraided V).obj K) F.toEnrichedFunctor G.toEnrichedFunctor where
  app y := curry (app y)
  naturality y z := by
    apply uncurry_injective
    rw [center_β, uncurry_natural_left, uncurry_tensor_eComp, uncurry_tensor_eComp,
      uncurry_curry, uncurry_curry]
    exact h y z

theorem uncurry_mkGraded_app {K : V} {F G : Dg}
    (app : ∀ y, F.toEnrichedFunctor.obj y ⊗ K ⟶ G.toEnrichedFunctor.obj y) (h) (y : X) :
    uncurry ((mkGraded app h).app y) = app y :=
  uncurry_curry _

/-- A graded transformation out of a representable, from uncurried data. -/
def mkGradedRep (x : X) {K : V} {G : Dg}
    (app : ∀ y, (x ⟶[V] y) ⊗ K ⟶ G.toEnrichedFunctor.obj y)
    (h : ∀ y z : X, (x ⟶[V] y) ◁ (β_ K (y ⟶[V] z)).hom ≫ (α_ _ _ _).inv ≫
      eComp V x y z ▷ K ≫ app z = (α_ _ _ _).inv ≫ app y ▷ _ ≫ act G y z) :
    GradedNatTrans ((Center.ofBraided V).obj K) (rep x).toEnrichedFunctor G.toEnrichedFunctor :=
  mkGraded app (fun y z ↦ by rw [act_rep]; exact h y z)

/-- The graded transformation out of `Hom(x, -)` determined by a grade-`K` element of `G x`. -/
def yonedaGraded (x : X) (G : Dg) {K : V} (e : K ⟶ G.toEnrichedFunctor.obj x) :
    GradedNatTrans ((Center.ofBraided V).obj K) (rep x).toEnrichedFunctor G.toEnrichedFunctor :=
  mkGradedRep x (fun y ↦ (β_ (x ⟶[V] y) K).hom ≫ e ▷ _ ≫ act G x y) (fun y z ↦ by
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      ← act_assoc, associator_naturality_left_assoc, braiding_naturality_left_assoc,
      whisker_exchange_assoc, braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id, Category.id_comp])

theorem uncurry_yonedaGraded_app (x : X) (G : Dg) {K : V} (e : K ⟶ G.toEnrichedFunctor.obj x)
    (y : X) : uncurry ((yonedaGraded x G e).app y) = (β_ (x ⟶[V] y) K).hom ≫ e ▷ _ ≫ act G x y :=
  uncurry_curry _

/-- Evaluation of a graded transformation out of `Hom(x, -)` at the enriched identity of `x`. -/
def yonedaEval {x : X} {G : Dg} {K : V}
    (p : GradedNatTrans ((Center.ofBraided V).obj K) (rep x).toEnrichedFunctor
      G.toEnrichedFunctor) :
    K ⟶ G.toEnrichedFunctor.obj x :=
  (λ_ K).inv ≫ eId V x ▷ K ≫ uncurry (p.app x)

@[simp]
theorem yonedaEval_yonedaGraded (x : X) (G : Dg) {K : V} (e : K ⟶ G.toEnrichedFunctor.obj x) :
    yonedaEval (yonedaGraded x G e) = e := by
  rw [yonedaEval, uncurry_yonedaGraded_app, braiding_naturality_left_assoc,
    leftUnitor_inv_braiding_assoc, whisker_exchange_assoc, act_unit,
    ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Naturality of a graded transformation out of a representable, uncurried. -/
private theorem graded_uncurry_rep {x : X} {K : V} {G : Dg}
    (p : GradedNatTrans ((Center.ofBraided V).obj K) (rep x).toEnrichedFunctor
      G.toEnrichedFunctor) (y z : X) :
    (x ⟶[V] y) ◁ (β_ K (y ⟶[V] z)).hom ≫ (α_ _ _ _).inv ≫ eComp V x y z ▷ K ≫
      uncurry (p.app z) =
        (α_ (x ⟶[V] y) K (y ⟶[V] z)).inv ≫ uncurry (p.app y) ▷ _ ≫ act G y z := by
  have h := graded_uncurry p y z
  rw [act_rep] at h
  exact h

/-- **Enriched Yoneda lemma**, at every grade: a graded transformation out of `Hom(x, -)`
is determined by its value at the enriched identity of `x`. -/
theorem eq_yonedaGraded {x : X} {G : Dg} {K : V}
    (p : GradedNatTrans ((Center.ofBraided V).obj K) (rep x).toEnrichedFunctor
      G.toEnrichedFunctor) :
    p = yonedaGraded x G (yonedaEval p) := by
  ext y
  apply uncurry_injective
  rw [uncurry_yonedaGraded_app]
  have h := graded_uncurry_rep p x y
  have key : (β_ K (x ⟶[V] y)).hom ≫ uncurry (p.app y) = yonedaEval p ▷ _ ≫ act G x y := by
    have h' := congrArg (fun t ↦ (λ_ _).inv ≫ eId V x ▷ _ ≫ t) h
    rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, leftUnitor_tensor_inv_assoc,
      associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, Category.assoc, e_id_comp, MonoidalCategory.id_whiskerRight,
      Category.id_comp] at h'
    rw [h', yonedaEval, leftUnitor_tensor_inv_assoc, associator_inv_naturality_left_assoc,
      Iso.hom_inv_id_assoc, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
  rw [← key, SymmetricCategory.symmetry_assoc]

section DiagramHom

variable [HasProductsOfShape X V] [HasProductsOfShape (X × X) V] [HasEqualizers V]

/-- The Yoneda evaluation of a generalized element of an enriched hom out of `Hom(x, -)`. -/
def evalHom {x : X} {G : Dg} {K : V} (f : K ⟶ (rep x ⟶[V] G)) : K ⟶ G.toEnrichedFunctor.obj x :=
  yonedaEval (diagramEnrichedHomEquiv (rep x).toEnrichedFunctor G.toEnrichedFunctor K f)

theorem evalHom_eq {x : X} {G : Dg} {K : V} (f : K ⟶ (rep x ⟶[V] G)) :
    evalHom f = (λ_ K).inv ≫ eId V x ▷ K ≫
      uncurry (f ≫ diagramEnrichedHomProjection (rep x).toEnrichedFunctor
        G.toEnrichedFunctor x) := by
  rw [evalHom, yonedaEval, diagramEnrichedHomEquiv_app]

/-- The enriched Yoneda lemma: an element of the enriched hom out of `Hom(x, -)` is
determined by its Yoneda evaluation. -/
theorem evalHom_injective {x : X} {G : Dg} {K : V} {f g : K ⟶ (rep x ⟶[V] G)}
    (h : evalHom f = evalHom g) : f = g := by
  apply (diagramEnrichedHomEquiv (rep x).toEnrichedFunctor G.toEnrichedFunctor K).injective
  rw [eq_yonedaGraded (diagramEnrichedHomEquiv (rep x).toEnrichedFunctor G.toEnrichedFunctor K f),
    eq_yonedaGraded (diagramEnrichedHomEquiv (rep x).toEnrichedFunctor G.toEnrichedFunctor K g)]
  exact congrArg (yonedaGraded x G) h

theorem evalHom_precomp {x : X} {G : Dg} {K L : V} (k : L ⟶ K) (f : K ⟶ (rep x ⟶[V] G)) :
    evalHom (k ≫ f) = k ≫ evalHom f := by
  rw [evalHom_eq, evalHom_eq, Category.assoc, uncurry_natural_left, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc]

theorem evalHom_comp {x x' : X} {G : Dg} {K L : V} (m : K ⟶ (rep x ⟶[V] rep x'))
    (n : L ⟶ (rep x' ⟶[V] G)) :
    evalHom ((m ⊗ₘ n) ≫ eComp V (rep x) (rep x') G) =
      evalHom m ▷ L ≫
        uncurry (n ≫ diagramEnrichedHomProjection (rep x').toEnrichedFunctor
          G.toEnrichedFunctor x) := by
  rw [evalHom_eq, evalHom_eq, Category.assoc, diagram_eComp_π, tensorHom_comp_tensorHom_assoc]
  erw [uncurry_tensor_eComp]
  rw [leftUnitor_tensor_inv_assoc, associator_inv_naturality_left_assoc,
    Iso.hom_inv_id_assoc, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]

theorem evalHom_eId (x : X) : evalHom (eId V (rep x)) = eId V x := by
  rw [evalHom_eq, diagram_eId_π]
  change _ ≫ _ ≫ uncurry (MonoidalClosed.id _) = _
  rw [MonoidalClosed.id_eq, uncurry_curry, rightUnitor_naturality, ← unitors_equal,
    Iso.inv_hom_id_assoc]

/-- The action of the enriched Yoneda embedding on hom objects. -/
def yonedaMap (x x' : X) : (EnrichedCategory.Hom x' x : V) ⟶ (rep (V := V) x ⟶[V] rep x') :=
  (diagramEnrichedHomEquiv _ _ _).symm
    (yonedaGraded x (rep x') (𝟙 (EnrichedCategory.Hom x' x : V)))

@[simp]
theorem evalHom_yonedaMap (x x' : X) : evalHom (yonedaMap (V := V) x x') = 𝟙 _ := by
  rw [evalHom, yonedaMap, Equiv.apply_symm_apply,
    yonedaEval_yonedaGraded]

theorem uncurry_yonedaMap_π (x x' y : X) :
    uncurry (yonedaMap (V := V) x x' ≫ diagramEnrichedHomProjection (V := V) (A := V)
      (rep x).toEnrichedFunctor (rep x').toEnrichedFunctor y) =
      (β_ (EnrichedCategory.Hom x y : V) (EnrichedCategory.Hom x' x : V)).hom ≫
        eComp V x' x y := by
  rw [yonedaMap, diagramEnrichedHomEquiv_symm_projection, uncurry_yonedaGraded_app, act_rep,
    MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- **The enriched Yoneda embedding** of the opposite of `X` into enriched diagrams
`X → V`, sending `x` to `Hom(x, -)`. -/
def yonedaEmbedding : EnrichedFunctor V Xᵒᵖ Dg where
  obj x := rep x.unop
  map x x' := yonedaMap x.unop x'.unop
  map_id x := evalHom_injective (by
    rw [evalHom_precomp, evalHom_yonedaMap]
    erw [Category.comp_id]
    rw [evalHom_eId]
    rfl)
  map_comp x x' x'' := evalHom_injective (by
    rw [evalHom_precomp, evalHom_yonedaMap]
    erw [Category.comp_id]
    rw [evalHom_comp, evalHom_yonedaMap]
    erw [MonoidalCategory.id_whiskerRight, Category.id_comp, uncurry_yonedaMap_π]
    rfl)

@[simp]
theorem yonedaEmbedding_obj (x : Xᵒᵖ) : (yonedaEmbedding (V := V)).obj x = rep x.unop :=
  rfl

/-- The enriched Yoneda embedding is an isomorphism on every enriched hom object. -/
instance isIso_yonedaMap (x x' : X) : IsIso (yonedaMap (V := V) x x') := by
  have h₁ : yonedaMap (V := V) x x' ≫ evalHom (𝟙 (rep (V := V) x ⟶[V] rep x')) = 𝟙 _ := by
    rw [← evalHom_precomp, Category.comp_id, evalHom_yonedaMap]
  have h₂ : evalHom (𝟙 (rep (V := V) x ⟶[V] rep x')) ≫ yonedaMap x x' = 𝟙 _ :=
    evalHom_injective (by
      rw [evalHom_precomp, evalHom_yonedaMap]
      exact Category.comp_id _)
  exact ⟨⟨_, h₁, h₂⟩⟩

instance yonedaEmbedding_map_isIso (x x' : Xᵒᵖ) : IsIso ((yonedaEmbedding (V := V)).map x x') :=
  isIso_yonedaMap x.unop x'.unop

end DiagramHom

section Model

variable [ModelCategory V] [ModelCategory (EnrichedFunctorCategory V X V)]

omit [SymmetricCategory V] in
/-- A representable is cofibrant in any model structure on enriched diagrams whose
cofibrations are the projective cofibrations, when the unit of `V` is cofibrant. -/
theorem isCofibrant_rep
    (hcof : cofibrations Dg = EnrichedFunctorCategory.projectiveCofibrations)
    [IsCofibrant (𝟙_ V)] (x : X) : IsCofibrant (rep (V := V) x) := by
  rw [isCofibrant_iff, cofibration_iff, hcof]
  intro P Q p hp
  have : Fibration (component p x) := (fibration_iff _).2 (hp.1 x)
  have : WeakEquivalence (component p x) := (weakEquivalence_iff _).2 (hp.2 x)
  refine ⟨fun {f g} sq ↦ ?_⟩
  let e := enrichedRepresentableHomEquiv (E := E) x
  have sq' : CommSq (initial.to _) (initial.to (𝟙_ V)) (component p x) (e Q g) :=
    ⟨initial.hom_ext _ _⟩
  refine ⟨⟨{ l := (e P).symm sq'.lift, fac_left := initial.hom_ext _ _, fac_right := ?_ }⟩⟩
  apply (e Q).injective
  have h := (e P).apply_symm_apply sq'.lift
  rw [enrichedRepresentableHomEquiv_apply] at h ⊢
  rw [component_comp, ← Category.assoc, h, sq'.fac_right]

omit [SymmetricCategory V] in
/-- A representable `Hom(x, -)` is fibrant in any model structure on enriched diagrams whose
fibrations are the projective fibrations, when its values are fibrant. -/
theorem isFibrant_rep (hfib : fibrations Dg = EnrichedFunctorCategory.projectiveFibrations)
    (T : EnrichedTensors V V) (x : X) (hx : ∀ y, IsFibrant (x ⟶[V] y)) : IsFibrant (rep (V := V) x) := by
  rw [isFibrant_iff, fibration_iff, hfib]
  intro y
  let F := evaluation (V := V) (C := X) (A := V) y
  let : F.IsRightAdjoint := (T.freeEvaluationAdjunction y).isRightAdjoint
  have ht := IsTerminal.isTerminalObj F (⊤_ Dg) terminalIsTerminal
  have := hx y
  exact (fibration_iff _).1 ((isFibrant_iff_of_isTerminal (F.map (terminal.from (rep x))) ht).1 this)

end Model

section Presheaf

variable {C : Type w} [EnrichedCategory V C] [HasProductsOfShape Cᵒᵖ V]
  [HasProductsOfShape (Cᵒᵖ × Cᵒᵖ) V] [HasEqualizers V]

/-- **The enriched Yoneda embedding** of `C` into enriched presheaves `Cᵒᵖ → V`,
sending `c` to `Hom(-, c)`. -/
def presheafYoneda : EnrichedFunctor V C (EnrichedFunctorCategory V Cᵒᵖ V) where
  obj c := rep (op c)
  map c d := yonedaMap (op c) (op d)
  map_id c := evalHom_injective (by
    rw [evalHom_precomp, evalHom_yonedaMap]
    erw [Category.comp_id]
    rw [evalHom_eId]
    rfl)
  map_comp c d e := evalHom_injective (by
    rw [evalHom_precomp, evalHom_yonedaMap]
    erw [Category.comp_id]
    rw [evalHom_comp, evalHom_yonedaMap]
    erw [MonoidalCategory.id_whiskerRight, Category.id_comp, uncurry_yonedaMap_π, eComp_op_eq,
      SymmetricCategory.symmetry_assoc])

@[simp]
theorem presheafYoneda_obj (c : C) : (presheafYoneda (V := V)).obj c = rep (op c) :=
  rfl

/-- The enriched Yoneda embedding is an isomorphism on every enriched hom object. -/
instance presheafYoneda_map_isIso (c d : C) : IsIso ((presheafYoneda (V := V)).map c d) :=
  isIso_yonedaMap (op c) (op d)

end Presheaf

end

end HigherToposTheory.EnrichedModel.EnrichedYoneda
