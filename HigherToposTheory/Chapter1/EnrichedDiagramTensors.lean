module

public import HigherToposTheory.Chapter1.EnrichedDiagramFree
public import HigherToposTheory.Chapter1.EnrichedDiagramHomObjects
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Enrichment, tensors and cotensors of enriched diagrams

The enriched hom represents Mathlib's graded natural transformations. Its two
equalizer maps encode the two paths of enriched naturality. Tensor and cotensor
objects and their units and counits are formed at each object of the index.
-/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Category Limits MonoidalCategory BraidedCategory

universe u v w a h

namespace HigherToposTheory.EnrichedFunctorCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type w} [EnrichedCategory V C] {A : Type a} [Category.{h} A]
  [EnrichedOrdinaryCategory V A]

local notation "D" => EnrichedFunctorCategory V C A

/-- Composition of two generalized elements of enriched homs. -/
private def compose {K L : V} {X Y Z : A}
    (f : K ⟶ (X ⟶[V] Y)) (g : L ⟶ (Y ⟶[V] Z)) : K ⊗ L ⟶ (X ⟶[V] Z) :=
  (f ⊗ₘ g) ≫ eComp V X Y Z

local infixr:80 " ⋆ " => compose

private theorem compose_assoc {K L M : V} {W X Y Z : A}
    (f : K ⟶ (W ⟶[V] X)) (g : L ⟶ (X ⟶[V] Y)) (j : M ⟶ (Y ⟶[V] Z)) :
    (α_ K L M).hom ≫ (f ⋆ (g ⋆ j)) = (f ⋆ g) ⋆ j := by
  simp only [compose]
  conv_lhs =>
    rw [← comp_id f, ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
      ← associator_naturality_assoc, e_assoc']
  conv_rhs =>
    rw [← comp_id j, ← tensorHom_comp_tensorHom_assoc, tensorHom_id]

private theorem compose_pre_left {K K' L : V} {X Y Z : A} (k : K ⟶ K')
    (f : K' ⟶ (X ⟶[V] Y)) (g : L ⟶ (Y ⟶[V] Z)) :
    (k ▷ L) ≫ (f ⋆ g) = (k ≫ f) ⋆ g := by
  rw [compose, compose, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, id_comp]

private theorem compose_pre_right {K L L' : V} {X Y Z : A} (k : L ⟶ L')
    (f : K ⟶ (X ⟶[V] Y)) (g : L' ⟶ (Y ⟶[V] Z)) :
    (K ◁ k) ≫ (f ⋆ g) = f ⋆ (k ≫ g) := by
  rw [compose, compose, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, id_comp]

private theorem compose_id_left {K : V} {X Y : A} (f : K ⟶ (X ⟶[V] Y)) :
    eId V X ⋆ f = (λ_ K).hom ≫ f := by
  apply (cancel_epi (λ_ K).inv).mp
  rw [compose, tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp,
    Iso.inv_hom_id_assoc, comp_id]

private theorem compose_id_right {K : V} {X Y : A} (f : K ⟶ (X ⟶[V] Y)) :
    f ⋆ eId V Y = (ρ_ K).hom ≫ f := by
  apply (cancel_epi (ρ_ K).inv).mp
  rw [compose, tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id,
    Iso.inv_hom_id_assoc, comp_id]

variable [BraidedCategory V]

/-- The two graded naturality paths for a pair of enriched arrows. -/
private def Commutes {H K : V} {X Y X' Y' : A}
    (f : H ⟶ (X ⟶[V] Y)) (g : H ⟶ (X' ⟶[V] Y'))
    (p : K ⟶ (X ⟶[V] X')) (q : K ⟶ (Y ⟶[V] Y')) : Prop :=
  (β_ K H).hom ≫ (f ⋆ q) = p ⋆ g

private theorem Commutes.vertical {H K L : V} {X Y X' Y' X'' Y'' : A}
    {f : H ⟶ (X ⟶[V] Y)} {g : H ⟶ (X' ⟶[V] Y')} {j : H ⟶ (X'' ⟶[V] Y'')}
    {p : K ⟶ (X ⟶[V] X')} {q : K ⟶ (Y ⟶[V] Y')}
    {r : L ⟶ (X' ⟶[V] X'')} {s : L ⟶ (Y' ⟶[V] Y'')}
    (hp : Commutes f g p q) (hr : Commutes g j r s) :
    Commutes f j (p ⋆ r) (q ⋆ s) := by
  unfold Commutes at *
  rw [braiding_tensor_left_hom_assoc, compose_assoc, compose_pre_left, hp,
    ← compose_assoc, Iso.inv_hom_id_assoc, compose_pre_right, hr, compose_assoc]

private theorem Commutes.horizontal {H I K : V} {X Y Z X' Y' Z' : A}
    {f : H ⟶ (X ⟶[V] Y)} {g : H ⟶ (X' ⟶[V] Y')}
    {j : I ⟶ (Y ⟶[V] Z)} {k : I ⟶ (Y' ⟶[V] Z')}
    {p : K ⟶ (X ⟶[V] X')} {q : K ⟶ (Y ⟶[V] Y')} {r : K ⟶ (Z ⟶[V] Z')}
    (hf : Commutes f g p q) (hj : Commutes j k q r) :
    Commutes (f ⋆ j) (g ⋆ k) p r := by
  unfold Commutes at *
  rw [braiding_tensor_right_hom_assoc, ← compose_assoc f j r,
    Iso.inv_hom_id_assoc, compose_pre_right, hj, compose_assoc, compose_pre_left, hf,
    ← compose_assoc, Iso.inv_hom_id_assoc]

private theorem Commutes.pre_horizontal {H I K : V} {X Y X' Y' : A}
    {f : H ⟶ (X ⟶[V] Y)} {g : H ⟶ (X' ⟶[V] Y')}
    {p : K ⟶ (X ⟶[V] X')} {q : K ⟶ (Y ⟶[V] Y')}
    (hf : Commutes f g p q) (i : I ⟶ H) : Commutes (i ≫ f) (i ≫ g) p q := by
  unfold Commutes at *
  rw [← compose_pre_left, ← braiding_naturality_right_assoc, hf, compose_pre_right]

private theorem Commutes.pre_vertical {H K L : V} {X Y X' Y' : A}
    {f : H ⟶ (X ⟶[V] Y)} {g : H ⟶ (X' ⟶[V] Y')}
    {p : K ⟶ (X ⟶[V] X')} {q : K ⟶ (Y ⟶[V] Y')}
    (hf : Commutes f g p q) (i : L ⟶ K) : Commutes f g (i ≫ p) (i ≫ q) := by
  unfold Commutes at *
  rw [← compose_pre_right, ← braiding_naturality_left_assoc, hf, compose_pre_left]

private theorem Commutes.horizontal_id {K : V} {X Y : A} (p : K ⟶ (X ⟶[V] Y)) :
    Commutes (eId V X) (eId V Y) p p := by
  simp only [Commutes, compose_id_left, compose_id_right, braiding_tensorUnit_right,
    assoc, Iso.inv_hom_id_assoc]

private theorem Commutes.vertical_id {K : V} {X Y : A} (p : K ⟶ (X ⟶[V] Y)) :
    Commutes p p (eId V X) (eId V Y) := by
  simp only [Commutes, compose_id_left, compose_id_right, braiding_tensorUnit_left,
    assoc, Iso.inv_hom_id_assoc]

private theorem gradedCondition {F G : D} {K : V}
    (p : GradedNatTrans ((Center.ofBraided V).obj K) F.toEnrichedFunctor G.toEnrichedFunctor)
    (x y : C) :
    Commutes (F.toEnrichedFunctor.map x y) (G.toEnrichedFunctor.map x y) (p.app x) (p.app y) :=
  p.naturality x y

private def gradedCompose {K L : V} {F G H : D}
    (p : GradedNatTrans ((Center.ofBraided V).obj K) F.toEnrichedFunctor G.toEnrichedFunctor)
    (q : GradedNatTrans ((Center.ofBraided V).obj L) G.toEnrichedFunctor H.toEnrichedFunctor) :
    GradedNatTrans ((Center.ofBraided V).obj (K ⊗ L)) F.toEnrichedFunctor H.toEnrichedFunctor where
  app x := p.app x ⋆ q.app x
  naturality x y := (gradedCondition p x y).vertical (gradedCondition q x y)


omit [BraidedCategory V] in
private theorem compose_ordinary_right {K : V} {X Y Z : A}
    (f : K ⟶ (X ⟶[V] Y)) (g : Y ⟶ Z) :
    f ⋆ eHomEquiv V g = (ρ_ K).hom ≫ f ≫ eHomWhiskerLeft V X g := by
  rw [compose, tensorHom_def_assoc, eHomWhiskerLeft, ← assoc (ρ_ K).hom f,
    ← rightUnitor_naturality, assoc, Iso.hom_inv_id_assoc]

omit [BraidedCategory V] in
private theorem compose_ordinary_left {K : V} {X Y Z : A}
    (f : X ⟶ Y) (g : K ⟶ (Y ⟶[V] Z)) :
    eHomEquiv V f ⋆ g = (λ_ K).hom ≫ g ≫ eHomWhiskerRight V f Z := by
  rw [compose, tensorHom_def'_assoc, eHomWhiskerRight, ← assoc (λ_ K).hom g,
    ← leftUnitor_naturality, assoc, Iso.hom_inv_id_assoc]

private theorem unitGrade_condition {F G : D}
    (f : ∀ x : C, F.toEnrichedFunctor.obj x ⟶ G.toEnrichedFunctor.obj x) (x y : C) :
    Commutes (F.toEnrichedFunctor.map x y) (G.toEnrichedFunctor.map x y)
        (eHomEquiv V (f x)) (eHomEquiv V (f y)) ↔
      F.toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V _ (f y) =
        G.toEnrichedFunctor.map x y ≫ eHomWhiskerRight V (f x) _ := by
  rw [Commutes, compose_ordinary_right, compose_ordinary_left, braiding_tensorUnit_left,
    assoc, Iso.inv_hom_id_assoc, cancel_epi]

private def unitGradeEquiv (F G : D) :
    (F ⟶ G) ≃ GradedNatTrans ((Center.ofBraided V).obj (𝟙_ V)) F.toEnrichedFunctor
      G.toEnrichedFunctor where
  toFun f := ⟨fun x ↦ eHomEquiv V (component f x), fun x y ↦
    (unitGrade_condition (component f) x y).mpr (component_naturality f x y)⟩
  invFun p := homOfOrdinaryComponents (fun x ↦ (eHomEquiv V).symm (p.app x)) (fun x y ↦
    (unitGrade_condition (F := F) (G := G) (fun z ↦ (eHomEquiv V).symm (p.app z)) x y).mp
      (by simpa only [Equiv.apply_symm_apply] using gradedCondition p x y))
  left_inv f := ordinaryComponent_ext fun x ↦ by
    rw [component_homOfOrdinaryComponents, Equiv.symm_apply_apply]
  right_inv p := GradedNatTrans.ext (funext fun x ↦ by
    change eHomEquiv V (component (homOfOrdinaryComponents
      (fun z ↦ (eHomEquiv V).symm (p.app z)) _) x) = p.app x
    rw [component_homOfOrdinaryComponents, Equiv.apply_symm_apply])

section Enrichment

variable [MonoidalClosed V] [HasProductsOfShape C V] [HasProductsOfShape (C × C) V]
  [HasEqualizers V]

/-- A map to the enriched hom of diagrams is determined by its components. -/
theorem diagramEnrichedHom_ext {P Q : EnrichedFunctor V C A} {K : V}
    {f g : K ⟶ diagramEnrichedHom P Q}
    (eq : ∀ x, f ≫ diagramEnrichedHomProjection P Q x = g ≫ diagramEnrichedHomProjection P Q x) :
    f = g :=
  (diagramEnrichedHomEquiv P Q K).injective (GradedNatTrans.ext (funext fun x ↦ by
    rw [diagramEnrichedHomEquiv_app, diagramEnrichedHomEquiv_app, eq x]))

/-- The components of the map assembled from a graded natural transformation. -/
@[reassoc (attr := simp)]
theorem diagramEnrichedHomEquiv_symm_projection {P Q : EnrichedFunctor V C A} {K : V}
    (p : GradedNatTrans ((Center.ofBraided V).obj K) P Q) (x : C) :
    (diagramEnrichedHomEquiv P Q K).symm p ≫ diagramEnrichedHomProjection P Q x = p.app x := by
  rw [← diagramEnrichedHomEquiv_app, Equiv.apply_symm_apply]

/-- The enriched identity of a diagram, induced by its component identities. -/
def diagramId (F : D) : 𝟙_ V ⟶ diagramEnrichedHom F.toEnrichedFunctor F.toEnrichedFunctor :=
  (diagramEnrichedHomEquiv _ _ _).symm ⟨fun x ↦ eId V (F.toEnrichedFunctor.obj x), fun x y ↦
    Commutes.vertical_id (F.toEnrichedFunctor.map x y)⟩

/-- The enriched composition induced by componentwise composition. -/
def diagramComp (F G H : D) :
    diagramEnrichedHom F.toEnrichedFunctor G.toEnrichedFunctor ⊗
        diagramEnrichedHom G.toEnrichedFunctor H.toEnrichedFunctor ⟶
      diagramEnrichedHom F.toEnrichedFunctor H.toEnrichedFunctor :=
  (diagramEnrichedHomEquiv _ _ _).symm
    (gradedCompose (diagramEnrichedHomEquiv _ _ _ (𝟙 _)) (diagramEnrichedHomEquiv _ _ _ (𝟙 _)))

private theorem diagramComp_projection (F G H : D) (x : C) :
    diagramComp F G H ≫ diagramEnrichedHomProjection _ _ x =
      diagramEnrichedHomProjection F.toEnrichedFunctor G.toEnrichedFunctor x ⋆
        diagramEnrichedHomProjection G.toEnrichedFunctor H.toEnrichedFunctor x := by
  rw [diagramComp, diagramEnrichedHomEquiv_symm_projection]
  change ((diagramEnrichedHomEquiv _ _ _ (𝟙 _)).app x ⋆
    (diagramEnrichedHomEquiv _ _ _ (𝟙 _)).app x) = _
  rw [diagramEnrichedHomEquiv_app, diagramEnrichedHomEquiv_app, id_comp, id_comp]

private theorem diagramId_projection (F : D) (x : C) :
    diagramId F ≫ diagramEnrichedHomProjection _ _ x = eId V (F.toEnrichedFunctor.obj x) := by
  rw [diagramId, diagramEnrichedHomEquiv_symm_projection]

/-- The enrichment of the original category of genuine enriched transformations,
with the enriched hom objects `diagramEnrichedHom`. -/
instance diagramEnrichedCategory : EnrichedCategory V D where
  Hom F G := diagramEnrichedHom F.toEnrichedFunctor G.toEnrichedFunctor
  id := by exact diagramId
  comp := by exact diagramComp
  id_comp F G := by
    apply diagramEnrichedHom_ext
    intro x
    simp only [assoc, id_comp, diagramComp_projection, compose_pre_left, diagramId_projection,
      compose_id_left, Iso.inv_hom_id_assoc]
  comp_id F G := by
    apply diagramEnrichedHom_ext
    intro x
    simp only [assoc, id_comp, diagramComp_projection, compose_pre_right, diagramId_projection,
      compose_id_right, Iso.inv_hom_id_assoc]
  assoc F G H I := by
    apply diagramEnrichedHom_ext
    intro x
    simp only [assoc, diagramComp_projection, compose_pre_left, compose_pre_right]
    rw [← compose_assoc, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)]
theorem diagram_eId_π (F : D) (x : C) :
    eId V F ≫ diagramEnrichedHomProjection F.toEnrichedFunctor F.toEnrichedFunctor x =
      eId V (F.toEnrichedFunctor.obj x) :=
  diagramId_projection F x

@[reassoc (attr := simp)]
theorem diagram_eComp_π (F G H : D) (x : C) :
    eComp V F G H ≫ diagramEnrichedHomProjection F.toEnrichedFunctor H.toEnrichedFunctor x =
      (diagramEnrichedHomProjection F.toEnrichedFunctor G.toEnrichedFunctor x ⊗ₘ
        diagramEnrichedHomProjection G.toEnrichedFunctor H.toEnrichedFunctor x) ≫ eComp V _ _ _ :=
  diagramComp_projection F G H x

/-- Ordinary enriched transformations are the unit elements of the diagram hom. -/
def ordinaryHomEquiv (F G : D) :
    (F ⟶ G) ≃ (𝟙_ V ⟶ diagramEnrichedHom F.toEnrichedFunctor G.toEnrichedFunctor) :=
  (unitGradeEquiv F G).trans (diagramEnrichedHomEquiv _ _ _).symm

private theorem ordinaryHomEquiv_projection {F G : D} (f : F ⟶ G) (x : C) :
    ordinaryHomEquiv F G f ≫ diagramEnrichedHomProjection _ _ x =
      eHomEquiv V (component f x) := by
  rw [ordinaryHomEquiv, Equiv.trans_apply, diagramEnrichedHomEquiv_symm_projection]
  rfl

instance diagramEnrichedOrdinaryCategory : EnrichedOrdinaryCategory V D where
  toEnrichedCategory := diagramEnrichedCategory
  homEquiv {F G} := by exact ordinaryHomEquiv F G
  homEquiv_id F := by
    apply diagramEnrichedHom_ext
    intro x
    exact (ordinaryHomEquiv_projection (𝟙 F) x).trans
      (by rw [component_id, eHomEquiv_id, diagram_eId_π])
  homEquiv_comp {F G H} f g := by
    apply diagramEnrichedHom_ext
    intro x
    refine (ordinaryHomEquiv_projection (f ≫ g) x).trans ?_
    simp only [component_comp, eHomEquiv_comp, assoc, diagram_eComp_π]
    rw [tensorHom_comp_tensorHom_assoc]
    erw [ordinaryHomEquiv_projection f x, ordinaryHomEquiv_projection g x]

/-- The ordinary-category bijection for the diagram enrichment is componentwise. -/
@[reassoc (attr := simp)]
theorem diagram_eHomEquiv_π {F G : D} (f : F ⟶ G) (x : C) :
    eHomEquiv V f ≫ diagramEnrichedHomProjection F.toEnrichedFunctor G.toEnrichedFunctor x =
      eHomEquiv V (component f x) :=
  ordinaryHomEquiv_projection f x

end Enrichment


private theorem Commutes.cancel_tensor {H K L : V} {X Y X' Y' X'' Y'' : A}
    {f : H ⟶ (X ⟶[V] Y)} {g : H ⟶ (X' ⟶[V] Y')} {j : H ⟶ (X'' ⟶[V] Y'')}
    {p : K ⟶ (X ⟶[V] X')} {q : K ⟶ (Y ⟶[V] Y')}
    {r : L ⟶ (X' ⟶[V] X'')} {s : L ⟶ (Y' ⟶[V] Y'')}
    (hp : Commutes f g p q) (hr : Commutes f j (p ⋆ r) (q ⋆ s))
    (hinj : Function.Injective (fun t : L ⊗ H ⟶ (X' ⟶[V] Y'') ↦ p ⋆ t)) :
    Commutes g j r s := by
  unfold Commutes at *
  rw [braiding_tensor_left_hom_assoc, compose_assoc, compose_pre_left, hp,
    ← compose_assoc, Iso.inv_hom_id_assoc, compose_pre_right,
    ← compose_assoc p r j, cancel_epi] at hr
  exact hinj hr

private theorem Commutes.cancel_cotensor {H K L : V} {X Y X' Y' X'' Y'' : A}
    {f : H ⟶ (X ⟶[V] Y)} {g : H ⟶ (X' ⟶[V] Y')} {j : H ⟶ (X'' ⟶[V] Y'')}
    {p : K ⟶ (X ⟶[V] X')} {q : K ⟶ (Y ⟶[V] Y')}
    {r : L ⟶ (X' ⟶[V] X'')} {s : L ⟶ (Y' ⟶[V] Y'')}
    (hr : Commutes g j r s) (hp : Commutes f j (p ⋆ r) (q ⋆ s))
    (hinj : Function.Injective (fun t : K ⊗ H ⟶ (X ⟶[V] Y') ↦ t ⋆ s)) :
    Commutes f g p q := by
  unfold Commutes at *
  apply hinj
  change ((β_ K H).hom ≫ (f ⋆ q)) ⋆ s = (p ⋆ g) ⋆ s
  rw [← compose_pre_left]
  apply (cancel_epi ((α_ K L H).hom ≫ K ◁ (β_ L H).hom ≫ (α_ K H L).inv)).mp
  simp only [assoc]
  rw [← compose_assoc p g s, Iso.inv_hom_id_assoc, compose_pre_right, hr, compose_assoc]
  simpa only [braiding_tensor_left_hom_assoc, compose_assoc] using hp

section Pointwise

variable (T : EnrichedTensors V A) (S : EnrichedCotensors V A)

/-- The tensor action on an enriched hom, transposed along the tensor unit. -/
def tensorHomMap (K : V) {H : V} {X Y : A} (f : H ⟶ (X ⟶[V] Y)) :
    H ⟶ (T.tensor X K ⟶[V] T.tensor Y K) :=
  (T.equiv X).symm ((β_ K H).hom ≫ (f ⋆ T.unit Y K))

private theorem tensorHomMap_condition (K : V) {H : V} {X Y : A} (f : H ⟶ (X ⟶[V] Y)) :
    Commutes f (tensorHomMap T K f) (T.unit X K) (T.unit Y K) :=
  ((T.equiv X).apply_symm_apply _).symm

private def cotensorEquiv {K L : V} (Y X : A) :
    (L ⟶ (X ⟶[V] S.cotensor Y K)) ≃ (L ⊗ K ⟶ (X ⟶[V] Y)) :=
  Equiv.ofBijective _ (S.represents Y X K L)

/-- The cotensor action on an enriched hom, transposed along the cotensor counit. -/
def cotensorHomMap (K : V) {H : V} {X Y : A} (f : H ⟶ (X ⟶[V] Y)) :
    H ⟶ (S.cotensor X K ⟶[V] S.cotensor Y K) :=
  (cotensorEquiv S Y _).symm ((β_ K H).inv ≫ (S.counit X K ⋆ f))

private theorem cotensorHomMap_condition (K : V) {H : V} {X Y : A}
    (f : H ⟶ (X ⟶[V] Y)) :
    Commutes (cotensorHomMap S K f) f (S.counit X K) (S.counit Y K) := by
  have eq := (cotensorEquiv S Y (S.cotensor X K)).apply_symm_apply
    ((β_ K H).inv ≫ (S.counit X K ⋆ f))
  change cotensorHomMap S K f ⋆ S.counit Y K = _
    at eq
  unfold Commutes
  rw [eq, Iso.hom_inv_id_assoc]

/-- Tensor a diagram pointwise, with the action obtained by transposing the tensor units. -/
@[expose] def pointwiseDiagramTensor (F : D) (K : V) : D :=
  of {
    obj x := T.tensor (F.toEnrichedFunctor.obj x) K
    map x y := tensorHomMap T K (F.toEnrichedFunctor.map x y)
    map_id x := by
      apply (T.equiv (F.toEnrichedFunctor.obj x)).injective
      change T.unit _ K ⋆ (eId V x ≫ tensorHomMap T K _) = T.unit _ K ⋆ eId V _
      have eq := (tensorHomMap_condition T K (F.toEnrichedFunctor.map x x)).pre_horizontal (eId V x)
      rw [F.toEnrichedFunctor.map_id] at eq
      exact eq.symm.trans (Commutes.horizontal_id _)
    map_comp x y z := by
      apply (T.equiv (F.toEnrichedFunctor.obj x)).injective
      change T.unit _ K ⋆ (eComp V x y z ≫ tensorHomMap T K _) =
        T.unit _ K ⋆ (tensorHomMap T K _ ⋆ tensorHomMap T K _)
      have eq := (tensorHomMap_condition T K (F.toEnrichedFunctor.map x z)).pre_horizontal
        (eComp V x y z)
      rw [F.toEnrichedFunctor.map_comp] at eq
      exact eq.symm.trans ((tensorHomMap_condition T K (F.toEnrichedFunctor.map x y)).horizontal
        (tensorHomMap_condition T K (F.toEnrichedFunctor.map y z))) }

/-- Cotensor a diagram pointwise, with the action obtained by transposing the cotensor counits. -/
@[expose] def pointwiseCotensor (F : D) (K : V) : D :=
  of {
    obj x := S.cotensor (F.toEnrichedFunctor.obj x) K
    map x y := cotensorHomMap S K (F.toEnrichedFunctor.map x y)
    map_id x := by
      apply (cotensorEquiv S (F.toEnrichedFunctor.obj x) _).injective
      change (eId V x ≫ cotensorHomMap S K _) ⋆ S.counit _ K = eId V _ ⋆ S.counit _ K
      apply (cancel_epi (β_ K (𝟙_ V)).hom).mp
      have eq := (cotensorHomMap_condition S K (F.toEnrichedFunctor.map x x)).pre_horizontal (eId V x)
      rw [F.toEnrichedFunctor.map_id] at eq
      exact eq.trans (Commutes.horizontal_id _).symm
    map_comp x y z := by
      apply (cotensorEquiv S (F.toEnrichedFunctor.obj z) _).injective
      change (eComp V x y z ≫ cotensorHomMap S K _) ⋆ S.counit _ K =
        (cotensorHomMap S K _ ⋆ cotensorHomMap S K _) ⋆ S.counit _ K
      apply (cancel_epi (β_ K ((x ⟶[V] y) ⊗ (y ⟶[V] z))).hom).mp
      have eq := (cotensorHomMap_condition S K (F.toEnrichedFunctor.map x z)).pre_horizontal
        (eComp V x y z)
      rw [F.toEnrichedFunctor.map_comp] at eq
      exact eq.trans (((cotensorHomMap_condition S K (F.toEnrichedFunctor.map x y)).horizontal
        (cotensorHomMap_condition S K (F.toEnrichedFunctor.map y z)))).symm }

@[simp]
theorem pointwiseTensor_obj (F : D) (K : V) (x : C) :
    (pointwiseDiagramTensor T F K).toEnrichedFunctor.obj x =
      T.tensor (F.toEnrichedFunctor.obj x) K := by
  unfold pointwiseDiagramTensor
  rfl

@[simp]
theorem pointwiseCotensor_obj (F : D) (K : V) (x : C) :
    (pointwiseCotensor S F K).toEnrichedFunctor.obj x = S.cotensor (F.toEnrichedFunctor.obj x) K := by
  unfold pointwiseCotensor
  rfl

/-- The components of the tensor unit form a graded enriched transformation. -/
def pointwiseTensorUnit (F : D) (K : V) :
    GradedNatTrans ((Center.ofBraided V).obj K) F.toEnrichedFunctor
      (pointwiseDiagramTensor T F K).toEnrichedFunctor where
  app x := T.unit (F.toEnrichedFunctor.obj x) K
  naturality x y := tensorHomMap_condition T K (F.toEnrichedFunctor.map x y)

/-- The components of the cotensor counit form a graded enriched transformation. -/
def pointwiseCotensorCounit (F : D) (K : V) :
    GradedNatTrans ((Center.ofBraided V).obj K) (pointwiseCotensor S F K).toEnrichedFunctor
      F.toEnrichedFunctor where
  app x := S.counit (F.toEnrichedFunctor.obj x) K
  naturality x y := cotensorHomMap_condition S K (F.toEnrichedFunctor.map x y)

/-- The enriched tensor action is characterized by the graded naturality of its unit. -/
theorem pointwiseTensor_map_transpose (F : D) (K : V) (x y : C) :
    T.equiv (F.toEnrichedFunctor.obj x) ((pointwiseDiagramTensor T F K).toEnrichedFunctor.map x y) =
      (β_ K (x ⟶[V] y)).hom ≫
        (F.toEnrichedFunctor.map x y ⊗ₘ T.unit (F.toEnrichedFunctor.obj y) K) ≫ eComp V _ _ _ := by
  exact (tensorHomMap_condition T K (F.toEnrichedFunctor.map x y)).symm

/-- The enriched cotensor action is characterized by the graded naturality of its counit. -/
theorem pointwiseCotensor_map_transpose (F : D) (K : V) (x y : C) :
    (β_ K (x ⟶[V] y)).hom ≫
        ((pointwiseCotensor S F K).toEnrichedFunctor.map x y ⊗ₘ S.counit (F.toEnrichedFunctor.obj y) K) ≫
          eComp V _ _ _ =
      (S.counit (F.toEnrichedFunctor.obj x) K ⊗ₘ F.toEnrichedFunctor.map x y) ≫ eComp V _ _ _ :=
  cotensorHomMap_condition S K (F.toEnrichedFunctor.map x y)

end Pointwise


section UniversalProperties

variable [MonoidalClosed V] [HasProductsOfShape C V] [HasProductsOfShape (C × C) V]
  [HasEqualizers V]

private theorem tensorTranspose_π (T : EnrichedTensors V A) (F G : D) (K L : V)
    (f : L ⟶ diagramEnrichedHom (pointwiseDiagramTensor T F K).toEnrichedFunctor
      G.toEnrichedFunctor) (x : C) :
    ((diagramEnrichedHomEquiv _ _ _).symm (pointwiseTensorUnit T F K) ⊗ₘ f) ≫ eComp V _ _ G ≫
        diagramEnrichedHomProjection F.toEnrichedFunctor G.toEnrichedFunctor x =
      T.unit _ K ⋆ (f ≫ diagramEnrichedHomProjection
        (pointwiseDiagramTensor T F K).toEnrichedFunctor G.toEnrichedFunctor x) := by
  rw [diagram_eComp_π, tensorHom_comp_tensorHom_assoc, diagramEnrichedHomEquiv_symm_projection]
  rfl

private theorem cotensorTranspose_π (S : EnrichedCotensors V A) (F G : D) (K L : V)
    (f : L ⟶ diagramEnrichedHom F.toEnrichedFunctor
      (pointwiseCotensor S G K).toEnrichedFunctor) (x : C) :
    (f ⊗ₘ (diagramEnrichedHomEquiv _ _ _).symm (pointwiseCotensorCounit S G K)) ≫ eComp V F _ _ ≫
        diagramEnrichedHomProjection F.toEnrichedFunctor G.toEnrichedFunctor x =
      (f ≫ diagramEnrichedHomProjection F.toEnrichedFunctor
        (pointwiseCotensor S G K).toEnrichedFunctor x) ⋆ S.counit _ K := by
  rw [diagram_eComp_π, tensorHom_comp_tensorHom_assoc, diagramEnrichedHomEquiv_symm_projection]
  rfl

/-- The actual enriched tensor of diagrams, with its pointwise unit. -/
@[expose] def diagramTensors (T : EnrichedTensors V A) : EnrichedTensors V D where
  tensor := pointwiseDiagramTensor T
  unit F K := (diagramEnrichedHomEquiv _ _ _).symm (pointwiseTensorUnit T F K)
  represents F G K L := by
    constructor
    · intro f g eq
      apply diagramEnrichedHom_ext
      intro x
      apply (T.equiv (F.toEnrichedFunctor.obj x)).injective
      change T.unit _ K ⋆ (f ≫ diagramEnrichedHomProjection _ _ x) =
        T.unit _ K ⋆ (g ≫ diagramEnrichedHomProjection _ _ x)
      have h := congrArg (fun t ↦ t ≫ diagramEnrichedHomProjection _ G.toEnrichedFunctor x) eq
      simpa only [assoc, tensorTranspose_π] using h
    · intro f
      let p := diagramEnrichedHomEquiv F.toEnrichedFunctor G.toEnrichedFunctor (K ⊗ L) f
      let q (x : C) := (T.equiv (F.toEnrichedFunctor.obj x)).symm (p.app x)
      have eq (x : C) : T.unit _ K ⋆ q x = p.app x := (T.equiv _).apply_symm_apply _
      let r : GradedNatTrans ((Center.ofBraided V).obj L)
          (pointwiseDiagramTensor T F K).toEnrichedFunctor G.toEnrichedFunctor :=
        ⟨q, fun x y ↦ (gradedCondition (pointwiseTensorUnit T F K) x y).cancel_tensor
          (by
            change Commutes _ _ (T.unit _ K ⋆ q x) (T.unit _ K ⋆ q y)
            rw [eq x, eq y]
            exact gradedCondition p x y)
          (T.equiv (F.toEnrichedFunctor.obj x)).injective⟩
      refine ⟨(diagramEnrichedHomEquiv _ _ _).symm r, diagramEnrichedHom_ext fun x ↦ ?_⟩
      change (((diagramEnrichedHomEquiv _ _ _).symm (pointwiseTensorUnit T F K) ⊗ₘ
        (diagramEnrichedHomEquiv _ _ _).symm r) ≫
        eComp V F (pointwiseDiagramTensor T F K) G) ≫ diagramEnrichedHomProjection _ _ x =
          f ≫ diagramEnrichedHomProjection _ _ x
      rw [assoc, tensorTranspose_π, diagramEnrichedHomEquiv_symm_projection]
      exact (eq x).trans (diagramEnrichedHomEquiv_app _ _ f x)

/-- The actual enriched cotensor of diagrams, with its pointwise counit. -/
@[expose] def diagramCotensors (S : EnrichedCotensors V A) : EnrichedCotensors V D where
  cotensor := pointwiseCotensor S
  counit G K := (diagramEnrichedHomEquiv _ _ _).symm (pointwiseCotensorCounit S G K)
  represents G F K L := by
    constructor
    · intro f g eq
      apply diagramEnrichedHom_ext
      intro x
      apply (cotensorEquiv S (G.toEnrichedFunctor.obj x) (F.toEnrichedFunctor.obj x)).injective
      change (f ≫ diagramEnrichedHomProjection _ _ x) ⋆ S.counit _ K =
        (g ≫ diagramEnrichedHomProjection _ _ x) ⋆ S.counit _ K
      have h := congrArg (fun t ↦ t ≫ diagramEnrichedHomProjection _ G.toEnrichedFunctor x) eq
      simpa only [assoc, cotensorTranspose_π] using h
    · intro f
      let p := diagramEnrichedHomEquiv F.toEnrichedFunctor G.toEnrichedFunctor (L ⊗ K) f
      let q (x : C) := (cotensorEquiv S (G.toEnrichedFunctor.obj x)
        (F.toEnrichedFunctor.obj x)).symm (p.app x)
      have eq (x : C) : q x ⋆ S.counit _ K = p.app x := (cotensorEquiv S _ _).apply_symm_apply _
      let r : GradedNatTrans ((Center.ofBraided V).obj L) F.toEnrichedFunctor
          (pointwiseCotensor S G K).toEnrichedFunctor :=
        ⟨q, fun x y ↦ (gradedCondition (pointwiseCotensorCounit S G K) x y).cancel_cotensor
          (by
            change Commutes _ _ (q x ⋆ S.counit _ K) (q y ⋆ S.counit _ K)
            rw [eq x, eq y]
            exact gradedCondition p x y)
          (cotensorEquiv S (G.toEnrichedFunctor.obj y) (F.toEnrichedFunctor.obj x)).injective⟩
      refine ⟨(diagramEnrichedHomEquiv _ _ _).symm r, diagramEnrichedHom_ext fun x ↦ ?_⟩
      change (((diagramEnrichedHomEquiv _ _ _).symm r ⊗ₘ
        (diagramEnrichedHomEquiv _ _ _).symm (pointwiseCotensorCounit S G K)) ≫
        eComp V F (pointwiseCotensor S G K) G) ≫ diagramEnrichedHomProjection _ _ x =
          f ≫ diagramEnrichedHomProjection _ _ x
      rw [assoc, cotensorTranspose_π, diagramEnrichedHomEquiv_symm_projection]
      exact (eq x).trans (diagramEnrichedHomEquiv_app _ _ f x)

end UniversalProperties


section Evaluation

open Opposite

variable [MonoidalClosed V] [HasProductsOfShape C V] [HasProductsOfShape (C × C) V]
  [HasEqualizers V]

@[reassoc (attr := simp)]
theorem diagram_whiskerLeft_π (F : D) {G H : D} (f : G ⟶ H) (x : C) :
    eHomWhiskerLeft V F f ≫ diagramEnrichedHomProjection F.toEnrichedFunctor H.toEnrichedFunctor x =
      diagramEnrichedHomProjection F.toEnrichedFunctor G.toEnrichedFunctor x ≫
        eHomWhiskerLeft V _ (component f x) := by
  rw [eHomWhiskerLeft, assoc, assoc, diagram_eComp_π, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, id_comp, diagram_eHomEquiv_π]
  change (ρ_ _).inv ≫ (diagramEnrichedHomProjection _ _ x ⋆ eHomEquiv V (component f x)) = _
  rw [compose_ordinary_right, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)]
theorem diagram_whiskerRight_π {F G : D} (f : F ⟶ G) (H : D) (x : C) :
    eHomWhiskerRight V f H ≫
        diagramEnrichedHomProjection F.toEnrichedFunctor H.toEnrichedFunctor x =
      diagramEnrichedHomProjection G.toEnrichedFunctor H.toEnrichedFunctor x ≫
        eHomWhiskerRight V (component f x) _ := by
  rw [eHomWhiskerRight, assoc, assoc, diagram_eComp_π, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, id_comp, diagram_eHomEquiv_π]
  change (λ_ _).inv ≫ (eHomEquiv V (component f x) ⋆ diagramEnrichedHomProjection _ _ x) = _
  rw [compose_ordinary_left, Iso.inv_hom_id_assoc]

@[simp]
theorem diagramTensors_obj (T : EnrichedTensors V A) (F : D) (K : V) (x : C) :
    ((diagramTensors T).tensor F K).toEnrichedFunctor.obj x = T.tensor (F.toEnrichedFunctor.obj x) K :=
  pointwiseTensor_obj T F K x

@[simp]
theorem diagramCotensors_obj (S : EnrichedCotensors V A) (G : D) (K : V) (x : C) :
    ((diagramCotensors S).cotensor G K).toEnrichedFunctor.obj x = S.cotensor (G.toEnrichedFunctor.obj x) K :=
  pointwiseCotensor_obj S G K x

@[reassoc (attr := simp)]
theorem diagramTensors_unit_π (T : EnrichedTensors V A) (F : D) (K : V) (x : C) :
    (diagramTensors T).unit F K ≫ diagramEnrichedHomProjection F.toEnrichedFunctor
        ((diagramTensors T).tensor F K).toEnrichedFunctor x =
      T.unit (F.toEnrichedFunctor.obj x) K :=
  diagramEnrichedHomEquiv_symm_projection (pointwiseTensorUnit T F K) x

@[reassoc (attr := simp)]
theorem diagramCotensors_counit_π (S : EnrichedCotensors V A) (G : D) (K : V) (x : C) :
    (diagramCotensors S).counit G K ≫
        diagramEnrichedHomProjection ((diagramCotensors S).cotensor G K).toEnrichedFunctor
          G.toEnrichedFunctor x =
      S.counit (G.toEnrichedFunctor.obj x) K :=
  diagramEnrichedHomEquiv_symm_projection (pointwiseCotensorCounit S G K) x

/-- The tensor map induced by a diagram map is the tensor of its components. -/
@[simp]
theorem diagramTensors_coefficientMap_component (T : EnrichedTensors V A) {F G : D}
    (f : F ⟶ G) (K : V) (x : C) :
    component ((diagramTensors T).coefficientMap f K) x = T.coefficientMap (component f x) K := by
  apply (T.homEquiv (F.toEnrichedFunctor.obj x) K _).injective
  simp only [EnrichedTensors.homEquiv_apply, EnrichedTensors.unit_coefficientMap]
  have eq := congrArg (fun t ↦ t ≫ diagramEnrichedHomProjection F.toEnrichedFunctor
    ((diagramTensors T).tensor G K).toEnrichedFunctor x)
    ((diagramTensors T).unit_coefficientMap f K)
  simp only [assoc] at eq
  erw [diagram_whiskerLeft_π, diagram_whiskerRight_π,
    diagramTensors_unit_π_assoc, diagramTensors_unit_π_assoc] at eq
  exact eq

/-- The tensor map induced by a parameter map is pointwise tensoring by that map. -/
@[simp]
theorem diagramTensors_parameterMap_component (T : EnrichedTensors V A) (F : D)
    {K L : V} (k : K ⟶ L) (x : C) :
    component (((diagramTensors T).tensorParameter F).map k) x =
      (T.tensorParameter (F.toEnrichedFunctor.obj x)).map k := by
  apply (T.homEquiv (F.toEnrichedFunctor.obj x) K _).injective
  simp only [EnrichedTensors.homEquiv_apply]
  rw [T.unit_tensorParameter_map]
  have eq := congrArg (fun t ↦ t ≫ diagramEnrichedHomProjection F.toEnrichedFunctor
    ((diagramTensors T).tensor F L).toEnrichedFunctor x)
    ((diagramTensors T).unit_tensorParameter_map F k)
  simp only [assoc] at eq
  erw [diagram_whiskerLeft_π, diagramTensors_unit_π_assoc, diagramTensors_unit_π] at eq
  exact eq

private theorem cotensorHomEquiv_component (S : EnrichedCotensors V A) (F G : D) (K : V)
    (f : F ⟶ (diagramCotensors S).cotensor G K) (x : C) :
    (diagramCotensors S).homEquiv G K (op F) f.op ≫
        diagramEnrichedHomProjection F.toEnrichedFunctor G.toEnrichedFunctor x =
      S.homEquiv (G.toEnrichedFunctor.obj x) K (op (F.toEnrichedFunctor.obj x)) (component f x).op := by
  simp only [EnrichedCotensors.homEquiv_apply, Quiver.Hom.unop_op, assoc, diagram_whiskerRight_π,
    diagramCotensors_counit_π_assoc]

private theorem tensorHomEquiv_component (T : EnrichedTensors V A) (F G : D) (K : V)
    (f : (diagramTensors T).tensor F K ⟶ G) (x : C) :
    (diagramTensors T).homEquiv F K G f ≫
        diagramEnrichedHomProjection F.toEnrichedFunctor G.toEnrichedFunctor x =
      T.homEquiv (F.toEnrichedFunctor.obj x) K (G.toEnrichedFunctor.obj x) (component f x) := by
  simp only [EnrichedTensors.homEquiv_apply, assoc, diagram_whiskerLeft_π,
    diagramTensors_unit_π_assoc]

/-- Evaluation commutes with transposition under the tensor–cotensor adjunction. -/
@[simp]
theorem diagramTensorCotensorHomEquiv_component (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    (F G : D) (K : V) (f : (diagramTensors T).tensor F K ⟶ G) (x : C) :
    component ((diagramCotensors S).tensorCotensorHomEquiv (diagramTensors T) K F G f) x =
      S.tensorCotensorHomEquiv T K (F.toEnrichedFunctor.obj x) (G.toEnrichedFunctor.obj x)
        (component f x) := by
  apply Quiver.Hom.opEquiv.injective
  apply (S.homEquiv (G.toEnrichedFunctor.obj x) K (op (F.toEnrichedFunctor.obj x))).injective
  erw [← cotensorHomEquiv_component S F G K _ x]
  change (diagramCotensors S).homEquiv G K (op F)
      (((diagramCotensors S).homEquiv G K (op F)).symm
        ((diagramTensors T).homEquiv F K G f)) ≫
          diagramEnrichedHomProjection F.toEnrichedFunctor G.toEnrichedFunctor x =
    (S.homEquiv _ K _) ((S.homEquiv _ K _).symm (T.homEquiv _ K _ (component f x)))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, tensorHomEquiv_component]

@[simp]
theorem diagramCotensors_coefficientMap_component (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    {F G : D} (f : F ⟶ G) (K : V) (x : C) :
    component (((diagramCotensors S).cotensorCoefficient (diagramTensors T) K).map f) x =
      (S.cotensorCoefficient T K).map (component f x) := by
  let e (X Y : D) := (diagramCotensors S).tensorCotensorHomEquiv (diagramTensors T) K X Y
  let e' := S.tensorCotensorHomEquiv T K
  change component (e _ _ ((e _ _).symm (𝟙 _) ≫ f)) x =
    e' _ _ ((e' _ _).symm (𝟙 _) ≫ component f x)
  rw [diagramTensorCotensorHomEquiv_component, component_comp]
  congr 2
  apply (e' _ _).injective
  let X : D := (diagramCotensors S).cotensor F K
  let g := (e X F).symm (𝟙 X)
  change e' _ _ (component g x) = e' _ _ ((e' _ _).symm (𝟙 _))
  rw [Equiv.apply_symm_apply]
  have hx := (diagramTensorCotensorHomEquiv_component T S X F K g x).symm
  change e' _ _ (component g x) = component (e X F ((e X F).symm (𝟙 X))) x at hx
  rw [Equiv.apply_symm_apply, component_id] at hx
  exact hx

end Evaluation

end HigherToposTheory.EnrichedFunctorCategory
