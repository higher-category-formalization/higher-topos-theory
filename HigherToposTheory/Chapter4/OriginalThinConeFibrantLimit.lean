module

public import HigherToposTheory.Chapter1.EnrichedDiagramHomGraded
public import HigherToposTheory.Chapter4.OriginalThinConeHomReplacement
import all HigherToposTheory.Chapter4.OriginalThinConeHomReplacement
import all HigherToposTheory.Chapter4.NativeInjectiveLimit
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalDiagramModels
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalReplacementSupport
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeModelHom
import all HigherToposTheory.Chapter1.DiagramModelPostcomposition

/-!
# The strict limit in the original Hom test

The native Hom out of the fixed diagonal representable is the strict limit
of the supplied replacement evaluated at the test object. Evaluation is
right Quillen for the native injective models by its pointwise adjunction
with copower by the representable.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra
  Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.StrictSimplicialDiagrams
open MorphismProperty
open LeanFormalizations.Quasicategories.EnrichedOver (constant)
open scoped Simplicial

namespace HigherToposTheory.StrictEnrichedCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000

universe u

local instance (priority := 2000) :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (priority := 2000) :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

open SimplicialPresheaf

private theorem yoneda_comp_eval {B : SmallSimplicialCategory.{u}} (a : B)
    (P Q : Presheaves B) :
    eComp SSet.{u} (rep a) P Q ≫ nativeYonedaEval a Q =
      (nativeYonedaEval a P ⊗ₘ diagramEnrichedHomProjection P.toEnrichedFunctor Q.toEnrichedFunctor
          (op a)) ≫
        (ihom.ev (P.toEnrichedFunctor.obj (op a))).app (Q.toEnrichedFunctor.obj (op a)) := by
  unfold nativeYonedaEval
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨p, q⟩
  change (uncurry (diagramEnrichedHomProjection (rep a).toEnrichedFunctor Q.toEnrichedFunctor (op
      a))).app d
    ((eId SSet.{u} a).app d PUnit.unit, (eComp SSet.{u} (rep a) P Q).app d (p, q)) = _
  have h := congrArg (fun f ↦ uncurry f) (diagram_eComp_π (rep a) P Q (op a))
  simp only [uncurry_natural_left, enrichedCategorySelf_comp, MonoidalClosed.comp_eq,
    uncurry_curry] at h
  let t : ((rep a).toEnrichedFunctor.obj (op a) ⊗
      (diagramEnrichedHom (rep a).toEnrichedFunctor P.toEnrichedFunctor ⊗ diagramEnrichedHom
          P.toEnrichedFunctor Q.toEnrichedFunctor)).obj d :=
    ((eId SSet.{u} a).app d PUnit.unit, p, q)
  exact ConcreteCategory.congr_hom (congr_app h d) t

private theorem diagonal_naturality_iff {B : SmallSimplicialCategory.{u}} (a : B)
    {J : Type u} [EnrichedCategory SSet.{u} J]
    (R : EnrichedFunctorCategory SSet.{u} J (Presheaves B))
    {K : SSet.{u}} (p : ∀ i, K ⟶ diagramEnrichedHom (rep a).toEnrichedFunctor
        (R.toEnrichedFunctor.obj i).toEnrichedFunctor)
    (i j : J)
    (g : (i ⟶[SSet.{u}] j) ⊗ (R.toEnrichedFunctor.obj i).toEnrichedFunctor.obj (op a) ⟶
      (R.toEnrichedFunctor.obj j).toEnrichedFunctor.obj (op a))
    (hg : g = (β_ _ _).hom ≫
      uncurry (R.toEnrichedFunctor.map i j ≫ diagramEnrichedHomProjection _ _ (op a))) :
    Commutes ((constant SSet.{u} J (rep a)).map i j) (R.toEnrichedFunctor.map i j) (p i) (p j) ↔
      (i ⟶[SSet.{u}] j) ◁ (p i ≫ nativeYonedaEval a (R.toEnrichedFunctor.obj i)) ≫ g =
        CartesianMonoidalCategory.snd _ _ ≫ p j ≫ nativeYonedaEval a (R.toEnrichedFunctor.obj j) := by
  let H := i ⟶[SSet.{u}] j
  let U := R.toEnrichedFunctor.obj i
  let V := R.toEnrichedFunctor.obj j
  let e := nativeYonedaIso a V
  let p' := p i ≫ nativeYonedaEval a U
  let q := R.toEnrichedFunctor.map i j ≫ diagramEnrichedHomProjection U.toEnrichedFunctor
      V.toEnrichedFunctor (op a)
  have hl : H ◁ p' ≫ g = (β_ H K).hom ≫ (p' ⊗ₘ q) ≫
      (ihom.ev (U.toEnrichedFunctor.obj (op a))).app (V.toEnrichedFunctor.obj (op a)) := by
    rw [hg]
    change H ◁ p' ≫ (β_ H (U.toEnrichedFunctor.obj (op a))).hom ≫ uncurry q = _
    rw [BraidedCategory.braiding_naturality_right_assoc, uncurry_eq, tensorHom_def_assoc]
  unfold Commutes
  change (β_ K H).hom ≫ compose (CartesianMonoidalCategory.toUnit H ≫
      eHomEquiv SSet.{u} (𝟙 (rep a))) (p j) =
      compose (p i) (R.toEnrichedFunctor.map i j) ↔ _
  rw [eHomEquiv_id, ← compose_pre_left, compose_id_left, ← cancel_mono e.hom]
  rw [← cancel_epi (β_ H K).hom]
  simp only [Category.assoc, SymmetricCategory.symmetry_assoc,
    CartesianMonoidalCategory.whiskerRight_toUnit_comp_leftUnitor_hom_assoc]
  unfold compose
  change _ = (β_ H K).hom ≫ ((p i ⊗ₘ R.toEnrichedFunctor.map i j) ≫
    eComp SSet.{u} (rep a) U V) ≫ nativeYonedaEval a V ↔ _
  rw [Category.assoc (p i ⊗ₘ R.toEnrichedFunctor.map i j), yoneda_comp_eval,
    tensorHom_comp_tensorHom_assoc, ← hl]
  exact eq_comm

section EvaluationModel

-- Transpose the action of a simplicial map along the tensor unit. This
-- gives the enriched copower functor used on each index of the diagram.
variable {B : SmallSimplicialCategory.{u}} (a : B)

private abbrev tensorRep (K : SSet.{u}) := (nativePresheafTensors B).tensor (rep a) K
private abbrev tensorRepUnit (K : SSet.{u}) := (nativePresheafTensors B).unit (rep a) K

private def copowerMap {H X Y : SSet.{u}} (f : H ⟶ (ihom X).obj Y) :
    H ⟶ diagramEnrichedHom (tensorRep a X).toEnrichedFunctor (tensorRep a Y).toEnrichedFunctor :=
  ((nativePresheafTensors B).equiv (rep a)).symm (uncurry f ≫ tensorRepUnit a Y)

private theorem copowerMap_transpose {H X Y : SSet.{u}} (f : H ⟶ (ihom X).obj Y) :
    (nativePresheafTensors B).equiv (rep a) (copowerMap a f) =
      uncurry f ≫ tensorRepUnit a Y :=
  Equiv.apply_symm_apply _ _

private def copower : EnrichedFunctor SSet.{u} SSet.{u} (Presheaves B) where
  obj := tensorRep a
  map X Y := copowerMap a (𝟙 ((ihom X).obj Y))
  map_id X := by
    apply ((nativePresheafTensors B).equiv (rep a)).injective
    rw [EnrichedTensors.equiv_natural_parameter, copowerMap_transpose, EnrichedTensors.equiv_apply]
    change (X ◁ eId SSet.{u} X) ≫ (uncurry (𝟙 ((ihom X).obj X)) ≫ tensorRepUnit a X) =
      compose (tensorRepUnit a X) (eId SSet.{u} (tensorRep a X))
    rw [compose_id_right, ← Category.assoc, ← uncurry_natural_left]
    change uncurry (eId SSet.{u} X ≫ 𝟙 _) ≫ tensorRepUnit a X = _
    rw [Category.comp_id, enrichedCategorySelf_id, MonoidalClosed.id_eq, uncurry_curry]
  map_comp X Y Z := by
    apply ((nativePresheafTensors B).equiv (rep a)).injective
    rw [EnrichedTensors.equiv_natural_parameter, copowerMap_transpose, EnrichedTensors.equiv_comp,
      copowerMap_transpose]
    have h := copowerMap_transpose a (𝟙 ((ihom Y).obj Z))
    rw [EnrichedTensors.equiv_apply] at h
    change _ = (α_ _ _ _).inv ≫ compose (uncurry (𝟙 ((ihom X).obj Y)) ≫ tensorRepUnit a Y)
      (copowerMap a (𝟙 ((ihom Y).obj Z)))
    rw [← compose_pre_left, ← Category.assoc, show compose (tensorRepUnit a Y)
      (copowerMap a (𝟙 ((ihom Y).obj Z))) = _ from h]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨v, f, g⟩
    rfl

private theorem copower_action_transpose {H X Y : SSet.{u}} (f : H ⟶ (ihom X).obj Y) :
    (nativePresheafTensors B).equiv (rep a) (f ≫ (copower a).map X Y) =
      uncurry f ≫ tensorRepUnit a Y := by
  rw [EnrichedTensors.equiv_natural_parameter]
  change _ ≫ (nativePresheafTensors B).equiv (rep a) (copowerMap a (𝟙 ((ihom X).obj Y))) = _
  rw [copowerMap_transpose, ← Category.assoc, ← uncurry_natural_left, Category.comp_id]

variable {J : Type u} [EnrichedCategory SSet.{u} J]

private abbrev Sets (J : Type u) [EnrichedCategory SSet.{u} J] :=
  EnrichedFunctorCategory SSet.{u} J SSet.{u}

private abbrev Diagrams (B : SmallSimplicialCategory.{u}) (J : Type u)
    [EnrichedCategory SSet.{u} J] :=
  EnrichedFunctorCategory SSet.{u} J (Presheaves B)

private def evalCoeff : EnrichedFunctor SSet.{u} (Presheaves B) SSet.{u} where
  obj P := P.toEnrichedFunctor.obj (op a)
  map P Q := diagramEnrichedHomProjection P.toEnrichedFunctor Q.toEnrichedFunctor (op a)
  map_id P := diagram_eId_π P (op a)
  map_comp P Q R := diagram_eComp_π P Q R (op a)

private def evalObj (R : Diagrams B J) : Sets J :=
  of (R.toEnrichedFunctor.comp SSet.{u} (evalCoeff a))

private def evalGrade {R S : Diagrams B J} {K : Center SSet.{u}}
    (p : GradedNatTrans K R.toEnrichedFunctor S.toEnrichedFunctor) :
    GradedNatTrans K (evalObj a R).toEnrichedFunctor (evalObj a S).toEnrichedFunctor where
  app i := p.app i ≫ diagramEnrichedHomProjection (R.toEnrichedFunctor.obj i).toEnrichedFunctor
      (S.toEnrichedFunctor.obj i).toEnrichedFunctor (op a)
  naturality i j := by
    change _ ≫
      ((R.toEnrichedFunctor.map i j ≫ diagramEnrichedHomProjection _ _ (op a)) ⊗ₘ
        (p.app j ≫ diagramEnrichedHomProjection _ _ (op a))) ≫ eComp SSet.{u} _ _ _ =
      ((p.app i ≫ diagramEnrichedHomProjection _ _ (op a)) ⊗ₘ
        (S.toEnrichedFunctor.map i j ≫ diagramEnrichedHomProjection _ _ (op a))) ≫ eComp SSet.{u} _
            _ _
    simp only [← tensorHom_comp_tensorHom_assoc, ← diagram_eComp_π, ← Category.assoc]
    have hp := p.naturality i j
    simp only [← Category.assoc] at hp
    exact congrArg (fun f ↦ f ≫ diagramEnrichedHomProjection _ _ (op a)) hp

private def evalMap {R S : Diagrams B J} (f : R ⟶ S) : evalObj a R ⟶ evalObj a S :=
  (homEquivBraidedUnit (evalObj a R) (evalObj a S)).symm
    (evalGrade a (homEquivBraidedUnit R S f))

private theorem evalMap_component {R S : Diagrams B J} (f : R ⟶ S) (i : J) :
    component (V := SSet.{u}) (A := SSet.{u}) (evalMap a f) i =
      component (V := SSet.{u}) (A := SSet.{u})
        (component (V := SSet.{u}) (A := Presheaves B) f i) (op a) := by
  let m := component (V := SSet.{u}) (C := J) (A := Presheaves B) (F := R) (G := S) f i
  have hm : (homEquivBraidedUnit R S f).app i = eHomEquiv SSet.{u} m := by
    rw [homEquivBraidedUnit_app]
    exact (Equiv.apply_symm_apply _ _).symm
  apply (eHomEquiv SSet.{u}).injective
  change eHomEquiv SSet.{u} (component (V := SSet.{u}) (A := SSet.{u}) (evalMap a f) i) =
    eHomEquiv SSet.{u} (component (V := SSet.{u}) (A := SSet.{u}) m (op a))
  have h : (homEquivBraidedUnit (evalObj a R) (evalObj a S) (evalMap a f)).app i =
      eHomEquiv SSet.{u} (component (V := SSet.{u}) (A := SSet.{u}) (evalMap a f) i) := by
    rw [homEquivBraidedUnit_app]
    exact (Equiv.apply_symm_apply _ _).symm
  have he : (homEquivBraidedUnit (evalObj a R) (evalObj a S) (evalMap a f)).app i =
      (homEquivBraidedUnit R S f).app i ≫ diagramEnrichedHomProjection _ _ (op a) := by
    unfold evalMap
    rw [Equiv.apply_symm_apply]
    rfl
  exact h.symm.trans
    (he.trans ((congrArg (fun k ↦ k ≫ diagramEnrichedHomProjection _ _ (op a)) hm).trans
        (diagram_eHomEquiv_π m _)))

private def evalDiagrams : Diagrams B J ⥤ Sets J where
  obj := evalObj a
  map := evalMap a
  map_id R := ordinaryComponent_ext fun i ↦ by
    simp only [evalMap_component, component_id]
    rfl
  map_comp f g := ordinaryComponent_ext fun i ↦ by
    simp only [evalMap_component, component_comp]

private def copowerObj (P : Sets J) : Diagrams B J :=
  of (P.toEnrichedFunctor.comp SSet.{u} (copower a))

private def adjunctComponent (X : SSet.{u}) (R : Presheaves B) :
    (tensorRep a X ⟶ R) ≃ (X ⟶ R.toEnrichedFunctor.obj (op a)) :=
  ((nativePresheafTensors B).homEquiv (rep a) X R).trans
    ((Iso.refl X).homCongr (nativeYonedaIso a R))

private theorem adjunctComponent_apply {X : SSet.{u}} {R : Presheaves B} (f : tensorRep a X ⟶ R) :
    adjunctComponent a X R f =
      (nativePresheafTensors B).homEquiv (rep a) X R f ≫ nativeYonedaEval a R := by
  simp only [adjunctComponent, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
  rfl

private theorem adjunctComponent_comp {X : SSet.{u}} {R S : Presheaves B}
    (f : tensorRep a X ⟶ R) (g : R ⟶ S) :
    adjunctComponent a X S (f ≫ g) =
      adjunctComponent a X R f ≫ component (V := SSet.{u}) (A := SSet.{u}) g (op a) := by
  simp only [adjunctComponent_apply, EnrichedTensors.homEquiv_naturality, Category.assoc]
  change _ ≫ (eHomWhiskerLeft SSet.{u} (rep a) g ≫ nativeYonedaEval a S) = _
  rw [nativeYonedaEval_postcompose]

private theorem adjunctComponent_parameterMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    adjunctComponent a X (tensorRep a Y) ((nativePresheafTensors B).tensorParameter (rep a) |>.map f) =
      f ≫ adjunctComponent a Y (tensorRep a Y) (𝟙 (tensorRep a Y)) := by
  rw [adjunctComponent_apply, adjunctComponent_apply, EnrichedTensors.homEquiv_apply,
    EnrichedTensors.homEquiv_apply, EnrichedTensors.unit_tensorParameter_map, eHomWhiskerLeft_id,
    Category.comp_id, Category.assoc]

private theorem adjunct_naturality_iff {H X Y : SSet.{u}} {U V : Presheaves B}
    (p : H ⟶ (ihom X).obj Y) (q : H ⟶ diagramEnrichedHom U.toEnrichedFunctor V.toEnrichedFunctor)
    (f : tensorRep a X ⟶ U) (g : tensorRep a Y ⟶ V) :
    (p ≫ (copower a).map X Y) ≫ eHomWhiskerLeft SSet.{u} (tensorRep a X) g =
      q ≫ eHomWhiskerRight SSet.{u} f V ↔
    p ≫ eHomWhiskerLeft SSet.{u} X (adjunctComponent a Y V g) =
      (q ≫ diagramEnrichedHomProjection U.toEnrichedFunctor V.toEnrichedFunctor (op a)) ≫
        eHomWhiskerRight SSet.{u} (adjunctComponent a X U f) (V.toEnrichedFunctor.obj (op a)) := by
  let T := nativePresheafTensors B
  let e := nativeYonedaIso a V
  let f' := T.homEquiv (rep a) X U f
  let g' := T.homEquiv (rep a) Y V g
  rw [← (T.equiv (rep a)).injective.eq_iff, EnrichedTensors.equiv_postcomp,
    copower_action_transpose, EnrichedTensors.equiv_precomp]
  change (uncurry p ≫ T.unit (rep a) Y) ≫ eHomWhiskerLeft SSet.{u} _ g =
      (f' ⊗ₘ q) ≫ eComp SSet.{u} (rep a) U V ↔ _
  rw [Category.assoc, ← EnrichedTensors.homEquiv_apply, ← cancel_mono e.hom]
  change (uncurry p ≫ g') ≫ nativeYonedaEval a V =
      ((f' ⊗ₘ q) ≫ eComp SSet.{u} (rep a) U V) ≫ nativeYonedaEval a V ↔ _
  simp only [Category.assoc, yoneda_comp_eval, tensorHom_comp_tensorHom_assoc, adjunctComponent_apply]
  rw [← uncurry_injective.eq_iff, enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    enrichedOrdinaryCategorySelf_eHomWhiskerRight, uncurry_natural_right,
    ← Category.assoc q, uncurry_pre_app, uncurry_eq, tensorHom_def_assoc]
  rfl

private abbrev setsComponent {P Q : Sets J} (f : P ⟶ Q) (i : J) :=
  component (V := SSet.{u}) (C := J) (A := SSet.{u}) (F := P) (G := Q) f i

private abbrev presheafComponent {R S : Diagrams B J} (f : R ⟶ S) (i : J) :=
  component (V := SSet.{u}) (C := J) (A := Presheaves B) (F := R) (G := S) f i

private def indexedAdjunct (P : Sets J) (R : Diagrams B J) (i : J) :
    ((copowerObj a P).toEnrichedFunctor.obj i ⟶ R.toEnrichedFunctor.obj i) ≃
      (P.toEnrichedFunctor.obj i ⟶ (evalObj a R).toEnrichedFunctor.obj i) :=
  adjunctComponent a (P.toEnrichedFunctor.obj i) (R.toEnrichedFunctor.obj i)

private theorem indexedAdjunct_naturality (P : Sets J) (R : Diagrams B J) (i j : J)
    (f : (copowerObj a P).toEnrichedFunctor.obj i ⟶ R.toEnrichedFunctor.obj i)
    (g : (copowerObj a P).toEnrichedFunctor.obj j ⟶ R.toEnrichedFunctor.obj j) :
    (copowerObj a P).toEnrichedFunctor.map i j ≫ eHomWhiskerLeft SSet.{u} _ g =
      R.toEnrichedFunctor.map i j ≫ eHomWhiskerRight SSet.{u} f _
    ↔ P.toEnrichedFunctor.map i j ≫ eHomWhiskerLeft SSet.{u} _ (indexedAdjunct a P R j g) =
      (evalObj a R).toEnrichedFunctor.map i j ≫ eHomWhiskerRight SSet.{u} (indexedAdjunct a P R i f) _ :=
  adjunct_naturality_iff a (P.toEnrichedFunctor.map i j) (R.toEnrichedFunctor.map i j) f g

private def toEvaluated {P : Sets J} {R : Diagrams B J} (f : copowerObj a P ⟶ R) :
    P ⟶ evalObj a R :=
  homOfOrdinaryComponents (V := SSet.{u}) (C := J) (A := SSet.{u})
    (F := P) (G := evalObj a R)
    (fun i ↦ indexedAdjunct a P R i (presheafComponent (R := copowerObj a P) (S := R) f i))
    (fun i j ↦ by
      let k (i : J) : (copowerObj a P).toEnrichedFunctor.obj i ⟶ R.toEnrichedFunctor.obj i :=
        presheafComponent (R := copowerObj a P) (S := R) f i
      have h := component_naturality (V := SSet.{u}) (C := J) (A := Presheaves B)
        (F := copowerObj a P) (G := R) f i j
      exact (indexedAdjunct_naturality a P R i j (k i) (k j)).mp h)

private def fromEvaluated {P : Sets J} {R : Diagrams B J} (f : P ⟶ evalObj a R) :
    copowerObj a P ⟶ R :=
  homOfOrdinaryComponents (V := SSet.{u}) (C := J) (A := Presheaves B)
    (F := copowerObj a P) (G := R)
    (fun i ↦ (indexedAdjunct a P R i).symm (setsComponent (P := P) (Q := evalObj a R) f i))
    (fun i j ↦ by
      let k (i : J) := (indexedAdjunct a P R i).symm (setsComponent (P := P) (Q := evalObj a R) f i)
      apply (indexedAdjunct_naturality a P R i j (k i) (k j)).mpr
      simpa only [k, Equiv.apply_symm_apply] using component_naturality
        (V := SSet.{u}) (C := J) (A := SSet.{u}) (F := P) (G := evalObj a R) f i j)

private def evaluatedHomEquiv (P : Sets J) (R : Diagrams B J) :
    (copowerObj a P ⟶ R) ≃ (P ⟶ (evalDiagrams a).obj R) where
  toFun := toEvaluated a (P := P) (R := R)
  invFun := fromEvaluated a (P := P) (R := R)
  left_inv f := ordinaryComponent_ext (V := SSet.{u}) (C := J) (A := Presheaves B)
    (F := copowerObj a P) (G := R) fun i ↦ by
      simp only [fromEvaluated, toEvaluated, component_homOfOrdinaryComponents,
        Equiv.symm_apply_apply]
  right_inv f := ordinaryComponent_ext (V := SSet.{u}) (C := J) (A := SSet.{u})
    (F := P) (G := evalObj a R) fun i ↦ by
      simp only [fromEvaluated, toEvaluated, component_homOfOrdinaryComponents,
        Equiv.apply_symm_apply]

private theorem evaluatedHomEquiv_natural (P : Sets J) (R S : Diagrams B J)
    (g : R ⟶ S) (f : copowerObj a P ⟶ R) :
    evaluatedHomEquiv a P S (f ≫ g) = evaluatedHomEquiv a P R f ≫ (evalDiagrams a).map g := by
  apply ordinaryComponent_ext (V := SSet.{u}) (C := J) (A := SSet.{u}) (F := P) (G := evalObj a S)
  intro i
  change setsComponent (P := P) (Q := evalObj a S) (toEvaluated a (f ≫ g)) i =
    setsComponent (P := P) (Q := evalObj a S) (toEvaluated a f ≫ evalMap a g) i
  simp only [toEvaluated, evalMap_component, component_homOfOrdinaryComponents, component_comp]
  exact adjunctComponent_comp a (presheafComponent (R := copowerObj a P) (S := R) f i)
    (presheafComponent (R := R) (S := S) g i)

private abbrev copowerDiagrams : Sets J ⥤ Diagrams B J :=
  Adjunction.leftAdjointOfEquiv (evaluatedHomEquiv a) (evaluatedHomEquiv_natural a)

private def evalAdjunction : copowerDiagrams (J := J) a ⊣ evalDiagrams a :=
  Adjunction.adjunctionOfEquivLeft (evaluatedHomEquiv a) (evaluatedHomEquiv_natural a)

private theorem copowerDiagrams_component {P Q : Sets J} (f : P ⟶ Q) (i : J) :
    presheafComponent (R := copowerObj a P) (S := copowerObj a Q) ((copowerDiagrams a).map f) i =
      ((nativePresheafTensors B).tensorParameter (rep a)).map (component (V := SSet.{u}) (A := SSet.{u}) f i) := by
  change presheafComponent (R := copowerObj a P) (S := copowerObj a Q)
    (fromEvaluated a (P := P) (R := copowerObj a Q)
      (f ≫ toEvaluated a (P := Q) (R := copowerObj a Q) (𝟙 (copowerObj a Q)))) i = _
  simp only [fromEvaluated, toEvaluated, component_homOfOrdinaryComponents, component_comp, component_id]
  apply (indexedAdjunct a P (copowerObj a Q) i).injective
  rw [Equiv.apply_symm_apply]
  exact (adjunctComponent_parameterMap a (setsComponent (P := P) (Q := Q) f i)).symm

open HigherToposTheory.EnrichedTensors

local instance : ModelCategory (Presheaves B) := (coefficientProjectiveModel B).model

private theorem repCofibrant : IsCofibrant (rep a) := by
  apply nativeYoneda_projectiveCofibrant _ a
  rw [← trivialFibrations_llp]
  have hf := (coefficientProjectiveModel B).fibrations_eq
  have hw := (coefficientProjectiveModel B).weakEquivalences_eq
  exact congrArg (fun p : MorphismProperty (Presheaves B) ↦ p.llp)
    (congrArg₂ (· ⊓ ·) hf hw)

set_option maxHeartbeats 1800000 in
private theorem evalAdjunction_isQuillen
    [ModelCategory (Sets J)] [ModelCategory (Diagrams B J)]
    (hC : cofibrations (Sets J) =
      EnrichedFunctorCategory.injectiveCofibrations (V := SSet.{u}) (C := J) (A := SSet.{u}))
    (hW : weakEquivalences (Sets J) =
      EnrichedFunctorCategory.diagramWeakEquivalences (V := SSet.{u}) (C := J) (A := SSet.{u}))
    (hC' : cofibrations (Diagrams B J) =
      EnrichedFunctorCategory.injectiveCofibrations (V := SSet.{u}) (C := J) (A := Presheaves B))
    (hW' : weakEquivalences (Diagrams B J) =
      EnrichedFunctorCategory.diagramWeakEquivalences (V := SSet.{u}) (C := J) (A := Presheaves B)) :
    IsQuillenAdjunction (evalAdjunction (J := J) a) := by
  let : IsCofibrant (rep a) := repCofibrant a
  have hQ := fixedSourceHomQuillen (nativePresheafTensors B) (nativePresheafCotensors B)
    (coefficientProjectiveModel B).compatible (rep a)
  constructor
  · intro P Q f hf
    rw [hC] at hf
    rw [hC']
    intro i
    change cofibrations (Presheaves B)
      (presheafComponent (R := copowerObj a P) (S := copowerObj a Q) ((copowerDiagrams a).map f) i)
    rw [copowerDiagrams_component a f i]
    exact hQ.map_cofibration _ (hf i)
  · intro P Q f hf
    have hc := hC ▸ hf.1
    have hw := hW ▸ hf.2
    have h (i : J) : trivialCofibrations (Presheaves B)
        (presheafComponent (R := copowerObj a P) (S := copowerObj a Q) ((copowerDiagrams a).map f) i) := by
      rw [copowerDiagrams_component a f i]
      exact hQ.map_trivialCofibration _ ⟨hc i, hw i⟩
    change cofibrations (Diagrams B J) _ ∧ weakEquivalences (Diagrams B J) _
    rw [hC', hW']
    exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩

private theorem evalObj_fibrant
    [ModelCategory (Sets J)] [ModelCategory (Diagrams B J)]
    (hC : cofibrations (Sets J) =
      EnrichedFunctorCategory.injectiveCofibrations (V := SSet.{u}) (C := J) (A := SSet.{u}))
    (hW : weakEquivalences (Sets J) =
      EnrichedFunctorCategory.diagramWeakEquivalences (V := SSet.{u}) (C := J) (A := SSet.{u}))
    (hC' : cofibrations (Diagrams B J) =
      EnrichedFunctorCategory.injectiveCofibrations (V := SSet.{u}) (C := J) (A := Presheaves B))
    (hW' : weakEquivalences (Diagrams B J) =
      EnrichedFunctorCategory.diagramWeakEquivalences (V := SSet.{u}) (C := J) (A := Presheaves B))
    (R : Diagrams B J) [IsFibrant R] : IsFibrant (evalObj a R) := by
  let E : Diagrams B J ⥤ Sets J := evalDiagrams a
  let : E.IsRightAdjoint := (evalAdjunction a).isRightAdjoint
  have hTerminal := IsTerminal.isTerminalObj E _ terminalIsTerminal
  apply (isFibrant_iff_of_isTerminal (E.map (terminal.from R)) hTerminal).2
  apply (fibration_iff _).2
  exact (evalAdjunction_isQuillen a hC hW hC' hW').map_fibration_right _
    (mem_fibrations (terminal.from R))

end EvaluationModel

variable {I C : Type u} [SmallCategory I] [SimplicialCategory I]
  [SmallCategory C] [SimplicialCategory C]

local notation "Idx" => EnrichedCat.of SSet I
local notation "Opp" => NativeCoherentOpposite.O (EnrichedCat.of SSet C)

private abbrev testDiagonal (W : C) : OppositePresheafDiagrams I C :=
  of (V := SSet.{u}) (C := Iᵒᵖ) (D := Presheaves Opp)
    (constant SSet.{u} Iᵒᵖ (rep (B := Opp) (op W)))

private abbrev testHom (R : OppositePresheafDiagrams I C) (W : C) :=
  diagramEnrichedHom (V := SSet.{u}) (C := Iᵒᵖ) (A := Presheaves Opp) (testDiagonal
      W).toEnrichedFunctor R.toEnrichedFunctor

private abbrev testValueHom (R : OppositePresheafDiagrams I C) (W : C) (i : Iᵒᵖ) : SSet.{u} :=
  diagramEnrichedHom (rep (B := Opp) (op W)).toEnrichedFunctor (R.toEnrichedFunctor.obj
      i).toEnrichedFunctor

private abbrev testYoneda (R : OppositePresheafDiagrams I C) (W : C) (i : Iᵒᵖ) :
    testValueHom R W i ≅ (evaluatedReplacementDiagram R W).value i.unop :=
  nativeYonedaIso (B := Opp) (op W) (R.toEnrichedFunctor.obj i)

private abbrev testProjection (R : OppositePresheafDiagrams I C) (W : C) (i : I) :
    testHom R W ⟶ testValueHom R W (op i) :=
  by
    let A : OppositePresheafDiagrams I C := testDiagonal W
    let k := diagramEnrichedHomProjection (V := SSet.{u}) (C := Iᵒᵖ) (A := Presheaves Opp)
        A.toEnrichedFunctor R.toEnrichedFunctor (op i)
    exact k

private abbrev testLimitProjection (R : OppositePresheafDiagrams I C) (W : C) (i : I) :
    strictLimit (evaluatedReplacementDiagram R W) ⟶ (evaluatedReplacementDiagram R W).value i :=
  strictLimitProjection (P := evaluatedReplacementDiagram R W) i

private theorem testDiagonal_naturality (R : OppositePresheafDiagrams I C) (W : C)
    {K : SSet.{u}}
    (p : ∀ i : Iᵒᵖ, K ⟶ testValueHom R W i)
    (i j : I) :
    Commutes (V := SSet.{u}) (A := Presheaves Opp)
        ((testDiagonal (I := I) W).toEnrichedFunctor.map (op j) (op i))
        (R.toEnrichedFunctor.map (op j) (op i)) (p (op j)) (p (op i)) ↔
      (i ⟶[SSet.{u}] j) ◁ (p (op j) ≫ (testYoneda R W (op j)).hom) ≫
          (evaluatedReplacementDiagram R W).action i j =
        CartesianMonoidalCategory.snd _ _ ≫ p (op i) ≫ (testYoneda R W (op i)).hom :=
  diagonal_naturality_iff (B := Opp) (op W) (J := Iᵒᵖ) R p (op j) (op i)
    ((evaluatedReplacementDiagram R W).action i j) rfl

private def evaluatedHomCone (R : OppositePresheafDiagrams I C) (W : C) :
    StrictCone (evaluatedReplacementDiagram R W) (testHom R W) where
  leg i := testProjection R W i ≫ (testYoneda R W (op i)).hom
  compatibility i j := by
    let p := diagramHomGraded (V := SSet.{u}) (C := Iᵒᵖ) (A := Presheaves Opp) (testDiagonal
        W).toEnrichedFunctor R.toEnrichedFunctor
    exact (testDiagonal_naturality R W p.app i j).mp (p.naturality (op j) (op i))

private abbrev evaluatedHomGradeApp (R : OppositePresheafDiagrams I C) (W : C) (i : Iᵒᵖ) :=
  testLimitProjection R W i.unop ≫ (testYoneda R W i).inv

private theorem evaluatedHomGradeApp_eval (R : OppositePresheafDiagrams I C) (W : C) (i : Iᵒᵖ) :
    evaluatedHomGradeApp R W i ≫ (testYoneda R W i).hom =
      testLimitProjection R W i.unop := by
  unfold evaluatedHomGradeApp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def evaluatedHomGrade (R : OppositePresheafDiagrams I C) (W : C) :
    GradedNatTrans ((Center.ofBraided SSet.{u}).obj (strictLimit (evaluatedReplacementDiagram R
        W))) (testDiagonal W).toEnrichedFunctor R.toEnrichedFunctor where
  app := evaluatedHomGradeApp R W
  naturality i j := by
    apply (testDiagonal_naturality R W (evaluatedHomGradeApp R W) j.unop i.unop).mpr
    simp only [evaluatedHomGradeApp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (strictLimitCone (evaluatedReplacementDiagram R W)).compatibility j.unop i.unop

/-- Yoneda evaluation of the native Hom from the diagonal representable identifies
it with the strict limit of the same diagram evaluated at the test object. -/
def evaluatedReplacementHomLimitIso (R : OppositePresheafDiagrams I C) (W : C) :
    testHom R W ≅ strictLimit (evaluatedReplacementDiagram R W) where
  hom := (evaluatedHomCone R W).lift
  inv := (diagramEnrichedHomEquiv _ _ _).symm (evaluatedHomGrade R W)
  hom_inv_id := by
    apply diagramEnrichedHom_ext
    intro i
    rw [Category.assoc]
    erw [diagramEnrichedHomEquiv_symm_projection]
    rw [Category.id_comp]
    change (evaluatedHomCone R W).lift ≫ testLimitProjection R W i.unop ≫ (testYoneda R W i).inv = _
    rw [← Category.assoc, StrictCone.lift_projection]
    change (_ ≫ (testYoneda R W i).hom) ≫ (testYoneda R W i).inv = _
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  inv_hom_id := by
    apply strictLimit_hom_ext
    intro i
    rw [Category.assoc, StrictCone.lift_projection, Category.id_comp]
    change (diagramEnrichedHomEquiv _ _ _).symm (evaluatedHomGrade R W) ≫ testProjection R W i ≫
          (testYoneda R W (op i)).hom = testLimitProjection R W i
    unfold testProjection
    rw [← Category.assoc]
    erw [diagramEnrichedHomEquiv_symm_projection]
    exact evaluatedHomGradeApp_eval R W (op i)

/-- The comparison projects by evaluation at the original identity in Yoneda. -/
@[reassoc] theorem evaluatedReplacementHomLimitIso_projection
    (R : OppositePresheafDiagrams I C) (W : C) (i : I) :
    (evaluatedReplacementHomLimitIso R W).hom ≫ testLimitProjection R W i =
      testProjection R W i ≫ (testYoneda R W (op i)).hom :=
  StrictCone.lift_projection (evaluatedHomCone R W) i

/-- The native postcomposition test, transported through Yoneda and the
strict-limit isomorphism, is the original comparison of the evaluated cone. -/
theorem evaluatedReplacementHomLimit_comparison
    {F : EnrichedFunctor SSet.{u} I C} (c : StrictEnrichedCocone F)
    {R : OppositePresheafDiagrams I C} (r : originalOppositeRepresentableDiagram F ⟶ R)
    (W : C) :
    let a : Opp := op W
    let b : Opp := op c.pt
    letI : EnrichedOrdinaryCategory SSet.{u} (OppositePresheafDiagrams I C) :=
      diagramEnrichedOrdinaryCategory (V := SSet.{u}) (C := Iᵒᵖ) (A := Presheaves Opp)
    let α : testDiagonal c.pt ⟶ R := c.originalReplacementTransformation r
    (nativeYonedaIso a (rep b)).inv ≫
      diagonalHom Iᵒᵖ (A := Presheaves Opp) (rep a) (rep b) ≫
      eHomWhiskerLeft SSet.{u} (testDiagonal W) α ≫ (evaluatedReplacementHomLimitIso R W).hom =
      c.homLimitComparison W (evaluateOriginalReplacement F r W) := by
  dsimp only
  apply strictLimit_hom_ext
  intro i
  simp only [Category.assoc, evaluatedReplacementHomLimitIso_projection]
  rw [evaluatedReplacementHomLimit_projection (F := F)]
  have h := nativeYoneda_diagonal_postcompose_π (I := Iᵒᵖ)
    (P := rep (B := Opp) (op c.pt)) (G := R) (op W : Opp)
    (c.originalReplacementTransformation r) (op i)
  simp only [Category.assoc] at h
  exact h

/-- Evaluation of the supplied replacement at the test object is fibrant for
the native injective lifting property on the original index. -/
theorem evaluatedReplacement_injectiveFibrant
    {R : OppositePresheafDiagrams I C}
    (hR : letI : ModelCategory (OppositePresheafDiagrams I C) :=
        (nativeInjective (I := I) (C := C)).model
      IsFibrant R)
    (W : C) [HasTerminal (Presheaves Idx)] :
    EnrichedFunctorCategory.injectiveFibrations (V := SSet.{u}) (C := Iᵒᵖ) (A := SSet.{u})
      (terminal.from (of (evaluatedReplacementDiagram R W))) := by
  let M := nativeInjective (I := I) (C := C)
  let : ModelCategory (OppositePresheafDiagrams I C) := M.model
  let : IsFibrant R := hR
  obtain ⟨N, hC, hW, hF⟩ := exists_nativeInjectivePresheafModel Idx
  let : ModelCategory (Presheaves Idx) := N
  let : ModelCategory (Sets Iᵒᵖ) := N
  let : ModelCategory (Diagrams Opp Iᵒᵖ) := M.model
  rw [← hF]
  have h : IsFibrant (evalObj (B := Opp) (J := Iᵒᵖ) (op W) R) :=
    evalObj_fibrant (B := Opp) (J := Iᵒᵖ) (op W)
      hC hW M.cofibrations_eq M.weakEquivalences_eq R
  let Q : Presheaves Idx := of (evaluatedReplacementDiagram R W)
  let : IsFibrant Q := h
  let : Fibration (terminal.from Q) :=
    (isFibrant_iff_of_isTerminal (terminal.from Q) terminalIsTerminal).1 inferInstance
  exact mem_fibrations (terminal.from Q)

/-- The original Hom diagram uses the very same replacement arrow and object,
evaluated at the test object in the native injective model. -/
def evaluatedOriginalHomReplacement {F : EnrichedFunctor SSet.{u} I C}
    {R : OppositePresheafDiagrams I C} (r : originalOppositeRepresentableDiagram F ⟶ R)
    (hr : letI : ModelCategory (OppositePresheafDiagrams I C) :=
        (nativeInjective (I := I) (C := C)).model
      trivialCofibrations (OppositePresheafDiagrams I C) r)
    (hR : letI : ModelCategory (OppositePresheafDiagrams I C) :=
        (nativeInjective (I := I) (C := C)).model
      IsFibrant R)
    (W : C) [HasTerminal (Presheaves Idx)] :
    InjectivePresheafReplacement (homConeTarget (F := F) W) where
  diagram := evaluatedReplacementDiagram R W
  hom := evaluateOriginalReplacement F r W
  weakEquivalence i := by
    rw [evaluateOriginalReplacement_value]
    let M := nativeInjective (I := I) (C := C)
    let : ModelCategory (OppositePresheafDiagrams I C) := M.model
    let : ModelCategory (Presheaves Opp) := (coefficientProjectiveModel Opp).model
    have h : EnrichedFunctorCategory.diagramWeakEquivalences
        (V := SSet.{u}) (C := Iᵒᵖ) (A := Presheaves Opp) r :=
      M.weakEquivalences_eq ▸ hr.2
    have hi : EnrichedFunctorCategory.diagramWeakEquivalences (V := SSet.{u}) (C := Oppᵒᵖ) (A := SSet.{u})
        (component (V := SSet.{u}) (C := Iᵒᵖ) (A := Presheaves Opp) r (op i)) :=
      (coefficientProjectiveModel Opp).weakEquivalences_eq ▸ h (op i)
    exact hi (op (op W : Opp))
  fibrant := evaluatedReplacement_injectiveFibrant hR W

end

end HigherToposTheory.StrictEnrichedCocone
