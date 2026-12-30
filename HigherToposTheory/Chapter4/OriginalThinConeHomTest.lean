module

import all HigherToposTheory.Chapter1.EnrichedDiagramTensors
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeRepresentableYoneda
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalConeLegData
import all HigherToposTheory.Chapter4.OriginalThinConeRecognition
import HigherToposTheory.Chapter4.OriginalConeReplay.LiteralDiagramEvaluation

/-!
# Projections in the original representable Hom test

A Hom out of a diagonal uses the same test presheaf at every original
index. The Yoneda projection evaluates a Hom out of a representable at
the identity of its original index object.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories.EnrichedOver (constant)
open scoped Simplicial
open HigherToposTheory.EnrichedFunctorCategory

namespace HigherToposTheory.EnrichedFunctorCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u a

variable (I : Type u) [EnrichedCategory SSet.{u} I]
  {A : Type a} [Category.{u} A] [EnrichedOrdinaryCategory SSet.{u} A]

private def diagonalHom (X Y : A) :
    (X ⟶[SSet.{u}] Y) ⟶ diagramEnrichedHom (of (constant SSet.{u} I X)).toEnrichedFunctor (of
        (constant SSet.{u} I Y)).toEnrichedFunctor :=
  (diagramEnrichedHomEquiv _ _ _).symm ⟨fun _ ↦ 𝟙 _, fun i j ↦ by
    change Commutes
      (CartesianMonoidalCategory.toUnit (i ⟶[SSet.{u}] j) ≫ eHomEquiv SSet.{u} (𝟙 X))
      (CartesianMonoidalCategory.toUnit (i ⟶[SSet.{u}] j) ≫ eHomEquiv SSet.{u} (𝟙 Y))
      (𝟙 (X ⟶[SSet.{u}] Y)) (𝟙 (X ⟶[SSet.{u}] Y))
    rw [eHomEquiv_id, eHomEquiv_id]
    exact (Commutes.horizontal_id (𝟙 (X ⟶[SSet.{u}] Y))).pre_horizontal _⟩

private theorem diagonalHom_π (X Y : A) (i : I) :
    diagonalHom I X Y ≫ diagramEnrichedHomProjection (of (constant SSet.{u} I X)).toEnrichedFunctor
        (of (constant SSet.{u} I Y)).toEnrichedFunctor i =
      𝟙 (X ⟶[SSet.{u}] Y) :=
  diagramEnrichedHomEquiv_symm_projection _ i


/-- After the enriched diagonal and postcomposition, the projection at an
index is postcomposition with the actual component at that index. -/
theorem diagonalHom_postcompose_π (X Y : A) {G : EnrichedFunctorCategory SSet.{u} I A}
    (f : of (constant SSet.{u} I Y) ⟶ G) (i : I) :
    diagonalHom I X Y ≫ eHomWhiskerLeft SSet.{u} (of (constant SSet.{u} I X)) f ≫
      diagramEnrichedHomProjection (of (constant SSet.{u} I X)).toEnrichedFunctor
          G.toEnrichedFunctor i =
        eHomWhiskerLeft SSet.{u} X (component f i) := by
  rw [diagram_whiskerLeft_π, ← Category.assoc, diagonalHom_π, Category.id_comp]
  rfl


/-- The enriched diagonal keeps each original Hom simplex at every index. -/
def nativeEnrichedDiagonal :
    EnrichedFunctor SSet.{u} A (EnrichedFunctorCategory SSet.{u} I A) where
  obj X := of (constant SSet.{u} I X)
  map := diagonalHom I
  map_id X := by
    apply diagramEnrichedHom_ext
    intro i
    change (eId SSet.{u} X ≫ diagonalHom I X X) ≫ _ = _
    rw [Category.assoc, diagonalHom_π, Category.comp_id, diagram_eId_π]
    rfl
  map_comp X Y Z := by
    apply diagramEnrichedHom_ext
    intro i
    change (eComp SSet.{u} X Y Z ≫ diagonalHom I X Z) ≫
      diagramEnrichedHomProjection (of (constant SSet.{u} I X)).toEnrichedFunctor (of (constant
          SSet.{u} I Z)).toEnrichedFunctor i =
      ((diagonalHom I X Y ⊗ₘ diagonalHom I Y Z) ≫ eComp SSet.{u}
        (of (constant SSet.{u} I X)) (of (constant SSet.{u} I Y))
        (of (constant SSet.{u} I Z))) ≫ _
    rw [Category.assoc, diagonalHom_π, Category.comp_id, Category.assoc, diagram_eComp_π,
      tensorHom_comp_tensorHom_assoc, diagonalHom_π, diagonalHom_π, tensorHom_id]
    change eComp SSet.{u} X Y Z =
      (𝟙 (X ⟶[SSet.{u}] Y) ▷ (Y ⟶[SSet.{u}] Z)) ≫ eComp SSet.{u} X Y Z
    rw [id_whiskerRight, Category.id_comp]

end

end HigherToposTheory.EnrichedFunctorCategory

namespace HigherToposTheory.SimplicialPresheaf

noncomputable section

set_option quotPrecheck false

universe u

local instance (priority := 2000) :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (priority := 2000) :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

variable {B : SmallSimplicialCategory.{u}} (a : B)
  {P Q : StrictEnrichedCocone.Presheaves B}

private theorem nativeYonedaEval_postcompose (f : P ⟶ Q) :
    eHomWhiskerLeft SSet.{u} (rep a) f ≫ nativeYonedaEval a Q =
      nativeYonedaEval a P ≫ component f (op a) := by
  let X := (rep a).toEnrichedFunctor.obj (op a)
  let g : diagramEnrichedHom (rep a).toEnrichedFunctor P.toEnrichedFunctor ⟶ diagramEnrichedHom
      (rep a).toEnrichedFunctor Q.toEnrichedFunctor := eHomWhiskerLeft SSet.{u} (rep a) f
  have hp : g ≫ diagramEnrichedHomProjection (rep a).toEnrichedFunctor Q.toEnrichedFunctor (op a) =
      diagramEnrichedHomProjection (rep a).toEnrichedFunctor P.toEnrichedFunctor (op a) ≫
          eHomWhiskerLeft SSet.{u} X (component f (op a)) :=
    diagram_whiskerLeft_π (rep a) f (op a)
  have he := congrArg (fun k ↦ uncurry k) hp
  simp only [uncurry_natural_left] at he
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  change (diagramEnrichedHom (rep a).toEnrichedFunctor P.toEnrichedFunctor).obj d at t
  let v : X.obj d := (eId SSet.{u} a).app d PUnit.unit
  let pair : (X ⊗ diagramEnrichedHom (rep a).toEnrichedFunctor P.toEnrichedFunctor).obj d := (v, t)
  have ht := ConcreteCategory.congr_hom (congr_app he d) pair
  change (uncurry (diagramEnrichedHomProjection (rep a).toEnrichedFunctor Q.toEnrichedFunctor (op
      a))).app d (v, g.app d t) = _
    at ht
  change (uncurry (diagramEnrichedHomProjection (rep a).toEnrichedFunctor Q.toEnrichedFunctor (op
      a))).app d (v, g.app d t) =
    (component f (op a)).app d ((uncurry (diagramEnrichedHomProjection (rep a).toEnrichedFunctor
        P.toEnrichedFunctor (op a))).app d (v, t))
  refine ht.trans ?_
  simp only [eHomWhiskerLeft, enrichedCategorySelf_comp, MonoidalClosed.comp_eq,
    uncurry_natural_left, uncurry_curry]
  rfl


/-- Yoneda evaluation of each projection of the diagonal postcomposition
is evaluation of the supplied transformation's actual component. -/
theorem nativeYoneda_diagonal_postcompose_π
    {I : Type u} [EnrichedCategory SSet.{u} I]
    {G : EnrichedFunctorCategory SSet.{u} I (StrictEnrichedCocone.Presheaves B)}
    (f : of (constant SSet.{u} I P) ⟶ G) (i : I) :
    (nativeYonedaIso a P).inv ≫
        (diagonalHom I (rep a) P ≫
          eHomWhiskerLeft SSet.{u} (of (constant SSet.{u} I (rep a))) f ≫
          diagramEnrichedHomProjection (of (constant SSet.{u} I (rep a))).toEnrichedFunctor
              G.toEnrichedFunctor i) ≫
            nativeYonedaEval a (G.toEnrichedFunctor.obj i) =
      component (component f i) (op a) := by
  rw [diagonalHom_postcompose_π]
  let e := nativeYonedaIso a P
  let m : P ⟶ G.toEnrichedFunctor.obj i := component f i
  have hm := nativeYonedaEval_postcompose a m
  let Z := (G.toEnrichedFunctor.obj i).toEnrichedFunctor.obj (op a)
  exact (congrArg (fun k : diagramEnrichedHom (rep a).toEnrichedFunctor P.toEnrichedFunctor ⟶ Z ↦
      e.inv ≫ k) hm).trans
    (Iso.inv_hom_id_assoc e (component m (op a)))


set_option maxHeartbeats 900000 in
/-- The value of the Yoneda image of a specified point is composition by
that point in the original enriched category. -/
theorem nativeYoneda_component_of_point (b w : B)
    (p : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)) :
    component ((eHomEquiv SSet.{u}).symm (p ≫ (nativeYoneda B).map a b)) (op w) =
      (ρ_ (w ⟶[SSet.{u}] a)).inv ≫ (w ⟶[SSet.{u}] a) ◁ p ≫ eComp SSet.{u} w a b := by
  let f : rep a ⟶ rep b := (eHomEquiv SSet.{u}).symm (p ≫ (nativeYoneda B).map a b)
  have he : eHomEquiv SSet.{u} f = p ≫ (nativeYoneda B).map a b :=
    Equiv.apply_symm_apply _ _
  have hπ := diagram_eHomEquiv_π f (op w)
  have h : p ≫ ((nativeYoneda B).map a b ≫ diagramEnrichedHomProjection (rep a).toEnrichedFunctor
      (rep b).toEnrichedFunctor (op w)) =
      eHomEquiv SSet.{u} (component f (op w)) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k ↦ k ≫ diagramEnrichedHomProjection (rep a).toEnrichedFunctor (rep
          b).toEnrichedFunctor (op w)) he).symm.trans hπ)
  have hu := congrArg (fun k ↦ uncurry k) h
  rw [uncurry_natural_left] at hu
  have hx : uncurry ((nativeYoneda B).map a b ≫ diagramEnrichedHomProjection (rep
      a).toEnrichedFunctor (rep b).toEnrichedFunctor (op w)) =
      eComp SSet.{u} w a b :=
    (nativeYonedaLift_component a (rep b) w).trans (representable_action b w a)
  rw [hx] at hu
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  let z : ((w ⟶[SSet.{u}] a) ⊗ 𝟙_ SSet.{u}).obj d := (x, PUnit.unit)
  exact (ConcreteCategory.congr_hom (congr_app hu d) z).symm

end

end HigherToposTheory.SimplicialPresheaf


namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

open EnrichedFunctorCategory

set_option backward.isDefEq.respectTransparency false

universe u a j

variable (I : SmallSimplicialCategory.{u})
  {A : Type a} [Category.{u} A] [SimplicialCategory A]
  (P : ObjectProperty (EnrichedFunctorCategory SSet.{u} I A))
  (U : ObjectProperty A)
  (hPU : ∀ (G : P.FullSubcategory) (i : I), U (G.obj.toEnrichedFunctor.obj i))

/-- The native diagonal factors into a full diagram subcategory containing
the constants at the specified coefficient objects. -/
def supportedEnrichedDiagonal
    (hΔ : ∀ x : U.FullSubcategory, P ((nativeEnrichedDiagonal I).obj x.obj)) :
    EnrichedFunctor SSet.{u} U.FullSubcategory P.FullSubcategory where
  obj x := ⟨(nativeEnrichedDiagonal I).obj x.obj, hΔ x⟩
  map x y := (nativeEnrichedDiagonal I).map x.obj y.obj
  map_id x := (nativeEnrichedDiagonal I).map_id x.obj
  map_comp x y z := (nativeEnrichedDiagonal I).map_comp x.obj y.obj z.obj

/-- Strict evaluation of a diagonal family ignores the index simplex,
including on every enriched hom simplex. -/
theorem evaluate_supportedEnrichedDiagonal
    (hΔ : ∀ x : U.FullSubcategory, P ((nativeEnrichedDiagonal I).obj x.obj))
    {T : Type j} [EnrichedCategory SSet.{u} T]
    (f : EnrichedFunctor SSet.{u} T U.FullSubcategory) (g : EnrichedFunctor SSet.{u} T I) :
    evaluate I P U hPU (f.comp SSet.{u} (supportedEnrichedDiagonal I P U hΔ)) g = f := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  rw [evaluate_map_app]
  let X := (f.obj x).obj
  let Y := (f.obj y).obj
  let p := (f.map x y).app d t
  let i := g.obj x
  let j := g.obj y
  let s := (g.map x y).app d t
  change compAt
    (((diagonalHom I X Y ≫ diagramEnrichedHomProjection (of (constant SSet.{u} I
        X)).toEnrichedFunctor (of (constant SSet.{u} I Y)).toEnrichedFunctor i).app d) p)
    (((constant SSet.{u} I Y).map i j).app d s) = p
  have hi : ((constant SSet.{u} I Y).map i j).app d s = (eId SSet.{u} Y).app d PUnit.unit := by
    change ((CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u} (𝟙 Y)).app d) s = _
    rw [eHomEquiv_id]
    rfl
  rw [diagonalHom_π, hi]
  simp only [NatTrans.id_app]
  change (eComp SSet.{u} X Y Y).app d (p, (eId SSet.{u} Y).app d PUnit.unit) = p
  exact ConcreteCategory.congr_hom (congr_app (e_comp_id SSet.{u} X Y) d) p


variable (hΔ : ∀ x : U.FullSubcategory, P ((nativeEnrichedDiagonal I).obj x.obj))

/-- The diagonal on coherent nerves is induced by the literal native
diagonal on every simplex. -/
def supportedEnrichedDiagonalNerve :
    enrichedNerve U.FullSubcategory ⟶ enrichedNerve P.FullSubcategory where
  app _ := ↾fun σ ↦ σ.comp SSet.{u} (supportedEnrichedDiagonal I P U hΔ)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun σ ↦
    EnrichedFunctor.comp_assoc (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap) σ
      (supportedEnrichedDiagonal I P U hΔ)

private theorem restriction_supportedEnrichedDiagonalNerve {S : SSet.{u}} (w : coherentRealization.obj S ⟶ I) :
    supportedEnrichedDiagonalNerve I P U hΔ ≫ restriction I P U hPU w =
      curry (CartesianMonoidalCategory.snd ((SSet.uliftFunctor.{a,u}).obj S)
        (enrichedNerve U.FullSubcategory)) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_restriction, uncurry_curry]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨s, σ⟩
  change evaluate I P U hPU (σ.comp SSet.{u} (supportedEnrichedDiagonal I P U hΔ))
    ((coherentRealizationAdjunction.homEquiv _ _ w).app d s.down) = σ
  exact evaluate_supportedEnrichedDiagonal I P U hPU hΔ σ _


/-- After evaluation on the original shape, the native diagonal becomes
the constant-diagram map of the original functor simplicial set. -/
theorem evaluateOriginal_supportedEnrichedDiagonalNerve {S : SSet.{u}}
    (w : coherentRealization.obj S ⟶ I) :
    supportedEnrichedDiagonalNerve I P U hΔ ≫
      (simplicialNerveEnrichmentULiftIso.{u,a} (ForgetEnrichment SSet.{u} P.FullSubcategory)).inv ≫
      evaluateOriginal I P U hPU w =
      curry (CartesianMonoidalCategory.snd ((SSet.uliftFunctor.{a,u}).obj S)
        (enrichedNerve U.FullSubcategory)) := by
  unfold evaluateOriginal
  rw [Iso.inv_hom_id_assoc]
  exact restriction_supportedEnrichedDiagonalNerve I P U hPU hΔ w

end

end HigherToposTheory.StrictSimplicialDiagrams


namespace HigherToposTheory.StrictEnrichedCocone

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 800000

universe u

local instance (priority := 2000) :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (priority := 2000) :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

variable {I C : Type u} [SmallCategory I] [SimplicialCategory I]
  [SmallCategory C] [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C}
  (c : StrictEnrichedCocone F)

local notation "B" => NativeCoherentOpposite.O (EnrichedCat.of SSet C)
local notation "Psh" => StrictEnrichedCocone.Presheaves B

/-- At each test object the original representable leg acts by
precomposition with the original enriched point. -/
theorem originalRepresentableTransformation_value (W : C) (i : Iᵒᵖ) :
    HEq
      (component (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u})
        (component (V := SSet.{u}) (C := Iᵒᵖ) (A := Psh) c.originalRepresentableTransformation i)
        (op (op W)))
      (c.homConeComponent W i.unop) := by
  let a : B := op c.pt
  let b : B := op (F.obj i.unop)
  let w : B := op W
  let p : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b) := c.leg i.unop
  let f : SimplicialPresheaf.rep a ⟶ SimplicialPresheaf.rep b :=
    component (V := SSet.{u}) (C := Iᵒᵖ) (A := Psh) c.originalRepresentableTransformation i
  have hf : eHomEquiv SSet.{u} f = p ≫ (SimplicialPresheaf.nativeYoneda B).map a b :=
    c.originalRepresentableTransformation_component i
  have hs : (eHomEquiv SSet.{u}).symm (p ≫ (SimplicialPresheaf.nativeYoneda B).map a b) = f :=
    (congrArg (eHomEquiv SSet.{u}).symm hf.symm).trans (Equiv.symm_apply_apply _ _)
  have h := SimplicialPresheaf.nativeYoneda_component_of_point a b w p
  have hsub := congrArg (fun m : SimplicialPresheaf.rep a ⟶ SimplicialPresheaf.rep b ↦
    component (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u}) m (op w)) hs
  apply heq_of_eq
  change component f (op w) = _
  refine hsub.symm.trans (h.trans ?_)
  rw [homConeComponent, eHomWhiskerRight, Equiv.apply_symm_apply]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl


/-- Evaluation of a replacement component at the original test object. -/
def originalReplacementComponentValue {R : OppositePresheafDiagrams I C}
    (r : originalOppositeRepresentableDiagram F ⟶ R) (W : C) (i : Iᵒᵖ) :
    (F.obj i.unop ⟶[SSet.{u}] W) ⟶
      (R.toEnrichedFunctor.obj i).toEnrichedFunctor.obj (op (op W)) := by
  let G := originalOppositeRepresentableDiagram F
  let ri : G.toEnrichedFunctor.obj i ⟶ R.toEnrichedFunctor.obj i :=
    component (V := SSet.{u}) (C := Iᵒᵖ) (A := Psh) (F := G) (G := R) r i
  exact component (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u}) ri (op (op W))

/-- The evaluated leg of the fixed replacement is the native Hom cone leg
followed by the evaluation of the specified replacement at the same index. -/
theorem originalReplacementTransformation_value {R : OppositePresheafDiagrams I C}
    (r : originalOppositeRepresentableDiagram F ⟶ R) (W : C) (i : Iᵒᵖ) :
    HEq (component (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u})
      (component (V := SSet.{u}) (C := Iᵒᵖ) (A := Psh) (c.originalReplacementTransformation r) i)
      (op (op W)))
      (c.homConeComponent W i.unop ≫ originalReplacementComponentValue r W i) := by
  let Y := @SimplicialPresheaf.rep B (op c.pt)
  let T : Psh := R.toEnrichedFunctor.obj i
  let f := component (V := SSet.{u}) (C := Iᵒᵖ) (A := Psh) c.originalRepresentableTransformation i
  let g := component (V := SSet.{u}) (C := Iᵒᵖ) (A := Psh) r i
  let w : B := op W
  let proj (m : Y ⟶ T) := component (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u}) m (op w)
  have h := congrArg proj (c.originalReplacementTransformation_component r i)
  have hf : component (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u}) f (op w) =
      c.homConeComponent W i.unop := (c.originalRepresentableTransformation_value W i).eq
  have hg := component_comp (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u}) f g (op w)
  have hc := congrArg (fun t : (c.pt ⟶[SSet.{u}] W) ⟶ (F.obj i.unop ⟶[SSet.{u}] W) ↦
    t ≫ originalReplacementComponentValue r W i) hf
  exact heq_of_eq (h.trans (hg.trans hc))


/-- If a transformation of the original Hom presheaves is obtained by
evaluating the fixed replacement, the strict-limit comparison has exactly
the projected components of the evaluated replacement transformation. -/
theorem originalHomLimitComparison_projection
    {R : OppositePresheafDiagrams I C} (r : originalOppositeRepresentableDiagram F ⟶ R)
    (W : C) {Q : SimplicialPresheaf (EnrichedCat.of SSet.{u} I)}
    (s : (homConeTarget (F := F) W).Transformation Q)
    (hQ : ∀ i : I, Q.value i = (R.toEnrichedFunctor.obj (op i)).toEnrichedFunctor.obj (op (op W)))
    (hs : ∀ i : I, s.mapValue i ≫ eqToHom (hQ i) = originalReplacementComponentValue r W (op i))
    (i : I) :
    c.homLimitComparison W s ≫ SimplicialPresheaf.strictLimitProjection i ≫ eqToHom (hQ i) =
      component (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u})
        (component (V := SSet.{u}) (C := Iᵒᵖ) (A := Psh) (c.originalReplacementTransformation r) (op i))
        (op (op W)) := by
  let π : SimplicialPresheaf.strictLimit Q ⟶ Q.value i := SimplicialPresheaf.strictLimitProjection (P := Q) i
  let cast : Q.value i ⟶ (R.toEnrichedFunctor.obj (op i)).toEnrichedFunctor.obj (op (op W)) :=
    eqToHom (hQ i)
  let leg := c.homConeComponent W i
  have hp : c.homLimitComparison W s ≫ π = leg ≫ s.mapValue i :=
    c.homLimitComparison_projection W s i
  let actual := component (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u})
    (component (V := SSet.{u}) (C := Iᵒᵖ) (A := Psh) (c.originalReplacementTransformation r) (op i))
    (op (op W))
  have hv : actual = leg ≫ originalReplacementComponentValue r W (op i) :=
    (c.originalReplacementTransformation_value r W (op i)).eq
  have hp' : (c.homLimitComparison W s ≫ π) ≫ cast = (leg ≫ s.mapValue i) ≫ cast :=
    congrArg (fun f ↦ f ≫ cast) hp
  have hc : leg ≫ (s.mapValue i ≫ cast) = leg ≫ originalReplacementComponentValue r W (op i) :=
    congrArg (fun f ↦ leg ≫ f) (hs i)
  exact (Category.assoc _ _ _).symm.trans
    (hp'.trans ((Category.assoc _ _ _).trans (hc.trans hv.symm)))

end

end HigherToposTheory.StrictEnrichedCocone
