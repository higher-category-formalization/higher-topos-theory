module

public import HigherToposTheory.Chapter3.AmbientMarkedEvaluation
public import HigherToposTheory.Chapter3.MarkedModelTransport
public import HigherToposTheory.Chapter3.SharpSimplicialCartesianModel
public import HigherToposTheory.Chapter1.EnrichedDiagramModels
import all HigherToposTheory.Chapter1.EnrichedDiagramModels
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter3.MarkedPresentability

/-!
# Sharp simplicial enrichment and model compatibility of marked simplicial sets

The absolute marked simplicial sets carry the sharp enrichment
`MarkedSSet.SharpEnrichment` (`AmbientMarkedEvaluation.lean`), whose hom simplicial
sets are `MarkedSSet.sharpMap X Y = markedCore (ihomObj X Y)`. We upgrade this to an
`EnrichedOrdinaryCategory SSet.{u} MarkedSSet.{u}` with sharp tensors `X ⊗ K♯`,
sharp cotensors `ihomObj K♯ Y`, and verify the pushout-product model compatibility
for the absolute marked model category (`MarkedModelTransport.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed CategoryTheory.CartesianMonoidalCategory
  CategoryTheory.MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- `sharp.obj (𝟙_ SSet)` is terminal in `MarkedSSet`. -/
def sharpTensorUnitIsTerminal : IsTerminal (sharp.obj (𝟙_ SSet.{u})) :=
  (isTerminalTensorUnit (C := SSet.{u})).isTerminalObj sharp

/-- Canonical isomorphism `sharp.obj (𝟙_ SSet) ≅ 𝟙_ MarkedSSet`. -/
def sharpUnitIso : sharp.obj (𝟙_ SSet.{u}) ≅ 𝟙_ MarkedSSet.{u} :=
  sharpTensorUnitIsTerminal.uniqueUpToIso isTerminalTensorUnit

private instance : PreservesFiniteProducts sharp.{u} :=
  have := sharpAdjunction.{u}.rightAdjoint_preservesLimits
  inferInstance

attribute [local instance] Functor.OplaxMonoidal.ofChosenFiniteProducts in
private instance : sharp.{u}.Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

/-- Inclusion of `MarkedSSet.sharpMap X Y` into the underlying simplicial exponential. -/
abbrev sharpMapIncl (X Y : MarkedSSet.{u}) :
    (MarkedSSet.sharpMap X Y : SSet.{u}) ⟶ (ihom X.obj).obj Y.obj :=
  (MarkedSSet.sharpMap X Y).ι ≫ (ihomSubcomplex X Y).ι

private theorem sharpMap_hom_ext {K : SSet.{u}} {X Y : MarkedSSet.{u}}
    {f g : K ⟶ (MarkedSSet.sharpMap X Y : SSet.{u})}
    (h : f ≫ sharpMapIncl X Y = g ≫ sharpMapIncl X Y) : f = g := by
  have : Mono (sharpMapIncl X Y) := inferInstance
  exact (cancel_mono (sharpMapIncl X Y)).1 h

private theorem markedCore_μ_ι (M N : MarkedSSet.{u}) :
    Functor.LaxMonoidal.μ markedCoreFunctor M N ≫ (markedCore (M ⊗ N)).ι =
      (markedCore M).ι ⊗ₘ (markedCore N).ι := by
  apply CartesianMonoidalCategory.hom_ext
  · have h := markedCoreMap_ι (fst M N)
    change markedCoreFunctor.map (fst M N) ≫ (markedCore M).ι =
      (markedCore (M ⊗ N)).ι ≫ fst M.obj N.obj at h
    refine (Category.assoc _ _ _).trans ((congrArg (Functor.LaxMonoidal.μ
      markedCoreFunctor M N ≫ ·) h.symm).trans ?_)
    rw [Functor.Monoidal.μ_fst_assoc, tensorHom_fst]
  · have h := markedCoreMap_ι (snd M N)
    change markedCoreFunctor.map (snd M N) ≫ (markedCore N).ι =
      (markedCore (M ⊗ N)).ι ≫ snd M.obj N.obj at h
    refine (Category.assoc _ _ _).trans ((congrArg (Functor.LaxMonoidal.μ
      markedCoreFunctor M N ≫ ·) h.symm).trans ?_)
    rw [Functor.Monoidal.μ_snd_assoc, tensorHom_snd]

private theorem markedCore_ε_ι :
    Functor.LaxMonoidal.ε markedCoreFunctor.{u} ≫ (markedCore (𝟙_ MarkedSSet.{u})).ι =
      𝟙 (𝟙_ SSet.{u}) :=
  (isTerminalTensorUnit (C := SSet.{u})).hom_ext _ _

/-- Transposition between simplicial maps into `MarkedSSet.sharpMap X Y`
and marked maps `X ⊗ K♯ ⟶ Y`. -/
def sharpMapHomEquiv (X Y : MarkedSSet.{u}) (K : SSet.{u}) :
    (K ⟶ (MarkedSSet.sharpMap X Y : SSet.{u})) ≃ (X ⊗ sharp.obj K ⟶ Y) :=
  (sharpHomEquivMarkedCore K (ihomObj X Y)).symm.trans ((ihom.adjunction X).homEquiv (sharp.obj K) Y).symm

theorem sharpMapHomEquiv_hom (X Y : MarkedSSet.{u}) (K : SSet.{u})
    (f : K ⟶ (MarkedSSet.sharpMap X Y : SSet.{u})) :
    (sharpMapHomEquiv X Y K f).hom = uncurry (f ≫ sharpMapIncl X Y) :=
  rfl

theorem sharpMapHomEquiv_symm_incl (X Y : MarkedSSet.{u}) (K : SSet.{u})
    (g : X ⊗ sharp.obj K ⟶ Y) :
    (sharpMapHomEquiv X Y K).symm g ≫ sharpMapIncl X Y = curry g.hom := by
  apply uncurry_injective
  rw [uncurry_curry, ← sharpMapHomEquiv_hom, Equiv.apply_symm_apply]

theorem sharpMapHomEquiv_comp (X Y : MarkedSSet.{u}) {K L : SSet.{u}} (k : K ⟶ L)
    (f : L ⟶ (MarkedSSet.sharpMap X Y : SSet.{u})) :
    sharpMapHomEquiv X Y K (k ≫ f) = X ◁ sharp.map k ≫ sharpMapHomEquiv X Y L f := by
  apply MarkedSSet.hom_ext
  rw [sharpMapHomEquiv_hom, comp_hom, sharpMapHomEquiv_hom, Category.assoc]
  exact uncurry_natural_left k (f ≫ sharpMapIncl X Y)

private theorem sharpEnrichment_id_incl (X : MarkedSSet.{u}) :
    eId SSet.{u} (show SharpEnrichment from X) ≫ sharpMapIncl X X =
      MonoidalClosed.id X.obj := by
  change (Functor.LaxMonoidal.ε markedCoreFunctor ≫ markedCoreMap (MonoidalClosed.id X)) ≫
    (markedCore ((ihom X).obj X)).ι ≫ (ihomSubcomplex X X).ι = _
  rw [Category.assoc]
  have h := markedCoreMap_ι_assoc (MonoidalClosed.id X) (ihomSubcomplex X X).ι
  with_unfolding_all rw [h, ← Category.assoc, markedCore_ε_ι, Category.id_comp]
  change (curryHom (ρ_ X).hom).hom ≫ (ihomSubcomplex X X).ι = _
  rw [curryHom_hom_ι]
  rfl

private theorem sharpEnrichment_comp_incl (X Y Z : MarkedSSet.{u}) :
    eComp SSet.{u} (show SharpEnrichment from X) (show SharpEnrichment from Y)
      (show SharpEnrichment from Z) ≫ sharpMapIncl X Z =
      (sharpMapIncl X Y ⊗ₘ sharpMapIncl Y Z) ≫ MonoidalClosed.comp X.obj Y.obj Z.obj := by
  change (Functor.LaxMonoidal.μ markedCoreFunctor ((ihom X).obj Y) ((ihom Y).obj Z) ≫
    markedCoreMap (MonoidalClosed.comp X Y Z)) ≫ (markedCore ((ihom X).obj Z)).ι ≫ _ = _
  rw [Category.assoc]
  have h := markedCoreMap_ι_assoc (MonoidalClosed.comp X Y Z) (ihomSubcomplex X Z).ι
  with_unfolding_all rw [h, ← Category.assoc, markedCore_μ_ι]
  have hc : (MonoidalClosed.comp X Y Z).hom ≫ (ihomSubcomplex X Z).ι =
      curry (MonoidalClosed.compTranspose X Y Z).hom := rfl
  change ((markedCore (ihomObj X Y)).ι ⊗ₘ (markedCore (ihomObj Y Z)).ι) ≫
    (MonoidalClosed.comp X Y Z).hom ≫ (ihomSubcomplex X Z).ι = _
  rw [hc]
  apply uncurry_injective
  simp only [MonoidalClosed.comp_eq, MonoidalClosed.compTranspose_eq, uncurry_eq]
  rfl

/-- Zero-simplices of `MarkedSSet.sharpMap X Y` are ordinary marked maps `X ⟶ Y`. -/
def sharpMapUnitEquiv (X Y : MarkedSSet.{u}) :
    (X ⟶ Y) ≃ (𝟙_ SSet.{u} ⟶ (MarkedSSet.sharpMap X Y : SSet.{u})) where
  toFun f := (sharpMapHomEquiv X Y (𝟙_ SSet.{u})).symm (fst X _ ≫ f)
  invFun a := lift (𝟙 X) (sharpTensorUnitIsTerminal.from X) ≫ sharpMapHomEquiv X Y (𝟙_ SSet.{u}) a
  left_inv f := by
    dsimp only
    rw [Equiv.apply_symm_apply, lift_fst_assoc, Category.id_comp]
  right_inv a := by
    dsimp only
    apply (sharpMapHomEquiv X Y (𝟙_ SSet.{u})).injective
    rw [Equiv.apply_symm_apply, ← Category.assoc]
    have h : fst X (sharp.obj (𝟙_ SSet.{u})) ≫ lift (𝟙 X) (sharpTensorUnitIsTerminal.from X) =
        𝟙 (X ⊗ sharp.obj (𝟙_ SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact sharpTensorUnitIsTerminal.hom_ext _ _
    rw [h, Category.id_comp]

theorem sharpMapUnitEquiv_incl {X Y : MarkedSSet.{u}} (f : X ⟶ Y) :
    sharpMapUnitEquiv X Y f ≫ sharpMapIncl X Y = curry ((ρ_ X.obj).hom ≫ f.hom) := by
  change (sharpMapHomEquiv X Y (𝟙_ SSet.{u})).symm (fst X _ ≫ f) ≫ sharpMapIncl X Y = _
  rw [sharpMapHomEquiv_symm_incl]
  rfl

/-- The sharp enrichment of `MarkedSSet.{u}` with homs definitionally `MarkedSSet.sharpMap`. -/
@[instance_reducible] def sharpEnrichment :
    EnrichedCategory SSet.{u} MarkedSSet.{u} where
  Hom X Y := MarkedSSet.sharpMap X Y
  id X := eId SSet.{u} (show SharpEnrichment from X)
  comp X Y Z := eComp SSet.{u} (show SharpEnrichment from X)
    (show SharpEnrichment from Y) (show SharpEnrichment from Z)
  id_comp X Y := e_id_comp SSet.{u} (show SharpEnrichment from X) (show SharpEnrichment from Y)
  comp_id X Y := e_comp_id SSet.{u} (show SharpEnrichment from X) (show SharpEnrichment from Y)
  assoc W X Y Z := e_assoc SSet.{u} (show SharpEnrichment from W)
    (show SharpEnrichment from X) (show SharpEnrichment from Y) (show SharpEnrichment from Z)

/-- The sharp enrichment extends the ordinary category of marked simplicial sets. -/
@[instance_reducible] def sharpOrdinaryEnrichment :
    EnrichedOrdinaryCategory SSet.{u} MarkedSSet.{u} where
  toEnrichedCategory := sharpEnrichment
  homEquiv := sharpMapUnitEquiv _ _
  homEquiv_id X := by
    apply sharpMap_hom_ext
    change sharpMapUnitEquiv X X (𝟙 X) ≫ sharpMapIncl X X =
      eId SSet.{u} (show SharpEnrichment from X) ≫ sharpMapIncl X X
    rw [sharpMapUnitEquiv_incl, sharpEnrichment_id_incl]
    apply uncurry_injective
    simp [MonoidalClosed.id_eq]
  homEquiv_comp {X Y Z} f g := by
    apply sharpMap_hom_ext
    change sharpMapUnitEquiv X Z (f ≫ g) ≫ sharpMapIncl X Z =
      ((λ_ (𝟙_ SSet.{u})).inv ≫ (sharpMapUnitEquiv X Y f ⊗ₘ sharpMapUnitEquiv Y Z g) ≫
        eComp SSet.{u} (show SharpEnrichment from X) (show SharpEnrichment from Y)
          (show SharpEnrichment from Z)) ≫ sharpMapIncl X Z
    rw [sharpMapUnitEquiv_incl, Category.assoc, Category.assoc, sharpEnrichment_comp_incl,
      ← Category.assoc _ (sharpMapIncl X Y ⊗ₘ sharpMapIncl Y Z), tensorHom_comp_tensorHom,
      sharpMapUnitEquiv_incl, sharpMapUnitEquiv_incl]
    apply uncurry_injective
    simp only [MonoidalClosed.comp_eq, uncurry_natural_left, uncurry_curry]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨⟩⟩
    rfl

section TensorsCotensors

attribute [local instance] sharpOrdinaryEnrichment

theorem sharpMap_eComp_incl (X Y Z : MarkedSSet.{u}) :
    eComp SSet.{u} X Y Z ≫ sharpMapIncl X Z =
      (sharpMapIncl X Y ⊗ₘ sharpMapIncl Y Z) ≫ MonoidalClosed.comp X.obj Y.obj Z.obj :=
  sharpEnrichment_comp_incl X Y Z

theorem sharpMap_eHomWhiskerLeft_incl (X : MarkedSSet.{u}) {Y Z : MarkedSSet.{u}} (g : Y ⟶ Z) :
    eHomWhiskerLeft SSet.{u} X g ≫ sharpMapIncl X Z =
      sharpMapIncl X Y ≫ (ihom X.obj).map g.hom := by
  change ((ρ_ _).inv ≫ _ ◁ sharpMapUnitEquiv Y Z g ≫ eComp SSet.{u} X Y Z) ≫ sharpMapIncl X Z = _
  rw [Category.assoc, Category.assoc, sharpMap_eComp_incl, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, sharpMapUnitEquiv_incl]
  apply uncurry_injective
  simp only [MonoidalClosed.comp_eq, uncurry_natural_left, uncurry_curry]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, f⟩
  rfl

theorem sharpMap_eHomWhiskerRight_incl {X Y : MarkedSSet.{u}} (f : X ⟶ Y) (Z : MarkedSSet.{u}) :
    eHomWhiskerRight SSet.{u} f Z ≫ sharpMapIncl X Z =
      sharpMapIncl Y Z ≫ (MonoidalClosed.pre f.hom).app Z.obj := by
  change ((λ_ _).inv ≫ sharpMapUnitEquiv X Y f ▷ _ ≫ eComp SSet.{u} X Y Z) ≫ sharpMapIncl X Z = _
  rw [Category.assoc, Category.assoc, sharpMap_eComp_incl, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, sharpMapUnitEquiv_incl]
  apply uncurry_injective
  simp only [MonoidalClosed.comp_eq, uncurry_natural_left, uncurry_curry]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, g⟩
  rfl

private theorem eval_curry {A K Y : SSet.{u}} (f : A ⊗ K ⟶ Y)
    (d : SimplexCategoryᵒᵖ) (a : A.obj d) (k : K.obj d) :
    ((ihom.ev A).app Y).app d ⟨a, (curry f).app d k⟩ = f.app d ⟨a, k⟩ :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (MonoidalClosed.whiskerLeft_curry_ihom_ev_app A Y f) d) ⟨a, k⟩

/-- Sharp tensors `X ⊗ K♯` on `MarkedSSet.{u}`. -/
def sharpEnrichedTensors : EnrichedTensors SSet.{u} MarkedSSet.{u} where
  tensor X K := X ⊗ sharp.obj K
  unit X K := (sharpMapHomEquiv X (X ⊗ sharp.obj K) K).symm (𝟙 _)
  represents X Y K L := by
    let iso : (X ⊗ sharp.obj K) ⊗ sharp.obj L ≅ X ⊗ sharp.obj (K ⊗ L) :=
      α_ X (sharp.obj K) (sharp.obj L) ≪≫ whiskerLeftIso X (Functor.Monoidal.μIso sharp K L)
    let e : (L ⟶ (MarkedSSet.sharpMap (X ⊗ sharp.obj K) Y : SSet.{u})) ≃
        (K ⊗ L ⟶ (MarkedSSet.sharpMap X Y : SSet.{u})) :=
      (sharpMapHomEquiv (X ⊗ sharp.obj K) Y L).trans
        ((iso.homCongr (Iso.refl Y)).trans (sharpMapHomEquiv X Y (K ⊗ L)).symm)
    suffices h : (fun f : L ⟶ (MarkedSSet.sharpMap (X ⊗ sharp.obj K) Y : SSet.{u}) ↦
        ((sharpMapHomEquiv X (X ⊗ sharp.obj K) K).symm (𝟙 _) ⊗ₘ f) ≫
          eComp SSet.{u} X (X ⊗ sharp.obj K) Y) = e from h ▸ e.bijective
    funext f
    apply sharpMap_hom_ext
    rw [Category.assoc, sharpMap_eComp_incl, tensorHom_comp_tensorHom_assoc,
      sharpMapHomEquiv_symm_incl]
    dsimp only [e, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
    rw [sharpMapHomEquiv_symm_incl]
    apply uncurry_injective
    simp only [MonoidalClosed.comp_eq, uncurry_natural_left, uncurry_curry]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, k, l⟩
    change ((ihom.ev (X.obj ⊗ K)).app Y.obj).app d
        ⟨((ihom.ev X.obj).app (X.obj ⊗ K)).app d ⟨x, (curry (𝟙 (X.obj ⊗ K))).app d k⟩,
          (f ≫ sharpMapIncl (X ⊗ sharp.obj K) Y).app d l⟩ = _
    rw [eval_curry]
    rfl

/-- Sharp cotensors `ihomObj K♯ Y` on `MarkedSSet.{u}`. -/
def sharpEnrichedCotensors : EnrichedCotensors SSet.{u} MarkedSSet.{u} where
  cotensor Y K := (ihom (sharp.obj K)).obj Y
  counit Y K := (sharpMapHomEquiv ((ihom (sharp.obj K)).obj Y) Y K).symm
    ((β_ _ _).hom ≫ (ihom.ev (sharp.obj K)).app Y)
  represents Y X K L := by
    let iso : sharp.obj K ⊗ (X ⊗ sharp.obj L) ≅ X ⊗ sharp.obj (L ⊗ K) :=
      β_ (sharp.obj K) (X ⊗ sharp.obj L) ≪≫ α_ X (sharp.obj L) (sharp.obj K) ≪≫
        whiskerLeftIso X (Functor.Monoidal.μIso sharp L K)
    let e : (L ⟶ (MarkedSSet.sharpMap X ((ihom (sharp.obj K)).obj Y) : SSet.{u})) ≃
        (L ⊗ K ⟶ (MarkedSSet.sharpMap X Y : SSet.{u})) :=
      (sharpMapHomEquiv X ((ihom (sharp.obj K)).obj Y) L).trans
        (((ihom.adjunction (sharp.obj K)).homEquiv (X ⊗ sharp.obj L) Y).symm.trans
          ((iso.homCongr (Iso.refl Y)).trans (sharpMapHomEquiv X Y (L ⊗ K)).symm))
    suffices h : (fun f : L ⟶ (MarkedSSet.sharpMap X ((ihom (sharp.obj K)).obj Y) : SSet.{u}) ↦
        (f ⊗ₘ (sharpMapHomEquiv ((ihom (sharp.obj K)).obj Y) Y K).symm
            ((β_ _ _).hom ≫ (ihom.ev (sharp.obj K)).app Y)) ≫
          eComp SSet.{u} X ((ihom (sharp.obj K)).obj Y) Y) = e from h ▸ e.bijective
    funext f
    apply sharpMap_hom_ext
    rw [Category.assoc, sharpMap_eComp_incl, tensorHom_comp_tensorHom_assoc,
      sharpMapHomEquiv_symm_incl]
    dsimp only [e, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
    rw [sharpMapHomEquiv_symm_incl]
    apply uncurry_injective
    simp only [MonoidalClosed.comp_eq, uncurry_natural_left, uncurry_curry]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, l, k⟩
    let Z := (ihom (sharp.obj K)).obj Y
    let evZ : Z.obj ⊗ K ⟶ Y.obj := ((β_ Z (sharp.obj K)).hom ≫ (ihom.ev (sharp.obj K)).app Y).hom
    let z : Z.obj.obj d := ((ihom.ev X.obj).app Z.obj).app d ⟨x, (f ≫ sharpMapIncl X Z).app d l⟩
    change ((ihom.ev Z.obj).app Y.obj).app d ⟨z, (curry evZ).app d k⟩ = _
    rw [eval_curry]
    rfl

@[simp]
theorem sharpEnrichedTensors_tensor (X : MarkedSSet.{u}) (K : SSet.{u}) :
    sharpEnrichedTensors.tensor X K = X ⊗ sharp.obj K := rfl

@[simp]
theorem sharpEnrichedTensors_unit (X : MarkedSSet.{u}) (K : SSet.{u}) :
    sharpEnrichedTensors.unit X K = (sharpMapHomEquiv X (X ⊗ sharp.obj K) K).symm (𝟙 _) := rfl

theorem sharpEnrichedTensors_coefficientMap {X Y : MarkedSSet.{u}} (f : X ⟶ Y)
    (K : SSet.{u}) :
    sharpEnrichedTensors.coefficientMap f K = f ▷ sharp.obj K := by
  apply (sharpEnrichedTensors.homEquiv X K _).injective
  apply sharpMap_hom_ext
  rw [EnrichedTensors.homEquiv_apply, EnrichedTensors.unit_coefficientMap,
    EnrichedTensors.homEquiv_apply, Category.assoc, Category.assoc,
    sharpMap_eHomWhiskerLeft_incl, sharpMap_eHomWhiskerRight_incl]
  change ((sharpMapHomEquiv Y (Y ⊗ sharp.obj K) K).symm (𝟙 _) ≫ sharpMapIncl _ _) ≫
      (MonoidalClosed.pre f.hom).app _ =
    ((sharpMapHomEquiv X (X ⊗ sharp.obj K) K).symm (𝟙 _) ≫ sharpMapIncl _ _) ≫
      (ihom X.obj).map (f ▷ sharp.obj K).hom
  rw [sharpMapHomEquiv_symm_incl, sharpMapHomEquiv_symm_incl]
  apply uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, uncurry_curry]
  change _ = (f ▷ sharp.obj K).hom
  rw [MonoidalClosed.uncurry_eq]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, k⟩
  change ((ihom.ev X.obj).app (Y.obj ⊗ K)).app d
      ⟨x, ((MonoidalClosed.pre f.hom).app (Y.obj ⊗ K)).app d ((curry (𝟙 (Y.obj ⊗ K))).app d k)⟩ =
    (f.hom.app d x, k)
  have hpre : (MonoidalClosed.pre f.hom).app (Y.obj ⊗ K) =
      curry ((f.hom ▷ _) ≫ (ihom.ev Y.obj).app (Y.obj ⊗ K)) := rfl
  rw [hpre, eval_curry]
  change ((ihom.ev Y.obj).app (Y.obj ⊗ K)).app d
      ⟨f.hom.app d x, (curry (𝟙 (Y.obj ⊗ K))).app d k⟩ = (f.hom.app d x, k)
  rw [eval_curry]
  rfl

theorem sharpEnrichedTensors_tensorParameter_map (X : MarkedSSet.{u})
    {K L : SSet.{u}} (k : K ⟶ L) :
    (sharpEnrichedTensors.tensorParameter X).map k = X ◁ sharp.map k := by
  apply (sharpEnrichedTensors.homEquiv X K _).injective
  apply sharpMap_hom_ext
  rw [EnrichedTensors.homEquiv_apply, EnrichedTensors.unit_tensorParameter_map,
    EnrichedTensors.homEquiv_apply, Category.assoc, Category.assoc]
  change k ≫ ((sharpMapHomEquiv X (X ⊗ sharp.obj L) L).symm (𝟙 _) ≫ sharpMapIncl _ _) =
    (sharpMapHomEquiv X (X ⊗ sharp.obj K) K).symm (𝟙 _) ≫
      (eHomWhiskerLeft SSet.{u} X (X ◁ sharp.map k) ≫ sharpMapIncl _ _)
  rw [sharpMap_eHomWhiskerLeft_incl, sharpMapHomEquiv_symm_incl,
    ← Category.assoc ((sharpMapHomEquiv X (X ⊗ sharp.obj K) K).symm (𝟙 _)),
    sharpMapHomEquiv_symm_incl]
  apply uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
    uncurry_curry, uncurry_curry]
  rfl

private def tensorBifunctorBraidingIso :
    sharpEnrichedTensors.tensorBifunctor.flip ≅
      sharpTensorBifunctor (Δ[0] : SSet.{u}) ⋙
        (Functor.whiskeringLeft _ _ _).obj overPointFunctor ⋙
        (Functor.whiskeringRight _ _ _).obj (Over.forget _) := by
  refine NatIso.ofComponents (fun K ↦ NatIso.ofComponents
    (fun X ↦ eqToIso (sharpEnrichedTensors_tensor X K) ≪≫ β_ X (sharp.obj K))
    (fun {X Y} f ↦ ?_)) (fun {K L} k ↦ ?_)
  · change sharpEnrichedTensors.coefficientMap f K ≫ (β_ Y (sharp.obj K)).hom =
      (β_ X (sharp.obj K)).hom ≫ sharp.obj K ◁ f
    rw [sharpEnrichedTensors_coefficientMap]
    exact BraidedCategory.braiding_naturality_left f (sharp.obj K)
  · apply NatTrans.ext
    funext X
    change (sharpEnrichedTensors.tensorParameter X).map k ≫ (β_ X (sharp.obj L)).hom =
      (β_ X (sharp.obj K)).hom ≫ sharp.map k ▷ X
    rw [sharpEnrichedTensors_tensorParameter_map]
    exact BraidedCategory.braiding_naturality_right X (sharp.map k)

/-- Model compatibility of the sharp tensor on `MarkedSSet.{u}` for the absolute marked
model category and the Kan–Quillen model on `SSet.{u}`. -/
theorem sharpEnrichedTensors_isModelCompatible
    [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences) :
    @EnrichedTensors.IsModelCompatible SSet.{u} _ _ MarkedSSet.{u} _ _
      kanQuillenModelCategory _ sharpEnrichedTensors := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  intro X Y K L i j P hi hj
  have hi' : MarkedSSet.cofibrations i := hC ▸ hi
  have hj' : Mono j := (SSet.modelCategoryQuillen.cofibration_iff j).1 ((cofibration_iff j).2 hj)
  have hQ := cartesian_sharpTensorPushoutProduct (S := (Δ[0] : SSet.{u})) j (overPointFunctor.map i) hi' hj'
  let U := Over.forget (sharp.obj (Δ[0] : SSet.{u}))
  let Q₀ := sharpTensorPushoutProduct (S := (Δ[0] : SSet.{u})) j (overPointFunctor.map i)
  have hQiso := Q₀.isPushout.map U
  have htop : (sharpEnrichedTensors.tensorBifunctor.map i).app K = i ▷ sharp.obj K :=
    sharpEnrichedTensors_coefficientMap i K
  have hleft : (sharpEnrichedTensors.tensorBifunctor.obj X).map j = X ◁ sharp.map j :=
    sharpEnrichedTensors_tensorParameter_map X j
  have hbot : (sharpEnrichedTensors.tensorBifunctor.map i).app L = i ▷ sharp.obj L :=
    sharpEnrichedTensors_coefficientMap i L
  have hright : (sharpEnrichedTensors.tensorBifunctor.obj Y).map j = Y ◁ sharp.map j :=
    sharpEnrichedTensors_tensorParameter_map Y j
  let toQ : P.pt ⟶ U.obj Q₀.pt :=
    P.isPushout.desc ((β_ Y (sharp.obj K)).hom ≫ U.map Q₀.inr)
      ((β_ X (sharp.obj L)).hom ≫ U.map Q₀.inl) (by
        rw [htop, hleft]
        change (i ▷ sharp.obj K) ≫ (β_ Y (sharp.obj K)).hom ≫ U.map Q₀.inr =
          (X ◁ sharp.map j) ≫ (β_ X (sharp.obj L)).hom ≫ U.map Q₀.inl
        rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
          ← Category.assoc (X ◁ sharp.map j), BraidedCategory.braiding_naturality_right,
          Category.assoc]
        exact congrArg ((β_ X (sharp.obj K)).hom ≫ ·) hQiso.w.symm)
  let fromQ : U.obj Q₀.pt ⟶ P.pt :=
    hQiso.desc ((β_ X (sharp.obj L)).inv ≫ P.inr) ((β_ Y (sharp.obj K)).inv ≫ P.inl) (by
      change (sharp.map j ▷ X) ≫ (β_ X (sharp.obj L)).inv ≫ P.inr =
        (sharp.obj K ◁ i) ≫ (β_ Y (sharp.obj K)).inv ≫ P.inl
      rw [← Category.assoc, BraidedCategory.braiding_inv_naturality_left, Category.assoc,
        ← Category.assoc (sharp.obj K ◁ i), BraidedCategory.braiding_inv_naturality_right,
        Category.assoc]
      exact congrArg ((β_ X (sharp.obj K)).inv ≫ ·) (by rw [← hleft, ← htop]; exact P.isPushout.w.symm))
  let ptIso : P.pt ≅ U.obj Q₀.pt :=
    { hom := toQ
      inv := fromQ
      hom_inv_id := by
        apply P.isPushout.hom_ext
        · simp [toQ, fromQ, hQiso.inr_desc, Category.assoc]
        · simp [toQ, fromQ, hQiso.inl_desc, Category.assoc]
      inv_hom_id := by
        apply hQiso.hom_ext
        · simp [toQ, fromQ, P.isPushout.inr_desc, Category.assoc]
        · simp [toQ, fromQ, P.isPushout.inl_desc, Category.assoc] }
  have hfac : P.ι = ptIso.hom ≫ Q₀.ι.left ≫ (β_ Y (sharp.obj L)).inv := by
    apply P.isPushout.hom_ext
    · simp only [ptIso, toQ, Category.assoc, P.isPushout.inl_desc_assoc]
      have hq : U.map Q₀.inr ≫ Q₀.ι.left = sharp.map j ▷ Y := congrArg Over.Hom.left Q₀.inr_ι
      rw [← Category.assoc (U.map Q₀.inr), hq, P.inl_ι, hright, ← Category.assoc,
        ← BraidedCategory.braiding_naturality_right, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · simp only [ptIso, toQ, Category.assoc, P.isPushout.inr_desc_assoc]
      have hq : U.map Q₀.inl ≫ Q₀.ι.left = sharp.obj L ◁ i := congrArg Over.Hom.left Q₀.inl_ι
      rw [← Category.assoc (U.map Q₀.inl), hq, P.inr_ι, hbot, ← Category.assoc,
        ← BraidedCategory.braiding_naturality_left, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
  have hQ_cof : HomotopicalAlgebra.cofibrations MarkedSSet.{u} Q₀.ι.left := hC.symm ▸ hQ.1
  let : IsIso ptIso.hom := ptIso.isIso_hom
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [hfac]
    exact (HomotopicalAlgebra.cofibrations MarkedSSet.{u}).comp_mem _ _
      ((HomotopicalAlgebra.cofibrations MarkedSSet.{u}).of_isIso ptIso.hom)
      ((HomotopicalAlgebra.cofibrations MarkedSSet.{u}).comp_mem _ _ hQ_cof
        ((HomotopicalAlgebra.cofibrations MarkedSSet.{u}).of_isIso (β_ Y (sharp.obj L)).inv))
  · have hw : IsCartesianEquivalence Q₀.ι := hQ.2 (by
      rcases h with h | h
      · have h' : absoluteCartesianEquivalences i := hW ▸ h
        exact Or.inl h'
      · exact Or.inr h)
    have hcar : weakEquivalences MarkedSSet.{u} Q₀.ι.left := by
      rw [hW]
      obtain ⟨M₀, _, _, hW₀, _, _⟩ := exists_cartesianModelCategory (Δ[0] : SSet.{u})
      let : ModelCategory (MarkedSSetOver (Δ[0] : SSet.{u})) := M₀
      let Z₁ : MarkedSSetOver (Δ[0] : SSet.{u}) := Q₀.pt
      let Z₂ : MarkedSSetOver (Δ[0] : SSet.{u}) :=
        ((sharpTensorBifunctor (Δ[0] : SSet.{u})).obj L).obj (overPointFunctor.obj Y)
      let ε₁ : overPointFunctor.obj Z₁.left ≅ Z₁ :=
        Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)
      let ε₂ : overPointFunctor.obj Z₂.left ≅ Z₂ :=
        Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)
      have hfac' : overPointFunctor.map Q₀.ι.left = ε₁.hom ≫ Q₀.ι ≫ ε₂.inv := by
        apply Over.OverMorphism.ext
        change Q₀.ι.left = 𝟙 _ ≫ Q₀.ι.left ≫ 𝟙 _
        simp
      let : IsIso ε₁.hom := ε₁.isIso_hom
      let : IsIso ε₂.inv := ε₂.isIso_inv
      change cartesianEquivalences (Δ[0] : SSet.{u}) (overPointFunctor.map Q₀.ι.left)
      rw [← hW₀, hfac']
      exact (weakEquivalences (MarkedSSetOver (Δ[0] : SSet.{u}))).comp_mem _ _
        ((weakEquivalences _).of_isIso ε₁.hom)
        ((weakEquivalences _).comp_mem _ _ (hW₀.symm ▸ hw)
          ((weakEquivalences _).of_isIso ε₂.inv))
    rw [hfac]
    exact (weakEquivalences MarkedSSet.{u}).comp_mem _ _
      ((weakEquivalences MarkedSSet.{u}).of_isIso ptIso.hom)
      ((weakEquivalences MarkedSSet.{u}).comp_mem _ _ hcar
        ((weakEquivalences MarkedSSet.{u}).of_isIso (β_ Y (sharp.obj L)).inv))

end TensorsCotensors

end

end HigherToposTheory.MarkedSSet
