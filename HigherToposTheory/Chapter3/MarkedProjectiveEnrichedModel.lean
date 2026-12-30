module

public import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
public import HigherToposTheory.Chapter1.EnrichedDiagramModels
import all HigherToposTheory.Chapter1.EnrichedDiagramModels
public import HigherToposTheory.Chapter3.MarkedUnstraighteningDetection
public import HigherToposTheory.Chapter3.MarkedStraighteningCofibrations
public import HigherToposTheory.Chapter3.SharpSimplicialCartesianModel
import HigherToposTheory.Chapter3.SharpSliceEnrichment
import all HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter3.MarkedCartesianModel
import HigherToposTheory.Chapter3.CartesianModelRecognition
import HigherToposTheory.Chapter3.MarkedPresentability

/-!
# Projective model structure on marked enriched diagrams

Using the sharp simplicial model structure on marked simplicial sets over the
point (`SharpSimplicialCartesianModel`) and HTT Proposition A.3.3.2
(`EnrichedFunctorCategory.exists_projectiveEnrichedDiagramModel`), we transport
the projective model category structure to `MarkedSimplicialPresheafDiagram B`
for any small simplicial category `B`.
-/

universe u

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.EnrichedCategory
  Opposite SSet MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ## Objectwise weak equivalences of marked enriched diagrams -/

namespace MarkedSimplicialPresheafDiagram

/-- Objectwise Cartesian equivalences of marked simplicial presheaf diagrams. -/
@[expose] def objectwiseCartesianEquivalences (B : SmallSimplicialCategory.{u}) :
    MorphismProperty (MarkedSimplicialPresheafDiagram B) :=
  fun _ _ a ↦ ∀ x : B, MarkedSSet.absoluteCartesianEquivalences (component a x)

end MarkedSimplicialPresheafDiagram

/-! ## Enriched ordinary structure, tensors, and cotensors on `MarkedSSetOver Δ[0]` -/

private abbrev P₀ : SSet.{u} := Δ[0]
private abbrev A₀ := MarkedSSetOver P₀.{u}

@[instance_reducible]
private def sharpPointEnrichedOrdinary :
    EnrichedOrdinaryCategory SSet.{u} A₀.{u} where
  toEnrichedCategory := MarkedSSet.sharpSliceEnrichment P₀.{u}
  homEquiv := MarkedSSet.sharpMapOverUnitEquiv _ _
  homEquiv_id := MarkedSSet.sharpMapOverUnitEquiv_id
  homEquiv_comp := MarkedSSet.sharpMapOverUnitEquiv_comp

attribute [-instance] MarkedSSet.sharpSliceEnrichment
attribute [local instance] sharpPointEnrichedOrdinary

private theorem sharpPoint_eHomWhiskerLeft (X : A₀.{u}) {Y Z : A₀.{u}} (g : Y ⟶ Z) :
    eHomWhiskerLeft SSet.{u} X g = MarkedSSet.sharpMapOverPostcomp X g := by
  change (ρ_ (MarkedSSet.sharpMapOver X Y : SSet.{u})).inv ≫
      (MarkedSSet.sharpMapOver X Y : SSet.{u}) ◁ MarkedSSet.sharpMapOverUnitEquiv Y Z g ≫
      MarkedSSet.sharpMapOverComp X Y Z = _
  exact MarkedSSet.sharpSliceEnrichment_whiskerLeft X g

private theorem sharpPoint_eHomWhiskerRight {X Y : A₀.{u}} (f : X ⟶ Y) (Z : A₀.{u}) :
    eHomWhiskerRight SSet.{u} f Z = MarkedSSet.sharpMapOverPrecomp f Z := by
  change (λ_ (MarkedSSet.sharpMapOver Y Z : SSet.{u})).inv ≫
      MarkedSSet.sharpMapOverUnitEquiv X Y f ▷ (MarkedSSet.sharpMapOver Y Z : SSet.{u}) ≫
      MarkedSSet.sharpMapOverComp X Y Z = _
  exact MarkedSSet.sharpSliceEnrichment_whiskerRight f Z

private theorem sharpMapOverEquiv_parameter_local {K L : SSet.{u}} (j : K ⟶ L)
    (X Y : A₀.{u}) (g : L ⟶ (MarkedSSet.sharpMapOver X Y : SSet.{u})) :
    (MarkedSSet.sharpMapOverEquiv K X Y (j ≫ g)).1 =
      (MarkedSSet.sharp.map j ▷ X.left) ≫ (MarkedSSet.sharpMapOverEquiv L X Y g).1 := by
  have h := congrArg Over.Hom.left (MarkedSSet.sharpTensorHomEquiv_comp_parameter j X Y g)
  rw [MarkedSSet.sharpTensorHomEquiv_left, Over.comp_left, MarkedSSet.sharpTensorHomEquiv_left] at h
  exact h

private theorem sharpMapOverEquiv_comp_precomp_local {K : SSet.{u}}
    {X Y : A₀.{u}} (f : X ⟶ Y) (Z : A₀.{u}) (a : K ⟶ (MarkedSSet.sharpMapOver Y Z : SSet.{u})) :
    (MarkedSSet.sharpMapOverEquiv K X Z (a ≫ MarkedSSet.sharpMapOverPrecomp f Z)).1 =
      (MarkedSSet.sharp.obj K ◁ f.left) ≫ (MarkedSSet.sharpMapOverEquiv K Y Z a).1 := by
  have hmap : (MarkedSSet.sharpHomEquivMarkedCore K (MarkedSSet.markedMapOver X Z)).symm
      (a ≫ MarkedSSet.sharpMapOverPrecomp f Z) =
      (MarkedSSet.sharpHomEquivMarkedCore K (MarkedSSet.markedMapOver Y Z)).symm a ≫
        MarkedSSet.markedMapOverPrecomp f Z := by
    apply MarkedSSet.hom_ext
    rw [MarkedSSet.sharpMapOverPrecomp_eq_markedCoreMap]
    change (a ≫ MarkedSSet.markedCoreMap _) ≫ _ = (a ≫ _) ≫ _
    rw [Category.assoc, MarkedSSet.markedCoreMap_ι, Category.assoc]
  change (β_ X.left (MarkedSSet.sharp.obj K)).inv ≫
      (MarkedSSet.markedMapOverEquiv X Z _
        ((MarkedSSet.sharpHomEquivMarkedCore K _).symm (a ≫ MarkedSSet.sharpMapOverPrecomp f Z))).1 ≫
      𝟙 _ =
    (MarkedSSet.sharp.obj K ◁ f.left) ≫ (β_ Y.left (MarkedSSet.sharp.obj K)).inv ≫
      (MarkedSSet.markedMapOverEquiv Y Z _
        ((MarkedSSet.sharpHomEquivMarkedCore K _).symm a)).1 ≫ 𝟙 _
  rw [hmap, MarkedSSet.markedMapOverEquiv_comp_precomp]
  simp only [Category.comp_id, ← BraidedCategory.braiding_inv_naturality_right_assoc]

private theorem sharpMapOverEquiv_sharpMapOverId_local (X : A₀.{u}) :
    (MarkedSSet.sharpMapOverEquiv (𝟙_ SSet.{u}) X X (MarkedSSet.sharpMapOverId X)).1 =
      snd (MarkedSSet.sharp.obj (𝟙_ SSet.{u})) X.left := by
  let U := MarkedSSet.sharpTensor (𝟙_ SSet.{u}) X
  let a := MarkedSSet.sharpMapOverId X
  let b := MarkedSSet.sharpTensorUniversal (𝟙_ SSet.{u}) X
  have hid : lift a b ≫ MarkedSSet.sharpMapOverComp X X U = b := by
    have h1 : lift a b = b ≫ (λ_ (MarkedSSet.sharpMapOver X U : SSet.{u})).inv ≫
        a ▷ (MarkedSSet.sharpMapOver X U : SSet.{u}) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, Category.assoc, whiskerRight_fst, ← Category.assoc,
          ← Category.assoc]
        have hu : (b ≫ (λ_ (MarkedSSet.sharpMapOver X U : SSet.{u})).inv) ≫ fst _ _ =
            𝟙 (𝟙_ SSet.{u}) := isTerminalTensorUnit.hom_ext _ _
        rw [hu, Category.id_comp]
      · rw [lift_snd, Category.assoc, Category.assoc, whiskerRight_snd, leftUnitor_inv_snd,
          Category.comp_id]
    rw [h1, Category.assoc]
    have h2 : (λ_ (MarkedSSet.sharpMapOver X U : SSet.{u})).inv ≫
        a ▷ (MarkedSSet.sharpMapOver X U : SSet.{u}) ≫
        MarkedSSet.sharpMapOverComp X X U = 𝟙 _ := e_id_comp SSet.{u} X U
    rw [Category.assoc, h2, Category.comp_id]
  have hev := congrArg (fun k ↦ (MarkedSSet.sharpMapOverEquiv (𝟙_ SSet.{u}) X U k).1) hid
  rw [MarkedSSet.sharpMapOverEquiv_comp_families, MarkedSSet.sharpTensorUniversal_family,
    Category.comp_id] at hev
  have hsnd := congrArg (· ≫ snd (MarkedSSet.sharp.obj (𝟙_ SSet.{u})) X.left) hev
  simpa only [lift_snd, Category.id_comp] using hsnd

section PointSliceEnrichment

private def sharpPointTensors : EnrichedTensors SSet.{u} A₀.{u} where
  tensor X K := MarkedSSet.sharpTensor K X
  unit X K := MarkedSSet.sharpTensorUniversal K X
  represents X Y K L := by
    let e := MarkedSSet.sharpTensorMappingIso K X Y
    let E : (L ⟶ (MarkedSSet.sharpMapOver (MarkedSSet.sharpTensor K X) Y : SSet.{u})) ≃
        (K ⊗ L ⟶ (MarkedSSet.sharpMapOver X Y : SSet.{u})) :=
      { toFun := fun f ↦ MonoidalClosed.uncurry (f ≫ e.hom)
        invFun := fun g ↦ MonoidalClosed.curry g ≫ e.inv
        left_inv := fun f ↦ by
          dsimp only
          rw [MonoidalClosed.curry_uncurry, Category.assoc, e.hom_inv_id, Category.comp_id]
        right_inv := fun g ↦ by
          dsimp only
          rw [Category.assoc, e.inv_hom_id, Category.comp_id, MonoidalClosed.uncurry_curry] }
    have hEq : (fun f : L ⟶ (MarkedSSet.sharpTensor K X ⟶[SSet.{u}] Y) ↦
        (MarkedSSet.sharpTensorUniversal K X ⊗ₘ f) ≫ eComp SSet.{u} X (MarkedSSet.sharpTensor K X) Y) =
        E := by
      funext f
      change (MarkedSSet.sharpTensorUniversal K X ⊗ₘ f) ≫
          MarkedSSet.sharpMapOverComp X (MarkedSSet.sharpTensor K X) Y =
        MonoidalClosed.uncurry (f ≫ e.hom)
      rw [MonoidalClosed.uncurry_natural_left, MarkedSSet.sharpTensorMappingIso_uncurry,
        ← Category.assoc]
      congr 1
    rw [hEq]
    exact E.bijective

private def sharpPointCotensors : EnrichedCotensors SSet.{u} A₀.{u} where
  cotensor Y K := MarkedSSet.sharpCotensorOver K Y
  counit Y K := MarkedSSet.sharpCotensorUniversal K Y
  represents Y X K L := by
    let e := MarkedSSet.sharpCotensorMappingIso K X Y
    let E : (L ⟶ (MarkedSSet.sharpMapOver X (MarkedSSet.sharpCotensorOver K Y) : SSet.{u})) ≃
        (L ⊗ K ⟶ (MarkedSSet.sharpMapOver X Y : SSet.{u})) :=
      { toFun := fun f ↦ (β_ L K).hom ≫ MonoidalClosed.uncurry (f ≫ e.hom)
        invFun := fun g ↦ MonoidalClosed.curry ((β_ K L).hom ≫ g) ≫ e.inv
        left_inv := fun f ↦ by
          dsimp only
          rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp,
            MonoidalClosed.curry_uncurry, Category.assoc, e.hom_inv_id, Category.comp_id]
        right_inv := fun g ↦ by
          dsimp only
          rw [Category.assoc, e.inv_hom_id, Category.comp_id, MonoidalClosed.uncurry_curry,
            ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp] }
    have hEq : (fun f : L ⟶ (X ⟶[SSet.{u}] MarkedSSet.sharpCotensorOver K Y) ↦
        (f ⊗ₘ MarkedSSet.sharpCotensorUniversal K Y) ≫ eComp SSet.{u} X (MarkedSSet.sharpCotensorOver K Y) Y) =
        E := by
      funext f
      change (f ⊗ₘ MarkedSSet.sharpCotensorUniversal K Y) ≫
          MarkedSSet.sharpMapOverComp X (MarkedSSet.sharpCotensorOver K Y) Y =
        (β_ L K).hom ≫ MonoidalClosed.uncurry (f ≫ e.hom)
      rw [MonoidalClosed.uncurry_natural_left, MarkedSSet.sharpCotensorMappingIso_uncurry,
        ← Category.assoc, ← Category.assoc]
      congr 1
    rw [hEq]
    exact E.bijective

private theorem sharpPointTensors_homEquiv_eq (X Y : A₀.{u}) (K : SSet.{u})
    (f : MarkedSSet.sharpTensor K X ⟶ Y) :
    sharpPointTensors.homEquiv X K Y f = (MarkedSSet.sharpTensorHomEquiv K X Y).symm f := by
  rw [EnrichedTensors.homEquiv_apply, sharpPoint_eHomWhiskerLeft]
  apply (MarkedSSet.sharpTensorHomEquiv K X Y).injective
  rw [Equiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  rw [MarkedSSet.sharpTensorHomEquiv_left]
  change (MarkedSSet.sharpMapOverEquiv K X Y
    (MarkedSSet.sharpTensorUniversal K X ≫ MarkedSSet.sharpMapOverPostcomp X f)).1 = f.left
  rw [MarkedSSet.sharpMapOverEquiv_comp_postcomp, MarkedSSet.sharpTensorUniversal_family,
    Category.id_comp]

private theorem sharpPointTensors_parameter_map (X : A₀.{u}) {K L : SSet.{u}} (j : K ⟶ L) :
    (sharpPointTensors.tensorParameter X).map j =
      ((MarkedSSet.sharpTensorBifunctor P₀.{u}).map j).app X := by
  apply (sharpPointTensors.homEquiv X K (MarkedSSet.sharpTensor L X)).injective
  have h1 : sharpPointTensors.homEquiv X K (MarkedSSet.sharpTensor L X)
      ((sharpPointTensors.tensorParameter X).map j) = j ≫ sharpPointTensors.unit X L := by
    rw [EnrichedTensors.homEquiv_apply]
    exact sharpPointTensors.unit_tensorParameter_map X j
  rw [h1, sharpPointTensors_homEquiv_eq]
  apply (MarkedSSet.sharpTensorHomEquiv K X (MarkedSSet.sharpTensor L X)).injective
  rw [Equiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  rw [MarkedSSet.sharpTensorHomEquiv_left]
  change (MarkedSSet.sharpMapOverEquiv K X _ (j ≫ MarkedSSet.sharpTensorUniversal L X)).1 =
    (((MarkedSSet.sharpTensorBifunctor P₀.{u}).map j).app X).left
  rw [sharpMapOverEquiv_parameter_local, MarkedSSet.sharpTensorUniversal_family,
    Category.comp_id]
  rfl

private theorem sharpPointTensors_coefficient_map {X Y : A₀.{u}} (i : X ⟶ Y) (K : SSet.{u}) :
    (sharpPointTensors.tensorCoefficient K).map i =
      ((MarkedSSet.sharpTensorBifunctor P₀.{u}).obj K).map i := by
  apply (sharpPointTensors.homEquiv X K (MarkedSSet.sharpTensor K Y)).injective
  have h1 : sharpPointTensors.homEquiv X K (MarkedSSet.sharpTensor K Y)
      ((sharpPointTensors.tensorCoefficient K).map i) =
      sharpPointTensors.unit Y K ≫ eHomWhiskerRight SSet.{u} i (MarkedSSet.sharpTensor K Y) := by
    rw [EnrichedTensors.homEquiv_apply]
    exact sharpPointTensors.unit_coefficientMap i K
  rw [h1, sharpPoint_eHomWhiskerRight, sharpPointTensors_homEquiv_eq]
  apply (MarkedSSet.sharpTensorHomEquiv K X (MarkedSSet.sharpTensor K Y)).injective
  rw [Equiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  rw [MarkedSSet.sharpTensorHomEquiv_left]
  change (MarkedSSet.sharpMapOverEquiv K X _
    (MarkedSSet.sharpTensorUniversal K Y ≫ MarkedSSet.sharpMapOverPrecomp i _)).1 =
      (((MarkedSSet.sharpTensorBifunctor P₀.{u}).obj K).map i).left
  rw [sharpMapOverEquiv_comp_precomp_local, MarkedSSet.sharpTensorUniversal_family,
    Category.comp_id]
  rfl

private def sharpPointTensorsFlipIso :
    sharpPointTensors.{u}.tensorBifunctor.flip ≅ MarkedSSet.sharpTensorBifunctor P₀.{u} :=
  NatIso.ofComponents
    (fun K ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun i ↦ by
      change (sharpPointTensors.tensorCoefficient K).map i ≫ 𝟙 _ =
        𝟙 _ ≫ ((MarkedSSet.sharpTensorBifunctor P₀.{u}).obj K).map i
      rw [Category.comp_id, Category.id_comp, sharpPointTensors_coefficient_map]))
    (fun j ↦ by
      apply NatTrans.ext
      funext X
      change (sharpPointTensors.tensorParameter X).map j ≫ 𝟙 _ =
        𝟙 _ ≫ ((MarkedSSet.sharpTensorBifunctor P₀.{u}).map j).app X
      rw [Category.comp_id, Category.id_comp, sharpPointTensors_parameter_map])

private theorem sharpPointTensors_isModelCompatible [ModelCategory A₀.{u}]
    (hC : HomotopicalAlgebra.cofibrations A₀.{u} = MarkedSSet.cofibrationsOver P₀.{u})
    (hW : weakEquivalences A₀.{u} = MarkedSSet.cartesianEquivalences P₀.{u}) :
    @EnrichedTensors.IsModelCompatible SSet.{u} _ _ A₀.{u} _ sharpPointEnrichedOrdinary
      kanQuillenModelCategory.{u} _ sharpPointTensors.{u} := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  unfold EnrichedTensors.IsModelCompatible
  intro X Y K L i j P hi hj
  let Q := MarkedSSet.sharpTensorPushoutProduct j i
  have hLeft : (sharpPointTensors.tensorBifunctor.flip.map j).app X =
      ((MarkedSSet.sharpTensorBifunctor P₀.{u}).map j).app X :=
    sharpPointTensors_parameter_map X j
  have hTop : (sharpPointTensors.tensorBifunctor.flip.obj K).map i =
      ((MarkedSSet.sharpTensorBifunctor P₀.{u}).obj K).map i :=
    sharpPointTensors_coefficient_map i K
  have hRight : (sharpPointTensors.tensorBifunctor.flip.obj L).map i =
      ((MarkedSSet.sharpTensorBifunctor P₀.{u}).obj L).map i :=
    sharpPointTensors_coefficient_map i L
  have hBot : (sharpPointTensors.tensorBifunctor.flip.map j).app Y =
      ((MarkedSSet.sharpTensorBifunctor P₀.{u}).map j).app Y :=
    sharpPointTensors_parameter_map Y j
  let Pflip : IsPushout ((MarkedSSet.sharpTensorBifunctor P₀.{u}).obj K |>.map i)
      (((MarkedSSet.sharpTensorBifunctor P₀.{u}).map j).app X) P.inl P.inr := by
    rw [← hTop, ← hLeft]
    exact P.isPushout
  let ePt : P.pt ≅ Q.pt := Pflip.isoIsPushout _ _ Q.isPushout.flip
  let e : Arrow.mk P.ι ≅ Arrow.mk Q.ι := Arrow.isoMk ePt (Iso.refl _) (by
    change ePt.hom ≫ Q.ι = P.ι ≫ 𝟙 _
    rw [Category.comp_id]
    apply Pflip.hom_ext
    · rw [← Category.assoc, IsPushout.inl_isoIsPushout_hom, Q.inr_ι, P.inl_ι]
      exact hBot.symm
    · rw [← Category.assoc, IsPushout.inr_isoIsPushout_hom, Q.inl_ι, P.inr_ι]
      exact hRight.symm)
  have hi' : MarkedSSet.cofibrationsOver P₀.{u} i := hC ▸ hi
  have hj' : Mono j := hj
  obtain ⟨hcQ, hwQ⟩ := MarkedSSet.cartesian_sharpTensorPushoutProduct j i hi' hj'
  have hcP : HomotopicalAlgebra.cofibrations A₀.{u} P.ι :=
    ((HomotopicalAlgebra.cofibrations A₀.{u}).arrow_mk_iso_iff e).2 (hC.symm ▸ hcQ)
  refine ⟨hcP, fun h ↦ ?_⟩
  apply ((weakEquivalences A₀.{u}).arrow_mk_iso_iff e).2
  rw [hW]
  apply hwQ
  rcases h with h | h
  · have h' : MarkedSSet.cartesianEquivalences P₀.{u} i := hW ▸ h
    exact Or.inl h'
  · exact Or.inr h

end PointSliceEnrichment

/-! ## Equivalence between `MarkedSimplicialPresheafDiagram B` and `EnrichedFunctorCategory` -/

section DiagramEquivalence

variable (B : SmallSimplicialCategory.{u})

private abbrev EnrDiag (B : SmallSimplicialCategory.{u}) :=
  EnrichedFunctorCategory SSet.{u} Bᵒᵖ A₀.{u}

private def toEnrichedFunctor (F : MarkedSimplicialPresheafDiagram B) :
    EnrichedFunctor SSet.{u} Bᵒᵖ A₀.{u} where
  obj x := MarkedSSet.overPointFunctor.obj (F.value x.unop)
  map x y := (MarkedSSet.sharpMapOverEquiv (y.unop ⟶[SSet.{u}] x.unop)
    (MarkedSSet.overPointFunctor.obj (F.value x.unop))
    (MarkedSSet.overPointFunctor.obj (F.value y.unop))).symm
    ⟨F.action y.unop x.unop, MarkedSSet.isTerminalSharpPoint.hom_ext _ _⟩
  map_id x := by
    let X := MarkedSSet.overPointFunctor.obj (F.value x.unop)
    apply (MarkedSSet.sharpMapOverEquiv (𝟙_ SSet.{u}) X X).injective
    apply Subtype.ext
    rw [sharpMapOverEquiv_parameter_local]
    let mxx := (MarkedSSet.sharpMapOverEquiv (x.unop ⟶[SSet.{u}] x.unop) X X).symm
      ⟨F.action x.unop x.unop, MarkedSSet.isTerminalSharpPoint.hom_ext _ _⟩
    have hmxx : (MarkedSSet.sharpMapOverEquiv (x.unop ⟶[SSet.{u}] x.unop) X X mxx).1 =
        F.action x.unop x.unop := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    change MarkedSSet.sharp.map (eId SSet.{u} x.unop) ▷ X.left ≫
        (MarkedSSet.sharpMapOverEquiv (x.unop ⟶[SSet.{u}] x.unop) X X mxx).1 =
      (MarkedSSet.sharpMapOverEquiv (𝟙_ SSet.{u}) X X (MarkedSSet.sharpMapOverId X)).1
    rw [hmxx, sharpMapOverEquiv_sharpMapOverId_local]
    apply MarkedSSet.hom_ext
    change (eId SSet.{u} x.unop ▷ F.diagram.presheaf.value x.unop) ≫
        F.diagram.presheaf.action x.unop x.unop =
      snd (𝟙_ SSet.{u}) (F.diagram.presheaf.value x.unop)
    have hid := F.diagram.presheaf.action_id x.unop
    have hid' := congrArg ((λ_ (F.diagram.presheaf.value x.unop)).hom ≫ ·) hid
    simp only [Iso.hom_inv_id_assoc, Category.comp_id] at hid'
    exact hid'
  map_comp x y z := by
    let X := MarkedSSet.overPointFunctor.obj (F.value x.unop)
    let Y := MarkedSSet.overPointFunctor.obj (F.value y.unop)
    let Z := MarkedSSet.overPointFunctor.obj (F.value z.unop)
    apply (MarkedSSet.sharpMapOverEquiv ((y.unop ⟶[SSet.{u}] x.unop) ⊗ (z.unop ⟶[SSet.{u}] y.unop)) X Z).injective
    apply Subtype.ext
    rw [sharpMapOverEquiv_parameter_local]
    let mxy := (MarkedSSet.sharpMapOverEquiv (y.unop ⟶[SSet.{u}] x.unop) X Y).symm
      ⟨F.action y.unop x.unop, MarkedSSet.isTerminalSharpPoint.hom_ext _ _⟩
    let myz := (MarkedSSet.sharpMapOverEquiv (z.unop ⟶[SSet.{u}] y.unop) Y Z).symm
      ⟨F.action z.unop y.unop, MarkedSSet.isTerminalSharpPoint.hom_ext _ _⟩
    let mxz := (MarkedSSet.sharpMapOverEquiv (z.unop ⟶[SSet.{u}] x.unop) X Z).symm
      ⟨F.action z.unop x.unop, MarkedSSet.isTerminalSharpPoint.hom_ext _ _⟩
    have hpair : (mxy ⊗ₘ myz) =
        lift (fst (y.unop ⟶[SSet.{u}] x.unop) (z.unop ⟶[SSet.{u}] y.unop) ≫ mxy)
          (snd (y.unop ⟶[SSet.{u}] x.unop) (z.unop ⟶[SSet.{u}] y.unop) ≫ myz) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    change MarkedSSet.sharp.map ((β_ _ _).hom ≫ eComp SSet.{u} z.unop y.unop x.unop) ▷ X.left ≫
        (MarkedSSet.sharpMapOverEquiv (z.unop ⟶[SSet.{u}] x.unop) X Z mxz).1 =
      (MarkedSSet.sharpMapOverEquiv ((y.unop ⟶[SSet.{u}] x.unop) ⊗ (z.unop ⟶[SSet.{u}] y.unop)) X Z
        ((mxy ⊗ₘ myz) ≫ MarkedSSet.sharpMapOverComp X Y Z)).1
    rw [hpair, MarkedSSet.sharpMapOverEquiv_comp_families,
      sharpMapOverEquiv_parameter_local, sharpMapOverEquiv_parameter_local]
    have hxy : (MarkedSSet.sharpMapOverEquiv _ _ _ mxy).1 = F.action y.unop x.unop :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hyz : (MarkedSSet.sharpMapOverEquiv _ _ _ myz).1 = F.action z.unop y.unop :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hxz : (MarkedSSet.sharpMapOverEquiv _ _ _ mxz).1 = F.action z.unop x.unop :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [hxy, hyz, hxz]
    apply MarkedSSet.hom_ext
    have hcomm := F.diagram.presheaf.action_comp z.unop y.unop x.unop
    change ((β_ _ _).hom ≫ eComp SSet.{u} z.unop y.unop x.unop) ▷ _ ≫
        F.diagram.presheaf.action z.unop x.unop =
      lift (fst _ _) (fst _ _ ▷ _ ≫ F.diagram.presheaf.action y.unop x.unop) ≫
        snd _ _ ▷ _ ≫ F.diagram.presheaf.action z.unop y.unop
    have hL : ((β_ (y.unop ⟶[SSet.{u}] x.unop) (z.unop ⟶[SSet.{u}] y.unop)).hom ≫
          eComp SSet.{u} z.unop y.unop x.unop) ▷ F.diagram.presheaf.value x.unop ≫
        F.diagram.presheaf.action z.unop x.unop =
        (β_ _ _).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          ((z.unop ⟶[SSet.{u}] y.unop) ◁ F.diagram.presheaf.action y.unop x.unop) ≫
          F.diagram.presheaf.action z.unop y.unop := by
      rw [comp_whiskerRight, Category.assoc]
      congr 1
      have h' := congrArg ((α_ (z.unop ⟶[SSet.{u}] y.unop) (y.unop ⟶[SSet.{u}] x.unop)
        (F.diagram.presheaf.value x.unop)).hom ≫ ·) hcomm
      simp only [Iso.hom_inv_id_assoc] at h'
      exact h'
    rw [hL, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1

private def toEnrichedDiagramFunctor :
    MarkedSimplicialPresheafDiagram B ⥤ EnrDiag B where
  obj F := EnrichedFunctorCategory.of (toEnrichedFunctor B F)
  map {F G} a :=
    EnrichedFunctorCategory.homOfOrdinaryComponents
      (F := EnrichedFunctorCategory.of (toEnrichedFunctor B F))
      (G := EnrichedFunctorCategory.of (toEnrichedFunctor B G))
      (fun (x : Bᵒᵖ) ↦ MarkedSSet.overPointFunctor.map
        (MarkedSimplicialPresheafDiagram.component a x.unop))
      (fun (x y : Bᵒᵖ) ↦ by
        rw [sharpPoint_eHomWhiskerLeft, sharpPoint_eHomWhiskerRight]
        apply (MarkedSSet.sharpMapOverEquiv _ _ _).injective
        apply Subtype.ext
        rw [MarkedSSet.sharpMapOverEquiv_comp_postcomp,
          sharpMapOverEquiv_comp_precomp_local]
        have hF : (MarkedSSet.sharpMapOverEquiv (y.unop ⟶[SSet.{u}] x.unop) _ _
            ((toEnrichedFunctor B F).map x y)).1 = F.action y.unop x.unop :=
          congrArg Subtype.val (Equiv.apply_symm_apply _ _)
        have hG : (MarkedSSet.sharpMapOverEquiv (y.unop ⟶[SSet.{u}] x.unop) _ _
            ((toEnrichedFunctor B G).map x y)).1 = G.action y.unop x.unop :=
          congrArg Subtype.val (Equiv.apply_symm_apply _ _)
        change (MarkedSSet.sharpMapOverEquiv (y.unop ⟶[SSet.{u}] x.unop) _ _
            ((toEnrichedFunctor B F).map x y)).1 ≫
            MarkedSimplicialPresheafDiagram.component a y.unop =
          (_ ◁ MarkedSimplicialPresheafDiagram.component a x.unop) ≫
            (MarkedSSet.sharpMapOverEquiv (y.unop ⟶[SSet.{u}] x.unop) _ _
              ((toEnrichedFunctor B G).map x y)).1
        rw [hF, hG]
        apply MarkedSSet.hom_ext
        rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.whiskerLeft_hom,
          MarkedSimplicialPresheafDiagram.component_hom,
          MarkedSimplicialPresheafDiagram.component_hom]
        exact SimplicialPresheaf.Transformation.action_naturality a.hom y.unop x.unop)
  map_id F := by
    apply EnrichedFunctorCategory.ordinaryComponent_ext
    intro x
    rw [EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_id]
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    exact (MarkedSimplicialPresheafDiagram.component_hom (𝟙 F) x.unop).trans
      (SimplicialPresheafDiagram.component_id F.diagram x.unop)
  map_comp f g := by
    apply EnrichedFunctorCategory.ordinaryComponent_ext
    intro x
    rw [EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_comp,
      EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_homOfOrdinaryComponents]
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    exact (MarkedSimplicialPresheafDiagram.component_hom (f ≫ g) x.unop).trans
      ((SimplicialPresheafDiagram.component_comp f.hom g.hom x.unop).trans
        (congrArg₂ (· ≫ ·) (MarkedSimplicialPresheafDiagram.component_hom f x.unop).symm
          (MarkedSimplicialPresheafDiagram.component_hom g x.unop).symm))

private def ofEnrichedAction (G : EnrDiag B) (x y : B) :
    MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ (G.toEnrichedFunctor.obj (op y)).left ⟶
      (G.toEnrichedFunctor.obj (op x)).left :=
  (MarkedSSet.sharpMapOverEquiv (x ⟶[SSet.{u}] y)
    (G.toEnrichedFunctor.obj (op y)) (G.toEnrichedFunctor.obj (op x))
    (G.toEnrichedFunctor.map (op y) (op x))).1

private def ofEnrichedPresheaf (G : EnrDiag B) : SimplicialPresheaf B :=
  SimplicialPresheaf.ofAction
    (fun x ↦ (G.toEnrichedFunctor.obj (op x)).left.obj)
    (fun x y ↦ (ofEnrichedAction B G x y).hom)
    (fun x ↦ by
      let X := G.toEnrichedFunctor.obj (op x)
      have hid := congrArg (fun k ↦ (MarkedSSet.sharpMapOverEquiv (𝟙_ SSet.{u}) X X k).1.hom)
        (G.toEnrichedFunctor.map_id (op x))
      rw [sharpMapOverEquiv_parameter_local] at hid
      have hI := congrArg MarkedSSet.Hom.hom (sharpMapOverEquiv_sharpMapOverId_local X)
      have hid' : eId SSet.{u} x ▷ X.left.obj ≫ (ofEnrichedAction B G x x).hom = snd _ _ := by
        change (MarkedSSet.sharp.map (eId SSet.{u} (op x)) ▷ X.left ≫
            (MarkedSSet.sharpMapOverEquiv (op x ⟶[SSet.{u}] op x) X X
              (G.toEnrichedFunctor.map (op x) (op x))).1).hom =
          (snd (MarkedSSet.sharp.obj (𝟙_ SSet.{u})) X.left).hom
        exact hid.trans hI
      change ((λ_ _).inv ≫ eId SSet.{u} x ▷ _) ≫ (ofEnrichedAction B G x x).hom = 𝟙 _
      rw [Category.assoc, hid']
      exact leftUnitor_inv_snd _)
    (fun x y z ↦ by
      let X := G.toEnrichedFunctor.obj (op x)
      let Y := G.toEnrichedFunctor.obj (op y)
      let Z := G.toEnrichedFunctor.obj (op z)
      have hcomp := congrArg (fun k ↦ (MarkedSSet.sharpMapOverEquiv
          ((y ⟶[SSet.{u}] z) ⊗ (x ⟶[SSet.{u}] y)) Z X k).1.hom)
        (G.toEnrichedFunctor.map_comp (op z) (op y) (op x))
      have hpair : (G.toEnrichedFunctor.map (op z) (op y) ⊗ₘ G.toEnrichedFunctor.map (op y) (op x)) =
          lift (fst (op z ⟶[SSet.{u}] op y) (op y ⟶[SSet.{u}] op x) ≫ G.toEnrichedFunctor.map (op z) (op y))
            (snd (op z ⟶[SSet.{u}] op y) (op y ⟶[SSet.{u}] op x) ≫ G.toEnrichedFunctor.map (op y) (op x)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [sharpMapOverEquiv_parameter_local] at hcomp
      change ((β_ (y ⟶[SSet.{u}] z) (x ⟶[SSet.{u}] y)).hom ≫ eComp SSet.{u} x y z) ▷ _ ≫
          (ofEnrichedAction B G x z).hom =
        (MarkedSSet.sharpMapOverEquiv ((y ⟶[SSet.{u}] z) ⊗ (x ⟶[SSet.{u}] y)) Z X
          ((G.toEnrichedFunctor.map (op z) (op y) ⊗ₘ G.toEnrichedFunctor.map (op y) (op x)) ≫
            MarkedSSet.sharpMapOverComp Z Y X)).1.hom at hcomp
      rw [hpair, MarkedSSet.sharpMapOverEquiv_comp_families,
        sharpMapOverEquiv_parameter_local, sharpMapOverEquiv_parameter_local] at hcomp
      have hswap : (eComp SSet.{u} x y z ▷ Z.left.obj) ≫ (ofEnrichedAction B G x z).hom =
          (β_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z)).hom ▷ _ ≫
            (((β_ (y ⟶[SSet.{u}] z) (x ⟶[SSet.{u}] y)).hom ≫ eComp SSet.{u} x y z) ▷ _ ≫
              (ofEnrichedAction B G x z).hom) := by
        rw [← Category.assoc, ← comp_whiskerRight, ← Category.assoc, SymmetricCategory.symmetry,
          Category.id_comp]
      change (α_ _ _ _).inv ≫ (eComp SSet.{u} x y z ▷ _ ≫ (ofEnrichedAction B G x z).hom) =
        _ ◁ (ofEnrichedAction B G y z).hom ≫ (ofEnrichedAction B G x y).hom
      rw [hswap, hcomp]
      change (α_ _ _ _).inv ≫ (β_ _ _).hom ▷ _ ≫
        (lift (fst _ _) (fst _ _ ▷ _ ≫ (ofEnrichedAction B G y z).hom) ≫
          snd _ _ ▷ _ ≫ (ofEnrichedAction B G x y).hom) = _
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1)

private def ofEnrichedObj (G : EnrDiag B) : MarkedSimplicialPresheafDiagram B where
  diagram := ⟨ofEnrichedPresheaf B G⟩
  marked x := (G.toEnrichedFunctor.obj (op x)).left.marked
  const_mem x := (G.toEnrichedFunctor.obj (op x)).left.const_mem
  action_mem {x y} g {e} he := by
    rw [SimplicialPresheaf.translateSimplex_eq]
    have hact : (ofEnrichedPresheaf B G).action x y = (ofEnrichedAction B G x y).hom :=
      SimplicialPresheaf.ofAction_action _ _ _ _ x y
    rw [hact]
    let m : (Δ[1] : SSet.{u}) ⟶ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗
        (G.toEnrichedFunctor.obj (op y)).left).obj := lift g e
    have hm : m ∈ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗
        (G.toEnrichedFunctor.obj (op y)).left).marked := by
      refine ⟨trivial, ?_⟩
      change lift g e ≫ snd _ _ ∈ _
      rw [lift_snd]
      exact he
    exact (ofEnrichedAction B G x y).map_mem hm

private def ofEnrichedDiagramFunctor :
    EnrDiag B ⥤ MarkedSimplicialPresheafDiagram B where
  obj := ofEnrichedObj B
  map {F G} a :=
    { hom := SimplicialPresheaf.Transformation.ofAction
        (fun x ↦ (EnrichedFunctorCategory.component (V := SSet.{u}) (C := Bᵒᵖ) (A := A₀.{u}) a (op x)).left.hom)
        (fun x y ↦ by
          change (ofEnrichedPresheaf B F).action x y ≫ _ = _ ≫ (ofEnrichedPresheaf B G).action x y
          have hactF : (ofEnrichedPresheaf B F).action x y = (ofEnrichedAction B F x y).hom :=
            SimplicialPresheaf.ofAction_action _ _ _ _ x y
          have hactG : (ofEnrichedPresheaf B G).action x y = (ofEnrichedAction B G x y).hom :=
            SimplicialPresheaf.ofAction_action _ _ _ _ x y
          rw [hactF, hactG]
          have hnat := EnrichedFunctorCategory.component_naturality (V := SSet.{u}) (C := Bᵒᵖ)
            (A := A₀.{u}) a (op y) (op x)
          rw [sharpPoint_eHomWhiskerLeft, sharpPoint_eHomWhiskerRight] at hnat
          have h := congrArg (fun k ↦ (MarkedSSet.sharpMapOverEquiv _ _ _ k).1.hom) hnat
          rw [MarkedSSet.sharpMapOverEquiv_comp_postcomp,
            sharpMapOverEquiv_comp_precomp_local] at h
          exact h)
      map_mem := fun x e he ↦ by
        change e ≫ SimplicialPresheaf.Transformation.mapValue _ x ∈ _
        rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
        exact (EnrichedFunctorCategory.component (V := SSet.{u}) (C := Bᵒᵖ) (A := A₀.{u}) a (op x)).left.map_mem he }
  map_id F := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheaf.Transformation.mapValue _ x =
      SimplicialPresheafDiagram.component (𝟙 _) x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheafDiagram.component_id, EnrichedFunctorCategory.component_id]
    rfl
  map_comp f g := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheaf.Transformation.mapValue _ x =
      SimplicialPresheafDiagram.component (_ ≫ _) x
    rw [SimplicialPresheafDiagram.component_comp]
    change SimplicialPresheaf.Transformation.mapValue _ x =
      SimplicialPresheaf.Transformation.mapValue _ x ≫
      SimplicialPresheaf.Transformation.mapValue _ x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheaf.Transformation.mapValue_ofAction,
      EnrichedFunctorCategory.component_comp]
    rfl

private theorem toEnrichedDiagramFunctor_map_component
    {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G) (x : B) :
    EnrichedFunctorCategory.component ((toEnrichedDiagramFunctor B).map f) (op x) =
      MarkedSSet.overPointFunctor.map (MarkedSimplicialPresheafDiagram.component f x) := by
  dsimp only [toEnrichedDiagramFunctor]
  exact EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ (op x)

private theorem ofEnriched_toEnriched_action (F : MarkedSimplicialPresheafDiagram B) (x y : B) :
    (ofEnrichedPresheaf B ((toEnrichedDiagramFunctor B).obj F)).action x y =
      F.diagram.presheaf.action x y := by
  refine (SimplicialPresheaf.ofAction_action _ _ _ _ x y).trans ?_
  change (MarkedSSet.sharpMapOverEquiv (x ⟶[SSet.{u}] y)
    (MarkedSSet.overPointFunctor.obj (F.value y))
    (MarkedSSet.overPointFunctor.obj (F.value x))
    ((MarkedSSet.sharpMapOverEquiv (x ⟶[SSet.{u}] y)
      (MarkedSSet.overPointFunctor.obj (F.value y))
      (MarkedSSet.overPointFunctor.obj (F.value x))).symm
        ⟨F.action x y, MarkedSSet.isTerminalSharpPoint.hom_ext _ _⟩)).1.hom = _
  rw [Equiv.apply_symm_apply]
  rfl

private def markedPresheafDiagramUnitHom (F : MarkedSimplicialPresheafDiagram B) :
    F ⟶ (ofEnrichedDiagramFunctor B).obj ((toEnrichedDiagramFunctor B).obj F) where
  hom := SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
    change F.diagram.presheaf.action x y ≫ 𝟙 _ =
      _ ◁ 𝟙 _ ≫ (ofEnrichedPresheaf B ((toEnrichedDiagramFunctor B).obj F)).action x y
    rw [ofEnriched_toEnriched_action, Category.comp_id, whiskerLeft_id, Category.id_comp])
  map_mem := fun x e he ↦ by
    change e ≫ SimplicialPresheaf.Transformation.mapValue _ x ∈ _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, Category.comp_id]
    exact he

private def markedPresheafDiagramUnitInv (F : MarkedSimplicialPresheafDiagram B) :
    (ofEnrichedDiagramFunctor B).obj ((toEnrichedDiagramFunctor B).obj F) ⟶ F where
  hom := SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
    change (ofEnrichedPresheaf B ((toEnrichedDiagramFunctor B).obj F)).action x y ≫ 𝟙 _ =
      _ ◁ 𝟙 _ ≫ F.diagram.presheaf.action x y
    rw [ofEnriched_toEnriched_action, Category.comp_id, whiskerLeft_id, Category.id_comp])
  map_mem := fun x e he ↦ by
    change e ≫ SimplicialPresheaf.Transformation.mapValue _ x ∈ _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, Category.comp_id]
    exact he

private def markedPresheafDiagramUnitIso :
    𝟭 (MarkedSimplicialPresheafDiagram B) ≅
      toEnrichedDiagramFunctor B ⋙ ofEnrichedDiagramFunctor B :=
  NatIso.ofComponents
    (fun F ↦
      { hom := markedPresheafDiagramUnitHom B F
        inv := markedPresheafDiagramUnitInv B F
        hom_inv_id := by
          apply MarkedSimplicialPresheafDiagram.Hom.ext
          apply SimplicialPresheafDiagram.hom_ext
          intro x
          change SimplicialPresheafDiagram.component
            ((markedPresheafDiagramUnitHom B F).hom ≫ (markedPresheafDiagramUnitInv B F).hom) x =
            SimplicialPresheafDiagram.component (𝟙 F.diagram) x
          rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
          change SimplicialPresheaf.Transformation.mapValue (markedPresheafDiagramUnitHom B F).hom x ≫
            SimplicialPresheaf.Transformation.mapValue (markedPresheafDiagramUnitInv B F).hom x = 𝟙 _
          dsimp only [markedPresheafDiagramUnitHom, markedPresheafDiagramUnitInv]
          rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
            SimplicialPresheaf.Transformation.mapValue_ofAction, Category.id_comp]
          rfl
        inv_hom_id := by
          apply MarkedSimplicialPresheafDiagram.Hom.ext
          apply SimplicialPresheafDiagram.hom_ext
          intro x
          change SimplicialPresheafDiagram.component
            ((markedPresheafDiagramUnitInv B F).hom ≫ (markedPresheafDiagramUnitHom B F).hom) x =
            SimplicialPresheafDiagram.component (𝟙 _) x
          rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
          change SimplicialPresheaf.Transformation.mapValue (markedPresheafDiagramUnitInv B F).hom x ≫
            SimplicialPresheaf.Transformation.mapValue (markedPresheafDiagramUnitHom B F).hom x = 𝟙 _
          dsimp only [markedPresheafDiagramUnitHom, markedPresheafDiagramUnitInv]
          rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
            SimplicialPresheaf.Transformation.mapValue_ofAction, Category.id_comp]
          rfl })
    (fun {F G} f ↦ by
      apply MarkedSimplicialPresheafDiagram.Hom.ext
      apply SimplicialPresheafDiagram.hom_ext
      intro x
      change SimplicialPresheafDiagram.component (f.hom ≫ (markedPresheafDiagramUnitHom B G).hom) x =
        SimplicialPresheafDiagram.component
          ((markedPresheafDiagramUnitHom B F).hom ≫
            ((ofEnrichedDiagramFunctor B).map ((toEnrichedDiagramFunctor B).map f)).hom) x
      rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
      have h1 : SimplicialPresheafDiagram.component (markedPresheafDiagramUnitHom B G).hom x = 𝟙 _ :=
        SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
      have h2 : SimplicialPresheafDiagram.component (markedPresheafDiagramUnitHom B F).hom x = 𝟙 _ :=
        SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
      have h3 : SimplicialPresheafDiagram.component
          ((ofEnrichedDiagramFunctor B).map ((toEnrichedDiagramFunctor B).map f)).hom x =
          SimplicialPresheafDiagram.component f.hom x := by
        refine (SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x).trans ?_
        rw [toEnrichedDiagramFunctor_map_component]
        exact MarkedSimplicialPresheafDiagram.component_hom f x
      rw [h1, h2, h3, Category.comp_id, Category.id_comp])

private theorem toEnriched_ofEnriched_action (G : EnrDiag B) (x y : Bᵒᵖ) :
    (MarkedSSet.sharpMapOverEquiv (y.unop ⟶[SSet.{u}] x.unop)
      (MarkedSSet.overPointFunctor.obj ((ofEnrichedObj B G).value x.unop))
      (MarkedSSet.overPointFunctor.obj ((ofEnrichedObj B G).value y.unop))
      ((toEnrichedFunctor B (ofEnrichedObj B G)).map x y)).1.hom =
    (ofEnrichedAction B G y.unop x.unop).hom := by
  let e := MarkedSSet.sharpMapOverEquiv (y.unop ⟶[SSet.{u}] x.unop)
    (MarkedSSet.overPointFunctor.obj ((ofEnrichedObj B G).value x.unop))
    (MarkedSSet.overPointFunctor.obj ((ofEnrichedObj B G).value y.unop))
  have h1 : (e ((toEnrichedFunctor B (ofEnrichedObj B G)).map x y)).1 =
      (ofEnrichedObj B G).action y.unop x.unop :=
    congrArg Subtype.val (e.apply_symm_apply
      ⟨(ofEnrichedObj B G).action y.unop x.unop, MarkedSSet.isTerminalSharpPoint.hom_ext _ _⟩)
  have h2 : ((ofEnrichedObj B G).action y.unop x.unop).hom =
      (ofEnrichedPresheaf B G).action y.unop x.unop := rfl
  exact (congrArg MarkedSSet.Hom.hom h1).trans (h2.trans (SimplicialPresheaf.ofAction_action _ _ _ _ y.unop x.unop))

private def counitObjIso (G : EnrDiag B) (x : Bᵒᵖ) :
    ((toEnrichedDiagramFunctor B).obj ((ofEnrichedDiagramFunctor B).obj G)).toEnrichedFunctor.obj x ≅
      G.toEnrichedFunctor.obj x :=
  Over.isoMk (Iso.refl _) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)

private def markedPresheafDiagramCounitHom (G : EnrDiag B) :
    (toEnrichedDiagramFunctor B).obj ((ofEnrichedDiagramFunctor B).obj G) ⟶ G :=
  EnrichedFunctorCategory.homOfOrdinaryComponents (fun x ↦ (counitObjIso B G x).hom) (fun x y ↦ by
    rw [sharpPoint_eHomWhiskerLeft, sharpPoint_eHomWhiskerRight]
    let Fx := ((toEnrichedDiagramFunctor B).obj ((ofEnrichedDiagramFunctor B).obj G)).toEnrichedFunctor.obj x
    let Gy := G.toEnrichedFunctor.obj y
    apply (MarkedSSet.sharpMapOverEquiv (y.unop ⟶[SSet.{u}] x.unop) Fx Gy).injective
    apply Subtype.ext
    rw [MarkedSSet.sharpMapOverEquiv_comp_postcomp,
      sharpMapOverEquiv_comp_precomp_local]
    apply MarkedSSet.hom_ext
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.whiskerLeft_hom]
    have hL := toEnriched_ofEnriched_action B G x y
    change _ ≫ 𝟙 _ = (_ ◁ 𝟙 _) ≫ (ofEnrichedAction B G y.unop x.unop).hom
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
    exact hL)

private def markedPresheafDiagramCounitInv (G : EnrDiag B) :
    G ⟶ (toEnrichedDiagramFunctor B).obj ((ofEnrichedDiagramFunctor B).obj G) :=
  EnrichedFunctorCategory.homOfOrdinaryComponents (fun x ↦ (counitObjIso B G x).inv) (fun x y ↦ by
    rw [sharpPoint_eHomWhiskerLeft, sharpPoint_eHomWhiskerRight]
    let Gx := G.toEnrichedFunctor.obj x
    let Fy := ((toEnrichedDiagramFunctor B).obj ((ofEnrichedDiagramFunctor B).obj G)).toEnrichedFunctor.obj y
    apply (MarkedSSet.sharpMapOverEquiv (y.unop ⟶[SSet.{u}] x.unop) Gx Fy).injective
    apply Subtype.ext
    rw [MarkedSSet.sharpMapOverEquiv_comp_postcomp,
      sharpMapOverEquiv_comp_precomp_local]
    apply MarkedSSet.hom_ext
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.whiskerLeft_hom]
    have hR := toEnriched_ofEnriched_action B G x y
    change (ofEnrichedAction B G y.unop x.unop).hom ≫ 𝟙 _ = (_ ◁ 𝟙 _) ≫ _
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
    exact hR.symm)

private def markedPresheafDiagramCounitIso :
    ofEnrichedDiagramFunctor B ⋙ toEnrichedDiagramFunctor B ≅ 𝟭 (EnrDiag B) :=
  NatIso.ofComponents
    (fun G ↦
      { hom := markedPresheafDiagramCounitHom B G
        inv := markedPresheafDiagramCounitInv B G
        hom_inv_id := by
          apply EnrichedFunctorCategory.ordinaryComponent_ext
          intro x
          rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_id]
          dsimp only [markedPresheafDiagramCounitHom, markedPresheafDiagramCounitInv]
          rw [EnrichedFunctorCategory.component_homOfOrdinaryComponents,
            EnrichedFunctorCategory.component_homOfOrdinaryComponents]
          exact (counitObjIso B G x).hom_inv_id
        inv_hom_id := by
          apply EnrichedFunctorCategory.ordinaryComponent_ext
          intro x
          rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_id]
          dsimp only [markedPresheafDiagramCounitHom, markedPresheafDiagramCounitInv]
          rw [EnrichedFunctorCategory.component_homOfOrdinaryComponents,
            EnrichedFunctorCategory.component_homOfOrdinaryComponents]
          exact (counitObjIso B G x).inv_hom_id })
    (fun {F G} f ↦ by
      apply EnrichedFunctorCategory.ordinaryComponent_ext
      intro x
      rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_comp]
      dsimp only [markedPresheafDiagramCounitHom]
      rw [EnrichedFunctorCategory.component_homOfOrdinaryComponents,
        EnrichedFunctorCategory.component_homOfOrdinaryComponents]
      apply Over.OverMorphism.ext
      apply MarkedSSet.hom_ext
      have hL : (EnrichedFunctorCategory.component
          ((toEnrichedDiagramFunctor B).map ((ofEnrichedDiagramFunctor B).map f)) x).left.hom =
          (EnrichedFunctorCategory.component f x).left.hom := by
        rw [← op_unop x, toEnrichedDiagramFunctor_map_component]
        change (MarkedSimplicialPresheafDiagram.component ((ofEnrichedDiagramFunctor B).map f) x.unop).hom = _
        rw [MarkedSimplicialPresheafDiagram.component_hom]
        exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x.unop
      change (EnrichedFunctorCategory.component
          ((toEnrichedDiagramFunctor B).map ((ofEnrichedDiagramFunctor B).map f)) x).left.hom ≫ 𝟙 _ =
        𝟙 _ ≫ (EnrichedFunctorCategory.component f x).left.hom
      rw [hL, Category.comp_id, Category.id_comp])

private def markedPresheafDiagramEquivalence :
    MarkedSimplicialPresheafDiagram B ≌ EnrDiag B :=
  CategoryTheory.Equivalence.mk (toEnrichedDiagramFunctor B) (ofEnrichedDiagramFunctor B)
    (markedPresheafDiagramUnitIso B) (markedPresheafDiagramCounitIso B)

end DiagramEquivalence

/-! ## Projective model category structure on `MarkedSimplicialPresheafDiagram B` -/

namespace MarkedSimplicialPresheafDiagram

/-- Every `MarkedSimplicialPresheafDiagram B` admits the projective model category structure
with objectwise Cartesian equivalences and objectwise absolute Cartesian fibrations. -/
theorem exists_projectiveModelCategory (B : SmallSimplicialCategory.{u}) :
    ∃ M : ModelCategory (MarkedSimplicialPresheafDiagram B), letI := M
      HomotopicalAlgebra.cofibrations (MarkedSimplicialPresheafDiagram B) =
        projectiveCofibrations B ∧
      weakEquivalences (MarkedSimplicialPresheafDiagram B) =
        objectwiseCartesianEquivalences B ∧
      fibrations (MarkedSimplicialPresheafDiagram B) =
        projectiveFibrations B ∧
      (∀ F : MarkedSimplicialPresheafDiagram B, IsFibrant F ↔ F.IsProjectivelyFibrant) := by
  obtain ⟨MA, _, hAC, hAW, hAF, J, hJsmall, hJ⟩ := MarkedSSet.exists_cartesianModelCategory P₀.{u}
  let : ModelCategory A₀.{u} := MA
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  let : IsLocallyPresentable.{u} A₀.{u} :=
    MarkedSSet.isLocallyPresentable_over (MarkedSSet.sharp.obj P₀.{u})
  let I := MarkedSSet.sliceCofibrationGenerators P₀.{u}
  have hI : I.rlp = trivialFibrations A₀.{u} := by
    rw [← cofibrations_rlp, hAC, ← MarkedSSet.weakSaturation_sliceCofibrationGenerators P₀.{u},
      rlp_weakSaturation]
  have hJ' : J.rlp = fibrations A₀.{u} := by
    rw [← rlp_weakSaturation, ← hJ, trivialCofibrations_rlp]
  have hV : ∀ K : SSet.{u}, IsCofibrant K := fun K ↦ by
    rw [isCofibrant_iff, cofibration_iff]
    exact inferInstanceAs (Mono (initial.to K))
  obtain ⟨MD, hDloc, hDC, hDW, hDF, _, _⟩ :=
    EnrichedFunctorCategory.exists_projectiveEnrichedDiagramModel
      (V := SSet.{u}) (C := Bᵒᵖ) (A := A₀.{u})
      sharpPointTensors.{u} sharpPointCotensors.{u} hV
      (sharpPointTensors_isModelCompatible hAC hAW) I J hI hJ'
  let : ModelCategory (EnrDiag B) := MD
  let E := markedPresheafDiagramEquivalence B
  let : E.functor.IsEquivalence := E.isEquivalence_functor
  let : HasFiniteLimits (MarkedSimplicialPresheafDiagram B) :=
    ⟨fun J _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence E.functor⟩
  let : HasFiniteColimits (MarkedSimplicialPresheafDiagram B) :=
    ⟨fun J _ _ ↦ Adjunction.hasColimitsOfShape_of_equivalence E.functor⟩
  let M := modelCategoryInverseImageEquivalence E.functor
  let : ModelCategory (MarkedSimplicialPresheafDiagram B) := M
  have hComp {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G) (x : B) :
      EnrichedFunctorCategory.component (E.functor.map f) (op x) =
        MarkedSSet.overPointFunctor.map (component f x) :=
    toEnrichedDiagramFunctor_map_component B f x
  have hW : weakEquivalences (MarkedSimplicialPresheafDiagram B) =
      objectwiseCartesianEquivalences B := by
    ext F G f
    change weakEquivalences (EnrDiag B) (E.functor.map f) ↔
      ∀ x : B, MarkedSSet.absoluteCartesianEquivalences (component f x)
    rw [hDW]
    constructor
    · intro hf x
      have hx := hf (op x)
      rw [hComp, hAW] at hx
      exact hx
    · intro hf x
      rw [← op_unop x, hComp, hAW]
      exact hf x.unop
  have hF : fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B := by
    ext F G f
    change fibrations (EnrDiag B) (E.functor.map f) ↔
      ∀ x : B, (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp
        (component f x)
    rw [hDF]
    have hFiber (x : B) :
        fibrations A₀.{u} (MarkedSSet.overPointFunctor.map (component f x)) ↔
          (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp
            (component f x) := by
      rw [hAF]
      let : MarkedSSet.overPointFunctor.{u}.IsEquivalence := MarkedSSet.overPointFunctor_isEquivalence
      constructor
      · intro hp A C i hi
        exact (Functor.hasLiftingProperty_iff_of_isEquivalence MarkedSSet.overPointFunctor i
          (component f x)).1 (hp (MarkedSSet.overPointFunctor.map i) ⟨hi.2, hi.1⟩)
      · intro hp A C i hi
        let inv := MarkedSSet.overPointFunctor.asEquivalence.inverse
        let counit := MarkedSSet.overPointFunctor.asEquivalence.counitIso
        let e : Arrow.mk (MarkedSSet.overPointFunctor.map (inv.map i)) ≅ Arrow.mk i :=
          Arrow.isoMk (counit.app A) (counit.app C) (counit.hom.naturality i).symm
        apply (HasLiftingProperty.iff_of_arrow_iso_left e _).1
        apply (Functor.hasLiftingProperty_iff_of_isEquivalence MarkedSSet.overPointFunctor _ _).2
        apply hp
        refine ⟨?_, ?_⟩
        · change MarkedSSet.cartesianEquivalences P₀.{u} (MarkedSSet.overPointFunctor.map (inv.map i))
          exact hAW ▸ ((weakEquivalences A₀.{u}).arrow_mk_iso_iff e).2 (hAW.symm ▸ hi.2)
        · change MarkedSSet.cofibrationsOver P₀.{u} (MarkedSSet.overPointFunctor.map (inv.map i))
          exact hAC ▸ ((HomotopicalAlgebra.cofibrations A₀.{u}).arrow_mk_iso_iff e).2 (hAC.symm ▸ hi.1)
    constructor
    · intro hf x
      have hx := hf (op x)
      rw [hComp] at hx
      exact (hFiber x).1 hx
    · intro hf x
      rw [← op_unop x, hComp]
      exact (hFiber x.unop).2 (hf x.unop)
  have hC : HomotopicalAlgebra.cofibrations (MarkedSimplicialPresheafDiagram B) =
      projectiveCofibrations B := by
    rw [← trivialFibrations_llp]
    congr 1
    ext F G f
    change (fibrations (MarkedSimplicialPresheafDiagram B) f ∧
        weakEquivalences (MarkedSimplicialPresheafDiagram B) f) ↔
      projectiveTrivialFibrations B f
    rw [hF, hW]
    obtain ⟨MM, hMC, hMW, hMF, _, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
    let : ModelCategory MarkedSSet.{u} := MM
    have hPoint (x : B) :
        ((MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp (component f x) ∧
          MarkedSSet.absoluteCartesianEquivalences (component f x)) ↔
          MarkedSSet.cofibrations.rlp (component f x) := by
      have hcomm : (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations) =
          (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences) := inf_comm _ _
      rw [hcomm, ← hMF, ← hMW, ← hMC]
      change trivialFibrations MarkedSSet.{u} (component f x) ↔
        (HomotopicalAlgebra.cofibrations MarkedSSet.{u}).rlp (component f x)
      rw [cofibrations_rlp]
    exact ⟨fun ⟨hf, hw⟩ x ↦ (hPoint x).1 ⟨hf x, hw x⟩,
      fun h ↦ ⟨fun x ↦ ((hPoint x).2 (h x)).1, fun x ↦ ((hPoint x).2 (h x)).2⟩⟩
  refine ⟨M, hC, hW, hF, fun F ↦ ?_⟩
  rw [isFibrant_iff, fibration_iff, hF, isProjectivelyFibrant_iff_projectiveFibration]
  let e : Arrow.mk (terminal.from F) ≅ Arrow.mk (toTerminalDiagram F) :=
    Arrow.isoMk (Iso.refl F) (terminalIsTerminal.uniqueUpToIso (isTerminalDiagram B))
      ((isTerminalDiagram B).hom_ext _ _)
  exact (hF ▸ (fibrations (MarkedSimplicialPresheafDiagram B)).arrow_mk_iso_iff e)

end MarkedSimplicialPresheafDiagram

end

end HigherToposTheory
