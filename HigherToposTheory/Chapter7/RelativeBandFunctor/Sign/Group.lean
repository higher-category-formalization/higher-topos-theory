module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.LocalSystem
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.DiscreteSlice
import all HigherToposTheory.Chapter6.KanSliceBaseChange
import all HigherToposTheory.Chapter1.WeakExponentialMappingPullback
import HigherToposTheory.Chapter1.CoherentRealizationUniverseLift
import all HigherToposTheory.Chapter6.SimplicialSliceAdjoints
import HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedWeakExponential

/-!
# The fiberwise group operations and descent through a fully faithful inclusion
-/

section
open CategoryTheory Limits MonoidalCategory Opposite SSet HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.SimplicialSliceAdjoints
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial SSet.modelCategoryQuillen SimplicialUnstraightening
open HigherToposTheory.KanSliceBaseChange HigherToposTheory.SplitUniverseQuillen
namespace SignObstruction
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open SignLocalSystem
set_option quotPrecheck false
local notation "S" => CategoryTheory.nerve Base
local notation "D" => lifted.{0,1} (KanSlice S)
local notation "U" => SSet.uliftFunctor.{1,0}

private def strictMap {X Y : Over S} (f : X ⟶ Y) (Z : Over S) :
    sliceEnrichedMapping Z X ⟶ sliceEnrichedMapping Z Y where
  app _ := ↾fun a => ⟨a.val ≫ f.left, by rw [Category.assoc, Over.w, a.property]⟩
  naturality := by
    intro i j g
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext (Category.assoc (Z.left ◁ stdSimplex.map g.unop) a.val f.left)

private theorem pairIso {P X Y : Over S} (p : P ⟶ X) (q : P ⟶ Y)
    (t : IsLimit (BinaryFan.mk p q)) (Z : Over S) :
    IsIso (CartesianMonoidalCategory.lift (strictMap p Z) (strictMap q Z)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro d
  apply (isIso_iff_bijective _).2
  let K := stdSimplex.obj d.unop
  let e := fun A : Over S => (sliceSimplicialTensorHomEquiv Z A K).symm
  constructor
  · intro a b h
    apply (e P).injective
    apply BinaryFan.IsLimit.hom_ext t
    · exact Over.OverMorphism.ext (congrArg Subtype.val (congrArg Prod.fst h))
    · exact Over.OverMorphism.ext (congrArg Subtype.val (congrArg Prod.snd h))
  · rintro ⟨a,b⟩
    let m := BinaryFan.IsLimit.lift t (e X a) (e Y b)
    refine ⟨(sliceSimplicialTensorHomEquiv Z P K) m, Prod.ext ?_ ?_⟩
    · exact Subtype.ext (congrArg (fun f => f.left) (BinaryFan.IsLimit.lift_fst t (e X a) (e Y b)))
    · exact Subtype.ext (congrArg (fun f => f.left) (BinaryFan.IsLimit.lift_snd t (e X a) (e Y b)))

private def cls {X Y : KanSlice S} (f : X.val ⟶ Y.val) :
    of (C := D) X ⟶ of (C := D) Y :=
  homMk (C := D) (x := X) (y := Y) (ULift.up (constantFamily f))

private theorem comp_cls (X Y Z : KanSlice S) (f : X.val ⟶ Y.val)
    (a : ((U).obj (sliceEnrichedMapping Z.val X.val)) _⦋0⦌) :
    homMk (C := D) (x := Z) (y := X) a ≫ cls (X := X) (Y := Y) f =
      homMk (C := D) (x := Z) (y := Y) (((U).map (strictMap f Z.val)).app _ a) := by
  unfold cls
  rw [homMk_comp]
  apply congrArg (homMk (C := D) (x := Z) (y := Y))
  change ((Functor.LaxMonoidal.μ U _ _ ≫ (U).map (eComp SSet.{0} Z X Y)).app (op ⦋0⦌) (a, ULift.up (constantFamily f))) = _
  rw [uliftFunctor_transport_comp_app]
  apply ULift.ext
  apply Subtype.ext
  change (SliceParameterizedMap.comp a.down (constantFamily f)).val = a.down.val ≫ f.left
  simp only [SliceParameterizedMap.comp, constantFamily, CartesianMonoidalCategory.lift_fst_assoc]

private theorem componentProduct (P X Y : KanSlice S) (p : P.val ⟶ X.val) (q : P.val ⟶ Y.val)
    (t : IsLimit (BinaryFan.mk p q)) :
    Nonempty (IsLimit (BinaryFan.mk (cls (X := P) (Y := X) p) (cls (X := P) (Y := Y) q))) := by
  let f := cls (X := P) (Y := X) p
  let g := cls (X := P) (Y := Y) q
  have hb (Z : KanSlice S) : Function.Bijective (fun a : of (C := D) Z ⟶ of (C := D) P =>
      (a ≫ f, a ≫ g)) := by
    let u := (U).map (strictMap p Z.val)
    let v := (U).map (strictMap q Z.val)
    let m := CartesianMonoidalCategory.lift u v
    have : IsIso m := by
      have := pairIso p q t Z.val
      have : IsIso (m ≫ Functor.LaxMonoidal.μ U _ _) := by
        unfold m u v
        rw [Functor.Monoidal.lift_μ]
        infer_instance
      exact IsIso.of_isIso_comp_right m (Functor.LaxMonoidal.μ U _ _)
    have he : (fun a : of (C := D) Z ⟶ of (C := D) P => (a ≫ f, a ≫ g)) =
        (π₀ProdEquiv _ _) ∘ (π₀Functor.map m) := by
      funext a
      obtain ⟨b,rfl⟩ := homMk_surjective (C := D) Z P a
      change _ = π₀ProdEquiv _ _ (π₀.mk (m.app _ b))
      rw [π₀ProdEquiv_mk]
      exact Prod.ext (comp_cls P X Z p b) (comp_cls P Y Z q b)
    rw [he]
    exact (π₀ProdEquiv _ _).bijective.comp ((isIso_iff_bijective _).1 inferInstance)
  let l := fun s : BinaryFan (of (C := D) X) (of (C := D) Y) =>
    ((hb s.pt).surjective (s.fst, s.snd)).choose
  have hl (s : BinaryFan (of (C := D) X) (of (C := D) Y)) :
      (l s ≫ f, l s ≫ g) = (s.fst,s.snd) := ((hb s.pt).surjective _).choose_spec
  exact ⟨BinaryFan.isLimitMk l (fun s => congrArg Prod.fst (hl s))
    (fun s => congrArg Prod.snd (hl s))
    (fun s _ h k => (hb s.pt).injective ((Prod.ext h k).trans (hl s).symm))⟩

open HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.BifibrantSliceNerve KanAmbientComparison HigherToposTheory.RealizationConnectivity
attribute [local instance 2000] sliceChartSelfEnrichment
attribute [local instance] kanQuillenModelCategory liftedModelCategory
local instance : (CategoryTheory.nerve Total).KanComplex := kanComplex_nerve_of_isGroupoid _
local instance : (S).KanComplex := kanComplex_nerve_of_isGroupoid _
local notation "N" => KanSliceBaseChange.nerve S
local notation "T" => sliceAt spaces.{0} (spaces.ofKan (KanCat.of S))

private def nerveEquiv : ComponentCategory.{1} D ≌ (N).HomotopyCategory := by
  let C := lifted.{0,1} (KanSlice S)
  let ε := coherentRealizationAdjunction.counit.app C
  have : (componentFunctor ε).IsEquivalence :=
    (SimplicialComponents.isEquivalence_iff _).2
      ⟨fun a b ↦ (isIso_iff_bijective (SSet.π₀Functor.map (ε.map a b))).1
        (simplicialGeometricWeakEquivalences_invertedBy_components _
          ((JoyalBergner.derivedCounit_weakEquivalence C).1 a b)),
        (JoyalBergner.derivedCounit_weakEquivalence C).2⟩
  exact (componentFunctor ε).asEquivalence.symm.trans
    (Cat.equivOfIso (coherentRealizationComponentsIso.app N))

private def nerveObj (X : KanSlice S) :
    nerveEquiv.functor.obj (of (C := D) X) ≅
      HomotopyCategory.mk ((coherentNerveVertexEquiv D).symm X) := by
  let x := (coherentNerveVertexEquiv D).symm X
  let ε := coherentRealizationAdjunction.counit.app D
  have hx : ε.obj (coherentRealizationObjectsIso.inv.app (N) x) = X := by
    exact (coherentNerveVertexEquiv_apply x).symm.trans ((coherentNerveVertexEquiv D).apply_symm_apply X)
  let y := of.{1} (C := coherentRealization.obj (N)) (coherentRealizationObjectsIso.inv.app (N) x)
  have hy : nerveEquiv.inverse.obj (HomotopyCategory.mk x) = of (C := D) X := by
    change (componentFunctor ε).obj ((coherentRealizationComponentsIso.inv.app N).toFunctor.obj
      (HomotopyCategory.mk x)) = _
    rw [← coherentRealizationComponentsIso_vertex x]
    have eq := congrArg Cat.Hom.toFunctor (coherentRealizationComponentsIso.app N).hom_inv_id
    have e := congrArg (fun F => F.obj y) eq
    exact (congrArg (componentFunctor ε).obj e).trans (congrArg (of (C := D)) hx)
  exact nerveEquiv.functor.mapIso (eqToIso hy.symm) ≪≫ nerveEquiv.counitIso.app _

private def chart (a : (N) ⟶ (T)) (ha : categoricalEquivalences a) :
    ComponentCategory.{1} D ≌ (T).HomotopyCategory := by
  let : (T).Quasicategory := quasicategory_simplicialOvercategory _
  have : (mapHomotopyCategory a).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ ha).isEquivalence_mapHomotopyCategory
  exact nerveEquiv.trans (mapHomotopyCategory a).asEquivalence

private theorem comparisonProduct (a : (N) ⟶ (T)) (ha : categoricalEquivalences a)
    (P X Y : KanSlice S) (p : P.val ⟶ X.val) (q : P.val ⟶ Y.val)
    (t : IsLimit (BinaryFan.mk p q)) :
    Nonempty (IsLimit (BinaryFan.mk
      ((chart a ha).functor.map (cls (X := P) (Y := X) p))
      ((chart a ha).functor.map (cls (X := P) (Y := Y) q)))) :=
  ⟨mapIsLimitOfPreservesOfIsLimit (chart a ha).functor _ _ (componentProduct P X Y p q t).some⟩

private abbrev Fib := ObjectProperty.FullSubcategory (fun X : Over S => Fibration X.hom)
private abbrev kan (X : Fib) : KanSlice S := ⟨X.obj, X.property⟩

private def toComponents : Fib ⥤ ComponentCategory.{1} D where
  obj X := of (C := D) (kan X)
  map {X Y} f := cls (X := kan X) (Y := kan Y) f.hom
  map_id X := by
    change cls (X := kan X) (Y := kan X) (𝟙 X.obj) = 𝟙 _
    rw [← homMk_id (C := D) (kan X)]
    unfold cls
    apply congrArg (homMk (C := D) (x := kan X) (y := kan X))
    apply ULift.ext
    apply Subtype.ext
    change CartesianMonoidalCategory.fst X.obj.left Δ[0] ≫ 𝟙 _ =
      CartesianMonoidalCategory.fst _ _
    exact Category.comp_id _
  map_comp {X Y Z} f g := by
    change cls (X := kan X) (Y := kan Z) (f.hom ≫ g.hom) =
      cls (X := kan X) (Y := kan Y) f.hom ≫ cls (X := kan Y) (Y := kan Z) g.hom
    unfold cls
    rw [homMk_comp]
    apply congrArg (homMk (C := D) (x := kan X) (y := kan Z))
    symm
    change ((Functor.LaxMonoidal.μ U _ _ ≫ (U).map (eComp SSet.{0} (kan X) (kan Y) (kan Z))).app
      (op ⦋0⦌) (ULift.up (constantFamily f.hom), ULift.up (constantFamily g.hom))) = _
    rw [uliftFunctor_transport_comp_app]
    exact congrArg ULift.up (constantFamily_comp f.hom g.hom)

private def prodFib (X Y : Fib) : Fib := by
  have : Fibration X.obj.hom := X.property
  have : Fibration Y.obj.hom := Y.property
  have := slice_isFibrant_of_fibration X.obj
  have := slice_isFibrant_of_fibration Y.obj
  have := product_fibrant X.obj Y.obj
  exact ⟨X.obj ⨯ Y.obj, fibration_of_slice_isFibrant _⟩

private def comparison (a : (N) ⟶ (T)) (ha : categoricalEquivalences a) :
    Fib ⥤ (T).HomotopyCategory := toComponents ⋙ (chart a ha).functor

private def π₁ (X Y : Fib) : prodFib X Y ⟶ X :=
  ObjectProperty.homMk (prod.fst : X.obj ⨯ Y.obj ⟶ X.obj)
private def π₂ (X Y : Fib) : prodFib X Y ⟶ Y :=
  ObjectProperty.homMk (prod.snd : X.obj ⨯ Y.obj ⟶ Y.obj)

private theorem preservesPair (a : (N) ⟶ (T)) (ha : categoricalEquivalences a) (X Y : Fib) :
    PreservesLimit (pair X Y) (comparison a ha) := by
  let t : IsLimit (BinaryFan.mk (π₁ X Y) (π₂ X Y)) :=
    BinaryFan.isLimitMk (fun s => ObjectProperty.homMk (prod.lift s.fst.hom s.snd.hom))
      (fun s => ObjectProperty.hom_ext _ (prod.lift_fst _ _))
      (fun s => ObjectProperty.hom_ext _ (prod.lift_snd _ _))
      (fun s m h k => by
        apply ObjectProperty.hom_ext
        apply prod.hom_ext
        · exact (congrArg (fun f => f.hom) h).trans (prod.lift_fst _ _).symm
        · exact (congrArg (fun f => f.hom) k).trans (prod.lift_snd _ _).symm)
  apply preservesLimit_of_preserves_limit_cone t
  refine (isLimitMapConeBinaryFanEquiv (comparison a ha) (π₁ X Y) (π₂ X Y)).symm ?_
  exact (comparisonProduct a ha (kan (prodFib X Y)) (kan X) (kan Y)
    _ _ (prodIsProd X.obj Y.obj)).some

private theorem comparison_preserves_binary (a : (N) ⟶ (T)) (ha : categoricalEquivalences a) :
    PreservesLimitsOfShape (Discrete WalkingPair) (comparison a ha) where
  preservesLimit {K} := by
    have := preservesPair a ha (K.obj ⟨WalkingPair.left⟩) (K.obj ⟨WalkingPair.right⟩)
    apply preservesLimit_of_iso_diagram (comparison a ha) (diagramIsoPair K).symm

open SignLocalSystem.SignAdd
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory CategoryTheory.Over.braidedCategory
local instance : (T).Quasicategory := quasicategory_simplicialOvercategory _

private def signFib : Fib := ⟨SignAdd.E, signFibration⟩
private def signSquare : Fib := by
  have := signFibration
  change Fibration SignAdd.E.hom at this
  have : Fibration (pullback.fst SignAdd.E.hom SignAdd.E.hom) :=
    (fibration_iff _).2 ((fibrations SSet.{0}).of_isPullback (IsPullback.of_hasPullback SignAdd.E.hom SignAdd.E.hom).flip (mem_fibrations _))
  refine ⟨SignAdd.E ⊗ SignAdd.E, ?_⟩
  rw [Over.tensorObj_hom]
  infer_instance

private def signFst : signSquare ⟶ signFib :=
  ObjectProperty.homMk (CartesianMonoidalCategory.fst SignAdd.E SignAdd.E)
private def signSnd : signSquare ⟶ signFib :=
  ObjectProperty.homMk (CartesianMonoidalCategory.snd SignAdd.E SignAdd.E)
private def signMul : signSquare ⟶ signFib := by
  letI := strictGroup
  exact ObjectProperty.homMk (MonObj.mul (X := SignAdd.E))

private def signDisc : discreteObjectsCategory (T) :=
  HomotopyCategory.mk (X := (truncatedObjects 0 (T) : SSet.{1}))
    ⟨overcategoryVertex (spacesEdge (nerveMap proj)), (mem_fullSubcategory_obj_zero _ _).2 signSlice⟩

private theorem signProducts :
    ∃ (a : (N) ⟶ (T)) (ha : categoricalEquivalences a),
      PreservesLimitsOfShape (Discrete WalkingPair) (comparison a ha) ∧
      Nonempty ((comparison a ha).obj signFib ≅ (discreteObjectsInclusion (T)).obj signDisc) ∧
      Nonempty (IsLimit (BinaryFan.mk ((comparison a ha).map signFst)
        ((comparison a ha).map signSnd))) := by
  let hY := kanBifibrant (S)
  obtain ⟨a, ha, hk⟩ := exists_kanOriginalEndpoint hY (p1_point hY)
  refine ⟨a, ha, comparison_preserves_binary a ha, ?_, ?_⟩
  · let f := nerveMap proj
    have : Fibration f := signFibration
    let b := fromStrictSliceObject hY (SpacesSliceMapping.kanSliceObj f)
    have hb' : originalArrow b = Over.mk f := originalArrow_ofOriginalArrow _ _
    have hb : strictSliceObject hY b = SpacesSliceMapping.kanSliceObj f :=
      Subtype.ext (originalArrow_ofOriginalArrow _ _)
    let : ((originalArrow b).left).KanComplex := by
      rw [hb']
      exact kanComplex_nerve_of_isGroupoid Total
    let : (simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of (S))) :
        (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have h1 := nonempty_iso_app_of_areHomotopic hk
      ((coherentNerveVertexEquiv (comparisonSource SSet.{0} (S) hY)).symm b)
    rw [HigherToposTheory.comparison_vertex] at h1
    have h2 : (simplicialNerveFunctor.map (strictSliceChart hY) ≫ a).app (op ⦋0⦌)
        ((coherentNerveVertexEquiv (comparisonSource SSet.{0} (S) hY)).symm b) =
        a.app (op ⦋0⦌) ((coherentNerveVertexEquiv (SplitUniverseQuillen.lifted.{0, 1}
          (KanSliceBaseChange.KanSlice (S)))).symm
          (SpacesSliceMapping.kanSliceObj f)) := by
      change a.app _ ((simplicialNerveFunctor.map (strictSliceChart hY)).app _
        ((coherentNerveVertexEquiv (comparisonSource SSet.{0} (S) hY)).symm b)) = _
      rw [nerveMap_vertex_of_object]
      change a.app _ ((coherentNerveVertexEquiv _).symm (strictSliceObject hY b)) = _
      rw [hb]
    rw [h2, overcategoryVertex_spacesEdge_congr f hb'] at h1
    obtain ⟨e⟩ := h1
    exact ⟨(mapHomotopyCategory a).mapIso (nerveObj (kan signFib)) ≪≫ e⟩
  · exact comparisonProduct a ha (kan signSquare) (kan signFib) (kan signFib) _ _
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct SignAdd.E SignAdd.E)

/-- The multiplication on the product chosen for RelativeBand, with its two
projection equations and the comparison to the strict sign operation. -/
private theorem signDiscreteMul (hX : IsInfinityTopos.{0,1} spaces.{0}) :
    letI := discSliceCart hX (spaces.ofKan (KanCat.of (S)))
    let I := discreteObjectsInclusion (T)
    ∃ (a : (N) ⟶ (T)) (ha : categoricalEquivalences a)
      (i : (comparison a ha).obj signFib ≅ I.obj signDisc)
      (j : I.obj (signDisc ⊗ signDisc) ⟶ (comparison a ha).obj signSquare)
      (m : signDisc ⊗ signDisc ⟶ signDisc),
      PreservesLimitsOfShape (Discrete WalkingPair) (comparison a ha) ∧
      j ≫ (comparison a ha).map signFst = I.map (CartesianMonoidalCategory.fst _ _) ≫ i.inv ∧
      j ≫ (comparison a ha).map signSnd = I.map (CartesianMonoidalCategory.snd _ _) ≫ i.inv ∧
      I.map m = j ≫ (comparison a ha).map signMul ≫ i.hom := by
  let := discSliceCart hX (spaces.ofKan (KanCat.of (S)))
  let I := discreteObjectsInclusion (T)
  obtain ⟨a, ha, hp, ⟨i⟩, ⟨t⟩⟩ := signProducts
  let f := I.map (CartesianMonoidalCategory.fst signDisc signDisc) ≫ i.inv
  let g := I.map (CartesianMonoidalCategory.snd signDisc signDisc) ≫ i.inv
  let j := BinaryFan.IsLimit.lift t f g
  obtain ⟨ff⟩ : Nonempty I.FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 (T))).ordinary
  let k := j ≫ (comparison a ha).map signMul ≫ i.hom
  exact ⟨a, ha, i, j, ff.preimage k, hp, BinaryFan.IsLimit.lift_fst t f g,
    BinaryFan.IsLimit.lift_snd t f g, ff.map_preimage k⟩

end
end SignObstruction

namespace SignObstruction
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open SignLocalSystem SignLocalSystem.SignAdd
open HigherToposTheory.RelativeBandFunctor
open CartesianMonoidalCategory
open scoped MonObj
set_option quotPrecheck false
local notation "S" => CategoryTheory.nerve Base
local notation "N" => KanSliceBaseChange.nerve S
local notation "B₀" => spaces.ofKan (KanCat.of (S))
local notation "T" => sliceAt spaces.{0} B₀
private local instance signBaseKan : (S).KanComplex := kanComplex_nerve_of_isGroupoid _
private local instance signSliceQuasi : (T).Quasicategory := quasicategory_simplicialOvercategory _
private local instance signTotalKan : (CategoryTheory.nerve Total).KanComplex := kanComplex_nerve_of_isGroupoid _
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory CategoryTheory.Over.braidedCategory

private def fibUnit : Fib := ⟨Over.mk (𝟙 (S)), by change Fibration (𝟙 (S)); infer_instance⟩

private def fibTerminal : IsTerminal fibUnit :=
  IsTerminal.ofUniqueHom (fun X => ObjectProperty.homMk (Over.homMk X.obj.hom (Category.comp_id _)))
    (fun X f => by
      apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      exact (Category.comp_id f.hom.left).symm.trans (Over.w f.hom))

private def fibPair (X Y : Fib) : LimitCone (pair X Y) := by
  let t : IsLimit (BinaryFan.mk (π₁ X Y) (π₂ X Y)) :=
    BinaryFan.isLimitMk (fun s => ObjectProperty.homMk (prod.lift s.fst.hom s.snd.hom))
      (fun s => ObjectProperty.hom_ext _ (prod.lift_fst _ _))
      (fun s => ObjectProperty.hom_ext _ (prod.lift_snd _ _))
      (fun s m h k => by
        apply ObjectProperty.hom_ext
        apply prod.hom_ext
        · exact (congrArg (fun f => f.hom) h).trans (prod.lift_fst _ _).symm
        · exact (congrArg (fun f => f.hom) k).trans (prod.lift_snd _ _).symm)
  exact ⟨_, t⟩

private local instance fibCart : CartesianMonoidalCategory Fib :=
  .ofChosenFiniteProducts ⟨_, fibTerminal⟩ fibPair
private local instance fibBraid : BraidedCategory Fib :=
  .ofCartesianMonoidalCategory

private def componentTerminal : IsTerminal (toComponents.obj fibUnit) := by
  let p := π₁ fibUnit fibUnit
  let q := π₂ fibUnit fibUnit
  have e : p = q := fibTerminal.hom_ext _ _
  let t := (componentProduct (kan (prodFib fibUnit fibUnit)) (kan fibUnit) (kan fibUnit)
    _ _ (prodIsProd fibUnit.obj fibUnit.obj)).some
  have u : IsLimit (BinaryFan.mk (toComponents.map p) (toComponents.map q)) := t
  rw [e] at u
  refine IsTerminal.ofUniqueHom (fun Z =>
    toComponents.map (fibTerminal.from (⟨Z.val, Z.property⟩ : Fib))) ?_
  intro Z f
  exact (BinaryFan.IsLimit.lift_fst u f _).symm.trans (BinaryFan.IsLimit.lift_snd u f _)

private theorem comparisonFinite (a : (N) ⟶ (T)) (ha : categoricalEquivalences a) :
    PreservesFiniteProducts (comparison a ha) := by
  have : PreservesLimit (Functor.empty Fib) (comparison a ha) := by
    apply preservesLimit_of_preserves_limit_cone fibTerminal
    refine (isLimitMapConeEmptyConeEquiv (comparison a ha) fibUnit).symm ?_
    exact IsTerminal.isTerminalObj (chart a ha).functor _ componentTerminal
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (comparison a ha)
  have := comparison_preserves_binary a ha
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

section
universe v₁ u₁ v₂ u₂
variable {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
  [CartesianMonoidalCategory A] [BraidedCategory A] (I : C ⥤ A)
  (G : A) [GrpObj G] [IsCommMonObj G]

private def restrictedGroups : Cᵒᵖ ⥤ CommGrpCat.{v₂} where
  obj Z := CommGrpCat.of (I.obj Z.unop ⟶ G)
  map f := CommGrpCat.ofHom ((yonedaGrpObj G).map (I.map f.unop).op).hom
  map_id Z := by
    ext g
    change I.map (𝟙 Z.unop) ≫ g = g
    rw [I.map_id, Category.id_comp]
  map_comp {X Y Z} f g := by
    ext h
    change I.map (g.unop ≫ f.unop) ≫ h = I.map g.unop ≫ I.map f.unop ≫ h
    rw [I.map_comp, Category.assoc]

private def restrictedChart (ff : I.FullyFaithful) (X : C) (i : G ≅ I.obj X) :
    (restrictedGroups I G ⋙ forget _).RepresentableBy X where
  homEquiv {Z} := ff.homEquiv.trans ((Iso.refl (I.obj Z)).homCongr i.symm)
  homEquiv_comp f g := by
    change 𝟙 _ ≫ I.map (f ≫ g) ≫ i.inv = I.map f ≫ 𝟙 _ ≫ I.map g ≫ i.inv
    rw [I.map_comp, Category.id_comp, Category.id_comp, Category.assoc]

@[instance_reducible]
private def descendGroup [CartesianMonoidalCategory C] [BraidedCategory C]
    (ff : I.FullyFaithful) (X : C) (i : G ≅ I.obj X) : CommGrpObj X :=
  CommGrpObj.ofRepresentableBy X _ (restrictedChart I G ff X i)
end

private def fibInclusion : Fib ⥤ Over (S) :=
  ObjectProperty.ι (fun X : Over (S) => Fibration X.hom)

@[instance_reducible]
private def strictFibGroup : CommGrpObj signFib := by
  letI := strictGroup
  exact descendGroup fibInclusion SignAdd.E (ObjectProperty.fullyFaithfulι _) signFib (Iso.refl _)

@[instance_reducible]
private def signDiscGroup (hX : IsInfinityTopos.{0,1} spaces.{0}) :
    letI := discSliceCart hX B₀
    letI := discSliceBraided hX B₀
    CommGrpObj signDisc := by
  letI := discSliceCart hX B₀
  letI := discSliceBraided hX B₀
  letI := sliceHomotopyCart hX B₀
  letI : BraidedCategory (T).HomotopyCategory := .ofCartesianMonoidalCategory
  letI := strictFibGroup
  let a := signProducts.choose
  let ha := signProducts.choose_spec.choose
  let i := signProducts.choose_spec.choose_spec.2.1.some
  let F := comparison a ha
  have : PreservesFiniteProducts F := comparisonFinite a ha
  letI := Functor.Braided.ofChosenFiniteProducts F
  let G := F.mapCommGrp.obj (CommGrp.mk signFib)
  let I := discreteObjectsInclusion (T)
  let ff : I.FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 (T))).ordinary.some
  exact descendGroup I G.X ff signDisc i

private def signBand (hX : IsInfinityTopos.{0,1} spaces.{0}) : RelativeBand hX := by
  letI := discSliceCart hX B₀
  letI := discSliceBraided hX B₀
  letI := signDiscGroup hX
  exact ⟨B₀, CommGrp.mk signDisc⟩

private theorem signBand_vertex (hX : IsInfinityTopos.{0,1} spaces.{0}) :
    (signBand hX).sliceVertex = overcategoryVertex (spacesEdge (nerveMap proj)) := rfl
end
end SignObstruction

end

section
open CategoryTheory Limits MonoidalCategory Opposite SSet HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.SimplicialSliceAdjoints
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial SSet.modelCategoryQuillen SimplicialUnstraightening
open HigherToposTheory.KanSliceBaseChange HigherToposTheory.SplitUniverseQuillen
namespace SignObstruction
noncomputable section
universe v₁ u₁ v₂ u₂
variable {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
  [CartesianMonoidalCategory A] [BraidedCategory A] (I : C ⥤ A)
  (G : A) [GrpObj G] [IsCommMonObj G]
open CartesianMonoidalCategory
open scoped MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
private theorem descentHom [CartesianMonoidalCategory C] [BraidedCategory C]
    [I.Monoidal] (ff : I.FullyFaithful) (X : C) (i : G ≅ I.obj X) :
    letI := descendGroup I G ff X i
    letI := I.monObjObj X
    IsMonHom i.inv := by
  let := descendGroup I G ff X i
  let := I.monObjObj X
  let e := restrictedChart I G ff X i
  constructor
  · have h : 𝟙 _ ≫ I.map (η[X]) ≫ i.inv = (1 : I.obj (𝟙_ C) ⟶ G) :=
      e.homEquiv.apply_symm_apply _
    rw [Category.id_comp, Hom.one_def] at h
    change (Functor.LaxMonoidal.ε I ≫ I.map (η[X])) ≫ i.inv = _
    rw [Category.assoc, h, ← Category.assoc, toUnit_unique (Functor.LaxMonoidal.ε I ≫ toUnit _) (𝟙 _)]
    exact Category.id_comp _
  · have h : 𝟙 _ ≫ I.map (μ[X]) ≫ i.inv =
        (𝟙 _ ≫ I.map (fst X X) ≫ i.inv) * (𝟙 _ ≫ I.map (snd X X) ≫ i.inv) :=
      e.homEquiv.apply_symm_apply _
    simp only [Category.id_comp, Hom.mul_def] at h
    change (Functor.LaxMonoidal.μ I X X ≫ I.map (μ[X])) ≫ i.inv = _
    rw [Category.assoc, h, ← Category.assoc]
    congr 1
    ext <;> simp
end
end SignObstruction

end
