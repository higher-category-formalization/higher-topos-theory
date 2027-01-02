module

public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter1.SimplicialMappingPathComparison
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# The tensor mate for a simplicial right adjoint

The mapping cylinder factors the tensor mate through an inclusion whose relative
comparisons are cofibrations. Its adjoint is the simplicial mapping-path
construction. The unit calculation and the skeletal filtration then show that
the mate is a weak equivalence at every simplicial parameter.
-/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MorphismProperty HomotopicalAlgebra Opposite SSet
  CartesianMonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories (leftCylinderEndpoint arrowEndpoint curry_arrowEndpoint)
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

universe s u v u' v'

set_option backward.isDefEq.respectTransparency false

local instance simplicialTensorMateKanModel : ModelCategory SSet.{s} :=
  kanQuillenModelCategory

private theorem ssetCofibrant (K : SSet.{s}) : IsCofibrant K := by
  rw [isCofibrant_iff, SSet.modelCategoryQuillen.cofibration_iff]
  infer_instance

private theorem ssetWeakEquivalence {K L : SSet.{s}} (f : K ⟶ L)
    (h : simplicialGeometricWeakEquivalences f) : WeakEquivalence f :=
  (weakEquivalence_iff f).2 h

namespace SimplicialTensorCotensor

variable {C : Type u} [Category.{v} C]
  [EnrichedOrdinaryCategory SSet.{s} C] (T : SimplicialTensorCotensor (C := C))

private def unitHomEquiv (X Y : C) : ((T.tensor.obj X).obj (𝟙_ SSet.{s}) ⟶ Y) ≃ (X ⟶ Y) :=
  ((T.tensorHom.adj X).homEquiv _ Y).trans (eHomEquiv SSet.{s}).symm

private theorem eHomEquiv_unitHomEquiv {X Y : C}
    (f : (T.tensor.obj X).obj (𝟙_ SSet.{s}) ⟶ Y) :
    eHomEquiv SSet.{s} (T.unitHomEquiv X Y f) = (T.tensorHom.adj X).homEquiv _ Y f :=
  Equiv.apply_symm_apply (eHomEquiv SSet.{s}) _

private theorem unitHomEquiv_postcomp {X Y Z : C}
    (f : (T.tensor.obj X).obj (𝟙_ SSet.{s}) ⟶ Y) (g : Y ⟶ Z) :
    T.unitHomEquiv X Z (f ≫ g) = T.unitHomEquiv X Y f ≫ g := by
  apply (eHomEquiv SSet.{s}).injective
  rw [T.eHomEquiv_unitHomEquiv, eHomEquiv_comp, T.eHomEquiv_unitHomEquiv,
    Adjunction.homEquiv_naturality_right]
  dsimp only [eHomFunctor, eHomWhiskerLeft]
  have he : (λ_ (𝟙_ SSet.{s})).inv = (ρ_ (𝟙_ SSet.{s})).inv :=
    congrArg Iso.inv (Iso.ext unitors_equal)
  simp only [Category.assoc, tensorHom_def, he, rightUnitor_inv_naturality_assoc]

private def tensorUnitIso (X : C) : (T.tensor.obj X).obj (𝟙_ SSet.{s}) ≅ X := by
  let h : coyoneda.obj (op ((T.tensor.obj X).obj (𝟙_ SSet.{s}))) ≅ coyoneda.obj (op X) :=
    NatIso.ofComponents (fun Y ↦ (T.unitHomEquiv X Y).toIso) (by
      intro Y Z g
      apply ConcreteCategory.hom_ext
      exact fun f ↦ T.unitHomEquiv_postcomp f g)
  exact (Coyoneda.fullyFaithful.preimageIso h).symm.unop

private def tensorUnitNatIso : T.tensor.flip.obj (𝟙_ SSet.{s}) ≅ 𝟭 C :=
  (NatIso.ofComponents (fun X ↦ (T.tensorUnitIso X).symm) (by
    intro X Y f
    change f ≫ T.unitHomEquiv Y _ (𝟙 _) =
      T.unitHomEquiv X _ (𝟙 _) ≫ (T.tensor.map f).app _
    rw [← T.unitHomEquiv_postcomp, Category.id_comp]
    apply (eHomEquiv SSet.{s}).injective
    rw [eHomEquiv_comp, T.eHomEquiv_unitHomEquiv, T.eHomEquiv_unitHomEquiv]
    have hn := T.tensorHom.homEquiv_naturality_one f (𝟙 ((T.tensor.obj Y).obj (𝟙_ SSet.{s})))
    rw [Category.comp_id] at hn
    change _ = T.tensorHom.homEquiv ((T.tensor.map f).app (𝟙_ SSet.{s}))
    rw [hn]
    dsimp only [eHomFunctor, eHomWhiskerRight]
    simp only [Category.assoc, Quiver.Hom.unop_op, tensorHom_def', ← leftUnitor_inv_naturality_assoc]
    rfl)).symm

/-- The tensor and cotensor adjunctions of a simplicial model category give the
Quillen tensors for the geometric Kan–Quillen model. -/
def enrichedModelTensors [ModelCategory C] (h : T.IsModelCompatible) : EnrichedModelTensors SSet.{s} C where
  tensor := T.tensor.flip
  tensorHom := T.tensorHom.adj
  tensorHomQuillen X := {
    map_cofibration := by
      intro K L f hf
      let : Mono f := (SSet.modelCategoryQuillen.cofibration_iff f).1 ((cofibration_iff f).2 hf)
      exact (cofibration_iff _).1 (T.cofibration_tensorParameter h.1 X f)
    map_trivialCofibration := by
      intro K L f hf
      let hf' := (mem_trivialCofibrations_iff f).1 hf
      let : Mono f := (SSet.modelCategoryQuillen.cofibration_iff f).1 hf'.1
      have ha : anodyneExtensions f := by
        exact (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences f).2
          ⟨inferInstance, (weakEquivalence_iff f).1 hf'.2⟩
      let P := PushoutObjObj.ofIsInitialLeft T.tensor (initial.to X) f initialIsInitial
      let Q := PushoutObjObj.ofHasPushout T.tensor (initial.to X) f
      let e := Q.isPushout.isoIsPushout _ _ P.isPushout
      have w : e.hom ≫ P.ι = Q.ι := by
        apply Q.hom_ext <;> simp [e]
      let e' : Arrow.mk Q.ι ≅ Arrow.mk P.ι :=
        Arrow.isoMk e (Iso.refl _) (by simpa only [Arrow.mk_hom, Iso.refl_hom, Category.comp_id] using w)
      exact ((trivialCofibrations C).arrow_mk_iso_iff e').1
        (h.2 _ _ inferInstance inferInstance (Or.inr ha)) }
  hom_naturality f a := T.tensorHom.homEquiv_naturality_one f a
  cotensorQuillen K := by
    refine ⟨_, T.tensorCotensor.adj K, ?_⟩
    constructor
    · intro X Y f hf
      let : Cofibration f := (cofibration_iff f).2 hf
      exact (cofibration_iff _).1 (T.cofibration_tensorObject h.1 K f)
    · intro X Y f hf
      let j := initial.to K
      have hj : Mono j := (SSet.modelCategoryQuillen.cofibration_iff j).1 inferInstance
      let P := PushoutObjObj.ofIsInitialRight T.tensor f j initialIsInitial
      let Q := PushoutObjObj.ofHasPushout T.tensor f j
      let e := Q.isPushout.isoIsPushout _ _ P.isPushout
      have w : e.hom ≫ P.ι = Q.ι := by
        apply Q.hom_ext <;> simp [e]
      let e' : Arrow.mk Q.ι ≅ Arrow.mk P.ι :=
        Arrow.isoMk e (Iso.refl _) (by simpa only [Arrow.mk_hom, Iso.refl_hom, Category.comp_id] using w)
      exact ((trivialCofibrations C).arrow_mk_iso_iff e').1
        (h.2 f j ((mem_trivialCofibrations_iff f).1 hf).1 hj
          (Or.inl ((mem_trivialCofibrations_iff f).1 hf).2))
  unitIso := T.tensorUnitNatIso
  unit_homEquiv {X Y} f := by
    let e := T.tensorUnitIso X
    have h' := T.unitHomEquiv_postcomp (𝟙 _) (e.hom ≫ f)
    change T.unitHomEquiv X Y (𝟙 _ ≫ e.hom ≫ f) = e.inv ≫ e.hom ≫ f at h'
    simp only [Category.id_comp, Iso.inv_hom_id_assoc] at h'
    exact ((T.eHomEquiv_unitHomEquiv (e.hom ≫ f)).symm.trans
      (congrArg (eHomEquiv SSet.{s}) h'))

end SimplicialTensorCotensor

section Leibniz

variable {A : Type u} [Category.{v} A] [HasPushouts A]
  {P R : SSet.{s} ⥤ A} {U W : A ⥤ SSet.{s}}
  (a : P ⊣ U) (b : R ⊣ W) (i : P ⟶ R)

private abbrev leftPair : Fin 2 ⥤ SSet.{s} ⥤ A := ComposableArrows.mk₁ i
variable (r : W ⟶ U)

private abbrev rightPair : (Fin 2)ᵒᵖ ⥤ A ⥤ SSet.{s} :=
  (ComposableArrows.mk₁ r.op).leftOp

variable (h : ∀ X Y (k : R.obj X ⟶ Y),
  a.homEquiv X Y (i.app X ≫ k) = b.homEquiv X Y k ≫ r.app Y)

private def pairAdjunction : leftPair i ⊣₂ rightPair r := by
  let adj : ∀ j : Fin 2, (leftPair i).obj j ⊣ (rightPair r).obj (op j) :=
    Fin.cases a (fun j ↦ Fin.cases b (fun k ↦ Fin.elim0 k) j)
  refine ParametrizedAdjunction.mk' adj ?_
  intro j k f X Y g
  fin_cases j <;> fin_cases k
  · have hf : f = 𝟙 _ := Subsingleton.elim _ _
    subst f
    simp only [CategoryTheory.op_id, (leftPair i).map_id, (rightPair r).map_id, NatTrans.id_app,
      Category.id_comp, Category.comp_id]
  · have hf : f = (homOfLE (by decide) : (0 : Fin 2) ⟶ 1) := Subsingleton.elim _ _
    subst f
    exact h X Y g
  · exact (by have := leOfHom f; simp at this : False).elim
  · have hf : f = 𝟙 _ := Subsingleton.elim _ _
    subst f
    simp only [CategoryTheory.op_id, (leftPair i).map_id, (rightPair r).map_id, NatTrans.id_app,
      Category.id_comp, Category.comp_id]

private abbrev pairArrow : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

private abbrev relativeLeft {K L : SSet.{s}} (j : K ⟶ L) :=
  PushoutObjObj.ofHasPushout (leftPair i) pairArrow j

private abbrev relativeRight {X Y : A} (p : X ⟶ Y) :=
  PullbackObjObj.ofHasPullback (rightPair r) pairArrow p

include h in
private theorem relative_lift_iff {K L : SSet.{s}} {X Y : A} (j : K ⟶ L) (p : X ⟶ Y) :
    HasLiftingProperty (relativeLeft i j).ι p ↔
      HasLiftingProperty j (relativeRight r p).π :=
  (pairAdjunction a b i r h).hasLiftingProperty_iff (relativeLeft i j) (relativeRight r p)

end Leibniz

section Cylinder

open SimplicialMappingPath

variable {A : Type u} [Category.{v} A] [ModelCategory A]
  {P R : SSet.{s} ⥤ A} {U W : A ⥤ SSet.{s}}
  (a : P ⊣ U) (b : R ⊣ W) (β : P ⟶ R)

private abbrev cylinderFunctor := tensorLeft (Δ[1] : SSet.{s})

private def endpointNat (i : Fin 2) : 𝟭 SSet.{s} ⟶ cylinderFunctor where
  app := leftCylinderEndpoint i
  naturality _ _ f := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]

private def cylinderEnd (i : Fin 2) : P ⟶ cylinderFunctor ⋙ P where
  app K := P.map (leftCylinderEndpoint i K)
  naturality _ _ j := by
    change _ = _ ≫ P.map ((cylinderFunctor).map j)
    rw [← P.map_comp, ← P.map_comp]
    exact congrArg P.map ((endpointNat i).naturality j)

private abbrev mappingCylinder := pushout (cylinderEnd (P := P) 0) β

private abbrev cylinderInclusion : P ⟶ mappingCylinder β :=
  cylinderEnd 1 ≫ pushout.inl (cylinderEnd 0) β

private def cylinderForget : cylinderFunctor.{s} ⟶ 𝟭 SSet.{s} where
  app K := snd Δ[1] K
  naturality _ _ _ := whiskerLeft_snd _ _

private abbrev cylinderProjection : mappingCylinder β ⟶ R :=
  pushout.desc (whiskerRight cylinderForget P ≫ P.leftUnitor.hom ≫ β) (𝟙 R) (by
    ext K
    simp only [NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.leftUnitor_hom_app, Category.comp_id]
    change P.map (leftCylinderEndpoint 0 K) ≫ P.map (snd Δ[1] K) ≫ 𝟙 (P.obj K) ≫ β.app K = β.app K
    rw [Category.id_comp]
    rw [← Functor.map_comp_assoc, show leftCylinderEndpoint 0 K ≫ snd Δ[1] K = 𝟙 K
      from lift_snd _ _, P.map_id, Category.id_comp])

private abbrev cylSquare (K : SSet.{s}) :
    IsPushout (P.map (leftCylinderEndpoint 0 K)) (β.app K)
      ((pushout.inl (cylinderEnd 0) β).app K) ((pushout.inr (cylinderEnd 0) β).app K) :=
  (IsPushout.of_hasPushout (cylinderEnd (P := P) 0) β).map ((evaluation _ _).obj K)

private abbrev mateArrow : A ⥤ Arrow SSet.{s} where
  obj Y := Arrow.mk (((conjugateEquiv b a) β).app Y)
  map p := Arrow.homMk (W.map p) (U.map p) (((conjugateEquiv b a) β).naturality p)
  map_id Y := by ext <;> simp
  map_comp p q := by ext <;> simp

private abbrev cylinderRight := mateArrow a b β ⋙ SimplicialMappingPath.functor

omit [ModelCategory A] in
private theorem mate_app (K : SSet.{s}) (Y : A) (k : R.obj K ⟶ Y) :
    a.homEquiv K Y (β.app K ≫ k) =
      b.homEquiv K Y k ≫ ((mateArrow a b β).obj Y).hom := by
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  change a.unit.app K ≫ U.map (β.app K) ≫ U.map k =
    b.unit.app K ≫ W.map k ≫ ((conjugateEquiv b a) β).app Y
  rw [← Category.assoc, ← unit_conjugateEquiv (adj₁ := b) (adj₂ := a), Category.assoc]
  exact congrArg (b.unit.app K ≫ ·) (((conjugateEquiv b a) β).naturality k).symm

private def endpointHomEquiv (K : SSet.{s}) (Y : A) :
    (P.obj ((Δ[1] : SSet.{s}) ⊗ K) ⟶ Y) ≃ (K ⟶ paths (U.obj Y)) :=
  ((ihom.adjunction (Δ[1] : SSet.{s})).comp a).homEquiv K Y

omit [ModelCategory A] in
private theorem endpointHomEquiv_eval (i : Fin 2) (K : SSet.{s}) (Y : A)
    (k : P.obj ((Δ[1] : SSet.{s}) ⊗ K) ⟶ Y) :
    endpointHomEquiv a K Y k ≫ arrowEndpoint (U.obj Y) i =
      a.homEquiv K Y (P.map (leftCylinderEndpoint i K) ≫ k) := by
  change curry (a.homEquiv _ _ k) ≫ _ = _
  rw [curry_arrowEndpoint, Adjunction.homEquiv_naturality_left]

private def cylinderHomEquiv (K : SSet.{s}) (Y : A) :
    ((mappingCylinder β).obj K ⟶ Y) ≃ (K ⟶ (cylinderRight a b β).obj Y) where
  toFun k := pullback.lift
    (endpointHomEquiv a K Y ((pushout.inl (cylinderEnd 0) β).app K ≫ k))
    (b.homEquiv K Y ((pushout.inr (cylinderEnd 0) β).app K ≫ k)) (by
      change _ ≫ arrowEndpoint (U.obj Y) 0 = _
      rw [endpointHomEquiv_eval a, ← mate_app a b β, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun t ↦ a.homEquiv K Y (t ≫ k)) (cylSquare β K).w)
  invFun k := (cylSquare β K).desc
    ((endpointHomEquiv a K Y).symm (k ≫ path ((mateArrow a b β).obj Y).hom))
    ((b.homEquiv K Y).symm (k ≫ source ((mateArrow a b β).obj Y).hom)) (by
      apply (a.homEquiv K Y).injective
      rw [← endpointHomEquiv_eval a, mate_app a b β, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Category.assoc, Category.assoc, path_initial]
      rfl)
  left_inv k := by
    apply (cylSquare β K).hom_ext
    · rw [(cylSquare β K).inl_desc, pullback.lift_fst, Equiv.symm_apply_apply]
    · rw [(cylSquare β K).inr_desc, pullback.lift_snd, Equiv.symm_apply_apply]
  right_inv k := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, (cylSquare β K).inl_desc, Equiv.apply_symm_apply]
    · rw [pullback.lift_snd, (cylSquare β K).inr_desc, Equiv.apply_symm_apply]

private def cylinderAdjunction : mappingCylinder β ⊣ cylinderRight a b β :=
  Adjunction.mkOfHomEquiv {
    homEquiv := cylinderHomEquiv a b β
    homEquiv_naturality_left_symm := by
      intro K L Y j k
      apply (cylSquare β K).hom_ext
      · change (pushout.inl (cylinderEnd 0) β).app K ≫ (cylSquare β K).desc _ _ _ =
          (pushout.inl (cylinderEnd 0) β).app K ≫ (mappingCylinder β).map j ≫ (cylSquare β L).desc _ _ _
        rw [(cylSquare β K).inl_desc, ← NatTrans.naturality_assoc, (cylSquare β L).inl_desc]
        rw [Category.assoc]
        exact (ihom.adjunction (Δ[1] : SSet.{s})).comp a |>.homEquiv_naturality_left_symm _ _
      · change (pushout.inr _ β).app K ≫ (cylSquare β K).desc _ _ _ =
          (pushout.inr _ β).app K ≫ (mappingCylinder β).map j ≫ (cylSquare β L).desc _ _ _
        rw [(cylSquare β K).inr_desc, ← NatTrans.naturality_assoc, (cylSquare β L).inr_desc]
        simp only [Category.assoc, Adjunction.homEquiv_naturality_left_symm]
    homEquiv_naturality_right := by
      intro K Y Z k l
      apply pullback.hom_ext
      · change pullback.lift _ _ _ ≫ pullback.fst _ _ =
          pullback.lift _ _ _ ≫ map ((mateArrow a b β).map l) ≫ path _
        rw [pullback.lift_fst, map_path, ← Category.assoc]
        change _ = (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ (ihom Δ[1]).map (U.map l)
        rw [pullback.lift_fst]
        exact ((ihom.adjunction (Δ[1] : SSet.{s})).comp a).homEquiv_naturality_right _ _
      · change pullback.lift _ _ _ ≫ pullback.snd _ _ =
          pullback.lift _ _ _ ≫ map ((mateArrow a b β).map l) ≫ source _
        rw [pullback.lift_snd, map_source, ← Category.assoc]
        change _ = (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ W.map l
        rw [pullback.lift_snd]
        exact b.homEquiv_naturality_right _ _ }


private def cylinderTarget : cylinderRight a b β ⟶ U where
  app Y := target ((mateArrow a b β).obj Y).hom
  naturality _ _ p := map_target ((mateArrow a b β).map p)

private theorem cylinder_homEquiv (K : SSet.{s}) (Y : A) (k : (mappingCylinder β).obj K ⟶ Y) :
    a.homEquiv K Y ((cylinderInclusion β).app K ≫ k) =
      (cylinderAdjunction a b β).homEquiv K Y k ≫ (cylinderTarget a b β).app Y := by
  rw [cylinderAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change a.homEquiv K Y
    (((cylinderEnd 1).app K ≫ (pushout.inl (cylinderEnd 0) β).app K) ≫ k) =
      ((cylinderHomEquiv a b β K Y) k) ≫ (path _ ≫ arrowEndpoint (U.obj Y) 1)
  rw [Category.assoc]
  change a.homEquiv K Y (P.map (leftCylinderEndpoint 1 K) ≫ _) = _
  rw [← endpointHomEquiv_eval a, ← Category.assoc]
  change _ = (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ _
  rw [pullback.lift_fst]

private theorem map_trivialFibration_of_quillen {L : SSet.{s} ⥤ A} {H : A ⥤ SSet.{s}}
    (adj : L ⊣ H) (q : IsQuillenAdjunction adj) {Y Z : A} (p : Y ⟶ Z)
    (hp : trivialFibrations A p) : trivialFibrations SSet (H.map p) :=
  HigherToposTheory.IsQuillenAdjunction.map_trivialFibration q p hp

-- The comparison over the source is a trivial fibration, so the full
-- mapping-path map is a weak equivalence. The comparison over the other
-- endpoint is a fibration over a trivial fibration.
private theorem cylinder_target_trivial {Y Z : A} (p : Y ⟶ Z) (hp : trivialFibrations A p)
    (qa : IsQuillenAdjunction a) (qb : IsQuillenAdjunction b) :
    trivialFibrations SSet (targetComparison ((mateArrow a b β).map p)) := by
  let m := (mateArrow a b β).map p
  have hl : trivialFibrations SSet m.left := map_trivialFibration_of_quillen b qb p hp
  have hr : trivialFibrations SSet m.right := map_trivialFibration_of_quillen a qa p hp
  let : Fibration m.left := ((mem_trivialFibrations_iff _).1 hl).1
  let : Fibration m.right := ((mem_trivialFibrations_iff _).1 hr).1
  have hs : trivialFibrations SSet (sourceComparison m) := by
    rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq]
    exact sourceComparison_rlp m
  have h₁ := (trivialFibrations SSet).pullback_fst (source ((mateArrow a b β).obj Z).hom) m.left hl
  have hm : WeakEquivalence (map m) := by
    have h := (trivialFibrations SSet).comp_mem _ _ hs h₁
    rw [sourceComparison_fst] at h
    exact ((mem_trivialFibrations_iff _).1 h).2
  have h₂ := (trivialFibrations SSet).pullback_fst (target ((mateArrow a b β).obj Z).hom) m.right hr
  let : WeakEquivalence (pullback.fst (target ((mateArrow a b β).obj Z).hom) m.right) :=
    ((mem_trivialFibrations_iff _).1 h₂).2
  exact (mem_trivialFibrations_iff _).2
    ⟨targetComparison_fibration m, weakEquivalence_of_postcomp_of_fac (targetComparison_fst m)⟩

private theorem cylinder_relative_cofibration
    (qa : IsQuillenAdjunction a) (qb : IsQuillenAdjunction b)
    {K L : SSet.{s}} (j : K ⟶ L) [Mono j] :
    Cofibration (relativeLeft (cylinderInclusion β) j).ι := by
  rw [cofibration_iff, ← llp_eq_of_wfs (cofibrations A) (trivialFibrations A)]
  intro Y Z p hp
  let m := (mateArrow a b β).map p
  let T : (rightPair (cylinderTarget a b β)).PullbackObjObj pairArrow p := {
    pt := pullback (target ((mateArrow a b β).obj Z).hom) m.right
    fst := pullback.snd _ _
    snd := pullback.fst _ _
    isPullback := (IsPullback.of_hasPullback _ _).flip
    π := targetComparison m
    π_fst := targetComparison_snd m
    π_snd := targetComparison_fst m }
  apply ((pairAdjunction a (cylinderAdjunction a b β) (cylinderInclusion β)
    (cylinderTarget a b β) (cylinder_homEquiv a b β)).hasLiftingProperty_iff
      (relativeLeft (cylinderInclusion β) j) T).2
  change HasLiftingProperty j (targetComparison m)
  have h := cylinder_target_trivial a b β p hp qa qb
  rw [← cofibrations_rlp] at h
  exact h j ((cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance))

private theorem cylinder_projection_weakEquivalence (qa : IsQuillenAdjunction a) (K : SSet.{s}) :
    WeakEquivalence ((cylinderProjection β).app K) := by
  have hi : anodyneExtensions (stdSimplex.δ.{s} (1 : Fin 2)) := by
    rw [← LeanFormalizations.Quasicategories.initialVertexHornIso_hom_ι]
    exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _) (anodyneExtensions.horn_ι 0)
  have he : stdSimplex.δ.{s} (1 : Fin 2) ▷ K =
      snd (Δ[0] : SSet.{s}) K ≫ leftCylinderEndpoint 0 K := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const]
  have h₀ : anodyneExtensions (leftCylinderEndpoint 0 K) := by
    have h := hi.whiskerRight K
    rw [he] at h
    let : IsIso (snd (Δ[0] : SSet.{s}) K) :=
      ⟨⟨CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K),
        (by
          apply CartesianMonoidalCategory.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]),
        lift_snd _ _⟩⟩
    exact (anodyneExtensions.cancel_left_of_respectsIso (snd (Δ[0] : SSet.{s}) K) _).1 h
  have hh : trivialCofibrations SSet (leftCylinderEndpoint 0 K) := by
    obtain ⟨hm, hw⟩ := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 h₀
    exact (mem_trivialCofibrations_iff _).2
      ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 hm, ssetWeakEquivalence _ hw⟩
  have hι : trivialCofibrations A ((pushout.inr (cylinderEnd 0) β).app K) :=
    (trivialCofibrations A).of_isPushout (cylSquare β K).flip (qa.map_trivialCofibration _ hh)
  let : WeakEquivalence ((pushout.inr (cylinderEnd 0) β).app K) :=
    ((mem_trivialCofibrations_iff _).1 hι).2
  refine weakEquivalence_of_precomp_of_fac (f := (pushout.inr (cylinderEnd 0) β).app K)
    (fg := 𝟙 (R.obj K)) ?_
  exact congrArg (fun t : R ⟶ R ↦ t.app K) (pushout.inr_desc _ _ _)

private theorem cylinder_factor (K : SSet.{s}) :
    (cylinderInclusion β).app K ≫ (cylinderProjection β).app K = β.app K := by
  rw [show (cylinderInclusion β).app K = (cylinderEnd 1).app K ≫
    (pushout.inl (cylinderEnd 0) β).app K from rfl, Category.assoc]
  change (cylinderEnd 1).app K ≫
    (pushout.inl (cylinderEnd 0) β).app K ≫ (cylinderProjection β).app K = _
  rw [← NatTrans.comp_app, pushout.inl_desc]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app]
  erw [Category.id_comp]
  change P.map (leftCylinderEndpoint 1 K) ≫ P.map (snd Δ[1] K) ≫ β.app K = _
  rw [← Functor.map_comp_assoc, show leftCylinderEndpoint 1 K ≫ snd Δ[1] K = 𝟙 K
    from lift_snd _ _, P.map_id, Category.id_comp]

end Cylinder

private theorem lift_empty_of_lift_cells {K X Y : SSet.{s}} (p : X ⟶ Y)
    (h : ∀ (j : (SSet.relativeCellComplex K).Cells), HasLiftingProperty (boundary j.j).ι p) :
    HasLiftingProperty ((⊥ : K.Subcomplex).ι) p := by
  let J := (MorphismProperty.ofHoms (fun _ : Unit ↦ p)).llp
  have hcell := (SSet.relativeCellComplex K).transfiniteCompositionOfShape' (I := J) (by
    intro c
    rintro _ _ _ ⟨⟨⟩⟩
    exact h c)
  have hc : J ((⊥ : K.Subcomplex).ι) :=
    J.transfiniteCompositionsOfShape_le ℕ _ ⟨hcell.ofLE
      (pushouts_le_iff.mpr (coproducts_le_iff.mpr le_rfl))⟩
  exact hc p (MorphismProperty.ofHoms.mk () )

private theorem boundary_cell_lt {n : ℕ} (c : (SSet.relativeCellComplex (boundary.{s} n)).Cells) :
    c.j < n := by
  let x := c.k
  have hnd : x.simplex ∈ (boundary.{s} n : SSet.{s}).nonDegenerate c.j := x.nonDegenerate
  change c.j < n
  -- The boundary has no nondegenerate simplex in degree n or higher.
  exact (boundary.{s} n : SSet.{s}).dim_lt_of_nonDegenerate ⟨x.simplex, hnd⟩ n

section SkeletalExtension

open SimplicialMappingPath

variable {A : Type u} [Category.{v} A] [ModelCategory A]
  {P R : SSet.{s} ⥤ A} {U W : A ⥤ SSet.{s}}
  (a : P ⊣ U) (b : R ⊣ W) (β : P ⟶ R)
  (qa : IsQuillenAdjunction a) (qb : IsQuillenAdjunction b)

include a b in
private theorem app_trivial_of_cell_lifts (K : SSet.{s})
    (h : ∀ j : (SSet.relativeCellComplex K).Cells,
      trivialCofibrations A (relativeLeft (cylinderInclusion β) (boundary j.j).ι).ι) :
    trivialCofibrations A ((cylinderInclusion β).app K) := by
  let E := (⊥ : K.Subcomplex)
  let F := mappingCylinder β
  let d := cylinderAdjunction a b β
  let t := cylinderTarget a b β
  let c := cylinderInclusion β
  let B := relativeLeft c E.ι
  let := a.leftAdjoint_preservesColimits
  let := d.leftAdjoint_preservesColimits
  let : IsIso (c.app E.toSSet) := isIso_of_isInitial
    (Subcomplex.isInitialBot.isInitialObj P)
    (Subcomplex.isInitialBot.isInitialObj F) _
  let : IsIso B.inr := B.isPushout.isIso_inr_of_isIso
    (show IsIso (c.app E.toSSet) from inferInstance)
  have hl : trivialCofibrations A B.ι := by
    rw [← llp_eq_of_wfs (trivialCofibrations A) (fibrations A)]
    intro Y Z p hp
    apply (relative_lift_iff a d c t (cylinder_homEquiv a b β) E.ι p).2
    apply lift_empty_of_lift_cells
    intro j
    apply (relative_lift_iff a d c t (cylinder_homEquiv a b β) (boundary j.j).ι p).1
    have hj := h j
    rw [← llp_eq_of_wfs (trivialCofibrations A) (fibrations A)] at hj
    exact hj p hp
  have he : B.inr ≫ B.ι = c.app K := B.inr_ι
  rw [← he]
  exact (trivialCofibrations A).comp_mem _ _ ((trivialCofibrations A).of_isIso _) hl

-- Every cell of a boundary has smaller degree. Once the inclusion on the
-- boundary is a trivial cofibration, cobase change and two-out-of-three
-- give the relative weak equivalence for that boundary attachment.
include qa qb in
private theorem boundary_relative_trivial
    (hβ : ∀ n : ℕ, WeakEquivalence (β.app (Δ[n] : SSet.{s}))) (n : ℕ) :
    trivialCofibrations A (relativeLeft (cylinderInclusion β) (boundary n).ι).ι := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let j := (boundary.{s} n).ι
    let c := cylinderInclusion β
    have hc := app_trivial_of_cell_lifts a b β _ (fun k ↦ ih k.j (boundary_cell_lt k))
    let B := relativeLeft c j
    let : WeakEquivalence B.inr :=
      ((mem_trivialCofibrations_iff _).1 ((trivialCofibrations A).of_isPushout B.isPushout.flip hc)).2
    let : WeakEquivalence ((cylinderProjection β).app (Δ[n] : SSet.{s})) :=
      cylinder_projection_weakEquivalence a β qa _
    let : WeakEquivalence (c.app (Δ[n] : SSet.{s})) :=
      weakEquivalence_of_postcomp_of_fac (cylinder_factor β _)
    exact (mem_trivialCofibrations_iff _).2
      ⟨cylinder_relative_cofibration a b β qa qb j, weakEquivalence_of_precomp_of_fac (show B.inr ≫ B.ι = c.app (Δ[n] : SSet.{s}) from B.inr_ι)⟩

include qa qb in
/-- A natural transformation between left Kan–Quillen functors with values
in a model category is a pointwise weak equivalence if it is one at the unit. -/
private theorem weakEquivalence_of_unit
    (hβ : WeakEquivalence (β.app (𝟙_ SSet.{s}))) (K : SSet.{s}) : WeakEquivalence (β.app K) := by
  have hstd (n : ℕ) : WeakEquivalence (β.app (Δ[n] : SSet.{s})) := by
    let e := stdSimplex.isTerminalObj₀.uniqueUpToIso
      (isTerminalTensorUnit (C := SSet.{s}))
    let p := stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{s})
    let f := p ≫ e.hom
    have hf : WeakEquivalence f := by
      have hp : WeakEquivalence p :=
        ssetWeakEquivalence _ (simplicialGeometricWeakEquivalences_stdSimplex p)
      infer_instance
    let := ssetCofibrant (Δ[n] : SSet.{s})
    let := ssetCofibrant (𝟙_ SSet.{s})
    let : WeakEquivalence (P.map f) := IsQuillenAdjunction.map_weakEquivalence_of_cofibrant qa f
    let : WeakEquivalence (R.map f) := IsQuillenAdjunction.map_weakEquivalence_of_cofibrant qb f
    exact weakEquivalence_of_postcomp_of_fac (β.naturality f).symm
  have h := app_trivial_of_cell_lifts a b β K (fun j ↦ boundary_relative_trivial a b β qa qb hstd j.j)
  let : WeakEquivalence ((cylinderInclusion β).app K) := ((mem_trivialCofibrations_iff _).1 h).2
  let : WeakEquivalence ((cylinderProjection β).app K) := cylinder_projection_weakEquivalence a β qa K
  rw [← cylinder_factor]
  infer_instance

end SkeletalExtension

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [ModelCategory C] [ModelCategory D]
  [EnrichedOrdinaryCategory SSet.{s} C] [EnrichedOrdinaryCategory SSet.{s} D]
  {F : C ⥤ D} {G : EnrichedFunctor SSet.{s} D C}
  {adj : F ⊣ enrichedUnderlying G}

/-- For a simplicial right Quillen functor, the actual tensor mate at a
cofibrant object is a weak equivalence for every simplicial parameter. -/
theorem enrichedTensorMate_weakEquivalence
    (M : EnrichedModelTensors SSet.{s} C) (N : EnrichedModelTensors SSet.{s} D)
    (q : IsQuillenAdjunction adj) (X : C) [IsCofibrant X] (K : SSet.{s}) :
    WeakEquivalence (enrichedTensorMate M adj N X K) := by
  let : IsCofibrant (F.obj X) := q.isCofibrant_obj X
  let a := (M.tensorHom X).comp adj
  let b := N.tensorHom (F.obj X)
  have qa : IsQuillenAdjunction a := {
    map_cofibration := by
      intro A B f hf
      exact q.map_cofibration _ ((M.tensorHomQuillen X).map_cofibration f hf)
    map_trivialCofibration := by
      intro A B f hf
      exact q.map_trivialCofibration _ ((M.tensorHomQuillen X).map_trivialCofibration f hf) }
  let β := enrichedTensorMateNatTrans M adj N X
  have h : WeakEquivalence (β.app (𝟙_ SSet.{s})) := by
    rw [enrichedTensorMateNatTrans_app, enrichedTensorMate_unit]
    infer_instance
  rw [← enrichedTensorMateNatTrans_app]
  exact weakEquivalence_of_unit a b β qa (N.tensorHomQuillen (F.obj X)) h K

end

end HigherToposTheory
