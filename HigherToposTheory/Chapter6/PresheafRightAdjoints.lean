module

public import HigherToposTheory.Chapter6.PresheafLeftExactness
public import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.HFinalContractibility
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter4.ColimitSectionCriterion
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.RepresentableRightFibrations
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter5.RepresentableSliceComparison
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter4.ColimitSectionCriterion
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter4.RelativeColimitInvariance
import all HigherToposTheory.Chapter4.RepresentableRightFibrations
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter6.GeometricMorphismCategories
import all HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import all HigherToposTheory.Chapter6.PresheafLeftExactness

/-!
# Right adjoints and algebraic universal property of presheaf ∞-categories

For any small simplicial set `A : SSet.{u}` and any ∞-topos `Y : SSet.{max (u + 1) v}`
(`IsInfinityTopos.{u, v} Y`), every functor `F : PresheafAmbient.presheaves.{u, v} A ⟶ Y`
preserving `u`-small colimits admits a right adjoint
(`exists_rightAdjoint_of_preservesSmallColimits_isInfinityTopos`).

Combined with `isLeftExact_of_yoneda_isInfinityTopos` (HTT Proposition 6.1.5.2) and
`PresheafAmbient.categoricalEquivalences_yonedaRestriction` (HTT Theorem 5.1.5.6), when `D`
is a small quasicategory admitting finite limits (`AdmitsFiniteColimits D.op`), restriction
along `PresheafAmbient.yoneda.{u, v} D` yields a categorical equivalence between
`algebraicMorphisms (PresheafAmbient.presheaves.{u, v} D) Y` and `leftExactFunctors _ Y`
(`categoricalEquivalences_algebraicYonedaRestriction`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private instance : PreservesFiniteLimits (SSet.uliftFunctor.{v, u}) := by
  unfold SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance

private def pullbackCongr {S T : SSet.{u}} {f g : T ⟶ S} (h : f = g) (P : Over S) :
    (Over.pullback f).obj P ≅ (Over.pullback g).obj P :=
  eqToIso (by subst h; rfl)

private def pullbackCompIso {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (P : Over C) :
    (Over.pullback f).obj ((Over.pullback g).obj P) ≅ (Over.pullback (f ≫ g)).obj P := by
  let hpb := (IsPullback.of_hasPullback (pullback.snd P.hom g) f).paste_horiz
    (IsPullback.of_hasPullback P.hom g)
  exact Over.isoMk hpb.isoPullback hpb.isoPullback_hom_snd

private def opPullbackOverIso {A B C : SSet.{u}} (p : A ⟶ C) (f : B ⟶ C) :
    Over.mk (SSet.opFunctor.map ((Over.pullback f).obj (Over.mk p)).hom) ≅
      (Over.pullback (SSet.opFunctor.map f)).obj (Over.mk (SSet.opFunctor.map p)) := by
  let pbOp : IsPullback (SSet.opFunctor.map (pullback.fst p f))
      (SSet.opFunctor.map (pullback.snd p f))
      (SSet.opFunctor.map p) (SSet.opFunctor.map f) :=
    IsPullback.of_isLimit (isLimitPullbackConeMapOfIsLimit SSet.opFunctor.{u}
      pullback.condition (pullbackIsPullback p f))
  exact Over.isoMk pbOp.isoPullback pbOp.isoPullback_hom_snd

private def uliftPullbackOverIso {A B C : SSet.{u}} (p : A ⟶ C) (f : B ⟶ C) :
    Over.mk ((SSet.uliftFunctor.{v, u}).map ((Over.pullback f).obj (Over.mk p)).hom) ≅
      (Over.pullback ((SSet.uliftFunctor.{v, u}).map f)).obj
        (Over.mk ((SSet.uliftFunctor.{v, u}).map p)) := by
  let pbU : IsPullback ((SSet.uliftFunctor.{v, u}).map (pullback.fst p f))
      ((SSet.uliftFunctor.{v, u}).map (pullback.snd p f))
      ((SSet.uliftFunctor.{v, u}).map p) ((SSet.uliftFunctor.{v, u}).map f) :=
    IsPullback.of_isLimit (isLimitPullbackConeMapOfIsLimit SSet.uliftFunctor.{v, u}
      pullback.condition (pullbackIsPullback p f))
  exact Over.isoMk pbU.isoPullback pbU.isoPullback_hom_snd

private def opOpOverIso {A C : SSet.{u}} (p : A ⟶ C) :
    Over.mk p ≅ (Over.pullback (SSet.opFunctorCompOpFunctorIso.app C).inv).obj
      (Over.mk (SSet.opFunctor.map (SSet.opFunctor.map p))) := by
  have hpb : IsPullback (SSet.opFunctorCompOpFunctorIso.app A).inv p
      (SSet.opFunctor.map (SSet.opFunctor.map p)) (SSet.opFunctorCompOpFunctorIso.app C).inv :=
    IsPullback.of_horiz_isIso ⟨(SSet.opFunctorCompOpFunctorIso.inv.naturality p).symm⟩
  exact Over.isoMk hpb.isoPullback hpb.isoPullback_hom_snd

private def pullbackFstIsoOfIso {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ≅ Z) :
    pullback f g.hom ≅ X :=
  { hom := pullback.fst f g.hom
    inv := pullback.lift (𝟙 X) (f ≫ g.inv) (by simp)
    hom_inv_id := by apply pullback.hom_ext <;> simp [pullback.condition_assoc]
    inv_hom_id := by simp }

private def opOverTransferIso {A' Aop P Q : SSet.{u}} (eA : A'.op ≅ Aop)
    (p : P ⟶ A') (q : Q ⟶ Aop)
    (eOp : Over.mk (SSet.opFunctor.map p) ≅ (Over.pullback eA.hom).obj (Over.mk q)) :
    Over.mk p ≅
      (Over.pullback (((SSet.opFunctorCompOpFunctorIso.app A').symm ≪≫
        SSet.opFunctor.mapIso eA).hom)).obj (Over.mk (SSet.opFunctor.map q)) := by
  let eMid : P.op ≅ Q := (Over.forget _).mapIso eOp ≪≫ pullbackFstIsoOfIso q eA
  have hMidW : eMid.hom ≫ q = SSet.opFunctor.map p ≫ eA.hom := by
    dsimp only [eMid, Iso.trans_hom, pullbackFstIsoOfIso, Over.forget_map]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ eA.hom) eOp.hom.w
  let eOp2 : P ≅ Q.op := (SSet.opFunctorCompOpFunctorIso.app P).symm ≪≫ SSet.opFunctor.mapIso eMid
  have hComm : eOp2.hom ≫ SSet.opFunctor.map q =
      p ≫ ((SSet.opFunctorCompOpFunctorIso.app A').symm ≪≫ SSet.opFunctor.mapIso eA).hom := by
    dsimp only [eOp2, Iso.trans_hom, Functor.mapIso_hom]
    rw [Category.assoc, ← SSet.opFunctor.map_comp, hMidW, SSet.opFunctor.map_comp,
      ← Category.assoc]
    have hnat : p ≫ (SSet.opFunctorCompOpFunctorIso.app A').inv =
        (SSet.opFunctorCompOpFunctorIso.app P).inv ≫ SSet.opFunctor.map (SSet.opFunctor.map p) :=
      SSet.opFunctorCompOpFunctorIso.inv.naturality p
    change ((SSet.opFunctorCompOpFunctorIso.app P).inv ≫
      SSet.opFunctor.map (SSet.opFunctor.map p)) ≫ _ = _
    rw [← hnat, Category.assoc]
    rfl
  have hpb : IsPullback eOp2.hom p (SSet.opFunctor.map q)
      ((SSet.opFunctorCompOpFunctorIso.app A').symm ≪≫ SSet.opFunctor.mapIso eA).hom :=
    IsPullback.of_horiz_isIso ⟨hComm⟩
  exact Over.isoMk hpb.isoPullback hpb.isoPullback_hom_snd

private theorem hasSimplicialHomotopyInverse_of_iso {X Y : SSet.{u}} (e : X ≅ Y) :
    HasSimplicialHomotopyInverse e.hom :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms e.hom (MorphismProperty.of_isIso _ e.hom)

private theorem geometric_rightMappingSpaceMap_of_isFullyFaithful {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {k : C ⟶ D} (hk : SimplicialMap.IsFullyFaithful k)
    (x y : C _⦋0⦌) :
    simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap k x y) := by
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (rightMappingSpace (k.app (op ⦋0⦌) x) (k.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  exact ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan _)).2
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap k).1
      hk x y)

private theorem isFullyFaithful_op {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {k : C ⟶ D} (hk : SimplicialMap.IsFullyFaithful k) :
    SimplicialMap.IsFullyFaithful (SSet.opFunctor.map k) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  apply (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory _).2
  intro x y
  obtain ⟨x, rfl⟩ := (SSet.opObjEquiv (X := C)).symm.surjective x
  obtain ⟨y, rfl⟩ := (SSet.opObjEquiv (X := C)).symm.surjective y
  have : IsIso (homotopyHomMap k (x := y) (y := x) rfl rfl) :=
    (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory k).1 hk y x
  have hc : IsIso ((geometricHomOppositeIso y x).hom ≫ homotopyHomMap k rfl rfl) := inferInstance
  let j := (geometricHomOppositeIso (k.app _ y) (k.app _ x)).hom
  have hmj : homotopyHomMap (SSet.opFunctor.map k) (x := SSet.opObjEquiv.symm x)
      (y := SSet.opObjEquiv.symm y) (x' := SSet.opObjEquiv.symm (k.app _ x))
      (y' := SSet.opObjEquiv.symm (k.app _ y)) rfl rfl ≫ j =
      (geometricHomOppositeIso y x).hom ≫ homotopyHomMap k rfl rfl :=
    geometricHomOppositeIso_naturality k y x
  change IsIso (homotopyHomMap (SSet.opFunctor.map k) (x := SSet.opObjEquiv.symm x)
      (y := SSet.opObjEquiv.symm y) (x' := SSet.opObjEquiv.symm (k.app _ x))
      (y' := SSet.opObjEquiv.symm (k.app _ y)) rfl rfl)
  have : IsIso (homotopyHomMap (SSet.opFunctor.map k) (x := SSet.opObjEquiv.symm x)
      (y := SSet.opObjEquiv.symm y) (x' := SSet.opObjEquiv.symm (k.app _ x))
      (y' := SSet.opObjEquiv.symm (k.app _ y)) rfl rfl ≫ j) := hmj.symm ▸ hc
  exact IsIso.of_isIso_comp_right _ j

/-! ### Section 1: Right fibration zigzags and colimit-cone extension -/

/-- A zigzag of pointwise equivalences between right fibrations over `S`. -/
private def RightFibrationZigzag {S : SSet.{u}} (P Q : Over S) : Prop :=
  Relation.EqvGen (fun A B : Over S ↦ rightFibrations A.hom ∧ rightFibrations B.hom ∧
    ∃ f : A ⟶ B, RightFibrationPointwiseEquivalence f) P Q

private theorem rightFibrationPointwiseEquivalence_id {S : SSet.{u}} (P : Over S) :
    RightFibrationPointwiseEquivalence (𝟙 P) := by
  intro v
  have heq : vertexFiberMap P.hom P.hom (𝟙 P.left) (Category.id_comp P.hom) v =
      𝟙 (pullback P.hom v) := by
    apply pullback.hom_ext <;> simp [vertexFiberMap]
  change HasSimplicialHomotopyInverse (vertexFiberMap P.hom P.hom (𝟙 P.left) (Category.id_comp P.hom) v)
  rw [heq]
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms (𝟙 _) (MorphismProperty.of_isIso _ _)

private theorem rightFibrationPointwiseEquivalence_comp {S : SSet.{u}} {P Q R : Over S}
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom) (hr : rightFibrations R.hom)
    {f : P ⟶ Q} {g : Q ⟶ R}
    (hf : RightFibrationPointwiseEquivalence f) (hg : RightFibrationPointwiseEquivalence g) :
    RightFibrationPointwiseEquivalence (f ≫ g) := by
  intro v
  change HasSimplicialHomotopyInverse
    (vertexFiberMap P.hom R.hom (f.left ≫ g.left) (f ≫ g).w v)
  rw [← vertexFiberMap_comp P.hom Q.hom R.hom f.left g.left f.w g.w v]
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let A : KanHomotopyCategory.{u} := ⟨pullback P.hom v, kanComplex_pullback_of_rightFibrations _ hp _⟩
  let B : KanHomotopyCategory.{u} := ⟨pullback Q.hom v, kanComplex_pullback_of_rightFibrations _ hq _⟩
  let C : KanHomotopyCategory.{u} := ⟨pullback R.hom v, kanComplex_pullback_of_rightFibrations _ hr _⟩
  have : IsIso (KanHomotopyCategory.classOf (X := A) (Y := B)
      (vertexFiberMap P.hom Q.hom f.left f.w v)) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 (hf v)
  have : IsIso (KanHomotopyCategory.classOf (X := B) (Y := C)
      (vertexFiberMap Q.hom R.hom g.left g.w v)) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 (hg v)
  apply (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A) (Y := C) _).1
  rw [KanHomotopyCategory.classOf_comp (Y := B)]
  infer_instance

private theorem rightFibrationPointwiseEquivalence_of_comp_left {S : SSet.{u}} {P Q R : Over S}
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom) (hr : rightFibrations R.hom)
    {f : P ⟶ Q} {g : Q ⟶ R}
    (hf : RightFibrationPointwiseEquivalence f) (hfg : RightFibrationPointwiseEquivalence (f ≫ g)) :
    RightFibrationPointwiseEquivalence g := by
  intro v
  have hcomp := hfg v
  change HasSimplicialHomotopyInverse
    (vertexFiberMap P.hom R.hom (f.left ≫ g.left) (f ≫ g).w v) at hcomp
  rw [← vertexFiberMap_comp P.hom Q.hom R.hom f.left g.left f.w g.w v] at hcomp
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let A : KanHomotopyCategory.{u} := ⟨pullback P.hom v, kanComplex_pullback_of_rightFibrations _ hp _⟩
  let B : KanHomotopyCategory.{u} := ⟨pullback Q.hom v, kanComplex_pullback_of_rightFibrations _ hq _⟩
  let C : KanHomotopyCategory.{u} := ⟨pullback R.hom v, kanComplex_pullback_of_rightFibrations _ hr _⟩
  have : IsIso (KanHomotopyCategory.classOf (X := A) (Y := B)
      (vertexFiberMap P.hom Q.hom f.left f.w v)) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 (hf v)
  have hIsoComp : IsIso (KanHomotopyCategory.classOf (X := A) (Y := B)
        (vertexFiberMap P.hom Q.hom f.left f.w v) ≫
      KanHomotopyCategory.classOf (X := B) (Y := C)
        (vertexFiberMap Q.hom R.hom g.left g.w v)) := by
    rw [← KanHomotopyCategory.classOf_comp]
    exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hcomp
  exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := B) (Y := C) _).1
    (IsIso.of_isIso_comp_left (KanHomotopyCategory.classOf (X := A) (Y := B)
      (vertexFiberMap P.hom Q.hom f.left f.w v)) _)

private theorem rightFibrationPointwiseEquivalence_of_comp_right {S : SSet.{u}} {P Q R : Over S}
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom) (hr : rightFibrations R.hom)
    {f : P ⟶ Q} {g : Q ⟶ R}
    (hg : RightFibrationPointwiseEquivalence g) (hfg : RightFibrationPointwiseEquivalence (f ≫ g)) :
    RightFibrationPointwiseEquivalence f := by
  intro v
  have hcomp := hfg v
  change HasSimplicialHomotopyInverse
    (vertexFiberMap P.hom R.hom (f.left ≫ g.left) (f ≫ g).w v) at hcomp
  rw [← vertexFiberMap_comp P.hom Q.hom R.hom f.left g.left f.w g.w v] at hcomp
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let A : KanHomotopyCategory.{u} := ⟨pullback P.hom v, kanComplex_pullback_of_rightFibrations _ hp _⟩
  let B : KanHomotopyCategory.{u} := ⟨pullback Q.hom v, kanComplex_pullback_of_rightFibrations _ hq _⟩
  let C : KanHomotopyCategory.{u} := ⟨pullback R.hom v, kanComplex_pullback_of_rightFibrations _ hr _⟩
  have : IsIso (KanHomotopyCategory.classOf (X := B) (Y := C)
      (vertexFiberMap Q.hom R.hom g.left g.w v)) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 (hg v)
  have hIsoComp : IsIso (KanHomotopyCategory.classOf (X := A) (Y := B)
        (vertexFiberMap P.hom Q.hom f.left f.w v) ≫
      KanHomotopyCategory.classOf (X := B) (Y := C)
        (vertexFiberMap Q.hom R.hom g.left g.w v)) := by
    rw [← KanHomotopyCategory.classOf_comp]
    exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hcomp
  exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A) (Y := B) _).1
    (IsIso.of_isIso_comp_right _ (KanHomotopyCategory.classOf (X := B) (Y := C)
      (vertexFiberMap Q.hom R.hom g.left g.w v)))

private theorem exists_rightFibrationPointwiseEquivalence_of_zigzag_both {S : SSet.{u}}
    {P Q : Over S} (h : RightFibrationZigzag P Q) :
    (rightFibrations P.hom → rightFibrations Q.hom ∧
      ∃ f : P ⟶ Q, RightFibrationPointwiseEquivalence f) ∧
    (rightFibrations Q.hom → rightFibrations P.hom ∧
      ∃ g : Q ⟶ P, RightFibrationPointwiseEquivalence g) := by
  induction h with
  | refl A =>
    exact ⟨fun hA ↦ ⟨hA, 𝟙 A, rightFibrationPointwiseEquivalence_id A⟩,
      fun hA ↦ ⟨hA, 𝟙 A, rightFibrationPointwiseEquivalence_id A⟩⟩
  | rel A B hr =>
    obtain ⟨hA, hB, f, hf⟩ := hr
    have hInv : HasSimplicialHomotopyInverseOver f :=
      ((rightFibrationPointwiseEquivalence_tfae f hA hB).out 1 2).1 hf
    obtain ⟨r, h₁, h₂⟩ := hInv
    have hr_inv : HasSimplicialHomotopyInverseOver r := ⟨f, h₂, h₁⟩
    have hr' : RightFibrationPointwiseEquivalence r :=
      ((rightFibrationPointwiseEquivalence_tfae r hB hA).out 2 1).1 hr_inv
    exact ⟨fun _ ↦ ⟨hB, f, hf⟩, fun _ ↦ ⟨hA, r, hr'⟩⟩
  | symm A B _ ih => exact ⟨ih.2, ih.1⟩
  | trans A B C _ _ ih1 ih2 =>
    refine ⟨fun hA ↦ ?_, fun hC ↦ ?_⟩
    · obtain ⟨hB, f1, hf1⟩ := ih1.1 hA
      obtain ⟨hC, f2, hf2⟩ := ih2.1 hB
      exact ⟨hC, f1 ≫ f2, rightFibrationPointwiseEquivalence_comp hA hB hC hf1 hf2⟩
    · obtain ⟨hB, g2, hg2⟩ := ih2.2 hC
      obtain ⟨hA, g1, hg1⟩ := ih1.2 hB
      exact ⟨hA, g2 ≫ g1, rightFibrationPointwiseEquivalence_comp hC hB hA hg2 hg1⟩

private theorem exists_rightFibrationPointwiseEquivalence_of_zigzag {S : SSet.{u}}
    {P Q : Over S} (hp : rightFibrations P.hom) (h : RightFibrationZigzag P Q) :
    ∃ f : P ⟶ Q, RightFibrationPointwiseEquivalence f :=
  ((exists_rightFibrationPointwiseEquivalence_of_zigzag_both h).1 hp).2

private theorem rightFibrationPointwiseEquivalence_of_rlp_monomorphisms {S : SSet.{u}}
    {P Q : Over S} (f : P ⟶ Q) (hf : (monomorphisms SSet.{u}).rlp f.left) :
    RightFibrationPointwiseEquivalence f := fun v ↦
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    ((monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_vertexFiberMap P.hom Q.hom f.left f.w v) hf)

private theorem RightFibrationZigzag.of_iso {S : SSet.{u}} {P Q : Over S} (e : P ≅ Q)
    (hq : rightFibrations Q.hom) : RightFibrationZigzag P Q := by
  have hp : rightFibrations P.hom :=
    (rightFibrations.arrow_mk_iso_iff
      (Arrow.isoMk ((Over.forget S).mapIso e) (Iso.refl _) (by simp))).2 hq
  have : IsIso e.hom.left := ((Over.forget S).mapIso e).isIso_hom
  exact Relation.EqvGen.rel _ _ ⟨hp, hq, e.hom,
    rightFibrationPointwiseEquivalence_of_rlp_monomorphisms e.hom
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations.of_isIso e.hom.left)⟩

private theorem RightFibrationZigzag.of_trivialKan {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q)
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom)
    (hf : trivialKanFibrations f.left) : RightFibrationZigzag P Q :=
  Relation.EqvGen.rel _ _ ⟨hp, hq, f,
    rightFibrationPointwiseEquivalence_of_rlp_monomorphisms f
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ hf)⟩

private theorem RightFibrationZigzag.baseChange {S T : SSet.{u}} (b : T ⟶ S) {P Q : Over S}
    (h : RightFibrationZigzag P Q) :
    RightFibrationZigzag ((Over.pullback b).obj P) ((Over.pullback b).obj Q) := by
  induction h with
  | refl A => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  | rel A B hr =>
    obtain ⟨hA, hB, f, hf⟩ := hr
    have hAp : rightFibrations ((Over.pullback b).obj A).hom :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback A.hom b) hA
    have hBp : rightFibrations ((Over.pullback b).obj B).hom :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback B.hom b) hB
    refine Relation.EqvGen.rel _ _ ⟨hAp, hBp, (Over.pullback b).map f, fun v ↦ ?_⟩
    let eA := pullbackLeftPullbackSndIso A.hom b v
    let eB := pullbackLeftPullbackSndIso B.hom b v
    have hcomm : vertexFiberMap ((Over.pullback b).obj A).hom ((Over.pullback b).obj B).hom
        ((Over.pullback b).map f).left ((Over.pullback b).map f).w v ≫ eB.hom =
        eA.hom ≫ vertexFiberMap A.hom B.hom f.left f.w (v ≫ b) := by
      apply pullback.hom_ext
      · simp [eA, eB, pullbackLeftPullbackSndIso, vertexFiberMap, Over.pullback]
      · simp [eA, eB, pullbackLeftPullbackSndIso, vertexFiberMap, Over.pullback]
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    let : (pullback ((Over.pullback b).obj A).hom v).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hAp _
    let : (pullback ((Over.pullback b).obj B).hom v).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hBp _
    let : (pullback A.hom (v ≫ b)).KanComplex := kanComplex_pullback_of_rightFibrations _ hA _
    let : (pullback B.hom (v ≫ b)).KanComplex := kanComplex_pullback_of_rightFibrations _ hB _
    exact (homotopyInverse_iff_of_square hcomm
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms eA.hom (MorphismProperty.of_isIso _ _))
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms eB.hom (MorphismProperty.of_isIso _ _))).2
      (hf (v ≫ b))

/-- Opposite of a `LeftFibrationCovariantZigzag` is a `RightFibrationZigzag`. -/
private theorem RightFibrationZigzag.of_leftFibrationCovariantZigzag_op {S : SSet.{u}}
    {P Q : Over S} (h : LeftFibrationCovariantZigzag P Q) :
    RightFibrationZigzag (Over.mk (SSet.opFunctor.map P.hom))
      (Over.mk (SSet.opFunctor.map Q.hom)) := by
  induction h with
  | refl A => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  | rel A B hr =>
    obtain ⟨hA, hB, f, hf⟩ := hr
    have hAop : rightFibrations (SSet.opFunctor.map A.hom) :=
      (leftFibrations_iff_op_rightFibrations A.hom).1 hA
    have hBop : rightFibrations (SSet.opFunctor.map B.hom) :=
      (leftFibrations_iff_op_rightFibrations B.hom).1 hB
    let fop : Over.mk (SSet.opFunctor.map A.hom) ⟶ Over.mk (SSet.opFunctor.map B.hom) :=
      Over.homMk (SSet.opFunctor.map f.left) (by
        change SSet.opFunctor.map f.left ≫ SSet.opFunctor.map B.hom = SSet.opFunctor.map A.hom
        rw [← SSet.opFunctor.map_comp, f.w])
    have hcontra : contravariantHEquivalences S.op fop :=
      contravariantHEquivalences_op_of_covariantHEquivalences f hf
    exact Relation.EqvGen.rel _ _ ⟨hAop, hBop, fop,
      (contravariantHEquivalences_iff_rightFibrationPointwiseEquivalence fop hAop hBop).1 hcontra⟩

/-- Universe lift preserves `RightFibrationZigzag`. -/
private theorem RightFibrationZigzag.of_ulift {S : SSet.{u}} {P Q : Over S}
    (h : RightFibrationZigzag P Q) :
    RightFibrationZigzag
      (Over.mk ((SSet.uliftFunctor.{v, u}).map P.hom))
      (Over.mk ((SSet.uliftFunctor.{v, u}).map Q.hom)) := by
  let U := SSet.uliftFunctor.{v, u}
  induction h with
  | refl A => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  | rel A B hr =>
    obtain ⟨hA, hB, f, hf⟩ := hr
    have hAu : rightFibrations (U.map A.hom) := rightFibrations_ulift.{u, v} hA
    have hBu : rightFibrations (U.map B.hom) := rightFibrations_ulift.{u, v} hB
    let fu : Over.mk (U.map A.hom) ⟶ Over.mk (U.map B.hom) :=
      Over.homMk (U.map f.left) (by
        change U.map f.left ≫ U.map B.hom = U.map A.hom
        rw [← U.map_comp, f.w])
    refine Relation.EqvGen.rel _ _ ⟨hAu, hBu, fu, fun v ↦ ?_⟩
    let v₀ : (Δ[0] : SSet.{u}) ⟶ S :=
      SSet.const (SSet.yonedaEquiv v).down
    have hv : (uliftStdIso.{u, v} ⦋0⦌).inv ≫ U.map v₀ = v := by
      rw [IndAmbient.lift_const]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      rfl
    have hfib : HasSimplicialHomotopyInverse (vertexFiberMap A.hom B.hom f.left f.w v₀) := hf v₀
    let pbA : IsPullback (U.map (pullback.fst A.hom v₀))
        (U.map (pullback.snd A.hom v₀) ≫ (uliftStdIso.{u, v} ⦋0⦌).hom) (U.map A.hom) v := by
      have h1 : IsPullback (U.map (pullback.fst A.hom v₀)) (U.map (pullback.snd A.hom v₀))
          (U.map A.hom) (U.map v₀) :=
        IsPullback.of_isLimit (isLimitPullbackConeMapOfIsLimit U _ (pullbackIsPullback A.hom v₀))
      exact IsPullback.of_iso h1 (Iso.refl _) (Iso.refl _) (uliftStdIso.{u, v} ⦋0⦌) (Iso.refl _)
        (by simp) (by simp) (by simp)
        (by rw [Iso.refl_hom, Category.comp_id, ← hv, Iso.hom_inv_id_assoc])
    let pbB : IsPullback (U.map (pullback.fst B.hom v₀))
        (U.map (pullback.snd B.hom v₀) ≫ (uliftStdIso.{u, v} ⦋0⦌).hom) (U.map B.hom) v := by
      have h1 : IsPullback (U.map (pullback.fst B.hom v₀)) (U.map (pullback.snd B.hom v₀))
          (U.map B.hom) (U.map v₀) :=
        IsPullback.of_isLimit (isLimitPullbackConeMapOfIsLimit U _ (pullbackIsPullback B.hom v₀))
      exact IsPullback.of_iso h1 (Iso.refl _) (Iso.refl _) (uliftStdIso.{u, v} ⦋0⦌) (Iso.refl _)
        (by simp) (by simp) (by simp)
        (by rw [Iso.refl_hom, Category.comp_id, ← hv, Iso.hom_inv_id_assoc])
    let eA : U.obj (pullback A.hom v₀) ≅ pullback (U.map A.hom) v := pbA.isoPullback
    let eB : U.obj (pullback B.hom v₀) ≅ pullback (U.map B.hom) v := pbB.isoPullback
    have hcomm : U.map (vertexFiberMap A.hom B.hom f.left f.w v₀) ≫ eB.hom =
        eA.hom ≫ vertexFiberMap (U.map A.hom) (U.map B.hom) fu.left fu.w v := by
      apply pullback.hom_ext
      · simp only [eA, eB, Category.assoc, IsPullback.isoPullback_hom_fst,
          vertexFiberMap, pullback.lift_fst, ← U.map_comp, fu, Over.homMk_left]
        rw [U.map_comp, ← Category.assoc, IsPullback.isoPullback_hom_fst]
      · simp only [eA, eB, Category.assoc, IsPullback.isoPullback_hom_snd,
          vertexFiberMap, pullback.lift_snd, ← U.map_comp_assoc]
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    let : (Δ[0] : SSet.{max u v}).KanComplex := kanComplex_standardPoint
    let : (pullback A.hom v₀).KanComplex := kanComplex_pullback_of_rightFibrations _ hA _
    let : (pullback B.hom v₀).KanComplex := kanComplex_pullback_of_rightFibrations _ hB _
    let : (U.obj (pullback A.hom v₀)).KanComplex := (kanComplex_ulift_iff _).2 inferInstance
    let : (U.obj (pullback B.hom v₀)).KanComplex := (kanComplex_ulift_iff _).2 inferInstance
    let : (pullback (U.map A.hom) v).KanComplex := kanComplex_pullback_of_rightFibrations _ hAu _
    let : (pullback (U.map B.hom) v).KanComplex := kanComplex_pullback_of_rightFibrations _ hBu _
    have hUfib : HasSimplicialHomotopyInverse (U.map (vertexFiberMap A.hom B.hom f.left f.w v₀)) :=
      (homotopyInverse_ulift_iff.{u, v} _).2 hfib
    exact (homotopyInverse_iff_of_square hcomm
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms eA.hom (MorphismProperty.of_isIso _ _))
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms eB.hom (MorphismProperty.of_isIso _ _))).1
      hUfib

/-- Pulling back a right fibration along two homotopic maps into a quasicategory yields
zigzags of pointwise equivalences. -/
private theorem RightFibrationZigzag.pullback_areHomotopic {K C : SSet.{u}} [C.Quasicategory]
    {P : Over C} (hP : rightFibrations P.hom) {f g : K ⟶ C} (hfg : AreHomotopic f g) :
    RightFibrationZigzag ((Over.pullback f).obj P) ((Over.pullback g).obj P) := by
  let : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 hfg
  let : C.op.Quasicategory := quasicategory_op
  have hPop : leftFibrations (SSet.opFunctor.map P.hom) :=
    (rightFibrations_iff_op_leftFibrations P.hom).1 hP
  let i₀ : K ⟶ K ⊗ SSet.coherentIso.{u} := lift (𝟙 K) (SSet.const SSet.coherentIso.x₀)
  let i₁ : K ⟶ K ⊗ SSet.coherentIso.{u} := lift (𝟙 K) (SSet.const SSet.coherentIso.x₁)
  let eOpProd : (K ⊗ SSet.coherentIso.{u}).op ≅ K.op ⊗ SSet.coherentIso.{u} :=
    opProdIso K SSet.coherentIso.{u} ≪≫ (K.op ◁ᵢ coherentIsoOpIso)
  let eOpK : K.op.op ≅ K := SSet.opFunctorCompOpFunctorIso.app K
  let Hop : K.op ⊗ SSet.coherentIso.{u} ⟶ C.op := eOpProd.inv ≫ SSet.opFunctor.map H
  have hHop₀ : lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₀) ≫ Hop = SSet.opFunctor.map f := by
    have hEnd : lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₀) ≫ eOpProd.inv =
        SSet.opFunctor.map i₀ := by
      apply (cancel_mono eOpProd.hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      · apply (SSet.coherentIso.homEquivVertices _).injective
        funext v
        exact (congrFun ((SSet.coherentIso.homEquivVertices _).apply_symm_apply _) _).symm
    rw [← Category.assoc, hEnd, ← SSet.opFunctor.map_comp, h₀]
  have hHop₁ : lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₁) ≫ Hop = SSet.opFunctor.map g := by
    have hEnd : lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₁) ≫ eOpProd.inv =
        SSet.opFunctor.map i₁ := by
      apply (cancel_mono eOpProd.hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      · apply (SSet.coherentIso.homEquivVertices _).injective
        funext v
        exact (congrFun ((SSet.coherentIso.homEquivVertices _).apply_symm_apply _) _).symm
    rw [← Category.assoc, hEnd, ← SSet.opFunctor.map_comp, h₁]
  let Qop := (Over.pullback Hop).obj (Over.mk (SSet.opFunctor.map P.hom))
  have hQop : leftFibrations Qop.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hPop
  have hz01 : LeftFibrationCovariantZigzag
      ((Over.pullback (lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₀))).obj Qop)
      ((Over.pullback (lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₁))).obj Qop) :=
    Relation.EqvGen.trans _ _ _
      (endpoint_zigzag Qop.hom hQop SSet.coherentIso.x₀)
      (Relation.EqvGen.symm _ _ (endpoint_zigzag Qop.hom hQop SSet.coherentIso.x₁))
  have hcomp0 : LeftFibrationCovariantZigzag
      ((Over.pullback (SSet.opFunctor.map f)).obj (Over.mk (SSet.opFunctor.map P.hom)))
      ((Over.pullback (lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₀))).obj Qop) := by
    have hlf : leftFibrations ((Over.pullback (lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₀))).obj Qop).hom :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hQop
    have hIso : (Over.pullback (SSet.opFunctor.map f)).obj (Over.mk (SSet.opFunctor.map P.hom)) ≅
        (Over.pullback (lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₀))).obj Qop :=
      pullbackCongr hHop₀.symm _ ≪≫ (Over.pullbackComp _ Hop).app _
    exact LeftFibrationCovariantZigzag.of_iso hIso hlf
  have hcomp1 : LeftFibrationCovariantZigzag
      ((Over.pullback (lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₁))).obj Qop)
      ((Over.pullback (SSet.opFunctor.map g)).obj (Over.mk (SSet.opFunctor.map P.hom))) := by
    have hlf : leftFibrations ((Over.pullback (SSet.opFunctor.map g)).obj (Over.mk (SSet.opFunctor.map P.hom))).hom :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hPop
    have hIso : (Over.pullback (lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₁))).obj Qop ≅
        (Over.pullback (SSet.opFunctor.map g)).obj (Over.mk (SSet.opFunctor.map P.hom)) :=
      ((Over.pullbackComp _ Hop).app _).symm ≪≫ pullbackCongr hHop₁ _
    exact LeftFibrationCovariantZigzag.of_iso hIso hlf
  have hzOp : LeftFibrationCovariantZigzag
      ((Over.pullback (SSet.opFunctor.map f)).obj (Over.mk (SSet.opFunctor.map P.hom)))
      ((Over.pullback (SSet.opFunctor.map g)).obj (Over.mk (SSet.opFunctor.map P.hom))) :=
    Relation.EqvGen.trans _ _ _ hcomp0 (Relation.EqvGen.trans _ _ _ hz01 hcomp1)
  have hzOpOp := RightFibrationZigzag.of_leftFibrationCovariantZigzag_op hzOp
  have hUnop (a : K ⟶ C) : RightFibrationZigzag ((Over.pullback a).obj P)
      ((Over.pullback eOpK.inv).obj
        (Over.mk (SSet.opFunctor.map ((Over.pullback (SSet.opFunctor.map a)).obj
          (Over.mk (SSet.opFunctor.map P.hom))).hom))) := by
    let pbOp : IsPullback (SSet.opFunctor.map (pullback.fst P.hom a))
        (SSet.opFunctor.map (pullback.snd P.hom a))
        (SSet.opFunctor.map P.hom) (SSet.opFunctor.map a) :=
      IsPullback.of_isLimit (isLimitPullbackConeMapOfIsLimit SSet.opFunctor.{u}
        pullback.condition (pullbackIsPullback P.hom a))
    let e1 : Over.mk (SSet.opFunctor.map ((Over.pullback a).obj P).hom) ≅
        (Over.pullback (SSet.opFunctor.map a)).obj (Over.mk (SSet.opFunctor.map P.hom)) :=
      Over.isoMk pbOp.isoPullback pbOp.isoPullback_hom_snd
    let e2 : Over.mk (SSet.opFunctor.map (SSet.opFunctor.map ((Over.pullback a).obj P).hom)) ≅
        Over.mk (SSet.opFunctor.map ((Over.pullback (SSet.opFunctor.map a)).obj
          (Over.mk (SSet.opFunctor.map P.hom))).hom) :=
      Over.isoMk (SSet.opFunctor.mapIso ((Over.forget _).mapIso e1))
        (by
          change SSet.opFunctor.map e1.hom.left ≫ SSet.opFunctor.map _ = SSet.opFunctor.map _
          rw [← SSet.opFunctor.map_comp, e1.hom.w]
          rfl)
    have hpb3 : IsPullback ((SSet.opFunctorCompOpFunctorIso.app _).inv)
        ((Over.pullback a).obj P).hom
        (SSet.opFunctor.map (SSet.opFunctor.map ((Over.pullback a).obj P).hom)) eOpK.inv := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      exact (SSet.opFunctorCompOpFunctorIso.inv.naturality ((Over.pullback a).obj P).hom).symm
    let e3' : ((Over.pullback a).obj P) ≅
        (Over.pullback eOpK.inv).obj
          (Over.mk (SSet.opFunctor.map (SSet.opFunctor.map ((Over.pullback a).obj P).hom))) :=
      Over.isoMk hpb3.isoPullback hpb3.isoPullback_hom_snd
    let eTot := e3' ≪≫ (Over.pullback eOpK.inv).mapIso e2
    have hR : rightFibrations ((Over.pullback eOpK.inv).obj
        (Over.mk (SSet.opFunctor.map ((Over.pullback (SSet.opFunctor.map a)).obj
          (Over.mk (SSet.opFunctor.map P.hom))).hom))).hom :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((leftFibrations_iff_op_rightFibrations _).1
          (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hPop))
    exact RightFibrationZigzag.of_iso eTot hR
  exact Relation.EqvGen.trans _ _ _ (hUnop f)
    (Relation.EqvGen.trans _ _ _ (RightFibrationZigzag.baseChange eOpK.inv hzOpOp)
      (Relation.EqvGen.symm _ _ (hUnop g)))

/-- Restricting sections of a right fibration along `simplicialJoinInr K Δ[0]` is a homotopy
equivalence (in fact a trivial Kan fibration). -/
private theorem hasSimplicialHomotopyInverse_sectionSpaceRestriction_joinInr
    {K C X : SSet.{u}} (p : X ⟶ C) (hp : rightFibrations p)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction (simplicialJoinInr K Δ[0]) p q) := by
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  intro A B i hi
  let : Mono i := hi
  have hRA : rightAnodyneExtensions (simplicialJoinInr K (Δ[0] : SSet.{u})) :=
    rightAnodyneExtensions_simplicialJoinInr_point K
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet)
    (simplicialJoinInr K (Δ[0] : SSet.{u})) i
  have hPush : rightAnodyneExtensions sq₁₂.ι := by
    let e : Arrow.mk sq₁₂.ι ≅ Arrow.mk sq₁₂.flipTensor.ι := Arrow.isoMk (Iso.refl _) (β_ _ _)
    exact (rightFibrations.llp.arrow_mk_iso_iff e).2
      (rightAnodyneExtensions_cartesianPushoutProduct hRA sq₁₂.flipTensor)
  constructor
  intro a b sq
  let a' : (simplicialJoin K Δ[0] ⊗ A) ⟶ X := (sectionSpaceHomEquiv p q A a).val
  let b' : (Δ[0] ⊗ B) ⟶ X :=
    (sectionSpaceHomEquiv p (simplicialJoinInr K Δ[0] ≫ q) B b).val
  have hcompat : (simplicialJoinInr K Δ[0] ▷ A) ≫ a' = (Δ[0] ◁ i) ≫ b' := by
    have h1 := congrArg (fun m ↦ (sectionSpaceHomEquiv p (simplicialJoinInr K Δ[0] ≫ q) A m).val) sq.w
    rw [sectionSpaceHomEquiv_comp_restriction] at h1
    have h2 : (sectionSpaceHomEquiv p (simplicialJoinInr K Δ[0] ≫ q) A (i ≫ b)).val =
        (Δ[0] ◁ i) ≫ b' :=
      sectionSpaceHomEquiv_comp_parameter p (simplicialJoinInr K Δ[0] ≫ q) b i
    rw [h2] at h1
    exact h1
  let g : sq₁₂.pt ⟶ X := sq₁₂.isPushout.desc a' b' hcompat
  have hsq : CommSq g sq₁₂.ι p (fst (simplicialJoin K Δ[0]) B ≫ q) := by
    constructor
    apply sq₁₂.isPushout.hom_ext
    · rw [sq₁₂.isPushout.inl_desc_assoc, sq₁₂.inl_ι_assoc, (sectionSpaceHomEquiv p q A a).property]
      change fst (simplicialJoin K Δ[0]) A ≫ q = (simplicialJoin K Δ[0] ◁ i) ≫ fst _ B ≫ q
      rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [sq₁₂.isPushout.inr_desc_assoc, sq₁₂.inr_ι_assoc,
        (sectionSpaceHomEquiv p (simplicialJoinInr K Δ[0] ≫ q) B b).property]
      change fst Δ[0] B ≫ simplicialJoinInr K Δ[0] ≫ q = (simplicialJoinInr K Δ[0] ▷ B) ≫ fst _ B ≫ q
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc]
  obtain ⟨l⟩ := ((hPush p hp).sq_hasLift hsq).exists_lift
  let lSec : B ⟶ sectionSpace p q := (sectionSpaceHomEquiv p q B).symm ⟨l.l, l.fac_right⟩
  refine ⟨⟨lSec, ?_, ?_⟩⟩
  · apply (sectionSpaceHomEquiv p q A).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    have hl := congrArg (sq₁₂.inl ≫ ·) l.fac_left
    rw [sq₁₂.inl_ι_assoc, sq₁₂.isPushout.inl_desc] at hl
    exact hl
  · apply (sectionSpaceHomEquiv p (simplicialJoinInr K Δ[0] ≫ q) B).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction, Equiv.apply_symm_apply]
    have hl := congrArg (sq₁₂.inr ≫ ·) l.fac_left
    rw [sq₁₂.inr_ι_assoc, sq₁₂.isPushout.inr_desc] at hl
    exact hl

set_option maxHeartbeats 400000 in
/-- **Step A (Colimit-cone extension of pointwise equivalences).** Let `c : K▹ ⟶ C` be a colimit
cone in `C` preserved by `F : C ⟶ D`, and let `q : (E_y)_{/e} ⟶ E_y` over `C` be the projection
from the overcategory of a vertex `e` of `E_y = C ×_D D_{/y}`. If `q` is a homotopy equivalence
on vertex fibers over every vertex in the base of `c`, then `q` is also a homotopy equivalence
on the vertex fiber over the apex of `c`. -/
private theorem hasSimplicialHomotopyInverse_vertexFiberMap_apex_of_colimit
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (hc : IsColimitDiagram c)
    (F : C ⟶ D) (hcF : IsColimitDiagram (c ≫ F)) (y : D _⦋0⦌)
    (e : (pullback (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D)) F) _⦋0⦌)
    (hBase : ∀ k : K _⦋0⦌,
      let py := pullback.snd (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D)) F
      let qe := simplicialOvercategoryProjection (SSet.const e : Δ[0] ⟶ _)
      HasSimplicialHomotopyInverse (vertexFiberMap (qe ≫ py) py qe rfl
        (SSet.const ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)))) :
    let py := pullback.snd (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D)) F
    let qe := simplicialOvercategoryProjection (SSet.const e : Δ[0] ⟶ _)
    HasSimplicialHomotopyInverse (vertexFiberMap (qe ≫ py) py qe rfl
      (simplicialRightConePoint.app K ≫ c)) := by
  intro py qe
  let pyD := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D)
  have hpyD : rightFibrations pyD :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hpy : rightFibrations py :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback pyD F) hpyD
  let : SSet.InnerFibration py := (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hpy)
  let : (pullback pyD F).Quasicategory := SSet.quasicategory_of_innerFibration py
  have hqe : rightFibrations qe :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hqepy : rightFibrations (qe ≫ py) := rightFibrations.comp_mem _ _ hqe hpy
  let P : Over C := Over.mk (qe ≫ py)
  let Q : Over C := Over.mk py
  let f : P ⟶ Q := Over.homMk qe rfl
  let Gy : C _⦋0⦌ := py.app (op ⦋0⦌) e
  have hConstGy : (SSet.const e : Δ[0] ⟶ _) ≫ py = SSet.const Gy := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  let rGy := simplicialOvercategoryProjection ((SSet.const e : Δ[0] ⟶ _) ≫ py)
  have hrGy : rightFibrations rGy :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  let s : P ⟶ Over.mk rGy :=
    Over.homMk (simplicialOvercategoryPostcomp (SSet.const e) py)
      (by
        simpa [P, rGy, simplicialOvercategoryPostcomp] using
          simplicialOvercategoryChange_projection (SSet.const e) (𝟙 Δ[0]) py (Category.id_comp _))
  have hs_triv : trivialKanFibrations s.left :=
    trivialKanFibrations_pointOvercategoryPostcomp
      ((isRightFibration_iff_rightFibrations py).2 hpy) (SSet.const e)
  have hs_sec : RightFibrationSectionEquivalence s :=
    ((rightFibrationPointwiseEquivalence_tfae s hqepy hrGy).out 1 3).1
      (rightFibrationPointwiseEquivalence_of_rlp_monomorphisms s
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hs_triv))
  -- 1. Section restriction `c ↦ inl ≫ c` is a homotopy equivalence for `P` (via `s : P ⟶ C_{/Gy}`).
  have hRestrP : HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialJoinInl K Δ[0]) P.hom c) := by
    apply (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence s hs_sec c
      (simplicialJoinInl K Δ[0])).2
    change HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialJoinInl K Δ[0])
        (simplicialOvercategoryProjection ((SSet.const e : Δ[0] ⟶ _) ≫ py)) c)
    rw [hConstGy]
    exact (isColimitDiagram_iff_representableSectionRestriction c).1 hc Gy
  -- 2. Section restriction `c ↦ inl ≫ c` is a homotopy equivalence for `Q = F^*(D_{/y})`.
  have hRestrQ : HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialJoinInl K Δ[0]) Q.hom c) := by
    let pbSec (A : SSet.{u}) (b : A ⟶ C) : sectionSpace Q.hom b ≅ sectionSpace pyD (b ≫ F) :=
      { hom := (sectionSpaceHomEquiv pyD (b ≫ F) (sectionSpace Q.hom b)).symm
          ⟨(sectionSpaceHomEquiv Q.hom b _ (𝟙 _)).val ≫ pullback.fst pyD F, by
            rw [Category.assoc, pullback.condition, ← Category.assoc]
            exact (congrArg (· ≫ F) (sectionSpaceHomEquiv Q.hom b _ (𝟙 _)).property).trans
              (Category.assoc _ _ _)⟩
        inv := (sectionSpaceHomEquiv Q.hom b (sectionSpace pyD (b ≫ F))).symm
          ⟨pullback.lift (sectionSpaceHomEquiv pyD (b ≫ F) _ (𝟙 _)).val (fst A _ ≫ b)
            (by rw [(sectionSpaceHomEquiv pyD (b ≫ F) _ (𝟙 _)).property, Category.assoc]),
            by exact pullback.lift_snd _ _ _⟩
        hom_inv_id := by
          apply (sectionSpaceHomEquiv Q.hom b _).injective
          apply Subtype.ext
          rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst]
            have h1 := sectionSpaceHomEquiv_comp_parameter pyD (b ≫ F) (𝟙 _)
              ((sectionSpaceHomEquiv pyD (b ≫ F) (sectionSpace Q.hom b)).symm
                ⟨(sectionSpaceHomEquiv Q.hom b _ (𝟙 _)).val ≫ pullback.fst pyD F, by
                  rw [Category.assoc, pullback.condition, ← Category.assoc]
                  exact (congrArg (· ≫ F) (sectionSpaceHomEquiv Q.hom b _ (𝟙 _)).property).trans
                    (Category.assoc _ _ _)⟩)
            rw [Category.comp_id, Equiv.apply_symm_apply] at h1
            exact h1.symm
          · simp only [Category.assoc, pullback.lift_snd,
              CartesianMonoidalCategory.whiskerLeft_fst_assoc]
            exact (sectionSpaceHomEquiv Q.hom b _ (𝟙 _)).property.symm
        inv_hom_id := by
          apply (sectionSpaceHomEquiv pyD (b ≫ F) _).injective
          apply Subtype.ext
          rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, ← Category.assoc]
          have h1 := sectionSpaceHomEquiv_comp_parameter Q.hom b (𝟙 _)
            ((sectionSpaceHomEquiv Q.hom b (sectionSpace pyD (b ≫ F))).symm
              ⟨pullback.lift (sectionSpaceHomEquiv pyD (b ≫ F) _ (𝟙 _)).val (fst A _ ≫ b)
                (by rw [(sectionSpaceHomEquiv pyD (b ≫ F) _ (𝟙 _)).property, Category.assoc]),
                pullback.lift_snd _ _ _⟩)
          rw [Category.comp_id, Equiv.apply_symm_apply] at h1
          rw [← h1, pullback.lift_fst] }
    have hcomm : sectionSpaceRestriction (simplicialJoinInl K Δ[0]) Q.hom c ≫
        (pbSec K (simplicialJoinInl K Δ[0] ≫ c)).hom =
        (pbSec (simplicialJoin K Δ[0]) c).hom ≫
          sectionSpaceRestriction (simplicialJoinInl K Δ[0]) pyD (c ≫ F) ≫
            eqToHom (congrArg (sectionSpace pyD) (Category.assoc _ _ _).symm) := by
      apply (sectionSpaceHomEquiv pyD ((simplicialJoinInl K Δ[0] ≫ c) ≫ F) _).injective
      apply Subtype.ext
      rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, ← Category.assoc]
      have h1 := sectionSpaceHomEquiv_comp_parameter Q.hom (simplicialJoinInl K Δ[0] ≫ c) (𝟙 _)
        (sectionSpaceRestriction (simplicialJoinInl K Δ[0]) Q.hom c)
      rw [Category.comp_id] at h1
      rw [← h1]
      have h2 := sectionSpaceHomEquiv_comp_restriction Q.hom c (simplicialJoinInl K Δ[0]) (𝟙 _)
      rw [Category.id_comp] at h2
      rw [h2]
      have hR : ∀ (b' : K ⟶ D) (hb' : simplicialJoinInl K Δ[0] ≫ (c ≫ F) = b'),
          (sectionSpaceHomEquiv pyD b' _
            ((pbSec (simplicialJoin K Δ[0]) c).hom ≫
              sectionSpaceRestriction (simplicialJoinInl K Δ[0]) pyD (c ≫ F) ≫
                eqToHom (congrArg (sectionSpace pyD) hb'))).val =
          (simplicialJoinInl K Δ[0] ▷ _) ≫ (sectionSpaceHomEquiv Q.hom c _ (𝟙 _)).val ≫
            pullback.fst pyD F := by
        intro b' hb'
        subst hb'
        rw [eqToHom_refl, Category.comp_id, sectionSpaceHomEquiv_comp_restriction]
        dsimp only [pbSec]
        rw [Equiv.apply_symm_apply]
      rw [hR ((simplicialJoinInl K Δ[0] ≫ c) ≫ F) (Category.assoc _ _ _).symm, Category.assoc]
    let : (sectionSpace Q.hom c).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpy c
    let : (sectionSpace Q.hom (simplicialJoinInl K Δ[0] ≫ c)).KanComplex :=
      sectionSpace_kanComplex_of_rightFibration _ hpy _
    let : (sectionSpace pyD (c ≫ F)).KanComplex :=
      sectionSpace_kanComplex_of_rightFibration _ hpyD _
    let : (sectionSpace pyD (simplicialJoinInl K Δ[0] ≫ c ≫ F)).KanComplex :=
      sectionSpace_kanComplex_of_rightFibration _ hpyD _
    let : (sectionSpace pyD ((simplicialJoinInl K Δ[0] ≫ c) ≫ F)).KanComplex :=
      sectionSpace_kanComplex_of_rightFibration _ hpyD _
    have hRestrEq : HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialJoinInl K Δ[0]) pyD (c ≫ F) ≫
          eqToHom (congrArg (sectionSpace pyD) (Category.assoc _ _ _).symm)) := by
      have aux : ∀ (b' : K ⟶ D) (hb' : simplicialJoinInl K Δ[0] ≫ (c ≫ F) = b'),
          HasSimplicialHomotopyInverse
            (sectionSpaceRestriction (simplicialJoinInl K Δ[0]) pyD (c ≫ F) ≫
              eqToHom (congrArg (sectionSpace pyD) hb')) := by
        intro b' hb'
        subst hb'
        simpa using (isColimitDiagram_iff_representableSectionRestriction (c ≫ F)).1 hcF y
      exact aux ((simplicialJoinInl K Δ[0] ≫ c) ≫ F) (Category.assoc _ _ _).symm
    exact (homotopyInverse_iff_of_square hcomm
      (hasSimplicialHomotopyInverse_of_iso (pbSec _ c))
      (hasSimplicialHomotopyInverse_of_iso (pbSec K _))).2 hRestrEq
  -- 3. Postcomposition with `f` on sections over the base `inl ≫ c` is a homotopy equivalence.
  have hPostBase : HasSimplicialHomotopyInverse
      (sectionSpacePostcompose P.hom Q.hom f.left f.w (simplicialJoinInl K Δ[0] ≫ c)) := by
    let b := simplicialJoinInl K Δ[0] ≫ c
    let Pb := (Over.pullback b).obj P
    let Qb := (Over.pullback b).obj Q
    let fb : Pb ⟶ Qb := (Over.pullback b).map f
    have hPb : rightFibrations Pb.hom :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback P.hom b) hqepy
    have hQb : rightFibrations Qb.hom :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback Q.hom b) hpy
    have hfb_pt : RightFibrationPointwiseEquivalence fb := fun v ↦ by
      let k := SSet.yonedaEquiv v
      have hv : v ≫ b = SSet.const (b.app (op ⦋0⦌) k) := by
        rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      let eP := pullbackLeftPullbackSndIso P.hom b v
      let eQ := pullbackLeftPullbackSndIso Q.hom b v
      have hcomm : vertexFiberMap Pb.hom Qb.hom fb.left fb.w v ≫ eQ.hom =
          eP.hom ≫ vertexFiberMap P.hom Q.hom f.left f.w (v ≫ b) := by
        apply pullback.hom_ext
        · simp [Pb, Qb, fb, eP, eQ, pullbackLeftPullbackSndIso, vertexFiberMap, Over.pullback]
        · simp [Pb, Qb, fb, eP, eQ, pullbackLeftPullbackSndIso, vertexFiberMap, Over.pullback]
      let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
      let : (pullback Pb.hom v).KanComplex := kanComplex_pullback_of_rightFibrations _ hPb _
      let : (pullback Qb.hom v).KanComplex := kanComplex_pullback_of_rightFibrations _ hQb _
      let : (pullback P.hom (v ≫ b)).KanComplex := kanComplex_pullback_of_rightFibrations _ hqepy _
      let : (pullback Q.hom (v ≫ b)).KanComplex := kanComplex_pullback_of_rightFibrations _ hpy _
      refine (homotopyInverse_iff_of_square hcomm
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms eP.hom (MorphismProperty.of_isIso _ _))
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms eQ.hom (MorphismProperty.of_isIso _ _))).2 ?_
      have hGoal : ∀ (w : Δ[0] ⟶ C), w = SSet.const (b.app (op ⦋0⦌) k) →
          HasSimplicialHomotopyInverse (vertexFiberMap P.hom Q.hom f.left f.w w) := by
        intro w hw; subst hw; exact hBase k
      exact hGoal _ hv
    have hfb_secAll : RightFibrationSectionEquivalence fb :=
      ((rightFibrationPointwiseEquivalence_tfae fb hPb hQb).out 1 3).1 hfb_pt
    have hfb_sec := hfb_secAll (Over.mk (𝟙 K))
    let secIso (R : Over C) : sectionSpace ((Over.pullback b).obj R).hom (𝟙 K) ≅ sectionSpace R.hom b :=
      { hom := (sectionSpaceHomEquiv R.hom b _).symm
          ⟨(sectionSpaceHomEquiv ((Over.pullback b).obj R).hom (𝟙 K) _ (𝟙 _)).val ≫
            pullback.fst R.hom b, by
            rw [Category.assoc, pullback.condition, ← Category.assoc]
            exact (congrArg (· ≫ b)
              (sectionSpaceHomEquiv ((Over.pullback b).obj R).hom (𝟙 K) _ (𝟙 _)).property).trans
              (by rw [Category.comp_id])⟩
        inv := (sectionSpaceHomEquiv ((Over.pullback b).obj R).hom (𝟙 K) _).symm
          ⟨pullback.lift (sectionSpaceHomEquiv R.hom b _ (𝟙 _)).val (fst K _)
            (by rw [(sectionSpaceHomEquiv R.hom b _ (𝟙 _)).property]),
            by simp⟩
        hom_inv_id := by
          apply (sectionSpaceHomEquiv ((Over.pullback b).obj R).hom (𝟙 K) _).injective
          apply Subtype.ext
          rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst]
            have h1 := sectionSpaceHomEquiv_comp_parameter R.hom b (𝟙 _)
              ((sectionSpaceHomEquiv R.hom b _).symm
                ⟨(sectionSpaceHomEquiv ((Over.pullback b).obj R).hom (𝟙 K) _ (𝟙 _)).val ≫
                  pullback.fst R.hom b, by
                  rw [Category.assoc, pullback.condition, ← Category.assoc]
                  exact (congrArg (· ≫ b)
                    (sectionSpaceHomEquiv ((Over.pullback b).obj R).hom (𝟙 K) _ (𝟙 _)).property).trans
                    (by rw [Category.comp_id])⟩)
            rw [Category.comp_id, Equiv.apply_symm_apply] at h1
            exact h1.symm
          · simp only [Category.assoc, pullback.lift_snd]
            exact (sectionSpaceHomEquiv _ (𝟙 K) _ (𝟙 _)).property.symm.trans (by simp)
        inv_hom_id := by
          apply (sectionSpaceHomEquiv R.hom b _).injective
          apply Subtype.ext
          rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, ← Category.assoc]
          let invMap : sectionSpace R.hom b ⟶ sectionSpace ((Over.pullback b).obj R).hom (𝟙 K) :=
            (sectionSpaceHomEquiv ((Over.pullback b).obj R).hom (𝟙 K) _).symm
              ⟨pullback.lift (sectionSpaceHomEquiv R.hom b _ (𝟙 _)).val (fst K _)
                (by rw [(sectionSpaceHomEquiv R.hom b _ (𝟙 _)).property]),
                by simp⟩
          have h1 : (sectionSpaceHomEquiv ((Over.pullback b).obj R).hom (𝟙 K) _ invMap).val =
              (K ◁ invMap) ≫
                (sectionSpaceHomEquiv ((Over.pullback b).obj R).hom (𝟙 K) _ (𝟙 _)).val :=
            (congrArg (fun m ↦ (sectionSpaceHomEquiv ((Over.pullback b).obj R).hom (𝟙 K) _ m).val)
              (Category.comp_id invMap)).symm.trans
              (sectionSpaceHomEquiv_comp_parameter ((Over.pullback b).obj R).hom (𝟙 K) (𝟙 _) invMap)
          dsimp only [invMap] at h1
          rw [Equiv.apply_symm_apply] at h1
          exact (congrArg (· ≫ pullback.fst R.hom b) h1.symm).trans (pullback.lift_fst _ _ _) }
    have hcomm : sectionSpacePostcompose Pb.hom Qb.hom fb.left fb.w (𝟙 K) ≫ (secIso Q).hom =
        (secIso P).hom ≫ sectionSpacePostcompose P.hom Q.hom f.left f.w b := by
      apply (sectionSpaceHomEquiv Q.hom b _).injective
      apply Subtype.ext
      rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, ← Category.assoc]
      let m0 : sectionSpace Pb.hom (𝟙 K) ⟶ sectionSpace Qb.hom (𝟙 K) :=
        sectionSpacePostcompose Pb.hom Qb.hom fb.left fb.w (𝟙 K)
      have h1 : (sectionSpaceHomEquiv Qb.hom (𝟙 K) _ m0).val =
          (K ◁ m0) ≫ (sectionSpaceHomEquiv Qb.hom (𝟙 K) _ (𝟙 _)).val :=
        (congrArg (fun m ↦ (sectionSpaceHomEquiv Qb.hom (𝟙 K) _ m).val)
          (Category.comp_id m0)).symm.trans
          (sectionSpaceHomEquiv_comp_parameter Qb.hom (𝟙 K) (𝟙 _) m0)
      calc
        ((K ◁ sectionSpacePostcompose Pb.hom Qb.hom fb.left fb.w (𝟙 K)) ≫
            (sectionSpaceHomEquiv Qb.hom (𝟙 K) _ (𝟙 _)).val) ≫ pullback.fst Q.hom b
            = (sectionSpaceHomEquiv Qb.hom (𝟙 K) _
                (sectionSpacePostcompose Pb.hom Qb.hom fb.left fb.w (𝟙 K))).val ≫
              pullback.fst Q.hom b := congrArg (· ≫ pullback.fst Q.hom b) h1.symm
        _ = (sectionSpaceHomEquiv Pb.hom (𝟙 K) _ (𝟙 _)).val ≫ fb.left ≫ pullback.fst Q.hom b := by
              have h2 := sectionSpaceHomEquiv_comp_postcompose Pb.hom Qb.hom fb.left fb.w (𝟙 K) (𝟙 _)
              rw [Category.id_comp] at h2
              rw [h2, Category.assoc]
        _ = (sectionSpaceHomEquiv Pb.hom (𝟙 K) _ (𝟙 _)).val ≫ pullback.fst P.hom b ≫ f.left := by
              congr 1; exact pullback.lift_fst _ _ _
        _ = (sectionSpaceHomEquiv Q.hom b _
              ((secIso P).hom ≫ sectionSpacePostcompose P.hom Q.hom f.left f.w b)).val := by
              rw [sectionSpaceHomEquiv_comp_postcompose]
              dsimp only [secIso]
              rw [Equiv.apply_symm_apply, Category.assoc]
    let : (sectionSpace Pb.hom (𝟙 K)).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hPb _
    let : (sectionSpace Qb.hom (𝟙 K)).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hQb _
    let : (sectionSpace P.hom b).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hqepy _
    let : (sectionSpace Q.hom b).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpy _
    exact (homotopyInverse_iff_of_square hcomm
      (hasSimplicialHomotopyInverse_of_iso (secIso P))
      (hasSimplicialHomotopyInverse_of_iso (secIso Q))).1
      hfb_sec.2.2
  -- 4. By 2-out-of-3 on the base restriction square, postcomposition over `c` is a homotopy equiv.
  let : (sectionSpace P.hom c).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hqepy c
  let : (sectionSpace Q.hom c).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpy c
  let : (sectionSpace P.hom (simplicialJoinInl K Δ[0] ≫ c)).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration _ hqepy _
  let : (sectionSpace Q.hom (simplicialJoinInl K Δ[0] ≫ c)).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration _ hpy _
  have hPostCone : HasSimplicialHomotopyInverse
      (sectionSpacePostcompose P.hom Q.hom f.left f.w c) :=
    (homotopyInverse_iff_of_square (sectionSpaceRestriction_postcompose f c (simplicialJoinInl K Δ[0])).symm
      hRestrP hRestrQ).2 hPostBase
  -- 5. Restrict along `inr : Δ[0] ⟶ K▹` (right anodyne!) to get postcomposition at the apex.
  let : (sectionSpace P.hom (simplicialJoinInr K Δ[0] ≫ c)).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration _ hqepy _
  let : (sectionSpace Q.hom (simplicialJoinInr K Δ[0] ≫ c)).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration _ hpy _
  have hPostApex : HasSimplicialHomotopyInverse
      (sectionSpacePostcompose P.hom Q.hom f.left f.w (simplicialJoinInr K Δ[0] ≫ c)) :=
    (homotopyInverse_iff_of_square (sectionSpaceRestriction_postcompose f c (simplicialJoinInr K Δ[0])).symm
      (hasSimplicialHomotopyInverse_sectionSpaceRestriction_joinInr P.hom hqepy c)
      (hasSimplicialHomotopyInverse_sectionSpaceRestriction_joinInr Q.hom hpy c)).1 hPostCone
  -- 6. Identify `sectionSpace _ (inr ≫ c)` with `pullback _ (inr ≫ c)` via `pointSectionSpaceIso`.
  let v := simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ c
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (mapSpace (Over.mk v) P).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hqepy v
  let : (mapSpace (Over.mk v) Q).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpy v
  let : (pullback P.hom v).KanComplex := kanComplex_pullback_of_rightFibrations _ hqepy _
  let : (pullback Q.hom v).KanComplex := kanComplex_pullback_of_rightFibrations _ hpy _
  exact (homotopyInverse_iff_of_square (pointSectionSpaceIso_naturality f v)
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms (pointSectionSpaceIso P.hom v).hom
      (MorphismProperty.of_isIso _ _))
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms (pointSectionSpaceIso Q.hom v).hom
      (MorphismProperty.of_isIso _ _))).1 hPostApex

/-! ### Section 2: Local smallness of `IsInfinityTopos` and small subcategory factorization -/

/-- For any `u`-small set of vertices in `PresheafAmbient.presheaves.{u, v} B`, the full
subcategory spanned by them is essentially `u`-small. -/
private theorem essentiallySmall_fullSubcategory_presheaves (B : SSet.{u})
    (S : Set ((PresheafAmbient.presheaves.{u, v} B) _⦋0⦌)) [Small.{u} S] :
    IsEssentiallySmallQuasicategory.{u}
      (fullSubcategory (PresheafAmbient.presheaves.{u, v} B)
        (fun x ↦ HomotopyCategory.objEquiv x ∈ S)).toSSet := by
  let U := PresheafAmbient.ambientLift.{u, v}
  let S₀ : Set ((printedPresheaves B) _⦋0⦌) := ULift.down '' S
  let : Small.{u} S₀ := small_image ULift.down S
  let : (printedPresheaves B).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨D₀, hD₀small, hD₀qc, f₀, hf₀⟩ :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall (printedPresheaves B)).1
      (locallySmall_printedPresheaves B) S₀ inferInstance
  let P₀ : ObjectProperty (printedPresheaves B).HomotopyCategory :=
    fun x ↦ HomotopyCategory.objEquiv x ∈ S₀
  let P : ObjectProperty (PresheafAmbient.presheaves.{u, v} B).HomotopyCategory :=
    fun x ↦ HomotopyCategory.objEquiv x ∈ S
  have hmem (d : SimplexCategoryᵒᵖ) (x : (printedPresheaves B).obj d) :
      x ∈ (fullSubcategory (printedPresheaves B) P₀).obj d ↔
        ULift.up.{v} x ∈ (fullSubcategory (PresheafAmbient.presheaves.{u, v} B) P).obj d := by
    rw [mem_fullSubcategory_obj P₀, mem_fullSubcategory_obj P]
    constructor
    · intro hx a
      obtain ⟨y, hyS, hyEq⟩ := hx a
      change ULift.up.{v} ((printedPresheaves B).map a.op x) ∈ S
      have : y = ULift.up.{v} ((printedPresheaves B).map a.op x) := by
        cases y; exact congrArg ULift.up hyEq
      exact this ▸ hyS
    · intro hx a
      exact ⟨ULift.up.{v} ((printedPresheaves B).map a.op x), hx a, rfl⟩
  let eSub : U.obj (fullSubcategory (printedPresheaves B) P₀ : SSet.{u + 1}) ≅
      (fullSubcategory (PresheafAmbient.presheaves.{u, v} B) P : SSet.{max (u + 1) v}) :=
    NatIso.ofComponents (fun d ↦ Equiv.toIso
      { toFun := fun x ↦ ⟨ULift.up x.down.val, (hmem d _).1 x.down.property⟩
        invFun := fun x ↦ ULift.up ⟨x.val.down, (hmem d _).2 x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)
  let : FunctorToTypes.Small.{u} D₀ := hD₀small
  let : D₀.Quasicategory := hD₀qc
  exact ⟨U.obj D₀, IndAmbient.small_lift D₀, (quasicategory_ulift_iff D₀).2 inferInstance,
    U.map f₀ ≫ eSub.hom, SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_uliftFunctor_map hf₀) (SSet.categoricalEquivalences.of_isIso _)⟩

/-- For any `u`-small set of vertices in an `IsInfinityTopos.{u, v} Y`, the full subcategory
spanned by them is essentially `u`-small. -/
private theorem essentiallySmall_fullSubcategory_isInfinityTopos {Y : SSet.{max (u + 1) v}}
    [Y.Quasicategory] (hY : IsInfinityTopos.{u, v} Y) (S : Set (Y _⦋0⦌)) [Small.{u} S] :
    IsEssentiallySmallQuasicategory.{u}
      (fullSubcategory Y (fun x ↦ HomotopyCategory.objEquiv x ∈ S)).toSSet := by
  obtain ⟨B, _, L, R, _, hR, _, _, _⟩ := hY
  let PB := PresheafAmbient.presheaves.{u, v} B
  let : PB.Quasicategory :=
    (quasicategory_ulift_iff (printedPresheaves B)).2 (functorSimplicialSet_quasicategory _ _)
  let SY : ObjectProperty Y.HomotopyCategory := fun x ↦ HomotopyCategory.objEquiv x ∈ S
  let SR : Set (PB _⦋0⦌) := (R.app (op ⦋0⦌)) '' S
  let : Small.{u} SR := small_image (R.app (op ⦋0⦌)) S
  let SP : ObjectProperty PB.HomotopyCategory := fun x ↦ HomotopyCategory.objEquiv x ∈ SR
  let C_Y := fullSubcategory Y SY
  let C_P := fullSubcategory PB SP
  let : (C_Y : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  let : (C_P : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  let rMap : (C_Y : SSet.{max (u + 1) v}) ⟶ (C_P : SSet.{max (u + 1) v}) :=
    Subcomplex.lift (C_Y.ι ≫ R) (range_le_fullSubcategory_of_vertices SP (C_Y.ι ≫ R) fun x ↦ by
      have hx : x.val ∈ S := (mem_fullSubcategory_obj_zero SY _).1 x.property
      exact ⟨x.val, hx, rfl⟩)
  have hr_ι : rMap ≫ C_P.ι = C_Y.ι ≫ R := Subcomplex.lift_ι _ _
  have hr_ff : SimplicialMap.IsFullyFaithful rMap := by
    apply isFullyFaithful_of_comp_right rMap C_P.ι
    · rw [hr_ι]
      exact isFullyFaithful_comp_of _ _ (isFullyFaithful_fullSubcategory_ι SY) hR
    · exact isFullyFaithful_fullSubcategory_ι SP
  have hr_es : (mapHomotopyCategory rMap).EssSurj := ⟨fun z ↦ by
    induction z using HomotopyCategory.rec with
    | mk z =>
      obtain ⟨y, hyS, hyEq⟩ := (mem_fullSubcategory_obj_zero SP _).1 z.property
      let y' : (C_Y : SSet.{max (u + 1) v}) _⦋0⦌ := ⟨y, (mem_fullSubcategory_obj_zero SY _).2 hyS⟩
      have hval : rMap.app (op ⦋0⦌) y' = z := Subtype.ext hyEq
      exact ⟨HomotopyCategory.mk y', ⟨eqToIso (congrArg HomotopyCategory.mk hval)⟩⟩⟩
  have hr_eq : SSet.categoricalEquivalences rMap :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences rMap).1
      ((SimplicialMap.isGeometricEquivalence_iff rMap).2 ⟨hr_ff, hr_es⟩)
  obtain ⟨D, hDsmall, hDqc, f, hf⟩ := essentiallySmall_fullSubcategory_presheaves B SR
  let : D.Quasicategory := hDqc
  obtain ⟨rInv, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse rMap).1 hr_eq
  have hrInv_eq : SSet.categoricalEquivalences rInv :=
    (categoricalEquivalences_iff_exists_inverse rInv).2 ⟨rMap, h2, h1⟩
  exact ⟨D, hDsmall, hDqc, f ≫ rInv, SSet.categoricalEquivalences.comp_mem _ _ hf hrInv_eq⟩

/-- Given a `u`-small simplicial set `A`, an `IsInfinityTopos.{u, v} Y`, a diagram
`h : A' ⟶ Y` (where `A' = ambientLift (U A)`), and a vertex `y : Y _⦋0⦌`, `h` and `y`
factor (up to homotopy / isomorphism) through a fully faithful embedding `k : Z' ⟶ Y` from
a `u`-small quasicategory `Z : SSet.{u}`. -/
private theorem exists_small_fullSubcategory_factorization
    {A : SSet.{u}} {Y : SSet.{max (u + 1) v}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, v} Y)
    (h : PresheafAmbient.ambientLift.{u, v}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ Y)
    (y : Y _⦋0⦌) :
    ∃ (Z : SSet.{u}) (_ : Z.Quasicategory)
      (k : PresheafAmbient.ambientLift.{u, v}.obj ((SSet.uliftFunctor.{u + 1, u}).obj Z) ⟶ Y)
      (z : Z _⦋0⦌) (f₀ : A ⟶ Z),
      SimplicialMap.IsFullyFaithful k ∧
      Nonempty (HomotopyCategory.mk (k.app (op ⦋0⦌) (ULift.up (ULift.up z))) ≅
        HomotopyCategory.mk y) ∧
      AreHomotopic
        (PresheafAmbient.ambientLift.{u, v}.map ((SSet.uliftFunctor.{u + 1, u}).map f₀) ≫ k) h := by
  let U1 := SSet.uliftFunctor.{u + 1, u}
  let U2 := PresheafAmbient.ambientLift.{u, v}
  let A' := U2.obj (U1.obj A)
  let S : Set (Y _⦋0⦌) := insert y (Set.range (h.app (op ⦋0⦌)))
  let : Small.{u} (A' _⦋0⦌) :=
    Small.mk' ((Equiv.ulift.trans Equiv.ulift : (A' _⦋0⦌) ≃ A _⦋0⦌))
  let : Small.{u} (Set.range (h.app (op ⦋0⦌))) := small_range _
  let : Small.{u} S := small_insert y _
  let P : ObjectProperty Y.HomotopyCategory := fun x ↦ HomotopyCategory.objEquiv x ∈ S
  let Y₀ := fullSubcategory Y P
  let : (Y₀ : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨D, hDsmall, hDqc, eD, heD⟩ := essentiallySmall_fullSubcategory_isInfinityTopos hY S
  let : FunctorToTypes.Small.{u} D := hDsmall
  let : D.Quasicategory := hDqc
  let Z : SSet.{u} := FunctorToTypes.shrink.{u} D
  -- Build an iso `U2.obj (U1.obj Z) ≅ D`.
  let eZ : U2.obj (U1.obj Z) ≅ D :=
    NatIso.ofComponents (fun d ↦ Equiv.toIso
      { toFun := fun x ↦ (equivShrink (D.obj d)).symm x.down.down
        invFun := fun x ↦ ULift.up (ULift.up (equivShrink (D.obj d) x))
        left_inv := fun ⟨⟨_⟩⟩ ↦ by simp
        right_inv := fun _ ↦ by simp }) (fun f ↦ by
      ext ⟨⟨x⟩⟩
      change (equivShrink _).symm (equivShrink _ (D.map f ((equivShrink _).symm x))) = _
      simp)
  let : (U2.obj (U1.obj Z)).Quasicategory := quasicategory_of_iso eZ.symm
  let : (U1.obj Z).Quasicategory := (quasicategory_ulift_iff (U1.obj Z)).1 inferInstance
  let : Z.Quasicategory := (quasicategory_ulift_iff Z).1 inferInstance
  let uZ : U2.obj (U1.obj Z) ⟶ (Y₀ : SSet.{max (u + 1) v}) := eZ.hom ≫ eD
  have huZ_eq : SSet.categoricalEquivalences uZ :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) heD
  let k : U2.obj (U1.obj Z) ⟶ Y := uZ ≫ Y₀.ι
  have hk_ff : SimplicialMap.IsFullyFaithful k :=
    isFullyFaithful_comp_of uZ Y₀.ι
      ((SimplicialMap.isGeometricEquivalence_iff uZ).1
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences uZ).2 huZ_eq)).1
      (isFullyFaithful_fullSubcategory_ι P)
  have huZ_es : (mapHomotopyCategory uZ).EssSurj :=
    ((SimplicialMap.isGeometricEquivalence_iff uZ).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences uZ).2 huZ_eq)).2
  let y₀ : (Y₀ : SSet.{max (u + 1) v}) _⦋0⦌ :=
    ⟨y, (mem_fullSubcategory_obj_zero P _).2 (Set.mem_insert y _)⟩
  obtain ⟨z0, ⟨ez⟩⟩ := huZ_es.mem_essImage (HomotopyCategory.mk y₀)
  induction z0 using HomotopyCategory.rec with
  | mk z0 =>
    let z : Z _⦋0⦌ := z0.down.down
    have hz_eq : ULift.up (ULift.up z) = z0 := by cases z0 with | up z1 => cases z1; rfl
    have hIsoY : Nonempty (HomotopyCategory.mk (k.app (op ⦋0⦌) (ULift.up (ULift.up z))) ≅
        HomotopyCategory.mk y) := by
      rw [hz_eq]
      exact ⟨(mapHomotopyCategory Y₀.ι).mapIso ez⟩
    -- Factor `h : A' ⟶ Y` strictly through `Y₀` and lift up to homotopy along `uZ`.
    let h₀ : A' ⟶ (Y₀ : SSet.{max (u + 1) v}) :=
      Subcomplex.lift h (range_le_fullSubcategory_of_vertices P h fun a ↦
        Set.mem_insert_of_mem y ⟨a, rfl⟩)
    have hh₀_ι : h₀ ≫ Y₀.ι = h := Subcomplex.lift_ι _ _
    obtain ⟨uInv, _, hInv2⟩ := (categoricalEquivalences_iff_exists_inverse uZ).1 huZ_eq
    let f' : A' ⟶ U2.obj (U1.obj Z) := h₀ ≫ uInv
    let f₁ : U1.obj A ⟶ U1.obj Z := fullyFaithfulSSetULift.{u + 1, v}.preimage f'
    let f₀ : A ⟶ Z := fullyFaithfulSSetULift.{u, u + 1}.preimage f₁
    have hf₀ : U2.map (U1.map f₀) = f' := by
      rw [fullyFaithfulSSetULift.{u, u + 1}.map_preimage,
        fullyFaithfulSSetULift.{u + 1, v}.map_preimage]
    have hHom : AreHomotopic (U2.map (U1.map f₀) ≫ k) h := by
      rw [hf₀]
      have h1 : AreHomotopic (uInv ≫ uZ) (𝟙 (Y₀ : SSet.{max (u + 1) v})) :=
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hInv2
      have h2 := (h1.comp_left h₀).comp_right Y₀.ι
      simpa only [f', k, Category.assoc, Category.comp_id, hh₀_ι] using h2
    exact ⟨Z, inferInstance, k, z, f₀, hk_ff, hIsoY, hHom⟩

/-! ### Section 3: Existence of right adjoints out of `PresheafAmbient.presheaves` -/

/-- Both endpoint inclusions `Δ[0] ⟶ SSet.coherentIso` are left anodyne. -/
private theorem leftAnodyneExtensions_coherentIso_const (b : Bool) :
    leftAnodyneExtensions (SSet.const (if b then SSet.coherentIso.x₁ else SSet.coherentIso.x₀) :
      (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) := by
  have h0 : leftAnodyneExtensions (SSet.const SSet.coherentIso.x₀ :
      (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) := by
    rw [← SSet.coherentIso.sourceInclusion_eq_const]
    exact LeanFormalizations.Quasicategories.leftAnodyneExtensions_coherentSource
  cases b with
  | false => exact h0
  | true =>
    have hcomp : (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) ≫
        coherentIsoSwap.{u}.hom = SSet.const SSet.coherentIso.x₁ := by
      apply (SSet.coherentIso.homEquivVertices _).injective
      funext v
      rw [SSet.coherentIso.homEquivVertices_comp_apply]
      change ((coherentIsoSwap.{u}.hom.app (op ⦋0⦌)) SSet.coherentIso.x₀).obj 0 =
        SSet.coherentIso.x₁.obj 0
      have hlbl := congrFun ((SSet.coherentIso.homEquivVertices _).apply_symm_apply
        (fun w : SSet.coherentIso.{u} _⦋0⦌ ↦
          WalkingIso.equivBool.symm (!WalkingIso.equivBool (w.obj 0)))) SSet.coherentIso.x₀
      exact hlbl.trans (by rfl)
    change leftAnodyneExtensions (SSet.const SSet.coherentIso.x₁)
    rw [← hcomp]
    exact leftFibrations.llp.comp_mem _ _ h0 (MorphismProperty.of_isIso _ _)

/-- Isomorphic vertices of a quasicategory have `RightFibrationZigzag`-equivalent point
overcategories. -/
private theorem rightFibrationZigzag_pointOvercategory_of_iso {Y : SSet.{u}} [Y.Quasicategory]
    {x y : Y _⦋0⦌} (iso : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    RightFibrationZigzag
      (Over.mk (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ Y)))
      (Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ Y))) := by
  obtain ⟨γ, hγ₀, hγ₁⟩ := exists_coherentIso_of_isomorphic_vertices iso
  have h0 : (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) ≫ γ =
      SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, hγ₀]
  have h1 : (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) ≫ γ =
      SSet.const y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, hγ₁]
  let Pγ := Over.mk (simplicialOvercategoryProjection γ)
  let Px := Over.mk (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ Y))
  let Py := Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ Y))
  have hPγ : rightFibrations Pγ.hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection γ)
  have hPx : rightFibrations Px.hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hPy : rightFibrations Py.hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  let r₀ : Pγ ⟶ Px := Over.homMk (simplicialOvercategoryRestrict (SSet.const SSet.coherentIso.x₀) h0)
    (simplicialOvercategoryRestrict_projection _ _)
  let r₁ : Pγ ⟶ Py := Over.homMk (simplicialOvercategoryRestrict (SSet.const SSet.coherentIso.x₁) h1)
    (simplicialOvercategoryRestrict_projection _ _)
  have hr₀ : trivialKanFibrations r₀.left :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      (SSet.const SSet.coherentIso.x₀) (leftAnodyneExtensions_coherentIso_const false) h0
  have hr₁ : trivialKanFibrations r₁.left :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      (SSet.const SSet.coherentIso.x₁) (leftAnodyneExtensions_coherentIso_const true) h1
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (RightFibrationZigzag.of_trivialKan r₀ hPγ hPx hr₀))
    (RightFibrationZigzag.of_trivialKan r₁ hPγ hPy hr₁)

/-- Opposite of a point overcategory is isomorphic over `C.op` to the point undercategory. -/
private def pointOvercategoryOpIso {C : SSet.{u}} (x : C _⦋0⦌) :
    Over.mk (SSet.opFunctor.map (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ C))) ≅
      Over.mk (simplicialUndercategoryProjection (SSet.const (SSet.opObjEquiv.symm x) : Δ[0] ⟶ C.op)) := by
  let x' : C.op _⦋0⦌ := SSet.opObjEquiv.symm x
  let e0 : (Δ[0] : SSet.{u}).op ≅ Δ[0] := SSet.stdSimplex.opIso ⦋0⦌
  have hConst : e0.inv ≫ SSet.opFunctor.map (SSet.const x : Δ[0] ⟶ C) = SSet.const x' := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t; rfl
  let U₁ := simplicialUndercategory (SSet.opFunctor.map (SSet.const x : Δ[0] ⟶ C))
  let U₂ := simplicialUndercategory (SSet.const x' : Δ[0] ⟶ C.op)
  let eUnder : U₁ ≅ U₂ :=
    { hom := simplicialUndercategoryChange (r := SSet.const x') _ e0.inv (𝟙 _)
        (by rw [Category.comp_id]; exact hConst)
      inv := simplicialUndercategoryChange (r := SSet.opFunctor.map (SSet.const x)) _ e0.hom (𝟙 _)
        (by rw [Category.comp_id, ← hConst, Iso.hom_inv_id_assoc])
      hom_inv_id := by
        apply (simplicialUndercategoryHomEquiv _ _).injective; apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change,
          ← Category.id_comp (simplicialUndercategoryChange (r := SSet.const x') _ e0.inv (𝟙 _) _),
          simplicialUndercategoryHomEquiv_change]
        simp only [Category.comp_id, ← Category.assoc]
        have h1 : simplicialJoinBifunctor.map (e0.hom ×ₘ 𝟙 U₁) ≫
            simplicialJoinBifunctor.map (e0.inv ×ₘ 𝟙 U₁) = 𝟙 _ := by
          rw [← Functor.map_comp]
          have h2 : (e0.hom ×ₘ 𝟙 U₁) ≫ (e0.inv ×ₘ 𝟙 U₁) = 𝟙 ((Δ[0] : SSet.{u}).op, U₁) := by
            ext <;> simp
          rw [h2, CategoryTheory.Functor.map_id]
        rw [h1, Category.id_comp]
      inv_hom_id := by
        apply (simplicialUndercategoryHomEquiv _ _).injective; apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change,
          ← Category.id_comp (simplicialUndercategoryChange (r := SSet.opFunctor.map (SSet.const x)) _ e0.hom (𝟙 _) _),
          simplicialUndercategoryHomEquiv_change]
        simp only [Category.comp_id, ← Category.assoc]
        have h1 : simplicialJoinBifunctor.map (e0.inv ×ₘ 𝟙 U₂) ≫
            simplicialJoinBifunctor.map (e0.hom ×ₘ 𝟙 U₂) = 𝟙 _ := by
          rw [← Functor.map_comp]
          have h2 : (e0.inv ×ₘ 𝟙 U₂) ≫ (e0.hom ×ₘ 𝟙 U₂) = 𝟙 ((Δ[0] : SSet.{u}), U₂) := by
            ext; simp
          rw [h2, CategoryTheory.Functor.map_id]
        rw [h1, Category.id_comp] }
  exact Over.isoMk (simplicialOvercategoryOpIso (SSet.const x) ≪≫ eUnder) (by
    dsimp only [Over.mk_hom, Iso.trans_hom, eUnder]
    rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
      simplicialOvercategoryOpIso_projection])

/-- Universe lift commutes with point overcategories up to isomorphism over the lifted base. -/
private def uliftPointOvercategoryOverIso {C : SSet.{u}} (x : C _⦋0⦌) :
    Over.mk ((SSet.uliftFunctor.{v, u}).map
        (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ C))) ≅
      Over.mk (simplicialOvercategoryProjection
        (SSet.const (ULift.up.{v} x) : Δ[0] ⟶ (SSet.uliftFunctor.{v, u}).obj C)) := by
  let U := SSet.uliftFunctor.{v, u}
  let e1 := U.mapIso (simplicialOvercategoryIsoShared (SSet.const x : Δ[0] ⟶ C))
  let e2 := LeanFormalizations.Quasicategories.uliftPointOvercategoryIso.{u, v} x
  let e3 := (simplicialOvercategoryIsoShared
    (SSet.const (ULift.up.{v} x) : Δ[0] ⟶ U.obj C)).symm
  refine Over.isoMk (e1 ≪≫ e2 ≪≫ e3) ?_
  dsimp only [Over.mk_hom, Iso.trans_hom, Iso.symm_hom, e1, e2, e3, CategoryTheory.Functor.mapIso_hom]
  rw [Category.assoc, Category.assoc]
  have h3 : (simplicialOvercategoryIsoShared
      (SSet.const (ULift.up.{v} x) : Δ[0] ⟶ U.obj C)).inv ≫
      simplicialOvercategoryProjection _ = leftJoinExtensionsProjection _ := by
    rw [Iso.inv_comp_eq, simplicialOvercategoryIsoShared_projection]
  rw [h3, LeanFormalizations.Quasicategories.uliftPointOvercategoryIso_projection, ← U.map_comp,
    simplicialOvercategoryIsoShared_projection]

/-- Pulling back a point overcategory along a fully faithful functor yields a
`RightFibrationZigzag` to the source point overcategory. -/
private theorem rightFibrationZigzag_pointOvercategory_of_isFullyFaithful
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (k : C ⟶ D) (hk : SimplicialMap.IsFullyFaithful k) (z : C _⦋0⦌) :
    RightFibrationZigzag
      (Over.mk (simplicialOvercategoryProjection (SSet.const z : Δ[0] ⟶ C)))
      ((Over.pullback k).obj
        (Over.mk (simplicialOvercategoryProjection (SSet.const (k.app (op ⦋0⦌) z) : Δ[0] ⟶ D)))) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let z' : C.op _⦋0⦌ := SSet.opObjEquiv.symm z
  have hk_op_fib : ∀ x : C.op _⦋0⦌,
      simplicialGeometricWeakEquivalences
        (HigherToposTheory.rightMappingSpaceMap (SSet.opFunctor.map k) z' x) := fun x ↦
    geometric_rightMappingSpaceMap_of_isFullyFaithful (isFullyFaithful_op hk) z' x
  have hOpZig := pointUnderComparison_pullback_zigzag (SSet.opFunctor.map k) z' (𝟙 C.op) hk_op_fib
  have hZ := RightFibrationZigzag.of_leftFibrationCovariantZigzag_op hOpZig
  let eC := SSet.opFunctorCompOpFunctorIso.app C
  let hZ' := RightFibrationZigzag.baseChange eC.inv hZ
  have hL : RightFibrationZigzag
      (Over.mk (simplicialOvercategoryProjection (SSet.const z : Δ[0] ⟶ C)))
      ((Over.pullback eC.inv).obj
        (Over.mk (SSet.opFunctor.map ((Over.pullback (𝟙 C.op)).obj
          (Over.mk (simplicialUndercategoryProjection (SSet.const z' : Δ[0] ⟶ C.op)))).hom))) := by
    let pZ := simplicialOvercategoryProjection (SSet.const z : Δ[0] ⟶ C)
    let qZ := simplicialUndercategoryProjection (SSet.const z' : Δ[0] ⟶ C.op)
    have hqZ : leftFibrations qZ :=
      (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
    have hTgt : rightFibrations ((Over.pullback eC.inv).obj
        (Over.mk (SSet.opFunctor.map ((Over.pullback (𝟙 C.op)).obj (Over.mk qZ)).hom))).hom :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((leftFibrations_iff_op_rightFibrations _).1
          (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hqZ))
    let eOp : Over.mk (SSet.opFunctor.map pZ) ≅ (Over.pullback (𝟙 C.op)).obj (Over.mk qZ) :=
      pointOvercategoryOpIso z ≪≫ ((Over.pullbackId (X := C.op)).app (Over.mk qZ)).symm
    let eOpOp : Over.mk (SSet.opFunctor.map (SSet.opFunctor.map pZ)) ≅
        Over.mk (SSet.opFunctor.map ((Over.pullback (𝟙 C.op)).obj (Over.mk qZ)).hom) :=
      Over.isoMk (SSet.opFunctor.mapIso ((Over.forget _).mapIso eOp))
        (by
          change SSet.opFunctor.map eOp.hom.left ≫ SSet.opFunctor.map _ = SSet.opFunctor.map _
          rw [← SSet.opFunctor.map_comp, eOp.hom.w]
          rfl)
    let ePb : Over.mk pZ ≅ (Over.pullback eC.inv).obj (Over.mk (SSet.opFunctor.map (SSet.opFunctor.map pZ))) :=
      opOpOverIso pZ
    exact RightFibrationZigzag.of_iso (ePb ≪≫ (Over.pullback eC.inv).mapIso eOpOp) hTgt
  have hR : RightFibrationZigzag
      ((Over.pullback eC.inv).obj
        (Over.mk (SSet.opFunctor.map ((Over.pullback (𝟙 C.op ≫ SSet.opFunctor.map k)).obj
          (Over.mk (simplicialUndercategoryProjection
            (SSet.const ((SSet.opFunctor.map k).app (op ⦋0⦌) z') : Δ[0] ⟶ D.op)))).hom)))
      ((Over.pullback k).obj
        (Over.mk (simplicialOvercategoryProjection (SSet.const (k.app (op ⦋0⦌) z) : Δ[0] ⟶ D)))) := by
    let pD := simplicialOvercategoryProjection (SSet.const (k.app (op ⦋0⦌) z) : Δ[0] ⟶ D)
    let kz' : D.op _⦋0⦌ := (SSet.opFunctor.map k).app (op ⦋0⦌) z'
    let qD := simplicialUndercategoryProjection (SSet.const kz' : Δ[0] ⟶ D.op)
    have hTgt : rightFibrations ((Over.pullback k).obj (Over.mk pD)).hom :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
    let eOpD : Over.mk (SSet.opFunctor.map pD) ≅ Over.mk qD :=
      pointOvercategoryOpIso (k.app (op ⦋0⦌) z)
    let eOpC : Over.mk (SSet.opFunctor.map ((Over.pullback k).obj (Over.mk pD)).hom) ≅
        (Over.pullback (𝟙 C.op ≫ SSet.opFunctor.map k)).obj (Over.mk qD) :=
      opPullbackOverIso pD k ≪≫
        (Over.pullback (SSet.opFunctor.map k)).mapIso eOpD ≪≫
        pullbackCongr (Category.id_comp (SSet.opFunctor.map k)).symm (Over.mk qD)
    let eOpOp : Over.mk (SSet.opFunctor.map (SSet.opFunctor.map ((Over.pullback k).obj (Over.mk pD)).hom)) ≅
        Over.mk (SSet.opFunctor.map ((Over.pullback (𝟙 C.op ≫ SSet.opFunctor.map k)).obj (Over.mk qD)).hom) :=
      Over.isoMk (SSet.opFunctor.mapIso ((Over.forget _).mapIso eOpC))
        (by
          change SSet.opFunctor.map eOpC.hom.left ≫ SSet.opFunctor.map _ = SSet.opFunctor.map _
          rw [← SSet.opFunctor.map_comp, eOpC.hom.w]
          rfl)
    let ePb : (Over.pullback k).obj (Over.mk pD) ≅
        (Over.pullback eC.inv).obj
          (Over.mk (SSet.opFunctor.map (SSet.opFunctor.map ((Over.pullback k).obj (Over.mk pD)).hom))) :=
      opOpOverIso ((Over.pullback k).obj (Over.mk pD)).hom
    exact RightFibrationZigzag.of_iso (ePb ≪≫ (Over.pullback eC.inv).mapIso eOpOp).symm hTgt
  exact Relation.EqvGen.trans _ _ _ hL (Relation.EqvGen.trans _ _ _ hZ' hR)

set_option maxHeartbeats 400000 in
/-- Comparing `densityIndex A G_y` with `(yoneda A ≫ F)^*(Y_{/y})` over `A'` when `G_y` is
defined by pulling back the representable `printedYonedaEmbedding Z (ULift.up z)` along `f₀`. -/
private theorem exists_densityIndex_pullback_equivalence
    {A Z : SSet.{u}} [Z.Quasicategory] {Y : SSet.{max (u + 1) v}} [Y.Quasicategory]
    (F : PresheafAmbient.presheaves.{u, v} A ⟶ Y) (y : Y _⦋0⦌)
    (k : PresheafAmbient.ambientLift.{u, v}.obj ((SSet.uliftFunctor.{u + 1, u}).obj Z) ⟶ Y)
    (hk : SimplicialMap.IsFullyFaithful k) (z : Z _⦋0⦌) (f₀ : A ⟶ Z)
    (hIsoY : HomotopyCategory.mk (k.app (op ⦋0⦌) (ULift.up (ULift.up z))) ≅ HomotopyCategory.mk y)
    (hHom : AreHomotopic
      (PresheafAmbient.ambientLift.{u, v}.map ((SSet.uliftFunctor.{u + 1, u}).map f₀) ≫ k)
      (PresheafAmbient.yoneda.{u, v} A ≫ F)) :
    let U1 := SSet.uliftFunctor.{u + 1, u}
    let G₀ : (printedPresheaves A) _⦋0⦌ :=
      ((pre (U1.map (SSet.opFunctor.map f₀))).app spaces.{u}).app (op ⦋0⦌)
        ((printedYonedaEmbedding Z).app (op ⦋0⦌) (ULift.up z))
    let G_y : (PresheafAmbient.presheaves.{u, v} A) _⦋0⦌ := ULift.up G₀
    ∃ w : Over.mk (PointwiseKanExtension.linkProjection (PresheafAmbient.yoneda.{u, v} A)
            (SSet.const G_y : Δ[0] ⟶ PresheafAmbient.presheaves.{u, v} A)) ⟶
          (Over.pullback (PresheafAmbient.yoneda.{u, v} A ≫ F)).obj
            (Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ Y))),
      RightFibrationPointwiseEquivalence w := by
  intro U1 G₀ G_y
  let U2 := PresheafAmbient.ambientLift.{u, v}
  let A' := U2.obj (U1.obj A)
  let Z' := U2.obj (U1.obj Z)
  let f' : A' ⟶ Z' := U2.map (U1.map f₀)
  let pyD := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ Y)
  let pkzD := simplicialOvercategoryProjection
    (SSet.const (k.app (op ⦋0⦌) (ULift.up (ULift.up z))) : Δ[0] ⟶ Y)
  let pzZ' := simplicialOvercategoryProjection (SSet.const (ULift.up (ULift.up z)) : Δ[0] ⟶ Z')
  let pzZ := simplicialOvercategoryProjection (SSet.const z : Δ[0] ⟶ Z)
  have hpyD : rightFibrations pyD :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hpkzD : rightFibrations pkzD :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  let : Z'.Quasicategory := (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff Z).2 inferInstance)
  let : (U1.obj Z).Quasicategory := (quasicategory_ulift_iff Z).2 inferInstance
  -- Link 1: `(yoneda A ≫ F)^*(Y_{/y}) ↔ (f' ≫ k)^*(Y_{/y})`.
  have hL1 : RightFibrationZigzag
      ((Over.pullback (f' ≫ k)).obj (Over.mk pyD))
      ((Over.pullback (PresheafAmbient.yoneda.{u, v} A ≫ F)).obj (Over.mk pyD)) :=
    RightFibrationZigzag.pullback_areHomotopic hpyD hHom
  -- Link 2: `(f' ≫ k)^*(Y_{/k(z)}) ↔ (f' ≫ k)^*(Y_{/y})`.
  have hL2 : RightFibrationZigzag
      ((Over.pullback (f' ≫ k)).obj (Over.mk pkzD))
      ((Over.pullback (f' ≫ k)).obj (Over.mk pyD)) :=
    RightFibrationZigzag.baseChange (f' ≫ k) (rightFibrationZigzag_pointOvercategory_of_iso hIsoY)
  -- Link 3: `(f')^*(Z'_{/z}) ↔ (f' ≫ k)^*(Y_{/k(z)})` via full faithfulness of `k`.
  have hL3 : RightFibrationZigzag
      ((Over.pullback f').obj (Over.mk pzZ'))
      ((Over.pullback (f' ≫ k)).obj (Over.mk pkzD)) := by
    have h1 := RightFibrationZigzag.baseChange f'
      (rightFibrationZigzag_pointOvercategory_of_isFullyFaithful k hk (ULift.up (ULift.up z)))
    have h2 : RightFibrationZigzag
        ((Over.pullback f').obj ((Over.pullback k).obj (Over.mk pkzD)))
        ((Over.pullback (f' ≫ k)).obj (Over.mk pkzD)) :=
      RightFibrationZigzag.of_iso ((Over.pullbackComp f' k).app (Over.mk pkzD)).symm
        (rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hpkzD)
    exact Relation.EqvGen.trans _ _ _ h1 h2
  -- Link 4 & 5: Compare `densityIndex A G_y` with `(f')^*(Z'_{/z})` via `printedPresheaves`.
  -- In `SSet.{u + 1}`, compare `printedYonedaDensityIndex A G₀` with `(U1.map f₀)^*(U1(Z)_{/z})`.
  let hz : (printedPresheaves Z) _⦋0⦌ := (printedYonedaEmbedding Z).app (op ⦋0⦌) (ULift.up z)
  let hzFun : U1.obj Z.op ⟶ spaces.{u} := (SSet.functionSpaceVertexEquiv _ _).symm hz
  let gFun : U1.obj A.op ⟶ spaces.{u} := U1.map (SSet.opFunctor.map f₀) ≫ hzFun
  have hG₀_eq : G₀ = SSet.functionSpaceVertexEquiv _ _ gFun := by
    dsimp only [G₀, gFun, hzFun, hz]
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
  have hZigA_op : LeftFibrationCovariantZigzag
      (printedOppositeYonedaRepresentedFamily A gFun)
      (Over.mk (pullback.snd pointedSpacesProjection gFun)) :=
    printedOppositeYonedaRepresentedFamily_zigzag_of_original A gFun
  have hZigZ_op : LeftFibrationCovariantZigzag
      (printedOppositeYonedaRepresentedFamily Z hzFun)
      (Over.mk (pullback.snd pointedSpacesProjection hzFun)) :=
    printedOppositeYonedaRepresentedFamily_zigzag_of_original Z hzFun
  let : (U1.obj Z).op.Quasicategory := quasicategory_op
  let : (printedPresheaves Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves Z).op.Quasicategory := quasicategory_op
  -- Also compare `printedOppositeYonedaRepresentedFamily Z hzFun` with `(U1.obj Z).op_{z'/}`
  -- via full faithfulness of `printedYonedaEmbedding Z`!
  have hZ_rep : LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (SSet.opObjEquiv.symm (ULift.up z)) : Δ[0] ⟶ (U1.obj Z).op)))
      ((Over.pullback (uliftOpIso.{u, u + 1} Z).hom).obj
        (printedOppositeYonedaRepresentedFamily Z hzFun)) := by
    let jZ := printedYonedaEmbedding Z
    have hjZ_ff : SimplicialMap.IsFullyFaithful jZ :=
      printedYonedaEmbedding_isFullyFaithful Z
    let z' : (U1.obj Z).op _⦋0⦌ := SSet.opObjEquiv.symm (ULift.up z)
    have hjZ_op : ∀ x : (U1.obj Z).op _⦋0⦌,
        simplicialGeometricWeakEquivalences
          (HigherToposTheory.rightMappingSpaceMap (SSet.opFunctor.map jZ) z' x) := fun x ↦
      geometric_rightMappingSpaceMap_of_isFullyFaithful (isFullyFaithful_op hjZ_ff) z' x
    have h1 := pointUnderComparison_pullback_zigzag (SSet.opFunctor.map jZ) z' (𝟙 (U1.obj Z).op) hjZ_op
    have h2 : LeftFibrationCovariantZigzag
        (Over.mk (simplicialUndercategoryProjection (SSet.const z' : Δ[0] ⟶ (U1.obj Z).op)))
        ((Over.pullback (𝟙 (U1.obj Z).op)).obj
          (Over.mk (simplicialUndercategoryProjection (SSet.const z' : Δ[0] ⟶ (U1.obj Z).op)))) :=
      LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId).app _).symm
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)))
    have h3 : LeftFibrationCovariantZigzag
        ((Over.pullback (𝟙 (U1.obj Z).op ≫ SSet.opFunctor.map jZ)).obj
          (Over.mk (simplicialUndercategoryProjection
            (SSet.const ((SSet.opFunctor.map jZ).app (op ⦋0⦌) z') : Δ[0] ⟶ (printedPresheaves Z).op))))
        ((Over.pullback (uliftOpIso.{u, u + 1} Z).hom).obj
          (printedOppositeYonedaRepresentedFamily Z hzFun)) := by
      have hmap : 𝟙 (U1.obj Z).op ≫ SSet.opFunctor.map jZ =
          (uliftOpIso.{u, u + 1} Z).hom ≫ printedOppositeYonedaEmbedding Z := by
        rw [Category.id_comp]
        dsimp only [printedOppositeYonedaEmbedding]
        have h1 : (uliftOpIso.{u, u + 1} Z).hom ≫ (liftedOpposite Z).hom = 𝟙 _ := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
        rw [← Category.assoc, h1, Category.id_comp]
      have hv : (SSet.opFunctor.map jZ).app (op ⦋0⦌) z' =
          SSet.opObjEquiv.symm (SSet.functionSpaceVertexEquiv _ _ hzFun) := by
        dsimp only [hzFun, hz, z']
        rw [Equiv.apply_symm_apply]
        rfl
      have hlf : leftFibrations ((Over.pullback (uliftOpIso.{u, u + 1} Z).hom).obj
          (printedOppositeYonedaRepresentedFamily Z hzFun)).hom :=
        leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
            ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)))
      let eIso : (Over.pullback (𝟙 (U1.obj Z).op ≫ SSet.opFunctor.map jZ)).obj
            (Over.mk (simplicialUndercategoryProjection
              (SSet.const ((SSet.opFunctor.map jZ).app (op ⦋0⦌) z') : Δ[0] ⟶ (printedPresheaves Z).op))) ≅
          (Over.pullback (uliftOpIso.{u, u + 1} Z).hom).obj
            (printedOppositeYonedaRepresentedFamily Z hzFun) :=
        pullbackCongr hmap _ ≪≫
          (Over.pullbackComp (uliftOpIso.{u, u + 1} Z).hom (printedOppositeYonedaEmbedding Z)).app _ ≪≫
          (Over.pullback (uliftOpIso.{u, u + 1} Z).hom).mapIso
            ((Over.pullback (printedOppositeYonedaEmbedding Z)).mapIso (eqToIso (by rw [hv])))
      exact LeftFibrationCovariantZigzag.of_iso eIso hlf
    exact Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.trans _ _ _ h1 h3)
  -- Pull `hZigZ_op` and `hZ_rep` back along `U1.map f₀.op` to compare with `hZigA_op` over `U1.obj A.op`!
  have hZ_to_spaces : LeftFibrationCovariantZigzag
      ((Over.pullback (uliftOpIso.{u, u + 1} Z).inv).obj
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const (SSet.opObjEquiv.symm (ULift.up z)) : Δ[0] ⟶ (U1.obj Z).op))))
      (Over.mk (pullback.snd pointedSpacesProjection hzFun)) := by
    have h1 := zigzag_pullback (uliftOpIso.{u, u + 1} Z).inv hZ_rep
    have h2 : LeftFibrationCovariantZigzag
        ((Over.pullback (uliftOpIso.{u, u + 1} Z).inv).obj
          ((Over.pullback (uliftOpIso.{u, u + 1} Z).hom).obj
            (printedOppositeYonedaRepresentedFamily Z hzFun)))
        (printedOppositeYonedaRepresentedFamily Z hzFun) :=
      LeftFibrationCovariantZigzag.of_iso
        ((((Over.pullbackComp (uliftOpIso.{u, u + 1} Z).inv (uliftOpIso.{u, u + 1} Z).hom).app _).symm) ≪≫
          pullbackCongr (uliftOpIso.{u, u + 1} Z).inv_hom_id _ ≪≫
          (Over.pullbackId).app _)
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)))
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 hZigZ_op)
  have hA_op_zig : LeftFibrationCovariantZigzag
      (printedOppositeYonedaRepresentedFamily A gFun)
      ((Over.pullback (U1.map (SSet.opFunctor.map f₀) ≫ (uliftOpIso.{u, u + 1} Z).inv)).obj
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const (SSet.opObjEquiv.symm (ULift.up z)) : Δ[0] ⟶ (U1.obj Z).op)))) := by
    have hPbG : LeftFibrationCovariantZigzag
        (Over.mk (pullback.snd pointedSpacesProjection gFun))
        ((Over.pullback (U1.map (SSet.opFunctor.map f₀))).obj
          (Over.mk (pullback.snd pointedSpacesProjection hzFun))) := by
      let S := (IsPullback.of_hasPullback (pullback.snd pointedSpacesProjection hzFun)
        (U1.map (SSet.opFunctor.map f₀))).paste_horiz
          (IsPullback.of_hasPullback pointedSpacesProjection hzFun)
      exact LeftFibrationCovariantZigzag.of_iso (Over.isoMk S.isoPullback S.isoPullback_hom_snd).symm
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection))
    have hBack := Relation.EqvGen.symm _ _ (zigzag_pullback (U1.map (SSet.opFunctor.map f₀)) hZ_to_spaces)
    have hComp : LeftFibrationCovariantZigzag
        ((Over.pullback (U1.map (SSet.opFunctor.map f₀))).obj
          ((Over.pullback (uliftOpIso.{u, u + 1} Z).inv).obj
            (Over.mk (simplicialUndercategoryProjection
              (SSet.const (SSet.opObjEquiv.symm (ULift.up z)) : Δ[0] ⟶ (U1.obj Z).op)))))
        ((Over.pullback (U1.map (SSet.opFunctor.map f₀) ≫ (uliftOpIso.{u, u + 1} Z).inv)).obj
          (Over.mk (simplicialUndercategoryProjection
            (SSet.const (SSet.opObjEquiv.symm (ULift.up z)) : Δ[0] ⟶ (U1.obj Z).op)))) :=
      LeftFibrationCovariantZigzag.of_iso
        (((Over.pullbackComp _ _).app _).symm)
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)))
    exact Relation.EqvGen.trans _ _ _ hZigA_op
      (Relation.EqvGen.trans _ _ _ hPbG (Relation.EqvGen.trans _ _ _ hBack hComp))
  -- Take `.op` of `hA_op_zig` to obtain a `RightFibrationZigzag` in `SSet.{u + 1}` over `U1.obj A`,
  -- then lift along `U2` to `SSet.{max (u + 1) v}` over `A'`!
  have hA_right_u1 : RightFibrationZigzag
      (Over.mk (PointwiseKanExtension.linkProjection (printedYonedaEmbedding A)
        (SSet.const G₀ : Δ[0] ⟶ printedPresheaves A)))
      ((Over.pullback (U1.map f₀)).obj
        (Over.mk (simplicialOvercategoryProjection (SSet.const (ULift.up z) : Δ[0] ⟶ U1.obj Z)))) := by
    let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
    let : (printedPresheaves A).op.Quasicategory := quasicategory_op
    let eA_op := (SSet.opFunctorCompOpFunctorIso.app (U1.obj A)).symm ≪≫
      SSet.opFunctor.mapIso (uliftOpIso.{u, u + 1} A)
    have hOpRight := RightFibrationZigzag.baseChange eA_op.hom
      (RightFibrationZigzag.of_leftFibrationCovariantZigzag_op hA_op_zig)
    have hEndL : RightFibrationZigzag
        (Over.mk (PointwiseKanExtension.linkProjection (printedYonedaEmbedding A)
          (SSet.const G₀ : Δ[0] ⟶ printedPresheaves A)))
        ((Over.pullback eA_op.hom).obj
          (Over.mk (SSet.opFunctor.map (printedOppositeYonedaRepresentedFamily A gFun).hom))) := by
      let X := SSet.functionSpaceVertexEquiv _ _ gFun
      let pIdx := PointwiseKanExtension.linkProjection (printedYonedaEmbedding A)
        (SSet.const X : Δ[0] ⟶ printedPresheaves A)
      let pOverX := simplicialOvercategoryProjection (SSet.const X : Δ[0] ⟶ printedPresheaves A)
      let qUnderX := simplicialUndercategoryProjection
        (SSet.const (SSet.opObjEquiv.symm X) : Δ[0] ⟶ (printedPresheaves A).op)
      have hYonOp : (uliftOpIso.{u, u + 1} A).hom ≫ printedOppositeYonedaEmbedding A =
          SSet.opFunctor.map (printedYonedaEmbedding A) := by
        dsimp only [printedOppositeYonedaEmbedding]
        rw [← Category.assoc]
        have h1 : (uliftOpIso.{u, u + 1} A).hom ≫ (liftedOpposite A).hom = 𝟙 _ := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
        rw [h1, Category.id_comp]
      let eOpA : Over.mk (SSet.opFunctor.map pIdx) ≅
          (Over.pullback (uliftOpIso.{u, u + 1} A).hom).obj
            (printedOppositeYonedaRepresentedFamily A gFun) :=
        opPullbackOverIso pOverX (printedYonedaEmbedding A) ≪≫
          (Over.pullback (SSet.opFunctor.map (printedYonedaEmbedding A))).mapIso
            (pointOvercategoryOpIso X) ≪≫
          pullbackCongr hYonOp.symm (Over.mk qUnderX) ≪≫
          (pullbackCompIso (uliftOpIso.{u, u + 1} A).hom (printedOppositeYonedaEmbedding A)
            (Over.mk qUnderX)).symm
      have hR : rightFibrations ((Over.pullback eA_op.hom).obj
          (Over.mk (SSet.opFunctor.map (printedOppositeYonedaRepresentedFamily A gFun).hom))).hom :=
        rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          ((leftFibrations_iff_op_rightFibrations _).1
            (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
              ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))))
      have hGoal : ∀ (G' : (printedPresheaves A) _⦋0⦌), G' = X →
          RightFibrationZigzag
            (Over.mk (PointwiseKanExtension.linkProjection (printedYonedaEmbedding A)
              (SSet.const G' : Δ[0] ⟶ printedPresheaves A)))
            ((Over.pullback eA_op.hom).obj
              (Over.mk (SSet.opFunctor.map (printedOppositeYonedaRepresentedFamily A gFun).hom))) := by
        intro G' hG'
        subst hG'
        exact RightFibrationZigzag.of_iso
          (opOverTransferIso (uliftOpIso.{u, u + 1} A) pIdx
            (printedOppositeYonedaRepresentedFamily A gFun).hom eOpA) hR
      exact hGoal G₀ hG₀_eq
    have hEndR : RightFibrationZigzag
        ((Over.pullback eA_op.hom).obj
          (Over.mk (SSet.opFunctor.map
            ((Over.pullback (U1.map (SSet.opFunctor.map f₀) ≫ (uliftOpIso.{u, u + 1} Z).inv)).obj
              (Over.mk (simplicialUndercategoryProjection
                (SSet.const (SSet.opObjEquiv.symm (ULift.up z)) : Δ[0] ⟶ (U1.obj Z).op)))).hom)))
        ((Over.pullback (U1.map f₀)).obj
          (Over.mk (simplicialOvercategoryProjection (SSet.const (ULift.up z) : Δ[0] ⟶ U1.obj Z)))) := by
      let zu1 : (U1.obj Z) _⦋0⦌ := ULift.up z
      let pU1Z := simplicialOvercategoryProjection (SSet.const zu1 : Δ[0] ⟶ U1.obj Z)
      let z' : (U1.obj Z).op _⦋0⦌ := SSet.opObjEquiv.symm zu1
      let qU1Z := simplicialUndercategoryProjection (SSet.const z' : Δ[0] ⟶ (U1.obj Z).op)
      let gOp : U1.obj A.op ⟶ (U1.obj Z).op :=
        U1.map (SSet.opFunctor.map f₀) ≫ (uliftOpIso.{u, u + 1} Z).inv
      have hTgt : rightFibrations ((Over.pullback (U1.map f₀)).obj (Over.mk pU1Z)).hom :=
        rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
      have hfOp : (uliftOpIso.{u, u + 1} A).hom ≫ gOp = SSet.opFunctor.map (U1.map f₀) :=
        uliftOpIso_naturality.{u, u + 1} f₀
      let eOpA : Over.mk (SSet.opFunctor.map ((Over.pullback (U1.map f₀)).obj (Over.mk pU1Z)).hom) ≅
          (Over.pullback (uliftOpIso.{u, u + 1} A).hom).obj ((Over.pullback gOp).obj (Over.mk qU1Z)) :=
        opPullbackOverIso pU1Z (U1.map f₀) ≪≫
          (Over.pullback (SSet.opFunctor.map (U1.map f₀))).mapIso (pointOvercategoryOpIso zu1) ≪≫
          pullbackCongr hfOp.symm (Over.mk qU1Z) ≪≫
          (pullbackCompIso (uliftOpIso.{u, u + 1} A).hom gOp (Over.mk qU1Z)).symm
      exact RightFibrationZigzag.of_iso
        (opOverTransferIso (uliftOpIso.{u, u + 1} A)
          ((Over.pullback (U1.map f₀)).obj (Over.mk pU1Z)).hom
          ((Over.pullback gOp).obj (Over.mk qU1Z)).hom eOpA).symm hTgt
    exact Relation.EqvGen.trans _ _ _ hEndL (Relation.EqvGen.trans _ _ _ hOpRight hEndR)
  -- Lift `hA_right_u1` along `U2` and match endpoints with `densityIndex A G_y` and `(f')^*(Z'_{/z})`.
  have hU2_zig := RightFibrationZigzag.of_ulift.{u + 1, v} hA_right_u1
  have hU2_L : RightFibrationZigzag
      (Over.mk (PointwiseKanExtension.linkProjection (PresheafAmbient.yoneda.{u, v} A)
        (SSet.const G_y : Δ[0] ⟶ PresheafAmbient.presheaves.{u, v} A)))
      (Over.mk (U2.map (PointwiseKanExtension.linkProjection (printedYonedaEmbedding A)
        (SSet.const G₀ : Δ[0] ⟶ printedPresheaves A)))) := by
    have hR : rightFibrations (U2.map (PointwiseKanExtension.linkProjection (printedYonedaEmbedding A)
        (SSet.const G₀ : Δ[0] ⟶ printedPresheaves A))) :=
      rightFibrations_ulift.{u + 1, v}
        (rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          ((isRightFibration_iff_rightFibrations _).1
            (isRightFibration_simplicialOvercategoryProjection _)))
    exact RightFibrationZigzag.of_iso
      (Over.isoMk (PresheafAmbient.densityIndexIso.{u, v} A G₀).symm (by
        dsimp only [Over.mk_hom, Iso.symm_hom]
        rw [← PresheafAmbient.densityIndexIso_projection A G₀, Iso.inv_hom_id_assoc])) hR
  have hU2_R : RightFibrationZigzag
      (Over.mk (U2.map ((Over.pullback (U1.map f₀)).obj
        (Over.mk (simplicialOvercategoryProjection (SSet.const (ULift.up z) : Δ[0] ⟶ U1.obj Z)))).hom))
      ((Over.pullback f').obj (Over.mk pzZ')) := by
    let zu1 : (U1.obj Z) _⦋0⦌ := ULift.up z
    let pU1Z := simplicialOvercategoryProjection (SSet.const zu1 : Δ[0] ⟶ U1.obj Z)
    have hTgt : rightFibrations ((Over.pullback f').obj (Over.mk pzZ')).hom :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
    let eTot := uliftPullbackOverIso.{u + 1, v} pU1Z (U1.map f₀) ≪≫
      (Over.pullback f').mapIso (uliftPointOvercategoryOverIso.{u + 1, v} zu1)
    exact RightFibrationZigzag.of_iso eTot hTgt
  have hAll : RightFibrationZigzag
      (Over.mk (PointwiseKanExtension.linkProjection (PresheafAmbient.yoneda.{u, v} A)
        (SSet.const G_y : Δ[0] ⟶ PresheafAmbient.presheaves.{u, v} A)))
      ((Over.pullback (PresheafAmbient.yoneda.{u, v} A ≫ F)).obj (Over.mk pyD)) :=
    Relation.EqvGen.trans _ _ _ hU2_L
      (Relation.EqvGen.trans _ _ _ hU2_zig
        (Relation.EqvGen.trans _ _ _ hU2_R
          (Relation.EqvGen.trans _ _ _ hL3
            (Relation.EqvGen.trans _ _ _ hL2 hL1))))
  have hIdxRF : rightFibrations (PointwiseKanExtension.linkProjection (PresheafAmbient.yoneda.{u, v} A)
      (SSet.const G_y : Δ[0] ⟶ PresheafAmbient.presheaves.{u, v} A)) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  exact exists_rightFibrationPointwiseEquivalence_of_zigzag hIdxRF hAll

set_option maxHeartbeats 400000 in
/-- Every colimit-preserving functor `F : PresheafAmbient.presheaves.{u, v} A ⟶ Y` into an
∞-topos `IsInfinityTopos.{u, v} Y` pulls back every point overcategory `Y_{/y} ⟶ Y` to a
representable right fibration (equivalently, its total space has a final object). -/
private theorem isRepresentableRightFibration_pullback_pointOvercategory
    {A : SSet.{u}} {Y : SSet.{max (u + 1) v}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, v} Y)
    {F : PresheafAmbient.presheaves.{u, v} A ⟶ Y}
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F) (y : Y _⦋0⦌) :
    IsRepresentableRightFibration
      (pullback.snd (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ Y)) F) := by
  let PA := PresheafAmbient.presheaves.{u, v} A
  let : PA.Quasicategory :=
    (quasicategory_ulift_iff (printedPresheaves A)).2 (functorSimplicialSet_quasicategory _ _)
  let pyD := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ Y)
  let py := pullback.snd pyD F
  let Ey := pullback pyD F
  have hpyD : rightFibrations pyD :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hpy : rightFibrations py :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback pyD F) hpyD
  let : SSet.InnerFibration py := (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hpy)
  let : Ey.Quasicategory := SSet.quasicategory_of_innerFibration py
  refine ⟨(isRightFibration_iff_rightFibrations py).2 hpy, ?_⟩
  -- Factor `yoneda A ≫ F` and `y` through a small full subcategory `Z`.
  obtain ⟨Z, _, k, z, f₀, hk, ⟨hIsoY⟩, hHom⟩ :=
    exists_small_fullSubcategory_factorization hY (PresheafAmbient.yoneda.{u, v} A ≫ F) y
  let U1 := SSet.uliftFunctor.{u + 1, u}
  let G₀ : (printedPresheaves A) _⦋0⦌ :=
    ((pre (U1.map (SSet.opFunctor.map f₀))).app spaces.{u}).app (op ⦋0⦌)
      ((printedYonedaEmbedding Z).app (op ⦋0⦌) (ULift.up z))
  let Gy : PA _⦋0⦌ := ULift.up G₀
  obtain ⟨w, hw⟩ := exists_densityIndex_pullback_equivalence F y k hk z f₀ hIsoY hHom
  -- Lift `w` along the trivial Kan fibration `sectionSpaceRestriction` for `densityCone A Gy ≫ F`.
  let K := PresheafAmbient.densityIndex.{u, v} A Gy
  let : FunctorToTypes.Small.{u} K := PresheafAmbient.densityIndex_small A Gy
  let cGy : simplicialJoin K (Δ[0] : SSet.{max (u + 1) v}) ⟶ PA :=
    PresheafAmbient.densityCone.{u, v} A Gy
  have hcGy : IsColimitDiagram cGy := PresheafAmbient.isColimitDiagram_densityCone A Gy
  have hcGyF : IsColimitDiagram (cGy ≫ F) := hF (K := K) cGy hcGy
  let iK := simplicialJoinInl K (Δ[0] : SSet.{max (u + 1) v})
  let : Mono iK := LeanFormalizations.Quasicategories.mono_inl K (Δ[0] : SSet.{max (u + 1) v})
  have hRestrEquiv : HasSimplicialHomotopyInverse (sectionSpaceRestriction iK pyD (cGy ≫ F)) :=
    (isColimitDiagram_iff_representableSectionRestriction (cGy ≫ F)).1 hcGyF y
  -- A Kan fibration with a simplicial homotopy inverse is a trivial Kan fibration, hence surjective on 0-simplices.
  have hRestrTriv : (monomorphisms SSet.{max (u + 1) v}).rlp
      (sectionSpaceRestriction iK pyD (cGy ≫ F)) := by
    let : HomotopicalAlgebra.Fibration (sectionSpaceRestriction iK pyD (cGy ≫ F)) :=
      fibration_sectionSpaceRestriction hpyD iK (cGy ≫ F)
    let : (sectionSpace pyD (cGy ≫ F)).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpyD _
    let : (sectionSpace pyD (iK ≫ cGy ≫ F)).KanComplex :=
      sectionSpace_kanComplex_of_rightFibration _ hpyD _
    obtain ⟨s, ⟨H⟩, ⟨J⟩⟩ := hRestrEquiv
    exact LeanFormalizations.Quasicategories.rlp_monomorphisms_of_fibration_of_homotopyInverse
      (sectionSpaceRestriction iK pyD (cGy ≫ F)) s H J
  -- Build the 0-simplex `w₁` of `sectionSpace pyD (iK ≫ cGy ≫ F)` from `w`.
  let w₁ : K ⟶ simplicialOvercategory (SSet.const y : Δ[0] ⟶ Y) :=
    w.left ≫ pullback.fst pyD (PresheafAmbient.yoneda.{u, v} A ≫ F)
  have hw₁_base : w₁ ≫ pyD = iK ≫ cGy ≫ F := by
    dsimp only [w₁]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hww : w.left ≫ pullback.snd pyD (PresheafAmbient.yoneda.{u, v} A ≫ F) =
        PointwiseKanExtension.linkProjection (PresheafAmbient.yoneda.{u, v} A)
          (SSet.const Gy : Δ[0] ⟶ PA) := w.w
    rw [hww, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (PointwiseKanExtension.linkEvaluation_inl (PresheafAmbient.yoneda.{u, v} A)
      (SSet.const Gy : Δ[0] ⟶ PA)).symm
  let s₀ : (sectionSpace pyD (iK ≫ cGy ≫ F)) _⦋0⦌ :=
    SSet.yonedaEquiv ((sectionSpaceHomEquiv pyD (iK ≫ cGy ≫ F) Δ[0]).symm
      ⟨fst K Δ[0] ≫ w₁, by rw [Category.assoc, hw₁_base]⟩)
  -- Surjectivity on 0-simplices of the trivial Kan fibration `sectionSpaceRestriction`.
  let i0 : (∂Δ[0] : (Δ[0] : SSet.{max (u + 1) v}).Subcomplex).toSSet ⟶ Δ[0] :=
    (∂Δ[0] : (Δ[0] : SSet.{max (u + 1) v}).Subcomplex).ι
  have hInit : IsInitial (∂Δ[0] : SSet.{max (u + 1) v}) :=
    (SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{max (u + 1) v}))).ofIso
      (Subcomplex.eqToIso SSet.boundary_zero.symm)
  let sqLift : CommSq (hInit.to _) i0 (sectionSpaceRestriction iK pyD (cGy ≫ F))
      (SSet.yonedaEquiv.symm s₀) := ⟨hInit.hom_ext _ _⟩
  obtain ⟨l⟩ := ((hRestrTriv i0 (inferInstance : Mono i0)).sq_hasLift sqLift).exists_lift
  let σY : simplicialJoin K (Δ[0] : SSet.{max (u + 1) v}) ⟶
      simplicialOvercategory (SSet.const y : Δ[0] ⟶ Y) :=
    lift (𝟙 (simplicialJoin K Δ[0])) (stdSimplex.isTerminalObj₀.from _) ≫
      (sectionSpaceHomEquiv pyD (cGy ≫ F) Δ[0] l.l).val
  have hσY_proj : σY ≫ pyD = cGy ≫ F := by
    dsimp only [σY]
    rw [Category.assoc, (sectionSpaceHomEquiv pyD (cGy ≫ F) Δ[0] l.l).property,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  have hσY_base : iK ≫ σY = w₁ := by
    have hfac := congrArg (fun m ↦ (sectionSpaceHomEquiv pyD (iK ≫ cGy ≫ F) Δ[0] m).val) l.fac_right
    rw [sectionSpaceHomEquiv_comp_restriction] at hfac
    have hs₀Val : (sectionSpaceHomEquiv pyD (iK ≫ cGy ≫ F) Δ[0] (SSet.yonedaEquiv.symm s₀)).val =
        fst K Δ[0] ≫ w₁ := by
      dsimp only [s₀]
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rw [hs₀Val] at hfac
    dsimp only [σY]
    have h1 : iK ≫ lift (𝟙 (simplicialJoin K Δ[0])) (stdSimplex.isTerminalObj₀.from _) =
        lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ (iK ▷ Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, h1, Category.assoc, hfac, CartesianMonoidalCategory.lift_fst_assoc,
      Category.id_comp]
  -- Pair `σY` and `cGy` into a cone `σ : K▹ ⟶ Ey`, and let `e` be its apex.
  let σ : simplicialJoin K (Δ[0] : SSet.{max (u + 1) v}) ⟶ Ey := pullback.lift σY cGy hσY_proj
  let e : Ey _⦋0⦌ := SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ σ)
  have hσ_apex : simplicialJoinInr K Δ[0] ≫ σ = SSet.const e := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  have hpy_e : py.app (op ⦋0⦌) e = Gy := by
    have h1 : simplicialJoinInr K Δ[0] ≫ σ ≫ py = SSet.const Gy := by
      rw [show σ ≫ py = cGy from pullback.lift_snd _ _ _]
      exact PointwiseKanExtension.linkEvaluation_inr (PresheafAmbient.yoneda.{u, v} A)
        (SSet.const Gy : Δ[0] ⟶ PA)
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [← Category.assoc, hσ_apex, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h2
    exact h2
  -- Show `e` is final in `Ey` by checking `RightFibrationPointwiseEquivalence` of `qe : (Ey)_{/e} ⟶ Ey` over `PA`.
  refine ⟨e, ?_⟩
  let qe := simplicialOvercategoryProjection (SSet.const e : Δ[0] ⟶ Ey)
  have hqe : rightFibrations qe :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hqepy : rightFibrations (qe ≫ py) := rightFibrations.comp_mem _ _ hqe hpy
  let P_over : Over PA := Over.mk (qe ≫ py)
  let Q_over : Over PA := Over.mk py
  let qMap : P_over ⟶ Q_over := Over.homMk qe rfl
  -- First check `qMap` is a pointwise equivalence on all representable vertices `yoneda A (a)`.
  have hRep : ∀ a : (PresheafAmbient.ambientLift.{u, v}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A)) _⦋0⦌,
      HasSimplicialHomotopyInverse (vertexFiberMap (qe ≫ py) py qe rfl
        (SSet.const ((PresheafAmbient.yoneda.{u, v} A).app (op ⦋0⦌) a))) := by
    -- Pull `qMap` back along `yoneda A` and factor `w` through `σ' : K ⟶ (Ey)_{/e}`!
    let jA := PresheafAmbient.yoneda.{u, v} A
    let σ' : K ⟶ simplicialOvercategory (SSet.const e : Δ[0] ⟶ Ey) :=
      (simplicialOvercategoryHomEquiv (SSet.const e) K).symm ⟨σ, hσ_apex⟩
    have hσ'_q : σ' ≫ qe = iK ≫ σ := by
      change σ' ≫ simplicialOvercategoryProjection (SSet.const e) = iK ≫ σ
      rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    have hConstEq : (SSet.const e : Δ[0] ⟶ Ey) ≫ py = SSet.const Gy := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, hpy_e]
    let eCong : simplicialOvercategory ((SSet.const e : Δ[0] ⟶ Ey) ≫ py) ≅
        simplicialOvercategory (SSet.const Gy : Δ[0] ⟶ PA) := eqToIso (by rw [hConstEq])
    let rGy := simplicialOvercategoryProjection (SSet.const Gy : Δ[0] ⟶ PA)
    let sTriv : simplicialOvercategory (SSet.const e : Δ[0] ⟶ Ey) ⟶
        simplicialOvercategory (SSet.const Gy : Δ[0] ⟶ PA) :=
      simplicialOvercategoryPostcomp (SSet.const e) py ≫ eCong.hom
    have hsTriv_w : sTriv ≫ rGy = qe ≫ py := by
      have aux : ∀ (g : Δ[0] ⟶ PA) (hg : (SSet.const e : Δ[0] ⟶ Ey) ≫ py = g),
          simplicialOvercategoryPostcomp (SSet.const e) py ≫ (eqToIso (by rw [hg])).hom ≫
            simplicialOvercategoryProjection g = qe ≫ py := by
        intro g hg; subst hg
        simpa only [eqToIso_refl, Iso.refl_hom, Category.id_comp, simplicialOvercategoryPostcomp,
          qe, Category.id_comp] using
          simplicialOvercategoryChange_projection (SSet.const e) (𝟙 Δ[0]) py (Category.id_comp _)
      exact aux (SSet.const Gy) hConstEq
    have hsTriv_triv : trivialKanFibrations sTriv :=
      trivialKanFibrations.comp_mem _ _
        (trivialKanFibrations_pointOvercategoryPostcomp
          ((isRightFibration_iff_rightFibrations py).2 hpy) (SSet.const e))
        (trivialKanFibrations.of_isIso _)
    have hσ'_sTriv : σ' ≫ sTriv = pullback.fst rGy jA := by
      have aux : ∀ (g : Δ[0] ⟶ PA) (hg : (SSet.const e : Δ[0] ⟶ Ey) ≫ py = g)
          (f : K ⟶ simplicialOvercategory g),
          (simplicialOvercategoryHomEquiv g K f).val = cGy →
          σ' ≫ simplicialOvercategoryPostcomp (SSet.const e) py ≫ (eqToIso (by rw [hg])).hom = f := by
        intro g hg f hf
        subst hg
        rw [eqToIso_refl, Iso.refl_hom, Category.comp_id]
        apply (simplicialOvercategoryHomEquiv _ K).injective
        apply Subtype.ext
        rw [hf, simplicialOvercategoryPostcomp, simplicialOvercategoryHomEquiv_change]
        have hid : simplicialJoinBifunctor.map (𝟙 K ×ₘ 𝟙 (Δ[0] : SSet.{max (u + 1) v})) = 𝟙 _ := by
          change simplicialJoinBifunctor.map (𝟙 (K, (Δ[0] : SSet.{max (u + 1) v}))) = 𝟙 _
          exact CategoryTheory.Functor.map_id _ _
        rw [hid, Category.id_comp]
        dsimp only [σ']
        rw [Equiv.apply_symm_apply]
        exact pullback.lift_snd _ _ _
      exact aux (SSet.const Gy) hConstEq (pullback.fst rGy jA) rfl
    -- Lift `σ'` into `P_A := (Over.pullback jA).obj P_over` over `A'`.
    let P_A := (Over.pullback jA).obj P_over
    let Q_A := (Over.pullback jA).obj Q_over
    let K_A : Over _ := Over.mk (PointwiseKanExtension.linkProjection jA (SSet.const Gy : Δ[0] ⟶ PA))
    let q_A : P_A ⟶ Q_A := (Over.pullback jA).map qMap
    let s_A : P_A ⟶ K_A :=
      Over.homMk (pullback.lift (pullback.fst P_over.hom jA ≫ sTriv) (pullback.snd P_over.hom jA)
        (by rw [Category.assoc, hsTriv_w]; exact pullback.condition))
        (by
          change pullback.lift _ _ _ ≫ pullback.snd rGy jA = pullback.snd P_over.hom jA
          exact pullback.lift_snd _ _ _)
    let σ'' : K_A ⟶ P_A :=
      Over.homMk (pullback.lift σ' (PointwiseKanExtension.linkProjection jA (SSet.const Gy))
        (by
          change σ' ≫ qe ≫ py = pullback.snd rGy jA ≫ jA
          rw [← hsTriv_w, ← Category.assoc, hσ'_sTriv, pullback.condition]))
        (by
          change pullback.lift _ _ _ ≫ pullback.snd P_over.hom jA = _
          exact pullback.lift_snd _ _ _)
    have hσ''_sA : σ'' ≫ s_A = 𝟙 K_A := by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · simp only [Over.comp_left, Over.id_left, σ'', s_A, Over.homMk_left, Category.assoc,
          pullback.lift_fst, pullback.lift_fst_assoc, hσ'_sTriv, Category.id_comp]
        rfl
      · simp only [Over.comp_left, Over.id_left, σ'', s_A, Over.homMk_left, Category.assoc,
          pullback.lift_snd, Category.id_comp]
    -- Compare `Q_A` with `(Over.pullback (jA ≫ F)).obj (Over.mk pyD)` via `pullbackCompIso`.
    let eQ : Q_A ≅ (Over.pullback (jA ≫ F)).obj (Over.mk pyD) :=
      pullbackCompIso jA F (Over.mk pyD)
    have hσ''_qA : σ'' ≫ q_A ≫ eQ.hom = w := by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · have heQ : eQ.hom.left ≫ pullback.fst (Over.mk pyD).hom (jA ≫ F) =
            pullback.fst Q_over.hom jA ≫ pullback.fst pyD F :=
          IsPullback.isoPullback_hom_fst _
        have hqA : q_A.left ≫ pullback.fst Q_over.hom jA = pullback.fst P_over.hom jA ≫ qe :=
          pullback.lift_fst _ _ _
        have hσFst : σ''.left ≫ pullback.fst P_over.hom jA = σ' := pullback.lift_fst _ _ _
        change σ''.left ≫ q_A.left ≫ eQ.hom.left ≫ pullback.fst (Over.mk pyD).hom (jA ≫ F) =
          w.left ≫ pullback.fst (Over.mk pyD).hom (jA ≫ F)
        calc
          σ''.left ≫ q_A.left ≫ eQ.hom.left ≫ pullback.fst (Over.mk pyD).hom (jA ≫ F)
              = σ''.left ≫ (q_A.left ≫ pullback.fst Q_over.hom jA) ≫ pullback.fst pyD F := by
                  rw [heQ, Category.assoc]
          _ = (σ''.left ≫ pullback.fst P_over.hom jA) ≫ qe ≫ pullback.fst pyD F := by
                  rw [hqA, Category.assoc, Category.assoc]
          _ = (σ' ≫ qe) ≫ pullback.fst pyD F := by rw [hσFst, Category.assoc]
          _ = iK ≫ (σ ≫ pullback.fst pyD F) := by rw [hσ'_q, Category.assoc]
          _ = w.left ≫ pullback.fst (Over.mk pyD).hom (jA ≫ F) := by
                  rw [pullback.lift_fst, hσY_base]; rfl
      · have h1 := (σ'' ≫ q_A ≫ eQ.hom).w
        have h2 := w.w
        exact h1.trans h2.symm
    have hKA : rightFibrations K_A.hom :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
    have hPA : rightFibrations P_A.hom :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hqepy
    have hQA : rightFibrations Q_A.hom :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hpy
    have hQA' : rightFibrations ((Over.pullback (jA ≫ F)).obj (Over.mk pyD)).hom :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hpyD
    have hsA_triv : trivialKanFibrations s_A.left := by
      have hpb : IsPullback (pullback.fst P_over.hom jA) s_A.left sTriv (pullback.fst rGy jA) :=
        IsPullback.of_bot
          (by
            have h1 : s_A.left ≫ pullback.snd rGy jA = pullback.snd P_over.hom jA :=
              pullback.lift_snd _ _ _
            rw [h1, hsTriv_w]
            exact IsPullback.of_hasPullback P_over.hom jA)
          (pullback.lift_fst _ _ _).symm
          (IsPullback.of_hasPullback rGy jA)
      exact trivialKanFibrations.of_isPullback hpb hsTriv_triv
    have hsA_pt : RightFibrationPointwiseEquivalence s_A :=
      rightFibrationPointwiseEquivalence_of_rlp_monomorphisms s_A
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hsA_triv)
    have hσ''_pt : RightFibrationPointwiseEquivalence σ'' :=
      rightFibrationPointwiseEquivalence_of_comp_right hKA hPA hKA hsA_pt
        (hσ''_sA.symm ▸ rightFibrationPointwiseEquivalence_id K_A)
    have hqAeQ_pt : RightFibrationPointwiseEquivalence (q_A ≫ eQ.hom) :=
      rightFibrationPointwiseEquivalence_of_comp_left hKA hPA hQA' hσ''_pt
        (hσ''_qA.symm ▸ hw)
    have heQ_pt : RightFibrationPointwiseEquivalence eQ.hom := by
      have : IsIso eQ.hom.left := ((Over.forget _).mapIso eQ).isIso_hom
      exact rightFibrationPointwiseEquivalence_of_rlp_monomorphisms eQ.hom
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations.of_isIso _)
    have hqA_pt : RightFibrationPointwiseEquivalence q_A :=
      rightFibrationPointwiseEquivalence_of_comp_right hPA hQA hQA' heQ_pt hqAeQ_pt
    intro a
    let va : (Δ[0] : SSet.{max (u + 1) v}) ⟶ _ := SSet.const a
    have ha := hqA_pt va
    let eP := pullbackLeftPullbackSndIso P_over.hom jA va
    let eQ' := pullbackLeftPullbackSndIso Q_over.hom jA va
    have hcomm : vertexFiberMap P_A.hom Q_A.hom q_A.left q_A.w va ≫ eQ'.hom =
        eP.hom ≫ vertexFiberMap P_over.hom Q_over.hom qMap.left qMap.w (va ≫ jA) := by
      apply pullback.hom_ext
      · simp [P_A, Q_A, q_A, eP, eQ', pullbackLeftPullbackSndIso, vertexFiberMap, Over.pullback]
      · simp [P_A, Q_A, q_A, eP, eQ', pullbackLeftPullbackSndIso, vertexFiberMap, Over.pullback]
    let : (Δ[0] : SSet.{max (u + 1) v}).KanComplex := kanComplex_standardPoint
    let : (pullback P_A.hom va).KanComplex := kanComplex_pullback_of_rightFibrations _ hPA _
    let : (pullback Q_A.hom va).KanComplex := kanComplex_pullback_of_rightFibrations _ hQA _
    let : (pullback P_over.hom (va ≫ jA)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hqepy _
    let : (pullback Q_over.hom (va ≫ jA)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hpy _
    have hRes := (homotopyInverse_iff_of_square hcomm
      (hasSimplicialHomotopyInverse_of_iso eP)
      (hasSimplicialHomotopyInverse_of_iso eQ')).1 ha
    have hvEq : va ≫ jA = SSet.const (jA.app (op ⦋0⦌) a) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
    have hAux : ∀ (w' : Δ[0] ⟶ PA), va ≫ jA = w' →
        HasSimplicialHomotopyInverse (vertexFiberMap P_over.hom Q_over.hom qMap.left qMap.w w') := by
      intro w' hw'; subst hw'; exact hRes
    exact hAux _ hvEq
  -- Step A extends `hRep` from representables to EVERY vertex `X : PA _⦋0⦌` via `densityCone A X`!
  have hqMap_pt : RightFibrationPointwiseEquivalence qMap := by
    intro v
    let X : PA _⦋0⦌ := SSet.yonedaEquiv v
    have hv : v = SSet.const X := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have hGoal : ∀ (v' : Δ[0] ⟶ PA), v' = SSet.const X →
        HasSimplicialHomotopyInverse (vertexFiberMap P_over.hom Q_over.hom qMap.left qMap.w v') := by
      intro v' hv'
      subst hv'
      let KX := PresheafAmbient.densityIndex.{u, v} A X
      let : FunctorToTypes.Small.{u} KX := PresheafAmbient.densityIndex_small A X
      let cX : simplicialJoin KX (Δ[0] : SSet.{max (u + 1) v}) ⟶ PA :=
        PresheafAmbient.densityCone.{u, v} A X
      have hcX : IsColimitDiagram cX := PresheafAmbient.isColimitDiagram_densityCone A X
      have hcXF : IsColimitDiagram (cX ≫ F) := hF (K := KX) cX hcX
      have hApex := hasSimplicialHomotopyInverse_vertexFiberMap_apex_of_colimit cX hcX F hcXF y e
        (fun k ↦ by
          have hkBase : (simplicialRightConeDiagram.app KX ≫ cX).app (op ⦋0⦌) k =
              (PresheafAmbient.yoneda.{u, v} A).app (op ⦋0⦌)
                ((PointwiseKanExtension.linkProjection (PresheafAmbient.yoneda.{u, v} A)
                  (SSet.const X : Δ[0] ⟶ PA)).app (op ⦋0⦌) k) := by
            have h1 := PointwiseKanExtension.linkEvaluation_inl (PresheafAmbient.yoneda.{u, v} A)
              (SSet.const X : Δ[0] ⟶ PA)
            exact congrArg (fun m ↦ m.app (op ⦋0⦌) k) h1
          rw [hkBase]
          exact hRep _)
      have hApexEq : simplicialRightConePoint.app KX ≫ cX = SSet.const X :=
        PointwiseKanExtension.linkEvaluation_inr (PresheafAmbient.yoneda.{u, v} A)
          (SSet.const X : Δ[0] ⟶ PA)
      have hApex' : HasSimplicialHomotopyInverse (vertexFiberMap P_over.hom Q_over.hom qMap.left qMap.w
          (simplicialRightConePoint.app KX ≫ cX)) := hApex
      have hAux : ∀ (w : Δ[0] ⟶ PA), simplicialRightConePoint.app KX ≫ cX = w →
          HasSimplicialHomotopyInverse (vertexFiberMap P_over.hom Q_over.hom qMap.left qMap.w w) := by
        intro w hw; subst hw; exact hApex'
      exact hAux (SSet.const X) hApexEq
    exact hGoal v hv
  -- Conclude `IsFinal Ey e` via `isFinal_of_contravariantHEquivalences_rightFibrationPointInclusion`!
  have hqMap_contra : contravariantHEquivalences PA qMap :=
    (contravariantHEquivalences_iff_rightFibrationPointwiseEquivalence qMap hqepy hpy).2 hqMap_pt
  let id_e : (simplicialOvercategory (SSet.const e : Δ[0] ⟶ Ey)) _⦋0⦌ :=
    (simplicialOvercategoryIsoShared (SSet.const e : Δ[0] ⟶ Ey)).inv.app (op ⦋0⦌)
      (LeanFormalizations.Quasicategories.pointOvercategoryIdentity e)
  have hid_e_final : IsFinal (simplicialOvercategory (SSet.const e : Δ[0] ⟶ Ey)) id_e :=
    (LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity e).map_iso
      (simplicialOvercategoryIsoShared (SSet.const e : Δ[0] ⟶ Ey)).symm
  have hid_e_proj : qe.app (op ⦋0⦌) id_e = e := by
    have h1 := congrArg (fun m ↦ m.app (op ⦋0⦌) id_e)
      (simplicialOvercategoryIsoShared_projection (SSet.const e : Δ[0] ⟶ Ey))
    have h2 : (simplicialOvercategoryIsoShared (SSet.const e : Δ[0] ⟶ Ey)).hom.app (op ⦋0⦌) id_e =
        LeanFormalizations.Quasicategories.pointOvercategoryIdentity e :=
      congrArg (fun m ↦ m.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.pointOvercategoryIdentity e))
        (simplicialOvercategoryIsoShared (SSet.const e : Δ[0] ⟶ Ey)).inv_hom_id
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1
    rw [h2] at h1
    have h3 : (leftJoinExtensionsProjection (SSet.const e : Δ[0] ⟶ Ey)).app (op ⦋0⦌)
        (LeanFormalizations.Quasicategories.pointOvercategoryIdentity e) = e := by
      have h4 := congrArg SSet.yonedaEquiv
        (LeanFormalizations.Quasicategories.pointOvercategoryIdentity_comp_projection e)
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h4
      exact h4
    exact h1.symm.trans h3
  have hPt_qe : contravariantHEquivalences PA (rightFibrationPointInclusion (qe ≫ py) id_e) :=
    contravariantHEquivalences_rightFibrationPointInclusion_of_isFinal (qe ≫ py) id_e hid_e_final
  let ePt : Over.mk (SSet.const id_e ≫ qe ≫ py) ≅ Over.mk (SSet.const e ≫ py) :=
    Over.isoMk (Iso.refl Δ[0]) (by
      change 𝟙 Δ[0] ≫ SSet.const e ≫ py = SSet.const id_e ≫ qe ≫ py
      rw [Category.id_comp, ← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, hid_e_proj])
  have hPt_comp : rightFibrationPointInclusion (qe ≫ py) id_e ≫ qMap =
      ePt.hom ≫ rightFibrationPointInclusion py e := by
    apply Over.OverMorphism.ext
    change (SSet.const id_e : Δ[0] ⟶ _) ≫ qe = 𝟙 Δ[0] ≫ SSet.const e
    rw [Category.id_comp]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, hid_e_proj]
  have hPt_py : contravariantHEquivalences PA (rightFibrationPointInclusion py e) := by
    have hComp := contravariantHEquivalences_of_comp hPt_qe hqMap_contra
    rw [hPt_comp] at hComp
    have hIsoE : contravariantHEquivalences PA ePt.inv :=
      contravariantHEquivalences_of_rlp_monomorphisms _
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations.of_isIso _)
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using
      contravariantHEquivalences_of_comp hIsoE hComp
  exact isFinal_of_contravariantHEquivalences_rightFibrationPointInclusion py hpy e hPt_py

/-- Every `u`-small-colimit-preserving functor out of `PresheafAmbient.presheaves.{u, v} A`
into an ∞-topos `IsInfinityTopos.{u, v} Y` admits a right adjoint. -/
theorem exists_rightAdjoint_of_preservesSmallColimits_isInfinityTopos
    {A : SSet.{u}} {Y : SSet.{max (u + 1) v}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, v} Y)
    {F : PresheafAmbient.presheaves.{u, v} A ⟶ Y}
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F) :
    ∃ G : Y ⟶ PresheafAmbient.presheaves.{u, v} A, IsQuasicategoryLeftAdjoint F G := by
  let : (PresheafAmbient.presheaves.{u, v} A).Quasicategory :=
    (quasicategory_ulift_iff (printedPresheaves A)).2 (functorSimplicialSet_quasicategory _ _)
  refine (exists_rightAdjoint_iff_pullback_preservesRepresentability F).2 ?_
  refine (preservesRepresentableRightFibrations_iff_pointOvercategories F).2 ?_
  intro y
  exact isRepresentableRightFibration_pullback_pointOvercategory hY hF y

/-! ### Section 4: Algebraic universal property of presheaf ∞-categories -/

/-- The full subcategory of left exact functors `C ⟶ D`. -/
@[expose] def leftExactFunctors (C D : SSet.{u}) : ((ihom C).obj D).Subcomplex :=
  fullSubcategory _ (fun v ↦ IsLeftExact ((SSet.functionSpaceVertexEquiv C D).symm
    (SSet.HomotopyCategory.objEquiv v)))

/-- `printedYonedaEmbedding D` is left exact whenever `D` admits finite limits. -/
theorem isLeftExact_printedYonedaEmbedding {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) :
    IsLeftExact (printedYonedaEmbedding D) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  let : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hDU : AdmitsFiniteColimits ((SSet.uliftFunctor.{u + 1, u}).obj D).op :=
    admitsFiniteColimits_op_ulift hD
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams hDU (printedYonedaEmbedding D)).2
    fun K _ q hq ↦ ?_
  exact isLimitDiagram_printedYoneda_of_lifted q hq

/-- `PresheafAmbient.yoneda.{u, v} D` is left exact whenever `D` admits finite limits. -/
theorem isLeftExact_yoneda {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) :
    IsLeftExact (PresheafAmbient.yoneda.{u, v} D) :=
  (isLeftExact_ulift_iff (printedYonedaEmbedding D)).2 (isLeftExact_printedYonedaEmbedding hD)

/-- Characterization of algebraic morphisms out of `PresheafAmbient.presheaves.{u, v} D`
when `D` admits finite limits and `Y` is an ∞-topos. -/
theorem isAlgebraicMorphismMap_presheaves_iff {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) {Y : SSet.{max (u + 1) v}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, v} Y) (F : PresheafAmbient.presheaves.{u, v} D ⟶ Y) :
    IsAlgebraicMorphismMap F ↔
      PresheafAmbient.PreservesSmallColimits.{u} F ∧
        IsLeftExact (PresheafAmbient.yoneda.{u, v} D ≫ F) := by
  constructor
  · rintro ⟨⟨G, adj⟩, hlexF⟩
    exact ⟨fun {_} _ q hq ↦ adj.isColimitDiagram_comp q hq,
      (isLeftExact_yoneda hD).comp hlexF⟩
  · rintro ⟨hcolim, hlex⟩
    exact ⟨exists_rightAdjoint_of_preservesSmallColimits_isInfinityTopos hY hcolim,
      isLeftExact_of_yoneda_isInfinityTopos hD hY hcolim hlex⟩

/-- Restriction of algebraic morphisms out of `PresheafAmbient.presheaves.{u, v} D` along
`PresheafAmbient.yoneda.{u, v} D` into left exact functors. -/
def algebraicYonedaRestriction {D : SSet.{u}} [D.Quasicategory] (hD : AdmitsFiniteColimits D.op)
    (Y : SSet.{max (u + 1) v}) [Y.Quasicategory] :
    (algebraicMorphisms (PresheafAmbient.presheaves.{u, v} D) Y : SSet.{max (u + 1) v}) ⟶
      (leftExactFunctors
        (PresheafAmbient.ambientLift.{u, v}.obj ((SSet.uliftFunctor.{u + 1, u}).obj D)) Y :
        SSet.{max (u + 1) v}) := by
  let p := (algebraicMorphisms (PresheafAmbient.presheaves.{u, v} D) Y).ι ≫
    (pre (PresheafAmbient.yoneda.{u, v} D)).app Y
  refine Subcomplex.lift p (range_le_fullSubcategory_of_vertices _ p fun x ↦ ?_)
  have hx : IsAlgebraicMorphismMap (algebraicVertexFunctor x) :=
    (mem_fullSubcategory_obj_zero _ _).1 x.property
  have hval : p.app (op ⦋0⦌) x = SSet.functionSpaceVertexEquiv _ _
      (PresheafAmbient.yoneda.{u, v} D ≫ algebraicVertexFunctor x) := by
    change ((pre (PresheafAmbient.yoneda.{u, v} D)).app Y).app (op ⦋0⦌) x.val = _
    rw [← Equiv.apply_symm_apply (SSet.functionSpaceVertexEquiv _ _) x.val,
      ← functionSpaceVertexEquiv_pre]
    rfl
  change IsLeftExact ((SSet.functionSpaceVertexEquiv _ _).symm (p.app (op ⦋0⦌) x))
  rw [hval, Equiv.symm_apply_apply]
  exact (isLeftExact_yoneda hD).comp hx.2

@[reassoc (attr := simp)]
theorem algebraicYonedaRestriction_ι {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) (Y : SSet.{max (u + 1) v}) [Y.Quasicategory] :
    algebraicYonedaRestriction hD Y ≫ (leftExactFunctors _ Y).ι =
      (algebraicMorphisms (PresheafAmbient.presheaves.{u, v} D) Y).ι ≫
        (pre (PresheafAmbient.yoneda.{u, v} D)).app Y :=
  Subcomplex.lift_ι _ _

/-- **Algebraic universal property of `PresheafAmbient.presheaves.{u, v} D`.**
When `D` is a small quasicategory admitting finite limits (`AdmitsFiniteColimits D.op`) and `Y`
is an ∞-topos (`IsInfinityTopos.{u, v} Y`), precomposition with `PresheafAmbient.yoneda.{u, v} D`
is a categorical equivalence from `algebraicMorphisms (presheaves D) Y` to
`leftExactFunctors (U_v (U D)) Y`. -/
theorem categoricalEquivalences_algebraicYonedaRestriction {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) {Y : SSet.{max (u + 1) v}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, v} Y) :
    SSet.categoricalEquivalences (algebraicYonedaRestriction hD Y) := by
  let PD := PresheafAmbient.presheaves.{u, v} D
  let D' := PresheafAmbient.ambientLift.{u, v}.obj ((SSet.uliftFunctor.{u + 1, u}).obj D)
  let : PD.Quasicategory :=
    (quasicategory_ulift_iff (printedPresheaves D)).2 (functorSimplicialSet_quasicategory _ _)
  let : ((ihom PD).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet PD Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom D').obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let Alg := algebraicMorphisms PD Y
  let Col := PresheafAmbient.colimitPreservingFunctors.{u, v} D Y
  let Lex := leftExactFunctors D' Y
  let : (Alg : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  let : (Col : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  let : (Lex : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  have hYonEq : SimplicialMap.IsCategoricalEquivalence (PresheafAmbient.yonedaRestriction.{u, v} D Y) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (PresheafAmbient.categoricalEquivalences_yonedaRestriction D
        (hY.admitsSmallColimits))
  -- Factor `Alg.ι` through `Col.ι` via `inc : Alg ⟶ Col`.
  let inc : (Alg : SSet.{max (u + 1) v}) ⟶ (Col : SSet.{max (u + 1) v}) :=
    Subcomplex.lift Alg.ι (range_le_fullSubcategory_of_vertices _ Alg.ι fun x ↦ by
      have hx := (isAlgebraicMorphismMap_presheaves_iff hD hY (algebraicVertexFunctor x)).1
        ((mem_fullSubcategory_obj_zero _ _).1 x.property)
      exact (hx.1 : PresheafAmbient.PreservesSmallColimits.{u} _))
  have hinc_ι : inc ≫ Col.ι = Alg.ι := Subcomplex.lift_ι _ _
  have hinc_ff : SimplicialMap.IsFullyFaithful inc :=
    isFullyFaithful_of_comp_right inc Col.ι
      (hinc_ι.symm ▸ isFullyFaithful_fullSubcategory_ι _) (isFullyFaithful_fullSubcategory_ι _)
  have hFactor : algebraicYonedaRestriction hD Y ≫ Lex.ι =
      inc ≫ PresheafAmbient.yonedaRestriction.{u, v} D Y := by
    rw [algebraicYonedaRestriction_ι, PresheafAmbient.yonedaRestriction, ← Category.assoc, hinc_ι]
  have hYon_ff : SimplicialMap.IsFullyFaithful (PresheafAmbient.yonedaRestriction.{u, v} D Y) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1 hYonEq).1
  have hYon_es : (mapHomotopyCategory (PresheafAmbient.yonedaRestriction.{u, v} D Y)).EssSurj :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1 hYonEq).2
  have hFF : SimplicialMap.IsFullyFaithful (algebraicYonedaRestriction hD Y) := by
    apply isFullyFaithful_of_comp_right (algebraicYonedaRestriction hD Y) Lex.ι
    · rw [hFactor]
      exact isFullyFaithful_comp_of inc _ hinc_ff hYon_ff
    · exact isFullyFaithful_fullSubcategory_ι _
  have hES : (mapHomotopyCategory (algebraicYonedaRestriction hD Y)).EssSurj := ⟨fun z ↦ by
    induction z using HomotopyCategory.rec with
    | mk z =>
      have hz_lex : IsLeftExact ((SSet.functionSpaceVertexEquiv D' Y).symm z.val) :=
        (mem_fullSubcategory_obj_zero _ _).1 z.property
      obtain ⟨v0, ⟨e0⟩⟩ := hYon_es.mem_essImage (HomotopyCategory.mk z.val)
      induction v0 using HomotopyCategory.rec with
      | mk v0 =>
        let F : PD ⟶ Y := (SSet.functionSpaceVertexEquiv PD Y).symm v0.val
        have hF_colim : PresheafAmbient.PreservesSmallColimits.{u} F :=
          (mem_fullSubcategory_obj_zero _ _).1 v0.property
        have hRestrHom : AreHomotopic (PresheafAmbient.yoneda.{u, v} D ≫ F)
            ((SSet.functionSpaceVertexEquiv D' Y).symm z.val) := by
          have hv : (PresheafAmbient.yonedaRestriction.{u, v} D Y).app (op ⦋0⦌) v0 =
              SSet.functionSpaceVertexEquiv D' Y (PresheafAmbient.yoneda.{u, v} D ≫ F) := by
            change ((pre (PresheafAmbient.yoneda.{u, v} D)).app Y).app (op ⦋0⦌) v0.val = _
            rw [← Equiv.apply_symm_apply (SSet.functionSpaceVertexEquiv PD Y) v0.val,
              ← functionSpaceVertexEquiv_pre]
          rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
            functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
          exact ⟨eqToIso (congrArg HomotopyCategory.mk hv.symm) ≪≫ e0⟩
        have hF_lex_yon : IsLeftExact (PresheafAmbient.yoneda.{u, v} D ≫ F) :=
          IsLeftExact.of_homotopic hz_lex hRestrHom.symm
        have hF_alg : IsAlgebraicMorphismMap F :=
          (isAlgebraicMorphismMap_presheaves_iff hD hY F).2 ⟨hF_colim, hF_lex_yon⟩
        let vAlg : (Alg : SSet.{max (u + 1) v}) _⦋0⦌ :=
          ⟨v0.val, (mem_fullSubcategory_obj_zero _ _).2 hF_alg⟩
        have hImg : (Lex.ι).app (op ⦋0⦌) ((algebraicYonedaRestriction hD Y).app (op ⦋0⦌) vAlg) =
            (PresheafAmbient.yonedaRestriction.{u, v} D Y).app (op ⦋0⦌) v0 := by
          have h1 := congrArg (fun m ↦ m.app (op ⦋0⦌) vAlg) hFactor
          have hinc_v : inc.app (op ⦋0⦌) vAlg = v0 := Subtype.ext rfl
          rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
            ConcreteCategory.comp_apply, hinc_v] at h1
          exact h1
        obtain ⟨ffLex⟩ := (isFullyFaithful_fullSubcategory_ι (C := (ihom D').obj Y) _).ordinary
        exact ⟨HomotopyCategory.mk vAlg,
          ⟨ffLex.preimageIso (eqToIso (congrArg HomotopyCategory.mk hImg) ≪≫ e0)⟩⟩⟩
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hFF, hES⟩)

end

end HigherToposTheory
