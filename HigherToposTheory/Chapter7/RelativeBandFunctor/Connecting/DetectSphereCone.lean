module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.UnitSectionLift
import all HigherToposTheory.Chapter7.ClosedExhaustionSheafDescent.TowerCounit
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SphereTestCover
import HigherToposTheory.Chapter5.AdjunctionUnitInitial
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import all HigherToposTheory.Chapter7.ClosedExhaustionSheafDescent
import all HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
import all HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.RelativeActionComparison
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.EvaluatedSphereTarget
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import HigherToposTheory.Chapter7.InfinityToposPoints
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.RelativeSphereCoordinates
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.PullbackConeComparison
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SphereCoordinates
import all HigherToposTheory.Chapter6.SpacesRelativeHomotopyExactness
import HigherToposTheory.Chapter7.SphereComultiplication
import all HigherToposTheory.Chapter6.SpacesArrowShapeModel
import all HigherToposTheory.Chapter6.SpacesArrowExactnessModel
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.OriginalHemisphereKanExactness
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres
import all HigherToposTheory.Chapter6.RelativeHomotopyKanBoundary
import HigherToposTheory.Foundations.SimplicialHomotopyExactSequence
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import LeanFormalizations.Quasicategories.PrefixPointJoinHorn
import all HigherToposTheory.Chapter6.RelativeHomotopyTriangleMaps
import HigherToposTheory.Chapter6.ConnectivityBaseChange

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
open MonoidalCategory CartesianMonoidalCategory
abbrev testSlice {C : SSet.{u+1}} (x : C _⦋0⦌) :=
  simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u+1}) ⟶ C)
variable {C : SSet.{u+1}} [C.Quasicategory] {x : C _⦋0⦌} (F : C ⟶ spaces.{u})
    (s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections (F.app (op ⦋0⦌) x))
abbrev testVertex (A : (testSlice x) _⦋0⦌) :=
  (pointSliceFiber ((pointSliceMap F x).app (op ⦋0⦌) A) s) _⦋0⦌
def testFace {A B : (testSlice x) _⦋0⦌} (l : Edge A B)
    (a : testVertex F s A) (b : testVertex F s B) : Prop :=
  ∃ t : (Δ[2] : SSet.{u+1}) ⟶ spacesPointed.{u},
    t ≫ spacesProj = edgeSimplexInSpaces (l.map (pointSliceMap F x)) ∧
    stdSimplex.δ (1 : Fin 3) ≫ t = readFiber a ∧
    stdSimplex.δ (0 : Fin 3) ≫ t = readFiber b

set_option backward.isDefEq.respectTransparency false in
theorem vertexTest {A B : (testSlice x) _⦋0⦌}
    (z : testVertex F s A)
    (D : ∀ V : (testSlice x) _⦋0⦌, testVertex F s V → (HomotopyCategory.mk A ⟶ HomotopyCategory.mk V))
    (hD : D A z = 𝟙 _)
    (hn : ∀ {V W : (testSlice x) _⦋0⦌} (m : Edge V W) (a : testVertex F s V) (b : testVertex F s W),
      testFace F s m a b → D V a ≫ homMk m = D W b)
    (l r : HomotopyCategory.mk A ⟶ HomotopyCategory.mk B)
    (he : actFiber s ((mapHomotopyCategory (pointSliceMap F x)).map l) (π₀.mk z) =
      actFiber s ((mapHomotopyCategory (pointSliceMap F x)).map r) (π₀.mk z)) : l = r := by
  have same {V : (testSlice x) _⦋0⦌} (a b : testVertex F s V) (h : π₀.mk a = π₀.mk b) :
      D V a = D V b := by
    have hh : testFace F s (Edge.id V) a b := by
      unfold testFace
      rw [Edge.map_id]
      exact sameTriangle a b h
    simpa only [homMk_id,Category.comp_id] using hn _ a b hh
  have get (f : HomotopyCategory.mk A ⟶ HomotopyCategory.mk B) :
      ∃ b : testVertex F s B, π₀.mk b =
        actFiber s ((mapHomotopyCategory (pointSliceMap F x)).map f) (π₀.mk z) ∧ f = D B b := by
    obtain ⟨m,rfl⟩ := exists_edge_homMk_eq f
    rw [mapHomotopyCategory_map_homMk,actEdge s _ (m.map (pointSliceMap F x)) rfl]
    obtain ⟨a,b,t,ha,hb,ht⟩ := actTriangle (m.map (pointSliceMap F x)) (π₀.mk z)
    refine ⟨b,hb,?_⟩
    have H := hn m a b ⟨t,ht⟩
    rwa [same a z ha,hD,Category.id_comp] at H
  obtain ⟨b,hb,hl⟩ := get l
  obtain ⟨b',hb',hr⟩ := get r
  exact hl.trans ((same b b' (hb.trans (he.trans hb'.symm))).trans hr.symm)
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
open MonoidalCategory CartesianMonoidalCategory
variable {C : SSet.{u+1}} [C.Quasicategory] {x : C _⦋0⦌} (F : C ⟶ spaces.{u})
    (s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections (F.app (op ⦋0⦌) x))

set_option backward.isDefEq.respectTransparency false in
theorem initialTest {A B : (testSlice x) _⦋0⦌}
    (z : testVertex F s A) {Y : SSet.{u+1}} [Y.Quasicategory] (P : Y ⟶ testSlice x)
    (V : ∀ W : (testSlice x) _⦋0⦌, testVertex F s W → Y _⦋0⦌)
    (hv : ∀ W b, P.app (op ⦋0⦌) (V W b) = W)
    (hi : IsInitial Y (V A z))
    (lifted : ∀ {U W : (testSlice x) _⦋0⦌} (m : Edge U W) (a : testVertex F s U) (b : testVertex F s W),
      testFace F s m a b → ∃ n : Edge (V U a) (V W b), (n.map P).edge = m.edge)
    (l r : HomotopyCategory.mk A ⟶ HomotopyCategory.mk B)
    (he : actFiber s ((mapHomotopyCategory (pointSliceMap F x)).map l) (π₀.mk z) =
      actFiber s ((mapHomotopyCategory (pointSliceMap F x)).map r) (π₀.mk z)) : l = r := by
  obtain ⟨I⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hi).isInitial_homotopyCategory
  let M := mapHomotopyCategory P
  let D := fun W b => eqToHom (congrArg HomotopyCategory.mk (hv A z).symm) ≫
    M.map (I.to (HomotopyCategory.mk (V W b))) ≫ eqToHom (congrArg HomotopyCategory.mk (hv W b))
  refine vertexTest F s z D ?_ ?_ l r he
  · unfold D
    erw [I.hom_ext (I.to _) (𝟙 _),M.map_id,Category.id_comp,eqToHom_trans,eqToHom_refl]
  · intro U W m a b h
    obtain ⟨n,hn⟩ := lifted m a b h
    have hh := RelativeHomotopyTriangleSequence.homMk_eq_of_edge_eq (hv U a) (hv W b) (n.map P) m hn
    have H := I.hom_ext (I.to (HomotopyCategory.mk (V U a)) ≫ homMk n) (I.to _)
    unfold D
    erw [← hh,← H,M.map_comp,mapHomotopyCategory_map_homMk]
    simp only [Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Prod
variable {C D : SSet.{u+1}} {x : C _⦋0⦌} {y : D _⦋0⦌} {n : ℕ}
def testCone (a : (Δ[n] : SSet.{u+1}) ⟶ testSlice x) : (Δ[n+1] : SSet.{u+1}) ⟶ C :=
  (simplicialJoinStdIso n 0).inv ≫ (simplicialOvercategoryHomEquiv (SSet.const x) Δ[n] a).val
theorem testCone_mono : Function.Injective (testCone (x := x) (n := n)) := by
  intro a b he
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  exact (cancel_epi (simplicialJoinStdIso n 0).inv).mp he
theorem testCone_map (F : C ⟶ D) (a : (Δ[n] : SSet.{u+1}) ⟶ testSlice x) :
    testCone (a ≫ pointSliceMap F x) = testCone a ≫ F := by
  rw [testCone,pointSliceMap,simplicialOvercategoryHomEquiv_change,← prod_id,
    CategoryTheory.Functor.map_id,Category.id_comp,testCone,Category.assoc]
theorem testCone_zero (A : (testSlice x) _⦋0⦌) :
    testCone (SSet.yonedaEquiv.symm A) = SSet.yonedaEquiv.symm (overVertexEdgeStruct x A).edge := by
  rw [testCone,← simplicialOvercategoryVertexEquiv_apply_val]
  change overVertexEdge x A = SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge x A))
  exact (Equiv.symm_apply_apply _ _).symm
theorem testCone_face (a : (Δ[1] : SSet.{u+1}) ⟶ testSlice x) (i : Fin 2) :
    stdSimplex.δ i.castSucc ≫ testCone a = testCone (stdSimplex.δ i ≫ a) := by
  rw [testCone,← Category.assoc,joinStdIso_face_left i,Category.assoc,
    ← simplicialOvercategoryHomEquiv_naturality,testCone]
theorem testCone_last (a : (Δ[n] : SSet.{u+1}) ⟶ testSlice x) :
    simplicialJoinInr (Δ[n] : SSet.{u+1}) Δ[0] ≫ (simplicialJoinStdIso n 0).hom ≫ testCone a =
      SSet.const x := by
  rw [testCone,Iso.hom_inv_id_assoc]
  exact (simplicialOvercategoryHomEquiv _ _ a).property
theorem testCone_exists (f : (Δ[n+1] : SSet.{u+1}) ⟶ C)
    (h : simplicialJoinInr (Δ[n] : SSet.{u+1}) Δ[0] ≫ (simplicialJoinStdIso n 0).hom ≫ f =
      SSet.const x) : ∃ a : (Δ[n] : SSet.{u+1}) ⟶ testSlice x, testCone a = f := by
  refine ⟨(simplicialOvercategoryHomEquiv _ _).symm ⟨_,h⟩,?_⟩
  rw [testCone,Equiv.apply_symm_apply]
  exact Iso.inv_hom_id_assoc _ _
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Prod
variable {C : SSet.{u+1}} (F : C ⟶ spaces.{u})
abbrev totalP := fixedSourceCommaProjection pointSpace F
abbrev totalR := pullback.fst spacesProj.{u} F
variable (w : (fixedSourceComma pointSpace F) _⦋0⦌)
abbrev atBase := (totalP F).app (op ⦋0⦌) w
abbrev atPoint := (totalR F).app (op ⦋0⦌) w
abbrev project := pointSliceMap (totalP F) w
def atSection : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections (F.app (op ⦋0⦌) (atBase F w)) :=
  secPoint (SSet.const (atPoint F w)) (by
    rw [SSet.const_comp]
    exact congrArg SSet.const (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := spacesProj.{u}) (g := F)) (op ⦋0⦌)) w))

variable {n : ℕ}
theorem liftTestCone (a : (Δ[n] : SSet.{u+1}) ⟶ testSlice (atBase F w))
    (t : (Δ[n+1] : SSet.{u+1}) ⟶ spacesPointed.{u})
    (ht : t ≫ spacesProj = testCone (a ≫ pointSliceMap F (atBase F w)))
    (hw : simplicialJoinInr (Δ[n] : SSet.{u+1}) Δ[0] ≫ (simplicialJoinStdIso n 0).hom ≫ t =
      SSet.const (atPoint F w)) :
    ∃ b : (Δ[n] : SSet.{u+1}) ⟶ testSlice w, b ≫ project F w = a ∧ testCone b ≫ totalR F = t := by
  rw [testCone_map] at ht
  let k := pullback.lift t (testCone a) ht
  have hk : simplicialJoinInr (Δ[n] : SSet.{u+1}) Δ[0] ≫ (simplicialJoinStdIso n 0).hom ≫ k =
      SSet.const w := by
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,show k ≫ totalR F = t from pullback.lift_fst _ _ _,hw,SSet.const_comp]
    · rw [Category.assoc,Category.assoc,show k ≫ totalP F = testCone a from pullback.lift_snd _ _ _,
        testCone_last,SSet.const_comp]
  obtain ⟨b,hb⟩ := testCone_exists k hk
  refine ⟨b,testCone_mono ?_,?_⟩
  · rw [project,testCone_map,hb]; exact pullback.lift_snd _ _ _
  · rw [hb]; exact pullback.lift_fst _ _ _

theorem liftTestCone_ext (a b : (Δ[n] : SSet.{u+1}) ⟶ testSlice w)
    (hp : a ≫ project F w = b ≫ project F w) (hr : testCone a ≫ totalR F = testCone b ≫ totalR F) : a = b := by
  apply testCone_mono
  apply pullback.hom_ext
  · exact hr
  · have h := congrArg testCone hp
    rw [project,testCone_map,testCone_map] at h
    exact h
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Prod
variable {C : SSet.{u+1}} (F : C ⟶ spaces.{u})
variable (w : (fixedSourceComma pointSpace F) _⦋0⦌)
abbrev overV (A : (testSlice (atBase F w)) _⦋0⦌) := testVertex F (atSection F w) A
theorem liftV (A : (testSlice (atBase F w)) _⦋0⦌) (a : overV F w A) :
    ∃ V : (testSlice w) _⦋0⦌, (project F w).app (op ⦋0⦌) V = A ∧
      testCone (SSet.yonedaEquiv.symm V) ≫ totalR F = readFiber a := by
  have ht : readFiber a ≫ spacesProj =
      testCone (SSet.yonedaEquiv.symm A ≫ pointSliceMap F (atBase F w)) := by
    rw [SSet.yonedaEquiv_symm_comp,testCone_zero]
    exact readSec_over _
  have hw : simplicialJoinInr (Δ[0] : SSet.{u+1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom ≫
      readFiber a = SSet.const (atPoint F w) := by
    rw [← Category.assoc,simplicialJoinStdIso_inr,
      show _ = (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u+1}) ⟶ Δ[1]) from
        (by apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl :
          SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) = _),
      readFiber_end,atSection,readSec_point]
  obtain ⟨b,hb,hr⟩ := liftTestCone F w _ _ ht hw
  refine ⟨SSet.yonedaEquiv b,?_,?_⟩
  · rw [← SSet.yonedaEquiv_comp,hb,Equiv.apply_symm_apply]
  · rwa [Equiv.symm_apply_apply]
def vertexUp (A : (testSlice (atBase F w)) _⦋0⦌) (a : overV F w A) := (liftV F w A a).choose
theorem vertexUp_spec (A : (testSlice (atBase F w)) _⦋0⦌) (a : overV F w A) :
    (project F w).app (op ⦋0⦌) (vertexUp F w A a) = A ∧
      testCone (SSet.yonedaEquiv.symm (vertexUp F w A a)) ≫ totalR F = readFiber a :=
  (liftV F w A a).choose_spec
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Prod
variable {C : SSet.{u+1}} (F : C ⟶ spaces.{u})
variable (w : (fixedSourceComma pointSpace F) _⦋0⦌)
set_option backward.isDefEq.respectTransparency false in
theorem liftFace {A B : (testSlice (atBase F w)) _⦋0⦌} (m : Edge A B)
    (a : overV F w A) (b : overV F w B) (h : testFace F (atSection F w) m a b) :
    ∃ n : Edge (vertexUp F w A a) (vertexUp F w B b), (n.map (project F w)).edge = m.edge := by
  obtain ⟨t,ht,h₁,h₀⟩ := h
  have ht' : t ≫ spacesProj =
      testCone (SSet.yonedaEquiv.symm m.edge ≫ pointSliceMap F (atBase F w)) := by
    rw [SSet.yonedaEquiv_symm_comp]
    exact ht
  have hw : simplicialJoinInr (Δ[1] : SSet.{u+1}) Δ[0] ≫ (simplicialJoinStdIso 1 0).hom ≫ t =
      SSet.const (atPoint F w) := by
    rw [← Category.assoc,simplicialJoinStdIso_inr,
      show SSet.stdSimplex.{u+1}.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from by
          apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl,
      Category.assoc,h₁,readFiber_end,atSection,readSec_point]
  obtain ⟨k,hk,hr⟩ := liftTestCone F w _ _ ht' hw
  have face (i : Fin 2) {V : (testSlice (atBase F w)) _⦋0⦌} (v : overV F w V)
      (hm : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm m.edge = SSet.yonedaEquiv.symm V)
      (hv : stdSimplex.δ i.castSucc ≫ t = readFiber v) :
      (testSlice w).δ i (SSet.yonedaEquiv k) = vertexUp F w V v := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply liftTestCone_ext F w
    · rw [Category.assoc,hk,hm,SSet.yonedaEquiv_symm_comp,(vertexUp_spec F w V v).1]
    · rw [← testCone_face,Category.assoc,hr,hv,(vertexUp_spec F w V v).2]
  refine ⟨⟨SSet.yonedaEquiv k,face 1 a m.δ_one_yonedaEquiv_symm h₁,
    face 0 b m.δ_zero_yonedaEquiv_symm h₀⟩,?_⟩
  change (project F w).app (op ⦋1⦌) (SSet.yonedaEquiv k) = _
  rw [← SSet.yonedaEquiv_comp,hk,Equiv.apply_symm_apply]
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Prod
variable {C : SSet.{u+1}} (F : C ⟶ spaces.{u})
variable (w : (fixedSourceComma pointSpace F) _⦋0⦌)
set_option backward.isDefEq.respectTransparency false in
theorem universalPoint (A : (testSlice (atBase F w)) _⦋0⦌) (M : (testSlice w) _⦋0⦌)
    (hM : (project F w).app (op ⦋0⦌) M = A) : ∃ z : overV F w A, vertexUp F w A z = M := by
  let f := testCone (SSet.yonedaEquiv.symm M) ≫ totalR F
  have hf : f ≫ spacesProj =
      SSet.yonedaEquiv.symm (overVertexEdgeStruct (F.app (op ⦋0⦌) (atBase F w))
        ((pointSliceMap F (atBase F w)).app (op ⦋0⦌) A)).edge := by
    unfold f
    unfold project at hM
    rw [Category.assoc,show totalR F ≫ spacesProj = totalP F ≫ F from pullback.condition,
      ← Category.assoc,← testCone_map,← testCone_map,SSet.yonedaEquiv_symm_comp,
      hM,SSet.yonedaEquiv_symm_comp,testCone_zero]
  have he : stdSimplex.δ (0 : Fin 2) ≫ f = readSec (atSection F w) := by
    unfold f
    rw [testCone_zero,← Category.assoc,(overVertexEdgeStruct w M).δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero,SSet.const_comp,atSection,readSec_point]
  obtain ⟨z,hz⟩ := makeFiberPoint f hf he
  refine ⟨z,SSet.yonedaEquiv.symm.injective (liftTestCone_ext F w _ _ ?_ ?_)⟩
  · rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,(vertexUp_spec F w A z).1,hM]
  · rw [(vertexUp_spec F w A z).2,hz]
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
open ToposSpaceTensoring
open LeanFormalizations.Quasicategories (IsInitial)
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false in
theorem detection : AdjointDetection.{u} := by
  intro C _ x A B L F h ⟨i⟩ l r M he
  obtain ⟨v,w,m,hm,-,hi⟩ := unitEdgeLift L F h i (overVertexEdgeStruct x A)
  have hx : atBase F w = x := (m.map (totalP F)).tgt_eq.symm.trans
    ((congrArg _ hm).trans (overVertexEdgeStruct x A).tgt_eq)
  subst x
  have hp : IsLeftFibration (totalP F) := (isLeftFibration_iff_leftFibrations _).2
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (leftFibrations_fixedSourceArrowsTarget _))
  let : InnerFibration (totalP F) := ⟨fun _ _ _ ⟨j, _, hj⟩ ↦ hp _ j hj⟩
  let : (fixedSourceComma pointSpace F).Quasicategory := quasicategory_of_innerFibration (totalP F)
  have hM : (project F w).app (op ⦋0⦌) (overcategoryVertex m) = A := by
    rw [project,pointSliceMap_overcategoryVertex]
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,hm]
    have ha := simplicialOvercategoryVertexEquiv_overcategoryVertex (overVertexEdgeStruct (atBase F w) A)
    rwa [overcategoryVertex_overVertexEdgeStruct,eq_comm] at ha
  obtain ⟨z,hz⟩ := universalPoint F w A (overcategoryVertex m) hM
  have hinit : IsInitial (testSlice w) (vertexUp F w A z) := hz.symm ▸ hi
  exact initialTest F (atSection F w) z (project F w) (vertexUp F w)
    (fun U b => (vertexUp_spec F w U b).1) hinit (liftFace F w) l r (he _ (π₀.mk z))

theorem rawThirdLaw_of_topos {C : SSet.{u+1}} [C.Quasicategory] (hC : IsInfinityTopos.{u,u+1} C)
    {x y : C _⦋0⦌} (e : Edge x y) : RawThirdLaw e :=
  detectThird detection hC e
end
end HigherToposTheory.RelativeHomotopySequence
end
