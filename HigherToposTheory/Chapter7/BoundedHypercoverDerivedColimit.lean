module

public import HigherToposTheory.Chapter7.BoundedHypercoverColimitPrism
public import HigherToposTheory.Chapter5.AdjunctionUnitComparison
public import HigherToposTheory.Chapter5.PointwiseUnitCriterion
import all HigherToposTheory.Chapter7.BoundedHypercoverColimitPrism
import all HigherToposTheory.Chapter7.BoundedHypercoverStrictCocone
import all HigherToposTheory.Chapter7.CompletedHypercoverColimit
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import all HigherToposTheory.Chapter7.ParacompactBasisUniversalArrow
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.PresheafToposProducts

/-!
# Derived colimits of the original bounded split hypercovers

The native presheaf colimit is left adjoint to the coherent constant
presheaf. The cocone of completed strict colimits supplies a unit on
the entire bounded diagram. Its mate is an equivalence of diagrams
since each original strict cocone is universal.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverIndex HypercoverInitiality SliceClassification FilteredDiagonalBaseChange PresheafToposProducts

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

local notation "splitHypercoverClass" => ObjectClass.split J X

private instance (C : Type u) [SmallCategory C] :
    FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op) :=
  fun _ ↦ small_of_injective ULift.down_injective

/-- The derived colimit is the original site's coherent left adjoint to the constant presheaf. -/
public def presheafColimit (C : Type u) [SmallCategory C] : presheaves (nerve C) ⟶ spaces.{u} :=
  (exists_leftAdjoint_diagonalFunctor
    ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op)
    isInfinityTopos_spaces.{u}.admitsSmallColimits).choose

public theorem presheafColimit_adjunction (C : Type u) [SmallCategory C] :
    IsQuasicategoryLeftAdjoint (presheafColimit C) (testPresheaf C) :=
  (exists_leftAdjoint_diagonalFunctor
    ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op)
    isInfinityTopos_spaces.{u}.admitsSmallColimits).choose_spec

/-- The original bounded stages must agree coherently with the derived colimits of the same
projected presheaves. This statement includes all completed refinement families. -/
public abbrev BoundedColimitIdentification :=
  AreHomotopic (smallInclusion splitHypercoverClass ≫ completedPresheafProjection ≫ presheafColimit C)
    (boundedToSpaces J X)

private abbrev projection := smallInclusion splitHypercoverClass ≫ completedPresheafProjection
private abbrev intrinsicColimit := projection J X ≫ presheafColimit C

/-- A candidate colimit unit on the entire bounded diagram. Its components are
universal for the coherent constant presheaf functor. -/
private structure BoundedColimitUnit where
  homotopy : SSet.Homotopy (projection J X) (boundedToSpaces J X ≫ testPresheaf C)
  universal (x : ((SSet.uliftFunctor.{u + 1, u}).obj
      (SmallBoundedIndex splitHypercoverClass)) _⦋0⦌) (K : spaces.{u} _⦋0⦌) :
    Function.Bijective fun f : HomotopyCategory.mk ((boundedToSpaces J X).app (op ⦋0⦌) x) ⟶
        HomotopyCategory.mk K ↦
      HomotopyCategory.homMk (homEdge homotopy x) ≫ (mapHomotopyCategory (testPresheaf C)).map f

private theorem isIso_of_comparison_triangle {P Q : SSet.{u + 1}}
    [P.Quasicategory] [Q.Quasicategory] {f : P ⟶ Q} {g : Q ⟶ P}
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    (x : P _⦋0⦌) (b : Q _⦋0⦌) (t : Edge x (g.app (op ⦋0⦌) b))
    (ht : ∀ y : Q _⦋0⦌, Function.Bijective fun ψ : HomotopyCategory.mk b ⟶
        HomotopyCategory.mk y ↦ HomotopyCategory.homMk t ≫ (mapHomotopyCategory g).map ψ)
    (φ : Edge (f.app (op ⦋0⦌) x) b)
    (hφ : HomotopyCategory.homMk (η.component x) ≫ (mapHomotopyCategory g).map
        (HomotopyCategory.homMk φ) = HomotopyCategory.homMk t) :
    IsIso (HomotopyCategory.homMk φ) := by
  let a := f.app (op ⦋0⦌) x
  obtain ⟨ψ, hψ⟩ := (ht a).2 (HomotopyCategory.homMk (η.component x))
  beta_reduce at hψ
  refine ⟨ψ, ?_, ?_⟩
  · apply (η.bijective_component_comp hη x a).1
    beta_reduce
    rw [Functor.map_comp, ← Category.assoc, hφ, hψ]
    exact ((congrArg (HomotopyCategory.homMk (η.component x) ≫ ·)
      ((mapHomotopyCategory g).map_id (HomotopyCategory.mk a))).trans (Category.comp_id _)).symm
  · apply (ht b).1
    beta_reduce
    rw [Functor.map_comp, ← Category.assoc, hψ, hφ]
    exact ((congrArg (HomotopyCategory.homMk t ≫ ·)
      ((mapHomotopyCategory g).map_id (HomotopyCategory.mk b))).trans (Category.comp_id _)).symm

set_option backward.isDefEq.respectTransparency false in
/-- A universal completed cocone family supplies a coherent mate on the entire
original bounded index, with invertible components. -/
private theorem exists_boundedColimitMate_of_unit (U : BoundedColimitUnit J X) :
    ∃ H : SSet.Homotopy (intrinsicColimit J X) (boundedToSpaces J X),
      ∀ x, IsIso (HomotopyCategory.homMk (homEdge H x)) := by
  let P := projection J X
  let F := intrinsicColimit J X
  let B := boundedToSpaces J X
  let G := testPresheaf C
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    (presheafColimit C) G).1 (presheafColimit_adjunction C)
  let ηP : SSet.Homotopy P (F ≫ G) := homotopyPrecomp P η
  have hηP : ηP.h = P ▷ (Δ[1] : SSet.{u + 1}) ≫ η.h := rfl
  obtain ⟨φ, hφ⟩ := (hη.bijective_natTransWhiskerRight P rfl B ηP hηP).2
    (natTransHom U.homotopy)
  obtain ⟨α, rfl⟩ := exists_natTransHom_eq φ
  beta_reduce at hφ
  rw [natTransWhiskerRight_natTransHom G rfl rfl α (homotopyPostcomp G α) rfl] at hφ
  refine ⟨α, fun x ↦ ?_⟩
  have hx := homMk_homEdge_comp_of_natTransHom_comp hφ x
  rw [homEdge_homotopyPostcomp] at hx
  have hcomp : (homEdge ηP x).edge = (η.component (P.app (op ⦋0⦌) x)).edge := by
    exact congrArg Edge.edge (homEdge_homotopyPrecomp P η x)
  exact isIso_of_comparison_triangle η hη _ _ (homEdge U.homotopy x) (U.universal x)
    (homEdge α x) (by rw [← Edge.ext hcomp]; exact hx)

private theorem universal_of_strictCone_edge (V : C)
    (q : simplicialJoin (siteOp (C := C)) (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
    (hq : IsColimitDiagram q) {F : presheaves (nerve C) _⦋0⦌} {A : spaces.{u} _⦋0⦌}
    (e : Edge F ((testPresheaf C).app (op ⦋0⦌) A))
    (he : e.edge = (colimitConeNatTransEdge q).edge) (K : spaces.{u} _⦋0⦌) :
    Function.Bijective fun f : HomotopyCategory.mk A ⟶ HomotopyCategory.mk K ↦
      HomotopyCategory.homMk e ≫ (mapHomotopyCategory (testPresheaf C)).map f := by
  have hF := e.src_eq.symm.trans
    ((congrArg ((presheaves (nerve C)).δ 1) he).trans (colimitConeNatTransEdge q).src_eq)
  have hA := e.tgt_eq.symm.trans
    ((congrArg ((presheaves (nerve C)).δ 0) he).trans (colimitConeNatTransEdge q).tgt_eq)
  let t := evalAtFinal (nerve C) (nerveEquiv.symm V) spaces.{u}
  have ht : testPresheaf C ≫ t = 𝟙 spaces.{u} := diagonalFunctor_comp_evalAtVertex _ _ _
  have hv (x : spaces.{u} _⦋0⦌) :
      t.app (op ⦋0⦌) ((testPresheaf C).app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋0⦌)) x
  have hw : A = colimitConeApex q :=
    (hv A).symm.trans ((congrArg (t.app (op ⦋0⦌)) hA).trans (hv _))
  subst F
  subst A
  have hE : e = colimitConeNatTransEdge q := Edge.ext he
  subst e
  have h := bijective_colimitConeNatTransEdge_comp q hq K
  dsimp only at h
  simpa only [eqToHom_refl, Category.id_comp, testPresheaf] using h

/-- The actual bounded completed cocone gives a universal unit at every original stage. -/
private def boundedColimitUnit : BoundedColimitUnit J X where
  homotopy := boundedCompletedColimitHomotopy J X
  universal x K :=
    universal_of_strictCone_edge X (strictConeAt J X x) (isColimitDiagram_strictConeAt J X x)
      (homEdge (boundedCompletedColimitHomotopy J X) x) (boundedStrictCoconeReadback J X x) K

/-- The original completed colimit leg induces the mapping-space comparison
of a unit for the coherent constant presheaf functor. -/
public theorem boundedCompletedLeg_isPointwiseUnit
    (x : ((SSet.uliftFunctor.{u + 1, u}).obj (SmallBoundedIndex splitHypercoverClass)) _⦋0⦌) :
    IsPointwiseUnit (testPresheaf C) (homEdge (boundedCompletedColimitHomotopy J X) x) := by
  let P := presheaves (nerve C)
  let F := presheafColimit C
  let G := testPresheaf C
  let A := (smallInclusion splitHypercoverClass ≫ completedPresheafProjection).app (op ⦋0⦌) x
  let B := (boundedToSpaces J X).app (op ⦋0⦌) x
  let leg : Edge A (G.app (op ⦋0⦌) B) := homEdge (boundedCompletedColimitHomotopy J X) x
  let : P.op.Quasicategory := quasicategory_op
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).1
    (presheafColimit_adjunction C)
  obtain ⟨m, hm⟩ := (η.bijective_component_comp hη A B).2 (HomotopyCategory.homMk leg)
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom m
  have hfac : HomotopyCategory.homMk (η.component A) ≫
      (mapHomotopyCategory G).map (HomotopyCategory.homMk e) = HomotopyCategory.homMk leg := by
    rw [he]
    exact hm
  have hi := isIso_of_comparison_triangle η hη A B leg ((boundedColimitUnit J X).universal x) e hfac
  let g := e.map G
  have hg : IsIso (HomotopyCategory.homMk g) := by
    let := hi
    exact (mapHomotopyCategory G).map_isIso (HomotopyCategory.homMk e)
  obtain ⟨τ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hfac
  intro K
  let z := opObjEquiv.symm (G.app (op ⦋0⦌) K)
  let r := LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map G)
    (opObjEquiv.symm K) (opObjEquiv.symm B)
  let Q := toKanHomotopyCategory.{u + 1}
  have hp : IsIso (Q.map (rightMappingSpacePostcompose z (opEdge g))) :=
    isIso_rightMappingSpacePostcompose_opEdge_of_isIso g hg z
  have htri : Edge.CompStruct (η.component A) g leg := τ
  have ht := rightMappingSpacePostcompose_comp_in_homotopyCategory z (opCompStruct htri)
  change IsIso (Q.map (r ≫ rightMappingSpacePostcompose z (opEdge leg)))
  rw [Functor.map_comp, ← ht, ← Category.assoc]
  have hn := rightMappingSpacePostcompose_naturality_in_homotopyCategory
    (opFunctor.map G) (opObjEquiv.symm K) (opEdge e)
  have hmap : (opEdge e).map (opFunctor.map G) = opEdge g := Edge.ext rfl
  rw [hmap] at hn
  change Q.map r ≫ Q.map (rightMappingSpacePostcompose z (opEdge g)) = _ at hn
  rw [hn, Category.assoc, ← Functor.map_comp]
  exact IsIso.comp_isIso' (isIso_rightMappingSpacePostcompose_opEdge_of_isIso e hi
    (opObjEquiv.symm K)) (hη A K)


/-- The mate of the actual bounded completed colimit cocone under the
native adjunction is invertible at every vertex of the bounded diagram. -/
public theorem exists_boundedColimitMate :
    ∃ h : SSet.Homotopy
        ((smallInclusion splitHypercoverClass ≫ completedPresheafProjection) ≫ presheafColimit C)
        (boundedToSpaces J X),
      ∀ x, IsIso (HomotopyCategory.homMk (homEdge h x)) :=
  exists_boundedColimitMate_of_unit J X (boundedColimitUnit J X)

/-- The native colimit of the completed original split hypercovers is
coherently equivalent to the bounded diagram of their completed strict colimits. -/
public theorem boundedColimitIdentification : BoundedColimitIdentification J X := by
  obtain ⟨h, hh⟩ := exists_boundedColimitMate J X
  exact areHomotopic_of_homotopy h hh

end

end HigherToposTheory.HoyoisTestSpaceNaturality
