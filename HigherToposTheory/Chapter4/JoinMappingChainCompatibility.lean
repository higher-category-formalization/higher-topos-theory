module

public import HigherToposTheory.Chapter4.JoinMappingBridgeCylinder
public import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter2.SimplicialWalkingArrow
public import HigherToposTheory.Chapter2.CoherentNerveRightMapping
public import HigherToposTheory.Chapter2.TopologicalNerveCounit
import HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import all HigherToposTheory.Chapter1.CoherentRealizationOpposite
import all HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import HigherToposTheory.Chapter1.KanComplexes
import all HigherToposTheory.Chapter4.JoinMappingBridgeStructure
import all HigherToposTheory.Chapter4.JoinMappingFourArrowChain
import all HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import all HigherToposTheory.Chapter2.SimplicialWalkingArrow
import all LeanFormalizations.Quasicategories.MappingSpaceTransport

/-!
# Agreement of the HTT 4.1.1.6 four-arrow chain with `joinMappingHomotopyIso`

This module proves that for any quasicategory `C` and any diagrams `p : K ⟶ C`, `q : L ⟶ C`,
the canonical isomorphism `joinMappingFourArrowIso p q : kanJoinLeftMapping p q ≅ kanJoinRightMapping p q`
produced by the four-arrow weak-equivalence chain of
[HTT Remark 4.1.1.6, April 9, 2017, printed p. 225](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=243)
agrees strictly in `KanHomotopyCategory` with the cylinder-comparison isomorphism
`joinMappingHomotopyIso p q` of `NaturalJoinMappingComparison`:

```lean
theorem joinMappingFourArrowIso_eq_joinMappingHomotopyIso [C.Quasicategory] :
    joinMappingFourArrowIso p q = joinMappingHomotopyIso p q
```

## Proof architecture

1. By `joinMappingFourArrowIso_eq_joinMappingHomotopyIso_of_rightToLeft` (via the strict
   cylinder comparison `bridgeCylinderToTarget` of `JoinMappingBridgeCylinder`), the problem
   reduces to showing `rightToLeftFourArrowIso x y = rightLeftMappingIsoBook x y` for any
   quasicategory `D` and vertices `x y : D _⦋0⦌`.
2. Both sides are natural in maps of quasicategories. Applying this to the categorical
   equivalence `η : D ⟶ topologicalNerve (topologicalCoherentRealization.obj D)`
   (`topologicalCoherentRealizationUnit_quasicategory_isCategoricalEquivalence`), which induces
   isomorphisms on right mapping spaces in `KanHomotopyCategory`, reduces `D` to a locally Kan
   simplicial nerve `N(E)`.
3. For any locally Kan `E` and objects `X, Y : E`, pushing forward along the evaluation functor
   `[1]_{Hom_E(X, Y)} ⟶ E` (`SimplicialWalkingArrow`) reduces to `E = [1]_S` for a Kan complex
   `S`, where both sides are encoded by natural transformations
   `M₁, M₂ : SSet.sd.{u} ⟶ freeArrowCylinderFunctor.{u}` evaluated at `S`.
4. Any two natural transformations `α, β : SSet.sd.{u} ⟶ freeArrowCylinderFunctor.{u}` become
   equal in `KanHomotopyCategory` on every Kan complex `S`: on representables `Δ[n]`, pointwise
   `max` gives a natural path homotopy in `freeArrowCylinderFunctor.obj ((ihom Δ[1]).obj Δ[n])`
   between `α`, `max(α, β)`, and `β`, which extends to all `S` by left Kan extension of `SSet.sd`
   and contracts via `pathConst : S ⟶ (ihom Δ[1]).obj S`.
-/

public section

open CategoryTheory CategoryTheory.Limits EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.KanHomotopyCategory
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap homMap vertex)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "N" => simplicialNerveFunctor
local notation "R" => coherentRealization
local notation "vv" => coherentRealizationObjectsIso
local notation "opCR" => NativeCoherentOpposite.coherentRealizationOpIso
local notation "opSCat" => NativeCoherentOpposite.enrichedOp
local notation "Q" => rightMappingSingular coherentRealizationObjectsIso
local notation "qMate" => projectionMate coherentRightMappingAdjunction coherentRightMappingProjection

/-! ### 1. Opposite duality of the simplicial nerve -/

section SimplicialNerveOp

/-- Canonical comparison `(N E).op ⟶ N (E^op)` adjoint to
`coherentRealizationOpIso.hom.app (N E) ≫ enrichedOp.map ε_E`. -/
def simplicialNerveOpHom (E : SmallSimplicialCategory.{u}) :
    ((N).obj E).op ⟶ (N).obj ((opSCat).obj E) :=
  coherentRealizationAdjunction.homEquiv ((N).obj E).op ((opSCat).obj E)
    ((opCR).hom.app ((N).obj E) ≫ (opSCat).map (coherentRealizationAdjunction.counit.app E))

/-- The adjoint of `simplicialNerveOpHom E` recovers `coherentRealizationOpIso` followed by the
opposite counit. -/
theorem coherentRealization_map_simplicialNerveOpHom_counit (E : SmallSimplicialCategory.{u}) :
    (R).map (simplicialNerveOpHom E) ≫ coherentRealizationAdjunction.counit.app ((opSCat).obj E) =
      (opCR).hom.app ((N).obj E) ≫ (opSCat).map (coherentRealizationAdjunction.counit.app E) := by
  have h := (coherentRealizationAdjunction.homEquiv ((N).obj E).op ((opSCat).obj E)).symm_apply_apply
    ((opCR).hom.app ((N).obj E) ≫ (opSCat).map (coherentRealizationAdjunction.counit.app E))
  exact h

/-- `simplicialNerveOpHom` is natural in `E : SmallSimplicialCategory.{u}`. -/
theorem simplicialNerveOpHom_naturality {E E' : SmallSimplicialCategory.{u}} (F : E ⟶ E') :
    SSet.opFunctor.map ((N).map F) ≫ simplicialNerveOpHom E' =
      simplicialNerveOpHom E ≫ (N).map ((opSCat).map F) := by
  apply (coherentRealizationAdjunction.homEquiv ((N).obj E).op ((opSCat).obj E')).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm]
  simp only [simplicialNerveOpHom, Equiv.symm_apply_apply]
  have hnat := (opCR).hom.naturality ((N).map F)
  change (R).map (SSet.opFunctor.map ((N).map F)) ≫ (opCR).hom.app ((N).obj E') =
    (opCR).hom.app ((N).obj E) ≫ (opSCat).map ((R).map ((N).map F)) at hnat
  have hc := coherentRealizationAdjunction.counit.naturality F
  dsimp only [Functor.comp_map, Functor.id_map] at hc
  rw [← Category.assoc, hnat, Category.assoc, ← (opSCat).map_comp, Category.assoc,
    ← (opSCat).map_comp, hc]

/-- `simplicialNerveOpHom E` is an isomorphism for every small simplicial category `E`. -/
theorem isIso_simplicialNerveOpHom (E : SmallSimplicialCategory.{u}) :
    IsIso (simplicialNerveOpHom E) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  rintro ⟨d⟩
  apply (CategoryTheory.isIso_iff_bijective _).2
  -- Identify `(simplicialNerveOpHom E).app (op d)` with a composite of explicit equivalences!
  let e1 : (((N).obj E).op).obj (op d) ≃ (SSet.stdSimplex.{u}.obj d ⟶ ((N).obj E).op) :=
    SSet.yonedaEquiv.symm
  let e2 : (SSet.stdSimplex.{u}.obj d ⟶ ((N).obj E).op) ≃
      ((SSet.stdSimplex.{u}.obj d).op ⟶ ((N).obj E).op) :=
    ((SSet.stdSimplex.opIso d).homCongr (Iso.refl _)).symm
  let e3 : ((SSet.stdSimplex.{u}.obj d).op ⟶ ((N).obj E).op) ≃
      (SSet.stdSimplex.{u}.obj d ⟶ (N).obj E) :=
    SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.symm
  let e4 : (SSet.stdSimplex.{u}.obj d ⟶ (N).obj E) ≃
      ((R).obj (SSet.stdSimplex.{u}.obj d) ⟶ E) :=
    (coherentRealizationAdjunction.homEquiv _ _).symm
  let e5 : ((R).obj (SSet.stdSimplex.{u}.obj d) ⟶ E) ≃
      ((opSCat).obj ((R).obj (SSet.stdSimplex.{u}.obj d)) ⟶ (opSCat).obj E) :=
    NativeCoherentOpposite.opEquiv.fullyFaithfulFunctor.homEquiv
  let eIso : (R).obj (SSet.stdSimplex.{u}.obj d) ≅
      (opSCat).obj ((R).obj (SSet.stdSimplex.{u}.obj d)) :=
    (R).mapIso (SSet.stdSimplex.opIso d).symm ≪≫ (opCR).app (SSet.stdSimplex.{u}.obj d)
  let e6 : ((opSCat).obj ((R).obj (SSet.stdSimplex.{u}.obj d)) ⟶ (opSCat).obj E) ≃
      ((R).obj (SSet.stdSimplex.{u}.obj d) ⟶ (opSCat).obj E) :=
    eIso.symm.homCongr (Iso.refl _)
  let e7 : ((R).obj (SSet.stdSimplex.{u}.obj d) ⟶ (opSCat).obj E) ≃
      (SSet.stdSimplex.{u}.obj d ⟶ (N).obj ((opSCat).obj E)) :=
    coherentRealizationAdjunction.homEquiv _ _
  let e8 : (SSet.stdSimplex.{u}.obj d ⟶ (N).obj ((opSCat).obj E)) ≃
      ((N).obj ((opSCat).obj E)).obj (op d) :=
    SSet.yonedaEquiv
  let E_all := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans e8))))))
  refine Eq.mp (congrArg Function.Bijective (funext fun x ↦ ?_)) E_all.bijective
  dsimp only [E_all, Equiv.trans_apply, e8, e7, e6, e5, e4, e3, e2, e1]
  have hf : SSet.yonedaEquiv.symm x ≫ simplicialNerveOpHom E =
      coherentRealizationAdjunction.homEquiv _ _
        ((eIso.hom ≫ (opSCat).map ((coherentRealizationAdjunction.homEquiv _ _).symm
          (SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.symm
            ((SSet.stdSimplex.opIso d).hom ≫ SSet.yonedaEquiv.symm x ≫ 𝟙 _)))) ≫ 𝟙 _) := by
    apply (coherentRealizationAdjunction.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_naturality_left_symm,
      Category.comp_id, Category.comp_id]
    simp only [simplicialNerveOpHom, Equiv.symm_apply_apply]
    let g : SSet.stdSimplex.{u}.obj d ⟶ (N).obj E :=
      SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.symm
        ((SSet.stdSimplex.opIso d).hom ≫ SSet.yonedaEquiv.symm x)
    have hg : (SSet.stdSimplex.opIso d).inv ≫ SSet.opFunctor.map g = SSet.yonedaEquiv.symm x := by
      change (SSet.stdSimplex.opIso d).inv ≫
        SSet.opEquivalence.fullyFaithfulFunctor.homEquiv g = _
      rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
      rfl
    have hnat := (opCR).hom.naturality g
    change (R).map (SSet.opFunctor.map g) ≫ (opCR).hom.app ((N).obj E) =
      (opCR).hom.app (SSet.stdSimplex.{u}.obj d) ≫ (opSCat).map ((R).map g) at hnat
    conv_lhs => rw [← hg, Functor.map_comp, Category.assoc, ← Category.assoc ((R).map (SSet.opFunctor.map g)),
      hnat, Category.assoc, ← (opSCat).map_comp]
    rfl
  change SSet.yonedaEquiv
      (coherentRealizationAdjunction.homEquiv _ _
        ((eIso.hom ≫ (opSCat).map ((coherentRealizationAdjunction.homEquiv _ _).symm
          (SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.symm
            ((SSet.stdSimplex.opIso d).hom ≫ SSet.yonedaEquiv.symm x ≫ 𝟙 _)))) ≫ 𝟙 _)) = _
  rw [← hf, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Natural opposite isomorphism `simplicialNerveFunctor ⋙ SSet.opFunctor ≅ enrichedOp ⋙ simplicialNerveFunctor`. -/
def simplicialNerveOpIso :
    N ⋙ SSet.opFunctor.{u} ≅ opSCat ⋙ N :=
  NatIso.ofComponents
    (fun E ↦
      have : IsIso (simplicialNerveOpHom E) := isIso_simplicialNerveOpHom E
      asIso (simplicialNerveOpHom E))
    (fun F ↦ simplicialNerveOpHom_naturality F)

/-- On vertices, `simplicialNerveOpHom E` sends `op x` to the opposite of the object `x`. -/
theorem simplicialNerveOpHom_vertex (E : SmallSimplicialCategory.{u})
    (x : ((N).obj E) _⦋0⦌) :
    coherentNerveVertexEquiv ((opSCat).obj E)
        ((simplicialNerveOpHom E).app (op ⦋0⦌) (SSet.opObjEquiv.symm x)) =
      Opposite.op (coherentNerveVertexEquiv E x) := by
  rw [coherentNerveVertexEquiv_apply, coherentNerveVertexEquiv_apply]
  have hv := RightMappingComparison.vertex_map R vv (simplicialNerveOpHom E) (SSet.opObjEquiv.symm x)
  rw [← hv]
  change ((R).map (simplicialNerveOpHom E) ≫
    coherentRealizationAdjunction.counit.app ((opSCat).obj E)).obj
      (vertex R vv (SSet.opObjEquiv.symm x)) = _
  rw [coherentRealization_map_simplicialNerveOpHom_counit E]
  change ((opSCat).map (coherentRealizationAdjunction.counit.app E)).obj
      (((opCR).hom.app ((N).obj E)).obj (vertex R vv (SSet.opObjEquiv.symm x))) = _
  rw [coherentRealizationOpIso_hom_vertex x]
  rfl

/-- Compatibility of `simplicialNerveOpHom E` with `coherentRealizationOpHomIso` and the counit
on Homs. -/
theorem simplicialNerveOpHom_counit_homMap (E : SmallSimplicialCategory.{u})
    (x y : ((N).obj E) _⦋0⦌) :
    realizedHomMap R vv (simplicialNerveOpHom E)
        (x := SSet.opObjEquiv.symm y) (y := SSet.opObjEquiv.symm x) rfl rfl ≫
      homMap (coherentRealizationAdjunction.counit.app ((opSCat).obj E))
        (by
          rw [← coherentNerveVertexEquiv_apply, simplicialNerveOpHom_vertex E y])
        (by
          rw [← coherentNerveVertexEquiv_apply, simplicialNerveOpHom_vertex E x]) =
      (coherentRealizationOpHomIso x y).hom ≫
        homMap (coherentRealizationAdjunction.counit.app E)
          (coherentNerveVertexEquiv_apply x).symm (coherentNerveVertexEquiv_apply y).symm := by
  let a := vertex R vv (SSet.opObjEquiv.symm y)
  let b := vertex R vv (SSet.opObjEquiv.symm x)
  have w := coherentRealization_map_simplicialNerveOpHom_counit E
  have h1 := RightMappingComparison.homMap_comp (F := (R).map (simplicialNerveOpHom E))
    (G := coherentRealizationAdjunction.counit.app ((opSCat).obj E))
    (H := (R).map (simplicialNerveOpHom E) ≫ coherentRealizationAdjunction.counit.app ((opSCat).obj E))
    rfl
    (RightMappingComparison.vertex_map R vv (simplicialNerveOpHom E) (SSet.opObjEquiv.symm y))
    (RightMappingComparison.vertex_map R vv (simplicialNerveOpHom E) (SSet.opObjEquiv.symm x))
    (by rw [← coherentNerveVertexEquiv_apply, simplicialNerveOpHom_vertex E y])
    (by rw [← coherentNerveVertexEquiv_apply, simplicialNerveOpHom_vertex E x])
    (by
      change (coherentRealizationAdjunction.counit.app ((opSCat).obj E)).obj
        (((R).map (simplicialNerveOpHom E)).obj a) = _
      rw [RightMappingComparison.vertex_map, ← coherentNerveVertexEquiv_apply,
        simplicialNerveOpHom_vertex E y])
    (by
      change (coherentRealizationAdjunction.counit.app ((opSCat).obj E)).obj
        (((R).map (simplicialNerveOpHom E)).obj b) = _
      rw [RightMappingComparison.vertex_map, ← coherentNerveVertexEquiv_apply,
        simplicialNerveOpHom_vertex E x])
  have h2 := RightMappingComparison.homMap_comp (F := (opCR).hom.app ((N).obj E))
    (G := (opSCat).map (coherentRealizationAdjunction.counit.app E))
    (H := (R).map (simplicialNerveOpHom E) ≫ coherentRealizationAdjunction.counit.app ((opSCat).obj E))
    w.symm
    (coherentRealizationOpIso_hom_vertex y)
    (coherentRealizationOpIso_hom_vertex x)
    (congrArg Opposite.op (coherentNerveVertexEquiv_apply y).symm)
    (congrArg Opposite.op (coherentNerveVertexEquiv_apply x).symm)
    (by
      change (coherentRealizationAdjunction.counit.app ((opSCat).obj E)).obj
        (((R).map (simplicialNerveOpHom E)).obj a) = _
      rw [RightMappingComparison.vertex_map, ← coherentNerveVertexEquiv_apply,
        simplicialNerveOpHom_vertex E y])
    (by
      change (coherentRealizationAdjunction.counit.app ((opSCat).obj E)).obj
        (((R).map (simplicialNerveOpHom E)).obj b) = _
      rw [RightMappingComparison.vertex_map, ← coherentNerveVertexEquiv_apply,
        simplicialNerveOpHom_vertex E x])
  exact h1.trans h2.symm

end SimplicialNerveOp

/-! ### 2. The free enriched arrow functor `[1]_(-)` and `max`-homotopy uniqueness -/

section FreeArrowMaxHomotopy

/-- The walking-arrow functor `SSet.{u} ⥤ SmallSimplicialCategory.{u}` sending `K` to `[1]_K`. -/
@[expose] def freeArrow : SSet.{u} ⥤ SmallSimplicialCategory.{u} where
  obj K := SimplicialWalkingArrow.asSCat K
  map {A B} f :=
    ((SimplicialWalkingArrow.markedFunctorEquiv A (C := SimplicialWalkingArrow.asSCat B)
      (SimplicialWalkingArrow.source B) (SimplicialWalkingArrow.target B)).symm f).val
  map_id A := by
    let e := SimplicialWalkingArrow.markedFunctorEquiv A (C := SimplicialWalkingArrow.asSCat A)
      (SimplicialWalkingArrow.source A) (SimplicialWalkingArrow.target A)
    have h : e.symm (𝟙 A) = ⟨𝟙 (SimplicialWalkingArrow.asSCat A), rfl, rfl⟩ := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      change 𝟙 A = (𝟙 A) ≫ 𝟙 A
      rw [Category.comp_id]
    exact congrArg Subtype.val h
  map_comp {A B C} f g := by
    let eAC := SimplicialWalkingArrow.markedFunctorEquiv A (C := SimplicialWalkingArrow.asSCat C)
      (SimplicialWalkingArrow.source C) (SimplicialWalkingArrow.target C)
    let F := (SimplicialWalkingArrow.markedFunctorEquiv A (C := SimplicialWalkingArrow.asSCat B)
      (SimplicialWalkingArrow.source B) (SimplicialWalkingArrow.target B)).symm f
    let G := (SimplicialWalkingArrow.markedFunctorEquiv B (C := SimplicialWalkingArrow.asSCat C)
      (SimplicialWalkingArrow.source C) (SimplicialWalkingArrow.target C)).symm g
    have hF : homMap F.val F.property.1 F.property.2 = f :=
      (SimplicialWalkingArrow.markedFunctorEquiv A (C := SimplicialWalkingArrow.asSCat B)
        (SimplicialWalkingArrow.source B) (SimplicialWalkingArrow.target B)).apply_symm_apply f
    have hG : homMap G.val G.property.1 G.property.2 = g :=
      (SimplicialWalkingArrow.markedFunctorEquiv B (C := SimplicialWalkingArrow.asSCat C)
        (SimplicialWalkingArrow.source C) (SimplicialWalkingArrow.target C)).apply_symm_apply g
    let Fval : SimplicialWalkingArrow.asSCat A ⟶ SimplicialWalkingArrow.asSCat B := F.val
    let Gval : SimplicialWalkingArrow.asSCat B ⟶ SimplicialWalkingArrow.asSCat C := G.val
    have h : eAC.symm (f ≫ g) =
        ⟨Fval ≫ Gval,
          by
            change Gval.obj (Fval.obj (SimplicialWalkingArrow.source A)) =
              SimplicialWalkingArrow.source C
            rw [F.property.1, G.property.1],
          by
            change Gval.obj (Fval.obj (SimplicialWalkingArrow.target A)) =
              SimplicialWalkingArrow.target C
            rw [F.property.2, G.property.2]⟩ := by
      apply eAC.injective
      rw [Equiv.apply_symm_apply]
      change f ≫ g = homMap (Fval ≫ Gval)
        (show (Fval ≫ Gval).obj (SimplicialWalkingArrow.source A) = SimplicialWalkingArrow.source C by
          change Gval.obj (Fval.obj _) = _; rw [F.property.1, G.property.1])
        (show (Fval ≫ Gval).obj (SimplicialWalkingArrow.target A) = SimplicialWalkingArrow.target C by
          change Gval.obj (Fval.obj _) = _; rw [F.property.2, G.property.2])
      rw [← hF, ← hG]
      exact RightMappingComparison.homMap_comp (F := Fval) (G := Gval) rfl F.property.1 F.property.2
        G.property.1 G.property.2 _ _
    exact congrArg Subtype.val h

private theorem freeArrow_map_source {A B : SSet.{u}} (f : A ⟶ B) :
    (freeArrow.map f).obj (SimplicialWalkingArrow.source A) = SimplicialWalkingArrow.source B :=
  ((SimplicialWalkingArrow.markedFunctorEquiv A (C := SimplicialWalkingArrow.asSCat B)
    (SimplicialWalkingArrow.source B) (SimplicialWalkingArrow.target B)).symm f).property.1

private theorem freeArrow_map_target {A B : SSet.{u}} (f : A ⟶ B) :
    (freeArrow.map f).obj (SimplicialWalkingArrow.target A) = SimplicialWalkingArrow.target B :=
  ((SimplicialWalkingArrow.markedFunctorEquiv A (C := SimplicialWalkingArrow.asSCat B)
    (SimplicialWalkingArrow.source B) (SimplicialWalkingArrow.target B)).symm f).property.2

private theorem freeArrow_map_forward {A B : SSet.{u}} (f : A ⟶ B) :
    homMap (freeArrow.map f) (freeArrow_map_source f) (freeArrow_map_target f) = f :=
  (SimplicialWalkingArrow.markedFunctorEquiv A (C := SimplicialWalkingArrow.asSCat B)
    (SimplicialWalkingArrow.source B) (SimplicialWalkingArrow.target B)).apply_symm_apply f

/-- Evaluation functor `[1]_{Hom_E(X, Y)} ⟶ E` sending `source ↦ X`, `target ↦ Y`, and the
forward Hom by `𝟙`. -/
@[expose] def freeArrowEval {E : SmallSimplicialCategory.{u}} (X Y : E) :
    freeArrow.obj (X ⟶[SSet.{u}] Y) ⟶ E :=
  ((SimplicialWalkingArrow.markedFunctorEquiv (X ⟶[SSet.{u}] Y) X Y).symm (𝟙 _)).val

private theorem freeArrowEval_source {E : SmallSimplicialCategory.{u}} (X Y : E) :
    (freeArrowEval X Y).obj (SimplicialWalkingArrow.source (X ⟶[SSet.{u}] Y)) = X :=
  ((SimplicialWalkingArrow.markedFunctorEquiv (X ⟶[SSet.{u}] Y) X Y).symm (𝟙 _)).property.1

private theorem freeArrowEval_target {E : SmallSimplicialCategory.{u}} (X Y : E) :
    (freeArrowEval X Y).obj (SimplicialWalkingArrow.target (X ⟶[SSet.{u}] Y)) = Y :=
  ((SimplicialWalkingArrow.markedFunctorEquiv (X ⟶[SSet.{u}] Y) X Y).symm (𝟙 _)).property.2

private theorem freeArrowEval_forward {E : SmallSimplicialCategory.{u}} (X Y : E) :
    homMap (freeArrowEval X Y) (freeArrowEval_source X Y) (freeArrowEval_target X Y) = 𝟙 _ :=
  (SimplicialWalkingArrow.markedFunctorEquiv (X ⟶[SSet.{u}] Y) X Y).apply_symm_apply (𝟙 _)

private theorem kanComplex_unit : (𝟙_ SSet.{u}).KanComplex := by
  refine (kanComplex_iff_hornFilling _).2 fun n i f ↦ ?_
  refine ⟨{ app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl }, ?_⟩
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem kanComplex_empty : ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}).KanComplex := by
  refine (kanComplex_iff_hornFilling _).2 fun n i f ↦ ?_
  obtain ⟨k, hk⟩ := exists_ne i
  let v : (Δ[0] : SSet.{u}) ⟶ (Λ[n + 1, i] : SSet.{u}) :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) ≫ SSet.horn.ι i k hk
  have hfalse : False := (SSet.yonedaEquiv (v ≫ f)).property
  exact hfalse.elim

/-- If `S` is a Kan complex, then the simplicial nerve of `[1]_S` is a quasicategory. -/
theorem freeArrowNerve_quasicategory (S : SSet.{u}) [S.KanComplex] :
    ((N).obj (freeArrow.obj S)).Quasicategory := by
  have hKan : ∀ a b : ForgetEnrichment SSet.{u} (SimplicialWalkingArrow S),
      (a ⟶[SSet.{u}] b).KanComplex := by
    rintro ⟨a⟩ ⟨b⟩
    cases a <;> cases b
    · exact kanComplex_unit
    · exact ‹S.KanComplex›
    · exact kanComplex_empty
    · exact kanComplex_unit
  exact @CategoryTheory.SimplicialNerve.quasicategory
    (ForgetEnrichment SSet.{u} (SimplicialWalkingArrow S)) _ _ hKan

/-- The source vertex in `N([1]_K)`. -/
abbrev freeArrowV0 (K : SSet.{u}) : ((N).obj (freeArrow.obj K)) _⦋0⦌ :=
  (coherentNerveVertexEquiv (freeArrow.obj K)).symm (SimplicialWalkingArrow.source K)

/-- The target vertex in `N([1]_K)`. -/
abbrev freeArrowV1 (K : SSet.{u}) : ((N).obj (freeArrow.obj K)) _⦋0⦌ :=
  (coherentNerveVertexEquiv (freeArrow.obj K)).symm (SimplicialWalkingArrow.target K)

private theorem freeArrowNerve_map_v0 {A B : SSet.{u}} (f : A ⟶ B) :
    ((N).map (freeArrow.map f)).app (op ⦋0⦌) (freeArrowV0 A) = freeArrowV0 B := by
  rw [nerveMap_vertex_of_object, freeArrow_map_source]

private theorem freeArrowNerve_map_v1 {A B : SSet.{u}} (f : A ⟶ B) :
    ((N).map (freeArrow.map f)).app (op ⦋0⦌) (freeArrowV1 A) = freeArrowV1 B := by
  rw [nerveMap_vertex_of_object, freeArrow_map_target]

private theorem cylinderMappingFiberMap_eqToHom {X Y : SSet.{u}} (f : X ⟶ Y)
    {x x' y y' : X _⦋0⦌} (hx : x = x') (hy : y = y') :
    eqToHom (by rw [hx, hy]) ≫ cylinderMappingFiberMap f x' y' =
      cylinderMappingFiberMap f x y ≫ eqToHom (by rw [hx, hy]) := by
  subst hx; subst hy; simp

private theorem cylinderMappingFiberMap_id {X : SSet.{u}} (x y : X _⦋0⦌) :
    cylinderMappingFiberMap (𝟙 X) x y = 𝟙 _ := by
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  have h := cylinderMappingFiberMap_homEquiv (𝟙 X) x y (𝟙 _)
  rw [Category.id_comp, Category.comp_id] at h
  exact h

private theorem cylinderMappingFiberMap_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x y : X _⦋0⦌) :
    cylinderMappingFiberMap (f ≫ g) x y =
      cylinderMappingFiberMap f x y ≫
        cylinderMappingFiberMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
  apply (cylinderMappingFiberHomEquiv _ _).injective
  apply Subtype.ext
  have hfg := cylinderMappingFiberMap_homEquiv (f ≫ g) x y (𝟙 _)
  have hf := cylinderMappingFiberMap_homEquiv f x y (𝟙 _)
  have hgf := cylinderMappingFiberMap_homEquiv g _ _ (cylinderMappingFiberMap f x y)
  rw [Category.id_comp] at hfg hf
  exact hfg.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hf.symm).trans hgf.symm))

private theorem cylinderMappingFiberMap_congr {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g)
    (x y : X _⦋0⦌) :
    cylinderMappingFiberMap f x y =
      cylinderMappingFiberMap g x y ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- The functor `K ↦ Hom_{N([1]_K)}(0, 1)` taking `K` to the fixed-endpoint cylinder fiber of
the coherent nerve of `[1]_K`. -/
def freeArrowCylinderFunctor : SSet.{u} ⥤ SSet.{u} where
  obj K := cylinderMappingFiber (freeArrowV0 K) (freeArrowV1 K)
  map {A B} f :=
    cylinderMappingFiberMap ((N).map (freeArrow.map f)) (freeArrowV0 A) (freeArrowV1 A) ≫
      eqToHom (by rw [freeArrowNerve_map_v0 f, freeArrowNerve_map_v1 f])
  map_id A := by
    have hid : (N).map (freeArrow.map (𝟙 A)) = 𝟙 _ := by
      rw [freeArrow.map_id, (N).map_id]
    rw [cylinderMappingFiberMap_congr hid, cylinderMappingFiberMap_id, Category.id_comp,
      eqToHom_trans, eqToHom_refl]
  map_comp {A B C} f g := by
    have hcomp : (N).map (freeArrow.map (f ≫ g)) =
        (N).map (freeArrow.map f) ≫ (N).map (freeArrow.map g) := by
      rw [freeArrow.map_comp, (N).map_comp]
    rw [Category.assoc, ← Category.assoc (eqToHom _),
      cylinderMappingFiberMap_eqToHom _ (freeArrowNerve_map_v0 f) (freeArrowNerve_map_v1 f),
      Category.assoc, ← Category.assoc (cylinderMappingFiberMap _ _ _),
      ← cylinderMappingFiberMap_comp, cylinderMappingFiberMap_congr hcomp, Category.assoc,
      eqToHom_trans, eqToHom_trans]

/-- Path-space functor `X ↦ X^{Δ¹}`. -/
private abbrev pathFunctor : SSet.{u} ⥤ SSet.{u} := ihom (Δ[1] : SSet.{u})

/-- Constant-path inclusion `X ⟶ X^{Δ¹}`. -/
private def pathConst : 𝟭 SSet.{u} ⟶ pathFunctor.{u} where
  app X := MonoidalClosed.curry (snd (Δ[1] : SSet.{u}) X)
  naturality X Y f := by
    apply ((ihom.adjunction (Δ[1] : SSet.{u})).homEquiv _ _).symm.injective
    change MonoidalClosed.uncurry _ = MonoidalClosed.uncurry _
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ihom.ev_naturality, ← Category.assoc, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd]
    rfl

private theorem leftCylinderEndpoint_naturality (i : Fin 2) {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ leftCylinderEndpoint i Y = leftCylinderEndpoint i X ≫ ((Δ[1] : SSet.{u}) ◁ f) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [leftCylinderEndpoint]
  · simp [leftCylinderEndpoint]

/-- Endpoint evaluation `X^{Δ¹} ⟶ X` at `i : Fin 2`. -/
private def pathEv (i : Fin 2) : pathFunctor.{u} ⟶ 𝟭 SSet.{u} where
  app X := leftCylinderEndpoint i ((ihom (Δ[1] : SSet.{u})).obj X) ≫
    (ihom.ev (Δ[1] : SSet.{u})).app X
  naturality X Y f := by
    dsimp only [pathFunctor, Functor.id_obj, Functor.id_map]
    rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc,
      ihom.ev_naturality, Category.assoc]

private theorem pathConst_comp_ev (i : Fin 2) (X : SSet.{u}) :
    pathConst.app X ≫ (pathEv i).app X = 𝟙 X := by
  dsimp only [pathConst, pathEv]
  rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]
  have h : ((Δ[1] : SSet.{u}) ◁ MonoidalClosed.curry (snd (Δ[1] : SSet.{u}) X)) ≫
      (ihom.ev (Δ[1] : SSet.{u})).app X = snd (Δ[1] : SSet.{u}) X :=
    MonoidalClosed.uncurry_curry (snd (Δ[1] : SSet.{u}) X)
  rw [h]
  exact CartesianMonoidalCategory.lift_snd _ _

/-- The `min` contraction `Δ¹ × Δ¹ ⟶ Δ¹` used to show `pathConst.app X` is a homotopy equivalence. -/
private def intervalMin : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app d := ↾fun p ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun i ↦ min ((SSet.stdSimplex.objEquiv p.1).toOrderHom i)
        ((SSet.stdSimplex.objEquiv p.2).toOrderHom i)
      monotone' := fun _ _ h ↦ min_le_min ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone h)
        ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone h) })
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p; apply SSet.stdSimplex.objEquiv.injective
    ext i; rfl

private theorem hasSimplicialHomotopyInverse_pathConst (X : SSet.{u}) :
    HasSimplicialHomotopyInverse (pathConst.app X) := by
  refine ⟨(pathEv 0).app X,
    ⟨{ h := fst X (Δ[1] : SSet.{u})
       h₀ := by
         change SSet.ι₀ ≫ fst X (Δ[1] : SSet.{u}) = pathConst.app X ≫ (pathEv 0).app X
         rw [pathConst_comp_ev]
         simp
       h₁ := by simp
       rel := by
         apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
         rintro ⟨⟨_, h⟩, _⟩; exact False.elim h }⟩,
    ⟨{ h := MonoidalClosed.curry
          ((α_ (Δ[1] : SSet.{u}) ((ihom (Δ[1] : SSet.{u})).obj X) (Δ[1] : SSet.{u})).inv ≫
            ((β_ (Δ[1] : SSet.{u}) ((ihom (Δ[1] : SSet.{u})).obj X)).hom ▷ Δ[1]) ≫
            (α_ ((ihom (Δ[1] : SSet.{u})).obj X) (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
            (((ihom (Δ[1] : SSet.{u})).obj X) ◁ intervalMin) ≫
            (β_ ((ihom (Δ[1] : SSet.{u})).obj X) (Δ[1] : SSet.{u})).hom ≫
            (ihom.ev (Δ[1] : SSet.{u})).app X),
       h₀ := by
         apply ((ihom.adjunction (Δ[1] : SSet.{u})).homEquiv _ _).symm.injective
         change MonoidalClosed.uncurry _ = MonoidalClosed.uncurry ((pathEv 0).app X ≫ pathConst.app X)
         rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
           MonoidalClosed.uncurry_natural_left]
         dsimp only [pathConst]
         rw [MonoidalClosed.uncurry_curry]
         have h0 : ((Δ[1] : SSet.{u}) ◁ SSet.ι₀) ≫
             (α_ (Δ[1] : SSet.{u}) ((ihom (Δ[1] : SSet.{u})).obj X) (Δ[1] : SSet.{u})).inv ≫
             ((β_ (Δ[1] : SSet.{u}) ((ihom (Δ[1] : SSet.{u})).obj X)).hom ▷ Δ[1]) ≫
             (α_ ((ihom (Δ[1] : SSet.{u})).obj X) (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
             (((ihom (Δ[1] : SSet.{u})).obj X) ◁ intervalMin) ≫
             (β_ ((ihom (Δ[1] : SSet.{u})).obj X) (Δ[1] : SSet.{u})).hom =
             snd (Δ[1] : SSet.{u}) ((ihom (Δ[1] : SSet.{u})).obj X) ≫
               leftCylinderEndpoint 0 ((ihom (Δ[1] : SSet.{u})).obj X) := by
           apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, u⟩
           refine Prod.ext (SSet.stdSimplex.objEquiv.injective (by
             ext i
             change min ((SSet.stdSimplex.objEquiv t).toOrderHom i).val 0 = 0
             exact Nat.min_eq_right (Nat.zero_le _))) rfl
         rw [reassoc_of% h0]
         rfl
       h₁ := by
         apply ((ihom.adjunction (Δ[1] : SSet.{u})).homEquiv _ _).symm.injective
         change MonoidalClosed.uncurry _ = MonoidalClosed.uncurry (𝟙 (pathFunctor.obj X))
         rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
         have h1 : ((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫
             (α_ (Δ[1] : SSet.{u}) ((ihom (Δ[1] : SSet.{u})).obj X) (Δ[1] : SSet.{u})).inv ≫
             ((β_ (Δ[1] : SSet.{u}) ((ihom (Δ[1] : SSet.{u})).obj X)).hom ▷ Δ[1]) ≫
             (α_ ((ihom (Δ[1] : SSet.{u})).obj X) (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
             (((ihom (Δ[1] : SSet.{u})).obj X) ◁ intervalMin) ≫
             (β_ ((ihom (Δ[1] : SSet.{u})).obj X) (Δ[1] : SSet.{u})).hom =
             𝟙 ((Δ[1] : SSet.{u}) ⊗ (ihom (Δ[1] : SSet.{u})).obj X) := by
           apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, u⟩
           refine Prod.ext (SSet.stdSimplex.objEquiv.injective (by
             ext i
             change min ((SSet.stdSimplex.objEquiv t).toOrderHom i).val 1 =
               ((SSet.stdSimplex.objEquiv t).toOrderHom i).val
             exact Nat.min_eq_left (Nat.le_of_lt_succ ((SSet.stdSimplex.objEquiv t).toOrderHom i).isLt))) rfl
         rw [reassoc_of% h1]
         exact (MonoidalClosed.uncurry_id_eq_ev _ _).symm
       rel := by
         apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
         rintro ⟨⟨_, h⟩, _⟩; exact False.elim h }⟩⟩

/-- For any Kan complex `S`, the two endpoint evaluations `ev₀, ev₁ : S^{Δ¹} ⟶ S` induce the
exact same morphism in `KanHomotopyCategory` under `freeArrowCylinderFunctor`. -/
private theorem toKanHomotopyCategory_map_freeArrowCylinder_pathEv_eq (S : SSet.{u}) [S.KanComplex] :
    toKanHomotopyCategory.map (freeArrowCylinderFunctor.map ((pathEv 0).app S)) =
      toKanHomotopyCategory.map (freeArrowCylinderFunctor.map ((pathEv 1).app S)) := by
  have hKanP : ((pathFunctor.obj S)).KanComplex := inferInstance
  have hQ_S : ((N).obj (freeArrow.obj S)).Quasicategory := freeArrowNerve_quasicategory S
  have hQ_P : ((N).obj (freeArrow.obj (pathFunctor.obj S))).Quasicategory :=
    freeArrowNerve_quasicategory (pathFunctor.obj S)
  -- `pathConst.app S` is inverted by `toKanHomotopyCategory`
  have hiso_const : IsIso (toKanHomotopyCategory.map (pathConst.app S)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan (X := S) (Y := pathFunctor.obj S)
      (pathConst.app S)).2 (hasSimplicialHomotopyInverse_pathConst S)
  -- Transfer invertibility to `freeArrowCylinderFunctor.map (pathConst.app S)`!
  let F := freeArrow.map (pathConst.app S)
  have hFv0 : ((N).map F).app (op ⦋0⦌) (freeArrowV0 S) = freeArrowV0 (pathFunctor.obj S) :=
    freeArrowNerve_map_v0 (pathConst.app S)
  have hFv1 : ((N).map F).app (op ⦋0⦌) (freeArrowV1 S) = freeArrowV1 (pathFunctor.obj S) :=
    freeArrowNerve_map_v1 (pathConst.app S)
  let cS := coherentHomToRightMapping (C := freeArrow.obj S)
    (SimplicialWalkingArrow.source S) (SimplicialWalkingArrow.target S)
  let cP := coherentHomToRightMapping (C := freeArrow.obj (pathFunctor.obj S))
    (SimplicialWalkingArrow.source (pathFunctor.obj S))
    (SimplicialWalkingArrow.target (pathFunctor.obj S))
  have hcS_iso : IsIso (toKanHomotopyCategory.map cS) := by
    dsimp only [cS, coherentHomToRightMapping]
    rw [Functor.map_comp]
    have : IsIso (toKanHomotopyCategory.map ((qMate).app S)) :=
      isIso_map_projectionMate coherentRightMappingAdjunction coherentRightMappingProjection
        isIso_map_coherentRightMappingProjection S
    change IsIso (toKanHomotopyCategory.map ((qMate).app S) ≫ _)
    infer_instance
  have hcP_iso : IsIso (toKanHomotopyCategory.map cP) := by
    dsimp only [cP, coherentHomToRightMapping]
    rw [Functor.map_comp]
    have : IsIso (toKanHomotopyCategory.map ((qMate).app (pathFunctor.obj S))) :=
      isIso_map_projectionMate coherentRightMappingAdjunction coherentRightMappingProjection
        isIso_map_coherentRightMappingProjection (pathFunctor.obj S)
    change IsIso (toKanHomotopyCategory.map ((qMate).app (pathFunctor.obj S)) ≫ _)
    infer_instance
  have hsq1 : cS ≫ rightMappingSpaceMap ((N).map F) (freeArrowV0 S) (freeArrowV1 S) ≫
      eqToHom (by rw [hFv0, hFv1]) =
      pathConst.app S ≫ cP := by
    have hnat := coherentHomToRightMapping_naturality F
      (SimplicialWalkingArrow.source S) (SimplicialWalkingArrow.target S)
    have hsrc : F.obj (SimplicialWalkingArrow.source S) =
        SimplicialWalkingArrow.source (pathFunctor.obj S) := freeArrow_map_source _
    have htgt : F.obj (SimplicialWalkingArrow.target S) =
        SimplicialWalkingArrow.target (pathFunctor.obj S) := freeArrow_map_target _
    have hf : F.map (SimplicialWalkingArrow.source S) (SimplicialWalkingArrow.target S) ≫
        eqToHom (by rw [hsrc, htgt]; rfl) = pathConst.app S := freeArrow_map_forward _
    have hc_tr : ∀ {X : SmallSimplicialCategory.{u}} {a a' b b' : X} (ha : a = a') (hb : b = b'),
        (eqToHom (by rw [ha, hb]) : (a ⟶[SSet.{u}] b) ⟶ (a' ⟶[SSet.{u}] b')) ≫
          coherentHomToRightMapping a' b' =
        coherentHomToRightMapping a b ≫
          eqToHom (by rw [ha, hb]) := by
      intro X a a' b b' ha hb; subst ha; subst hb; simp
    have hnr : namedRightMap F (SimplicialWalkingArrow.source S) (SimplicialWalkingArrow.target S) ≫
        eqToHom (by rw [hsrc, htgt]) =
        rightMappingSpaceMap ((N).map F) (freeArrowV0 S) (freeArrowV1 S) ≫
          eqToHom (by rw [hFv0, hFv1]) := by
      dsimp only [namedRightMap]
      rw [Category.assoc, eqToHom_trans]
      rfl
    rw [← hnr, ← Category.assoc cS, hnat, Category.assoc, ← hc_tr hsrc htgt,
      ← Category.assoc, hf]
  have hiso_right : IsIso (toKanHomotopyCategory.map
      (rightMappingSpaceMap ((N).map F) (freeArrowV0 S) (freeArrowV1 S) ≫
        eqToHom (by rw [hFv0, hFv1]))) := by
    have h := congrArg toKanHomotopyCategory.map hsq1
    rw [toKanHomotopyCategory.map_comp cS _, toKanHomotopyCategory.map_comp (pathConst.app S) cP] at h
    have : IsIso (toKanHomotopyCategory.map cS ≫ toKanHomotopyCategory.map
        (rightMappingSpaceMap ((N).map F) (freeArrowV0 S) (freeArrowV1 S) ≫
          eqToHom (by rw [hFv0, hFv1]))) := by
      rw [h]; infer_instance
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map cS) _
  have hsq2 : rightMappingSpaceCylinderInclusion (freeArrowV0 S) (freeArrowV1 S) ≫
      freeArrowCylinderFunctor.map (pathConst.app S) =
      (rightMappingSpaceMap ((N).map F) (freeArrowV0 S) (freeArrowV1 S) ≫
        eqToHom (by rw [hFv0, hFv1])) ≫
      rightMappingSpaceCylinderInclusion (freeArrowV0 (pathFunctor.obj S))
        (freeArrowV1 (pathFunctor.obj S)) := by
    dsimp only [freeArrowCylinderFunctor]
    rw [← Category.assoc, rightMappingSpaceCylinderInclusion_naturality, Category.assoc,
      Category.assoc]
    congr 1
    exact (cylinderInclusion_transport hFv0 hFv1).symm
  have hiso_incS : IsIso (toKanHomotopyCategory.map
      (rightMappingSpaceCylinderInclusion (freeArrowV0 S) (freeArrowV1 S))) := by
    have := rightMappingSpace_kanComplex (freeArrowV0 S) (freeArrowV1 S)
    have := cylinderMappingFiber_kanComplex (freeArrowV0 S) (freeArrowV1 S)
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_mappingSpaceCylinderInclusions _ _).1
  have hiso_incP : IsIso (toKanHomotopyCategory.map
      (rightMappingSpaceCylinderInclusion (freeArrowV0 (pathFunctor.obj S))
        (freeArrowV1 (pathFunctor.obj S)))) := by
    have := rightMappingSpace_kanComplex (freeArrowV0 (pathFunctor.obj S))
      (freeArrowV1 (pathFunctor.obj S))
    have := cylinderMappingFiber_kanComplex (freeArrowV0 (pathFunctor.obj S))
      (freeArrowV1 (pathFunctor.obj S))
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_mappingSpaceCylinderInclusions _ _).1
  have hiso_cyl : IsIso (toKanHomotopyCategory.map (freeArrowCylinderFunctor.map (pathConst.app S))) := by
    have h := congrArg toKanHomotopyCategory.map hsq2
    rw [Functor.map_comp, Functor.map_comp] at h
    have : IsIso (toKanHomotopyCategory.map
        (rightMappingSpaceCylinderInclusion (freeArrowV0 S) (freeArrowV1 S)) ≫
        toKanHomotopyCategory.map (freeArrowCylinderFunctor.map (pathConst.app S))) := by
      rw [h]; infer_instance
    exact IsIso.of_isIso_comp_left
      (toKanHomotopyCategory.map (rightMappingSpaceCylinderInclusion (freeArrowV0 S) (freeArrowV1 S))) _
  apply (cancel_epi (toKanHomotopyCategory.map (freeArrowCylinderFunctor.map (pathConst.app S)))).1
  rw [← toKanHomotopyCategory.map_comp, ← toKanHomotopyCategory.map_comp,
    ← freeArrowCylinderFunctor.map_comp, ← freeArrowCylinderFunctor.map_comp,
    pathConst_comp_ev 0 S, pathConst_comp_ev 1 S]

/-- Pointwise `max` homotopy `(f, g) ↦ (t, z) ↦ if t = 0 then f(z) else max(f(z), g(z))`
into the path space `(Δ[n])^{Δ¹}`. -/
private def pairMaxLeft {A : SSet.{u}} {n : SimplexCategory}
    (f g : A ⟶ SSet.stdSimplex.{u}.obj n) :
    A ⟶ pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n) :=
  MonoidalClosed.curry
    { app d := ↾fun p ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        { toFun := fun i ↦
            if (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 then
              (SSet.stdSimplex.objEquiv (f.app d p.2)).toOrderHom i
            else max ((SSet.stdSimplex.objEquiv (f.app d p.2)).toOrderHom i)
              ((SSet.stdSimplex.objEquiv (g.app d p.2)).toOrderHom i)
          monotone' := fun i j hij ↦ by
            by_cases hj : (SSet.stdSimplex.objEquiv p.1).toOrderHom j = 0
            · have hi : (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0 :=
                le_antisymm (hj ▸ (SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone hij) (Fin.zero_le _)
              simp only [hi, hj, ↓reduceIte]
              exact (SSet.stdSimplex.objEquiv (f.app d p.2)).toOrderHom.monotone hij
            · by_cases hi : (SSet.stdSimplex.objEquiv p.1).toOrderHom i = 0
              · simp only [hi, hj, ↓reduceIte]
                exact le_trans ((SSet.stdSimplex.objEquiv (f.app d p.2)).toOrderHom.monotone hij)
                  (le_max_left _ _)
              · simp only [hi, hj, ↓reduceIte]
                exact max_le_max ((SSet.stdSimplex.objEquiv (f.app d p.2)).toOrderHom.monotone hij)
                  ((SSet.stdSimplex.objEquiv (g.app d p.2)).toOrderHom.monotone hij) })
      naturality d e α := by
        apply ConcreteCategory.hom_ext
        rintro ⟨t, z⟩
        apply SSet.stdSimplex.objEquiv.injective
        ext i
        have hf := ConcreteCategory.congr_hom (f.naturality α) z
        have hg := ConcreteCategory.congr_hom (g.naturality α) z
        have hf' : (SSet.stdSimplex.objEquiv (f.app e (A.map α z))).toOrderHom i =
            (SSet.stdSimplex.objEquiv (f.app d z)).toOrderHom (α.unop.toOrderHom i) :=
          congrArg (fun φ : (SSet.stdSimplex.{u}.obj n).obj e ↦
            (SSet.stdSimplex.objEquiv φ).toOrderHom i) hf
        have hg' : (SSet.stdSimplex.objEquiv (g.app e (A.map α z))).toOrderHom i =
            (SSet.stdSimplex.objEquiv (g.app d z)).toOrderHom (α.unop.toOrderHom i) :=
          congrArg (fun φ : (SSet.stdSimplex.{u}.obj n).obj e ↦
            (SSet.stdSimplex.objEquiv φ).toOrderHom i) hg
        have hmap : ∀ (m : SimplexCategory) (x : (SSet.stdSimplex.{u}.obj m).obj d)
            (j : Fin (e.unop.len + 1)),
            (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.{u}.obj m).map α x)).toOrderHom j =
            (SSet.stdSimplex.objEquiv x).toOrderHom (α.unop.toOrderHom j) := fun _ _ _ ↦ rfl
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        change ((SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm _)).toOrderHom i : ℕ) =
          ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.{u}.obj n).map α
            (SSet.stdSimplex.objEquiv.symm _))).toOrderHom i : ℕ)
        rw [hmap]
        simp only [Equiv.apply_symm_apply]
        apply congrArg Fin.val
        change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map α t)).toOrderHom i = 0 then
            (SSet.stdSimplex.objEquiv (f.app e (A.map α z))).toOrderHom i
          else max ((SSet.stdSimplex.objEquiv (f.app e (A.map α z))).toOrderHom i)
            ((SSet.stdSimplex.objEquiv (g.app e (A.map α z))).toOrderHom i)) =
          (if (SSet.stdSimplex.objEquiv t).toOrderHom (α.unop.toOrderHom i) = 0 then
            (SSet.stdSimplex.objEquiv (f.app d z)).toOrderHom (α.unop.toOrderHom i)
          else max ((SSet.stdSimplex.objEquiv (f.app d z)).toOrderHom (α.unop.toOrderHom i))
            ((SSet.stdSimplex.objEquiv (g.app d z)).toOrderHom (α.unop.toOrderHom i)))
        rw [hmap ⦋1⦌ t i, hf', hg'] }

private theorem pairMaxLeft_ev0 {A : SSet.{u}} {n : SimplexCategory}
    (f g : A ⟶ SSet.stdSimplex.{u}.obj n) :
    pairMaxLeft f g ≫ (pathEv 0).app (SSet.stdSimplex.{u}.obj n) = f := by
  dsimp only [pathEv]
  rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc]
  dsimp only [pairMaxLeft]
  rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
  apply SSet.stdSimplex.objEquiv.injective; ext i
  apply congrArg Fin.val
  change (if (0 : Fin 2) = 0 then
      (SSet.stdSimplex.objEquiv (f.app d z)).toOrderHom i
    else max ((SSet.stdSimplex.objEquiv (f.app d z)).toOrderHom i)
      ((SSet.stdSimplex.objEquiv (g.app d z)).toOrderHom i)) =
    (SSet.stdSimplex.objEquiv (f.app d z)).toOrderHom i
  rfl

private theorem pairMaxLeft_ev1_comm {A : SSet.{u}} {n : SimplexCategory}
    (f g : A ⟶ SSet.stdSimplex.{u}.obj n) :
    pairMaxLeft f g ≫ (pathEv 1).app (SSet.stdSimplex.{u}.obj n) =
      pairMaxLeft g f ≫ (pathEv 1).app (SSet.stdSimplex.{u}.obj n) := by
  dsimp only [pathEv]
  rw [← Category.assoc, leftCylinderEndpoint_naturality, Category.assoc,
    ← Category.assoc (pairMaxLeft g f), leftCylinderEndpoint_naturality, Category.assoc]
  dsimp only [pairMaxLeft]
  rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
  apply SSet.stdSimplex.objEquiv.injective; ext i
  apply congrArg Fin.val
  change (if (1 : Fin 2) = 0 then
      (SSet.stdSimplex.objEquiv (f.app d z)).toOrderHom i
    else max ((SSet.stdSimplex.objEquiv (f.app d z)).toOrderHom i)
      ((SSet.stdSimplex.objEquiv (g.app d z)).toOrderHom i)) =
    (if (1 : Fin 2) = 0 then
      (SSet.stdSimplex.objEquiv (g.app d z)).toOrderHom i
    else max ((SSet.stdSimplex.objEquiv (g.app d z)).toOrderHom i)
      ((SSet.stdSimplex.objEquiv (f.app d z)).toOrderHom i))
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, max_comm]

private theorem pairMaxLeft_precomp {A B : SSet.{u}} {n : SimplexCategory}
    (h : A ⟶ B) (f g : B ⟶ SSet.stdSimplex.{u}.obj n) :
    h ≫ pairMaxLeft f g = pairMaxLeft (h ≫ f) (h ≫ g) := by
  apply ((ihom.adjunction (Δ[1] : SSet.{u})).homEquiv _ _).symm.injective
  change MonoidalClosed.uncurry _ = MonoidalClosed.uncurry _
  rw [MonoidalClosed.uncurry_natural_left]
  dsimp only [pairMaxLeft]
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, z⟩
  apply SSet.stdSimplex.objEquiv.injective; ext i; rfl

private theorem pairMaxLeft_postcomp {A : SSet.{u}} {m n : SimplexCategory}
    (f g : A ⟶ SSet.stdSimplex.{u}.obj m) (φ : m ⟶ n) :
    pairMaxLeft f g ≫ pathFunctor.map (SSet.stdSimplex.map φ) =
      pairMaxLeft (f ≫ SSet.stdSimplex.map φ) (g ≫ SSet.stdSimplex.map φ) := by
  apply ((ihom.adjunction (Δ[1] : SSet.{u})).homEquiv _ _).symm.injective
  change MonoidalClosed.uncurry _ = MonoidalClosed.uncurry _
  rw [MonoidalClosed.uncurry_natural_right]
  dsimp only [pairMaxLeft]
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, z⟩
  apply SSet.stdSimplex.objEquiv.injective; ext i
  apply congrArg Fin.val
  change φ.toOrderHom (if (SSet.stdSimplex.objEquiv t).toOrderHom i = 0 then
      (SSet.stdSimplex.objEquiv (f.app d z)).toOrderHom i
    else max ((SSet.stdSimplex.objEquiv (f.app d z)).toOrderHom i)
      ((SSet.stdSimplex.objEquiv (g.app d z)).toOrderHom i)) =
    if (SSet.stdSimplex.objEquiv t).toOrderHom i = 0 then
      φ.toOrderHom ((SSet.stdSimplex.objEquiv (f.app d z)).toOrderHom i)
    else max (φ.toOrderHom ((SSet.stdSimplex.objEquiv (f.app d z)).toOrderHom i))
      (φ.toOrderHom ((SSet.stdSimplex.objEquiv (g.app d z)).toOrderHom i))
  by_cases ht : (SSet.stdSimplex.objEquiv t).toOrderHom i = 0
  · simp only [ht, ↓reduceIte]
  · simp only [ht, ↓reduceIte, φ.toOrderHom.monotone.map_max]

/-- Every `d`-simplex of a fixed-endpoint cylinder `Δ[1] ⊗ T ⟶ N([1]_A)` sends vertex `i` to
`source` if `t i = 0` and to `target` if `t i = 1`. -/
private theorem freeArrowCylinder_simplex_obj {A T : SSet.{u}}
    (u : T ⟶ freeArrowCylinderFunctor.obj A)
    {d : SimplexCategory} (t : (Δ[1] : SSet.{u}).obj (op d)) (x : T.obj (op d))
    (i : cosimplicialThickening.{u}.obj d) :
    (((cylinderMappingFiberHomEquiv (freeArrowV0 A) (freeArrowV1 A) u).val.app (op d) (t, x)).obj i) =
      if (SSet.stdSimplex.objEquiv t).toOrderHom i.as.down = 0 then
        SimplicialWalkingArrow.source A
      else
        SimplicialWalkingArrow.target A := by
  let c := (cylinderMappingFiberHomEquiv (freeArrowV0 A) (freeArrowV1 A) u).val
  have hc0 := (cylinderMappingFiberHomEquiv (freeArrowV0 A) (freeArrowV1 A) u).property.1
  have hc1 := (cylinderMappingFiberHomEquiv (freeArrowV0 A) (freeArrowV1 A) u).property.2
  let v : ⦋0⦌ ⟶ d := SimplexCategory.const ⦋0⦌ d i.as.down
  have hv : (c.app (op d) (t, x)).obj i =
      (c.app (op ⦋0⦌) (((Δ[1] : SSet.{u}) ⊗ T).map v.op (t, x))).obj
        (SimplicialThickening.mk (ULift.up 0)) := by
    let p : ((Δ[1] : SSet.{u}) ⊗ T).obj (op d) := (t, x)
    have hnat := ConcreteCategory.congr_hom (c.naturality v.op) p
    have hobj := congrArg (fun F : cosimplicialThickening.{u}.obj ⦋0⦌ ⟶ freeArrow.obj A ↦
      F.obj (SimplicialThickening.mk (ULift.up 0))) hnat
    exact hobj.symm
  rw [hv]
  have h01 : (SSet.stdSimplex.objEquiv t).toOrderHom i.as.down = 0 ∨
      (SSet.stdSimplex.objEquiv t).toOrderHom i.as.down = 1 := by
    generalize (SSet.stdSimplex.objEquiv t).toOrderHom i.as.down = k
    fin_cases k <;> simp
  rcases h01 with ht | ht
  · simp only [ht, ↓reduceIte]
    have hpair : ((Δ[1] : SSet.{u}) ⊗ T).map v.op (t, x) =
        (leftCylinderEndpoint 0 T).app (op ⦋0⦌) (T.map v.op x) := by
      refine Prod.ext (SSet.stdSimplex.objEquiv.injective ?_) rfl
      ext j; fin_cases j; exact congrArg Fin.val ht
    rw [hpair]
    have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hc0 (op ⦋0⦌)) (T.map v.op x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.const_app] at h0
    have hconst : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    rw [h0, ← coherentNerveVertexEquiv_eval]
    change coherentNerveVertexEquiv (freeArrow.obj A)
      (((N).obj (freeArrow.obj A)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (freeArrowV0 A)) = _
    rw [hconst, op_id, CategoryTheory.Functor.map_id]
    exact Equiv.apply_symm_apply _ _
  · simp only [ht, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
    have hpair : ((Δ[1] : SSet.{u}) ⊗ T).map v.op (t, x) =
        (leftCylinderEndpoint 1 T).app (op ⦋0⦌) (T.map v.op x) := by
      refine Prod.ext (SSet.stdSimplex.objEquiv.injective ?_) rfl
      ext j; fin_cases j; exact congrArg Fin.val ht
    rw [hpair]
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hc1 (op ⦋0⦌)) (T.map v.op x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.const_app] at h1
    have hconst : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    rw [h1, ← coherentNerveVertexEquiv_eval]
    change coherentNerveVertexEquiv (freeArrow.obj A)
      (((N).obj (freeArrow.obj A)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (freeArrowV1 A)) = _
    rw [hconst, op_id, CategoryTheory.Functor.map_id]
    exact Equiv.apply_symm_apply _ _

/-- Helper for the morphism component of `freeArrowPairMaxFunctor`, parameterized by explicit
endpoints `xa, xb` to avoid dependent `match` generalization issues. -/
private def freeArrowPairMaxMapAux {C : SmallSimplicialCategory.{u}} {n : SimplexCategory}
    (F G : C ⟶ freeArrow.obj (SSet.stdSimplex.{u}.obj n))
    (hobj : ∀ a : C, F.obj a = G.obj a) (a b : C)
    (xa xb : SimplicialWalkingArrow (SSet.stdSimplex.{u}.obj n))
    (ha : F.obj a = xa) (hb : F.obj b = xb) :
    (a ⟶[SSet.{u}] b) ⟶
      SimplicialWalkingArrow.hom (pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n)) xa xb :=
  match xa, xb, ha, hb with
  | ⟨false⟩, ⟨false⟩, _, _ => { app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl }
  | ⟨true⟩, ⟨true⟩, _, _ => { app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl }
  | ⟨true⟩, ⟨false⟩, ha, hb => F.map a b ≫ eqToHom (by rw [ha, hb]; rfl)
  | ⟨false⟩, ⟨true⟩, ha, hb =>
      pairMaxLeft
        (F.map a b ≫ eqToHom (by rw [ha, hb]; rfl))
        (G.map a b ≫ eqToHom (by rw [← hobj a, ← hobj b, ha, hb]; rfl))

private theorem freeArrowPairMaxMapAux_eq {C : SmallSimplicialCategory.{u}} {n : SimplexCategory}
    (F G : C ⟶ freeArrow.obj (SSet.stdSimplex.{u}.obj n))
    (hobj : ∀ a : C, F.obj a = G.obj a) (a b : C)
    {xa xb : SimplicialWalkingArrow (SSet.stdSimplex.{u}.obj n)}
    (ha : F.obj a = xa) (hb : F.obj b = xb) :
    freeArrowPairMaxMapAux F G hobj a b (F.obj a) (F.obj b) rfl rfl ≫
        (eqToHom (by rw [ha, hb]) :
          SimplicialWalkingArrow.hom (pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n)) (F.obj a) (F.obj b) ⟶
          SimplicialWalkingArrow.hom (pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n)) xa xb) =
      freeArrowPairMaxMapAux F G hobj a b xa xb ha hb := by
  subst ha; subst hb; simp

private theorem freeArrow_map_hom_eq {A B : SSet.{u}} (f : A ⟶ B)
    {xa xb : SimplicialWalkingArrow A} (ha : xa = ⟨false⟩) (hb : xb = ⟨true⟩) :
    (freeArrow.map f).map xa xb ≫
      (eqToHom (by rw [ha, hb, freeArrow_map_source, freeArrow_map_target]; rfl) :
        ((freeArrow.map f).obj xa ⟶[SSet.{u}] (freeArrow.map f).obj xb) ⟶ B) =
      (eqToHom (by rw [ha, hb]; rfl) : (xa ⟶[SSet.{u}] xb) ⟶ A) ≫ f := by
  subst ha; subst hb
  have h := freeArrow_map_forward f
  dsimp only [homMap] at h
  rw [eqToHom_refl, Category.id_comp]
  exact h

private theorem freeArrow_eComp_snd {P : SSet.{u}}
    (xa xb xc : freeArrow.obj P) (ha : xa = ⟨false⟩) (hb : xb = ⟨false⟩) (hc : xc = ⟨true⟩) :
    eComp SSet.{u} xa xb xc ≫
      (eqToHom (by rw [ha, hc]; rfl) : (xa ⟶[SSet.{u}] xc) ⟶ P) =
    snd (xa ⟶[SSet.{u}] xb) (xb ⟶[SSet.{u}] xc) ≫
      (eqToHom (by rw [hb, hc]; rfl) : (xb ⟶[SSet.{u}] xc) ⟶ P) := by
  subst ha; subst hb; subst hc; rfl

private theorem freeArrow_eComp_fst {P : SSet.{u}}
    (xa xb xc : freeArrow.obj P) (ha : xa = ⟨false⟩) (hb : xb = ⟨true⟩) (hc : xc = ⟨true⟩) :
    eComp SSet.{u} xa xb xc ≫
      (eqToHom (by rw [ha, hc]; rfl) : (xa ⟶[SSet.{u}] xc) ⟶ P) =
    fst (xa ⟶[SSet.{u}] xb) (xb ⟶[SSet.{u}] xc) ≫
      (eqToHom (by rw [ha, hb]; rfl) : (xa ⟶[SSet.{u}] xb) ⟶ P) := by
  subst ha; subst hb; subst hc; rfl

/-- Combine two enriched functors `F, G : C ⟶ [1]_{Δ[n]}` with the same object map into a single
enriched functor `C ⟶ [1]_{(Δ[n])^{Δ¹}}` using `pairMaxLeft` on forward Homs. -/
private def freeArrowPairMaxFunctor {C : SmallSimplicialCategory.{u}} {n : SimplexCategory}
    (F G : C ⟶ freeArrow.obj (SSet.stdSimplex.{u}.obj n))
    (hobj : ∀ a : C, F.obj a = G.obj a) :
    C ⟶ freeArrow.obj (pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n)) where
  obj a := F.obj a
  map a b := freeArrowPairMaxMapAux F G hobj a b (F.obj a) (F.obj b) rfl rfl
  map_id a := by
    have hba : F.obj a = ⟨false⟩ ∨ F.obj a = ⟨true⟩ := by rcases F.obj a with ⟨_ | _⟩ <;> simp
    rcases hba with ha | ha
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
      have hsub : Subsingleton ((SimplicialWalkingArrow.hom (pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n))
          (F.obj a) (F.obj a)).obj d) := by
        rw [ha]; exact inferInstanceAs (Subsingleton PUnit)
      exact hsub.elim _ _
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
      have hsub : Subsingleton ((SimplicialWalkingArrow.hom (pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n))
          (F.obj a) (F.obj a)).obj d) := by
        rw [ha]; exact inferInstanceAs (Subsingleton PUnit)
      exact hsub.elim _ _
  map_comp a b c := by
    have hba : F.obj a = ⟨false⟩ ∨ F.obj a = ⟨true⟩ := by rcases F.obj a with ⟨_ | _⟩ <;> simp
    have hbb : F.obj b = ⟨false⟩ ∨ F.obj b = ⟨true⟩ := by rcases F.obj b with ⟨_ | _⟩ <;> simp
    have hbc : F.obj c = ⟨false⟩ ∨ F.obj c = ⟨true⟩ := by rcases F.obj c with ⟨_ | _⟩ <;> simp
    rcases hba with ha | ha <;> rcases hbb with hb | hb <;> rcases hbc with hc | hc
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
      have hsub : Subsingleton ((SimplicialWalkingArrow.hom (pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n))
          (F.obj a) (F.obj c)).obj d) := by
        rw [ha, hc]; exact inferInstanceAs (Subsingleton PUnit)
      exact hsub.elim _ _
    · apply (cancel_mono (eqToHom (by rw [ha, hc]; rfl) :
        SimplicialWalkingArrow.hom (pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n)) (F.obj a) (F.obj c) ⟶
          pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n))).1
      rw [Category.assoc, Category.assoc]
      have hL := freeArrowPairMaxMapAux_eq F G hobj a c ha hc
      have hR := freeArrowPairMaxMapAux_eq F G hobj b c hb hc
      have hcomp_dst := freeArrow_eComp_snd
        (P := pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n))
        (F.obj a) (F.obj b) (F.obj c) ha hb hc
      rw [hL, hcomp_dst, CartesianMonoidalCategory.tensorHom_snd_assoc, hR]
      dsimp only [freeArrowPairMaxMapAux]
      rw [pairMaxLeft_precomp, pairMaxLeft_precomp]
      have hF : eComp SSet.{u} a b c ≫ F.map a c ≫
            (eqToHom (by rw [ha, hc]; rfl) : _ ⟶ SSet.stdSimplex.{u}.obj n) =
          snd (a ⟶[SSet.{u}] b) (b ⟶[SSet.{u}] c) ≫ F.map b c ≫
            (eqToHom (by rw [hb, hc]; rfl) : _ ⟶ SSet.stdSimplex.{u}.obj n) := by
        rw [EnrichedFunctor.map_comp_assoc,
          freeArrow_eComp_snd (P := SSet.stdSimplex.{u}.obj n) (F.obj a) (F.obj b) (F.obj c) ha hb hc,
          CartesianMonoidalCategory.tensorHom_snd_assoc]
      have hG : eComp SSet.{u} a b c ≫ G.map a c ≫
            (eqToHom (by rw [← hobj a, ← hobj c, ha, hc]; rfl) : _ ⟶ SSet.stdSimplex.{u}.obj n) =
          snd (a ⟶[SSet.{u}] b) (b ⟶[SSet.{u}] c) ≫ G.map b c ≫
            (eqToHom (by rw [← hobj b, ← hobj c, hb, hc]; rfl) : _ ⟶ SSet.stdSimplex.{u}.obj n) := by
        rw [EnrichedFunctor.map_comp_assoc,
          freeArrow_eComp_snd (P := SSet.stdSimplex.{u}.obj n) (G.obj a) (G.obj b) (G.obj c)
            ((hobj a).symm.trans ha) ((hobj b).symm.trans hb) ((hobj c).symm.trans hc),
          CartesianMonoidalCategory.tensorHom_snd_assoc]
      rw [hF, hG]
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
      exact ((F.map b c ≫ (eqToHom (by rw [hb, hc]; rfl) : _ ⟶ ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}))).app d y).property.elim
    · apply (cancel_mono (eqToHom (by rw [ha, hc]; rfl) :
        SimplicialWalkingArrow.hom (pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n)) (F.obj a) (F.obj c) ⟶
          pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n))).1
      rw [Category.assoc, Category.assoc]
      have hL := freeArrowPairMaxMapAux_eq F G hobj a c ha hc
      have hR := freeArrowPairMaxMapAux_eq F G hobj a b ha hb
      have hcomp_dst := freeArrow_eComp_fst
        (P := pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n))
        (F.obj a) (F.obj b) (F.obj c) ha hb hc
      rw [hL, hcomp_dst, CartesianMonoidalCategory.tensorHom_fst_assoc, hR]
      dsimp only [freeArrowPairMaxMapAux]
      rw [pairMaxLeft_precomp, pairMaxLeft_precomp]
      have hF : eComp SSet.{u} a b c ≫ F.map a c ≫
            (eqToHom (by rw [ha, hc]; rfl) : _ ⟶ SSet.stdSimplex.{u}.obj n) =
          fst (a ⟶[SSet.{u}] b) (b ⟶[SSet.{u}] c) ≫ F.map a b ≫
            (eqToHom (by rw [ha, hb]; rfl) : _ ⟶ SSet.stdSimplex.{u}.obj n) := by
        rw [EnrichedFunctor.map_comp_assoc,
          freeArrow_eComp_fst (P := SSet.stdSimplex.{u}.obj n) (F.obj a) (F.obj b) (F.obj c) ha hb hc,
          CartesianMonoidalCategory.tensorHom_fst_assoc]
      have hG : eComp SSet.{u} a b c ≫ G.map a c ≫
            (eqToHom (by rw [← hobj a, ← hobj c, ha, hc]; rfl) : _ ⟶ SSet.stdSimplex.{u}.obj n) =
          fst (a ⟶[SSet.{u}] b) (b ⟶[SSet.{u}] c) ≫ G.map a b ≫
            (eqToHom (by rw [← hobj a, ← hobj b, ha, hb]; rfl) : _ ⟶ SSet.stdSimplex.{u}.obj n) := by
        rw [EnrichedFunctor.map_comp_assoc,
          freeArrow_eComp_fst (P := SSet.stdSimplex.{u}.obj n) (G.obj a) (G.obj b) (G.obj c)
            ((hobj a).symm.trans ha) ((hobj b).symm.trans hb) ((hobj c).symm.trans hc),
          CartesianMonoidalCategory.tensorHom_fst_assoc]
      rw [hF, hG]
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
      exact ((F.map a b ≫ (eqToHom (by rw [ha, hb]; rfl) : _ ⟶ ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}))).app d x).property.elim
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
      exact ((F.map a b ≫ (eqToHom (by rw [ha, hb]; rfl) : _ ⟶ ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}))).app d x).property.elim
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
      exact ((F.map b c ≫ (eqToHom (by rw [hb, hc]; rfl) : _ ⟶ ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}))).app d y).property.elim
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
      have hsub : Subsingleton ((SimplicialWalkingArrow.hom (pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n))
          (F.obj a) (F.obj c)).obj d) := by
        rw [ha, hc]; exact inferInstanceAs (Subsingleton PUnit)
      exact hsub.elim _ _

private theorem freeArrowPairMaxFunctor_obj {C : SmallSimplicialCategory.{u}} {n : SimplexCategory}
    (F G : C ⟶ freeArrow.obj (SSet.stdSimplex.{u}.obj n))
    (hobj : ∀ a : C, F.obj a = G.obj a) (a : C) :
    (freeArrowPairMaxFunctor F G hobj).obj a = F.obj a := rfl

private theorem freeArrowPairMaxFunctor_map_eq {C : SmallSimplicialCategory.{u}} {n : SimplexCategory}
    (F G : C ⟶ freeArrow.obj (SSet.stdSimplex.{u}.obj n))
    (hobj : ∀ a : C, F.obj a = G.obj a) {a b : C}
    (ha : F.obj a = ⟨false⟩) (hb : F.obj b = ⟨true⟩) :
    (freeArrowPairMaxFunctor F G hobj).map a b ≫
        (eqToHom (by rw [freeArrowPairMaxFunctor_obj, freeArrowPairMaxFunctor_obj, ha, hb]; rfl) :
          ((freeArrowPairMaxFunctor F G hobj).obj a ⟶[SSet.{u}] (freeArrowPairMaxFunctor F G hobj).obj b) ⟶
            pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n)) =
      pairMaxLeft
        (F.map a b ≫ eqToHom (by rw [ha, hb]; rfl))
        (G.map a b ≫ eqToHom (by rw [← hobj a, ← hobj b, ha, hb]; rfl)) :=
  freeArrowPairMaxMapAux_eq F G hobj a b ha hb

private theorem freeArrowPairMaxFunctor_precomp {C D : SmallSimplicialCategory.{u}}
    {n : SimplexCategory} (P : C ⟶ D)
    (F G : D ⟶ freeArrow.obj (SSet.stdSimplex.{u}.obj n))
    (hobj : ∀ a : D, F.obj a = G.obj a) :
    P ≫ freeArrowPairMaxFunctor F G hobj =
      freeArrowPairMaxFunctor (P ≫ F) (P ≫ G) (fun a ↦ hobj (P.obj a)) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun a b ↦ ?_)
  have hba : F.obj (P.obj a) = ⟨false⟩ ∨ F.obj (P.obj a) = ⟨true⟩ := by
    rcases F.obj (P.obj a) with ⟨_ | _⟩ <;> simp
  have hbb : F.obj (P.obj b) = ⟨false⟩ ∨ F.obj (P.obj b) = ⟨true⟩ := by
    rcases F.obj (P.obj b) with ⟨_ | _⟩ <;> simp
  rcases hba with ha | ha <;> rcases hbb with hb | hb
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    have hsub : Subsingleton (((freeArrowPairMaxFunctor (P ≫ F) (P ≫ G) (fun a ↦ hobj (P.obj a))).obj a ⟶[SSet.{u}]
        (freeArrowPairMaxFunctor (P ≫ F) (P ≫ G) (fun a ↦ hobj (P.obj a))).obj b).obj d) := by
      change Subsingleton ((SimplicialWalkingArrow.hom _ (F.obj (P.obj a)) (F.obj (P.obj b))).obj d)
      rw [ha, hb]; exact inferInstanceAs (Subsingleton PUnit)
    exact Subsingleton.elim _ _
  · apply (cancel_mono (eqToHom (by rw [freeArrowPairMaxFunctor_obj, freeArrowPairMaxFunctor_obj]; exact congrArg₂ _ ha hb) :
      ((freeArrowPairMaxFunctor (P ≫ F) (P ≫ G) _).obj a ⟶[SSet.{u}]
        (freeArrowPairMaxFunctor (P ≫ F) (P ≫ G) _).obj b) ⟶
        pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n))).1
    rw [Category.assoc, eqToHom_refl, Category.id_comp, freeArrowPairMaxFunctor_map_eq (P ≫ F) (P ≫ G) _ ha hb]
    change (P.map a b ≫ (freeArrowPairMaxFunctor F G hobj).map (P.obj a) (P.obj b)) ≫ eqToHom _ = _
    rw [Category.assoc, freeArrowPairMaxFunctor_map_eq F G hobj ha hb, pairMaxLeft_precomp]
    rfl
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    exact ((F.map (P.obj a) (P.obj b) ≫
      (eqToHom (by rw [ha, hb]; rfl) : _ ⟶ ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}))).app d
      ((P.map a b).app d z)).property.elim
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    have hsub : Subsingleton (((freeArrowPairMaxFunctor (P ≫ F) (P ≫ G) (fun a ↦ hobj (P.obj a))).obj a ⟶[SSet.{u}]
        (freeArrowPairMaxFunctor (P ≫ F) (P ≫ G) (fun a ↦ hobj (P.obj a))).obj b).obj d) := by
      change Subsingleton ((SimplicialWalkingArrow.hom _ (F.obj (P.obj a)) (F.obj (P.obj b))).obj d)
      rw [ha, hb]; exact inferInstanceAs (Subsingleton PUnit)
    exact Subsingleton.elim _ _

private theorem freeArrowPairMaxFunctor_comp_ev0 {C : SmallSimplicialCategory.{u}}
    {n : SimplexCategory} (F G : C ⟶ freeArrow.obj (SSet.stdSimplex.{u}.obj n))
    (hobj : ∀ a : C, F.obj a = G.obj a) :
    freeArrowPairMaxFunctor F G hobj ≫ freeArrow.map ((pathEv 0).app (SSet.stdSimplex.{u}.obj n)) =
      F := by
  have ho : ∀ a : C, (freeArrowPairMaxFunctor F G hobj ≫
      freeArrow.map ((pathEv 0).app (SSet.stdSimplex.{u}.obj n))).obj a = F.obj a := by
    intro a
    change (freeArrow.map ((pathEv 0).app (SSet.stdSimplex.{u}.obj n))).obj (F.obj a) = F.obj a
    cases ha : F.obj a with | up ba =>
    cases ba
    · exact freeArrow_map_source _
    · exact freeArrow_map_target _
  refine EnrichedFunctor.ext SSet.{u} ho (fun a b ↦ ?_)
  have hba : F.obj a = ⟨false⟩ ∨ F.obj a = ⟨true⟩ := by rcases F.obj a with ⟨_ | _⟩ <;> simp
  have hbb : F.obj b = ⟨false⟩ ∨ F.obj b = ⟨true⟩ := by rcases F.obj b with ⟨_ | _⟩ <;> simp
  rcases hba with ha | ha <;> rcases hbb with hb | hb
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    have hsub : Subsingleton ((F.obj a ⟶[SSet.{u}] F.obj b).obj d) := by
      rw [ha, hb]; exact inferInstanceAs (Subsingleton PUnit)
    exact Subsingleton.elim _ _
  · apply (cancel_mono (eqToHom (by rw [ha, hb]; rfl) :
      (F.obj a ⟶[SSet.{u}] F.obj b) ⟶ SSet.stdSimplex.{u}.obj n)).1
    rw [Category.assoc, eqToHom_trans]
    have hstep : ((freeArrowPairMaxFunctor F G hobj).map a b ≫
        (freeArrow.map ((pathEv 0).app (SSet.stdSimplex.{u}.obj n))).map
          ((freeArrowPairMaxFunctor F G hobj).obj a) ((freeArrowPairMaxFunctor F G hobj).obj b)) ≫
        (eqToHom (by rw [freeArrowPairMaxFunctor_obj, freeArrowPairMaxFunctor_obj, ha, hb,
          freeArrow_map_source, freeArrow_map_target]; rfl) :
          ((freeArrow.map ((pathEv 0).app (SSet.stdSimplex.{u}.obj n))).obj
            ((freeArrowPairMaxFunctor F G hobj).obj a) ⟶[SSet.{u}]
          (freeArrow.map ((pathEv 0).app (SSet.stdSimplex.{u}.obj n))).obj
            ((freeArrowPairMaxFunctor F G hobj).obj b)) ⟶ SSet.stdSimplex.{u}.obj n) =
        ((freeArrowPairMaxFunctor F G hobj).map a b ≫
          eqToHom (by rw [freeArrowPairMaxFunctor_obj, freeArrowPairMaxFunctor_obj, ha, hb]; rfl)) ≫
          (pathEv 0).app (SSet.stdSimplex.{u}.obj n) := by
      rw [Category.assoc, Category.assoc]
      congr 1
      exact freeArrow_map_hom_eq ((pathEv 0).app (SSet.stdSimplex.{u}.obj n))
        (freeArrowPairMaxFunctor_obj F G hobj a ▸ ha)
        (freeArrowPairMaxFunctor_obj F G hobj b ▸ hb)
    change ((freeArrowPairMaxFunctor F G hobj).map a b ≫
        (freeArrow.map ((pathEv 0).app (SSet.stdSimplex.{u}.obj n))).map
          ((freeArrowPairMaxFunctor F G hobj).obj a) ((freeArrowPairMaxFunctor F G hobj).obj b)) ≫
        eqToHom _ = _
    rw [hstep, freeArrowPairMaxFunctor_map_eq F G hobj ha hb, pairMaxLeft_ev0]
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    exact ((F.map a b ≫
      (eqToHom (by rw [ha, hb]; rfl) : _ ⟶ ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}))).app d z).property.elim
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    have hsub : Subsingleton ((F.obj a ⟶[SSet.{u}] F.obj b).obj d) := by
      rw [ha, hb]; exact inferInstanceAs (Subsingleton PUnit)
    exact Subsingleton.elim _ _

private theorem freeArrowPairMaxFunctor_comp_ev1_comm {C : SmallSimplicialCategory.{u}}
    {n : SimplexCategory} (F G : C ⟶ freeArrow.obj (SSet.stdSimplex.{u}.obj n))
    (hobj : ∀ a : C, F.obj a = G.obj a) :
    freeArrowPairMaxFunctor F G hobj ≫ freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n)) =
      freeArrowPairMaxFunctor G F (fun a ↦ (hobj a).symm) ≫
        freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n)) := by
  have ho : ∀ a : C, (freeArrowPairMaxFunctor F G hobj ≫
      freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj a =
      (freeArrowPairMaxFunctor G F (fun a ↦ (hobj a).symm) ≫
        freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj a := by
    intro a
    change (freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj
        ((freeArrowPairMaxFunctor F G hobj).obj a) =
      (freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj
        ((freeArrowPairMaxFunctor G F (fun a ↦ (hobj a).symm)).obj a)
    rw [freeArrowPairMaxFunctor_obj, freeArrowPairMaxFunctor_obj, hobj a]
  refine EnrichedFunctor.ext SSet.{u} ho (fun a b ↦ ?_)
  have hba : F.obj a = ⟨false⟩ ∨ F.obj a = ⟨true⟩ := by rcases F.obj a with ⟨_ | _⟩ <;> simp
  have hbb : F.obj b = ⟨false⟩ ∨ F.obj b = ⟨true⟩ := by rcases F.obj b with ⟨_ | _⟩ <;> simp
  rcases hba with ha | ha <;> rcases hbb with hb | hb
  · have hGa : G.obj a = ⟨false⟩ := (hobj a).symm.trans ha
    have hGb : G.obj b = ⟨false⟩ := (hobj b).symm.trans hb
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    have h1 : (freeArrowPairMaxFunctor G F (fun a ↦ (hobj a).symm) ≫
        freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj a = ⟨false⟩ := by
      change (freeArrow.map _).obj ((freeArrowPairMaxFunctor G F _).obj a) = _
      rw [freeArrowPairMaxFunctor_obj, hGa]; exact freeArrow_map_source _
    have h2 : (freeArrowPairMaxFunctor G F (fun a ↦ (hobj a).symm) ≫
        freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj b = ⟨false⟩ := by
      change (freeArrow.map _).obj ((freeArrowPairMaxFunctor G F _).obj b) = _
      rw [freeArrowPairMaxFunctor_obj, hGb]; exact freeArrow_map_source _
    have hsub : Subsingleton (((freeArrowPairMaxFunctor G F (fun a ↦ (hobj a).symm) ≫
        freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj a ⟶[SSet.{u}]
        (freeArrowPairMaxFunctor G F (fun a ↦ (hobj a).symm) ≫
          freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj b).obj d) := by
      rw [h1, h2]; exact inferInstanceAs (Subsingleton PUnit)
    exact hsub.elim _ _
  · have hGa : G.obj a = ⟨false⟩ := (hobj a).symm.trans ha
    have hGb : G.obj b = ⟨true⟩ := (hobj b).symm.trans hb
    have hG_src : (freeArrowPairMaxFunctor G F (fun a ↦ (hobj a).symm) ≫
        freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj a =
        SimplicialWalkingArrow.source (SSet.stdSimplex.{u}.obj n) := by
      change (freeArrow.map _).obj ((freeArrowPairMaxFunctor G F _).obj a) = _
      rw [freeArrowPairMaxFunctor_obj, hGa]; exact freeArrow_map_source _
    have hG_tgt : (freeArrowPairMaxFunctor G F (fun a ↦ (hobj a).symm) ≫
        freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj b =
        SimplicialWalkingArrow.target (SSet.stdSimplex.{u}.obj n) := by
      change (freeArrow.map _).obj ((freeArrowPairMaxFunctor G F _).obj b) = _
      rw [freeArrowPairMaxFunctor_obj, hGb]; exact freeArrow_map_target _
    have haux : ∀ (H K : C ⟶ freeArrow.obj (SSet.stdSimplex.{u}.obj n))
        (hh : ∀ x : C, H.obj x = K.obj x)
        (hHa : H.obj a = ⟨false⟩) (hHb : H.obj b = ⟨true⟩),
        (freeArrowPairMaxFunctor H K hh ≫
          freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).map a b ≫
          (eqToHom (by
            have s1 : (freeArrowPairMaxFunctor H K hh ≫
                freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj a = ⟨false⟩ := by
              change (freeArrow.map _).obj ((freeArrowPairMaxFunctor H K hh).obj a) = _
              rw [freeArrowPairMaxFunctor_obj, hHa]; exact freeArrow_map_source _
            have s2 : (freeArrowPairMaxFunctor H K hh ≫
                freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj b = ⟨true⟩ := by
              change (freeArrow.map _).obj ((freeArrowPairMaxFunctor H K hh).obj b) = _
              rw [freeArrowPairMaxFunctor_obj, hHb]; exact freeArrow_map_target _
            rw [s1, s2]; rfl) :
            ((freeArrowPairMaxFunctor H K hh ≫
                freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj a ⟶[SSet.{u}]
              (freeArrowPairMaxFunctor H K hh ≫
                freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj b) ⟶
              SSet.stdSimplex.{u}.obj n) =
          pairMaxLeft (H.map a b ≫ eqToHom (by rw [hHa, hHb]; rfl))
            (K.map a b ≫ eqToHom (by rw [← hh a, ← hh b, hHa, hHb]; rfl)) ≫
          (pathEv 1).app (SSet.stdSimplex.{u}.obj n) := by
      intro H K hh hHa hHb
      change ((freeArrowPairMaxFunctor H K hh).map a b ≫
          (freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).map
            ((freeArrowPairMaxFunctor H K hh).obj a) ((freeArrowPairMaxFunctor H K hh).obj b)) ≫
          eqToHom _ = _
      rw [Category.assoc,
        freeArrow_map_hom_eq ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))
          (freeArrowPairMaxFunctor_obj H K hh a ▸ hHa)
          (freeArrowPairMaxFunctor_obj H K hh b ▸ hHb),
        ← Category.assoc, freeArrowPairMaxFunctor_map_eq H K hh hHa hHb]
    apply (cancel_mono (eqToHom (by rw [hG_src, hG_tgt]; rfl) :
      ((freeArrowPairMaxFunctor G F (fun a ↦ (hobj a).symm) ≫
          freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj a ⟶[SSet.{u}]
        (freeArrowPairMaxFunctor G F (fun a ↦ (hobj a).symm) ≫
          freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj b) ⟶
        SSet.stdSimplex.{u}.obj n)).1
    rw [Category.assoc, eqToHom_trans, haux F G hobj ha hb, haux G F (fun x ↦ (hobj x).symm) hGa hGb]
    exact pairMaxLeft_ev1_comm _ _
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    exact ((F.map a b ≫
      (eqToHom (by rw [ha, hb]; rfl) : _ ⟶ ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}))).app d z).property.elim
  · have hGa : G.obj a = ⟨true⟩ := (hobj a).symm.trans ha
    have hGb : G.obj b = ⟨true⟩ := (hobj b).symm.trans hb
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    have h1 : (freeArrowPairMaxFunctor G F (fun a ↦ (hobj a).symm) ≫
        freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj a = ⟨true⟩ := by
      change (freeArrow.map _).obj ((freeArrowPairMaxFunctor G F _).obj a) = _
      rw [freeArrowPairMaxFunctor_obj, hGa]; exact freeArrow_map_target _
    have h2 : (freeArrowPairMaxFunctor G F (fun a ↦ (hobj a).symm) ≫
        freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj b = ⟨true⟩ := by
      change (freeArrow.map _).obj ((freeArrowPairMaxFunctor G F _).obj b) = _
      rw [freeArrowPairMaxFunctor_obj, hGb]; exact freeArrow_map_target _
    have hsub : Subsingleton (((freeArrowPairMaxFunctor G F (fun a ↦ (hobj a).symm) ≫
        freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj a ⟶[SSet.{u}]
        (freeArrowPairMaxFunctor G F (fun a ↦ (hobj a).symm) ≫
          freeArrow.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n))).obj b).obj d) := by
      rw [h1, h2]; exact inferInstanceAs (Subsingleton PUnit)
    exact hsub.elim _ _

private theorem freeArrowPairMaxFunctor_postcomp {C : SmallSimplicialCategory.{u}}
    {m n : SimplexCategory} (φ : m ⟶ n)
    (F G : C ⟶ freeArrow.obj (SSet.stdSimplex.{u}.obj m))
    (hobj : ∀ a : C, F.obj a = G.obj a) :
    freeArrowPairMaxFunctor F G hobj ≫ freeArrow.map (pathFunctor.map (SSet.stdSimplex.map φ)) =
      freeArrowPairMaxFunctor (F ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (G ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (fun a ↦ congrArg (freeArrow.map (SSet.stdSimplex.map φ)).obj (hobj a)) := by
  have ho : ∀ a : C, (freeArrowPairMaxFunctor F G hobj ≫
      freeArrow.map (pathFunctor.map (SSet.stdSimplex.map φ))).obj a =
      (freeArrowPairMaxFunctor (F ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (G ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (fun a ↦ congrArg (freeArrow.map (SSet.stdSimplex.map φ)).obj (hobj a))).obj a := by
    intro a
    change (freeArrow.map (pathFunctor.map (SSet.stdSimplex.map φ))).obj (F.obj a) =
      (freeArrow.map (SSet.stdSimplex.map φ)).obj (F.obj a)
    cases ha : F.obj a with | up ba =>
    cases ba
    · exact Eq.trans (freeArrow_map_source (pathFunctor.map (SSet.stdSimplex.map φ)))
        (Eq.symm (freeArrow_map_source (SSet.stdSimplex.map φ)))
    · exact Eq.trans (freeArrow_map_target (pathFunctor.map (SSet.stdSimplex.map φ)))
        (Eq.symm (freeArrow_map_target (SSet.stdSimplex.map φ)))
  refine EnrichedFunctor.ext SSet.{u} ho (fun a b ↦ ?_)
  let hobj' : ∀ x : C, (F ≫ freeArrow.map (SSet.stdSimplex.map φ)).obj x =
      (G ≫ freeArrow.map (SSet.stdSimplex.map φ)).obj x :=
    fun x ↦ congrArg (freeArrow.map (SSet.stdSimplex.map φ)).obj (hobj x)
  have hba : F.obj a = ⟨false⟩ ∨ F.obj a = ⟨true⟩ := by rcases F.obj a with ⟨_ | _⟩ <;> simp
  have hbb : F.obj b = ⟨false⟩ ∨ F.obj b = ⟨true⟩ := by rcases F.obj b with ⟨_ | _⟩ <;> simp
  rcases hba with ha | ha <;> rcases hbb with hb | hb
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    have h1 : (freeArrowPairMaxFunctor (F ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (G ≫ freeArrow.map (SSet.stdSimplex.map φ)) hobj').obj a = ⟨false⟩ := by
      change (freeArrow.map _).obj (F.obj a) = _; rw [ha]; exact freeArrow_map_source _
    have h2 : (freeArrowPairMaxFunctor (F ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (G ≫ freeArrow.map (SSet.stdSimplex.map φ)) hobj').obj b = ⟨false⟩ := by
      change (freeArrow.map _).obj (F.obj b) = _; rw [hb]; exact freeArrow_map_source _
    have hsub : Subsingleton (((freeArrowPairMaxFunctor (F ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (G ≫ freeArrow.map (SSet.stdSimplex.map φ)) hobj').obj a ⟶[SSet.{u}]
        (freeArrowPairMaxFunctor (F ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (G ≫ freeArrow.map (SSet.stdSimplex.map φ)) hobj').obj b).obj d) := by
      rw [h1, h2]; exact inferInstanceAs (Subsingleton PUnit)
    exact hsub.elim _ _
  · have hGa : G.obj a = ⟨false⟩ := (hobj a).symm.trans ha
    have hGb : G.obj b = ⟨true⟩ := (hobj b).symm.trans hb
    have hFa' : (F ≫ freeArrow.map (SSet.stdSimplex.map φ)).obj a = ⟨false⟩ := by
      change (freeArrow.map _).obj (F.obj a) = _; rw [ha]; exact freeArrow_map_source _
    have hFb' : (F ≫ freeArrow.map (SSet.stdSimplex.map φ)).obj b = ⟨true⟩ := by
      change (freeArrow.map _).obj (F.obj b) = _; rw [hb]; exact freeArrow_map_target _
    have hDst : ((freeArrowPairMaxFunctor (F ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (G ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (fun a ↦ congrArg (freeArrow.map (SSet.stdSimplex.map φ)).obj (hobj a))).obj a ⟶[SSet.{u}]
        (freeArrowPairMaxFunctor (F ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (G ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (fun a ↦ congrArg (freeArrow.map (SSet.stdSimplex.map φ)).obj (hobj a))).obj b) =
        pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n) := by
      rw [freeArrowPairMaxFunctor_obj, freeArrowPairMaxFunctor_obj, hFa', hFb']; rfl
    apply (cancel_mono (eqToHom hDst)).1
    have hFmap : (F ≫ freeArrow.map (SSet.stdSimplex.map φ)).map a b ≫
        (eqToHom (by rw [hFa', hFb']; rfl) :
          ((F ≫ freeArrow.map (SSet.stdSimplex.map φ)).obj a ⟶[SSet.{u}]
            (F ≫ freeArrow.map (SSet.stdSimplex.map φ)).obj b) ⟶ SSet.stdSimplex.{u}.obj n) =
        (F.map a b ≫ eqToHom (by rw [ha, hb]; rfl)) ≫ SSet.stdSimplex.map φ := by
      change (F.map a b ≫ (freeArrow.map (SSet.stdSimplex.map φ)).map (F.obj a) (F.obj b)) ≫
        eqToHom _ = _
      rw [Category.assoc, freeArrow_map_hom_eq (SSet.stdSimplex.map φ) ha hb, ← Category.assoc]
    have hGmap : (G ≫ freeArrow.map (SSet.stdSimplex.map φ)).map a b ≫
        (eqToHom (by
          have s1 : (G ≫ freeArrow.map (SSet.stdSimplex.map φ)).obj a = ⟨false⟩ := by
            change (freeArrow.map _).obj (G.obj a) = _; rw [hGa]; exact freeArrow_map_source _
          have s2 : (G ≫ freeArrow.map (SSet.stdSimplex.map φ)).obj b = ⟨true⟩ := by
            change (freeArrow.map _).obj (G.obj b) = _; rw [hGb]; exact freeArrow_map_target _
          rw [s1, s2]; rfl) :
          ((G ≫ freeArrow.map (SSet.stdSimplex.map φ)).obj a ⟶[SSet.{u}]
            (G ≫ freeArrow.map (SSet.stdSimplex.map φ)).obj b) ⟶ SSet.stdSimplex.{u}.obj n) =
        (G.map a b ≫ eqToHom (by rw [hGa, hGb]; rfl)) ≫ SSet.stdSimplex.map φ := by
      change (G.map a b ≫ (freeArrow.map (SSet.stdSimplex.map φ)).map (G.obj a) (G.obj b)) ≫
        eqToHom _ = _
      rw [Category.assoc, freeArrow_map_hom_eq (SSet.stdSimplex.map φ) hGa hGb, ← Category.assoc]
    rw [freeArrowPairMaxFunctor_map_eq (F ≫ freeArrow.map (SSet.stdSimplex.map φ))
      (G ≫ freeArrow.map (SSet.stdSimplex.map φ)) _ hFa' hFb', hFmap, hGmap, ← pairMaxLeft_postcomp]
    rw [Category.assoc, eqToHom_trans]
    change ((freeArrowPairMaxFunctor F G hobj).map a b ≫
        (freeArrow.map (pathFunctor.map (SSet.stdSimplex.map φ))).map
          ((freeArrowPairMaxFunctor F G hobj).obj a) ((freeArrowPairMaxFunctor F G hobj).obj b)) ≫
        eqToHom _ = _
    rw [Category.assoc,
      freeArrow_map_hom_eq (pathFunctor.map (SSet.stdSimplex.map φ))
        (freeArrowPairMaxFunctor_obj F G hobj a ▸ ha)
        (freeArrowPairMaxFunctor_obj F G hobj b ▸ hb),
      ← Category.assoc, freeArrowPairMaxFunctor_map_eq F G hobj ha hb]
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    exact ((F.map a b ≫
      (eqToHom (by rw [ha, hb]; rfl) : _ ⟶ ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}))).app d z).property.elim
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    have h1 : (freeArrowPairMaxFunctor (F ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (G ≫ freeArrow.map (SSet.stdSimplex.map φ)) hobj').obj a = ⟨true⟩ := by
      change (freeArrow.map _).obj (F.obj a) = _; rw [ha]; exact freeArrow_map_target _
    have h2 : (freeArrowPairMaxFunctor (F ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (G ≫ freeArrow.map (SSet.stdSimplex.map φ)) hobj').obj b = ⟨true⟩ := by
      change (freeArrow.map _).obj (F.obj b) = _; rw [hb]; exact freeArrow_map_target _
    have hsub : Subsingleton (((freeArrowPairMaxFunctor (F ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (G ≫ freeArrow.map (SSet.stdSimplex.map φ)) hobj').obj a ⟶[SSet.{u}]
        (freeArrowPairMaxFunctor (F ≫ freeArrow.map (SSet.stdSimplex.map φ))
        (G ≫ freeArrow.map (SSet.stdSimplex.map φ)) hobj').obj b).obj d) := by
      rw [h1, h2]; exact inferInstanceAs (Subsingleton PUnit)
    exact hsub.elim _ _

/-- Given two maps `u, v : T ⟶ freeArrowCylinderFunctor.obj Δ[n]`, construct the `max`-path
homotopy `T ⟶ freeArrowCylinderFunctor.obj ((Δ[n])^{Δ¹})`. -/
private def freeArrowCylinderMaxLeft {T : SSet.{u}} {n : SimplexCategory}
    (u v : T ⟶ freeArrowCylinderFunctor.obj (SSet.stdSimplex.{u}.obj n)) :
    T ⟶ freeArrowCylinderFunctor.obj (pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n)) := by
  let cu := (cylinderMappingFiberHomEquiv (freeArrowV0 _) (freeArrowV1 _) u).val
  let cv := (cylinderMappingFiberHomEquiv (freeArrowV0 _) (freeArrowV1 _) v).val
  have hobj (d : SimplexCategory) (p : ((Δ[1] : SSet.{u}) ⊗ T).obj (op d))
      (a : cosimplicialThickening.{u}.obj d) :
      (cu.app (op d) p).obj a = (cv.app (op d) p).obj a :=
    (freeArrowCylinder_simplex_obj u p.1 p.2 a).trans (freeArrowCylinder_simplex_obj v p.1 p.2 a).symm
  let cMax : (Δ[1] : SSet.{u}) ⊗ T ⟶ (N).obj (freeArrow.obj (pathFunctor.{u}.obj (SSet.stdSimplex.{u}.obj n))) :=
    { app d := ↾fun p ↦ freeArrowPairMaxFunctor (cu.app d p) (cv.app d p) (hobj d.unop p)
      naturality d e g := by
        apply ConcreteCategory.hom_ext
        intro p
        have hcu := ConcreteCategory.congr_hom (cu.naturality g) p
        have hcv := ConcreteCategory.congr_hom (cv.naturality g) p
        simp only [ConcreteCategory.comp_apply] at hcu hcv
        change cu.app e (((Δ[1] : SSet.{u}) ⊗ T).map g p) =
          cosimplicialThickening.map g.unop ≫ cu.app d p at hcu
        change cv.app e (((Δ[1] : SSet.{u}) ⊗ T).map g p) =
          cosimplicialThickening.map g.unop ≫ cv.app d p at hcv
        change freeArrowPairMaxFunctor (cu.app e (((Δ[1] : SSet.{u}) ⊗ T).map g p))
            (cv.app e (((Δ[1] : SSet.{u}) ⊗ T).map g p)) (hobj e.unop (((Δ[1] : SSet.{u}) ⊗ T).map g p)) =
          cosimplicialThickening.map g.unop ≫
            freeArrowPairMaxFunctor (cu.app d p) (cv.app d p) (hobj d.unop p)
        rw [freeArrowPairMaxFunctor_precomp]
        generalize_proofs h1 h2
        revert h1 h2
        rw [hcu, hcv]
        intro _ _
        rfl }
  refine (cylinderMappingFiberHomEquiv (freeArrowV0 _) (freeArrowV1 _)).symm ⟨cMax, ?_, ?_⟩
  · apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
    have h0 : ∀ a : cosimplicialThickening.{u}.obj d,
        ((leftCylinderEndpoint 0 T ≫ cMax).app (op d) x).obj a =
          ((SSet.const (freeArrowV0 _)).app (op d) x).obj a := by
      intro a
      change (cu.app (op d) (((leftCylinderEndpoint 0 T).app (op d) x).1, x)).obj a = _
      dsimp only [cu]
      have hcu0 := freeArrowCylinder_simplex_obj u
        ((leftCylinderEndpoint 0 T).app (op d) x).1 x a
      have ht0 : (SSet.stdSimplex.objEquiv ((leftCylinderEndpoint 0 T).app (op d) x).1).toOrderHom
          a.as.down = 0 := rfl
      rw [hcu0, ht0]
      simp only [↓reduceIte]
      rw [SSet.const_app]
      change SimplicialWalkingArrow.source (pathFunctor.obj (SSet.stdSimplex.{u}.obj n)) =
        (freeArrowV0 _).obj (SimplicialThickening.mk (ULift.up 0))
      rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]
    refine EnrichedFunctor.ext SSet.{u} h0 (fun a b ↦ ?_)
    have ha : ((leftCylinderEndpoint 0 T ≫ cMax).app (op d) x).obj a = ⟨false⟩ := by
      rw [h0 a, SSet.const_app]
      change (freeArrowV0 _).obj (SimplicialThickening.mk (ULift.up 0)) = _
      rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]
    have hb : ((leftCylinderEndpoint 0 T ≫ cMax).app (op d) x).obj b = ⟨false⟩ := by
      rw [h0 b, SSet.const_app]
      change (freeArrowV0 _).obj (SimplicialThickening.mk (ULift.up 0)) = _
      rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]
    apply SSet.hom_ext; intro e; apply ConcreteCategory.hom_ext; intro z
    have hsub : Subsingleton ((((SSet.const (freeArrowV0 (pathFunctor.obj (SSet.stdSimplex.{u}.obj n)))).app (op d) x).obj a
        ⟶[SSet.{u}] ((SSet.const (freeArrowV0 (pathFunctor.obj (SSet.stdSimplex.{u}.obj n)))).app (op d) x).obj b).obj e) := by
      rw [← h0 a, ← h0 b, ha, hb]
      exact inferInstanceAs (Subsingleton PUnit)
    exact Subsingleton.elim _ _
  · apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
    have h1 : ∀ a : cosimplicialThickening.{u}.obj d,
        ((leftCylinderEndpoint 1 T ≫ cMax).app (op d) x).obj a =
          ((SSet.const (freeArrowV1 _)).app (op d) x).obj a := by
      intro a
      change (cu.app (op d) (((leftCylinderEndpoint 1 T).app (op d) x).1, x)).obj a = _
      dsimp only [cu]
      have hcu1 := freeArrowCylinder_simplex_obj u
        ((leftCylinderEndpoint 1 T).app (op d) x).1 x a
      have ht1 : (SSet.stdSimplex.objEquiv ((leftCylinderEndpoint 1 T).app (op d) x).1).toOrderHom
          a.as.down = 1 := rfl
      rw [hcu1, ht1]
      simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      rw [SSet.const_app]
      change SimplicialWalkingArrow.target (pathFunctor.obj (SSet.stdSimplex.{u}.obj n)) =
        (freeArrowV1 _).obj (SimplicialThickening.mk (ULift.up 0))
      rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]
    refine EnrichedFunctor.ext SSet.{u} h1 (fun a b ↦ ?_)
    have ha : ((leftCylinderEndpoint 1 T ≫ cMax).app (op d) x).obj a = ⟨true⟩ := by
      rw [h1 a, SSet.const_app]
      change (freeArrowV1 _).obj (SimplicialThickening.mk (ULift.up 0)) = _
      rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]
    have hb : ((leftCylinderEndpoint 1 T ≫ cMax).app (op d) x).obj b = ⟨true⟩ := by
      rw [h1 b, SSet.const_app]
      change (freeArrowV1 _).obj (SimplicialThickening.mk (ULift.up 0)) = _
      rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]
    apply SSet.hom_ext; intro e; apply ConcreteCategory.hom_ext; intro z
    have hsub : Subsingleton ((((SSet.const (freeArrowV1 (pathFunctor.obj (SSet.stdSimplex.{u}.obj n)))).app (op d) x).obj a
        ⟶[SSet.{u}] ((SSet.const (freeArrowV1 (pathFunctor.obj (SSet.stdSimplex.{u}.obj n)))).app (op d) x).obj b).obj e) := by
      rw [← h1 a, ← h1 b, ha, hb]
      exact inferInstanceAs (Subsingleton PUnit)
    exact Subsingleton.elim _ _

private theorem cylinderMappingFiberHomEquiv_freeArrowMap {A B T : SSet.{u}}
    (g : A ⟶ B) (w : T ⟶ freeArrowCylinderFunctor.obj A) :
    (cylinderMappingFiberHomEquiv (freeArrowV0 B) (freeArrowV1 B)
      (w ≫ freeArrowCylinderFunctor.map g)).val =
      (cylinderMappingFiberHomEquiv (freeArrowV0 A) (freeArrowV1 A) w).val ≫
        (N).map (freeArrow.map g) := by
  have heq : ∀ {X : SSet.{u}} {a a' b b' : X _⦋0⦌} (ha : a = a') (hb : b = b')
      (z : T ⟶ cylinderMappingFiber a b),
      (cylinderMappingFiberHomEquiv a' b' (z ≫ eqToHom (by rw [ha, hb]))).val =
        (cylinderMappingFiberHomEquiv a b z).val := by
    intro X a a' b b' ha hb z; subst ha; subst hb; simp
  dsimp only [freeArrowCylinderFunctor]
  rw [← Category.assoc, heq (freeArrowNerve_map_v0 g) (freeArrowNerve_map_v1 g),
    cylinderMappingFiberMap_homEquiv]

private theorem freeArrowCylinderMaxLeft_ev0 {T : SSet.{u}} {n : SimplexCategory}
    (u v : T ⟶ freeArrowCylinderFunctor.obj (SSet.stdSimplex.{u}.obj n)) :
    freeArrowCylinderMaxLeft u v ≫
        freeArrowCylinderFunctor.map ((pathEv 0).app (SSet.stdSimplex.{u}.obj n)) = u := by
  apply (cylinderMappingFiberHomEquiv (freeArrowV0 _) (freeArrowV1 _)).injective
  apply Subtype.ext
  rw [cylinderMappingFiberHomEquiv_freeArrowMap]
  dsimp only [freeArrowCylinderMaxLeft]
  rw [Equiv.apply_symm_apply]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
  exact freeArrowPairMaxFunctor_comp_ev0 _ _ (fun a ↦
    (freeArrowCylinder_simplex_obj u p.1 p.2 a).trans (freeArrowCylinder_simplex_obj v p.1 p.2 a).symm)

private theorem freeArrowCylinderMaxLeft_ev1_comm {T : SSet.{u}} {n : SimplexCategory}
    (u v : T ⟶ freeArrowCylinderFunctor.obj (SSet.stdSimplex.{u}.obj n)) :
    freeArrowCylinderMaxLeft u v ≫
        freeArrowCylinderFunctor.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n)) =
      freeArrowCylinderMaxLeft v u ≫
        freeArrowCylinderFunctor.map ((pathEv 1).app (SSet.stdSimplex.{u}.obj n)) := by
  apply (cylinderMappingFiberHomEquiv (freeArrowV0 _) (freeArrowV1 _)).injective
  apply Subtype.ext
  rw [cylinderMappingFiberHomEquiv_freeArrowMap, cylinderMappingFiberHomEquiv_freeArrowMap]
  dsimp only [freeArrowCylinderMaxLeft]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
  exact freeArrowPairMaxFunctor_comp_ev1_comm _ _ (fun a ↦
    (freeArrowCylinder_simplex_obj u p.1 p.2 a).trans (freeArrowCylinder_simplex_obj v p.1 p.2 a).symm)

private theorem freeArrowCylinderMaxLeft_natural {T T' : SSet.{u}} {m n : SimplexCategory}
    (a : T ⟶ T') (φ : m ⟶ n)
    (u v : T ⟶ freeArrowCylinderFunctor.obj (SSet.stdSimplex.{u}.obj m))
    (u' v' : T' ⟶ freeArrowCylinderFunctor.obj (SSet.stdSimplex.{u}.obj n))
    (hu : a ≫ u' = u ≫ freeArrowCylinderFunctor.map (SSet.stdSimplex.map φ))
    (hv : a ≫ v' = v ≫ freeArrowCylinderFunctor.map (SSet.stdSimplex.map φ)) :
    a ≫ freeArrowCylinderMaxLeft u' v' =
      freeArrowCylinderMaxLeft u v ≫
        freeArrowCylinderFunctor.map (pathFunctor.map (SSet.stdSimplex.map φ)) := by
  apply (cylinderMappingFiberHomEquiv (freeArrowV0 _) (freeArrowV1 _)).injective
  apply Subtype.ext
  rw [cylinderMappingFiberHomEquiv_naturality, cylinderMappingFiberHomEquiv_freeArrowMap]
  dsimp only [freeArrowCylinderMaxLeft]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hcu : ((Δ[1] : SSet.{u}) ◁ a) ≫
      (cylinderMappingFiberHomEquiv (freeArrowV0 _) (freeArrowV1 _) u').val =
      (cylinderMappingFiberHomEquiv (freeArrowV0 _) (freeArrowV1 _) u).val ≫
        (N).map (freeArrow.map (SSet.stdSimplex.map φ)) := by
    rw [← cylinderMappingFiberHomEquiv_naturality, hu, cylinderMappingFiberHomEquiv_freeArrowMap]
  have hcv : ((Δ[1] : SSet.{u}) ◁ a) ≫
      (cylinderMappingFiberHomEquiv (freeArrowV0 _) (freeArrowV1 _) v').val =
      (cylinderMappingFiberHomEquiv (freeArrowV0 _) (freeArrowV1 _) v).val ≫
        (N).map (freeArrow.map (SSet.stdSimplex.map φ)) := by
    rw [← cylinderMappingFiberHomEquiv_naturality, hv, cylinderMappingFiberHomEquiv_freeArrowMap]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
  have hp1 := ConcreteCategory.congr_hom (NatTrans.congr_app hcu d) p
  have hp2 := ConcreteCategory.congr_hom (NatTrans.congr_app hcv d) p
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hp1 hp2
  change _ = _ ≫ freeArrow.map (SSet.stdSimplex.map φ) at hp1 hp2
  have hobj_m : ∀ b : cosimplicialThickening.{u}.obj d.unop,
      ((cylinderMappingFiberHomEquiv (freeArrowV0 _) (freeArrowV1 _) u).val.app d p).obj b =
      ((cylinderMappingFiberHomEquiv (freeArrowV0 _) (freeArrowV1 _) v).val.app d p).obj b :=
    fun b ↦ (freeArrowCylinder_simplex_obj u p.1 p.2 b).trans (freeArrowCylinder_simplex_obj v p.1 p.2 b).symm
  have hobj_n : ∀ b : cosimplicialThickening.{u}.obj d.unop,
      ((cylinderMappingFiberHomEquiv (freeArrowV0 _) (freeArrowV1 _) u').val.app d
        (((Δ[1] : SSet.{u}) ◁ a).app d p)).obj b =
      ((cylinderMappingFiberHomEquiv (freeArrowV0 _) (freeArrowV1 _) v').val.app d
        (((Δ[1] : SSet.{u}) ◁ a).app d p)).obj b :=
    fun b ↦ (freeArrowCylinder_simplex_obj u' p.1 (a.app d p.2) b).trans
      (freeArrowCylinder_simplex_obj v' p.1 (a.app d p.2) b).symm
  change freeArrowPairMaxFunctor _ _ hobj_n = freeArrowPairMaxFunctor _ _ hobj_m ≫ _
  rw [freeArrowPairMaxFunctor_postcomp]
  have hcong : ∀ {X1 Y1 X2 Y2 : cosimplicialThickening.{u}.obj d.unop ⟶
      freeArrow.obj (SSet.stdSimplex.{u}.obj n)}
      (h1 : ∀ b, X1.obj b = Y1.obj b) (h2 : ∀ b, X2.obj b = Y2.obj b),
      X1 = X2 → Y1 = Y2 →
      freeArrowPairMaxFunctor X1 Y1 h1 = freeArrowPairMaxFunctor X2 Y2 h2 := by
    intro X1 Y1 X2 Y2 h1 h2 hX hY; subst hX; subst hY; rfl
  exact hcong hobj_n _ hp1 hp2

/-- **Max-homotopy uniqueness theorem**: any two natural transformations
`α, β : SSet.sd.{u} ⟶ freeArrowCylinderFunctor.{u}` induce the same morphism in
`KanHomotopyCategory` on every Kan complex `S`. -/
theorem toKanHomotopyCategory_map_eq_of_natTrans_sd_freeArrowCylinder
    (α β : SSet.sd.{u} ⟶ freeArrowCylinderFunctor.{u}) (S : SSet.{u}) [S.KanComplex] :
    toKanHomotopyCategory.map (α.app S) = toKanHomotopyCategory.map (β.app S) := by
  let H1_std : SimplexCategory.sd.{u} ⟶
      SSet.stdSimplex.{u} ⋙ (pathFunctor.{u} ⋙ freeArrowCylinderFunctor.{u}) :=
    { app n := freeArrowCylinderMaxLeft
        (SSet.stdSimplex.sdIso.{u}.inv.app n ≫ α.app (SSet.stdSimplex.obj n))
        (SSet.stdSimplex.sdIso.{u}.inv.app n ≫ β.app (SSet.stdSimplex.obj n))
      naturality m n φ := by
        refine freeArrowCylinderMaxLeft_natural (SimplexCategory.sd.map φ) φ _ _ _ _ ?_ ?_
        · rw [← Category.assoc, SSet.stdSimplex.sdIso.{u}.inv.naturality φ, Category.assoc]
          dsimp only [Functor.comp_map]
          rw [α.naturality (SSet.stdSimplex.map φ)]
          simp only [Category.assoc]
        · rw [← Category.assoc, SSet.stdSimplex.sdIso.{u}.inv.naturality φ, Category.assoc]
          dsimp only [Functor.comp_map]
          rw [β.naturality (SSet.stdSimplex.map φ)]
          simp only [Category.assoc] }
  let H2_std : SimplexCategory.sd.{u} ⟶
      SSet.stdSimplex.{u} ⋙ (pathFunctor.{u} ⋙ freeArrowCylinderFunctor.{u}) :=
    { app n := freeArrowCylinderMaxLeft
        (SSet.stdSimplex.sdIso.{u}.inv.app n ≫ β.app (SSet.stdSimplex.obj n))
        (SSet.stdSimplex.sdIso.{u}.inv.app n ≫ α.app (SSet.stdSimplex.obj n))
      naturality m n φ := by
        refine freeArrowCylinderMaxLeft_natural (SimplexCategory.sd.map φ) φ _ _ _ _ ?_ ?_
        · rw [← Category.assoc, SSet.stdSimplex.sdIso.{u}.inv.naturality φ, Category.assoc]
          dsimp only [Functor.comp_map]
          rw [β.naturality (SSet.stdSimplex.map φ)]
          simp only [Category.assoc]
        · rw [← Category.assoc, SSet.stdSimplex.sdIso.{u}.inv.naturality φ, Category.assoc]
          dsimp only [Functor.comp_map]
          rw [α.naturality (SSet.stdSimplex.map φ)]
          simp only [Category.assoc] }
  let K1 : SSet.sd.{u} ⟶ pathFunctor.{u} ⋙ freeArrowCylinderFunctor.{u} :=
    SSet.sd.descOfIsLeftKanExtension SSet.stdSimplex.sdIso.{u}.inv
      (pathFunctor.{u} ⋙ freeArrowCylinderFunctor.{u}) H1_std
  let K2 : SSet.sd.{u} ⟶ pathFunctor.{u} ⋙ freeArrowCylinderFunctor.{u} :=
    SSet.sd.descOfIsLeftKanExtension SSet.stdSimplex.sdIso.{u}.inv
      (pathFunctor.{u} ⋙ freeArrowCylinderFunctor.{u}) H2_std
  have hK1_ev0 : K1 ≫ Functor.whiskerRight (pathEv 0) freeArrowCylinderFunctor.{u} = α := by
    apply Functor.hom_ext_of_isLeftKanExtension SSet.sd.{u} SSet.stdSimplex.sdIso.{u}.inv
    apply NatTrans.ext; funext n
    change SSet.stdSimplex.sdIso.{u}.inv.app n ≫
        K1.app (SSet.stdSimplex.obj n) ≫
        freeArrowCylinderFunctor.map ((pathEv 0).app (SSet.stdSimplex.obj n)) =
      SSet.stdSimplex.sdIso.{u}.inv.app n ≫ α.app (SSet.stdSimplex.obj n)
    rw [← Category.assoc]
    have hdesc : SSet.stdSimplex.sdIso.{u}.inv.app n ≫ K1.app (SSet.stdSimplex.obj n) =
        H1_std.app n := by simp [K1]
    rw [hdesc]
    exact freeArrowCylinderMaxLeft_ev0 _ _
  have hK2_ev0 : K2 ≫ Functor.whiskerRight (pathEv 0) freeArrowCylinderFunctor.{u} = β := by
    apply Functor.hom_ext_of_isLeftKanExtension SSet.sd.{u} SSet.stdSimplex.sdIso.{u}.inv
    apply NatTrans.ext; funext n
    change SSet.stdSimplex.sdIso.{u}.inv.app n ≫
        K2.app (SSet.stdSimplex.obj n) ≫
        freeArrowCylinderFunctor.map ((pathEv 0).app (SSet.stdSimplex.obj n)) =
      SSet.stdSimplex.sdIso.{u}.inv.app n ≫ β.app (SSet.stdSimplex.obj n)
    rw [← Category.assoc]
    have hdesc : SSet.stdSimplex.sdIso.{u}.inv.app n ≫ K2.app (SSet.stdSimplex.obj n) =
        H2_std.app n := by simp [K2]
    rw [hdesc]
    exact freeArrowCylinderMaxLeft_ev0 _ _
  have hK12_ev1 : K1 ≫ Functor.whiskerRight (pathEv 1) freeArrowCylinderFunctor.{u} =
      K2 ≫ Functor.whiskerRight (pathEv 1) freeArrowCylinderFunctor.{u} := by
    apply Functor.hom_ext_of_isLeftKanExtension SSet.sd.{u} SSet.stdSimplex.sdIso.{u}.inv
    apply NatTrans.ext; funext n
    change SSet.stdSimplex.sdIso.{u}.inv.app n ≫
        K1.app (SSet.stdSimplex.obj n) ≫
        freeArrowCylinderFunctor.map ((pathEv 1).app (SSet.stdSimplex.obj n)) =
      SSet.stdSimplex.sdIso.{u}.inv.app n ≫
        K2.app (SSet.stdSimplex.obj n) ≫
        freeArrowCylinderFunctor.map ((pathEv 1).app (SSet.stdSimplex.obj n))
    rw [← Category.assoc, ← Category.assoc]
    have hdesc1 : SSet.stdSimplex.sdIso.{u}.inv.app n ≫ K1.app (SSet.stdSimplex.obj n) =
        H1_std.app n := by simp [K1]
    have hdesc2 : SSet.stdSimplex.sdIso.{u}.inv.app n ≫ K2.app (SSet.stdSimplex.obj n) =
        H2_std.app n := by simp [K2]
    rw [hdesc1, hdesc2]
    exact freeArrowCylinderMaxLeft_ev1_comm _ _
  have hev := toKanHomotopyCategory_map_freeArrowCylinder_pathEv_eq S
  calc
    toKanHomotopyCategory.map (α.app S)
      = toKanHomotopyCategory.map (K1.app S ≫ freeArrowCylinderFunctor.map ((pathEv 0).app S)) := by
          rw [← NatTrans.congr_app hK1_ev0 S]; rfl
    _ = toKanHomotopyCategory.map (K1.app S) ≫
          toKanHomotopyCategory.map (freeArrowCylinderFunctor.map ((pathEv 0).app S)) :=
          Functor.map_comp _ _ _
    _ = toKanHomotopyCategory.map (K1.app S) ≫
          toKanHomotopyCategory.map (freeArrowCylinderFunctor.map ((pathEv 1).app S)) := by
          rw [hev]
    _ = toKanHomotopyCategory.map (K1.app S ≫ freeArrowCylinderFunctor.map ((pathEv 1).app S)) :=
          (Functor.map_comp _ _ _).symm
    _ = toKanHomotopyCategory.map (K2.app S ≫ freeArrowCylinderFunctor.map ((pathEv 1).app S)) := by
          have h := NatTrans.congr_app hK12_ev1 S
          exact congrArg toKanHomotopyCategory.map h
    _ = toKanHomotopyCategory.map (K2.app S) ≫
          toKanHomotopyCategory.map (freeArrowCylinderFunctor.map ((pathEv 1).app S)) :=
          Functor.map_comp _ _ _
    _ = toKanHomotopyCategory.map (K2.app S) ≫
          toKanHomotopyCategory.map (freeArrowCylinderFunctor.map ((pathEv 0).app S)) := by
          rw [hev]
    _ = toKanHomotopyCategory.map (K2.app S ≫ freeArrowCylinderFunctor.map ((pathEv 0).app S)) :=
          (Functor.map_comp _ _ _).symm
    _ = toKanHomotopyCategory.map (β.app S) := by
          rw [← NatTrans.congr_app hK2_ev0 S]; rfl

end FreeArrowMaxHomotopy

/-! ### 3. General quasicategory compatibility and HTT 4.1.1.6 agreement -/

section GeneralCompatibility

/-- `sdOpNatIso` is an involution up to `SSet.opFunctorCompOpFunctorIso`. -/
private theorem sdOpNatIso_invol (X : SSet.{u}) :
    sdOpNatIso.{u}.hom.app X ≫ sdOpNatIso.{u}.hom.app X.op =
      SSet.sd.{u}.map (SSet.opFunctorCompOpFunctorIso.inv.app X) := by
  have hnat : sdOpNatIso.{u}.hom ≫ Functor.whiskerLeft SSet.opFunctor.{u} sdOpNatIso.{u}.hom =
      Functor.whiskerRight SSet.opFunctorCompOpFunctorIso.inv SSet.sd.{u} := by
    apply Functor.hom_ext_of_isLeftKanExtension SSet.sd.{u} SSet.stdSimplex.sdIso.{u}.inv
    apply NatTrans.ext; funext n
    have h1 : ∀ m : SimplexCategory,
        SSet.stdSimplex.sdIso.{u}.inv.app m ≫ sdOpNatIso.{u}.hom.app (SSet.stdSimplex.obj m) =
        sdRevNatIso.{u}.inv.app m ≫ sdOpStdIso.{u}.inv.app m := by
      intro m
      dsimp only [sdOpNatIso]
      rw [Functor.leftKanExtensionUniqueOfIso_hom]
      exact NatTrans.congr_app (Functor.descOfIsLeftKanExtension_fac SSet.sd.{u}
        SSet.stdSimplex.sdIso.{u}.inv (SSet.opFunctor.{u} ⋙ SSet.sd.{u})
        (sdRevNatIso.{u}.symm.hom ≫ sdOpStdIso.{u}.inv)) m
    have h2 : ∀ m : SimplexCategory, sdOpStdIso.{u}.inv.app m =
        SSet.stdSimplex.sdIso.{u}.inv.app (SimplexCategory.rev.obj m) ≫
          SSet.sd.{u}.map (SSet.stdSimplex.opIso m).inv := by
      intro m
      dsimp only [sdOpStdIso, NativeCoherentOpposite.simplexOppositeIso]
      simp [Category.assoc]
    change SSet.stdSimplex.sdIso.{u}.inv.app n ≫
        (sdOpNatIso.{u}.hom.app (SSet.stdSimplex.obj n) ≫
          sdOpNatIso.{u}.hom.app (SSet.stdSimplex.obj n).op) =
      SSet.stdSimplex.sdIso.{u}.inv.app n ≫
        SSet.sd.{u}.map (SSet.opFunctorCompOpFunctorIso.inv.app (SSet.stdSimplex.obj n))
    rw [← Category.assoc, h1 n, h2 n, Category.assoc, Category.assoc,
      sdOpNatIso.{u}.hom.naturality (SSet.stdSimplex.opIso n).inv]
    dsimp only [Functor.comp_map]
    change sdRevNatIso.{u}.inv.app n ≫
        (SSet.stdSimplex.sdIso.{u}.inv.app n ≫ sdOpNatIso.{u}.hom.app (SSet.stdSimplex.obj n)) ≫
        SSet.sd.{u}.map (SSet.opFunctor.map (SSet.stdSimplex.opIso n).inv) = _
    rw [h1 n, h2 n]
    simp only [Category.assoc]
    have hrev_inv : sdRevNatIso.{u}.inv.app n ≫ sdRevNatIso.{u}.inv.app n =
        𝟙 (SimplexCategory.sd.{u}.obj n) := by
      change (sdRevNatIso.{u}.hom.app n ≫ sdRevNatIso.{u}.inv.app n) = _
      exact (sdRevNatIso.{u}.app n).hom_inv_id
    rw [← Category.assoc (sdRevNatIso.{u}.inv.app n), hrev_inv, Category.id_comp,
      ← SSet.sd.{u}.map_comp]
    congr 1
    apply congrArg SSet.sd.{u}.map
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro α
    apply SSet.opObjEquiv.injective; apply SSet.opObjEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    change (((SSet.stdSimplex.objEquiv α).toOrderHom i.rev.rev).rev.rev : ℕ) = _
    simp only [Fin.rev_rev]
    rfl
  exact NatTrans.congr_app hnat X

/-- The general four-arrow isomorphism is natural in maps of quasicategories `f : D ⟶ D'`. -/
private theorem rightToLeftFourArrowIso_naturality {D D' : SSet.{u}}
    [D.Quasicategory] [D'.Quasicategory] (f : D ⟶ D') (x y : D _⦋0⦌) :
    let x' := f.app (op ⦋0⦌) x
    let y' := f.app (op ⦋0⦌) y
    classOf (X := ⟨rightMappingSpace x y, rightMappingSpace_kanComplex x y⟩)
        (Y := ⟨rightMappingSpace x' y', rightMappingSpace_kanComplex x' y'⟩)
        (rightMappingSpaceMap f x y) ≫ (rightToLeftFourArrowIso x' y').hom =
      (rightToLeftFourArrowIso x y).hom ≫
        classOf (X := ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩)
          (Y := ⟨leftMappingSpace x' y', leftMappingSpace_kanComplex x' y'⟩)
          (leftMappingSpaceMap f x y) := by
  intro x' y'
  have : D.op.Quasicategory := quasicategory_op
  have : D'.op.Quasicategory := quasicategory_op
  let R1 : KanHomotopyCategory.{u} := ⟨rightMappingSpace x y, rightMappingSpace_kanComplex x y⟩
  let R2 : KanHomotopyCategory.{u} := ⟨rightMappingSpace x' y', rightMappingSpace_kanComplex x' y'⟩
  let L1 : KanHomotopyCategory.{u} := ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩
  let L2 : KanHomotopyCategory.{u} := ⟨leftMappingSpace x' y', leftMappingSpace_kanComplex x' y'⟩
  have ha3_nat : SSet.sd.{u}.map (leftMappingSpaceMap f x y) ≫ rightToLeftArrow3 x' y' =
      rightToLeftArrow3 x y ≫ realizedHomMap R vv f (x := x) (y := y) rfl rfl := by
    dsimp only [rightToLeftArrow3]
    rw [← Category.assoc, sdOpNatIso.{u}.hom.naturality (leftMappingSpaceMap f x y), Category.assoc]
    dsimp only [Functor.comp_map]
    rw [← Category.assoc (SSet.sd.{u}.map _),
      sdToRightMappingRealization.{u}.naturality (SSet.opFunctor.map (leftMappingSpaceMap f x y))]
    simp only [Category.assoc]
    congr 2
    have hlop : SSet.opFunctor.map (leftMappingSpaceMap f x y) ≫
        (leftMappingSpaceOpRightIso x' y').hom =
        (leftMappingSpaceOpRightIso x y).hom ≫
          rightMappingSpaceMap (SSet.opFunctor.map f)
            (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) := by
      dsimp only [leftMappingSpaceOpRightIso, Iso.trans_hom, Iso.symm_hom]
      rw [← Category.assoc, leftMappingSpaceOpIso_naturality, Category.assoc, Category.assoc]
      congr 1
      apply (cancel_mono (rightMappingSpaceIso
        (SSet.opObjEquiv.symm y') (SSet.opObjEquiv.symm x')).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      have h := rightMappingSpaceIso_naturality (SSet.opFunctor.map f)
        (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)
      erw [h]
      rw [Iso.inv_hom_id_assoc]
    rw [← Category.assoc (rightMappingRealization.{u}.map _), ← Functor.map_comp, hlop,
      Functor.map_comp, Category.assoc]
    congr 1
    rw [← Category.assoc]
    change (rightMappingRealization.{u}.map
        (rightMappingSpaceMap (SSet.opFunctor.map f) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) ≫
      rightMappingComparison ((SSet.opFunctor.map f).app (op ⦋0⦌) (SSet.opObjEquiv.symm y))
        ((SSet.opFunctor.map f).app (op ⦋0⦌) (SSet.opObjEquiv.symm x))) ≫ _ = _
    rw [rightMappingComparison_naturality (SSet.opFunctor.map f)
        (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x),
      Category.assoc, coherentRealizationOpHomIso_natural f x y]
  have : IsIso (toKanHomotopyCategory.map
      (coherentRightMappingProjection.{u}.app (rightMappingSpace x y))) :=
    isIso_map_coherentRightMappingProjection _
  have : IsIso (toKanHomotopyCategory.map
      (coherentRightMappingProjection.{u}.app (rightMappingSpace x' y'))) :=
    isIso_map_coherentRightMappingProjection _
  have : IsIso (toKanHomotopyCategory.map (rightMappingComparison x y)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (forall_simplicialGeometricWeakEquivalences_rightMappingComparison D x y)
  have : IsIso (toKanHomotopyCategory.map (rightMappingComparison x' y')) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (forall_simplicialGeometricWeakEquivalences_rightMappingComparison D' x' y')
  have hiso3 : ∀ {X : SSet.{u}} [X.Quasicategory] (a b : X _⦋0⦌),
      IsIso (toKanHomotopyCategory.map (rightToLeftArrow3 a b)) := by
    intro X _ a b
    have : X.op.Quasicategory := quasicategory_op
    dsimp only [rightToLeftArrow3]
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    have : IsIso (toKanHomotopyCategory.map
        (sdToRightMappingRealization.{u}.app (leftMappingSpace a b).op)) :=
      isIso_toKanHomotopyCategory_map_sdToRightMappingRealization (leftMappingSpace a b).op
    have : IsIso (toKanHomotopyCategory.map
        (rightMappingComparison (SSet.opObjEquiv.symm b) (SSet.opObjEquiv.symm a))) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (forall_simplicialGeometricWeakEquivalences_rightMappingComparison X.op _ _)
    infer_instance
  have : IsIso (toKanHomotopyCategory.map (rightToLeftArrow3 x y)) := hiso3 x y
  have : IsIso (toKanHomotopyCategory.map (rightToLeftArrow3 x' y')) := hiso3 x' y'
  have : IsIso (toKanHomotopyCategory.map (sdLastVertex.{u}.app (leftMappingSpace x y))) :=
    isIso_toKanHomotopyCategory_map_sdLastVertex _
  have : IsIso (toKanHomotopyCategory.map (sdLastVertex.{u}.app (leftMappingSpace x' y'))) :=
    isIso_toKanHomotopyCategory_map_sdLastVertex _
  apply (cancel_mono (kanObjUnitIso L2).hom).1
  rw [rightToLeftFourArrowIso_hom, rightToLeftFourArrowIso_hom]
  dsimp only [R1, R2, L1, L2]
  simp only [Category.assoc]
  rw [kanObjUnitIso_naturality (X := L1) (Y := L2) (leftMappingSpaceMap f x y)]
  dsimp only [L1, L2]
  rw [Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
    reassoc_of% (kanObjUnitIso_naturality (X := R1) (Y := R2) (rightMappingSpaceMap f x y))]
  congr 1
  have h1 : toKanHomotopyCategory.map (rightMappingSpaceMap f x y) ≫
      inv (toKanHomotopyCategory.map (coherentRightMappingProjection.{u}.app (rightMappingSpace x' y'))) =
      inv (toKanHomotopyCategory.map (coherentRightMappingProjection.{u}.app (rightMappingSpace x y))) ≫
      toKanHomotopyCategory.map (rightMappingRealization.{u}.map (rightMappingSpaceMap f x y)) := by
    apply (cancel_epi (toKanHomotopyCategory.map
      (coherentRightMappingProjection.{u}.app (rightMappingSpace x y)))).1
    apply (cancel_mono (toKanHomotopyCategory.map
      (coherentRightMappingProjection.{u}.app (rightMappingSpace x' y')))).1
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.hom_inv_id_assoc,
      ← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map
      (coherentRightMappingProjection.{u}.naturality (rightMappingSpaceMap f x y)).symm
  have h2 : toKanHomotopyCategory.map (rightMappingRealization.{u}.map (rightMappingSpaceMap f x y)) ≫
      toKanHomotopyCategory.map (rightMappingComparison x' y') =
      toKanHomotopyCategory.map (rightMappingComparison x y) ≫
      toKanHomotopyCategory.map (realizedHomMap R vv f (x := x) (y := y) rfl rfl) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map (rightMappingComparison_naturality f x y)
  have h3 : toKanHomotopyCategory.map (realizedHomMap R vv f (x := x) (y := y) rfl rfl) ≫
      inv (toKanHomotopyCategory.map (rightToLeftArrow3 x' y')) =
      inv (toKanHomotopyCategory.map (rightToLeftArrow3 x y)) ≫
      toKanHomotopyCategory.map (SSet.sd.{u}.map (leftMappingSpaceMap f x y)) := by
    apply (cancel_epi (toKanHomotopyCategory.map (rightToLeftArrow3 x y))).1
    apply (cancel_mono (toKanHomotopyCategory.map (rightToLeftArrow3 x' y'))).1
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.hom_inv_id_assoc,
      ← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map ha3_nat.symm
  have h4 : toKanHomotopyCategory.map (SSet.sd.{u}.map (leftMappingSpaceMap f x y)) ≫
      toKanHomotopyCategory.map (sdLastVertex.{u}.app (leftMappingSpace x' y')) =
      toKanHomotopyCategory.map (sdLastVertex.{u}.app (leftMappingSpace x y)) ≫
      toKanHomotopyCategory.map (leftMappingSpaceMap f x y) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map
      (sdLastVertex.{u}.naturality (leftMappingSpaceMap f x y))
  rw [← Category.assoc _ (inv (toKanHomotopyCategory.map (coherentRightMappingProjection.{u}.app _))),
    h1, Category.assoc, ← Category.assoc _ (toKanHomotopyCategory.map (rightMappingComparison x' y')),
    h2, Category.assoc, ← Category.assoc _ (inv (toKanHomotopyCategory.map (rightToLeftArrow3 x' y'))),
    h3, Category.assoc, h4]

/-- The cylinder zigzag `rightLeftMappingIsoBook` is natural in maps of quasicategories. -/
private theorem rightLeftMappingIsoBook_naturality {D D' : SSet.{u}}
    [D.Quasicategory] [D'.Quasicategory] (f : D ⟶ D') (x y : D _⦋0⦌) :
    let x' := f.app (op ⦋0⦌) x
    let y' := f.app (op ⦋0⦌) y
    classOf (X := ⟨rightMappingSpace x y, rightMappingSpace_kanComplex x y⟩)
        (Y := ⟨rightMappingSpace x' y', rightMappingSpace_kanComplex x' y'⟩)
        (rightMappingSpaceMap f x y) ≫ (rightLeftMappingIsoBook x' y').hom =
      (rightLeftMappingIsoBook x y).hom ≫
        classOf (X := ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩)
          (Y := ⟨leftMappingSpace x' y', leftMappingSpace_kanComplex x' y'⟩)
          (leftMappingSpaceMap f x y) := by
  intro x' y'
  let R1 : KanHomotopyCategory.{u} := ⟨rightMappingSpace x y, rightMappingSpace_kanComplex x y⟩
  let R2 : KanHomotopyCategory.{u} := ⟨rightMappingSpace x' y', rightMappingSpace_kanComplex x' y'⟩
  let L1 : KanHomotopyCategory.{u} := ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩
  let L2 : KanHomotopyCategory.{u} := ⟨leftMappingSpace x' y', leftMappingSpace_kanComplex x' y'⟩
  let H1 : KanHomotopyCategory.{u} := ⟨cylinderMappingFiber x y, cylinderMappingFiber_kanComplex x y⟩
  let H2 : KanHomotopyCategory.{u} := ⟨cylinderMappingFiber x' y', cylinderMappingFiber_kanComplex x' y'⟩
  have hRL1 := hasSimplicialHomotopyInverse_mappingSpaceCylinderInclusions x y
  have hRL2 := hasSimplicialHomotopyInverse_mappingSpaceCylinderInclusions x' y'
  have : IsIso (classOf (X := L1) (Y := H1) (leftMappingSpaceToCylinderFiber x y)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hRL1.2
  have : IsIso (classOf (X := L2) (Y := H2) (leftMappingSpaceToCylinderFiber x' y')) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hRL2.2
  apply (cancel_mono (classOf (X := L2) (Y := H2) (leftMappingSpaceToCylinderFiber x' y'))).1
  rw [rightLeftMappingIsoBook_hom, rightLeftMappingIsoBook_hom]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [← classOf_comp (Y := L2), ← leftMappingSpaceToCylinderFiber_naturality f x y,
    classOf_comp (Y := H1), IsIso.inv_hom_id_assoc,
    ← classOf_comp (Y := H1), ← classOf_comp (Y := R2),
    rightMappingSpaceCylinderInclusion_naturality f x y]

/-- For `D = N([1]_S)` with `[S.KanComplex]`, `rightToLeftFourArrowIso = rightLeftMappingIsoBook`,
proved by comparing the two natural transformations `M₁, M₂ : SSet.sd.{u} ⟶ freeArrowCylinderFunctor.{u}`
via `toKanHomotopyCategory_map_eq_of_natTrans_sd_freeArrowCylinder`. -/
private theorem rightToLeftFourArrowIso_eq_rightLeftMappingIsoBook_freeArrow
    (S : SSet.{u}) [S.KanComplex] :
    letI : ((N).obj (freeArrow.obj S)).Quasicategory := freeArrowNerve_quasicategory S
    rightToLeftFourArrowIso (freeArrowV0 S) (freeArrowV1 S) =
      rightLeftMappingIsoBook (freeArrowV0 S) (freeArrowV1 S) := by
  let : ((N).obj (freeArrow.obj S)).Quasicategory := freeArrowNerve_quasicategory S
  let : (((N).obj (freeArrow.obj S)).op).Quasicategory := quasicategory_op
  -- Construct `jIso A : (leftMappingSpace (freeArrowV0 A) (freeArrowV1 A)).op ≅ Q.obj A`
  let jIso (A : SSet.{u}) :
      (leftMappingSpace (freeArrowV0 A) (freeArrowV1 A)).op ≅ (Q).obj A :=
    let E := freeArrow.obj A
    let x := freeArrowV0 A
    let y := freeArrowV1 A
    let xOp := (simplicialNerveOpHom E).app (op ⦋0⦌) (SSet.opObjEquiv.symm y)
    let yOp := (simplicialNerveOpHom E).app (op ⦋0⦌) (SSet.opObjEquiv.symm x)
    let eOp : ((N).obj E).op ≅ (N).obj ((opSCat).obj E) := simplicialNerveOpIso.app E
    let i1 : (leftMappingSpace x y).op ≅
        rightMappingSpace (C := ((N).obj E).op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) :=
      leftMappingSpaceOpRightIso x y
    let i2 : rightMappingSpace (C := ((N).obj E).op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) ≅
        rightMappingSpace (C := (N).obj ((opSCat).obj E)) xOp yOp :=
      rightMappingSpaceIsoOfIso eOp rfl rfl
    let i3 : rightMappingSpace (C := (N).obj ((opSCat).obj E)) xOp yOp ≅
        (Q).obj (coherentNerveVertexEquiv ((opSCat).obj E) xOp ⟶[SSet.{u}]
          coherentNerveVertexEquiv ((opSCat).obj E) yOp) :=
      coherentNerveRightMappingIso xOp yOp
    let hxOp : coherentNerveVertexEquiv ((opSCat).obj E) xOp =
        Opposite.op (SimplicialWalkingArrow.target A) := by
      rw [simplicialNerveOpHom_vertex E y]
      exact congrArg Opposite.op (Equiv.apply_symm_apply _ _)
    let hyOp : coherentNerveVertexEquiv ((opSCat).obj E) yOp =
        Opposite.op (SimplicialWalkingArrow.source A) := by
      rw [simplicialNerveOpHom_vertex E x]
      exact congrArg Opposite.op (Equiv.apply_symm_apply _ _)
    let i4 : (Q).obj (coherentNerveVertexEquiv ((opSCat).obj E) xOp ⟶[SSet.{u}]
          coherentNerveVertexEquiv ((opSCat).obj E) yOp) ≅ (Q).obj A :=
      (Q).mapIso (eqToIso (by rw [hxOp, hyOp]; rfl))
    i1 ≪≫ i2 ≪≫ i3 ≪≫ i4
  -- Naturality of `jIso A` in `f : A ⟶ B`
  have hjIso_nat : ∀ {A B : SSet.{u}} (f : A ⟶ B),
      SSet.opFunctor.map (leftMappingSpaceMap ((N).map (freeArrow.map f))
          (freeArrowV0 A) (freeArrowV1 A) ≫
          eqToHom (by rw [freeArrowNerve_map_v0 f, freeArrowNerve_map_v1 f])) ≫
        (jIso B).hom =
      (jIso A).hom ≫ (Q).map f := by
    intro A B f
    let F := freeArrow.map f
    let NF := (N).map F
    have hnf_op : SSet.opFunctor.map NF ≫ simplicialNerveOpHom (freeArrow.obj B) =
        simplicialNerveOpHom (freeArrow.obj A) ≫ (N).map ((opSCat).map F) :=
      simplicialNerveOpHom_naturality F
    -- Step-by-step naturality across the 4 components of `jIso`
    dsimp only [jIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
    have h1 : SSet.opFunctor.map (leftMappingSpaceMap NF (freeArrowV0 A) (freeArrowV1 A) ≫
          eqToHom (by rw [freeArrowNerve_map_v0 f, freeArrowNerve_map_v1 f])) ≫
        (leftMappingSpaceOpRightIso (freeArrowV0 B) (freeArrowV1 B)).hom =
        (leftMappingSpaceOpRightIso (freeArrowV0 A) (freeArrowV1 A)).hom ≫
          rightMappingSpaceMap (SSet.opFunctor.map NF)
            (SSet.opObjEquiv.symm (freeArrowV1 A)) (SSet.opObjEquiv.symm (freeArrowV0 A)) ≫
          eqToHom (by
            change rightMappingSpace
                (SSet.opObjEquiv.symm (NF.app (op ⦋0⦌) (freeArrowV1 A)))
                (SSet.opObjEquiv.symm (NF.app (op ⦋0⦌) (freeArrowV0 A))) = _
            rw [freeArrowNerve_map_v1 f, freeArrowNerve_map_v0 f]) := by
      have htr : ∀ {X : SSet.{u}} {a a' b b' : X _⦋0⦌} (ha : a = a') (hb : b = b'),
          SSet.opFunctor.map (eqToHom (by rw [ha, hb]) :
              leftMappingSpace a b ⟶ leftMappingSpace a' b') ≫
            (leftMappingSpaceOpRightIso a' b').hom =
          (leftMappingSpaceOpRightIso a b).hom ≫
            eqToHom (by rw [ha, hb]) := by
        intro X a a' b b' ha hb; subst ha; subst hb; simp
      rw [Functor.map_comp, Category.assoc, htr (freeArrowNerve_map_v0 f) (freeArrowNerve_map_v1 f)]
      rw [← Category.assoc]
      have hlop : SSet.opFunctor.map (leftMappingSpaceMap NF (freeArrowV0 A) (freeArrowV1 A)) ≫
          (leftMappingSpaceOpRightIso _ _).hom =
          (leftMappingSpaceOpRightIso (freeArrowV0 A) (freeArrowV1 A)).hom ≫
            rightMappingSpaceMap (SSet.opFunctor.map NF)
              (SSet.opObjEquiv.symm (freeArrowV1 A)) (SSet.opObjEquiv.symm (freeArrowV0 A)) := by
        dsimp only [leftMappingSpaceOpRightIso, Iso.trans_hom, Iso.symm_hom]
        rw [← Category.assoc, leftMappingSpaceOpIso_naturality, Category.assoc, Category.assoc]
        congr 1
        apply (cancel_mono (rightMappingSpaceIso _ _).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
        have h := rightMappingSpaceIso_naturality (SSet.opFunctor.map NF)
          (SSet.opObjEquiv.symm (freeArrowV1 A)) (SSet.opObjEquiv.symm (freeArrowV0 A))
        erw [h]
        rw [Iso.inv_hom_id_assoc]
      rw [hlop, Category.assoc]
    simp only [Category.assoc]
    rw [← Category.assoc _ (leftMappingSpaceOpRightIso _ _).hom, h1]
    simp only [Category.assoc]
    congr 1
    have hv1 : (SSet.opFunctor.map NF).app (op ⦋0⦌) (SSet.opObjEquiv.symm (freeArrowV1 A)) =
        SSet.opObjEquiv.symm (freeArrowV1 B) := congrArg SSet.opObjEquiv.symm (freeArrowNerve_map_v1 f)
    have hv0 : (SSet.opFunctor.map NF).app (op ⦋0⦌) (SSet.opObjEquiv.symm (freeArrowV0 A)) =
        SSet.opObjEquiv.symm (freeArrowV0 B) := congrArg SSet.opObjEquiv.symm (freeArrowNerve_map_v0 f)
    have hgx : ((N).map ((opSCat).map F)).app (op ⦋0⦌)
        ((simplicialNerveOpHom (freeArrow.obj A)).app (op ⦋0⦌) (SSet.opObjEquiv.symm (freeArrowV1 A))) =
        (simplicialNerveOpHom (freeArrow.obj B)).app (op ⦋0⦌) (SSet.opObjEquiv.symm (freeArrowV1 B)) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hnf_op (op ⦋0⦌))
        (SSet.opObjEquiv.symm (freeArrowV1 A))
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact h.symm.trans (congrArg ((simplicialNerveOpHom (freeArrow.obj B)).app (op ⦋0⦌)) hv1)
    have hgy : ((N).map ((opSCat).map F)).app (op ⦋0⦌)
        ((simplicialNerveOpHom (freeArrow.obj A)).app (op ⦋0⦌) (SSet.opObjEquiv.symm (freeArrowV0 A))) =
        (simplicialNerveOpHom (freeArrow.obj B)).app (op ⦋0⦌) (SSet.opObjEquiv.symm (freeArrowV0 B)) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hnf_op (op ⦋0⦌))
        (SSet.opObjEquiv.symm (freeArrowV0 A))
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact h.symm.trans (congrArg ((simplicialNerveOpHom (freeArrow.obj B)).app (op ⦋0⦌)) hv0)
    have h2 := rightMappingSpaceIsoOfIso_naturality
      (simplicialNerveOpIso.app (freeArrow.obj A))
      (simplicialNerveOpIso.app (freeArrow.obj B))
      (SSet.opFunctor.map NF) ((N).map ((opSCat).map F)) hnf_op rfl rfl rfl rfl hv1 hv0 hgx hgy
    rw [← Category.assoc (eqToHom _), ← Category.assoc (rightMappingSpaceMap _ _ _),
      h2]
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc (eqToHom _),
      rawIso_transport hgx hgy, Category.assoc,
      ← Category.assoc (rightMappingSpaceMap _ _ _)]
    have hnat_c := coherentNerveRightMappingIso_naturality
      (x := (simplicialNerveOpHom (freeArrow.obj A)).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (freeArrowV1 A)))
      (y := (simplicialNerveOpHom (freeArrow.obj A)).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (freeArrowV0 A)))
      ((opSCat).map F)
    change (rightMappingSpaceMap ((N).map ((opSCat).map F))
        ((simplicialNerveOpHom (freeArrow.obj A)).app (op ⦋0⦌) (SSet.opObjEquiv.symm (freeArrowV1 A)))
        ((simplicialNerveOpHom (freeArrow.obj A)).app (op ⦋0⦌) (SSet.opObjEquiv.symm (freeArrowV0 A))) ≫ _) ≫ _ = _
    rw [hnat_c, Category.assoc, ← (Q).map_comp, ← (Q).map_comp, ← (Q).map_comp]
    congr 1
    apply congrArg (Q).map
    rw [eqToHom_trans]
    have hsrc := freeArrow_map_source f
    have htgt := freeArrow_map_target f
    have hhtr := homMap_transport ((opSCat).map F)
      (hx := (by rw [simplicialNerveOpHom_vertex, Equiv.apply_symm_apply] :
        coherentNerveVertexEquiv ((opSCat).obj (freeArrow.obj A))
          ((simplicialNerveOpHom (freeArrow.obj A)).app (op ⦋0⦌) (SSet.opObjEquiv.symm (freeArrowV1 A))) =
          Opposite.op (SimplicialWalkingArrow.target A)))
      (hy := (by rw [simplicialNerveOpHom_vertex, Equiv.apply_symm_apply] :
        coherentNerveVertexEquiv ((opSCat).obj (freeArrow.obj A))
          ((simplicialNerveOpHom (freeArrow.obj A)).app (op ⦋0⦌) (SSet.opObjEquiv.symm (freeArrowV0 A))) =
          Opposite.op (SimplicialWalkingArrow.source A)))
      (coherentNerveVertexEquiv_naturality ((opSCat).map F) _).symm
      (coherentNerveVertexEquiv_naturality ((opSCat).map F) _).symm
    have hcomp_eq := congrArg (· ≫ (eqToHom (by
        change (F.obj (SimplicialWalkingArrow.source A) ⟶[SSet.{u}]
          F.obj (SimplicialWalkingArrow.target A)) = B
        rw [hsrc, htgt]; rfl) : _ ⟶ B)) hhtr
    simp only [Category.assoc, eqToHom_trans] at hcomp_eq
    exact hcomp_eq.trans (by
      refine congrArg (_ ≫ ·) ?_
      exact freeArrow_map_forward f)
  -- Build the two natural transformations `M₁, M₂ : SSet.sd.{u} ⟶ freeArrowCylinderFunctor.{u}`!
  let M1 : SSet.sd.{u} ⟶ freeArrowCylinderFunctor.{u} :=
    { app A := sdLastVertex.{u}.app A ≫
        coherentHomToRightMapping (C := freeArrow.obj A)
          (SimplicialWalkingArrow.source A) (SimplicialWalkingArrow.target A) ≫
        rightMappingSpaceCylinderInclusion (freeArrowV0 A) (freeArrowV1 A)
      naturality A B f := by
        rw [← Category.assoc, sdLastVertex.{u}.naturality f]
        dsimp only [Functor.id_map]
        simp only [Category.assoc]
        congr 1
        have hnat := coherentHomToRightMapping_naturality (freeArrow.map f)
          (SimplicialWalkingArrow.source A) (SimplicialWalkingArrow.target A)
        have hsrc := freeArrow_map_source f
        have htgt := freeArrow_map_target f
        have hfwd := freeArrow_map_forward f
        have hc_tr : ∀ {X : SmallSimplicialCategory.{u}} {a a' b b' : X} (ha : a = a') (hb : b = b'),
            (eqToHom (by rw [ha, hb]) : (a ⟶[SSet.{u}] b) ⟶ (a' ⟶[SSet.{u}] b')) ≫
              coherentHomToRightMapping a' b' =
            coherentHomToRightMapping a b ≫ eqToHom (by rw [ha, hb]) := by
          intro X a a' b b' ha hb; subst ha; subst hb; simp
        have hnr : namedRightMap (freeArrow.map f)
              (SimplicialWalkingArrow.source A) (SimplicialWalkingArrow.target A) ≫
            eqToHom (by rw [hsrc, htgt]) =
            rightMappingSpaceMap ((N).map (freeArrow.map f)) (freeArrowV0 A) (freeArrowV1 A) ≫
              eqToHom (by rw [freeArrowNerve_map_v0 f, freeArrowNerve_map_v1 f]) := by
          dsimp only [namedRightMap]; rw [Category.assoc, eqToHom_trans]
        have hsq1 : coherentHomToRightMapping (C := freeArrow.obj A)
              (SimplicialWalkingArrow.source A) (SimplicialWalkingArrow.target A) ≫
            rightMappingSpaceMap ((N).map (freeArrow.map f)) (freeArrowV0 A) (freeArrowV1 A) ≫
            eqToHom (by rw [freeArrowNerve_map_v0 f, freeArrowNerve_map_v1 f]) =
            f ≫ coherentHomToRightMapping (C := freeArrow.obj B)
              (SimplicialWalkingArrow.source B) (SimplicialWalkingArrow.target B) := by
          dsimp only [homMap] at hfwd
          rw [← hnr, ← Category.assoc, hnat, Category.assoc, ← hc_tr hsrc htgt, ← Category.assoc,
            hfwd]
        dsimp only [freeArrowCylinderFunctor]
        rw [← Category.assoc _ (cylinderMappingFiberMap _ _ _),
          rightMappingSpaceCylinderInclusion_naturality, Category.assoc,
          ← cylinderInclusion_transport (freeArrowNerve_map_v0 f) (freeArrowNerve_map_v1 f),
          ← Category.assoc (rightMappingSpaceMap _ _ _),
          ← Category.assoc (coherentHomToRightMapping _ _), hsq1,
          Category.assoc] }
  let gMap (A : SSet.{u}) : A.op ⟶ leftMappingSpace (freeArrowV0 A) (freeArrowV1 A) :=
    SSet.opFunctor.map ((qMate).app A ≫ (jIso A).inv) ≫ SSet.opFunctorCompOpFunctorIso.hom.app _
  have hgMap_nat : ∀ {A B : SSet.{u}} (f : A ⟶ B),
      SSet.opFunctor.map f ≫ gMap B =
        gMap A ≫ leftMappingSpaceMap ((N).map (freeArrow.map f)) (freeArrowV0 A) (freeArrowV1 A) ≫
          eqToHom (by rw [freeArrowNerve_map_v0 f, freeArrowNerve_map_v1 f]) := by
    intro A B f
    dsimp only [gMap]
    have hq := (qMate).naturality f
    dsimp only [Functor.id_map] at hq
    rw [← Category.assoc, ← SSet.opFunctor.map_comp, ← Category.assoc, hq]
    have hj_inv : (Q).map f ≫ (jIso B).inv =
        (jIso A).inv ≫ SSet.opFunctor.map
          (leftMappingSpaceMap ((N).map (freeArrow.map f)) (freeArrowV0 A) (freeArrowV1 A) ≫
            eqToHom (by rw [freeArrowNerve_map_v0 f, freeArrowNerve_map_v1 f])) := by
      apply (cancel_epi (jIso A).hom).1
      apply (cancel_mono (jIso B).hom).1
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
      exact (hjIso_nat f).symm
    have hop := SSet.opFunctorCompOpFunctorIso.hom.naturality
      (leftMappingSpaceMap ((N).map (freeArrow.map f)) (freeArrowV0 A) (freeArrowV1 A) ≫
        eqToHom (by rw [freeArrowNerve_map_v0 f, freeArrowNerve_map_v1 f]))
    dsimp only [Functor.comp_map, Functor.id_map] at hop
    rw [Category.assoc, hj_inv, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, Category.assoc,
      Category.assoc, hop, ← Category.assoc (SSet.opFunctor.map (jIso A).inv),
      ← Category.assoc (SSet.opFunctor.map ((qMate).app A)),
      ← Category.assoc (SSet.opFunctor.map ((qMate).app A)), ← SSet.opFunctor.map_comp]
  let M2 : SSet.sd.{u} ⟶ freeArrowCylinderFunctor.{u} :=
    { app A := sdOpNatIso.{u}.hom.app A ≫ SSet.sd.{u}.map (gMap A) ≫
        sdLastVertex.{u}.app (leftMappingSpace (freeArrowV0 A) (freeArrowV1 A)) ≫
        leftMappingSpaceToCylinderFiber (freeArrowV0 A) (freeArrowV1 A)
      naturality A B f := by
        rw [← Category.assoc, sdOpNatIso.{u}.hom.naturality f, Category.assoc]
        dsimp only [Functor.comp_map]
        rw [← Category.assoc (SSet.sd.{u}.map _), ← SSet.sd.{u}.map_comp, hgMap_nat f,
          SSet.sd.{u}.map_comp]
        simp only [Category.assoc]
        congr 2
        rw [← Category.assoc, sdLastVertex.{u}.naturality]
        dsimp only [Functor.id_map]
        simp only [Category.assoc]
        congr 1
        have hltr : ∀ {X : SSet.{u}} {a a' b b' : X _⦋0⦌} (ha : a = a') (hb : b = b'),
            (eqToHom (by rw [ha, hb]) : leftMappingSpace a b ⟶ leftMappingSpace a' b') ≫
              leftMappingSpaceToCylinderFiber a' b' =
            leftMappingSpaceToCylinderFiber a b ≫ eqToHom (by rw [ha, hb]) := by
          intro X a a' b b' ha hb; subst ha; subst hb; simp
        dsimp only [freeArrowCylinderFunctor]
        rw [hltr (freeArrowNerve_map_v0 f) (freeArrowNerve_map_v1 f),
          ← Category.assoc, ← leftMappingSpaceToCylinderFiber_naturality, Category.assoc] }
  -- Now compare `rightToLeftFourArrowIso` and `rightLeftMappingIsoBook` at `S` using `M1` and `M2`!
  let x := freeArrowV0 S
  let y := freeArrowV1 S
  let E := freeArrow.obj S
  let Robj : KanHomotopyCategory.{u} := ⟨rightMappingSpace x y, rightMappingSpace_kanComplex x y⟩
  let Lobj : KanHomotopyCategory.{u} := ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩
  let Hobj : KanHomotopyCategory.{u} := ⟨cylinderMappingFiber x y, cylinderMappingFiber_kanComplex x y⟩
  let ε : realizedHom R vv x y ⟶ S :=
    homMap (coherentRealizationAdjunction.counit.app E)
      (by rw [← coherentNerveVertexEquiv_apply, Equiv.apply_symm_apply])
      (by rw [← coherentNerveVertexEquiv_apply, Equiv.apply_symm_apply])
  have hε_eq : rightMappingComparison x y ≫ ε =
      rightMappingRealization.{u}.map (coherentNerveRightMappingIsoOfObjects
          (C := E) (SimplicialWalkingArrow.source S) (SimplicialWalkingArrow.target S)).hom ≫
        coherentRightMappingAdjunction.{u}.counit.app S := by
    rw [coherentNerveRightMappingIsoOfObjects_hom]
    have hxy : (coherentNerveVertexEquiv E x ⟶[SSet.{u}] coherentNerveVertexEquiv E y) = S := by
      dsimp only [E, x, y, freeArrowV0, freeArrowV1]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
    have hc : rightMappingRealization.{u}.map
        (coherentRightMappingAdjunction.{u}.homEquiv _ _
          (coherentNerveRightMappingComposite x y ≫ eqToHom hxy)) ≫
        coherentRightMappingAdjunction.{u}.counit.app S =
        coherentNerveRightMappingComposite x y ≫ eqToHom hxy :=
      rightMappingAdjunction_map_homEquiv_counit coherentRealizationObjectsIso.{u}
        (coherentNerveRightMappingComposite x y ≫ eqToHom hxy)
    change rightMappingComparison x y ≫ ε =
      rightMappingRealization.{u}.map
        (coherentRightMappingAdjunction.{u}.homEquiv _ _
          (coherentNerveRightMappingComposite x y ≫ eqToHom hxy)) ≫
        coherentRightMappingAdjunction.{u}.counit.app S
    rw [hc]
    dsimp only [coherentNerveRightMappingComposite, ε]
    rw [Category.assoc]
    congr 1
  have hε_iso : IsIso (toKanHomotopyCategory.map ε) := by
    have hcomp : IsIso (toKanHomotopyCategory.map (rightMappingComparison x y ≫ ε)) := by
      rw [hε_eq, Functor.map_comp]
      have : IsIso (toKanHomotopyCategory.map (coherentRightMappingAdjunction.{u}.counit.app S)) :=
        isIso_map_rightMappingRealizationCounit coherentRealizationObjectsIso.{u}
          coherentRealizationStdSimplexIso.{u} coherentRightMapping_preserves.{u} S
      infer_instance
    rw [Functor.map_comp] at hcomp
    have : IsIso (toKanHomotopyCategory.map (rightMappingComparison x y)) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (forall_simplicialGeometricWeakEquivalences_rightMappingComparison ((N).obj E) x y)
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map (rightMappingComparison x y)) _
  -- Check `M1` relation:
  have hM1_fac : sdToRightMappingRealization.{u}.app S ≫
      rightMappingRealization.{u}.map (coherentHomToRightMapping (C := E)
        (SimplicialWalkingArrow.source S) (SimplicialWalkingArrow.target S)) ≫
      rightMappingComparison x y ≫ ε = sdLastVertex.{u}.app S := by
    rw [hε_eq, ← Category.assoc (rightMappingRealization.{u}.map _), ← Functor.map_comp]
    dsimp only [coherentHomToRightMapping]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change sdToRightMappingRealization.{u}.app S ≫
      rightMappingRealization.{u}.map ((qMate).app S) ≫
        coherentRightMappingAdjunction.{u}.counit.app S = _
    rw [projectionMate_counit coherentRightMappingAdjunction.{u} coherentRightMappingProjection.{u} S]
    exact NatTrans.congr_app sdToRightMappingRealization_comp_projection.{u} S
  have hM1_proj : sdToRightMappingRealization.{u}.app S ≫
      rightMappingRealization.{u}.map (coherentHomToRightMapping (C := E)
        (SimplicialWalkingArrow.source S) (SimplicialWalkingArrow.target S)) ≫
      coherentRightMappingProjection.{u}.app (rightMappingSpace x y) ≫
      rightMappingSpaceCylinderInclusion x y = M1.app S := by
    dsimp only [M1]
    rw [← Category.assoc (rightMappingRealization.{u}.map _),
      coherentRightMappingProjection.{u}.naturality]
    dsimp only [Functor.id_map]
    have hsd : sdToRightMappingRealization.{u}.app S ≫
        coherentRightMappingProjection.{u}.app S = sdLastVertex.{u}.app S :=
      NatTrans.congr_app sdToRightMappingRealization_comp_projection.{u} S
    simp only [← Category.assoc]
    rw [hsd]
  -- Check `M2` relation: `rightToLeftArrow3 x y ≫ ε` factors through `jIso S` and `counit_Q(S)`!
  have ha3_ε : rightToLeftArrow3 x y ≫ ε =
      sdOpNatIso.{u}.hom.app (leftMappingSpace x y) ≫
        sdToRightMappingRealization.{u}.app (leftMappingSpace x y).op ≫
        rightMappingRealization.{u}.map (jIso S).hom ≫
        coherentRightMappingAdjunction.{u}.counit.app S := by
    dsimp only [rightToLeftArrow3, jIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
    simp only [Category.assoc, Functor.map_comp]
    congr 3
    have hcomp1 : (coherentRealizationOpHomIso x y).hom ≫ ε =
        realizedHomMap R vv (simplicialNerveOpHom E)
          (x := SSet.opObjEquiv.symm y) (y := SSet.opObjEquiv.symm x) rfl rfl ≫
        homMap (coherentRealizationAdjunction.counit.app ((opSCat).obj E))
          (by rw [← coherentNerveVertexEquiv_apply, simplicialNerveOpHom_vertex E y])
          (by rw [← coherentNerveVertexEquiv_apply, simplicialNerveOpHom_vertex E x]) ≫
        eqToHom (by
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl) := by
      have h := simplicialNerveOpHom_counit_homMap E x y
      have hxy : (coherentNerveVertexEquiv E x ⟶[SSet.{u}] coherentNerveVertexEquiv E y) = S := by
        dsimp only [E, x, y, freeArrowV0, freeArrowV1]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
      have h' := congrArg (· ≫ eqToHom hxy) h
      simp only [Category.assoc] at h'
      have hε_tr : ε = homMap (coherentRealizationAdjunction.counit.app E)
          (coherentNerveVertexEquiv_apply x).symm (coherentNerveVertexEquiv_apply y).symm ≫
          eqToHom hxy := by
        dsimp only [ε, homMap]
        rw [Category.assoc, eqToHom_trans]
      rw [hε_tr, ← h']
    rw [hcomp1, ← Category.assoc (rightMappingComparison _ _),
      ← rightMappingComparison_naturality (simplicialNerveOpHom E)
        (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x), Category.assoc]
    have hrm_eq : (rightMappingSpaceIsoOfIso (simplicialNerveOpIso.app E) rfl rfl).hom =
        rightMappingSpaceMap (simplicialNerveOpHom E)
          (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) := by
      dsimp only [rightMappingSpaceIsoOfIso, simplicialNerveOpIso, NatIso.ofComponents_hom_app,
        asIso_hom]
      simp
    rw [hrm_eq]
    congr 1
    rw [← Category.assoc (rightMappingRealization.{u}.map _), ← Functor.map_comp]
    have hxyOp : (coherentNerveVertexEquiv ((opSCat).obj E)
          ((simplicialNerveOpHom E).app (op ⦋0⦌) (SSet.opObjEquiv.symm y)) ⟶[SSet.{u}]
        coherentNerveVertexEquiv ((opSCat).obj E)
          ((simplicialNerveOpHom E).app (op ⦋0⦌) (SSet.opObjEquiv.symm x))) = S := by
      dsimp only [E, x, y, freeArrowV0, freeArrowV1]
      rw [simplicialNerveOpHom_vertex, simplicialNerveOpHom_vertex,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
    have hc : rightMappingRealization.{u}.map
        (coherentRightMappingAdjunction.{u}.homEquiv _ _
          (coherentNerveRightMappingComposite ((simplicialNerveOpHom E).app (op ⦋0⦌)
              (SSet.opObjEquiv.symm y))
            ((simplicialNerveOpHom E).app (op ⦋0⦌) (SSet.opObjEquiv.symm x)) ≫
            eqToHom hxyOp)) ≫
        coherentRightMappingAdjunction.{u}.counit.app S =
        coherentNerveRightMappingComposite ((simplicialNerveOpHom E).app (op ⦋0⦌)
            (SSet.opObjEquiv.symm y))
          ((simplicialNerveOpHom E).app (op ⦋0⦌) (SSet.opObjEquiv.symm x)) ≫
          eqToHom hxyOp :=
      rightMappingAdjunction_map_homEquiv_counit coherentRealizationObjectsIso.{u}
        (coherentNerveRightMappingComposite _ _ ≫ eqToHom hxyOp)
    have hi_hom : (coherentNerveRightMappingIso
          ((simplicialNerveOpHom E).app (op ⦋0⦌) (SSet.opObjEquiv.symm y))
          ((simplicialNerveOpHom E).app (op ⦋0⦌) (SSet.opObjEquiv.symm x))).hom ≫
        (Q).map (eqToHom hxyOp) =
        coherentRightMappingAdjunction.{u}.homEquiv _ _
          (coherentNerveRightMappingComposite _ _ ≫ eqToHom hxyOp) := by
      rw [coherentNerveRightMappingIso_hom]
      exact (coherentRightMappingAdjunction.{u}.homEquiv_naturality_right _ _).symm
    rw [hi_hom, hc]
    dsimp only [coherentNerveRightMappingComposite, homMap]
    simp only [Category.assoc, eqToHom_trans]
  have hM2_fac : sdOpNatIso.{u}.hom.app S ≫ SSet.sd.{u}.map (gMap S) ≫
      rightToLeftArrow3 x y ≫ ε = sdLastVertex.{u}.app S := by
    rw [ha3_ε, ← Category.assoc (SSet.sd.{u}.map (gMap S)),
      sdOpNatIso.{u}.hom.naturality (gMap S), Category.assoc]
    dsimp only [Functor.comp_map]
    rw [← Category.assoc (sdOpNatIso.{u}.hom.app S), sdOpNatIso_invol S,
      ← Category.assoc (SSet.sd.{u}.map _), ← SSet.sd.{u}.map_comp]
    have hg_op : SSet.opFunctorCompOpFunctorIso.inv.app S ≫ SSet.opFunctor.map (gMap S) =
        (qMate).app S ≫ (jIso S).inv := by
      dsimp only [gMap]
      have hnat_inv := SSet.opFunctorCompOpFunctorIso.inv.naturality ((qMate).app S ≫ (jIso S).inv)
      dsimp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at hnat_inv
      rw [SSet.opFunctor.map_comp, ← Category.assoc, ← hnat_inv]
      have htri : SSet.opFunctorCompOpFunctorIso.inv.app ((leftMappingSpace x y).op) ≫
          SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.hom.app (leftMappingSpace x y)) =
          𝟙 ((leftMappingSpace x y).op) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
      rw [Category.assoc, htri, Category.comp_id]
    rw [hg_op, ← Category.assoc (SSet.sd.{u}.map _),
      sdToRightMappingRealization.{u}.naturality ((qMate).app S ≫ (jIso S).inv),
      Category.assoc, ← Category.assoc (rightMappingRealization.{u}.map _),
      ← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      projectionMate_counit coherentRightMappingAdjunction.{u} coherentRightMappingProjection.{u} S]
    exact NatTrans.congr_app sdToRightMappingRealization_comp_projection.{u} S
  -- Assemble equality in `KanHomotopyCategory`!
  have hM12 : toKanHomotopyCategory.map (M1.app S) = toKanHomotopyCategory.map (M2.app S) :=
    toKanHomotopyCategory_map_eq_of_natTrans_sd_freeArrowCylinder M1 M2 S
  have hRL := hasSimplicialHomotopyInverse_mappingSpaceCylinderInclusions x y
  have : IsIso (classOf (X := Lobj) (Y := Hobj) (leftMappingSpaceToCylinderFiber x y)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hRL.2
  have : IsIso (toKanHomotopyCategory.map (sdLastVertex.{u}.app S)) :=
    isIso_toKanHomotopyCategory_map_sdLastVertex S
  have : IsIso (toKanHomotopyCategory.map (coherentRightMappingProjection.{u}.app (rightMappingSpace x y))) :=
    isIso_map_coherentRightMappingProjection _
  have : IsIso (toKanHomotopyCategory.map (rightMappingComparison x y)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (forall_simplicialGeometricWeakEquivalences_rightMappingComparison ((N).obj E) x y)
  have hiso3 : IsIso (toKanHomotopyCategory.map (rightToLeftArrow3 x y)) := by
    dsimp only [rightToLeftArrow3]
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    have : IsIso (toKanHomotopyCategory.map
        (sdToRightMappingRealization.{u}.app (leftMappingSpace x y).op)) :=
      isIso_toKanHomotopyCategory_map_sdToRightMappingRealization (leftMappingSpace x y).op
    have : IsIso (toKanHomotopyCategory.map
        (rightMappingComparison (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x))) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (forall_simplicialGeometricWeakEquivalences_rightMappingComparison ((N).obj E).op _ _)
    infer_instance
  have hLHS : toKanHomotopyCategory.map (sdLastVertex.{u}.app S) ≫
      inv (toKanHomotopyCategory.map ε) ≫
      inv (toKanHomotopyCategory.map (rightMappingComparison x y)) ≫
      toKanHomotopyCategory.map (coherentRightMappingProjection.{u}.app (rightMappingSpace x y)) ≫
      toKanHomotopyCategory.map (rightMappingSpaceCylinderInclusion x y) =
      toKanHomotopyCategory.map (M1.app S) := by
    rw [← hM1_fac]
    simp only [Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hM1_proj]
  have hRHS : toKanHomotopyCategory.map (sdLastVertex.{u}.app S) ≫
      inv (toKanHomotopyCategory.map ε) ≫
      inv (toKanHomotopyCategory.map (rightToLeftArrow3 x y)) ≫
      toKanHomotopyCategory.map (sdLastVertex.{u}.app (leftMappingSpace x y)) ≫
      toKanHomotopyCategory.map (leftMappingSpaceToCylinderFiber x y) =
      toKanHomotopyCategory.map (M2.app S) := by
    rw [← hM2_fac]
    simp only [Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
    dsimp only [M2]
    simp only [Functor.map_comp]
    rfl
  have hcore :
      inv (toKanHomotopyCategory.map (rightMappingComparison x y)) ≫
      toKanHomotopyCategory.map (coherentRightMappingProjection.{u}.app (rightMappingSpace x y)) ≫
      toKanHomotopyCategory.map (rightMappingSpaceCylinderInclusion x y) =
      inv (toKanHomotopyCategory.map (rightToLeftArrow3 x y)) ≫
      toKanHomotopyCategory.map (sdLastVertex.{u}.app (leftMappingSpace x y)) ≫
      toKanHomotopyCategory.map (leftMappingSpaceToCylinderFiber x y) := by
    have heq := hLHS.trans (hM12.trans hRHS.symm)
    have heq' := (cancel_epi (toKanHomotopyCategory.map (sdLastVertex.{u}.app S))).1 heq
    exact (cancel_epi (inv (toKanHomotopyCategory.map ε))).1 heq'
  apply Iso.ext
  apply (cancel_mono (classOf (X := Lobj) (Y := Hobj) (leftMappingSpaceToCylinderFiber x y))).1
  apply (cancel_mono (kanObjUnitIso Hobj).hom).1
  rw [rightToLeftFourArrowIso_hom, rightLeftMappingIsoBook_hom]
  simp only [Category.assoc]
  rw [← Category.assoc (inv (classOf (X := Lobj) (Y := Hobj) (leftMappingSpaceToCylinderFiber x y))),
    IsIso.inv_hom_id, Category.id_comp,
    kanObjUnitIso_naturality (X := Lobj) (Y := Hobj) (leftMappingSpaceToCylinderFiber x y),
    ← Category.assoc (kanObjUnitIso Lobj).inv, Iso.inv_hom_id, Category.id_comp,
    kanObjUnitIso_naturality (X := Robj) (Y := Hobj) (rightMappingSpaceCylinderInclusion x y)]
  congr 1
  apply (cancel_epi (toKanHomotopyCategory.map
    (coherentRightMappingProjection.{u}.app (rightMappingSpace x y)))).1
  rw [← Category.assoc _ (inv (toKanHomotopyCategory.map (coherentRightMappingProjection.{u}.app _))),
    IsIso.hom_inv_id, Category.id_comp]
  apply (cancel_epi (inv (toKanHomotopyCategory.map (rightMappingComparison x y)))).1
  rw [← Category.assoc _ (toKanHomotopyCategory.map (rightMappingComparison x y)),
    IsIso.inv_hom_id, Category.id_comp]
  exact hcore.symm

/-- For any locally Kan small simplicial category `E` and any vertices `x, y` of `N(E)`,
`rightToLeftFourArrowIso x y = rightLeftMappingIsoBook x y`. -/
private theorem rightToLeftFourArrowIso_eq_rightLeftMappingIsoBook_nerve
    (E : SmallSimplicialCategory.{u}) [∀ a b : E, (a ⟶[SSet.{u}] b).KanComplex]
    (x y : ((N).obj E) _⦋0⦌) :
    letI : ((N).obj E).Quasicategory :=
      @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} E) _ _ inferInstance
    rightToLeftFourArrowIso x y = rightLeftMappingIsoBook x y := by
  let : ((N).obj E).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} E) _ _ inferInstance
  let X : E := coherentNerveVertexEquiv E x
  let Y : E := coherentNerveVertexEquiv E y
  let S : SSet.{u} := X ⟶[SSet.{u}] Y
  let : ((N).obj (freeArrow.obj S)).Quasicategory := freeArrowNerve_quasicategory S
  let ev : freeArrow.obj S ⟶ E := freeArrowEval X Y
  let f : (N).obj (freeArrow.obj S) ⟶ (N).obj E := (N).map ev
  have hx : f.app (op ⦋0⦌) (freeArrowV0 S) = x := by
    apply (coherentNerveVertexEquiv E).injective
    rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]
    exact freeArrowEval_source X Y
  have hy : f.app (op ⦋0⦌) (freeArrowV1 S) = y := by
    apply (coherentNerveVertexEquiv E).injective
    rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]
    exact freeArrowEval_target X Y
  -- `rightMappingSpaceMap f (freeArrowV0 S) (freeArrowV1 S)` is an isomorphism in `SSet.{u}`
  -- because `ev` induces `𝟙 S` on the forward Hom!
  have hf_right_iso : IsIso (rightMappingSpaceMap f (freeArrowV0 S) (freeArrowV1 S)) := by
    have hnat := coherentNerveRightMappingIso_naturality (x := freeArrowV0 S) (y := freeArrowV1 S) ev
    have hdst : (coherentNerveVertexEquiv E (((N).map ev).app (op ⦋0⦌) (freeArrowV0 S)) ⟶[SSet.{u}]
        coherentNerveVertexEquiv E (((N).map ev).app (op ⦋0⦌) (freeArrowV1 S))) = (X ⟶[SSet.{u}] Y) := by
      rw [show ((N).map ev).app (op ⦋0⦌) (freeArrowV0 S) = x from hx,
        show ((N).map ev).app (op ⦋0⦌) (freeArrowV1 S) = y from hy]
    have hhm : homMap ev (coherentNerveVertexEquiv_naturality ev (freeArrowV0 S)).symm
        (coherentNerveVertexEquiv_naturality ev (freeArrowV1 S)).symm =
        eqToHom (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl) ≫
        eqToHom hdst.symm := by
      have hfwd := freeArrowEval_forward X Y
      have htr := homMap_transport ev
        (Equiv.apply_symm_apply (coherentNerveVertexEquiv (freeArrow.obj S)) _)
        (Equiv.apply_symm_apply (coherentNerveVertexEquiv (freeArrow.obj S)) _)
        (coherentNerveVertexEquiv_naturality ev (freeArrowV0 S)).symm
        (coherentNerveVertexEquiv_naturality ev (freeArrowV1 S)).symm
      have hcomp := congrArg (· ≫ eqToHom (by
          rw [freeArrowEval_source X Y, freeArrowEval_target X Y])) htr
      simp only [Category.assoc, eqToHom_trans] at hcomp
      have h1 : eqToHom (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]) ≫
          homMap ev (freeArrowEval_source X Y) (freeArrowEval_target X Y) =
          homMap ev (coherentNerveVertexEquiv_naturality ev (freeArrowV0 S)).symm
            (coherentNerveVertexEquiv_naturality ev (freeArrowV1 S)).symm ≫
            eqToHom hdst := by
        simpa only [homMap, Category.assoc, eqToHom_trans] using hcomp.symm
      rw [hfwd, Category.comp_id] at h1
      apply (cancel_mono (eqToHom hdst)).1
      rw [← h1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have : IsIso ((Q).map (homMap ev (coherentNerveVertexEquiv_naturality ev (freeArrowV0 S)).symm
        (coherentNerveVertexEquiv_naturality ev (freeArrowV1 S)).symm)) := by
      rw [hhm]; infer_instance
    have : IsIso (rightMappingSpaceMap f (freeArrowV0 S) (freeArrowV1 S) ≫
        (coherentNerveRightMappingIso _ _).hom) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_right _ (coherentNerveRightMappingIso _ _).hom
  have h1 := rightToLeftFourArrowIso_naturality f (freeArrowV0 S) (freeArrowV1 S)
  have h2 := rightLeftMappingIsoBook_naturality f (freeArrowV0 S) (freeArrowV1 S)
  have hfree := rightToLeftFourArrowIso_eq_rightLeftMappingIsoBook_freeArrow S
  have heq_f : rightToLeftFourArrowIso (f.app (op ⦋0⦌) (freeArrowV0 S))
      (f.app (op ⦋0⦌) (freeArrowV1 S)) =
      rightLeftMappingIsoBook (f.app (op ⦋0⦌) (freeArrowV0 S))
        (f.app (op ⦋0⦌) (freeArrowV1 S)) := by
    apply Iso.ext
    have : IsIso (classOf
        (X := ⟨rightMappingSpace (freeArrowV0 S) (freeArrowV1 S), rightMappingSpace_kanComplex _ _⟩)
        (Y := ⟨rightMappingSpace (f.app (op ⦋0⦌) (freeArrowV0 S)) (f.app (op ⦋0⦌) (freeArrowV1 S)),
          rightMappingSpace_kanComplex _ _⟩)
        (rightMappingSpaceMap f (freeArrowV0 S) (freeArrowV1 S))) :=
      isIso_kanHomotopyClass_of_isIso _
    apply (cancel_epi (classOf
        (X := ⟨rightMappingSpace (freeArrowV0 S) (freeArrowV1 S), rightMappingSpace_kanComplex _ _⟩)
        (Y := ⟨rightMappingSpace (f.app (op ⦋0⦌) (freeArrowV0 S)) (f.app (op ⦋0⦌) (freeArrowV1 S)),
          rightMappingSpace_kanComplex _ _⟩)
        (rightMappingSpaceMap f (freeArrowV0 S) (freeArrowV1 S)))).1
    rw [h1, h2, hfree]
  rw [hx, hy] at heq_f
  exact heq_f

/-- **General quasicategory theorem**: for any quasicategory `D` and any vertices `x, y : D _⦋0⦌`,
the four-arrow weak-equivalence chain isomorphism `Hom^R_D(x, y) ≅ Hom^L_D(x, y)` in
`KanHomotopyCategory` equals the cylinder zigzag isomorphism `rightLeftMappingIsoBook x y`. -/
theorem rightToLeftFourArrowIso_eq_rightLeftMappingIsoBook {D : SSet.{u}} [D.Quasicategory]
    (x y : D _⦋0⦌) :
    rightToLeftFourArrowIso x y = rightLeftMappingIsoBook x y := by
  let Ctop := topologicalCoherentRealization.obj D
  let E : SmallSimplicialCategory.{u} := cgSingularEnrichmentFunctor.obj Ctop
  let η : D ⟶ (N).obj E := topologicalCoherentRealizationAdjunction.unit.app D
  have hη_cat : SimplicialMap.IsCategoricalEquivalence η :=
    (topologicalCoherentRealizationUnit_quasicategory_isCategoricalEquivalence D).2
  have hKan : ∀ a b : E, (a ⟶[SSet.{u}] b).KanComplex :=
    fun a b ↦ singularEnrichmentHom_kanComplex Ctop a b
  have : ((N).obj E).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} E) _ _ hKan
  have hη_ff : SimplicialMap.IsFullyFaithful η :=
    ((SimplicialMap.isGeometricEquivalence_iff η).1 hη_cat).1
  have hη_right : HasSimplicialHomotopyInverse (rightMappingSpaceMap η x y) :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap η).1
      hη_ff x y
  have hη_left : HasSimplicialHomotopyInverse (leftMappingSpaceMap η x y) := by
    have : IsIso (classOf
        (X := ⟨rightMappingSpace x y, rightMappingSpace_kanComplex x y⟩)
        (Y := ⟨rightMappingSpace (η.app (op ⦋0⦌) x) (η.app (op ⦋0⦌) y), rightMappingSpace_kanComplex _ _⟩)
        (rightMappingSpaceMap η x y)) :=
      (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hη_right
    have hnat := rightLeftMappingIsoBook_naturality η x y
    apply (isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩)
      (Y := ⟨leftMappingSpace (η.app (op ⦋0⦌) x) (η.app (op ⦋0⦌) y),
        leftMappingSpace_kanComplex _ _⟩) _).1
    rw [← isIso_comp_left_iff (rightLeftMappingIsoBook x y).hom, ← hnat]
    infer_instance
  have : IsIso (classOf
      (X := ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩)
      (Y := ⟨leftMappingSpace (η.app (op ⦋0⦌) x) (η.app (op ⦋0⦌) y),
        leftMappingSpace_kanComplex _ _⟩)
      (leftMappingSpaceMap η x y)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hη_left
  apply Iso.ext
  apply (cancel_mono (classOf
      (X := ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩)
      (Y := ⟨leftMappingSpace (η.app (op ⦋0⦌) x) (η.app (op ⦋0⦌) y),
        leftMappingSpace_kanComplex _ _⟩)
      (leftMappingSpaceMap η x y))).1
  rw [← rightToLeftFourArrowIso_naturality η x y, ← rightLeftMappingIsoBook_naturality η x y,
    @rightToLeftFourArrowIso_eq_rightLeftMappingIsoBook_nerve E hKan
      (η.app (op ⦋0⦌) x) (η.app (op ⦋0⦌) y)]

/-- **HTT Remark 4.1.1.6 compatibility with `NaturalJoinMappingComparison`**:
for any quasicategory `C` and any diagrams `p : K ⟶ C`, `q : L ⟶ C`, the isomorphism
`joinMappingFourArrowIso p q : kanJoinLeftMapping p q ≅ kanJoinRightMapping p q` in
`KanHomotopyCategory` induced by the four-arrow weak-equivalence chain agrees strictly with
`joinMappingHomotopyIso p q`. -/
theorem joinMappingFourArrowIso_eq_joinMappingHomotopyIso
    {K L C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) (q : L ⟶ C) :
    joinMappingFourArrowIso p q = joinMappingHomotopyIso p q :=
  joinMappingFourArrowIso_eq_joinMappingHomotopyIso_of_rightToLeft p q
    (by
      have : (joinMappingBridge p q).Quasicategory := quasicategory_joinMappingBridge p q
      exact rightToLeftFourArrowIso_eq_rightLeftMappingIsoBook
        (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q))

end GeneralCompatibility

end

end HigherToposTheory
