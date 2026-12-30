module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.DoubleFaces
import all HigherToposTheory.Chapter1.CoherentRealization
import all HigherToposTheory.Chapter1.CoherentRealizationOpposite
import all HigherToposTheory.Chapter1.CoherentTriangleHom
import all HigherToposTheory.Chapter2.CoherentPresheafCorrespondence
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter3.CatInfinityTriangles
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.Composition
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms
import all HigherToposTheory.Chapter7.ToposSquareCoherence

/-!
HTT 6.3.5.13 (b″), pp. 623–626. For the terminal-shift comparison following
Keima Akasaka (`@Yonoha`, Hub #4060 comment 8021263839), evaluate the action of
`ambientMarkedEvaluation` on the original `thickeningTriangleEdge` in the
`joinedTriangleSquare_top` formula at the chosen final vertex, identifying the
resulting `1`-simplex with the evaluation of `coherentNerveTrianglePath` on the
corresponding `Cat∞` triangle and its homotopy-category class with the component
of `natIsoOfTwoSimplex`.
-/

open CategoryTheory EnrichedCategory MonoidalCategory BraidedCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open AugmentedSimplexCategory (inl')
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ToposSquareCoherence
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection

open MarkedSSet SimplicialPresheaf.Correspondence

noncomputable section

/-! ### 1. Presheaf action of `ambientMarkedEvaluation` at a vertex -/

private abbrev ambientPresheaf :=
  ambientMarkedEvaluation.{u}.diagram.presheaf

private theorem lift_const_braiding_uncurry {X Y Z W : SSet.{v}}
    (f : Z ⟶ X) (m : X ⟶ (ihom Y).obj W) (k : Y _⦋0⦌) :
    (lift f (SSet.const k) ≫ (β_ X Y).hom) ≫ uncurry m = f ≫ m ≫ evalAtVertex k W := by
  have hb : lift f (SSet.const k) ≫ (β_ X Y).hom = lift (SSet.const k) (𝟙 Z) ≫ (Y ◁ f) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_hom_fst, lift_snd, Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, braiding_hom_snd, lift_fst, Category.assoc, whiskerLeft_snd,
        lift_snd_assoc, Category.id_comp]
  rw [hb, Category.assoc, ← uncurry_natural_left, ← comp_evalAtVertex, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The enriched action of `ambientMarkedEvaluation` on a simplex of `v ⟶[SSet] z` at a fixed
vertex `p` of the value over `z` factors through `sharpHomInclusion` followed by `evalAtVertex p`. -/
private theorem ambientPresheaf_translateSimplex_const {n : ℕ}
    (v z : ambientOppositeQuasicategories.{u})
    (g : (Δ[n] : SSet.{u + 1}) ⟶ (v ⟶[SSet.{u + 1}] z))
    (p : (ambientPresheaf.{u}.value z) _⦋0⦌) :
    ambientPresheaf.{u}.translateSimplex g (SSet.const p) =
      g ≫ J v z ≫ evalAtVertex p (ambientMarkedValue v).obj := by
  have ha : ambientPresheaf.{u}.action v z = eval v z :=
    SimplicialPresheaf.ofAction_action (fun x ↦ (ambientMarkedValue x).obj) eval eval_id eval_comp
      v z
  exact (SimplicialPresheaf.translateSimplex_eq ambientPresheaf.{u} g (SSet.const p)).trans
    ((congrArg (lift g (SSet.const p) ≫ ·) (ha.trans (eval_eq v z))).trans
      ((Category.assoc _ _ _).symm.trans (lift_const_braiding_uncurry g (J v z) p)))

set_option backward.isDefEq.respectTransparency false in
/-- Transported along `hv : v = op C₂` and `hz : z = op C₀`, `J (op C₂) (op C₀)` is definitionally
`catInfinity.homInclusion C₀ C₂`. -/
private theorem ambientPresheaf_translateSimplex_cast {n : ℕ}
    {v z : ambientOppositeQuasicategories.{u}} {C₀ C₂ : SmallQuasicategory.{u}}
    (hv : v = op C₂) (hz : z = op C₀)
    (g : (Δ[n] : SSet.{u + 1}) ⟶ (v ⟶[SSet.{u + 1}] z))
    (p : (ambientPresheaf.{u}.value z) _⦋0⦌) :
    ambientPresheaf.{u}.translateSimplex g (SSet.const p) =
      g ≫ eqToHom (congrArg₂
          (fun a b : ambientOppositeQuasicategories.{u} ↦ a ⟶[SSet.{u + 1}] b) hv hz) ≫
        catInfinity.homInclusion C₀ C₂ ≫
        evalAtVertex ((eqToHom (congrArg ambientPresheaf.{u}.value hz)).app (op ⦋0⦌) p)
          (catInfinity.lift C₂) ≫
        eqToHom (congrArg ambientPresheaf.{u}.value hv.symm) := by
  subst hv hz
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ambientPresheaf_translateSimplex_const (op C₂) (op C₀) g p

/-! ### 2. The top triangle edge of `joinedTriangleSquare_top` on a coherent-nerve triangle -/

/-- The original `thickeningTriangleEdge` on `{⊥, 1, 2}` appearing in `joinedTriangleSquare_top`. -/
private abbrev joinedTopTriangleEdge :
    (Δ[1] : SSet.{v}) ⟶
      (SimplicialThickening.mk (⊥ : SquareOrdinal.{v}) ⟶[SSet.{v}] .mk (ULift.up 2)) :=
  thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{v})) (y := .mk (ULift.up 1))
    (z := .mk (ULift.up 2)) bot_le (by decide)

/-- The chosen final-vertex value at `(2, ⊤)` in `joinedTriangleSquare_top`. -/
private abbrev joinedTopFinalVertex {B : SmallSimplicialCategory.{v}} {F : SimplicialPresheaf B}
    (a : ordinals.{v}.obj ⦋3⦌ ⟶ asSCat F) {z : B}
    (a₂ : a.obj ⟨ULift.up 2⟩ = old F z) (ay : a.obj ⟨⊤⟩ = apex F) : (F.value z) _⦋0⦌ :=
  (homMap a a₂ ay).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (thickeningEndpointPath (ULift.up 2) (⊤ : SquareOrdinal.{v}) le_top))

set_option backward.isDefEq.respectTransparency false in
private theorem thickeningTriangleEdge_eq_trianglePath :
    thickeningTriangleEdge (x := triangleOrdinalVertex.{v} 0) (y := triangleOrdinalVertex 1)
      (z := triangleOrdinalVertex 2) (by decide) (by decide) = trianglePath := by
  apply SSet.yonedaEquiv.injective
  apply nerve.ext_of_isThin
    (C := SimplicialThickening.Path (ULift.up (0 : Fin 3)) (ULift.up (2 : Fin 3)))
  funext i
  apply SimplicialThickening.Path.ext
  rw [trianglePath_set]
  dsimp only [thickeningTriangleEdge]
  rw [Equiv.apply_symm_apply]
  fin_cases i
  · rfl
  · change ({ULift.up (0 : Fin 3), ULift.up 1} : Set (ULift.{v} (Fin 3))) ∪
      {ULift.up 1, ULift.up 2} = {ULift.up 0, ULift.up 1, ULift.up 2}
    ext k
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

set_option backward.isDefEq.respectTransparency false in
/-- Passing from `coherentRealization.obj Δ[3]` to `ordinals.obj ⦋3⦌` via
`coherentRealizationStdSimplexIso.inv.app ⦋3⦌` converts the transposed old-face equation
into `SSet.yonedaEquiv t ≫ SimplicialPresheaf.Correspondence.inclusion F`. -/
private theorem joinedOrdinalOldFace_of_transposed {B : SmallSimplicialCategory.{v}}
    {F : SimplicialPresheaf B} {t : (Δ[2] : SSet.{v}) ⟶ simplicialNerveFunctor.obj B}
    {a₀ : coherentRealization.obj (Δ[3] : SSet.{v}) ⟶ asSCat F}
    (ha₀ : coherentRealization.map (SSet.stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a₀ =
      coherentRealization.map t ≫ coherentRealizationAdjunction.counit.app B ≫
        SimplicialPresheaf.Correspondence.inclusion F) :
    ordinals.{v}.map (inl' ⦋2⦌ ⦋0⦌) ≫ (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀) =
      SSet.yonedaEquiv t ≫ SimplicialPresheaf.Correspondence.inclusion F := by
  have hnat : ordinals.{v}.map (inl' ⦋2⦌ ⦋0⦌) ≫ coherentRealizationStdSimplexIso.inv.app ⦋3⦌ =
      coherentRealizationStdSimplexIso.inv.app ⦋2⦌ ≫
        coherentRealization.map (SSet.stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) :=
    coherentRealizationStdSimplexIso.inv.naturality (inl' ⦋2⦌ ⦋0⦌)
  rw [← Category.assoc, hnat, Category.assoc, ha₀, ← Category.assoc, ← Category.assoc]
  congr 1
  have hgen := coherentRealizationAdjunction_generator
    (coherentRealizationAdjunction.counit.app B) t
  change ((coherentRealizationAdjunction.homEquiv (simplicialNerveFunctor.obj B) B)
      (coherentRealizationAdjunction.counit.app B)).app (op ⦋2⦌) (SSet.yonedaEquiv t) =
    (coherentRealizationStdSimplexIso.inv.app ⦋2⦌ ≫ coherentRealization.map t) ≫
      coherentRealizationAdjunction.counit.app B at hgen
  have hid : (coherentRealizationAdjunction.homEquiv (simplicialNerveFunctor.obj B) B)
      (coherentRealizationAdjunction.counit.app B) = 𝟙 _ := by
    apply (coherentRealizationAdjunction.homEquiv (simplicialNerveFunctor.obj B) B).symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [hid] at hgen
  exact hgen.symm

private theorem joinedOldVertex_eq {B : SmallSimplicialCategory.{v}} {F : SimplicialPresheaf B}
    {t : (Δ[2] : SSet.{v}) ⟶ simplicialNerveFunctor.obj B}
    {a : ordinals.{v}.obj ⦋3⦌ ⟶ asSCat F}
    (ha : ordinals.{v}.map (inl' ⦋2⦌ ⦋0⦌) ≫ a =
      SSet.yonedaEquiv t ≫ SimplicialPresheaf.Correspondence.inclusion F)
    (i : Fin 3) {w : B} (hw : a.obj ⟨ULift.up i.castSucc⟩ = old F w) :
    (SSet.yonedaEquiv t).obj ⟨ULift.up i⟩ = w := by
  have hi : (inl' ⦋2⦌ ⦋0⦌).toOrderHom i = i.castSucc := by fin_cases i <;> rfl
  have hobj := congrArg (fun E : ordinals.{v}.obj ⦋2⦌ ⟶ asSCat F ↦
    E.obj (triangleOrdinalVertex i)) ha
  change a.obj ⟨ULift.up ((inl' ⦋2⦌ ⦋0⦌).toOrderHom i)⟩ =
    old F ((SSet.yonedaEquiv t).obj ⟨ULift.up i⟩) at hobj
  rw [hi, hw] at hobj
  exact Option.some.inj hobj.symm

set_option backward.isDefEq.respectTransparency false in
/-- On any joined simplex whose `{0, 1, 2}` face comes from `t`, `joinedTopTriangleEdge` maps to
`coherentNerveTrianglePath t`. -/
private theorem joinedTopTriangleEdge_homMap_eq_path {B : SmallSimplicialCategory.{v}}
    {F : SimplicialPresheaf B} {t : (Δ[2] : SSet.{v}) ⟶ simplicialNerveFunctor.obj B}
    {a : ordinals.{v}.obj ⦋3⦌ ⟶ asSCat F}
    (ha : ordinals.{v}.map (inl' ⦋2⦌ ⦋0⦌) ≫ a =
      SSet.yonedaEquiv t ≫ SimplicialPresheaf.Correspondence.inclusion F)
    {v z : B} (ax : a.obj ⟨⊥⟩ = old F v) (a₂ : a.obj ⟨ULift.up 2⟩ = old F z) :
    joinedTopTriangleEdge ≫ homMap a ax a₂ =
      coherentNerveTrianglePath t ≫
        eqToHom (congrArg₂ (fun x y : B ↦ x ⟶[SSet.{v}] y)
          (joinedOldVertex_eq ha 0 ax) (joinedOldVertex_eq ha 2 a₂)) := by
  have hnat := thickeningTriangleEdge_naturality (x := triangleOrdinalVertex.{v} 0)
    (y := triangleOrdinalVertex 1) (z := triangleOrdinalVertex 2)
    (inl' ⦋2⦌ ⦋0⦌).toOrderHom.uliftMap (by decide) (by decide)
  change thickeningTriangleEdge (x := triangleOrdinalVertex 0) (y := triangleOrdinalVertex 1)
      (z := triangleOrdinalVertex 2) (by decide) (by decide) ≫
    (ordinals.{v}.map (inl' ⦋2⦌ ⦋0⦌)).map (triangleOrdinalVertex 0) (triangleOrdinalVertex 2) =
    joinedTopTriangleEdge at hnat
  have hv := joinedOldVertex_eq ha 0 ax
  have hz := joinedOldVertex_eq ha 2 a₂
  have hcomp := homMap_comp (F := ordinals.{v}.map (inl' ⦋2⦌ ⦋0⦌)) (G := a)
    (H := SSet.yonedaEquiv t ≫ SimplicialPresheaf.Correspondence.inclusion F) ha
    (show (ordinals.{v}.map (inl' ⦋2⦌ ⦋0⦌)).obj (triangleOrdinalVertex 0) = ⟨⊥⟩ from rfl)
    (show (ordinals.{v}.map (inl' ⦋2⦌ ⦋0⦌)).obj (triangleOrdinalVertex 2) = ⟨ULift.up 2⟩ from rfl)
    ax a₂ (congrArg (old F) hv) (congrArg (old F) hz)
  change (ordinals.{v}.map (inl' ⦋2⦌ ⦋0⦌)).map (triangleOrdinalVertex 0)
      (triangleOrdinalVertex 2) ≫ homMap a ax a₂ =
    ((SSet.yonedaEquiv t).map (triangleOrdinalVertex 0) (triangleOrdinalVertex 2) ≫ 𝟙 _) ≫
      eqToHom _ at hcomp
  rw [← hnat, Category.assoc, hcomp, Category.comp_id, thickeningTriangleEdge_eq_trianglePath,
    ← Category.assoc]
  rfl

/-! ### 3. Reversing an `ambientOppositeCatInfinity` triangle to `catInfinity` -/

/-- Reverse a `2`-simplex of `C.op` to the corresponding `2`-simplex of `C`, matching
`reverseLeg` and `reverseShift`. -/
private def reverseTriangle {C : SSet.{v}} (s : (Δ[2] : SSet.{v}) ⟶ C.op) :
    (Δ[2] : SSet.{v}) ⟶ C :=
  (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map s ≫ (opFunctorCompOpFunctorIso.app C).hom

set_option backward.isDefEq.respectTransparency false in
/-- The two triangles `across` and `down` of `reverseShift s` are the reversed triangles of
`lowerTriangle ≫ s` and `upperTriangle ≫ s`. -/
private theorem reverseShift_triangles {C : SSet.{v}} (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C.op) :
    across ≫ reverseShift s = reverseTriangle (lowerTriangle ≫ s) ∧
      down ≫ reverseShift s = reverseTriangle (upperTriangle ≫ s) := by
  have hAcross : (across.{v} ≫ squareOpIso.inv) ≫ SSet.opFunctor.map (β_ Δ[1] Δ[1]).hom =
      (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map lowerTriangle := by
    apply SSet.yonedaEquiv.injective
    apply opObjEquiv.injective
    rw [opObjEquiv_yonedaEquiv_opIso]
    apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  have hDown : (down.{v} ≫ squareOpIso.inv) ≫ SSet.opFunctor.map (β_ Δ[1] Δ[1]).hom =
      (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map upperTriangle := by
    apply SSet.yonedaEquiv.injective
    apply opObjEquiv.injective
    rw [opObjEquiv_yonedaEquiv_opIso]
    apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · simp only [reverseShift, reverseTriangle, CategoryTheory.Functor.map_comp, ← Category.assoc]
    rw [hAcross]
  · simp only [reverseShift, reverseTriangle, CategoryTheory.Functor.map_comp, ← Category.assoc]
    rw [hDown]

set_option backward.isDefEq.respectTransparency false in
private theorem opIso_two_inv_opIso_two_inv :
    (SSet.stdSimplex.opIso.{v} ⦋2⦌).inv ≫ SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋2⦌).inv =
      opFunctorCompOpFunctorIso.inv.app Δ[2] := by
  apply NatTrans.ext
  funext ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.stdSimplex.ext
  intro i
  change ((x : (Δ[2] : SSet.{v}) _⦋n⦌) i.rev.rev).rev.rev = x i
  rw [Fin.rev_rev, Fin.rev_rev]

private theorem opFunctor_double_cancel {X Y : SSet.{v}} (f : X ⟶ Y) :
    opFunctorCompOpFunctorIso.inv.app X ≫ SSet.opFunctor.map (SSet.opFunctor.map f) ≫
        (opFunctorCompOpFunctorIso.app Y).hom = f := by
  change opFunctorCompOpFunctorIso.inv.app X ≫
    ((SSet.opFunctor ⋙ SSet.opFunctor).map f ≫ opFunctorCompOpFunctorIso.hom.app Y) = f
  rw [opFunctorCompOpFunctorIso.hom.naturality f, Iso.inv_hom_id_app_assoc]
  rfl

private theorem ambientOppositeTriangle_iff
    (t : (Δ[2] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    (τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}) :
    t = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map τ ≫ catInfinity.oppositeIso.{u}.hom ↔
      reverseTriangle (t ≫ catInfinity.oppositeIso.{u}.inv) = τ := by
  have hInv : SSet.opFunctor.map (opFunctorCompOpFunctorIso.{u + 1}.app catInfinity.{u}).hom =
      (opFunctorCompOpFunctorIso.{u + 1}.app catInfinity.{u}.op).hom := rfl
  constructor
  · rintro rfl
    unfold reverseTriangle
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, SSet.opFunctor.map_comp]
    rw [← Category.assoc (SSet.stdSimplex.opIso ⦋2⦌).inv
        (SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋2⦌).inv),
      opIso_two_inv_opIso_two_inv]
    exact opFunctor_double_cancel τ
  · rintro rfl
    let u := t ≫ catInfinity.oppositeIso.{u}.inv
    calc t
      _ = u ≫ catInfinity.oppositeIso.{u}.hom := by
          dsimp only [u]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = (opFunctorCompOpFunctorIso.inv.app Δ[2] ≫
            SSet.opFunctor.map (SSet.opFunctor.map u) ≫
            (opFunctorCompOpFunctorIso.app catInfinity.{u}.op).hom) ≫
            catInfinity.oppositeIso.{u}.hom := by
          rw [opFunctor_double_cancel u]
      _ = ((SSet.stdSimplex.opIso ⦋2⦌).inv ≫
            SSet.opFunctor.map (reverseTriangle u)) ≫
            catInfinity.oppositeIso.{u}.hom := by
          unfold reverseTriangle
          rw [← opIso_two_inv_opIso_two_inv, ← hInv]
          simp only [SSet.opFunctor.map_comp, Category.assoc]
      _ = _ := Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem trianglePath_revForward :
    trianglePath.{v} ≫
        (NativeCoherentOpposite.revForward.{v} ⦋2⦌).map
          (triangleOrdinalVertex 0) (triangleOrdinalVertex 2) =
      trianglePath := by
  apply SSet.yonedaEquiv.injective
  apply nerve.ext_of_isThin
    (C := SimplicialThickening.Path (ULift.up (0 : Fin 3)) (ULift.up (2 : Fin 3)))
  funext i
  apply SimplicialThickening.Path.ext
  rw [SSet.yonedaEquiv_comp]
  change NativeCoherentOpposite.rev '' ((SSet.yonedaEquiv trianglePath.{v}).obj i).I =
    ((SSet.yonedaEquiv trianglePath.{v}).obj i).I
  rw [trianglePath_set]
  fin_cases i
  · change NativeCoherentOpposite.rev ''
        ({ULift.up (0 : Fin 3), ULift.up 2} : Set (ULift.{v} (Fin 3))) =
      {ULift.up 0, ULift.up 2}
    rw [Set.image_insert_eq, Set.image_singleton]
    exact Set.pair_comm (ULift.up (2 : Fin 3)) (ULift.up 0)
  · change NativeCoherentOpposite.rev ''
        ({ULift.up (0 : Fin 3), ULift.up 1, ULift.up 2} : Set (ULift.{v} (Fin 3))) =
      {ULift.up 0, ULift.up 1, ULift.up 2}
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    ext ⟨k⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ULift.up.injEq]
    fin_cases k <;> decide

set_option backward.isDefEq.respectTransparency false in
private theorem yonedaEquiv_ambientOppositeTriangle
    {t : (Δ[2] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}}
    (ht : t = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map τ ≫
      catInfinity.oppositeIso.{u}.hom) :
    SSet.yonedaEquiv t =
      NativeCoherentOpposite.revForward.{u + 1} ⦋2⦌ ≫
        enrichedOppositeFunctor (SSet.yonedaEquiv τ) := by
  subst ht
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  change catInfinity.oppositeIso.{u}.hom.app (op ⦋2⦌)
      (SSet.yonedaEquiv ((SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map τ)) = _
  have hop : SSet.yonedaEquiv ((SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map τ) =
      opObjEquiv.symm (SSet.yonedaEquiv τ) := by
    apply opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact opObjEquiv_yonedaEquiv_opIso τ
  rw [hop]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem ambientOppositeTriangle_obj
    {t : (Δ[2] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}}
    (ht : t = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map τ ≫
      catInfinity.oppositeIso.{u}.hom)
    (i : Fin 3) :
    (SSet.yonedaEquiv t).obj ⟨ULift.up i⟩ =
      op ((SSet.yonedaEquiv τ).obj ⟨ULift.up i.rev⟩) := by
  rw [yonedaEquiv_ambientOppositeTriangle ht]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Under `catInfinity.oppositeIso`, `coherentNerveTrianglePath t` on the opposite ambient triangle
is `coherentNerveTrianglePath τ` on the `Cat∞` triangle `τ`. -/
private theorem coherentNerveTrianglePath_ambientOpposite
    {t : (Δ[2] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}}
    (ht : t = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map τ ≫
      catInfinity.oppositeIso.{u}.hom) :
    coherentNerveTrianglePath t ≫
        eqToHom (congrArg₂
          (fun x y : ambientOppositeQuasicategories.{u} ↦ x ⟶[SSet.{u + 1}] y)
          (ambientOppositeTriangle_obj ht 0) (ambientOppositeTriangle_obj ht 2)) =
      coherentNerveTrianglePath τ := by
  have hY := yonedaEquiv_ambientOppositeTriangle ht
  have aux : ∀ (E : cosimplicialThickening.{u + 1}.obj ⦋2⦌ ⟶ ambientOppositeQuasicategories.{u})
      (hE : E = NativeCoherentOpposite.revForward.{u + 1} ⦋2⦌ ≫
        enrichedOppositeFunctor (SSet.yonedaEquiv τ))
      (h₀ : E.obj ⟨ULift.up 0⟩ = op ((SSet.yonedaEquiv τ).obj ⟨ULift.up 2⟩))
      (h₂ : E.obj ⟨ULift.up 2⟩ = op ((SSet.yonedaEquiv τ).obj ⟨ULift.up 0⟩)),
      (trianglePath ≫ E.map (triangleOrdinalVertex 0) (triangleOrdinalVertex 2)) ≫
        eqToHom (congrArg₂
          (fun x y : ambientOppositeQuasicategories.{u} ↦ x ⟶[SSet.{u + 1}] y) h₀ h₂) =
        coherentNerveTrianglePath τ := by
    rintro _ rfl h₀ h₂
    rw [eqToHom_refl, Category.comp_id]
    change trianglePath ≫
      ((NativeCoherentOpposite.revForward.{u + 1} ⦋2⦌).map
        (triangleOrdinalVertex 0) (triangleOrdinalVertex 2) ≫
        (SSet.yonedaEquiv τ).map (triangleOrdinalVertex 0) (triangleOrdinalVertex 2)) = _
    rw [← Category.assoc, trianglePath_revForward]
    rfl
  exact aux (SSet.yonedaEquiv t) hY
    (ambientOppositeTriangle_obj ht 0) (ambientOppositeTriangle_obj ht 2)

/-! ### 4. Action of `ambientMarkedEvaluation` on `joinedTopTriangleEdge` -/

private theorem ambientJoinedVertex_zero
    {t : (Δ[2] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}}
    (ht : t = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map τ ≫
      catInfinity.oppositeIso.{u}.hom)
    {a : ordinals.{u + 1}.obj ⦋3⦌ ⟶ asSCat ambientPresheaf.{u}}
    (ha : ordinals.{u + 1}.map (inl' ⦋2⦌ ⦋0⦌) ≫ a =
      SSet.yonedaEquiv t ≫ SimplicialPresheaf.Correspondence.inclusion ambientPresheaf.{u})
    {v : ambientOppositeQuasicategories.{u}} (ax : a.obj ⟨⊥⟩ = old ambientPresheaf.{u} v) :
    v = op ((SSet.yonedaEquiv τ).obj ⟨ULift.up 2⟩) :=
  (joinedOldVertex_eq ha 0 ax).symm.trans (ambientOppositeTriangle_obj ht 0)

private theorem ambientJoinedVertex_two
    {t : (Δ[2] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}}
    (ht : t = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map τ ≫
      catInfinity.oppositeIso.{u}.hom)
    {a : ordinals.{u + 1}.obj ⦋3⦌ ⟶ asSCat ambientPresheaf.{u}}
    (ha : ordinals.{u + 1}.map (inl' ⦋2⦌ ⦋0⦌) ≫ a =
      SSet.yonedaEquiv t ≫ SimplicialPresheaf.Correspondence.inclusion ambientPresheaf.{u})
    {z : ambientOppositeQuasicategories.{u}} (a₂ : a.obj ⟨ULift.up 2⟩ = old ambientPresheaf.{u} z) :
    z = op ((SSet.yonedaEquiv τ).obj ⟨ULift.up 0⟩) :=
  (joinedOldVertex_eq ha 2 a₂).symm.trans (ambientOppositeTriangle_obj ht 2)

set_option backward.isDefEq.respectTransparency false in
/-- Equality of `1`-simplices for the action of `ambientMarkedEvaluation` on the original
`thickeningTriangleEdge` in `joinedTriangleSquare_top` at any vertex `p` over the final vertex `z`:
it is the evaluation of `coherentNerveTrianglePath τ` of the corresponding `Cat∞` triangle `τ`. -/
private theorem ambientMarkedEvaluation_joinedTop_action
    {t : (Δ[2] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}}
    (ht : t = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map τ ≫
      catInfinity.oppositeIso.{u}.hom)
    {a : ordinals.{u + 1}.obj ⦋3⦌ ⟶ asSCat ambientPresheaf.{u}}
    (ha : ordinals.{u + 1}.map (inl' ⦋2⦌ ⦋0⦌) ≫ a =
      SSet.yonedaEquiv t ≫ SimplicialPresheaf.Correspondence.inclusion ambientPresheaf.{u})
    {v z : ambientOppositeQuasicategories.{u}}
    (ax : a.obj ⟨⊥⟩ = old ambientPresheaf.{u} v)
    (a₂ : a.obj ⟨ULift.up 2⟩ = old ambientPresheaf.{u} z)
    (p : (ambientPresheaf.{u}.value z) _⦋0⦌) :
    let C₀ := (SSet.yonedaEquiv τ).obj ⟨ULift.up 0⟩
    let C₂ := (SSet.yonedaEquiv τ).obj ⟨ULift.up 2⟩
    let hv := ambientJoinedVertex_zero ht ha ax
    let hz := ambientJoinedVertex_two ht ha a₂
    ambientPresheaf.{u}.translateSimplex (joinedTopTriangleEdge ≫ homMap a ax a₂) (SSet.const p) =
      coherentNerveTrianglePath τ ≫
        catInfinity.homInclusion C₀ C₂ ≫
        evalAtVertex ((eqToHom (congrArg ambientPresheaf.{u}.value hz)).app (op ⦋0⦌) p)
          (catInfinity.lift C₂) ≫
        eqToHom (congrArg ambientPresheaf.{u}.value hv.symm) := by
  intro C₀ C₂ hv hz
  rw [ambientPresheaf_translateSimplex_cast hv hz, joinedTopTriangleEdge_homMap_eq_path ha ax a₂]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [← Category.assoc (coherentNerveTrianglePath t), coherentNerveTrianglePath_ambientOpposite ht]

/-- Specialization of `ambientMarkedEvaluation_joinedTop_action` to the exact final vertex
`joinedTopFinalVertex a a₂ ay` appearing in `joinedTriangleSquare_top`. -/
private theorem ambientMarkedEvaluation_joinedTop_at_finalVertex
    {t : (Δ[2] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}}
    (ht : t = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map τ ≫
      catInfinity.oppositeIso.{u}.hom)
    {a : ordinals.{u + 1}.obj ⦋3⦌ ⟶ asSCat ambientPresheaf.{u}}
    (ha : ordinals.{u + 1}.map (inl' ⦋2⦌ ⦋0⦌) ≫ a =
      SSet.yonedaEquiv t ≫ SimplicialPresheaf.Correspondence.inclusion ambientPresheaf.{u})
    {v z : ambientOppositeQuasicategories.{u}}
    (ax : a.obj ⟨⊥⟩ = old ambientPresheaf.{u} v)
    (a₂ : a.obj ⟨ULift.up 2⟩ = old ambientPresheaf.{u} z)
    (ay : a.obj ⟨⊤⟩ = apex ambientPresheaf.{u}) :
    let C₀ := (SSet.yonedaEquiv τ).obj ⟨ULift.up 0⟩
    let C₂ := (SSet.yonedaEquiv τ).obj ⟨ULift.up 2⟩
    let hv := ambientJoinedVertex_zero ht ha ax
    let hz := ambientJoinedVertex_two ht ha a₂
    let p := joinedTopFinalVertex a a₂ ay
    ambientPresheaf.{u}.translateSimplex (joinedTopTriangleEdge ≫ homMap a ax a₂) (SSet.const p) =
      coherentNerveTrianglePath τ ≫
        catInfinity.homInclusion C₀ C₂ ≫
        evalAtVertex ((eqToHom (congrArg ambientPresheaf.{u}.value hz)).app (op ⦋0⦌) p)
          (catInfinity.lift C₂) ≫
        eqToHom (congrArg ambientPresheaf.{u}.value hv.symm) :=
  ambientMarkedEvaluation_joinedTop_action ht ha ax a₂ (joinedTopFinalVertex a a₂ ay)

/-- Form of `ambientMarkedEvaluation_joinedTop_at_finalVertex` starting directly from a
realized joined simplex `a₀ : coherentRealization.obj Δ[3] ⟶ asSCat ambientPresheaf`. -/
private theorem ambientMarkedEvaluation_transposedTop_at_finalVertex
    {t : (Δ[2] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}}
    (ht : t = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map τ ≫
      catInfinity.oppositeIso.{u}.hom)
    {a₀ : coherentRealization.obj (Δ[3] : SSet.{u + 1}) ⟶ asSCat ambientPresheaf.{u}}
    (ha₀ : coherentRealization.map (SSet.stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a₀ =
      coherentRealization.map t ≫
        coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u} ≫
        SimplicialPresheaf.Correspondence.inclusion ambientPresheaf.{u})
    {v z : ambientOppositeQuasicategories.{u}}
    (ax : (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀).obj ⟨⊥⟩ =
      old ambientPresheaf.{u} v)
    (a₂ : (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀).obj ⟨ULift.up 2⟩ =
      old ambientPresheaf.{u} z)
    (ay : (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀).obj ⟨⊤⟩ =
      apex ambientPresheaf.{u}) :
    let a := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀
    let ha := joinedOrdinalOldFace_of_transposed ha₀
    let C₀ := (SSet.yonedaEquiv τ).obj ⟨ULift.up 0⟩
    let C₂ := (SSet.yonedaEquiv τ).obj ⟨ULift.up 2⟩
    let hv := ambientJoinedVertex_zero ht ha ax
    let hz := ambientJoinedVertex_two ht ha a₂
    let p := joinedTopFinalVertex a a₂ ay
    ambientPresheaf.{u}.translateSimplex (joinedTopTriangleEdge ≫ homMap a ax a₂) (SSet.const p) =
      coherentNerveTrianglePath τ ≫
        catInfinity.homInclusion C₀ C₂ ≫
        evalAtVertex ((eqToHom (congrArg ambientPresheaf.{u}.value hz)).app (op ⦋0⦌) p)
          (catInfinity.lift C₂) ≫
        eqToHom (congrArg ambientPresheaf.{u}.value hv.symm) :=
  ambientMarkedEvaluation_joinedTop_at_finalVertex ht (joinedOrdinalOldFace_of_transposed ha₀)
    ax a₂ ay

/-! ### 5. Identification with `twoSimplexEquiv` and `natIsoOfTwoSimplex` -/

private theorem ambientJoinedVertex_of_boundary
    {C₀ C₂ : SmallQuasicategory.{u + 1}} {h : C₀.1 ⟶ C₂.1}
    {t : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    {τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
    (ht : t = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map τ ≫
      catInfinity.oppositeIso.{u + 1}.hom)
    (hh : SSet.stdSimplex.δ (1 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val)
    {a : ordinals.{u + 2}.obj ⦋3⦌ ⟶ asSCat ambientPresheaf.{u + 1}}
    (ha : ordinals.{u + 2}.map (inl' ⦋2⦌ ⦋0⦌) ≫ a =
      SSet.yonedaEquiv t ≫ SimplicialPresheaf.Correspondence.inclusion ambientPresheaf.{u + 1})
    {v z : ambientOppositeQuasicategories.{u + 1}}
    (ax : a.obj ⟨⊥⟩ = old ambientPresheaf.{u + 1} v)
    (a₂ : a.obj ⟨ULift.up 2⟩ = old ambientPresheaf.{u + 1} z) :
    v = op C₂ ∧ z = op C₀ := by
  obtain ⟨h₀, h₂⟩ := tetra_edgeVertex hh
  exact ⟨(ambientJoinedVertex_zero ht ha ax).trans (congrArg op h₂),
    (ambientJoinedVertex_two ht ha a₂).trans (congrArg op h₀)⟩

set_option backward.isDefEq.respectTransparency false in
/-- With prescribed `Cat∞` boundary faces `(f, g, h)`, the `1`-simplex produced by
`ambientMarkedEvaluation` on `joinedTopTriangleEdge` at `p` is the evaluation of the long-Hom edge
`catInfinity.twoSimplexEquiv` of `τ` at the corresponding object of `C₀`. -/
private theorem ambientMarkedEvaluation_joinedTop_twoSimplexEquiv
    {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    {t : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    {τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
    (ht : t = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map τ ≫
      catInfinity.oppositeIso.{u + 1}.hom)
    (hf : SSet.stdSimplex.δ (2 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val)
    (hg : SSet.stdSimplex.δ (0 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val)
    (hh : SSet.stdSimplex.δ (1 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val)
    {a : ordinals.{u + 2}.obj ⦋3⦌ ⟶ asSCat ambientPresheaf.{u + 1}}
    (ha : ordinals.{u + 2}.map (inl' ⦋2⦌ ⦋0⦌) ≫ a =
      SSet.yonedaEquiv t ≫ SimplicialPresheaf.Correspondence.inclusion ambientPresheaf.{u + 1})
    {v z : ambientOppositeQuasicategories.{u + 1}}
    (ax : a.obj ⟨⊥⟩ = old ambientPresheaf.{u + 1} v)
    (a₂ : a.obj ⟨ULift.up 2⟩ = old ambientPresheaf.{u + 1} z)
    (p : (ambientPresheaf.{u + 1}.value z) _⦋0⦌) :
    let hv := (ambientJoinedVertex_of_boundary ht hh ha ax a₂).1
    let hz := (ambientJoinedVertex_of_boundary ht hh ha ax a₂).2
    let b : (∂Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := (boundary 2).ι ≫ τ
    let hbf : boundary.ι 2 ≫ b = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val := by
      dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hf
    let hbg : boundary.ι 0 ≫ b = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val := by
      dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hg
    let hbh : boundary.ι 1 ≫ b = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val := by
      dsimp only [b]; rw [← Category.assoc, boundary.ι_ι]; exact hh
    let e₂ := catInfinity.twoSimplexEquiv.{u + 1} b hbf hbg hbh ⟨τ, rfl⟩
    let x : C₀.1 _⦋0⦌ :=
      ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz)).app (op ⦋0⦌) p)
    ambientPresheaf.{u + 1}.translateSimplex (joinedTopTriangleEdge ≫ homMap a ax a₂)
        (SSet.const p) =
      SSet.yonedaEquiv.symm e₂.edge ≫
        catInfinity.homInclusion C₀ C₂ ≫
        evalAtVertex (ULift.up x) (catInfinity.lift C₂) ≫
        eqToHom (congrArg ambientPresheaf.{u + 1}.value hv.symm) := by
  intro hv hz b hbf hbg hbh e₂ x
  obtain ⟨hC₀, hC₂⟩ := tetra_edgeVertex hh
  obtain ⟨k, hk⟩ := twoSimplexEquiv_edge_eq_path τ hf hg hh
  rw [ambientMarkedEvaluation_joinedTop_action ht ha ax a₂ p, hk]
  have aux : ∀ {A₀ A₂ : SmallQuasicategory.{u + 1}} (e₀ : A₀ = C₀) (e₂' : A₂ = C₂)
      (hv₀ : v = op A₂) (hz₀ : z = op A₀)
      (hv' : v = op C₂) (hz' : z = op C₀)
      (k' : (A₀ ⟶[SSet.{u + 2}] A₂) = (C₀ ⟶[SSet.{u + 2}] C₂))
      (q : (Δ[1] : SSet.{u + 2}) ⟶ (A₀ ⟶[SSet.{u + 2}] A₂)),
      q ≫ catInfinity.homInclusion A₀ A₂ ≫
          evalAtVertex ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz₀)).app (op ⦋0⦌) p)
            (catInfinity.lift A₂) ≫
          eqToHom (congrArg ambientPresheaf.{u + 1}.value hv₀.symm) =
        (q ≫ eqToHom k') ≫ catInfinity.homInclusion C₀ C₂ ≫
          evalAtVertex (ULift.up (ULift.down
            ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz')).app (op ⦋0⦌) p)))
            (catInfinity.lift C₂) ≫
          eqToHom (congrArg ambientPresheaf.{u + 1}.value hv'.symm) := by
    rintro _ _ rfl rfl hv₀ hz₀ hv' hz' k' q
    have : hv₀ = hv' := Subsingleton.elim _ _
    have : hz₀ = hz' := Subsingleton.elim _ _
    have : k' = rfl := Subsingleton.elim _ _
    subst_vars
    simp only [eqToHom_refl, Category.comp_id]
    rfl
  exact aux hC₀ hC₂ (ambientJoinedVertex_zero ht ha ax) (ambientJoinedVertex_two ht ha a₂)
    hv hz k (coherentNerveTrianglePath τ)

private theorem homotopyDown_of_natIsoOfHomEdge_eval
    {C₀ C₂ : SmallQuasicategory.{u + 1}} {h k : C₀.1 ⟶ C₂.1}
    (e' : Edge ((catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm h)
               ((catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm k))
    (x : C₀.1 _⦋0⦌)
    {a₀ a₁ : (catInfinity.lift C₂) _⦋0⦌} (d' : Edge a₀ a₁)
    (hd' : SSet.yonedaEquiv.symm d'.edge =
      SSet.yonedaEquiv.symm e'.edge ≫
        catInfinity.homInclusion C₀ C₂ ≫
        evalAtVertex (ULift.up x) (catInfinity.lift C₂)) :
    ∃ (ha₀ : ULift.down a₀ = h.app (op ⦋0⦌) x)
      (ha₁ : ULift.down a₁ = k.app (op ⦋0⦌) x),
      (homotopyCategoryULiftDown.{u + 2} C₂.1).map (homMk d') =
        eqToHom (congrArg HomotopyCategory.mk ha₀) ≫
          (natIsoOfHomEdge e').hom.app (HomotopyCategory.mk x) ≫
          eqToHom (congrArg HomotopyCategory.mk ha₁.symm) := by
  have hVert (m : C₀.1 ⟶ C₂.1) : (catInfinity.homInclusion C₀ C₂).app _
      ((catInfinity.homVertexEquiv C₀ C₂).symm m) = funSpaceVert C₀ C₂ m := by
    rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply]
  let e := (e'.map (catInfinity.homInclusion C₀ C₂)).ofEq (hVert h) (hVert k)
  let evMap := evalAtVertex (K := catInfinity.lift C₀) (ULift.up x) (catInfinity.lift C₂)
  have heEdge : e.edge = (e'.map (catInfinity.homInclusion C₀ C₂)).edge := rfl
  have hEdgeEq : d'.edge = (e.map evMap).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [hd', Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, heEdge, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp, Category.assoc]
  have hSrc : a₀ = ULift.up (h.app (op ⦋0⦌) x) :=
    (d'.src_eq.symm.trans ((congrArg ((catInfinity.lift C₂).δ 1) hEdgeEq).trans
      (e.map evMap).src_eq)).trans (ev_app_funSpaceVert h x)
  have hTgt : a₁ = ULift.up (k.app (op ⦋0⦌) x) :=
    (d'.tgt_eq.symm.trans ((congrArg ((catInfinity.lift C₂).δ 0) hEdgeEq).trans
      (e.map evMap).tgt_eq)).trans (ev_app_funSpaceVert k x)
  refine ⟨congrArg ULift.down hSrc, congrArg ULift.down hTgt, ?_⟩
  have hMk := ToposSquareCoherence.homMk_eq_of_edge_eq d' (e.map evMap)
    (hSrc.trans (ev_app_funSpaceVert h x).symm)
    (hTgt.trans (ev_app_funSpaceVert k x).symm) hEdgeEq
  have hApp := congrArg (homotopyCategoryULiftDown.{u + 2} C₂.1).map hMk
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map] at hApp
  have hIso : (natIsoOfHomEdge e').hom.app (HomotopyCategory.mk x) =
      eqToHom (congrArg (homotopyCategoryULiftDown.{u + 2} C₂.1).obj
        (congrArg HomotopyCategory.mk (ev_app_funSpaceVert h x).symm)) ≫
      (homotopyCategoryULiftDown.{u + 2} C₂.1).map (homMk (e.map evMap)) ≫
      eqToHom (congrArg (homotopyCategoryULiftDown.{u + 2} C₂.1).obj
        (congrArg HomotopyCategory.mk (ev_app_funSpaceVert k x))) :=
    natIsoOfFunSpaceEdge_hom_app e
      ((catInfinity.edge_mem_range_homInclusion_iff C₀ C₂ e).1 ⟨e'.edge, rfl⟩) x
  let p₁ : HomotopyCategory.mk (ULift.down a₀) =
      (homotopyCategoryULiftDown.{u + 2} C₂.1).obj
        (HomotopyCategory.mk (ULift.up (h.app (op ⦋0⦌) x))) :=
    congrArg HomotopyCategory.mk (congrArg ULift.down hSrc)
  let p₂ := congrArg (homotopyCategoryULiftDown.{u + 2} C₂.1).obj
    (congrArg HomotopyCategory.mk (ev_app_funSpaceVert h x).symm)
  let q₁ := congrArg (homotopyCategoryULiftDown.{u + 2} C₂.1).obj
    (congrArg HomotopyCategory.mk (ev_app_funSpaceVert k x))
  let q₂ : (homotopyCategoryULiftDown.{u + 2} C₂.1).obj
      (HomotopyCategory.mk (ULift.up (k.app (op ⦋0⦌) x))) =
      HomotopyCategory.mk (ULift.down a₁) :=
    congrArg HomotopyCategory.mk (congrArg ULift.down hTgt).symm
  let M := (homotopyCategoryULiftDown.{u + 2} C₂.1).map (homMk (e.map evMap))
  have hMid : eqToHom (p₁.trans p₂) ≫ M ≫ eqToHom (q₁.trans q₂) =
      eqToHom p₁ ≫ (eqToHom p₂ ≫ M ≫ eqToHom q₁) ≫ eqToHom q₂ := by
    calc eqToHom (p₁.trans p₂) ≫ M ≫ eqToHom (q₁.trans q₂)
      _ = (eqToHom p₁ ≫ eqToHom p₂) ≫ M ≫ (eqToHom q₁ ≫ eqToHom q₂) := by
          rw [← eqToHom_trans p₁ p₂, ← eqToHom_trans q₁ q₂]
      _ = eqToHom p₁ ≫ (eqToHom p₂ ≫ M ≫ eqToHom q₁) ≫ eqToHom q₂ := by
          simp only [Category.assoc]
  exact hApp.trans (hMid.trans
    (congrArg (fun m ↦ eqToHom p₁ ≫ m ≫ eqToHom q₂) hIso.symm))

set_option backward.isDefEq.respectTransparency false in
private theorem ambientJoinedTop_natIsoOfHomEdge
    {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    (f : C₀.1 ⟶ C₁.1) (g : C₁.1 ⟶ C₂.1) (h : C₀.1 ⟶ C₂.1)
    {v' z' : ambientOppositeQuasicategories.{u + 1}}
    (hv' : v' = op C₂) (hz' : z' = op C₀)
    (p' : (ambientPresheaf.{u + 1}.value z') _⦋0⦌)
    {s₀' s₁' : (ambientPresheaf.{u + 1}.value v') _⦋0⦌} (d' : Edge s₀' s₁')
    (e' : Edge ((catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm h)
               ((catInfinity.homVertexEquiv.{u + 1} C₀ C₂).symm (f ≫ g)))
    (hd' : SSet.yonedaEquiv.symm d'.edge =
      SSet.yonedaEquiv.symm e'.edge ≫
        catInfinity.homInclusion C₀ C₂ ≫
        evalAtVertex (ULift.up (ULift.down
          ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz')).app (op ⦋0⦌) p')))
          (catInfinity.lift C₂) ≫
        eqToHom (congrArg ambientPresheaf.{u + 1}.value hv'.symm)) :
    let x' : C₀.1 _⦋0⦌ :=
      ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz')).app (op ⦋0⦌) p')
    ∃ (hs₀ : ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hv')).app (op ⦋0⦌) s₀') =
          h.app (op ⦋0⦌) x')
      (hs₁ : ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hv')).app (op ⦋0⦌) s₁') =
          (f ≫ g).app (op ⦋0⦌) x'),
      (homotopyCategoryULiftDown.{u + 2} C₂.1).map
          ((mapHomotopyCategory (eqToHom (congrArg ambientPresheaf.{u + 1}.value hv'))).map
            (homMk d')) =
        eqToHom (congrArg HomotopyCategory.mk hs₀) ≫
          (natIsoOfHomEdge e' ≪≫ eqToIso (map_comp_eq f g)).hom.app (HomotopyCategory.mk x') ≫
          eqToHom (congrArg HomotopyCategory.mk hs₁.symm) := by
  subst hv' hz'
  intro x'
  have hIdR : evalAtVertex (K := catInfinity.lift C₀) (ULift.up x') (catInfinity.lift C₂) ≫
      eqToHom (congrArg ambientPresheaf.{u + 1}.value
        (rfl : (op C₂ : ambientOppositeQuasicategories.{u + 1}) = op C₂)) =
      evalAtVertex (K := catInfinity.lift C₀) (ULift.up x') (catInfinity.lift C₂) := by
    rw [eqToHom_refl]
    exact Category.comp_id _
  have hd'' : SSet.yonedaEquiv.symm d'.edge =
      SSet.yonedaEquiv.symm e'.edge ≫
        catInfinity.homInclusion C₀ C₂ ≫
        evalAtVertex (K := catInfinity.lift C₀) (ULift.up x') (catInfinity.lift C₂) :=
    hd'.trans (congrArg (fun q ↦ SSet.yonedaEquiv.symm e'.edge ≫
      catInfinity.homInclusion C₀ C₂ ≫ q) hIdR)
  obtain ⟨hs₀, hs₁, hHo⟩ := homotopyDown_of_natIsoOfHomEdge_eval e' x' d' hd''
  refine ⟨hs₀, hs₁, ?_⟩
  have hMapId : (mapHomotopyCategory (eqToHom (congrArg ambientPresheaf.{u + 1}.value
      (rfl : (op C₂ : ambientOppositeQuasicategories.{u + 1}) = op C₂)))).map (homMk d') =
      homMk d' :=
    (mapHomotopyCategory_map_homMk _ d').trans (congrArg homMk (Edge.ext rfl))
  have hComp : (natIsoOfHomEdge e' ≪≫ eqToIso (map_comp_eq f g)).hom.app
      (HomotopyCategory.mk x') = (natIsoOfHomEdge e').hom.app (HomotopyCategory.mk x') := by
    simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app, eqToHom_refl,
      Category.comp_id]
  exact (congrArg (homotopyCategoryULiftDown.{u + 2} C₂.1).map hMapId).trans
    (hHo.trans (congrArg (fun m ↦ eqToHom (congrArg HomotopyCategory.mk hs₀) ≫ m ≫
      eqToHom (congrArg HomotopyCategory.mk hs₁.symm)) hComp.symm))

/-- Homotopy-category identification of the top edge produced by `ambientMarkedEvaluation` on
`joinedTopTriangleEdge` with `(natIsoOfTwoSimplex τ hf hg hh).hom.app (HomotopyCategory.mk x)`. -/
private theorem ambientMarkedEvaluation_joinedTop_natIsoOfTwoSimplex
    {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    {t : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    {τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
    (ht : t = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map τ ≫
      catInfinity.oppositeIso.{u + 1}.hom)
    (hf : SSet.stdSimplex.δ (2 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val)
    (hg : SSet.stdSimplex.δ (0 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val)
    (hh : SSet.stdSimplex.δ (1 : Fin 3) ≫ τ = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val)
    {a : ordinals.{u + 2}.obj ⦋3⦌ ⟶ asSCat ambientPresheaf.{u + 1}}
    (ha : ordinals.{u + 2}.map (inl' ⦋2⦌ ⦋0⦌) ≫ a =
      SSet.yonedaEquiv t ≫ SimplicialPresheaf.Correspondence.inclusion ambientPresheaf.{u + 1})
    {v z : ambientOppositeQuasicategories.{u + 1}}
    (ax : a.obj ⟨⊥⟩ = old ambientPresheaf.{u + 1} v)
    (a₂ : a.obj ⟨ULift.up 2⟩ = old ambientPresheaf.{u + 1} z)
    (p : (ambientPresheaf.{u + 1}.value z) _⦋0⦌)
    {s₀ s₁ : (ambientPresheaf.{u + 1}.value v) _⦋0⦌} (d : Edge s₀ s₁)
    (hd : SSet.yonedaEquiv.symm d.edge =
      ambientPresheaf.{u + 1}.translateSimplex (joinedTopTriangleEdge ≫ homMap a ax a₂)
        (SSet.const p)) :
    let hv := (ambientJoinedVertex_of_boundary ht hh ha ax a₂).1
    let hz := (ambientJoinedVertex_of_boundary ht hh ha ax a₂).2
    let x : C₀.1 _⦋0⦌ :=
      ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz)).app (op ⦋0⦌) p)
    ∃ (hs₀ : ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hv)).app (op ⦋0⦌) s₀) =
          h.app (op ⦋0⦌) x)
      (hs₁ : ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hv)).app (op ⦋0⦌) s₁) =
          (f ≫ g).app (op ⦋0⦌) x),
      (homotopyCategoryULiftDown.{u + 2} C₂.1).map
          ((mapHomotopyCategory (eqToHom (congrArg ambientPresheaf.{u + 1}.value hv))).map
            (homMk d)) =
        eqToHom (congrArg HomotopyCategory.mk hs₀) ≫
          (natIsoOfTwoSimplex τ hf hg hh).hom.app (HomotopyCategory.mk x) ≫
          eqToHom (congrArg HomotopyCategory.mk hs₁.symm) := by
  intro hv hz x
  obtain ⟨hs₀, hs₁, hEq⟩ := ambientJoinedTop_natIsoOfHomEdge f g h hv hz p d _
    (hd.trans (ambientMarkedEvaluation_joinedTop_twoSimplexEquiv ht hf hg hh ha ax a₂ p))
  exact ⟨hs₀, hs₁, hEq.trans (congrArg
    (fun I : mapHomotopyCategory h ≅ mapHomotopyCategory f ⋙ mapHomotopyCategory g ↦
      eqToHom (congrArg HomotopyCategory.mk hs₀) ≫ I.hom.app (HomotopyCategory.mk x) ≫
        eqToHom (congrArg HomotopyCategory.mk hs₁.symm))
    (natIsoOfTwoSimplex_eq_natIsoOfHomEdge τ hf hg hh).symm)⟩

set_option backward.isDefEq.respectTransparency false in
-- Moving witness: on Δ[1] the action of `ambientMarkedEvaluation` on the identity functor at its
-- two distinct vertices evaluates to two distinct 1-simplices.
example :
    let I : SmallQuasicategory.{u + 1} := ⟨Δ[1], inferInstance⟩
    let v : ambientOppositeQuasicategories.{u + 1} := op I
    let g : (Δ[1] : SSet.{u + 2}) ⟶ (v ⟶[SSet.{u + 2}] v) :=
      SSet.const ((catInfinity.homVertexEquiv I I).symm (𝟙 I.1))
    ambientPresheaf.{u + 1}.translateSimplex g
        (SSet.const (ULift.up (SSet.stdSimplex.obj₀Equiv.symm 0))) ≠
      ambientPresheaf.{u + 1}.translateSimplex g
        (SSet.const (ULift.up (SSet.stdSimplex.obj₀Equiv.symm 1))) := by
  intro I v g h
  rw [ambientPresheaf_translateSimplex_const, ambientPresheaf_translateSimplex_const] at h
  have hJ : J v v = catInfinity.homInclusion I I := rfl
  have h0 := congrArg (fun k ↦ SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ k)) h
  dsimp only [g] at h0
  rw [hJ, ← Category.assoc, ← Category.assoc, SSet.comp_const,
    SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const,
    ← Category.assoc, ← Category.assoc, SSet.comp_const,
    SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const] at h0
  change (evalAtVertex (ULift.up (SSet.stdSimplex.obj₀Equiv.symm 0)) (catInfinity.lift I)).app
      (op ⦋0⦌) ((catInfinity.homInclusion I I).app (op ⦋0⦌)
        ((catInfinity.homVertexEquiv I I).symm (𝟙 I.1))) =
    (evalAtVertex (ULift.up (SSet.stdSimplex.obj₀Equiv.symm 1)) (catInfinity.lift I)).app
      (op ⦋0⦌) ((catInfinity.homInclusion I I).app (op ⦋0⦌)
        ((catInfinity.homVertexEquiv I I).symm (𝟙 I.1))) at h0
  rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply] at h0
  have hEv₀ := ev_app_funSpaceVert (C := I) (D := I) (𝟙 I.1) (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hEv₁ := ev_app_funSpaceVert (C := I) (D := I) (𝟙 I.1) (SSet.stdSimplex.obj₀Equiv.symm 1)
  have hEq : ULift.up (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u + 1}) _⦋0⦌) =
      ULift.up (SSet.stdSimplex.obj₀Equiv.symm 1) :=
    hEv₀.symm.trans (h0.trans hEv₁)
  exact (by decide : (0 : Fin 2) ≠ 1) (SSet.stdSimplex.obj₀Equiv.symm.injective (ULift.up.inj hEq))

end

end HigherToposTheory.ShiftSection
