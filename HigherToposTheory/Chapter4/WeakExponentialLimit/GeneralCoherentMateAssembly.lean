module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMate
public import HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateFibers
public import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricExponentialAdjunction
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import all HigherToposTheory.Chapter4.WeakExponentialLimit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.Evaluation
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelRealization
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMate
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedMirror
import all LeanFormalizations.Quasicategories.TwistedArrowCenteredFibers
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# The original mapping-family mate for HTT A.3.6.15

On a fixed parameter both twisted arrows in the ordered descent are identity
arrows. The resulting cylinder has the actual adjunction unit as its source
and the original evaluation under the right adjoint as its terminal face.
This identifies the descended map on strict fibers and gives the vertex
transposition on the original evaluation. Transport along both legs of the
twisted index retains this formula for `ProductComparison.matePoint` at the
realized diagonal.

The point-slice lift identifies this evaluation with inverse product transport
followed by the image of the original cocone leg. On homotopy classes the
resulting test maps correspond by adjunction to postcomposition with the
mate. Thus the diagonal equivalence condition is exactly bijectivity of
these tests, without any end-surjectivity or density premise.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite OrderDual SSet
open HigherToposTheory.AdjointFunctorCategories
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w b

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace OrderedEvaluationParameters

variable {A : Type u} [PartialOrder A]

private abbrev orderedDiagonalVertex (i : A) : OrderedEvaluationParameters A :=
  ⟨(i, toDual i, i), le_rfl, le_rfl⟩

private theorem diagonal_middle_vertex (i : A) :
    (nerveOpIso A).hom.app (op ⦋0⦌)
        ((nerveMap (middle (A := A))).app (op ⦋0⦌) (nerveVertex (orderedDiagonalVertex i))) =
      opObjEquiv.symm (nerveVertex i) := by
  apply opObjEquiv.injective
  rw [opObjEquiv.apply_symm_apply]
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro j
  rw [nerveOpIso_hom_app_obj]
  rfl

private theorem upperTwistedLabel_ext {K : SSet.{u}} {a b : K ⟶ T (nerve A)}
    (hs : a ≫ src (nerve A) = b ≫ src (nerve A))
    (ht : a ≫ tgt (nerve A) = b ≫ tgt (nerve A)) : a = b := by
  let : opFunctor.IsEquivalence := opEquivalence.isEquivalence_functor
  let := mono_twistedArrowProjection_nerve A
  apply (cancel_mono (opFunctor.map (twistedArrowProjection (nerve A)))).1
  apply (cancel_mono (Limits.prodComparison opFunctor (nerve A) (nerve A).op)).1
  apply Limits.prod.hom_ext
  · simpa only [Category.assoc, Limits.prodComparison_fst,
      ← Functor.map_comp, twistedArrowProjection_fst, src] using hs
  · simp only [Category.assoc, Limits.prodComparison_snd,
      ← Functor.map_comp, twistedArrowProjection_snd]
    apply (cancel_mono (opFunctorCompOpFunctorIso.hom.app (nerve A))).1
    simpa only [tgt, Category.assoc] using ht

private def identityParameter {B : SSet.{u}} (i : B _⦋0⦌) : Δ[0] ⟶ twistedArrow B :=
  SSet.const (SSet.Edge.id i).edge

private theorem identityParameter_source {B : SSet.{u}} (i : B _⦋0⦌) :
    identityParameter i ≫ twistedArrowSource B = SSet.const i := by
  rw [identityParameter, SSet.const_comp, (twistedArrow_endpoints (SSet.Edge.id i)).1]

private theorem identityParameter_target {B : SSet.{u}} (i : B _⦋0⦌) :
    identityParameter i ≫ twistedArrowTarget B = SSet.const (opObjEquiv.symm i) := by
  rw [identityParameter, SSet.const_comp]
  congr 1
  apply opObjEquiv.injective
  rw [Equiv.apply_symm_apply, (twistedArrow_endpoints (SSet.Edge.id i)).2]

private theorem upperTwistedParameter_diagonal (i : A) :
    SSet.const (nerveVertex (orderedDiagonalVertex i)) ≫ upperTwistedParameter =
      twistedPoint ≫ Tmap (SSet.const (nerveVertex i)) := by
  apply upperTwistedLabel_ext
  · rw [Category.assoc, upperTwistedParameter_source, Category.assoc, src_naturality,
      ← Category.assoc twistedPoint, twistedPoint_src, op_const_map, SSet.comp_const]
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
    rw [diagonal_middle_vertex]
  · rw [Category.assoc, upperTwistedParameter_target, Category.assoc, tgt_naturality,
      ← Category.assoc twistedPoint, twistedPoint_tgt, Category.id_comp]
    rw [SSet.const_comp]
    rfl

private theorem lowerTwistedParameter_diagonal (i : A) :
    SSet.const (nerveVertex (orderedDiagonalVertex i)) ≫ lowerTwistedParameter =
      identityParameter (opObjEquiv.symm (nerveVertex i)) := by
  let := mono_twistedArrowProjection_nerve A
  apply (cancel_mono (twistedArrowOppositeIso (nerve A)).inv).1
  apply (cancel_mono (twistedArrowProjection (nerve A))).1
  have hs : (twistedArrowOppositeIso (nerve A)).inv ≫ twistedArrowSource (nerve A) =
      twistedArrowTarget (nerve A).op ≫ opFunctorCompOpFunctorIso.hom.app (nerve A) := by
    rw [← twistedArrowOppositeIso_target, Iso.inv_hom_id_assoc]
  have ht : (twistedArrowOppositeIso (nerve A)).inv ≫ twistedArrowTarget (nerve A) =
      twistedArrowSource (nerve A).op := by
    rw [← twistedArrowOppositeIso_source, Iso.inv_hom_id_assoc]
  apply Limits.prod.hom_ext
  · have h : (SSet.const (nerveVertex (orderedDiagonalVertex i)) ≫ lowerTwistedParameter) ≫
        ((twistedArrowOppositeIso (nerve A)).inv ≫ twistedArrowSource (nerve A)) =
      identityParameter (opObjEquiv.symm (nerveVertex i)) ≫
        ((twistedArrowOppositeIso (nerve A)).inv ≫ twistedArrowSource (nerve A)) := by
      rw [hs, Category.assoc, lowerTwistedParameter_target, ← Category.assoc (identityParameter _),
        identityParameter_target]
      rw [SSet.const_comp, SSet.const_comp]
      rfl
    simpa only [Category.assoc, twistedArrowProjection_fst] using h
  · have h : (SSet.const (nerveVertex (orderedDiagonalVertex i)) ≫ lowerTwistedParameter) ≫
        ((twistedArrowOppositeIso (nerve A)).inv ≫ twistedArrowTarget (nerve A)) =
      identityParameter (opObjEquiv.symm (nerveVertex i)) ≫
        ((twistedArrowOppositeIso (nerve A)).inv ≫ twistedArrowTarget (nerve A)) := by
      rw [ht, Category.assoc, lowerTwistedParameter_source, identityParameter_source]
      rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
      rw [diagonal_middle_vertex]
    simpa only [Category.assoc, twistedArrowProjection_snd] using h

end OrderedEvaluationParameters

section DiagonalTerminal

open OrderedEvaluationParameters

private theorem twistedMap_const {B D : SSet.{u}} (b : D _⦋0⦌) :
    twistedMap (SSet.const b : B ⟶ D) =
      SSet.const (SSet.Edge.id b).edge := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro _
  change D.map ((twistedArrowOrdinal.obj d).const ⦋0⦌ 0).op b =
    D.map (twistedArrowOrdinal.map (d.const ⦋0⦌ 0)).op
      (D.map (SimplexCategory.σ (0 : Fin 1)).op b)
  have e : (twistedArrowOrdinal.map (d.const ⦋0⦌ 0) ≫ SimplexCategory.σ (0 : Fin 1) :
      twistedArrowOrdinal.obj d ⟶ ⦋0⦌) =
      (twistedArrowOrdinal.obj d).const ⦋0⦌ 0 := Subsingleton.elim _ _
  have h := D.map_comp (SimplexCategory.σ (0 : Fin 1)).op
    (twistedArrowOrdinal.map (d.const ⦋0⦌ 0)).op
  rw [← op_comp, e] at h
  exact congrArg (fun f ↦ f b) h

private theorem twistedMap_comp {B D E : SSet.{u}} (f : B ⟶ D) (g : D ⟶ E) :
    twistedMap (f ≫ g) = twistedMap f ≫ twistedMap g := rfl

private theorem twistedMap_atConstPoint {B D K : SSet.{u}} (b : D _⦋0⦌)
    (a : K ⟶ twistedArrow B) :
    a ≫ twistedMap (atPoint B (SSet.const b)) =
      lift a (stdSimplex.isTerminalObj₀.from K ≫ identityParameter b) ≫ twistedPair B D := by
  have h := twistedMap_const (B := B) b
  have hs : stdSimplex.isTerminalObj₀.from K ≫ identityParameter b =
      a ≫ twistedMap (SSet.const b : B ⟶ D) := by
    rw [h, identityParameter, SSet.comp_const, SSet.comp_const]
  rw [hs]
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro _
  rfl

variable {B C K : SSet.{u}} [C.Quasicategory] {mul : C ⊗ C ⟶ C}

private theorem ProductAdjointFamily.twistedEvaluationArrow_atConstPoint
    (P : ProductAdjointFamily mul) (Y : B ⟶ C) (i : B _⦋0⦌)
    (a : K ⟶ twistedArrow C) :
    P.twistedEvaluationArrow Y a
      (stdSimplex.isTerminalObj₀.from K ≫ identityParameter (opObjEquiv.symm i)) =
        a ≫ twistedMap (rightAt (P.paired ≫ rightEndpoint C C) (SSet.const i ≫ Y)) := by
  rw [ProductAdjointFamily.twistedEvaluationArrow, ← Category.assoc, ← twistedMap_atConstPoint,
    rightAt, Functor.map_comp, op_const_map, ← Category.assoc opPoint, SSet.comp_const,
    Category.assoc a, ← twistedMap_comp, ← Category.assoc, atPoint_whisker]

end DiagonalTerminal

section DiagonalTransport

open OrderedEvaluationParameters

variable {A : Type u} [PartialOrder A] {C E K : SSet.{u}} [C.Quasicategory]
variable {mul : C ⊗ C ⟶ C} (P : ProductAdjointFamily mul)
variable (r : E ⟶ nerve A) (z : E ⟶ C) (Y : nerve A ⟶ C)
variable (a : E ⟶ twistedArrow C)
variable (ha : a ≫ twistedArrowSource C = lift z (r ≫ Y) ≫ mul)
variable (i : A) (k : K ⟶ E) (hk : k ≫ r = SSet.const (nerveVertex i))

private theorem twistedEvaluationUnitAlong_restrict {Q B : SSet.{u}} (d : K ⟶ Q)
    (y : B ⟶ C) (w : Q ⟶ C) (parameter : Q ⟶ T B) :
    (d ▷ Δ[1]) ≫ (P.twistedEvaluationUnitAlong y w parameter).h =
      (P.twistedEvaluationUnitAlong y (d ≫ w) (d ≫ parameter)).h := by
  change (d ▷ Δ[1]) ≫ (lift w parameter ▷ Δ[1]) ≫ _ =
    (lift (d ≫ w) (d ≫ parameter) ▷ Δ[1]) ≫ _
  rw [← MonoidalCategory.comp_whiskerRight_assoc, comp_lift]

private theorem diagonalAt_upper :
    orderedEvaluationDiagonalAt r i k hk ≫ pullback.fst _ _ ≫ upperTwistedParameter =
      stdSimplex.isTerminalObj₀.from K ≫ twistedPoint ≫ Tmap (SSet.const (nerveVertex i)) := by
  rw [← Category.assoc, orderedEvaluationDiagonalAt, pullback.lift_fst]
  let v : Δ[0] ⟶ nerve (OrderedEvaluationParameters A) := SSet.const (nerveVertex (orderedDiagonalVertex i))
  have h : (SSet.const (X := K) (nerveVertex (orderedDiagonalVertex i))) ≫ upperTwistedParameter (A := A) =
      (stdSimplex.isTerminalObj₀.from K ≫ v) ≫ upperTwistedParameter (A := A) := rfl
  rw [h, Category.assoc]
  simpa only [Category.assoc] using
    congrArg (stdSimplex.isTerminalObj₀.from K ≫ ·) (upperTwistedParameter_diagonal i)

private theorem diagonalAt_lower :
    orderedEvaluationDiagonalAt r i k hk ≫ pullback.fst _ _ ≫ lowerTwistedParameter =
      stdSimplex.isTerminalObj₀.from K ≫ identityParameter (opObjEquiv.symm (nerveVertex i)) := by
  rw [← Category.assoc, orderedEvaluationDiagonalAt, pullback.lift_fst]
  let v : Δ[0] ⟶ nerve (OrderedEvaluationParameters A) := SSet.const (nerveVertex (orderedDiagonalVertex i))
  have h : (SSet.const (X := K) (nerveVertex (orderedDiagonalVertex i))) ≫ lowerTwistedParameter (A := A) =
      (stdSimplex.isTerminalObj₀.from K ≫ v) ≫ lowerTwistedParameter (A := A) := rfl
  rw [h, Category.assoc]
  simpa only [Category.assoc] using
    congrArg (stdSimplex.isTerminalObj₀.from K ≫ ·) (lowerTwistedParameter_diagonal i)

private theorem exists_diagonalEvaluationCylinder (w : C _⦋0⦌)
    (hw : k ≫ z = SSet.const w)
    (η : AdjunctionUnitTransformation
      (atPoint C (SSet.const (nerveVertex i) ≫ Y) ≫ mul)
      (rightAt (P.paired ≫ rightEndpoint C C) (SSet.const (nerveVertex i) ≫ Y)))
    (hη : η.h = ((familyOfPairedMap P.paired).unit (SSet.const (nerveVertex i) ≫ Y)).h) :
    let R := rightAt (P.paired ≫ rightEndpoint C C) (SSet.const (nerveVertex i) ≫ Y)
    ∃ H : K ⊗ Δ[1] ⟶ twistedArrow C,
      SSet.ι₀ ≫ H = orderedEvaluationDiagonalAt r i k hk ≫ orderedEvaluationTransport r P z Y a ha ∧
      SSet.ι₁ ≫ H = k ≫ a ≫ twistedMap R ∧
      H ≫ twistedArrowSource C = snd K Δ[1] ≫ SSet.yonedaEquiv.symm (η.component w).edge ∧
      H ≫ twistedArrowTarget C = fst K Δ[1] ≫ k ≫ a ≫ twistedMap R ≫ twistedArrowTarget C := by
  let R := rightAt (P.paired ≫ rightEndpoint C C) (SSet.const (nerveVertex i) ≫ Y)
  let t := orderedEvaluationDiagonalAt r i k hk
  let M := P.twistedEvaluationTransportAlong Y
    (pullback.snd (nerveMap (upper (A := A))) r ≫ z)
    (pullback.fst _ _ ≫ upperTwistedParameter)
    (pullback.snd (nerveMap (upper (A := A))) r ≫ a) (pullback.fst _ _ ≫ lowerTwistedParameter)
    (orderedEvaluation_source r z Y a ha) (orderedEvaluation_parameter r)
  let H := (t ▷ Δ[1]) ≫ M.cylinder
  have ht : t ≫ P.twistedEvaluationArrow Y
      (pullback.snd (nerveMap (upper (A := A))) r ≫ a) (pullback.fst _ _ ≫ lowerTwistedParameter) =
        k ≫ a ≫ twistedMap R := by
    unfold ProductAdjointFamily.twistedEvaluationArrow
    rw [← Category.assoc, ← Category.assoc, comp_lift]
    simp only [Category.assoc, t, orderedEvaluationDiagonalAt_snd_assoc, diagonalAt_lower]
    change P.twistedEvaluationArrow Y (k ≫ a)
      (stdSimplex.isTerminalObj₀.from K ≫ identityParameter (opObjEquiv.symm (nerveVertex i))) = _
    rw [P.twistedEvaluationArrow_atConstPoint, Category.assoc]
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · change SSet.ι₀ ≫ (t ▷ Δ[1]) ≫ M.cylinder = t ≫ M.initial
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc]
    rfl
  · change SSet.ι₁ ≫ (t ▷ Δ[1]) ≫ M.cylinder = _
    have ht₁ : SSet.ι₁ ≫ M.cylinder = _ := M.terminal
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, ht₁]
    exact ht
  · change (t ▷ Δ[1]) ≫ M.cylinder ≫ twistedArrowSource C = _
    rw [M.source, twistedEvaluationUnitAlong_restrict]
    let F (w : K ⟶ C) (p : K ⟶ T (nerve A)) := (P.twistedEvaluationUnitAlong Y w p).h
    change F (t ≫ pullback.snd _ _ ≫ z) (t ≫ pullback.fst _ _ ≫ upperTwistedParameter) = _
    have hz : t ≫ pullback.snd _ _ ≫ z = SSet.const w :=
      (orderedEvaluationDiagonalAt_snd_assoc r i k hk z).trans hw
    rw [hz, diagonalAt_upper r i k hk]
    dsimp only [F]
    rw [P.twistedEvaluationUnitAlong_atPoint, ← hη, η.component_yoneda]
    rw [← Category.assoc, IntervalCorrespondence.intervalEdge]
    congr 1
  · change (t ▷ Δ[1]) ≫ M.cylinder ≫ twistedArrowTarget C = _
    rw [M.target, whiskerRight_fst_assoc, ← Category.assoc t, ht]
    rfl

end DiagonalTransport

section StrictFiberAssembly

variable {B C : SSet.{u}}

private theorem pullback_congrRight_hom_fst {D E F : SSet.{u}}
    (p : D ⟶ F) {f g : E ⟶ F} (h : f = g) :
    (pullback.congrHom (f₁ := p) rfl h).hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
  subst g
  exact pullback.lift_fst _ _ _

private def mappingFamilyFiberIso (S : B ⟶ C) (T : B ⟶ C.op) (v : Δ[0] ⟶ B)
    (a b : C _⦋0⦌)
    (hS : v ≫ S = SSet.const a) (hT : v ≫ T = SSet.const (opObjEquiv.symm b)) :
    pullback (pullback.snd (twistedArrowProjection C) (Limits.prod.lift S T)) v ≅
      twistedArrowFiber a b := by
  refine pullbackLeftPullbackSndIso _ _ _ ≪≫ pullback.congrHom rfl ?_
  apply Limits.prod.hom_ext
  · simpa only [Category.assoc, Limits.prod.lift_fst] using hS
  · simpa only [Category.assoc, Limits.prod.lift_snd] using hT

@[reassoc]
private theorem mappingFamilyFiberIso_hom_inclusion (S : B ⟶ C) (T : B ⟶ C.op) (v : Δ[0] ⟶ B)
    (a b : C _⦋0⦌)
    (hS : v ≫ S = SSet.const a) (hT : v ≫ T = SSet.const (opObjEquiv.symm b)) :
    (mappingFamilyFiberIso S T v a b hS hT).hom ≫ twistedArrowFiberInclusion a b =
      pullback.fst _ v ≫ pullback.fst _ (Limits.prod.lift S T) := by
  change (mappingFamilyFiberIso S T v a b hS hT).hom ≫ pullback.fst _ _ = _
  unfold mappingFamilyFiberIso
  rw [Iso.trans_hom, Category.assoc, pullback_congrRight_hom_fst,
    pullbackLeftPullbackSndIso_hom_fst]

private theorem mappingFamilyFiberIso_inv_inclusion (S : B ⟶ C) (T : B ⟶ C.op) (v : Δ[0] ⟶ B)
    (a b : C _⦋0⦌)
    (hS : v ≫ S = SSet.const a) (hT : v ≫ T = SSet.const (opObjEquiv.symm b)) :
    (mappingFamilyFiberIso S T v a b hS hT).inv ≫ pullback.fst _ v ≫
      pullback.fst _ (Limits.prod.lift S T) = twistedArrowFiberInclusion a b := by
  rw [← mappingFamilyFiberIso_hom_inclusion S T v a b hS hT, Iso.inv_hom_id_assoc]

private theorem geometricHomotopy_of_coherentStrictFiberCylinder {D K : SSet.{u}}
    (p : C ⟶ D) (v : Δ[0] ⟶ D) (f g : K ⟶ pullback p v) (H : K ⊗ coherentIso ⟶ C)
    (h₀ : lift (𝟙 K) (SSet.const coherentIso.x₀) ≫ H = f ≫ pullback.fst _ _)
    (h₁ : lift (𝟙 K) (SSet.const coherentIso.x₁) ≫ H = g ≫ pullback.fst _ _)
    (hH : H ≫ p = stdSimplex.isTerminalObj₀.from (K ⊗ coherentIso) ≫ v) :
    toKanHomotopyCategory.map f = toKanHomotopyCategory.map g := by
  let L := pullback.lift H (stdSimplex.isTerminalObj₀.from (K ⊗ coherentIso)) hH
  have hFace (w : coherentIso _⦋0⦌) (q : K ⟶ pullback p v)
      (h : lift (𝟙 K) (SSet.const w) ≫ H = q ≫ pullback.fst _ _) :
      lift (𝟙 K) (SSet.const w) ≫ L = q := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, L, pullback.lift_fst] using h
    · apply stdSimplex.isTerminalObj₀.hom_ext
  exact map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
    (fun _ _ _ hi ↦
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (simplicialGeometricWeakEquivalences_of_anodyneExtensions hi))
    (homotopyOfCoherentCylinder L (hFace _ _ h₀) (hFace _ _ h₁))

end StrictFiberAssembly

section VertexComposition

variable {C : SSet.{u}}

private theorem point_as_const (f : Δ[0] ⟶ C) :
    f = SSet.const (SSet.yonedaEquiv f) :=
  (SSet.yonedaEquiv.symm_apply_apply f).symm.trans (SSet.yonedaEquiv_symm_zero _)

private def edgeOfTwistedPoint (f : Δ[0] ⟶ twistedArrow C) (v w : C _⦋0⦌)
    (hv : f ≫ twistedArrowSource C = SSet.const v)
    (hw : f ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm w)) : C.Edge v w := by
  let s := SSet.yonedaEquiv f
  let e : C.Edge (C.δ 1 s) (C.δ 0 s) := ⟨s, rfl, rfl⟩
  have h := twistedArrow_endpoints e
  refine ⟨s, h.1.symm.trans ?_, h.2.symm.trans ?_⟩
  · change (twistedArrowSource C).app _ (SSet.yonedaEquiv f) = v
    rw [← SSet.yonedaEquiv_comp, hv, SSet.yonedaEquiv_const]
  · change opObjEquiv ((twistedArrowTarget C).app _ (SSet.yonedaEquiv f)) = w
    rw [← SSet.yonedaEquiv_comp, hw, SSet.yonedaEquiv_const, opObjEquiv.apply_symm_apply]

private theorem const_yonedaEquiv_edge (v : C _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const (X := Δ[1]) v) = (SSet.Edge.id v).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, SSet.Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem twistedInterval_compStruct [C.Quasicategory]
    (J : Δ[1] ⟶ twistedArrow C) {u v w : C _⦋0⦌}
    (first : C.Edge u v) (last : C.Edge v w) (long : C.Edge u w)
    (hSource : J ≫ twistedArrowSource C = SSet.yonedaEquiv.symm first.edge)
    (hTarget : J ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm w))
    (h₁ : stdSimplex.δ (0 : Fin 2) ≫ J = SSet.const last.edge)
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ J = SSet.const long.edge) :
    Nonempty (first.CompStruct last long) := by
  apply twistedArrow_constTarget_compStruct (SSet.yonedaEquiv J) first last long
  · rw [← SSet.yonedaEquiv_comp, hSource, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, hTarget, opObjEquiv_yonedaEquiv_const,
      opObjEquiv.apply_symm_apply, const_yonedaEquiv_edge]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, SSet.yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, SSet.yonedaEquiv_const]

private def pointInterval : Δ[1] ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1] :=
  lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1])

private theorem pointInterval_face₀ : stdSimplex.δ (1 : Fin 2) ≫ pointInterval = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply stdSimplex.isTerminalObj₀.hom_ext
  · rw [Category.assoc, pointInterval, lift_snd, Category.comp_id, SSet.ι₀_snd]
    exact stdSimplex.δ_one_eq_const

private theorem pointInterval_face₁ : stdSimplex.δ (0 : Fin 2) ≫ pointInterval = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply stdSimplex.isTerminalObj₀.hom_ext
  · rw [Category.assoc, pointInterval, lift_snd, Category.comp_id, SSet.ι₁_snd]
    exact stdSimplex.δ_zero_eq_const

private theorem twistedPointCylinder_compStruct [C.Quasicategory]
    (J : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ twistedArrow C) {u v w : C _⦋0⦌}
    (first : C.Edge u v) (last : C.Edge v w) (long : C.Edge u w)
    (hSource : J ≫ twistedArrowSource C = snd _ _ ≫ SSet.yonedaEquiv.symm first.edge)
    (hTarget : J ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm w))
    (h₁ : SSet.ι₁ ≫ J = SSet.const last.edge)
    (h₀ : SSet.ι₀ ≫ J = SSet.const long.edge) :
    Nonempty (first.CompStruct last long) := by
  apply twistedInterval_compStruct (pointInterval ≫ J) first last long
  · rw [Category.assoc, hSource, pointInterval, lift_snd_assoc, Category.id_comp]
  · rw [Category.assoc, hTarget, SSet.comp_const]
  · rw [← Category.assoc, pointInterval_face₁, h₁]
  · rw [← Category.assoc, pointInterval_face₀, h₀]

end VertexComposition

section EndMate

variable {A : Type u} [PartialOrder A] {B C : SSet.{u}}
variable [B.Quasicategory] [C.Quasicategory] {mul : C ⊗ C ⟶ C}
variable (P : ProductAdjointFamily mul) (ρ : B ⟶ nerve A)
variable (Z : B ⟶ C) (Y : nerve A ⟶ C) (x : C _⦋0⦌)

omit [C.Quasicategory] in
private theorem fixedProduct_const_eval (p : (Δ[0] : SSet.{u}) ⟶ C)
    (v : C _⦋0⦌) :
    lift (SSet.const v : Δ[0] ⟶ C) p ≫ mul =
      SSet.const ((atPoint C p ≫ mul).app (op ⦋0⦌) v) := by
  have h : (SSet.const v : Δ[0] ⟶ C) ≫ atPoint C p = lift (SSet.const v) p := by
    unfold atPoint
    rw [comp_lift, Category.comp_id, ← Category.assoc]
    have ht : (SSet.const v : Δ[0] ⟶ C) ≫ stdSimplex.isTerminalObj₀.from C = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [ht, Category.id_comp]
  rw [← h, Category.assoc, SSet.const_comp]

private theorem const_oppositeExponential (p : (Δ[0] : SSet.{u}) ⟶ C) :
    p ≫ oppositeExponential (P.exponential x) =
      SSet.const (opObjEquiv.symm ((rightAt (P.paired ≫ rightEndpoint C C) p).app (op ⦋0⦌) x)) := by
  let y := SSet.yonedaEquiv p
  have hp : SSet.yonedaEquiv.symm y = p := SSet.yonedaEquiv.symm_apply_apply p
  conv_lhs => rw [← hp, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  congr 1
  apply opObjEquiv.injective
  rw [opObjEquiv.apply_symm_apply, oppositeExponential_vertex, P.exponential_app_vertex, hp]

local notation "sourceDiagram" => lift Z (ρ ≫ Y) ≫ mul
local notation "sourceTarget" => SSet.const (opObjEquiv.symm x)
local notation "mateTarget" => ρ ≫ Y ≫ oppositeExponential (P.exponential x)

/-- The ordered descent of the original evaluation gives a map between
the original mapping families which is an equivalence on strict fibers.
On every vertex of the input family, it transposes the specified evaluation
using the unit of the original paired adjunction. -/
theorem exists_generalOriginalProductTransposition :
    Nonempty (OriginalProductTransposition P x Z (ρ ≫ Y)) := by
  let S := sourceDiagram
  let T : B ⟶ C.op := sourceTarget
  let T' := mateTarget
  let E := MappingFamily S T
  let E' := MappingFamily Z T'
  let q : E ⟶ B := pullback.snd _ _
  let q' : E' ⟶ B := pullback.snd _ _
  let a : E ⟶ twistedArrow C := pullback.fst _ _
  let r := q ≫ ρ
  let z := q ≫ Z
  have ha : a ≫ twistedArrowSource C = lift z (r ≫ Y) ≫ mul := by
    rw [← twistedArrowProjection_fst, ← Category.assoc, pullback.condition,
      Category.assoc, Limits.prod.lift_fst]
    change q ≫ lift Z (ρ ≫ Y) ≫ mul = _
    rw [← Category.assoc, comp_lift, Category.assoc]
  have hT : a ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x) := by
    rw [← twistedArrowProjection_snd, ← Category.assoc, pullback.condition,
      Category.assoc, Limits.prod.lift_snd, SSet.comp_const]
  have : InnerFibration q := (innerFibration_iff _).2
    (rightFibrations_le_innerFibrations _ (mappingFamily_rightFibration S T))
  let : E.Quasicategory := quasicategory_of_innerFibration q
  obtain ⟨m, hm, hH⟩ := exists_diagonalEvaluationMate r P z Y x a ha hT
  have hm' : m ≫ twistedArrowProjection C = q ≫ Limits.prod.lift Z T' := by
    rw [hm]
    apply Limits.prod.hom_ext <;>
      simp only [Category.assoc, Limits.prod.lift_fst, Limits.prod.lift_snd, z, r, T']
  let F : E ⟶ E' := pullback.lift m q hm'
  have hF : F ≫ q' = q := pullback.lift_snd _ _ _
  refine (fun he ht ↦ ⟨⟨⟨EndMate.ofFiberwise F hF he, ht⟩, he⟩⟩) ?_ ?_
  intro v
  change HasSimplicialHomotopyInverse (vertexFiberMap q q' F hF v)
  let w := SSet.yonedaEquiv (v ≫ Z)
  have hw : v ≫ Z = SSet.const w :=
    (SSet.yonedaEquiv.symm_apply_apply (v ≫ Z)).symm.trans (SSet.yonedaEquiv_symm_zero w)
  obtain ⟨i, hi⟩ := nerveVertex_surjective (SSet.yonedaEquiv (v ≫ ρ))
  have hi' : v ≫ ρ = SSet.const (nerveVertex i) := by
    rw [← SSet.yonedaEquiv_symm_zero, hi, Equiv.symm_apply_apply]
  let p : Δ[0] ⟶ C := SSet.const (nerveVertex i) ≫ Y
  let L := atPoint C p ≫ mul
  let R := rightAt (P.paired ≫ rightEndpoint C C) p
  obtain ⟨η, hη, hUnit⟩ := P.unitAt p
  have hs : v ≫ S = SSet.const (L.app (op ⦋0⦌) w) := by
    dsimp only [S]
    rw [← Category.assoc, comp_lift, hw, ← Category.assoc, hi']
    exact fixedProduct_const_eval p w
  have ht' : v ≫ T' = SSet.const (opObjEquiv.symm (R.app (op ⦋0⦌) x)) := by
    dsimp only [T']
    rw [← Category.assoc, ← Category.assoc, hi', Category.assoc]
    exact const_oppositeExponential P x p
  let a₀ := L.app (op ⦋0⦌) w
  let b₀ := R.app (op ⦋0⦌) x
  let e := mappingFamilyFiberIso S T v a₀ x hs (SSet.comp_const _ _)
  let e' := mappingFamilyFiberIso Z T' v w b₀ hw ht'
  let K := twistedArrowFiber a₀ x
  let k : K ⟶ E := e.inv ≫ pullback.fst q v
  have hkq : k ≫ q = stdSimplex.isTerminalObj₀.from K ≫ v := by
    dsimp only [k]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ v) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hkρ : k ≫ r = SSet.const (nerveVertex i) := by
    dsimp only [r]
    rw [← Category.assoc, hkq, Category.assoc, hi', SSet.comp_const]
  have hkz : k ≫ z = SSet.const w := by
    dsimp only [z]
    rw [← Category.assoc, hkq, Category.assoc, hw, SSet.comp_const]
  have hka : k ≫ a = twistedArrowFiberInclusion a₀ x := by
    change (e.inv ≫ pullback.fst q v) ≫ pullback.fst _ _ = _
    rw [Category.assoc, mappingFamilyFiberIso_inv_inclusion]
  obtain ⟨J, hJ₀, hJ₁, hJS, hJT⟩ :=
    exists_diagonalEvaluationCylinder P r z Y a ha i k hkρ w hkz η hη
  have hJt : J ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm b₀) := by
    have hRt : twistedArrowFiberInclusion a₀ x ≫ twistedMap R ≫ twistedArrowTarget C =
        SSet.const (opObjEquiv.symm b₀) := by
      rw [twistedMap_target, ← Category.assoc, (TwistedArrowCenteredBoundary.endpoints a₀ x).2,
        SSet.const_comp, opFunctor_map, opObjEquiv.apply_symm_apply]
    rw [hJT, reassoc_of% hka, hRt, SSet.comp_const]
  let c := Limits.prod.lift (SSet.const w : Δ[0] ⟶ C) (SSet.const (opObjEquiv.symm b₀))
  have hJp : SSet.ι₀ ≫ J ≫ twistedArrowProjection C = stdSimplex.isTerminalObj₀.from K ≫ c := by
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, twistedArrowProjection_fst, hJS, c,
        Limits.prod.lift_fst, SSet.comp_const]
      rw [← Category.assoc, SSet.ι₀_snd]
      have h := (η.component w).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero w)
      rw [stdSimplex.δ_one_eq_const] at h
      exact congrArg (stdSimplex.isTerminalObj₀.from K ≫ ·) h
    · simp only [Category.assoc, twistedArrowProjection_snd, hJt, c, Limits.prod.lift_snd,
        SSet.comp_const]
  let g : K ⟶ twistedArrowFiber w b₀ :=
    pullback.lift (SSet.ι₀ ≫ J) (stdSimplex.isTerminalObj₀.from K)
      (by rw [Category.assoc, hJp])
  have hg : g ≫ twistedArrowFiberInclusion w b₀ = SSet.ι₀ ≫ J := pullback.lift_fst _ _ _
  have hgInv : HasSimplicialHomotopyInverse g := by
    apply twistedArrowFiberMate_of_unit η w x hUnit g J hJS hJt hg.symm
    rw [hJ₁, ← Category.assoc k, hka]
  let f' := vertexFiberMap q q' F hF v
  let f := e.inv ≫ f' ≫ e'.hom
  have hf : f ≫ twistedArrowFiberInclusion w b₀ = k ≫ m := by
    have hf' : f' ≫ pullback.fst q' v = pullback.fst q v ≫ F := pullback.lift_fst _ _ _
    have hF₀ : F ≫ pullback.fst _ (Limits.prod.lift Z T') = m := pullback.lift_fst _ _ _
    simp only [f, Category.assoc, e', mappingFamilyFiberIso_hom_inclusion]
    rw [reassoc_of% hf', Category.assoc, hF₀]
  obtain ⟨H, h₀, h₁, hHp⟩ := hH i k hkρ
  have hkLabel : k ≫ Limits.prod.lift z (r ≫ Y ≫ oppositeExponential (P.exponential x)) =
      stdSimplex.isTerminalObj₀.from K ≫ c := by
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, Limits.prod.lift_fst, hkz, c, SSet.comp_const]
    · simp only [Category.assoc, Limits.prod.lift_snd]
      rw [← Category.assoc k, hkρ, ← Category.assoc]
      have hc := const_oppositeExponential P x p
      rw [show ((SSet.const (X := K) (nerveVertex i) ≫ Y) ≫
        oppositeExponential (P.exponential x)) =
          stdSimplex.isTerminalObj₀.from K ≫ p ≫ oppositeExponential (P.exponential x) from rfl, hc]
      simp only [c, Limits.prod.lift_snd, SSet.comp_const]
      rfl
  have hHp' : H ≫ twistedArrowProjection C = stdSimplex.isTerminalObj₀.from (K ⊗ coherentIso) ≫ c := by
    rw [hHp, hkLabel, ← Category.assoc]
    exact congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have eq := geometricHomotopy_of_coherentStrictFiberCylinder (twistedArrowProjection C) c
    f g H (h₀.trans hf.symm) (h₁.trans (hJ₀.symm.trans hg.symm)) hHp'
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : K.KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_twistedArrowProjection C) _
  let : (twistedArrowFiber w b₀).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_twistedArrowProjection C) _
  have hIso : IsIso (toKanHomotopyCategory.map f) := by
    rw [eq]
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan g).2 hgInv
  have hIso' : IsIso (toKanHomotopyCategory.map f') := by
    dsimp only [f] at hIso
    rw [Functor.map_comp, Functor.map_comp] at hIso
    let := (isIso_comp_left_iff (toKanHomotopyCategory.map e.inv) _).1 hIso
    exact (isIso_comp_right_iff _ (toKanHomotopyCategory.map e'.hom)).1 inferInstance
  let : (pullback q v).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (mappingFamily_rightFibration S T) _
  let : (pullback q' v).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (mappingFamily_rightFibration Z T') _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan f').1 hIso'
  intro v
  let b := q.app (op ⦋0⦌) v
  let w := Z.app (op ⦋0⦌) b
  let y := (ρ ≫ Y).app (op ⦋0⦌) b
  let k : Δ[0] ⟶ E := SSet.const v
  have hkz : k ≫ z = SSet.const w := by
    simp only [k, z, SSet.const_comp, NatTrans.comp_app, ConcreteCategory.comp_apply, w, b]
  obtain ⟨i, hi⟩ := nerveVertex_surjective (r.app (op ⦋0⦌) v)
  have hkρ : k ≫ r = SSet.const (nerveVertex i) := by
    simp only [k, SSet.const_comp, hi]
  let p : Δ[0] ⟶ C := SSet.const (nerveVertex i) ≫ Y
  let L := atPoint C p ≫ mul
  let R := rightAt (P.paired ≫ rightEndpoint C C) p
  let target := R.app (op ⦋0⦌) x
  have hp : p = SSet.yonedaEquiv.symm y := by
    have h : k ≫ r ≫ Y = SSet.const y := by
      simp only [k, r, SSet.const_comp, NatTrans.comp_app, ConcreteCategory.comp_apply, y, b]
    rw [← Category.assoc, hkρ] at h
    exact h.trans (SSet.yonedaEquiv_symm_zero y).symm
  obtain ⟨η, hη, hUnit⟩ := P.unitAt p
  obtain ⟨J, hJ₀, hJ₁, hJS, hJT⟩ :=
    exists_diagonalEvaluationCylinder P r z Y a ha i k hkρ w hkz η hη
  have hs : (k ≫ a) ≫ twistedArrowSource C = SSet.const (L.app (op ⦋0⦌) w) := by
    rw [Category.assoc, ha, ← Category.assoc, comp_lift, hkz, ← Category.assoc, hkρ]
    exact fixedProduct_const_eval p w
  have ht : (k ≫ a) ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x) := by
    rw [Category.assoc, hT, SSet.comp_const]
  have hJt : J ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm target) := by
    have hRt : k ≫ a ≫ twistedMap R ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm target) := by
      rw [twistedMap_target, ← Category.assoc, ← Category.assoc, ht, SSet.const_comp,
        opFunctor_map, opObjEquiv.apply_symm_apply]
    rw [hJT, hRt, SSet.comp_const]
  have hGs : (SSet.ι₀ ≫ J) ≫ twistedArrowSource C = SSet.const w := by
    rw [Category.assoc, hJS, ← Category.assoc, SSet.ι₀_snd, ← stdSimplex.δ_one_eq_const,
      (η.component w).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hGt : (SSet.ι₀ ≫ J) ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm target) := by
    rw [Category.assoc, hJt, SSet.comp_const]
  have hmLabels : k ≫ m ≫ twistedArrowProjection C =
      Limits.prod.lift (SSet.const w) (SSet.const (opObjEquiv.symm target)) := by
    rw [hm]
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, Limits.prod.lift_fst, hkz]
    · simp only [Category.assoc, Limits.prod.lift_snd]
      rw [← Category.assoc k, hkρ, ← Category.assoc]
      exact const_oppositeExponential P x p
  have hMs : (k ≫ m) ≫ twistedArrowSource C = SSet.const w := by
    rw [← twistedArrowProjection_fst]
    simpa only [Category.assoc, Limits.prod.lift_fst] using
      congrArg (· ≫ Limits.prod.fst) hmLabels
  have hMt : (k ≫ m) ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm target) := by
    rw [← twistedArrowProjection_snd]
    simpa only [Category.assoc, Limits.prod.lift_snd] using
      congrArg (· ≫ Limits.prod.snd) hmLabels
  let e := edgeOfTwistedPoint (k ≫ a) _ x hs ht
  let g := edgeOfTwistedPoint (SSet.ι₀ ≫ J) w target hGs hGt
  let e' := edgeOfTwistedPoint (k ≫ m) w target hMs hMt
  have hLong : SSet.ι₀ ≫ J = SSet.const g.edge := point_as_const _
  have hLast : SSet.ι₁ ≫ J = SSet.const (e.map R).edge := by
    rw [hJ₁, ← Category.assoc k, point_as_const (k ≫ a), SSet.const_comp]
    rfl
  obtain ⟨c⟩ := twistedPointCylinder_compStruct J (η.component w) (e.map R) g hJS hJt hLast hLong
  obtain ⟨H, hH₀, hH₁, hHp⟩ := hH i k hkρ
  let h := homotopyOfCoherentCylinder H hH₀ (hH₁.trans hJ₀.symm)
  have hh : h.h ≫ twistedArrowProjection C =
      fst _ _ ≫ Limits.prod.lift (SSet.const w) (SSet.const (opObjEquiv.symm target)) := by
    change (_ ◁ _) ≫ H ≫ twistedArrowProjection C = _
    rw [hHp, whiskerLeft_fst_assoc, ← hmLabels, hm]
  have hhS : h.h ≫ twistedArrowSource C = SSet.const w := by
    rw [← twistedArrowProjection_fst, ← Category.assoc, hh, Category.assoc,
      Limits.prod.lift_fst, SSet.comp_const]
  have hhT : h.h ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm target) := by
    rw [← twistedArrowProjection_snd, ← Category.assoc, hh, Category.assoc,
      Limits.prod.lift_snd, SSet.comp_const]
  have hhS' : h.h ≫ twistedArrowSource C =
      snd _ _ ≫ SSet.yonedaEquiv.symm (SSet.Edge.id w).edge := by
    rw [hhS, ← const_yonedaEquiv_edge, Equiv.symm_apply_apply, SSet.comp_const]
  have hh₀ : SSet.ι₀ ≫ h.h = SSet.const e'.edge :=
    h.h₀.trans (point_as_const (k ≫ m))
  have hh₁ : SSet.ι₁ ≫ h.h = SSet.const g.edge := h.h₁.trans hLong
  obtain ⟨c'⟩ := twistedPointCylinder_compStruct h.h (SSet.Edge.id w) g e' hhS' hhT hh₁ hh₀
  have comp : Nonempty ((η.component w).CompStruct (e.map R) e') := by
    apply ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    exact (SSet.HomotopyCategory.homMk_comp_homMk c).trans
      (by simpa using SSet.HomotopyCategory.homMk_comp_homMk c')
  have hF₀ : F ≫ pullback.fst _ (Limits.prod.lift Z T') = m := pullback.lift_fst _ _ _
  change P.Transposes x y w (a.app (op ⦋0⦌) v)
    ((F ≫ pullback.fst _ (Limits.prod.lift Z T')).app (op ⦋0⦌) v)
  rw [hF₀]
  have he : e.edge = a.app (op ⦋0⦌) v := by
    change SSet.yonedaEquiv (k ≫ a) = _
    rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv k = v from SSet.yonedaEquiv_const v]
  have he' : e'.edge = m.app (op ⦋0⦌) v := by
    change SSet.yonedaEquiv (k ≫ m) = _
    rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv k = v from SSet.yonedaEquiv_const v]
  change ∃ (η' : AdjunctionUnitTransformation
    (atPoint C (SSet.yonedaEquiv.symm y) ≫ mul)
    (rightAt (P.paired ≫ rightEndpoint C C) (SSet.yonedaEquiv.symm y))),
      η'.h = ((familyOfPairedMap P.paired).unit (SSet.yonedaEquiv.symm y)).h ∧ η'.IsUnit ∧ _
  rw [← hp]
  exact ⟨η, hη, hUnit, e, e', he, he', comp⟩

/-- Forget just the strict-fiber equivalence, retaining the original mate. -/
theorem exists_generalFixedTargetCoherentMate :
    Nonempty (FixedTargetCoherentMate P x Z (ρ ≫ Y)) :=
  (exists_generalOriginalProductTransposition P ρ Z Y x).map (·.comparison)

end EndMate

section OriginalIndex

variable {A : Type u} [PartialOrder A] {C : SSet.{u}} [C.Quasicategory]
variable {mul : C ⊗ C ⟶ C} (P : ProductAdjointFamily mul) (x : C _⦋0⦌)
variable (Y : nerve A ⟶ C) (Z : nerve Aᵒᵖ ⟶ C)

/-- The coherent mate with its vertex transposition property on the original
twisted-arrow index of HTT A.3.6.15. -/
theorem ProductAdjointFamily.exists_originalFixedTargetCoherentMate :
    Nonempty (FixedTargetCoherentMate P x (twistedArrowSource (nerve Aᵒᵖ) ≫ Z)
      ((twistedIndexIso A).hom ≫ nerveMap (second (A := A)) ≫ Y)) := by
  let p := (twistedIndexIso A).hom
  let : InnerFibration p := (innerFibration_iff p).2 (MorphismProperty.of_isIso _ _)
  let : (twistedArrow (nerve Aᵒᵖ)).Quasicategory := quasicategory_of_innerFibration p
  rw [← Category.assoc p]
  exact exists_generalFixedTargetCoherentMate P (p ≫ nerveMap (second (A := A)))
    (twistedArrowSource (nerve Aᵒᵖ) ≫ Z) Y x

/-- Transport both pullback labels together with the action on sections. In
particular the unit formula refers to the very map obtained by transport. -/
private def ProductAdjointFamily.originalEndMateData :
    let S := (twistedIndexIso A).hom ≫ lift (nerveMap (first (A := A)) ≫ Z)
      (nerveMap (second (A := A)) ≫ Y) ≫ mul
    let T := twistedArrowTarget (nerve Aᵒᵖ) ≫
      opFunctor.map ((nerveOpIso A).hom ≫ opFunctor.map Y ≫ P.exponential x)
    {m : EndMate S (twistedArrowSource (nerve Aᵒᵖ) ≫ Z) (SSet.const (opObjEquiv.symm x)) T //
      ∀ (s : twistedArrow (nerve Aᵒᵖ) ⟶ twistedArrow C)
        (hs : s ≫ twistedArrowSource C = S)
        (ht : s ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x))
        (b : (twistedArrow (nerve Aᵒᵖ)) _⦋0⦌),
        P.Transposes x (((twistedIndexIso A).hom ≫ nerveMap second ≫ Y).app (op ⦋0⦌) b)
          ((twistedArrowSource (nerve Aᵒᵖ) ≫ Z).app (op ⦋0⦌) b) (s.app (op ⦋0⦌) b)
          (MappingEnd.edgeAt (mappingEndPoint s hs ht ≫ m.onEnds) b)} := by
  let m := Classical.choice (P.exists_originalFixedTargetCoherentMate x Y Z)
  dsimp only
  rw [← twistedIndex_exponentialTarget, ← Category.assoc (twistedIndexIso A).hom (lift _ _),
    comp_lift, twistedIndex_source_assoc]
  rw [← Category.assoc (nerveMap second) Y,
    ← Category.assoc (twistedIndexIso A).hom (nerveMap second ≫ Y)]
  exact ⟨m.mate, m.onEnds_transposes⟩

/-- The resulting end mate uses the two original evaluation and exponential
pullbacks of HTT A.3.6.15 in an arbitrary ambient quasicategory. -/
def ProductAdjointFamily.originalEndMate :
    EndMate
      ((twistedIndexIso A).hom ≫ lift (nerveMap (first (A := A)) ≫ Z)
        (nerveMap (second (A := A)) ≫ Y) ≫ mul)
      (twistedArrowSource (nerve Aᵒᵖ) ≫ Z) (SSet.const (opObjEquiv.symm x))
      (twistedArrowTarget (nerve Aᵒᵖ) ≫
        opFunctor.map ((nerveOpIso A).hom ≫ opFunctor.map Y ≫ P.exponential x)) :=
  (P.originalEndMateData x Y Z).val

/-- The actual evaluation end on the printed index is sent to the composite
of the chosen unit with the right adjoint applied to the evaluation. -/
theorem ProductAdjointFamily.originalEndMate_evaluationEnd_transposes
    (e : nerve (Index A) ⟶ PointSlice x)
    (he : e ≫ sliceSource x =
      lift (nerveMap first ≫ Z) (nerveMap second ≫ Y) ≫ mul)
    (b : (twistedArrow (nerve Aᵒᵖ)) _⦋0⦌) :
    P.Transposes x (((twistedIndexIso A).hom ≫ nerveMap second ≫ Y).app (op ⦋0⦌) b)
      ((twistedArrowSource (nerve Aᵒᵖ) ≫ Z).app (op ⦋0⦌) b)
      (((twistedIndexIso A).hom ≫ e ≫ pointOvercategoryToTwistedArrow x).app (op ⦋0⦌) b)
      (MappingEnd.edgeAt (evaluationEnd x e he ≫ (P.originalEndMate x Y Z).onEnds) b) := by
  unfold evaluationEnd
  exact (P.originalEndMateData x Y Z).property _ _ _ b

end OriginalIndex

section Realization

variable {A : Type u} [PartialOrder A] {M : Type v} [Category.{w} M]
  {C : SSet.{max u v w b}} [C.Quasicategory]
  {d : ModelDiagram A M} {r : ModelNerve.{v,w,max u b} M ⟶ C} {mul : C ⊗ C ⟶ C}

/-- The original mate with the exact product and exponential labels required
by `ProductComparison.matePoint` after realization. -/
def ProductAdjointFamily.realizedEndMate (P : ProductAdjointFamily mul)
    (d : ModelDiagram A M) (r : ModelNerve.{v,w,max u b} M ⟶ C) :
    let I := Raised.{u,max v w b} A
    let x := ModelDiagram.realizedX.{u,v,w,b} d r
    EndMate ((twistedIndexIso I).hom ≫ ModelDiagram.productDiagram.{u,v,w,b} d r mul)
      (twistedArrowSource (nerve Iᵒᵖ) ≫ ModelDiagram.realizedZ.{u,v,w,b} d r)
      (SSet.const (opObjEquiv.symm x))
      (twistedArrowTarget (nerve Iᵒᵖ) ≫
        opFunctor.map (ModelDiagram.exponentialDiagram.{u,v,w,b} d r (P.exponential x))) :=
  P.originalEndMate (ModelDiagram.realizedX.{u,v,w,b} d r)
    (ModelDiagram.realizedY.{u,v,w,b} d r) (ModelDiagram.realizedZ.{u,v,w,b} d r)

/-- On the original diagonal `(a,a)`, the edge read from `matePoint` is the
transpose of the transported evaluation at that very label, with the realized
`Y(a)` as parameter and `Z(a)` as source. -/
theorem ProductComparison.matePoint_transposes
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (SSet.HomotopyCategory.homMk
      (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (P : ProductAdjointFamily mul) (a : A) :
    let x := ModelDiagram.realizedX.{u,v,w,b} d r
    let Y := ModelDiagram.realizedY.{u,v,w,b} d r
    let Z := ModelDiagram.realizedZ.{u,v,w,b} d r
    let i : Raised.{u,max v w b} A := ULift.up a
    P.Transposes x (Y.app (op ⦋0⦌) (nerveEquiv.symm i)) (Z.app (op ⦋0⦌) (nerveEquiv.symm (op i)))
      (((p.transport hp).evaluation ≫ pointOvercategoryToTwistedArrow x).app (op ⦋0⦌)
        (nerveEquiv.symm (diagonal i)))
      (MappingEnd.edgeAt (p.matePoint hp (P.exponential x) (P.realizedEndMate.{u,v,w,b} d r))
        (SSet.Edge.id (X := nerve (Raised.{u,max v w b} A)ᵒᵖ) (nerveEquiv.symm (op i))).edge) := by
  intro x Y Z i
  let k : (nerve (Raised.{u,max v w b} A)ᵒᵖ) _⦋0⦌ := nerveEquiv.symm (op i)
  let t := (SSet.Edge.id k).edge
  have h := P.originalEndMate_evaluationEnd_transposes x Y Z
    (p.transport hp).evaluation (p.transport hp).source t
  have hd : (twistedIndexIso _).hom.app (op ⦋0⦌) t = nerveEquiv.symm (diagonal i) := by
    have ht : t = ComposableArrows.mk₁ (𝟙 (op i)) := by
      apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
      intro j
      fin_cases j <;> rfl
    rw [ht, twistedIndexIso_hom_diagonal]
    rfl
  have hs : (twistedArrowSource (nerve (Raised.{u,max v w b} A)ᵒᵖ)).app (op ⦋0⦌) t = k :=
    (twistedArrow_endpoints (SSet.Edge.id k)).1
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, hd, hs] at h
  exact h

end Realization

open MonoidalClosed PointwiseIsomorphisms AugmentedSimplexCategory
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped CategoryTheory.Prod CategoryTheory.Join

section Slice
variable {B C : SSet.{u}}

private theorem atVertex_diagram (F : B ⟶ C) (a : B _⦋0⦌) :
    (PointwiseIsomorphisms.evaluation B C a).app (op ⦋0⦌) (diagramVertex F) = F.app (op ⦋0⦌) a := by
  have h : diagramVertex F = SSet.yonedaEquiv (curry (fst B Δ[0] ≫ F)) := by
    simp only [diagramVertex, functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry', ← curry_natural_left,
      CartesianMonoidalCategory.rightUnitor_hom, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  rw [h, ← SSet.yonedaEquiv_comp, ← PointwiseIsomorphisms.restrict_uncurry, uncurry_curry]
  simp only [PointwiseFirstOuterHorn.atVertex, ← Category.assoc, lift_braiding_hom,
    lift_fst, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

/-- Evaluate a diagram edge with its original vertex labels. -/
def DiagramEdge.component {F G : B ⟶ C} (e : DiagramEdge F G) (a : B _⦋0⦌) :
    C.Edge (F.app (op ⦋0⦌) a) (G.app (op ⦋0⦌) a) :=
  let f := e.map (PointwiseIsomorphisms.evaluation B C a)
  ⟨f.edge, f.src_eq.trans (atVertex_diagram F a), f.tgt_eq.trans (atVertex_diagram G a)⟩

private theorem component_comp {F G H : B ⟶ C} {e : DiagramEdge F G} {f : DiagramEdge G H}
    {g : DiagramEdge F H} (t : e.CompStruct f g) (a : B _⦋0⦌) :
    homMk (DiagramEdge.component e a) ≫ homMk (DiagramEdge.component f a) =
      homMk (DiagramEdge.component g a) := by
  let t' := t.map (PointwiseIsomorphisms.evaluation B C a)
  exact homMk_comp_homMk ⟨t'.simplex, t'.d₂, t'.d₀, t'.d₁⟩

private theorem sliceVertex (x : C _⦋0⦌) (s : (PointSlice x) _⦋0⦌) :
    (pointOvercategoryToTwistedArrow x).app (op ⦋0⦌) s =
      SSet.yonedaEquiv (pointOvercategorySimplexMap (y := x) ⦋0⦌ s) := by
  change SSet.yonedaEquiv (stdSimplex.map (collapseTwistedOrdinal.app ⦋0⦌) ≫ _) = _
  have h : (collapseTwistedOrdinal.app ⦋0⦌ : ⦋1⦌ ⟶ ⦋1⦌) = 𝟙 _ := by ext i; fin_cases i <;> rfl
  rw [h, show stdSimplex.{u}.map (𝟙 (twistedArrowOrdinal.obj ⦋0⦌)) = 𝟙 _ from stdSimplex.map_id _, Category.id_comp]
  rfl

private theorem sliceTriangle {x : C _⦋0⦌} {s t : (PointSlice x) _⦋0⦌}
    (l : (PointSlice x).Edge s t) {z p : C _⦋0⦌} (q : C.Edge z p) (e : C.Edge p x) (g : C.Edge z x)
    (hq : q.edge = (l.map (sliceSource x)).edge)
    (he : e.edge = (pointOvercategoryToTwistedArrow x).app (op ⦋0⦌) t)
    (hg : g.edge = (pointOvercategoryToTwistedArrow x).app (op ⦋0⦌) s) :
    Nonempty (q.CompStruct e g) := by
  let T := pointOvercategorySimplexMap (y := x) ⦋1⦌ l.edge
  refine ⟨SSet.Edge.CompStruct.mk (SSet.yonedaEquiv T) ?_ ?_ ?_⟩
  · rw [hq, ← stdSimplex.yonedaEquiv_δ_comp]
    have h : SimplexCategory.δ (2 : Fin 3) = inl' ⦋1⦌ ⦋0⦌ := by ext i; fin_cases i <;> rfl
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 2) ≫ T) = _
    erw [h, pointOvercategorySimplexMap_inl (y := x) ⦋1⦌ l.edge]
    rfl
  · rw [he, ← l.tgt_eq, sliceVertex, ← stdSimplex.yonedaEquiv_δ_comp]
    have h : SimplexCategory.δ (0 : Fin 3) = suffixPointOrdinal.map (SimplexCategory.δ 0) := by
      ext i; fin_cases i <;> rfl
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ T) = _
    rw [h, ← pointOvercategorySimplexMap_naturality]
    rfl
  · rw [hg, ← l.src_eq, sliceVertex, ← stdSimplex.yonedaEquiv_δ_comp]
    have h : SimplexCategory.δ (1 : Fin 3) = suffixPointOrdinal.map (SimplexCategory.δ 1) := by
      ext i; fin_cases i <;> rfl
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ T) = _
    rw [h, ← pointOvercategorySimplexMap_naturality]
    rfl

private theorem component_simplex {F G : B ⟶ C} (e : DiagramEdge F G) (a : B _⦋0⦌) :
    (DiagramEdge.component e a).edge = SSet.yonedaEquiv
      (lift (SSet.const a) (𝟙 _) ≫ diagramEdgeCylinder e) := by
  change (PointwiseIsomorphisms.evaluation B C a).app _ e.edge = _
  have h := PointwiseIsomorphisms.restrict_uncurry (SSet.yonedaEquiv.symm e.edge) a
  rw [← Category.assoc, PointwiseFirstOuterHorn.atVertex, lift_braiding_hom] at h
  rw [diagramEdgeCylinder, h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The lift in the point slice gives the actual triangle over every label. -/
theorem EvaluationTransport.component_triangle {T P : B ⟶ C} {x : C _⦋0⦌}
    {p : DiagramEdge P T} {σ : B ⟶ PointSlice x} (τ : EvaluationTransport x p σ)
    (a : B _⦋0⦌) (e : C.Edge (P.app (op ⦋0⦌) a) x) (g : C.Edge (T.app (op ⦋0⦌) a) x)
    (he : e.edge = (σ ≫ pointOvercategoryToTwistedArrow x).app (op ⦋0⦌) a)
    (hg : g.edge = (τ.evaluation ≫ pointOvercategoryToTwistedArrow x).app (op ⦋0⦌) a) :
    Nonempty ((DiagramEdge.component τ.inverse a).CompStruct e g) := by
  apply sliceTriangle (DiagramEdge.component τ.lift a) _ _ _ _ he hg
  rw [SSet.Edge.map_edge, component_simplex, component_simplex, ← SSet.yonedaEquiv_comp,
    Category.assoc, diagramEdgeCylinder, diagramEdgeCylinder, ← τ.projects, uncurry_natural_right]

end Slice

section Leg
variable {I : Type u} [SmallCategory I]

private theorem joinLeg (i : I) :
    (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map
      (SSet.yonedaEquiv.symm (nerveEquiv.symm i) ×ₘ 𝟙 Δ[0]) = ordinaryNerveCoconeLeg i := by
  let U := ULift.{u} (Fin (0 + 1))
  let e := SSet.stdSimplex.isoNerve.{u} 0
  let a : Δ[0] ⟶ nerve I := SSet.yonedaEquiv.symm (nerveEquiv.symm i)
  let k : Δ[1] ⟶ nerve (I ⋆ U) := (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (a ×ₘ e.hom) ≫ (nerveJoinIso I U).inv
  have hs : (nerve (I ⋆ U)).δ 1 (SSet.yonedaEquiv k) = nerveEquiv.symm (Join.left i) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h : stdSimplex.{u}.δ 1 = simplicialJoinInl Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom := by
      rw [HigherToposTheory.simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective
      ext i; fin_cases i; rfl
    simp only [k, h, Category.assoc, Iso.hom_inv_id_assoc]
    have hj : simplicialJoinInl (nerve I) (nerve U) ≫ (nerveJoinIso I U).inv =
        nerveMap (Join.inclLeft I U) := nerveJoinIso_inl I U
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hj,
      SSet.yonedaEquiv_comp, show SSet.yonedaEquiv a = _ from Equiv.apply_symm_apply _ _]
    rfl
  have ht : (nerve (I ⋆ U)).δ 0 (SSet.yonedaEquiv k) =
      nerveEquiv.symm (Join.right (ULift.up 0 : U)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h : stdSimplex.{u}.δ 0 = simplicialJoinInr Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom := by
      rw [HigherToposTheory.simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective
      ext i; fin_cases i; rfl
    simp only [k, h, Category.assoc, Iso.hom_inv_id_assoc]
    have hj : simplicialJoinInr (nerve I) (nerve U) ≫ (nerveJoinIso I U).inv =
        nerveMap (Join.inclRight I U) := nerveJoinIso_inr I U
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hj,
      SSet.yonedaEquiv_comp]
    have h0 : SSet.yonedaEquiv e.hom = nerveEquiv.symm (ULift.up 0 : U) := by
      apply nerveEquiv.injective
      apply ULift.ext
      exact Subsingleton.elim (α := Fin 1) _ _
    rw [h0]; rfl
  let l := SSet.Edge.mk (SSet.yonedaEquiv k) hs ht
  have h : k = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (Join.edge i (ULift.up 0 : U))) := by
    have eq : l = nerve.homEquiv.symm (Join.edge i (ULift.up 0 : U)) :=
      nerve.homEquiv.injective (by apply @Subsingleton.elim PUnit _)
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact congrArg SSet.Edge.edge eq
  unfold ordinaryNerveCoconeLeg
  rw [← h]
  dsimp only [k, U]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp]
  have ha : (a ×ₘ e.hom) ≫ (𝟙 (nerve I) ×ₘ e.inv) = a ×ₘ 𝟙 Δ[0] := by
    change ((a ≫ 𝟙 _) ×ₘ (e.hom ≫ e.inv)) = _
    rw [Category.comp_id, Iso.hom_inv_id]
  rw [ha]

/-- The twisted arrow of an ordinary evaluation cocone is the image of
its prescribed leg, before any product transport. -/
theorem evaluationSlice_realizeCocone {M : Type v} [Category.{w} M]
    {J : Type (max v w b)} [SmallCategory J] {F : J ⥤ M} (c : Cocone F)
    {D : SSet.{max v w b}} (r : ModelNerve.{v,w,b} M ⟶ D) (j : J) :
    let x := r.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj c.pt))
    (evaluationSlice x (realizeCocone.{v,w,b} c r) (realizeCocone_inr.{v,w,b} c r) ≫
      pointOvercategoryToTwistedArrow x).app (op ⦋0⦌) (nerveEquiv.symm j) =
      r.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map (c.ι.app j))) := by
  intro x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, sliceVertex, ← realizeCocone_leg.{v,w,b} c r j,
    ← joinLeg, Category.assoc]
  unfold pointOvercategorySimplexMap evaluationSlice
  erw [LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right]
  rfl

end Leg

section Comparison

private theorem component_inverse {B C : SSet.{u}} {F G : B ⟶ C}
    (p : DiagramEdge F G) (q : DiagramEdge G F) (a : B _⦋0⦌)
    (h : homMk p ≫ homMk q = 𝟙 _) :
    homMk (DiagramEdge.component p a) ≫ homMk (DiagramEdge.component q a) = 𝟙 _ := by
  let v := PointwiseIsomorphisms.evaluation B C a
  have hv := congrArg (mapHomotopyCategory v).map h
  rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
    (mapHomotopyCategory v).map_id] at hv
  change homMk (p.map v) ≫ homMk (q.map v) = 𝟙 _ at hv
  have e (H K : B ⟶ C) (f : DiagramEdge H K) :=
    homMk_transport (e := DiagramEdge.component f a) (e' := f.map v)
      (atVertex_diagram H a) (atVertex_diagram K a) rfl
  rw [← e F G p, ← e G F q]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← Category.assoc (homMk (p.map v)), hv, eqToHom_trans]

variable {A : Type u} [PartialOrder A] {M : Type v} [Category.{w} M]
  {C : SSet.{max u v w b}} [C.Quasicategory]
  {d : ModelDiagram A M} {r : ModelNerve.{v,w,max u b} M ⟶ C} {mul : C ⊗ C ⟶ C}

/-- The same inverse used to transport evaluation respects both original
projections, at every interval of the raised index. -/
theorem ProductComparison.inverse_projections
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (j : (nerve (Index (Raised.{u,max v w b} A))) _⦋0⦌) :
    let q := homMk (DiagramEdge.component (p.transport hp).inverse j)
    q ≫ homMk (DiagramEdge.component p.originalFirst j) =
      homMk (DiagramEdge.component p.firstProjection j) ∧
    q ≫ homMk (DiagramEdge.component p.originalSecond j) =
      homMk (DiagramEdge.component p.secondProjection j) := by
  dsimp only
  have h := component_inverse _ _ j (p.transport hp).rightInverse
  rw [← component_comp p.firstTriangle j, ← component_comp p.secondTriangle j,
    ← Category.assoc, ← Category.assoc, h, Category.id_comp, Category.id_comp]
  exact ⟨rfl, rfl⟩

/-- The original evaluation leg, realized as a labeled edge. -/
def ModelDiagram.evaluationEdge (d : ModelDiagram A M) (r : ModelNerve.{v,w,max u b} M ⟶ C)
    (j : Index (Raised.{u,max v w b} A)) :
    C.Edge ((ModelDiagram.realizedP.{u,v,w,b} d r).app (op ⦋0⦌) (nerveEquiv.symm j))
      (ModelDiagram.realizedX.{u,v,w,b} d r) := by
  let e := ((nerve.homEquiv (x := nerveEquiv.symm (AsSmall.up.obj (d.P.obj (lowerIndex.obj j))))
    (y := nerveEquiv.symm (AsSmall.up.obj d.X))).symm (AsSmall.up.map (d.eval.app (lowerIndex.obj j)))).map r
  refine ⟨e.edge, e.src_eq.trans ?_, e.tgt_eq⟩
  apply congrArg (r.app (op ⦋0⦌) ·)
  exact ComposableArrows.ext₀ rfl

omit [C.Quasicategory] in
theorem ModelDiagram.evaluationEdge_edge (d : ModelDiagram A M) (r : ModelNerve.{v,w,max u b} M ⟶ C)
    (j : Index (Raised.{u,max v w b} A)) :
    (ModelDiagram.evaluationEdge.{u,v,w,b} d r j).edge =
      r.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map (d.eval.app (lowerIndex.obj j)))) := by rfl

/-- The transported evaluation is inverse product transport followed by the
image of the prescribed ordinary evaluation, not just an arrow with the same endpoints. -/
theorem ProductComparison.transport_evaluation
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (j : Index (Raised.{u,max v w b} A)) :
    let a := nerveEquiv.symm j
    let x := ModelDiagram.realizedX.{u,v,w,b} d r
    let T := ModelDiagram.productDiagram.{u,v,w,b} d r mul
    let e := ModelDiagram.evaluationEdge.{u,v,w,b} d r j
    ∀ g : C.Edge (T.app (op ⦋0⦌) a) x,
      g.edge = ((p.transport hp).evaluation ≫ pointOvercategoryToTwistedArrow x).app (op ⦋0⦌) a →
        homMk (DiagramEdge.component (p.transport hp).inverse a) ≫ homMk e = homMk g := by
  intro a x T e g hg
  apply homMk_comp_homMk
  apply Classical.choice
  refine (p.transport hp).component_triangle a e g ?_ hg
  exact (evaluationSlice_realizeCocone.{v,w,max u b} (Cocone.whisker lowerIndex d.evaluationCocone) r j).symm

omit [C.Quasicategory] in
/-- Multiplication by the fixed `Y(a)` at `Z(a)` has the diagonal product label. -/
theorem ModelDiagram.diagonalProduct (d : ModelDiagram A M) (r : ModelNerve.{v,w,max u b} M ⟶ C)
    (mul : C ⊗ C ⟶ C) (a : A) :
    let i : Raised.{u,max v w b} A := ULift.up a
    let j := diagonal i
    let y := (ModelDiagram.realizedY.{u,v,w,b} d r).app (op ⦋0⦌) (nerveEquiv.symm i)
    let z := (ModelDiagram.realizedZ.{u,v,w,b} d r).app (op ⦋0⦌) (nerveEquiv.symm (op i))
    let L := atPoint C (SSet.yonedaEquiv.symm y) ≫ mul
    L.app (op ⦋0⦌) z = (ModelDiagram.productDiagram.{u,v,w,b} d r mul).app
      (op ⦋0⦌) (nerveEquiv.symm j) := by
  intro i j y z L
  rw [show L.app (op ⦋0⦌) z = _ from fixedProduct_app_vertex mul y z]
  simp only [ModelDiagram.productDiagram, NatTrans.comp_app, ConcreteCategory.comp_apply,
    lift_app_value]
  rfl

/-- The evaluation test of Definition A.3.6.1 on the realized homotopy category,
using the same inverse comparison as the coherent evaluation end. -/
@[expose] def ProductComparison.diagonalTest
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (a : A) (W : C.HomotopyCategory) :
    let i : Raised.{u,max v w b} A := ULift.up a
    let x := ModelDiagram.realizedX.{u,v,w,b} d r
    let y := (ModelDiagram.realizedY.{u,v,w,b} d r).app (op ⦋0⦌) (nerveEquiv.symm i)
    let z := (ModelDiagram.realizedZ.{u,v,w,b} d r).app (op ⦋0⦌) (nerveEquiv.symm (op i))
    let L := atPoint C (SSet.yonedaEquiv.symm y) ≫ mul
    (W ⟶ HomotopyCategory.mk z) → ((mapHomotopyCategory L).obj W ⟶ HomotopyCategory.mk x) :=
  fun f ↦ (mapHomotopyCategory _).map f ≫
    eqToHom (congrArg HomotopyCategory.mk (ModelDiagram.diagonalProduct.{u,v,w,b} d r mul a)) ≫
    homMk (DiagramEdge.component (p.transport hp).inverse (nerveEquiv.symm (diagonal (ULift.up a)))) ≫
    homMk (ModelDiagram.evaluationEdge.{u,v,w,b} d r (diagonal (ULift.up a)))

/-- At the original diagonal, postcomposition with the mate is adjoint
to multiplication of the test arrow by `Y(a)`, inverse product transport,
and the image of `d.eval`. This comparison is on homotopy classes of maps. -/
theorem ProductComparison.matePoint_homEquiv
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (P : ProductAdjointFamily mul) (a : A) :
    let i : Raised.{u,max v w b} A := ULift.up a
    let x := ModelDiagram.realizedX.{u,v,w,b} d r
    let y := (ModelDiagram.realizedY.{u,v,w,b} d r).app (op ⦋0⦌) (nerveEquiv.symm i)
    let z := (ModelDiagram.realizedZ.{u,v,w,b} d r).app (op ⦋0⦌) (nerveEquiv.symm (op i))
    let L := atPoint C (SSet.yonedaEquiv.symm y) ≫ mul
    let R := rightAt (P.paired ≫ rightEndpoint C C) (SSet.yonedaEquiv.symm y)
    ∃ (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory R)
      (m : C.Edge z (R.app (op ⦋0⦌) x)),
      m.edge = MappingEnd.edgeAt
        (p.matePoint hp (P.exponential x) (P.realizedEndMate.{u,v,w,b} d r))
        (SSet.Edge.id (X := nerve (Raised.{u,max v w b} A)ᵒᵖ) (nerveEquiv.symm (op i))).edge ∧
      ∀ (W : C.HomotopyCategory) (f : W ⟶ HomotopyCategory.mk z),
        adj.homEquiv W (HomotopyCategory.mk x) (p.diagonalTest hp a W f) = f ≫ homMk m := by
  intro i x y z L R
  let j := diagonal i
  let q := DiagramEdge.component (p.transport hp).inverse (nerveEquiv.symm j)
  let e := ModelDiagram.evaluationEdge.{u,v,w,b} d r j
  obtain ⟨η, _, hη, g, m, hg, hm, ⟨t⟩⟩ := p.matePoint_transposes hp P a
  have h := ModelDiagram.diagonalProduct.{u,v,w,b} d r mul a
  let g' := SSet.Edge.mk g.edge (g.src_eq.trans h) g.tgt_eq
  have he : eqToHom (congrArg HomotopyCategory.mk h) ≫ homMk q ≫ homMk e = homMk g := by
    rw [show homMk q ≫ homMk e = homMk g' from p.transport_evaluation hp j g' hg]
    simpa only [eqToHom_refl, Category.comp_id] using
      homMk_transport (e := g) (e' := g') h.symm rfl rfl
  refine ⟨ordinaryAdjunction η hη, m, hm, ?_⟩
  intro W f
  unfold diagonalTest
  rw [he, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit,
    ordinaryAdjunction_unit_app, mapHomotopyCategory_map_homMk, homMk_comp_homMk t]

private theorem isIso_of_same_edge {D : SSet.{u}} {x y x' y' : D _⦋0⦌}
    (e : D.Edge x y) (f : D.Edge x' y') (h : f.edge = e.edge) (he : IsIso (homMk e)) :
    IsIso (homMk f) := by
  have hx := f.src_eq.symm.trans ((congrArg (D.δ 1) h).trans e.src_eq)
  have hy := f.tgt_eq.symm.trans ((congrArg (D.δ 0) h).trans e.tgt_eq)
  subst x' y'
  rwa [show f = e from SSet.Edge.ext h]

/-- Yoneda on the homotopy category reduces the *whole* diagonal condition
for this mate to bijectivity of the realized evaluation tests. The tests
involve neither the chosen right adjoint nor the mate. -/
theorem ProductComparison.diagonalEquivalences_iff
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (P : ProductAdjointFamily mul) :
    let x := ModelDiagram.realizedX.{u,v,w,b} d r
    DiagonalEquivalences
      (p.matePoint hp (P.exponential x) (P.realizedEndMate.{u,v,w,b} d r)) ↔
    ∀ (a : A) (W : C.HomotopyCategory), Function.Bijective (p.diagonalTest hp a W) := by
  intro x
  constructor
  · intro H a W
    obtain ⟨adj, m, hm, test⟩ := p.matePoint_homEquiv hp P a
    rw [← (adj.homEquiv W (HomotopyCategory.mk x)).bijective.of_comp_iff']
    exact (congrArg Function.Bijective (funext (test W))).mpr (
      (isIso_iff_yoneda_map_bijective _).1 (H _ m hm) W)
  · intro H k s t f hf
    obtain ⟨a, rfl⟩ : ∃ a : A, k = nerveEquiv.symm (op (ULift.up a : Raised.{u,max v w b} A)) :=
      ⟨(nerveEquiv k).unop.down, (nerveEquiv.symm_apply_apply k).symm⟩
    obtain ⟨adj, m, hm, test⟩ := p.matePoint_homEquiv hp P a
    apply isIso_of_same_edge m f (hf.trans hm.symm)
    apply isIso_of_yoneda_map_bijective
    intro W
    rw [← funext (test W)]
    exact (adj.homEquiv W (HomotopyCategory.mk x)).bijective.comp (H a W)

end Comparison

end

end HigherToposTheory.WeakExponentialLimit
