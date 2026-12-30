module

public import HigherToposTheory.Chapter4.WeakExponentialLimit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.Comparison
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ExponentialFamily
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import all LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
import LeanFormalizations.Quasicategories.TwistedArrowHorn
import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation
import LeanFormalizations.Quasicategories.MappingSpacesKan
import all HigherToposTheory.Chapter4.WeakExponentialLimit.PosetIndex
import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences

/-!
# The mate on the mapping families of HTT A.3.6.15

The base of the two right fibrations is the actual twisted-arrow simplicial
set of the opposite-poset nerve. The comparisons below retain their effect
on simplices and on the given evaluation. The extension supplied here
uses the monic twisted-arrow projection of an ordinary poset nerve.
For an arbitrary quasicategory the remaining intrinsic construction is
a `FixedTargetCoherentMate` for the original chosen paired family.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.AdjointFunctorCategories
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {B C : SSet.{u}}

/-- The projection of the literal mapping family is a right fibration. -/
theorem mappingFamily_rightFibration [C.Quasicategory] (S : B ⟶ C) (T : B ⟶ C.op) :
    rightFibrations (pullback.snd (twistedArrowProjection C) (prod.lift S T)) :=
  rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    (rightFibrations_twistedArrowProjection C)

/-- A map of the two literal families whose strict fibers are equivalences
gives an end mate. -/
def EndMate.ofFiberwise [C.Quasicategory] {S S' : B ⟶ C} {T T' : B ⟶ C.op}
    (f : MappingFamily S T ⟶ MappingFamily S' T')
    (hf : f ≫ pullback.snd _ _ = pullback.snd _ _)
    (he : RightFibrationPointwiseEquivalence (Over.homMk (U := Over.mk (pullback.snd (twistedArrowProjection C) (prod.lift S T)))
      (V := Over.mk (pullback.snd (twistedArrowProjection C) (prod.lift S' T'))) f hf)) : EndMate S S' T T' where
  map := f
  over := hf
  equivalence := by
    obtain ⟨g, ⟨h₀, _⟩, ⟨h₁, _⟩⟩ :=
      ((rightFibrationPointwiseEquivalence_tfae (Over.homMk (U := Over.mk (pullback.snd (twistedArrowProjection C) (prod.lift S T)))
      (V := Over.mk (pullback.snd (twistedArrowProjection C) (prod.lift S' T'))) f hf)
        (mappingFamily_rightFibration S T) (mappingFamily_rightFibration S' T')).out 1 2).1 he
    exact ⟨g.left, ⟨h₀⟩, ⟨h₁⟩⟩

/-- At any simplicial parameter, taking ends applies the mate to the entire
lifted family and then projects to the target twisted arrows. -/
theorem EndMate.onEnds_uncurried {S S' : B ⟶ C} {T T' : B ⟶ C.op}
    (m : EndMate S S' T T') {L : SSet.{u}} (t : L ⟶ MappingEnd S T) :
    let p := twistedArrowProjection C
    let g := prod.lift S T
    let g' := prod.lift S' T'
    (sectionSpaceHomEquiv p g' L (t ≫ m.onEnds)).val =
      pullback.lift (sectionSpaceHomEquiv p g L t).val (fst B L)
        (sectionSpaceHomEquiv p g L t).property ≫ m.map ≫ pullback.fst p g' := by
  dsimp only
  let p := twistedArrowProjection C
  let g := prod.lift S T
  let g' := prod.lift S' T'
  let e := sectionSpaceBaseChange p g' (𝟙 B) g' (Category.id_comp g')
  have hInv : inv e = sectionSpaceBaseChangeInv p g' (𝟙 B) g' (Category.id_comp g') := by
    apply (cancel_mono e).1
    rw [IsIso.inv_hom_id]
    symm
    apply sectionSpace_hom_ext
    change (sectionSpaceHomEquiv (pullback.snd p g') (𝟙 B) _
      (sectionSpaceBaseChangeInv p g' (𝟙 B) g' _ ≫
        sectionSpaceBaseChange p g' (𝟙 B) g' _)).val = _
    rw [sectionSpaceBaseChange_val]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, ← Category.id_comp (sectionSpaceBaseChangeInv p g' (𝟙 B) g' _),
        sectionSpaceBaseChangeInv_val]
    · rw [pullback.lift_snd]
      exact ((sectionSpaceHomEquiv (pullback.snd p g') (𝟙 B) _ (𝟙 _)).property).symm
  unfold EndMate.onEnds
  change (sectionSpaceHomEquiv p g' L (t ≫ _ ≫ _ ≫ inv e)).val = _
  rw [hInv]
  simp only [← Category.assoc]
  rw [sectionSpaceBaseChangeInv_val, sectionSpaceHomEquiv_comp_postcompose,
    sectionSpaceBaseChange_val]
  have h : pullback.lift (sectionSpaceHomEquiv p g L t).val (fst B L ≫ 𝟙 B)
      (by rw [Category.comp_id]; exact (sectionSpaceHomEquiv p g L t).property) =
      pullback.lift (sectionSpaceHomEquiv p g L t).val (fst B L)
        (sectionSpaceHomEquiv p g L t).property := by
    apply pullback.hom_ext <;> simp
  rw [h]

/-- Lifting to a monic right fibration is determined by existence of lifts at
vertices. The actual simplex lift has the prescribed projection in every
dimension. -/
private def liftToMonicRightFibration {D E : SSet.{u}} (p : E ⟶ D) [Mono p]
    (hp : rightFibrations p) (f : B ⟶ D)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ B, ∃ w : Δ[0] ⟶ E, w ≫ p = v ≫ f) :
    {g : B ⟶ E // g ≫ p = f} := by
  have liftSimplex (n : SimplexCategory) (a : stdSimplex.obj n ⟶ B) :
      ∃ w : stdSimplex.obj n ⟶ E, w ≫ p = a ≫ f := by
    obtain ⟨n⟩ := n
    let i : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))
    obtain ⟨w, hw⟩ := h (i ≫ a)
    let sq : CommSq w i p (a ≫ f) := ⟨hw.trans (Category.assoc _ _ _)⟩
    let : HasLiftingProperty i p := rightAnodyneExtensions_stdSimplex_lastVertex n p hp
    exact ⟨sq.lift, sq.fac_right⟩
  let hLift {n : SimplexCategory} (x : B.obj (op n)) :=
    (liftSimplex n (SSet.yonedaEquiv.symm x)).choose
  have hLift_w (n : SimplexCategory) (x : B.obj (op n)) :
      hLift x ≫ p = SSet.yonedaEquiv.symm x ≫ f :=
    (liftSimplex n (SSet.yonedaEquiv.symm x)).choose_spec
  refine ⟨{ app := fun n ↦ ↾fun x ↦ SSet.yonedaEquiv (hLift (n := n.unop) x)
            naturality := ?_ }, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ j
    apply ConcreteCategory.hom_ext
    intro x
    symm
    change E.map j (SSet.yonedaEquiv (hLift x)) =
      SSet.yonedaEquiv (hLift (B.map j x))
    change E.map j.unop.op (SSet.yonedaEquiv (hLift x)) = _
    rw [SSet.yonedaEquiv_naturality]
    congr 1
    apply (cancel_mono p).1
    rw [Category.assoc, hLift_w, hLift_w, ← Category.assoc]
    congr 1
    exact SSet.yonedaEquiv_symm_naturality_left j.unop x
  · apply SSet.hom_ext
    rintro ⟨n⟩
    apply ConcreteCategory.hom_ext
    intro x
    change p.app _ (SSet.yonedaEquiv (hLift x)) = f.app _ x
    rw [← SSet.yonedaEquiv_comp, hLift_w, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- For the ordinary nerve of a poset the two blocks determine the whole
twisted simplex. -/
private theorem mono_twistedArrowProjection_nerve (D : Type u) [PartialOrder D] :
    Mono (twistedArrowProjection (nerve D)) := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨n⟩
  apply (mono_iff_injective _).2
  intro a b hab
  have hs : (twistedArrowSource (nerve D)).app (op n) a =
      (twistedArrowSource (nerve D)).app (op n) b := by
    simpa only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, twistedArrowProjection_fst]
      using congrArg ((prod.fst : nerve D ⨯ (nerve D).op ⟶ nerve D).app (op n) ·) hab
  have ht : (twistedArrowTarget (nerve D)).app (op n) a =
      (twistedArrowTarget (nerve D)).app (op n) b := by
    simpa only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, twistedArrowProjection_snd]
      using congrArg ((prod.snd : nerve D ⨯ (nerve D).op ⟶ (nerve D).op).app (op n) ·) hab
  change ComposableArrows D (twistedArrowOrdinal.obj n).len at a b
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro i
  rcases vertices_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [twistedArrowSource_app, twistedArrowSource_app] at hs
    exact congrArg (fun q : ComposableArrows D n.len ↦ q.obj j) hs
  · have ht' := congrArg SSet.opObjEquiv ht
    rw [twistedArrowTarget_app, twistedArrowTarget_app] at ht'
    exact congrArg (fun q : ComposableArrows D n.len ↦ q.obj j.rev) ht'

set_option backward.isDefEq.respectTransparency false in
/-- For poset nerves, an equivalence of the edge existence predicates
constructs an isomorphism of the full mapping families over the index. -/
def mappingFamilyIsoOfPoset {D : Type u} [PartialOrder D] {S S' : B ⟶ nerve D}
    {T T' : B ⟶ (nerve D).op}
    (h : ∀ b : B _⦋0⦌, Nonempty ((nerve D).Edge (S.app _ b) (opObjEquiv (T.app _ b))) ↔
      Nonempty ((nerve D).Edge (S'.app _ b) (opObjEquiv (T'.app _ b)))) :
    {e : MappingFamily S T ≅ MappingFamily S' T' //
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _} := by
  haveI := mono_twistedArrowProjection_nerve D
  let p := twistedArrowProjection (nerve D)
  let g := prod.lift S T
  let g' := prod.lift S' T'
  let q := pullback.snd p g
  let q' := pullback.snd p g'
  have hb {F : B ⟶ nerve D} {G : B ⟶ (nerve D).op} (v : Δ[0] ⟶ B) :
      (∃ w : Δ[0] ⟶ MappingFamily F G, w ≫ pullback.snd _ _ = v) ↔
        Nonempty ((nerve D).Edge (F.app _ (SSet.yonedaEquiv v))
          (opObjEquiv (G.app _ (SSet.yonedaEquiv v)))) := by
    constructor
    · rintro ⟨w, hw⟩
      let t := w ≫ pullback.fst p (prod.lift F G)
      have ht : t ≫ p = v ≫ prod.lift F G := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, hw]
      have hF := congrArg (fun k ↦ k ≫ prod.fst) ht
      have hG := congrArg (fun k ↦ k ≫ prod.snd) ht
      change t ≫ twistedArrowProjection (nerve D) ≫ prod.fst = _ at hF
      change t ≫ twistedArrowProjection (nerve D) ≫ prod.snd = _ at hG
      rw [twistedArrowProjection_fst] at hF
      rw [twistedArrowProjection_snd] at hG
      let a := SSet.yonedaEquiv t
      let e : (nerve D).Edge ((nerve D).δ 1 a) ((nerve D).δ 0 a) := ⟨a, rfl, rfl⟩
      refine ⟨⟨a, ?_, ?_⟩⟩
      · refine (twistedArrow_endpoints e).1.symm.trans ?_
        change (twistedArrowSource (nerve D)).app (op ⦋0⦌) (SSet.yonedaEquiv t) = _
        rw [← SSet.yonedaEquiv_comp, hF, Category.assoc, prod.lift_fst, SSet.yonedaEquiv_comp]
      · refine (twistedArrow_endpoints e).2.symm.trans ?_
        change opObjEquiv ((twistedArrowTarget (nerve D)).app (op ⦋0⦌)
          (SSet.yonedaEquiv t)) = _
        rw [← SSet.yonedaEquiv_comp, hG, Category.assoc, prod.lift_snd, SSet.yonedaEquiv_comp]
    · rintro ⟨e⟩
      let t : Δ[0] ⟶ twistedArrow (nerve D) := SSet.yonedaEquiv.symm e.edge
      have ht : t ≫ p = v ≫ prod.lift F G := by
        apply prod.hom_ext
        · rw [Category.assoc, Category.assoc, twistedArrowProjection_fst, prod.lift_fst]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact (twistedArrow_endpoints e).1
        · rw [Category.assoc, Category.assoc, twistedArrowProjection_snd, prod.lift_snd]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          apply opObjEquiv.injective
          exact (twistedArrow_endpoints e).2
      exact ⟨pullback.lift t v ht, pullback.lift_snd _ _ _⟩
  have hv (v : Δ[0] ⟶ B) :
      (∃ w : Δ[0] ⟶ MappingFamily S T, w ≫ q = v) ↔
        (∃ w : Δ[0] ⟶ MappingFamily S' T', w ≫ q' = v) :=
    (hb v).trans ((h (SSet.yonedaEquiv v)).trans (hb v).symm)
  haveI : Mono q := inferInstanceAs (Mono (pullback.snd p g))
  haveI : Mono q' := inferInstanceAs (Mono (pullback.snd p g'))
  let forward := liftToMonicRightFibration q' (mappingFamily_rightFibration S' T') q
    (fun v ↦ (hv (v ≫ q)).1 ⟨v, rfl⟩)
  let backward := liftToMonicRightFibration q (mappingFamily_rightFibration S T) q'
    (fun v ↦ (hv (v ≫ q')).2 ⟨v, rfl⟩)
  refine ⟨⟨forward.val, backward.val, ?_, ?_⟩, forward.property⟩
  · apply (cancel_mono q).1
    simp only [Category.assoc, backward.property, forward.property, Category.id_comp]
  · apply (cancel_mono q').1
    simp only [Category.assoc, forward.property, backward.property, Category.id_comp]

private theorem edgeOpp {X : SSet.{u}} {a b : X _⦋0⦌} :
      Nonempty (X.Edge a b) ↔ Nonempty (X.op.Edge (opObjEquiv.symm b) (opObjEquiv.symm a)) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨opEdge e⟩, ?_⟩
  rintro ⟨e⟩
  refine ⟨⟨opObjEquiv e.edge, ?_, ?_⟩⟩
  · change X.δ 1 (opObjEquiv e.edge) = a
    have h := congrArg (fun v ↦ opObjEquiv v) e.tgt_eq
    simpa only [SSet.op_δ, Equiv.apply_symm_apply, show (0 : Fin 2).rev = 1 from rfl] using h
  · change X.δ 0 (opObjEquiv e.edge) = b
    have h := congrArg (fun v ↦ opObjEquiv v) e.src_eq
    simpa only [SSet.op_δ, Equiv.apply_symm_apply, show (1 : Fin 2).rev = 0 from rfl] using h

/-- The two actual fixed-product mapping spaces have the same edge existence
predicate. Its forward map is induced by the selected universal unit. -/
private theorem nonemptyEdge_iff_of_unit {D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {l : C ⟶ D} {r : D ⟶ C}
    (η : AdjunctionUnitTransformation l r) (hη : η.IsUnit) (z : C _⦋0⦌) (x : D _⦋0⦌) :
    Nonempty (D.Edge (l.app _ z) x) ↔ Nonempty (C.Edge z (r.app _ x)) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let m := η.mappingSpaceComparison z x
  obtain ⟨n, _, _⟩ := (@isIso_toKanHomotopyCategory_map_iff_of_kan _ _
    (LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (X := D.op) _ _)
    (LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (X := C.op) _ _) m).1 (hη z x)
  refine edgeOpp.trans ((?_ : Nonempty (D.op.Edge _ _) ↔ Nonempty (C.op.Edge _ _)).trans edgeOpp.symm)
  constructor
  · rintro ⟨e⟩
    exact ⟨rightMappingSpaceVertexEquiv _ _ (m.app _ ((rightMappingSpaceVertexEquiv _ _).symm e))⟩
  · rintro ⟨e⟩
    exact ⟨rightMappingSpaceVertexEquiv _ _ (n.app _ ((rightMappingSpaceVertexEquiv _ _).symm e))⟩

private theorem lift_app_value {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : X ⟶ Z)
    (n : SimplexCategoryᵒᵖ) (v : X.obj n) :
    (lift f g).app n v = (f.app n v, g.app n v) := by
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (lift_fst f g) _) v
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (lift_snd f g) _) v

set_option backward.isDefEq.respectTransparency false in
/-- At a point the actual exponential is evaluation of the chosen right
adjoint at the specified target. -/
theorem ProductAdjointFamily.exponential_app_vertex [C.Quasicategory] {mul : C ⊗ C ⟶ C}
    (P : ProductAdjointFamily mul) (x y : C _⦋0⦌) :
    (P.exponential x).app (op ⦋0⦌) (opObjEquiv.symm y) =
      (rightAt (P.paired ≫ rightEndpoint C C) (SSet.yonedaEquiv.symm y)).app (op ⦋0⦌) x := by
  unfold ProductAdjointFamily.exponential rightAt atPoint
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  apply congrArg ((rightFamily (P.paired ≫ rightEndpoint C C)).app (op ⦋0⦌) ·)
  rw [lift_app_value, lift_app_value]
  apply Prod.ext
  · change (SSet.const x : C.op ⟶ C).app (op ⦋0⦌) (opObjEquiv.symm y) = x
    simp
  · change opObjEquiv.symm y = ((stdSimplex.isTerminalObj₀.from C ≫ opPoint ≫
      opFunctor.map (SSet.yonedaEquiv.symm y)).app (op ⦋0⦌) x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, opFunctor_map]
    apply congrArg opObjEquiv.symm
    symm
    trans SSet.yonedaEquiv (SSet.yonedaEquiv.symm y)
    · exact congrArg ((SSet.yonedaEquiv.symm y).app (op ⦋0⦌) ·) (stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
    · exact Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
private theorem fixedProduct_app_vertex (mul : C ⊗ C ⟶ C) (y z : C _⦋0⦌) :
    (atPoint C (SSet.yonedaEquiv.symm y) ≫ mul).app (op ⦋0⦌) z = mul.app (op ⦋0⦌) (z, y) := by
  let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm y
  apply congrArg (mul.app (op ⦋0⦌) ·)
  change (lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C ≫ a)).app (op ⦋0⦌) z = _
  rw [lift_app_value]
  apply Prod.ext
  · rfl
  · simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    trans SSet.yonedaEquiv a
    · exact congrArg (a.app (op ⦋0⦌) ·) (stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
    · exact Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
/-- The original multiplication and the specified fixed-target exponential
use precisely the edge existence comparison induced by the chosen unit. -/
theorem ProductAdjointFamily.nonemptyEdge_iff [C.Quasicategory] {mul : C ⊗ C ⟶ C}
    (P : ProductAdjointFamily mul) (x y z : C _⦋0⦌) :
    Nonempty (C.Edge (mul.app (op ⦋0⦌) (z, y)) x) ↔
      Nonempty (C.Edge z ((P.exponential x).app (op ⦋0⦌) (opObjEquiv.symm y))) := by
  let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm y
  obtain ⟨η, _, hη⟩ := P.unitAt a
  rw [P.exponential_app_vertex, ← fixedProduct_app_vertex]
  exact nonemptyEdge_iff_of_unit η hη z x

/-- The opposite of the fixed-target exponential with its double opposite
identified with the original simplicial set. -/
abbrev oppositeExponential (R : C.op ⟶ C) : C ⟶ C.op :=
  opFunctorCompOpFunctorIso.inv.app C ≫ opFunctor.map R

private theorem oppositeExponential_vertex (R : C.op ⟶ C) (y : C _⦋0⦌) :
    opObjEquiv ((oppositeExponential R).app (op ⦋0⦌) y) =
      R.app (op ⦋0⦌) (opObjEquiv.symm y) := by
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.opFunctor_map, Equiv.apply_symm_apply]
  rfl

/-- A coherent mate over any base for a poset nerve, using the original
multiplication and the fixed-target right adjoints of the paired family. -/
def ProductAdjointFamily.posetEndMate {D : Type u} [PartialOrder D]
    {mul : nerve D ⊗ nerve D ⟶ nerve D} (P : ProductAdjointFamily mul)
    (x : (nerve D) _⦋0⦌) (Z Y : B ⟶ nerve D) :
    EndMate (lift Z Y ≫ mul) Z (SSet.const (opObjEquiv.symm x))
      (Y ≫ oppositeExponential (P.exponential x)) := by
  let e := mappingFamilyIsoOfPoset (S := lift Z Y ≫ mul) (S' := Z)
    (T := SSet.const (opObjEquiv.symm x)) (T' := Y ≫ oppositeExponential (P.exponential x))
    (fun b ↦ by
      change Nonempty ((nerve D).Edge ((lift Z Y ≫ mul).app _ b)
          (opObjEquiv ((SSet.const (opObjEquiv.symm x)).app _ b))) ↔
        Nonempty ((nerve D).Edge (Z.app _ b)
          (opObjEquiv ((oppositeExponential (P.exponential x)).app _ (Y.app _ b))))
      rw [oppositeExponential_vertex]
      have hx : (SSet.const (X := B) (opObjEquiv.symm x)).app (op ⦋0⦌) b =
          opObjEquiv.symm x := by
        rw [SSet.const_app]
        change (nerve D).op.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (opObjEquiv.symm x) = _
        rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by
          apply SimplexCategory.Hom.ext
          ext i
          fin_cases i
          rfl]
        simp
      rw [hx, Equiv.apply_symm_apply]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, lift_app_value]
      exact P.nonemptyEdge_iff x (Y.app _ b) (Z.app _ b))
  exact ⟨e.val.hom, e.property, hasSimplicialHomotopyInverse_of_isIso e.val.hom⟩

/-- The source leg of the actual twisted-arrow chart. -/
@[reassoc]
theorem twistedIndex_source {A : Type u} [PartialOrder A] :
    (twistedIndexIso A).hom ≫ nerveMap (first (A := A)) = twistedArrowSource (nerve Aᵒᵖ) := by
  rw [← twistedIndexIso_inv_source, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The displayed opposite-target leg becomes the original covariant second
projection after taking opposites of the opposite-poset nerve. -/
@[reassoc]
theorem twistedIndex_second {A : Type u} [PartialOrder A] :
    twistedArrowTarget (nerve Aᵒᵖ) ≫ opFunctor.map (nerveOpIso A).hom ≫
      opFunctorCompOpFunctorIso.hom.app (nerve A) =
      (twistedIndexIso A).hom ≫ nerveMap (second (A := A)) := by
  apply (cancel_epi (twistedIndexIso A).inv).1
  rw [Iso.inv_hom_id_assoc, twistedIndexIso_inv_target_assoc]
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro i
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.opFunctor_map]
  change (opObjEquiv ((nerveOpIso A).hom.app (op ⦋n⦌)
      (opObjEquiv ((nerveOpIso Aᵒᵖ).hom.app (op ⦋n⦌)
        ((nerveMap (secondOp (A := A))).app (op ⦋n⦌) s))))).obj i = _
  rw [nerveOpIso_hom_app_obj, nerveOpIso_hom_app_obj, Fin.rev_rev]
  rfl

/-- The second projection applied to the actual fixed-target exponential
gives the opposite target of the corresponding exponential diagram. -/
theorem twistedIndex_exponentialTarget {A : Type u} [PartialOrder A]
    (Y : nerve A ⟶ C) (R : C.op ⟶ C) :
    (twistedIndexIso A).hom ≫ nerveMap (second (A := A)) ≫ Y ≫ oppositeExponential R =
      twistedArrowTarget (nerve Aᵒᵖ) ≫
        opFunctor.map ((nerveOpIso A).hom ≫ opFunctor.map Y ≫ R) := by
  rw [← twistedIndex_second_assoc, Functor.map_comp, Functor.map_comp]
  unfold oppositeExponential
  rw [← Functor.comp_map]
  congr 2

/-- The poset-nerve mate on the actual two pullbacks of the original theorem. -/
def ProductAdjointFamily.posetOriginalEndMate {A D : Type u} [PartialOrder A] [PartialOrder D]
    {mul : nerve D ⊗ nerve D ⟶ nerve D} (P : ProductAdjointFamily mul)
    (x : (nerve D) _⦋0⦌) (Y : nerve A ⟶ nerve D) (Z : nerve Aᵒᵖ ⟶ nerve D) :
    EndMate
      ((twistedIndexIso A).hom ≫ lift (nerveMap (first (A := A)) ≫ Z)
        (nerveMap (second (A := A)) ≫ Y) ≫ mul)
      (twistedArrowSource (nerve Aᵒᵖ) ≫ Z) (SSet.const (opObjEquiv.symm x))
      (twistedArrowTarget (nerve Aᵒᵖ) ≫
        opFunctor.map ((nerveOpIso A).hom ≫ opFunctor.map Y ≫ P.exponential x)) := by
  rw [← twistedIndex_exponentialTarget, ← twistedIndex_source_assoc, ← Category.assoc, comp_lift]
  exact P.posetEndMate x ((twistedIndexIso A).hom ≫ nerveMap (first (A := A)) ≫ Z)
    ((twistedIndexIso A).hom ≫ nerveMap (second (A := A)) ≫ Y)

/-- The full lifted diagram obtained by applying the mate to a section. -/
def EndMate.applyLift {S S' : B ⟶ C} {T T' : B ⟶ C.op} (m : EndMate S S' T T')
    (s : B ⟶ twistedArrow C) (hs : s ≫ twistedArrowSource C = S)
    (ht : s ≫ twistedArrowTarget C = T) : B ⟶ twistedArrow C :=
  pullback.lift s (𝟙 B) (by
    rw [Category.id_comp]
    apply prod.hom_ext
    · rw [Category.assoc, twistedArrowProjection_fst, prod.lift_fst, hs]
    · rw [Category.assoc, twistedArrowProjection_snd, prod.lift_snd, ht]) ≫
    m.map ≫ pullback.fst _ _

private theorem EndMate.applyLift_projection {S S' : B ⟶ C} {T T' : B ⟶ C.op}
    (m : EndMate S S' T T') (s : B ⟶ twistedArrow C) (hs : s ≫ twistedArrowSource C = S)
    (ht : s ≫ twistedArrowTarget C = T) :
    m.applyLift s hs ht ≫ twistedArrowProjection C = prod.lift S' T' := by
  unfold EndMate.applyLift
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc m.map,
    m.over, pullback.lift_snd_assoc, Category.id_comp]

theorem EndMate.applyLift_source {S S' : B ⟶ C} {T T' : B ⟶ C.op}
    (m : EndMate S S' T T') (s : B ⟶ twistedArrow C) (hs : s ≫ twistedArrowSource C = S)
    (ht : s ≫ twistedArrowTarget C = T) : m.applyLift s hs ht ≫ twistedArrowSource C = S' := by
  rw [← twistedArrowProjection_fst, ← Category.assoc, m.applyLift_projection, prod.lift_fst]

theorem EndMate.applyLift_target {S S' : B ⟶ C} {T T' : B ⟶ C.op}
    (m : EndMate S S' T T') (s : B ⟶ twistedArrow C) (hs : s ≫ twistedArrowSource C = S)
    (ht : s ≫ twistedArrowTarget C = T) : m.applyLift s hs ht ≫ twistedArrowTarget C = T' := by
  rw [← twistedArrowProjection_snd, ← Category.assoc, m.applyLift_projection, prod.lift_snd]

/-- Applying the mate on the end evaluates to the simplex of its action on
the original lifted diagram. -/
theorem EndMate.onEnds_mappingEndPoint {S S' : B ⟶ C} {T T' : B ⟶ C.op}
    (m : EndMate S S' T T') (s : B ⟶ twistedArrow C) (hs : s ≫ twistedArrowSource C = S)
    (ht : s ≫ twistedArrowTarget C = T) :
    mappingEndPoint s hs ht ≫ m.onEnds = mappingEndPoint (m.applyLift s hs ht)
      (m.applyLift_source s hs ht) (m.applyLift_target s hs ht) := by
  apply (sectionSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [m.onEnds_uncurried]
  unfold mappingEndPoint
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let k : B ⟶ MappingFamily S T := pullback.lift s (𝟙 B) (by
    rw [Category.id_comp]
    apply prod.hom_ext
    · rw [Category.assoc, twistedArrowProjection_fst, prod.lift_fst, hs]
    · rw [Category.assoc, twistedArrowProjection_snd, prod.lift_snd, ht])
  have hLift : pullback.lift (fst B (Δ[0] : SSet.{u}) ≫ s) (fst B Δ[0])
      (f := twistedArrowProjection C) (g := prod.lift S T)
      (by rw [Category.assoc]; congr 1; exact (by
        apply prod.hom_ext
        · rw [Category.assoc, twistedArrowProjection_fst, prod.lift_fst, hs]
        · rw [Category.assoc, twistedArrowProjection_snd, prod.lift_snd, ht])) =
      fst B (Δ[0] : SSet.{u}) ≫ k := by
    apply pullback.hom_ext <;> simp [k]
  change (_ ≫ m.map ≫ pullback.fst _ _) = _
  rw [hLift]
  simp only [Category.assoc]
  rfl

/-- In particular, evaluation at an identity arrow reads the original
evaluation after applying the mate on the literal mapping family. -/
theorem EndMate.onEnds_edgeAt {S S' : B ⟶ C} {T T' : B ⟶ C.op}
    (m : EndMate S S' T T') (s : B ⟶ twistedArrow C) (hs : s ≫ twistedArrowSource C = S)
    (ht : s ≫ twistedArrowTarget C = T) (b : B _⦋0⦌) :
    MappingEnd.edgeAt (mappingEndPoint s hs ht ≫ m.onEnds) b =
      (m.applyLift s hs ht).app (op ⦋0⦌) b := by
  rw [m.onEnds_mappingEndPoint, mappingEndPoint_edgeAt]

/-- The mate of an edge under the actual unit in the chosen paired family.
The equation is in the homotopy category, so it does not choose a particular
filler for the composition with the unit. -/
def ProductAdjointFamily.Transposes [C.Quasicategory] {mul : C ⊗ C ⟶ C}
    (P : ProductAdjointFamily mul) (x y z : C _⦋0⦌) (evaluation mate : C _⦋1⦌) : Prop :=
  let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm y
  let l := atPoint C a ≫ mul
  let r := rightAt (P.paired ≫ rightEndpoint C C) a
  ∃ (η : AdjunctionUnitTransformation l r),
    η.h = ((familyOfPairedMap P.paired).unit a).h ∧ η.IsUnit ∧
    ∃ (e : C.Edge (l.app (op ⦋0⦌) z) x) (e' : C.Edge z (r.app (op ⦋0⦌) x)),
      e.edge = evaluation ∧ e'.edge = mate ∧
        Nonempty ((η.component z).CompStruct (e.map r) e')

/-- The intrinsic fixed-target comparison required for the original proof.
It gives a map of the two literal right fibrations over the base, together
with the action of the chosen unit on every vertex of the input family. -/
structure FixedTargetCoherentMate [C.Quasicategory] {mul : C ⊗ C ⟶ C}
    (P : ProductAdjointFamily mul) (x : C _⦋0⦌) (Z Y : B ⟶ C) where
  mate : EndMate (lift Z Y ≫ mul) Z (SSet.const (opObjEquiv.symm x))
    (Y ≫ oppositeExponential (P.exponential x))
  transposes : ∀ (v : (MappingFamily (lift Z Y ≫ mul) (SSet.const (opObjEquiv.symm x))) _⦋0⦌),
    let b := (pullback.snd (twistedArrowProjection C)
      (prod.lift (lift Z Y ≫ mul) (SSet.const (opObjEquiv.symm x)))).app (op ⦋0⦌) v
    P.Transposes x (Y.app (op ⦋0⦌) b) (Z.app (op ⦋0⦌) b)
      ((pullback.fst (twistedArrowProjection C)
        (prod.lift (lift Z Y ≫ mul) (SSet.const (opObjEquiv.symm x)))).app (op ⦋0⦌) v)
      ((mate.map ≫ pullback.fst (twistedArrowProjection C)
        (prod.lift Z (Y ≫ oppositeExponential (P.exponential x)))).app (op ⦋0⦌) v)

/-- Read the action of the chosen unit on the evaluation at a vertex of the
base. This applies in particular to the identity arrows of the original
twisted-arrow index. -/
theorem FixedTargetCoherentMate.onEnds_transposes [C.Quasicategory] {mul : C ⊗ C ⟶ C}
    {P : ProductAdjointFamily mul} {x : C _⦋0⦌} {Z Y : B ⟶ C}
    (m : FixedTargetCoherentMate P x Z Y)
    (s : B ⟶ twistedArrow C) (hs : s ≫ twistedArrowSource C = lift Z Y ≫ mul)
    (ht : s ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x)) (b : B _⦋0⦌) :
    P.Transposes x (Y.app (op ⦋0⦌) b) (Z.app (op ⦋0⦌) b) (s.app (op ⦋0⦌) b)
      (MappingEnd.edgeAt (mappingEndPoint s hs ht ≫ m.mate.onEnds) b) := by
  rw [m.mate.onEnds_edgeAt]
  let p := twistedArrowProjection C
  let q := prod.lift (lift Z Y ≫ mul) (SSet.const (opObjEquiv.symm x))
  let j : B ⟶ pullback p q := pullback.lift s (𝟙 B) (by
    rw [Category.id_comp]
    apply prod.hom_ext
    · rw [Category.assoc]
      change s ≫ twistedArrowProjection C ≫ prod.fst = _
      rw [twistedArrowProjection_fst, hs]
      exact (prod.lift_fst _ _).symm
    · rw [Category.assoc]
      change s ≫ twistedArrowProjection C ≫ prod.snd = _
      rw [twistedArrowProjection_snd, ht]
      exact (prod.lift_snd _ _).symm)
  have hj₁ : j ≫ pullback.fst p q = s := pullback.lift_fst _ _ _
  have hj₂ : j ≫ pullback.snd p q = 𝟙 B := pullback.lift_snd _ _ _
  have hm := m.transposes (j.app (op ⦋0⦌) b)
  dsimp only at hm
  change P.Transposes x (Y.app _ ((j ≫ pullback.snd p q).app (op ⦋0⦌) b))
    (Z.app _ ((j ≫ pullback.snd p q).app (op ⦋0⦌) b))
    ((j ≫ pullback.fst p q).app (op ⦋0⦌) b)
    ((m.mate.applyLift s hs ht).app (op ⦋0⦌) b) at hm
  simpa only [hj₁, hj₂, NatTrans.id_app, ConcreteCategory.id_apply] using hm

private theorem hom_ext_thinNerve {D : Type u} [SmallCategory D] [Quiver.IsThin D] {U : SSet.{u}}
    {f g : U ⟶ nerve D} (h : ∀ v : U _⦋0⦌, f.app (op ⦋0⦌) v = g.app (op ⦋0⦌) v) :
    f = g := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro k
  have eq (f : U ⟶ nerve D) :
      (f.app (op n) x).obj k =
        (f.app (op ⦋0⦌) (U.map (SimplexCategory.const ⦋0⦌ n k).op x)).obj 0 := by
    have hf := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ n k).op) x
    exact (congrArg (fun v : ComposableArrows D 0 ↦ v.obj 0) hf).symm
  rw [eq f, eq g, h]

local notation "RMap" => LeanFormalizations.Quasicategories.rightMappingSpace

set_option backward.isDefEq.respectTransparency false in
private theorem subsingleton_rightMappingSpace {W : SSet.{u}} {D : Type u}
    [SmallCategory D] [Quiver.IsThin D]
    (i : W ⟶ nerve D) [Mono i] (a b : W _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((RMap a b).obj n) := by
  constructor
  intro f g
  apply SSet.yonedaEquiv.symm.injective
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj n.unop) a b).injective
  apply Subtype.ext
  apply (cancel_mono i).1
  let e := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj n.unop) a b
  apply hom_ext_thinNerve
  intro v
  rcases simplicialJoin_vertex_mem_range (stdSimplex.obj n.unop) Δ[0] v with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · change ((LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ (e (SSet.yonedaEquiv.symm f)).val ≫ i).app _ w) =
      ((LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ (e (SSet.yonedaEquiv.symm g)).val ≫ i).app _ w)
    rw [← Category.assoc, ← Category.assoc, (e (SSet.yonedaEquiv.symm f)).property.1,
      (e (SSet.yonedaEquiv.symm g)).property.1]
  · change ((LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ (e (SSet.yonedaEquiv.symm f)).val ≫ i).app _ w) =
      ((LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ (e (SSet.yonedaEquiv.symm g)).val ≫ i).app _ w)
    rw [← Category.assoc, ← Category.assoc, (e (SSet.yonedaEquiv.symm f)).property.2,
      (e (SSet.yonedaEquiv.symm g)).property.2]

private theorem isUnit_of_thinMappingSpaces {C D : SSet.{u}} [C.Quasicategory]
    {P Q : Type u} [SmallCategory P] [SmallCategory Q] [Quiver.IsThin P] [Quiver.IsThin Q]
    (i : C.op ⟶ nerve P) (j : D.op ⟶ nerve Q) [Mono i] [Mono j]
    {L : C ⟶ D} {R : D ⟶ C} (η : AdjunctionUnitTransformation L R)
    (h : ∀ (z : C _⦋0⦌) (x : D _⦋0⦌),
      Nonempty (D.Edge (L.app (op ⦋0⦌) z) x) ↔ Nonempty (C.Edge z (R.app (op ⦋0⦌) x))) :
    η.IsUnit := by
  intro z x
  let m := η.mappingSpaceComparison z x
  have : ∀ n, IsIso (m.app n) := by
    rintro ⟨n⟩
    apply (isIso_iff_bijective _).2
    constructor
    · intro a b _
      exact (subsingleton_rightMappingSpace j _ _ (op n)).elim a b
    · intro b
      let b₀ := (RMap (opObjEquiv.symm (R.app (op ⦋0⦌) x))
        (opObjEquiv.symm z)).map (SimplexCategory.const ⦋0⦌ n 0).op b
      have hx : Nonempty (C.Edge z (R.app (op ⦋0⦌) x)) :=
        edgeOpp.2 ⟨rightMappingSpaceVertexEquiv _ _ b₀⟩
      obtain ⟨e⟩ := edgeOpp.1 ((h z x).2 hx)
      let a₀ := (rightMappingSpaceVertexEquiv _ _).symm e
      let a := (RMap (opObjEquiv.symm x)
        (opObjEquiv.symm (L.app (op ⦋0⦌) z))).map (SimplexCategory.const n ⦋0⦌ 0).op a₀
      exact ⟨a, (subsingleton_rightMappingSpace i _ _ (op n)).elim _ _⟩
  have : IsIso m := NatIso.isIso_of_isIso_app _
  exact inferInstanceAs (IsIso (toKanHomotopyCategory.map m))

set_option backward.isDefEq.respectTransparency false in
/-- The nerve of an ordinary adjunction between posets uses the nerve of
its given ordinary unit. -/
theorem isQuasicategoryLeftAdjoint_nerve_poset {D E : Type u} [PartialOrder D] [PartialOrder E]
    {L : D ⥤ E} {R : E ⥤ D} (h : L ⊣ R) :
    IsQuasicategoryLeftAdjoint (nerveMap L) (nerveMap R) := by
  let hUnit := nerveNatTransHomotopy h.unit
  have h₀ : nerveMap (𝟭 D) = 𝟙 (nerve D) := nerveFunctor.map_id (Cat.of D)
  have h₁ : nerveMap (L ⋙ R) = nerveMap L ≫ nerveMap R :=
    nerveFunctor.map_comp L.toCatHom R.toCatHom
  let η : AdjunctionUnitTransformation (nerveMap L) (nerveMap R) := by
    change SSet.Homotopy (𝟙 (nerve D)) (nerveMap L ≫ nerveMap R)
    rw [← h₀, ← h₁]
    exact hUnit
  apply (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
  refine ⟨η, isUnit_of_thinMappingSpaces (nerveOpIso D).inv (nerveOpIso E).inv η ?_⟩
  intro z x
  let e₁ := nerve.homEquiv (x := (nerveMap L).app (op ⦋0⦌) z) (y := x)
  let e₂ := nerve.homEquiv (x := z) (y := (nerveMap R).app (op ⦋0⦌) x)
  exact e₁.nonempty_congr.trans ((h.homEquiv _ _).nonempty_congr.trans e₂.nonempty_congr.symm)

private theorem adjoint_of_edge_iff_from_poset {D E : Type u} [PartialOrder D]
    [SmallCategory E] [Quiver.IsThin E]
    {W : SSet.{u}} [W.Quasicategory] (j : W.op ⟶ nerve E) [Mono j]
    (L : nerve D ⟶ W) (R : W ⟶ nerve D)
    (h : ∀ (z : (nerve D) _⦋0⦌) (y : W _⦋0⦌),
      Nonempty (W.Edge (L.app (op ⦋0⦌) z) y) ↔
        Nonempty ((nerve D).Edge z (R.app (op ⦋0⦌) y))) :
    IsQuasicategoryLeftAdjoint L R := by
  let G := (nerveFunctor.preimage (X := Cat.of D) (Y := Cat.of D) (L ≫ R)).toFunctor
  have hG : nerveMap G = L ≫ R := nerveFunctor.map_preimage _
  have ha (a : D) : a ⟶ G.obj a := by
    let z : (nerve D) _⦋0⦌ := nerveEquiv.symm a
    have e : (nerve D).Edge z ((nerveMap G).app (op ⦋0⦌) z) := by
      rw [hG, NatTrans.comp_app, ConcreteCategory.comp_apply]
      exact ((h z (L.app (op ⦋0⦌) z)).1 ⟨SSet.Edge.id _⟩).some
    have hv : nerveEquiv z = a := Equiv.apply_symm_apply _ _
    exact eqToHom hv.symm ≫ nerve.homEquiv e ≫ eqToHom (congrArg G.obj hv)
  let α : 𝟭 D ⟶ G :=
    { app := ha
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  have hId : nerveMap (𝟭 D) = 𝟙 (nerve D) := nerveFunctor.map_id (Cat.of D)
  let η : AdjunctionUnitTransformation L R := by
    change SSet.Homotopy (𝟙 (nerve D)) (L ≫ R)
    rw [← hId, ← hG]
    exact nerveNatTransHomotopy α
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨η, isUnit_of_thinMappingSpaces (nerveOpIso D).inv j η h⟩

/-- For a poset nerve the symmetry of the actual multiplication makes the
chosen fixed-target exponential right adjoint to its opposite. -/
theorem ProductAdjointFamily.posetExponentialAdjunction {D : Type u} [PartialOrder D]
    {mul : nerve D ⊗ nerve D ⟶ nerve D} (P : ProductAdjointFamily mul)
    (x : (nerve D) _⦋0⦌)
    (symmetry : ∀ (y z : (nerve D) _⦋0⦌),
      mul.app (op ⦋0⦌) (y, z) = mul.app (op ⦋0⦌) (z, y)) :
    IsQuasicategoryLeftAdjoint (oppositeExponential (P.exponential x)) (P.exponential x) := by
  let : (nerve D).op.Quasicategory := quasicategory_op
  apply adjoint_of_edge_iff_from_poset (opFunctorCompOpFunctorIso.hom.app (nerve D))
  intro z y
  obtain ⟨y, rfl⟩ := opObjEquiv.symm.surjective y
  have hz : (oppositeExponential (P.exponential x)).app (op ⦋0⦌) z =
      opObjEquiv.symm ((P.exponential x).app (op ⦋0⦌) (opObjEquiv.symm z)) := by
    apply opObjEquiv.injective
    rw [oppositeExponential_vertex, Equiv.apply_symm_apply]
  rw [hz]
  refine edgeOpp.symm.trans ((P.nonemptyEdge_iff x z y).symm.trans ?_)
  rw [symmetry y z]
  exact P.nonemptyEdge_iff x y z

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A vertex of the pullback has the exact source and target of the
underlying twisted edge, as prescribed by the two diagrams. -/
private def mappingFamily_edge {S : B ⟶ C} {T : B ⟶ C.op} (v : (MappingFamily S T) _⦋0⦌) :
    let p := twistedArrowProjection C
    let q := prod.lift S T
    let b := (pullback.snd p q).app (op ⦋0⦌) v
    C.Edge (S.app (op ⦋0⦌) b) (opObjEquiv (T.app (op ⦋0⦌) b)) := by
  dsimp only
  let p := twistedArrowProjection C
  let q := prod.lift S T
  let a := (pullback.fst p q).app (op ⦋0⦌) v
  let e : C.Edge (C.δ 1 a) (C.δ 0 a) := ⟨a, rfl, rfl⟩
  have hs : pullback.fst p q ≫ twistedArrowSource C = pullback.snd p q ≫ S := by
    rw [← twistedArrowProjection_fst, ← Category.assoc, pullback.condition,
      Category.assoc, prod.lift_fst]
  have ht : pullback.fst p q ≫ twistedArrowTarget C = pullback.snd p q ≫ T := by
    rw [← twistedArrowProjection_snd, ← Category.assoc, pullback.condition,
      Category.assoc, prod.lift_snd]
  refine ⟨a, (twistedArrow_endpoints e).1.symm.trans ?_, (twistedArrow_endpoints e).2.symm.trans ?_⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hs _) v
  · exact congrArg opObjEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app ht _) v)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over a poset nerve the map of right fibrations has the specified
transpose on every evaluation edge. -/
def ProductAdjointFamily.posetCoherentMate {D : Type u} [PartialOrder D]
    {mul : nerve D ⊗ nerve D ⟶ nerve D} (P : ProductAdjointFamily mul)
    (x : (nerve D) _⦋0⦌) (Z Y : B ⟶ nerve D) : FixedTargetCoherentMate P x Z Y where
  mate := P.posetEndMate x Z Y
  transposes := by
    intro v
    let m := P.posetEndMate x Z Y
    let p := twistedArrowProjection (nerve D)
    let q := prod.lift (lift Z Y ≫ mul) (SSet.const (opObjEquiv.symm x))
    let q' := prod.lift Z (Y ≫ oppositeExponential (P.exponential x))
    let b := (pullback.snd p q).app (op ⦋0⦌) v
    let y := Y.app (op ⦋0⦌) b
    let z := Z.app (op ⦋0⦌) b
    let a : (Δ[0] : SSet.{u}) ⟶ nerve D := SSet.yonedaEquiv.symm y
    obtain ⟨η, hη, hUnit⟩ := P.unitAt a
    have hl : (atPoint (nerve D) a ≫ mul).app (op ⦋0⦌) z =
        (lift Z Y ≫ mul).app (op ⦋0⦌) b := by
      rw [fixedProduct_app_vertex]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, lift_app_value, y, z]
    have hx : opObjEquiv ((SSet.const (X := B) (opObjEquiv.symm x)).app (op ⦋0⦌) b) = x := by
      apply opObjEquiv.symm.injective
      rw [Equiv.symm_apply_apply, SSet.const_app]
      change (nerve D).op.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (opObjEquiv.symm x) = _
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by
        apply SimplexCategory.Hom.ext
        ext i
        fin_cases i
        rfl]
      simp
    let e := mappingFamily_edge v
    let e' := mappingFamily_edge (m.map.app (op ⦋0⦌) v)
    have hb : (pullback.snd p q').app (op ⦋0⦌) (m.map.app (op ⦋0⦌) v) = b :=
      ConcreteCategory.congr_hom (NatTrans.congr_app m.over _) v
    have hr : opObjEquiv ((Y ≫ oppositeExponential (P.exponential x)).app (op ⦋0⦌) b) =
        (rightAt (P.paired ≫ rightEndpoint (nerve D) (nerve D)) a).app (op ⦋0⦌) x :=
      (oppositeExponential_vertex _ y).trans (P.exponential_app_vertex x y)
    let f : (nerve D).Edge ((atPoint (nerve D) a ≫ mul).app (op ⦋0⦌) z) x :=
      ⟨e.edge, e.src_eq.trans hl.symm, e.tgt_eq.trans hx⟩
    let f' : (nerve D).Edge z
        ((rightAt (P.paired ≫ rightEndpoint (nerve D) (nerve D)) a).app (op ⦋0⦌) x) :=
      ⟨e'.edge, e'.src_eq.trans (congrArg (Z.app (op ⦋0⦌) ·) hb),
        e'.tgt_eq.trans ((congrArg (fun b ↦
          opObjEquiv ((Y ≫ oppositeExponential (P.exponential x)).app (op ⦋0⦌) b)) hb).trans hr)⟩
    refine ⟨η, hη, hUnit, f, f', rfl, rfl, ?_⟩
    let rf := f.map (rightAt (P.paired ≫ rightEndpoint (nerve D) (nerve D)) a)
    have hComp : (η.component z).comp rf = f' :=
      nerve.homEquiv.injective (Subsingleton.elim _ _)
    exact ⟨hComp ▸ (η.component z).compStruct rf⟩

end

end HigherToposTheory.WeakExponentialLimit
