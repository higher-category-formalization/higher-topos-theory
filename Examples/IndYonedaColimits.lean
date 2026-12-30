module

import HigherToposTheory.Chapter5.IndYonedaColimits
import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.RightExactInitialVertices

/-!
# The Yoneda embedding into Ind-objects and colimits

* An initial object of `C` stays initial in `Ind_κ(C)`, but it is never initial in `P(C)`. So
  HTT Proposition 5.3.5.14 fails if `Ind_κ(C)` is replaced by the presheaf category.
* In the nerve of a join-semilattice, the join of two elements is a finite coproduct which the
  Yoneda embedding into Ind-objects preserves.
* The functor from the empty category to the point is not `κ`-right exact, so by HTT
  Proposition 5.3.5.13 restriction of presheaves along it does not preserve Ind-objects.
-/

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (leftFibrations uliftJoinStdIso uliftStdIso
  quasicategory_ulift_iff quasicategory_op)
open scoped Simplicial

universe u v

namespace HigherToposTheory.Examples.IndYonedaColimits

noncomputable section

/-- A `κ`-filtered simplicial set has a vertex. -/
private theorem nonempty_of_isKappaFiltered {X : SSet.{u}} {κ : Cardinal.{v}}
    (h : IsKappaFiltered X κ) : Nonempty (X _⦋0⦌) := by
  obtain ⟨g, -⟩ := h.2.2 (K := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}))
    (hasCardinalLT_of_finite _ κ h.2.1.aleph0_le)
    (Subcomplex.isInitialBot.to X)
  exact ⟨SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ g)⟩

/-- A contractible Kan complex is `κ`-filtered. -/
private theorem isKappaFiltered_of_rlp {X T : SSet.{u}} (hT : IsTerminal T) (t : X ⟶ T)
    (h : (monomorphisms SSet.{u}).rlp t) {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered X κ := by
  have ext {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (f : A ⟶ X) : ∃ g : B ⟶ X, i ≫ g = f := by
    let sq : CommSq f i t (hT.from B) := ⟨hT.hom_ext _ _⟩
    obtain ⟨l⟩ := ((h i (monomorphisms.infer_property i)).sq_hasLift sq).exists_lift
    exact ⟨l.l, l.fac_left⟩
  refine ⟨⟨fun {n i} f _ _ ↦ ?_⟩, hκ, fun K _ f ↦ ?_⟩
  · obtain ⟨g, hg⟩ := ext Λ[n + 2, i].ι f
    exact ⟨g, hg.symm⟩
  · have : Mono (simplicialRightConeDiagram.app K) :=
      LeanFormalizations.Quasicategories.mono_inl K Δ[0]
    exact ext _ f

/-- If `x` is an object of `C` whose image in presheaves is initial, then the restriction to `x` of
every presheaf on `C` is an Ind-object on the point. -/
private theorem isIndObject_restrict_of_isInitial {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌)
    (hx : LeanFormalizations.Quasicategories.IsInitial (printedPresheaves C)
      ((printedYonedaEmbedding C).app (op ⦋0⦌) (ULift.up x)))
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (F : (printedPresheaves C) _⦋0⦌) :
    IsIndObject (Δ[0] : SSet.{u}) κ (((pre ((SSet.uliftFunctor.{u + 1, u}).map
      (SSet.opFunctor.map (SSet.const x : Δ[0] ⟶ C)))).app spaces.{u}).app (op ⦋0⦌) F) := by
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hid : SimplicialMap.IsFullyFaithful (𝟙 (printedPresheaves C)) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso _))).1
  refine (isKappaFiltered_pullback_overcategory_iff_isIndObject_restrict (SSet.const x) hid
    (Category.comp_id _) F κ).1 ?_
  let p : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves C := SSet.const F
  let t := uliftStdIso.{u, u + 1} ⦋0⦌
  let a : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}) ⟶ printedPresheaves C :=
    (SSet.uliftFunctor.{u + 1, u}).map (SSet.const x) ≫ printedYonedaEmbedding C
  let c : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves C :=
    SSet.const ((printedYonedaEmbedding C).app (op ⦋0⦌) (ULift.up x))
  have ha : a = t.hom ≫ c := by
    have h₀ : (SSet.uliftFunctor.{u + 1, u}).map (SSet.const x : Δ[0] ⟶ C) =
        t.hom ≫ SSet.const (ULift.up x) := by
      ext d y
      rfl
    unfold a c
    rw [h₀, Category.assoc]
    exact congrArg (t.hom ≫ ·) (SSet.const_comp _ _)
  let r := LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p
  have hm := (LeanFormalizations.Quasicategories.isInitial_iff_rlp_monomorphisms_rightMappingSpace
    _).1 hx F
  have e : pullback r a ≅ pullback r c :=
    asIso (pullback.map r a r c (𝟙 _) t.hom (𝟙 _) (by simp) (by rw [Category.comp_id, ha]))
  exact (isKappaFiltered_iff_of_iso (pullbackSymmetry a (simplicialOvercategoryProjection p) ≪≫
    simplicialOvercategoryPullbackIsoShared p a ≪≫ e) κ).2
      (isKappaFiltered_of_rlp terminalIsTerminal _ hm hκ)

/-- The image of an object under the Yoneda embedding is never initial in presheaves, since there is
no map from a representable presheaf to the empty one. -/
theorem not_isInitial_printedYonedaEmbedding {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    ¬ LeanFormalizations.Quasicategories.IsInitial (printedPresheaves C)
      ((printedYonedaEmbedding C).app (op ⦋0⦌) (ULift.up x)) := by
  intro hx
  let E : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  let q : E ⟶ C.op := Subcomplex.isInitialBot.to C.op
  have hE (d : SimplexCategoryᵒᵖ) (y : E.obj d) : False := y.property
  have hq : leftFibrations q := by
    refine (isLeftFibration_iff_leftFibrations q).1 fun n i _ ↦ ⟨fun {f} _ _ ↦ ?_⟩
    have hv : stdSimplex.obj₀Equiv.symm i ∈ (horn (n + 1) i).obj (op ⦋0⦌) := by
      obtain ⟨j, hj⟩ := exists_ne i
      refine (mem_horn_iff_notMem_range _ i).2 ⟨j, hj, ?_⟩
      rintro ⟨k, hk⟩
      exact hj hk.symm
    exact (hE _ (f.app (op ⦋0⦌) ⟨_, hv⟩)).elim
  let F := functionSpaceVertexEquiv _ _ (smallLeftFibrationDiagram q)
  let g := (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (SSet.const x : Δ[0] ⟶ C))
  have h := isIndObject_restrict_of_isInitial x hx Cardinal.isRegular_aleph0.{0} F
  let : (Δ[0] : SSet.{u}).op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}).op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have hz := (zigzag_pullback g (smallLeftFibration_classification q hq)).isKappaFiltered_op_iff
    Cardinal.aleph0.{0}
  have e : ((Over.pullback (g ≫ smallLeftFibrationDiagram q)).obj
      (Over.mk pointedSpacesProjection)).left.op ≅ ((Over.pullback g).obj
        (Over.mk (pullback.snd pointedSpacesProjection (smallLeftFibrationDiagram q)))).left.op :=
    SSet.opFunctor.mapIso ((Over.forget _).mapIso
      ((Over.pullbackComp g (smallLeftFibrationDiagram q)).app (Over.mk pointedSpacesProjection)))
  have hF : printedPresheafMap (Δ[0] : SSet.{u}) (((pre g).app spaces.{u}).app (op ⦋0⦌) F) =
      g ≫ smallLeftFibrationDiagram q := by
    unfold F
    rw [functionSpaceVertexEquiv_pre]
    exact Equiv.symm_apply_apply _ _
  have h' : IsKappaFiltered ((Over.pullback (g ≫ smallLeftFibrationDiagram q)).obj
      (Over.mk pointedSpacesProjection)).left.op Cardinal.aleph0.{0} :=
    (congrArg (fun t ↦ IsKappaFiltered (pullback pointedSpacesProjection t).op
      Cardinal.aleph0.{0}) hF).mp h
  obtain ⟨y⟩ := nonempty_of_isKappaFiltered (hz.2 ((isKappaFiltered_iff_of_iso e _).1 h'))
  exact hE _ ((pullback.fst ((SSet.uliftFunctor.{u + 1, u}).map q) g).app _ (opObjEquiv y)).down

/-- An initial object of `C` is initial in `Ind_κ(C)`, but its image in presheaves is not. -/
theorem isInitial_indObjects_and_not_isInitial_presheaves {C : SSet.{u}} [C.Quasicategory]
    {x : C _⦋0⦌} (hx : LeanFormalizations.Quasicategories.IsInitial C x) {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) {J : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ (indObjects C κ : SSet.{u + 1})}
    (hJ : J ≫ (indObjects C κ).ι = printedYonedaEmbedding C) :
    LeanFormalizations.Quasicategories.IsInitial (indObjects C κ : SSet.{u + 1})
        (J.app (op ⦋0⦌) (ULift.up x)) ∧
      ¬ LeanFormalizations.Quasicategories.IsInitial (printedPresheaves C)
        ((indObjects C κ).ι.app (op ⦋0⦌) (J.app (op ⦋0⦌) (ULift.up x))) := by
  refine ⟨(isKappaRightExact_yoneda_indObjects hκ hJ).isInitial_image
    ((IndAmbient.isInitial_lift_iff x).2 hx), fun h ↦ not_isInitial_printedYonedaEmbedding x ?_⟩
  rw [← hJ]
  exact h

section Join

variable {U : Type u} [SemilatticeSup U]

/-- The diagram on `∂Δ[1]` with values `a` and `b`. -/
private def pairDiagram (a b : U) : (∂Δ[1] : SSet.{u}) ⟶ nerve U :=
  (nervePosetHomEquiv _ U).symm ⟨fun k ↦ if stdSimplex.obj₀Equiv k.val = 0 then a else b, fun e ↦ by
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range e.val).1 e.property
    have h : e.val 0 = e.val 1 := by
      have h₀ : e.val 0 ≠ j := fun h ↦ hj ⟨0, h⟩
      have h₁ : e.val 1 ≠ j := fun h ↦ hj ⟨1, h⟩
      omega
    have h' : stdSimplex.obj₀Equiv (((∂Δ[1] : SSet.{u}).δ 1 e).val) =
        stdSimplex.obj₀Equiv (((∂Δ[1] : SSet.{u}).δ 0 e).val) := h
    exact (congrArg (fun t ↦ if t = 0 then a else b) h').le⟩

private theorem posetNerveEval_pairDiagram (a b : U) (k : (∂Δ[1] : SSet.{u}) _⦋0⦌) :
    posetNerveEval (pairDiagram a b) k = if stdSimplex.obj₀Equiv k.val = 0 then a else b :=
  congrFun (congrArg Subtype.val ((nervePosetHomEquiv _ U).apply_symm_apply _)) k

private theorem posetNerveEval_const (a : U) (l : (Δ[0] : SSet.{u}) _⦋0⦌) :
    posetNerveEval (SSet.const (nerveEquiv.symm a) : Δ[0] ⟶ nerve U) l = a := by
  have h : (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve U).app (op ⦋0⦌) l =
      nerveEquiv.symm a := by
    obtain rfl : l = stdSimplex.objEquiv.symm (𝟙 _) :=
      stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
    exact SSet.yonedaEquiv_const (X := nerve U) (nerveEquiv.symm a)
  exact (congrArg nerveEquiv h).trans (nerveEquiv.apply_symm_apply a)

private theorem pairDiagram_le (a b : U) (k : (∂Δ[1] : SSet.{u}) _⦋0⦌)
    (l : (Δ[0] : SSet.{u}) _⦋0⦌) : posetNerveEval (pairDiagram a b) k ≤
      posetNerveEval (SSet.const (nerveEquiv.symm (a ⊔ b)) : Δ[0] ⟶ nerve U) l := by
  rw [posetNerveEval_pairDiagram, posetNerveEval_const]
  split_ifs
  exacts [le_sup_left, le_sup_right]

/-- The cone on `pairDiagram a b` with cone point `a ⊔ b`. -/
private def joinCone (a b : U) : simplicialRightCone (∂Δ[1] : SSet.{u}) ⟶ nerve U :=
  (nervePosetJoinHomEquiv _ _ U).symm ⟨(pairDiagram a b, SSet.const (nerveEquiv.symm (a ⊔ b))),
    pairDiagram_le a b⟩

private theorem isColimitDiagram_joinCone (a b : U) : IsColimitDiagram (joinCone a b) := by
  have h := congrArg Subtype.val ((nervePosetJoinHomEquiv _ _ U).apply_symm_apply
    ⟨(pairDiagram a b, SSet.const (nerveEquiv.symm (a ⊔ b))), pairDiagram_le a b⟩)
  have h₁ : simplicialJoinInl _ _ ≫ joinCone a b = pairDiagram a b := congrArg Prod.fst h
  have h₂ : simplicialJoinInr _ _ ≫ joinCone a b = SSet.const (nerveEquiv.symm (a ⊔ b)) :=
    congrArg Prod.snd h
  have h₃ : rightConeApex (joinCone a b) = a ⊔ b :=
    (congrArg (fun t ↦ posetNerveEval t (stdSimplex.obj₀Equiv.symm 0)) h₂).trans
      (posetNerveEval_const _ _)
  have h₄ : Set.range (posetNerveEval (pairDiagram a b)) = {a, b} := by
    have hv (i : Fin 2) : ∃ k : (∂Δ[1] : SSet.{u}) _⦋0⦌, stdSimplex.obj₀Equiv k.val = i := by
      refine ⟨⟨stdSimplex.obj₀Equiv.symm i, ?_⟩, Equiv.apply_symm_apply _ _⟩
      obtain ⟨j, hj⟩ := exists_ne i
      refine (mem_boundary_iff_notMem_range _).2 ⟨j, ?_⟩
      rintro ⟨k, hk⟩
      exact hj hk.symm
    ext c
    constructor
    · rintro ⟨k, rfl⟩
      rw [posetNerveEval_pairDiagram]
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · obtain ⟨k, hk⟩ := hv 0
        exact ⟨k, (posetNerveEval_pairDiagram _ _ _).trans (ite_eq_left hk)⟩
      · obtain ⟨k, hk⟩ := hv 1
        exact ⟨k, (posetNerveEval_pairDiagram _ _ _).trans (ite_eq_right (by rw [hk]; decide))⟩
  refine (isColimitDiagram_nerve_iff (joinCone a b)).2 ?_
  have h₅ : IsLUB (Set.range (posetNerveEval (pairDiagram a b)))
      (rightConeApex (joinCone a b)) := by
    rw [h₃, h₄]
    exact isLUB_pair
  exact (congrArg (fun t ↦ IsLUB (Set.range (posetNerveEval t)) (rightConeApex (joinCone a b)))
    h₁).mpr h₅

/-- In a join-semilattice `U`, the join `a ⊔ b` is a coproduct of `a` and `b`, and it remains a
coproduct in Ind-objects of the nerve of `U`. -/
theorem isColimitDiagram_joinCone_yoneda (a b : U)
    {J : (SSet.uliftFunctor.{u + 1, u}).obj (nerve U) ⟶
      (indObjects (nerve U) Cardinal.aleph0.{v} : SSet.{u + 1})}
    (hJ : J ≫ (indObjects (nerve U) Cardinal.aleph0.{v}).ι = printedYonedaEmbedding (nerve U)) :
    IsColimitDiagram ((uliftJoinStdIso.{u, u + 1} (∂Δ[1] : SSet.{u}) ⦋0⦌).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (joinCone a b) ≫ J) :=
  isColimitDiagram_yoneda_indObjects_of_finite hJ (isColimitDiagram_joinCone a b)

end Join

/-- Some Ind-object on the point restricts to a presheaf on the empty `∞`-category which is not an
Ind-object. By `isKappaRightExact_iff_forall_isIndObject_restrict` the map from the empty simplicial
set to the point is not `κ`-right exact. -/
theorem exists_isIndObject_not_isIndObject_restrict {E : SSet.{u}} [E.Quasicategory]
    (hE : IsEmpty (E _⦋0⦌)) (f : E ⟶ Δ[0]) {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    ∃ F : (printedPresheaves (Δ[0] : SSet.{u})) _⦋0⦌, IsIndObject (Δ[0] : SSet.{u}) κ F ∧
      ¬ IsIndObject E κ (((pre ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map f))).app
        spaces.{u}).app (op ⦋0⦌) F) := by
  let : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  by_contra! h
  have hf := (isKappaRightExact_iff_forall_isIndObject_restrict hκ f).2 h
  have hpt : IsKappaFiltered (Δ[0] : SSet.{u}) κ :=
    isKappaFiltered_of_rlp stdSimplex.isTerminalObj₀ (𝟙 _) (MorphismProperty.rlp_of_isIso _ _) hκ
  obtain ⟨y⟩ := nonempty_of_isKappaFiltered (hf.2.2.2 (𝟙 _)
    ((isRightFibration_iff_rightFibrations _).2 (MorphismProperty.rlp_of_isIso _ _)) hpt)
  exact hE.false ((pullback.fst f (𝟙 _)).app _ y)

end

end HigherToposTheory.Examples.IndYonedaColimits
