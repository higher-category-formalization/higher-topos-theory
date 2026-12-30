module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter6.CechNerveExistence
import HigherToposTheory.Chapter6.ConnectivityLocalization
import HigherToposTheory.Chapter6.ConnectivityUniverseLift
import HigherToposTheory.Chapter6.GeneralizedHypercoverings
import HigherToposTheory.Chapter6.Hypercoverings
import HigherToposTheory.Chapter6.HypercoverDescent
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.HypercoverRealization
import HigherToposTheory.Chapter7.InfinityToposConnectivityAmbient
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-!
# Examples for HTT Definition 6.5.3.2 and Remark 6.5.3.3 (Hypercoverings in spaces)

Concrete positive and negative witnesses in the ∞-topos `spaces.{0}` exercising
`HigherToposTheory.Chapter6.Hypercoverings`:

1. **Non-trivial effective hypercovering (`exists_nonconstant_effectiveHypercovering_spaces`)**:
   the Čech nerve of the non-equivalence effective epimorphism `twoToOne : discreteKan Bool ⟶
   discreteKan PUnit` is an `IsEffectiveHypercovering` of `spaces.{0}` whose degree-`0` object is
   not final (two connected components).
2. **Constant effective hypercovering (`isEffectiveHypercovering_const_point_spaces`)**:
   the constant simplicial object at the one-point space is an `IsEffectiveHypercovering`.
3. **Degree-`0` negative witness (`not_isHypercovering_const_empty_spaces`)**:
   the constant simplicial object at the empty space fails the `n = 0` hypercovering condition
   (`IsHypercovering.isEffectiveEpimorphism_to_isFinal`) and is therefore not a hypercovering.
4. **Degree-`1` negative witness (`passes_zero_and_not_isHypercovering_const_bool_spaces`)**:
   the constant simplicial object at the two-point discrete space `discreteKan Bool` passes the
   `n = 0` hypercovering condition (`Bool ⟶ *` is an effective epimorphism) and fails the `n = 1`
   condition (`IsHypercovering.isEffectiveEpimorphism_to_binaryProduct`), because the diagonal
   `Bool ⟶ Bool × Bool` misses `(false, true)` on `π₀`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.Hypercoverings

noncomputable section

/-- The one-point discrete space in `spaces.{0}`. -/
abbrev ptSpace : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan PUnit.{1})

/-- The empty discrete space in `spaces.{0}`. -/
abbrev emptySpace : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan PEmpty.{1})

/-- The two-point discrete space in `spaces.{0}`. -/
abbrev boolSpace : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan Bool)

/-- The canonical projection `discreteKan Bool ⟶ discreteKan PUnit`. -/
def twoToOne : (discreteKan Bool).obj ⟶ (discreteKan PUnit.{1}).obj :=
  (discreteKanFunctor.map (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit))).hom

/-- The unique map `discreteKan PEmpty ⟶ discreteKan PUnit`. -/
def emptyToOne : (discreteKan PEmpty.{1}).obj ⟶ (discreteKan PUnit.{1}).obj :=
  (discreteKanFunctor.map (TypeCat.ofHom (fun x : PEmpty.{1} ↦ (x.elim : PUnit.{1})))).hom

/-- Point inclusions `discreteKan PUnit ⟶ discreteKan Bool`. -/
def boolPoint (b : Bool) : (discreteKan PUnit.{1}).obj ⟶ (discreteKan Bool).obj :=
  (discreteKanFunctor.map (TypeCat.ofHom (fun _ : PUnit.{1} ↦ b))).hom

private theorem pi0_discreteBool_ne :
    (SSet.π₀.mk (X := (discreteKan Bool).obj) false) ≠
      SSet.π₀.mk (X := (discreteKan Bool).obj) true := fun h ↦
  Bool.false_ne_true (congrArg (π₀DiscreteKanEquiv Bool) h)

private theorem surjective_mapπ₀_twoToOne : Function.Surjective (SSet.mapπ₀ twoToOne) := by
  intro c
  induction c with
  | mk v =>
    cases v
    exact ⟨SSet.π₀.mk false, rfl⟩

/-- `twoToOne : discreteKan Bool ⟶ discreteKan PUnit` is an effective epimorphism in `spaces.{0}`. -/
theorem isEffectiveEpimorphism_twoToOne : IsEffectiveEpimorphism (spacesEdge twoToOne) :=
  (isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀ twoToOne).2 surjective_mapπ₀_twoToOne

/-- `twoToOne` is not an equivalence in `spaces.{0}`. -/
theorem not_isIso_twoToOne : ¬ IsIso (homMk (spacesEdge twoToOne)) := by
  intro hIso
  have hBij := (isIso_iff_bijective _).1 (spacesπ₀.map_isIso (homMk (spacesEdge twoToOne)))
  have hEq : (spacesπ₀.map (homMk (spacesEdge twoToOne))) (SSet.π₀.mk false) =
      (spacesπ₀.map (homMk (spacesEdge twoToOne))) (SSet.π₀.mk true) := by
    rw [spacesπ₀_map_spacesEdge]
    rfl
  exact pi0_discreteBool_ne (hBij.1 hEq)

private abbrev P := PresheafAmbient.presheaves.{0, 2} (Δ[0] : SSet.{0})

private def eval : P ≅ (SSet.uliftFunctor.{2, 1}).obj spaces.{0} :=
  (SSet.uliftFunctor.{2, 1}).mapIso presheaves.pointIso

private def cover := (IndAmbient.liftEdge.{1, 2} (spacesEdge twoToOne)).map eval.inv

private theorem P_topos : IsInfinityTopos.{0, 2} P :=
  InfinityToposIsSemitopos.isInfinityTopos_presheaves _

private abbrev slicePoint := eval.inv.app (op ⦋0⦌) (ULift.up ptSpace)
private abbrev PointSlice := simplicialOvercategory (SSet.const slicePoint : (Δ[0] : SSet.{2}) ⟶ P)

private theorem slice_topos : IsInfinityTopos.{0, 2} PointSlice :=
  isInfinityTopos_simplicialOvercategory_anyUniverse P_topos _

private theorem not_isFinal_cover : ¬ IsFinal PointSlice (overcategoryVertex cover) := by
  intro h
  let := P_topos.quasicategory_ambient
  have hIso := (isFinal_overcategoryVertex_iff cover).1 h
  have hFF := ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso eval.inv)).1
  obtain ⟨ff⟩ := hFF.ordinary
  let := ff.reflectsIsomorphisms
  have hMapped : IsIso ((mapHomotopyCategory eval.inv).map
      (homMk (IndAmbient.liftEdge.{1, 2} (spacesEdge twoToOne)))) := hIso
  let e := IndAmbient.liftEdge.{1, 2} (spacesEdge twoToOne)
  have he := isIso_of_reflects_iso (homMk e) (mapHomotopyCategory eval.inv)
  let : ((SSet.uliftFunctor.{2, 1}).obj spaces.{0}).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  exact not_isIso_twoToOne ((isTruncatedMorphism_neg_two_iff_isIso _).1
    ((IndAmbient.isTruncatedMorphism_liftEdge_iff _ _).1
      ((isTruncatedMorphism_neg_two_iff_isIso e).2 he)))

/-- In ambient universe `2`, the point slice of the presheaf ∞-topos on a point
contains the nonfinal object given by the two-to-one map of discrete spaces. -/
example : IsInfinityTopos.{0, 2} PointSlice ∧ ¬ IsFinal PointSlice (overcategoryVertex cover) :=
  ⟨slice_topos, not_isFinal_cover⟩

private theorem isEffectiveEpimorphism_cover : IsEffectiveEpimorphism cover := by
  let := P_topos.quasicategory_ambient
  let : ((SSet.uliftFunctor.{2, 1}).obj spaces.{0}).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  have hEff := (IndAmbient.isEffectiveEpimorphism_liftEdge_iff.{1, 2} _).2
    isEffectiveEpimorphism_twoToOne
  exact hEff.map_of_leftExact_leftAdjoint (isLeftExact_of_isIso eval.inv)
    (isQuasicategoryLeftAdjoint_of_iso eval.symm)

/-- The effective-epimorphism test by discrete targets applies to the
two-to-one map of presheaves in ambient universe `2`. -/
example : ∀ T : P _⦋0⦌, IsTruncatedObject 0 T → Function.Injective
    fun φ : HomotopyCategory.mk _ ⟶ HomotopyCategory.mk T ↦ homMk cover ≫ φ :=
  (P_topos.connectivityAmbient_anyUniverse.isEffectiveEpimorphism_iff_injective cover).1
    isEffectiveEpimorphism_cover

/-- The Čech hypercover of the two-to-one map in its actual point slice has a
nonfinal zeroth term. Its realization arrow is ∞-connective and is inverted by
the ordinary hypercover localization in ambient universe `2`. -/
example : ∃ W V : AugmentedSimplicialObjectIn PointSlice,
    IsEffectiveHypercovering W.forget ∧
      (¬ IsFinal PointSlice (SSet.yonedaEquiv (W.forget.degree 0))) ∧
      IsGeometricRealization W.forget V ∧
      SSet.yonedaEquiv.symm (overVertexEdgeStruct slicePoint
        (V.app (op ⦋0⦌) augmentedEmptyVertex)).edge ∈ infinityConnectiveEdges P ∧
      ∃ L : P ⟶ (fullSubcategory P (hypercompleteObjects P) : SSet.{2}),
        IsLocalizationAt (fun _ _ e ↦
          SSet.yonedaEquiv.symm e.edge ∈ hypercoverRealizationArrows P) L ∧
        IsIso (homMk ((overVertexEdgeStruct slicePoint
          (V.app (op ⦋0⦌) augmentedEmptyVertex)).map L)) := by
  let := P_topos.quasicategory_ambient
  let := slice_topos.quasicategory_ambient
  let t := overcategoryVertex (Edge.id slicePoint)
  have ht : IsFinal PointSlice t := (isFinal_overcategoryVertex_iff (Edge.id slicePoint)).2
    (by rw [HomotopyCategory.homMk_id]; infer_instance)
  obtain ⟨f, h₀, h₁⟩ := ht.exists_hom (overcategoryVertex cover)
  let g := Edge.mk f h₀ h₁
  have hz := (P_topos.isNConnectiveObject_overcategoryVertex_iff_anyUniverse cover 0).2
    ((isNConnective_zero_iff _).2 isEffectiveEpimorphism_cover)
  have hg := (isNConnective_zero_iff g).1 ((isNConnectiveObject_iff ht g).1 hz)
  obtain ⟨W, hW⟩ := exists_isCechNerveOf_of_hasPullbacks
    slice_topos.connectivityAmbient_anyUniverse.isCartesianFibration g
  have hEff := isEffectiveHypercovering_of_isCechNerveOf_isFinal ht hg hW
  obtain ⟨hCover, V, hV, hFinal⟩ := hEff
  let z := V.app (op ⦋0⦌) augmentedEmptyVertex
  let e := overVertexEdgeStruct slicePoint z
  have hArrow : SSet.yonedaEquiv.symm e.edge ∈ hypercoverRealizationArrows P :=
    ⟨_, slicePoint, e, Equiv.apply_symm_apply _ _, W.forget, hCover, V, hV,
      (overcategoryVertex_overVertexEdgeStruct slicePoint z).symm⟩
  obtain ⟨L, hL⟩ := P_topos.exists_isLocalizationAt_hypercoverRealizationArrows_anyUniverse
  exact ⟨W, V, ⟨hCover, V, hV, hFinal⟩, hW.degree_zero.symm ▸ not_isFinal_cover, hV,
    P_topos.hypercoverRealizationArrows_eq_anyUniverse ▸ hArrow, L, hL, hL.1 e hArrow⟩

/-- **Positive witness 1 (non-trivial Čech hypercovering in `spaces.{0}`).**
The Čech nerve of `twoToOne : discreteKan Bool ⟶ discreteKan PUnit` is an effective hypercovering
of `spaces.{0}` whose degree-`0` object is `discreteKan Bool` (not final). -/
theorem exists_nonconstant_effectiveHypercovering_spaces :
    ∃ V : AugmentedSimplicialObjectIn spaces.{0},
      IsCechNerveOf V (spacesEdge twoToOne) ∧
      IsEffectiveHypercovering V.forget ∧
      SSet.yonedaEquiv (V.forget.degree 0) = boolSpace := by
  obtain ⟨V, hV⟩ := exists_isCechNerveOf_spaces (spacesEdge twoToOne)
  exact ⟨V, hV,
    isEffectiveHypercovering_of_isCechNerveOf_isFinal
      (isFinal_ofKan_discreteKan PUnit.{1}) isEffectiveEpimorphism_twoToOne hV,
    hV.degree_zero⟩

/-- The realization of the Čech hypercover of the two-to-one map of discrete spaces
is ∞-connective, although its zeroth term has two components. -/
example : ∃ (V W : AugmentedSimplicialObjectIn spaces.{0}),
    IsCechNerveOf V (spacesEdge twoToOne) ∧
    SSet.yonedaEquiv (V.forget.degree 0) = boolSpace ∧
    IsGeometricRealization V.forget W ∧
    IsNConnectiveObject ⊤ (W.app (op ⦋0⦌) augmentedEmptyVertex) := by
  obtain ⟨V, hCech, hEff, hZero⟩ := exists_nonconstant_effectiveHypercovering_spaces
  obtain ⟨hCover, W, hW, _⟩ := hEff
  exact ⟨V, W, hCech, hZero, hW,
    isInfinityTopos_spaces.isNConnectiveObject_of_isHypercovering hCover hW⟩

/-- **Positive witness 2 (constant at a final object).**
The constant simplicial object at `ptSpace` is an effective hypercovering of `spaces.{0}`. -/
theorem isEffectiveHypercovering_const_point_spaces :
    IsEffectiveHypercovering (SSet.const ptSpace : SimplicialObjectIn spaces.{0}) :=
  isEffectiveHypercovering_const_of_isFinal (isFinal_ofKan_discreteKan PUnit.{1})

private theorem yonedaEquiv_const_degree {X : SSet.{1}} (x : X _⦋0⦌) (n : ℕ) :
    SSet.yonedaEquiv (SimplicialObjectIn.degree (SSet.const x : SimplicialObjectIn X) n) = x := by
  rw [SimplicialObjectIn.yonedaEquiv_degree]
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id, X.map_id]
  rfl

/-- **Negative witness 1 (fails degree `n = 0`).**
The constant simplicial object at `emptySpace` is not a hypercovering of `spaces.{0}`. -/
theorem not_isHypercovering_const_empty_spaces :
    ¬ IsHypercovering (SSet.const emptySpace : SimplicialObjectIn spaces.{0}) := by
  intro hU
  let e : Edge (SSet.yonedaEquiv
        (SimplicialObjectIn.degree (SSet.const emptySpace : SimplicialObjectIn spaces.{0}) 0))
      ptSpace :=
    (spacesEdge emptyToOne).ofEq (yonedaEquiv_const_degree emptySpace 0).symm rfl
  have hEpi : IsEffectiveEpimorphism e :=
    hU.isEffectiveEpimorphism_to_isFinal (isFinal_ofKan_discreteKan PUnit.{1}) e
  have hEpi0 : IsEffectiveEpimorphism (spacesEdge emptyToOne) := by
    have hAux : ∀ {a : spaces.{0} _⦋0⦌} (ha : emptySpace = a),
        IsEffectiveEpimorphism ((spacesEdge emptyToOne).ofEq ha rfl) →
          IsEffectiveEpimorphism (spacesEdge emptyToOne) := by
      rintro _ rfl h
      exact h
    exact hAux (yonedaEquiv_const_degree emptySpace 0).symm hEpi
  have hSurj := (isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀ emptyToOne).1 hEpi0
  obtain ⟨x, -⟩ := hSurj (SSet.π₀.mk PUnit.unit)
  induction x with
  | mk v => exact v.elim

private theorem small_discreteFin2 :
    FunctorToTypes.Small.{0} (nerve (Discrete (ULift.{1} (Fin 2)))) := by
  intro d
  change Small.{0} (ComposableArrows (Discrete (ULift.{1} (Fin 2))) d.unop.len)
  refine small_of_injective (f := fun c : ComposableArrows (Discrete (ULift.{1} (Fin 2))) d.unop.len ↦
      (c.obj 0).as.down) fun c₁ c₂ h ↦ ?_
  have hobj (i : Fin (d.unop.len + 1)) : c₁.obj i = c₂.obj i := by
    have h1 : c₁.obj 0 = c₁.obj i := Discrete.ext (Discrete.eq_of_hom (c₁.map (homOfLE (Fin.zero_le i))))
    have h2 : c₂.obj 0 = c₂.obj i := Discrete.ext (Discrete.eq_of_hom (c₂.map (homOfLE (Fin.zero_le i))))
    rw [← h1, ← h2]
    exact Discrete.ext (ULift.ext h)
  exact Functor.ext_of_iso (NatIso.ofComponents (fun i ↦ eqToIso (hobj i))
    (fun _ ↦ Subsingleton.elim _ _)) hobj

set_option backward.isDefEq.respectTransparency false in
/-- **Negative witness 2 (passes degree `n = 0`, fails degree `n = 1`).**
The constant simplicial object at `boolSpace` satisfies the `n = 0` hypercovering condition
(`Bool ⟶ *` is an effective epimorphism) but fails the `n = 1` condition (the diagonal
`Bool ⟶ Bool × Bool` is not surjective on `π₀`), hence is not a hypercovering of `spaces.{0}`. -/
theorem passes_zero_and_not_isHypercovering_const_bool_spaces :
    (∃ (v : (simplicialObjectCategory spaces.{0}) _⦋0⦌)
        (α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{1}).op spaces.{0}
          (SSet.const boolSpace : SimplicialObjectIn spaces.{0})) v),
        IsCoskeletonUnit ⊥ α ∧ IsEffectiveEpimorphism (α.map (evalAtDegree spaces.{0} 0))) ∧
      ¬ IsHypercovering (SSet.const boolSpace : SimplicialObjectIn spaces.{0}) := by
  let U : SimplicialObjectIn spaces.{0} := SSet.const boolSpace
  have hDeg0 : SSet.yonedaEquiv (U.degree 0) = boolSpace := yonedaEquiv_const_degree boolSpace 0
  have hDeg1 : SSet.yonedaEquiv (U.degree 1) = boolSpace := yonedaEquiv_const_degree boolSpace 1
  constructor
  · let e : Edge (SSet.yonedaEquiv (U.degree 0)) ptSpace :=
      (spacesEdge twoToOne).ofEq hDeg0.symm rfl
    have hEpi : IsEffectiveEpimorphism e := by
      have hAux : ∀ {a : spaces.{0} _⦋0⦌} (ha : boolSpace = a),
          IsEffectiveEpimorphism (spacesEdge twoToOne) →
            IsEffectiveEpimorphism ((spacesEdge twoToOne).ofEq ha rfl) := by
        rintro _ rfl h; exact h
      exact hAux hDeg0.symm isEffectiveEpimorphism_twoToOne
    exact (isHypercovering_degree_zero_iff U (isFinal_ofKan_discreteKan PUnit.{1}) e).2 hEpi
  · intro hU
    let : FunctorToTypes.Small.{0} (nerve (Discrete (ULift.{1} (Fin 2)))) := small_discreteFin2
    let base : nerve (Discrete (ULift.{1} (Fin 2))) ⟶ spaces.{0} := SSet.const boolSpace
    obtain ⟨q, hqBase, -, hqLim⟩ := exists_limitDiagram_spaces base
    have hqProd : IsProductDiagram q := hqLim
    have hqVal (j : Fin 2) :
        (simplicialJoinInr (Δ[0] : SSet.{1}) (nerve (Discrete (ULift.{1} (Fin 2)))) ≫ q).app (op ⦋0⦌)
          (discreteVertex ⟨j⟩) = SSet.yonedaEquiv (U.degree 0) := by
      change (simplicialLeftConeDiagram.app _ ≫ q).app (op ⦋0⦌) (discreteVertex ⟨j⟩) = _
      rw [hqBase, hDeg0]
      change spaces.{0}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op boolSpace = boolSpace
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id,
        spaces.{0}.map_id]
      rfl
    have hq0 := hqVal 0
    have hq1 := hqVal 1
    -- Construct the diagonal morphism `f : U₁ ⟶ limitConeApex q` with projections `(d₁, d₀)`.
    obtain ⟨χ, hχ⟩ := hqProd.exists_comp_leg (w := SSet.yonedaEquiv (U.degree 1)) fun a ↦
      match a with
      | ⟨⟨0, _⟩⟩ => homMk U.face₁ ≫ eqToHom (congrArg HomotopyCategory.mk hq0.symm)
      | ⟨⟨1, _⟩⟩ => homMk U.face₀ ≫ eqToHom (congrArg HomotopyCategory.mk hq1.symm)
    obtain ⟨f0, hf0_eq⟩ := exists_edge_of_homotopyCategory_hom χ
    let f : Edge (SSet.yonedaEquiv (U.degree 1)) (limitConeApex q) := f0.ofEq rfl rfl
    have hf_eq : homMk f = χ := hf0_eq
    have hf0 : homMk f ≫ homMk (limitConeLeg q (discreteVertex ⟨0⟩)) ≫
        eqToHom (congrArg HomotopyCategory.mk hq0) = homMk U.face₁ := by
      rw [hf_eq, ← Category.assoc, hχ ⟨0⟩, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    have hf1 : homMk f ≫ homMk (limitConeLeg q (discreteVertex ⟨1⟩)) ≫
        eqToHom (congrArg HomotopyCategory.mk hq1) = homMk U.face₀ := by
      rw [hf_eq, ← Category.assoc, hχ ⟨1⟩, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    have hfEpi : IsEffectiveEpimorphism f :=
      hU.isEffectiveEpimorphism_to_binaryProduct hqProd hq0 hq1 f hf0 hf1
    have hSurj := (isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ f).1 hfEpi
    -- Construct the point `(false, true) : ptSpace ⟶ limitConeApex q`.
    obtain ⟨ψ, hψ⟩ := hqProd.exists_comp_leg (w := ptSpace) fun a ↦
      match a with
      | ⟨⟨0, _⟩⟩ => homMk (spacesEdge (boolPoint false)) ≫
          eqToHom (congrArg HomotopyCategory.mk (hDeg0.symm.trans hq0.symm))
      | ⟨⟨1, _⟩⟩ => homMk (spacesEdge (boolPoint true)) ≫
          eqToHom (congrArg HomotopyCategory.mk (hDeg0.symm.trans hq1.symm))
    obtain ⟨p0, hp0_eq⟩ := exists_edge_of_homotopyCategory_hom ψ
    let p : Edge ptSpace (limitConeApex q) := p0.ofEq rfl rfl
    have hp_eq : homMk p = ψ := hp0_eq
    -- Since `f` is surjective on `π₀`, `(false, true)` lifts to some `b : π₀(U₁)`.
    obtain ⟨b, hb⟩ := hSurj (SSet.mapπ₀ (spacesHom p).hom (SSet.π₀.mk PUnit.unit))
    -- Note that on `U = const boolSpace`, both `U.face₁` and `U.face₀` are identity edges!
    have hFaceEq (φ : ⦋0⦌ ⟶ ⦋1⦌) :
        homMk (U.faceMap φ) = eqToHom (congrArg HomotopyCategory.mk (hDeg1.trans hDeg0.symm)) := by
      have hEdge : (U.faceMap φ).edge = spaces.{0}.σ 0 boolSpace := by
        rw [SimplicialObjectIn.faceMap_edge]
        change spaces.{0}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op boolSpace =
          spaces.{0}.map (SimplexCategory.σ (0 : Fin 1)).op boolSpace
        rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) from
          Subsingleton.elim _ _]
      have hAux : ∀ {x y : spaces.{0} _⦋0⦌} (hx : x = boolSpace) (hy : y = boolSpace)
          (e : Edge x y), e.edge = (Edge.id boolSpace).edge →
          homMk e = eqToHom (congrArg HomotopyCategory.mk (hx.trans hy.symm)) := by
        intro x y hx hy e he
        subst hx hy
        rw [Edge.ext he, SSet.HomotopyCategory.homMk_id]
        rfl
      exact hAux hDeg1 hDeg0 (U.faceMap φ) hEdge
    have hEqFace : homMk U.face₁ = homMk U.face₀ :=
      (hFaceEq (SimplexCategory.δ (1 : Fin 2))).trans (hFaceEq (SimplexCategory.δ (0 : Fin 2))).symm
    -- Apply the two projections in `h(spaces)` via `spacesπ₀` to compare `false` and `true`!
    let π0 : HomotopyCategory.mk (limitConeApex q) ⟶ HomotopyCategory.mk boolSpace :=
      homMk (limitConeLeg q (discreteVertex ⟨0⟩)) ≫
        eqToHom (congrArg HomotopyCategory.mk (hq0.trans hDeg0))
    let π1 : HomotopyCategory.mk (limitConeApex q) ⟶ HomotopyCategory.mk boolSpace :=
      homMk (limitConeLeg q (discreteVertex ⟨1⟩)) ≫
        eqToHom (congrArg HomotopyCategory.mk (hq1.trans hDeg0))
    have hπ0_f : homMk f ≫ π0 = homMk U.face₁ ≫ eqToHom (congrArg HomotopyCategory.mk hDeg0) := by
      dsimp only [π0]
      rw [← eqToHom_trans (congrArg HomotopyCategory.mk hq0) (congrArg HomotopyCategory.mk hDeg0),
        ← Category.assoc (homMk (limitConeLeg q _)), ← Category.assoc (homMk f), hf0]
    have hπ1_f : homMk f ≫ π1 = homMk U.face₀ ≫ eqToHom (congrArg HomotopyCategory.mk hDeg0) := by
      dsimp only [π1]
      rw [← eqToHom_trans (congrArg HomotopyCategory.mk hq1) (congrArg HomotopyCategory.mk hDeg0),
        ← Category.assoc (homMk (limitConeLeg q _)), ← Category.assoc (homMk f), hf1]
    have hπ0_p : homMk p ≫ π0 = homMk (spacesEdge (boolPoint false)) := by
      dsimp only [π0]
      rw [hp_eq, ← Category.assoc, hψ ⟨0⟩, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    have hπ1_p : homMk p ≫ π1 = homMk (spacesEdge (boolPoint true)) := by
      dsimp only [π1]
      rw [hp_eq, ← Category.assoc, hψ ⟨1⟩, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    have hcomp0 : (spacesπ₀.map π0) (SSet.mapπ₀ (spacesHom p).hom (SSet.π₀.mk PUnit.unit)) =
        SSet.π₀.mk (X := (discreteKan Bool).obj) false := by
      have h1 : SSet.mapπ₀ (spacesHom p).hom (SSet.π₀.mk PUnit.unit) =
          (spacesπ₀.map (homMk p)) (SSet.π₀.mk PUnit.unit) := (spacesπ₀_map_homMk p _).symm
      rw [h1, ← types_comp_apply (spacesπ₀.map (homMk p)) (spacesπ₀.map π0),
        ← spacesπ₀.map_comp, hπ0_p, spacesπ₀_map_spacesEdge]
      rfl
    have hcomp1 : (spacesπ₀.map π1) (SSet.mapπ₀ (spacesHom p).hom (SSet.π₀.mk PUnit.unit)) =
        SSet.π₀.mk (X := (discreteKan Bool).obj) true := by
      have h1 : SSet.mapπ₀ (spacesHom p).hom (SSet.π₀.mk PUnit.unit) =
          (spacesπ₀.map (homMk p)) (SSet.π₀.mk PUnit.unit) := (spacesπ₀_map_homMk p _).symm
      rw [h1, ← types_comp_apply (spacesπ₀.map (homMk p)) (spacesπ₀.map π1),
        ← spacesπ₀.map_comp, hπ1_p, spacesπ₀_map_spacesEdge]
      rfl
    have hLiftEq : (spacesπ₀.map π0) (SSet.mapπ₀ (spacesHom p).hom (SSet.π₀.mk PUnit.unit)) =
        (spacesπ₀.map π1) (SSet.mapπ₀ (spacesHom p).hom (SSet.π₀.mk PUnit.unit)) := by
      rw [← hb]
      have hfMap : SSet.mapπ₀ (spacesHom f).hom b = (spacesπ₀.map (homMk f)) b :=
        (spacesπ₀_map_homMk f b).symm
      rw [hfMap, ← types_comp_apply (spacesπ₀.map (homMk f)) (spacesπ₀.map π0),
        ← types_comp_apply (spacesπ₀.map (homMk f)) (spacesπ₀.map π1),
        ← spacesπ₀.map_comp, ← spacesπ₀.map_comp, hπ0_f, hπ1_f, hEqFace]
    exact pi0_discreteBool_ne (hcomp0.symm.trans (hLiftEq.trans hcomp1))

end

end HigherToposTheory.Examples.Hypercoverings
