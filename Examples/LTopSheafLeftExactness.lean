module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.LTopSheafLeftExactness
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import HigherToposTheory.Chapter6.PosetNerveFunctors
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.ShapeFunctorRemark
import HigherToposTheory.Chapter7.ToposShape.PointInitiality

/-!
# Positive and negative controls for `LTopSheafLeftExactness` (toward HTT Lemma 6.3.5.21)

This example file uses narrow imports only (never `import HigherToposTheory`) and exercises
`HigherToposTheory.Chapter6.LTopSheafLeftExactness` at a symbolic universe `u`:

1. **Unconditional local sheafification `λ_X = ℓ_X r_X` on two distinct ∞-topoi**:
   instantiates `lTopRawRestriction`, `preservesSmallColimits_lTopRawRestriction`,
   `isLeftExact_lTopRawRestriction`, `lTopLocalSheafifier`,
   `isQuasicategoryLeftAdjoint_lTopLocalSheafifier`, `isLeftExact_lTopLocalSheafifier`,
   `preservesSmallColimits_lTopLocalSheafifier`, `areHomotopic_printedYoneda_lTopLocalSheafifier`,
   `lTopLocalComposite`, `preservesSmallColimits_lTopLocalComposite`,
   `isLeftExact_lTopLocalComposite`, and `areHomotopic_lTopSheaves_ι_comp_localComposite` on both
   `spaces.{u}` (`isInfinityTopos_spaces.{u}`) and the degenerate point ∞-topos `Δ[0]`
   (`isInfinityTopos_degeneratePoint.{u}`).
2. **Unconditional joint conservativity — positive equivalence & moving non-equivalence control**:
   - Invokes `exists_etaleSliceFunctor_iso_of_mem_LTop` on the mounted vertex of `spaces.{u}` in
     `LTop.{u}`, and verifies `isEquivalenceEdge_lTopSheaves_iff_restrictions` on the identity edge
     of the terminal global sheaf `constFinalLTopSheaf.{u}`.
   - Constructs a concrete non-identity, non-equivalence edge `constEmptyToFinalEdge.{u}` in
     `lTopPresheaves.{u}` from `constEmptyLTopFunctor.{u}` (constant at `∅`) to
     `constFinalLTopFunctor.{u}` (constant at `*`), and shows via
     `isEquivalenceEdge_lTopPresheaves_iff_rawRestrictions` that it is not an equivalence and that
     raw restriction to `spaces.{u}` detects this failure (`not_isEquivalenceEdge_emptyToFinal`).
3. **Concrete satisfiability witness of `HasSlicePullbackColimitCharts` and generator inversion**:
   constructs a `Δ[0]`-indexed cone `Γ` at `constFinalLTopPresheaf.{u}` satisfying
   `HasSlicePullbackColimitCharts.{u}` (`hasSlicePullbackColimitCharts_constFinal`), and applies
   `isEquivalenceEdge_lTopLocalComposite_of_slicePullbackColimitCharts` to verify inversion by
   `lTopLocalComposite isInfinityTopos_spaces.{u}`.
4. **Unit A + Unit B assembly witness (`lTopSheafAccessibleReflectorData`)**:
   instantiates `lTopSheafAccessibleReflectorData.{u}` (`lTopSheafAccessibleReflectorData_generators`,
   `lTopSheafAccessibleReflectorData_reflector`) and invokes `lemma_6_3_5_21_of_slicePullbackCharts`.
5. **Non-left-exact localization negative control (`diamondReflector`)**:
   constructs the 4-element Boolean diamond poset `Bool × Bool` (`⊥, a, b, ⊤`) and its 3-element
   reflective subposet `DiamondSub = {⊥, a, ⊤}` with Galois insertion `diamondReflector ⊣ diamondIncl`.
   Proves `IsLocalizationFunctor (nerveMap diamondReflector.functor)`, `¬ IsLeftExact` (via
   `isLeftExact_nerve_iff_isGLB`, since `a ⊓ b = ⊥` maps to `a ⊓ ⊤ = a ≠ ⊥`), and hence
   `¬ IsPullbackStableArrowClass (invertedArrows (nerveMap diamondReflector.functor))` via
   `isLeftExact_iff_isPullbackStable_invertedArrows`, demonstrating that pullback stability of
   inverted arrows cannot be dropped in HTT Proposition 6.2.1.1 / Lemma 6.3.5.21.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.LTopSheafLeftExactness
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.LTopSheafLeftExactness

universe u

noncomputable section

/-! ### 1. Unconditional `r_X`, `ℓ_X`, and `λ_X` on `spaces.{u}` and `Δ[0]` -/

/-- Exercises the unconditional Section 1 API on two distinct ∞-topoi: `spaces.{u}` and the
degenerate point ∞-topos `(Δ[0] : SSet.{u + 1})`. -/
theorem example_localComposite_two_topoi :
    PresheafAmbient.PreservesSmallColimits.{u + 1}
      (lTopRawRestriction.{u} isInfinityTopos_spaces.{u}) ∧
    IsLeftExact (lTopRawRestriction.{u} isInfinityTopos_spaces.{u}) ∧
    IsQuasicategoryLeftAdjoint (lTopLocalSheafifier.{u} isInfinityTopos_spaces.{u})
      (largeSheaves.{u} spaces.{u}).ι ∧
    IsLeftExact (lTopLocalSheafifier.{u} isInfinityTopos_spaces.{u}) ∧
    PresheafAmbient.PreservesSmallColimits.{u + 1}
      (lTopLocalSheafifier.{u} isInfinityTopos_spaces.{u}) ∧
    AreHomotopic
      (printedYonedaEmbedding spaces.{u} ≫ lTopLocalSheafifier.{u} isInfinityTopos_spaces.{u})
      (smallToLargeSheaves.{u} spaces.{u}) ∧
    PresheafAmbient.PreservesSmallColimits.{u + 1}
      (lTopLocalComposite.{u} isInfinityTopos_spaces.{u}) ∧
    IsLeftExact (lTopLocalComposite.{u} isInfinityTopos_spaces.{u}) ∧
    AreHomotopic (lTopSheaves.{u}.ι ≫ lTopLocalComposite.{u} isInfinityTopos_spaces.{u})
      (lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}) ∧
    PresheafAmbient.PreservesSmallColimits.{u + 1}
      (lTopLocalComposite.{u} ShapeFunctorRemark.isInfinityTopos_degeneratePoint.{u}) ∧
    IsLeftExact (lTopLocalComposite.{u} ShapeFunctorRemark.isInfinityTopos_degeneratePoint.{u}) ∧
    AreHomotopic (lTopSheaves.{u}.ι ≫
        lTopLocalComposite.{u} ShapeFunctorRemark.isInfinityTopos_degeneratePoint.{u})
      (lTopSheafRestriction.{u} ShapeFunctorRemark.isInfinityTopos_degeneratePoint.{u}) :=
  ⟨preservesSmallColimits_lTopRawRestriction isInfinityTopos_spaces.{u},
    isLeftExact_lTopRawRestriction isInfinityTopos_spaces.{u},
    isQuasicategoryLeftAdjoint_lTopLocalSheafifier isInfinityTopos_spaces.{u},
    isLeftExact_lTopLocalSheafifier isInfinityTopos_spaces.{u},
    preservesSmallColimits_lTopLocalSheafifier isInfinityTopos_spaces.{u},
    areHomotopic_printedYoneda_lTopLocalSheafifier isInfinityTopos_spaces.{u},
    preservesSmallColimits_lTopLocalComposite isInfinityTopos_spaces.{u},
    isLeftExact_lTopLocalComposite isInfinityTopos_spaces.{u},
    areHomotopic_lTopSheaves_ι_comp_localComposite isInfinityTopos_spaces.{u},
    preservesSmallColimits_lTopLocalComposite ShapeFunctorRemark.isInfinityTopos_degeneratePoint.{u},
    isLeftExact_lTopLocalComposite ShapeFunctorRemark.isInfinityTopos_degeneratePoint.{u},
    areHomotopic_lTopSheaves_ι_comp_localComposite
      ShapeFunctorRemark.isInfinityTopos_degeneratePoint.{u}⟩

/-! ### 2. Joint conservativity: positive witness & moving non-equivalence control -/

/-- The terminal functor `LTop.{u} ⟶ spaces.{u + 1}` (constant at `onePointSpace`). -/
def constFinalLTopFunctor : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  SSet.const (spaces.ofKan onePointSpace.{u + 1})

/-- The empty functor `LTop.{u} ⟶ spaces.{u + 1}` (constant at `discreteKan PEmpty`). -/
def constEmptyLTopFunctor : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  SSet.const (spaces.ofKan (discreteKan PEmpty.{u + 2}))

/-- The terminal presheaf vertex in `lTopPresheaves.{u}`. -/
def constFinalLTopPresheaf : lTopPresheaves.{u} _⦋0⦌ :=
  functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1} constFinalLTopFunctor.{u}

/-- `constFinalLTopFunctor` is a sheaf on `LTop.{u}`. -/
theorem isLTopSheaf_constFinal : IsLTopSheaf.{u} constFinalLTopFunctor.{u} := by
  intro i K _ q hq
  dsimp only [UniversalToposSheafMorphisms.restrictToTopos]
  have hcomp : etaleSliceFamily.{u} i ≫ constFinalLTopFunctor.{u} =
      SSet.const (spaces.ofKan onePointSpace.{u + 1}) :=
    SSet.comp_const _ _
  rw [hcomp]
  exact preservesSmallLimits_const_of_isFinal.{u, u + 2}
    (isFinal_onePointSpace.{u + 1}) q hq

/-- The terminal global sheaf in `lTopSheaves.{u}`. -/
def constFinalLTopSheaf : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨constFinalLTopPresheaf.{u},
    (mem_lTopSheaves_obj_zero.{u} _).2 (by
      dsimp only [constFinalLTopPresheaf]
      rw [Equiv.symm_apply_apply]
      exact isLTopSheaf_constFinal.{u})⟩

/-- Positive witness of `exists_etaleSliceFunctor_iso_of_mem_LTop` on the mounted vertex of
`spaces.{u}` in `LTop.{u}` and of `isEquivalenceEdge_lTopSheaves_iff_restrictions` on the
identity edge of `constFinalLTopSheaf.{u}`. -/
theorem example_jointConservativity_positive :
    (∃ (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X)
      (t : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op _⦋0⦌),
      Nonempty (SSet.HomotopyCategory.mk (lTopVertexOf isInfinityTopos_spaces.{u}) ≅
        SSet.HomotopyCategory.mk ((etaleSliceFunctor hX).app (op ⦋0⦌) t))) ∧
    ∀ (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X),
      IsEquivalenceEdge
        ((SSet.const constFinalLTopSheaf.{u} :
          (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) ≫
          lTopSheafRestriction.{u} hX) :=
  ⟨exists_etaleSliceFunctor_iso_of_mem_LTop (lTopVertexOf isInfinityTopos_spaces.{u}),
    (isEquivalenceEdge_lTopSheaves_iff_restrictions
      (SSet.const constFinalLTopSheaf.{u})).1
      (UniversalToposSheafMorphisms.isEquivalenceEdge_const constFinalLTopSheaf.{u})⟩

/-- The unique map `discreteKan PEmpty ⟶ onePointSpace`, realized as an edge in `spaces.{u + 1}`. -/
def emptyToOnePointSpaceEdge : (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  SSet.yonedaEquiv.symm
    (spacesEdgeOfHom (ObjectProperty.homMk
      (SSet.const (PUnit.unit : onePointSpace.{u + 1}.obj _⦋0⦌) :
        (discreteKan PEmpty.{u + 2}).obj ⟶ onePointSpace.{u + 1}.obj))).edge

/-- The constant natural transformation `constEmptyLTopFunctor ⟹ constFinalLTopFunctor` as an
edge in `lTopPresheaves.{u}`. -/
def constEmptyToFinalEdge : (Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u} :=
  curry (snd (LTop.{u} : SSet.{u + 2}) (Δ[1] : SSet.{u + 2}) ≫ emptyToOnePointSpaceEdge.{u})

/-- Moving negative control for joint conservativity: `constEmptyToFinalEdge` is not an
equivalence in `lTopPresheaves.{u}`, and raw restriction to `spaces.{u}` detects this failure. -/
theorem not_isEquivalenceEdge_emptyToFinal :
    ¬ IsEquivalenceEdge constEmptyToFinalEdge.{u} ∧
    ¬ IsEquivalenceEdge
        (constEmptyToFinalEdge.{u} ≫ lTopRawRestriction.{u} isInfinityTopos_spaces.{u}) := by
  have hNotSp : ¬ IsEquivalenceEdge emptyToOnePointSpaceEdge.{u} := by
    intro hIso
    let e := spacesEdgeOfHom (ObjectProperty.homMk
      (SSet.const (PUnit.unit : onePointSpace.{u + 1}.obj _⦋0⦌) :
        (discreteKan PEmpty.{u + 2}).obj ⟶ onePointSpace.{u + 1}.obj))
    have hIso' : IsIso (SSet.HomotopyCategory.homMk e) :=
      isIso_homMk_of_edge_eq _ e (Equiv.apply_symm_apply SSet.yonedaEquiv _) hIso
    let iso : SSet.HomotopyCategory.mk (spaces.ofKan (discreteKan PEmpty.{u + 2})) ≅
        SSet.HomotopyCategory.mk (spaces.ofKan onePointSpace.{u + 1}) :=
      asIso (SSet.HomotopyCategory.homMk e)
    obtain ⟨g, -⟩ := exists_edge_of_homotopyCategory_hom iso.inv
    let φ : onePointSpace.{u + 1}.obj ⟶ (discreteKan PEmpty.{u + 2}).obj :=
      (eqToHom (by
          change onePointSpace.{u + 1} = spaces.vertexEquiv (spaces.ofKan onePointSpace.{u + 1})
          rw [spaces.vertexEquiv_ofKan]) ≫
        spacesHom g ≫
        eqToHom (by
          change spaces.vertexEquiv (spaces.ofKan (discreteKan PEmpty.{u + 2})) =
            discreteKan PEmpty.{u + 2}
          rw [spaces.vertexEquiv_ofKan])).hom
    exact PEmpty.elim (φ.app (op ⦋0⦌) PUnit.unit)
  have hNotRaw : ¬ IsEquivalenceEdge
      (constEmptyToFinalEdge.{u} ≫ lTopRawRestriction.{u} isInfinityTopos_spaces.{u}) := by
    intro hRaw
    let E : SSet.{u + 2} := ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}).op
    let : ((ihom E).obj spaces.{u + 1}).Quasicategory := functorSimplicialSet_quasicategory _ _
    let pt : E _⦋0⦌ := opObjEquiv.symm (ULift.up (spaces.ofKan onePointSpace.{u}))
    let f : (Δ[1] : SSet.{u + 2}) ⟶ (ihom E).obj spaces.{u + 1} :=
      constEmptyToFinalEdge.{u} ≫
        (pre (etaleSliceFunctor isInfinityTopos_spaces.{u})).app spaces.{u + 1}
    have hPre : f = curry (snd E (Δ[1] : SSet.{u + 2}) ≫ emptyToOnePointSpaceEdge.{u}) := by
      apply uncurry_injective
      dsimp only [f, constEmptyToFinalEdge]
      rw [uncurry_pre_app, uncurry_curry, uncurry_curry]
      simp
    have hEv : f ≫ evalAtVertex pt spaces.{u + 1} = emptyToOnePointSpaceEdge.{u} := by
      rw [hPre, comp_evalAtVertex, uncurry_curry]
      simp
    have hIsoEv : IsEquivalenceEdge emptyToOnePointSpaceEdge.{u} := by
      rw [← hEv]
      let a := SSet.Edge.mk' (SSet.yonedaEquiv f)
      have hmap : (SSet.Edge.mk' (SSet.yonedaEquiv (f ≫ evalAtVertex pt spaces.{u + 1}))).edge =
          (a.map (evalAtVertex pt spaces.{u + 1})).edge :=
        SSet.yonedaEquiv_comp _ _
      have : IsIso (SSet.HomotopyCategory.homMk a) := hRaw
      exact isIso_homMk_of_edge_eq (a.map (evalAtVertex pt spaces.{u + 1})) _ hmap.symm
        ((SSet.mapHomotopyCategory (evalAtVertex pt spaces.{u + 1})).map_isIso
          (SSet.HomotopyCategory.homMk a))
    exact hNotSp hIsoEv
  exact ⟨fun h ↦ hNotRaw ((isEquivalenceEdge_lTopPresheaves_iff_rawRestrictions _).1 h
      spaces.{u} isInfinityTopos_spaces.{u}), hNotRaw⟩

/-! ### 3. Satisfiability witness of `HasSlicePullbackColimitCharts` and generator inversion -/

set_option backward.isDefEq.respectTransparency false in
/-- Concrete satisfiability witness of `HasSlicePullbackColimitCharts.{u}`: the constant
`Δ[0]`-indexed cone at `constFinalLTopPresheaf.{u}` has colimit inner cone and apex edge
`SSet.const constFinalLTopPresheaf.{u}`, and pulling back along any representable chart
`c : y_X(V) ⟶ r_X(constFinal)` yields an outer cone homotopic to `const V ≫ y_X`. -/
theorem hasSlicePullbackColimitCharts_constFinal :
    HasSlicePullbackColimitCharts.{u}
      (SSet.const constFinalLTopPresheaf.{u} : (Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u}) := by
  let K : SSet.{u + 2} := Δ[0]
  have hK : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  let Γ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u + 2})) (Δ[0] : SSet.{u + 2}) ⟶
      lTopPresheaves.{u} :=
    SSet.const constFinalLTopPresheaf.{u}
  refine ⟨K, hK, Γ, ?_, ?_, ?_⟩
  · have hEq : simplicialJoinInl (simplicialJoin K (Δ[0] : SSet.{u + 2})) (Δ[0] : SSet.{u + 2}) ≫ Γ =
        (simplicialJoinStdIso 0 0).hom ≫ SSet.const constFinalLTopPresheaf.{u} := by
      simp only [Γ, SSet.comp_const]
    rw [hEq]
    exact isColimitDiagram_pointCone_of_isEquivalenceEdge
      (UniversalToposSheafMorphisms.isEquivalenceEdge_const constFinalLTopPresheaf.{u})
  · dsimp only [CechTruncation.apexEdge, Γ]
    simp only [SSet.comp_const]
  · intro X hX V c hc_src _ α hα_cart hα_tgt hα_apex
    let : X.Quasicategory := hX.quasicategory
    let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).Quasicategory :=
      (quasicategory_ulift_iff X).2 inferInstance
    let P := printedPresheaves X
    let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
    let w : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj X := SSet.const V
    refine ⟨w, ?_, ?_⟩
    · have hw : w = (simplicialJoinStdIso 0 0).hom ≫ SSet.const V := by
        simp only [w, SSet.comp_const]
      rw [hw]
      exact isColimitDiagram_pointCone_of_isEquivalenceEdge
        (UniversalToposSheafMorphisms.isEquivalenceEdge_const V)
    · -- Every radial edge of `α` covers a constant edge in `P`, so `α` carries the outer cone
      -- `Δ[0] ⋆ Δ[0]` to an equivalence edge in `P` ending at `edgeSource c = y_X(V)`.
      let outer : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ P :=
        simplicialJoinBifunctor.map
          (simplicialJoinInl K (Δ[0] : SSet.{u + 2}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
          α ≫ arrowEndpoint P 0
      let eOuter : (Δ[1] : SSet.{u + 2}) ⟶ P := (simplicialJoinStdIso 0 0).inv ≫ outer
      have hRad : IsCartesianEdge (arrowEndpoint P 1)
          (((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map
              (simplicialJoinInl K (Δ[0] : SSet.{u + 2}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2}))) ≫ α) :=
        (isCartesianTransformation_iff_cartesianEdges α).1 hα_cart _
      rw [Category.assoc] at hRad
      have hBaseConst :
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map
              (simplicialJoinInl K (Δ[0] : SSet.{u + 2}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ α) ≫
            arrowEndpoint P 1 =
          SSet.const ((lTopRawRestriction.{u} hX).app (op ⦋0⦌) constFinalLTopPresheaf.{u}) := by
        rw [Category.assoc, Category.assoc, hα_tgt]
        dsimp only [Γ]
        rw [SSet.const_comp, SSet.comp_const, SSet.comp_const]
      have hOuterIso : IsEquivalenceEdge eOuter := by
        have h := (isCartesianEdge_arrowTarget_iff_isEquivalenceEdge _
          (by rw [hBaseConst]; exact UniversalToposSheafMorphisms.isEquivalenceEdge_const _)).1 hRad
        simpa only [eOuter, outer, Category.assoc] using h
      have hTgtOuter : edgeTarget eOuter = (printedYonedaEmbedding X).app (op ⦋0⦌) V := by
        rw [← hc_src]
        have h0 : stdSimplex.δ (0 : Fin 2) ≫ eOuter =
            (SSet.const ((arrowVertexEquiv P).symm c) :
              (Δ[0] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj P) ≫
              arrowEndpoint P 0 := by
          dsimp only [eOuter, outer]
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
          have h0' : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
              simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
            apply (cancel_mono (simplicialJoinStdIso.{u + 2} 0 0).hom).1
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
              CosimplicialObject.δ]
            congr 1; ext i : 3; fin_cases i; rfl
          rw [h0', simplicialJoinInr_naturality, Category.id_comp, hα_apex]
        have hSrcC : (SSet.const ((arrowVertexEquiv P).symm c) :
              (Δ[0] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj P) ≫
              arrowEndpoint P 0 = SSet.const (edgeSource c) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
          have h2 : (SSet.unitHomEquiv _).symm ((arrowVertexEquiv P).symm c) = curry' c := by
            change (SSet.unitHomEquiv _).symm (SSet.unitHomEquiv _ (curry' c)) = curry' c
            exact Equiv.symm_apply_apply _ _
          have h3 : (SSet.unitHomEquiv _).symm ((arrowVertexEquiv P).symm c) ≫ arrowEndpoint P 0 =
              (SSet.unitHomEquiv (Δ[0] : SSet.{u + 2})).symm (stdSimplex.obj₀Equiv.symm 0) ≫
                stdSimplex.δ (1 : Fin 2) ≫ c := by
            rw [h2, curry', curry_arrowEndpoint]
            have hEq : leftCylinderEndpoint 0 (𝟙_ SSet.{u + 2}) ≫ (ρ_ (Δ[1] : SSet.{u + 2})).hom =
                (SSet.unitHomEquiv (Δ[0] : SSet.{u + 2})).symm (stdSimplex.obj₀Equiv.symm 0) ≫
                  stdSimplex.δ (1 : Fin 2) := by
              ext d s; apply stdSimplex.ext; intro i; rfl
            rw [← Category.assoc, hEq, Category.assoc]
          have h4 := congrArg (SSet.unitHomEquiv P) h3
          have hL : SSet.unitHomEquiv P
              ((SSet.unitHomEquiv _).symm ((arrowVertexEquiv P).symm c) ≫ arrowEndpoint P 0) =
              (arrowEndpoint P 0).app (op ⦋0⦌) ((arrowVertexEquiv P).symm c) := by
            change (arrowEndpoint P 0).app (op ⦋0⦌)
              (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm ((arrowVertexEquiv P).symm c))) = _
            rw [Equiv.apply_symm_apply]
          have hR : SSet.unitHomEquiv P
              ((SSet.unitHomEquiv (Δ[0] : SSet.{u + 2})).symm (stdSimplex.obj₀Equiv.symm 0) ≫
                stdSimplex.δ (1 : Fin 2) ≫ c) = edgeSource c := by
            change (stdSimplex.δ (1 : Fin 2) ≫ c).app (op ⦋0⦌)
              (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm (stdSimplex.obj₀Equiv.symm 0))) = _
            rw [Equiv.apply_symm_apply]
            change c.app (op ⦋0⦌) ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
            congr 1
          exact hL.symm.trans (h4.trans hR)
        rw [hSrcC] at h0
        have h := congrArg SSet.yonedaEquiv h0
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
          SSet.yonedaEquiv_const] at h
        exact h
      -- Any equivalence edge `eOuter : Δ[1] ⟶ P` is homotopic to `const (edgeTarget eOuter)` in
      -- `Fun(Δ[1], P)` (via `σ 1 ≫ eOuter` on the triangle `[0,1] → [1,1]`).
      have hHomEdge : AreHomotopic eOuter (SSet.const (edgeTarget eOuter)) := by
        let H : (Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ P :=
          ordinalProductMap ⟨fun p ↦ max p.1 p.2, fun _ _ h ↦ max_le_max h.1 h.2⟩ ≫ eOuter
        have hH0 : SSet.ι₀ ≫ H = eOuter := by
          dsimp only [H]; rw [← Category.assoc]
          have : SSet.ι₀ ≫
              ordinalProductMap ⟨fun p : Fin 2 × Fin 2 ↦ max p.1 p.2,
                fun _ _ h ↦ max_le_max h.1 h.2⟩ = 𝟙 (Δ[1] : SSet.{u + 2}) := by
            ext d s; apply stdSimplex.ext; intro i
            change max ((stdSimplex.objEquiv s).toOrderHom i) (0 : Fin 2) = _
            exact max_eq_left (Fin.zero_le _)
          rw [this, Category.id_comp]
        have hH1 : SSet.ι₁ ≫ H = SSet.const (edgeTarget eOuter) := by
          dsimp only [H]; rw [← Category.assoc]
          have : SSet.ι₁ ≫
              ordinalProductMap ⟨fun p : Fin 2 × Fin 2 ↦ max p.1 p.2,
                fun _ _ h ↦ max_le_max h.1 h.2⟩ = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
            ext d s; apply stdSimplex.ext; intro i
            change max ((stdSimplex.objEquiv s).toOrderHom i) (1 : Fin 2) = 1
            exact max_eq_right (Fin.le_last _)
          rw [this, SSet.const_comp]
        have hVert : ∀ a : (Δ[1] : SSet.{u + 2}) _⦋0⦌,
            IsEquivalenceEdge (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ H) := by
          intro a
          have ha : a = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv a) :=
            (Equiv.symm_apply_apply _ a).symm
          have hCases : stdSimplex.obj₀Equiv a = 0 ∨ stdSimplex.obj₀Equiv a = 1 :=
            match stdSimplex.obj₀Equiv a with
            | ⟨0, _⟩ => Or.inl rfl
            | ⟨1, _⟩ => Or.inr rfl
          rcases hCases with h0 | h1
          · have hEq : lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ H = eOuter := by
              dsimp only [H]; rw [← Category.assoc]
              have : lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
                  ordinalProductMap ⟨fun p : Fin 2 × Fin 2 ↦ max p.1 p.2,
                    fun _ _ h ↦ max_le_max h.1 h.2⟩ = 𝟙 (Δ[1] : SSet.{u + 2}) := by
                ext d s; apply stdSimplex.ext; intro i
                change max (stdSimplex.obj₀Equiv a) ((stdSimplex.objEquiv s).toOrderHom i) = _
                rw [h0]; exact max_eq_right (Fin.zero_le _)
              rw [this, Category.id_comp]
            rwa [hEq]
          · have hEq : lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ H =
                SSet.const (edgeTarget eOuter) := by
              dsimp only [H]; rw [← Category.assoc]
              have : lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
                  ordinalProductMap ⟨fun p : Fin 2 × Fin 2 ↦ max p.1 p.2,
                    fun _ _ h ↦ max_le_max h.1 h.2⟩ =
                  SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
                ext d s; apply stdSimplex.ext; intro i
                change max (stdSimplex.obj₀Equiv a) ((stdSimplex.objEquiv s).toOrderHom i) = 1
                rw [h1]; exact max_eq_left (Fin.le_last _)
              rw [this, SSet.const_comp]
            rw [hEq]
            exact UniversalToposSheafMorphisms.isEquivalenceEdge_const _
        let eH : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj P := curry H
        have hIsoH : IsEquivalenceEdge eH := by
          rw [IsEquivalenceEdge,
            LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
          intro a
          have hEv : eH ≫ evalAtVertex a P =
              lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ H := by
            rw [comp_evalAtVertex, uncurry_curry]
          have hmap : (SSet.Edge.mk' (SSet.yonedaEquiv (eH ≫ evalAtVertex a P))).edge =
              ((SSet.Edge.mk' (SSet.yonedaEquiv eH)).map
                (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
                  (Δ[1] : SSet.{u + 2}) P a)).edge := by
            rw [SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp]; rfl
          exact isIso_homMk_of_edge_eq _ _ hmap (hEv.symm ▸ hVert a)
        have hSrcH : edgeSource eH = functionSpaceVertexEquiv _ _ eOuter := by
          have h := SSet.yonedaEquiv_comp (stdSimplex.δ (1 : Fin 2)) eH
          have h0 : stdSimplex.δ (1 : Fin 2) ≫ eH =
              functionSpaceDiagramPoint eOuter := by
            apply uncurry_injective
            rw [uncurry_natural_left, uncurry_curry]
            have hU := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
              eOuter (Δ[0] : SSet.{u + 2})
            rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
              (Δ[0] : SSet.{u + 2}) ⟶ Δ[0]) = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
              Category.id_comp] at hU
            rw [hU]
            have hL : ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 2)) =
                fst (Δ[1] : SSet.{u + 2}) Δ[0] ≫ SSet.ι₀ := by
              apply CartesianMonoidalCategory.hom_ext
              · simp [SSet.ι₀_fst]
              · simp [SSet.ι₀_snd, stdSimplex.δ_one_eq_const, SSet.comp_const]
            rw [hL, Category.assoc, hH0]
          rw [h0] at h
          have h' : edgeSource eH = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ eH) := by
            rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
          rw [h', h0]
          rfl
        have hTgtH : edgeTarget eH =
            functionSpaceVertexEquiv _ _ (SSet.const (edgeTarget eOuter)) := by
          have h0 : stdSimplex.δ (0 : Fin 2) ≫ eH =
              functionSpaceDiagramPoint (SSet.const (edgeTarget eOuter)) := by
            apply uncurry_injective
            rw [uncurry_natural_left, uncurry_curry]
            have hU := LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
              (SSet.const (edgeTarget eOuter) : (Δ[1] : SSet.{u + 2}) ⟶ P) (Δ[0] : SSet.{u + 2})
            rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
              (Δ[0] : SSet.{u + 2}) ⟶ Δ[0]) = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
              Category.id_comp] at hU
            rw [hU]
            have hL : ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 2)) =
                fst (Δ[1] : SSet.{u + 2}) Δ[0] ≫ SSet.ι₁ := by
              apply CartesianMonoidalCategory.hom_ext
              · simp [SSet.ι₁_fst]
              · simp [SSet.ι₁_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const]
            rw [hL, Category.assoc, hH1]
          have h' : edgeTarget eH = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ eH) := by
            rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
          rw [h', h0]
          rfl
        have : ((ihom (Δ[1] : SSet.{u + 2})).obj P).Quasicategory :=
          functorSimplicialSet_quasicategory _ _
        obtain ⟨iso⟩ := edgeIso_of_invStruct eH ((isIso_homMk_iff_nonempty_invStruct _).1 hIsoH)
        rw [hSrcH, hTgtH] at iso
        exact ⟨by
          rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
            functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
          exact iso⟩
      have hOuterEq : outer = (simplicialJoinStdIso 0 0).hom ≫ eOuter := by
        dsimp only [eOuter]; rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      have hW_eq : w ≫ printedYonedaEmbedding X =
          (simplicialJoinStdIso 0 0).hom ≫ SSet.const (edgeTarget eOuter) := by
        rw [hTgtOuter]
        dsimp only [w]
        rw [SSet.const_comp, SSet.comp_const]
      change AreHomotopic outer (w ≫ printedYonedaEmbedding X)
      rw [hOuterEq, hW_eq]
      exact hHomEdge.comp_left (simplicialJoinStdIso 0 0).hom

/-- Invokes `isEquivalenceEdge_lTopLocalComposite_of_slicePullbackColimitCharts` on the
`HasSlicePullbackColimitCharts` witness above. -/
theorem example_generator_inverted_by_localComposite :
    IsEquivalenceEdge
      ((SSet.const constFinalLTopPresheaf.{u} : (Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u}) ≫
        lTopLocalComposite.{u} isInfinityTopos_spaces.{u}) :=
  isEquivalenceEdge_lTopLocalComposite_of_slicePullbackColimitCharts isInfinityTopos_spaces.{u}
    hasSlicePullbackColimitCharts_constFinal.{u}

/-! ### 4. Unit A + Unit B assembly witness (`lTopSheafAccessibleReflectorData`) -/

/-- Satisfiability witness of `LTopSheafAccessibleReflectorData.{u}` on mounted `LTop.{u}`,
matching Unit A's `lTopSheafGenerators` and `lTopSheafReflector`, plus invocation of the
assembled conditional theorem `lemma_6_3_5_21_of_slicePullbackCharts`. -/
theorem example_unitA_unitB_wiring
    (hCharts : ∀ g ∈ lTopSheafGenerators.{u}, HasSlicePullbackColimitCharts.{u} g) :
    lTopSheafAccessibleReflectorData.{u}.generators = lTopSheafGenerators.{u} ∧
    lTopSheafAccessibleReflectorData.{u}.reflector = lTopSheafReflector.{u} ∧
    IsInfinityTopos.{u + 1, u + 2} (lTopSheaves.{u} : SSet.{u + 2}) ∧
    IsLeftExact lTopSheafReflector.{u} ∧
    PresheafAmbient.PreservesSmallColimits.{u + 1}
      (lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}) ∧
    IsLeftExact (lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}) := by
  obtain ⟨hTop, hLex, hRes⟩ := lemma_6_3_5_21_of_slicePullbackCharts.{u} hCharts
  exact ⟨lTopSheafAccessibleReflectorData_generators.{u},
    lTopSheafAccessibleReflectorData_reflector.{u},
    hTop, hLex, (hRes spaces.{u} isInfinityTopos_spaces.{u}).1,
    (hRes spaces.{u} isInfinityTopos_spaces.{u}).2⟩

/-! ### 5. Non-left-exact localization negative control (`Bool × Bool → {⊥, a, ⊤}`) -/

/-- The 4-element Boolean diamond poset `{⊥, a, b, ⊤}` lifted to universe `u`. -/
abbrev DiamondPoset : Type u := ULift.{u} (Bool × Bool)

/-- The 3-element reflective subposet `{⊥, a, ⊤} ⊆ Bool × Bool`, omitting `b = (false, true)`. -/
abbrev DiamondSub : Type u := {x : DiamondPoset.{u} // x.down ≠ (false, true)}

/-- The reflector `Bool × Bool → {⊥, a, ⊤}` collapsing `b = (false, true)` to `⊤ = (true, true)`. -/
def diamondReflectorMap : DiamondPoset.{u} →o DiamondSub.{u} where
  toFun x := match h : x.down with
    | (false, false) => ⟨ULift.up (false, false), by decide⟩
    | (true, false)  => ⟨ULift.up (true, false), by decide⟩
    | (false, true)  => ⟨ULift.up (true, true), by decide⟩
    | (true, true)   => ⟨ULift.up (true, true), by decide⟩
  monotone' := by
    rintro ⟨⟨x1, x2⟩⟩ ⟨⟨y1, y2⟩⟩ h
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp_all [Prod.le_def]

/-- The full inclusion `{⊥, a, ⊤} ↪ Bool × Bool`. -/
def diamondInclMap : DiamondSub.{u} →o DiamondPoset.{u} where
  toFun x := x.1
  monotone' _ _ h := h

/-- `diamondReflectorMap ⊣ diamondInclMap` is a Galois insertion. -/
theorem galoisConnection_diamond :
    GaloisConnection diamondReflectorMap.{u} diamondInclMap.{u} := by
  rintro ⟨⟨x1, x2⟩⟩ ⟨⟨⟨y1, y2⟩⟩, hy⟩
  change (diamondReflectorMap.{u} (ULift.up (x1, x2))).1.down ≤ (y1, y2) ↔ (x1, x2) ≤ (y1, y2)
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2
  all_goals first
    | exact absurd rfl hy
    | (clear hy; decide)

/-- **Non-left-exact localization negative control.**
`nerveMap diamondReflectorMap.functor : nerve DiamondPoset ⟶ nerve DiamondSub` is a genuine
localization functor (`IsLocalizationFunctor`) of a finitely complete quasicategory, yet it is
**not** left exact (`¬ IsLeftExact`) and its inverted arrows are **not** pullback-stable
(`¬ IsPullbackStableArrowClass`), confirming that left exactness / pullback stability in HTT
Proposition 6.2.1.1 and Lemma 6.3.5.21 is genuinely nontrivial. -/
theorem negative_control_nonLex_localization :
    IsLocalizationFunctor (nerveMap diamondReflectorMap.{u}.monotone.functor) ∧
    ¬ IsLeftExact (nerveMap diamondReflectorMap.{u}.monotone.functor) ∧
    ¬ IsPullbackStableArrowClass
        (invertedArrows (nerveMap diamondReflectorMap.{u}.monotone.functor)) := by
  let L := nerveMap diamondReflectorMap.{u}.monotone.functor
  let R := nerveMap diamondInclMap.{u}.monotone.functor
  have hAdj : IsQuasicategoryLeftAdjoint L R :=
    (isQuasicategoryLeftAdjoint_nerve_iff L R).2 galoisConnection_diamond.{u}
  have hFF : SimplicialMap.IsFullyFaithful R := by
    refine isFullyFaithful_nerveMap_iff.2 ⟨?_, ?_⟩
    · refine ⟨fun {x y} f ↦ ⟨homOfLE (leOfHom f), rfl⟩⟩
    · exact ⟨fun _ ↦ Subsingleton.elim _ _⟩
  have hLoc : IsLocalizationFunctor L := ⟨R, hAdj, hFF⟩
  have hNotLex : ¬ IsLeftExact L := by
    rw [isLeftExact_nerve_iff_isGLB]
    intro hGLB
    let a : DiamondPoset.{u} := ULift.up (true, false)
    let b : DiamondPoset.{u} := ULift.up (false, true)
    let bot : DiamondPoset.{u} := ULift.up (false, false)
    have hMeet : IsGLB ({a, b} : Set DiamondPoset.{u}) bot := by
      refine ⟨?_, ?_⟩
      · rintro x (rfl | rfl) <;> simp [a, b, bot, Prod.le_def]
      · rintro ⟨⟨x1, x2⟩⟩ hx
        have ha : ULift.up (x1, x2) ≤ a := hx (Or.inl rfl)
        have hb : ULift.up (x1, x2) ≤ b := hx (Or.inr rfl)
        cases x1 <;> cases x2 <;> simp_all [a, b, bot, Prod.le_def]
    have hImg := hGLB {a, b} bot (Set.toFinite _) hMeet
    have hLe : (⟨ULift.up (true, false), by decide⟩ : DiamondSub.{u}) ≤
        posetNerveOrderHom L bot := by
      refine hImg.2 ?_
      rintro _ ⟨x, rfl | rfl, rfl⟩
      · change (⟨ULift.up (true, false), by decide⟩ : DiamondSub.{u}) ≤ diamondReflectorMap a
        exact le_rfl
      · change (⟨ULift.up (true, false), by decide⟩ : DiamondSub.{u}) ≤ diamondReflectorMap b
        change (true, false) ≤ (true, true)
        decide
    have hBot : posetNerveOrderHom L bot = ⟨ULift.up (false, false), by decide⟩ := rfl
    rw [hBot] at hLe
    exact (by decide : ¬ ((true, false) ≤ (false, false))) hLe
  have hFin : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ nerve DiamondPoset.{u}),
      ∃ c, IsInfinityLimit p c := by
    intro K _ p
    have hAdm : AdmitsFiniteColimits (nerve DiamondPoset.{u}).op := by
      refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K' _ p' ↦ ?_
      have hFinS : (Set.range (posetNerveEval p')).Finite := Set.finite_range _
      obtain ⟨t, ht⟩ := hFinS.exists_finset_coe
      let m : DiamondPoset.{u} := t.inf id
      have hm : IsGLB (Set.range (posetNerveEval p')) m := by
        rw [← ht]; exact Finset.isGLB_inf_id
      let pt : (Δ[0] : SSet.{u}) ⟶ nerve DiamondPoset.{u} := SSet.const (nerveEquiv.symm m)
      let q := (nervePosetJoinHomEquiv Δ[0] K' DiamondPoset.{u}).symm
        ⟨(pt, p'), fun _ k ↦ hm.1 ⟨k, rfl⟩⟩
      refine ⟨(simplicialOvercategoryVertexEquiv p').symm ⟨q, nervePosetJoinHomEquiv_symm_inr _⟩,
        (isInfinityLimit_iff_isLimitDiagram p' _).2 ?_⟩
      rw [Equiv.apply_symm_apply, isLimitDiagram_nerve_iff]
      have hBase : simplicialJoinInr (Δ[0] : SSet.{u}) K' ≫ q = p' :=
        nervePosetJoinHomEquiv_symm_inr _
      have hApex : leftConeApex q = m := by
        change posetNerveEval (simplicialJoinInl Δ[0] K' ≫ q) (stdSimplex.obj₀Equiv.symm 0) = m
        rw [nervePosetJoinHomEquiv_symm_inl]; rfl
      rwa [hBase, hApex]
    exact admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hAdm K p
  have hNotPb : ¬ IsPullbackStableArrowClass (invertedArrows L) := fun hPb ↦
    hNotLex ((isLeftExact_iff_isPullbackStable_invertedArrows L hFin hLoc).2 hPb)
  exact ⟨hLoc, hNotLex, hNotPb⟩

end

end HigherToposTheory.Examples.LTopSheafLeftExactness
