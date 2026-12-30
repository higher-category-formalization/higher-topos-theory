module

public import HigherToposTheory.Chapter7.IntrinsicToposShape

import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter7.PresheafReflections
import HigherToposTheory.Chapter7.ToposShape.PowerShape

/-!
# Concrete witnesses for the intrinsic shape of an ∞-topos (HTT Definition 7.1.6.3)

Concrete positive and negative witnesses for `HigherToposTheory.Chapter7.IntrinsicToposShape`,
stated directly in terms of `IsInfinityTopos.intrinsicShape` without supplying auxiliary geometric
morphisms to `spaces` by hand:

1. **The final ∞-topos `spaces.{u}`**:
   `isInfinityTopos_spaces.{u}.intrinsicShape` is canonically isomorphic in
   `(proSpaces.{u}).HomotopyCategory` to `proVertex (𝟙 spaces.{u}) isProSpace_id` and is a final
   object of `proSpaces.{u}`.
2. **Non-equivalent positive witness (`printedPresheaves (Δ[1] : SSet.{u})`)**:
   The walking-arrow presheaf ∞-topos `𝒫(Δ¹)` has trivial shape — its intrinsic shape
   `isInfinityTopos_arrowPresheaves.intrinsicShape` is isomorphic in
   `(proSpaces.{u}).HomotopyCategory` to `isInfinityTopos_spaces.{u}.intrinsicShape` — even though
   `𝒫(Δ¹)` is *not* categorically equivalent to `spaces.{u}` (demonstrating that `intrinsicShape`
   is not conservative on `RTop`).
3. **Separating negative witness (`printedPresheaves ((Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u}))`)**:
   Presheaves on two discrete points `Δ[0] ⨿ Δ[0]` form an ∞-topos isomorphic to
   `∏ᶜ fun _ : ULift.{u + 1} Bool ↦ spaces.{u}` whose intrinsic shape is *not* trivial:
   `¬ ToposShape.HasTrivialShape twoPointPresheaves.{u}`, and the hom/iso types between
   `isInfinityTopos_twoPointPresheaves.intrinsicShape` and `isInfinityTopos_spaces.intrinsicShape`
   (as well as `isInfinityTopos_arrowPresheaves.intrinsicShape`) contain no isomorphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories (IsFinal uliftStdIso)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.IntrinsicToposShape

noncomputable section

/-! ### 1. Positive baseline witness: `spaces.{u}` -/

/-- The intrinsic shape of `spaces.{u}` is canonically isomorphic to the identity pro-space, is a
final vertex of `proSpaces.{u}`, and witnesses `HasTrivialShape spaces.{u}`. -/
theorem spaces_intrinsicShape_witness :
    Nonempty (HomotopyCategory.mk isInfinityTopos_spaces.{u}.intrinsicShape ≅
      HomotopyCategory.mk (proVertex (𝟙 spaces.{u}) isProSpace_id)) ∧
    IsFinal proSpaces.{u} isInfinityTopos_spaces.{u}.intrinsicShape ∧
    HasTrivialShape spaces.{u} ∧
    AreHomotopic isInfinityTopos_spaces.{u}.shapeEndofunctor (𝟙 spaces.{u}) :=
  ⟨⟨spacesIntrinsicShapeIso.{u}⟩,
    isFinal_intrinsicShape_spaces.{u},
    hasTrivialShape_spaces.{u},
    (hasTrivialShape_iff_areHomotopic_shapeEndofunctor isInfinityTopos_spaces.{u}).1
      hasTrivialShape_spaces.{u}⟩

/-! ### 2. Non-equivalent contractible/trivial-shape witness: `printedPresheaves Δ[1]` -/

/-- The walking-arrow presheaf ∞-topos `𝒫(Δ¹)`. -/
abbrev arrowPresheaves : SSet.{u + 1} :=
  printedPresheaves (Δ[1] : SSet.{u})

/-- `printedPresheaves (Δ[1] : SSet.{u})` is an ∞-topos. -/
theorem isInfinityTopos_arrowPresheaves : IsInfinityTopos.{u, u + 1} arrowPresheaves.{u} := by
  have : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  exact isInfinityTopos_of_iso_presheaves (Iso.refl arrowPresheaves.{u})

private abbrev chain (n : ℕ) : SSet.{u + 1} := nerve (ULift.{u + 1} (Fin (n + 1)))

private abbrev Diagrams (n : ℕ) : SSet.{u + 1} := (ihom (chain.{u} n)).obj spaces.{u}

private def chainIsoOpSimplex (n : ℕ) :
    chain.{u} n ≅ (SSet.uliftFunctor.{u + 1, u}).obj (Δ[n] : SSet.{u}).op :=
  (stdSimplex.isoNerve.{u + 1} n).symm ≪≫
    (uliftStdIso.{u, u + 1} ⦋n⦌).symm ≪≫
      (SSet.uliftFunctor.{u + 1, u}).mapIso (stdSimplex.opIso.{u} ⦋n⦌).symm

private def diagramsIsoPresheaves (n : ℕ) :
    Diagrams.{u} n ≅ printedPresheaves (Δ[n] : SSet.{u}) :=
  (internalHom.mapIso (chainIsoOpSimplex.{u} n).symm.op).app spaces.{u}

private theorem isInfinityTopos_diagrams (n : ℕ) :
    IsInfinityTopos.{u, u + 1} (Diagrams.{u} n) := by
  have : (Δ[n] : SSet.{u}).Quasicategory := quasicategory_stdSimplex n
  exact isInfinityTopos_of_iso_presheaves (diagramsIsoPresheaves.{u} n).symm

private theorem monotone_zero (m n : ℕ) :
    Monotone fun _ : ULift.{u + 1} (Fin (m + 1)) ↦ (⟨0⟩ : ULift.{u + 1} (Fin (n + 1))) :=
  fun _ _ _ ↦ le_rfl

private def collapse : ULift.{u + 1} (Fin 2) ⥤ ULift.{u + 1} (Fin 1) :=
  (monotone_zero 1 0).functor

private def bottom : ULift.{u + 1} (Fin 1) ⥤ ULift.{u + 1} (Fin 2) :=
  (monotone_zero 0 1).functor

private def bottomAdjunction : bottom.{u} ⊣ collapse.{u} :=
  have h : GaloisConnection (fun _ : ULift.{u + 1} (Fin 1) ↦ (⟨0⟩ : ULift.{u + 1} (Fin 2)))
      fun _ ↦ ⟨0⟩ :=
    fun _ _ ↦ ⟨fun _ ↦ (Subsingleton.elim _ _).le, fun _ ↦ ULift.up_le.2 (Fin.zero_le _)⟩
  h.adjunction

private abbrev constantDiagram : Diagrams.{u} 0 ⟶ Diagrams.{u} 1 :=
  (pre (nerveMap collapse.{u})).app spaces.{u}

private theorem isFullyFaithful_constantDiagram :
    SimplicialMap.IsFullyFaithful constantDiagram.{u} := by
  have : (chain.{u} 0).Quasicategory := inferInstance
  have : (chain.{u} 1).Quasicategory := inferInstance
  exact isFullyFaithful_pre_of_leftAdjoint (isQuasicategoryLeftAdjoint_nerveMap bottomAdjunction)
    (isFullyFaithful_nerveMap
      { preimage := fun {_ _} _ ↦ homOfLE (ULift.down_le.1 (Subsingleton.elim _ _).le)
        map_preimage := fun _ ↦ Subsingleton.elim _ _
        preimage_map := fun _ ↦ Subsingleton.elim _ _ })

private theorem preservesSmallColimits_constantDiagram :
    PresheafAmbient.PreservesSmallColimits.{u} constantDiagram.{u} :=
  fun {_} _ q hq ↦ (isColimitDiagram_functorSpaces_iff _).2 fun s ↦
    (isColimitDiagram_functorSpaces_iff q).1 hq ((nerveMap collapse.{u}).app (op ⦋0⦌) s)

private def spacesIsoDiagramsZero : spaces.{u} ≅ Diagrams.{u} 0 :=
  presheaves.pointIso.{u}.symm ≪≫ (diagramsIsoPresheaves.{u} 0).symm

private def constantArrowInverseImage : spaces.{u} ⟶ arrowPresheaves.{u} :=
  spacesIsoDiagramsZero.{u}.hom ≫ constantDiagram.{u} ≫ (diagramsIsoPresheaves.{u} 1).hom

private theorem isFullyFaithful_of_isIso {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) [IsIso f] : SimplicialMap.IsFullyFaithful f :=
  ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso f)).1

private theorem isInverseImageFunctor_and_fullyFaithful_constantArrowInverseImage :
    IsInverseImageFunctor constantArrowInverseImage.{u} ∧
      SimplicialMap.IsFullyFaithful constantArrowInverseImage.{u} := by
  have : (Diagrams.{u} 0).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (Diagrams.{u} 1).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : arrowPresheaves.{u}.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hColim : PresheafAmbient.PreservesSmallColimits.{u} constantArrowInverseImage.{u} := by
    intro K _ q hq
    have hq₀ : IsColimitDiagram (q ≫ spacesIsoDiagramsZero.{u}.hom) :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso spacesIsoDiagramsZero.{u}.hom) q).2 hq
    have hq₁ : IsColimitDiagram ((q ≫ spacesIsoDiagramsZero.{u}.hom) ≫ constantDiagram.{u}) :=
      preservesSmallColimits_constantDiagram _ hq₀
    have hq₂ : IsColimitDiagram
        (((q ≫ spacesIsoDiagramsZero.{u}.hom) ≫ constantDiagram.{u}) ≫
          (diagramsIsoPresheaves.{u} 1).hom) :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (diagramsIsoPresheaves.{u} 1).hom) _).2 hq₁
    have hEq :
        (((q ≫ spacesIsoDiagramsZero.{u}.hom) ≫ constantDiagram.{u}) ≫
          (diagramsIsoPresheaves.{u} 1).hom) =
        q ≫ constantArrowInverseImage.{u} := by
      simp [constantArrowInverseImage, Category.assoc]
    exact hEq ▸ hq₂
  have hLex : IsLeftExact constantArrowInverseImage.{u} :=
    (isLeftExact_of_isIso spacesIsoDiagramsZero.{u}.hom).comp
      ((isLeftExact_pre_spaces _).comp (isLeftExact_of_isIso (diagramsIsoPresheaves.{u} 1).hom))
  have hFF : SimplicialMap.IsFullyFaithful constantArrowInverseImage.{u} :=
    (isFullyFaithful_of_isIso spacesIsoDiagramsZero.{u}.hom).comp
      (isFullyFaithful_constantDiagram.{u}.comp
        (isFullyFaithful_of_isIso (diagramsIsoPresheaves.{u} 1).hom))
  exact ⟨⟨hColim, hLex⟩, hFF⟩

/-- `printedPresheaves (Δ[1] : SSet.{u})` has trivial shape. -/
theorem hasTrivialShape_arrowPresheaves : HasTrivialShape arrowPresheaves.{u} := by
  obtain ⟨⟨hColim, hLex⟩, hFF⟩ :=
    isInverseImageFunctor_and_fullyFaithful_constantArrowInverseImage.{u}
  obtain ⟨R, hR⟩ := isInfinityTopos_spaces.{u}.exists_rightAdjoint
    isInfinityTopos_arrowPresheaves.{u} hColim
  let q : GeometricMorphism.{u, u + 1} arrowPresheaves.{u} spaces.{u} :=
    ⟨isInfinityTopos_arrowPresheaves.{u}, isInfinityTopos_spaces.{u}, R,
      constantArrowInverseImage.{u}, hR, hLex⟩
  exact (hasTrivialShape_iff_isFullyFaithful q).2 hFF

/-- The intrinsic shape of `printedPresheaves (Δ[1] : SSet.{u})` is isomorphic in
`(proSpaces.{u}).HomotopyCategory` to the intrinsic shape of `spaces.{u}`, without supplying any
geometric morphism at the statement level. -/
theorem nonempty_arrowPresheaves_intrinsicShape_iso_spaces :
    Nonempty (HomotopyCategory.mk isInfinityTopos_arrowPresheaves.{u}.intrinsicShape ≅
      HomotopyCategory.mk isInfinityTopos_spaces.{u}.intrinsicShape) :=
  (hasTrivialShape_iff_intrinsicShapeIso_spaces isInfinityTopos_arrowPresheaves.{u}).1
    hasTrivialShape_arrowPresheaves.{u}

private abbrev emptyEdge : Edge (spaces.ofKan (discreteKan PEmpty.{u + 1}))
    (spaces.ofKan (discreteKan PUnit.{u + 1})) :=
  spacesEdgeOfHom (discreteKanFunctor.{u}.map (↾PEmpty.elim))

private def emptyToPoint : (Diagrams.{u} 1) _⦋0⦌ :=
  functionSpaceVertexEquiv (chain.{u} 1) spaces.{u}
    ((stdSimplex.isoNerve.{u + 1} 1).inv ≫ SSet.yonedaEquiv.symm emptyEdge.edge)

private abbrev chainVertex (s : Fin 2) : (chain.{u} 1) _⦋0⦌ :=
  (stdSimplex.isoNerve.{u + 1} 1).hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm s)

private theorem emptyToPoint_vertex (s : Fin 2) :
    (evalAtVertex (chainVertex.{u} s) spaces.{u}).app (op ⦋0⦌) emptyToPoint =
      (SSet.yonedaEquiv.symm emptyEdge.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm s) := by
  refine (evalAtVertex_app_functionSpaceVertexEquiv _ _).trans ?_
  exact congrArg ((SSet.yonedaEquiv.symm emptyEdge.edge).app (op ⦋0⦌))
    (Iso.hom_inv_id_app_apply (stdSimplex.isoNerve.{u + 1} 1) (op ⦋0⦌) _)

private theorem not_essSurj_constantDiagram :
    ¬ (mapHomotopyCategory constantDiagram.{u}).EssSurj := by
  intro hEss
  have : (Diagrams.{u} 0).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (Diagrams.{u} 1).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨K, ⟨i⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk emptyToPoint.{u})
  induction K using HomotopyCategory.rec with | mk K => ?_
  let j (s : Fin 2) := (mapHomotopyCategory (evalAtVertex (chainVertex.{u} s) spaces.{u})).mapIso i
  have hK : (evalAtVertex (chainVertex.{u} 0) spaces.{u}).app (op ⦋0⦌)
        (constantDiagram.app (op ⦋0⦌) K) =
      (evalAtVertex (chainVertex.{u} 1) spaces.{u}).app (op ⦋0⦌)
        (constantDiagram.app (op ⦋0⦌) K) := by
    obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv (chain.{u} 0) spaces.{u}).surjective K
    rw [functionSpaceVertexEquiv_pre, evalAtVertex_app_functionSpaceVertexEquiv,
      evalAtVertex_app_functionSpaceVertexEquiv]
    exact congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have h₀ : (evalAtVertex (chainVertex.{u} 0) spaces.{u}).app (op ⦋0⦌) emptyToPoint =
      spaces.ofKan (discreteKan PEmpty.{u + 1}) := by
    have h := congrArg SSet.yonedaEquiv
      (emptyEdge.{u}.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h
    exact (emptyToPoint_vertex 0).trans h
  have h₁ : (evalAtVertex (chainVertex.{u} 1) spaces.{u}).app (op ⦋0⦌) emptyToPoint =
      spaces.ofKan (discreteKan PUnit.{u + 1}) := by
    have h := congrArg SSet.yonedaEquiv
      (emptyEdge.{u}.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h
    exact (emptyToPoint_vertex 1).trans h
  let φ : HomotopyCategory.mk (spaces.ofKan (discreteKan PUnit.{u + 1})) ⟶
      HomotopyCategory.mk (spaces.ofKan (discreteKan PEmpty.{u + 1})) :=
    eqToHom (congrArg HomotopyCategory.mk h₁.symm) ≫ (j 1).inv ≫
      eqToHom (congrArg HomotopyCategory.mk hK.symm) ≫ (j 0).hom ≫
        eqToHom (congrArg HomotopyCategory.mk h₀)
  exact (π₀DiscreteKanEquiv PEmpty.{u + 1} (spacesπ₀.map φ
    ((π₀DiscreteKanEquiv PUnit.{u + 1}).symm ⟨⟩))).elim

/-- **Non-conservativity of `intrinsicShape`.** Although `printedPresheaves (Δ[1] : SSet.{u})` and
`spaces.{u}` have isomorphic intrinsic shapes in `(proSpaces.{u}).HomotopyCategory`, no functor
`printedPresheaves (Δ[1] : SSet.{u}) ⟶ spaces.{u}` is a categorical equivalence. -/
theorem not_categoricalEquivalences_arrowPresheaves_to_spaces
    (e : arrowPresheaves.{u} ⟶ spaces.{u}) :
    ¬ categoricalEquivalences e := by
  intro he
  have : arrowPresheaves.{u}.Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (Diagrams.{u} 0).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (Diagrams.{u} 1).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨φ, _, hφ₁, hφ₂⟩ := exists_geometricMorphism_of_equivalence
    isInfinityTopos_arrowPresheaves.{u} isInfinityTopos_spaces.{u} he
  have hInvEq : categoricalEquivalences φ.inverseImage :=
    (categoricalEquivalences_iff_exists_inverse φ.inverseImage).2
      ⟨e,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hφ₂,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hφ₁⟩
  have hHom : AreHomotopic φ.inverseImage constantArrowInverseImage.{u} :=
    isInfinityTopos_arrowPresheaves.{u}.areHomotopic_of_isInverseImageFunctor_from_spaces
      (IsInverseImageFunctor.of_geometricMorphism φ)
      isInverseImageFunctor_and_fullyFaithful_constantArrowInverseImage.{u}.1
  have hConst₁ : AreHomotopic (e ≫ constantArrowInverseImage.{u}) (𝟙 arrowPresheaves.{u}) :=
    (hHom.symm.comp_left e).trans hφ₁
  have hConst₂ : AreHomotopic (constantArrowInverseImage.{u} ≫ e) (𝟙 spaces.{u}) :=
    (hHom.symm.comp_right e).trans hφ₂
  have hConstEq : categoricalEquivalences constantArrowInverseImage.{u} :=
    (categoricalEquivalences_iff_exists_inverse constantArrowInverseImage.{u}).2
      ⟨e,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hConst₂,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hConst₁⟩
  have hMidEq : categoricalEquivalences constantDiagram.{u} := by
    have h₁ : categoricalEquivalences
        (spacesIsoDiagramsZero.{u}.inv ≫ constantArrowInverseImage.{u}) :=
      categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences.of_isIso spacesIsoDiagramsZero.{u}.inv) hConstEq
    have h₂ : categoricalEquivalences
        ((spacesIsoDiagramsZero.{u}.inv ≫ constantArrowInverseImage.{u}) ≫
          (diagramsIsoPresheaves.{u} 1).inv) :=
      categoricalEquivalences.comp_mem _ _ h₁
        (categoricalEquivalences.of_isIso (diagramsIsoPresheaves.{u} 1).inv)
    have hsimp :
        (spacesIsoDiagramsZero.{u}.inv ≫ constantArrowInverseImage.{u}) ≫
          (diagramsIsoPresheaves.{u} 1).inv = constantDiagram.{u} := by
      simp [constantArrowInverseImage, Category.assoc]
    rwa [hsimp] at h₂
  have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    hMidEq).isEquivalence_mapHomotopyCategory
  exact not_essSurj_constantDiagram.{u} this.essSurj

/-- Symmetrically, no functor `spaces.{u} ⟶ printedPresheaves (Δ[1] : SSet.{u})` is a categorical
equivalence. -/
theorem not_categoricalEquivalences_spaces_to_arrowPresheaves
    (e : spaces.{u} ⟶ arrowPresheaves.{u}) :
    ¬ categoricalEquivalences e := by
  intro he
  have : arrowPresheaves.{u}.Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact not_categoricalEquivalences_arrowPresheaves_to_spaces g
    ((categoricalEquivalences_iff_exists_inverse g).2 ⟨e, h₂, h₁⟩)

/-! ### 3. Separating negative witness: `printedPresheaves (Δ[0] ⨿ Δ[0])` -/

/-- The discrete two-object simplicial set `Δ[0] ⨿ Δ[0]`. -/
abbrev twoPointSimplicialSet : SSet.{u} :=
  (Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})

/-- Presheaves of spaces on `Δ[0] ⨿ Δ[0]`. -/
abbrev twoPointPresheaves : SSet.{u + 1} :=
  printedPresheaves twoPointSimplicialSet.{u}

private abbrev discreteTwoNerve : SSet.{u} :=
  nerve (Discrete (ULift.{u} Bool))

private def discreteTwoVertex (b : Bool) : discreteTwoNerve.{u} _⦋0⦌ :=
  nerveEquiv.symm ⟨⟨b⟩⟩

private theorem discreteTwoSimplex_obj_eq {n : SimplexCategory}
    (σ : discreteTwoNerve.{u}.obj (op n)) (i : Fin (n.len + 1)) :
    σ.obj i = σ.obj 0 :=
  Discrete.ext (Discrete.eq_of_hom (σ.map (homOfLE (Fin.zero_le i)))).symm

private def twoPointToNerve : twoPointSimplicialSet.{u} ⟶ discreteTwoNerve.{u} :=
  coprod.desc (SSet.const (discreteTwoVertex false)) (SSet.const (discreteTwoVertex true))

private def stdZeroPt (d : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj d :=
  stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)

private theorem subsingleton_stdZero_obj (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{u}).obj d) :=
  stdSimplex.objEquiv.subsingleton

private def nerveToTwoPoint : discreteTwoNerve.{u} ⟶ twoPointSimplicialSet.{u} where
  app d := ↾fun σ ↦
    if (σ.obj 0).as.down then
      (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPointSimplicialSet.{u}).app d (stdZeroPt d)
    else
      (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPointSimplicialSet.{u}).app d (stdZeroPt d)
  naturality d₁ d₂ θ := by
    ext σ
    have h0 : (discreteTwoNerve.{u}.map θ σ).obj 0 = σ.obj 0 := by
      change σ.obj (θ.unop.toOrderHom 0) = σ.obj 0
      exact discreteTwoSimplex_obj_eq σ (θ.unop.toOrderHom 0)
    have hptL :
        (twoPointSimplicialSet.{u}.map θ) ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ _).app d₁
          (stdZeroPt d₁)) =
        (coprod.inl : (Δ[0] : SSet.{u}) ⟶ _).app d₂ (stdZeroPt d₂) := by
      have : Subsingleton ((Δ[0] : SSet.{u}).obj d₂) := subsingleton_stdZero_obj d₂
      exact (NatTrans.naturality_apply (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPointSimplicialSet.{u})
        θ (stdZeroPt d₁)).symm.trans
        (congrArg ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPointSimplicialSet.{u}).app d₂)
          (Subsingleton.elim _ _))
    have hptR :
        (twoPointSimplicialSet.{u}.map θ) ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ _).app d₁
          (stdZeroPt d₁)) =
        (coprod.inr : (Δ[0] : SSet.{u}) ⟶ _).app d₂ (stdZeroPt d₂) := by
      have : Subsingleton ((Δ[0] : SSet.{u}).obj d₂) := subsingleton_stdZero_obj d₂
      exact (NatTrans.naturality_apply (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPointSimplicialSet.{u})
        θ (stdZeroPt d₁)).symm.trans
        (congrArg ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPointSimplicialSet.{u}).app d₂)
          (Subsingleton.elim _ _))
    change (if (((discreteTwoNerve.{u}.map θ σ).obj 0).as.down = true) then
        (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPointSimplicialSet.{u}).app d₂ (stdZeroPt d₂)
      else
        (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPointSimplicialSet.{u}).app d₂ (stdZeroPt d₂)) =
      twoPointSimplicialSet.{u}.map θ (if ((σ.obj 0).as.down = true) then
        (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPointSimplicialSet.{u}).app d₁ (stdZeroPt d₁)
      else
        (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPointSimplicialSet.{u}).app d₁ (stdZeroPt d₁))
    rw [h0]
    split_ifs
    · exact hptR.symm
    · exact hptL.symm

private def twoPointIsoNerve : twoPointSimplicialSet.{u} ≅ discreteTwoNerve.{u} where
  hom := twoPointToNerve.{u}
  inv := nerveToTwoPoint.{u}
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [← Category.assoc, twoPointToNerve, coprod.inl_desc, Category.comp_id]
      ext d x
      have : Subsingleton ((Δ[0] : SSet.{u}).obj d) := subsingleton_stdZero_obj d
      have hx : x = stdZeroPt d := Subsingleton.elim _ _
      subst hx
      change nerveToTwoPoint.app d
        (discreteTwoNerve.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (discreteTwoVertex false)) = _
      have htag : ((discreteTwoNerve.{u}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (discreteTwoVertex false)).obj 0).as.down = false := rfl
      simp [nerveToTwoPoint, htag]
    · rw [← Category.assoc, twoPointToNerve, coprod.inr_desc, Category.comp_id]
      ext d x
      have : Subsingleton ((Δ[0] : SSet.{u}).obj d) := subsingleton_stdZero_obj d
      have hx : x = stdZeroPt d := Subsingleton.elim _ _
      subst hx
      change nerveToTwoPoint.app d
        (discreteTwoNerve.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (discreteTwoVertex true)) = _
      have htag : ((discreteTwoNerve.{u}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (discreteTwoVertex true)).obj 0).as.down = true := rfl
      simp [nerveToTwoPoint, htag]
  inv_hom_id := by
    ext d σ i
    have hi : ((σ.obj i).as.down : Bool) = (σ.obj 0).as.down :=
      congrArg (fun z : Discrete (ULift.{u} Bool) ↦ z.as.down) (discreteTwoSimplex_obj_eq σ i)
    change ((twoPointToNerve.app d (nerveToTwoPoint.app d σ)).obj i).as.down = (σ.obj i).as.down
    rw [hi]
    cases hb : (σ.obj 0).as.down
    · have h1 : nerveToTwoPoint.app d σ =
          (coprod.inl : (Δ[0] : SSet.{u}) ⟶ _).app d (stdZeroPt d) := by
        simp [nerveToTwoPoint, hb]
      rw [h1]
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (coprod.inl_desc
          (SSet.const (discreteTwoVertex.{u} false) : (Δ[0] : SSet.{u}) ⟶ discreteTwoNerve.{u})
          (SSet.const (discreteTwoVertex.{u} true) : (Δ[0] : SSet.{u}) ⟶ discreteTwoNerve.{u}))
        d) (stdZeroPt d)
      change (((coprod.inl ≫ twoPointToNerve.{u}).app d (stdZeroPt d)).obj i).as.down = false
      rw [twoPointToNerve, h2]
      rfl
    · have h1 : nerveToTwoPoint.app d σ =
          (coprod.inr : (Δ[0] : SSet.{u}) ⟶ _).app d (stdZeroPt d) := by
        simp [nerveToTwoPoint, hb]
      rw [h1]
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (coprod.inr_desc
          (SSet.const (discreteTwoVertex.{u} false) : (Δ[0] : SSet.{u}) ⟶ discreteTwoNerve.{u})
          (SSet.const (discreteTwoVertex.{u} true) : (Δ[0] : SSet.{u}) ⟶ discreteTwoNerve.{u}))
        d) (stdZeroPt d)
      change (((coprod.inr ≫ twoPointToNerve.{u}).app d (stdZeroPt d)).obj i).as.down = true
      rw [twoPointToNerve, h2]
      rfl

private abbrev liftedTwoOp : SSet.{u + 1} :=
  (SSet.uliftFunctor.{u + 1, u}).obj discreteTwoNerve.{u}.op

private def liftedTwoTag (d : SimplexCategoryᵒᵖ) (x : liftedTwoOp.{u}.obj d) : Bool :=
  ((SSet.opObjEquiv x.down).obj 0).as.down

private theorem liftedTwoTag_map {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂)
    (x : liftedTwoOp.{u}.obj d₁) :
    liftedTwoTag d₂ (liftedTwoOp.{u}.map θ x) = liftedTwoTag d₁ x := by
  have hdown : (liftedTwoOp.{u}.map θ x).down = discreteTwoNerve.{u}.op.map θ x.down := rfl
  rw [liftedTwoTag, liftedTwoTag, hdown, SSet.op_map, Equiv.apply_symm_apply]
  change ((SSet.opObjEquiv x.down).obj
      ((SimplexCategory.rev.map θ.unop).toOrderHom 0)).as.down =
    ((SSet.opObjEquiv x.down).obj 0).as.down
  exact congrArg (fun z : Discrete (ULift.{u} Bool) ↦ z.as.down)
    (discreteTwoSimplex_obj_eq (SSet.opObjEquiv x.down) _)

private def liftedTwoConstVertex (b : ULift.{u + 1} Bool) : liftedTwoOp.{u} _⦋0⦌ :=
  ULift.up (SSet.opObjEquiv.symm (discreteTwoVertex b.down))

private theorem liftedTwoOp_eq_const_apply {A : SSet.{u + 1}} (d : SimplexCategoryᵒᵖ)
    (x : liftedTwoOp.{u}.obj d) (pt : A.obj d) :
    (SSet.const (liftedTwoConstVertex.{u} ⟨liftedTwoTag d x⟩) :
      A ⟶ liftedTwoOp.{u}).app d pt = x := by
  apply ULift.ext
  apply SSet.opObjEquiv.injective
  ext i
  have hi : ((SSet.opObjEquiv x.down).obj i).as.down = liftedTwoTag d x :=
    congrArg (fun z : Discrete (ULift.{u} Bool) ↦ z.as.down)
      (discreteTwoSimplex_obj_eq (SSet.opObjEquiv x.down) i)
  exact hi.symm

private abbrev SpacePairs : SSet.{u + 1} :=
  ∏ᶜ fun _ : ULift.{u + 1} Bool ↦ spaces.{u}

private def pairEvalToSpaces :
    (liftedTwoOp.{u} ⊗ SpacePairs.{u}) ⟶ spaces.{u} where
  app d := ↾fun xy ↦
    let x := (fst liftedTwoOp.{u} SpacePairs.{u}).app d xy
    let y := (snd liftedTwoOp.{u} SpacePairs.{u}).app d xy
    (Pi.π (fun _ : ULift.{u + 1} Bool ↦ spaces.{u}) ⟨liftedTwoTag d x⟩).app d y
  naturality d₁ d₂ θ := by
    ext xy
    have hfst : (fst liftedTwoOp.{u} SpacePairs.{u}).app d₂
        ((liftedTwoOp.{u} ⊗ SpacePairs.{u}).map θ xy) =
        liftedTwoOp.{u}.map θ ((fst liftedTwoOp.{u} SpacePairs.{u}).app d₁ xy) :=
      (NatTrans.naturality_apply (fst liftedTwoOp.{u} SpacePairs.{u}) θ xy).symm
    let b : ULift.{u + 1} Bool :=
      ⟨liftedTwoTag d₁ ((fst liftedTwoOp.{u} SpacePairs.{u}).app d₁ xy)⟩
    have hb : (⟨liftedTwoTag d₂ ((fst liftedTwoOp.{u} SpacePairs.{u}).app d₂
        ((liftedTwoOp.{u} ⊗ SpacePairs.{u}).map θ xy))⟩ : ULift.{u + 1} Bool) = b := by
      rw [hfst, liftedTwoTag_map]
    have hsnd := NatTrans.naturality_apply
      (snd liftedTwoOp.{u} SpacePairs.{u} ≫
        Pi.π (fun _ : ULift.{u + 1} Bool ↦ spaces.{u}) b) θ xy
    change (Pi.π (fun _ : ULift.{u + 1} Bool ↦ spaces.{u})
        ⟨liftedTwoTag d₂ ((fst liftedTwoOp.{u} SpacePairs.{u}).app d₂
          ((liftedTwoOp.{u} ⊗ SpacePairs.{u}).map θ xy))⟩).app d₂
        ((snd liftedTwoOp.{u} SpacePairs.{u}).app d₂
          ((liftedTwoOp.{u} ⊗ SpacePairs.{u}).map θ xy)) =
      spaces.{u}.map θ ((Pi.π (fun _ : ULift.{u + 1} Bool ↦ spaces.{u}) b).app d₁
        ((snd liftedTwoOp.{u} SpacePairs.{u}).app d₁ xy))
    rw [hb]
    exact hsnd

private def nervePresheavesIsoPairs :
    printedPresheaves discreteTwoNerve.{u} ≅ SpacePairs.{u} where
  hom := Pi.lift fun b ↦ evalAtVertex (liftedTwoConstVertex.{u} b) spaces.{u}
  inv := curry pairEvalToSpaces.{u}
  hom_inv_id := by
    let M := printedPresheaves discreteTwoNerve.{u}
    let homMap : M ⟶ SpacePairs.{u} :=
      Pi.lift fun b ↦ evalAtVertex (liftedTwoConstVertex.{u} b) spaces.{u}
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hev (b : ULift.{u + 1} Bool) :
        evalAtVertex (liftedTwoConstVertex.{u} b) spaces.{u} =
          lift (SSet.const (liftedTwoConstVertex.{u} b)) (𝟙 M) ≫ uncurry (𝟙 M) := by
      simpa only [Category.id_comp] using
        comp_evalAtVertex (liftedTwoConstVertex.{u} b) (𝟙 M)
    ext d xf
    let x : liftedTwoOp.{u}.obj d := (fst liftedTwoOp.{u} M).app d xf
    let f : M.obj d := (snd liftedTwoOp.{u} M).app d xf
    let b : ULift.{u + 1} Bool := ⟨liftedTwoTag d x⟩
    have hwfst :
        (fst liftedTwoOp.{u} SpacePairs.{u}).app d ((liftedTwoOp.{u} ◁ homMap).app d xf) = x :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (whiskerLeft_fst liftedTwoOp.{u} homMap) d) xf
    have hwsnd :
        (snd liftedTwoOp.{u} SpacePairs.{u}).app d ((liftedTwoOp.{u} ◁ homMap).app d xf) =
          homMap.app d f :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (whiskerLeft_snd liftedTwoOp.{u} homMap) d) xf
    have hπ : (Pi.π (fun _ : ULift.{u + 1} Bool ↦ spaces.{u}) b).app d (homMap.app d f) =
        (evalAtVertex (liftedTwoConstVertex.{u} b) spaces.{u}).app d f :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (Pi.lift_comp_π (fun b : ULift.{u + 1} Bool ↦
          evalAtVertex (liftedTwoConstVertex.{u} b) spaces.{u}) b) d) f
    have hpair : (lift (SSet.const (liftedTwoConstVertex.{u} b)) (𝟙 M)).app d f = xf := by
      have h1 : (fst liftedTwoOp.{u} M).app d
          ((lift (SSet.const (liftedTwoConstVertex.{u} b)) (𝟙 M)).app d f) = x := by
        have hl := ConcreteCategory.congr_hom
          (NatTrans.congr_app (lift_fst (SSet.const (liftedTwoConstVertex.{u} b)) (𝟙 M)) d) f
        exact hl.trans (liftedTwoOp_eq_const_apply d x f)
      have h2 : (snd liftedTwoOp.{u} M).app d
          ((lift (SSet.const (liftedTwoConstVertex.{u} b)) (𝟙 M)).app d f) = f :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (lift_snd (SSet.const (liftedTwoConstVertex.{u} b)) (𝟙 M)) d) f
      exact Prod.ext h1 h2
    have hgoal :
        pairEvalToSpaces.{u}.app d ((liftedTwoOp.{u} ◁ homMap).app d xf) =
          (Pi.π (fun _ : ULift.{u + 1} Bool ↦ spaces.{u}) b).app d (homMap.app d f) := by
      change (Pi.π (fun _ : ULift.{u + 1} Bool ↦ spaces.{u})
          ⟨liftedTwoTag d ((fst liftedTwoOp.{u} SpacePairs.{u}).app d
            ((liftedTwoOp.{u} ◁ homMap).app d xf))⟩).app d
          ((snd liftedTwoOp.{u} SpacePairs.{u}).app d ((liftedTwoOp.{u} ◁ homMap).app d xf)) = _
      rw [hwfst, hwsnd]
    change pairEvalToSpaces.{u}.app d ((liftedTwoOp.{u} ◁ homMap).app d xf) =
      (uncurry (𝟙 M)).app d xf
    rw [hgoal, hπ, hev b]
    exact congrArg ((uncurry (𝟙 M)).app d) hpair
  inv_hom_id := by
    apply Pi.hom_ext
    intro b
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp, comp_evalAtVertex, uncurry_curry]
    ext d p
    have hfst : (fst liftedTwoOp.{u} SpacePairs.{u}).app d
        ((lift (SSet.const (liftedTwoConstVertex.{u} b)) (𝟙 SpacePairs.{u})).app d p) =
        (SSet.const (liftedTwoConstVertex.{u} b) : SpacePairs.{u} ⟶ liftedTwoOp.{u}).app d p :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (lift_fst (SSet.const (liftedTwoConstVertex.{u} b)) (𝟙 SpacePairs.{u})) d) p
    have hsnd : (snd liftedTwoOp.{u} SpacePairs.{u}).app d
        ((lift (SSet.const (liftedTwoConstVertex.{u} b)) (𝟙 SpacePairs.{u})).app d p) = p :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (lift_snd (SSet.const (liftedTwoConstVertex.{u} b)) (𝟙 SpacePairs.{u})) d) p
    have htag : liftedTwoTag d
        ((SSet.const (liftedTwoConstVertex.{u} b) :
          SpacePairs.{u} ⟶ liftedTwoOp.{u}).app d p) = b.down := by
      change liftedTwoTag d
        (liftedTwoOp.{u}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (liftedTwoConstVertex.{u} b)) = b.down
      rw [liftedTwoTag_map]
      rfl
    change (Pi.π (fun _ : ULift.{u + 1} Bool ↦ spaces.{u})
        ⟨liftedTwoTag d ((fst liftedTwoOp.{u} SpacePairs.{u}).app d
          ((lift (SSet.const (liftedTwoConstVertex.{u} b)) (𝟙 SpacePairs.{u})).app d p))⟩).app d
        ((snd liftedTwoOp.{u} SpacePairs.{u}).app d
          ((lift (SSet.const (liftedTwoConstVertex.{u} b)) (𝟙 SpacePairs.{u})).app d p)) =
      (Pi.π (fun _ : ULift.{u + 1} Bool ↦ spaces.{u}) b).app d p
    rw [hfst, hsnd, htag]

/-- Explicit isomorphism identifying `printedPresheaves ((Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u}))`
with the binary product ∞-topos `∏ᶜ fun _ : ULift.{u + 1} Bool ↦ spaces.{u}`. -/
def twoPointPresheavesIso :
    twoPointPresheaves.{u} ≅ ∏ᶜ fun _ : ULift.{u + 1} Bool ↦ spaces.{u} :=
  ((internalHom.mapIso
    ((SSet.uliftFunctor.{u + 1, u}).mapIso
      (SSet.opFunctor.mapIso twoPointIsoNerve.{u})).symm.op).app spaces.{u}) ≪≫
    nervePresheavesIsoPairs.{u}

/-- `printedPresheaves ((Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u}))` is an ∞-topos. -/
theorem isInfinityTopos_twoPointPresheaves :
    IsInfinityTopos.{u, u + 1} twoPointPresheaves.{u} :=
  isInfinityTopos_of_iso_presheaves (C := discreteTwoNerve.{u})
    ((internalHom.mapIso
      ((SSet.uliftFunctor.{u + 1, u}).mapIso
        (SSet.opFunctor.mapIso twoPointIsoNerve.{u})).op).app spaces.{u})

/-- The binary product ∞-topos `∏ᶜ fun _ : ULift.{u + 1} Bool ↦ spaces.{u}` does not have trivial
shape. -/
theorem not_hasTrivialShape_pairs :
    ¬ HasTrivialShape (∏ᶜ fun _ : ULift.{u + 1} Bool ↦ spaces.{u}) := by
  rw [hasTrivialShape_iff_nonempty_toposShape_iso (powerMorphism (ULift.{u + 1} Bool))]
  exact not_nonempty_toposShape_powerMorphism_iso_id (ULift.{u + 1} Bool)

/-- **Negative separation witness (HTT Definition 7.1.6.3).** Presheaves of spaces on two discrete
points `Δ[0] ⨿ Δ[0]` do *not* have trivial shape. -/
theorem not_hasTrivialShape_twoPointPresheaves :
    ¬ HasTrivialShape twoPointPresheaves.{u} := by
  intro hTriv
  let hPairs : IsInfinityTopos.{u, u + 1} (∏ᶜ fun _ : ULift.{u + 1} Bool ↦ spaces.{u}) :=
    isInfinityTopos_pi fun _ ↦ isInfinityTopos_spaces.{u}
  let eShape :=
    intrinsicShapeIsoOfCategoricalEquivalence isInfinityTopos_twoPointPresheaves.{u} hPairs
      (categoricalEquivalences.of_isIso twoPointPresheavesIso.{u}.hom)
  obtain ⟨eId⟩ :=
    (hasTrivialShape_iff_intrinsicShapeIso isInfinityTopos_twoPointPresheaves.{u}).1 hTriv
  exact not_hasTrivialShape_pairs.{u}
    ((hasTrivialShape_iff_intrinsicShapeIso hPairs).2 ⟨eShape.symm ≪≫ eId⟩)

/-- The intrinsic shape of `printedPresheaves (Δ[0] ⨿ Δ[0])` is not isomorphic in
`(proSpaces.{u}).HomotopyCategory` to the intrinsic shape of `spaces.{u}`. -/
theorem isEmpty_twoPointPresheaves_intrinsicShape_iso_spaces :
    IsEmpty (HomotopyCategory.mk isInfinityTopos_twoPointPresheaves.{u}.intrinsicShape ≅
      HomotopyCategory.mk isInfinityTopos_spaces.{u}.intrinsicShape) :=
  ⟨fun e ↦ not_hasTrivialShape_twoPointPresheaves.{u}
    ((hasTrivialShape_iff_intrinsicShapeIso_spaces isInfinityTopos_twoPointPresheaves.{u}).2 ⟨e⟩)⟩

/-- The intrinsic shape of `printedPresheaves (Δ[0] ⨿ Δ[0])` is also separated from the intrinsic
shape of `printedPresheaves Δ[1]`. -/
theorem isEmpty_twoPointPresheaves_intrinsicShape_iso_arrowPresheaves :
    IsEmpty (HomotopyCategory.mk isInfinityTopos_twoPointPresheaves.{u}.intrinsicShape ≅
      HomotopyCategory.mk isInfinityTopos_arrowPresheaves.{u}.intrinsicShape) :=
  ⟨fun e ↦ by
    obtain ⟨eArr⟩ := nonempty_arrowPresheaves_intrinsicShape_iso_spaces.{u}
    exact isEmpty_twoPointPresheaves_intrinsicShape_iso_spaces.{u}.false (e ≪≫ eArr)⟩

/-- The canonical geometric morphism from `printedPresheaves (Δ[0] ⨿ Δ[0])` to `spaces.{u}` is not
an intrinsic shape equivalence. -/
theorem not_isIntrinsicShapeEquivalence_twoPointPresheaves :
    ¬ IsIntrinsicShapeEquivalence
        isInfinityTopos_twoPointPresheaves.{u}.toSpacesGeometricMorphism := by
  rw [← hasTrivialShape_iff_isIntrinsicShapeEquivalence_toSpacesGeometricMorphism
    isInfinityTopos_twoPointPresheaves.{u}]
  exact not_hasTrivialShape_twoPointPresheaves.{u}

end

end HigherToposTheory.Examples.IntrinsicToposShape
