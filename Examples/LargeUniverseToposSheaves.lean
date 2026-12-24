module

import HigherToposTheory

/-!
# Examples for large-universe sheaves and induced geometric morphisms (HTT Remarks 6.3.5.17–6.3.5.18)

This file provides non-vacuous positive and negative witnesses consuming
`HigherToposTheory.LargeUniverseToposSheaves` strictly through `import HigherToposTheory`:

1. **Positive witness on `spaces.{0}`**: `largeSheaves.{0} spaces.{0}` is equivalent to
   `spaces.{1}` (`categoricalEquivalences_spacesLargeSheavesRestriction`), is an ∞-topos in
   universe `1` (`isInfinityTopos_largeSheaves_spaces`), has fully faithful universe enlargement
   `smallToLargeSheaves.{0} spaces.{0}` preserving all `0`-small limits and `0`-small colimits,
   and satisfies `largeDirectImage (idGeometricMorphism isInfinityTopos_spaces.{0}) = 𝟙 _`.
2. **Non-identity geometric morphism witness**: the ordinary adjunction
   `const 0 : Fin 2 ⥤ Fin 1 ⊣ const 1 : Fin 1 ⥤ Fin 2` yields an explicit non-identity
   geometric morphism `f : GeometricMorphism.{0, 1} P(N(Fin 2)) P(N(Fin 1))` between
   presheaf ∞-topoi on nerves with distinct vertex cardinalities (`2 ≠ 1`) and an unconditional induced geometric morphism
   `F : GeometricMorphism.{1, 2} Shv_{Ŝ}(P(N(Fin 2))) Shv_{Ŝ}(P(N(Fin 1)))` with
   `F.pushforward = largeDirectImage f` and `j ≫ F.inverseImage ≃ U(f.inverseImage) ≫ j`.
3. **Negative contrast**: the constant presheaf at the empty Kan complex `emptySpace.{1}` on
   `U(spaces.{0}.op)` fails to send the terminal object of `U(spaces.{0}.op)` (the initial empty
   space in `spaces.{0}`) to a terminal object in `spaces.{1}`, hence fails
   `HigherToposTheory.LargeUniverseToposSheaves.PreservesSmallLimits.{0}` and is provably excluded from `largeSheaves.{0} spaces.{0}`.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.LargeUniverseToposSheaves
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

noncomputable section

/-! ### Example 1: Positive witness on `spaces.{0}` -/

example :
    SSet.categoricalEquivalences spacesLargeSheavesRestriction.{0} ∧
    IsInfinityTopos.{1, 2} (largeSheaves.{0} spaces.{0} : SSet.{2}) ∧
    SimplicialMap.IsFullyFaithful (smallToLargeSheaves.{0} spaces.{0}) ∧
    HigherToposTheory.LargeUniverseToposSheaves.PreservesSmallLimits.{0} (smallToLargeSheaves.{0} spaces.{0}) ∧
    PresheafAmbient.PreservesSmallColimits.{0} (smallToLargeSheaves.{0} spaces.{0}) ∧
    largeDirectImage.{0} (idGeometricMorphism isInfinityTopos_spaces.{0}) =
      𝟙 (largeSheaves.{0} spaces.{0} : SSet.{2}) :=
  ⟨categoricalEquivalences_spacesLargeSheavesRestriction.{0},
   isInfinityTopos_largeSheaves_spaces.{0},
   smallToLargeSheaves_isFullyFaithful spaces.{0},
   preservesSmallLimits_smallToLargeSheaves spaces.{0},
   preservesSmallColimits_smallToLargeSheaves_spaces.{0},
   largeDirectImage_id isInfinityTopos_spaces.{0}⟩

/-! ### Example 2: Non-identity geometric morphism between distinct presheaf ∞-topoi -/

private def fin2ToFin1 : Fin 2 ⥤ Fin 1 :=
  (Functor.const (Fin 2)).obj (0 : Fin 1)

private def fin1ToFin2Top : Fin 1 ⥤ Fin 2 :=
  (Functor.const (Fin 1)).obj (1 : Fin 2)

private def fin2Adj : fin2ToFin1 ⊣ fin1ToFin2Top :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x _ ↦
        { toFun := fun _ ↦ homOfLE (Fin.le_last x)
          invFun := fun _ ↦ homOfLE (Fin.zero_le _)
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }

example :
    let hAdj : IsQuasicategoryLeftAdjoint (nerveMap fin2ToFin1) (nerveMap fin1ToFin2Top) :=
      isQuasicategoryLeftAdjoint_nerveMap fin2Adj
    let f := presheafGeometricMorphismOfAdjunction hAdj
    (∃ F : GeometricMorphism.{1, 2}
        (largeSheaves.{0} (printedPresheaves (nerve (Fin 2))) : SSet.{2})
        (largeSheaves.{0} (printedPresheaves (nerve (Fin 1))) : SSet.{2}),
      F.pushforward = largeDirectImage.{0} f ∧
      AreHomotopic
        (smallToLargeSheaves.{0} (printedPresheaves (nerve (Fin 1))) ≫ F.inverseImage)
        ((SSet.uliftFunctor.{2, 1}).map f.inverseImage ≫
          smallToLargeSheaves.{0} (printedPresheaves (nerve (Fin 2))))) ∧
    Nat.card ((nerve (Fin 2)) _⦋0⦌) ≠ Nat.card ((nerve (Fin 1)) _⦋0⦌) := by
  intro hAdj f
  refine ⟨exists_largeGeometricMorphism_of_adjunction hAdj, ?_⟩
  change Nat.card (ComposableArrows (Fin 2) 0) ≠ Nat.card (ComposableArrows (Fin 1) 0)
  rw [Nat.card_congr (nerveEquiv (C := Fin 2)), Nat.card_congr (nerveEquiv (C := Fin 1)),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-! ### Example 3: Negative contrast — constant empty presheaf excluded from `largeSheaves` -/

private theorem isFinal_iff_isLimitDiagram_empty {C : SSet.{2}} (x : C _⦋0⦌) :
    IsFinal C x ↔
      IsLimitDiagram (SSet.const x : simplicialLeftCone (⊥_ SSet.{2}) ⟶ C) := by
  let q : simplicialLeftCone (⊥_ SSet.{2}) ⟶ C := SSet.const x
  change IsFinal C x ↔ IsLimitDiagram q
  rw [isLimitDiagram_iff_isColimitDiagram_opposite q]
  have hI : Limits.IsInitial (⊥_ SSet.{2}).op := by
    let : SSet.opFunctor.{2}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    exact initialIsInitial.isInitialObj SSet.opFunctor
  let q' : simplicialJoin (⊥_ SSet.{2}).op (Δ[0] : SSet.{2}) ⟶ C.op := oppositeLimitConeDiagram q
  change IsFinal C x ↔ IsColimitDiagram q'
  rw [isColimitDiagram_iff_isInitial_of_isInitial hI]
  have hcone : SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{2}).op (Δ[0] : SSet.{2}) ≫ q') =
      opObjEquiv.symm x := by
    have hop : SSet.opFunctor.map (SSet.const x : simplicialLeftCone (⊥_ SSet.{2}) ⟶ C) =
        SSet.const (opObjEquiv.symm x) := by
      ext n s; rfl
    have hq' : q' = SSet.const (opObjEquiv.symm x) := by
      change (simplicialLeftConeOpIso (⊥_ SSet.{2})).inv ≫
          SSet.opFunctor.map (SSet.const x : simplicialLeftCone (⊥_ SSet.{2}) ⟶ C) = _
      rw [hop, SSet.comp_const]
      rfl
    exact (congrArg SSet.yonedaEquiv (by rw [hq', SSet.comp_const])).trans
      (SSet.yonedaEquiv_const _)
  rw [hcone]
  constructor
  · intro hx
    let he := (SSet.opFunctorCompOpFunctorIso.app C).symm
    have h : he.hom.app (op ⦋0⦌) x = opObjEquiv.symm (opObjEquiv.symm x) := rfl
    change IsFinal C.op.op (opObjEquiv.symm (opObjEquiv.symm x))
    rw [← h]
    exact hx.map_iso he
  · intro hx
    let he := SSet.opFunctorCompOpFunctorIso.app C
    have h : he.hom.app (op ⦋0⦌) (opObjEquiv.symm (opObjEquiv.symm x)) = x := rfl
    rw [← h]
    exact (show IsFinal C.op.op (opObjEquiv.symm (opObjEquiv.symm x)) from hx).map_iso he

example :
    let emptyKan : KanCat.{1} := KanCat.of ((SimplicialObject.const (Type 1)).obj PEmpty.{2})
    let emptyObj : spaces.{1} _⦋0⦌ := spaces.ofKan emptyKan
    let F_empty : (SSet.uliftFunctor.{2, 1}).obj (spaces.{0}).op ⟶ spaces.{1} :=
      SSet.const emptyObj
    ¬ HigherToposTheory.LargeUniverseToposSheaves.PreservesSmallLimits.{0} F_empty ∧
    SSet.functionSpaceVertexEquiv ((SSet.uliftFunctor.{2, 1}).obj (spaces.{0}).op)
      spaces.{1} F_empty ∉ (largeSheaves.{0} spaces.{0}).obj (op ⦋0⦌) := by
  intro emptyKan emptyObj F_empty
  have hNotPres : ¬ HigherToposTheory.LargeUniverseToposSheaves.PreservesSmallLimits.{0} F_empty := by
    intro hPres
    obtain ⟨y, hy⟩ := exists_isFinal_spaces_op.{0}
    have hyU : IsFinal ((SSet.uliftFunctor.{2, 1}).obj (spaces.{0}).op) (ULift.up y) :=
      isFinal_uliftFunctor hy
    have hLim : IsLimitDiagram
        (SSet.const (ULift.up y) :
          simplicialLeftCone (⊥_ SSet.{2}) ⟶ (SSet.uliftFunctor.{2, 1}).obj (spaces.{0}).op) :=
      (isFinal_iff_isLimitDiagram_empty
        (C := (SSet.uliftFunctor.{2, 1}).obj (spaces.{0}).op) (ULift.up y)).1 hyU
    have hSmallBot : FunctorToTypes.Small.{0} (⊥_ SSet.{2}) := by
      intro d
      let E : SSet.{2} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{3}
      have hEmpty : IsEmpty ((⊥_ SSet.{2}).obj d) :=
        ⟨fun x ↦ ((initial.to E).app d x).elim⟩
      exact Small.mk' (Equiv.equivPEmpty ((⊥_ SSet.{2}).obj d))
    have hLimImg : IsLimitDiagram
        (SSet.const emptyObj : simplicialLeftCone (⊥_ SSet.{2}) ⟶ spaces.{1}) := by
      have hComp : (SSet.const (ULift.up y) :
          simplicialLeftCone (⊥_ SSet.{2}) ⟶ (SSet.uliftFunctor.{2, 1}).obj (spaces.{0}).op) ≫
            F_empty = SSet.const emptyObj := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
      exact (congrArg IsLimitDiagram hComp).mp (@hPres (⊥_ SSet.{2}) hSmallBot _ hLim)
    have hFinalEmpty : IsFinal spaces.{1} emptyObj :=
      (isFinal_iff_isLimitDiagram_empty emptyObj).2 hLimImg
    obtain ⟨pt⟩ := nonempty_vertex_of_isFinal_spaces hFinalEmpty
    have hIso : (spaces.vertexEquiv emptyObj).obj _⦋0⦌ = PEmpty.{2} := by
      change (spaces.vertexEquiv (spaces.ofKan emptyKan)).obj _⦋0⦌ = PEmpty.{2}
      rw [spaces.vertexEquiv_ofKan]
      rfl
    exact (hIso ▸ pt).elim
  refine ⟨hNotPres, fun hMem ↦ hNotPres ?_⟩
  intro K _ q hq
  have h := (mem_largeSheaves_obj_zero spaces.{0} _).1 hMem q hq
  simpa only [presheafMap, Equiv.symm_apply_apply] using h

end
