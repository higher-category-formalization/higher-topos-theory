module

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.NegOneTopos
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.SheafLimits

/-!
# Examples and sharpness witnesses for HTT Proposition 6.3.4.1

1. **Positive witness 1 (`spaces.{0}` itself).**
   Both `funInverseImages.{0, 1} spaces.{0} spaces.{0}` and
   `funGeometricMorphisms.{0, 1} spaces.{0} spaces.{0}` are nonempty contractible Kan complexes,
   every inverse image or direct image endofunctor of `spaces.{0}` is homotopic to `𝟙 spaces.{0}`,
   `spacesRTopVertex.{0}` is final in `ProperGeometricMorphisms.rTop.{0}`, and
   `spacesLTopVertex.{0}` is initial in `LTop.{0}`.

2. **Positive witness 2 (the non-trivial arrow presheaf ∞-topos `𝒫(Δ[1])`).**
   For the walking-arrow ∞-category `Δ[1] : SSet.{0}`, `printedPresheaves Δ[1]` is an ∞-topos
   admitting non-isomorphic subterminal objects, yet both
   `funInverseImages.{0, 1} spaces.{0} (printedPresheaves Δ[1])` and
   `funGeometricMorphisms.{0, 1} (printedPresheaves Δ[1]) spaces.{0}` are contractible Kan complexes,
   and evaluation at the one-point space gives a homotopy equivalence onto the full subcategory of
   final presheaves on `Δ[1]`.

3. **Sharpness 1 (the inclusion `RTop ↪ Cat̂_∞` does not preserve final objects).**
   As noted immediately before HTT Proposition 6.3.4.1 (printed p. 610), `spaces.{0}` is final in
   `ProperGeometricMorphisms.rTop.{0}`, yet its image in `largeCatInfinity.{0}` is *not* final:
   the constant functors `(Δ[0] : SSet.{1}) ⟶ spaces.{0}` at the empty space `∅` and at the
   one-point space `*` represent two distinct morphisms `Δ[0] ⟶ spaces.{0}` in
   `(largeCatInfinity.{0}).HomotopyCategory`. Conversely, the degenerate ∞-topos `Δ[0] ≃ 𝒫(∅)`
   (which is also a `(-1)`-topos) is final in `largeCatInfinity.{0}` yet *not* final in
   `ProperGeometricMorphisms.rTop.{0}`, because `Fun_*(spaces.{0}, Δ[0])` has no vertices at all.

4. **Sharpness 2 (dropping `PreservesSmallColimits` or `IsLeftExact` breaks contractibility).**
   On `spaces.{0}`:
   * The constant functor at `onePointSpace` is left exact (`IsLeftExact`), yet not homotopic to
     `𝟙 spaces.{0}`, so `Fun^lex(𝒮, 𝒮)` is not contractible without `PreservesSmallColimits`.
   * The constant functor at `emptySpace` is not left exact (`¬ IsLeftExact`), so `Fun(𝒮, 𝒮)` is
     not contractible without the inverse-image hypotheses.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial HasSimplicialHomotopyInverse exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

namespace HigherToposTheoryExamples.FinalInfinityTopos

noncomputable section

/-! ### 1. Positive witness: `spaces.{0}` -/

example :
    (funInverseImages.{0, 1} spaces.{0} spaces.{0} : SSet.{1}).KanComplex ∧
    trivialKanFibrations
      (terminal.from (funInverseImages.{0, 1} spaces.{0} spaces.{0} : SSet.{1})) ∧
    (funGeometricMorphisms.{0, 1} spaces.{0} spaces.{0} : SSet.{1}).KanComplex ∧
    trivialKanFibrations
      (terminal.from (funGeometricMorphisms.{0, 1} spaces.{0} spaces.{0} : SSet.{1})) ∧
    (∀ f : spaces.{0} ⟶ spaces.{0}, IsInverseImageFunctor f → AreHomotopic f (𝟙 spaces.{0})) ∧
    IsFinal (ProperGeometricMorphisms.rTop.{0} : SSet.{2}) spacesRTopVertex.{0} ∧
    IsInitial (LTop.{0} : SSet.{2}) spacesLTopVertex.{0} := by
  have hS := isInfinityTopos_spaces.{0}
  have hIdInv : IsInverseImageFunctor (𝟙 spaces.{0}) :=
    ⟨fun {_} _ q hq ↦ (congrArg IsColimitDiagram (Category.comp_id q)).mpr hq,
      isLeftExact_of_isIso (𝟙 spaces.{0})⟩
  exact ⟨hS.kanComplex_funInverseImages_spaces,
    hS.trivialKanFibrations_terminal_from_funInverseImages_spaces,
    hS.kanComplex_funGeometricMorphisms_spaces,
    hS.trivialKanFibrations_terminal_from_funGeometricMorphisms_spaces,
    fun f hf ↦ hS.areHomotopic_of_isInverseImageFunctor_from_spaces hf hIdInv,
    isFinal_spaces_rTop.{0},
    isInitial_spaces_LTop.{0}⟩

/-! ### 2. Positive witness: the arrow presheaf ∞-topos `𝒫(Δ[1])` -/

private abbrev arrowPresheaves : SSet.{1} := printedPresheaves (Δ[1] : SSet.{0})

private theorem isInfinityTopos_arrowPresheaves : IsInfinityTopos.{0, 1} arrowPresheaves := by
  have : (Δ[1] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 1
  exact isInfinityTopos_of_iso_presheaves (Iso.refl arrowPresheaves)

example :
    Nonempty (GeometricMorphism.{0, 1} arrowPresheaves spaces.{0}) ∧
    (funInverseImages.{0, 1} spaces.{0} arrowPresheaves : SSet.{1}).KanComplex ∧
    trivialKanFibrations
      (terminal.from (funInverseImages.{0, 1} spaces.{0} arrowPresheaves : SSet.{1})) ∧
    (funGeometricMorphisms.{0, 1} arrowPresheaves spaces.{0} : SSet.{1}).KanComplex ∧
    trivialKanFibrations
      (terminal.from (funGeometricMorphisms.{0, 1} arrowPresheaves spaces.{0} : SSet.{1})) ∧
    HasSimplicialHomotopyInverse
      (funInverseImagesToFinalObjects isInfinityTopos_arrowPresheaves) := by
  have hP := isInfinityTopos_arrowPresheaves
  exact ⟨hP.nonempty_geometricMorphism_to_spaces,
    hP.kanComplex_funInverseImages_spaces,
    hP.trivialKanFibrations_terminal_from_funInverseImages_spaces,
    hP.kanComplex_funGeometricMorphisms_spaces,
    hP.trivialKanFibrations_terminal_from_funGeometricMorphisms_spaces,
    hasSimplicialHomotopyInverse_funInverseImagesToFinalObjects hP⟩

/-! ### 3. Sharpness: `RTop ↪ Cat̂_∞` does not preserve final objects -/

private abbrev emptyObj : spaces.{0} _⦋0⦌ := spaces.ofKan presheaves.emptySpace.{0}

private abbrev pointObj : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace.{0}

private theorem const_app_zero' {A B : SSet.{1}} (b : B _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const b : A ⟶ B).app (op ⦋0⦌) a = b := by
  change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
  rw [hid, op_id, B.map_id]
  rfl

private theorem nonempty_iso_app_of_areHomotopic {A B : SSet.{1}} {f g : A ⟶ B}
    (h : AreHomotopic f g) (a : A _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk (g.app (op ⦋0⦌) a)) := by
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  obtain ⟨e⟩ := h
  exact ⟨eqToIso (evalAtVertex_app_functionSpaceVertexEquiv f a ▸
      mapHomotopyCategory_obj_mk (evalAtVertex a B) (functionSpaceVertexEquiv A B f)).symm ≪≫
    (mapHomotopyCategory (evalAtVertex a B)).mapIso e ≪≫
    eqToIso (evalAtVertex_app_functionSpaceVertexEquiv g a ▸
      mapHomotopyCategory_obj_mk (evalAtVertex a B) (functionSpaceVertexEquiv A B g))⟩

private theorem not_isFinal_emptyObj : ¬ IsFinal spaces.{0} emptyObj := by
  intro hfin
  obtain ⟨x⟩ := nonempty_vertex_of_isFinal_spaces hfin
  rw [spaces.vertexEquiv_ofKan] at x
  exact PEmpty.elim x

private theorem not_nonempty_edge_from_final_to_empty {y : spaces.{0} _⦋0⦌}
    (hy : IsFinal spaces.{0} y) (e : SSet.Edge y emptyObj) : False := by
  obtain ⟨e₀, h₁, h₀⟩ := hy.exists_hom pointObj
  let ePtY : SSet.Edge pointObj y := SSet.Edge.mk e₀ h₁ h₀
  obtain ⟨x⟩ := (nonempty_edge_onePointSpace_iff emptyObj).1 ⟨ePtY.comp e⟩
  rw [spaces.vertexEquiv_ofKan] at x
  exact PEmpty.elim x

private theorem not_nonempty_iso_emptyObj_pointObj :
    ¬ Nonempty (HomotopyCategory.mk emptyObj ≅ HomotopyCategory.mk pointObj) := by
  intro hIso
  exact not_isFinal_emptyObj (isFinal_of_nonempty_iso isFinal_onePointSpace.{0} ⟨hIso.some.symm⟩)

private theorem isInfinityTopos_stdSimplex_zero : IsInfinityTopos.{0, 1} (Δ[0] : SSet.{1}) := by
  let E : SSet.{0} := (⊥ : (Δ[0] : SSet.{0}).Subcomplex).toSSet
  have : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
  have : E.Quasicategory :=
    have : InnerFibration (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι :=
      (innerFibration_iff _).2 fun _ _ _ ⟨i, _, _⟩ ↦ ⟨fun {a _} _ ↦ by
        exfalso
        exact False.elim (a.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 0, by
          rw [horn_obj_zero]; trivial⟩).2⟩
    quasicategory_of_innerFibration (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι
  have : (Δ[0] : SSet.{1}).Quasicategory := quasicategory_stdSimplex 0
  let hInitLE : Limits.IsInitial ((SSet.uliftFunctor.{1, 0}).obj E.op) :=
    Limits.IsInitial.ofUniqueHom
      (fun _ ↦
        { app := fun _ ↦ ↾fun x ↦ False.elim (SSet.opObjEquiv x.down).2
          naturality := fun _ _ _ ↦ by ext x; exact False.elim (SSet.opObjEquiv x.down).2 })
      (fun _ _ ↦ by ext _ x; exact False.elim (SSet.opObjEquiv x.down).2)
  let hTermPE : IsTerminal (printedPresheaves E) :=
    IsTerminal.ofUniqueHom
      (fun Y ↦ curry (CartesianMonoidalCategory.fst _ Y ≫ hInitLE.to spaces.{0}))
      (fun Y _ ↦ uncurry_injective
        ((hInitLE.isInitialObj (MonoidalCategory.tensorRight Y)).hom_ext _ _))
  exact isInfinityTopos_of_iso_presheaves (hTermPE.uniqueUpToIso stdSimplex.isTerminalObj₀)

private theorem not_geometricMorphism_spaces_to_point
    (φ : GeometricMorphism.{0, 1} spaces.{0} (Δ[0] : SSet.{1})) : False := by
  have hFin0 : IsFinal (Δ[0] : SSet.{1}) (stdSimplex.obj₀Equiv.symm 0) :=
    fun n _ _ ↦ ⟨stdSimplex.isTerminalObj₀.from Δ[n + 1], stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hFinImg : IsFinal spaces.{0} (φ.inverseImage.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
    φ.leftExact.isFinal_image hFin0
  obtain ⟨adjHo⟩ := φ.adjunction.nonempty_adjunction
  have h0 : HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0) =
      (mapHomotopyCategory φ.pushforward).obj (HomotopyCategory.mk emptyObj) := by
    rw [mapHomotopyCategory_obj_mk]
    exact congrArg HomotopyCategory.mk
      (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom
    ((adjHo.homEquiv (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0))
      (HomotopyCategory.mk emptyObj)).symm (eqToHom h0))
  exact not_nonempty_edge_from_final_to_empty hFinImg e

/-- `spaces.{0}` is final in `rTop.{0}` yet *not* final in `largeCatInfinity.{0}`, while `Δ[0]` lies
in `rTop.{0}` (and is a `(-1)`-topos) yet has no geometric morphisms from `spaces.{0}` and is
therefore *not* final in `rTop.{0}`. -/
example :
    IsFinal (ProperGeometricMorphisms.rTop.{0} : SSet.{2}) spacesRTopVertex.{0} ∧
    ¬ IsFinal (largeCatInfinity.{0})
        (ProperGeometricMorphisms.rTop.{0}.ι.app (op ⦋0⦌) spacesRTopVertex.{0}) ∧
    IsNegOneTopos.{0, 1} (Δ[0] : SSet.{1}) ∧
    ¬ Nonempty (GeometricMorphism.{0, 1} spaces.{0} (Δ[0] : SSet.{1})) ∧
    ¬ IsFinal (ProperGeometricMorphisms.rTop.{0} : SSet.{2})
        (ProperGeometricMorphisms.toposVertex isInfinityTopos_stdSimplex_zero) := by
  refine ⟨isFinal_spaces_rTop.{0}, ?_, isNegOneTopos_stdSimplex_zero.{0, 1},
    fun ⟨φ⟩ ↦ not_geometricMorphism_spaces_to_point φ, ?_⟩
  · intro hFinCat
    let C₀ : SmallQuasicategory.{1} := ⟨(Δ[0] : SSet.{1}), quasicategory_stdSimplex 0⟩
    let S₁ : SmallQuasicategory.{1} :=
      ProperGeometricMorphisms.toSmallQuasicategory isInfinityTopos_spaces.{0}
    let vC₀ : (largeCatInfinity.{0}) _⦋0⦌ := catInfinity.vertexEquiv.{1}.symm C₀
    let vS : (largeCatInfinity.{0}) _⦋0⦌ := catInfinity.vertexEquiv.{1}.symm S₁
    have hvS : ProperGeometricMorphisms.rTop.{0}.ι.app (op ⦋0⦌) spacesRTopVertex.{0} = vS := rfl
    rw [hvS] at hFinCat
    obtain ⟨hTermS⟩ := ((SimplicialMap.isHFinal_iff_isFinal vS).2 hFinCat).isTerminal_homotopyCategory
    let fEmpty : C₀.1 ⟶ S₁.1 := SSet.const emptyObj
    let fPoint : C₀.1 ⟶ S₁.1 := SSet.const pointObj
    let ce₁ := (catInfinity.edgeEquiv.{1} C₀ S₁).symm fEmpty
    let ce₂ := (catInfinity.edgeEquiv.{1} C₀ S₁).symm fPoint
    have hHomF : AreHomotopic (catInfinity.edgeEquiv.{1} C₀ S₁ ce₁)
        (catInfinity.edgeEquiv.{1} C₀ S₁ ce₂) :=
      areHomotopic_of_catInfinity_homMk_eq (e₁ := ce₁) (e₂ := ce₂) (hTermS.hom_ext _ _)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hHomF
    obtain ⟨isoPt⟩ := nonempty_iso_app_of_areHomotopic hHomF (stdSimplex.obj₀Equiv.symm 0)
    have hAppE : fEmpty.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = emptyObj :=
      const_app_zero' emptyObj _
    have hAppP : fPoint.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = pointObj :=
      const_app_zero' pointObj _
    rw [hAppE, hAppP] at isoPt
    exact not_nonempty_iso_emptyObj_pointObj ⟨isoPt⟩
  · intro hFinR
    let vPt := ProperGeometricMorphisms.toposVertex isInfinityTopos_stdSimplex_zero
    obtain ⟨hTermR⟩ :=
      ((SimplicialMap.isHFinal_iff_isFinal vPt).2 hFinR).isTerminal_homotopyCategory
    obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom
      (hTermR.from (HomotopyCategory.mk spacesRTopVertex.{0}))
    obtain ⟨φ, _⟩ := ProperGeometricMorphisms.isGeometricMorphismEdge_of_mem_rTop e.edge
    have hsrc : ProperGeometricMorphisms.vertexCarrier ((largeCatInfinity.{0}).δ 1 e.edge.1) =
        spaces.{0} := by
      have h1 : (largeCatInfinity.{0}).δ 1 e.edge.1 = spacesRTopVertex.{0}.1 :=
        congrArg Subtype.val e.src_eq
      rw [h1]
      exact congrArg Subtype.val (Equiv.apply_symm_apply catInfinity.vertexEquiv.{1} _)
    have htgt : ProperGeometricMorphisms.vertexCarrier ((largeCatInfinity.{0}).δ 0 e.edge.1) =
        (Δ[0] : SSet.{1}) := by
      have h0 : (largeCatInfinity.{0}).δ 0 e.edge.1 = vPt.1 :=
        congrArg Subtype.val e.tgt_eq
      rw [h0]
      exact congrArg Subtype.val (Equiv.apply_symm_apply catInfinity.vertexEquiv.{1} _)
    have : (Δ[0] : SSet.{1}).Quasicategory := quasicategory_stdSimplex 0
    obtain ⟨φL, _, -, -⟩ := exists_geometricMorphism_of_equivalence
      isInfinityTopos_spaces.{0} φ.sourceTopos
      (SSet.categoricalEquivalences.of_isIso (eqToHom hsrc.symm))
    obtain ⟨φR, _, -, -⟩ := exists_geometricMorphism_of_equivalence
      φ.targetTopos isInfinityTopos_stdSimplex_zero
      (SSet.categoricalEquivalences.of_isIso (eqToHom htgt))
    exact not_geometricMorphism_spaces_to_point ((φL.comp φ).comp φR)

/-! ### 4. Sharpness: dropping `PreservesSmallColimits` or `IsLeftExact` on `Fun(𝒮, 𝒮)` -/

example :
    IsLeftExact (SSet.const pointObj : spaces.{0} ⟶ spaces.{0}) ∧
    ¬ AreHomotopic (SSet.const pointObj : spaces.{0} ⟶ spaces.{0}) (𝟙 spaces.{0}) ∧
    ¬ IsLeftExact (SSet.const emptyObj : spaces.{0} ⟶ spaces.{0}) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (isLeftExact_iff_preservesFiniteLimitDiagrams admitsFiniteColimits_op_spaces _).2
      fun _ _ q _ ↦ ?_
    refine isLimitDiagram_of_forall_isFinal (q ≫ SSet.const pointObj) fun z ↦ ?_
    change IsFinal spaces.{0}
      ((SSet.const pointObj : spaces.{0} ⟶ spaces.{0}).app (op ⦋0⦌) (q.app (op ⦋0⦌) z))
    rw [const_app_zero']
    exact isFinal_onePointSpace.{0}
  · intro hHom
    obtain ⟨iso⟩ := nonempty_iso_app_of_areHomotopic hHom emptyObj
    rw [const_app_zero'] at iso
    exact not_nonempty_iso_emptyObj_pointObj ⟨iso.symm⟩
  · intro hLex
    have hFin : IsFinal spaces.{0}
        ((SSet.const emptyObj : spaces.{0} ⟶ spaces.{0}).app (op ⦋0⦌) pointObj) :=
      hLex.isFinal_image isFinal_onePointSpace.{0}
    rw [const_app_zero'] at hFin
    exact not_isFinal_emptyObj hFin

end

end HigherToposTheoryExamples.FinalInfinityTopos
