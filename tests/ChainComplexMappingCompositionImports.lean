module

public import HigherToposTheory.Chapter4.ChainComplexMappingComposition

public section

namespace ChainComplexMappingCompositionImportsTest

open CategoryTheory Opposite
open HigherToposTheory.ChainComplexMappingGroups
open HigherToposTheory.ChainComplexMappingComposition
open scoped Simplicial

universe v u

def exportedDeclarations : List Lean.Name :=
  [ ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomToCochainHom
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomToCochain
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomToCochain_injective
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomToCochain_zero
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomToCochain_add
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomToCochain_neg
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomToCochain_sub
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomToCochain_zsmul
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHom_d_toCochainHom
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomToCochain_d
  , ``HigherToposTheory.ChainComplexMappingComposition.delta_truncatedHomToCochain_zero
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomOfHom
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomId
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomToCochain_ofHom
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMul
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomToCochain_mul
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMulCast
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMulCast_rfl
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomToCochain_mulCast
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMulCast_zero_left
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMulCast_zero_right
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMulCast_add_left
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMulCast_add_right
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMulCast_zsmul_left
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMulCast_zsmul_right
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMulCastHom
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMulHom
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMulCast_assoc
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMul_assoc
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMul_ofHom
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMul_id_right
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMulCast_id_left
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMulCast_id_right
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMulCast_ofHom_right_eq_precomp
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomMulCast_ofHom_left_eq_postcomp
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHom_d_mulCast_succ_succ
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHom_d_mulCast_succ_zero
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHom_d_mulCast_zero_succ
  , ``HigherToposTheory.ChainComplexMappingComposition.freeStdSimplex
  , ``HigherToposTheory.ChainComplexMappingComposition.freeStdSimplexMap
  , ``HigherToposTheory.ChainComplexMappingComposition.simplexGen
  , ``HigherToposTheory.ChainComplexMappingComposition.freeStdSimplex_map_simplexGen
  , ``HigherToposTheory.ChainComplexMappingComposition.freeStdSimplexMap_app_simplexGen
  , ``HigherToposTheory.ChainComplexMappingComposition.freeStdSimplex_obj_hom_ext
  , ``HigherToposTheory.ChainComplexMappingComposition.alternatingFace_d_simplexGen
  , ``HigherToposTheory.ChainComplexMappingComposition.freeStdSimplexLift
  , ``HigherToposTheory.ChainComplexMappingComposition.freeStdSimplexLift_app_simplexGen
  , ``HigherToposTheory.ChainComplexMappingComposition.freeStdSimplexHomEquiv
  , ``HigherToposTheory.ChainComplexMappingComposition.freeStdSimplexMap_comp_lift
  , ``HigherToposTheory.ChainComplexMappingComposition.freeStdSimplexLift_comp
  , ``HigherToposTheory.ChainComplexMappingComposition.simplexToNormalized
  , ``HigherToposTheory.ChainComplexMappingComposition.simplexNormalizedHomEquiv
  , ``HigherToposTheory.ChainComplexMappingComposition.simplexNormalizedHomEquiv_apply
  , ``HigherToposTheory.ChainComplexMappingComposition.simplexToNormalized_map
  , ``HigherToposTheory.ChainComplexMappingComposition.simplexToUnnormalized
  , ``HigherToposTheory.ChainComplexMappingComposition.degeneraciesVanish_simplexToUnnormalized
  , ``HigherToposTheory.ChainComplexMappingComposition.PInfty_comp_eq_self_of_degeneraciesVanish
  , ``HigherToposTheory.ChainComplexMappingComposition.simplexUnnormalizedChainMapEquiv
  , ``HigherToposTheory.ChainComplexMappingComposition.simplexToUnnormalized_map
  , ``HigherToposTheory.ChainComplexMappingComposition.simplexToUnnormalized_map_simplexGen
  , ``HigherToposTheory.ChainComplexMappingComposition.simplexToUnnormalized_Γ_map
  , ``HigherToposTheory.ChainComplexMappingComposition.factors_degen
  , ``HigherToposTheory.ChainComplexMappingComposition.simplexToUnnormalized_eq_zero_of_not_injective
  , ``HigherToposTheory.ChainComplexMappingComposition.simplexToUnnormalized_zero_simplexGen
  , ``HigherToposTheory.ChainComplexMappingComposition.oneReadout
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHomToCochain_simplexToUnnormalized_one
  , ``HigherToposTheory.ChainComplexMappingComposition.oneReadout_mooreBoundaryWitnessOfHomotopy
  , ``HigherToposTheory.ChainComplexMappingComposition.oneReadout_σ_zero
  , ``HigherToposTheory.ChainComplexMappingComposition.seg
  , ``HigherToposTheory.ChainComplexMappingComposition.seg_val
  , ``HigherToposTheory.ChainComplexMappingComposition.seg_comp
  , ``HigherToposTheory.ChainComplexMappingComposition.front
  , ``HigherToposTheory.ChainComplexMappingComposition.back
  , ``HigherToposTheory.ChainComplexMappingComposition.front_val
  , ``HigherToposTheory.ChainComplexMappingComposition.back_val
  , ``HigherToposTheory.ChainComplexMappingComposition.back_zero
  , ``HigherToposTheory.ChainComplexMappingComposition.front_last
  , ``HigherToposTheory.ChainComplexMappingComposition.CutPair
  , ``HigherToposTheory.ChainComplexMappingComposition.OuterCuts
  , ``HigherToposTheory.ChainComplexMappingComposition.InnerCuts
  , ``HigherToposTheory.ChainComplexMappingComposition.outerEquiv
  , ``HigherToposTheory.ChainComplexMappingComposition.innerEquiv
  , ``HigherToposTheory.ChainComplexMappingComposition.cutsEquiv
  , ``HigherToposTheory.ChainComplexMappingComposition.cuts_same
  , ``HigherToposTheory.ChainComplexMappingComposition.cut_sum_eq
  , ``HigherToposTheory.ChainComplexMappingComposition.cut_repeated
  , ``HigherToposTheory.ChainComplexMappingComposition.aw
  , ``HigherToposTheory.ChainComplexMappingComposition.aw_natural
  , ``HigherToposTheory.ChainComplexMappingComposition.aw_zero_of_repeat
  , ``HigherToposTheory.ChainComplexMappingComposition.delta_val
  , ``HigherToposTheory.ChainComplexMappingComposition.triple_segments
  , ``HigherToposTheory.ChainComplexMappingComposition.Pairing
  , ``HigherToposTheory.ChainComplexMappingComposition.firstTerm
  , ``HigherToposTheory.ChainComplexMappingComposition.secondTerm
  , ``HigherToposTheory.ChainComplexMappingComposition.faceTerm
  , ``HigherToposTheory.ChainComplexMappingComposition.firstTerm_before
  , ``HigherToposTheory.ChainComplexMappingComposition.secondTerm_after
  , ``HigherToposTheory.ChainComplexMappingComposition.overlap_cancel_group
  , ``HigherToposTheory.ChainComplexMappingComposition.boundary_cut_sum
  , ``HigherToposTheory.ChainComplexMappingComposition.boundary_all_cuts
  , ``HigherToposTheory.ChainComplexMappingComposition.frontBoundary
  , ``HigherToposTheory.ChainComplexMappingComposition.backBoundary
  , ``HigherToposTheory.ChainComplexMappingComposition.original_boundary_sum
  , ``HigherToposTheory.ChainComplexMappingComposition.boundary_chain_map
  , ``HigherToposTheory.ChainComplexMappingComposition.gradedSimplexPairing
  , ``HigherToposTheory.ChainComplexMappingComposition.gradedSimplexPairing_eq
  , ``HigherToposTheory.ChainComplexMappingComposition.awGen
  , ``HigherToposTheory.ChainComplexMappingComposition.awGen_eq_sum
  , ``HigherToposTheory.ChainComplexMappingComposition.truncatedHom_d_awGen
  , ``HigherToposTheory.ChainComplexMappingComposition.awChainMapHom
  , ``HigherToposTheory.ChainComplexMappingComposition.awChainMapHom_simplexGen
  , ``HigherToposTheory.ChainComplexMappingComposition.awChainMap
  , ``HigherToposTheory.ChainComplexMappingComposition.awChainMap_f_simplexGen
  , ``HigherToposTheory.ChainComplexMappingComposition.degeneraciesVanish_awChainMap
  , ``HigherToposTheory.ChainComplexMappingComposition.PInfty_comp_awChainMap
  , ``HigherToposTheory.ChainComplexMappingComposition.mappingSimplicialSetCompSimplex
  , ``HigherToposTheory.ChainComplexMappingComposition.simplexToUnnormalized_compSimplex
  , ``HigherToposTheory.ChainComplexMappingComposition.mappingSimplicialSetCompSimplex_map
  , ``HigherToposTheory.ChainComplexMappingComposition.sset_hom_ext
  , ``HigherToposTheory.ChainComplexMappingComposition.mappingSimplicialSetOuterComp
  , ``HigherToposTheory.ChainComplexMappingComposition.mappingSimplicialSetComp
  , ``HigherToposTheory.ChainComplexMappingComposition.braiding_comp_mappingSimplicialSetOuterComp
  , ``HigherToposTheory.ChainComplexMappingComposition.mappingSimplicialSetCompSimplex_assoc
  , ``HigherToposTheory.ChainComplexMappingComposition.vertexAddEquivHom_compSimplex
  , ``HigherToposTheory.ChainComplexMappingComposition.constSimplex
  , ``HigherToposTheory.ChainComplexMappingComposition.simplexToUnnormalized_constSimplex_zero
  , ``HigherToposTheory.ChainComplexMappingComposition.simplexToUnnormalized_constSimplex_succ
  , ``HigherToposTheory.ChainComplexMappingComposition.mappingSimplicialSetCompSimplex_const_left
  , ``HigherToposTheory.ChainComplexMappingComposition.mappingSimplicialSetCompSimplex_const_right
  , ``HigherToposTheory.ChainComplexMappingComposition.awGen_one_id
  , ``HigherToposTheory.ChainComplexMappingComposition.oneReadout_compSimplex
  , ``HigherToposTheory.ChainComplexMappingComposition.chainComplexSimplicialCategory
  , ``HigherToposTheory.ChainComplexMappingComposition.eHomWhiskerRight_eq_mappingSimplicialSetPrecomp
  , ``HigherToposTheory.ChainComplexMappingComposition.eHomWhiskerLeft_eq_mappingSimplicialSetPostcomp
  , ``HigherToposTheory.ChainComplexMappingComposition.chainComplexCoherentNerve
  , ``HigherToposTheory.ChainComplexMappingComposition.quasicategory_chainComplexCoherentNerve
  , ``HigherToposTheory.ChainComplexMappingComposition.BoundedFiniteFreeChainComplex.category
  , ``HigherToposTheory.ChainComplexMappingComposition.BoundedFiniteFreeChainComplex.mappingSSetOuterComp
  , ``HigherToposTheory.ChainComplexMappingComposition.BoundedFiniteFreeChainComplex.mappingSSetComp
  , ``HigherToposTheory.ChainComplexMappingComposition.BoundedFiniteFreeChainComplex.simplicialCategory
  , ``HigherToposTheory.ChainComplexMappingComposition.BoundedFiniteFreeChainComplex.kanComplex_enrichedHom
  , ``HigherToposTheory.ChainComplexMappingComposition.BoundedFiniteFreeChainComplex.coherentNerve
  , ``HigherToposTheory.ChainComplexMappingComposition.BoundedFiniteFreeChainComplex.quasicategory_coherentNerve
  ]

/-- Multi-step derivation 1: enriched right-whiskering by `f : C' ⟶ C` and enriched
left-whiskering by `g : D ⟶ D'` on `mappingSimplicialSet C D` commute via strict
Alexander–Whitney associativity and evaluate on every `n`-simplex `x` to the triple AW composition
`mappingSimplicialSetCompSimplex (constSimplex g n)
  (mappingSimplicialSetCompSimplex x (constSimplex f n))`. -/
theorem enrichedWhisker_comm_and_triple_aw
    {V : Type u} [Category.{v} V] [Preadditive V]
    {C' C D D' : ChainComplex V ℤ} (f : C' ⟶ C) (g : D ⟶ D') :
    (@eHomWhiskerRight SSet.{v} _ _ (ChainComplex V ℤ) _
        (chainComplexSimplicialCategory V) _ _ f D ≫
      @eHomWhiskerLeft SSet.{v} _ _ (ChainComplex V ℤ) _
        (chainComplexSimplicialCategory V) C' D D' g =
    @eHomWhiskerLeft SSet.{v} _ _ (ChainComplex V ℤ) _
        (chainComplexSimplicialCategory V) C D D' g ≫
      @eHomWhiskerRight SSet.{v} _ _ (ChainComplex V ℤ) _
        (chainComplexSimplicialCategory V) _ _ f D') ∧
    ∀ (n : ℕ) (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)),
      ((mappingSimplicialSetPrecomp f D ≫ mappingSimplicialSetPostcomp C' g).app (op ⦋n⦌)) x =
        mappingSimplicialSetCompSimplex (constSimplex g n)
          (mappingSimplicialSetCompSimplex x (constSimplex f n)) := by
  rw [eHomWhiskerRight_eq_mappingSimplicialSetPrecomp,
    eHomWhiskerLeft_eq_mappingSimplicialSetPostcomp,
    eHomWhiskerLeft_eq_mappingSimplicialSetPostcomp,
    eHomWhiskerRight_eq_mappingSimplicialSetPrecomp]
  refine ⟨?_, fun n x ↦ ?_⟩
  · refine sset_hom_ext fun Δ x ↦ ?_
    change ((mappingSimplicialPostcomp C' g).app Δ).hom
        (((mappingSimplicialPrecomp f D).app Δ).hom x) =
      ((mappingSimplicialPrecomp f D').app Δ).hom
        (((mappingSimplicialPostcomp C g).app Δ).hom x)
    rw [← mappingSimplicialSetCompSimplex_const_right (n := Δ.unop.len) f D x,
      ← mappingSimplicialSetCompSimplex_const_left (n := Δ.unop.len) C' g,
      ← mappingSimplicialSetCompSimplex_const_left (n := Δ.unop.len) C g x,
      ← mappingSimplicialSetCompSimplex_const_right (n := Δ.unop.len) f D']
    exact (mappingSimplicialSetCompSimplex_assoc (constSimplex g Δ.unop.len) x
      (constSimplex f Δ.unop.len)).symm
  · change ((mappingSimplicialPostcomp C' g).app (op ⦋n⦌)).hom
        (((mappingSimplicialPrecomp f D).app (op ⦋n⦌)).hom x) = _
    rw [← mappingSimplicialSetCompSimplex_const_right f D x,
      ← mappingSimplicialSetCompSimplex_const_left C' g]

/-- Multi-step derivation 2: composing two Moore `1`-simplices attached to nullhomotopies
`hy : Homotopy g 0` and `hx : Homotopy f 0` produces a `1`-simplex in `A(C, E)_1` with
`δ_1 = 0`, `δ_0` corresponding under `vertexAddEquivHom` to `f ≫ g`, and degree-`(-1)` cochain
readout `(Cochain.ofHom (negToCochainMap f)).comp (Cochain.ofHomotopy (negToCochainHomotopy hy))`. -/
theorem compSimplex_of_nullHomotopies_faces_and_oneReadout
    {V : Type u} [Category.{v} V] [Preadditive V]
    {C D E : ChainComplex V ℤ} {f : C ⟶ D} {g : D ⟶ E}
    (hy : Homotopy g 0) (hx : Homotopy f 0) :
    let y : (mappingSimplicialAbelianGroup D E).obj (op ⦋1⦌) :=
      ((AlgebraicTopology.inclusionOfMooreComplexMap
        (mappingSimplicialAbelianGroup D E)).f 1).hom (mooreBoundaryWitnessOfHomotopy hy)
    let x : (mappingSimplicialAbelianGroup C D).obj (op ⦋1⦌) :=
      ((AlgebraicTopology.inclusionOfMooreComplexMap
        (mappingSimplicialAbelianGroup C D)).f 1).hom (mooreBoundaryWitnessOfHomotopy hx)
    ((mappingSimplicialAbelianGroup C E).δ (1 : Fin 2)).hom
        (mappingSimplicialSetCompSimplex y x) = 0 ∧
      vertexAddEquivHom C E
        (((mappingSimplicialAbelianGroup C E).δ (0 : Fin 2)).hom
          (mappingSimplicialSetCompSimplex y x)) = f ≫ g ∧
      (oneReadout C E).hom (mappingSimplicialSetCompSimplex y x) =
        (CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap f)).comp
          (CochainComplex.HomComplex.Cochain.ofHomotopy (negToCochainHomotopy hy))
          (zero_add (-1)) := by
  intro y x
  have hyδ1 : ((mappingSimplicialAbelianGroup D E).δ (1 : Fin 2)).hom y = 0 :=
    congrArg (fun φ ↦ φ.hom (mooreBoundaryWitnessOfHomotopy hy))
      (AlgebraicTopology.DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap
        (X := mappingSimplicialAbelianGroup D E) 0 (0 : Fin 1) (le_refl 1))
  have hxδ1 : ((mappingSimplicialAbelianGroup C D).δ (1 : Fin 2)).hom x = 0 :=
    congrArg (fun φ ↦ φ.hom (mooreBoundaryWitnessOfHomotopy hx))
      (AlgebraicTopology.DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap
        (X := mappingSimplicialAbelianGroup C D) 0 (0 : Fin 1) (le_refl 1))
  have hyδ0 :
      vertexAddEquivHom D E (((mappingSimplicialAbelianGroup D E).δ (0 : Fin 2)).hom y) = g := by
    have h0 := ConcreteCategory.congr_hom
      (mooreBoundaryToVertices_eq_δ₀ D E).symm (mooreBoundaryWitnessOfHomotopy hy)
    change ((mappingSimplicialAbelianGroup D E).δ (0 : Fin 2)).hom y =
      (mooreBoundaryToVertices D E).hom (mooreBoundaryWitnessOfHomotopy hy) at h0
    rw [h0, mooreBoundaryToVertices_witnessOfHomotopy hy, map_zero, sub_zero,
      AddEquiv.apply_symm_apply]
  have hxδ0 :
      vertexAddEquivHom C D (((mappingSimplicialAbelianGroup C D).δ (0 : Fin 2)).hom x) = f := by
    have h0 := ConcreteCategory.congr_hom
      (mooreBoundaryToVertices_eq_δ₀ C D).symm (mooreBoundaryWitnessOfHomotopy hx)
    change ((mappingSimplicialAbelianGroup C D).δ (0 : Fin 2)).hom x =
      (mooreBoundaryToVertices C D).hom (mooreBoundaryWitnessOfHomotopy hx) at h0
    rw [h0, mooreBoundaryToVertices_witnessOfHomotopy hx, map_zero, sub_zero,
      AddEquiv.apply_symm_apply]
  refine ⟨?_, ?_, ?_⟩
  · apply (vertexAddEquivHom C E).injective
    rw [map_zero]
    change vertexAddEquivHom C E
      (((mappingSimplicialAbelianGroup C E).map (SimplexCategory.δ (1 : Fin 2)).op).hom
        (mappingSimplicialSetCompSimplex y x)) = 0
    rw [mappingSimplicialSetCompSimplex_map]
    change vertexAddEquivHom C E
      (mappingSimplicialSetCompSimplex
        (((mappingSimplicialAbelianGroup D E).δ (1 : Fin 2)).hom y)
        (((mappingSimplicialAbelianGroup C D).δ (1 : Fin 2)).hom x)) = 0
    rw [vertexAddEquivHom_compSimplex, hyδ1, hxδ1, map_zero, map_zero, Limits.zero_comp]
  · change vertexAddEquivHom C E
      (((mappingSimplicialAbelianGroup C E).map (SimplexCategory.δ (0 : Fin 2)).op).hom
        (mappingSimplicialSetCompSimplex y x)) = f ≫ g
    rw [mappingSimplicialSetCompSimplex_map]
    change vertexAddEquivHom C E
      (mappingSimplicialSetCompSimplex
        (((mappingSimplicialAbelianGroup D E).δ (0 : Fin 2)).hom y)
        (((mappingSimplicialAbelianGroup C D).δ (0 : Fin 2)).hom x)) = f ≫ g
    rw [vertexAddEquivHom_compSimplex, hxδ0, hyδ0]
  · have hFirst :
        ((oneReadout C D).hom x).comp
          (CochainComplex.HomComplex.Cochain.ofHom
            (negToCochainMap
              (vertexAddEquivHom D E
                (((mappingSimplicialAbelianGroup D E).δ (1 : Fin 2)).hom y))))
          (add_zero (-1)) = 0 := by
      rw [hyδ1, map_zero, negToCochainMap_zero,
        CochainComplex.HomComplex.Cochain.ofHom_zero,
        CochainComplex.HomComplex.Cochain.comp_zero]
    have hSecond :
        (CochainComplex.HomComplex.Cochain.ofHom
            (negToCochainMap
              (vertexAddEquivHom C D
                (((mappingSimplicialAbelianGroup C D).δ (0 : Fin 2)).hom x)))).comp
          ((oneReadout D E).hom y) (zero_add (-1)) =
        (CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap f)).comp
          (CochainComplex.HomComplex.Cochain.ofHomotopy (negToCochainHomotopy hy))
          (zero_add (-1)) := by
      rw [hxδ0]
      exact congrArg
        (fun c ↦ (CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap f)).comp c
          (zero_add (-1)))
        (oneReadout_mooreBoundaryWitnessOfHomotopy hy)
    exact (oneReadout_compSimplex y x).trans
      ((congrArg₂ (· + ·) hFirst hSecond).trans (zero_add _))

end ChainComplexMappingCompositionImportsTest
