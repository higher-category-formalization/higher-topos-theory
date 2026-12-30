module

import HigherToposTheory.Chapter2.RepresentedCorrespondenceVariance

/-!
# Examples: variance reversal for represented correspondences (§2.3.1, p. 98)

Exercises both the ordinary represented-correspondence variance reversal and the
higher `∞`-categorical full-mapping-space receiver of
`HigherToposTheory.Chapter2.RepresentedCorrespondenceVariance`:

1. **Ordinary moving functors (`Fin 2 ⥤ Fin 2`)**: `const 0 ⟶ 𝟙 (Fin 2)` reverses
   to a correspondence morphism `M_{id} ⟶ M_{const 0}` acting by precomposition
   and induces a contravariant collage functor over `[1]`.
2. **Ordinary non-identity adjunction (`Δ⁰ ↔ Δ¹` as `Discrete Unit ⥤ Fin 2`)**:
   `ordinaryWitnessF₀ ⊣ terminalFunctor`, verifying `representedIso_iff_adjunction`
   and `ordinaryMate_corresponds_to_leftRepresented` on a genuine non-identity
   adjunction pair.
3. **Ordinary negative controls (`Discrete Unit → Fin 2`)**:
   `ordinaryWitness_no_covariant_map`, `ordinaryWitness_no_covariant_functor`,
   `ordinaryWitness_no_covariant_collage_functor`, and
   `ordinaryWitness_source_core_not_full`.
4. **Higher `∞`-categorical full-mapping-space receiver (`Δ[0]` and `Δ[1]`)**:
   - full faithfulness of `inftyLeftRepresented` and `inftyRightRepresented` on
     non-discrete `Δ[1]`,
   - exact evaluated reversal `inftyLeftRepresentedRow_comp_evalAtVertex`,
   - replete essential image characterization `mem_essentialImage_inftyLeftRepresented_iff`
     and `mem_essentialImage_inftyRightRepresented_iff`,
   - column-presentation adjunction equivalence
     `columnRepresented_areHomotopic_iff_isQuasicategoryLeftAdjoint` on
     `𝟙 Δ[1] ⊣ 𝟙 Δ[1]`,
   - fixed-vertex row/column comparison `areHomotopic_row_eval_column_eval`,
   - concrete non-invertible higher witness (`inftyWitnessAlpha_not_isIso`,
     `inftyWitnessReversedEdge_not_isIso`, `inftyWitness_no_covariant_edge`,
     `inftyWitness_no_covariant_functor`).
-/

open CategoryTheory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.OrdinaryCorrespondence
open HigherToposTheory.RepresentedCorrespondenceVariance
open scoped Simplicial

namespace HigherToposTheory.Examples.RepresentedCorrespondenceVariance

/-! ### 1. Ordinary moving functors and collage contravariance on `Fin 2 ⥤ Fin 2` -/

private def constZero : Fin 2 ⥤ Fin 2 := (Functor.const (Fin 2)).obj 0

private def constZeroToId : constZero ⟶ 𝟭 (Fin 2) where
  app i := homOfLE (Fin.zero_le i)
  naturality _ _ _ := Subsingleton.elim _ _

-- Precomposition reversal on `(x = 1, y = 1)` sends `𝟙 1 : (𝟭 _).obj 1 ⟶ 1`
-- to `0 ⟶ 1 : constZero.obj 1 ⟶ 1`.
example :
    (((leftRepresentedFunctor (Fin 2) (Fin 2)).map constZeroToId.op).app (op (1 : Fin 2), (1 : Fin 2)))
      (𝟙 (1 : Fin 2)) = homOfLE (show (0 : Fin 2) ≤ 1 by decide) := by
  rw [leftRepresentedFunctor_map_app]
  change (constZeroToId.app (1 : Fin 2) ≫ 𝟙 (1 : Fin 2)) = homOfLE (show (0 : Fin 2) ≤ 1 by decide)
  exact Subsingleton.elim _ _

-- The induced collage functor goes in the opposite direction and commutes strictly over `[1]`.
example :
    collageMapOfNatTrans constZeroToId ⋙
        projection ((leftRepresentedFunctor (Fin 2) (Fin 2)).obj (op constZero)) =
      projection ((leftRepresentedFunctor (Fin 2) (Fin 2)).obj (op (𝟭 (Fin 2)))) :=
  collageMapOfNatTrans_projection constZeroToId

/-! ### 2. Ordinary non-identity adjunction and mate reversal -/

private def toOne : Fin 2 ⥤ OrdinaryWitnessSource :=
  (Functor.const (Fin 2)).obj (Discrete.mk ())

private def adjZeroToOne : ordinaryWitnessF₀ ⊣ toOne :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun x y =>
      { toFun := fun _ => eqToHom (Subsingleton.elim x (toOne.obj y))
        invFun := fun _ => homOfLE (Fin.zero_le y)
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _ }
    homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
    homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _
  }

example :
    Nonempty ((leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₀) ≅
      (rightRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj toOne) :=
  (representedIso_iff_adjunction OrdinaryWitnessSource (Fin 2)).2 ⟨adjZeroToOne⟩

example :
    (representedIsoOfAdjunction OrdinaryWitnessSource (Fin 2) adjZeroToOne).inv ≫
      (leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).map (𝟙 ordinaryWitnessF₀).op ≫
      (representedIsoOfAdjunction OrdinaryWitnessSource (Fin 2) adjZeroToOne).hom =
    (rightRepresentedFunctor OrdinaryWitnessSource (Fin 2)).map
      (ordinaryMate OrdinaryWitnessSource (Fin 2) adjZeroToOne adjZeroToOne (𝟙 ordinaryWitnessF₀)) :=
  ordinaryMate_corresponds_to_leftRepresented OrdinaryWitnessSource (Fin 2)
    adjZeroToOne adjZeroToOne (𝟙 ordinaryWitnessF₀)

/-! ### 3. Ordinary non-invertible counterexample controls (`Discrete Unit → Fin 2`) -/

example :
    ¬ Nonempty ((leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₀) ⟶
      (leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₁)) ∧
    Nonempty ((leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₁) ⟶
      (leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₀)) :=
  ⟨ordinaryWitness_no_covariant_map, ordinaryWitness_exists_contravariant_map⟩

example : ¬ Nonempty (ordinaryWitnessF₁ ≅ ordinaryWitnessF₀) :=
  ordinaryWitness_source_core_not_full.1

example (H : (OrdinaryWitnessSource ⥤ Fin 2) ⥤ Correspondence OrdinaryWitnessSource (Fin 2))
    (e₀ : H.obj ordinaryWitnessF₀ ≅
      (leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₀))
    (e₁ : H.obj ordinaryWitnessF₁ ≅
      (leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₁)) :
    False :=
  ordinaryWitness_no_covariant_functor H e₀ e₁

example
    (K : Collage ((leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₀)) ⥤
      Collage ((leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₁)))
    (hL : K.obj (Sum.inl (Discrete.mk ())) = Sum.inl (Discrete.mk ()))
    (hR : K.obj (Sum.inr (0 : Fin 2)) = Sum.inr (0 : Fin 2)) :
    False :=
  ordinaryWitness_no_covariant_collage_functor K hL hR

/-! ### 4. Higher `∞`-categorical full-mapping-space receiver (`Δ[0]` and `Δ[1]`) -/

-- Full faithfulness on non-discrete small `∞`-categories `Δ[1]` and `Δ[1]`.
example :
    SimplicialMap.IsFullyFaithful (inftyLeftRepresented (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})) ∧
    SimplicialMap.IsFullyFaithful (inftyRightRepresented (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})) :=
  ⟨inftyLeftRepresented_isFullyFaithful (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}),
   inftyRightRepresented_isFullyFaithful (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})⟩

set_option backward.isDefEq.respectTransparency false in
-- Exact evaluated variance reversal on `Δ[1] → Δ[1]` at vertex `0`.
example :
    inftyLeftRepresentedRow (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}) ≫
      evalAtVertex (ULift.up (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) :
          ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}).op) _⦋0⦌)
        ((ihom ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}))).obj spaces.{0}) =
    (SSet.uliftFunctor.{1, 0}).map
      (opFunctor.map (evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) (Δ[1] : SSet.{0}))) ≫
      covariantYonedaEmbedding (Δ[1] : SSet.{0}) :=
  inftyLeftRepresentedRow_comp_evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2))

set_option backward.isDefEq.respectTransparency false in
-- Every row of `inftyWitnessL₁` is corepresentable (replete essential image characterization).
example :
    ∀ x : (Δ[0] : SSet.{0}) _⦋0⦌,
      essentialImageProperty (covariantYonedaEmbedding (Δ[1] : SSet.{0}))
        (HomotopyCategory.mk ((evalAtVertex (ULift.up (opObjEquiv.symm x) :
            ((SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0}).op) _⦋0⦌)
          ((ihom ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}))).obj spaces.{0})).app (op ⦋0⦌)
            ((correspondenceFunctorRowIso (Δ[0] : SSet.{0}) (Δ[1] : SSet.{0})).hom.app (op ⦋0⦌)
              (inftyWitnessL₁.{0})))) :=
  (mem_essentialImage_inftyLeftRepresented_iff (inftyWitnessL₁.{0})).1
    ⟨HomotopyCategory.mk (ULift.up (opObjEquiv.symm inftyWitnessV₁)),
      ⟨eqToIso (SSet.mapHomotopyCategory_obj_mk (inftyLeftRepresented (Δ[0] : SSet.{0}) (Δ[1] : SSet.{0}))
        (ULift.up (opObjEquiv.symm inftyWitnessV₁)))⟩⟩

-- Column-presentation adjunction iff on `𝟙 Δ[1] ⊣ 𝟙 Δ[1]` (non-discrete small `∞`-category).
example :
    AreHomotopic (columnLeftRepresented (𝟙 (Δ[1] : SSet.{0})))
      (columnRightRepresented (𝟙 (Δ[1] : SSet.{0}))) :=
  (columnRepresented_areHomotopic_iff_isQuasicategoryLeftAdjoint
    (𝟙 (Δ[1] : SSet.{0})) (𝟙 (Δ[1] : SSet.{0}))).2
    (isQuasicategoryLeftAdjoint_of_iso (Iso.refl (Δ[1] : SSet.{0})))

-- Explicit fixed-vertex row/column comparison on `inftyWitnessF₁` at `0 : Δ[0]`.
example :
    AreHomotopic
      (columnLeftRepresented (inftyWitnessF₁.{0}) ≫
        evalAtVertex (printedYonedaEvaluationVertex
          (stdSimplex.obj₀Equiv.symm (0 : Fin 1) : (Δ[0] : SSet.{0}) _⦋0⦌)) spaces.{0})
      ((functionSpaceVertexEquiv ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) spaces.{0}).symm
        ((covariantYonedaEmbedding (Δ[1] : SSet.{0})).app (op ⦋0⦌)
          (ULift.up (opObjEquiv.symm
            ((inftyWitnessF₁.{0}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))))))) :=
  areHomotopic_row_eval_column_eval (inftyWitnessF₁.{0}) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))

-- Concrete non-invertible higher witness controls (`Δ[0] → Δ[1]`).
example :
    ¬ IsIso (HomotopyCategory.homMk (inftyWitnessAlpha.{0})) ∧
    ¬ IsIso (HomotopyCategory.homMk (inftyWitnessReversedEdge.{0})) ∧
    ¬ Nonempty (Edge (inftyWitnessL₀.{0}) (inftyWitnessL₁.{0})) :=
  ⟨inftyWitnessAlpha_not_isIso, inftyWitnessReversedEdge_not_isIso, inftyWitness_no_covariant_edge⟩

example
    (H : (SSet.uliftFunctor.{1, 0}).obj (functorSimplicialSet (Δ[0] : SSet.{0}) (Δ[1] : SSet.{0})) ⟶
      CorrespondenceSpaces (Δ[0] : SSet.{0}) (Δ[1] : SSet.{0}))
    (e₀ : HomotopyCategory.mk (H.app (op ⦋0⦌) (ULift.up inftyWitnessV₀)) ≅
      HomotopyCategory.mk (inftyWitnessL₀.{0}))
    (e₁ : HomotopyCategory.mk (H.app (op ⦋0⦌) (ULift.up inftyWitnessV₁)) ≅
      HomotopyCategory.mk (inftyWitnessL₁.{0})) :
    False :=
  inftyWitness_no_covariant_functor H e₀ e₁

end HigherToposTheory.Examples.RepresentedCorrespondenceVariance
