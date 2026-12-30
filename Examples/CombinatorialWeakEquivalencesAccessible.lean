module

import HigherToposTheory.Chapter1.AccessibleGeometricEquivalences
import HigherToposTheory.Chapter1.CombinatorialModelCategory
import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter1.KanModelStructure
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import LeanFormalizations.Quasicategories.BoundaryFactorization
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Moving examples for HTT Corollary A.2.6.11

1. **Reverse direction on `SSet.{u}` (Kan–Quillen).** Using only small generation
   of the cofibrations by boundary inclusions and accessibility of the geometric
   weak equivalences (`isAccessibleSubcategory_of_geometricWeakEquivalenceTests`),
   Corollary A.2.6.11 yields a combinatorial model structure and a small set `J`
   generating the trivial cofibrations under weak saturation. The horn inclusion
   `Λ[1, 0] ↪ Δ[1]` lies in `weakSaturation J`, while the boundary inclusion
   `∂Δ[1] ↪ Δ[1]` is a cofibration outside `weakSaturation J`.

2. **Forward direction on `WalkingParallelPair ⥤ SSet.{0}`.** The injective
   model structure on parallel-pair diagrams in simplicial sets is combinatorial,
   so Corollary A.2.6.11 gives accessibility of the levelwise weak equivalences.
   We exhibit nonconstant parallel-pair diagrams (whose two parallel arrows are
   distinct) with a levelwise weak equivalence built from `Λ[2, 1] ↪ Δ[2]` and a
   non-equivalence built from `∂Δ[1] ↪ Δ[1]`.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra HigherToposTheory SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheoryExamples

attribute [local instance] Cardinal.fact_isRegular_aleph0

section KanQuillenReverse

universe u

private local instance : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}

private theorem kan_cofibrations_smallGenerated :
    ∃ (I : MorphismProperty SSet.{u}) (_ : IsSmall.{u} I),
      cofibrations SSet.{u} = weakSaturation.{u} I := by
  let : IsLocallyPresentable.{u} SSet.{u} :=
    ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, inferInstance⟩
  let : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  refine ⟨modelCategoryQuillen.I.{u}, inferInstance, ?_⟩
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, boundary_rlp_llp_eq_monomorphisms]
  rfl

private theorem kan_weakEquivalences_accessible :
    IsAccessibleSubcategory.{u} (fun f : Arrow SSet.{u} ↦ weakEquivalences SSet.{u} f.hom) := by
  let : IsCardinalAccessibleCategory (Arrow SSet.{u}) Cardinal.aleph0.{u} := inferInstance
  have h := isAccessibleSubcategory_of_geometricWeakEquivalenceTests.{u}
    (C := Arrow SSet.{u}) (I := PUnit.{u + 1}) (T := fun _ ↦ 𝟭 (Arrow SSet.{u}))
  have hEq : (fun f : Arrow SSet.{u} ↦ ∀ _ : PUnit.{u + 1},
        simplicialGeometricWeakEquivalences f.hom) =
      (fun f : Arrow SSet.{u} ↦ weakEquivalences SSet.{u} f.hom) := by
    funext f
    apply propext
    exact ⟨fun hf ↦ hf PUnit.unit, fun hf _ ↦ hf⟩
  exact hEq ▸ h

private theorem boundary1_not_weakEquivalence :
    ¬ WeakEquivalence (boundary.{u} 1).ι := by
  intro hw
  have hc : Cofibration (boundary.{u} 1).ι :=
    (cofibration_iff _).2 (by
      change monomorphisms SSet.{u} (boundary.{u} 1).ι
      exact inferInstance)
  have htc : trivialCofibrations SSet.{u} (boundary.{u} 1).ι :=
    ⟨(cofibration_iff _).1 hc, (weakEquivalence_iff _).1 hw⟩
  let p : (SimplicialObject.const (Type u)).obj (ULift.{u} Bool) ⟶
      (SimplicialObject.const (Type u)).obj PUnit.{u + 1} :=
    (SimplicialObject.const (Type u)).map (TypeCat.ofHom fun _ ↦ PUnit.unit)
  have hp : Fibration p := SSet.fibration_of_const _
  let : HasLiftingProperty (boundary.{u} 1).ι p :=
    (trivialCofibrations_rlp SSet.{u} ▸ (fibration_iff _).1 hp) _ htc
  -- Map `∂Δ[1]` to the discrete two-point simplicial set by sending vertex 0 to false and 1 to true.
  let top : (∂Δ[1] : SSet.{u}) ⟶ (SimplicialObject.const (Type u)).obj (ULift.{u} Bool) :=
    { app k := TypeCat.ofHom fun x ↦
        ULift.up (decide (stdSimplex.asOrderHom x.val 0 = (1 : Fin 2)))
      naturality k l φ := by
        ext x
        have hns : ¬ Function.Surjective (stdSimplex.asOrderHom x.val) := by
          simpa [boundary] using x.property
        have hconst : ∀ a b : Fin (k.unop.len + 1),
            stdSimplex.asOrderHom x.val a = stdSimplex.asOrderHom x.val b := by
          intro a b
          by_contra hne
          apply hns
          intro y
          fin_cases y
          · by_cases ha : stdSimplex.asOrderHom x.val a = 0
            · exact ⟨a, ha⟩
            · refine ⟨b, ?_⟩
              have ha1 : stdSimplex.asOrderHom x.val a = 1 := by
                rcases Fin.eq_zero_or_eq_succ (stdSimplex.asOrderHom x.val a) with h | ⟨j, h⟩
                · exact absurd h ha
                · fin_cases j; exact h
              rcases Fin.eq_zero_or_eq_succ (stdSimplex.asOrderHom x.val b) with h | ⟨j, h⟩
              · exact h
              · fin_cases j; exact absurd (ha1.trans h.symm) hne
          · by_cases ha : stdSimplex.asOrderHom x.val a = 1
            · exact ⟨a, ha⟩
            · refine ⟨b, ?_⟩
              have ha0 : stdSimplex.asOrderHom x.val a = 0 := by
                rcases Fin.eq_zero_or_eq_succ (stdSimplex.asOrderHom x.val a) with h | ⟨j, h⟩
                · exact h
                · fin_cases j; exact absurd h ha
              rcases Fin.eq_zero_or_eq_succ (stdSimplex.asOrderHom x.val b) with h | ⟨j, h⟩
              · exact absurd (ha0.trans h.symm) hne
              · fin_cases j; exact h
        have h0 : stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map φ) x).val 0 =
            stdSimplex.asOrderHom x.val (φ.unop.toOrderHom 0) := rfl
        change ULift.up (decide (stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map φ) x).val 0 = 1)) =
          ULift.up (decide (stdSimplex.asOrderHom x.val 0 = 1))
        rw [h0, hconst (φ.unop.toOrderHom 0) 0] }
  let bot : (Δ[1] : SSet.{u}) ⟶ (SimplicialObject.const (Type u)).obj PUnit.{u + 1} :=
    { app _ := TypeCat.ofHom fun _ ↦ PUnit.unit
      naturality _ _ _ := rfl }
  let sq : CommSq top (boundary.{u} 1).ι p bot := ⟨by
    ext k x
    rfl⟩
  let l := sq.lift
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let v0 : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2)), by
      change ¬ Function.Surjective (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2))))
      intro h
      obtain ⟨i, hi⟩ := h 1
      fin_cases i
      exact absurd hi (by decide)⟩
  let v1 : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2)), by
      change ¬ Function.Surjective (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2))))
      intro h
      obtain ⟨i, hi⟩ := h 0
      fin_cases i
      exact absurd hi (by decide)⟩
  have hv0_eq : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op e = v0.val := by
    apply stdSimplex.objEquiv.injective
    change SimplexCategory.δ (1 : Fin 2) ≫ 𝟙 ⦋1⦌ = SimplexCategory.δ (1 : Fin 2)
    exact Category.comp_id _
  have hv1_eq : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op e = v1.val := by
    apply stdSimplex.objEquiv.injective
    change SimplexCategory.δ (0 : Fin 2) ≫ 𝟙 ⦋1⦌ = SimplexCategory.δ (0 : Fin 2)
    exact Category.comp_id _
  have hnat0 := congrArg (fun f ↦ f e) (l.naturality (SimplexCategory.δ (1 : Fin 2)).op)
  have hnat1 := congrArg (fun f ↦ f e) (l.naturality (SimplexCategory.δ (0 : Fin 2)).op)
  have hfac0 := congrArg (fun f ↦ f.app (Opposite.op ⦋0⦌) v0) sq.fac_left
  have hfac1 := congrArg (fun f ↦ f.app (Opposite.op ⦋0⦌) v1) sq.fac_left
  have h0 : l.app (Opposite.op ⦋1⦌) e = ULift.up false := by
    change l.app (Opposite.op ⦋0⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op e) =
      l.app (Opposite.op ⦋1⦌) e at hnat0
    rw [hv0_eq] at hnat0
    rw [← hnat0]
    exact hfac0
  have h1 : l.app (Opposite.op ⦋1⦌) e = ULift.up true := by
    change l.app (Opposite.op ⦋0⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op e) =
      l.app (Opposite.op ⦋1⦌) e at hnat1
    rw [hv1_eq] at hnat1
    rw [← hnat1]
    exact hfac1
  exact Bool.false_ne_true (congrArg ULift.down (h0.symm.trans h1))

/-- **HTT Corollary A.2.6.11 (`←`) on `SSet.{u}`.** Small generation of the
cofibrations and accessibility of the weak homotopy equivalences recover both
`IsCombinatorialModelCategory.{u} SSet.{u}` and a small generating set `J` for
the trivial cofibrations, separating `Λ[1, 0] ↪ Δ[1]` from `∂Δ[1] ↪ Δ[1]`. -/
example :
    IsCombinatorialModelCategory.{u} SSet.{u} ∧
      ∃ (J : MorphismProperty SSet.{u}) (_ : IsSmall.{u} J),
        trivialCofibrations SSet.{u} = weakSaturation.{u} J ∧
          weakSaturation.{u} J (horn.{u} 1 (0 : Fin 2)).ι ∧
          Cofibration (boundary.{u} 1).ι ∧
          ¬ weakSaturation.{u} J (boundary.{u} 1).ι := by
  let : IsLocallyPresentable.{u} SSet.{u} :=
    ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, inferInstance⟩
  have hComb : IsCombinatorialModelCategory.{u} SSet.{u} :=
    (isCombinatorialModelCategory_iff_isAccessibleSubcategory_weakEquivalences
      kan_cofibrations_smallGenerated).2 kan_weakEquivalences_accessible
  obtain ⟨J, hJs, hJ⟩ :=
    (exists_generatingTrivialCofibrations_iff_isAccessibleSubcategory_weakEquivalences
      kan_cofibrations_smallGenerated).2 kan_weakEquivalences_accessible
  have hHorn : trivialCofibrations SSet.{u} (horn.{u} 1 (0 : Fin 2)).ι := by
    rw [← fibrations_llp]
    intro _ _ p hp
    exact (modelCategoryQuillen.fibration_iff _).1 ((fibration_iff _).2 hp) _
      (modelCategoryQuillen.horn_ι_mem_J 1 (0 : Fin 2))
  have hBdryCof : Cofibration (boundary.{u} 1).ι :=
    (cofibration_iff _).2 (by
      change monomorphisms SSet.{u} (boundary.{u} 1).ι
      exact inferInstance)
  refine ⟨hComb, J, hJs, hJ, hJ ▸ hHorn, hBdryCof, fun hmem ↦ ?_⟩
  have htc : trivialCofibrations SSet.{u} (boundary.{u} 1).ι := hJ.symm ▸ hmem
  exact boundary1_not_weakEquivalence ((weakEquivalence_iff _).2 htc.2)

end KanQuillenReverse

section ParallelPairForward

private local instance : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}

private noncomputable def vertexMap (n : ℕ) (i : Fin (n + 1)) : (Δ[0] : SSet.{0}) ⟶ Δ[n] :=
  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)

private noncomputable def horn21Vertex (i : Fin 3) : (Δ[0] : SSet.{0}) ⟶ Λ[2, (1 : Fin 3)] where
  app k := TypeCat.ofHom fun x ↦
    ⟨(vertexMap 2 i).app k x, by
      change Set.range (stdSimplex.asOrderHom ((vertexMap 2 i).app k x)) ∪ {(1 : Fin 3)} ≠ Set.univ
      intro huniv
      have h0 : (0 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom ((vertexMap 2 i).app k x)) ∪ {(1 : Fin 3)} := by
        rw [huniv]; trivial
      have h2 : (2 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom ((vertexMap 2 i).app k x)) ∪ {(1 : Fin 3)} := by
        rw [huniv]; trivial
      rcases h0 with ⟨a, ha⟩ | h01
      · rcases h2 with ⟨b, hb⟩ | h21
        · change i = 0 at ha
          change i = 2 at hb
          exact absurd (ha.symm.trans hb) (by decide)
        · exact absurd h21 (by decide)
      · exact absurd h01 (by decide)⟩
  naturality _ _ _ := by
    ext x
    apply Subtype.ext
    exact congrArg (fun f ↦ f x) ((vertexMap 2 i).naturality _)

private noncomputable def boundary1Vertex (i : Fin 2) : (Δ[0] : SSet.{0}) ⟶ ∂Δ[1] where
  app k := TypeCat.ofHom fun x ↦
    ⟨(vertexMap 1 i).app k x, by
      change ¬ Function.Surjective (stdSimplex.asOrderHom ((vertexMap 1 i).app k x))
      intro hsurj
      obtain ⟨a, ha⟩ := hsurj 0
      obtain ⟨b, hb⟩ := hsurj 1
      change i = 0 at ha
      change i = 1 at hb
      exact absurd (ha.symm.trans hb) (by decide)⟩
  naturality _ _ _ := by
    ext x
    apply Subtype.ext
    exact congrArg (fun f ↦ f x) ((vertexMap 1 i).naturality _)

private noncomputable def F_horn : WalkingParallelPair ⥤ SSet.{0} :=
  parallelPair (horn21Vertex 0) (horn21Vertex 2)

private noncomputable def G_simplex2 : WalkingParallelPair ⥤ SSet.{0} :=
  parallelPair (vertexMap 2 0) (vertexMap 2 2)

private noncomputable def η_horn : F_horn ⟶ G_simplex2 where
  app
    | .zero => 𝟙 Δ[0]
    | .one => (horn.{0} 2 (1 : Fin 3)).ι
  naturality := by
    rintro X Y (_ | _ | _)
    · ext k x; rfl
    · ext k x; rfl
    · simp [F_horn, G_simplex2]

private noncomputable def H_bdry : WalkingParallelPair ⥤ SSet.{0} :=
  parallelPair (boundary1Vertex 0) (boundary1Vertex 1)

private noncomputable def K_simplex1 : WalkingParallelPair ⥤ SSet.{0} :=
  parallelPair (vertexMap 1 0) (vertexMap 1 1)

private noncomputable def ξ_bdry : H_bdry ⟶ K_simplex1 where
  app
    | .zero => 𝟙 Δ[0]
    | .one => (boundary.{0} 1).ι
  naturality := by
    rintro X Y (_ | _ | _)
    · ext k x; rfl
    · ext k x; rfl
    · simp [H_bdry, K_simplex1]

private theorem F_horn_nonconstant :
    F_horn.map WalkingParallelPairHom.left ≠ F_horn.map WalkingParallelPairHom.right := by
  intro h
  have h' := congrArg (fun f ↦ stdSimplex.asOrderHom ((f ≫ (horn.{0} 2 1).ι).app (Opposite.op ⦋0⦌)
    (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) 0) h
  change (0 : Fin 3) = 2 at h'
  exact absurd h' (by decide)

private theorem H_bdry_nonconstant :
    H_bdry.map WalkingParallelPairHom.left ≠ H_bdry.map WalkingParallelPairHom.right := by
  intro h
  have h' := congrArg (fun f ↦ stdSimplex.asOrderHom ((f ≫ (boundary.{0} 1).ι).app (Opposite.op ⦋0⦌)
    (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) 0) h
  change (0 : Fin 2) = 1 at h'
  exact absurd h' (by decide)

/-- **HTT Corollary A.2.6.11 (`→`) on `WalkingParallelPair ⥤ SSet.{0}`.**
The injective model structure on parallel-pair diagrams in simplicial sets is
combinatorial, so its levelwise weak equivalences form an accessible subcategory
of the arrow category, containing the moving horn map `η_horn` and excluding the
moving boundary map `ξ_bdry`. -/
example :
    IsAccessibleSubcategory.{0}
      (fun f : Arrow (WalkingParallelPair ⥤ SSet.{0}) ↦
        diagramWeakEquivalences WalkingParallelPair SSet.{0} f.hom) ∧
      F_horn.map WalkingParallelPairHom.left ≠ F_horn.map WalkingParallelPairHom.right ∧
      diagramWeakEquivalences WalkingParallelPair SSet.{0} η_horn ∧
      H_bdry.map WalkingParallelPairHom.left ≠ H_bdry.map WalkingParallelPairHom.right ∧
      ¬ diagramWeakEquivalences WalkingParallelPair SSet.{0} ξ_bdry := by
  obtain ⟨_, _, _, hI_kan, hJ_kan⟩ := KanModelStructure.combinatorial.{0}
  have hCombKan : IsCombinatorialModelCategory.{0} SSet.{0} := .of_generators hI_kan hJ_kan
  have := hCombKan.isLocallyPresentable
  obtain ⟨I, G, _, _, -, -, hI, hG⟩ := hCombKan.exists_generators
  obtain ⟨M, K, L, _, _, -, hW, -, _, hK, hL⟩ :=
    exists_injectiveDiagramModelCategory WalkingParallelPair SSet.{0} I G hI hG
  let := M
  have hCombDiag : IsCombinatorialModelCategory.{0} (WalkingParallelPair ⥤ SSet.{0}) :=
    .of_generators hK hL
  have hAcc : IsAccessibleSubcategory.{0}
      (fun f : Arrow (WalkingParallelPair ⥤ SSet.{0}) ↦
        weakEquivalences (WalkingParallelPair ⥤ SSet.{0}) f.hom) :=
    (isCombinatorialModelCategory_iff_isAccessibleSubcategory_weakEquivalences
      hCombDiag.exists_generatingCofibrations).1 hCombDiag
  rw [hW] at hAcc
  refine ⟨hAcc, F_horn_nonconstant, ?_, H_bdry_nonconstant, ?_⟩
  · intro j
    cases j with
    | zero =>
      exact (weakEquivalences SSet.{0}).id_mem _
    | one =>
      have hHorn : trivialCofibrations SSet.{0} (horn.{0} 2 (1 : Fin 3)).ι := by
        rw [← fibrations_llp]
        intro _ _ p hp
        exact (modelCategoryQuillen.fibration_iff _).1 ((fibration_iff _).2 hp) _
          (modelCategoryQuillen.horn_ι_mem_J 2 (1 : Fin 3))
      exact hHorn.2
  · intro h
    exact boundary1_not_weakEquivalence ((weakEquivalence_iff _).2 (h WalkingParallelPair.one))

end ParallelPairForward

end HigherToposTheoryExamples
