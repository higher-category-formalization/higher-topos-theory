module

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.EtaleGeometricMorphisms

/-!
# Moving example and non-example for HTT Proposition 6.3.5.11

On the ∞-topos `P = printedPresheaves Index` of presheaves of spaces on three discrete points,
reindexing by the nontrivial transposition `Equiv.swap 0 1` defines a moving geometric morphism
`swapMorphism : GeometricMorphism P P` (`pushforward ≠ 𝟙 P`, `inverseImage ≠ 𝟙 P`). We exhibit its
étale slice factorization directly over a final object of `P`, apply HTT Proposition 6.3.5.11
(`GeometricMorphism.isEtale_iff`) to obtain the conservative left adjoint `fLower` with counit `ε`
satisfying the push-pull formula, verify `AreHomotopic fLower (reindex (Equiv.swap 0 1)).hom`, and
also give a non-example `Δ[1] ⟶ Δ[0]` showing that `IsConservative` is nontrivial.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev Index : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (Fin 3)
private abbrev LiftedIndex : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj Index.op
private abbrev P : SSet.{1} := printedPresheaves Index

private theorem adjunction_of_iso {X Y : SSet.{1}} [Y.Quasicategory] (e : X ≅ Y) :
    IsQuasicategoryLeftAdjoint e.hom e.inv := by
  let : InnerFibration e.hom := (isCartesianFibration_of_isIso e.hom).innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration e.hom
  exact isQuasicategoryLeftAdjoint_section_trivial
    (trivialKanFibrations.of_isIso e.inv) e.hom e.hom_inv_id

private theorem leftExact_of_iso {X Y : SSet.{1}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) [IsIso f] : IsLeftExact f := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map f))

private theorem presheafTopos : IsInfinityTopos.{0, 1} P := by
  let e : PresheafAmbient.presheaves.{0, 1} Index ≅ P := uliftFunctorSelfIso.{1} P
  refine ⟨Index, inferInstance, e.hom, e.inv, adjunction_of_iso e, ?_,
    leftExact_of_iso e.hom, Cardinal.aleph0, ?_⟩
  · exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  · rw [e.hom_inv_id]
    refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ _ d
      obtain ⟨c, hc, hCol⟩ := exists_colimitDiagram_functorSpaces (d ≫ e.hom)
      change simplicialRightCone K ⟶ P at c
      change simplicialRightConeDiagram.app K ≫ c = d ≫ e.hom at hc
      refine ⟨c ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hCol⟩
      rw [← Category.assoc, hc, Category.assoc, e.hom_inv_id, Category.comp_id]
    · intro K _ _ c hc
      exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

private def indexIso (σ : Equiv.Perm (Fin 3)) : LiftedIndex ≅ LiftedIndex :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso (Equiv.ulift.trans (σ.trans Equiv.ulift.symm)))
    (by intros; rfl)

private def reindex (σ : Equiv.Perm (Fin 3)) : P ≅ P where
  hom := (pre (indexIso σ).hom).app spaces
  inv := (pre (indexIso σ).inv).app spaces
  hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app]
  inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]

private def permute (σ : Equiv.Perm (Fin 3)) : GeometricMorphism.{0, 1} P P where
  sourceTopos := presheafTopos
  targetTopos := presheafTopos
  pushforward := (reindex σ).hom
  inverseImage := (reindex σ).inv
  adjunction := adjunction_of_iso (reindex σ).symm
  leftExact := leftExact_of_iso (reindex σ).inv

private abbrev swapMorphism : GeometricMorphism.{0, 1} P P := permute (Equiv.swap 0 1)

private def spaceAt (i : Fin 3) : spaces.{0} _⦋0⦌ :=
  spaces.ofKan (KanCat.of ((SimplicialObject.const (Type 0)).obj (Fin i.val)))

private theorem spaceAt_injective : Function.Injective spaceAt := by
  intro i j h
  apply Fin.ext
  simpa [spaceAt, spaces.vertexEquiv_ofKan] using
    congrArg (fun x ↦ Nat.card ((spaces.vertexEquiv x).obj _⦋0⦌)) h

private def probeDiagram : LiftedIndex ⟶ spaces.{0} where
  app n := ↾fun i ↦ (SSet.const (X := LiftedIndex) (spaceAt i.down)).app n i
  naturality m n φ := by
    ext i
    exact ConcreteCategory.congr_hom
      ((SSet.const (X := LiftedIndex) (spaceAt i.down)).naturality φ) i

private def probe : P _⦋0⦌ := functionSpaceVertexEquiv LiftedIndex spaces probeDiagram

private def value (i : Fin 3) (x : P _⦋0⦌) : spaces.{0} _⦋0⦌ :=
  ((functionSpaceVertexEquiv LiftedIndex spaces).symm x).app (op ⦋0⦌) (ULift.up i)

/-- The nontrivial transposition on presheaves over `Fin 3` is a genuinely moving étale geometric
morphism: it factors through the slice over a final object, satisfies both directions of HTT
Proposition 6.3.5.11, and its pushforward, inverse image, and left adjoint (up to homotopy) all
move the non-constant presheaf `probe`. -/
example :
    swapMorphism.IsEtale ∧
    swapMorphism.pushforward ≠ 𝟙 P ∧
    swapMorphism.inverseImage ≠ 𝟙 P ∧
    (letI : P.Quasicategory := swapMorphism.targetTopos.quasicategory
      ∃ (fLower : P ⟶ P) (ε : AdjunctionCounitTransformation fLower swapMorphism.inverseImage),
        ε.IsCounit ∧ IsConservative fLower ∧ SatisfiesPushPullFormula ε ∧
        AreHomotopic fLower (reindex (Equiv.swap 0 1)).hom) := by
  have : P.Quasicategory := presheafTopos.quasicategory
  obtain ⟨tP, htP⟩ := presheafTopos.exists_isFinal
  let π := simplicialOvercategoryProjection (SSet.const tP : (Δ[0] : SSet.{1}) ⟶ P)
  have : (simplicialOvercategory (SSet.const tP : (Δ[0] : SSet.{1}) ⟶ P)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hFinTriv : trivialKanFibrations π :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection tP).1 htP
  have hFinRlp : (MorphismProperty.monomorphisms SSet.{1}).rlp π := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]; exact hFinTriv
  let sq : CommSq (initial.to _) (initial.to P) π (𝟙 P) := ⟨initial.hom_ext _ _⟩
  obtain ⟨⟨sP, -, hsP⟩⟩ :=
    (hFinRlp (initial.to P) (MorphismProperty.monomorphisms.infer_property _)).sq_hasLift sq
  have hπEq : SSet.categoricalEquivalences π := by
    have h := hFinTriv
    rw [trivialKanFibrations_eq_rlp_monomorphisms,
      ← SSet.categoricalFibrations_inf_categoricalEquivalences] at h
    exact h.2
  have hsPEq : SSet.categoricalEquivalences sP :=
    SSet.categoricalEquivalences.of_postcomp sP π hπEq
      (by rw [hsP]; exact SSet.categoricalEquivalences.id_mem P)
  obtain ⟨πInv, hπ1, _⟩ := (categoricalEquivalences_iff_exists_inverse π).1 hπEq
  have hπ1' : AreHomotopic (π ≫ πInv) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hπ1
  have hπsP : AreHomotopic (π ≫ sP) (𝟙 _) := by
    have h1 : AreHomotopic (π ≫ sP) ((π ≫ sP) ≫ (π ≫ πInv)) := by
      simpa only [Category.comp_id] using (hπ1'.comp_left (π ≫ sP)).symm
    have h2 : (π ≫ sP) ≫ (π ≫ πInv) = π ≫ πInv := by
      rw [Category.assoc, ← Category.assoc sP, hsP, Category.id_comp]
    rw [h2] at h1
    exact h1.trans hπ1'
  have hsPπ : AreHomotopic (sP ≫ π) (𝟙 P) := by
    rw [hsP]; exact AreHomotopic.refl _
  have hAdj1 : IsQuasicategoryLeftAdjoint π sP :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id hπsP hsPπ
  have hAdj2 : IsQuasicategoryLeftAdjoint sP π :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id hsPπ hπsP
  -- Construct the étale factorization `P —(pushforward ≫ sP)→ P_{/tP} —π→ P`.
  have : IsIso swapMorphism.pushforward :=
    inferInstanceAs (IsIso (reindex (Equiv.swap 0 1)).hom)
  have hEtaleDirect : swapMorphism.IsEtale :=
    ⟨tP, swapMorphism.pushforward ≫ sP, sP, π,
      SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso swapMorphism.pushforward) hsPEq,
      hAdj1, hAdj2, by
        rw [Category.assoc, hsP, Category.comp_id]
        exact AreHomotopic.refl _⟩
  -- Exercise both directions of HTT Proposition 6.3.5.11 (`GeometricMorphism.isEtale_iff`).
  obtain ⟨fLower, ε, hεCounit, hCons, hPP⟩ := (swapMorphism.isEtale_iff).1 hEtaleDirect
  have hEtaleRoundtrip : swapMorphism.IsEtale :=
    (swapMorphism.isEtale_iff).2 ⟨fLower, ε, hεCounit, hCons, hPP⟩
  have hAdjLower : IsQuasicategoryLeftAdjoint fLower swapMorphism.inverseImage :=
    (isQuasicategoryLeftAdjoint_iff_exists_counitTransformation _ _).2 ⟨ε, hεCounit⟩
  have hHom : AreHomotopic fLower (reindex (Equiv.swap 0 1)).hom :=
    IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint hAdjLower
      (adjunction_of_iso (reindex (Equiv.swap 0 1)))
  -- Verify `swapMorphism.pushforward` and `swapMorphism.inverseImage` genuinely move `probe`.
  have hPush : value 0 (swapMorphism.pushforward.app (op ⦋0⦌) probe) = spaceAt 1 := by
    change value 0 (((pre (indexIso (Equiv.swap 0 1)).hom).app spaces).app (op ⦋0⦌) probe) = _
    rw [probe, functionSpaceVertexEquiv_pre]
    rfl
  have hInv : value 0 (swapMorphism.inverseImage.app (op ⦋0⦌) probe) = spaceAt 1 := by
    change value 0 (((pre (indexIso (Equiv.swap 0 1)).inv).app spaces).app (op ⦋0⦌) probe) = _
    rw [probe, functionSpaceVertexEquiv_pre]
    rfl
  have hZero : value 0 probe = spaceAt 0 := by
    simp [value, probe, probeDiagram]
  have distinguish (m : P ⟶ P) (hm : value 0 (m.app (op ⦋0⦌) probe) = spaceAt 1) : m ≠ 𝟙 P := by
    intro h
    rw [h] at hm
    exact (by decide : (1 : Fin 3) ≠ 0) (spaceAt_injective (hm.symm.trans hZero))
  exact ⟨hEtaleRoundtrip, distinguish _ hPush, distinguish _ hInv,
    ⟨fLower, ε, hεCounit, hCons, hPP, hHom⟩⟩

/-- Non-example: the unique map `Δ[1] ⟶ Δ[0]` is not conservative, because it sends the
non-invertible edge `0 → 1` of `Δ[1]` to the identity edge of `Δ[0]`. -/
example : ¬ IsConservative (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) := by
  intro hCons
  let e : SSet.Edge (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
    SSet.Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const,
          SSet.yonedaEquiv_const])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const,
          SSet.yonedaEquiv_const])
  have hMapIso : IsIso (SSet.HomotopyCategory.homMk
      (e.map (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})))) := by
    have hEdgeEq : (SSet.Edge.id (stdSimplex.obj₀Equiv.symm (0 : Fin 1))).edge =
        (e.map (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}))).edge := by
      apply SSet.yonedaEquiv.symm.injective
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hIdIso : IsIso (SSet.HomotopyCategory.homMk
        (SSet.Edge.id (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))) := by
      rw [SSet.HomotopyCategory.homMk_id]; infer_instance
    exact isIso_homMk_of_edge_eq _ _ hEdgeEq hIdIso
  have hIso : IsIso (SSet.HomotopyCategory.homMk e) := hCons e hMapIso
  have hle : (1 : Fin 2) ≤ (0 : Fin 2) :=
    le_of_hom_homotopyCategory_stdSimplex (inv (SSet.HomotopyCategory.homMk e))
  exact (by decide : ¬ ((1 : Fin 2) ≤ (0 : Fin 2))) hle

end
