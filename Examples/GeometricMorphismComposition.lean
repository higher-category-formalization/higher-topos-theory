module

import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences

/-!
The presheaves on three discrete points give an ∞-topos with geometric
automorphisms induced by permutations. Two overlapping transpositions yield
different pushforward and inverse-image maps on an actual presheaf.
-/

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev Index : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (Fin 3)
private abbrev LiftedIndex : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj Index.op
private abbrev P : SSet.{1} := printedPresheaves Index

private theorem presheafTopos : IsInfinityTopos.{0, 1} P := by
  let e : PresheafAmbient.presheaves.{0, 1} Index ≅ P := uliftFunctorSelfIso.{1} P
  refine ⟨Index, inferInstance, e.hom, e.inv, isQuasicategoryLeftAdjoint_of_iso e, ?_,
    isLeftExact_of_isIso e.hom, Cardinal.aleph0, ?_⟩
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
  adjunction := isQuasicategoryLeftAdjoint_of_iso (reindex σ).symm
  leftExact := isLeftExact_of_isIso (reindex σ).inv

private abbrev f := permute (Equiv.swap 0 1)
private abbrev g := permute (Equiv.swap 1 2)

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

-- On this presheaf, the composite pushforward and inverse image evaluate
-- at distinct indices, and both differ from the original value at zero.
example :
    (f.comp g).pushforward = f.pushforward ≫ g.pushforward ∧
    (f.comp g).inverseImage = g.inverseImage ≫ f.inverseImage ∧
    (f.comp g).pushforward ≠ 𝟙 P ∧
    (f.comp g).inverseImage ≠ 𝟙 P ∧
    (f.comp g).pushforward ≠ (f.comp g).inverseImage := by
  have hPush : value 0 ((f.comp g).pushforward.app (op ⦋0⦌) probe) = spaceAt 1 := by
    change value 0 (((pre (indexIso (Equiv.swap 1 2)).hom).app spaces).app (op ⦋0⦌)
      (((pre (indexIso (Equiv.swap 0 1)).hom).app spaces).app (op ⦋0⦌) probe)) = _
    rw [probe, functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre]
    change spaceAt (Equiv.swap 0 1 (Equiv.swap 1 2 0)) = spaceAt 1
    congr 1
  have hInv : value 0 ((f.comp g).inverseImage.app (op ⦋0⦌) probe) = spaceAt 2 := by
    change value 0 (((pre (indexIso (Equiv.swap 0 1)).inv).app spaces).app (op ⦋0⦌)
      (((pre (indexIso (Equiv.swap 1 2)).inv).app spaces).app (op ⦋0⦌) probe)) = _
    rw [probe, functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre]
    change spaceAt ((Equiv.swap 1 2).symm ((Equiv.swap 0 1).symm 0)) = spaceAt 2
    congr 1
  have hZero : value 0 probe = spaceAt 0 := by
    simp [value, probe, probeDiagram]
  have distinguish (m n : P ⟶ P) (i j : Fin 3) (hij : i ≠ j)
      (hm : value 0 (m.app (op ⦋0⦌) probe) = spaceAt i)
      (hn : value 0 (n.app (op ⦋0⦌) probe) = spaceAt j) : m ≠ n := by
    rintro rfl
    exact hij (spaceAt_injective (hm.symm.trans hn))
  exact ⟨rfl, rfl, distinguish _ _ 1 0 (by decide) hPush hZero,
    distinguish _ _ 2 0 (by decide) hInv hZero, distinguish _ _ 1 2 (by decide) hPush hInv⟩
