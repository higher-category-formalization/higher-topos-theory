module

public import HigherToposTheory.Chapter7.CompactCommaPresheafDiagonalTotal
public import HigherToposTheory.Chapter4.PointedMappingFibration
public import HigherToposTheory.Chapter1.EquivalenceCore
public import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter4.SingularGroupoidCompletion
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import all HigherToposTheory.Chapter7.ToposSpaceTensoring
import all HigherToposTheory.Chapter7.CellLikePullback.FunctorToposPullbackSquare

/-! # Degree diagrams in the pointed presheaf diagonal

The constant map to the cotensor of a Kan complex gives the space factor of a diagram in
the pointed diagonal. The resulting weak equivalence in each simplex degree retains the
original index projection and commutes strictly with all shape restrictions.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

noncomputable section

private def constantDegreeDiagram (D B : SSet.{v}) : B ⟶ (ihom D).obj B := curry (snd D B)

@[reassoc]
private theorem constantDegreeDiagram_pre {D D' B : SSet.{v}} (a : D' ⟶ D) :
    constantDegreeDiagram D B ≫ (pre a).app B = constantDegreeDiagram D' B := by
  rw [constantDegreeDiagram, curry_pre_app, whiskerRight_snd, constantDegreeDiagram]

private def pointDegreeDiagramIso (B : SSet.{v}) : B ≅ (ihom (Δ[0] : SSet.{v})).obj B where
  hom := constantDegreeDiagram _ B
  inv := evalAtVertex (stdSimplex.obj₀Equiv.symm 0) B
  hom_inv_id := by
    rw [comp_evalAtVertex, constantDegreeDiagram, uncurry_curry, lift_snd]
  inv_hom_id := by
    let P : SSet.{v} := Δ[0]
    let p : P _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    change evalAtVertex p B ≫ constantDegreeDiagram P B = 𝟙 _
    apply uncurry_injective
    rw [constantDegreeDiagram, ← curry_natural_left, uncurry_curry, whiskerLeft_snd,
      comp_evalAtVertex]
    have h := uncurry_natural_left (snd P ((ihom P).obj B)) (𝟙 ((ihom P).obj B))
    rw [Category.comp_id] at h
    rw [h, ← Category.assoc]
    have hw : lift (const p) (𝟙 (P ⊗ (ihom P).obj B)) ≫
        (P ◁ snd P ((ihom P).obj B)) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [hw, Category.id_comp]

private theorem constantDegreeDiagram_weakEquivalence (n : ℕ) (B : SSet.{v}) [B.KanComplex] :
    simplicialGeometricWeakEquivalences (constantDegreeDiagram (Δ[n] : SSet.{v}) B) := by
  let r := stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{v})
  have h : simplicialGeometricWeakEquivalences ((pre r).app B) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_pre_of_geometricWeakEquivalence (isWeaklyContractible_stdSimplex ⦋n⦌) B)
  rw [← constantDegreeDiagram_pre (B := B) r]
  exact simplicialGeometricWeakEquivalences.comp_mem (pointDegreeDiagramIso B).hom _
    (simplicialGeometricWeakEquivalences.of_isIso _) h

private def coreKanInverse (B : SSet.{v}) [B.KanComplex] : B ≅ (equivalenceCore B : SSet.{v}) where
  hom := (equivalenceCoreLiftEquiv B B).symm (𝟙 B)
  inv := (equivalenceCore B).ι
  hom_inv_id := (equivalenceCoreLiftEquiv B B).apply_symm_apply _
  inv_hom_id := by
    apply (cancel_mono (equivalenceCore B).ι).1
    have h : (equivalenceCoreLiftEquiv B B).symm (𝟙 B) ≫ (equivalenceCore B).ι = 𝟙 B :=
      (equivalenceCoreLiftEquiv B B).apply_symm_apply _
    rw [Category.assoc, h,
      Category.comp_id, Category.id_comp]

/-- Diagrams in the actual product fiber with the presheaf component constant. -/
def constantProductDegreeMap (D B A : SSet.{v}) [B.KanComplex] [A.Quasicategory] :
    B ⊗ (equivalenceCore ((ihom D).obj A) : SSet.{v}) ⟶
      (equivalenceCore ((ihom D).obj (B ⊗ A)) : SSet.{v}) :=
  let B' := (ihom D).obj B
  let A' := (ihom D).obj A
  let : B'.KanComplex := inferInstanceAs (((ihom D).obj B).KanComplex)
  let : A'.Quasicategory := functorSimplicialSet_quasicategory D A
  ((constantDegreeDiagram D B ≫ (coreKanInverse B').hom) ⊗ₘ 𝟙 _) ≫
    (CellLikePullback.equivalenceCoreProdIso B' A').inv ≫
      equivalenceCoreMap (ToposSpaceTensoring.ihomProdIso D B A).hom

/-- The constant-diagram product map is a weak equivalence in every simplex degree. -/
theorem constantProductDegreeMap_weakEquivalence (n : ℕ) (B A : SSet.{v})
    [B.KanComplex] [A.Quasicategory] :
    simplicialGeometricWeakEquivalences (constantProductDegreeMap (Δ[n] : SSet.{v}) B A) := by
  let D : SSet.{v} := Δ[n]
  let B' := (ihom D).obj B
  let A' := (ihom D).obj A
  let : B'.KanComplex := inferInstanceAs (((ihom D).obj B).KanComplex)
  let : A'.Quasicategory := functorSimplicialSet_quasicategory D A
  let W := simplicialGeometricWeakEquivalences.{v}
  change W (((constantDegreeDiagram D B ≫ (coreKanInverse B').hom) ⊗ₘ 𝟙 _) ≫
    (CellLikePullback.equivalenceCoreProdIso B' A').inv ≫
      (equivalenceCoreFunctor.mapIso (ToposSpaceTensoring.ihomProdIso D B A)).hom)
  apply W.comp_mem
  · exact simplicialGeometricWeakEquivalences_tensor _ _ (W.comp_mem _ _
      (constantDegreeDiagram_weakEquivalence n B) (W.of_isIso _)) (W.id_mem _)
  · let e := equivalenceCoreFunctor.mapIso (ToposSpaceTensoring.ihomProdIso D B A)
    have hIso : IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
    exact W.comp_mem (CellLikePullback.equivalenceCoreProdIso B' A').inv e.hom
      (W.of_isIso _) (@MorphismProperty.of_isIso _ _ W _ _ _ _ e.hom hIso)

@[reassoc]
private theorem coreMap_comp_local {U V W : SSet.{v}} (f : U ⟶ V) (g : V ⟶ W) :
    equivalenceCoreMap (f ≫ g) = equivalenceCoreMap f ≫ equivalenceCoreMap g :=
  equivalenceCoreFunctor.map_comp f g

@[reassoc]
private theorem coreProd_inv_fst (B A : SSet.{v}) [B.Quasicategory] [A.Quasicategory] :
    (CellLikePullback.equivalenceCoreProdIso B A).inv ≫ equivalenceCoreMap (fst B A) = fst _ _ := by
  let e := CellLikePullback.equivalenceCoreProdIso B A
  have h : e.hom ≫ fst _ _ = equivalenceCoreMap (fst B A) := lift_fst _ _
  rw [← h, Iso.inv_hom_id_assoc]

@[reassoc]
private theorem coreProd_inv_snd (B A : SSet.{v}) [B.Quasicategory] [A.Quasicategory] :
    (CellLikePullback.equivalenceCoreProdIso B A).inv ≫ equivalenceCoreMap (snd B A) = snd _ _ := by
  let e := CellLikePullback.equivalenceCoreProdIso B A
  have h : e.hom ≫ snd _ _ = equivalenceCoreMap (snd B A) := lift_snd _ _
  rw [← h, Iso.inv_hom_id_assoc]

@[reassoc]
private theorem constantProductDegreeMap_fst (D B A : SSet.{v}) [B.KanComplex] [A.Quasicategory] :
    constantProductDegreeMap D B A ≫ equivalenceCoreMap ((ihom D).map (fst B A)) ≫
      (equivalenceCore ((ihom D).obj B)).ι = fst _ _ ≫ constantDegreeDiagram D B := by
  let : ((ihom D).obj B).KanComplex := inferInstance
  let : ((ihom D).obj A).Quasicategory := functorSimplicialSet_quasicategory D A
  simp only [constantProductDegreeMap, Category.assoc]
  rw [← coreMap_comp_local_assoc, ToposSpaceTensoring.ihomProdIso_hom_comp_fst,
    coreProd_inv_fst_assoc ((ihom D).obj B) ((ihom D).obj A), tensorHom_fst_assoc]
  change fst _ _ ≫ constantDegreeDiagram D B ≫
    (coreKanInverse ((ihom D).obj B)).hom ≫ (coreKanInverse ((ihom D).obj B)).inv = _
  rw [Iso.hom_inv_id, Category.comp_id]

@[reassoc]
private theorem constantProductDegreeMap_snd (D B A : SSet.{v}) [B.KanComplex] [A.Quasicategory] :
    constantProductDegreeMap D B A ≫ equivalenceCoreMap ((ihom D).map (snd B A)) = snd _ _ := by
  let : ((ihom D).obj B).KanComplex := inferInstance
  let : ((ihom D).obj A).Quasicategory := functorSimplicialSet_quasicategory D A
  simp only [constantProductDegreeMap, Category.assoc]
  rw [← coreMap_comp_local, ToposSpaceTensoring.ihomProdIso_hom_comp_snd,
    coreProd_inv_snd ((ihom D).obj B) ((ihom D).obj A), tensorHom_snd, Category.comp_id]

@[reassoc]
private theorem constantProductDegreeMap_ι_fst (D B A : SSet.{v})
    [B.KanComplex] [A.Quasicategory] :
    constantProductDegreeMap D B A ≫ (equivalenceCore ((ihom D).obj (B ⊗ A))).ι ≫
      (ihom D).map (fst B A) = fst _ _ ≫ constantDegreeDiagram D B := by
  rw [← equivalenceCoreMap_ι, constantProductDegreeMap_fst]

@[reassoc]
private theorem constantProductDegreeMap_ι_snd (D B A : SSet.{v})
    [B.KanComplex] [A.Quasicategory] :
    constantProductDegreeMap D B A ≫ (equivalenceCore ((ihom D).obj (B ⊗ A))).ι ≫
      (ihom D).map (snd B A) = snd _ _ ≫ (equivalenceCore ((ihom D).obj A)).ι := by
  rw [← equivalenceCoreMap_ι, constantProductDegreeMap_snd_assoc]

/-- The constant-diagram product comparisons commute with every restriction of simplex shape. -/
@[reassoc]
theorem constantProductDegreeMap_pre {D D' : SSet.{v}} (a : D' ⟶ D)
    (B A : SSet.{v}) [B.KanComplex] [A.Quasicategory] :
    (𝟙 B ⊗ₘ equivalenceCoreMap ((pre a).app A)) ≫ constantProductDegreeMap D' B A =
      constantProductDegreeMap D B A ≫ equivalenceCoreMap ((pre a).app (B ⊗ A)) := by
  apply (cancel_mono (equivalenceCore ((ihom D').obj (B ⊗ A))).ι).1
  apply (cancel_mono (ToposSpaceTensoring.ihomProdIso D' B A).inv).1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [ToposSpaceTensoring.ihomProdIso, Category.assoc, lift_fst,
      equivalenceCoreMap_ι_assoc, (pre a).naturality (fst B A) |>.symm,
      constantProductDegreeMap_ι_fst, constantProductDegreeMap_ι_fst_assoc,
      constantDegreeDiagram_pre, tensorHom_fst_assoc, Category.id_comp]
  · simp only [ToposSpaceTensoring.ihomProdIso, Category.assoc, lift_snd,
      (pre a).naturality (snd B A) |>.symm,
      constantProductDegreeMap_ι_snd, constantProductDegreeMap_ι_snd_assoc,
      tensorHom_snd_assoc, equivalenceCoreMap_ι]

private theorem kanComplex_pointedPresheafValue (y : spaces.{u} _⦋0⦌) :
    (pullback pointedSpacesProjection (SSet.const (X := Δ[0]) y)).KanComplex := by
  let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  let p := pullback.snd pointedSpacesProjection (SSet.const (X := Δ[0]) y)
  have hp : leftFibrations p := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  let : Fibration p := fibration_of_leftFibrations_of_kanComplex p hp
  exact isFibrant_of_fibration p

/-- The degree diagram of the given diagonal's literal pointed total receives the product of
the given presheaf's pointed value with the core of the original fiber's degree diagram. -/
def pointedPresheafDiagonalDegreeMap {S J : SSet.{u + 1}} (q : J ⟶ S)
    (b : S ⟶ spaces.{u}) (s : S _⦋0⦌) (hq : InnerFibration q) (D : SSet.{u + 1}) :
    let t := (SSet.const s : Δ[0] ⟶ S)
    let B := pullback pointedSpacesProjection (SSet.const (X := Δ[0]) (b.app (op ⦋0⦌) s))
    let A := pullback q t
    let P := pullback (pullback.snd pointedSpacesProjection (q ≫ b) ≫ q) t
    B ⊗ (equivalenceCore ((ihom D).obj A) : SSet.{u + 1}) ⟶
      (equivalenceCore ((ihom D).obj P) : SSet.{u + 1}) := by
  intro t B A P
  let : InnerFibration q := hq
  let : A.Quasicategory := quasicategory_of_innerFibration (pullback.snd q t)
  let : B.KanComplex := kanComplex_pointedPresheafValue _
  exact constantProductDegreeMap D B A ≫ equivalenceCoreMap ((ihom D).map (pointedPresheafDiagonalFiberIso q b s).inv)

/-- Each comparison into the given total is a weak equivalence. -/
theorem pointedPresheafDiagonalDegreeMap_weakEquivalence {S J : SSet.{u + 1}} (q : J ⟶ S)
    (b : S ⟶ spaces.{u}) (s : S _⦋0⦌) (hq : InnerFibration q) (n : ℕ) :
    simplicialGeometricWeakEquivalences (pointedPresheafDiagonalDegreeMap q b s hq Δ[n]) := by
  let t := (SSet.const s : Δ[0] ⟶ S)
  let B := pullback pointedSpacesProjection (SSet.const (X := Δ[0]) (b.app (op ⦋0⦌) s))
  let A := pullback q t
  let D : SSet.{u + 1} := Δ[n]
  let : InnerFibration q := hq
  let : A.Quasicategory := quasicategory_of_innerFibration (pullback.snd q t)
  let : B.KanComplex := kanComplex_pointedPresheafValue _
  let e := equivalenceCoreFunctor.mapIso ((ihom D).mapIso (pointedPresheafDiagonalFiberIso q b s).symm)
  have hIso : IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  change simplicialGeometricWeakEquivalences (constantProductDegreeMap D B A ≫ e.hom)
  exact simplicialGeometricWeakEquivalences.comp_mem _ e.hom
    (constantProductDegreeMap_weakEquivalence n B A)
    (@MorphismProperty.of_isIso _ _ simplicialGeometricWeakEquivalences _ _ _ _ e.hom hIso)

/-- The comparisons into the same total commute with all simplex operators. -/
theorem pointedPresheafDiagonalDegreeMap_pre {S J D D' : SSet.{u + 1}} (q : J ⟶ S)
    (b : S ⟶ spaces.{u}) (s : S _⦋0⦌) (hq : InnerFibration q) (a : D' ⟶ D) :
    let t := (SSet.const s : Δ[0] ⟶ S)
    let B := pullback pointedSpacesProjection (SSet.const (X := Δ[0]) (b.app (op ⦋0⦌) s))
    let A := pullback q t
    let P := pullback (pullback.snd pointedSpacesProjection (q ≫ b) ≫ q) t
    (𝟙 B ⊗ₘ equivalenceCoreMap ((pre a).app A)) ≫ pointedPresheafDiagonalDegreeMap q b s hq D' =
      pointedPresheafDiagonalDegreeMap q b s hq D ≫ equivalenceCoreMap ((pre a).app P) := by
  intro t B A P
  let : InnerFibration q := hq
  let : A.Quasicategory := quasicategory_of_innerFibration (pullback.snd q t)
  let : B.KanComplex := kanComplex_pointedPresheafValue _
  let e : P ≅ B ⊗ A := pointedPresheafDiagonalFiberIso q b s
  change (𝟙 B ⊗ₘ equivalenceCoreMap ((pre a).app A)) ≫
      (constantProductDegreeMap D' B A ≫ equivalenceCoreMap ((ihom D').map e.inv)) =
    (constantProductDegreeMap D B A ≫ equivalenceCoreMap ((ihom D).map e.inv)) ≫
      equivalenceCoreMap ((pre a).app P)
  rw [constantProductDegreeMap_pre_assoc, Category.assoc, ← coreMap_comp_local,
    ← coreMap_comp_local, (pre a).naturality e.inv]

/-- The comparison commutes with the projection of the literal total to the given index. -/
theorem pointedPresheafDiagonalDegreeMap_index {S J D : SSet.{u + 1}} (q : J ⟶ S)
    (b : S ⟶ spaces.{u}) (s : S _⦋0⦌) (hq : InnerFibration q) :
    let t := (SSet.const s : Δ[0] ⟶ S)
    let A := pullback q t
    let r := pullback.snd pointedSpacesProjection (q ≫ b)
    pointedPresheafDiagonalDegreeMap q b s hq D ≫
        equivalenceCoreMap ((ihom D).map (pullback.fst (r ≫ q) t ≫ r)) =
      snd _ _ ≫ equivalenceCoreMap ((ihom D).map (pullback.fst q t : A ⟶ J)) := by
  intro t A r
  let B := pullback pointedSpacesProjection (SSet.const (X := Δ[0]) (b.app (op ⦋0⦌) s))
  let P := pullback (r ≫ q) t
  let e : P ≅ B ⊗ A := pointedPresheafDiagonalFiberIso q b s
  let : InnerFibration q := hq
  let : A.Quasicategory := quasicategory_of_innerFibration (pullback.snd q t)
  let : B.KanComplex := kanComplex_pointedPresheafValue _
  have he : e.inv ≫ pullback.fst (r ≫ q) t ≫ r = snd B A ≫ pullback.fst q t := by
    rw [← pointedPresheafDiagonalFiberIso_hom_snd q b s, Iso.inv_hom_id_assoc]
  change (constantProductDegreeMap D B A ≫ equivalenceCoreMap ((ihom D).map e.inv)) ≫
      equivalenceCoreMap ((ihom D).map (pullback.fst (r ≫ q) t ≫ r)) =
    snd _ _ ≫ equivalenceCoreMap ((ihom D).map (pullback.fst q t))
  rw [Category.assoc, ← coreMap_comp_local, ← Functor.map_comp, he, Functor.map_comp, coreMap_comp_local,
    constantProductDegreeMap_snd_assoc]

end
end HigherToposTheory
