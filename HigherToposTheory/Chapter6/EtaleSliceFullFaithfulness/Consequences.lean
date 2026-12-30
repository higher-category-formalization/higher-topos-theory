module

public import HigherToposTheory.Chapter2.OppositeColimitDiagrams
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Base
public import HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Theorem
public import HigherToposTheory.Chapter6.EtaleSliceFunctor
public import HigherToposTheory.Chapter6.LTopEtaleDuality

import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
import HigherToposTheory.Chapter2.OvercategoryChange
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter6.LTopEdges
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Downstream consequences of HTT Remark 6.3.5.10

This module derives all downstream consequences of
[HTT Remark 6.3.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=637)
(Lurie, *Higher Topos Theory*, April 9, 2017, printed p. 619, PDF p. 637), unconditionally from
`isFullyFaithful_etaleSliceFunctor` (`Theorem.lean`) for the coherent étale slice functor
`EtaleSliceFunctor.etaleSliceFunctor hX : (sliceBase X)ᵒᵖ ⟶ (lTopEt)_{X/}`
(Hub `#4991`, Book `#2460`).

## Main results

1. **Subcomplex identification & mounted transport** (`etaleSliceFunctor_lTopEt_eq`,
   `etaleSliceFunctor_lTopEt_iso`, `etaleUndercategoryIsoMounted`, `mountedEtaleSliceFunctor`,
   `etaleSliceLTopEmbedding`): strictly identifies `EtaleSliceFunctor.lTopEt` with the mounted
   `HigherToposTheory.lTopEt` (`LTopEtaleDuality`) and transports `(lTopEt)_{X/}` to the mounted
   `LTop^ét` and `LTop` APIs.
2. **Categorical equivalences `(sliceBase X)ᵒᵖ ≃ (lTopEt)_{X/}`**
   (`isCategoricalEquivalence_etaleSliceFunctor`, `categoricalEquivalences_etaleSliceFunctor`,
   `isCategoricalEquivalence_mountedEtaleSliceFunctor`,
   `categoricalEquivalences_mountedEtaleSliceFunctor`): combines full faithfulness with
   `EtaleSliceFunctor.isEssentiallySurjective_etaleSliceFunctor`.
3. **Fully faithful embedding `(sliceBase X)ᵒᵖ ↪ LTop_{X/}` and essential image**
   (`isFullyFaithful_etaleSliceLTopEmbedding`, `essImage_etaleSliceLTopEmbedding_iff`,
   `categoricalEquivalences_etaleSliceLTopToFullSub`): identifies the essential image in `LTop_{X/}`
   with the étale geometric morphisms `f^* : X ⟶ Y` (via HTT Corollary 6.3.5.9).
4. **Opposite embedding `sliceBase X ↪ (LTopᵒᵖ)_{/X}` and essential image**
   (`categoricalEquivalences_etaleSliceLTopEtOpFunctor`,
   `isFullyFaithful_etaleSliceLTopOpEmbedding`, `essImage_etaleSliceLTopOpEmbedding_iff`,
   `categoricalEquivalences_etaleSliceLTopOpToFullSub`): realizes the printed statement of
   Remark 6.3.5.10 embedding `X` fully faithfully into `(LTopᵒᵖ)_{/X}` with essential image the
   étale ∞-topoi over `X`.
5. **Mounted `RTop^ét` equivalence and `RTop_{/X}` embedding**
   (`categoricalEquivalences_etaleSliceRTopFunctor`, `isFullyFaithful_etaleSliceRTopEmbedding`,
   `essImage_etaleSliceRTopEmbedding_iff`, `categoricalEquivalences_etaleSliceRTopToFullSub`,
   `categoricalEquivalences_rTopEtOvercategoryToFullSub`): transports along the mounted duality
   `(LTop^ét)ᵒᵖ ≃ RTop^ét` and `LTopᵒᵖ ≃ RTop` (`LTopEtaleDuality`, `LTopRTopDuality`) to give
   `sliceBase X ≃ (rTopEt)_{/X}` and the fully faithful embedding `sliceBase X ↪ RTop_{/X}` whose
   essential image consists of the étale geometric morphisms `Y ⟶ X`.
6. **Universal transfer to arbitrary slice lifts** (`isFullyFaithful_of_sliceLift`,
   `categoricalEquivalences_of_sliceLift`, `isFullyFaithful_of_mountedSliceLift`,
   `categoricalEquivalences_of_mountedSliceLift`): transfers full faithfulness and categorical
   equivalence via `EtaleSliceFunctor.exists_baseTwist_areHomotopic_of_sliceLift` to any competing
   slice lift classifying `targetEval X : Fun(Δ¹, X) ⟶ X` with an equivalence at a final object.

## Relation to `ToposShape.ActualSliceFullFaithfulness` (`#2633`)

`HigherToposTheory.Chapter7.ToposShape.ActualSliceFullFaithfulness` proves full faithfulness of
the slice classifier `spaces.{u} ⟶ (LTop.{u})ᵒᵖ` (`isFullyFaithful_actualSliceOppositeBase`) and
`spaces.{u} ⟶ rTop.{u}` (`isFullyFaithful_representableSliceFunctor`) into the **bare**
∞-categories `LTopᵒᵖ` and `RTop` specifically for `X = spaces.{u}`, using the `spaces`-specific
initiality/finality property (`LTop_{S/} ≃ LTop` and `RTop_{/S} ≃ RTop`). For a general ∞-topos
`X`, bare `Xᵒᵖ ⟶ LTop` / `X ⟶ RTop` fails full faithfulness (witnessed by
`EtaleSliceFunctor.twoPointsFiberSwap_regression`); HTT Remark 6.3.5.10 requires the lifted
undercategory/overcategory embeddings `(sliceBase X)ᵒᵖ ↪ LTop_{X/}`,
`sliceBase X ↪ (LTopᵒᵖ)_{/X}`, and `sliceBase X ↪ RTop_{/X}` established here.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MorphismProperty Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Classical Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.EtaleSliceFullFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Mounted `LTop^ét` inclusion & vertex compatibility -/

section SubcomplexIdentification

/-- `lTopVertex (LTopStrict.of hX)` (`LTopEdges`) agrees strictly with `lTopVertexOf hX`
(`LTopRTopDuality`). -/
theorem lTopVertex_of_eq_lTopVertexOf {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    lTopVertex (LTopStrict.of hX) = lTopVertexOf hX := by
  apply Subtype.ext
  apply catInfinity.vertexEquiv.injective
  have hL : catInfinity.vertexEquiv (LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (LTopStrict.of hX))) =
      (LTopStrict.of hX).val :=
    vertexEquiv_lTopVertex (LTopStrict.of hX)
  have hR : catInfinity.vertexEquiv (lTopVertexOf hX).1 = ⟨X, hX.quasicategory⟩ :=
    Equiv.apply_symm_apply catInfinity.vertexEquiv _
  exact hL.trans hR.symm

/-- The canonical inclusion from the mounted `(HigherToposTheory.lTopEt)_{X/}` into `LTop_{X/}`. -/
@[expose] def mountedEtaleUndercategoryInclusion {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    simplicialUndercategory (SSet.const (mountedEtaleVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (HigherToposTheory.lTopEt.{u} : SSet.{u + 2})) ⟶
      simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
        (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})) :=
  simplicialUndercategoryChange (SSet.const (mountedEtaleVertex hX)) (𝟙 _)
    HigherToposTheory.lTopEt.{u}.ι
    (by rw [Category.id_comp, SSet.const_comp]; exact congrArg SSet.const (mountedEtaleVertex_val hX))

theorem etaleUndercategoryIsoMounted_hom_comp_inclusion {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (etaleUndercategoryIsoMounted hX).hom ≫ mountedEtaleUndercategoryInclusion hX =
      etaleUndercategoryInclusion hX := by
  apply (simplicialUndercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [mountedEtaleUndercategoryInclusion, simplicialUndercategoryHomEquiv_change,
    ← Category.id_comp (etaleUndercategoryIsoMounted hX).hom,
    etaleUndercategoryIsoMounted, simplicialUndercategoryHomEquiv_change]
  simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
  rw [etaleSliceFunctor_lTopEt_iso_hom_comp_ι]
  have hEq : (simplicialUndercategoryHomEquiv _ _ (etaleUndercategoryInclusion hX)).val =
      (simplicialUndercategoryHomEquiv _ _ (𝟙 _)).val ≫ EtaleSliceFunctor.lTopEt.{u}.ι := by
    have h1 : ∀ (q : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
        (hq : (SSet.const (etaleVertex hX) : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫
          EtaleSliceFunctor.lTopEt.{u}.ι = q),
        (simplicialUndercategoryHomEquiv q _
          (simplicialUndercategoryPostcomp (SSet.const (etaleVertex hX))
            EtaleSliceFunctor.lTopEt.{u}.ι ≫
            eqToHom (congrArg simplicialUndercategory hq))).val =
        (simplicialUndercategoryHomEquiv _ _ (𝟙 _)).val ≫ EtaleSliceFunctor.lTopEt.{u}.ι := by
      rintro q rfl
      rw [eqToHom_refl, Category.comp_id, ← Category.id_comp (simplicialUndercategoryPostcomp _ _),
        simplicialUndercategoryHomEquiv_postcomp]
    exact h1 _ (SSet.const_comp (etaleVertex hX) EtaleSliceFunctor.lTopEt.{u}.ι)
  exact hEq.symm

theorem mountedEtaleSliceFunctor_comp_inclusion {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    mountedEtaleSliceFunctor hX ≫ mountedEtaleUndercategoryInclusion hX =
      etaleSliceLTopEmbedding hX := by
  rw [mountedEtaleSliceFunctor, Category.assoc,
    etaleUndercategoryIsoMounted_hom_comp_inclusion, etaleSliceLTopEmbedding]

end SubcomplexIdentification

/-! ### Section 2: General helpers and opposite point-slice duality -/

section Helpers

private theorem delta_yonedaEquiv_conseq {S : SSet.{v}} {n : ℕ} (i : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{v}) ⟶ S) :
    S.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (stdSimplex.δ i ≫ f) := by
  change S.map (SimplexCategory.δ i).op (SSet.yonedaEquiv f) = _
  rw [SSet.yonedaEquiv_naturality]
  rfl

private theorem opObjEquiv_yonedaEquiv_map_op {S : SSet.{v}} {d : SimplexCategory}
    (f : (stdSimplex.{v}).obj d ⟶ S) :
    opObjEquiv (SSet.yonedaEquiv ((stdSimplex.opIso.{v} d).inv ≫ opFunctor.map f)) =
      SSet.yonedaEquiv f :=
  (congrArg opObjEquiv (yonedaEquiv_map_op f)).trans (Equiv.apply_symm_apply _ _)

private theorem mapHomotopyCategory_comp_eq {A B C : SSet.{v}} (f : A ⟶ B) (g : B ⟶ C) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

private theorem isFullyFaithful_of_categoricalEquivalences {A B : SSet.{v}} {f : A ⟶ B}
    (hf : SSet.categoricalEquivalences f) : SimplicialMap.IsFullyFaithful f :=
  ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf)).1

private theorem categoricalEquivalences_of_areHomotopic {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] {f g : A ⟶ B}
    (hf : SSet.categoricalEquivalences f) (h : AreHomotopic f g) :
    SSet.categoricalEquivalences g := by
  obtain ⟨r, hfr, hrf⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at hfr hrf
  exact (categoricalEquivalences_iff_exists_inverse g).2 ⟨r,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((h.symm.comp_right r).trans hfr),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((h.symm.comp_left r).trans hrf)⟩

private theorem essSurj_of_categoricalEquivalences {A B : SSet.{v}}
    {f : A ⟶ B} (hf : SSet.categoricalEquivalences f) :
    (mapHomotopyCategory f).EssSurj :=
  ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf)).2

private theorem nonempty_iso_op_of_nonempty_iso {C : SSet.{v}} [C.Quasicategory]
    {x y : C _⦋0⦌} (h : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y)) :
    Nonempty (HomotopyCategory.mk (opObjEquiv.symm x) ≅
      HomotopyCategory.mk (opObjEquiv.symm y)) := by
  obtain ⟨e⟩ := h
  obtain ⟨J, hJ₀, hJ₁⟩ := exists_coherentIso_of_isomorphic_vertices e
  let flipIso : coherentIso.{v} ⟶ coherentIso.{v}.op :=
    { app d := TypeCat.ofHom fun s ↦
        ComposableArrows.mkOfObjOfMapSucc (fun i ↦ s.obj i.rev) (fun _ ↦ ⟨⟩)
      naturality _ _ _ := by
        ext s
        refine CategoryTheory.Functor.ext (fun i ↦ congrArg s.obj (Fin.rev_rev _).symm)
          (fun _ _ _ ↦ Subsingleton.elim _ _) }
  let J' : coherentIso.{v} ⟶ C.op := flipIso ≫ opFunctor.map J
  have hFlip (v : coherentIso.{v} _⦋0⦌) :
      flipIso.app (op ⦋0⦌) v = opObjEquiv.symm v := by
    apply opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact ComposableArrows.ext₀ rfl
  have hJ'₀ : J'.app (op ⦋0⦌) coherentIso.x₀ = opObjEquiv.symm x := by
    change (opFunctor.map J).app (op ⦋0⦌) (flipIso.app (op ⦋0⦌) coherentIso.x₀) = _
    rw [hFlip]
    exact congrArg opObjEquiv.symm hJ₀
  have hJ'₁ : J'.app (op ⦋0⦌) coherentIso.x₁ = opObjEquiv.symm y := by
    change (opFunctor.map J).app (op ⦋0⦌) (flipIso.app (op ⦋0⦌) coherentIso.x₁) = _
    rw [hFlip]
    exact congrArg opObjEquiv.symm hJ₁
  have := coherentIso_kanComplex.{v}
  have : IsIso (homMk coherentIso.hom.{v}) :=
    (homotopyCategory_isGroupoid_of_kanComplex (X := coherentIso.{v})).all_isIso _
  let eC : HomotopyCategory.mk coherentIso.x₀.{v} ≅ HomotopyCategory.mk coherentIso.x₁.{v} :=
    asIso (homMk coherentIso.hom.{v})
  exact ⟨eqToIso (congrArg HomotopyCategory.mk hJ'₀.symm) ≪≫
    (mapHomotopyCategory J').mapIso eC ≪≫
    eqToIso (congrArg HomotopyCategory.mk hJ'₁)⟩

private theorem nonempty_iso_op_iff {C : SSet.{v}} [C.Quasicategory] {x y : C _⦋0⦌} :
    Nonempty (HomotopyCategory.mk (opObjEquiv.symm x) ≅
      HomotopyCategory.mk (opObjEquiv.symm y)) ↔
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  refine ⟨fun h ↦ ?_, nonempty_iso_op_of_nonempty_iso⟩
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨eOp⟩ := nonempty_iso_op_of_nonempty_iso h
  let φ := opFunctorCompOpFunctorIso.hom.app C
  have hApp (z : C _⦋0⦌) : φ.app (op ⦋0⦌) (opObjEquiv.symm (opObjEquiv.symm z)) = z := rfl
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hApp x).symm) ≪≫
    (mapHomotopyCategory φ).mapIso eOp ≪≫
    eqToIso (congrArg HomotopyCategory.mk (hApp y))⟩

private theorem categoricalEquivalences_toFullSub_of_essImage {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] (P : ObjectProperty B.HomotopyCategory)
    {g : A ⟶ (fullSubcategory B P : SSet.{v})}
    (hff : SimplicialMap.IsFullyFaithful (g ≫ (fullSubcategory B P).ι))
    (hEss : ∀ y : B.HomotopyCategory,
      P y → (mapHomotopyCategory (g ≫ (fullSubcategory B P).ι)).essImage y) :
    SSet.categoricalEquivalences g := by
  let F := fullSubcategory B P
  have : (F : SSet.{v}).Quasicategory := fullSubcategory_quasicategory P
  have hιFF : SimplicialMap.IsFullyFaithful F.ι := isFullyFaithful_fullSubcategory_ι P
  have hgFF : SimplicialMap.IsFullyFaithful g := hff.of_comp hιFF
  have hgES : SimplicialMap.IsEssentiallySurjective g := ⟨fun z ↦ by
    induction z using HomotopyCategory.rec with | mk z₀ =>
    have hz : P (HomotopyCategory.mk z₀.1) := (mem_fullSubcategory_obj_zero P _).1 z₀.2
    obtain ⟨a, ⟨e⟩⟩ := hEss (HomotopyCategory.mk z₀.1) hz
    obtain ⟨ffι⟩ := hιFF.ordinary
    have hcomp : mapHomotopyCategory (g ≫ F.ι) = mapHomotopyCategory g ⋙ mapHomotopyCategory F.ι :=
      mapHomotopyCategory_comp_eq g F.ι
    let e' : (mapHomotopyCategory F.ι).obj ((mapHomotopyCategory g).obj a) ≅
        (mapHomotopyCategory F.ι).obj (HomotopyCategory.mk z₀) :=
      (eqToIso (congrArg (fun G ↦ G.obj a) hcomp.symm)) ≪≫ e
    exact ⟨a, ⟨ffι.preimageIso e'⟩⟩⟩
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences g).1
    ((SimplicialMap.isGeometricEquivalence_iff g).2 ⟨hgFF, hgES⟩)

/-- The edge `p(v) ⟶ x` of `C` underlying a vertex `v` of the overcategory `C_{/x}`. -/
@[expose] def overcategoryVertexEdge {C : SSet.{v}} (x : C _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌) :
    Edge ((simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).app (op ⦋0⦌) v) x :=
  Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryVertexEquiv _ v).val))
    (by
      rw [delta_yonedaEquiv_conseq, ← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        exact congrArg stdSimplex.map (by decide)
      rw [h1, simplicialOvercategoryVertexEquiv_apply_val,
        ← simplicialOvercategoryProjection_homEquiv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
    (by
      rw [delta_yonedaEquiv_conseq, ← Category.assoc]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        exact congrArg stdSimplex.map (by decide)
      rw [h0, (simplicialOvercategoryVertexEquiv _ _).property, SSet.yonedaEquiv_const])

private def undercategory_edge_compStruct {C : SSet.{v}} (x : C _⦋0⦌)
    {u v : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌}
    (α : Edge u v) :
    Edge.CompStruct (undercategoryVertexEdge x u)
      (α.map (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)))
      (undercategoryVertexEdge x v) := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := SSet.const x
  let αm : (Δ[1] : SSet.{v}) ⟶ simplicialUndercategory p := SSet.yonedaEquiv.symm α.edge
  let g : simplicialJoin (Δ[0] : SSet.{v}) Δ[1] ⟶ C :=
    (simplicialUndercategoryHomEquiv p Δ[1] αm).val
  let τ : C _⦋2⦌ := SSet.yonedaEquiv ((simplicialJoinStdIso 0 1).inv ≫ g)
  have hδ₂ : C.δ 2 τ = (undercategoryVertexEdge x u).edge := by
    rw [delta_yonedaEquiv_conseq, ← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{v} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    have hId0 : stdSimplex.{v}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{v}) := stdSimplex.{v}.map_id ⦋0⦌
    rw [hId0] at hNat
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have hEq : stdSimplex.δ (2 : Fin 3) =
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) :=
        congrArg stdSimplex.map (by decide)
      rw [hEq]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [h2, Category.assoc]
    have hαu : stdSimplex.δ (1 : Fin 2) ≫ αm = SSet.yonedaEquiv.symm u := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_conseq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact α.src_eq
    have hVal := simplicialUndercategoryHomEquiv_naturality p (stdSimplex.δ (1 : Fin 2)) αm
    rw [hαu] at hVal
    dsimp only [g]
    rw [← hVal, ← simplicialUndercategoryVertexEquiv_apply_val]
    rfl
  have hδ₁ : C.δ 1 τ = (undercategoryVertexEdge x v).edge := by
    rw [delta_yonedaEquiv_conseq, ← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{v} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    have hId0 : stdSimplex.{v}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{v}) := stdSimplex.{v}.map_id ⦋0⦌
    rw [hId0] at hNat
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have hEq : stdSimplex.δ (1 : Fin 3) =
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) :=
        congrArg stdSimplex.map (by decide)
      rw [hEq]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [h1, Category.assoc]
    have hαv : stdSimplex.δ (0 : Fin 2) ≫ αm = SSet.yonedaEquiv.symm v := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_conseq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact α.tgt_eq
    have hVal := simplicialUndercategoryHomEquiv_naturality p (stdSimplex.δ (0 : Fin 2)) αm
    rw [hαv] at hVal
    dsimp only [g]
    rw [← hVal, ← simplicialUndercategoryVertexEquiv_apply_val]
    rfl
  have hδ₀ : C.δ 0 τ = (α.map (simplicialUndercategoryProjection p)).edge := by
    rw [delta_yonedaEquiv_conseq, ← Category.assoc]
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{v}) Δ[1] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    rw [h0]
    dsimp only [g]
    rw [← simplicialUndercategoryProjection_homEquiv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  exact ⟨τ, hδ₂, hδ₀, hδ₁⟩

private def overcategory_edge_compStruct {C : SSet.{v}} (x : C _⦋0⦌)
    {u v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌}
    (α : Edge u v) :
    Edge.CompStruct
      (α.map (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)))
      (overcategoryVertexEdge x v)
      (overcategoryVertexEdge x u) := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := SSet.const x
  let αm : (Δ[1] : SSet.{v}) ⟶ simplicialOvercategory p := SSet.yonedaEquiv.symm α.edge
  let g : simplicialJoin (Δ[1] : SSet.{v}) Δ[0] ⟶ C :=
    (simplicialOvercategoryHomEquiv p Δ[1] αm).val
  let τ : C _⦋2⦌ := SSet.yonedaEquiv ((simplicialJoinStdIso 1 0).inv ≫ g)
  have hδ₂ : C.δ 2 τ = (α.map (simplicialOvercategoryProjection p)).edge := by
    rw [delta_yonedaEquiv_conseq, ← Category.assoc]
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{v}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
    rw [h2]
    dsimp only [g]
    rw [← simplicialOvercategoryProjection_homEquiv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hδ₀ : C.δ 0 τ = (overcategoryVertexEdge x v).edge := by
    rw [delta_yonedaEquiv_conseq, ← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{v} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    have hId0 : stdSimplex.{v}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{v}) := stdSimplex.{v}.map_id ⦋0⦌
    rw [hId0] at hNat
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{v})) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have hEq : stdSimplex.δ (0 : Fin 3) =
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)) :=
        congrArg stdSimplex.map (by decide)
      rw [hEq]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [h0, Category.assoc]
    have hαv : stdSimplex.δ (0 : Fin 2) ≫ αm = SSet.yonedaEquiv.symm v := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_conseq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact α.tgt_eq
    have hVal := simplicialOvercategoryHomEquiv_naturality p (stdSimplex.δ (0 : Fin 2)) αm
    rw [hαv] at hVal
    dsimp only [g]
    rw [← hVal, ← simplicialOvercategoryVertexEquiv_apply_val]
    rfl
  have hδ₁ : C.δ 1 τ = (overcategoryVertexEdge x u).edge := by
    rw [delta_yonedaEquiv_conseq, ← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{v} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
    have hId0 : stdSimplex.{v}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{v}) := stdSimplex.{v}.map_id ⦋0⦌
    rw [hId0] at hNat
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{v})) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have hEq : stdSimplex.δ (1 : Fin 3) =
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)) :=
        congrArg stdSimplex.map (by decide)
      rw [hEq]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [h1, Category.assoc]
    have hαu : stdSimplex.δ (1 : Fin 2) ≫ αm = SSet.yonedaEquiv.symm u := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_conseq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact α.src_eq
    have hVal := simplicialOvercategoryHomEquiv_naturality p (stdSimplex.δ (1 : Fin 2)) αm
    rw [hαu] at hVal
    dsimp only [g]
    rw [← hVal, ← simplicialOvercategoryVertexEquiv_apply_val]
    rfl
  exact ⟨τ, hδ₂, hδ₀, hδ₁⟩

private theorem joinExtensionsOpIso_postcomp {K C D : SSet.{v}} (p : K ⟶ C) (q : C ⟶ D) :
    opFunctor.map (joinExtensionsPostcomp p q) ≫ (joinExtensionsOpIso (p ≫ q)).hom =
      (joinExtensionsOpIso p).hom ≫
        leftJoinExtensionsPostcomp (opFunctor.map p) (opFunctor.map q) ≫
        eqToHom (congrArg leftJoinExtensions (opFunctor.map_comp p q).symm) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply Under.UnderMorphism.ext
  have heq : ∀ {r r' : K.op ⟶ D.op} (h : r = r') (x : (leftJoinExtensions r).obj d),
      ((eqToHom (congrArg leftJoinExtensions h)).app d x).right = x.right := by
    rintro r _ rfl x; rfl
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [heq (opFunctor.map_comp p q).symm, joinExtensionsOpIso_hom_app_right]
  change (oppositeUnderJoinSimplexIso K d.unop).inv ≫
      opFunctor.map ((SSet.opObjEquiv s).right ≫ q) =
    ((joinExtensionsOpIso p).hom.app d s).right ≫ opFunctor.map q
  rw [joinExtensionsOpIso_hom_app_right, opFunctor.map_comp, Category.assoc]

private theorem simplicialUndercategoryOpIso_postcomp {K C D : SSet.{v}} (p : K ⟶ C) (q : C ⟶ D) :
    opFunctor.map (simplicialUndercategoryPostcomp p q) ≫ (simplicialUndercategoryOpIso (p ≫ q)).hom =
      (simplicialUndercategoryOpIso p).hom ≫
        simplicialOvercategoryPostcomp (opFunctor.map p) (opFunctor.map q) ≫
        eqToHom (congrArg simplicialOvercategory (opFunctor.map_comp p q).symm) := by
  let iU_p := simplicialUndercategoryIsoShared p
  let iU_pq := simplicialUndercategoryIsoShared (p ≫ q)
  let iO_p := simplicialOvercategoryIsoShared (opFunctor.map p)
  let iO_pq := simplicialOvercategoryIsoShared (opFunctor.map (p ≫ q))
  let iO_p_q := simplicialOvercategoryIsoShared (opFunctor.map p ≫ opFunctor.map q)
  have h1 : opFunctor.map (simplicialUndercategoryPostcomp p q) ≫ opFunctor.map iU_pq.hom =
      opFunctor.map iU_p.hom ≫ opFunctor.map (joinExtensionsPostcomp p q) := by
    rw [← opFunctor.map_comp, ← opFunctor.map_comp, simplicialUndercategoryIsoShared_postcomp]
  have h2 : simplicialOvercategoryPostcomp (opFunctor.map p) (opFunctor.map q) ≫ iO_p_q.hom =
      iO_p.hom ≫ leftJoinExtensionsPostcomp (opFunctor.map p) (opFunctor.map q) :=
    simplicialOvercategoryIsoShared_postcomp (opFunctor.map p) (opFunctor.map q)
  have h3 : eqToHom (congrArg leftJoinExtensions (opFunctor.map_comp p q).symm) ≫ iO_pq.inv =
      iO_p_q.inv ≫ eqToHom (congrArg simplicialOvercategory (opFunctor.map_comp p q).symm) := by
    have key : ∀ {r r' : K.op ⟶ D.op} (h : r = r'),
        eqToHom (congrArg leftJoinExtensions h) ≫ (simplicialOvercategoryIsoShared r').inv =
        (simplicialOvercategoryIsoShared r).inv ≫ eqToHom (congrArg simplicialOvercategory h) := by
      rintro r _ rfl; simp
    exact key (opFunctor.map_comp p q).symm
  have h2' : leftJoinExtensionsPostcomp (opFunctor.map p) (opFunctor.map q) ≫ iO_p_q.inv =
      iO_p.inv ≫ simplicialOvercategoryPostcomp (opFunctor.map p) (opFunctor.map q) := by
    rw [Iso.comp_inv_eq, Category.assoc, h2, Iso.inv_hom_id_assoc]
  dsimp only [simplicialUndercategoryOpIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  calc (opFunctor.map (simplicialUndercategoryPostcomp p q) ≫ opFunctor.map iU_pq.hom) ≫
        (joinExtensionsOpIso (p ≫ q)).hom ≫ iO_pq.inv
      = opFunctor.map iU_p.hom ≫ (opFunctor.map (joinExtensionsPostcomp p q) ≫
        (joinExtensionsOpIso (p ≫ q)).hom) ≫ iO_pq.inv := by
        rw [h1]; simp only [Category.assoc]
    _ = opFunctor.map iU_p.hom ≫ (joinExtensionsOpIso p).hom ≫
        (leftJoinExtensionsPostcomp (opFunctor.map p) (opFunctor.map q) ≫
          (eqToHom (congrArg leftJoinExtensions (opFunctor.map_comp p q).symm) ≫ iO_pq.inv)) := by
        rw [joinExtensionsOpIso_postcomp]; simp only [Category.assoc]
    _ = opFunctor.map iU_p.hom ≫ (joinExtensionsOpIso p).hom ≫
        ((leftJoinExtensionsPostcomp (opFunctor.map p) (opFunctor.map q) ≫ iO_p_q.inv) ≫
          eqToHom (congrArg simplicialOvercategory (opFunctor.map_comp p q).symm)) := by
        rw [h3]; simp only [Category.assoc]
    _ = (opFunctor.map iU_p.hom ≫ (joinExtensionsOpIso p).hom ≫ iO_p.inv) ≫
        simplicialOvercategoryPostcomp (opFunctor.map p) (opFunctor.map q) ≫
        eqToHom (congrArg simplicialOvercategory (opFunctor.map_comp p q).symm) := by
        rw [h2']; simp only [Category.assoc]

/-- Strict isomorphism `(C_{x/})ᵒᵖ ≅ (Cᵒᵖ)_{/xᵒᵖ}` between the opposite of a point undercategory
and the corresponding point overcategory in `Cᵒᵖ`. -/
@[expose] def simplicialUndercategoryPointOpIso {C : SSet.{v}} (x : C _⦋0⦌) :
    (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).op ≅
      simplicialOvercategory (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{v}) ⟶ C.op) := by
  have hInv : (stdSimplex.opIso.{v} ⦋0⦌).inv ≫
      opFunctor.map (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) =
      SSet.const (opObjEquiv.symm x) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  have hHom : (stdSimplex.opIso.{v} ⦋0⦌).hom ≫
      (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{v}) ⟶ C.op) =
      opFunctor.map (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) := by
    rw [← hInv, Iso.hom_inv_id_assoc]
  let eReindex : simplicialOvercategory (opFunctor.map (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) ≅
      simplicialOvercategory (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{v}) ⟶ C.op) :=
    { hom := simplicialOvercategoryChange _ (stdSimplex.opIso.{v} ⦋0⦌).inv (𝟙 C.op)
        (by rw [Category.comp_id]; exact hInv)
      inv := simplicialOvercategoryChange _ (stdSimplex.opIso.{v} ⦋0⦌).hom (𝟙 C.op)
        (by rw [Category.comp_id]; exact hHom)
      hom_inv_id := by
        apply (simplicialOvercategoryHomEquiv _ _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change,
          ← Category.id_comp (simplicialOvercategoryChange _ (stdSimplex.opIso.{v} ⦋0⦌).inv (𝟙 C.op) _),
          simplicialOvercategoryHomEquiv_change]
        simp only [Category.comp_id, ← Category.assoc, ← Functor.map_comp, prod_comp,
          Iso.hom_inv_id, ← prod_id]
        rw [CategoryTheory.Functor.map_id, Category.id_comp]
      inv_hom_id := by
        apply (simplicialOvercategoryHomEquiv _ _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change,
          ← Category.id_comp (simplicialOvercategoryChange _ (stdSimplex.opIso.{v} ⦋0⦌).hom (𝟙 C.op) _),
          simplicialOvercategoryHomEquiv_change]
        simp only [Category.comp_id, ← Category.assoc, ← Functor.map_comp, prod_comp,
          Iso.inv_hom_id, ← prod_id]
        rw [CategoryTheory.Functor.map_id, Category.id_comp] }
  exact simplicialUndercategoryOpIso (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) ≪≫ eReindex

/-- Under `simplicialUndercategoryPointOpIso x`, the underlying 1-simplex in `Cᵒᵖ` of the image of
`vᵒᵖ` is literally `opObjEquiv.symm` of the underlying 1-simplex of `v` in `C`. -/
theorem simplicialUndercategoryPointOpIso_edge {C : SSet.{v}} (x : C _⦋0⦌)
    (v : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌) :
    opObjEquiv (overcategoryVertexEdge (opObjEquiv.symm x)
      ((simplicialUndercategoryPointOpIso x).hom.app (op ⦋0⦌) (opObjEquiv.symm v))).edge =
      (undercategoryVertexEdge x v).edge := by
  let p := (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)
  let c := (simplicialUndercategoryOpIso p).hom.app (op ⦋0⦌) (opObjEquiv.symm v)
  have hCone : (simplicialOvercategoryVertexEquiv (opFunctor.map p) c).val =
      oppositeCoconeDiagram (simplicialUndercategoryVertexEquiv p v).val :=
    simplicialUndercategoryOpIso_coneDiagram p v
  have hVal : (simplicialOvercategoryVertexEquiv (SSet.const (opObjEquiv.symm x))
      ((simplicialUndercategoryPointOpIso x).hom.app (op ⦋0⦌) (opObjEquiv.symm v))).val =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv) ≫
        oppositeCoconeDiagram (simplicialUndercategoryVertexEquiv p v).val := by
    rw [simplicialOvercategoryVertexEquiv_apply_val]
    have hcomp : SSet.yonedaEquiv.symm ((simplicialUndercategoryPointOpIso x).hom.app (op ⦋0⦌)
        (opObjEquiv.symm v)) = SSet.yonedaEquiv.symm c ≫
        simplicialOvercategoryChange (opFunctor.map p) (stdSimplex.opIso.{v} ⦋0⦌).inv (𝟙 C.op)
          (by rw [Category.comp_id]; apply SSet.yonedaEquiv.injective;
              rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    rw [hcomp, simplicialOvercategoryHomEquiv_change, Category.comp_id,
      ← simplicialOvercategoryVertexEquiv_apply_val, hCone]
  have hJoinOp : (simplicialJoinStdIso.{v} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv) ≫
      (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv =
      (stdSimplex.opIso.{v} ⦋1⦌).inv ≫ opFunctor.map (simplicialJoinStdIso.{v} 0 0).inv := by
    let eL : (Δ[1] : SSet.{v}) ⟶ (simplicialJoin (Δ[0] : SSet.{v}) Δ[0]).op :=
      (simplicialJoinStdIso.{v} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv) ≫
        (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv
    let eR : (Δ[1] : SSet.{v}) ⟶ (simplicialJoin (Δ[0] : SSet.{v}) Δ[0]).op :=
      (stdSimplex.opIso.{v} ⦋1⦌).inv ≫ opFunctor.map (simplicialJoinStdIso.{v} 0 0).inv
    change eL = eR
    have hIso : eL ≫ opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom =
        eR ≫ opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom := by
      have hR : eR ≫ opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom =
          (stdSimplex.opIso.{v} ⦋1⦌).inv := by
        dsimp only [eR]
        rw [Category.assoc, ← opFunctor.map_comp, Iso.inv_hom_id, opFunctor.map_id, Category.comp_id]
      rw [hR]
      -- Two maps `f, g : Δ[1] ⟶ (Δ[1]).op` agree iff their two vertices (`δ 1 ≫ _` and `δ 0 ≫ _`) agree!
      have hEndExt : ∀ (f g : (Δ[1] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}).op),
          stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g →
          stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2) ≫ g → f = g := by
        intro f g h1 h0
        apply SSet.yonedaEquiv.injective
        apply opObjEquiv.injective
        apply stdSimplex.ext; intro i
        have hPt (k : Fin 2) (h : (Δ[1] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}).op) :
            (stdSimplex.objEquiv (opObjEquiv (SSet.yonedaEquiv h))).toOrderHom k.rev =
            (stdSimplex.objEquiv (opObjEquiv (SSet.yonedaEquiv
              (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) ≫ h)))).toOrderHom 0 := by
          rw [← SSet.yonedaEquiv_naturality]
          rfl
        have h1' := congrArg (fun a ↦ (stdSimplex.objEquiv (opObjEquiv (SSet.yonedaEquiv a))).toOrderHom 0) h1
        have h0' := congrArg (fun a ↦ (stdSimplex.objEquiv (opObjEquiv (SSet.yonedaEquiv a))).toOrderHom 0) h0
        have hc0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = stdSimplex.δ (1 : Fin 2) :=
          congrArg stdSimplex.map (by decide)
        have hc1 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) = stdSimplex.δ (0 : Fin 2) :=
          congrArg stdSimplex.map (by decide)
        fin_cases i
        · have p1 := hPt 1 f; have q1 := hPt 1 g
          rw [hc1] at p1 q1
          exact p1.trans (h0'.trans q1.symm)
        · have p0 := hPt 0 f; have q0 := hPt 0 g
          rw [hc0] at p0 q0
          exact p0.trans (h1'.trans q0.symm)
      apply hEndExt
      · have hStep : stdSimplex.δ (1 : Fin 2) ≫ eL =
            (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0]) := by
          dsimp only [eL]
          rw [← Category.assoc, ← Category.assoc]
          have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
              simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] := by
            rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
            exact congrArg stdSimplex.map (by decide)
          rw [h1, simplicialJoinInl_naturality, Category.id_comp]
          change LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}).op ≫
              (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv =
            (stdSimplex.opIso.{v} ⦋0⦌).inv ≫
              opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0])
          rw [Iso.comp_inv_eq, Category.assoc, oppositeUnderJoinSimplexIso_free, Iso.inv_hom_id_assoc]
        rw [← Category.assoc, hStep, Category.assoc, ← opFunctor.map_comp,
          simplicialJoinStdIso_inr]
        change (stdSimplex.opIso.{v} ⦋0⦌).inv ≫
            opFunctor.map (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)) =
          stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ (stdSimplex.opIso.{v} ⦋1⦌).inv
        rw [stdSimplex_opIso_inv_naturality]
        congr 2; congr 1; decide
      · have hStep : stdSimplex.δ (0 : Fin 2) ≫ eL =
            (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0]) := by
          dsimp only [eL]
          rw [← Category.assoc, ← Category.assoc]
          have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
              simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] := by
            rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
            exact congrArg stdSimplex.map (by decide)
          rw [h0, simplicialJoinInr_naturality, Category.assoc]
          have hFix' : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}).op ≫
              (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv =
              opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0]) := by
            rw [Iso.comp_inv_eq]
            exact (oppositeUnderJoinSimplexIso_fixed (Δ[0] : SSet.{v}) ⦋0⦌).symm
          exact congrArg ((stdSimplex.opIso.{v} ⦋0⦌).inv ≫ ·) hFix'
        rw [← Category.assoc, hStep, Category.assoc, ← opFunctor.map_comp,
          simplicialJoinStdIso_inl]
        change (stdSimplex.opIso.{v} ⦋0⦌).inv ≫
            opFunctor.map (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)) =
          stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ (stdSimplex.opIso.{v} ⦋1⦌).inv
        rw [stdSimplex_opIso_inv_naturality]
        congr 2; congr 1; decide
    exact (cancel_mono (opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom)).1 hIso
  change opObjEquiv (SSet.yonedaEquiv ((simplicialJoinStdIso.{v} 0 0).inv ≫
      (simplicialOvercategoryVertexEquiv (SSet.const (opObjEquiv.symm x))
        ((simplicialUndercategoryPointOpIso x).hom.app (op ⦋0⦌) (opObjEquiv.symm v))).val)) =
    SSet.yonedaEquiv ((simplicialJoinStdIso.{v} 0 0).inv ≫
      (simplicialUndercategoryVertexEquiv p v).val)
  rw [hVal, oppositeCoconeDiagram, ← Category.assoc, ← Category.assoc]
  have hJoinOp' : ((simplicialJoinStdIso.{v} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv)) ≫
      (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv =
      (stdSimplex.opIso.{v} ⦋1⦌).inv ≫ opFunctor.map (simplicialJoinStdIso.{v} 0 0).inv := by
    rw [Category.assoc]; exact hJoinOp
  rw [hJoinOp', Category.assoc, ← opFunctor.map_comp]
  exact opObjEquiv_yonedaEquiv_map_op _

/-- Naturality of `simplicialUndercategoryPointOpIso` with respect to postcomposition by any
simplicial map `q : C ⟶ D`. -/
theorem simplicialUndercategoryPointOpIso_naturality {C D : SSet.{v}} (x : C _⦋0⦌) (q : C ⟶ D)
    {y : D _⦋0⦌} (hy : q.app (op ⦋0⦌) x = y) :
    opFunctor.map (simplicialUndercategoryChange (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) (𝟙 _) q
        (by rw [Category.id_comp, SSet.const_comp, hy])) ≫
      (simplicialUndercategoryPointOpIso y).hom =
    (simplicialUndercategoryPointOpIso x).hom ≫
      simplicialOvercategoryChange (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{v}) ⟶ C.op)
        (𝟙 _) (opFunctor.map q) (by
          rw [Category.id_comp, SSet.const_comp]
          exact congrArg (fun z ↦ SSet.const (opObjEquiv.symm z)) hy) := by
  subst hy
  let pX : (Δ[0] : SSet.{v}) ⟶ C := SSet.const x
  let pY : (Δ[0] : SSet.{v}) ⟶ D := SSet.const (q.app (op ⦋0⦌) x)
  have hq : pX ≫ q = pY := SSet.const_comp x q
  have hChangeEq : simplicialUndercategoryChange pX (𝟙 _) q (by rw [Category.id_comp]; exact hq) =
      simplicialUndercategoryPostcomp pX q ≫ eqToHom (congrArg simplicialUndercategory hq) := by
    have key : ∀ (r : (Δ[0] : SSet.{v}) ⟶ D) (hr : pX ≫ q = r),
        simplicialUndercategoryChange pX (𝟙 _) q (by rw [Category.id_comp]; exact hr) =
          simplicialUndercategoryPostcomp pX q ≫ eqToHom (congrArg simplicialUndercategory hr) := by
      rintro r rfl
      rw [eqToHom_refl, Category.comp_id]
    exact key pY hq
  have hOpIso_eq : ∀ {r r' : (Δ[0] : SSet.{v}) ⟶ D} (h : r = r'),
      opFunctor.map (eqToHom (congrArg simplicialUndercategory h)) ≫
        (simplicialUndercategoryOpIso r').hom =
      (simplicialUndercategoryOpIso r).hom ≫
        eqToHom (congrArg (fun k ↦ simplicialOvercategory (opFunctor.map k)) h) := by
    rintro r _ rfl; simp
  have hInvY : (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map pY ≫ 𝟙 D.op =
      SSet.const (opObjEquiv.symm (q.app (op ⦋0⦌) x)) := by
    rw [Category.comp_id]; apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    exact (opObjEquiv_yonedaEquiv_map_op pY).trans (SSet.yonedaEquiv_const _)
  have hInvXY : (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ (opFunctor.map pX ≫ opFunctor.map q) ≫ 𝟙 D.op =
      SSet.const (opObjEquiv.symm (q.app (op ⦋0⦌) x)) := by
    rw [← opFunctor.map_comp, hq]; exact hInvY
  have hInvX : (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map pX ≫ 𝟙 C.op =
      SSet.const (opObjEquiv.symm x) := by
    rw [Category.comp_id]; apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    exact (opObjEquiv_yonedaEquiv_map_op pX).trans (SSet.yonedaEquiv_const _)
  have hReindex_nat :
      eqToHom (congrArg simplicialOvercategory (opFunctor.map_comp pX q).symm) ≫
        eqToHom (congrArg (fun k ↦ simplicialOvercategory (opFunctor.map k)) hq) ≫
        simplicialOvercategoryChange (opFunctor.map pY) (stdSimplex.opIso.{v} ⦋0⦌).inv (𝟙 D.op) hInvY =
      simplicialOvercategoryChange (opFunctor.map pX ≫ opFunctor.map q)
        (stdSimplex.opIso.{v} ⦋0⦌).inv (𝟙 D.op) hInvXY := by
    have key : ∀ (r₁ r₂ : (Δ[0] : SSet.{v}).op ⟶ D.op) (h₁₂ : r₁ = r₂)
        (h₂ : (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ r₂ ≫ 𝟙 D.op =
          SSet.const (opObjEquiv.symm (q.app (op ⦋0⦌) x))),
        eqToHom (congrArg simplicialOvercategory h₁₂) ≫
          simplicialOvercategoryChange r₂ (stdSimplex.opIso.{v} ⦋0⦌).inv (𝟙 D.op) h₂ =
        simplicialOvercategoryChange r₁ (stdSimplex.opIso.{v} ⦋0⦌).inv (𝟙 D.op) (h₁₂ ▸ h₂) := by
      rintro r₁ _ rfl _; simp
    rw [← Category.assoc, eqToHom_trans]
    exact key _ _ ((opFunctor.map_comp pX q).symm.trans (congrArg opFunctor.map hq)) hInvY
  have hPostSq :
      simplicialOvercategoryPostcomp (opFunctor.map pX) (opFunctor.map q) ≫
        simplicialOvercategoryChange (opFunctor.map pX ≫ opFunctor.map q)
          (stdSimplex.opIso.{v} ⦋0⦌).inv (𝟙 D.op) hInvXY =
      simplicialOvercategoryChange (opFunctor.map pX) (stdSimplex.opIso.{v} ⦋0⦌).inv (𝟙 C.op) hInvX ≫
        simplicialOvercategoryChange (SSet.const (opObjEquiv.symm x)) (𝟙 _) (opFunctor.map q)
          (by rw [Category.id_comp, SSet.const_comp]; rfl) := by
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change,
      ← Category.id_comp (simplicialOvercategoryPostcomp _ _),
      simplicialOvercategoryHomEquiv_postcomp,
      simplicialOvercategoryHomEquiv_change,
      ← Category.id_comp (simplicialOvercategoryChange (opFunctor.map pX) _ _ _),
      simplicialOvercategoryHomEquiv_change]
    simp only [Category.comp_id, ← prod_id, Category.assoc]
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hChangeEq, opFunctor.map_comp, simplicialUndercategoryPointOpIso,
    simplicialUndercategoryPointOpIso, Iso.trans_hom, Iso.trans_hom]
  dsimp only
  rw [Category.assoc, ← Category.assoc (opFunctor.map (eqToHom _)), hOpIso_eq hq,
    ← Category.assoc (opFunctor.map (simplicialUndercategoryPostcomp pX q)),
    ← Category.assoc (opFunctor.map (simplicialUndercategoryPostcomp pX q)),
    simplicialUndercategoryOpIso_postcomp]
  simp only [Category.assoc]
  rw [hReindex_nat, hPostSq, ← Category.assoc]

end Helpers

/-! ### Section 3: Categorical equivalences `Xᵒᵖ ≃ (lTopEt)_{X/}` (Consequences 1 & 2) -/

section CategoricalEquivalence

variable {X : SSet.{u + 1}}

/-- Essential surjectivity of `etaleSliceFunctor hX` in the `SimplicialMap` sense (unconditional). -/
theorem isEssentiallySurjective_etaleSliceFunctor' (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsEssentiallySurjective (etaleSliceFunctor hX) :=
  ⟨fun y ↦ by
    obtain ⟨U, hU⟩ := isEssentiallySurjective_etaleSliceFunctor hX y
    exact ⟨HomotopyCategory.mk (sliceBaseOpVertex U), hU⟩⟩

/-- **HTT Remark 6.3.5.10 (`Xᵒᵖ ≃ (lTopEt)_{X/}`, Book `IsCategoricalEquivalence`)**:
given full faithfulness of `etaleSliceFunctor hX`, it is a categorical equivalence. -/
theorem isCategoricalEquivalence_etaleSliceFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsCategoricalEquivalence (etaleSliceFunctor hX) :=
  (SimplicialMap.isGeometricEquivalence_iff _).2
    ⟨isFullyFaithful_etaleSliceFunctor hX, isEssentiallySurjective_etaleSliceFunctor' hX⟩

/-- **HTT Remark 6.3.5.10 (`Xᵒᵖ ≃ (lTopEt)_{X/}`, `SSet.categoricalEquivalences`)**:
given full faithfulness of `etaleSliceFunctor hX`, it is a Joyal categorical equivalence. -/
theorem categoricalEquivalences_etaleSliceFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    SSet.categoricalEquivalences (etaleSliceFunctor hX) :=
  (isCategoricalEquivalence_etaleSliceFunctor hX).categoricalEquivalences

/-- Full faithfulness of `mountedEtaleSliceFunctor hX` targeting `(HigherToposTheory.lTopEt)_{X/}`. -/
theorem isFullyFaithful_mountedEtaleSliceFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsFullyFaithful (mountedEtaleSliceFunctor hX) :=
  (isFullyFaithful_etaleSliceFunctor hX).comp (isFullyFaithful_of_categoricalEquivalences (categoricalEquivalences.of_isIso _))

/-- **HTT Remark 6.3.5.10 (mounted `Xᵒᵖ ≃ (HigherToposTheory.lTopEt)_{X/}`)**:
the transported coherent slice functor into the mounted `(HigherToposTheory.lTopEt)_{X/}`
is a Joyal categorical equivalence. -/
theorem categoricalEquivalences_mountedEtaleSliceFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    SSet.categoricalEquivalences (mountedEtaleSliceFunctor hX) :=
  categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_etaleSliceFunctor hX)
    (categoricalEquivalences.of_isIso _)

/-- Book `IsCategoricalEquivalence` form of `categoricalEquivalences_mountedEtaleSliceFunctor`. -/
theorem isCategoricalEquivalence_mountedEtaleSliceFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsCategoricalEquivalence (mountedEtaleSliceFunctor hX) :=
  .of_categoricalEquivalences _ (categoricalEquivalences_mountedEtaleSliceFunctor hX)

end CategoricalEquivalence

/-! ### Section 4: Fully faithful embedding `Xᵒᵖ ↪ LTop_{X/}` and essential image (Consequence 3) -/

section LTopEmbedding

variable {X : SSet.{u + 1}}

/-- `IsEtaleUnderVertex hX y` is equivalent to membership in the mounted `HigherToposTheory.lTopEt`. -/
theorem isEtaleUnderVertex_iff_mem_mounted_lTopEt (hX : IsInfinityTopos.{u, u + 1} X)
    (y : (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))).HomotopyCategory) :
    IsEtaleUnderVertex hX y ↔
      underVertexEdge hX (HomotopyCategory.objEquiv y) ∈
        HigherToposTheory.lTopEt.{u}.obj (op ⦋1⦌) := by
  change underVertexEdge hX (HomotopyCategory.objEquiv y) ∈
      EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌) ↔ _
  rw [etaleSliceFunctor_lTopEt_eq]

/-- `IsEtaleUnderVertex hX y` holds if and only if the underlying geometric morphism
`X ⟶ Y` in `LTop` is étale. -/
theorem isEtaleUnderVertex_iff_isEtaleLeftGeometricMorphism (hX : IsInfinityTopos.{u, u + 1} X)
    (y : (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))).HomotopyCategory) :
    IsEtaleUnderVertex hX y ↔
      IsEtaleLeftGeometricMorphism.{u, u + 1}
        (edgeInverseImage (Edge.mk' (underVertexEdge hX (HomotopyCategory.objEquiv y)))) := by
  rw [isEtaleUnderVertex_iff_mem_mounted_lTopEt]
  exact HigherToposTheory.edge_mem_lTopEt_iff (Edge.mk' _)

/-- Being an étale geometric morphism under `X` is closed under isomorphism in `LTop_{X/}`. -/
theorem isEtaleUnderVertex_isClosedUnderIsomorphisms (hX : IsInfinityTopos.{u, u + 1} X) :
    (IsEtaleUnderVertex hX).IsClosedUnderIsomorphisms := by
  constructor
  intro y z e hy
  induction y using HomotopyCategory.rec with | mk u =>
  induction z using HomotopyCategory.rec with | mk v =>
  have : (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  obtain ⟨α, hα⟩ := exists_edge_of_homotopyCategory_hom e.hom
  have hαIso : IsIso (homMk α) := hα.symm ▸ inferInstanceAs (IsIso e.hom)
  let p := simplicialUndercategoryProjection (SSet.const (lTopVertex (LTopStrict.of hX)) :
    (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
  have hProjIso : IsIso (homMk (α.map p)) :=
    inferInstanceAs (IsIso ((mapHomotopyCategory p).map (homMk α)))
  have hComp := undercategory_edge_compStruct (lTopVertex (LTopStrict.of hX)) α
  have huMem : (undercategoryVertexEdge (lTopVertex (LTopStrict.of hX)) u).edge ∈
      HigherToposTheory.lTopEt.{u}.obj (op ⦋1⦌) :=
    (isEtaleUnderVertex_iff_mem_mounted_lTopEt hX (HomotopyCategory.mk u)).1 hy
  have hProjMem : (α.map p).edge ∈ HigherToposTheory.lTopEt.{u}.obj (op ⦋1⦌) :=
    HigherToposTheory.edge_mem_lTopEt_of_isIso (α.map p)
  exact (isEtaleUnderVertex_iff_mem_mounted_lTopEt hX (HomotopyCategory.mk v)).2
    (HigherToposTheory.edge_mem_lTopEt_of_compStruct hComp huMem hProjMem)

/-- **HTT Remark 6.3.5.10 (embedding `Xᵒᵖ ↪ LTop_{X/}`)**:
`etaleSliceLTopEmbedding hX` is fully faithful. -/
theorem isFullyFaithful_etaleSliceLTopEmbedding (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsFullyFaithful (etaleSliceLTopEmbedding hX) := by
  have : (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  rw [etaleSliceLTopEmbedding, ← etaleUndercategoryIsoFullSub_hom_ι hX, ← Category.assoc]
  exact ((isFullyFaithful_etaleSliceFunctor hX).comp (isFullyFaithful_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso _))).comp (isFullyFaithful_fullSubcategory_ι _)

/-- **HTT Remark 6.3.5.10 (essential image in `LTop_{X/}`)**:
the essential image of `etaleSliceLTopEmbedding hX : (sliceBase X)ᵒᵖ ↪ LTop_{X/}` consists
precisely of the étale geometric morphisms `f^* : X ⟶ Y`. -/
theorem essImage_etaleSliceLTopEmbedding_iff (hX : IsInfinityTopos.{u, u + 1} X)
    (y : (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))).HomotopyCategory) :
    (mapHomotopyCategory (etaleSliceLTopEmbedding hX)).essImage y ↔ IsEtaleUnderVertex hX y := by
  let L_X := simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
    (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
  let F := fullSubcategory L_X (IsEtaleUnderVertex hX)
  have : L_X.Quasicategory := quasicategory_simplicialUndercategory _
  have : (F : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  constructor
  · rintro ⟨a, ⟨e⟩⟩
    have hmem : IsEtaleUnderVertex hX ((mapHomotopyCategory (etaleSliceLTopEmbedding hX)).obj a) := by
      induction a using HomotopyCategory.rec with | mk a₀ =>
      have hfac := ConcreteCategory.congr_hom
        (NatTrans.congr_app (etaleUndercategoryIsoFullSub_hom_ι hX) (op ⦋0⦌))
        ((etaleSliceFunctor hX).app (op ⦋0⦌) a₀)
      change F.ι.app (op ⦋0⦌) (((etaleUndercategoryIsoFullSub hX).hom).app (op ⦋0⦌)
        ((etaleSliceFunctor hX).app (op ⦋0⦌) a₀)) =
        (etaleSliceLTopEmbedding hX).app (op ⦋0⦌) a₀ at hfac
      have hv := (mem_fullSubcategory_obj_zero (IsEtaleUnderVertex hX) _).1
        (((etaleUndercategoryIsoFullSub hX).hom).app (op ⦋0⦌)
          ((etaleSliceFunctor hX).app (op ⦋0⦌) a₀)).property
      change IsEtaleUnderVertex hX (HomotopyCategory.mk ((etaleSliceLTopEmbedding hX).app (op ⦋0⦌) a₀))
      rw [← hfac]
      exact hv
    exact (isEtaleUnderVertex_isClosedUnderIsomorphisms hX).of_iso e hmem
  · intro hy
    induction y using HomotopyCategory.rec with | mk y₀ =>
    have hmem : y₀ ∈ F.obj (op ⦋0⦌) :=
      (mem_fullSubcategory_obj_zero (IsEtaleUnderVertex hX) y₀).2 hy
    let yF : (F : SSet.{u + 2}) _⦋0⦌ := ⟨y₀, hmem⟩
    let yEt := (etaleUndercategoryIsoFullSub hX).inv.app (op ⦋0⦌) yF
    obtain ⟨U, ⟨e⟩⟩ := isEssentiallySurjective_etaleSliceFunctor hX (HomotopyCategory.mk yEt)
    have hcomp : mapHomotopyCategory (etaleSliceLTopEmbedding hX) =
        mapHomotopyCategory (etaleSliceFunctor hX) ⋙
          mapHomotopyCategory (etaleUndercategoryInclusion hX) :=
      mapHomotopyCategory_comp_eq _ _
    have hVal : (etaleUndercategoryInclusion hX).app (op ⦋0⦌) yEt = y₀ := by
      rw [← etaleUndercategoryIsoFullSub_hom_ι hX]
      change F.ι.app (op ⦋0⦌) (((etaleUndercategoryIsoFullSub hX).inv ≫
        (etaleUndercategoryIsoFullSub hX).hom).app (op ⦋0⦌) yF) = _
      rw [Iso.inv_hom_id]
      rfl
    have hObj : (mapHomotopyCategory (etaleSliceLTopEmbedding hX)).obj
        (HomotopyCategory.mk (sliceBaseOpVertex U)) =
        (mapHomotopyCategory (etaleUndercategoryInclusion hX)).obj
          ((mapHomotopyCategory (etaleSliceFunctor hX)).obj
            (HomotopyCategory.mk (sliceBaseOpVertex U))) :=
      congrArg (fun G : (sliceBase X).op.HomotopyCategory ⥤ L_X.HomotopyCategory ↦
        G.obj (HomotopyCategory.mk (sliceBaseOpVertex U))) hcomp
    refine ⟨HomotopyCategory.mk (sliceBaseOpVertex U), ⟨eqToIso hObj ≪≫
      (mapHomotopyCategory (etaleUndercategoryInclusion hX)).mapIso e ≪≫ eqToIso ?_⟩⟩
    exact HomotopyCategory.objEquiv.injective hVal

/-- Factorization of `etaleSliceLTopEmbedding hX` into the full subcategory of `LTop_{X/}`
spanned by étale geometric morphisms `X ⟶ Y`. -/
@[expose] def etaleSliceLTopToFullSub (hX : IsInfinityTopos.{u, u + 1} X) :
    (sliceBase X).op ⟶
      (fullSubcategory (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
        (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))) (IsEtaleUnderVertex hX) : SSet.{u + 2}) :=
  etaleSliceFunctor hX ≫ (etaleUndercategoryIsoFullSub hX).hom

theorem etaleSliceLTopToFullSub_comp_ι (hX : IsInfinityTopos.{u, u + 1} X) :
    etaleSliceLTopToFullSub hX ≫ (fullSubcategory _ (IsEtaleUnderVertex hX)).ι =
      etaleSliceLTopEmbedding hX := by
  rw [etaleSliceLTopToFullSub, Category.assoc, etaleUndercategoryIsoFullSub_hom_ι,
    etaleSliceLTopEmbedding]

/-- **HTT Remark 6.3.5.10 (`Xᵒᵖ ≃ FullSub(LTop_{X/}, étale)`)**:
`etaleSliceLTopToFullSub hX` is a categorical equivalence onto the full subcategory of `LTop_{X/}`
spanned by étale geometric morphisms. -/
theorem categoricalEquivalences_etaleSliceLTopToFullSub (hX : IsInfinityTopos.{u, u + 1} X) :
    SSet.categoricalEquivalences (etaleSliceLTopToFullSub hX) :=
  categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_etaleSliceFunctor hX)
    (categoricalEquivalences.of_isIso _)

theorem isCategoricalEquivalence_etaleSliceLTopToFullSub (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsCategoricalEquivalence (etaleSliceLTopToFullSub hX) :=
  .of_categoricalEquivalences _ (categoricalEquivalences_etaleSliceLTopToFullSub hX)

end LTopEmbedding

/-! ### Section 5: Opposite embedding `X ↪ (LTopᵒᵖ)_{/X}` and essential image (Consequence 4) -/

section LTopOpEmbedding

variable {X : SSet.{u + 1}}

/-- The vertex of `(LTop.{u})ᵒᵖ` corresponding to an ∞-topos `X`. -/
@[expose] def lTopOpVertex (hX : IsInfinityTopos.{u, u + 1} X) :
    (LTop.{u} : SSet.{u + 2}).op _⦋0⦌ :=
  opObjEquiv.symm (lTopVertex (LTopStrict.of hX))

/-- The vertex of `(HigherToposTheory.lTopEt.{u})ᵒᵖ` corresponding to an ∞-topos `X`. -/
@[expose] def mountedEtaleOpVertex (hX : IsInfinityTopos.{u, u + 1} X) :
    (HigherToposTheory.lTopEt.{u} : SSet.{u + 2}).op _⦋0⦌ :=
  opObjEquiv.symm (mountedEtaleVertex hX)

/-- Object property on `(LTopᵒᵖ)_{/X}` selecting the ∞-topoi étale over `X`. -/
@[expose] def IsEtaleLTopOpOverVertex (hX : IsInfinityTopos.{u, u + 1} X) :
    ObjectProperty (simplicialOvercategory (SSet.const (lTopOpVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)).HomotopyCategory :=
  fun y ↦
    opObjEquiv (overcategoryVertexEdge (lTopOpVertex hX) (HomotopyCategory.objEquiv y)).edge ∈
      HigherToposTheory.lTopEt.{u}.obj (op ⦋1⦌)

/-- `IsEtaleLTopOpOverVertex hX y` holds if and only if the underlying inverse-image functor
`X ⟶ Y` is an étale geometric morphism. -/
theorem isEtaleLTopOpOverVertex_iff_isEtaleLeftGeometricMorphism
    (hX : IsInfinityTopos.{u, u + 1} X)
    (y : (simplicialOvercategory (SSet.const (lTopOpVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)).HomotopyCategory) :
    IsEtaleLTopOpOverVertex hX y ↔
      IsEtaleLeftGeometricMorphism.{u, u + 1}
        (edgeInverseImage (Edge.mk'
          (opObjEquiv (overcategoryVertexEdge (lTopOpVertex hX)
            (HomotopyCategory.objEquiv y)).edge))) :=
  HigherToposTheory.edge_mem_lTopEt_iff (Edge.mk' _)

/-- The coherent étale slice functor `sliceBase X ⟶ ((HigherToposTheory.lTopEt)ᵒᵖ)_{/X}`. -/
@[expose] def etaleSliceLTopEtOpFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    sliceBase X ⟶ simplicialOvercategory (SSet.const (mountedEtaleOpVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (HigherToposTheory.lTopEt.{u} : SSet.{u + 2}).op) :=
  opFunctorCompOpFunctorIso.inv.app (sliceBase X) ≫
    opFunctor.map (mountedEtaleSliceFunctor hX) ≫
    (simplicialUndercategoryPointOpIso (mountedEtaleVertex hX)).hom

/-- The canonical inclusion `((HigherToposTheory.lTopEt)ᵒᵖ)_{/X} ⟶ (LTopᵒᵖ)_{/X}`. -/
@[expose] def lTopEtOpOvercategoryInclusion (hX : IsInfinityTopos.{u, u + 1} X) :
    simplicialOvercategory (SSet.const (mountedEtaleOpVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (HigherToposTheory.lTopEt.{u} : SSet.{u + 2}).op) ⟶
      simplicialOvercategory (SSet.const (lTopOpVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op) :=
  simplicialOvercategoryChange (SSet.const (mountedEtaleOpVertex hX)) (𝟙 _)
    (opFunctor.map HigherToposTheory.lTopEt.{u}.ι) (by
      rw [Category.id_comp, SSet.const_comp]
      congr 1
      apply opObjEquiv.injective
      exact mountedEtaleVertex_val hX)

/-- **HTT Remark 6.3.5.10 (opposite embedding `sliceBase X ↪ (LTopᵒᵖ)_{/X}`)**:
the canonical functor viewing `χ` as a functor from `X` into `(LTopᵒᵖ)_{/X}`. -/
@[expose] def etaleSliceLTopOpEmbedding (hX : IsInfinityTopos.{u, u + 1} X) :
    sliceBase X ⟶ simplicialOvercategory (SSet.const (lTopOpVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op) :=
  opFunctorCompOpFunctorIso.inv.app (sliceBase X) ≫
    opFunctor.map (etaleSliceLTopEmbedding hX) ≫
    (simplicialUndercategoryPointOpIso (lTopVertex (LTopStrict.of hX))).hom

theorem etaleSliceLTopEtOpFunctor_comp_inclusion (hX : IsInfinityTopos.{u, u + 1} X) :
    etaleSliceLTopEtOpFunctor hX ≫ lTopEtOpOvercategoryInclusion hX =
      etaleSliceLTopOpEmbedding hX := by
  dsimp only [etaleSliceLTopEtOpFunctor, lTopEtOpOvercategoryInclusion, etaleSliceLTopOpEmbedding,
    mountedEtaleOpVertex, lTopOpVertex]
  rw [Category.assoc, Category.assoc,
    ← simplicialUndercategoryPointOpIso_naturality (mountedEtaleVertex hX)
      HigherToposTheory.lTopEt.{u}.ι (mountedEtaleVertex_val hX)]
  rw [← Category.assoc (opFunctor.map (mountedEtaleSliceFunctor hX)), ← opFunctor.map_comp]
  have hcomp : mountedEtaleSliceFunctor hX ≫
      simplicialUndercategoryChange (SSet.const (mountedEtaleVertex hX)) (𝟙 _)
        HigherToposTheory.lTopEt.{u}.ι _ = etaleSliceLTopEmbedding hX :=
    mountedEtaleSliceFunctor_comp_inclusion hX
  rw [hcomp]

/-- **HTT Remark 6.3.5.10 (`X ≃ ((LTop^ét)ᵒᵖ)_{/X}`)**:
`etaleSliceLTopEtOpFunctor hX` is a categorical equivalence. -/
theorem categoricalEquivalences_etaleSliceLTopEtOpFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    SSet.categoricalEquivalences (etaleSliceLTopEtOpFunctor hX) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _
      ((categoricalEquivalences_op_iff _).2
        (categoricalEquivalences_mountedEtaleSliceFunctor hX))
      (categoricalEquivalences.of_isIso _))

theorem isCategoricalEquivalence_etaleSliceLTopEtOpFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsCategoricalEquivalence (etaleSliceLTopEtOpFunctor hX) :=
  .of_categoricalEquivalences _ (categoricalEquivalences_etaleSliceLTopEtOpFunctor hX)

/-- **HTT Remark 6.3.5.10 (`X ↪ (LTopᵒᵖ)_{/X}`)**:
`etaleSliceLTopOpEmbedding hX` is fully faithful. -/
theorem isFullyFaithful_etaleSliceLTopOpEmbedding (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsFullyFaithful (etaleSliceLTopOpEmbedding hX) := by
  have := hX.quasicategory_ambient
  have : (sliceBase X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (sliceBase X).op.Quasicategory := quasicategory_op
  have : (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  exact (isFullyFaithful_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)).comp
    ((SimplicialMap.isFullyFaithful_op (isFullyFaithful_etaleSliceLTopEmbedding hX)).comp
      (isFullyFaithful_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)))

/-- **HTT Remark 6.3.5.10 (essential image in `(LTopᵒᵖ)_{/X}`)**:
the essential image of `etaleSliceLTopOpEmbedding hX : sliceBase X ↪ (LTopᵒᵖ)_{/X}` consists
precisely of the étale ∞-topoi over `X`. -/
theorem essImage_etaleSliceLTopOpEmbedding_iff (hX : IsInfinityTopos.{u, u + 1} X)
    (y : (simplicialOvercategory (SSet.const (lTopOpVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)).HomotopyCategory) :
    (mapHomotopyCategory (etaleSliceLTopOpEmbedding hX)).essImage y ↔
      IsEtaleLTopOpOverVertex hX y := by
  have := hX.quasicategory_ambient
  have : (sliceBase X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let L_X := simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
    (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
  have : L_X.Quasicategory := quasicategory_simplicialUndercategory _
  have : L_X.op.Quasicategory := quasicategory_op
  have : (simplicialOvercategory (SSet.const (lTopOpVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let isoPt : L_X.op ≅ simplicialOvercategory (SSet.const (lTopOpVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op) :=
    simplicialUndercategoryPointOpIso (lTopVertex (LTopStrict.of hX))
  let isoInv : sliceBase X ⟶ (sliceBase X).op.op := opFunctorCompOpFunctorIso.inv.app (sliceBase X)
  let hMapOp := mapHomotopyCategory (opFunctor.map (etaleSliceLTopEmbedding hX))
  let hIsoPt := mapHomotopyCategory isoPt.hom
  let hIsoInv := mapHomotopyCategory isoInv
  let wOp : L_X.op _⦋0⦌ := isoPt.inv.app (op ⦋0⦌) (HomotopyCategory.objEquiv y)
  let w : L_X _⦋0⦌ := opObjEquiv wOp
  have hwPt : isoPt.hom.app (op ⦋0⦌) (opObjEquiv.symm w) = HomotopyCategory.objEquiv y := by
    dsimp only [w]
    rw [Equiv.symm_apply_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app isoPt.inv_hom_id (op ⦋0⦌)) _
  have hEtaleEquiv : IsEtaleLTopOpOverVertex hX y ↔
      IsEtaleUnderVertex hX (HomotopyCategory.mk w) := by
    rw [isEtaleUnderVertex_iff_mem_mounted_lTopEt]
    dsimp only [IsEtaleLTopOpOverVertex]
    rw [← hwPt]
    exact iff_of_eq (congrArg (· ∈ HigherToposTheory.lTopEt.{u}.obj (op ⦋1⦌))
      (simplicialUndercategoryPointOpIso_edge (lTopVertex (LTopStrict.of hX)) w))
  rw [hEtaleEquiv, ← essImage_etaleSliceLTopEmbedding_iff hX (HomotopyCategory.mk w)]
  have hcomp : mapHomotopyCategory (etaleSliceLTopOpEmbedding hX) =
      hIsoInv ⋙ hMapOp ⋙ hIsoPt := by
    change mapHomotopyCategory (isoInv ≫ opFunctor.map (etaleSliceLTopEmbedding hX) ≫ isoPt.hom) = _
    rw [mapHomotopyCategory_comp_eq, mapHomotopyCategory_comp_eq]
  have hIsoPtEq : hIsoPt.IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)
  constructor
  · rintro ⟨a, ⟨e⟩⟩
    induction a using HomotopyCategory.rec with | mk a₀ =>
    have hObj : (mapHomotopyCategory (etaleSliceLTopOpEmbedding hX)).obj (HomotopyCategory.mk a₀) =
        hIsoPt.obj (hMapOp.obj (hIsoInv.obj (HomotopyCategory.mk a₀))) :=
      congrArg (fun G : (sliceBase X).HomotopyCategory ⥤ _ ↦ G.obj (HomotopyCategory.mk a₀)) hcomp
    let e' : hIsoPt.obj (hMapOp.obj (hIsoInv.obj (HomotopyCategory.mk a₀))) ≅
        hIsoPt.obj (HomotopyCategory.mk (opObjEquiv.symm w)) :=
      eqToIso hObj.symm ≪≫ e ≪≫ eqToIso (HomotopyCategory.objEquiv.injective hwPt.symm)
    let eOp : hMapOp.obj (hIsoInv.obj (HomotopyCategory.mk a₀)) ≅
        HomotopyCategory.mk (opObjEquiv.symm w) :=
      hIsoPt.asEquivalence.fullyFaithfulFunctor.preimageIso e'
    let x₀ : (sliceBase X).op _⦋0⦌ := opObjEquiv (isoInv.app (op ⦋0⦌) a₀)
    have hx₀ : hMapOp.obj (hIsoInv.obj (HomotopyCategory.mk a₀)) =
        HomotopyCategory.mk (opObjEquiv.symm ((etaleSliceLTopEmbedding hX).app (op ⦋0⦌) x₀)) := by
      apply HomotopyCategory.objEquiv.injective
      apply opObjEquiv.injective
      rfl
    have hIso : Nonempty (HomotopyCategory.mk ((etaleSliceLTopEmbedding hX).app (op ⦋0⦌) x₀) ≅
        HomotopyCategory.mk w) :=
      nonempty_iso_op_iff.1 ⟨eqToIso hx₀.symm ≪≫ eOp⟩
    exact ⟨HomotopyCategory.mk x₀, hIso⟩
  · rintro ⟨x, ⟨e⟩⟩
    induction x using HomotopyCategory.rec with | mk x₀ =>
    let a₀ : (sliceBase X) _⦋0⦌ := opObjEquiv x₀
    have ha₀ : hMapOp.obj (hIsoInv.obj (HomotopyCategory.mk a₀)) =
        HomotopyCategory.mk (opObjEquiv.symm ((etaleSliceLTopEmbedding hX).app (op ⦋0⦌) x₀)) := by
      apply HomotopyCategory.objEquiv.injective
      apply opObjEquiv.injective
      change (etaleSliceLTopEmbedding hX).app (op ⦋0⦌) (opObjEquiv (isoInv.app (op ⦋0⦌) a₀)) = _
      rfl
    obtain ⟨eOp⟩ := nonempty_iso_op_of_nonempty_iso (C := L_X) ⟨e⟩
    have hObj : (mapHomotopyCategory (etaleSliceLTopOpEmbedding hX)).obj (HomotopyCategory.mk a₀) =
        hIsoPt.obj (hMapOp.obj (hIsoInv.obj (HomotopyCategory.mk a₀))) :=
      congrArg (fun G : (sliceBase X).HomotopyCategory ⥤ _ ↦ G.obj (HomotopyCategory.mk a₀)) hcomp
    refine ⟨HomotopyCategory.mk a₀, ⟨eqToIso hObj ≪≫
      hIsoPt.mapIso (eqToIso ha₀ ≪≫ eOp) ≪≫
      eqToIso (HomotopyCategory.objEquiv.injective hwPt)⟩⟩

/-- Factorization of `etaleSliceLTopOpEmbedding hX` into the full subcategory of `(LTopᵒᵖ)_{/X}`
spanned by the étale ∞-topoi over `X`. -/
@[expose] def etaleSliceLTopOpToFullSub (hX : IsInfinityTopos.{u, u + 1} X) :
    sliceBase X ⟶
      (fullSubcategory (simplicialOvercategory (SSet.const (lTopOpVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op))
        (IsEtaleLTopOpOverVertex hX) : SSet.{u + 2}) :=
  Subcomplex.lift (etaleSliceLTopOpEmbedding hX)
    (range_le_fullSubcategory_of_vertices _ _ fun a ↦
      (essImage_etaleSliceLTopOpEmbedding_iff hX _).1 ⟨HomotopyCategory.mk a, ⟨Iso.refl _⟩⟩)

theorem etaleSliceLTopOpToFullSub_comp_ι (hX : IsInfinityTopos.{u, u + 1} X) :
    etaleSliceLTopOpToFullSub hX ≫ (fullSubcategory _ (IsEtaleLTopOpOverVertex hX)).ι =
      etaleSliceLTopOpEmbedding hX :=
  Subcomplex.lift_ι _ _

/-- **HTT Remark 6.3.5.10 (`X ≃ FullSub((LTopᵒᵖ)_{/X}, étale)`)**:
`etaleSliceLTopOpToFullSub hX` is a categorical equivalence onto the full subcategory of
`(LTopᵒᵖ)_{/X}` spanned by étale ∞-topoi over `X`. -/
theorem categoricalEquivalences_etaleSliceLTopOpToFullSub (hX : IsInfinityTopos.{u, u + 1} X) :
    SSet.categoricalEquivalences (etaleSliceLTopOpToFullSub hX) := by
  have := hX.quasicategory_ambient
  have : (sliceBase X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have : (simplicialOvercategory (SSet.const (lTopOpVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  apply categoricalEquivalences_toFullSub_of_essImage (IsEtaleLTopOpOverVertex hX)
  · rw [etaleSliceLTopOpToFullSub_comp_ι]
    exact isFullyFaithful_etaleSliceLTopOpEmbedding hX
  · intro y hy
    rw [etaleSliceLTopOpToFullSub_comp_ι]
    exact (essImage_etaleSliceLTopOpEmbedding_iff hX y).2 hy

theorem isCategoricalEquivalence_etaleSliceLTopOpToFullSub (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsCategoricalEquivalence (etaleSliceLTopOpToFullSub hX) :=
  .of_categoricalEquivalences _ (categoricalEquivalences_etaleSliceLTopOpToFullSub hX)

end LTopOpEmbedding

/-! ### Section 6: Mounted `RTop^ét` equivalence `X ≃ (rTopEt)_{/X}` and `RTop_{/X}` embedding (Consequence 5) -/

section RTopEmbedding

variable {X : SSet.{u + 1}}

/-- The vertex of `rTopEt.{u}` corresponding to an ∞-topos `X`. -/
@[expose] def rTopEtVertex (hX : IsInfinityTopos.{u, u + 1} X) :
    (rTopEt.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨rTopVertexOf hX, mem_rTopEt_vertex _⟩

theorem lTopEtOpToRTopEt_mountedEtaleOpVertex (hX : IsInfinityTopos.{u, u + 1} X) :
    lTopEtOpToRTopEt.{u}.app (op ⦋0⦌) (mountedEtaleOpVertex hX) = rTopEtVertex hX := by
  rw [lTopEtOpToRTopEt_vertex]
  apply Subtype.ext
  change lTopVertexToRTop (opObjEquiv (mountedEtaleOpVertex hX)).1 = rTopVertexOf hX
  rw [mountedEtaleOpVertex, Equiv.apply_symm_apply, mountedEtaleVertex_val,
    lTopVertex_of_eq_lTopVertexOf]
  rfl

theorem lTopOpToRTop_lTopOpVertex (hX : IsInfinityTopos.{u, u + 1} X) :
    lTopOpToRTop.{u}.app (op ⦋0⦌) (lTopOpVertex hX) = rTopVertexOf hX := by
  change opObjEquiv (lTopToRTopOp.{u}.app (op ⦋0⦌) (lTopVertex (LTopStrict.of hX))) = rTopVertexOf hX
  rw [lTopToRTopOp_vertex, Equiv.apply_symm_apply, lTopVertex_of_eq_lTopVertexOf]
  rfl

/-- Object property on `RTop_{/X}` selecting the étale geometric morphisms `Y ⟶ X`. -/
@[expose] def IsEtaleOverVertex (hX : IsInfinityTopos.{u, u + 1} X) :
    ObjectProperty (simplicialOvercategory (SSet.const (rTopVertexOf hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))).HomotopyCategory :=
  fun y ↦
    (overcategoryVertexEdge (rTopVertexOf hX) (HomotopyCategory.objEquiv y)).edge ∈
      rTopEt.{u}.obj (op ⦋1⦌)

/-- `IsEtaleOverVertex hX y` holds if and only if the direct image of the underlying geometric
morphism `Y ⟶ X` in `RTop` is étale. -/
theorem isEtaleOverVertex_iff_isEtaleRightGeometricMorphism (hX : IsInfinityTopos.{u, u + 1} X)
    (y : (simplicialOvercategory (SSet.const (rTopVertexOf hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))).HomotopyCategory) :
    IsEtaleOverVertex hX y ↔
      IsEtaleRightGeometricMorphism.{u, u + 1}
        (edgePushforward (overcategoryVertexEdge (rTopVertexOf hX)
          (HomotopyCategory.objEquiv y))) :=
  edge_mem_rTopEt_iff _

/-- Being an étale geometric morphism over `X` is closed under isomorphism in `RTop_{/X}`. -/
theorem isEtaleOverVertex_isClosedUnderIsomorphisms (hX : IsInfinityTopos.{u, u + 1} X) :
    (IsEtaleOverVertex hX).IsClosedUnderIsomorphisms := by
  constructor
  intro y z e hy
  induction y using HomotopyCategory.rec with | mk u =>
  induction z using HomotopyCategory.rec with | mk v =>
  have : (simplicialOvercategory (SSet.const (rTopVertexOf hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨α, hα⟩ := exists_edge_of_homotopyCategory_hom e.inv
  have hαIso : IsIso (homMk α) := hα.symm ▸ inferInstanceAs (IsIso e.inv)
  let p := simplicialOvercategoryProjection (SSet.const (rTopVertexOf hX) :
    (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))
  have hProjIso : IsIso (homMk (α.map p)) :=
    inferInstanceAs (IsIso ((mapHomotopyCategory p).map (homMk α)))
  have hComp := overcategory_edge_compStruct (rTopVertexOf hX) α
  have hProjMem : (α.map p).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) :=
    edge_mem_rTopEt_of_isIso (α.map p)
  exact edge_mem_rTopEt_of_compStruct hComp hProjMem hy

/-- **HTT Remark 6.3.5.10 (`sliceBase X ⟶ (rTopEt)_{/X}`)**:
the coherent étale slice functor transported along `(LTop^ét)ᵒᵖ ≃ RTop^ét`. -/
@[expose] def etaleSliceRTopFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    sliceBase X ⟶ simplicialOvercategory (SSet.const (rTopEtVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2})) :=
  etaleSliceLTopEtOpFunctor hX ≫
    simplicialOvercategoryPostcomp (SSet.const (mountedEtaleOpVertex hX)) lTopEtOpToRTopEt.{u} ≫
    eqToHom (congrArg simplicialOvercategory
      ((SSet.const_comp (mountedEtaleOpVertex hX) lTopEtOpToRTopEt.{u}).trans
        (congrArg SSet.const (lTopEtOpToRTopEt_mountedEtaleOpVertex hX))))

/-- The canonical inclusion `(rTopEt)_{/X} ⟶ RTop_{/X}` induced by `rTopEt ↪ RTop`. -/
@[expose] def rTopEtOvercategoryInclusion (hX : IsInfinityTopos.{u, u + 1} X) :
    simplicialOvercategory (SSet.const (rTopEtVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2})) ⟶
      simplicialOvercategory (SSet.const (rTopVertexOf hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) :=
  simplicialOvercategoryPostcomp (SSet.const (rTopEtVertex hX)) rTopEt.{u}.ι ≫
    eqToHom (congrArg simplicialOvercategory
      (SSet.const_comp (rTopEtVertex hX) rTopEt.{u}.ι))

/-- **HTT Remark 6.3.5.10 (`sliceBase X ↪ RTop_{/X}`)**:
the coherent étale slice embedding into `RTop_{/X}`, transported along `LTopᵒᵖ ≃ RTop`. -/
@[expose] def etaleSliceRTopEmbedding (hX : IsInfinityTopos.{u, u + 1} X) :
    sliceBase X ⟶ simplicialOvercategory (SSet.const (rTopVertexOf hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) :=
  etaleSliceLTopOpEmbedding hX ≫
    simplicialOvercategoryPostcomp (SSet.const (lTopOpVertex hX)) lTopOpToRTop.{u} ≫
    eqToHom (congrArg simplicialOvercategory
      ((SSet.const_comp (lTopOpVertex hX) lTopOpToRTop.{u}).trans
        (congrArg SSet.const (lTopOpToRTop_lTopOpVertex hX))))

private theorem simplicialOvercategoryHomEquiv_postcomp_eqToHom {K C D : SSet.{v}}
    (p : K ⟶ C) (q : C ⟶ D) {r : K ⟶ D} (hr : p ≫ q = r)
    {Y : SSet.{v}} (x : Y ⟶ simplicialOvercategory p) :
    (simplicialOvercategoryHomEquiv r Y
      (x ≫ simplicialOvercategoryPostcomp p q ≫ eqToHom (congrArg simplicialOvercategory hr))).val =
      (simplicialOvercategoryHomEquiv p Y x).val ≫ q := by
  subst hr
  rw [eqToHom_refl, Category.comp_id, simplicialOvercategoryHomEquiv_postcomp]

private theorem rTopEtOvercategoryInclusion_vertex_edge (hX : IsInfinityTopos.{u, u + 1} X)
    (vEt : (simplicialOvercategory (SSet.const (rTopEtVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}))) _⦋0⦌) :
    (overcategoryVertexEdge (rTopVertexOf hX)
      ((rTopEtOvercategoryInclusion hX).app (op ⦋0⦌) vEt)).edge =
      rTopEt.{u}.ι.app (op ⦋1⦌) (overcategoryVertexEdge (rTopEtVertex hX) vEt).edge := by
  change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryVertexEquiv (SSet.const (rTopVertexOf hX))
        ((rTopEtOvercategoryInclusion hX).app (op ⦋0⦌) vEt)).val) =
    rTopEt.{u}.ι.app (op ⦋1⦌) (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryVertexEquiv (SSet.const (rTopEtVertex hX)) vEt).val))
  rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
    ← SSet.yonedaEquiv_symm_comp, rTopEtOvercategoryInclusion,
    simplicialOvercategoryHomEquiv_postcomp_eqToHom
      (SSet.const (rTopEtVertex hX) : (Δ[0] : SSet.{u + 2}) ⟶ _) rTopEt.{u}.ι
      (show (SSet.const (rTopEtVertex hX) : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫ rTopEt.{u}.ι =
        SSet.const (rTopVertexOf hX) from SSet.const_comp (rTopEtVertex hX) rTopEt.{u}.ι),
    ← Category.assoc, SSet.yonedaEquiv_comp]

/-- Strict compatibility between `etaleSliceRTopFunctor hX`, `rTopEtOvercategoryInclusion hX`,
and `etaleSliceRTopEmbedding hX`. -/
theorem etaleSliceRTopFunctor_comp_inclusion (hX : IsInfinityTopos.{u, u + 1} X) :
    etaleSliceRTopFunctor hX ≫ rTopEtOvercategoryInclusion hX =
      etaleSliceRTopEmbedding hX := by
  dsimp only [etaleSliceRTopFunctor, rTopEtOvercategoryInclusion, etaleSliceRTopEmbedding]
  rw [← etaleSliceLTopEtOpFunctor_comp_inclusion hX]
  simp only [Category.assoc]
  congr 1
  let pEtOp : (Δ[0] : SSet.{u + 2}) ⟶ (HigherToposTheory.lTopEt.{u} : SSet.{u + 2}).op :=
    SSet.const (mountedEtaleOpVertex hX)
  let pREt : (Δ[0] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}) :=
    SSet.const (rTopEtVertex hX)
  let pLOp : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op :=
    SSet.const (lTopOpVertex hX)
  let pR : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
    SSet.const (rTopVertexOf hX)
  have h1 : pEtOp ≫ lTopEtOpToRTopEt.{u} = pREt :=
    (SSet.const_comp (mountedEtaleOpVertex hX) lTopEtOpToRTopEt.{u}).trans
      (congrArg SSet.const (lTopEtOpToRTopEt_mountedEtaleOpVertex hX))
  have h2 : pREt ≫ rTopEt.{u}.ι = pR := SSet.const_comp (rTopEtVertex hX) rTopEt.{u}.ι
  have h3 : pLOp ≫ lTopOpToRTop.{u} = pR :=
    (SSet.const_comp (lTopOpVertex hX) lTopOpToRTop.{u}).trans
      (congrArg SSet.const (lTopOpToRTop_lTopOpVertex hX))
  apply (simplicialOvercategoryHomEquiv pR (simplicialOvercategory pEtOp)).injective
  apply Subtype.ext
  rw [← Category.assoc (simplicialOvercategoryPostcomp pEtOp lTopEtOpToRTopEt.{u}),
    simplicialOvercategoryHomEquiv_postcomp_eqToHom pREt rTopEt.{u}.ι h2,
    ← Category.id_comp (simplicialOvercategoryPostcomp pEtOp lTopEtOpToRTopEt.{u} ≫ _),
    simplicialOvercategoryHomEquiv_postcomp_eqToHom pEtOp lTopEtOpToRTopEt.{u} h1,
    Category.assoc, lTopEtOpToRTopEt_comp_ι,
    simplicialOvercategoryHomEquiv_postcomp_eqToHom pLOp lTopOpToRTop.{u} h3,
    lTopEtOpOvercategoryInclusion,
    ← Category.id_comp (simplicialOvercategoryChange pEtOp (𝟙 _)
      (opFunctor.map HigherToposTheory.lTopEt.{u}.ι) _),
    simplicialOvercategoryHomEquiv_change]
  simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]

/-- **HTT Remark 6.3.5.10 (`X ≃ (rTopEt)_{/X}`)**:
`etaleSliceRTopFunctor hX` is a Joyal categorical equivalence. -/
theorem categoricalEquivalences_etaleSliceRTopFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    SSet.categoricalEquivalences (etaleSliceRTopFunctor hX) := by
  have : (HigherToposTheory.lTopEt.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_etaleSliceLTopEtOpFunctor hX)
    (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_simplicialOvercategoryPostcomp _ _
        isCategoricalEquivalence_lTopEtOpToRTopEt.categoricalEquivalences)
      (categoricalEquivalences.of_isIso _))

theorem isCategoricalEquivalence_etaleSliceRTopFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsCategoricalEquivalence (etaleSliceRTopFunctor hX) :=
  .of_categoricalEquivalences _ (categoricalEquivalences_etaleSliceRTopFunctor hX)

/-- **HTT Remark 6.3.5.10 (`X ↪ RTop_{/X}`)**:
`etaleSliceRTopEmbedding hX` is fully faithful. -/
theorem isFullyFaithful_etaleSliceRTopEmbedding (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsFullyFaithful (etaleSliceRTopEmbedding hX) := by
  have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  exact (isFullyFaithful_etaleSliceLTopOpEmbedding hX).comp
    ((isFullyFaithful_of_categoricalEquivalences
      (categoricalEquivalences_simplicialOvercategoryPostcomp _ _
        isCategoricalEquivalence_lTopOpToRTop.categoricalEquivalences)).comp
      (isFullyFaithful_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)))

private theorem essSurj_comp {A B C : SSet.{v}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : (mapHomotopyCategory f).EssSurj) (hg : (mapHomotopyCategory g).EssSurj) :
    (mapHomotopyCategory (f ≫ g)).EssSurj := by
  rw [mapHomotopyCategory_comp_eq]
  infer_instance

private theorem essSurj_op {A B : SSet.{v}} [B.Quasicategory] (f : A ⟶ B)
    (hf : (mapHomotopyCategory f).EssSurj) :
    (mapHomotopyCategory (opFunctor.map f)).EssSurj :=
  ⟨fun b ↦ by
    induction b using HomotopyCategory.rec with | mk b₀ =>
    obtain ⟨a, ⟨ea⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory f)
      (HomotopyCategory.mk (opObjEquiv b₀))
    induction a using HomotopyCategory.rec with | mk a₀ =>
    obtain ⟨eOp⟩ := nonempty_iso_op_of_nonempty_iso ⟨ea⟩
    refine ⟨HomotopyCategory.mk (opObjEquiv.symm a₀), ⟨eOp ≪≫ eqToIso ?_⟩⟩
    exact congrArg HomotopyCategory.mk (Equiv.symm_apply_apply _ _)⟩

/-- Essential surjectivity of `etaleSliceLTopEtOpFunctor hX`. -/
theorem isEssentiallySurjective_etaleSliceLTopEtOpFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsEssentiallySurjective (etaleSliceLTopEtOpFunctor hX) := by
  have : (simplicialUndercategory (SSet.const (mountedEtaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (HigherToposTheory.lTopEt.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have hMounted : (mapHomotopyCategory (mountedEtaleSliceFunctor hX)).EssSurj :=
    essSurj_comp (etaleSliceFunctor hX) (etaleUndercategoryIsoMounted hX).hom
      (isEssentiallySurjective_etaleSliceFunctor' hX)
      (essSurj_of_categoricalEquivalences (categoricalEquivalences.of_isIso _))
  exact essSurj_comp (opFunctorCompOpFunctorIso.inv.app (sliceBase X)) _
    (essSurj_of_categoricalEquivalences (categoricalEquivalences.of_isIso _))
    (essSurj_comp (opFunctor.map (mountedEtaleSliceFunctor hX))
      (simplicialUndercategoryPointOpIso (mountedEtaleVertex hX)).hom
      (essSurj_op (mountedEtaleSliceFunctor hX) hMounted)
      (essSurj_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)))

/-- Essential surjectivity of `etaleSliceRTopFunctor hX`. -/
theorem isEssentiallySurjective_etaleSliceRTopFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsEssentiallySurjective (etaleSliceRTopFunctor hX) := by
  have : (HigherToposTheory.lTopEt.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let pEtOp : (Δ[0] : SSet.{u + 2}) ⟶ (HigherToposTheory.lTopEt.{u} : SSet.{u + 2}).op :=
    SSet.const (mountedEtaleOpVertex hX)
  let pREt : (Δ[0] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}) :=
    SSet.const (rTopEtVertex hX)
  let postMap : simplicialOvercategory pEtOp ⟶ simplicialOvercategory pREt :=
    simplicialOvercategoryPostcomp pEtOp lTopEtOpToRTopEt.{u} ≫
      eqToHom (congrArg simplicialOvercategory
        ((SSet.const_comp (mountedEtaleOpVertex hX) lTopEtOpToRTopEt.{u}).trans
          (congrArg SSet.const (lTopEtOpToRTopEt_mountedEtaleOpVertex hX))))
  have hPostCat : SSet.categoricalEquivalences postMap :=
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_simplicialOvercategoryPostcomp _ _
        isCategoricalEquivalence_lTopEtOpToRTopEt.categoricalEquivalences)
      (categoricalEquivalences.of_isIso _)
  exact essSurj_comp (etaleSliceLTopEtOpFunctor hX) postMap
    (isEssentiallySurjective_etaleSliceLTopEtOpFunctor hX)
    (essSurj_of_categoricalEquivalences hPostCat)

private theorem exists_rTopEtOvercategory_vertex_of_isEtale (hX : IsInfinityTopos.{u, u + 1} X)
    {v : (simplicialOvercategory (SSet.const (rTopVertexOf hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))) _⦋0⦌}
    (hv : (overcategoryVertexEdge (rTopVertexOf hX) v).edge ∈ rTopEt.{u}.obj (op ⦋1⦌)) :
    ∃ vEt : (simplicialOvercategory (SSet.const (rTopEtVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}))) _⦋0⦌,
      (rTopEtOvercategoryInclusion hX).app (op ⦋0⦌) vEt = v := by
  let g : simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[0] ⟶ (rTop.{u} : SSet.{u + 2}) :=
    (simplicialOvercategoryVertexEquiv _ v).val
  let eSimp : (rTop.{u} : SSet.{u + 2}) _⦋1⦌ := (overcategoryVertexEdge (rTopVertexOf hX) v).edge
  have hRange : Subcomplex.range g ≤ rTopEt.{u} := by
    have hg : g = (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm eSimp := by
      change g = (simplicialJoinStdIso 0 0).hom ≫
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ g))
      rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]
    rw [hg]
    refine (Subfunctor.range_comp_le _ _).trans ?_
    change Subcomplex.range _ ≤ rTopEt.{u}
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, Equiv.apply_symm_apply]
    exact hv
  let gEt := Subcomplex.lift g hRange
  have hgEt : gEt ≫ rTopEt.{u}.ι = g := Subcomplex.lift_ι g hRange
  let vEt : (simplicialOvercategory (SSet.const (rTopEtVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}))) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv _).symm ⟨gEt, (cancel_mono rTopEt.{u}.ι).1 (by
      rw [Category.assoc, hgEt, SSet.const_comp]
      exact (simplicialOvercategoryVertexEquiv _ v).property)⟩
  refine ⟨vEt, ?_⟩
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    rTopEtOvercategoryInclusion,
    simplicialOvercategoryHomEquiv_postcomp_eqToHom
      (SSet.const (rTopEtVertex hX) : (Δ[0] : SSet.{u + 2}) ⟶ _) rTopEt.{u}.ι
      (show (SSet.const (rTopEtVertex hX) : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫ rTopEt.{u}.ι =
        SSet.const (rTopVertexOf hX) from SSet.const_comp (rTopEtVertex hX) rTopEt.{u}.ι),
    ← simplicialOvercategoryVertexEquiv_apply_val]
  dsimp only [vEt]
  rw [Equiv.apply_symm_apply]
  exact hgEt

/-- **HTT Remark 6.3.5.10 (essential image in `RTop_{/X}`)**:
the essential image of `etaleSliceRTopEmbedding hX : sliceBase X ↪ RTop_{/X}` consists precisely
of the étale geometric morphisms `Y ⟶ X`. -/
theorem essImage_etaleSliceRTopEmbedding_iff (hX : IsInfinityTopos.{u, u + 1} X)
    (y : (simplicialOvercategory (SSet.const (rTopVertexOf hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))).HomotopyCategory) :
    (mapHomotopyCategory (etaleSliceRTopEmbedding hX)).essImage y ↔ IsEtaleOverVertex hX y := by
  constructor
  · rintro ⟨a, ⟨e⟩⟩
    induction a using HomotopyCategory.rec with | mk a₀ =>
    have hmem : IsEtaleOverVertex hX
        ((mapHomotopyCategory (etaleSliceRTopEmbedding hX)).obj (HomotopyCategory.mk a₀)) := by
      let vEt := (etaleSliceRTopFunctor hX).app (op ⦋0⦌) a₀
      have hInc : (rTopEtOvercategoryInclusion hX).app (op ⦋0⦌) vEt =
          (etaleSliceRTopEmbedding hX).app (op ⦋0⦌) a₀ :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (etaleSliceRTopFunctor_comp_inclusion hX) (op ⦋0⦌)) a₀
      change (overcategoryVertexEdge (rTopVertexOf hX)
          ((etaleSliceRTopEmbedding hX).app (op ⦋0⦌) a₀)).edge ∈ rTopEt.{u}.obj (op ⦋1⦌)
      rw [← hInc, rTopEtOvercategoryInclusion_vertex_edge hX vEt]
      exact Subtype.property _
    exact (isEtaleOverVertex_isClosedUnderIsomorphisms hX).of_iso e hmem
  · intro hy
    obtain ⟨vEt, hvEt⟩ := exists_rTopEtOvercategory_vertex_of_isEtale hX hy
    have : (mapHomotopyCategory (etaleSliceRTopFunctor hX)).EssSurj :=
      isEssentiallySurjective_etaleSliceRTopFunctor hX
    obtain ⟨u, ⟨eR⟩⟩ := Functor.EssSurj.mem_essImage
      (F := mapHomotopyCategory (etaleSliceRTopFunctor hX)) (HomotopyCategory.mk vEt)
    have hcompEmb : mapHomotopyCategory (etaleSliceRTopEmbedding hX) =
        mapHomotopyCategory (etaleSliceRTopFunctor hX) ⋙
          mapHomotopyCategory (rTopEtOvercategoryInclusion hX) := by
      rw [← etaleSliceRTopFunctor_comp_inclusion hX, mapHomotopyCategory_comp_eq]
    have hObjEmb : (mapHomotopyCategory (etaleSliceRTopEmbedding hX)).obj u =
        (mapHomotopyCategory (rTopEtOvercategoryInclusion hX)).obj
          ((mapHomotopyCategory (etaleSliceRTopFunctor hX)).obj u) :=
      congrArg (fun G : (sliceBase X).HomotopyCategory ⥤ _ ↦ G.obj u) hcompEmb
    refine ⟨u, ⟨eqToIso hObjEmb ≪≫
      (mapHomotopyCategory (rTopEtOvercategoryInclusion hX)).mapIso eR ≪≫
      eqToIso (HomotopyCategory.objEquiv.injective hvEt)⟩⟩

/-- Factorization of `etaleSliceRTopEmbedding hX` into the full subcategory of `RTop_{/X}`
spanned by étale geometric morphisms `Y ⟶ X`. -/
@[expose] def etaleSliceRTopToFullSub (hX : IsInfinityTopos.{u, u + 1} X) :
    sliceBase X ⟶
      (fullSubcategory (simplicialOvercategory (SSet.const (rTopVertexOf hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})))
        (IsEtaleOverVertex hX) : SSet.{u + 2}) :=
  Subcomplex.lift (etaleSliceRTopEmbedding hX)
    (range_le_fullSubcategory_of_vertices _ _ fun a ↦
      (essImage_etaleSliceRTopEmbedding_iff hX _).1 ⟨HomotopyCategory.mk a, ⟨Iso.refl _⟩⟩)

theorem etaleSliceRTopToFullSub_comp_ι (hX : IsInfinityTopos.{u, u + 1} X) :
    etaleSliceRTopToFullSub hX ≫ (fullSubcategory _ (IsEtaleOverVertex hX)).ι =
      etaleSliceRTopEmbedding hX :=
  Subcomplex.lift_ι _ _

/-- **HTT Remark 6.3.5.10 (`X ≃ FullSub(RTop_{/X}, étale)`)**:
`etaleSliceRTopToFullSub hX` is a categorical equivalence onto the full subcategory of `RTop_{/X}`
spanned by étale geometric morphisms `Y ⟶ X`. -/
theorem categoricalEquivalences_etaleSliceRTopToFullSub (hX : IsInfinityTopos.{u, u + 1} X) :
    SSet.categoricalEquivalences (etaleSliceRTopToFullSub hX) := by
  have := hX.quasicategory_ambient
  have : (sliceBase X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (simplicialOvercategory (SSet.const (rTopVertexOf hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  apply categoricalEquivalences_toFullSub_of_essImage (IsEtaleOverVertex hX)
  · rw [etaleSliceRTopToFullSub_comp_ι]
    exact isFullyFaithful_etaleSliceRTopEmbedding hX
  · intro y hy
    rw [etaleSliceRTopToFullSub_comp_ι]
    exact (essImage_etaleSliceRTopEmbedding_iff hX y).2 hy

theorem isCategoricalEquivalence_etaleSliceRTopToFullSub (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsCategoricalEquivalence (etaleSliceRTopToFullSub hX) :=
  .of_categoricalEquivalences _ (categoricalEquivalences_etaleSliceRTopToFullSub hX)

/-- Factorization of `rTopEtOvercategoryInclusion hX : (rTopEt)_{/X} ⟶ RTop_{/X}` into the
full subcategory of `RTop_{/X}` spanned by étale geometric morphisms `Y ⟶ X`. -/
@[expose] def rTopEtOvercategoryToFullSub (hX : IsInfinityTopos.{u, u + 1} X) :
    simplicialOvercategory (SSet.const (rTopEtVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2})) ⟶
      (fullSubcategory (simplicialOvercategory (SSet.const (rTopVertexOf hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})))
        (IsEtaleOverVertex hX) : SSet.{u + 2}) :=
  Subcomplex.lift (rTopEtOvercategoryInclusion hX)
    (range_le_fullSubcategory_of_vertices _ _ fun vEt ↦ by
      change (overcategoryVertexEdge (rTopVertexOf hX)
          ((rTopEtOvercategoryInclusion hX).app (op ⦋0⦌) vEt)).edge ∈ rTopEt.{u}.obj (op ⦋1⦌)
      rw [rTopEtOvercategoryInclusion_vertex_edge hX vEt]
      exact Subtype.property _)

theorem rTopEtOvercategoryToFullSub_comp_ι (hX : IsInfinityTopos.{u, u + 1} X) :
    rTopEtOvercategoryToFullSub hX ≫ (fullSubcategory _ (IsEtaleOverVertex hX)).ι =
      rTopEtOvercategoryInclusion hX :=
  Subcomplex.lift_ι _ _

/-- **HTT Remark 6.3.5.10 (`(rTopEt)_{/X} ≃ FullSub(RTop_{/X}, étale)`)**:
`(rTopEt)_{/X}` is categorically equivalent to the full subcategory of `RTop_{/X}` spanned by
étale geometric morphisms `Y ⟶ X`. -/
theorem categoricalEquivalences_rTopEtOvercategoryToFullSub (hX : IsInfinityTopos.{u, u + 1} X) :
    SSet.categoricalEquivalences (rTopEtOvercategoryToFullSub hX) := by
  have hFac : etaleSliceRTopFunctor hX ≫ rTopEtOvercategoryToFullSub hX =
      etaleSliceRTopToFullSub hX := by
    apply (cancel_mono (fullSubcategory _ (IsEtaleOverVertex hX)).ι).1
    rw [Category.assoc, rTopEtOvercategoryToFullSub_comp_ι, etaleSliceRTopToFullSub_comp_ι,
      etaleSliceRTopFunctor_comp_inclusion]
  exact categoricalEquivalences.of_precomp (etaleSliceRTopFunctor hX) _
    (categoricalEquivalences_etaleSliceRTopFunctor hX)
    (hFac ▸ categoricalEquivalences_etaleSliceRTopToFullSub hX)

end RTopEmbedding

/-! ### Section 7: Universal transfer to arbitrary slice lifts (Consequence 6) -/

section SliceLiftTransfer

variable {X : SSet.{u + 1}}

/-- **Universal transfer of full faithfulness to arbitrary slice lifts** (HTT Remark 6.3.5.10):
any functor `χ' : (sliceBase X)ᵒᵖ ⟶ (lTopEt)_{X/}` whose underlying functor into `lTopEt`
classifies `targetEval X : Fun(Δ¹, X) ⟶ X` and sends a final object `t` of `X` to an
equivalence `X ≃ χ'₀(t)` is fully faithful.

Note on `#2633` (`HigherToposTheory.Chapter7.ToposShape.ActualSliceFullFaithfulness`):
that module handles the special case `X = spaces.{u}` into the bare ∞-categories `LTopᵒᵖ` and
`RTop` (where initiality of `spaces` identifies `LTop_{S/} ≃ LTop`); for general `X`, lifting to
the undercategory `(lTopEt)_{X/}` is essential (`EtaleSliceFunctor.twoPointsFiberSwap_regression`). -/
theorem isFullyFaithful_of_sliceLift (hX : IsInfinityTopos.{u, u + 1} X)
    {χ' : (sliceBase X).op ⟶ simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2}))}
    (hClass : ClassifiesCartesianFibration (targetEval X)
      (oppositeOfClassifier ((χ' ≫ simplicialUndercategoryProjection _) ≫
        EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι)))
    {t : X _⦋0⦌} (ht : IsFinal X t)
    (hFinalIso : IsIso (homMk (undercategoryVertexEdge (etaleVertex hX)
      (χ'.app (op ⦋0⦌) (sliceBaseOpVertex t))))) :
    SimplicialMap.IsFullyFaithful χ' := by
  have := hX.quasicategory_ambient
  have : (sliceBase X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (sliceBase X).op.Quasicategory := quasicategory_op
  have : (simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  obtain ⟨Φ, -, hΦCat, hHom⟩ :=
    exists_baseTwist_areHomotopic_of_sliceLift hX hClass ht hFinalIso
  exact ((isFullyFaithful_etaleSliceFunctor hX).comp (isFullyFaithful_of_categoricalEquivalences hΦCat)).of_areHomotopic hHom.symm

/-- **Universal transfer of categorical equivalence to arbitrary slice lifts** (HTT Remark 6.3.5.10):
any slice lift `χ' : (sliceBase X)ᵒᵖ ⟶ (lTopEt)_{X/}` classifying `targetEval X` with an
equivalence at a final object is a Joyal categorical equivalence. -/
theorem categoricalEquivalences_of_sliceLift (hX : IsInfinityTopos.{u, u + 1} X)
    {χ' : (sliceBase X).op ⟶ simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2}))}
    (hClass : ClassifiesCartesianFibration (targetEval X)
      (oppositeOfClassifier ((χ' ≫ simplicialUndercategoryProjection _) ≫
        EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι)))
    {t : X _⦋0⦌} (ht : IsFinal X t)
    (hFinalIso : IsIso (homMk (undercategoryVertexEdge (etaleVertex hX)
      (χ'.app (op ⦋0⦌) (sliceBaseOpVertex t))))) :
    SSet.categoricalEquivalences χ' := by
  have := hX.quasicategory_ambient
  have : (sliceBase X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (sliceBase X).op.Quasicategory := quasicategory_op
  have : (simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  obtain ⟨Φ, -, hΦCat, hHom⟩ :=
    exists_baseTwist_areHomotopic_of_sliceLift hX hClass ht hFinalIso
  exact categoricalEquivalences_of_areHomotopic
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_etaleSliceFunctor hX) hΦCat)
    hHom.symm

/-- Book `IsCategoricalEquivalence` form of `categoricalEquivalences_of_sliceLift`. -/
theorem isCategoricalEquivalence_of_sliceLift (hX : IsInfinityTopos.{u, u + 1} X)
    {χ' : (sliceBase X).op ⟶ simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2}))}
    (hClass : ClassifiesCartesianFibration (targetEval X)
      (oppositeOfClassifier ((χ' ≫ simplicialUndercategoryProjection _) ≫
        EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι)))
    {t : X _⦋0⦌} (ht : IsFinal X t)
    (hFinalIso : IsIso (homMk (undercategoryVertexEdge (etaleVertex hX)
      (χ'.app (op ⦋0⦌) (sliceBaseOpVertex t))))) :
    SimplicialMap.IsCategoricalEquivalence χ' :=
  .of_categoricalEquivalences _ (categoricalEquivalences_of_sliceLift hX hClass ht hFinalIso)

private theorem mountedSliceLift_transport (hX : IsInfinityTopos.{u, u + 1} X)
    {χ' : (sliceBase X).op ⟶ simplicialUndercategory (SSet.const (mountedEtaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (HigherToposTheory.lTopEt.{u} : SSet.{u + 2}))}
    (hClass : ClassifiesCartesianFibration (targetEval X)
      (oppositeOfClassifier ((χ' ≫ simplicialUndercategoryProjection _) ≫
        HigherToposTheory.lTopEt.{u}.ι ≫ LTop.{u}.ι)))
    {t : X _⦋0⦌}
    (hFinalIso : IsIso (homMk (undercategoryVertexEdge (mountedEtaleVertex hX)
      (χ'.app (op ⦋0⦌) (sliceBaseOpVertex t))))) :
    ClassifiesCartesianFibration (targetEval X)
      (oppositeOfClassifier (((χ' ≫ (etaleUndercategoryIsoMounted hX).inv) ≫
        simplicialUndercategoryProjection _) ≫
        EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι)) ∧
    IsIso (homMk (undercategoryVertexEdge (etaleVertex hX)
      ((χ' ≫ (etaleUndercategoryIsoMounted hX).inv).app (op ⦋0⦌) (sliceBaseOpVertex t)))) := by
  let i := etaleUndercategoryIsoMounted hX
  let χ₀ := χ' ≫ i.inv
  have hProj : χ₀ ≫ simplicialUndercategoryProjection _ ≫ EtaleSliceFunctor.lTopEt.{u}.ι =
      (χ' ≫ simplicialUndercategoryProjection _) ≫ HigherToposTheory.lTopEt.{u}.ι := by
    dsimp only [χ₀, i, etaleUndercategoryIsoMounted]
    rw [Category.assoc, ← Category.assoc (simplicialUndercategoryChange _ _ _ _),
      simplicialUndercategoryChange_projection, Category.assoc]
    have hInv_ι : etaleSliceFunctor_lTopEt_iso.{u}.inv ≫ EtaleSliceFunctor.lTopEt.{u}.ι =
        HigherToposTheory.lTopEt.{u}.ι := by
      rw [Iso.inv_comp_eq]
      exact etaleSliceFunctor_lTopEt_iso_hom_comp_ι.symm
    rw [hInv_ι, Category.assoc]
  refine ⟨?_, ?_⟩
  · have hEq : (χ₀ ≫ simplicialUndercategoryProjection _) ≫
        EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι =
        (χ' ≫ simplicialUndercategoryProjection _) ≫
          HigherToposTheory.lTopEt.{u}.ι ≫ LTop.{u}.ι := by
      rw [← Category.assoc, ← Category.assoc, Category.assoc χ₀, hProj, Category.assoc]
    rwa [hEq]
  · let e := undercategoryVertexEdge (mountedEtaleVertex hX) (χ'.app (op ⦋0⦌) (sliceBaseOpVertex t))
    let e₀ := undercategoryVertexEdge (etaleVertex hX) (χ₀.app (op ⦋0⦌) (sliceBaseOpVertex t))
    have hMap : (e.map etaleSliceFunctor_lTopEt_iso.{u}.inv).edge = e₀.edge := by
      change etaleSliceFunctor_lTopEt_iso.{u}.inv.app (op ⦋1⦌) (SSet.yonedaEquiv
          ((simplicialJoinStdIso 0 0).inv ≫
            (simplicialUndercategoryVertexEquiv _ (χ'.app (op ⦋0⦌) (sliceBaseOpVertex t))).val)) =
        SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
          (simplicialUndercategoryVertexEquiv _ (χ₀.app (op ⦋0⦌) (sliceBaseOpVertex t))).val)
      rw [simplicialUndercategoryVertexEquiv_apply_val,
        simplicialUndercategoryVertexEquiv_apply_val]
      have hχ₀ : SSet.yonedaEquiv.symm (χ₀.app (op ⦋0⦌) (sliceBaseOpVertex t)) =
          SSet.yonedaEquiv.symm (χ'.app (op ⦋0⦌) (sliceBaseOpVertex t)) ≫ i.inv := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      rw [hχ₀, show i.inv = simplicialUndercategoryChange (SSet.const (mountedEtaleVertex hX)) (𝟙 _)
          etaleSliceFunctor_lTopEt_iso.{u}.inv _ from rfl,
        simplicialUndercategoryHomEquiv_change]
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc]
      exact (SSet.yonedaEquiv_comp _ _).symm
    have hIsoMap : IsIso (homMk (e.map etaleSliceFunctor_lTopEt_iso.{u}.inv)) :=
      inferInstanceAs (IsIso ((mapHomotopyCategory etaleSliceFunctor_lTopEt_iso.{u}.inv).map (homMk e)))
    have key {a b a' b' : (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2}) _⦋0⦌}
        (k : Edge a b) (k' : Edge a' b') (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) :
        IsIso (homMk k') := by
      obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
      obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
      obtain rfl := Edge.ext hk
      exact hi
    exact key _ e₀ hMap hIsoMap

/-- Mounted-`HigherToposTheory.lTopEt` version of `isFullyFaithful_of_sliceLift`. -/
theorem isFullyFaithful_of_mountedSliceLift (hX : IsInfinityTopos.{u, u + 1} X)
    {χ' : (sliceBase X).op ⟶ simplicialUndercategory (SSet.const (mountedEtaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (HigherToposTheory.lTopEt.{u} : SSet.{u + 2}))}
    (hClass : ClassifiesCartesianFibration (targetEval X)
      (oppositeOfClassifier ((χ' ≫ simplicialUndercategoryProjection _) ≫
        HigherToposTheory.lTopEt.{u}.ι ≫ LTop.{u}.ι)))
    {t : X _⦋0⦌} (ht : IsFinal X t)
    (hFinalIso : IsIso (homMk (undercategoryVertexEdge (mountedEtaleVertex hX)
      (χ'.app (op ⦋0⦌) (sliceBaseOpVertex t))))) :
    SimplicialMap.IsFullyFaithful χ' := by
  obtain ⟨hClass₀, hFinalIso₀⟩ := mountedSliceLift_transport hX hClass hFinalIso
  have hFF₀ := isFullyFaithful_of_sliceLift hX hClass₀ ht hFinalIso₀
  have hEq : (χ' ≫ (etaleUndercategoryIsoMounted hX).inv) ≫ (etaleUndercategoryIsoMounted hX).hom = χ' := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hEq]
  exact hFF₀.comp (isFullyFaithful_of_categoricalEquivalences (categoricalEquivalences.of_isIso _))

/-- Mounted-`HigherToposTheory.lTopEt` version of `categoricalEquivalences_of_sliceLift`. -/
theorem categoricalEquivalences_of_mountedSliceLift (hX : IsInfinityTopos.{u, u + 1} X)
    {χ' : (sliceBase X).op ⟶ simplicialUndercategory (SSet.const (mountedEtaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (HigherToposTheory.lTopEt.{u} : SSet.{u + 2}))}
    (hClass : ClassifiesCartesianFibration (targetEval X)
      (oppositeOfClassifier ((χ' ≫ simplicialUndercategoryProjection _) ≫
        HigherToposTheory.lTopEt.{u}.ι ≫ LTop.{u}.ι)))
    {t : X _⦋0⦌} (ht : IsFinal X t)
    (hFinalIso : IsIso (homMk (undercategoryVertexEdge (mountedEtaleVertex hX)
      (χ'.app (op ⦋0⦌) (sliceBaseOpVertex t))))) :
    SSet.categoricalEquivalences χ' := by
  obtain ⟨hClass₀, hFinalIso₀⟩ := mountedSliceLift_transport hX hClass hFinalIso
  have hCat₀ := categoricalEquivalences_of_sliceLift hX hClass₀ ht hFinalIso₀
  have hEq : (χ' ≫ (etaleUndercategoryIsoMounted hX).inv) ≫ (etaleUndercategoryIsoMounted hX).hom = χ' := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hEq]
  exact categoricalEquivalences.comp_mem _ _ hCat₀ (categoricalEquivalences.of_isIso _)

/-- Book `IsCategoricalEquivalence` form of `categoricalEquivalences_of_mountedSliceLift`. -/
theorem isCategoricalEquivalence_of_mountedSliceLift (hX : IsInfinityTopos.{u, u + 1} X)
    {χ' : (sliceBase X).op ⟶ simplicialUndercategory (SSet.const (mountedEtaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (HigherToposTheory.lTopEt.{u} : SSet.{u + 2}))}
    (hClass : ClassifiesCartesianFibration (targetEval X)
      (oppositeOfClassifier ((χ' ≫ simplicialUndercategoryProjection _) ≫
        HigherToposTheory.lTopEt.{u}.ι ≫ LTop.{u}.ι)))
    {t : X _⦋0⦌} (ht : IsFinal X t)
    (hFinalIso : IsIso (homMk (undercategoryVertexEdge (mountedEtaleVertex hX)
      (χ'.app (op ⦋0⦌) (sliceBaseOpVertex t))))) :
    SimplicialMap.IsCategoricalEquivalence χ' :=
  .of_categoricalEquivalences _
    (categoricalEquivalences_of_mountedSliceLift hX hClass ht hFinalIso)

end SliceLiftTransfer

end

end HigherToposTheory.EtaleSliceFullFaithfulness
