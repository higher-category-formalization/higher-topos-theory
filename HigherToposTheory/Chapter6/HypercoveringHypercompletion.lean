module

public import HigherToposTheory.Chapter6.Hypercoverings
public import HigherToposTheory.Chapter7.HypercompletionExistence

import HigherToposTheory.Chapter6.CotopologicalEffectiveEpimorphisms
import HigherToposTheory.Chapter6.FiniteSemisimplexMatching
import HigherToposTheory.Chapter6.SemisimplicialObjects

/-!
# Hypercoverings and hypercompletion

[HTT Lemma 6.5.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=694)
(April 9, 2017, printed p. 676). For an `∞`-topos `X`, a simplicial object `U` in `X`, and any
left adjoint `L : X ⟶ X^` to the inclusion of the hypercomplete objects, `U` is a hypercovering of
`X` precisely when `U ≫ L` is a hypercovering of `X^`.

## Main declarations

* `IsPointwiseRightKan.postcomp_diagramDegreeAtMost_of_isLeftExact`: any left exact functor
  `F : X ⟶ Y` between quasicategories preserves `k`-coskeletal simplicial objects
  (`IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost k)`) for every cutoff
  `k : WithBot ℕ` (both `⊥` and finite degrees `n : ℕ`).
* `IsCoskeletonUnit.postcomp_of_isLeftExact`: postcomposition `(ihom (N(Δ)ᵒᵖ)).map F` along a left
  exact functor `F` sends `k`-coskeleton unit morphisms in `X` to `k`-coskeleton unit morphisms in
  `Y`.
* `IsHypercovering.postcomp`: a left exact functor `F : X ⟶ Y` preserving colimits of simplicial
  objects carries hypercoverings of `X` to hypercoverings of `Y`.
* `isHypercovering_postcomp_iff_of_isEffectiveEpimorphism_map_iff` and
  `ReflectsIsoOnMonomorphisms.isHypercovering_postcomp_iff`: single-universe invariance of
  `IsHypercovering` along a left exact functor that preserves and reflects effective epimorphisms
  when the source admits countable limits.
* `GeometricMorphism.isHypercovering_inverseImage_iff` and
  `IsCotopologicalLocalization.isHypercovering_map_iff`: invariance of `IsHypercovering` along
  cotopological inverse images and cotopological localizations.
* `IsInfinityTopos.isHypercovering_hypercompletion_iff`: **HTT Lemma 6.5.3.4** for an `∞`-topos
  `X` and an arbitrary left adjoint `L` to the inclusion
  `(fullSubcategory X (hypercompleteObjects X)).ι`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Finite cofinal matching reindexing for `diagramDegreeAtMost` -/

section FiniteMatchingBridge

private def undercategoryIsoOfIso {B' B : SSet.{u}} (eB : B' ≅ B)
    {σ' : (Δ[0] : SSet.{u}) ⟶ B'} {σ : (Δ[0] : SSet.{u}) ⟶ B} (hσ : σ' ≫ eB.hom = σ) :
    simplicialUndercategory σ' ≅ simplicialUndercategory σ where
  hom := simplicialUndercategoryChange (r := σ) σ' (𝟙 Δ[0]) eB.hom (by rw [Category.id_comp, hσ])
  inv := simplicialUndercategoryChange (r := σ') σ (𝟙 Δ[0]) eB.inv
    (by rw [Category.id_comp, ← hσ, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  hom_inv_id := by
    apply (simplicialUndercategoryHomEquiv σ' (simplicialUndercategory σ')).injective
    apply Subtype.ext
    have h1 := simplicialUndercategoryHomEquiv_change (r := σ) σ' (𝟙 Δ[0]) eB.hom
      (by rw [Category.id_comp, hσ]) (𝟙 (simplicialUndercategory σ'))
    rw [Category.id_comp] at h1
    rw [simplicialUndercategoryHomEquiv_change, h1]
    have hid : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (simplicialUndercategory σ')) =
        𝟙 _ := by
      rw [← prod_id, CategoryTheory.Functor.map_id]
    rw [hid]
    simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    apply (simplicialUndercategoryHomEquiv σ (simplicialUndercategory σ)).injective
    apply Subtype.ext
    have h2 := simplicialUndercategoryHomEquiv_change (r := σ') σ (𝟙 Δ[0]) eB.inv
      (by rw [Category.id_comp, ← hσ, Category.assoc, Iso.hom_inv_id, Category.comp_id])
      (𝟙 (simplicialUndercategory σ))
    rw [Category.id_comp] at h2
    rw [simplicialUndercategoryHomEquiv_change, h2]
    have hid : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (simplicialUndercategory σ)) =
        𝟙 _ := by
      rw [← prod_id, CategoryTheory.Functor.map_id]
    rw [hid]
    simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem undercategoryIsoOfIso_projection {B' B : SSet.{u}} (eB : B' ≅ B)
    {σ' : (Δ[0] : SSet.{u}) ⟶ B'} {σ : (Δ[0] : SSet.{u}) ⟶ B} (hσ : σ' ≫ eB.hom = σ) :
    (undercategoryIsoOfIso eB hσ).hom ≫ simplicialUndercategoryProjection σ =
      simplicialUndercategoryProjection σ' ≫ eB.hom := by
  dsimp only [undercategoryIsoOfIso]
  rw [simplicialUndercategoryProjection_homEquiv]
  have h1 := simplicialUndercategoryHomEquiv_change (r := σ) σ' (𝟙 Δ[0]) eB.hom
    (by rw [Category.id_comp, hσ]) (𝟙 (simplicialUndercategory σ'))
  rw [Category.id_comp] at h1
  rw [h1]
  have hid : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (simplicialUndercategory σ')) =
      𝟙 _ := by
    rw [← prod_id, CategoryTheory.Functor.map_id]
  have hproj : simplicialUndercategoryProjection σ' =
      simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialUndercategory σ') ≫
        (simplicialUndercategoryHomEquiv σ' _ (𝟙 (simplicialUndercategory σ'))).val := by
    simpa only [Category.id_comp] using
      simplicialUndercategoryProjection_homEquiv σ' (𝟙 (simplicialUndercategory σ'))
  rw [hid, Category.id_comp, ← Category.assoc, ← hproj]

private def raisedTruncatedToDegreeAtMost (k : ℕ) :
    AsSmall.{u} (SimplexCategory.Truncated k) ⥤
      (SimplicialCoskeleton.degreeAtMost.{u} (k : WithBot ℕ)).FullSubcategory where
  obj x := ⟨AsSmall.up.obj (AsSmall.down.obj x).obj,
    WithBot.coe_le_coe.2 (AsSmall.down.obj x).property⟩
  map f := ObjectProperty.homMk (AsSmall.up.map (AsSmall.down.map f).hom)
  map_id _ := rfl
  map_comp _ _ := rfl

private def degreeAtMostToRaisedTruncated (k : ℕ) :
    (SimplicialCoskeleton.degreeAtMost.{u} (k : WithBot ℕ)).FullSubcategory ⥤
      AsSmall.{u} (SimplexCategory.Truncated k) where
  obj x := AsSmall.up.obj ⟨AsSmall.down.obj x.obj, WithBot.coe_le_coe.1 x.property⟩
  map f := AsSmall.up.map (ObjectProperty.homMk (AsSmall.down.map f.hom))
  map_id _ := rfl
  map_comp _ _ := rfl

private def raisedTruncatedCatIso (k : ℕ) :
    Cat.of (AsSmall.{u} (SimplexCategory.Truncated k)) ≅
      Cat.of (SimplicialCoskeleton.degreeAtMost.{u} (k : WithBot ℕ)).FullSubcategory where
  hom := (raisedTruncatedToDegreeAtMost k).toCatHom
  inv := (degreeAtMostToRaisedTruncated k).toCatHom
  hom_inv_id := rfl
  inv_hom_id := rfl

private def truncatedNerveOpIso (k : ℕ) :
    nerve (AsSmall.{u} (SimplexCategory.Truncated k))ᵒᵖ ≅
      SimplicialCoskeleton.truncatedIndex.{u} (k : WithBot ℕ) :=
  nerveOpIso (AsSmall.{u} (SimplexCategory.Truncated k)) ≪≫
    opFunctor.mapIso (nerveFunctor.mapIso (raisedTruncatedCatIso.{u} k)) ≪≫
    SimplicialCoskeleton.truncatedIndexIso.{u} (k : WithBot ℕ)

set_option backward.isDefEq.respectTransparency false in
private theorem truncatedNerveOpIso_inclusion (k : ℕ) :
    (truncatedNerveOpIso.{u} k).hom ≫ SimplicialCoskeleton.inclusion.{u} (k : WithBot ℕ) =
      nerveMap (SemiSimplexCoskeletal.raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op ≫
        simplexNerveOpIso.{u}.hom := by
  dsimp only [truncatedNerveOpIso, simplexNerveOpIso]
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    SimplicialCoskeleton.truncatedIndexIso_inclusion, Functor.mapIso_hom,
    ← Functor.map_comp]
  have hcat : (nerveFunctor.mapIso (raisedTruncatedCatIso.{u} k)).hom ≫
      nerveMap (SimplicialCoskeleton.degreeAtMost.{u} (k : WithBot ℕ)).ι =
      nerveMap (SemiSimplexCoskeletal.raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)) :=
    rfl
  rw [hcat, ← nerveMap_op_comp_nerveOpIso_hom]

private def simplexSliceOpToStructuredArrow (k m : ℕ) :
    (AsSmall.{u} (SemiSimplexCoskeletal.SimplexSlice k m))ᵒᵖ ⥤
      StructuredArrow (SemiSimplexCoskeletal.ambientObject.{u} ⦋m⦌)
        (SemiSimplexCoskeletal.raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op where
  obj x := StructuredArrow.mk
    (Y := SemiSimplexCoskeletal.ambientObject.{u} (AsSmall.down.obj x.unop).left)
    (AsSmall.up.map (AsSmall.down.obj x.unop).hom).op
  map {x y} f := StructuredArrow.homMk
    (AsSmall.up.map (AsSmall.down.map f.unop).left).op
    (by
      apply Quiver.Hom.unop_inj
      rw [CategoryTheory.unop_comp]
      change AsSmall.up.map ((SimplexCategory.Truncated.inclusion k).map
          (AsSmall.down.map f.unop).left) ≫
          AsSmall.up.map (AsSmall.down.obj x.unop).hom =
        AsSmall.up.map (AsSmall.down.obj y.unop).hom
      rw [← CategoryTheory.Functor.map_comp, CostructuredArrow.w])
  map_id _ := by apply StructuredArrow.ext; rfl
  map_comp _ _ := by apply StructuredArrow.ext; rfl

private def structuredArrowToSimplexSliceOp (k m : ℕ) :
    StructuredArrow (SemiSimplexCoskeletal.ambientObject.{u} ⦋m⦌)
        (SemiSimplexCoskeletal.raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op ⥤
      (AsSmall.{u} (SemiSimplexCoskeletal.SimplexSlice k m))ᵒᵖ where
  obj z := op (AsSmall.up.obj (CostructuredArrow.mk
    (Y := AsSmall.down.obj z.right.unop) (AsSmall.down.map z.hom.unop)))
  map g := (AsSmall.up.map (CostructuredArrow.homMk (AsSmall.down.map g.right.unop)
    (by
      have hw := Quiver.Hom.op_inj (StructuredArrow.w g)
      exact congrArg AsSmall.down.map hw))).op
  map_id _ := by
    apply Quiver.Hom.unop_inj
    apply congrArg AsSmall.up.map
    apply CostructuredArrow.ext
    rfl
  map_comp _ _ := by
    apply Quiver.Hom.unop_inj
    apply congrArg AsSmall.up.map
    apply CostructuredArrow.ext
    rfl

set_option backward.isDefEq.respectTransparency false in
private def simplexSliceOpStructuredArrowCatIso (k m : ℕ) :
    Cat.of (AsSmall.{u} (SemiSimplexCoskeletal.SimplexSlice k m))ᵒᵖ ≅
      Cat.of (StructuredArrow (SemiSimplexCoskeletal.ambientObject.{u} ⦋m⦌)
        (SemiSimplexCoskeletal.raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op) where
  hom := (simplexSliceOpToStructuredArrow.{u} k m).toCatHom
  inv := (structuredArrowToSimplexSliceOp.{u} k m).toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext
      (fun ⟨⟨⟨_, ⟨⟨⟩⟩, _⟩⟩⟩ ↦ rfl)
      (fun ⟨⟨⟨_, ⟨⟨⟩⟩, _⟩⟩⟩ ⟨⟨⟨_, ⟨⟨⟩⟩, _⟩⟩⟩ f ↦ ?_)
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    apply Quiver.Hom.unop_inj
    apply congrArg AsSmall.up.map
    apply CostructuredArrow.ext
    rfl
  inv_hom_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext
      (fun ⟨⟨⟨⟩⟩, ⟨⟨_⟩⟩, _⟩ ↦ rfl)
      (fun ⟨⟨⟨⟩⟩, ⟨⟨_⟩⟩, _⟩ ⟨⟨⟨⟩⟩, ⟨⟨_⟩⟩, _⟩ g ↦ ?_)
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    apply StructuredArrow.ext
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem const_ambientObject_comp_simplexNerveOpIso (m : ℕ) :
    (SSet.const (nerveVertex (SemiSimplexCoskeletal.ambientObject.{u} ⦋m⦌)) :
      (Δ[0] : SSet.{u}) ⟶ SemiSimplexCoskeletal.SimplexIndex.{u}) ≫ simplexNerveOpIso.{u}.hom =
      SSet.yonedaEquiv.symm (simplexVertex.{u} m) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.const_comp, SSet.yonedaEquiv_const]
  apply SSet.opObjEquiv.injective
  rw [simplexVertex, Equiv.apply_symm_apply]
  apply ComposableArrows.ext₀
  exact nerveOpIso_hom_app_obj _ _ 0

private def pullbackCospanIso {A₁ B₁ C₁ A₂ B₂ C₂ : SSet.{u}}
    {f₁ : A₁ ⟶ C₁} {g₁ : B₁ ⟶ C₁} {f₂ : A₂ ⟶ C₂} {g₂ : B₂ ⟶ C₂}
    (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂) (eC : C₁ ≅ C₂)
    (hf : eA.hom ≫ f₂ = f₁ ≫ eC.hom) (hg : eB.hom ≫ g₂ = g₁ ≫ eC.hom) :
    pullback f₁ g₁ ≅ pullback f₂ g₂ where
  hom := pullback.map f₁ g₁ f₂ g₂ eA.hom eB.hom eC.hom hf.symm hg.symm
  inv := pullback.map f₂ g₂ f₁ g₁ eA.inv eB.inv eC.inv
    (by rw [Iso.comp_inv_eq, Category.assoc, ← hf, Iso.inv_hom_id_assoc])
    (by rw [Iso.comp_inv_eq, Category.assoc, ← hg, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    apply pullback.hom_ext
    · dsimp only [pullback.map]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · dsimp only [pullback.map]
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · dsimp only [pullback.map]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · dsimp only [pullback.map]
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- Canonical isomorphism from `nerve (AsSmall (SimplexSlice k m))ᵒᵖ` to the outgoing comma link
`rightCommaLink (diagramDegreeAtMost k) (simplexVertex m)`. -/
private def simplexSliceNerveIsoRightCommaLink (k m : ℕ) :
    nerve (AsSmall.{u} (SemiSimplexCoskeletal.SimplexSlice k m))ᵒᵖ ≅
      PointwiseKanExtension.rightCommaLink
        (SimplicialCoskeleton.diagramDegreeAtMost.{u} (k : WithBot ℕ)) (simplexVertex.{u} m) :=
  let G := (SemiSimplexCoskeletal.raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op
  let d₀ := SemiSimplexCoskeletal.ambientObject.{u} ⦋m⦌
  let σ' : (Δ[0] : SSet.{u}) ⟶ SemiSimplexCoskeletal.SimplexIndex.{u} := SSet.const (nerveVertex d₀)
  nerveFunctor.mapIso (simplexSliceOpStructuredArrowCatIso.{u} k m) ≪≫
    nerveStructuredArrowIso G d₀ ≪≫
    pullbackSymmetry (nerveMap G) (simplicialUndercategoryProjection σ') ≪≫
    pullbackCospanIso
      (undercategoryIsoOfIso simplexNerveOpIso.{u} (const_ambientObject_comp_simplexNerveOpIso m))
      (truncatedNerveOpIso.{u} k)
      simplexNerveOpIso.{u}
      (undercategoryIsoOfIso_projection simplexNerveOpIso.{u}
        (const_ambientObject_comp_simplexNerveOpIso m))
      (truncatedNerveOpIso_inclusion k)

private theorem isCofinal_op_nerveMap_local {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (h : IsCofinal (nerveMap F)) :
    IsCofinal (opFunctor.map (nerveMap F.op)) := by
  let a := (opFunctor.mapIso (nerveOpIso A)) ≪≫ opFunctorCompOpFunctorIso.app (nerve A)
  let b := (opFunctor.mapIso (nerveOpIso B)) ≪≫ opFunctorCompOpFunctorIso.app (nerve B)
  have hnat : opFunctor.map (opFunctor.map (nerveMap F)) ≫
      (opFunctorCompOpFunctorIso.app (nerve B)).hom =
      (opFunctorCompOpFunctorIso.app (nerve A)).hom ≫ nerveMap F :=
    opFunctorCompOpFunctorIso.hom.naturality (nerveMap F)
  have hSquare : opFunctor.map (nerveMap F.op) ≫ b.hom = a.hom ≫ nerveMap F := by
    dsimp only [a, b, Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc, ← opFunctor.map_comp, nerveMap_op_comp_nerveOpIso_hom,
      opFunctor.map_comp, Category.assoc, hnat, ← Category.assoc]
  have heq : opFunctor.map (nerveMap F.op) = (a.hom ≫ nerveMap F) ≫ b.inv :=
    (Iso.eq_comp_inv b).2 hSquare
  rw [heq]
  exact ((isCofinal_of_isIso a.hom).comp h).comp (isCofinal_of_isIso b.inv)

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeLimitConeDiagram_restrict_local {A B X : SSet.{u}} (j : A ⟶ B)
    (q : simplicialLeftCone B ⟶ X) :
    oppositeLimitConeDiagram
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j) ≫ q) =
      simplicialJoinBifunctor.map (opFunctor.map j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        oppositeLimitConeDiagram q := by
  have h : (simplicialLeftConeOpIso A).inv ≫
        opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j)) =
      simplicialJoinBifunctor.map (opFunctor.map j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialLeftConeOpIso B).inv := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinOpIso
      (Δ[0] : SSet.{u}) B).hom).1
    dsimp only [simplicialLeftConeOpIso, Iso.trans_inv, Functor.mapIso_inv]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hNat := LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality
      (𝟙 (Δ[0] : SSet.{u})) j
    rw [opFunctor.map_id] at hNat
    change opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j)) ≫ _ = _ at hNat
    rw [hNat, Iso.inv_hom_id_assoc]
    have hp : ((Iso.refl A.op).prod (stdSimplex.opIso ⦋0⦌)).inv ≫
        (opFunctor.map j ×ₘ 𝟙 ((Δ[0] : SSet.{u}).op)) =
      (opFunctor.map j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        ((Iso.refl B.op).prod (stdSimplex.opIso ⦋0⦌)).inv :=
      Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    have hm := congrArg simplicialJoinBifunctor.map hp
    simp only [Functor.map_comp] at hm
    exact hm
  unfold oppositeLimitConeDiagram
  rw [Functor.map_comp, ← Category.assoc, h, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_restrict_iff_of_isCofinal_op {A B X : SSet.{u}} [X.Quasicategory]
    {j : A ⟶ B} (hj : IsCofinal (opFunctor.map j)) (q : simplicialLeftCone B ⟶ X) :
    IsLimitDiagram q ↔
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j) ≫ q) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  rw [isLimitDiagram_iff_isColimitDiagram_opposite q,
    isLimitDiagram_iff_isColimitDiagram_opposite
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j) ≫ q),
    oppositeLimitConeDiagram_restrict_local]
  exact isColimitDiagram_restrict_iff hj (oppositeLimitConeDiagram q)

/-- Any left exact functor `F : X ⟶ Y` between quasicategories preserves `k`-coskeletal simplicial
objects (`IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost k)`) for every cutoff
`k : WithBot ℕ` (both `⊥` and finite natural cutoffs). -/
theorem IsPointwiseRightKan.postcomp_diagramDegreeAtMost_of_isLeftExact
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {F : X ⟶ Y} (hF : IsLeftExact F) {k : WithBot ℕ} {V : SimplicialObjectIn X}
    (hV : IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost.{u} k) V) :
    IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost.{u} k) (V ≫ F) := by
  induction k using WithBot.recBotCoe with
  | bot =>
    rw [isPointwiseRightKan_bot_iff] at hV ⊢
    intro m
    have hdeg : SSet.yonedaEquiv (SimplicialObjectIn.degree (V ≫ F) m) =
        F.app (op ⦋0⦌) (SSet.yonedaEquiv (V.degree m)) := by
      rw [SimplicialObjectIn.yonedaEquiv_degree, SimplicialObjectIn.yonedaEquiv_degree]
      rfl
    rw [hdeg]
    exact hF.isFinal_image (hV m)
  | coe n =>
    intro x
    obtain ⟨m, rfl⟩ := exists_eq_simplexVertex x
    let K := nerve (AsSmall.{u} (SemiSimplexCoskeletal.SemiSlice n m))ᵒᵖ
    have hK : K.Finite := SemiSimplexCoskeletal.finite_nerve_raisedSemiSlice_op.{u} n m
    let j : K ⟶ PointwiseKanExtension.rightCommaLink
        (SimplicialCoskeleton.diagramDegreeAtMost.{u} (n : WithBot ℕ)) (simplexVertex.{u} m) :=
      SemiSimplexCoskeletal.rightSliceComparison.{u} n m ≫
        (simplexSliceNerveIsoRightCommaLink.{u} n m).hom
    have hj : IsCofinal (opFunctor.map j) := by
      dsimp only [j]
      rw [opFunctor.map_comp]
      exact (isCofinal_op_nerveMap_local
        (SemiSimplexCoskeletal.raisedFunctor.{u} (SemiSimplexCoskeletal.sliceComparison n m))
        (SemiSimplexCoskeletal.isCofinal_nerveMap_raisedSliceComparison.{u} n m)).comp
        (isCofinal_of_isIso ((opFunctor.mapIso (simplexSliceNerveIsoRightCommaLink.{u} n m)).hom))
    let P := SimplicialCoskeleton.diagramDegreeAtMost.{u} (n : WithBot ℕ)
    let sv := simplexVertex.{u} m
    have hcX : IsLimitDiagram
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j) ≫
          PointwiseKanExtension.inducedRightCommaCone P V sv) :=
      (isLimitDiagram_restrict_iff_of_isCofinal_op hj _).1 (hV sv)
    have hcY : IsLimitDiagram
        ((simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j) ≫
          PointwiseKanExtension.inducedRightCommaCone P V sv) ≫ F) :=
      hF.isLimitDiagram_postcomp hK hcX
    have hcone : (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j) ≫
        PointwiseKanExtension.inducedRightCommaCone P V sv) ≫ F =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j) ≫
          PointwiseKanExtension.inducedRightCommaCone P (V ≫ F) sv := by
      dsimp only [PointwiseKanExtension.inducedRightCommaCone]
      simp only [Category.assoc]
    rw [hcone] at hcY
    exact (isLimitDiagram_restrict_iff_of_isCofinal_op hj _).2 hcY

end FiniteMatchingBridge

/-! ### Transport of coskeleton units and hypercoverings -/

section CoskeletonUnitTransport

private theorem functionSpaceVertex_eq_curry_local {B X : SSet.{u}} (F : B ⟶ X) :
    functionSpaceVertexEquiv B X F = SSet.yonedaEquiv (curry (fst B Δ[0] ≫ F)) := by
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry',
    ← curry_natural_left, CartesianMonoidalCategory.rightUnitor_hom, whiskerLeft_fst_assoc]

private theorem ihom_map_app_functionSpaceVertexEquiv {B X Y : SSet.{u}} (U : B ⟶ X) (F : X ⟶ Y) :
    ((ihom B).map F).app (op ⦋0⦌) (functionSpaceVertexEquiv B X U) =
      functionSpaceVertexEquiv B Y (U ≫ F) := by
  rw [functionSpaceVertex_eq_curry_local U, functionSpaceVertex_eq_curry_local (U ≫ F),
    ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]

private theorem functionSpaceVertexEquiv_symm_ihom_map {B X Y : SSet.{u}}
    (v : ((ihom B).obj X) _⦋0⦌) (F : X ⟶ Y) :
    (functionSpaceVertexEquiv B Y).symm (((ihom B).map F).app (op ⦋0⦌) v) =
      (functionSpaceVertexEquiv B X).symm v ≫ F := by
  obtain ⟨U, rfl⟩ := (functionSpaceVertexEquiv B X).surjective v
  rw [ihom_map_app_functionSpaceVertexEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem isIso_homMk_map_of_eq {A C : SSet.{u}} [C.Quasicategory]
    {f₁ f₂ : A ⟶ C} (h : f₁ = f₂) {u v : A _⦋0⦌} (α : Edge u v) :
    IsIso (homMk (α.map f₁)) ↔ IsIso (homMk (α.map f₂)) := by
  subst h
  rfl

private theorem isEffectiveEpimorphism_map_of_eq {A C : SSet.{u}}
    {f₁ f₂ : A ⟶ C} (h : f₁ = f₂) {u v : A _⦋0⦌} (α : Edge u v) :
    IsEffectiveEpimorphism (α.map f₁) ↔ IsEffectiveEpimorphism (α.map f₂) := by
  subst h
  rfl

private theorem isCoskeletonUnit_ofEq {X : SSet.{u}} {k : WithBot ℕ}
    {u u' v v' : (simplicialObjectCategory X) _⦋0⦌} (hu : u = u') (hv : v = v')
    (α : Edge u v) :
    IsCoskeletonUnit k (α.ofEq hu hv) ↔ IsCoskeletonUnit k α := by
  subst hu hv
  rw [show α.ofEq rfl rfl = α from Edge.ext rfl]

private theorem isEffectiveEpimorphism_ofEq {X : SSet.{u}}
    {u u' v v' : X _⦋0⦌} (hu : u = u') (hv : v = v') (α : Edge u v) :
    IsEffectiveEpimorphism (α.ofEq hu hv) ↔ IsEffectiveEpimorphism α := by
  subst hu hv
  rw [show α.ofEq rfl rfl = α from Edge.ext rfl]

private theorem edge_ofEq_map {A B C : SSet.{u}} {u₁ v : A _⦋0⦌} {u₂ : B _⦋0⦌}
    (α : Edge u₁ v) (g : A ⟶ B) (h : B ⟶ C)
    (hu : g.app (op ⦋0⦌) u₁ = u₂) :
    ((α.map g).ofEq hu rfl).map h =
      (α.map (g ≫ h)).ofEq (congrArg (h.app (op ⦋0⦌)) hu) rfl := by
  subst hu
  exact Edge.ext rfl

/-- Postcomposition `(ihom (N(Δ)ᵒᵖ)).map F` along a left exact functor `F : X ⟶ Y` between
quasicategories carries `k`-coskeleton unit morphisms in `X` to `k`-coskeleton unit morphisms in
`Y`. -/
theorem IsCoskeletonUnit.postcomp_of_isLeftExact
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {F : X ⟶ Y} (hF : IsLeftExact F) {k : WithBot ℕ}
    {u v : (simplicialObjectCategory X) _⦋0⦌} {α : Edge u v}
    (hα : IsCoskeletonUnit k α) :
    IsCoskeletonUnit k (α.map ((ihom (simplexCategoryNerve.{u}).op).map F)) := by
  let : (simplexCategoryNerve.{u}).Quasicategory :=
    inferInstanceAs (nerve (AsSmall.{u} SimplexCategory)).Quasicategory
  let B := (simplexCategoryNerve.{u}).op
  let A := SimplicialCoskeleton.truncatedIndex.{u} k
  let : B.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : A.Quasicategory := fullSubcategory_quasicategory _
  let : ((ihom A).obj X).Quasicategory := quasicategory_ihom A X
  let : ((ihom A).obj Y).Quasicategory := quasicategory_ihom A Y
  refine ⟨?_, ?_⟩
  · rw [functionSpaceVertexEquiv_symm_ihom_map]
    exact hα.1.postcomp_diagramDegreeAtMost_of_isLeftExact hF
  · have hnat : (ihom B).map F ≫ SimplicialCoskeleton.restriction k Y =
        SimplicialCoskeleton.restriction k X ≫ (ihom A).map F :=
      (MonoidalClosed.pre (SimplicialCoskeleton.inclusion k)).naturality F
    change IsIso (homMk (α.map ((ihom B).map F ≫ SimplicialCoskeleton.restriction k Y)))
    rw [isIso_homMk_map_of_eq hnat]
    have : IsIso (homMk (α.map (SimplicialCoskeleton.restriction k X))) := hα.2
    exact (mapHomotopyCategory ((ihom A).map F)).map_isIso
      (homMk (α.map (SimplicialCoskeleton.restriction k X)))

/-- A left exact functor `F : X ⟶ Y` preserving colimits of simplicial objects carries
hypercoverings of `X` to hypercoverings of `Y`. -/
theorem IsHypercovering.postcomp
    {X Y : SSet.{u}} [X.Quasicategory] {F : X ⟶ Y} (hF : IsLeftExact F)
    (hF' : ∀ q : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ X,
      IsColimitDiagram q → IsColimitDiagram (q ≫ F))
    {U : SimplicialObjectIn X} (hU : IsHypercovering U) :
    IsHypercovering (U ≫ F) := by
  let : Y.Quasicategory := hF.2.1
  let B := (simplexCategoryNerve.{u}).op
  intro n
  obtain ⟨v, α, hα, hepi⟩ := hU n
  have hu : ((ihom B).map F).app (op ⦋0⦌) (functionSpaceVertexEquiv B X U) =
      functionSpaceVertexEquiv B Y (U ≫ F) :=
    ihom_map_app_functionSpaceVertexEquiv U F
  let αF := (α.map ((ihom B).map F)).ofEq hu rfl
  refine ⟨((ihom B).map F).app (op ⦋0⦌) v, αF, (isCoskeletonUnit_ofEq hu rfl _).2
    (hα.postcomp_of_isLeftExact hF), ?_⟩
  have hdeg : (ihom B).map F ≫ evalAtDegree Y n = evalAtDegree X n ≫ F :=
    ihom_map_comp_evalAtVertex (simplexVertex.{u} n) F
  rw [edge_ofEq_map α ((ihom B).map F) (evalAtDegree Y n) hu,
    isEffectiveEpimorphism_ofEq, isEffectiveEpimorphism_map_of_eq hdeg]
  exact hepi.map (hF.isLeftExactAt _) (hF.isLeftExactAt _) hF'

/-- Single-universe invariance of `IsHypercovering` along a left exact functor `F : X ⟶ Y` that
preserves and reflects effective epimorphisms, assuming `X` admits countable limits. -/
theorem isHypercovering_postcomp_iff_of_isEffectiveEpimorphism_map_iff
    {X Y : SSet.{u}} [X.Quasicategory] (hCount : SimplicialCoskeleton.AdmitsCountableLimits X)
    {F : X ⟶ Y} (hF : IsLeftExact F)
    (hEpi : ∀ {x y : X _⦋0⦌} (s : Edge x y),
      IsEffectiveEpimorphism (s.map F) ↔ IsEffectiveEpimorphism s)
    (U : SimplicialObjectIn X) :
    IsHypercovering (U ≫ F) ↔ IsHypercovering U := by
  let : Y.Quasicategory := hF.2.1
  let : (simplexCategoryNerve.{u}).Quasicategory :=
    inferInstanceAs (nerve (AsSmall.{u} SimplexCategory)).Quasicategory
  let B := (simplexCategoryNerve.{u}).op
  let : B.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hu : ((ihom B).map F).app (op ⦋0⦌) (functionSpaceVertexEquiv B X U) =
      functionSpaceVertexEquiv B Y (U ≫ F) :=
    ihom_map_app_functionSpaceVertexEquiv U F
  constructor
  · intro hUF n
    obtain ⟨R⟩ := SimplicialCoskeleton.nonempty_rightExtension (coskeletonPrevDegree n) X hCount
    let A := SimplicialCoskeleton.truncatedIndex.{u} (coskeletonPrevDegree n)
    let : A.Quasicategory := fullSubcategory_quasicategory _
    let : ((ihom A).obj X).Quasicategory := quasicategory_ihom A X
    let : ((ihom B).obj X).Quasicategory := quasicategory_ihom B X
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 R.adjunction
    let α := η.component (functionSpaceVertexEquiv B X U)
    have hα : IsCoskeletonUnit (coskeletonPrevDegree n) α :=
      isCoskeletonUnit_adjunctionUnit R η hη U
    let αF := (α.map ((ihom B).map F)).ofEq hu rfl
    have hαF : IsCoskeletonUnit (coskeletonPrevDegree n) αF :=
      (isCoskeletonUnit_ofEq hu rfl _).2 (hα.postcomp_of_isLeftExact hF)
    obtain ⟨w, β, hβ, hepiβ⟩ := hUF n
    have hepiαF : IsEffectiveEpimorphism (αF.map (evalAtDegree Y n)) :=
      (hβ.isEffectiveEpimorphism_degree_iff hαF n).1 hepiβ
    have hdeg : (ihom B).map F ≫ evalAtDegree Y n = evalAtDegree X n ≫ F :=
      ihom_map_comp_evalAtVertex (simplexVertex.{u} n) F
    rw [edge_ofEq_map α ((ihom B).map F) (evalAtDegree Y n) hu,
      isEffectiveEpimorphism_ofEq, isEffectiveEpimorphism_map_of_eq hdeg] at hepiαF
    exact ⟨_, α, hα, (hEpi (α.map (evalAtDegree X n))).1 hepiαF⟩
  · intro hU n
    obtain ⟨v, α, hα, hepi⟩ := hU n
    let αF := (α.map ((ihom B).map F)).ofEq hu rfl
    refine ⟨((ihom B).map F).app (op ⦋0⦌) v, αF, (isCoskeletonUnit_ofEq hu rfl _).2
      (hα.postcomp_of_isLeftExact hF), ?_⟩
    have hdeg : (ihom B).map F ≫ evalAtDegree Y n = evalAtDegree X n ≫ F :=
      ihom_map_comp_evalAtVertex (simplexVertex.{u} n) F
    rw [edge_ofEq_map α ((ihom B).map F) (evalAtDegree Y n) hu,
      isEffectiveEpimorphism_ofEq, isEffectiveEpimorphism_map_of_eq hdeg]
    exact (hEpi (α.map (evalAtDegree X n))).2 hepi

/-- Single-universe invariance of `IsHypercovering` along a left exact functor `F : X ⟶ Y` that
preserves colimits of simplicial objects and reflects isomorphisms on monomorphisms (HTT
Proposition 6.5.2.16(1) / Remark 6.5.2.18), assuming `X` admits countable limits. -/
theorem ReflectsIsoOnMonomorphisms.isHypercovering_postcomp_iff
    {X Y : SSet.{u}} [X.Quasicategory] (hC : ConnectivityAmbient X)
    (hCount : SimplicialCoskeleton.AdmitsCountableLimits X)
    (hD : ∀ p : (simplexCategoryNerve.{u}).op ⟶ Y, ∃ c, IsInfinityColimit p c)
    (hV : ∀ {x y : X _⦋0⦌} (s : Edge x y), ∃ V : AugmentedSimplicialObjectIn X, IsCechNerveOf V s)
    {F : X ⟶ Y} (hF : IsLeftExact F)
    (hF' : ∀ q : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ X,
      IsColimitDiagram q → IsColimitDiagram (q ≫ F))
    (h : ReflectsIsoOnMonomorphisms F) (U : SimplicialObjectIn X) :
    IsHypercovering (U ≫ F) ↔ IsHypercovering U :=
  isHypercovering_postcomp_iff_of_isEffectiveEpimorphism_map_iff hCount hF
    (fun s ↦ h.isEffectiveEpimorphism_map_iff hC hD hF hF' (hV s)) U

end CoskeletonUnitTransport

/-! ### Geometric morphisms, cotopological localizations, and HTT Lemma 6.5.3.4 -/

section Hypercompletion

/-- For a geometric morphism `f : Y → X` of `∞`-topoi whose inverse image `f^*` reflects
isomorphisms on monomorphisms, a simplicial object `U` of `X` is a hypercovering precisely when
`U ≫ f.inverseImage` is a hypercovering of `Y`. -/
theorem GeometricMorphism.isHypercovering_inverseImage_iff
    {X Y : SSet.{u + 1}} [X.Quasicategory] (f : GeometricMorphism.{u, u + 1} Y X)
    (h : ReflectsIsoOnMonomorphisms f.inverseImage) (U : SimplicialObjectIn X) :
    IsHypercovering (U ≫ f.inverseImage) ↔ IsHypercovering U :=
  isHypercovering_postcomp_iff_of_isEffectiveEpimorphism_map_iff
    f.targetTopos.admitsCountableLimits f.leftExact
    (fun s ↦ f.isEffectiveEpimorphism_inverseImage_iff h s) U

/-- For a cotopological localization `L : X ⟶ fullSubcategory X P` of an `∞`-topos `X`, a
simplicial object `U` of `X` is a hypercovering precisely when `U ≫ L` is a hypercovering of the
localized `∞`-topos. -/
theorem IsCotopologicalLocalization.isHypercovering_map_iff
    {X : SSet.{u + 1}} [X.Quasicategory] {P : ObjectProperty X.HomotopyCategory}
    {L : X ⟶ (fullSubcategory X P : SSet.{u + 1})}
    (h : IsCotopologicalLocalization P) (hL : IsAccessibleLeftExactLocalization P L)
    (U : SimplicialObjectIn X) :
    IsHypercovering (U ≫ L) ↔ IsHypercovering U :=
  isHypercovering_postcomp_iff_of_isEffectiveEpimorphism_map_iff
    h.isInfinityTopos.admitsCountableLimits hL.leftExact
    (fun s ↦ h.isEffectiveEpimorphism_map_iff hL s) U

/-- **HTT Lemma 6.5.3.4.** Given `hX : IsInfinityTopos.{u, u + 1} X`, a simplicial object `U` in
`X`, and any left adjoint `L` to `(fullSubcategory X (hypercompleteObjects X)).ι`, `IsHypercovering`
holds for `U` precisely when it holds for `U ≫ L` in
`fullSubcategory X (hypercompleteObjects X)`. -/
theorem IsInfinityTopos.isHypercovering_hypercompletion_iff
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {L : X ⟶ (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X (hypercompleteObjects X)).ι)
    (U : SimplicialObjectIn X) :
    IsHypercovering U ↔ IsHypercovering (U ≫ L) := by
  have hAcc := hX.isAccessibleLeftExactLocalization_hypercompleteObjects hL
  exact ((hAcc.isCotopologicalLocalization_hypercompleteObjects hX).isHypercovering_map_iff
    hAcc U).symm

end Hypercompletion

end

end HigherToposTheory
