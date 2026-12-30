module

public import HigherToposTheory.Chapter7.ProperFilteredColimits
public import HigherToposTheory.Chapter7.SheafToposRTopProduct

import HigherToposTheory.Chapter1.KanJoyalLocalization
import HigherToposTheory.Chapter4.BifibrantSmallFullLimitTransport
import HigherToposTheory.Chapter4.OriginalStrictConeRecognitionTheorem
import HigherToposTheory.Chapter4.RelativeNerveOppositeValues
import HigherToposTheory.Chapter4.StrictKanHomotopyLimits
import HigherToposTheory.Chapter5.KanHomotopyProducts
import HigherToposTheory.Chapter6.CatInfinityStrictLimits
import HigherToposTheory.Chapter7.RTopMappingSpaces
import all HigherToposTheory.Chapter7.ProperTopologicalMaps
import all HigherToposTheory.Chapter7.ProperFilteredColimits
import all HigherToposTheory.Chapter7.SheafToposRTopProduct

/-!
# Binary products in `RTop` and pullback squares over the final ∞-topos

Let `φ₁ : P ⟶ A` and `φ₂ : P ⟶ B` be geometric morphisms of ∞-topoi such that, for every
∞-topos `W`, composition with `φ₁` and `φ₂` is a categorical equivalence
`Fun_*(W, P) ⟶ Fun_*(W, A) × Fun_*(W, B)`. This file records two consequences in the
∞-category `ProperGeometricMorphisms.rTop` of ∞-topoi and geometric morphisms.

* `isLimitDiagram_productConeRTop`: the cone `productConeRTop φ₁ φ₂` with legs `φ₁`, `φ₂` is a
  product diagram.
* `isPullbackSquare_of_geometricProductComparison`: every square in `rTop` whose lower right
  corner is final, whose top edge is homotopic to `φ₁` and whose left edge is homotopic to `φ₂`
  is a pullback square. No strict commutativity of the square and no fibration hypothesis on
  the legs is needed.

The argument for the first statement follows the proof of HTT Theorem 7.3.3.9 in
`SheafToposRTopProduct` and `ProperTopologicalMaps`, with the sheaf-specific comparison replaced
by the hypothesis.
-/

@[expose] public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.PresheafProductTopoi
open HigherToposTheory.SheafToposProducts
open HigherToposTheory.ProperTopologicalMaps
open HigherToposTheory.ProperFilteredColimits
open HigherToposTheory.ClosedComplementSubtopos (IsGeometricMorphism geometricMorphisms)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory.RTopProductConeSquare

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {P A B : SSet.{u + 1}}

/-- The comparison functor `Fun_*(W, P) ⟶ Fun_*(W, A) × Fun_*(W, B)` given by composition with
two geometric morphisms `φ₁ : P ⟶ A` and `φ₂ : P ⟶ B`. -/
def geometricProductComparison (φ₁ : GeometricMorphism.{u, u + 1} P A)
    (φ₂ : GeometricMorphism.{u, u + 1} P B) (W : SSet.{u + 1}) :
    (geometricMorphisms W P : SSet.{u + 1}) ⟶
      (geometricMorphisms W A : SSet.{u + 1}) ⊗ (geometricMorphisms W B : SSet.{u + 1}) :=
  have := φ₁.sourceTopos.quasicategory_ambient
  have := φ₁.targetTopos.quasicategory_ambient
  have := φ₂.targetTopos.quasicategory_ambient
  lift
    (geometricPushforwardPostcomposition φ₁.pushforward
      ⟨φ₁.inverseImage, φ₁.adjunction, φ₁.leftExact⟩ W)
    (geometricPushforwardPostcomposition φ₂.pushforward
      ⟨φ₂.inverseImage, φ₂.adjunction, φ₂.leftExact⟩ W)

/-- The objects of the cone diagram: the apex `P` and the two factors `A`, `B`. -/
def productConeObj (φ₁ : GeometricMorphism.{u, u + 1} P A)
    (φ₂ : GeometricMorphism.{u, u + 1} P B) :
    ProductConePoset (ULift.{u + 2} Bool) → ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u} :=
  fun x ↦ match x with
    | none => rTopSimplicialObj φ₁.sourceTopos
    | some ⟨false⟩ => rTopSimplicialObj φ₁.targetTopos
    | some ⟨true⟩ => rTopSimplicialObj φ₂.targetTopos

/-- The strict cone diagram `A ⟵ P ⟶ B` in the underlying category of `rTopSimplicial`. -/
def productConeDiagram (φ₁ : GeometricMorphism.{u, u + 1} P A)
    (φ₂ : GeometricMorphism.{u, u + 1} P B) :
    ProductConePoset (ULift.{u + 2} Bool) ⥤ ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u} where
  obj := productConeObj φ₁ φ₂
  map {x y} f :=
    match x, y, f with
    | none, none, _ => 𝟙 _
    | none, some ⟨false⟩, _ => rTopSimplicialHom φ₁
    | none, some ⟨true⟩, _ => rTopSimplicialHom φ₂
    | some i, some j, h =>
        eqToHom (congrArg (fun k ↦ productConeObj φ₁ φ₂ (some k))
          (productConePoset_some_eq (leOfHom h)))
    | some _, none, h => (productConePoset_not_some_le_none (leOfHom h)).elim
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    rcases x with _ | ⟨⟨_ | _⟩⟩ <;> rcases y with _ | ⟨⟨_ | _⟩⟩ <;>
      rcases z with _ | ⟨⟨_ | _⟩⟩ <;>
      first
      | exact (productConePoset_not_some_le_none (leOfHom f)).elim
      | exact (productConePoset_not_some_le_none (leOfHom g)).elim
      | exact absurd (congrArg ULift.down (productConePoset_some_eq (leOfHom f))) (by decide)
      | exact absurd (congrArg ULift.down (productConePoset_some_eq (leOfHom g))) (by decide)
      | simp

/-- The cone in `rTop` with apex `P` and legs `φ₁ : P ⟶ A` (at `false`) and `φ₂ : P ⟶ B`
(at `true`). -/
def productConeRTop (φ₁ : GeometricMorphism.{u, u + 1} P A)
    (φ₂ : GeometricMorphism.{u, u + 1} P B) :
    simplicialJoin (Δ[0] : SSet.{u + 2}) (nerve RTopBinaryIndex.{u}) ⟶
      (rTop.{u} : SSet.{u + 2}) :=
  (nerveLeftCone (productConeInPoset (ULift.{u + 2} Bool)) ≫
    nerveMap (productConeDiagram φ₁ φ₂) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u})) ≫
    rTopNerveIso.{u}.hom

section Limit

attribute [local instance] kanQuillenModelCategory

set_option maxHeartbeats 800000 in
/-- **Binary products in `RTop` from the mapping ∞-categories.** If composition with `φ₁` and
`φ₂` is a categorical equivalence `Fun_*(W, P) ⟶ Fun_*(W, A) × Fun_*(W, B)` for every ∞-topos
`W`, then `productConeRTop φ₁ φ₂` is a limit diagram in `rTop`. -/
theorem isLimitDiagram_productConeRTop (φ₁ : GeometricMorphism.{u, u + 1} P A)
    (φ₂ : GeometricMorphism.{u, u + 1} P B)
    (hEq : ∀ {W : SSet.{u + 1}}, IsInfinityTopos.{u, u + 1} W →
      SSet.categoricalEquivalences (geometricProductComparison φ₁ φ₂ W)) :
    IsLimitDiagram (productConeRTop φ₁ φ₂) := by
  let F := productConeDiagram φ₁ φ₂
  let κ := nerveLeftCone (productConeInPoset (ULift.{u + 2} Bool))
  let : ∀ a b : ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u},
      (a ⟶[SSet.{u + 2}] b).KanComplex :=
    fun a b ↦ kanComplex_rTopSimplicial_hom a b
  let : (simplicialNerveFunctor.obj rTopSimplicial.{u}).Quasicategory :=
    SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u})
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  unfold productConeRTop
  rw [isLimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso rTopNerveIso.{u}.hom)]
  apply isLimitDiagram_strictCoherentCone_of_strictKanCone (B := rTopSimplicial.{u})
    (fun x y ↦ kanComplex_rTopSimplicial_hom x y) F κ
  intro W
  let H := enrichedDiagramHomFunctor rTopSimplicial.{u} F W
  let T : ULift.{u + 2} Bool → SSet.{u + 2} := fun i ↦ H.obj (some i)
  have hH : ∀ x, (H.obj x).KanComplex := fun x ↦ kanComplex_rTopSimplicial_hom W (F.obj x)
  have hT : ∀ i, (T i).KanComplex := fun i ↦ hH (some i)
  have hProdKan : ∀ x : ProductConePoset (ULift.{u + 2} Bool),
      ((strictProductPosetDiagram T).obj x).KanComplex := fun x ↦ by
    cases x with
    | none => exact (kanHomotopyProduct fun i ↦ ⟨T i, hT i⟩).isKan
    | some i => exact hT i
  let η : H ⟶ strictProductPosetDiagram T :=
    { app := fun x ↦ match x with
        | none => Pi.lift (fun i : ULift.{u + 2} Bool ↦
            H.map (homOfLE (Or.inl rfl) : (none : ProductConePoset (ULift.{u + 2} Bool)) ⟶ some i))
        | some i => 𝟙 (T i)
      naturality := fun x y f ↦ by
        cases x with
        | none =>
          cases y with
          | none =>
            have hf : f = 𝟙 none := Subsingleton.elim _ _
            subst hf; simp
          | some i =>
            change H.map f ≫ 𝟙 (T i) = _ ≫ Pi.π T i
            rw [Category.comp_id, Pi.lift_comp_π]
            exact congrArg H.map (Subsingleton.elim _ _)
        | some i =>
          cases y with
          | none => exact (productConePoset_not_some_le_none
              (leOfHom (X := ProductConePoset (ULift.{u + 2} Bool)) f)).elim
          | some j =>
            have hij := productConePoset_some_eq
              (leOfHom (X := ProductConePoset (ULift.{u + 2} Bool)) f)
            subst hij
            have hf : f = 𝟙 (some i) := Subsingleton.elim _ _
            subst hf; simp }
  have hη : ∀ x, simplicialGeometricWeakEquivalences (η.app x) := by
    intro x
    cases x with
    | some i =>
      dsimp only [η]
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      exact MorphismProperty.of_isIso _ _
    | none =>
      have hW : IsInfinityTopos.{u, u + 1} W.val.1 := W.property
      have hP := φ₁.sourceTopos
      have hA := φ₁.targetTopos
      have hB := φ₂.targetTopos
      have := hP.quasicategory_ambient
      have := hA.quasicategory_ambient
      have := hB.quasicategory_ambient
      have := hW.quasicategory_ambient
      let : (funGeometricMorphisms.{u, u + 1} W.val.1 P : SSet.{u + 1}).Quasicategory :=
        quasicategory_funGeometricMorphisms _ _
      let : (funGeometricMorphisms.{u, u + 1} W.val.1 A : SSet.{u + 1}).Quasicategory :=
        quasicategory_funGeometricMorphisms _ _
      let : (funGeometricMorphisms.{u, u + 1} W.val.1 B : SSet.{u + 1}).Quasicategory :=
        quasicategory_funGeometricMorphisms _ _
      let : ((funGeometricMorphisms.{u, u + 1} W.val.1 A : SSet.{u + 1}) ⊗
          (funGeometricMorphisms.{u, u + 1} W.val.1 B : SSet.{u + 1})).Quasicategory :=
        SSet.quasicategory_of_innerFibration (snd _ _)
      let cmp : (funGeometricMorphisms.{u, u + 1} W.val.1 P : SSet.{u + 1}) ⟶
          (funGeometricMorphisms.{u, u + 1} W.val.1 A : SSet.{u + 1}) ⊗
            (funGeometricMorphisms.{u, u + 1} W.val.1 B : SSet.{u + 1}) :=
        lift (funGeomPostcomp W.val.1 φ₁) (funGeomPostcomp W.val.1 φ₂)
      have hCmpEq : cmp = (funGeometricMorphismsIsoClosedComplement hW hP).hom ≫
          geometricProductComparison φ₁ φ₂ W.val.1 ≫
          ((funGeometricMorphismsIsoClosedComplement hW hA).inv ⊗ₘ
            (funGeometricMorphismsIsoClosedComplement hW hB).inv) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply (cancel_mono (funGeometricMorphisms.{u, u + 1} W.val.1 A).ι).1
          dsimp only [cmp, geometricProductComparison]
          simp only [Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc]
          rw [funGeomPostcomp_ι, funGeometricMorphismsIsoClosedComplement_inv_ι,
            geometricPushforwardPostcomposition_ι, ← Category.assoc,
            funGeometricMorphismsIsoClosedComplement_hom_ι]
        · apply (cancel_mono (funGeometricMorphisms.{u, u + 1} W.val.1 B).ι).1
          dsimp only [cmp, geometricProductComparison]
          simp only [Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc]
          rw [funGeomPostcomp_ι, funGeometricMorphismsIsoClosedComplement_inv_ι,
            geometricPushforwardPostcomposition_ι, ← Category.assoc,
            funGeometricMorphismsIsoClosedComplement_hom_ι]
      have hCmpCat : SSet.categoricalEquivalences cmp := by
        rw [hCmpEq]
        exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
          (SSet.categoricalEquivalences.comp_mem _ _ (hEq hW)
            (SSet.categoricalEquivalences.of_isIso _))
      let L := SSet.uliftFunctor.{u + 2, u + 1}
      let eProd : L.obj (equivalenceCore
            ((funGeometricMorphisms.{u, u + 1} W.val.1 A : SSet.{u + 1}) ⊗
              (funGeometricMorphisms.{u, u + 1} W.val.1 B : SSet.{u + 1})) : SSet.{u + 1}) ≅
          L.obj (equivalenceCore
            (funGeometricMorphisms.{u, u + 1} W.val.1 A : SSet.{u + 1}) : SSet.{u + 1}) ⊗
          L.obj (equivalenceCore
            (funGeometricMorphisms.{u, u + 1} W.val.1 B : SSet.{u + 1}) : SSet.{u + 1}) :=
        L.mapIso (equivalenceCoreTensorIso _ _) ≪≫
          { hom := lift (L.map (fst _ _)) (L.map (snd _ _))
            inv := { app := fun _ ↦ ↾fun p ↦ ULift.up (p.1.down, p.2.down),
                     naturality := fun _ _ _ ↦ rfl }
            hom_inv_id := by ext n x; rfl
            inv_hom_id := by apply CartesianMonoidalCategory.hom_ext <;> (ext n x; rfl) }
      let e2 : (∏ᶜ T : SSet.{u + 2}) ≅ (W ⟶[SSet.{u + 2}] rTopSimplicialObj hA) ⊗
          (W ⟶[SSet.{u + 2}] rTopSimplicialObj hB) :=
        { hom := lift (Pi.π T ⟨false⟩) (Pi.π T ⟨true⟩)
          inv := Pi.lift (fun i ↦ match i with
            | ⟨false⟩ => fst _ _
            | ⟨true⟩ => snd _ _)
          hom_inv_id := by
            apply Pi.hom_ext
            rintro ⟨_ | _⟩
            · rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]; exact lift_fst _ _
            · rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]; exact lift_snd _ _
          inv_hom_id := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, Category.id_comp]
              erw [lift_fst, Pi.lift_comp_π]
            · rw [Category.assoc, Category.id_comp]
              erw [lift_snd, Pi.lift_comp_π] }
      have hCompEq : η.app none ≫ e2.hom =
          lift
            ((enrichedHomFunctor SSet.{u + 2} _ W).map (rTopSimplicialHom φ₁))
            ((enrichedHomFunctor SSet.{u + 2} _ W).map (rTopSimplicialHom φ₂)) := by
        apply CartesianMonoidalCategory.hom_ext
        · have h : e2.hom ≫ fst _ _ = Pi.π T ⟨false⟩ := lift_fst _ _
          rw [Category.assoc, h, lift_fst]
          exact Pi.lift_comp_π _ _
        · have h : e2.hom ≫ snd _ _ = Pi.π T ⟨true⟩ := lift_snd _ _
          rw [Category.assoc, h, lift_snd]
          exact Pi.lift_comp_π _ _
      have hConj :
          η.app none ≫ e2.hom ≫
            ((rTopHomIso W (rTopSimplicialObj hA)).hom ⊗ₘ
              (rTopHomIso W (rTopSimplicialObj hB)).hom) =
          (rTopHomIso W (rTopSimplicialObj hP)).hom ≫
            L.map (equivalenceCoreMap cmp) ≫ eProd.hom := by
        rw [← Category.assoc, hCompEq]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, rTopHomIso_naturality W φ₁]
          rw [Category.assoc, Category.assoc]
          have hFst : eProd.hom ≫ fst _ _ = L.map (equivalenceCoreMap (fst _ _)) := by
            dsimp only [eProd, Iso.trans_hom, Functor.mapIso_hom, equivalenceCoreTensorIso]
            rw [Category.assoc, lift_fst, ← Functor.map_comp, lift_fst]
          erw [hFst]
          rw [← Functor.map_comp]
          congr 2
        · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, rTopHomIso_naturality W φ₂]
          rw [Category.assoc, Category.assoc]
          have hSnd : eProd.hom ≫ snd _ _ = L.map (equivalenceCoreMap (snd _ _)) := by
            dsimp only [eProd, Iso.trans_hom, Functor.mapIso_hom, equivalenceCoreTensorIso]
            rw [Category.assoc, lift_snd, ← Functor.map_comp, lift_snd]
          erw [hSnd]
          rw [← Functor.map_comp]
          congr 2
      have hCoreWeak : simplicialGeometricWeakEquivalences (equivalenceCoreMap cmp) := by
        have hInv : HasSimplicialHomotopyInverse (equivalenceCoreMap cmp) :=
          hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hCmpCat
        have : (equivalenceCore (funGeometricMorphisms.{u, u + 1} W.val.1 P : SSet.{u + 1}) :
            SSet.{u + 1}).KanComplex := equivalenceCore_kanComplex _
        have : (equivalenceCore ((funGeometricMorphisms.{u, u + 1} W.val.1 A : SSet.{u + 1}) ⊗
            (funGeometricMorphisms.{u, u + 1} W.val.1 B : SSet.{u + 1})) :
            SSet.{u + 1}).KanComplex := equivalenceCore_kanComplex _
        exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
          ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hInv)
      have hLiftWeak : simplicialGeometricWeakEquivalences (L.map (equivalenceCoreMap cmp)) :=
        (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u + 1, u + 2} _).2 hCoreWeak
      have hRHSWeak : WeakEquivalence
          ((rTopHomIso W (rTopSimplicialObj hP)).hom ≫
            L.map (equivalenceCoreMap cmp) ≫ eProd.hom) := by
        have : WeakEquivalence (L.map (equivalenceCoreMap cmp)) := by
          rwa [weakEquivalence_iff]
        infer_instance
      rw [← hConj] at hRHSWeak
      have hTensor : WeakEquivalence ((rTopHomIso W (rTopSimplicialObj hA)).hom ⊗ₘ
          (rTopHomIso W (rTopSimplicialObj hB)).hom) := by
        have : IsIso ((rTopHomIso W (rTopSimplicialObj hA)).hom ⊗ₘ
            (rTopHomIso W (rTopSimplicialObj hB)).hom) :=
          Iso.isIso_hom (tensorIso (rTopHomIso W (rTopSimplicialObj hA))
            (rTopHomIso W (rTopSimplicialObj hB)))
        infer_instance
      rw [← Category.assoc] at hRHSWeak
      have h3 := (weakEquivalence_postcomp_iff (η.app none ≫ e2.hom) _).1 hRHSWeak
      have he2 : WeakEquivalence e2.hom := by
        have : IsIso e2.hom := Iso.isIso_hom e2
        infer_instance
      exact (weakEquivalence_iff _).1 ((weakEquivalence_postcomp_iff (η.app none) e2.hom).1 h3)
  rw [isLimitDiagram_strictKanCone_iff]
  have hBase := (isLimitDiagram_strictKanCone_iff κ
    (strictProductPosetDiagram T) hProdKan).1 (isLimitDiagram_strictKanCone_product T hT)
  exact ((RelativeNerve.relativeNerve_covariantZigzag_of_weakEquivalence hH hProdKan η
    hη).sectionRestriction_iff κ (simplicialLeftConeDiagram.app _)).2 hBase

end Limit

section Square

/-- The two legs of `productConeRTop φ₁ φ₂` are the edges of `rTop` given by `φ₁` and `φ₂`. -/
private theorem limitConeLeg_productConeRTop_edge (φ₁ : GeometricMorphism.{u, u + 1} P A)
    (φ₂ : GeometricMorphism.{u, u + 1} P B) :
    (limitConeLeg (productConeRTop φ₁ φ₂) (discreteVertex (ULift.up false))).edge =
        SSet.yonedaEquiv (geometricMorphismEdge φ₁) ∧
      (limitConeLeg (productConeRTop φ₁ φ₂) (discreteVertex (ULift.up true))).edge =
        SSet.yonedaEquiv (geometricMorphismEdge φ₂) := by
  let κ := nerveLeftCone (productConeInPoset (ULift.{u + 2} Bool))
  have key : ∀ (i : ULift.{u + 2} Bool) {X Y : SSet.{u + 1}}
      (φ : GeometricMorphism.{u, u + 1} X Y)
      (hsrc : (productConeDiagram φ₁ φ₂).obj none = rTopSimplicialObj φ.sourceTopos)
      (htgt : (productConeDiagram φ₁ φ₂).obj (some i) = rTopSimplicialObj φ.targetTopos)
      (_ : (productConeDiagram φ₁ φ₂).map
          (homOfLE (Or.inl rfl) : (none : ProductConePoset (ULift.{u + 2} Bool)) ⟶ some i) =
        eqToHom hsrc ≫ rTopSimplicialHom φ ≫ eqToHom htgt.symm),
      (limitConeLeg (productConeRTop φ₁ φ₂) (discreteVertex i)).edge =
        SSet.yonedaEquiv (geometricMorphismEdge φ) := by
    intro i X Y φ hsrc htgt hmap
    rw [limitConeLeg_edge]
    apply congrArg SSet.yonedaEquiv
    let s := (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.const (discreteVertex i))
    have hs : SSet.yonedaEquiv (s ≫ κ) = ComposableArrows.mk₁
        (homOfLE (Or.inl rfl) : (none : ProductConePoset (ULift.{u + 2} Bool)) ⟶ some i) := by
      let E := limitConeLeg κ (discreteVertex i)
      have hE : E.edge = SSet.yonedaEquiv (s ≫ κ) := by
        rw [limitConeLeg_edge]; simp only [s, Category.assoc]
      rw [← hE]
      have hApex : (limitConeApex κ).obj 0 = none := by
        change (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ κ)).obj 0 = none
        rw [simplicialLeftConePoint_nerveLeftCone]
        rfl
      have hFoot : ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) _ ≫ κ).app (op ⦋0⦌)
          (discreteVertex i)).obj 0 = some i := by
        change ((simplicialLeftConeDiagram.app _ ≫ κ).app (op ⦋0⦌) (discreteVertex i)).obj 0 = _
        rw [simplicialLeftConeDiagram_nerveLeftCone]
        rfl
      refine ComposableArrows.ext₁ ?_ ?_ (Subsingleton.elim _ _)
      · exact (congrArg (fun v : (nerve (ProductConePoset (ULift.{u + 2} Bool))) _⦋0⦌ ↦ v.obj 0)
          E.src_eq).trans hApex
      · exact (congrArg (fun v : (nerve (ProductConePoset (ULift.{u + 2} Bool))) _⦋0⦌ ↦ v.obj 0)
          E.tgt_eq).trans hFoot
    have h := ordinaryRTopDiagram_edge_eq κ (productConeDiagram φ₁ φ₂) s
      (homOfLE (Or.inl rfl)) φ hs hsrc htgt hmap
    simpa only [productConeRTop, Category.assoc, s, κ] using h
  refine ⟨key ⟨false⟩ φ₁ rfl rfl ?_, key ⟨true⟩ φ₂ rfl rfl ?_⟩
  · rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  · rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

/-- Form of `isPullbackSquare_of_geometricProductComparison` in which the top and left edges are
compared with `φtop` and `φleft` in the homotopy category of `rTop`. -/
private theorem isPullbackSquare_of_geometricProductComparison_homMk
    (φtop : GeometricMorphism.{u, u + 1} P B) (φleft : GeometricMorphism.{u, u + 1} P A)
    (hEq : ∀ {W : SSet.{u + 1}}, IsInfinityTopos.{u, u + 1} W →
      SSet.categoricalEquivalences (geometricProductComparison φtop φleft W))
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hFin : IsFinal (rTop.{u} : SSet.{u + 2}) (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))
    (h00 : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = toposVertex φtop.sourceTopos)
    (h10 : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = toposVertex φtop.targetTopos)
    (h01 : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = toposVertex φleft.targetTopos)
    (hTop : have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
      homMk (Edge.mk' (SSet.yonedaEquiv (squareTopEdge σ))) ≫
        eqToHom (congrArg HomotopyCategory.mk ((squareTopEdge_tgt_eq σ).trans h10)) =
      eqToHom (congrArg HomotopyCategory.mk ((squareTopEdge_src_eq σ).trans h00)) ≫
        homMk (rTopEdgeOfGM φtop))
    (hLeft : have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
      homMk (Edge.mk' (SSet.yonedaEquiv (squareLeftEdge σ))) ≫
        eqToHom (congrArg HomotopyCategory.mk ((squareLeftEdge_tgt_eq σ).trans h01)) =
      eqToHom (congrArg HomotopyCategory.mk ((squareLeftEdge_src_eq σ).trans h00)) ≫
        homMk (rTopEdgeOfGM φleft)) :
    IsPullbackSquare σ := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  rw [isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal σ hFin,
    ← isLimitDiagram_precomp_iso_iff twoDiscreteIsoNerveBool.{u + 2}.symm (productSpanOfSquare σ)]
  let q₁ := simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ twoDiscreteIsoNerveBool.{u + 2}.inv) ≫ productSpanOfSquare σ
  let q₂ := productConeRTop φtop φleft
  obtain ⟨hApex₁, hTop₁, hLeft₁⟩ := limitConeLeg_productSpanOfSquare_edges σ
  obtain ⟨hLeg₂F, hLeg₂T⟩ := limitConeLeg_productConeRTop_edge φtop φleft
  have hApex₂ : limitConeApex q₂ = toposVertex φtop.sourceTopos :=
    (limitConeLeg q₂ (discreteVertex (ULift.up false))).src_eq.symm.trans
      ((congrArg ((rTop.{u} : SSet.{u + 2}).δ 1) hLeg₂F).trans (rTop_edge_src φtop))
  have hFoot₂F : (simplicialJoinInr (Δ[0] : SSet.{u + 2}) _ ≫ q₂).app (op ⦋0⦌)
      (discreteVertex (ULift.up false)) = toposVertex φtop.targetTopos :=
    (limitConeLeg q₂ (discreteVertex (ULift.up false))).tgt_eq.symm.trans
      ((congrArg ((rTop.{u} : SSet.{u + 2}).δ 0) hLeg₂F).trans (rTop_edge_tgt φtop))
  have hFoot₂T : (simplicialJoinInr (Δ[0] : SSet.{u + 2}) _ ≫ q₂).app (op ⦋0⦌)
      (discreteVertex (ULift.up true)) = toposVertex φleft.targetTopos :=
    (limitConeLeg q₂ (discreteVertex (ULift.up true))).tgt_eq.symm.trans
      ((congrArg ((rTop.{u} : SSet.{u + 2}).δ 0) hLeg₂T).trans (rTop_edge_tgt φleft))
  have hapex : limitConeApex q₁ = limitConeApex q₂ := hApex₁.trans (h00.trans hApex₂.symm)
  have hps : productSpanOfSquare σ =
      productSpanOfSquare (𝟙 ((Δ[1] : SSet.{u + 2}) ⊗ Δ[1])) ≫ σ := by
    unfold productSpanOfSquare; rw [Category.comp_id, Category.assoc]
  have hpt (b : Bool) :
      (SSet.const (discreteVertex (ULift.up b)) :
        (Δ[0] : SSet.{u + 2}) ⟶ nerve (Discrete (ULift.{u + 2} Bool))) ≫
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) (nerve (Discrete (ULift.{u + 2} Bool))) ≫ q₁ =
      SSet.const (σ.app (op ⦋0⦌)
        (if b then squareShapeVertex 0 1 else squareShapeVertex 1 0)) := by
    calc _ = ((SSet.const (discreteVertex (ULift.up b)) :
            (Δ[0] : SSet.{u + 2}) ⟶ nerve (Discrete (ULift.{u + 2} Bool))) ≫
          simplicialJoinInr (Δ[0] : SSet.{u + 2}) (nerve (Discrete (ULift.{u + 2} Bool))) ≫
          simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ twoDiscreteIsoNerveBool.{u + 2}.inv) ≫
          productSpanOfSquare (𝟙 ((Δ[1] : SSet.{u + 2}) ⊗ Δ[1]))) ≫ σ := by
          dsimp only [q₁]; rw [hps]; simp only [Category.assoc]
      _ = _ := by rw [productSpanOfSquare_footShape b, SSet.const_comp]
  have hpt₂ (b : Bool) :
      (SSet.const (discreteVertex (ULift.up b)) :
        (Δ[0] : SSet.{u + 2}) ⟶ nerve (Discrete (ULift.{u + 2} Bool))) ≫
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) (nerve (Discrete (ULift.{u + 2} Bool))) ≫ q₂ =
      SSet.const ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) _ ≫ q₂).app (op ⦋0⦌)
        (discreteVertex (ULift.up b))) :=
    SSet.const_comp _ _
  have hbase : simplicialJoinInr (Δ[0] : SSet.{u + 2}) (nerve (Discrete (ULift.{u + 2} Bool))) ≫
      q₁ = simplicialJoinInr (Δ[0] : SSet.{u + 2}) (nerve (Discrete (ULift.{u + 2} Bool))) ≫
      q₂ := by
    apply (cancel_epi twoDiscreteIsoNerveBool.{u + 2}.hom).1
    apply coprod.hom_ext
    · have hinl : (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}) ≫
          twoDiscreteIsoNerveBool.{u + 2}.hom =
          SSet.const (discreteVertex (ULift.up false)) := by
        simp only [twoDiscreteIsoNerveBool, coprod.inl_desc]; rfl
      rw [← Category.assoc coprod.inl, ← Category.assoc coprod.inl, hinl,
        hpt false, hpt₂ false, hFoot₂F]
      simp only [Bool.false_eq_true, ite_false, h10]
    · have hinr : (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}) ≫
          twoDiscreteIsoNerveBool.{u + 2}.hom =
          SSet.const (discreteVertex (ULift.up true)) := by
        simp only [twoDiscreteIsoNerveBool, coprod.inr_desc]; rfl
      rw [← Category.assoc coprod.inr, ← Category.assoc coprod.inr, hinr,
        hpt true, hpt₂ true, hFoot₂T]
      simp only [ite_true, h01]
  refine (isLimitDiagram_discrete_iff_of_homotopic_legs hbase hapex ?_).2
    (isLimitDiagram_productConeRTop φtop φleft hEq)
  rintro ⟨false | true⟩
  · refine homMk_edge_transport hapex
      (congrArg (fun f ↦ f.app (op ⦋0⦌) (discreteVertex (ULift.up false))) hbase)
      (f₁ := Edge.mk' (SSet.yonedaEquiv (SSet.ι₀ ≫ σ))) (f₂ := rTopEdgeOfGM φtop)
      hTop₁ hLeg₂F ?_
    exact hTop
  · refine homMk_edge_transport hapex
      (congrArg (fun f ↦ f.app (op ⦋0⦌) (discreteVertex (ULift.up true))) hbase)
      (f₁ := Edge.mk' (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ σ)))
      (f₂ := rTopEdgeOfGM φleft) hLeft₁ hLeg₂T ?_
    exact hLeft

/-- **Pullback squares over the final ∞-topos from the mapping ∞-categories.** Let
`φtop : P ⟶ B` and `φleft : P ⟶ A` be geometric morphisms such that composition with them is a
categorical equivalence `Fun_*(W, P) ⟶ Fun_*(W, B) × Fun_*(W, A)` for every ∞-topos `W`. Then
every square in `rTop` whose lower right corner is final, whose top edge is homotopic to `φtop`
and whose left edge is homotopic to `φleft` is a pullback square. -/
theorem isPullbackSquare_of_geometricProductComparison
    (φtop : GeometricMorphism.{u, u + 1} P B) (φleft : GeometricMorphism.{u, u + 1} P A)
    (hEq : ∀ {W : SSet.{u + 1}}, IsInfinityTopos.{u, u + 1} W →
      SSet.categoricalEquivalences (geometricProductComparison φtop φleft W))
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hFin : IsFinal (rTop.{u} : SSet.{u + 2}) (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))
    (gTop : GeometricMorphism.{u, u + 1} P B) (gLeft : GeometricMorphism.{u, u + 1} P A)
    (hT : squareTopEdge σ = geometricMorphismEdge gTop)
    (hL : squareLeftEdge σ = geometricMorphismEdge gLeft)
    (hTop : AreHomotopic gTop.pushforward φtop.pushforward)
    (hLeft : AreHomotopic gLeft.pushforward φleft.pushforward) :
    IsPullbackSquare σ := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  have h00 : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = toposVertex gTop.sourceTopos :=
    ((rTopSquare_edge_vertices σ gTop).1 hT).1
  have h10 : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = toposVertex gTop.targetTopos :=
    ((rTopSquare_edge_vertices σ gTop).1 hT).2
  have h01 : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = toposVertex gLeft.targetTopos := by
    rw [← squareLeftEdge_tgt_eq σ]
    change (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (squareLeftEdge σ)) = _
    rw [hL]; exact rTop_edge_tgt gLeft
  refine isPullbackSquare_of_geometricProductComparison_homMk φtop φleft hEq σ hFin h00 h10 h01 ?_ ?_
  · rw [← homMk_rTopEdgeOfGM_eq_of_areHomotopic gTop φtop hTop]
    exact homMk_rTop_eq_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (squareTopEdge σ)))
      (rTopEdgeOfGM gTop) (congrArg SSet.yonedaEquiv hT)
  · rw [← homMk_rTopEdgeOfGM_eq_of_areHomotopic gLeft φleft hLeft]
    exact homMk_rTop_eq_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (squareLeftEdge σ)))
      (rTopEdgeOfGM gLeft) (congrArg SSet.yonedaEquiv hL)

end Square

end

end HigherToposTheory.RTopProductConeSquare
