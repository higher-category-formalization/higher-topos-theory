module

public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
public import HigherToposTheory.Chapter5.AdjunctionUnitExchange
import all HigherToposTheory.Chapter5.AdjointFunctorPairingEquivalences
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.SmallSheavesOnTopos
import all HigherToposTheory.Chapter6.YonedaPointClasses

/-!
# Tautological slice transformation and two-cylinder coherence for HTT Remark 6.3.5.26

This submodule constructs the tautological natural transformation
`τ_Z : smallToLargeSheaves Z ⟹ ψ_Z ≫ lTopYoneda ≫ lTopSheafRestriction hZ`
in `Ho(Fun(U₂ Z, largeSheaves Z))` for every ∞-topos `Z` in `SSet.{u + 1}`, together with the
representable unit `u_f : j_P ⟹ U₂(f^*) ≫ j_Q ≫ f̂_*` for every geometric morphism
`f : GeometricMorphism.{u, u + 1} Q P`, and proves:

1. `isIso_adjunct_representableUnitNatTrans`: the adjunct `u_f^♭ : j_P ≫ f̂^* ⟶ U₂(f^*) ≫ j_Q`
   under `f̂^* ⊣ f̂_*` is an isomorphism in `Ho(Fun(U₂ P, largeSheaves Q))`.
2. `tautSlice_directImage_eq`: the global two-cylinder identity in `Ho(Fun(U₂ P, largeSheaves P))`,
   obtained directly from `cylinder_hom_exchange` and `actionHom_comp` via full faithfulness of the
   value-universe embedding `valLift`.
3. `tautSlice_baseChange_eq`: the adjunct base-change identity in `Ho(Fun(U₂ P, largeSheaves Q))`,
   identifying `(τ_P ∘ f̂^*) ≫ θ_f` with `u_f^♭ ≫ (U₂(f^*) ∘ τ_Q) ≫ h_f` (using
   `lTopBaseChangeComparison_adjunct f`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false


/-! ### Section 1: Value-universe embedding and full faithfulness -/

/-- The opposite-wrapped étale slice functor `ψ_Z : U₂ Z ⟶ (LTop.{u})ᵒᵖ`. -/
@[expose] def etaleSliceOpFunctor {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) :
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) ⟶ (LTop.{u} : SSet.{u + 2}).op :=
  (SSet.opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)).inv ≫
    SSet.opFunctor.map (etaleSliceFunctor.{u} hZ)

/-- The restricted representable slice sheaf functor `e_Z : U₂ Z ⟶ largeSheaves Z`, sending
`V ∈ Z` to `(e(L_Z(V)))_Z`. -/
@[expose] def sliceRepresentableSheafFunctor {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) :
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) ⟶ (largeSheaves.{u} Z : SSet.{u + 2}) :=
  etaleSliceOpFunctor hZ ≫ lTopYoneda.{u} ≫ lTopSheafRestriction.{u} hZ

/-- The reversed opposite cylinder `Ψ_f : U₂ P ⊗ Δ[1] ⟶ (LTop.{u})ᵒᵖ` of `etaleSliceComparison f`,
going from `U₂(f^*) ≫ ψ_Q` at `0` to `ψ_P` at `1`. -/
@[expose] def etaleSliceComparisonOpCylinder {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) :
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op :=
  ((SSet.opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)).inv ▷ (Δ[1] : SSet.{u + 2})) ≫
    oppositeReversedCylinder (etaleSliceComparison.{u} f).h

theorem etaleSliceComparisonOpCylinder_zero {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) :
    coherentCylinderEndpoint ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) 0 ≫ etaleSliceComparisonOpCylinder f =
      (SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫ etaleSliceOpFunctor f.sourceTopos := by
  dsimp only [etaleSliceComparisonOpCylinder, etaleSliceOpFunctor]
  rw [reassoc_of% endpoint_whisker (SSet.opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)).inv 0,
    oppositeReversedCylinder_zero]
  have h1 : coherentCylinderEndpoint (SSet.opFunctor.obj ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)) 1 ≫
      (etaleSliceComparison.{u} f).h =
      SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
        etaleSliceFunctor.{u} f.sourceTopos := (etaleSliceComparison.{u} f).h₁
  rw [h1, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1

theorem etaleSliceComparisonOpCylinder_one {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) :
    coherentCylinderEndpoint ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) 1 ≫ etaleSliceComparisonOpCylinder f =
      etaleSliceOpFunctor f.targetTopos := by
  dsimp only [etaleSliceComparisonOpCylinder, etaleSliceOpFunctor]
  rw [reassoc_of% endpoint_whisker (SSet.opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)).inv 1,
    oppositeReversedCylinder_one]
  have h0 : coherentCylinderEndpoint (SSet.opFunctor.obj ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)) 0 ≫
      (etaleSliceComparison.{u} f).h = etaleSliceFunctor.{u} f.targetTopos :=
    (etaleSliceComparison.{u} f).h₀
  rw [h0]

/-- The homotopy `h_f : U₂(f^*) ≫ e_Q ⟹ ψ_P ≫ lTopYoneda ≫ lTopSheafRestriction f.sourceTopos`
in `largeSheaves Q`, induced by `etaleSliceComparisonOpCylinder f`. -/
@[expose] def etaleSliceComparisonSheafHomotopy {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) :
    SSet.Homotopy
      ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫ sliceRepresentableSheafFunctor f.sourceTopos)
      (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
        lTopSheafRestriction.{u} f.sourceTopos) where
  h := etaleSliceComparisonOpCylinder f ≫ lTopYoneda.{u} ≫ lTopSheafRestriction.{u} f.sourceTopos
  h₀ := by
    change coherentCylinderEndpoint ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) 0 ≫
        etaleSliceComparisonOpCylinder f ≫ lTopYoneda.{u} ≫ lTopSheafRestriction.{u} f.sourceTopos = _
    rw [← Category.assoc, etaleSliceComparisonOpCylinder_zero, Category.assoc]
    rfl
  h₁ := by
    change coherentCylinderEndpoint ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) 1 ≫
        etaleSliceComparisonOpCylinder f ≫ lTopYoneda.{u} ≫ lTopSheafRestriction.{u} f.sourceTopos = _
    rw [← Category.assoc, etaleSliceComparisonOpCylinder_one]
    rfl
  rel := ((SSet.Subcomplex.isInitialBot (X := (SSet.uliftFunctor.{u + 2, u + 1}).obj P)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u + 2}))).hom_ext _ _

/-- The value-universe embedding `U₃(largeSheaves Z) ⟶ printedPresheaves (U₂ Z)`. -/
def valLift (Z : SSet.{u + 1}) :
    (SSet.uliftFunctor.{u + 3, u + 2}).obj (largeSheaves.{u} Z : SSet.{u + 2}) ⟶ printedPresheaves ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) :=
  (SSet.uliftFunctor.{u + 3, u + 2}).map (largeSheaves.{u} Z).ι ≫ presheavesValueLift ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)

/-- Full faithfulness of `valLift Z`. -/
theorem isFullyFaithful_valLift (Z : SSet.{u + 1}) :
    SimplicialMap.IsFullyFaithful (valLift Z) := by
  have : (printedPresheaves Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((SSet.uliftFunctor.{u + 3, u + 2}).obj (largeSheaves.{u} Z : SSet.{u + 2})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have : ((SSet.uliftFunctor.{u + 3, u + 2}).obj (printedPresheaves Z)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have : (printedPresheaves ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)).Quasicategory := functorSimplicialSet_quasicategory _ _
  have h1 : SimplicialMap.IsFullyFaithful (largeSheaves.{u} Z).ι :=
    isFullyFaithful_fullSubcategory_ι (C := printedPresheaves Z) _
  have h2 : SimplicialMap.IsFullyFaithful ((SSet.uliftFunctor.{u + 3, u + 2}).map (largeSheaves.{u} Z).ι) :=
    (isFullyFaithful_ulift_iff.{u + 2, u + 3} (largeSheaves.{u} Z).ι).2 h1
  exact h2.comp (isFullyFaithful_presheavesValueLift ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z))

/-- Helper: `(ihom K).map i` is fully faithful whenever `i` is fully faithful between
quasicategories. -/
private theorem isFullyFaithful_ihom_map_local {K X Y : SSet.{u + 3}} [X.Quasicategory]
    [Y.Quasicategory] {i : X ⟶ Y} (hi : SimplicialMap.IsFullyFaithful i) :
    SimplicialMap.IsFullyFaithful ((ihom K).map i) := by
  let : (fullVertexImage i : SSet.{u + 3}).Quasicategory := fullSubcategory_quasicategory _
  have heq : categoricalEquivalences (toFullVertexImage i) :=
    ((isCategoricalEquivalence_toFullVertexImage_iff i).2 hi).categoricalEquivalences
  have h1 : categoricalEquivalences ((ihom K).map (toFullVertexImage i)) :=
    SSet.categoricalEquivalences.ihom_map heq K
  have hPost : (ihom K).map i = (ihom K).map (toFullVertexImage i) ≫
      (ihom K).map (fullVertexImage i).ι := by
    rw [← Functor.map_comp, toFullVertexImage_ι]
  rw [hPost]
  let : IsIso (toFullVertexImage ((ihom K).map (fullVertexImage i).ι)) :=
    isIso_toFullVertexImage_ihom_fullSubcategory K _
  rw [← toFullVertexImage_ι ((ihom K).map (fullVertexImage i).ι)]
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj (fullVertexImage i : SSet.{u + 3})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (fullVertexImage ((ihom K).map (fullVertexImage i).ι) : SSet.{u + 3}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hFF1 : SimplicialMap.IsFullyFaithful ((ihom K).map (toFullVertexImage i)) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ h1)).1
  have hFF2 : SimplicialMap.IsFullyFaithful
      (toFullVertexImage ((ihom K).map (fullVertexImage i).ι)) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1
  have hFF3 : SimplicialMap.IsFullyFaithful
      (fullVertexImage ((ihom K).map (fullVertexImage i).ι)).ι :=
    isFullyFaithful_fullSubcategory_ι _
  exact hFF1.comp (hFF2.comp hFF3)

/-- The canonical isomorphism `U₃ A ⊗ U₃ K ≅ U₃ (A ⊗ K)`. -/
private def uliftProdIso (A K : SSet.{u + 2}) :
    (SSet.uliftFunctor.{u + 3, u + 2}).obj A ⊗ (SSet.uliftFunctor.{u + 3, u + 2}).obj K ≅ (SSet.uliftFunctor.{u + 3, u + 2}).obj (A ⊗ K) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun ⟨⟨a⟩, ⟨k⟩⟩ ↦ ULift.up (a, k)
      invFun := fun ⟨⟨a, k⟩⟩ ↦ (ULift.up a, ULift.up k)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

/-- The uncurrying isomorphism `Fun(U₃ K, Fun(U₃ A, S)) ≅ Fun(U₃(A ⊗ K), S)`. -/
private def curriedToTwoVarIso (A K : SSet.{u + 2}) (S : SSet.{u + 3}) :
    (ihom ((SSet.uliftFunctor.{u + 3, u + 2}).obj K)).obj ((ihom ((SSet.uliftFunctor.{u + 3, u + 2}).obj A)).obj S) ≅
      (ihom ((SSet.uliftFunctor.{u + 3, u + 2}).obj (A ⊗ K))).obj S :=
  { hom := curry (((uliftProdIso A K).inv ▷ _) ≫
      (α_ ((SSet.uliftFunctor.{u + 3, u + 2}).obj A) ((SSet.uliftFunctor.{u + 3, u + 2}).obj K) _).hom ≫
      ((SSet.uliftFunctor.{u + 3, u + 2}).obj A ◁
        (ihom.ev ((SSet.uliftFunctor.{u + 3, u + 2}).obj K)).app
          ((ihom ((SSet.uliftFunctor.{u + 3, u + 2}).obj A)).obj S)) ≫
      (ihom.ev ((SSet.uliftFunctor.{u + 3, u + 2}).obj A)).app S)
    inv := curry (curry (((α_ ((SSet.uliftFunctor.{u + 3, u + 2}).obj A)
      ((SSet.uliftFunctor.{u + 3, u + 2}).obj K) _).inv ≫
      ((uliftProdIso A K).hom ▷ _)) ≫
      (ihom.ev ((SSet.uliftFunctor.{u + 3, u + 2}).obj (A ⊗ K))).app S))
    hom_inv_id := by
      apply uncurry_injective; apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
      simp only [Category.assoc]
      rw [MonoidalCategory.associator_inv_naturality_right_assoc,
        MonoidalCategory.whisker_exchange_assoc, ← uncurry_eq, uncurry_curry]
      rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
        uncurry_id_eq_ev, uncurry_eq]
    inv_hom_id := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      simp only [Category.assoc]
      rw [MonoidalCategory.whisker_exchange_assoc,
        MonoidalCategory.associator_naturality_right_assoc,
        ← whiskerLeft_comp_assoc, ← uncurry_eq, ← uncurry_eq, uncurry_curry, uncurry_curry]
      rw [Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
        Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp, uncurry_id_eq_ev] }

/-- Uncurrying `g ≫ (curriedToTwoVarIso A K S).hom`. -/
private theorem uncurry_comp_curriedToTwoVarIso_hom {A K : SSet.{u + 2}} {S T : SSet.{u + 3}}
    (g : T ⟶ (ihom ((SSet.uliftFunctor.{u + 3, u + 2}).obj K)).obj
      ((ihom ((SSet.uliftFunctor.{u + 3, u + 2}).obj A)).obj S)) :
    uncurry (g ≫ (curriedToTwoVarIso A K S).hom) =
      ((uliftProdIso A K).inv ▷ T) ≫
        (α_ ((SSet.uliftFunctor.{u + 3, u + 2}).obj A)
          ((SSet.uliftFunctor.{u + 3, u + 2}).obj K) T).hom ≫
        uncurry (uncurry g) := by
  rw [uncurry_natural_left, curriedToTwoVarIso, uncurry_curry]
  rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, ← uncurry_eq, ← uncurry_eq]

/-- Action of `(curriedToTwoVarIso A K S).hom` on a 0-simplex `F : U₃ K ⟶ Fun(U₃ A, S)`. -/
private theorem curriedToTwoVarIso_app_vertex {A K : SSet.{u + 2}} {S : SSet.{u + 3}}
    (F : (SSet.uliftFunctor.{u + 3, u + 2}).obj K ⟶
      (ihom ((SSet.uliftFunctor.{u + 3, u + 2}).obj A)).obj S) :
    (curriedToTwoVarIso A K S).hom.app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ F) =
      SSet.functionSpaceVertexEquiv _ _ ((uliftProdIso A K).inv ≫ uncurry F) := by
  let U₃ := SSet.uliftFunctor.{u + 3, u + 2}
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  have hL : SSet.yonedaEquiv.symm
      ((curriedToTwoVarIso A K S).hom.app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ F)) =
      SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ F) ≫ (curriedToTwoVarIso A K S).hom := by
    apply SSet.yonedaEquiv.injective; rfl
  rw [hL, uncurry_comp_curriedToTwoVarIso_hom]
  have hF : uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ F)) =
      fst (U₃.obj K) (Δ[0] : SSet.{u + 3}) ≫ F := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨k, t⟩; rfl
  have hR : uncurry (SSet.yonedaEquiv.symm
      (SSet.functionSpaceVertexEquiv _ _ ((uliftProdIso A K).inv ≫ uncurry F))) =
      fst (U₃.obj (A ⊗ K)) (Δ[0] : SSet.{u + 3}) ≫ (uliftProdIso A K).inv ≫ uncurry F := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨ak, t⟩; rfl
  rw [hF, hR, uncurry_natural_left]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨⟨a, k⟩⟩, t⟩
  rfl

/-- The fully faithful two-variable embedding of `Fun(K, largeSheaves Z)` into
`Fun(U₃((U₂ Z)ᵒᵖ ⊗ K), spaces.{u + 2})`. -/
def twoVarEmb (K : SSet.{u + 2}) (Z : SSet.{u + 1}) :
    (SSet.uliftFunctor.{u + 3, u + 2}).obj ((ihom K).obj (largeSheaves.{u} Z : SSet.{u + 2})) ⟶
      (ihom ((SSet.uliftFunctor.{u + 3, u + 2}).obj (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K))).obj spaces.{u + 2} :=
  simplicialULiftExpComparison.{u + 2, u + 3} K (largeSheaves.{u} Z : SSet.{u + 2}) ≫
    (ihom ((SSet.uliftFunctor.{u + 3, u + 2}).obj K)).map (valLift Z) ≫
    (curriedToTwoVarIso ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K spaces.{u + 2}).hom

/-- `twoVarEmb K Z` is fully faithful. -/
theorem isFullyFaithful_twoVarEmb (K : SSet.{u + 2}) (Z : SSet.{u + 1}) :
    SimplicialMap.IsFullyFaithful (twoVarEmb K Z) := by
  let : ((SSet.uliftFunctor.{u + 3, u + 2}).obj (largeSheaves.{u} Z : SSet.{u + 2})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (printedPresheaves ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : IsIso (simplicialULiftExpComparison.{u + 2, u + 3} K (largeSheaves.{u} Z : SSet.{u + 2})) :=
    isIso_simplicialULiftExpComparison K _
  have h1 : SimplicialMap.IsFullyFaithful
      (simplicialULiftExpComparison.{u + 2, u + 3} K (largeSheaves.{u} Z : SSet.{u + 2})) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1
  have h2 : SimplicialMap.IsFullyFaithful ((ihom ((SSet.uliftFunctor.{u + 3, u + 2}).obj K)).map (valLift Z)) :=
    isFullyFaithful_ihom_map_local (isFullyFaithful_valLift Z)
  have h3 : SimplicialMap.IsFullyFaithful
      (curriedToTwoVarIso ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K spaces.{u + 2}).hom :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1
  exact h1.comp (h2.comp h3)

/-- The image of a functor `F : K ⟶ largeSheaves Z` under `twoVarEmb K Z`, as a diagram
`U₃((U₂ Z)ᵒᵖ ⊗ K) ⟶ spaces.{u + 2}`. -/
@[expose] def twoVarUncurry {K : SSet.{u + 2}} {Z : SSet.{u + 1}}
    (F : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})) :
    (SSet.uliftFunctor.{u + 3, u + 2}).obj (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K) ⟶ spaces.{u + 2} :=
  (SSet.uliftFunctor.{u + 3, u + 2}).map (uncurry (F ≫ (largeSheaves.{u} Z).ι)) ≫ spacesValueUniverseLift.{u + 1}

/-- Action of `Functor.LaxMonoidal.μ SSet.uliftFunctor` on simplices. -/
private theorem ulift_μ_app {A B : SSet.{u + 2}} (d : SimplexCategoryᵒᵖ)
    (a : ((SSet.uliftFunctor.{u + 3, u + 2}).obj A).obj d)
    (b : ((SSet.uliftFunctor.{u + 3, u + 2}).obj B).obj d) :
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 3, u + 2} A B).app d ⟨a, b⟩ =
      ULift.up (a.down, b.down) := by
  apply ULift.ext; apply Prod.ext
  · exact congrArg ULift.down (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.uliftFunctor.{u + 3, u + 2} A B) d) ⟨a, b⟩)
  · exact congrArg ULift.down (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.uliftFunctor.{u + 3, u + 2} A B) d) ⟨a, b⟩)

/-- `(uliftProdIso A B).hom = Functor.LaxMonoidal.μ SSet.uliftFunctor A B`. -/
private theorem uliftProdIso_hom_eq_μ (A B : SSet.{u + 2}) :
    (uliftProdIso A B).hom = Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 3, u + 2} A B := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨a⟩, ⟨b⟩⟩
  exact (ulift_μ_app d (ULift.up a) (ULift.up b)).symm

/-- Uncurrying `U₃(g) ≫ presheavesValueLift D` for any `g : T ⟶ Fun(Dᵒᵖ, spaces.{u + 1})`. -/
private theorem uncurry_ulift_comp_presheavesValueLift {D T : SSet.{u + 2}}
    (g : T ⟶ (ihom D.op).obj spaces.{u + 1}) :
    uncurry ((SSet.uliftFunctor.{u + 3, u + 2}).map g ≫ presheavesValueLift D) =
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 3, u + 2} D.op T ≫
        (SSet.uliftFunctor.{u + 3, u + 2}).map (uncurry g) ≫
        spacesValueUniverseLift.{u + 1} := by
  dsimp only [presheavesValueLift]
  rw [← Category.assoc, uncurry_natural_right, uncurry_natural_left,
    simplicialULiftExpComparison, uncurry_curry,
    Functor.LaxMonoidal.μ_natural_right_assoc]
  simp only [Category.assoc]
  rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, ← uncurry_eq]

/-- Uncurrying `U₃(a) ≫ twoVarEmb K Z` for any simplex family `a : T ⟶ Fun(K, largeSheaves Z)`. -/
private theorem uncurry_ulift_comp_twoVarEmb {K T : SSet.{u + 2}} {Z : SSet.{u + 1}}
    (a : T ⟶ (ihom K).obj (largeSheaves.{u} Z : SSet.{u + 2})) :
    uncurry ((SSet.uliftFunctor.{u + 3, u + 2}).map a ≫ twoVarEmb K Z) =
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 3, u + 2}
          (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K) T ≫
        (SSet.uliftFunctor.{u + 3, u + 2}).map
          ((α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K T).hom ≫
            uncurry (uncurry a ≫ (largeSheaves.{u} Z).ι)) ≫
        spacesValueUniverseLift.{u + 1} := by
  let U₂ := SSet.uliftFunctor.{u + 2, u + 1}
  let U₃ := SSet.uliftFunctor.{u + 3, u + 2}
  have hExp {X Y S : SSet.{u + 2}} (g : S ⟶ (ihom X).obj Y) :
      uncurry (U₃.map g ≫ simplicialULiftExpComparison.{u + 2, u + 3} X Y) =
        Functor.LaxMonoidal.μ U₃ X S ≫ U₃.map (uncurry g) := by
    rw [uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry,
      Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp, ← uncurry_eq]
  have h1 : uncurry (U₃.map a ≫ twoVarEmb K Z) =
      ((uliftProdIso (U₂.obj Z).op K).inv ▷ U₃.obj T) ≫
        (α_ (U₃.obj (U₂.obj Z).op) (U₃.obj K) (U₃.obj T)).hom ≫
        (U₃.obj (U₂.obj Z).op ◁ Functor.LaxMonoidal.μ U₃ K T) ≫
        Functor.LaxMonoidal.μ U₃ (U₂.obj Z).op (K ⊗ T) ≫
        U₃.map (uncurry (uncurry a ≫ (largeSheaves.{u} Z).ι)) ≫
        spacesValueUniverseLift.{u + 1} := by
    dsimp only [twoVarEmb]
    rw [← Category.assoc, ← Category.assoc, uncurry_comp_curriedToTwoVarIso_hom]
    simp only [Category.assoc]
    congr 1; congr 1
    rw [← Category.assoc (U₃.map a), uncurry_natural_right, hExp a, Category.assoc]
    change uncurry (Functor.LaxMonoidal.μ U₃ K T ≫
        U₃.map (uncurry a ≫ (largeSheaves.{u} Z).ι) ≫
        presheavesValueLift (U₂.obj Z)) = _
    rw [uncurry_natural_left,
      uncurry_ulift_comp_presheavesValueLift (D := U₂.obj Z) (uncurry a ≫ (largeSheaves.{u} Z).ι)]
  rw [h1]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨⟨w, k⟩⟩, ⟨t⟩⟩
  change spacesValueUniverseLift.{u + 1}.app d
    ((U₃.map (uncurry (uncurry a ≫ (largeSheaves.{u} Z).ι))).app d
      ((Functor.LaxMonoidal.μ U₃ (U₂.obj Z).op (K ⊗ T)).app d
        ⟨ULift.up w, (Functor.LaxMonoidal.μ U₃ K T).app d ⟨ULift.up k, ULift.up t⟩⟩)) =
    spacesValueUniverseLift.{u + 1}.app d
      ((U₃.map ((α_ (U₂.obj Z).op K T).hom ≫ uncurry (uncurry a ≫ (largeSheaves.{u} Z).ι))).app d
        ((Functor.LaxMonoidal.μ U₃ ((U₂.obj Z).op ⊗ K) T).app d ⟨ULift.up (w, k), ULift.up t⟩))
  rw [ulift_μ_app, ulift_μ_app, ulift_μ_app]
  rfl

private theorem twoVarEmb_app_vertex {K : SSet.{u + 2}} {Z : SSet.{u + 1}}
    (F : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})) :
    (twoVarEmb K Z).app (op ⦋0⦌) (ULift.up (SSet.functionSpaceVertexEquiv K _ F)) =
      SSet.functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 3, u + 2}).obj (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K)) spaces.{u + 2}
        (twoVarUncurry F) := by
  let a : (Δ[0] : SSet.{u + 2}) ⟶ (ihom K).obj (largeSheaves.{u} Z : SSet.{u + 2}) :=
    SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv K _ F)
  have ha : SSet.yonedaEquiv.symm
      ((twoVarEmb K Z).app (op ⦋0⦌) (ULift.up (SSet.functionSpaceVertexEquiv K _ F))) =
      (uliftStdIso.{u + 2, u + 3} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 3, u + 2}).map a ≫ twoVarEmb K Z := by
    apply SSet.yonedaEquiv.injective; rfl
  apply SSet.yonedaEquiv.symm.injective
  rw [ha]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_ulift_comp_twoVarEmb a]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨⟨w, k⟩⟩, t⟩
  change spacesValueUniverseLift.{u + 1}.app d
    (((SSet.uliftFunctor.{u + 3, u + 2}).map
      ((α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K (Δ[0] : SSet.{u + 2})).hom ≫
        uncurry (uncurry a ≫ (largeSheaves.{u} Z).ι))).app d
      ((Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 3, u + 2}
          (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K) (Δ[0] : SSet.{u + 2})).app d
        (ULift.up (w, k), (uliftStdIso.{u + 2, u + 3} ⦋0⦌).inv.app d t))) = _
  rw [ulift_μ_app]
  rfl

/-- The fully faithful homotopy-category functor
`Ho(Fun(K, largeSheaves Z)) ⥤ Ho(Fun(U₃((U₂ Z)ᵒᵖ ⊗ K), spaces.{u + 2}))`. -/
def twoVarHoFunctor (K : SSet.{u + 2}) (Z : SSet.{u + 1}) :
    ((ihom K).obj (largeSheaves.{u} Z : SSet.{u + 2})).HomotopyCategory ⥤
      ((ihom ((SSet.uliftFunctor.{u + 3, u + 2}).obj (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K))).obj spaces.{u + 2}).HomotopyCategory :=
  (homotopyCategoryULiftEquivalence.{u + 3, u + 2} _).inverse ⋙
    SSet.mapHomotopyCategory (twoVarEmb K Z)

theorem twoVarHoFunctor_fullyFaithful (K : SSet.{u + 2}) (Z : SSet.{u + 1}) :
    Nonempty (twoVarHoFunctor K Z).FullyFaithful := by
  let : ((ihom K).obj (largeSheaves.{u} Z : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((SSet.uliftFunctor.{u + 3, u + 2}).obj ((ihom K).obj (largeSheaves.{u} Z : SSet.{u + 2}))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom ((SSet.uliftFunctor.{u + 3, u + 2}).obj (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K))).obj spaces.{u + 2}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨hFF⟩ := (isFullyFaithful_twoVarEmb K Z).ordinary
  exact ⟨(homotopyCategoryULiftEquivalence.{u + 3, u + 2} _).fullyFaithfulInverse.comp hFF⟩

/-- Action of `twoVarHoFunctor K Z` on objects. -/
theorem twoVarHoFunctor_obj {K : SSet.{u + 2}} {Z : SSet.{u + 1}}
    (F : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})) :
    (twoVarHoFunctor K Z).obj (functorHomotopyObj F) =
      functorHomotopyObj (twoVarUncurry F) := by
  change (SSet.mapHomotopyCategory (twoVarEmb K Z)).obj
    (SSet.HomotopyCategory.mk (ULift.up (SSet.functionSpaceVertexEquiv K _ F))) = _
  rw [SSet.mapHomotopyCategory_obj_mk, twoVarEmb_app_vertex]

private theorem twoVarHoFunctor_map_natTransHom {K : SSet.{u + 2}} {Z : SSet.{u + 1}}
    {F G : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})} (H : SSet.Homotopy F G) :
    eqToHom (twoVarHoFunctor_obj F).symm ≫
      (twoVarHoFunctor K Z).map (natTransHom H) ≫
      eqToHom (twoVarHoFunctor_obj G) =
    liftedCylinderHom
      ((SSet.uliftFunctor.{u + 3, u + 2}).map ((α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K (Δ[1] : SSet.{u + 2})).hom ≫
        uncurry (H.h ≫ (largeSheaves.{u} Z).ι)) ≫ spacesValueUniverseLift.{u + 1})
      (by
        rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
        have h : coherentCylinderEndpoint (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K) 0 ≫
            (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K (Δ[1] : SSet.{u + 2})).hom ≫
            uncurry (H.h ≫ (largeSheaves.{u} Z).ι) =
            uncurry (F ≫ (largeSheaves.{u} Z).ι) := by
          have hc : coherentCylinderEndpoint (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K) 0 ≫
              (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K (Δ[1] : SSet.{u + 2})).hom =
              ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ◁ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [coherentCylinderEndpoint]
            · apply CartesianMonoidalCategory.hom_ext <;> simp [coherentCylinderEndpoint, SSet.comp_const]
          rw [← Category.assoc, hc, ← uncurry_natural_left, ← Category.assoc, H.h₀]
        rw [h]; rfl)
      (by
        rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
        have h : coherentCylinderEndpoint (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K) 1 ≫
            (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K (Δ[1] : SSet.{u + 2})).hom ≫
            uncurry (H.h ≫ (largeSheaves.{u} Z).ι) =
            uncurry (G ≫ (largeSheaves.{u} Z).ι) := by
          have hc : coherentCylinderEndpoint (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K) 1 ≫
              (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K (Δ[1] : SSet.{u + 2})).hom =
              ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ◁ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [coherentCylinderEndpoint]
            · apply CartesianMonoidalCategory.hom_ext <;> simp [coherentCylinderEndpoint, SSet.comp_const]
          rw [← Category.assoc, hc, ← uncurry_natural_left, ← Category.assoc, H.h₁]
        rw [h]; rfl) := by
  change eqToHom (twoVarHoFunctor_obj F).symm ≫
      (SSet.mapHomotopyCategory (twoVarEmb K Z)).map
        ((homotopyCategoryULiftUp _).map (SSet.HomotopyCategory.homMk (natTransEdge H))) ≫
      eqToHom (twoVarHoFunctor_obj G) = _
  rw [homotopyCategoryULiftUp_map, SSet.mapHomotopyCategory_map_homMk]
  refine eqToHom_homMk_eqToHom _ _ ?_ _ _
  let a : (Δ[1] : SSet.{u + 2}) ⟶ (ihom K).obj (largeSheaves.{u} Z : SSet.{u + 2}) :=
    SSet.yonedaEquiv.symm (natTransEdge H).edge
  have ha : SSet.yonedaEquiv.symm ((edgeULiftUp (natTransEdge H)).map (twoVarEmb K Z)).edge =
      (uliftStdIso.{u + 2, u + 3} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{u + 3, u + 2}).map a ≫ twoVarEmb K Z := by
    apply SSet.yonedaEquiv.injective; rfl
  apply SSet.yonedaEquiv.symm.injective
  rw [ha]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_ulift_comp_twoVarEmb a]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨⟨w, k⟩⟩, t⟩
  change spacesValueUniverseLift.{u + 1}.app d
    (((SSet.uliftFunctor.{u + 3, u + 2}).map
      ((α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K (Δ[1] : SSet.{u + 2})).hom ≫
        uncurry (uncurry a ≫ (largeSheaves.{u} Z).ι))).app d
      ((Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 3, u + 2}
          (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K) (Δ[1] : SSet.{u + 2})).app d
        (ULift.up (w, k), (uliftStdIso.{u + 2, u + 3} ⦋1⦌).inv.app d t))) = _
  rw [ulift_μ_app]
  rfl

/-! ### Section 2: Canonical endpoint isomorphisms and cylinder naturality -/

/-- Naturality of a morphism in `Ho(Fun(U₃ A, spaces.{u + 2}))` along a cylinder `H : K ⊗ Δ¹ ⟶ A`. -/
private theorem whiskerLeft_liftedCylinderHom_naturality {A K : SSet.{u + 2}}
    {F G : (SSet.uliftFunctor.{u + 3, u + 2}).obj A ⟶ spaces.{u + 2}}
    (α : functorHomotopyObj F ⟶ functorHomotopyObj G)
    (H : K ⊗ (Δ[1] : SSet.{u + 2}) ⟶ A) {r₀ r₁ : K ⟶ A}
    (hr₀ : coherentCylinderEndpoint K 0 ≫ H = r₀)
    (hr₁ : coherentCylinderEndpoint K 1 ≫ H = r₁)
    {F₀ F₁ G₀ G₁ : (SSet.uliftFunctor.{u + 3, u + 2}).obj K ⟶ spaces.{u + 2}}
    (hF₀ : (SSet.uliftFunctor.{u + 3, u + 2}).map r₀ ≫ F = F₀)
    (hF₁ : (SSet.uliftFunctor.{u + 3, u + 2}).map r₁ ≫ F = F₁)
    (hG₀ : (SSet.uliftFunctor.{u + 3, u + 2}).map r₀ ≫ G = G₀)
    (hG₁ : (SSet.uliftFunctor.{u + 3, u + 2}).map r₁ ≫ G = G₁) :
    liftedCylinderHom ((SSet.uliftFunctor.{u + 3, u + 2}).map H ≫ F)
      (by rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, hr₀, hF₀])
      (by rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, hr₁, hF₁]) ≫
      natTransWhiskerLeft ((SSet.uliftFunctor.{u + 3, u + 2}).map r₁) hF₁ hG₁ α =
    natTransWhiskerLeft ((SSet.uliftFunctor.{u + 3, u + 2}).map r₀) hF₀ hG₀ α ≫
    liftedCylinderHom ((SSet.uliftFunctor.{u + 3, u + 2}).map H ≫ G)
      (by rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, hr₀, hG₀])
      (by rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, hr₁, hG₁]) := by
  subst hF₀ hF₁ hG₀ hG₁
  let H_cyl : SSet.Homotopy ((SSet.uliftFunctor.{u + 3, u + 2}).map r₀) ((SSet.uliftFunctor.{u + 3, u + 2}).map r₁) :=
    { h := (liftedCylinderIso K).inv ≫ (SSet.uliftFunctor.{u + 3, u + 2}).map H
      h₀ := by
        change SSet.ι₀ ≫ (liftedCylinderIso K).inv ≫ (SSet.uliftFunctor.{u + 3, u + 2}).map H = (SSet.uliftFunctor.{u + 3, u + 2}).map r₀
        rw [← Category.assoc]
        have h : SSet.ι₀ ≫ (liftedCylinderIso K).inv = (SSet.uliftFunctor.{u + 3, u + 2}).map (coherentCylinderEndpoint K 0) := rfl
        rw [h, ← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp, hr₀]
      h₁ := by
        change SSet.ι₁ ≫ (liftedCylinderIso K).inv ≫ (SSet.uliftFunctor.{u + 3, u + 2}).map H = (SSet.uliftFunctor.{u + 3, u + 2}).map r₁
        rw [← Category.assoc]
        have h : SSet.ι₁ ≫ (liftedCylinderIso K).inv = (SSet.uliftFunctor.{u + 3, u + 2}).map (coherentCylinderEndpoint K 1) := rfl
        rw [h, ← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp, hr₁]
      rel := ((SSet.Subcomplex.isInitialBot (X := (SSet.uliftFunctor.{u + 3, u + 2}).obj K)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u + 3}))).hom_ext _ _ }
  have hex := natTransWhisker_exchange (a := (SSet.uliftFunctor.{u + 3, u + 2}).map r₀) (a' := (SSet.uliftFunctor.{u + 3, u + 2}).map r₁) (k := F) (k' := G)
    rfl rfl rfl rfl (natTransHom H_cyl) α
  have hR (M : (SSet.uliftFunctor.{u + 3, u + 2}).obj A ⟶ spaces.{u + 2}) :
      natTransWhiskerRight M rfl rfl (natTransHom H_cyl) =
        liftedCylinderHom ((SSet.uliftFunctor.{u + 3, u + 2}).map H ≫ M)
          (by rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, hr₀]) (by rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, hr₁]) := by
    rw [natTransWhiskerRight_natTransHom]
    congr 1
    dsimp only [liftedHomotopy, H_cyl]
    rw [Category.assoc]
  rw [hR F, hR G] at hex
  exact hex

/-- Canonical isomorphism `twoVarUncurry (smallToLargeSheaves Z) ≅ mappingSpaceDiagram fst snd`
in `Ho(Fun(U₃((U₂ Z)ᵒᵖ ⊗ U₂ Z), spaces.{u + 2}))`, obtained from
`areHomotopic_printedYonedaEmbedding_ulift Z`. -/
def printedYonedaLiftIso (Z : SSet.{u + 1}) [Z.Quasicategory] :
    functorHomotopyObj (twoVarUncurry (smallToLargeSheaves.{u} Z)) ≅
      functorHomotopyObj (mappingSpaceDiagram
        (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)) (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z))) := by
  have hHom : AreHomotopic (twoVarUncurry (smallToLargeSheaves.{u} Z))
      (mappingSpaceDiagram (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)) (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z))) := by
    have hCur := (areHomotopic_printedYonedaEmbedding_ulift Z).symm
    have hEq1 : (SSet.uliftFunctor.{u + 3, u + 2}).map (printedYonedaEmbedding Z) ≫ presheavesValueLift ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) =
        (SSet.uliftFunctor.{u + 3, u + 2}).map (smallToLargeSheaves.{u} Z) ≫ valLift Z := by
      unfold valLift
      rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, smallToLargeSheaves_ι]
    rw [hEq1] at hCur
    let e := (curriedToTwoVarIso ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) spaces.{u + 2}).hom
    obtain ⟨iso⟩ := hCur
    let iso' := (SSet.mapHomotopyCategory e).mapIso iso
    have hSrc : e.app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _
        ((SSet.uliftFunctor.{u + 3, u + 2}).map (smallToLargeSheaves.{u} Z) ≫ valLift Z)) =
        SSet.functionSpaceVertexEquiv _ _ (twoVarUncurry (smallToLargeSheaves.{u} Z)) := by
      dsimp only [e]
      rw [curriedToTwoVarIso_app_vertex]
      congr 1
      change (uliftProdIso ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)).inv ≫
        uncurry ((SSet.uliftFunctor.{u + 3, u + 2}).map
            (smallToLargeSheaves.{u} Z ≫ (largeSheaves.{u} Z).ι) ≫
          presheavesValueLift ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)) = _
      rw [uncurry_ulift_comp_presheavesValueLift
          (D := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z)
          (smallToLargeSheaves.{u} Z ≫ (largeSheaves.{u} Z).ι),
        ← uliftProdIso_hom_eq_μ, Iso.inv_hom_id_assoc]
      rfl
    have hTgt : e.app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _
        (printedYonedaEmbedding ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z))) =
        SSet.functionSpaceVertexEquiv _ _
          (mappingSpaceDiagram (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)) (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z))) := by
      dsimp only [e]
      rw [curriedToTwoVarIso_app_vertex, ← printedYonedaMap_eq_mappingSpaceDiagram ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)]
      congr 1
      dsimp only [printedYonedaEmbedding]
      rw [uncurry_curry, ← uliftProdIso_hom_eq_μ, Iso.inv_hom_id_assoc]
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    refine ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hSrc.symm) ≪≫ ?_ ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk hTgt)⟩
    have h1 : (SSet.mapHomotopyCategory e).obj (SSet.HomotopyCategory.mk
        (SSet.functionSpaceVertexEquiv _ _ ((SSet.uliftFunctor.{u + 3, u + 2}).map (smallToLargeSheaves.{u} Z) ≫ valLift Z))) =
        SSet.HomotopyCategory.mk (e.app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv _ _ ((SSet.uliftFunctor.{u + 3, u + 2}).map (smallToLargeSheaves.{u} Z) ≫ valLift Z))) :=
      SSet.mapHomotopyCategory_obj_mk e _
    have h2 : (SSet.mapHomotopyCategory e).obj (SSet.HomotopyCategory.mk
        (SSet.functionSpaceVertexEquiv _ _ (printedYonedaEmbedding ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)))) =
        SSet.HomotopyCategory.mk (e.app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv _ _ (printedYonedaEmbedding ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)))) :=
      SSet.mapHomotopyCategory_obj_mk e _
    exact eqToIso h1.symm ≪≫ iso' ≪≫ eqToIso h2
  exact Classical.choice hHom

/-- The uncurried value-lift of `lTopYoneda : (LTop.{u})ᵒᵖ ⟶ lTopSheaves.{u}` on
`U₃(LTop.{u} ⊗ (LTop.{u})ᵒᵖ)`. -/
@[expose] def lTopYonedaTwoVar :
    (SSet.uliftFunctor.{u + 3, u + 2}).obj ((LTop.{u} : SSet.{u + 2}) ⊗ (LTop.{u} : SSet.{u + 2}).op) ⟶ spaces.{u + 2} :=
  (SSet.uliftFunctor.{u + 3, u + 2}).map (uncurry (lTopYoneda.{u} ≫ lTopSheaves.{u}.ι)) ≫ spacesValueUniverseLift.{u + 1}

/-- Canonical isomorphism
`lTopYonedaTwoVar ≅ mappingSpaceDiagram (fst L Lᵒᵖ ≫ eL) (snd L Lᵒᵖ)`
in `Ho(Fun(U₃(LTop ⊗ LTopᵒᵖ), spaces.{u + 2}))`, obtained from
`isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding LTopᵒᵖ`. -/
def lTopYonedaLiftIso :
    functorHomotopyObj lTopYonedaTwoVar.{u} ≅
      functorHomotopyObj (mappingSpaceDiagram
        (fst (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op ≫
          (SSet.opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).inv)
        (snd (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op)) := by
  have hNon : Nonempty (functorHomotopyObj lTopYonedaTwoVar.{u} ≅
      functorHomotopyObj (mappingSpaceDiagram
        (fst (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op ≫
          (SSet.opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).inv)
        (snd (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op))) := by
    let L : SSet.{u + 2} := LTop.{u}
    have : L.Quasicategory := quasicategory_LTop
    have : L.op.Quasicategory := quasicategory_op
    let eL : L ≅ L.op.op := (SSet.opFunctorCompOpFunctorIso.app L).symm
    let j := locallySmallYonedaEmbedding L.op isEssentiallySmallSpace_rightMappingSpace_LTop_op
    have hj : AreHomotopic ((SSet.uliftFunctor.{u + 3, u + 2}).map j ≫ presheavesValueLift L.op) (printedYonedaEmbedding L.op) :=
      isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding L.op
        isEssentiallySmallSpace_rightMappingSpace_LTop_op
    let e := (curriedToTwoVarIso L.op.op L.op spaces.{u + 2}).hom ≫
      (pre ((SSet.uliftFunctor.{u + 3, u + 2}).map (eL.hom ▷ L.op))).app spaces.{u + 2}
    obtain ⟨iso⟩ := hj
    let iso' := (SSet.mapHomotopyCategory e).mapIso iso
    have hPre (G : (SSet.uliftFunctor.{u + 3, u + 2}).obj (L.op.op ⊗ L.op) ⟶ spaces.{u + 2}) :
        ((pre ((SSet.uliftFunctor.{u + 3, u + 2}).map (eL.hom ▷ L.op))).app spaces.{u + 2}).app
          (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ G) =
          SSet.functionSpaceVertexEquiv _ _
            ((SSet.uliftFunctor.{u + 3, u + 2}).map (eL.hom ▷ L.op) ≫ G) := by
      apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
      have hL : SSet.yonedaEquiv.symm
          (((pre ((SSet.uliftFunctor.{u + 3, u + 2}).map (eL.hom ▷ L.op))).app spaces.{u + 2}).app
            (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ G)) =
          SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ G) ≫
            (pre ((SSet.uliftFunctor.{u + 3, u + 2}).map (eL.hom ▷ L.op))).app spaces.{u + 2} := by
        apply SSet.yonedaEquiv.injective; rfl
      rw [hL, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
        MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨⟨x, y⟩⟩, t⟩; rfl
    have hSrc : e.app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _
        ((SSet.uliftFunctor.{u + 3, u + 2}).map j ≫ presheavesValueLift L.op)) =
        SSet.functionSpaceVertexEquiv _ _ lTopYonedaTwoVar.{u} := by
      change ((pre ((SSet.uliftFunctor.{u + 3, u + 2}).map (eL.hom ▷ L.op))).app spaces.{u + 2}).app
        (op ⦋0⦌) ((curriedToTwoVarIso L.op.op L.op spaces.{u + 2}).hom.app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv _ _ ((SSet.uliftFunctor.{u + 3, u + 2}).map j ≫ presheavesValueLift L.op))) = _
      rw [curriedToTwoVarIso_app_vertex, hPre]
      congr 1
      dsimp only [lTopYonedaTwoVar, j]
      rw [uncurry_ulift_comp_presheavesValueLift (D := L.op),
        ← uliftProdIso_hom_eq_μ, Iso.inv_hom_id_assoc,
        ← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
      refine congrArg (· ≫ spacesValueUniverseLift.{u + 1})
        (congrArg (SSet.uliftFunctor.{u + 3, u + 2}).map ?_)
      rw [lTopYoneda_ι]
      dsimp only [lTopYonedaAmbient, eL, L]
      rw [Iso.symm_hom, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
        MonoidalClosed.uncurry_eq]
      symm
      exact MonoidalCategory.whisker_exchange_assoc
        (SSet.opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).inv _ _
    have hTgt : e.app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ (printedYonedaEmbedding L.op)) =
        SSet.functionSpaceVertexEquiv _ _
          (mappingSpaceDiagram (fst L L.op ≫ eL.hom) (snd L L.op)) := by
      have hmap : (SSet.uliftFunctor.{u + 3, u + 2}).map (eL.hom ▷ L.op) ≫ printedYonedaMap L.op =
          mappingSpaceDiagram (fst L L.op ≫ eL.hom) (snd L L.op) := by
        rw [printedYonedaMap_eq_mappingSpaceDiagram L.op, map_mappingSpaceDiagram]
        exact congrArg₂ mappingSpaceDiagram (whiskerRight_fst eL.hom L.op)
          (whiskerRight_snd eL.hom L.op)
      change ((pre ((SSet.uliftFunctor.{u + 3, u + 2}).map (eL.hom ▷ L.op))).app spaces.{u + 2}).app
        (op ⦋0⦌) ((curriedToTwoVarIso L.op.op L.op spaces.{u + 2}).hom.app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv _ _ (printedYonedaEmbedding L.op))) = _
      rw [curriedToTwoVarIso_app_vertex, hPre, ← hmap]
      congr 1
      dsimp only [printedYonedaEmbedding]
      rw [uncurry_curry, ← uliftProdIso_hom_eq_μ, Iso.inv_hom_id_assoc]
    have h1 : (SSet.mapHomotopyCategory e).obj (SSet.HomotopyCategory.mk
        (SSet.functionSpaceVertexEquiv _ _ ((SSet.uliftFunctor.{u + 3, u + 2}).map j ≫ presheavesValueLift L.op))) =
        SSet.HomotopyCategory.mk (e.app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv _ _ ((SSet.uliftFunctor.{u + 3, u + 2}).map j ≫ presheavesValueLift L.op))) :=
      SSet.mapHomotopyCategory_obj_mk e _
    have h2 : (SSet.mapHomotopyCategory e).obj (SSet.HomotopyCategory.mk
        (SSet.functionSpaceVertexEquiv _ _ (printedYonedaEmbedding L.op))) =
        SSet.HomotopyCategory.mk (e.app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv _ _ (printedYonedaEmbedding L.op))) :=
      SSet.mapHomotopyCategory_obj_mk e _
    exact ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hSrc.symm) ≪≫
      eqToIso h1.symm ≪≫ iso' ≪≫ eqToIso h2 ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk hTgt)⟩
  exact Classical.choice hNon

/-! ### Section 3: Tautological slice transformation and representable unit -/

private theorem opFunctor_map_etaleSliceOpFunctor {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    SSet.opFunctor.map (etaleSliceOpFunctor hZ) =
      etaleSliceFunctor.{u} hZ ≫
        (SSet.opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).inv := by
  dsimp only [etaleSliceOpFunctor]
  rw [Functor.map_comp]
  have h : SSet.opFunctor.map
      (SSet.opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)).inv =
      (SSet.opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op).inv := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [h]
  exact (SSet.opFunctorCompOpFunctorIso.inv.naturality (etaleSliceFunctor.{u} hZ)).symm

private theorem liftedCylinderHom_congr {A : SSet.{u + 2}}
    {a b : (SSet.uliftFunctor.{u + 3, u + 2}).obj A ⟶ spaces.{u + 2}}
    {H H' : (SSet.uliftFunctor.{u + 3, u + 2}).obj (A ⊗ (Δ[1] : SSet.{u + 2})) ⟶ spaces.{u + 2}}
    (hH : H = H')
    (h₀ : (SSet.uliftFunctor.{u + 3, u + 2}).map (coherentCylinderEndpoint A 0) ≫ H = a)
    (h₁ : (SSet.uliftFunctor.{u + 3, u + 2}).map (coherentCylinderEndpoint A 1) ≫ H = b)
    (h₀' : (SSet.uliftFunctor.{u + 3, u + 2}).map (coherentCylinderEndpoint A 0) ≫ H' = a)
    (h₁' : (SSet.uliftFunctor.{u + 3, u + 2}).map (coherentCylinderEndpoint A 1) ≫ H' = b) :
    liftedCylinderHom (a := a) (b := b) H h₀ h₁ = liftedCylinderHom H' h₀' h₁' := by
  subst hH; rfl

private theorem natTransWhiskerLeft_liftedCylinderHom {A B : SSet.{u + 2}}
    (r : A ⟶ B) {F₀ F₁ : (SSet.uliftFunctor.{u + 3, u + 2}).obj B ⟶ spaces.{u + 2}}
    {H : (SSet.uliftFunctor.{u + 3, u + 2}).obj (B ⊗ (Δ[1] : SSet.{u + 2})) ⟶ spaces.{u + 2}}
    (h₀ : (SSet.uliftFunctor.{u + 3, u + 2}).map (coherentCylinderEndpoint B 0) ≫ H = F₀)
    (h₁ : (SSet.uliftFunctor.{u + 3, u + 2}).map (coherentCylinderEndpoint B 1) ≫ H = F₁)
    {G₀ G₁ : (SSet.uliftFunctor.{u + 3, u + 2}).obj A ⟶ spaces.{u + 2}}
    (hG₀ : (SSet.uliftFunctor.{u + 3, u + 2}).map r ≫ F₀ = G₀)
    (hG₁ : (SSet.uliftFunctor.{u + 3, u + 2}).map r ≫ F₁ = G₁) :
    natTransWhiskerLeft ((SSet.uliftFunctor.{u + 3, u + 2}).map r) hG₀ hG₁
      (liftedCylinderHom H h₀ h₁) =
    liftedCylinderHom ((SSet.uliftFunctor.{u + 3, u + 2}).map (r ▷ (Δ[1] : SSet.{u + 2})) ≫ H)
      (by rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, endpoint_whisker r 0,
            (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, h₀, hG₀])
      (by rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, endpoint_whisker r 1,
            (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, h₁, hG₁]) := by
  subst hG₀ hG₁
  rw [liftedCylinderHom, liftedCylinderHom]
  refine natTransWhiskerLeft_natTransHom _ rfl rfl _ _ ?_
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨a⟩, t⟩; rfl

theorem twoVarUncurry_precomp {L K : SSet.{u + 2}} {Z : SSet.{u + 1}}
    (j : L ⟶ K) (G : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})) :
    twoVarUncurry (j ≫ G) =
      (SSet.uliftFunctor.{u + 3, u + 2}).map
          (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ◁ j) ≫
        twoVarUncurry G := by
  dsimp only [twoVarUncurry]
  rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
  refine congrArg (· ≫ spacesValueUniverseLift.{u + 1})
    (congrArg (SSet.uliftFunctor.{u + 3, u + 2}).map ?_)
  rw [Category.assoc, MonoidalClosed.uncurry_natural_left]

theorem twoVarUncurry_comp_lTopSheafRestriction {K : SSet.{u + 2}} {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) (ψ : K ⟶ (LTop.{u} : SSet.{u + 2}).op) :
    twoVarUncurry (ψ ≫ lTopYoneda.{u} ≫ lTopSheafRestriction.{u} hZ) =
      (SSet.uliftFunctor.{u + 3, u + 2}).map (etaleSliceFunctor.{u} hZ ⊗ₘ ψ) ≫
        lTopYonedaTwoVar.{u} := by
  dsimp only [twoVarUncurry, lTopYonedaTwoVar]
  rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
  refine congrArg (· ≫ spacesValueUniverseLift.{u + 1})
    (congrArg (SSet.uliftFunctor.{u + 3, u + 2}).map ?_)
  rw [Category.assoc, Category.assoc, lTopSheafRestriction_ι,
    ← Category.assoc lTopYoneda.{u}, ← Category.assoc ψ,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.tensorHom_def_assoc, ← MonoidalClosed.uncurry_eq]

private theorem ulift_map_opFunctor_map {X Y : SSet.{u + 1}} (g : X ⟶ Y) :
    (SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map g) =
      SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map g) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

theorem twoVarUncurry_comp_largeDirectImage {K : SSet.{u + 2}} {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) (G : K ⟶ (largeSheaves.{u} Q : SSet.{u + 2})) :
    twoVarUncurry (G ≫ largeDirectImage.{u} f) =
      (SSet.uliftFunctor.{u + 3, u + 2}).map
          (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ▷ K) ≫
        twoVarUncurry G := by
  dsimp only [twoVarUncurry]
  rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
  refine congrArg (· ≫ spacesValueUniverseLift.{u + 1})
    (congrArg (SSet.uliftFunctor.{u + 3, u + 2}).map ?_)
  rw [Category.assoc, largeDirectImage_ι, ulift_map_opFunctor_map, ← Category.assoc G,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq]

private theorem twoVarHoFunctor_map_natTransWhiskerLeft {L K : SSet.{u + 2}} {Z : SSet.{u + 1}}
    (j : L ⟶ K) {F G : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})}
    {F' G' : L ⟶ (largeSheaves.{u} Z : SSet.{u + 2})}
    (hF : j ≫ F = F') (hG : j ≫ G = G')
    (φ : functorHomotopyObj F ⟶ functorHomotopyObj G) :
    eqToHom (twoVarHoFunctor_obj F').symm ≫
      (twoVarHoFunctor L Z).map (natTransWhiskerLeft j hF hG φ) ≫
      eqToHom (twoVarHoFunctor_obj G') =
    natTransWhiskerLeft
      ((SSet.uliftFunctor.{u + 3, u + 2}).map
        (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ◁ j))
      (by rw [← twoVarUncurry_precomp, hF])
      (by rw [← twoVarUncurry_precomp, hG])
      (eqToHom (twoVarHoFunctor_obj F).symm ≫
        (twoVarHoFunctor K Z).map φ ≫
        eqToHom (twoVarHoFunctor_obj G)) := by
  subst hF hG
  obtain ⟨H, rfl⟩ := HigherToposTheory.exists_natTransHom_eq φ
  rw [natTransWhiskerLeft_natTransHom j rfl rfl H (SliceClassification.homotopyPrecomp j H) rfl,
    twoVarHoFunctor_map_natTransHom, twoVarHoFunctor_map_natTransHom,
    natTransWhiskerLeft_liftedCylinderHom]
  refine liftedCylinderHom_congr ?_ _ _ _ _
  rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
  refine congrArg (· ≫ spacesValueUniverseLift.{u + 1})
    (congrArg (SSet.uliftFunctor.{u + 3, u + 2}).map ?_)
  dsimp only [SliceClassification.homotopyPrecomp]
  rw [Category.assoc, MonoidalClosed.uncurry_natural_left,
    ← MonoidalCategory.associator_naturality_middle_assoc]

private theorem twoVarHoFunctor_map_natTransWhiskerRight_largeDirectImage {K : SSet.{u + 2}}
    {P Q : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Q P)
    {F G : K ⟶ (largeSheaves.{u} Q : SSet.{u + 2})}
    {F' G' : K ⟶ (largeSheaves.{u} P : SSet.{u + 2})}
    (hF : F ≫ largeDirectImage.{u} f = F') (hG : G ≫ largeDirectImage.{u} f = G')
    (φ : functorHomotopyObj F ⟶ functorHomotopyObj G) :
    eqToHom (twoVarHoFunctor_obj F').symm ≫
      (twoVarHoFunctor K P).map (natTransWhiskerRight (largeDirectImage.{u} f) hF hG φ) ≫
      eqToHom (twoVarHoFunctor_obj G') =
    natTransWhiskerLeft
      ((SSet.uliftFunctor.{u + 3, u + 2}).map
        (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ▷ K))
      (by rw [← twoVarUncurry_comp_largeDirectImage, hF])
      (by rw [← twoVarUncurry_comp_largeDirectImage, hG])
      (eqToHom (twoVarHoFunctor_obj F).symm ≫
        (twoVarHoFunctor K Q).map φ ≫
        eqToHom (twoVarHoFunctor_obj G)) := by
  subst hF hG
  obtain ⟨H, rfl⟩ := HigherToposTheory.exists_natTransHom_eq φ
  let H' : SSet.Homotopy (F ≫ largeDirectImage.{u} f) (G ≫ largeDirectImage.{u} f) :=
    LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder
      (H.h ≫ largeDirectImage.{u} f) (by rw [← Category.assoc, H.h₀])
      (by rw [← Category.assoc, H.h₁])
  rw [natTransWhiskerRight_natTransHom (largeDirectImage.{u} f) rfl rfl H H' rfl,
    twoVarHoFunctor_map_natTransHom, twoVarHoFunctor_map_natTransHom,
    natTransWhiskerLeft_liftedCylinderHom]
  refine liftedCylinderHom_congr ?_ _ _ _ _
  rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
  refine congrArg (· ≫ spacesValueUniverseLift.{u + 1})
    (congrArg (SSet.uliftFunctor.{u + 3, u + 2}).map ?_)
  dsimp only [H', LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder]
  rw [Category.assoc, largeDirectImage_ι, ulift_map_opFunctor_map, ← Category.assoc H.h,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq,
    ← MonoidalCategory.associator_naturality_left_assoc]
  refine congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨w, k⟩, t⟩; rfl

/-- The tautological natural transformation
`τ_Z : smallToLargeSheaves Z ⟹ sliceRepresentableSheafFunctor hZ`
in `Ho(Fun(U₂ Z, largeSheaves Z))`. -/
def tautSliceNatTrans {Z : SSet.{u + 1}} [Z.Quasicategory] (hZ : IsInfinityTopos.{u, u + 1} Z) :
    functorHomotopyObj (smallToLargeSheaves.{u} Z) ⟶
      functorHomotopyObj (sliceRepresentableSheafFunctor hZ) :=
  (twoVarHoFunctor_fullyFaithful ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) Z).some.preimage
    (eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} Z)) ≫
      (printedYonedaLiftIso Z).hom ≫
      actionHom (etaleSliceOpFunctor hZ)
        (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z))
        (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)) ≫
      natTransWhiskerLeft
        ((SSet.uliftFunctor.{u + 3, u + 2}).map
          (etaleSliceFunctor.{u} hZ ⊗ₘ etaleSliceOpFunctor hZ))
        (by
          rw [map_mappingSpaceDiagram, tensorHom_fst_assoc, opFunctor_map_etaleSliceOpFunctor,
            tensorHom_snd])
        (twoVarUncurry_comp_lTopSheafRestriction hZ (etaleSliceOpFunctor hZ)).symm
        lTopYonedaLiftIso.inv ≫
      eqToHom (twoVarHoFunctor_obj (sliceRepresentableSheafFunctor hZ)).symm)

private theorem twoVarHoFunctor_map_tautSliceNatTrans {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} Z)).symm ≫
      (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) Z).map (tautSliceNatTrans hZ) ≫
      eqToHom (twoVarHoFunctor_obj (sliceRepresentableSheafFunctor hZ)) =
    (printedYonedaLiftIso Z).hom ≫
      actionHom (etaleSliceOpFunctor hZ)
        (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z))
        (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)) ≫
      natTransWhiskerLeft
        ((SSet.uliftFunctor.{u + 3, u + 2}).map
          (etaleSliceFunctor.{u} hZ ⊗ₘ etaleSliceOpFunctor hZ))
        (by
          rw [map_mappingSpaceDiagram, tensorHom_fst_assoc, opFunctor_map_etaleSliceOpFunctor,
            tensorHom_snd])
        (twoVarUncurry_comp_lTopSheafRestriction hZ (etaleSliceOpFunctor hZ)).symm
        lTopYonedaLiftIso.inv := by
  dsimp only [tautSliceNatTrans]
  rw [(twoVarHoFunctor_fullyFaithful _ Z).some.map_preimage]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- The representable unit transformation
`u_f : smallToLargeSheaves P ⟹ U₂(f^*) ≫ smallToLargeSheaves Q ≫ largeDirectImage f`
in `Ho(Fun(U₂ P, largeSheaves P))`. -/
def representableUnitNatTrans {P Q : SSet.{u + 1}} [P.Quasicategory] [Q.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Q P) :
    functorHomotopyObj (smallToLargeSheaves.{u} P) ⟶
      functorHomotopyObj ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫
        smallToLargeSheaves.{u} Q ≫ largeDirectImage.{u} f) :=
  (twoVarHoFunctor_fullyFaithful ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).some.preimage
    (eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)) ≫
      (printedYonedaLiftIso P).hom ≫
      actionHom ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage)
        (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj P))
        (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)) ≫
      natTransWhiskerLeft
        ((SSet.uliftFunctor.{u + 3, u + 2}).map
          (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ⊗ₘ
            (SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage))
        (by rw [map_mappingSpaceDiagram, tensorHom_fst, tensorHom_snd])
        (by
          rw [← Category.assoc ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage),
            twoVarUncurry_comp_largeDirectImage,
            twoVarUncurry_precomp ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage),
            ← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc,
            ← MonoidalCategory.tensorHom_def])
        (printedYonedaLiftIso Q).inv ≫
      eqToHom (twoVarHoFunctor_obj _).symm)

/-- Public homotopy wrapper for `twoVarHoFunctor` applied to `natTransHom H`. -/
def twoVarNatTransHomotopy {K : SSet.{u + 2}} {Z : SSet.{u + 1}}
    {F G : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})} (H : SSet.Homotopy F G) :
    SSet.Homotopy (twoVarUncurry F) (twoVarUncurry G) :=
  liftedHomotopy
    ((SSet.uliftFunctor.{u + 3, u + 2}).map
      ((α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K (Δ[1] : SSet.{u + 2})).hom ≫
        uncurry (H.h ≫ (largeSheaves.{u} Z).ι)) ≫ spacesValueUniverseLift.{u + 1})
    (by
      rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
      have h : coherentCylinderEndpoint (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K) 0 ≫
          (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K (Δ[1] : SSet.{u + 2})).hom ≫
          uncurry (H.h ≫ (largeSheaves.{u} Z).ι) =
          uncurry (F ≫ (largeSheaves.{u} Z).ι) := by
        have hc : coherentCylinderEndpoint (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K) 0 ≫
            (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K (Δ[1] : SSet.{u + 2})).hom =
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ◁ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [coherentCylinderEndpoint]
          · apply CartesianMonoidalCategory.hom_ext <;> simp [coherentCylinderEndpoint, SSet.comp_const]
        rw [← Category.assoc, hc, ← uncurry_natural_left, ← Category.assoc, H.h₀]
      rw [h]; rfl)
    (by
      rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
      have h : coherentCylinderEndpoint (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K) 1 ≫
          (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K (Δ[1] : SSet.{u + 2})).hom ≫
          uncurry (H.h ≫ (largeSheaves.{u} Z).ι) =
          uncurry (G ≫ (largeSheaves.{u} Z).ι) := by
        have hc : coherentCylinderEndpoint (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K) 1 ≫
            (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op K (Δ[1] : SSet.{u + 2})).hom =
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ◁ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [coherentCylinderEndpoint]
          · apply CartesianMonoidalCategory.hom_ext <;> simp [coherentCylinderEndpoint, SSet.comp_const]
        rw [← Category.assoc, hc, ← uncurry_natural_left, ← Category.assoc, H.h₁]
      rw [h]; rfl)

theorem twoVarNatTransHomotopy_app {K : SSet.{u + 2}} {Z : SSet.{u + 1}}
    {F G : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})} (H : SSet.Homotopy F G)
    {d : SimplexCategoryᵒᵖ}
    (x : ((SSet.uliftFunctor.{u + 3, u + 2}).obj (((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ⊗ K)).obj d)
    (t : (Δ[1] : SSet.{u + 3}).obj d) :
    (twoVarNatTransHomotopy H).h.app d ⟨x, t⟩ =
      spacesValueUniverseLift.{u + 1}.app d (ULift.up
        ((uncurry (H.h ≫ (largeSheaves.{u} Z).ι)).app d ⟨x.down.1, ⟨x.down.2, ULift.up t.down⟩⟩)) := by
  rfl

theorem twoVarHoFunctor_map_natTransHom_eq {K : SSet.{u + 2}} {Z : SSet.{u + 1}}
    {F G : K ⟶ (largeSheaves.{u} Z : SSet.{u + 2})} (H : SSet.Homotopy F G) :
    eqToHom (twoVarHoFunctor_obj F).symm ≫
      (twoVarHoFunctor K Z).map (natTransHom H) ≫
      eqToHom (twoVarHoFunctor_obj G) =
    natTransHom (twoVarNatTransHomotopy H) :=
  twoVarHoFunctor_map_natTransHom H

/-- Public homotopy realizing the action of `g : A ⟶ B` on two-variable mapping spaces. -/
def twoVarActionHomotopy {A B : SSet.{u + 2}} [A.Quasicategory] [B.Quasicategory]
    (g : A ⟶ B) :
    SSet.Homotopy
      (mappingSpaceDiagram (fst A.op A) (snd A.op A))
      (mappingSpaceDiagram (fst A.op A ≫ SSet.opFunctor.map g) (snd A.op A ≫ g)) :=
  liftedHomotopy
    (nerveHomTransformation (realizationSingularFunctor g)
      (realizationSingularCategory_kanComplex A) (realizationSingularCategory_kanComplex B)
      (fst A.op A ≫ oppositeNerveUnit A) (snd A.op A ≫ realizationSingularNerveUnit A))
    (nerveHomTrans_source_diag g (fst A.op A) (snd A.op A))
    (nerveHomTrans_target_diag g (fst A.op A) (snd A.op A))

theorem twoVarActionHomotopy_app {A B : SSet.{u + 2}} [A.Quasicategory] [B.Quasicategory]
    (g : A ⟶ B) {d : SimplexCategoryᵒᵖ}
    (x : ((SSet.uliftFunctor.{u + 3, u + 2}).obj (A.op ⊗ A)).obj d)
    (t : (Δ[1] : SSet.{u + 3}).obj d) :
    (twoVarActionHomotopy g).h.app d (x, t) =
      (nerveHomTransformation (realizationSingularFunctor g)
        (realizationSingularCategory_kanComplex A) (realizationSingularCategory_kanComplex B)
        (fst A.op A ≫ oppositeNerveUnit A) (snd A.op A ≫ realizationSingularNerveUnit A)).app d
        (ULift.up (x.down, ((uliftStdIso.{u + 2, u + 3} ⦋1⦌).inv.app d t).down)) := by
  rfl

private theorem twoVarHoFunctor_map_representableUnitNatTrans {P Q : SSet.{u + 1}}
    [P.Quasicategory] [Q.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Q P) :
    eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
      (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
        (representableUnitNatTrans f) ≫
      eqToHom (twoVarHoFunctor_obj _) =
    (printedYonedaLiftIso P).hom ≫
      actionHom ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage)
        (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj P))
        (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)) ≫
      natTransWhiskerLeft
        ((SSet.uliftFunctor.{u + 3, u + 2}).map
          (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ⊗ₘ
            (SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage))
        (by rw [map_mappingSpaceDiagram, tensorHom_fst, tensorHom_snd])
        (by
          rw [← Category.assoc ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage),
            twoVarUncurry_comp_largeDirectImage,
            twoVarUncurry_precomp ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage),
            ← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc,
            ← MonoidalCategory.tensorHom_def])
        (printedYonedaLiftIso Q).inv := by
  dsimp only [representableUnitNatTrans]
  rw [(twoVarHoFunctor_fullyFaithful _ P).some.map_preimage]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-! ### Section 4: Global two-cylinder coherence and base-change identity -/

/-- Public two-variable evaluation formula for `tautSliceNatTrans hZ`. -/
theorem twoVarHoFunctor_map_tautSliceNatTrans_eq {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    let U₂ := SSet.uliftFunctor.{u + 2, u + 1}
    haveI : (U₂.obj Z).Quasicategory := (quasicategory_ulift_iff Z).2 inferInstance
    haveI : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
    eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} Z)).symm ≫
      (twoVarHoFunctor (U₂.obj Z) Z).map (tautSliceNatTrans hZ) ≫
      eqToHom (twoVarHoFunctor_obj (sliceRepresentableSheafFunctor hZ)) =
    (printedYonedaLiftIso Z).hom ≫
      natTransHom (twoVarActionHomotopy (etaleSliceOpFunctor hZ)) ≫
      natTransWhiskerLeft
        ((SSet.uliftFunctor.{u + 3, u + 2}).map
          (etaleSliceFunctor.{u} hZ ⊗ₘ etaleSliceOpFunctor hZ))
        (by
          rw [map_mappingSpaceDiagram, tensorHom_fst_assoc, opFunctor_map_etaleSliceOpFunctor,
            tensorHom_snd])
        (twoVarUncurry_comp_lTopSheafRestriction hZ (etaleSliceOpFunctor hZ)).symm
        lTopYonedaLiftIso.inv :=
  twoVarHoFunctor_map_tautSliceNatTrans hZ

/-- Public two-variable evaluation formula for `representableUnitNatTrans f`. -/
theorem twoVarHoFunctor_map_representableUnitNatTrans_eq {P Q : SSet.{u + 1}}
    [P.Quasicategory] [Q.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Q P) :
    let U₂ := SSet.uliftFunctor.{u + 2, u + 1}
    haveI : (U₂.obj P).Quasicategory := (quasicategory_ulift_iff P).2 inferInstance
    haveI : (U₂.obj Q).Quasicategory := (quasicategory_ulift_iff Q).2 inferInstance
    eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
      (twoVarHoFunctor (U₂.obj P) P).map (representableUnitNatTrans f) ≫
      eqToHom (twoVarHoFunctor_obj _) =
    (printedYonedaLiftIso P).hom ≫
      natTransHom (twoVarActionHomotopy (U₂.map f.inverseImage)) ≫
      natTransWhiskerLeft
        ((SSet.uliftFunctor.{u + 3, u + 2}).map
          (SSet.opFunctor.map (U₂.map f.inverseImage) ⊗ₘ U₂.map f.inverseImage))
        (by rw [map_mappingSpaceDiagram, tensorHom_fst, tensorHom_snd])
        (by
          rw [← Category.assoc (U₂.map f.inverseImage),
            twoVarUncurry_comp_largeDirectImage,
            twoVarUncurry_precomp (U₂.map f.inverseImage),
            ← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc,
            ← MonoidalCategory.tensorHom_def])
        (printedYonedaLiftIso Q).inv :=
  twoVarHoFunctor_map_representableUnitNatTrans f

private theorem natTransWhiskerLeft_congr_functor {A B C : SSet.{v}} {r₁ r₂ : A ⟶ B}
    (hr : r₁ = r₂) {F G : B ⟶ C} {F' G' : A ⟶ C}
    (hF₁ : r₁ ≫ F = F') (hG₁ : r₁ ≫ G = G') (hF₂ : r₂ ≫ F = F') (hG₂ : r₂ ≫ G = G')
    (α : functorHomotopyObj F ⟶ functorHomotopyObj G) :
    natTransWhiskerLeft r₁ hF₁ hG₁ α = natTransWhiskerLeft r₂ hF₂ hG₂ α := by
  subst hr; rfl

private theorem oppositeReversedCylinder_etaleSliceComparisonOpCylinder {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) :
    oppositeReversedCylinder (etaleSliceComparisonOpCylinder f) =
      (etaleSliceComparison.{u} f).h ≫
        (SSet.opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).inv := by
  dsimp only [oppositeReversedCylinder, etaleSliceComparisonOpCylinder]
  rw [Functor.map_comp, Functor.map_comp]
  have h1 : (SSet.opFunctor.obj ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) ◁
        (stdSimplex.opIso ⦋1⦌).inv) ≫
      SSet.opFunctor.map ((SSet.opFunctorCompOpFunctorIso.app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)).inv ▷ (Δ[1] : SSet.{u + 2})) ≫
      SSet.opFunctor.map (SSet.opFunctor.obj (SSet.opFunctor.obj
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)) ◁ (stdSimplex.opIso ⦋1⦌).inv) =
      (SSet.opFunctorCompOpFunctorIso.app
        (SSet.opFunctor.obj ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) ⊗
          (Δ[1] : SSet.{u + 2}))).inv := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨w, t⟩
    apply Prod.ext
    · rfl
    · apply SSet.stdSimplex.ext; intro i
      change ((SSet.stdSimplex.objEquiv t) i.rev.rev).rev.rev = (SSet.stdSimplex.objEquiv t) i
      rw [Fin.rev_rev, Fin.rev_rev]
  simp only [← Category.assoc] at h1 ⊢
  rw [h1]
  exact (SSet.opFunctorCompOpFunctorIso.inv.naturality (etaleSliceComparison.{u} f).h).symm

private theorem tautSlice_directImage_tgtEq {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) :
    (SSet.uliftFunctor.{u + 3, u + 2}).map
        ((SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
          etaleSliceFunctor.{u} f.sourceTopos) ⊗ₘ etaleSliceOpFunctor f.targetTopos) ≫
        lTopYonedaTwoVar.{u} =
      twoVarUncurry (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
        lTopSheafRestriction.{u} f.sourceTopos ≫ largeDirectImage.{u} f) := by
  have hAssoc : etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
      lTopSheafRestriction.{u} f.sourceTopos ≫ largeDirectImage.{u} f =
      (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
        lTopSheafRestriction.{u} f.sourceTopos) ≫ largeDirectImage.{u} f := by
    simp [Category.assoc]
  rw [hAssoc, twoVarUncurry_comp_largeDirectImage,
    twoVarUncurry_comp_lTopSheafRestriction f.sourceTopos,
    ← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
  refine congrArg (· ≫ lTopYonedaTwoVar.{u}) (congrArg (SSet.uliftFunctor.{u + 3, u + 2}).map ?_)
  rw [MonoidalCategory.whiskerRight_comp_tensorHom]

private theorem tautSlice_directImage_midEq {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) :
    (SSet.uliftFunctor.{u + 3, u + 2}).map
        ((SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
          etaleSliceFunctor.{u} f.sourceTopos) ⊗ₘ
          ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫
            etaleSliceOpFunctor f.sourceTopos)) ≫
        lTopYonedaTwoVar.{u} =
      twoVarUncurry ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫
        sliceRepresentableSheafFunctor f.sourceTopos ≫ largeDirectImage.{u} f) := by
  dsimp only [sliceRepresentableSheafFunctor]
  rw [← Category.assoc ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage),
    twoVarUncurry_comp_largeDirectImage, twoVarUncurry_precomp,
    twoVarUncurry_comp_lTopSheafRestriction f.sourceTopos,
    ← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc,
    ← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
  refine congrArg (· ≫ lTopYonedaTwoVar.{u}) (congrArg (SSet.uliftFunctor.{u + 3, u + 2}).map ?_)
  rw [← MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_comp_tensorHom]

private def directImageLeftCyl {P Q : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Q P) :
    (((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op ⊗
      (SSet.uliftFunctor.{u + 2, u + 1}).obj P) ⊗ (Δ[1] : SSet.{u + 2}) ⟶
      (LTop.{u} : SSet.{u + 2}) ⊗ (LTop.{u} : SSet.{u + 2}).op :=
  lift ((fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) ▷ (Δ[1] : SSet.{u + 2})) ≫
      (etaleSliceComparison.{u} f).h)
    (fst _ (Δ[1] : SSet.{u + 2}) ≫ snd _ _ ≫ etaleSliceOpFunctor f.targetTopos)

private theorem directImageLeftCyl_zero {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) :
    coherentCylinderEndpoint _ 0 ≫ directImageLeftCyl f =
      etaleSliceFunctor.{u} f.targetTopos ⊗ₘ etaleSliceOpFunctor f.targetTopos := by
  dsimp only [directImageLeftCyl]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, ← Category.assoc, endpoint_whisker _ 0, Category.assoc]
    have h0 : coherentCylinderEndpoint ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op 0 ≫
        (etaleSliceComparison.{u} f).h = etaleSliceFunctor.{u} f.targetTopos :=
      (etaleSliceComparison.{u} f).h₀
    rw [h0, tensorHom_fst]
  · rw [Category.assoc, lift_snd, ← Category.assoc, coherentCylinderEndpoint_fst _ 0,
      Category.id_comp, tensorHom_snd]

private theorem directImageLeftCyl_one {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) :
    coherentCylinderEndpoint _ 1 ≫ directImageLeftCyl f =
      (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
        etaleSliceFunctor.{u} f.sourceTopos) ⊗ₘ etaleSliceOpFunctor f.targetTopos := by
  dsimp only [directImageLeftCyl]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, ← Category.assoc, endpoint_whisker _ 1, Category.assoc]
    have h1 : coherentCylinderEndpoint ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op 1 ≫
        (etaleSliceComparison.{u} f).h =
        SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
          etaleSliceFunctor.{u} f.sourceTopos :=
      (etaleSliceComparison.{u} f).h₁
    rw [h1, tensorHom_fst]
  · rw [Category.assoc, lift_snd, ← Category.assoc, coherentCylinderEndpoint_fst _ 1,
      Category.id_comp, tensorHom_snd]

private theorem twoVarHoFunctor_map_lTopDirectImageComparison {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) :
    eqToHom (twoVarHoFunctor_obj (sliceRepresentableSheafFunctor f.targetTopos)).symm ≫
      (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
        (natTransWhiskerLeft (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u})
          (Category.assoc _ _ _) (Category.assoc _ _ _)
          (natTransHom (lTopDirectImageComparison.{u} f))) ≫
      eqToHom (twoVarHoFunctor_obj _) =
    liftedCylinderHom ((SSet.uliftFunctor.{u + 3, u + 2}).map (directImageLeftCyl f) ≫
        lTopYonedaTwoVar.{u})
      (by
        rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, directImageLeftCyl_zero]
        exact (twoVarUncurry_comp_lTopSheafRestriction f.targetTopos _).symm)
      (by
        rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, directImageLeftCyl_one,
          tautSlice_directImage_tgtEq]) := by
  let Hpre := SliceClassification.homotopyPrecomp
    (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u}) (lTopDirectImageComparison.{u} f)
  have hW : natTransWhiskerLeft (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u})
      (Category.assoc _ _ _) (Category.assoc _ _ _)
      (natTransHom (lTopDirectImageComparison.{u} f)) =
      natTransHom (LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder Hpre.h
        (Hpre.h₀.trans (Category.assoc _ _ _)) (Hpre.h₁.trans (Category.assoc _ _ _))) :=
    natTransWhiskerLeft_natTransHom _ _ _ _ _ rfl
  rw [hW, twoVarHoFunctor_map_natTransHom]
  refine liftedCylinderHom_congr ?_ _ _ _ _
  dsimp only [lTopYonedaTwoVar, directImageLeftCyl, Hpre, SliceClassification.homotopyPrecomp,
    LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder]
  rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
  congr 2
  rw [Category.assoc, uncurry_natural_left, uncurry_lTopDirectImageComparison_h_ι]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨w, x⟩, t⟩
  rfl

private def directImageRightCyl {P Q : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Q P) :
    (((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op ⊗
      (SSet.uliftFunctor.{u + 2, u + 1}).obj P) ⊗ (Δ[1] : SSet.{u + 2}) ⟶
      (LTop.{u} : SSet.{u + 2}) ⊗ (LTop.{u} : SSet.{u + 2}).op :=
  lift (fst _ (Δ[1] : SSet.{u + 2}) ≫ fst _ _ ≫
      SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
        etaleSliceFunctor.{u} f.sourceTopos)
    ((snd _ _ ▷ (Δ[1] : SSet.{u + 2})) ≫ etaleSliceComparisonOpCylinder f)

private theorem directImageRightCyl_zero {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) :
    coherentCylinderEndpoint _ 0 ≫ directImageRightCyl f =
      (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
        etaleSliceFunctor.{u} f.sourceTopos) ⊗ₘ
      ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫
        etaleSliceOpFunctor f.sourceTopos) := by
  dsimp only [directImageRightCyl]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, ← Category.assoc, coherentCylinderEndpoint_fst _ 0,
      Category.id_comp, tensorHom_fst]
  · rw [Category.assoc, lift_snd, ← Category.assoc, endpoint_whisker _ 0, Category.assoc,
      etaleSliceComparisonOpCylinder_zero, tensorHom_snd]

private theorem directImageRightCyl_one {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) :
    coherentCylinderEndpoint _ 1 ≫ directImageRightCyl f =
      (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
        etaleSliceFunctor.{u} f.sourceTopos) ⊗ₘ etaleSliceOpFunctor f.targetTopos := by
  dsimp only [directImageRightCyl]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, ← Category.assoc, coherentCylinderEndpoint_fst _ 1,
      Category.id_comp, tensorHom_fst]
  · rw [Category.assoc, lift_snd, ← Category.assoc, endpoint_whisker _ 1, Category.assoc,
      etaleSliceComparisonOpCylinder_one, tensorHom_snd]

private theorem twoVarHoFunctor_map_etaleSliceComparisonSheaf {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) :
    eqToHom (twoVarHoFunctor_obj _).symm ≫
      (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
        (natTransWhiskerRight
          (g' := etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
            lTopSheafRestriction.{u} f.sourceTopos ≫ largeDirectImage.{u} f)
          (largeDirectImage.{u} f) (Category.assoc _ _ _)
          (by simp only [Category.assoc])
          (natTransHom (etaleSliceComparisonSheafHomotopy f))) ≫
      eqToHom (twoVarHoFunctor_obj _) =
    liftedCylinderHom ((SSet.uliftFunctor.{u + 3, u + 2}).map (directImageRightCyl f) ≫
        lTopYonedaTwoVar.{u})
      (by
        rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, directImageRightCyl_zero,
          tautSlice_directImage_midEq])
      (by
        rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, directImageRightCyl_one,
          tautSlice_directImage_tgtEq]) := by
  rw [twoVarHoFunctor_map_natTransWhiskerRight_largeDirectImage,
    twoVarHoFunctor_map_natTransHom, natTransWhiskerLeft_liftedCylinderHom]
  refine liftedCylinderHom_congr ?_ _ _ _ _
  dsimp only [lTopYonedaTwoVar, directImageRightCyl, etaleSliceComparisonSheafHomotopy]
  rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc,
    ← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc]
  refine congrArg (· ≫ spacesValueUniverseLift.{u + 1})
    (congrArg (SSet.uliftFunctor.{u + 3, u + 2}).map ?_)
  rw [Category.assoc, Category.assoc, lTopSheafRestriction_ι,
    ← Category.assoc lTopYoneda.{u}, ← Category.assoc (etaleSliceComparisonOpCylinder f),
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    MonoidalCategory.whisker_exchange_assoc, MonoidalClosed.uncurry_natural_left,
    ← MonoidalClosed.uncurry_eq]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨w, x⟩, t⟩
  rfl

private theorem tautSlice_directImage_lhs {P Q : SSet.{u + 1}} [P.Quasicategory] [Q.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Q P) :
    eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
      (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
        (tautSliceNatTrans f.targetTopos ≫
          natTransWhiskerLeft (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u})
            (Category.assoc _ _ _) (Category.assoc _ _ _)
            (natTransHom (lTopDirectImageComparison.{u} f))) ≫
      eqToHom (twoVarHoFunctor_obj _) =
    (printedYonedaLiftIso P).hom ≫
      actionHom (etaleSliceOpFunctor f.targetTopos)
        (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj P))
        (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)) ≫
      liftedCylinderHom ((SSet.uliftFunctor.{u + 3, u + 2}).map (directImageLeftCyl f) ≫
        mappingSpaceDiagram
          (fst (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op ≫
            (SSet.opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).inv)
          (snd (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op))
        (by
          rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, directImageLeftCyl_zero,
            map_mappingSpaceDiagram, tensorHom_fst_assoc, opFunctor_map_etaleSliceOpFunctor,
            tensorHom_snd])
        (by rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, directImageLeftCyl_one]) ≫
      natTransWhiskerLeft ((SSet.uliftFunctor.{u + 3, u + 2}).map
          ((SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
            etaleSliceFunctor.{u} f.sourceTopos) ⊗ₘ etaleSliceOpFunctor f.targetTopos))
        rfl (tautSlice_directImage_tgtEq f) lTopYonedaLiftIso.inv := by
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).Quasicategory :=
    (quasicategory_ulift_iff P).2 inferInstance
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  rw [Functor.map_comp]
  have hsplit : eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
      ((twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
          (tautSliceNatTrans f.targetTopos) ≫
        (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
          (natTransWhiskerLeft (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u})
            (Category.assoc _ _ _) (Category.assoc _ _ _)
            (natTransHom (lTopDirectImageComparison.{u} f)))) ≫
      eqToHom (twoVarHoFunctor_obj _) =
      (eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
        (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
          (tautSliceNatTrans f.targetTopos) ≫
        eqToHom (twoVarHoFunctor_obj (sliceRepresentableSheafFunctor f.targetTopos))) ≫
      (eqToHom (twoVarHoFunctor_obj (sliceRepresentableSheafFunctor f.targetTopos)).symm ≫
        (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
          (natTransWhiskerLeft (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u})
            (Category.assoc _ _ _) (Category.assoc _ _ _)
            (natTransHom (lTopDirectImageComparison.{u} f))) ≫
        eqToHom (twoVarHoFunctor_obj _)) := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hsplit, twoVarHoFunctor_map_tautSliceNatTrans, twoVarHoFunctor_map_lTopDirectImageComparison]
  simp only [Category.assoc]
  congr 1; congr 1
  exact (whiskerLeft_liftedCylinderHom_naturality lTopYonedaLiftIso.inv (directImageLeftCyl f)
    (directImageLeftCyl_zero f) (directImageLeftCyl_one f)
    (by rw [map_mappingSpaceDiagram, tensorHom_fst_assoc, opFunctor_map_etaleSliceOpFunctor,
          tensorHom_snd])
    rfl (twoVarUncurry_comp_lTopSheafRestriction f.targetTopos _).symm
    (tautSlice_directImage_tgtEq f)).symm

private theorem natTransWhiskerLeft_actionHom {A B K L : SSet.{u + 2}} [A.Quasicategory]
    [B.Quasicategory] (m : K ⟶ L) (g : A ⟶ B) (a : L ⟶ A.op) (b : L ⟶ A)
    {a' : K ⟶ A.op} {b' : K ⟶ A} (ha : m ≫ a = a') (hb : m ≫ b = b') :
    natTransWhiskerLeft ((SSet.uliftFunctor.{u + 3, u + 2}).map m)
      (by rw [map_mappingSpaceDiagram, ha, hb])
      (by rw [map_mappingSpaceDiagram, ← Category.assoc m, ← Category.assoc m, ha, hb])
      (actionHom g a b) =
    actionHom g a' b' := by
  subst ha hb
  unfold actionHom
  rw [natTransWhiskerLeft_liftedCylinderHom]
  refine liftedCylinderHom_congr ?_ _ _ _ _
  dsimp only [nerveHomTransformation]
  rw [map_nerveHomDiagram]
  congr 1

private theorem twoVarHoFunctor_map_pullback_tautSlice {P Q : SSet.{u + 1}} [P.Quasicategory]
    [Q.Quasicategory] (f : GeometricMorphism.{u, u + 1} Q P) :
    eqToHom (twoVarHoFunctor_obj _).symm ≫
      (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
        (natTransWhiskerRight (largeDirectImage.{u} f) (Category.assoc _ _ _)
          (Category.assoc _ _ _)
          (natTransWhiskerLeft ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) rfl rfl
            (tautSliceNatTrans f.sourceTopos))) ≫
      eqToHom (twoVarHoFunctor_obj _) =
    natTransWhiskerLeft ((SSet.uliftFunctor.{u + 3, u + 2}).map
        (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ⊗ₘ
          (SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage))
      (by
        rw [← Category.assoc ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage),
          twoVarUncurry_comp_largeDirectImage,
          twoVarUncurry_precomp ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage),
          ← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc,
          ← MonoidalCategory.tensorHom_def])
      (by
        rw [← Category.assoc ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage),
          twoVarUncurry_comp_largeDirectImage,
          twoVarUncurry_precomp ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage),
          ← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc,
          ← MonoidalCategory.tensorHom_def]
        rfl)
      ((printedYonedaLiftIso Q).hom ≫
        actionHom (etaleSliceOpFunctor f.sourceTopos)
          (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj Q).op
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj Q))
          (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj Q).op
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj Q)) ≫
        natTransWhiskerLeft ((SSet.uliftFunctor.{u + 3, u + 2}).map
            (etaleSliceFunctor.{u} f.sourceTopos ⊗ₘ etaleSliceOpFunctor f.sourceTopos))
          (by
            rw [map_mappingSpaceDiagram, tensorHom_fst_assoc, opFunctor_map_etaleSliceOpFunctor,
              tensorHom_snd])
          (twoVarUncurry_comp_lTopSheafRestriction f.sourceTopos _).symm
          lTopYonedaLiftIso.inv) := by
  let U₂ := SSet.uliftFunctor.{u + 2, u + 1}
  let U₃ := SSet.uliftFunctor.{u + 3, u + 2}
  have : (U₂.obj P).Quasicategory := (quasicategory_ulift_iff P).2 inferInstance
  have : (U₂.obj Q).Quasicategory := (quasicategory_ulift_iff Q).2 inferInstance
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  rw [twoVarHoFunctor_map_natTransWhiskerRight_largeDirectImage,
    twoVarHoFunctor_map_natTransWhiskerLeft, twoVarHoFunctor_map_tautSliceNatTrans]
  let mPQ : (U₂.obj P).op ⊗ U₂.obj P ⟶ (U₂.obj Q).op ⊗ U₂.obj Q :=
    SSet.opFunctor.map (U₂.map f.inverseImage) ⊗ₘ U₂.map f.inverseImage
  have hmPQ : U₃.map (SSet.opFunctor.map (U₂.map f.inverseImage) ▷ U₂.obj P) ≫
      U₃.map ((U₂.obj Q).op ◁ U₂.map f.inverseImage) = U₃.map mPQ := by
    rw [← U₃.map_comp, ← MonoidalCategory.tensorHom_def]
  have hU_src : U₃.map mPQ ≫ twoVarUncurry (smallToLargeSheaves.{u} Q) =
      twoVarUncurry (U₂.map f.inverseImage ≫ smallToLargeSheaves.{u} Q ≫
        largeDirectImage.{u} f) := by
    rw [← Category.assoc (U₂.map f.inverseImage), twoVarUncurry_comp_largeDirectImage,
      twoVarUncurry_precomp (U₂.map f.inverseImage), ← U₃.map_comp_assoc,
      ← MonoidalCategory.tensorHom_def]
  have hU_tgt : U₃.map mPQ ≫ twoVarUncurry (sliceRepresentableSheafFunctor f.sourceTopos) =
      twoVarUncurry (U₂.map f.inverseImage ≫ sliceRepresentableSheafFunctor f.sourceTopos ≫
        largeDirectImage.{u} f) := by
    rw [← Category.assoc (U₂.map f.inverseImage), twoVarUncurry_comp_largeDirectImage,
      twoVarUncurry_precomp (U₂.map f.inverseImage), ← U₃.map_comp_assoc,
      ← MonoidalCategory.tensorHom_def]
  rw [← natTransWhiskerLeft_comp_functor
    (U₃.map (SSet.opFunctor.map (U₂.map f.inverseImage) ▷ U₂.obj P))
    (U₃.map ((U₂.obj Q).op ◁ U₂.map f.inverseImage)) _ _ _ _
    (by rw [hmPQ, hU_src]) (by rw [hmPQ, hU_tgt])]
  exact natTransWhiskerLeft_congr_functor hmPQ _ _ hU_src hU_tgt _

private theorem tautSlice_directImage_rhs_step1 {P Q : SSet.{u + 1}} [P.Quasicategory]
    [Q.Quasicategory] (f : GeometricMorphism.{u, u + 1} Q P) :
    eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
      (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
        (representableUnitNatTrans f ≫
          natTransWhiskerRight (largeDirectImage.{u} f) (Category.assoc _ _ _) (Category.assoc _ _ _)
            (natTransWhiskerLeft ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) rfl rfl
              (tautSliceNatTrans f.sourceTopos))) ≫
      eqToHom (twoVarHoFunctor_obj _) =
    (printedYonedaLiftIso P).hom ≫
      actionHom ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage)
        (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj P))
        (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)) ≫
      natTransWhiskerLeft ((SSet.uliftFunctor.{u + 3, u + 2}).map
          (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ⊗ₘ
            (SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage))
        (by rw [map_mappingSpaceDiagram, tensorHom_fst, tensorHom_snd])
        (by
          rw [← Category.assoc ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage),
            twoVarUncurry_comp_largeDirectImage,
            twoVarUncurry_precomp ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage),
            ← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc,
            ← MonoidalCategory.tensorHom_def]
          rfl)
        (actionHom (etaleSliceOpFunctor f.sourceTopos)
          (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj Q).op
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj Q))
          (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj Q).op
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj Q)) ≫
        natTransWhiskerLeft ((SSet.uliftFunctor.{u + 3, u + 2}).map
            (etaleSliceFunctor.{u} f.sourceTopos ⊗ₘ etaleSliceOpFunctor f.sourceTopos))
          (by
            rw [map_mappingSpaceDiagram, tensorHom_fst_assoc, opFunctor_map_etaleSliceOpFunctor,
              tensorHom_snd])
          (twoVarUncurry_comp_lTopSheafRestriction f.sourceTopos _).symm
          lTopYonedaLiftIso.inv) := by
  let U₂ := SSet.uliftFunctor.{u + 2, u + 1}
  let U₃ := SSet.uliftFunctor.{u + 3, u + 2}
  have : (U₂.obj P).Quasicategory := (quasicategory_ulift_iff P).2 inferInstance
  have : (U₂.obj Q).Quasicategory := (quasicategory_ulift_iff Q).2 inferInstance
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let F := twoVarHoFunctor (U₂.obj P) P
  rw [Functor.map_comp]
  have hsplit : eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
      (F.map (representableUnitNatTrans f) ≫
        F.map (natTransWhiskerRight (largeDirectImage.{u} f) (Category.assoc _ _ _)
          (Category.assoc _ _ _)
          (natTransWhiskerLeft (U₂.map f.inverseImage) rfl rfl
            (tautSliceNatTrans f.sourceTopos)))) ≫
      eqToHom (twoVarHoFunctor_obj _) =
      (eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
        F.map (representableUnitNatTrans f) ≫
        eqToHom (twoVarHoFunctor_obj _)) ≫
      (eqToHom (twoVarHoFunctor_obj _).symm ≫
        F.map (natTransWhiskerRight (largeDirectImage.{u} f) (Category.assoc _ _ _)
          (Category.assoc _ _ _)
          (natTransWhiskerLeft (U₂.map f.inverseImage) rfl rfl
            (tautSliceNatTrans f.sourceTopos))) ≫
        eqToHom (twoVarHoFunctor_obj _)) := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hsplit, twoVarHoFunctor_map_representableUnitNatTrans,
    twoVarHoFunctor_map_pullback_tautSlice]
  rw [Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [← natTransWhiskerLeft_comp, ← Category.assoc (printedYonedaLiftIso Q).inv,
    Iso.inv_hom_id, Category.id_comp]

private theorem tautSlice_directImage_rhs_prefix {P Q : SSet.{u + 1}} [P.Quasicategory]
    [Q.Quasicategory] (f : GeometricMorphism.{u, u + 1} Q P) :
    eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
      (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
        (representableUnitNatTrans f ≫
          natTransWhiskerRight (largeDirectImage.{u} f) (Category.assoc _ _ _) (Category.assoc _ _ _)
            (natTransWhiskerLeft ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) rfl rfl
              (tautSliceNatTrans f.sourceTopos))) ≫
      eqToHom (twoVarHoFunctor_obj _) =
    (printedYonedaLiftIso P).hom ≫
      actionHom ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage)
        (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj P))
        (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)) ≫
      actionHom (etaleSliceOpFunctor f.sourceTopos)
        (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) ≫
          SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage))
        (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
      natTransWhiskerLeft ((SSet.uliftFunctor.{u + 3, u + 2}).map
          ((SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
            etaleSliceFunctor.{u} f.sourceTopos) ⊗ₘ
            ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫
              etaleSliceOpFunctor f.sourceTopos)))
        (by
          rw [map_mappingSpaceDiagram, tensorHom_fst_assoc, Category.assoc,
            opFunctor_map_etaleSliceOpFunctor, tensorHom_snd]
          simp only [Category.assoc])
        (tautSlice_directImage_midEq f) lTopYonedaLiftIso.inv := by
  let U₂ := SSet.uliftFunctor.{u + 2, u + 1}
  let U₃ := SSet.uliftFunctor.{u + 3, u + 2}
  have : (U₂.obj P).Quasicategory := (quasicategory_ulift_iff P).2 inferInstance
  have : (U₂.obj Q).Quasicategory := (quasicategory_ulift_iff Q).2 inferInstance
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  rw [tautSlice_directImage_rhs_step1 f]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  let mPQ : (U₂.obj P).op ⊗ U₂.obj P ⟶ (U₂.obj Q).op ⊗ U₂.obj Q :=
    SSet.opFunctor.map (U₂.map f.inverseImage) ⊗ₘ U₂.map f.inverseImage
  have hm : U₃.map mPQ ≫
      U₃.map (etaleSliceFunctor.{u} f.sourceTopos ⊗ₘ etaleSliceOpFunctor f.sourceTopos) =
      U₃.map ((SSet.opFunctor.map (U₂.map f.inverseImage) ≫
        etaleSliceFunctor.{u} f.sourceTopos) ⊗ₘ
        (U₂.map f.inverseImage ≫ etaleSliceOpFunctor f.sourceTopos)) := by
    rw [← U₃.map_comp, MonoidalCategory.tensorHom_comp_tensorHom]
  have hMidMap : U₃.map mPQ ≫ mappingSpaceDiagram
      (fst (U₂.obj Q).op (U₂.obj Q) ≫ SSet.opFunctor.map (etaleSliceOpFunctor f.sourceTopos))
      (snd (U₂.obj Q).op (U₂.obj Q) ≫ etaleSliceOpFunctor f.sourceTopos) =
      mappingSpaceDiagram
        ((fst (U₂.obj P).op (U₂.obj P) ≫ SSet.opFunctor.map (U₂.map f.inverseImage)) ≫
          SSet.opFunctor.map (etaleSliceOpFunctor f.sourceTopos))
        ((snd (U₂.obj P).op (U₂.obj P) ≫ U₂.map f.inverseImage) ≫
          etaleSliceOpFunctor f.sourceTopos) := by
    rw [map_mappingSpaceDiagram, tensorHom_fst_assoc, tensorHom_snd_assoc]
    simp only [Category.assoc]
  rw [natTransWhiskerLeft_comp (U₃.map mPQ) _ hMidMap _ _ _]
  have hAct : natTransWhiskerLeft (U₃.map mPQ)
      (by rw [map_mappingSpaceDiagram, tensorHom_fst, tensorHom_snd])
      hMidMap
      (actionHom (etaleSliceOpFunctor f.sourceTopos)
        (fst (U₂.obj Q).op (U₂.obj Q)) (snd (U₂.obj Q).op (U₂.obj Q))) =
      actionHom (etaleSliceOpFunctor f.sourceTopos)
        (fst (U₂.obj P).op (U₂.obj P) ≫ SSet.opFunctor.map (U₂.map f.inverseImage))
        (snd (U₂.obj P).op (U₂.obj P) ≫ U₂.map f.inverseImage) :=
    natTransWhiskerLeft_actionHom mPQ (etaleSliceOpFunctor f.sourceTopos)
      (fst (U₂.obj Q).op (U₂.obj Q)) (snd (U₂.obj Q).op (U₂.obj Q))
      (tensorHom_fst _ _) (tensorHom_snd _ _)
  rw [hAct]
  refine congrArg (_ ≫ ·) ?_
  have hM1 : (U₃.map mPQ ≫
        U₃.map (etaleSliceFunctor.{u} f.sourceTopos ⊗ₘ etaleSliceOpFunctor f.sourceTopos)) ≫
      mappingSpaceDiagram
        (fst (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op ≫
          (SSet.opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).inv)
        (snd (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op) =
      mappingSpaceDiagram
        ((fst (U₂.obj P).op (U₂.obj P) ≫ SSet.opFunctor.map (U₂.map f.inverseImage)) ≫
          SSet.opFunctor.map (etaleSliceOpFunctor f.sourceTopos))
        ((snd (U₂.obj P).op (U₂.obj P) ≫ U₂.map f.inverseImage) ≫
          etaleSliceOpFunctor f.sourceTopos) := by
    rw [hm, map_mappingSpaceDiagram, tensorHom_fst_assoc, Category.assoc,
      opFunctor_map_etaleSliceOpFunctor, tensorHom_snd]
    simp only [Category.assoc]
  have hM2 : (U₃.map mPQ ≫
        U₃.map (etaleSliceFunctor.{u} f.sourceTopos ⊗ₘ etaleSliceOpFunctor f.sourceTopos)) ≫
      lTopYonedaTwoVar.{u} =
      twoVarUncurry (U₂.map f.inverseImage ≫ sliceRepresentableSheafFunctor f.sourceTopos ≫
        largeDirectImage.{u} f) := by
    rw [hm, tautSlice_directImage_midEq f]
  rw [← natTransWhiskerLeft_comp_functor (U₃.map mPQ)
    (U₃.map (etaleSliceFunctor.{u} f.sourceTopos ⊗ₘ etaleSliceOpFunctor f.sourceTopos))
    _ _ _ _ hM1 hM2]
  exact natTransWhiskerLeft_congr_functor hm hM1 hM2
    (by
      rw [map_mappingSpaceDiagram, tensorHom_fst_assoc, Category.assoc,
        opFunctor_map_etaleSliceOpFunctor, tensorHom_snd]
      simp only [Category.assoc])
    (tautSlice_directImage_midEq f) lTopYonedaLiftIso.inv

private theorem tautSlice_directImage_rhs {P Q : SSet.{u + 1}} [P.Quasicategory] [Q.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Q P) :
    eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
      (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
        (representableUnitNatTrans f ≫
          natTransWhiskerRight (largeDirectImage.{u} f) (Category.assoc _ _ _) (Category.assoc _ _ _)
            (natTransWhiskerLeft ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) rfl rfl
              (tautSliceNatTrans f.sourceTopos)) ≫
          natTransWhiskerRight
            (g' := etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
              lTopSheafRestriction.{u} f.sourceTopos ≫ largeDirectImage.{u} f)
            (largeDirectImage.{u} f) (Category.assoc _ _ _)
            (by simp only [Category.assoc])
            (natTransHom (etaleSliceComparisonSheafHomotopy f))) ≫
      eqToHom (twoVarHoFunctor_obj _) =
    (printedYonedaLiftIso P).hom ≫
      actionHom ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage)
        (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj P))
        (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)) ≫
      actionHom (etaleSliceOpFunctor f.sourceTopos)
        (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) ≫
          SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage))
        (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
      liftedCylinderHom ((SSet.uliftFunctor.{u + 3, u + 2}).map (directImageRightCyl f) ≫
        mappingSpaceDiagram
          (fst (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op ≫
            (SSet.opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).inv)
          (snd (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op))
        (by
          rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, directImageRightCyl_zero,
            map_mappingSpaceDiagram, tensorHom_fst_assoc, Category.assoc,
            opFunctor_map_etaleSliceOpFunctor, tensorHom_snd]
          simp only [Category.assoc])
        (by rw [← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, directImageRightCyl_one]) ≫
      natTransWhiskerLeft ((SSet.uliftFunctor.{u + 3, u + 2}).map
          ((SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) ≫
            etaleSliceFunctor.{u} f.sourceTopos) ⊗ₘ etaleSliceOpFunctor f.targetTopos))
        rfl (tautSlice_directImage_tgtEq f) lTopYonedaLiftIso.inv := by
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).Quasicategory :=
    (quasicategory_ulift_iff P).2 inferInstance
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Q).Quasicategory :=
    (quasicategory_ulift_iff Q).2 inferInstance
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  rw [← Category.assoc (representableUnitNatTrans f), Functor.map_comp]
  have hsplit : eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
      ((twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
          (representableUnitNatTrans f ≫
            natTransWhiskerRight (largeDirectImage.{u} f) (Category.assoc _ _ _)
              (Category.assoc _ _ _)
              (natTransWhiskerLeft ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) rfl rfl
                (tautSliceNatTrans f.sourceTopos))) ≫
        (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
          (natTransWhiskerRight
            (g' := etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
              lTopSheafRestriction.{u} f.sourceTopos ≫ largeDirectImage.{u} f)
            (largeDirectImage.{u} f) (Category.assoc _ _ _)
            (by simp only [Category.assoc])
            (natTransHom (etaleSliceComparisonSheafHomotopy f)))) ≫
      eqToHom (twoVarHoFunctor_obj _) =
      (eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
        (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
          (representableUnitNatTrans f ≫
            natTransWhiskerRight (largeDirectImage.{u} f) (Category.assoc _ _ _)
              (Category.assoc _ _ _)
              (natTransWhiskerLeft ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) rfl rfl
                (tautSliceNatTrans f.sourceTopos))) ≫
        eqToHom (twoVarHoFunctor_obj _)) ≫
      (eqToHom (twoVarHoFunctor_obj _).symm ≫
        (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
          (natTransWhiskerRight
            (g' := etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
              lTopSheafRestriction.{u} f.sourceTopos ≫ largeDirectImage.{u} f)
            (largeDirectImage.{u} f) (Category.assoc _ _ _)
            (by simp only [Category.assoc])
            (natTransHom (etaleSliceComparisonSheafHomotopy f))) ≫
        eqToHom (twoVarHoFunctor_obj _)) := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hsplit, tautSlice_directImage_rhs_prefix f, twoVarHoFunctor_map_etaleSliceComparisonSheaf]
  rw [Category.assoc, Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  exact (whiskerLeft_liftedCylinderHom_naturality lTopYonedaLiftIso.inv (directImageRightCyl f)
    (directImageRightCyl_zero f) (directImageRightCyl_one f)
    (by
      rw [map_mappingSpaceDiagram, tensorHom_fst_assoc, Category.assoc,
        opFunctor_map_etaleSliceOpFunctor, tensorHom_snd]
      simp only [Category.assoc])
    rfl (tautSlice_directImage_midEq f) (tautSlice_directImage_tgtEq f)).symm

private theorem tautSlice_directImage_exchange {P Q : SSet.{u + 1}} [P.Quasicategory]
    [Q.Quasicategory] (f : GeometricMorphism.{u, u + 1} Q P) :
    let U₂ := SSet.uliftFunctor.{u + 2, u + 1}
    let U₃ := SSet.uliftFunctor.{u + 3, u + 2}
    let a := fst (U₂.obj P).op (U₂.obj P)
    let b := snd (U₂.obj P).op (U₂.obj P)
    let eL := (SSet.opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).inv
    have : (U₂.obj P).Quasicategory := (quasicategory_ulift_iff P).2 inferInstance
    have : (U₂.obj Q).Quasicategory := (quasicategory_ulift_iff Q).2 inferInstance
    have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
    have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
    actionHom (etaleSliceOpFunctor f.targetTopos) a b ≫
      liftedCylinderHom (U₃.map (directImageLeftCyl f) ≫ mappingSpaceDiagram
        (fst (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op ≫ eL)
        (snd (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op))
        (by
          rw [← U₃.map_comp_assoc, directImageLeftCyl_zero, map_mappingSpaceDiagram,
            tensorHom_fst_assoc, opFunctor_map_etaleSliceOpFunctor, tensorHom_snd])
        (by rw [← U₃.map_comp_assoc, directImageLeftCyl_one]) =
    actionHom (U₂.map f.inverseImage ≫ etaleSliceOpFunctor f.sourceTopos) a b ≫
      liftedCylinderHom (U₃.map (directImageRightCyl f) ≫ mappingSpaceDiagram
        (fst (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op ≫ eL)
        (snd (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op))
        (by
          rw [← U₃.map_comp_assoc, directImageRightCyl_zero, map_mappingSpaceDiagram,
            tensorHom_fst_assoc]
          dsimp only [eL]
          rw [Category.assoc (SSet.opFunctor.map _), ← opFunctor_map_etaleSliceOpFunctor,
            ← Functor.map_comp, tensorHom_snd])
        (by rw [← U₃.map_comp_assoc, directImageRightCyl_one]) := by
  intro U₂ U₃ a b eL _ _ _ _
  let K := (U₂.obj P).op ⊗ U₂.obj P
  let β := etaleSliceComparisonOpCylinder f
  let g₁ := coherentCylinderEndpoint (U₂.obj P) 0 ≫ β
  let g₀ := coherentCylinderEndpoint (U₂.obj P) 1 ≫ β
  have hg₁ : g₁ = U₂.map f.inverseImage ≫ etaleSliceOpFunctor f.sourceTopos :=
    etaleSliceComparisonOpCylinder_zero f
  have hg₀ : g₀ = etaleSliceOpFunctor f.targetTopos :=
    etaleSliceComparisonOpCylinder_one f
  have hex := cylinder_hom_exchange β a b
  have hActionCongr : ∀ {k₁ k₂ : U₂.obj P ⟶ (LTop.{u} : SSet.{u + 2}).op} (hk : k₁ = k₂),
      actionHom k₁ a b = actionHom k₂ a b ≫ eqToHom (by rw [hk]) := by
    intro k₁ k₂ hk; subst hk; simp
  have h1 := hActionCongr hg₁
  have h0 := hActionCongr hg₀
  have hMapL : U₃.map (directImageLeftCyl f) ≫ mappingSpaceDiagram
      (fst (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op ≫ eL)
      (snd (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op) =
      mappingSpaceDiagram ((a ▷ (Δ[1] : SSet.{u + 2})) ≫ oppositeReversedCylinder β)
        (fst K (Δ[1] : SSet.{u + 2}) ≫ b ≫ g₀) := by
    dsimp only [directImageLeftCyl]
    rw [map_mappingSpaceDiagram]
    congr 1
    · rw [lift_fst_assoc, oppositeReversedCylinder_etaleSliceComparisonOpCylinder, Category.assoc]
    · rw [lift_snd, hg₀]
  have hMapR : U₃.map (directImageRightCyl f) ≫ mappingSpaceDiagram
      (fst (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op ≫ eL)
      (snd (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op) =
      mappingSpaceDiagram (fst K (Δ[1] : SSet.{u + 2}) ≫ a ≫ SSet.opFunctor.map g₁)
        ((b ▷ (Δ[1] : SSet.{u + 2})) ≫ β) := by
    dsimp only [directImageRightCyl]
    rw [map_mappingSpaceDiagram]
    congr 1
    rw [lift_fst_assoc]
    dsimp only [eL]
    simp only [Category.assoc]
    rw [← opFunctor_map_etaleSliceOpFunctor, ← Functor.map_comp, hg₁]
  have haL : mappingSpaceDiagram (a ≫ SSet.opFunctor.map (etaleSliceOpFunctor f.targetTopos))
      (b ≫ etaleSliceOpFunctor f.targetTopos) =
      mappingSpaceDiagram (a ≫ SSet.opFunctor.map g₀) (b ≫ g₀) := by
    rw [hg₀]
  have haR : mappingSpaceDiagram
      (a ≫ SSet.opFunctor.map (U₂.map f.inverseImage ≫ etaleSliceOpFunctor f.sourceTopos))
      (b ≫ U₂.map f.inverseImage ≫ etaleSliceOpFunctor f.sourceTopos) =
      mappingSpaceDiagram (a ≫ SSet.opFunctor.map g₁) (b ≫ g₁) := by
    rw [hg₁]
  have hbLR : U₃.map ((SSet.opFunctor.map (U₂.map f.inverseImage) ≫
        etaleSliceFunctor.{u} f.sourceTopos) ⊗ₘ etaleSliceOpFunctor f.targetTopos) ≫
      mappingSpaceDiagram
        (fst (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op ≫ eL)
        (snd (LTop.{u} : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2}).op) =
      mappingSpaceDiagram (a ≫ SSet.opFunctor.map g₁) (b ≫ g₀) := by
    rw [map_mappingSpaceDiagram]
    congr 1
    · rw [tensorHom_fst_assoc]
      dsimp only [eL]
      rw [Category.assoc, ← opFunctor_map_etaleSliceOpFunctor, ← Functor.map_comp, hg₁]
    · rw [tensorHom_snd, hg₀]
  have hCylL := liftedCylinderHom_cast hMapL haL hbLR
    (by
      rw [← U₃.map_comp_assoc, directImageLeftCyl_zero, map_mappingSpaceDiagram,
        tensorHom_fst_assoc, opFunctor_map_etaleSliceOpFunctor, tensorHom_snd])
    (by rw [← U₃.map_comp_assoc, directImageLeftCyl_one])
    (by rw [map_mappingSpaceDiagram, ← Category.assoc, endpoint_whisker, Category.assoc,
          oppositeReversedCylinder_zero, ← Category.assoc, coherentCylinderEndpoint_fst,
          Category.id_comp])
    (by rw [map_mappingSpaceDiagram, ← Category.assoc, endpoint_whisker, Category.assoc,
          oppositeReversedCylinder_one, ← Category.assoc, coherentCylinderEndpoint_fst,
          Category.id_comp])
  have hCylR := liftedCylinderHom_cast hMapR haR hbLR
    (by
      rw [← U₃.map_comp_assoc, directImageRightCyl_zero, map_mappingSpaceDiagram,
        tensorHom_fst_assoc]
      dsimp only [eL]
      rw [Category.assoc (SSet.opFunctor.map _), ← opFunctor_map_etaleSliceOpFunctor,
        ← Functor.map_comp, tensorHom_snd])
    (by rw [← U₃.map_comp_assoc, directImageRightCyl_one])
    (by rw [map_mappingSpaceDiagram, ← Category.assoc, coherentCylinderEndpoint_fst,
          Category.id_comp, ← Category.assoc, endpoint_whisker, Category.assoc])
    (by rw [map_mappingSpaceDiagram, ← Category.assoc, coherentCylinderEndpoint_fst,
          Category.id_comp, ← Category.assoc, endpoint_whisker, Category.assoc])
  rw [hCylL, hCylR]
  have hex' := congrArg (· ≫ eqToHom (congrArg (fun u ↦ SSet.HomotopyCategory.mk
      ((functorSimplicialSetVertexEquiv (U₃.obj K) spaces.{u + 2}).symm u)) hbLR.symm)) hex.symm
  rw [h0, h1] at hex'
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using hex'

/-- **Global two-cylinder direct-image coherence in `Ho(Fun(U₂ P, largeSheaves P))`.**
For every geometric morphism `f : GeometricMorphism.{u, u + 1} Q P`, the direct-image comparison
`lTopDirectImageComparison f` restricted along `ψ_P ≫ lTopYoneda` fits into a commutative square
with `τ_P`, `u_f`, `τ_Q`, and `etaleSliceComparisonSheafHomotopy f`. -/
theorem tautSlice_directImage_eq {P Q : SSet.{u + 1}} [P.Quasicategory] [Q.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Q P) :
    tautSliceNatTrans f.targetTopos ≫
      natTransWhiskerLeft (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u})
        (Category.assoc _ _ _) (Category.assoc _ _ _)
        (natTransHom (lTopDirectImageComparison.{u} f)) =
    representableUnitNatTrans f ≫
      natTransWhiskerRight (largeDirectImage.{u} f) (Category.assoc _ _ _) (Category.assoc _ _ _)
        (natTransWhiskerLeft ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) rfl rfl
          (tautSliceNatTrans f.sourceTopos)) ≫
      natTransWhiskerRight (largeDirectImage.{u} f) (Category.assoc _ _ _)
        (by simp only [Category.assoc])
        (natTransHom (etaleSliceComparisonSheafHomotopy f)) := by
  let U₂ := SSet.uliftFunctor.{u + 2, u + 1}
  let U₃ := SSet.uliftFunctor.{u + 3, u + 2}
  have : (U₂.obj P).Quasicategory := (quasicategory_ulift_iff P).2 inferInstance
  have : (U₂.obj Q).Quasicategory := (quasicategory_ulift_iff Q).2 inferInstance
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let F := twoVarHoFunctor (U₂.obj P) P
  let hFF := (twoVarHoFunctor_fullyFaithful (U₂.obj P) P).some
  apply hFF.map_injective
  have hConj : ∀ {a b : ((ihom (U₂.obj P)).obj (largeSheaves.{u} P : SSet.{u + 2})).HomotopyCategory}
      {a' b' : ((ihom (U₃.obj ((U₂.obj P).op ⊗ U₂.obj P))).obj spaces.{u + 2}).HomotopyCategory}
      (ha : F.obj a = a') (hb : F.obj b = b') (x y : a ⟶ b),
      eqToHom ha.symm ≫ F.map x ≫ eqToHom hb = eqToHom ha.symm ≫ F.map y ≫ eqToHom hb →
      F.map x = F.map y := by
    intro a b a' b' ha hb x y h
    subst ha hb
    simpa using h
  refine hConj (twoVarHoFunctor_obj _) (twoVarHoFunctor_obj _) _ _ ?_
  rw [tautSlice_directImage_lhs f, tautSlice_directImage_rhs f]
  refine congrArg (_ ≫ ·) ?_
  rw [← Category.assoc (actionHom (etaleSliceOpFunctor f.targetTopos) _ _),
    ← Category.assoc (actionHom (U₂.map f.inverseImage) _ _),
    ← Category.assoc (actionHom (U₂.map f.inverseImage) _ _ ≫ _)]
  refine congrArg (· ≫ _) ?_
  rw [actionHom_comp (U₂.map f.inverseImage) (etaleSliceOpFunctor f.sourceTopos)
    (fst (U₂.obj P).op (U₂.obj P)) (snd (U₂.obj P).op (U₂.obj P))]
  exact tautSlice_directImage_exchange f

/-- The adjunct of `representableUnitNatTrans f` under a counit `ε` of `f̂^* ⊣ f̂_*`, as a morphism
`smallToLargeSheaves P ≫ f̂^* ⟶ U₂(f^*) ≫ smallToLargeSheaves Q` in `Ho(Fun(U₂ P, largeSheaves Q))`. -/
@[expose] def representableUnitAdjunct {P Q : SSet.{u + 1}} [P.Quasicategory] [Q.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Q P)
    (ε : SSet.Homotopy
      (largeDirectImage.{u} f ≫ (largeGeometricMorphism.{u} f).inverseImage)
      (𝟙 (largeSheaves.{u} Q : SSet.{u + 2}))) :
    functorHomotopyObj (smallToLargeSheaves.{u} P ≫ (largeGeometricMorphism.{u} f).inverseImage) ⟶
      functorHomotopyObj ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫
        smallToLargeSheaves.{u} Q) :=
  natTransWhiskerRight (largeGeometricMorphism.{u} f).inverseImage rfl rfl
      (representableUnitNatTrans f) ≫
    natTransWhiskerLeft
      ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫ smallToLargeSheaves.{u} Q)
      (by simp [Category.assoc]) (Category.comp_id _) (natTransHom ε)

/-- **Global base-change coherence in `Ho(Fun(U₂ P, largeSheaves Q))`.**
For any counit `ε` realizing `lTopBaseChangeComparisonHomotopy f` as
`lTopDirectImagePostcomp f ≫ lTopCounitPrecomp f ε` (as provided by
`lTopBaseChangeComparison_adjunct f`), the base-change comparison `θ_f` restricted along
`ψ_P ≫ lTopYoneda` satisfies
`(τ_P ∘ f̂^*) ≫ (ψ_P ≫ lTopYoneda ∘ θ_f) = u_f^♭ ≫ (U₂(f^*) ∘ τ_Q) ≫ h_f`. -/
theorem tautSlice_baseChange_eq {P Q : SSet.{u + 1}} [P.Quasicategory] [Q.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Q P)
    (ε : SSet.Homotopy
      (largeDirectImage.{u} f ≫ (largeGeometricMorphism.{u} f).inverseImage)
      (𝟙 (largeSheaves.{u} Q : SSet.{u + 2})))
    (hε : SSet.HomotopyCategory.homMk
        ((functorSimplicialSetEdgeEquiv _ _).symm (lTopDirectImagePostcomp.{u} f)) ≫
      SSet.HomotopyCategory.homMk
        ((functorSimplicialSetEdgeEquiv _ _).symm (lTopCounitPrecomp.{u} f ε)) =
      SSet.HomotopyCategory.homMk
        ((functorSimplicialSetEdgeEquiv _ _).symm (lTopBaseChangeComparisonHomotopy.{u} f))) :
    natTransWhiskerRight (largeGeometricMorphism.{u} f).inverseImage rfl
        (by simp [sliceRepresentableSheafFunctor, Category.assoc])
        (tautSliceNatTrans f.targetTopos) ≫
      natTransWhiskerLeft (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u})
        (Category.assoc _ _ _) (Category.assoc _ _ _)
        (natTransHom (lTopBaseChangeComparisonHomotopy.{u} f)) =
    representableUnitAdjunct f ε ≫
      natTransWhiskerLeft ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) rfl rfl
        (tautSliceNatTrans f.sourceTopos) ≫
      natTransHom (etaleSliceComparisonSheafHomotopy f) := by
  let U₂ := SSet.uliftFunctor.{u + 2, u + 1}
  let finv := (largeGeometricMorphism.{u} f).inverseImage
  let fdir := largeDirectImage.{u} f
  let ψP := etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u}
  let tgt := etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
    lTopSheafRestriction.{u} f.sourceTopos
  let tgtF := etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
    lTopSheafRestriction.{u} f.sourceTopos ≫ fdir ≫ finv
  -- Apply `natTransWhiskerRight finv` to `tautSlice_directImage_eq f` and postcompose with `ε`.
  have hDirect := congrArg
    (fun φ ↦ natTransWhiskerRight (f' := smallToLargeSheaves.{u} P ≫ finv) (g' := tgtF)
        finv rfl (by simp only [tgtF, fdir, finv, Category.assoc]) φ ≫
      natTransWhiskerLeft (f' := tgtF) (g' := tgt)
        (ψP ≫ lTopSheafRestriction.{u} f.sourceTopos)
        (by simp only [ψP, tgtF, fdir, finv, Category.assoc])
        (by simp only [ψP, tgt, Category.assoc, Category.comp_id]) (natTransHom ε))
    (tautSlice_directImage_eq f)
  have hL :
      natTransWhiskerRight (f' := smallToLargeSheaves.{u} P ≫ finv) (g' := tgtF)
        finv rfl (by simp only [tgtF, fdir, finv, Category.assoc])
        (tautSliceNatTrans f.targetTopos ≫
          natTransWhiskerLeft ψP (Category.assoc _ _ _) (Category.assoc _ _ _)
            (natTransHom (lTopDirectImageComparison.{u} f))) ≫
      natTransWhiskerLeft (f' := tgtF) (g' := tgt)
        (ψP ≫ lTopSheafRestriction.{u} f.sourceTopos)
        (by simp only [ψP, tgtF, fdir, finv, Category.assoc])
        (by simp only [ψP, tgt, Category.assoc, Category.comp_id]) (natTransHom ε) =
      natTransWhiskerRight finv rfl
        (by simp only [sliceRepresentableSheafFunctor, finv, Category.assoc])
        (tautSliceNatTrans f.targetTopos) ≫
      natTransWhiskerLeft ψP (Category.assoc _ _ _) (Category.assoc _ _ _)
        (natTransHom (lTopBaseChangeComparisonHomotopy.{u} f)) := by
    have hMid : sliceRepresentableSheafFunctor f.targetTopos ≫ finv =
        etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
          lTopSheafRestriction.{u} f.targetTopos ≫ finv := by
      simp only [sliceRepresentableSheafFunctor, Category.assoc]
    have hTgtF : (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
        lTopSheafRestriction.{u} f.sourceTopos ≫ fdir) ≫ finv = tgtF := by
      simp only [tgtF, fdir, finv, Category.assoc]
    have hTgtF' : ψP ≫ lTopSheafRestriction.{u} f.sourceTopos ≫ fdir ≫ finv = tgtF := by
      simp only [ψP, tgtF, fdir, finv, Category.assoc]
    have hTgtF'' : (ψP ≫ lTopSheafRestriction.{u} f.sourceTopos) ≫ fdir ≫ finv = tgtF := by
      simp only [ψP, tgtF, fdir, finv, Category.assoc]
    have hTgt' : (ψP ≫ lTopSheafRestriction.{u} f.sourceTopos) ≫
        𝟙 (largeSheaves.{u} Q : SSet.{u + 2}) = tgt := by
      simp only [ψP, tgt, Category.assoc, Category.comp_id]
    rw [natTransWhiskerRight_comp finv rfl hMid hTgtF, Category.assoc]
    congr 1
    rw [natTransWhiskerRight_natTransWhiskerLeft ψP finv
      (Category.assoc _ _ _) (Category.assoc _ _ _) rfl (Category.assoc _ _ _)
      hMid hTgtF (Category.assoc _ _ _) hTgtF']
    rw [natTransWhiskerLeft_comp_functor ψP (lTopSheafRestriction.{u} f.sourceTopos)
      rfl (Category.comp_id _) hTgtF' (Category.assoc _ _ _) hTgtF'' hTgt']
    rw [← natTransWhiskerLeft_comp ψP]
    refine congrArg (natTransWhiskerLeft ψP _ _) ?_
    have hPost : natTransWhiskerRight finv rfl (Category.assoc _ _ _)
        (natTransHom (lTopDirectImageComparison.{u} f)) =
        natTransHom (lTopDirectImagePostcomp.{u} f) :=
      natTransWhiskerRight_natTransHom _ _ _ _ _ rfl
    have hCou : natTransWhiskerLeft (lTopSheafRestriction.{u} f.sourceTopos) rfl (Category.comp_id _)
        (natTransHom ε) = natTransHom (lTopCounitPrecomp.{u} f ε) :=
      natTransWhiskerLeft_natTransHom _ _ _ _ _ rfl
    rw [hPost, hCou]
    exact hε
  have hR :
      natTransWhiskerRight (f' := smallToLargeSheaves.{u} P ≫ finv) (g' := tgtF)
        finv rfl (by simp only [tgtF, fdir, finv, Category.assoc])
        (representableUnitNatTrans f ≫
          natTransWhiskerRight fdir (Category.assoc _ _ _) (Category.assoc _ _ _)
            (natTransWhiskerLeft (U₂.map f.inverseImage) rfl rfl
              (tautSliceNatTrans f.sourceTopos)) ≫
          natTransWhiskerRight
            (g' := etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
              lTopSheafRestriction.{u} f.sourceTopos ≫ fdir)
            fdir (Category.assoc _ _ _) (by simp only [Category.assoc])
            (natTransHom (etaleSliceComparisonSheafHomotopy f))) ≫
      natTransWhiskerLeft (f' := tgtF) (g' := tgt)
        (ψP ≫ lTopSheafRestriction.{u} f.sourceTopos)
        (by simp only [ψP, tgtF, fdir, finv, Category.assoc])
        (by simp only [ψP, tgt, Category.assoc, Category.comp_id]) (natTransHom ε) =
      representableUnitAdjunct f ε ≫
        natTransWhiskerLeft (U₂.map f.inverseImage) rfl rfl (tautSliceNatTrans f.sourceTopos) ≫
        natTransHom (etaleSliceComparisonSheafHomotopy f) := by
    let α := natTransWhiskerLeft (U₂.map f.inverseImage) rfl rfl (tautSliceNatTrans f.sourceTopos) ≫
      natTransHom (etaleSliceComparisonSheafHomotopy f)
    have hMidR : (U₂.map f.inverseImage ≫ smallToLargeSheaves.{u} Q ≫ fdir) ≫ finv =
        (U₂.map f.inverseImage ≫ smallToLargeSheaves.{u} Q ≫ fdir) ≫ finv := rfl
    have hTgtR : (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
        lTopSheafRestriction.{u} f.sourceTopos) ≫ fdir =
        etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
          lTopSheafRestriction.{u} f.sourceTopos ≫ fdir := by
      simp only [Category.assoc]
    have hTgtRF : (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
        lTopSheafRestriction.{u} f.sourceTopos ≫ fdir) ≫ finv = tgtF := by
      simp only [tgtF, fdir, finv, Category.assoc]
    have hTgtRF' : (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda.{u} ≫
        lTopSheafRestriction.{u} f.sourceTopos) ≫ fdir ≫ finv = tgtF := by
      simp only [tgtF, fdir, finv, Category.assoc]
    have hα : natTransWhiskerRight fdir (Category.assoc _ _ _) (Category.assoc _ _ _)
          (natTransWhiskerLeft (U₂.map f.inverseImage) rfl rfl (tautSliceNatTrans f.sourceTopos)) ≫
        natTransWhiskerRight fdir (Category.assoc _ _ _) hTgtR
          (natTransHom (etaleSliceComparisonSheafHomotopy f)) =
        natTransWhiskerRight fdir (Category.assoc _ _ _) hTgtR α :=
      (natTransWhiskerRight_comp fdir (Category.assoc _ _ _) (Category.assoc _ _ _)
        hTgtR _ _).symm
    rw [hα, natTransWhiskerRight_comp finv rfl hMidR hTgtRF, Category.assoc]
    rw [← natTransWhiskerRight_comp_functor fdir finv (Category.assoc _ _ _) hTgtR hMidR hTgtRF
      (by simp only [Category.assoc]) hTgtRF']
    have hψP : ψP ≫ lTopSheafRestriction.{u} f.sourceTopos = tgt := Category.assoc _ _ _
    rw [natTransWhiskerLeft_congr_functor hψP
      (by simp only [ψP, tgtF, fdir, finv, Category.assoc])
      (by simp only [ψP, tgt, Category.assoc, Category.comp_id])
      hTgtRF' (Category.comp_id tgt) (natTransHom ε)]
    have hex := natTransWhisker_exchange
      (a := U₂.map f.inverseImage ≫ smallToLargeSheaves.{u} Q)
      (a' := tgt)
      (k := fdir ≫ finv) (k' := 𝟙 (largeSheaves.{u} Q : SSet.{u + 2}))
      (s := (U₂.map f.inverseImage ≫ smallToLargeSheaves.{u} Q ≫ fdir) ≫ finv)
      (by simp only [Category.assoc]) hTgtRF'
      (Category.comp_id _) (Category.comp_id tgt)
      α (natTransHom ε)
    rw [natTransWhiskerRight_id_functor] at hex
    rw [hex, ← Category.assoc]
    rfl
  exact hL.symm.trans (hDirect.trans hR)

end

end HigherToposTheory.EtaleRepresentableUniversal
