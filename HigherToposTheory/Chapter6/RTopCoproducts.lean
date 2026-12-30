module

public import HigherToposTheory.Chapter6.CoproductDiagramLegs
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.ProductDirectImages
import HigherToposTheory.Chapter6.RTopCoherentNerve
import HigherToposTheory.Chapter6.StrictCoproducts
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter6.CatInfinityStrictLimits

/-!
# Small coproducts of ∞-topoi

- `AdmitsSmallCoproducts C`: every small family of objects of `C` has a coproduct.
- `PreservesSmallCoproducts f`: the functor `f` carries coproduct diagrams of small families to
  coproduct diagrams.
- `admitsSmallCoproducts_rTop`: the ∞-category `RTop` admits small coproducts. This is part of
  [HTT Proposition 6.3.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=621),
  which is stated for products in `LTop`.

The coproduct of a family `Xᵢ` of ∞-topoi is their product `X` as ∞-categories, and the morphism
`Xᵢ ⟶ X` is the right adjoint of the projection. For an ∞-topos `Z`, the space of morphisms from `X`
to `Z` in `RTop` is the largest Kan complex in `Fun_*(X, Z)`. By
`categoricalEquivalences_directImageRestriction_pi` it is the product of the spaces of morphisms
from the `Xᵢ`, and `exists_coproduct_simplicialNerve` applies to `RTop` as a coherent nerve.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ClosedComplementSubtopos (IsGeometricMorphism geometricMorphisms)
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- A simplicial set admits `u`-small coproducts if every `u`-small family of vertices has a
coproduct diagram. -/
@[expose] def AdmitsSmallCoproducts (C : SSet.{v}) : Prop :=
  ∀ (A : Type v) [Small.{u} A] (X : A → C _⦋0⦌),
    ∃ q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{v}) ⟶ C,
      simplicialJoinInl (nerve (Discrete A)) Δ[0] ≫ q = discreteDiagram X ∧ IsCoproductDiagram q

/-- A functor preserves `u`-small coproducts if it carries every coproduct diagram of a `u`-small
family to a coproduct diagram. -/
@[expose] def PreservesSmallCoproducts {C D : SSet.{v}} (f : C ⟶ D) : Prop :=
  ∀ (A : Type v) [Small.{u} A] (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{v}) ⟶ C),
    IsCoproductDiagram q → IsCoproductDiagram (q ≫ f)

/-- A diagram on a discrete category is determined by its values. -/
theorem discreteNerve_hom_ext_of_vertices {A : Type u} {C : SSet.{u}} {f g : nerve (Discrete A) ⟶ C}
    (h : ∀ a, f.app (op ⦋0⦌) (discreteVertex a) = g.app (op ⦋0⦌) (discreteVertex a)) : f = g := by
  rw [← cancel_epi (discreteNerveIsoCoproduct A).inv]
  refine Sigma.hom_ext _ _ fun a ↦ ?_
  have hv : SSet.yonedaEquiv (discreteNerveVertex A a) = discreteVertex a :=
    Equiv.apply_symm_apply SSet.yonedaEquiv _
  rw [← Category.assoc, ← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hv]
  exact h a

/-! ### The product of the mapping spaces -/

section Mapping

variable {ι : Type (u + 1)}

private theorem hasTwoOutOfThree :
    simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem weakEquivalence_of_eq {A B : SSet.{u}} {f g : A ⟶ B} (h : f = g)
    (hg : simplicialGeometricWeakEquivalences g) : simplicialGeometricWeakEquivalences f :=
  h ▸ hg

/-- A categorical equivalence from an ∞-category to a product gives a weak equivalence from the
maximal Kan complex to the product of the maximal Kan complexes. -/
private theorem weakEquivalence_uliftCore {P : SSet.{u + 1}} [P.Quasicategory]
    {Q : ι → SSet.{u + 1}} (hQ : ∀ i, (Q i).Quasicategory) (r : ∀ i, P ⟶ Q i)
    (hr : categoricalEquivalences (Pi.lift r)) :
    simplicialGeometricWeakEquivalences (Pi.lift fun i ↦
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (r i))) := by
  have := quasicategory_pi_of_factors hQ
  have := hasTwoOutOfThree.{u + 2}
  have := equivalenceCore_kanComplex P
  have := equivalenceCore_kanComplex (∏ᶜ Q)
  have h₁ : simplicialGeometricWeakEquivalences ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCoreMap (Pi.lift r))) :=
    (simplicialGeometricWeakEquivalences_ulift_iff _).2
      (((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).trans
        (isIso_toKanHomotopyCategory_map_iff_of_kan _)).2
          (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hr))
  let c := (SSet.uliftFunctor.{u + 2, u + 1}).mapIso (equivalenceCorePiIso Q hQ) ≪≫ uliftPiIso _
  have h₂ : simplicialGeometricWeakEquivalences c.hom :=
    simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance
  refine weakEquivalence_of_eq ?_
    (simplicialGeometricWeakEquivalences.comp_mem _ _ h₁ h₂)
  refine Pi.hom_ext _ _ fun i ↦ ?_
  rw [Pi.lift_comp_π]
  refine Eq.symm ((Category.assoc _ _ _).trans ?_)
  have h₃ : c.hom ≫ Pi.π (fun i ↦ (SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore (Q i) : SSet.{u + 1})) i =
        (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (Pi.π Q i)) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (uliftPiIso_hom_π _ i)).trans ?_)
    refine ((SSet.uliftFunctor.{u + 2, u + 1}).map_comp _ _).symm.trans ?_
    exact congrArg _ (equivalenceCorePiIso_hom_π Q hQ i)
  refine (congrArg (_ ≫ ·) h₃).trans ?_
  refine ((SSet.uliftFunctor.{u + 2, u + 1}).map_comp _ _).symm.trans (congrArg _ ?_)
  exact (equivalenceCoreFunctor.map_comp (Pi.lift r) (Pi.π Q i)).symm.trans
    (congrArg equivalenceCoreMap (Pi.lift_comp_π _ _))

private theorem lift_comp_mapIso {H H' : SSet.{v}} {F G : ι → SSet.{v}}
    [HasProductsOfShape ι SSet.{v}]
    (f : ∀ i, H ⟶ F i) (a : ∀ i, F i ≅ G i) (h : H ⟶ H') (g : ∀ i, H' ⟶ G i)
    (hf : ∀ i, f i ≫ (a i).hom = h ≫ g i) :
    Pi.lift f ≫ (Limits.Pi.mapIso a).hom = h ≫ Pi.lift g :=
  Pi.hom_ext _ _ fun i ↦ by simp [hf]

/-- The product of a small family of ∞-topoi, as an object of `rTopSimplicial`. -/
private def productObject [Small.{u} ι] (X : ι → rTopSimplicial.{u}) : rTopSimplicial.{u} :=
  ⟨⟨∏ᶜ fun i ↦ (X i).val.1, quasicategory_pi_of_factors fun i ↦ (X i).val.2⟩,
    isInfinityTopos_pi fun i ↦ (X i).property⟩

/-- The inclusion of a factor as an arrow of `rTopSimplicial`. -/
private def productArrow [Small.{u} ι] (X : ι → rTopSimplicial.{u}) {t : ∀ i, (X i).val.1 _⦋0⦌}
    (hj : ∀ i, IsGeometricMorphism (factorInclusion t i)) (i : ι) :
    (show ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u} from X i) ⟶ productObject X :=
  (eHomEquiv SSet.{u + 2}).symm (rTopArrow (X := X i) (Y := productObject X) (hj i))

private theorem productArrow_whisker [Small.{u} ι] (X : ι → rTopSimplicial.{u})
    {t : ∀ i, (X i).val.1 _⦋0⦌} (hj : ∀ i, IsGeometricMorphism (factorInclusion t i)) (i : ι)
    (z : rTopSimplicial.{u}) :
    eHomWhiskerRight SSet.{u + 2} (productArrow X hj i)
        (show ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u} from z) ≫
      (rTopHomIso (X i) z).hom = (rTopHomIso (productObject X) z).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (geometricMorphismCoreRestriction (hj i) z.val.1) := by
  refine Eq.trans ?_ (rTopArrow_eComp_rTopHomIso (X := X i) (Y := productObject X) (hj i) z)
  refine congrArg (· ≫ _) (congrArg (fun a ↦ (λ_ _).inv ≫ a ▷ _ ≫ eComp SSet.{u + 2} _ _ _) ?_)
  exact Equiv.apply_symm_apply _ _

/-- The Homs of `rTopSimplicial` out of a product of ∞-topoi. -/
private theorem weakEquivalence_productArrow [Small.{u} ι] {X : ι → rTopSimplicial.{u}}
    {t : ∀ i, (X i).val.1 _⦋0⦌} (ht : ∀ i, IsFinal (X i).val.1 (t i))
    (hj : ∀ i, IsGeometricMorphism (factorInclusion t i)) (z : rTopSimplicial.{u}) :
    simplicialGeometricWeakEquivalences (Pi.lift fun i ↦ eHomWhiskerRight SSet.{u + 2}
      (productArrow X hj i) (show ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u} from z)) := by
  have := hasTwoOutOfThree.{u + 2}
  have := z.val.2
  have := quasicategory_geometricMorphisms (∏ᶜ fun i ↦ (X i).val.1) z.val.1
  have h := weakEquivalence_uliftCore (fun i ↦ quasicategory_geometricMorphisms (X i).val.1 z.val.1)
    _ (categoricalEquivalences_directImageRestriction_pi (fun i ↦ (X i).property) z.property ht hj)
  let a := Limits.Pi.mapIso fun i ↦ rTopHomIso (X i) z
  have ha : simplicialGeometricWeakEquivalences a.hom :=
    simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance
  have hP : simplicialGeometricWeakEquivalences (rTopHomIso (productObject X) z).hom :=
    simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance
  refine simplicialGeometricWeakEquivalences.of_postcomp _ a.hom ha ?_
  exact weakEquivalence_of_eq
    (lift_comp_mapIso _ (fun i ↦ rTopHomIso (X i) z) _ _ fun i ↦ productArrow_whisker X hj i z)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hP h)

/-- A weak equivalence to a product stays one after a change of the index set. -/
private theorem weakEquivalence_reindex {A : Type v} {ι : Type w} [HasProductsOfShape A SSet.{u}]
    [HasProductsOfShape ι SSet.{u}] (e : A ≃ ι) {H : SSet.{u}} {F : ι → SSet.{u}}
    (f : ∀ i, H ⟶ F i) (h : simplicialGeometricWeakEquivalences (Pi.lift f)) :
    simplicialGeometricWeakEquivalences (Pi.lift fun a ↦ f (e a)) := by
  have hi : simplicialGeometricWeakEquivalences (Pi.reindex e F).inv :=
    simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance
  refine weakEquivalence_of_eq ?_ (simplicialGeometricWeakEquivalences.comp_mem _ _ h hi)
  refine Pi.hom_ext _ _ fun a ↦ ?_
  rw [Pi.lift_comp_π]
  refine Eq.symm ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) (Pi.reindex_inv_π e F a)).trans (Pi.lift_comp_π _ _)

end Mapping

/-- **Small coproducts of ∞-topoi.** The ∞-category `RTop` admits small coproducts. -/
theorem admitsSmallCoproducts_rTop : AdmitsSmallCoproducts.{u} (rTop.{u} : SSet.{u + 2}) := by
  intro A _ X
  let ι : Type (u + 1) := ULift.{u + 1} (Shrink.{u} A)
  let e : A ≃ ι := (equivShrink A).trans Equiv.ulift.symm
  have : Small.{u} ι := ⟨Shrink.{u} A, ⟨Equiv.ulift⟩⟩
  let Y (i : ι) : rTopSimplicial.{u} := ⟨catInfinity.vertexEquiv.{u + 1} (X (e.symm i)).1,
    isInfinityTopos_of_mem_rTop (X (e.symm i))⟩
  choose t ht using fun i ↦ (Y i).property.connectivityAmbient.exists_isFinal
  have hj (i : ι) : IsGeometricMorphism (factorInclusion t i) :=
    ⟨_, isQuasicategoryLeftAdjoint_π (fun i ↦ (Y i).val.2) ht i,
      isLeftExact_π (fun i ↦ (Y i).property) i⟩
  obtain ⟨q, hq, hqx⟩ := exists_coproduct_simplicialNerve
    (B := rTopSimplicial.{u}) kanComplex_rTopSimplicial_hom (fun a : A ↦ productArrow Y hj (e a))
    fun z ↦ weakEquivalence_reindex e _ (weakEquivalence_productArrow ht hj z)
  have : (simplicialNerveFunctor.obj rTopSimplicial.{u}).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) _ _
      kanComplex_rTopSimplicial_hom
  refine ⟨q ≫ rTopNerveIso.{u}.hom, discreteNerve_hom_ext_of_vertices fun a ↦ ?_,
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (MorphismProperty.of_isIso _ rTopNerveIso.{u}.hom) q).2 hq⟩
  refine Eq.trans ?_ (discreteDiagram_app_zero X a).symm
  apply Subtype.ext
  apply catInfinity.vertexEquiv.{u + 1}.injective
  have h₁ := coherentNerveVertexEquiv_naturality rTopSubcategory.{u}.inclusion
    ((simplicialJoinInl _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a))
  refine h₁.trans ((congrArg rTopSubcategory.{u}.inclusion.obj (hqx a)).trans ?_)
  exact congrArg (fun b ↦ catInfinity.vertexEquiv.{u + 1} (X b).1) (e.symm_apply_apply a)

end

end HigherToposTheory
