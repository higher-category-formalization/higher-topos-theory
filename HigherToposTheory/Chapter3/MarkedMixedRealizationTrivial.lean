module

public import HigherToposTheory.Chapter3.MarkedMixedRealizationExternal
public import HigherToposTheory.Chapter3.MarkedMixedRealizationReedy
public import HigherToposTheory.Chapter3.AbsoluteMarkedPushoutProducts
public import HigherToposTheory.Chapter3.SharpGeometricEquivalences
public import Mathlib.AlgebraicTopology.ModelCategory.Basic

public section

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSSet

open LeanFormalizations.CompleteSegalSpaces

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {P : SSet.{u} ⥤ MarkedSSet.{u}} {Q : MarkedSSet.{u} ⥤ SSet.{u}} (adj : P ⊣ Q)

private abbrev realization := mixedMarkedRealization (stdSimplex ⋙ P)

private abbrev realizedExternalProduct : SSet.{u} ⥤ SSet.{u} ⥤ MarkedSSet.{u} :=
  simplicialSpaceExternalProduct ⋙ (Functor.whiskeringRight _ _ _).obj (realization (P := P))

private abbrev markedExternalTensor : SSet.{u} ⥤ SSet.{u} ⥤ MarkedSSet.{u} :=
  P ⋙ curriedTensor MarkedSSet ⋙ (Functor.whiskeringLeft _ _ _).obj sharp

private def realizedExternalProductIso :
    realizedExternalProduct (P := P) ≅ markedExternalTensor (P := P) :=
  NatIso.ofComponents (fun K ↦ NatIso.ofComponents (fun A ↦ mixedMarkedRealizationBoxIso adj K A)
    (by
      intro A B a
      have h := mixedMarkedRealizationBoxIso_naturality adj (𝟙 K) a
      have h₁ : (simplicialSpaceExternalProduct.map (𝟙 K)).app A = 𝟙 _ := by
        exact NatTrans.congr_app (CategoryTheory.Functor.map_id simplicialSpaceExternalProduct K) A
      have h₂ : P.map (𝟙 K) ⊗ₘ sharp.map a = P.obj K ◁ sharp.map a := by
        rw [P.map_id, id_tensorHom]
      rw [h₁, Category.id_comp, h₂] at h
      exact h)) (by
        intro K L k
        apply NatTrans.ext
        funext A
        have h := mixedMarkedRealizationBoxIso_naturality adj k (𝟙 A)
        have h₁ : (simplicialSpaceExternalProduct.obj L).map (𝟙 A) = 𝟙 _ :=
          (simplicialSpaceExternalProduct.obj L).map_id A
        have h₂ : P.map k ⊗ₘ sharp.map (𝟙 A) = P.map k ▷ sharp.obj A := by
          rw [sharp.map_id, tensorHom_id]
        rw [h₁, Category.comp_id, h₂] at h
        exact h)

private def realizedExternalProductPushoutComparison {K L A B : SSet.{u}} (k : K ⟶ L) (a : A ⟶ B) :
    (realizedExternalProduct (P := P)).PushoutObjObj k a := by
  let f := realization (P := P)
  let : f.IsLeftAdjoint := (mixedMarkedRealizationAdjunction (stdSimplex ⋙ P)).isLeftAdjoint
  let t := Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct k a
  exact {
    pt := f.obj t.pt
    inl := f.map t.inl
    inr := f.map t.inr
    isPushout := t.isPushout.map f
    ι := f.map t.ι
    inl_ι := by rw [← f.map_comp, t.inl_ι]; rfl
    inr_ι := by rw [← f.map_comp, t.inr_ι]; rfl }

private def realizedMarkedPushoutComparison {K L A B : SSet.{u}} (k : K ⟶ L) (a : A ⟶ B) :
    (curriedTensor MarkedSSet).PushoutObjObj (P.map k) (sharp.map a) := by
  let s := (realizedExternalProductPushoutComparison (P := P) k a).ofNatIso (realizedExternalProductIso adj)
  exact {
    pt := s.pt
    inl := s.inl
    inr := s.inr
    isPushout := s.isPushout
    ι := s.ι
    inl_ι := s.inl_ι
    inr_ι := s.inr_ι }

private theorem lift_realizedExternalProduct {K L A B : SSet.{u}} (k : K ⟶ L) (a : A ⟶ B)
    {X Y : MarkedSSet.{u}} {p : X ⟶ Y}
    (hp : HasLiftingProperty (realizedMarkedPushoutComparison adj k a).ι p) :
    HasLiftingProperty
      ((realization (P := P)).map (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct k a).ι) p := by
  let t := realizedMarkedPushoutComparison adj k a
  let e := mixedMarkedRealizationBoxIso adj L B
  let u := (realization (P := P)).map
    (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct k a).ι
  have h : t.ι = u ≫ e.hom := rfl
  let E : Arrow.mk u ≅ Arrow.mk t.ι := Arrow.isoMk (Iso.refl _) e (by
    change 𝟙 _ ≫ t.ι = u ≫ e.hom
    rw [Category.id_comp, h])
  exact (HasLiftingProperty.iff_of_arrow_iso_left E p).2 hp

private theorem hasLiftingProperty_realizedExternalProduct (adj : P ⊣ Q) {K L A B : SSet.{u}}
    {k : K ⟶ L} {a : A ⟶ B} (hk : cofibrations (P.map k)) (ha : SSet.anodyneExtensions a)
    {X Y : MarkedSSet.{u}} {p : X ⟶ Y} (hp : (absoluteCartesianEquivalences ⊓ cofibrations).rlp p) :
    HasLiftingProperty
      ((realization (P := P)).map (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct k a).ι) p := by
  let t := realizedMarkedPushoutComparison adj k a
  have ha' := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences a).1 ha
  have hc : cofibrations (sharp.map a) := ha'.1
  have hw := absoluteCartesianEquivalences_sharpMap_of_geometricWeakEquivalence ha'.2
  obtain ⟨hc', hw'⟩ := absoluteCartesian_pushoutProduct t hk hc
  exact lift_realizedExternalProduct adj k a (hp t.ι ⟨hw' (Or.inr hw), hc'⟩)

/-- The mixed realization sends rowwise monomorphisms to marked
cofibrations. Boundary inclusion is tested using the actual weight. -/
theorem mixedMarkedRealization_cofibration [ModelCategory MarkedSSet.{u}] (adj : P ⊣ Q)
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hP : ∀ n : ℕ, cofibrations (P.map (SSet.boundary n).ι))
    {X Y : SimplicialObject SSet.{u}} {i : X ⟶ Y}
    (hi : ∀ n : ℕ, Mono (i.app (op ⦋n⦌))) :
    Cofibration ((mixedMarkedRealization (stdSimplex ⋙ P)).map i) := by
  apply (cofibration_iff _).2
  rw [← HomotopicalAlgebra.trivialFibrations_llp]
  intro R T p hp
  let e := mixedMarkedRealizationAdjunction (stdSimplex ⋙ P)
  let r := (mixedMarkedMatching (stdSimplex ⋙ P)).map p
  apply (e.hasLiftingProperty_iff i p).2
  apply hasLiftingProperty_of_relativeLatching_relativeMatching hi
  intro n
  let a := (relativeLatchingDomain i n).ι
  let k := (SSet.boundary n).ι
  let t := realizedMarkedPushoutComparison adj k a
  have ha : cofibrations (sharp.map a) := inferInstanceAs (Mono a)
  have hc : HomotopicalAlgebra.cofibrations MarkedSSet.{u} t.ι :=
    hC.symm ▸ (absoluteCartesian_pushoutProduct t (hP n) ha).1
  have hl : (trivialFibrations MarkedSSet.{u}).llp t.ι := by
    rw [HomotopicalAlgebra.trivialFibrations_llp]
    exact hc
  have hl' := lift_realizedExternalProduct adj k a (hl p hp)
  have h := (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct k a r).2
    ((e.hasLiftingProperty_iff _ p).1 hl')
  exact (HasLiftingProperty.iff_of_arrow_iso_right a (relativeHorizontalRestrictionBoundaryArrowIso r n)).1 h

/-- The mixed realization sends rowwise Kan-anodyne maps to absolute
Cartesian-equivalent marked cofibrations. The weight is tested on the
actual standard boundary inclusions. -/
theorem mixedMarkedRealization_trivialCofibration [ModelCategory MarkedSSet.{u}]
    (adj : P ⊣ Q)
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences.{u})
    (hP : ∀ n : ℕ, cofibrations (P.map (SSet.boundary n).ι))
    {X Y : SimplicialObject SSet.{u}} {i : X ⟶ Y}
    (hi : ∀ n : ℕ, SSet.anodyneExtensions (i.app (op ⦋n⦌))) :
    trivialCofibrations MarkedSSet.{u} ((mixedMarkedRealization (stdSimplex ⋙ P)).map i) := by
  rw [← HomotopicalAlgebra.fibrations_llp]
  intro R T p hp
  have hF : (absoluteCartesianEquivalences ⊓ cofibrations).rlp p := by
    intro D E f hf
    have hf' : trivialCofibrations MarkedSSet.{u} f := by
      rw [trivialCofibrations, hC, hW]
      exact ⟨hf.2, hf.1⟩
    have hl : (fibrations MarkedSSet.{u}).llp f := by
      rw [HomotopicalAlgebra.fibrations_llp]
      exact hf'
    exact hl p hp
  let e := mixedMarkedRealizationAdjunction (stdSimplex ⋙ P)
  let r := (mixedMarkedMatching (stdSimplex ⋙ P)).map p
  apply (e.hasLiftingProperty_iff i p).2
  have hr : IsReedyFibration r := by
    apply (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp r).2
    intro U V f hf
    obtain ⟨⟨n, m, j⟩⟩ := hf
    exact (e.hasLiftingProperty_iff _ p).1
      (hasLiftingProperty_realizedExternalProduct adj (hP n) (SSet.anodyneExtensions.horn_ι j) hF)
  apply hasLiftingProperty_of_anodyneExtensions_relativeMatching hi
  intro n
  let : Fibration (relativeMatchingMap r n) := hr n
  rw [SSet.anodyneExtensions_eq_llp_rlp, MorphismProperty.rlp_llp_rlp]
  exact (SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance

end

end HigherToposTheory.MarkedSSet
