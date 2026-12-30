module

public import HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment

/-!
# The projective structure on diagrams of simplicial sets is simplicial

For a small category `J`, the projective Kan–Quillen model structure on `J ⥤ SSet.{u}` is a
simplicial model category for the enrichment `diagramSimplicialEnrichment J` with mapping spaces
`Map(P, F)_n = Hom(P ⊗ Δ[n], F)`, using the objectwise tensors and cotensors
`diagramSimplicialTensorCotensor J`. The cotensor pullback maps are computed objectwise, where
they reduce to the Cartesian monoidal model structure on `SSet`. The argument is the one used for
the end enrichment in `HigherToposTheory.WeakExponentialLimit.Dugger`.

* `diagramSimplicialTensorCotensor_isModelCompatible_projective`
* `projective_isSimplicialModelCategory`
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra Opposite MorphismProperty
open MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

private def ssetTensorCotensorAdj (K : SSet.{u}) :
    (curriedTensor SSet.{u}).flip.obj K ⊣ (MonoidalClosed.internalHom (C := SSet.{u})).obj (op K) :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f :=
            let f' : X ⊗ K ⟶ Y := f
            curry ((β_ K X).hom ≫ f')
          invFun g :=
            let g' : X ⟶ (ihom K).obj Y := g
            (β_ X K).hom ≫ uncurry g'
          left_inv f := by
            let f' : X ⊗ K ⟶ Y := f
            change (β_ X K).hom ≫ uncurry (curry ((β_ K X).hom ≫ f')) = f'
            rw [uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
          right_inv g := by
            let g' : X ⟶ (ihom K).obj Y := g
            change curry ((β_ K X).hom ≫ (β_ X K).hom ≫ uncurry g') = g'
            rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, curry_uncurry] }
      homEquiv_naturality_left_symm f g := by
        let g' : _ ⟶ (ihom K).obj _ := g
        change (β_ _ K).hom ≫ uncurry (f ≫ g') = (f ▷ K) ≫ (β_ _ K).hom ≫ uncurry g'
        rw [uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]
      homEquiv_naturality_right f g := by
        let f' : _ ⊗ K ⟶ _ := f
        change curry ((β_ K _).hom ≫ f' ≫ g) = curry ((β_ K _).hom ≫ f') ≫ (ihom K).map g
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry, uncurry_curry, Category.assoc] }

private def ssetTensorCotensorParamAdj :
    (curriedTensor SSet.{u}).flip ⊣₂ MonoidalClosed.internalHom (C := SSet.{u}) :=
  ParametrizedAdjunction.mk' ssetTensorCotensorAdj fun {K₁ K₂} k X Y f ↦ by
    let f' : X ⊗ K₂ ⟶ Y := f
    change curry ((β_ K₁ X).hom ≫ (X ◁ k) ≫ f') =
      curry ((β_ K₂ X).hom ≫ f') ≫ (MonoidalClosed.pre k).app Y
    apply uncurry_injective
    rw [uncurry_curry, uncurry_pre_app, uncurry_curry,
      BraidedCategory.braiding_naturality_left_assoc]

private theorem ssetCotensor_pullback_fibration
    {K L X Y : SSet.{u}} (j : K ⟶ L) [Mono j] (p : X ⟶ Y)
    (Q : (MonoidalClosed.internalHom (C := SSet.{u})).PullbackObjObj j p)
    (hp : fibrations SSet.{u} p) :
    fibrations SSet.{u} Q.π ∧
      ((anodyneExtensions j ∨ weakEquivalences SSet.{u} p) →
        trivialFibrations SSet.{u} Q.π) := by
  have hcj : Cofibration j := (modelCategoryQuillen.cofibration_iff j).2 inferInstance
  constructor
  · rw [← trivialCofibrations_rlp]
    intro A B i hi
    let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
    have hci : Cofibration i := (cofibration_iff i).2 hi.1
    have hwi : WeakEquivalence i := (weakEquivalence_iff i).2 hi.2
    have hP := (kanQuillen_cartesian_pushoutProduct P hci hcj).2 (Or.inl hwi)
    exact (ssetTensorCotensorParamAdj.hasLiftingProperty_iff P.flip Q).1
      (hasLiftingProperty_of_wfs (W₁ := trivialCofibrations SSet.{u}) _ _ hP hp)
  · intro hw
    rw [← cofibrations_rlp]
    intro A B i hi
    let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
    have hci : Cofibration i := (cofibration_iff i).2 hi
    have hP := kanQuillen_cartesian_pushoutProduct P hci hcj
    apply (ssetTensorCotensorParamAdj.hasLiftingProperty_iff P.flip Q).1
    rcases hw with hj | hwp
    · have hwj : WeakEquivalence j := (weakEquivalence_iff j).2
        ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 hj).2
      exact hasLiftingProperty_of_wfs (W₁ := trivialCofibrations SSet.{u}) _ _
        (hP.2 (Or.inr hwj)) hp
    · exact hasLiftingProperty_of_wfs (W₂ := trivialFibrations SSet.{u}) _ _
        ((cofibration_iff _).1 hP.1) ⟨hp, hwp⟩

variable (J : Type u) [SmallCategory J]

private def evaluateCotensorPullback {K L : SSet.{u}} {X Y : J ⥤ SSet.{u}}
    (j : K ⟶ L) (p : X ⟶ Y)
    (Q : (diagramCotensorBifunctor J).PullbackObjObj j p) (x : J) :
    (MonoidalClosed.internalHom (C := SSet.{u})).PullbackObjObj j (p.app x) where
  pt := Q.pt.obj x
  fst := Q.fst.app x
  snd := Q.snd.app x
  isPullback := Q.isPullback.map ((evaluation J SSet.{u}).obj x)
  π := Q.π.app x
  π_fst := NatTrans.congr_app Q.π_fst x
  π_snd := NatTrans.congr_app Q.π_snd x

attribute [local instance] diagramSimplicialEnrichment in
/-- The objectwise tensors and cotensors are compatible with the projective Kan–Quillen model
structure on `J ⥤ SSet.{u}`. -/
theorem diagramSimplicialTensorCotensor_isModelCompatible_projective :
    (diagramSimplicialTensorCotensor J).IsModelCompatible := by
  let T := diagramSimplicialTensorCotensor J
  have hcot : ∀ ⦃K L : SSet.{u}⦄ ⦃X Y : J ⥤ SSet.{u}⦄ (j : K ⟶ L) [Mono j] (p : X ⟶ Y),
      fibrations (J ⥤ SSet.{u}) p →
      fibrations (J ⥤ SSet.{u}) (T.cotensorComparison j p) ∧
        ((anodyneExtensions j ∨ weakEquivalences (J ⥤ SSet.{u}) p) →
          trivialFibrations (J ⥤ SSet.{u}) (T.cotensorComparison j p)) := by
    intro K L X Y j _ p hp
    let Q := Functor.PullbackObjObj.ofHasPullback T.cotensor j p
    have hpx (x : J) : fibrations SSet.{u} (p.app x) := by
      rw [projectiveKanQuillenModelCategory_fibrations] at hp
      exact hp x
    have hx (x : J) := ssetCotensor_pullback_fibration j (p.app x)
      (evaluateCotensorPullback J j p Q x) (hpx x)
    constructor
    · rw [projectiveKanQuillenModelCategory_fibrations]
      exact fun x ↦ (hx x).1
    · intro hw
      refine ⟨?_, ?_⟩
      · rw [projectiveKanQuillenModelCategory_fibrations]
        exact fun x ↦ (hx x).1
      · rw [projectiveKanQuillenModelCategory_weakEquivalences]
        intro x
        apply ((hx x).2 _).2
        rcases hw with hj | hwp
        · exact Or.inl hj
        · rw [projectiveKanQuillenModelCategory_weakEquivalences] at hwp
          exact Or.inr (hwp x)
  have hppc : T.PushoutProductCofibration := by
    intro A B K L i j hi hj
    rw [cofibration_iff, ← trivialFibrations_llp]
    intro X Y p hp
    apply (T.hasLiftingProperty_cotensorComparison i j p).2
    have hq := (hcot j p hp.1).2 (Or.inr hp.2)
    exact hasLiftingProperty_of_wfs (W₂ := trivialFibrations (J ⥤ SSet.{u})) _ _
      ((cofibration_iff i).1 hi) hq
  refine ⟨hppc, ?_⟩
  intro A B K L i j hi hj hw
  rw [← fibrations_llp]
  intro X Y p hp
  apply (T.hasLiftingProperty_cotensorComparison i j p).2
  have hq := hcot j p hp
  rcases hw with hwi | hwj
  · exact hasLiftingProperty_of_wfs (W₁ := trivialCofibrations (J ⥤ SSet.{u})) _ _
      ⟨(cofibration_iff i).1 hi, (weakEquivalence_iff i).1 hwi⟩ hq.1
  · exact hasLiftingProperty_of_wfs (W₂ := trivialFibrations (J ⥤ SSet.{u})) _ _
      ((cofibration_iff i).1 hi) (hq.2 (Or.inl hwj))


attribute [local instance] diagramSimplicialEnrichment in
/-- The projective Kan–Quillen model category `J ⥤ SSet.{u}` is a simplicial model category for
`diagramSimplicialEnrichment J`. -/
theorem projective_isSimplicialModelCategory :
    IsSimplicialModelCategory.{u} (J ⥤ SSet.{u}) :=
  ⟨diagramSimplicialTensorCotensor J, diagramSimplicialTensorCotensor_isModelCompatible_projective J⟩

end

end HigherToposTheory.LocalModelStructure
