module

public import HigherToposTheory.Chapter1.EnrichedDiagramHomGraded
public import HigherToposTheory.Chapter4.StrictEnrichedConeNerve
public import HigherToposTheory.Chapter4.OriginalThinConeFibrantLimit
public import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
public import HigherToposTheory.Chapter4.CanonicalConicalNativeLimitComparison
import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
import all HigherToposTheory.Chapter4.OriginalThinYonedaCylinderComparison
import all HigherToposTheory.Chapter4.StrictEnrichedConeNerve
import all HigherToposTheory.Chapter4.OriginalThinConeFibrantLimit
import all HigherToposTheory.Chapter4.OriginalThinConeHomTest
import all HigherToposTheory.Chapter4.OriginalThinConeEvaluation
import all HigherToposTheory.Chapter4.OriginalThinYonedaCone
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter5.CoherentNervePostcomposition
import all HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import all HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeModelHom
import all HigherToposTheory.Chapter4.OriginalConeReplay.ReplacementHomData
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativePresheafEvaluation
import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralPairTransfer
import all HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import all HigherToposTheory.Chapter4.StrictEnrichedCoconeHomPresheaf
import all HigherToposTheory.Chapter4.OriginalThinConeHomReplacement
import all HigherToposTheory.Chapter4.NativeInjectiveLimit
import all HigherToposTheory.Chapter1.EnrichedNaturalTransformations
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalReplacementSupport
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralEvaluationEquivalences
import all HigherToposTheory.Chapter4.OriginalConeReplay.GeometricPrecomposition
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping
import all HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import all HigherToposTheory.Chapter4.FatOvercategory
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter2.CartesianMappingFibers
import all LeanFormalizations.Quasicategories.RepresentableLimitCones
import all LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence
import all HigherToposTheory.Chapter5.ArrowLimits
import all HigherToposTheory.Chapter4.LeftKanExtensionAtObject
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import all LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

/-!
# Recognition of original strict enriched cones

The nerve criterion in [HTT 4.2.4.1 (2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=275)
gives the mapping-space test
of 4.2.4.3 in the opposite variance. The native test on the evaluated
injective replacement is HTT 4.2.4.1 (1).
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.StrictSimplicialDiagrams
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.EnrichedOver (constant)
open CartesianMonoidalCategory (fst snd lift toUnit)
open scoped Simplicial CategoryTheory.Prod

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

universe u

local instance (priority := 2000) :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (priority := 2000) :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance : ModelCategory SSet.{u} := HigherToposTheory.kanQuillenModelCategory

namespace HigherToposTheory.EnrichedFunctorCategory

variable {J : Type u} [EnrichedCategory SSet.{u} J]
  {A : Type (u + 1)} [Category.{u} A] [EnrichedOrdinaryCategory SSet.{u} A]

private theorem constant_commutes_iff (X Y : A) {T : SSet.{u}}
    (p q : T ⟶ (X ⟶[SSet.{u}] Y)) (i j : J) :
    Commutes ((constant SSet.{u} J X).map i j) ((constant SSet.{u} J Y).map i j) p q ↔
      fst T (i ⟶[SSet.{u}] j) ≫ p = fst T (i ⟶[SSet.{u}] j) ≫ q := by
  have hleft : (β_ T (i ⟶[SSet.{u}] j)).hom ≫
      compose ((constant SSet.{u} J X).map i j) q = fst T (i ⟶[SSet.{u}] j) ≫ q := by
    change (β_ T (i ⟶[SSet.{u}] j)).hom ≫
      ((toUnit _ ≫ eHomEquiv SSet.{u} (𝟙 X)) ⊗ₘ q) ≫ eComp SSet.{u} X X Y = _
    rw [eHomEquiv_id]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} X Y) d)
      (q.app d z.1)
  have hright : compose p ((constant SSet.{u} J Y).map i j) =
      fst T (i ⟶[SSet.{u}] j) ≫ p := by
    change (p ⊗ₘ (toUnit _ ≫ eHomEquiv SSet.{u} (𝟙 Y))) ≫ eComp SSet.{u} X Y Y = _
    rw [eHomEquiv_id]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} X Y) d)
      (p.app d z.1)
  rw [Commutes, hleft, hright, eq_comm]

private def indexComponent (i j : J) : Prop :=
  Nonempty (𝟙_ SSet.{u} ⟶ (i ⟶[SSet.{u}] j))

private abbrev indexComponents (J : Type u) [EnrichedCategory SSet.{u} J] :=
  Quotient (Relation.EqvGen.setoid (indexComponent (J := J)))

private theorem constantHom_family (X Y : A) {T : SSet.{u}}
    (p : GradedNatTrans ((Center.ofBraided SSet.{u}).obj T) (of (constant SSet.{u} J
        X)).toEnrichedFunctor (of (constant SSet.{u} J Y)).toEnrichedFunctor) :
    ∀ i j : J, Relation.EqvGen indexComponent i j → p.app i = p.app j := by
  intro i j h
  induction h with
  | rel i j h =>
    obtain ⟨a⟩ := h
    have hp := (constant_commutes_iff X Y (p.app i) (p.app j) i j).1 (p.naturality i j)
    have he := congrArg (fun m ↦ lift (𝟙 T) (toUnit T ≫ a) ≫ m) hp
    simpa only [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp] using he
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- A Hom between two constant enriched diagrams is Kan when the coefficient
Hom is Kan. A horn is filled once for each connected component of the index. -/
private theorem diagonalHom_kan (X Y : A) (h : (X ⟶[SSet.{u}] Y).KanComplex) :
    (diagramEnrichedHom (of (constant SSet.{u} J X)).toEnrichedFunctor (of (constant SSet.{u} J
        Y)).toEnrichedFunctor).KanComplex := by
  classical
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  let P := of (constant SSet.{u} J X)
  let Q := of (constant SSet.{u} J Y)
  let p : GradedNatTrans ((Center.ofBraided SSet.{u}).obj _) P.toEnrichedFunctor
      Q.toEnrichedFunctor :=
    ⟨fun j ↦ f ≫ diagramEnrichedHomProjection P.toEnrichedFunctor Q.toEnrichedFunctor j, fun j k ↦
      Commutes.pre_vertical (show Commutes _ _ _ _ from (diagramHomGraded P.toEnrichedFunctor
          Q.toEnrichedFunctor).naturality j k) f⟩
  let v : ∀ _ : indexComponents J, (Λ[n + 1, i].toSSet) ⟶ (X ⟶[SSet.{u}] Y) :=
    Quotient.lift (s := Relation.EqvGen.setoid indexComponent) p.app (constantHom_family X Y p)
  choose g hg using fun a ↦ (kanComplex_iff_hornFilling _).1 h n i (v a)
  let q : GradedNatTrans ((Center.ofBraided SSet.{u}).obj (Δ[n + 1] : SSet.{u}))
      P.toEnrichedFunctor Q.toEnrichedFunctor := {
    app := fun j ↦ g (Quotient.mk _ j)
    naturality := fun j k ↦ by
      apply (constant_commutes_iff X Y _ _ j k).2
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro z
      have a : 𝟙_ SSet.{u} ⟶ (j ⟶[SSet.{u}] k) :=
        SSet.const (((j ⟶[SSet.{u}] k).map (SimplexCategory.const ⦋0⦌ d.unop 0).op) z.2)
      have he : (Quotient.mk _ j : indexComponents J) = Quotient.mk _ k :=
        Quotient.sound (.rel j k ⟨a⟩)
      rw [he] }
  refine ⟨(diagramEnrichedHomEquiv _ _ _).symm q, diagramEnrichedHom_ext fun j ↦ ?_⟩
  rw [Category.assoc, diagramEnrichedHomEquiv_symm_projection]
  exact hg (Quotient.mk _ j)

end HigherToposTheory.EnrichedFunctorCategory

namespace HigherToposTheory

section LimitMappingSpace

universe v
open CartesianMonoidalCategory (lift_fst_assoc lift_snd_assoc)

local notation "H" => toKanHomotopyCategory
local notation "RM" => LeanFormalizations.Quasicategories.rightMappingSpace

private abbrev fatSourceProbes {A X : SSet.{v}} (p : A ⟶ X) (x : X _⦋0⦌) (B : SSet.{v}) :=
  { f : fatJoin B A ⟶ X // fatJoinInl B A ≫ f = SSet.const x ∧ fatJoinInr B A ≫ f = p }

private def fatSourceEquiv {A X : SSet.{v}} (p : A ⟶ X) (x : X _⦋0⦌) (B : SSet.{v}) :
    (B ⟶ fatOvercategoryFiber p (SSet.const x)) ≃ fatSourceProbes p x B where
  toFun f :=
    ⟨(fatOvercategoryHomEquiv p B (f ≫ pullback.fst _ _)).val, by
      rw [← fatOvercategoryProjection_homEquiv, Category.assoc, pullback.condition, ← Category.assoc]
      exact SSet.comp_const _ _, (fatOvercategoryHomEquiv p B _).property⟩
  invFun f := pullback.lift ((fatOvercategoryHomEquiv p B).symm ⟨f.val, f.property.2⟩)
    (SSet.stdSimplex.isTerminalObj₀.from B) (by
      rw [fatOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, SSet.comp_const]
      exact f.property.1)
  left_inv f := pullback.hom_ext (by rw [pullback.lift_fst, Equiv.symm_apply_apply])
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  right_inv f := by
    apply Subtype.ext
    dsimp only
    rw [pullback.lift_fst, Equiv.apply_symm_apply]

private theorem fatSourceEquiv_naturality {A X B D : SSet.{v}} (p : A ⟶ X) (x : X _⦋0⦌)
    (i : B ⟶ D) (f : D ⟶ fatOvercategoryFiber p (SSet.const x)) :
    (fatSourceEquiv p x B (i ≫ f)).val =
      fatJoin.map i (𝟙 A) ≫ (fatSourceEquiv p x D f).val := by
  simp only [fatSourceEquiv, Equiv.coe_fn_mk]
  rw [Category.assoc, fatOvercategoryHomEquiv_naturality]

private def fatSourceRestrict {A B X : SSet.{v}} (p : B ⟶ X) (x : X _⦋0⦌) (i : A ⟶ B) :
    fatOvercategoryFiber p (SSet.const x) ⟶ fatOvercategoryFiber (i ≫ p) (SSet.const x) :=
  let F := fatOvercategoryFiber p (SSet.const x)
  let f := fatSourceEquiv p x F (𝟙 F)
  (fatSourceEquiv (i ≫ p) x F).symm
    ⟨fatJoin.map (𝟙 F) i ≫ f.val, by
      rw [fatJoin.inl_map_assoc, Category.id_comp, f.property.1],
      by rw [fatJoin.inr_map_assoc, f.property.2]⟩

private theorem fatSourceRestrict_probe {A B X D : SSet.{v}} (p : B ⟶ X)
    (x : X _⦋0⦌) (i : A ⟶ B) (f : D ⟶ fatOvercategoryFiber p (SSet.const x)) :
    (fatSourceEquiv (i ≫ p) x D (f ≫ fatSourceRestrict p x i)).val =
      fatJoin.map (𝟙 D) i ≫ (fatSourceEquiv p x D f).val := by
  rw [fatSourceEquiv_naturality, fatSourceRestrict, Equiv.apply_symm_apply, ← Category.assoc,
    ← fatJoin.map_comp, Category.comp_id, Category.id_comp]
  conv_rhs => rw [← Category.comp_id f, fatSourceEquiv_naturality]
  rw [← Category.assoc, ← fatJoin.map_comp, Category.id_comp, Category.comp_id]

private theorem fatSourceRestrict_comparison {A B X : SSet.{v}} (p : B ⟶ X)
    (x : X _⦋0⦌) (i : A ⟶ B) :
    fatOvercategoryFiberComparison p (SSet.const x) ≫ fatSourceRestrict p x i =
      simplicialOvercategoryFiberRestrict i rfl (SSet.const x) ≫
        fatOvercategoryFiberComparison (i ≫ p) (SSet.const x) := by
  apply (fatSourceEquiv (i ≫ p) x _).injective
  apply Subtype.ext
  rw [fatSourceRestrict_probe]
  simp only [fatSourceEquiv, Equiv.coe_fn_mk]
  simp only [Category.assoc, fatOvercategoryFiberComparison_fst, fatOvercategoryHomEquiv_comparison]
  rw [← Category.assoc (simplicialOvercategoryFiberRestrict i rfl (SSet.const x)),
    simplicialOvercategoryFiberRestrict_fst, ← Category.assoc, fatOvercategoryHomEquiv_comparison,
    simplicialOvercategoryHomEquiv_restrict, Category.assoc, fatJoinComparison_naturality_assoc]

private abbrev constantDiagram {K X : SSet.{v}} :
    X ⟶ functorSimplicialSet K X := curry (snd K X)

private def productFatJoin (K B A D : SSet.{v}) (a : K ⊗ A ⟶ D) :
    K ⊗ fatJoin B A ⟶ fatJoin B D :=
  uncurry (fatJoin.desc
    (curry (snd K B ≫ fatJoinInl B D))
    (curry (lift (lift (snd K ((B ⊗ A) ⊗ Δ[1]) ≫ fst (B ⊗ A) Δ[1] ≫ fst B A)
      (lift (fst K _) (snd K _ ≫ fst (B ⊗ A) Δ[1] ≫ snd B A) ≫ a))
      (snd K _ ≫ snd (B ⊗ A) Δ[1]) ≫ fatJoinCylinder B D))
    (curry (a ≫ fatJoinInr B D))
    (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
      have h : (K ◁ (SSet.ι₀ : B ⊗ A ⟶ (B ⊗ A) ⊗ Δ[1])) ≫
          lift (lift (snd K _ ≫ fst (B ⊗ A) Δ[1] ≫ fst B A)
            (lift (fst K _) (snd K _ ≫ fst (B ⊗ A) Δ[1] ≫ snd B A) ≫ a))
            (snd K _ ≫ snd (B ⊗ A) Δ[1]) =
          lift (snd K (B ⊗ A) ≫ fst B A)
              (lift (fst K _) (snd K _ ≫ snd B A) ≫ a) ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · apply CartesianMonoidalCategory.hom_ext <;> rfl
        · rfl
      rw [← Category.assoc, h, Category.assoc, ι₀_fatJoinCylinder, lift_fst_assoc]
      rfl)
    (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
      have h : (K ◁ (SSet.ι₁ : B ⊗ A ⟶ (B ⊗ A) ⊗ Δ[1])) ≫
          lift (lift (snd K _ ≫ fst (B ⊗ A) Δ[1] ≫ fst B A)
            (lift (fst K _) (snd K _ ≫ fst (B ⊗ A) Δ[1] ≫ snd B A) ≫ a))
            (snd K _ ≫ snd (B ⊗ A) Δ[1]) =
          lift (snd K (B ⊗ A) ≫ fst B A)
              (lift (fst K _) (snd K _ ≫ snd B A) ≫ a) ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · apply CartesianMonoidalCategory.hom_ext <;> rfl
        · rfl
      rw [← Category.assoc, h, Category.assoc, ι₁_fatJoinCylinder, lift_snd_assoc]
      rfl))


@[reassoc]
private theorem productFatJoin_inl {K B A D : SSet.{v}} (a : K ⊗ A ⟶ D) :
    K ◁ fatJoinInl B A ≫ productFatJoin K B A D a = snd K B ≫ fatJoinInl B D := by
  rw [productFatJoin, ← uncurry_natural_left, fatJoin.inl_desc, uncurry_curry]

@[reassoc]
private theorem productFatJoin_inr {K B A D : SSet.{v}} (a : K ⊗ A ⟶ D) :
    K ◁ fatJoinInr B A ≫ productFatJoin K B A D a = a ≫ fatJoinInr B D := by
  rw [productFatJoin, ← uncurry_natural_left, fatJoin.inr_desc, uncurry_curry]

private abbrev productProbeCylinder {K B A D : SSet.{v}} (a : K ⊗ A ⟶ D) :
    K ⊗ ((B ⊗ A) ⊗ Δ[1]) ⟶ (B ⊗ D) ⊗ Δ[1] :=
  lift (lift (snd K _ ≫ fst (B ⊗ A) Δ[1] ≫ fst B A)
      (lift (fst K _) (snd K _ ≫ fst (B ⊗ A) Δ[1] ≫ snd B A) ≫ a))
    (snd K _ ≫ snd (B ⊗ A) Δ[1])

@[reassoc]
private theorem productFatJoin_cylinder {K B A D : SSet.{v}} (a : K ⊗ A ⟶ D) :
    K ◁ fatJoinCylinder B A ≫ productFatJoin K B A D a =
      productProbeCylinder a ≫ fatJoinCylinder B D := by
  rw [productFatJoin, ← uncurry_natural_left, fatJoin.cylinder_desc, uncurry_curry]

@[reassoc]
private theorem productFatJoin_naturality {K A A' B B' D : SSet.{v}}
    (f : B' ⟶ B) (g : A' ⟶ A) (a : K ⊗ A ⟶ D) :
    K ◁ fatJoin.map f g ≫ productFatJoin K B A D a =
      productFatJoin K B' A' D (K ◁ g ≫ a) ≫ fatJoin.map f (𝟙 D) := by
  apply curry_injective
  rw [curry_natural_left, curry_natural_right]
  apply fatJoin.hom_ext
  · rw [fatJoin.inl_map_assoc, ← curry_natural_right, ← curry_natural_left,
      ← curry_natural_left, ← curry_natural_left]
    congr 1
    rw [productFatJoin_inl, productFatJoin_inl_assoc, fatJoin.inl_map]
    rfl
  · rw [fatJoin.cylinder_map_assoc, ← curry_natural_right, ← curry_natural_left,
      ← curry_natural_left, ← curry_natural_left]
    congr 1
    rw [productFatJoin_cylinder, productFatJoin_cylinder_assoc, fatJoin.cylinder_map]
    rfl
  · rw [fatJoin.inr_map_assoc, ← curry_natural_right, ← curry_natural_left,
      ← curry_natural_left, ← curry_natural_left]
    congr 1
    rw [productFatJoin_inr, productFatJoin_inr_assoc, fatJoin.inr_map, Category.id_comp, Category.assoc]

private theorem constant_curry {K X B : SSet.{v}} (x : X _⦋0⦌) :
    curry (SSet.const x : K ⊗ B ⟶ X) =
      (SSet.const ((constantDiagram (K := K)).app _ x) : B ⟶ functorSimplicialSet K X) := by
  rw [← SSet.const_comp x (constantDiagram (K := K) (X := X))]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
  rfl

private def fatSourceEvaluate {K A D X : SSet.{v}} (a : K ⊗ A ⟶ D) (p : D ⟶ X)
    (x : X _⦋0⦌) :
    fatOvercategoryFiber p (SSet.const x) ⟶
      fatOvercategoryFiber (curry (a ≫ p)) (SSet.const ((constantDiagram (K := K)).app _ x)) :=
  let B := fatOvercategoryFiber p (SSet.const x)
  let f := fatSourceEquiv p x B (𝟙 B)
  (fatSourceEquiv (curry (a ≫ p)) ((constantDiagram (K := K)).app _ x) B).symm
    ⟨curry (productFatJoin K B A D a ≫ f.val),
      by rw [← curry_natural_left, productFatJoin_inl_assoc, f.property.1, SSet.comp_const, constant_curry],
      by rw [← curry_natural_left, productFatJoin_inr_assoc, f.property.2]⟩

private theorem fatSourceEvaluate_probe {K A D X B : SSet.{v}} (a : K ⊗ A ⟶ D)
    (p : D ⟶ X) (x : X _⦋0⦌) (f : B ⟶ fatOvercategoryFiber p (SSet.const x)) :
    (fatSourceEquiv _ _ B (f ≫ fatSourceEvaluate a p x)).val =
      curry (productFatJoin K B A D a ≫ (fatSourceEquiv p x B f).val) := by
  rw [fatSourceEquiv_naturality, fatSourceEvaluate, Equiv.apply_symm_apply, ← curry_natural_left,
    productFatJoin_naturality_assoc]
  simp only [whiskerLeft_id, Category.id_comp]
  conv_rhs => rw [← Category.comp_id f, fatSourceEquiv_naturality]

@[reassoc]
private theorem productFatJoin_postcomp {K A B D D' : SSet.{v}}
    (a : K ⊗ A ⟶ D') (j : D' ⟶ D) :
    productFatJoin K B A D (a ≫ j) =
      productFatJoin K B A D' a ≫ fatJoin.map (𝟙 B) j := by
  apply curry_injective
  rw [curry_natural_right]
  apply fatJoin.hom_ext
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_natural_right, uncurry_curry,
      productFatJoin_inl, productFatJoin_inl_assoc, fatJoin.inl_map, Category.id_comp]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_natural_right, uncurry_curry,
      productFatJoin_cylinder, productFatJoin_cylinder_assoc, fatJoin.cylinder_map]
    rfl
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_natural_right, uncurry_curry,
      productFatJoin_inr, productFatJoin_inr_assoc, fatJoin.inr_map, Category.assoc]

private theorem fatSourceEquiv_transport {A X B : SSet.{v}} {p q : A ⟶ X} (h : p = q)
    (x : X _⦋0⦌) (f : B ⟶ fatOvercategoryFiber p (SSet.const x)) :
    (fatSourceEquiv q x B (f ≫
      eqToHom (congrArg (fun f ↦ fatOvercategoryFiber f (SSet.const x)) h))).val =
      (fatSourceEquiv p x B f).val := by
  subst q
  simp only [eqToHom_refl, Category.comp_id]

private theorem fatSourceEvaluate_restrict {K A A' D D' X : SSet.{v}}
    (a : K ⊗ A ⟶ D) (b : K ⊗ A' ⟶ D') (i : A' ⟶ A) (j : D' ⟶ D)
    (h : K ◁ i ≫ a = b ≫ j) (p : D ⟶ X) (x : X _⦋0⦌) :
    fatSourceEvaluate a p x ≫ fatSourceRestrict (curry (a ≫ p)) _ i =
      (fatSourceRestrict p x j ≫ fatSourceEvaluate b (j ≫ p) x) ≫
        eqToHom (congrArg (fun f ↦ fatOvercategoryFiber f (SSet.const ((constantDiagram (K := K)).app _ x)))
          (by rw [← Category.assoc, ← h, Category.assoc, curry_natural_left])) := by
  let d := curry (a ≫ p)
  let e := curry (b ≫ (j ≫ p))
  let B := fatOvercategoryFiber p (SSet.const x)
  let x' := (constantDiagram (K := K)).app (op ⦋0⦌) x
  let v := fatSourceEvaluate a p x
  let w := fatSourceRestrict p x j
  let t : e = i ≫ d := by
    unfold e d
    rw [← Category.assoc, ← h, Category.assoc, curry_natural_left]
  apply (fatSourceEquiv (i ≫ d) x' B).injective
  apply Subtype.ext
  change (fatSourceEquiv (i ≫ d) x' B (v ≫ fatSourceRestrict d x' i)).val =
    (fatSourceEquiv (i ≫ d) x' B ((w ≫ fatSourceEvaluate b (j ≫ p) x) ≫
      eqToHom (congrArg (fun f ↦ fatOvercategoryFiber f (SSet.const x')) t))).val
  rw [fatSourceEquiv_transport t x', fatSourceRestrict_probe d x' i v]
  have hl := fatSourceEvaluate_probe a p x (𝟙 B)
  rw [Category.id_comp] at hl
  have hr := fatSourceRestrict_probe p x j (𝟙 B)
  rw [Category.id_comp] at hr
  rw [show v = fatSourceEvaluate a p x from rfl, hl, fatSourceEvaluate_probe, hr]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, productFatJoin_naturality_assoc, h,
    productFatJoin_postcomp_assoc]
  rw [← Category.assoc (fatJoin.map (𝟙 B) j), ← fatJoin.map_comp,
    Category.id_comp, Category.comp_id]

private theorem map_iso_of_rlp_mono {X Y : SSet.{v}} (f : X ⟶ Y)
    (hf : (monomorphisms SSet.{v}).rlp f) : IsIso ((H).map f) :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms f hf))

private theorem isLimitDiagram_iff_fatSourceRestrict {K X : SSet.{v}} [X.Quasicategory]
    (q : simplicialLeftCone K ⟶ X) :
    IsLimitDiagram q ↔ ∀ x : X _⦋0⦌, IsIso ((H).map
      (fatSourceRestrict q x (simplicialLeftConeDiagram.app K))) := by
  rw [Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict,
    trivialKanFibrations_eq_rlp_monomorphisms]
  let i := simplicialLeftConeDiagram.app K
  let p := i ≫ q
  let r := simplicialOvercategoryRestrict i (p := q) rfl
  let U := Over.mk (simplicialOvercategoryProjection q)
  let V := Over.mk (simplicialOvercategoryProjection p)
  let f : U ⟶ V := Over.homMk r (simplicialOvercategoryRestrict_projection _ _)
  let : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  have hf : rightFibrations f.left :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryRestrict i rfl)
  have hV : rightFibrations V.hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection p)
  have step (x : X _⦋0⦌) :
      IsIso ((H).map ((Over.pullback (SSet.const x : (Δ[0] : SSet.{v}) ⟶ X)).map f).left) ↔
        IsIso ((H).map (fatSourceRestrict q x i)) := by
    let cq := fatOvercategoryFiberComparison q (SSet.const x)
    let cp := fatOvercategoryFiberComparison p (SSet.const x)
    let : (simplicialOvercategoryFiber q (SSet.const x)).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
    let : (simplicialOvercategoryFiber p (SSet.const x)).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
    let : (fatOvercategoryFiber q (SSet.const x)).KanComplex := kanComplex_fatOvercategoryFiber _ _
    let : (fatOvercategoryFiber p (SSet.const x)).KanComplex := kanComplex_fatOvercategoryFiber _ _
    let : IsIso ((H).map cq) := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison q (SSet.const x))
    let : IsIso ((H).map cp) := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison p (SSet.const x))
    have he : ((Over.pullback (SSet.const x : (Δ[0] : SSet.{v}) ⟶ X)).map f).left =
        simplicialOvercategoryFiberRestrict i rfl (SSet.const x) := by
      apply pullback.hom_ext
      · change ((Over.pullback (SSet.const x : (Δ[0] : SSet.{v}) ⟶ X)).map f).left ≫
            pullback.fst (simplicialOvercategoryProjection p) (SSet.const x) =
            simplicialOvercategoryFiberRestrict i rfl (SSet.const x) ≫
              pullback.fst (simplicialOvercategoryProjection p) (SSet.const x)
        rw [simplicialOvercategoryFiberRestrict_fst]
        exact pullback.lift_fst _ _ _
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [he, ← isIso_comp_right_iff _ ((H).map cp), ← Functor.map_comp,
      ← fatSourceRestrict_comparison, Functor.map_comp, isIso_comp_left_iff]
  refine ⟨fun h x ↦ (step x).1 (kanIso_pullback_of_rlp_monomorphisms f h _), fun h ↦ ?_⟩
  apply rlp_monomorphisms_of_rightFibration_comparison f hf hV
  intro t
  have ht : t = SSet.const (SSet.yonedaEquiv t) :=
    (SSet.yonedaEquiv.symm_apply_apply t).symm.trans (SSet.yonedaEquiv_symm_zero _)
  rw [ht]
  exact (step (SSet.yonedaEquiv t)).2 (h _)


private def fatSourcePostcompose {A X Y : SSet.{v}} (p : A ⟶ X) (F : X ⟶ Y) (x : X _⦋0⦌) :
    fatOvercategoryFiber p (SSet.const x) ⟶ fatOvercategoryFiber (p ≫ F) (SSet.const (F.app _ x)) :=
  let B := fatOvercategoryFiber p (SSet.const x)
  let f := fatSourceEquiv p x B (𝟙 B)
  (fatSourceEquiv (p ≫ F) (F.app _ x) B).symm
    ⟨f.val ≫ F, by rw [← Category.assoc, f.property.1, SSet.const_comp],
        by rw [← Category.assoc, f.property.2]⟩

private theorem fatSourcePostcompose_probe {A X Y B : SSet.{v}} (p : A ⟶ X)
    (F : X ⟶ Y) (x : X _⦋0⦌) (g : B ⟶ fatOvercategoryFiber p (SSet.const x)) :
    (fatSourceEquiv (p ≫ F) (F.app _ x) B (g ≫ fatSourcePostcompose p F x)).val =
      (fatSourceEquiv p x B g).val ≫ F := by
  rw [fatSourceEquiv_naturality, fatSourcePostcompose, Equiv.apply_symm_apply]
  conv_rhs => rw [← Category.comp_id g, fatSourceEquiv_naturality]
  exact (Category.assoc (fatJoin.map g (𝟙 A)) (fatSourceEquiv p x _ (𝟙 _)).val F).symm

private theorem fatSourcePostcompose_eq_evaluate_point {K X : SSet.{v}}
    (p : (Δ[0] : SSet.{v}) ⟶ X) (x : X _⦋0⦌) :
    fatSourceEvaluate (snd K (Δ[0] : SSet.{v})) p x =
      fatSourcePostcompose p (constantDiagram (K := K)) x ≫
        eqToHom (congrArg (fun f ↦ fatOvercategoryFiber f
          (SSet.const ((constantDiagram (K := K)).app _ x)))
          ((curry_natural_left p (snd K X)).symm.trans (congrArg curry (by rfl)))) := by
  apply (fatSourceEquiv _ _ _).injective
  apply Subtype.ext
  have h (B : SSet.{v}) : productFatJoin K B (Δ[0] : SSet.{v}) Δ[0] (snd _ _) =
      snd K (fatJoin B (Δ[0] : SSet.{v})) := by
    apply curry_injective
    apply fatJoin.hom_ext
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry, productFatJoin_inl]
      rfl
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry, productFatJoin_cylinder]
      rfl
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry, productFatJoin_inr]
      rfl
  let B := fatOvercategoryFiber p (SSet.const x)
  let δ := constantDiagram (K := K) (X := X)
  let d := (fatSourceEquiv p x B (𝟙 B)).val
  let t : p ≫ δ = curry (snd K (Δ[0] : SSet.{v}) ≫ p) :=
    (curry_natural_left p (snd K X)).symm.trans (congrArg curry (by rfl))
  have ht := fatSourceEquiv_transport t (δ.app (op ⦋0⦌) x) (fatSourcePostcompose p δ x)
  refine Eq.trans ?_ ht.symm
  have hEval := fatSourceEvaluate_probe (snd K (Δ[0] : SSet.{v})) p x (𝟙 B)
  have hPost := fatSourcePostcompose_probe p δ x (𝟙 B)
  rw [Category.id_comp] at hEval hPost
  refine hEval.trans ((congrArg (fun f ↦ curry (f ≫ d)) (h B)).trans ?_)
  exact (curry_natural_left d (snd K X)).trans hPost.symm

private def pointCylinderInverse (K B : SSet.{v}) :
    (B ⊗ K) ⊗ Δ[1] ⟶ K ⊗ ((B ⊗ (Δ[0] : SSet.{v})) ⊗ Δ[1]) :=
  lift (fst (B ⊗ K) Δ[1] ≫ snd B K)
    (lift (lift (fst (B ⊗ K) Δ[1] ≫ fst B K) (SSet.stdSimplex.isTerminalObj₀.from _))
      (snd (B ⊗ K) Δ[1]))

private theorem pointCylinder_inv_hom (K B : SSet.{v}) :
    pointCylinderInverse K B ≫ productProbeCylinder (fst K (Δ[0] : SSet.{v})) = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> rfl
  · rfl

private theorem pointCylinder_hom_inv (K B : SSet.{v}) :
    productProbeCylinder (B := B) (fst K (Δ[0] : SSet.{v})) ≫ pointCylinderInverse K B = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rfl
  · apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · rfl
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rfl

private theorem isIso_fatSourceEvaluate_point {K X : SSet.{v}} [X.Quasicategory]
    (p : K ⟶ X) (x : X _⦋0⦌) :
    IsIso (fatSourceEvaluate (fst K (Δ[0] : SSet.{v})) p x) := by
  apply isIso_of_yoneda_map_bijective
  intro B
  let y := (constantDiagram (K := K)).app _ x
  let f₀ := curry (fst K (Δ[0] : SSet.{v}) ≫ p)
  let e₁ := fatSourceEquiv p x B
  let e₂ := fatSourceEquiv f₀ y B
  change Function.Bijective (fun f ↦ f ≫ fatSourceEvaluate (fst K Δ[0]) p x)
  constructor
  · intro f g h
    apply e₁.injective
    apply Subtype.ext
    apply fatJoin.hom_ext
    · exact (e₁ f).property.1.trans (e₁ g).property.1.symm
    · have h' := congrArg (fun f ↦ (e₂ f).val) h
      change (fatSourceEquiv _ _ _ (f ≫ fatSourceEvaluate _ p x)).val =
        (fatSourceEquiv _ _ _ (g ≫ fatSourceEvaluate _ p x)).val at h'
      rw [fatSourceEvaluate_probe, fatSourceEvaluate_probe] at h'
      have hc := congrArg (fun f ↦ pointCylinderInverse K B ≫ (K ◁ fatJoinCylinder B Δ[0]) ≫ uncurry f) h'
      simpa only [uncurry_curry, productFatJoin_cylinder_assoc, ← Category.assoc (pointCylinderInverse K B),
        pointCylinder_inv_hom, Category.id_comp] using hc
    · exact (e₁ f).property.2.trans (e₁ g).property.2.symm
  · intro g
    let b := (e₂ g).val
    let c := pointCylinderInverse K B ≫ (K ◁ fatJoinCylinder B Δ[0]) ≫ uncurry b
    have c₀ : SSet.ι₀ ≫ c = fst B K ≫ SSet.const x := by
      have he : SSet.ι₀ ≫ pointCylinderInverse K B =
          lift (snd B K) (lift (fst B K) (SSet.stdSimplex.isTerminalObj₀.from _)) ≫
            K ◁ (SSet.ι₀ : B ⊗ Δ[0] ⟶ (B ⊗ Δ[0]) ⊗ Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext
        · rfl
        · apply CartesianMonoidalCategory.hom_ext <;> rfl
      dsimp only [c]
      rw [← Category.assoc, he, Category.assoc, ← whiskerLeft_comp_assoc, ι₀_fatJoinCylinder,
        whiskerLeft_comp_assoc, ← uncurry_natural_left, (e₂ g).property.1,
        ← constant_curry, uncurry_curry, SSet.comp_const, SSet.comp_const, SSet.comp_const]
    have c₁ : SSet.ι₁ ≫ c = snd B K ≫ p := by
      have he : SSet.ι₁ ≫ pointCylinderInverse K B =
          lift (snd B K) (lift (fst B K) (SSet.stdSimplex.isTerminalObj₀.from _)) ≫
            K ◁ (SSet.ι₁ : B ⊗ Δ[0] ⟶ (B ⊗ Δ[0]) ⊗ Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext
        · rfl
        · apply CartesianMonoidalCategory.hom_ext <;> rfl
      dsimp only [c]
      rw [← Category.assoc, he, Category.assoc, ← whiskerLeft_comp_assoc, ι₁_fatJoinCylinder,
        whiskerLeft_comp_assoc, ← uncurry_natural_left, (e₂ g).property.2, uncurry_curry]
      rfl
    let f := fatJoin.desc (SSet.const x) c p c₀ c₁
    let w := e₁.symm ⟨f, fatJoin.inl_desc .., fatJoin.inr_desc ..⟩
    refine ⟨w, e₂.injective (Subtype.ext ?_)⟩
    change (fatSourceEquiv _ _ _ (w ≫ fatSourceEvaluate _ p x)).val = b
    rw [fatSourceEvaluate_probe]
    change curry (productFatJoin K B Δ[0] K (fst K Δ[0]) ≫ (e₁ w).val) = b
    unfold w
    rw [Equiv.apply_symm_apply]
    apply fatJoin.hom_ext
    · rw [← curry_natural_left, productFatJoin_inl_assoc, fatJoin.inl_desc, SSet.comp_const,
        constant_curry, (e₂ g).property.1]
    · rw [← curry_natural_left, productFatJoin_cylinder_assoc, fatJoin.cylinder_desc,
        ← Category.assoc (productProbeCylinder _), pointCylinder_hom_inv, Category.id_comp,
        curry_natural_left, curry_uncurry]
    · rw [← curry_natural_left, productFatJoin_inr_assoc, fatJoin.inr_desc, (e₂ g).property.2]


private abbrev sharedFatSourceComparison {A X : SSet.{v}} (p : A ⟶ X) (x : X _⦋0⦌) :
    coneFiber p x ⟶ fatOvercategoryFiber p (SSet.const x) :=
  (sliceFiberIsoShared p x).inv ≫ fatOvercategoryFiberComparison p (SSet.const x)

private theorem sharedFatSourceComparison_iso {A X : SSet.{v}} [X.Quasicategory]
    (p : A ⟶ X) (x : X _⦋0⦌) : IsIso ((H).map (sharedFatSourceComparison p x)) := by
  have : IsIso ((H).map (fatOvercategoryFiberComparison p (SSet.const x))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison p (SSet.const x)))
  rw [sharedFatSourceComparison, Functor.map_comp]
  infer_instance

private theorem sharedFatSourceComparison_restrict {A B X : SSet.{v}} (p : B ⟶ X)
    (i : A ⟶ B) {q : A ⟶ X} (h : i ≫ p = q) (x : X _⦋0⦌) :
    coneFiberRestrictTo i h x ≫ sharedFatSourceComparison q x =
      sharedFatSourceComparison p x ≫ fatSourceRestrict p x i ≫
        eqToHom (congrArg (fun f ↦ fatOvercategoryFiber f (SSet.const x)) h) := by
  subst q
  simp only [eqToHom_refl, Category.comp_id]
  have hs : (sliceFiberIsoShared p x).hom ≫ coneFiberRestrictTo i rfl x =
      simplicialOvercategoryFiberRestrict i rfl (SSet.const x) ≫ (sliceFiberIsoShared (i ≫ p) x).hom := by
    apply pullback.hom_ext
    · simp only [Category.assoc, coneFiberRestrictTo_fst, sliceFiberIsoShared_fst,
        simplicialOvercategoryFiberRestrict_fst_assoc, simplicialOvercategoryRestrict_isoShared,
        leftJoinExtensionsRestrictTo, eqToHom_refl, Category.comp_id]
      rw [← Category.assoc (sliceFiberIsoShared p x).hom, sliceFiberIsoShared_fst, Category.assoc]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let e := (sliceFiberIsoShared p x).hom
  apply (cancel_epi e).1
  rw [← Category.assoc e, hs]
  change (_ ≫ (sliceFiberIsoShared (i ≫ p) x).hom) ≫
      (sliceFiberIsoShared (i ≫ p) x).inv ≫ _ = e ≫ (sliceFiberIsoShared p x).inv ≫ _ ≫ _
  rw [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, fatSourceRestrict_comparison]

private theorem sharedFatSourceComparison_postcompose {A X Y : SSet.{v}} (p : A ⟶ X)
    (F : X ⟶ Y) {q : A ⟶ Y} (h : p ≫ F = q) (x : X _⦋0⦌) :
    coneFiberPostcomp F h x ≫ sharedFatSourceComparison q (F.app _ x) =
      sharedFatSourceComparison p x ≫ fatSourcePostcompose p F x ≫
        eqToHom (congrArg (fun f ↦ fatOvercategoryFiber f (SSet.const (F.app _ x))) h) := by
  subst q
  simp only [eqToHom_refl, Category.comp_id]
  apply (cancel_epi (sliceFiberIsoShared p x).hom).1
  let B := simplicialOvercategoryFiber p (SSet.const x)
  let v := (sliceFiberIsoShared p x).hom ≫ coneFiberPostcomp F rfl x ≫ (sliceFiberIsoShared (p ≫ F) (F.app _ x)).inv
  have hv : v ≫ pullback.fst (simplicialOvercategoryProjection (p ≫ F)) (SSet.const (F.app _ x)) =
      pullback.fst (simplicialOvercategoryProjection p) (SSet.const x) ≫
        simplicialOvercategoryPostcomp p F := by
    let k := (simplicialOvercategoryIsoShared (p ≫ F)).hom
    apply (cancel_mono k).1
    unfold v
    rw [Category.assoc, Category.assoc, Category.assoc, ← sliceFiberIsoShared_fst (p ≫ F),
      Iso.inv_hom_id_assoc, coneFiberPostcomp_fst, eqToHom_refl, Category.comp_id,
      ← Category.assoc (sliceFiberIsoShared p x).hom, sliceFiberIsoShared_fst,
      Category.assoc]
    change _ = (_ ≫ simplicialOvercategoryPostcomp p F) ≫
      (simplicialOvercategoryIsoShared (p ≫ F)).hom
    rw [Category.assoc, simplicialOvercategoryPostcomp_isoShared]
  change v ≫ fatOvercategoryFiberComparison (p ≫ F) (SSet.const (F.app _ x)) =
    (sliceFiberIsoShared p x).hom ≫ (sliceFiberIsoShared p x).inv ≫
      fatOvercategoryFiberComparison p (SSet.const x) ≫ fatSourcePostcompose p F x
  rw [Iso.hom_inv_id_assoc]
  apply (fatSourceEquiv (p ≫ F) (F.app _ x) B).injective
  apply Subtype.ext
  rw [fatSourcePostcompose_probe]
  simp only [fatSourceEquiv, Equiv.coe_fn_mk, Category.assoc, fatOvercategoryFiberComparison_fst]
  rw [← Category.assoc v, fatOvercategoryHomEquiv_naturality, fatOvercategoryHomEquiv_comparison]
  rw [hv, ← fatOvercategoryHomEquiv_naturality, fatOvercategoryHomEquiv_comparison,
    simplicialOvercategoryHomEquiv_postcomp, Category.assoc]

private theorem fatSourceRestrict_apex_iso {K X : SSet.{v}} [X.Quasicategory]
    (q : simplicialLeftCone K ⟶ X) (x : X _⦋0⦌) :
    IsIso ((H).map (fatSourceRestrict q x (simplicialLeftConePoint.app K))) := by
  let j := simplicialLeftConePoint.app K
  let p := j ≫ q
  let a := sharedFatSourceComparison q x
  let b := sharedFatSourceComparison p x
  let : IsIso ((H).map a) := sharedFatSourceComparison_iso q x
  let : IsIso ((H).map b) := sharedFatSourceComparison_iso p x
  let h := sharedFatSourceComparison_restrict q j rfl x
  simp only [eqToHom_refl, Category.comp_id] at h
  apply (isIso_comp_left_iff ((H).map a) _).1
  rw [← Functor.map_comp, ← h, Functor.map_comp]
  have h₀ : (monomorphisms SSet.{v}).rlp (coneFiberRestrictTo j (q := q) rfl x) := by
    exact rlp_monomorphisms_coneFiberRestrictTo_of_leftAnodyne j rfl
      (LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point K) x
  let : IsIso ((H).map (coneFiberRestrictTo j (q := q) rfl x)) := map_iso_of_rlp_mono _ h₀
  infer_instance

private theorem sharedFatSourceComparison_transport {A X : SSet.{v}} {p q : A ⟶ X}
    (h : p = q) (x : X _⦋0⦌) :
    eqToHom (congrArg (fun f ↦ coneFiber f x) h) ≫ sharedFatSourceComparison q x =
      sharedFatSourceComparison p x ≫
        eqToHom (congrArg (fun f ↦ fatOvercategoryFiber f (SSet.const x)) h) := by
  subst q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem fatSourceEvaluate_restrictTo {K A A' D D' X : SSet.{v}}
    (a : K ⊗ A ⟶ D) (b : K ⊗ A' ⟶ D') (i : A' ⟶ A) (j : D' ⟶ D)
    (h : K ◁ i ≫ a = b ≫ j) (p : D ⟶ X) (x : X _⦋0⦌)
    {d : A ⟶ functorSimplicialSet K X} (hd : d = curry (a ≫ p))
    {q : A' ⟶ functorSimplicialSet K X} (hq : i ≫ d = q) :
    (fatSourceEvaluate a p x ≫ eqToHom (congrArg (fun k ↦ fatOvercategoryFiber k
      (SSet.const ((constantDiagram (K := K)).app _ x))) hd.symm)) ≫
      fatSourceRestrict d _ i ≫ eqToHom (congrArg (fun k ↦ fatOvercategoryFiber k
        (SSet.const ((constantDiagram (K := K)).app _ x))) hq) =
      (fatSourceRestrict p x j ≫ fatSourceEvaluate b (j ≫ p) x) ≫
        eqToHom (congrArg (fun k ↦ fatOvercategoryFiber k
          (SSet.const ((constantDiagram (K := K)).app _ x)))
          (show curry (b ≫ (j ≫ p)) = q from
            (by rw [← Category.assoc, ← h, Category.assoc, curry_natural_left, ← hd, hq]))) := by
  subst d q
  simp only [eqToHom_refl, Category.comp_id]
  exact fatSourceEvaluate_restrict a b i j h p x

@[reassoc]
private theorem fatSourcePostcompose_transport {A X Y : SSet.{v}} {p q : A ⟶ X}
    (h : p = q) (F : X ⟶ Y) (x : X _⦋0⦌) :
    eqToHom (congrArg (fun f ↦ fatOvercategoryFiber f (SSet.const x)) h) ≫ fatSourcePostcompose q F x =
      fatSourcePostcompose p F x ≫
        eqToHom (congrArg (fun f ↦ fatOvercategoryFiber f (SSet.const (F.app _ x)))
          (congrArg (· ≫ F) h)) := by
  subst q
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

private theorem eqToHom_two_paths {D : Type*} [Category D] {a b c d : D}
    (h₀ : a = b) (h₁ : b = d) (h₂ : a = c) (h₃ : c = d) :
    eqToHom h₀ ≫ eqToHom h₁ = eqToHom h₂ ≫ eqToHom h₃ :=
  (eqToHom_trans h₀ h₁).trans (eqToHom_trans h₂ h₃).symm

/-- The opposite-variance form of HTT 4.2.4.3 for the edge determined by
a supplied left cone. The restriction to the base is compared to
postcomposition using the fixed-source fibers over the two ends of the edge. -/
private theorem limitPostcompositionCriterion {K X : SSet.{v}} [X.Quasicategory]
    [(functorSimplicialSet K X).Quasicategory]
    (q : simplicialLeftCone K ⟶ X) (y : X _⦋0⦌)
    (hy : simplicialLeftConePoint.app K ≫ q = SSet.const y)
    (shape : K ⊗ (Δ[1] : SSet.{v}) ⟶ simplicialLeftCone K)
    (h₀ : K ◁ SSet.stdSimplex.δ (1 : Fin 2) ≫ shape =
      snd K (Δ[0] : SSet.{v}) ≫ simplicialLeftConePoint.app K)
    (h₁ : K ◁ SSet.stdSimplex.δ (0 : Fin 2) ≫ shape =
      fst K (Δ[0] : SSet.{v}) ≫ simplicialLeftConeDiagram.app K)
    {z : (functorSimplicialSet K X) _⦋0⦌}
    (e : Edge ((constantDiagram (K := K)).app _ y) z)
    (he : SSet.yonedaEquiv.symm e.edge = curry (shape ≫ q)) :
    IsLimitDiagram q ↔ ∀ x : X _⦋0⦌, IsIso ((H).map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (constantDiagram (K := K)) x y ≫
        rightMappingSpacePostcompose ((constantDiagram (K := K)).app _ x) e)) := by
  rw [isLimitDiagram_iff_fatSourceRestrict q]
  apply forall_congr'
  intro x
  let δ := constantDiagram (K := K) (X := X)
  let x' := δ.app (op ⦋0⦌) x
  let y' := δ.app (op ⦋0⦌) y
  let i := simplicialLeftConeDiagram.app K
  let j := simplicialLeftConePoint.app K
  let d := (SSet.yonedaEquiv.symm e.edge : (Δ[1] : SSet.{v}) ⟶ functorSimplicialSet K X)
  let f := curry (shape ≫ q)
  let χ := congrArg (fun k ↦ fatOvercategoryFiber k (SSet.const x')) he
  let u := fatSourceEvaluate shape q x ≫ eqToHom χ.symm
  let a := fatSourceRestrict q x j ≫ eqToHom (congrArg (fun k ↦ fatOvercategoryFiber k (SSet.const x)) hy)
  let s := rightMappingSpaceOverEdgeToSource x' e
  let t := rightMappingSpaceOverEdgeToTarget x' e
  let p := rightMappingSpacePostcompose x' e
  let m := LeanFormalizations.Quasicategories.rightMappingSpaceMap δ x y
  let C0 := sharedFatSourceComparison (SSet.const y : (Δ[0] : SSet.{v}) ⟶ X) x
  let C1 := sharedFatSourceComparison (SSet.const y' : (Δ[0] : SSet.{v}) ⟶ functorSimplicialSet K X) x'
  let C2 := sharedFatSourceComparison (SSet.const z : (Δ[0] : SSet.{v}) ⟶ functorSimplicialSet K X) x'
  let CE := sharedFatSourceComparison d x'
  let : IsIso ((H).map CE) := sharedFatSourceComparison_iso d x'
  let v := (H).map u ≫ inv ((H).map CE)
  let β := fatSourceEvaluate (fst K (Δ[0] : SSet.{v})) (i ≫ q) x
  have hs₀ : SSet.stdSimplex.δ (1 : Fin 2) ≫ d = SSet.const y' :=
    e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y')
  have hs₁ : SSet.stdSimplex.δ (0 : Fin 2) ≫ d = SSet.const z :=
    e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)
  have ht : curry (fst K (Δ[0] : SSet.{v}) ≫ (i ≫ q)) = SSet.const z := by
    rw [← Category.assoc, ← h₁, Category.assoc, curry_natural_left, ← he]
    exact hs₁
  let β' := β ≫ eqToHom (congrArg (fun k ↦ fatOvercategoryFiber k (SSet.const x')) ht)
  have hs : u ≫ fatSourceRestrict d x' (SSet.stdSimplex.δ (1 : Fin 2)) ≫
      eqToHom (congrArg (fun k ↦ fatOvercategoryFiber k (SSet.const x')) hs₀) =
      a ≫ fatSourcePostcompose (SSet.const y : (Δ[0] : SSet.{v}) ⟶ X) δ x ≫
        eqToHom (congrArg (fun k ↦ fatOvercategoryFiber k (SSet.const x')) (SSet.const_comp y δ)) := by
    rw [show u = _ from rfl, fatSourceEvaluate_restrictTo shape (snd K Δ[0])
      (SSet.stdSimplex.δ (1 : Fin 2)) j h₀ q x he hs₀,
      fatSourcePostcompose_eq_evaluate_point]
    have hTransport := fatSourcePostcompose_transport_assoc hy δ x
      (eqToHom (congrArg (fun k ↦ fatOvercategoryFiber k (SSet.const x')) (SSet.const_comp y δ)))
    simp only [a, Category.assoc]
    rw [hTransport]
    dsimp only [δ, j]
    exact congrArg (fun w ↦ fatSourceRestrict q x j ≫
      fatSourcePostcompose (j ≫ q) δ x ≫ w) (eqToHom_two_paths _ _ _ _)
  have ht' : u ≫ fatSourceRestrict d x' (SSet.stdSimplex.δ (0 : Fin 2)) ≫
      eqToHom (congrArg (fun k ↦ fatOvercategoryFiber k (SSet.const x')) hs₁) =
        fatSourceRestrict q x i ≫ β' := by
    rw [show u = _ from rfl, fatSourceEvaluate_restrictTo shape (fst K Δ[0])
      (SSet.stdSimplex.δ (0 : Fin 2)) i h₁ q x he hs₁]
    exact Category.assoc _ _ _
  let τ₀ := eqToHom (congrArg (fun k ↦ fatOvercategoryFiber k (SSet.const x')) hs₀)
  let τ₁ := eqToHom (congrArg (fun k ↦ fatOvercategoryFiber k (SSet.const x')) hs₁)
  have hcomp0 : CE ≫ fatSourceRestrict d x' (SSet.stdSimplex.δ (1 : Fin 2)) ≫ τ₀ = s ≫ C1 := by
    rw [show s = _ from rightMappingSpaceOverEdgeToSource_eq_coneFiberRestrictTo x' e]
    exact (sharedFatSourceComparison_restrict d _ hs₀ x').symm
  have hcomp1 : CE ≫ fatSourceRestrict d x' (SSet.stdSimplex.δ (0 : Fin 2)) ≫ τ₁ = t ≫ C2 := by
    rw [show t = _ from rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo x' e]
    exact (sharedFatSourceComparison_restrict d _ hs₁ x').symm
  have hm : m ≫ C1 = C0 ≫ fatSourcePostcompose (SSet.const y : (Δ[0] : SSet.{v}) ⟶ X) δ x ≫
      eqToHom (congrArg (fun k ↦ fatOvercategoryFiber k (SSet.const x')) (SSet.const_comp y δ)) := by
    rw [show m = _ from (coneFiberPostcomp_point δ x y).symm]
    exact sharedFatSourceComparison_postcompose _ δ (SSet.const_comp y δ) x
  let : IsIso ((H).map C0) := sharedFatSourceComparison_iso _ _
  let : IsIso ((H).map C1) := sharedFatSourceComparison_iso _ _
  let : IsIso ((H).map C2) := sharedFatSourceComparison_iso _ _
  let : IsIso ((H).map a) := by
    unfold a
    rw [Functor.map_comp]
    have := fatSourceRestrict_apex_iso q x
    infer_instance
  let : IsIso β := isIso_fatSourceEvaluate_point (i ≫ q) x
  let : IsIso ((H).map β') := by
    unfold β'
    rw [(H).map_comp]
    infer_instance
  let r₀ := fatSourceRestrict d x' (SSet.stdSimplex.δ (1 : Fin 2)) ≫ τ₀
  let r₁ := fatSourceRestrict d x' (SSet.stdSimplex.δ (0 : Fin 2)) ≫ τ₁
  let p₀ := fatSourcePostcompose (SSet.const y : (Δ[0] : SSet.{v}) ⟶ X) δ x ≫
    eqToHom (congrArg (fun k ↦ fatOvercategoryFiber k (SSet.const x')) (SSet.const_comp y δ))
  have hcomp0' : (H).map CE ≫ (H).map r₀ = (H).map s ≫ (H).map C1 := by
    rw [← (H).map_comp, ← (H).map_comp]
    exact congrArg ((H).map) hcomp0
  have hcomp1' : (H).map CE ≫ (H).map r₁ = (H).map t ≫ (H).map C2 := by
    rw [← (H).map_comp, ← (H).map_comp]
    exact congrArg ((H).map) hcomp1
  have hm' : (H).map m ≫ (H).map C1 = (H).map C0 ≫ (H).map p₀ := by
    rw [← (H).map_comp, ← (H).map_comp]
    exact congrArg ((H).map) hm
  have hs' : (H).map u ≫ (H).map r₀ = (H).map a ≫ (H).map p₀ := by
    rw [← (H).map_comp, ← (H).map_comp]
    exact congrArg ((H).map) hs
  have ht'' : (H).map u ≫ (H).map r₁ = (H).map (fatSourceRestrict q x i) ≫ (H).map β' := by
    rw [← (H).map_comp, ← (H).map_comp]
    exact congrArg ((H).map) ht'
  have hvs : v ≫ (H).map s = (H).map a ≫ inv ((H).map C0) ≫ (H).map m := by
    apply (cancel_mono ((H).map C1)).1
    simp only [v, Category.assoc, ← hcomp0', hm', IsIso.inv_hom_id_assoc, hs']
  have hvt : v ≫ (H).map t ≫ (H).map C2 = (H).map (fatSourceRestrict q x i) ≫ (H).map β' := by
    simp only [v, Category.assoc, ← hcomp1', IsIso.inv_hom_id_assoc, ht'']
  have hp : (H).map s ≫ (H).map p = (H).map t := map_source_comp_postcompose x' e
  have hvp : (v ≫ (H).map s) ≫ (H).map p ≫ (H).map C2 =
      (H).map (fatSourceRestrict q x i) ≫ (H).map β' := by
    rw [Category.assoc v, ← Category.assoc ((H).map s), hp, hvt]
  change IsIso ((H).map (fatSourceRestrict q x i)) ↔ IsIso ((H).map (m ≫ p))
  rw [← isIso_comp_right_iff ((H).map (fatSourceRestrict q x i)) ((H).map β'), ← hvp, hvs]
  have hh : ((H).map a ≫ inv ((H).map C0) ≫ (H).map m) ≫ (H).map p ≫ (H).map C2 =
      ((H).map a ≫ inv ((H).map C0)) ≫ (H).map (m ≫ p) ≫ (H).map C2 := by
    simp only [Category.assoc, (H).map_comp]
  rw [hh]
  let : IsIso ((H).map a ≫ inv ((H).map C0)) := by infer_instance
  rw [isIso_comp_left_iff, isIso_comp_right_iff]


end LimitMappingSpace

section MappingSpaceTransport

universe v

local notation "H" => toKanHomotopyCategory
local notation "RM" => LeanFormalizations.Quasicategories.rightMappingSpace
local notation "RMMap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

private theorem isIso_kanMap_rightMappingMap {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    {f : X ⟶ Y} (hf : SimplicialMap.IsCategoricalEquivalence f) (x y : X _⦋0⦌) :
    IsIso ((H).map (RMMap f x y)) := by
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  exact (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse f).1
    hf.categoricalEquivalences |>.2 x y

private theorem constantDiagram_naturality {K X Y : SSet.{v}} (f : X ⟶ Y) :
    curry (snd K X) ≫ (ihom K).map f = f ≫ curry (snd K Y) := by
  rw [← curry_natural_right, ← curry_natural_left]
  rfl

private theorem postcomposeTest_congr {A Y : SSet.{v}} [Y.Quasicategory]
    {δ δ' : A ⟶ Y} (h : δ = δ') (x y : A _⦋0⦌) {z z' : Y _⦋0⦌}
    (e : Edge (δ.app _ y) z) (e' : Edge (δ'.app _ y) z') (hz : z = z')
    (he : e.edge = e'.edge) :
    IsIso ((H).map (RMMap δ x y ≫ rightMappingSpacePostcompose (δ.app _ x) e)) ↔
    IsIso ((H).map (RMMap δ' x y ≫ rightMappingSpacePostcompose (δ'.app _ x) e')) := by
  subst δ' z'
  have h₁ : e = e' := Edge.ext he
  subst e'
  rfl

private theorem postcomposeTest_cast {A Y : SSet.{v}} [Y.Quasicategory]
    {δ : A ⟶ Y} (x y : A _⦋0⦌) {a b z : Y _⦋0⦌}
    (ha : δ.app (op ⦋0⦌) x = a) (hb : δ.app (op ⦋0⦌) y = b)
    (e : Edge b z) (e' : Edge (δ.app _ y) z) (he : e.edge = e'.edge) :
    IsIso ((H).map (RMMap δ x y ≫
      eqToHom (congrArg₂ (fun s t ↦ RM s t) ha hb) ≫ rightMappingSpacePostcompose a e)) ↔
    IsIso ((H).map (RMMap δ x y ≫ rightMappingSpacePostcompose (δ.app _ x) e')) := by
  subst a b
  have h₁ : e = e' := Edge.ext he
  subst e'
  rw [eqToHom_refl, Category.id_comp]

private theorem postcomposeTest_precomp {A B Y : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {F : A ⟶ B} (hF : SimplicialMap.IsCategoricalEquivalence F)
    (δ : B ⟶ Y) (x y : A _⦋0⦌) {z : Y _⦋0⦌} (e : Edge (δ.app _ (F.app _ y)) z) :
    IsIso ((H).map (RMMap (F ≫ δ) x y ≫ rightMappingSpacePostcompose ((F ≫ δ).app _ x) e)) ↔
    IsIso ((H).map (RMMap δ (F.app _ x) (F.app _ y) ≫ rightMappingSpacePostcompose (δ.app _ (F.app _ x)) e)) := by
  let : IsIso ((H).map (RMMap F x y)) := isIso_kanMap_rightMappingMap hF x y
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, Category.assoc,
    (H).map_comp, isIso_comp_left_iff]
  rfl

private theorem postcomposeTest_postcomp {A X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    (δ : A ⟶ X) {G : X ⟶ Y} (hG : SimplicialMap.IsCategoricalEquivalence G) (x y : A _⦋0⦌)
    {z : X _⦋0⦌} (e : Edge (δ.app _ y) z) :
    IsIso ((H).map (RMMap δ x y ≫ rightMappingSpacePostcompose (δ.app _ x) e)) ↔
    IsIso ((H).map (RMMap (δ ≫ G) x y ≫ rightMappingSpacePostcompose ((δ ≫ G).app _ x) (e.map G))) := by
  let : IsIso ((H).map (RMMap G (δ.app _ x) z)) := isIso_kanMap_rightMappingMap hG _ _
  rw [← isIso_comp_right_iff _ ((H).map (RMMap G (δ.app _ x) z)),
    LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, Category.assoc,
    (H).map_comp, (H).map_comp, (H).map_comp, Category.assoc]
  change IsIso (_ ≫ _) ↔ IsIso ((H).map (RMMap δ x y) ≫
    (H).map (RMMap G (δ.app _ x) (δ.app _ y)) ≫
    (H).map (rightMappingSpacePostcompose (G.app _ (δ.app _ x)) (e.map G)))
  rw [rightMappingSpacePostcompose_naturality_in_homotopyCategory]


end MappingSpaceTransport

section Composition

universe a

open BifibrantSliceNerve

private def ordinaryPointEdge_compStruct {B : SmallSimplicialCategory.{u}} {X Y Z : B}
    (f : ForgetEnrichment.of SSet.{u} X ⟶ ForgetEnrichment.of SSet.{u} Y)
    (g : ForgetEnrichment.of SSet.{u} Y ⟶ ForgetEnrichment.of SSet.{u} Z) :
    (ordinaryPointEdge (C := B) f).CompStruct (ordinaryPointEdge (C := B) g)
      (ordinaryPointEdge (C := B) (f ≫ g)) := by
  have t := Classical.choice ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl)
  let s := t.map (ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} B))
  exact ⟨s.simplex, s.d₂.trans (congrArg SSet.Edge.edge (ordinaryNerve_edge f)),
    s.d₀.trans (congrArg SSet.Edge.edge (ordinaryNerve_edge g)),
    s.d₁.trans (congrArg SSet.Edge.edge (ordinaryNerve_edge (f ≫ g)))⟩

namespace StrictSimplicialDiagrams

variable (J : SmallSimplicialCategory.{u}) {A : Type a} [Category.{u} A] [SimplicialCategory A]
  (P : ObjectProperty (EnrichedFunctorCategory SSet.{u} J A))

local notation "E" => evaluationEnrichedCategory J P

private def liftedOrdinaryHom {X Y : P.FullSubcategory} (f : X.obj ⟶ Y.obj) :
    ForgetEnrichment.of (C := E) SSet.{max u a} (X : E) ⟶ ForgetEnrichment.of (C := E) SSet.{max u a} (Y : E) :=
  ForgetEnrichment.homOf (C := E) SSet.{max u a}
    (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{a,u}) ≫ (SSet.uliftFunctor.{a,u}).map (eHomEquiv (C := EnrichedFunctorCategory SSet.{u} J A) SSet.{u} f))

private theorem liftedOrdinaryHom_comp {X Y Z : P.FullSubcategory} (f : X.obj ⟶ Y.obj)
    (g : Y.obj ⟶ Z.obj) :
    liftedOrdinaryHom J P (X := X) (Y := Z) (f ≫ g) =
      liftedOrdinaryHom J P (X := X) (Y := Y) f ≫ liftedOrdinaryHom J P (X := Y) (Y := Z) g := by
  apply (eHomEquiv SSet.{max u a}).injective
  simp only [liftedOrdinaryHom, eHomEquiv_comp]
  let ε := Functor.LaxMonoidal.ε (SSet.uliftFunctor.{a,u})
  let p := eHomEquiv (C := EnrichedFunctorCategory SSet.{u} J A) SSet.{u} f
  let q := eHomEquiv (C := EnrichedFunctorCategory SSet.{u} J A) SSet.{u} g
  change ε ≫ (SSet.uliftFunctor.{a,u}).map ((λ_ (𝟙_ SSet.{u})).inv ≫ (p ⊗ₘ q) ≫ eComp SSet.{u} X.obj Y.obj Z.obj) =
    (λ_ (𝟙_ SSet.{max u a})).inv ≫ ((ε ≫ (SSet.uliftFunctor.{a,u}).map p) ⊗ₘ (ε ≫ (SSet.uliftFunctor.{a,u}).map q)) ≫
      Functor.LaxMonoidal.μ (SSet.uliftFunctor.{a,u}) _ _ ≫ (SSet.uliftFunctor.{a,u}).map (eComp SSet.{u} X.obj Y.obj Z.obj)
  rw [← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural_assoc]
  simp only [(SSet.uliftFunctor.{a,u}).map_comp]
  have hunit : ε ≫ (SSet.uliftFunctor.{a,u}).map ((λ_ (𝟙_ SSet.{u})).inv) =
      (λ_ (𝟙_ SSet.{max u a})).inv ≫ (ε ⊗ₘ ε) ≫
        Functor.LaxMonoidal.μ (SSet.uliftFunctor.{a,u}) _ _ := rfl
  simp only [← Category.assoc, hunit]

private theorem ordinaryPointEdge_liftedOrdinaryHom {X Y : P.FullSubcategory}
    (f : X.obj ⟶ Y.obj) :
    ordinaryPointEdge (C := E) (liftedOrdinaryHom J P (X := X) (Y := Y) f) =
      coherentNerveSimplicialEdgeOfPoint (nativeTransformationPoint J P f) := by
  apply SSet.Edge.ext
  change SSet.yonedaEquiv (coherentNerveEdgeOfPoint
    (eHomEquiv SSet.{max u a} (liftedOrdinaryHom J P (X := X) (Y := Y) f))).val =
      SSet.yonedaEquiv (coherentNerveEdgeOfPoint (nativeTransformationPoint J P f)).val
  have transport {p q p' q' : E} (hp : p = p') (hq : q = q')
      (g : 𝟙_ SSet.{max u a} ⟶ (p' ⟶[SSet.{max u a}] q')) :
      (coherentNerveEdgeOfPoint g).val =
        (coherentNerveEdgeOfPoint (g ≫ eqToHom
          (congrArg₂ (fun x y : E ↦ x ⟶[SSet.{max u a}] y) hp.symm hq.symm))).val := by
    subst p q
    simp only [eqToHom_refl, Category.comp_id]
  have h := transport (diagramVertex_label J P X) (diagramVertex_label J P Y)
    (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{a,u}) ≫
      (SSet.uliftFunctor.{a,u}).map
        (eHomEquiv (C := EnrichedFunctorCategory SSet.{u} J A) SSet.{u} f))
  exact congrArg SSet.yonedaEquiv h

private theorem evaluatedTransformationEdge_comp {S : SSet.{u}}
    (w : coherentRealization.obj S ⟶ J)
    (U : ObjectProperty A) (hPU : ∀ (G : P.FullSubcategory) (i : J), U (G.obj.toEnrichedFunctor.obj i))
    {X Y Z : P.FullSubcategory} (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    Nonempty ((evaluatedTransformationEdge J P U hPU w f).CompStruct
      (evaluatedTransformationEdge J P U hPU w g) (evaluatedTransformationEdge J P U hPU w (f ≫ g))) := by
  have h := ordinaryPointEdge_compStruct (B := E) (X := X) (Y := Y) (Z := Z)
    (liftedOrdinaryHom J P (X := X) (Y := Y) f) (liftedOrdinaryHom J P (X := Y) (Y := Z) g)
  rw [← liftedOrdinaryHom_comp, ordinaryPointEdge_liftedOrdinaryHom,
    ordinaryPointEdge_liftedOrdinaryHom, ordinaryPointEdge_liftedOrdinaryHom] at h
  exact ⟨h.map (evaluateOriginal J P U hPU w)⟩

end StrictSimplicialDiagrams

end Composition

open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)

universe v

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "RM" => LeanFormalizations.Quasicategories.rightMappingSpace
local notation "RMMap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap
local notation "N" => simplicialNerveFunctor
local notation "nv" => coherentNerveVertexEquiv

private abbrev objVertex {B : SmallSimplicialCategory.{v}} (x : B) := (nv B).symm x

private abbrev homLabel {B : SmallSimplicialCategory.{v}} (x y : B) :
    (nv B (objVertex x) ⟶[SSet.{v}] nv B (objVertex y)) = (x ⟶[SSet.{v}] y) :=
  congrArg₂ (fun a b : B ↦ a ⟶[SSet.{v}] b) ((nv B).apply_symm_apply x) ((nv B).apply_symm_apply y)

private abbrev namedHomComparison {B : SmallSimplicialCategory.{v}} (x y : B) :=
  coherentNerveRightMappingToHom (objVertex x) (objVertex y) ≫ (Q).map (eqToHom (homLabel x y))

@[reassoc] private theorem castHom_comparison {B : SmallSimplicialCategory.{v}}
    {x y x' y' : ((N).obj B) _⦋0⦌} (hx : x = x') (hy : y = y') :
    (Q).map (eqToHom (congrArg₂ (fun a b ↦ RM a b) hx hy)) ≫ coherentNerveRightMappingToHom x' y' =
      coherentNerveRightMappingToHom x y ≫
        (Q).map (eqToHom (congrArg₂ (fun a b ↦ nv B a ⟶[SSet.{v}] nv B b) hx hy)) := by
  subst x' y'
  simp

private theorem namedHomComparison_naturality {B D : SmallSimplicialCategory.{v}} (F : B ⟶ D)
    (x y : B) :
    (Q).map (RMMap ((N).map F) (objVertex x) (objVertex y)) ≫
      (Q).map (eqToHom (congrArg₂ (fun a b ↦ RM a b)
        (nerveMap_vertex_of_object F x) (nerveMap_vertex_of_object F y))) ≫
      namedHomComparison (F.obj x) (F.obj y) =
    namedHomComparison x y ≫ (Q).map (F.map x y) := by
  let a := objVertex x
  let b := objVertex y
  let hx := nerveMap_vertex_of_object F x
  let hy := nerveMap_vertex_of_object F y
  let ha := (coherentNerveVertexEquiv_naturality F a).symm
  let hb := (coherentNerveVertexEquiv_naturality F b).symm
  simp only [namedHomComparison, Category.assoc]
  rw [castHom_comparison_assoc, ← Category.assoc ((Q).map (RMMap _ _ _)),
    coherentNerveRightMappingToHom_naturality]
  simp only [Category.assoc, ← Functor.map_comp, eqToHom_trans]
  congr 2
  · exact homMap_transport F ((nv B).apply_symm_apply x) ((nv B).apply_symm_apply y) ha hb
  · exact hx
  · exact hy

private theorem rightMappingMap_cast {S T : SSet.{v}} (f : S ⟶ T)
    {x y x' y' : S _⦋0⦌} (hx : x = x') (hy : y = y') :
    RMMap f x y ≫ eqToHom (congrArg₂ (fun a b ↦ RM a b)
        (congrArg (f.app (op ⦋0⦌)) hx) (congrArg (f.app (op ⦋0⦌)) hy)) =
      eqToHom (congrArg₂ (fun a b ↦ RM a b) hx hy) ≫ RMMap f x' y' := by
  subst x' y'
  simp

private theorem namedHomComparison_evaluation {B D : SmallSimplicialCategory.{v}}
    {T : SSet.{v}} (F : B ⟶ D) (f : (N).obj D ⟶ T) (x y : B)
    (hB : IsIso (coherentNerveRightMappingToHom (objVertex x) (objVertex y)))
    (hD : IsIso (coherentNerveRightMappingToHom (objVertex (F.obj x)) (objVertex (F.obj y)))) :
    inv (namedHomComparison x y) ≫
      (Q).map (RMMap ((N).map F ≫ f) (objVertex x) (objVertex y)) ≫
      (Q).map (eqToHom (congrArg₂ (fun a b ↦ RM a b)
        (congrArg (f.app (op ⦋0⦌)) (nerveMap_vertex_of_object F x))
        (congrArg (f.app (op ⦋0⦌)) (nerveMap_vertex_of_object F y)))) =
    (Q).map (F.map x y) ≫ (Q).map (eqToHom (homLabel (F.obj x) (F.obj y)).symm) ≫
      evaluatedEnrichedHom f (objVertex (F.obj x)) (objVertex (F.obj y)) hD := by
  have h : IsIso (namedHomComparison (F.obj x) (F.obj y)) := by infer_instance
  have h' : IsIso (namedHomComparison x y) := by infer_instance
  have hcmp := namedHomComparison_naturality F x y
  apply (cancel_epi (namedHomComparison x y)).1
  simp only [IsIso.hom_inv_id_assoc, LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp,
    Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp, rightMappingMap_cast, Functor.map_comp,
    ← reassoc_of% hcmp]
  · have hcancel : namedHomComparison (F.obj x) (F.obj y) ≫
        (Q).map (eqToHom (homLabel (F.obj x) (F.obj y)).symm) =
        coherentNerveRightMappingToHom (objVertex (F.obj x)) (objVertex (F.obj y)) := by
      unfold namedHomComparison
      simp only [Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl]
      rw [(Q).map_id, Category.comp_id]
    have huv := reassoc_of% hcancel
    simp only [evaluatedEnrichedHom, huv, IsIso.hom_inv_id_assoc]
  · exact nerveMap_vertex_of_object F x
  · exact nerveMap_vertex_of_object F y

private theorem namedHomComparison_evaluation_at {B D : SmallSimplicialCategory.{v}}
    {T : SSet.{v}} (F : B ⟶ D) (f : (N).obj D ⟶ T) (x y : B)
    {a b : ((N).obj D) _⦋0⦌}
    (ha : ((N).map F).app (op ⦋0⦌) (objVertex x) = a)
    (hb : ((N).map F).app (op ⦋0⦌) (objVertex y) = b)
    {X Y : D} (hX : (nv D) a = X) (hY : (nv D) b = Y)
    (hFX : F.obj x = X) (hFY : F.obj y = Y)
    (hB : IsIso (coherentNerveRightMappingToHom (objVertex x) (objVertex y)))
    (hD : IsIso (coherentNerveRightMappingToHom a b)) :
    inv (namedHomComparison x y) ≫
      (Q).map (RMMap ((N).map F ≫ f) (objVertex x) (objVertex y)) ≫
      (Q).map (eqToHom (congrArg₂ (fun a b ↦ RM a b)
        (congrArg (f.app (op ⦋0⦌)) ha) (congrArg (f.app (op ⦋0⦌)) hb))) =
    (Q).map (F.map x y) ≫
      (Q).map (eqToHom (congrArg₂ (fun a b : D ↦ a ⟶[SSet.{v}] b) hFX hFY)) ≫
      (Q).map (eqToHom (congrArg₂ (fun a b : D ↦ a ⟶[SSet.{v}] b) hX.symm hY.symm)) ≫
      evaluatedEnrichedHom f a b hD := by
  subst X Y
  have h₁ : objVertex (F.obj x) = a := (nerveMap_vertex_of_object F x).symm.trans ha
  have h₂ : objVertex (F.obj y) = b := (nerveMap_vertex_of_object F y).symm.trans hb
  subst h₁ h₂
  rw [namedHomComparison_evaluation F f x y hB hD]
  simp only [eqToHom_refl, ← Functor.map_comp_assoc, Category.comp_id]

private abbrev LL : SSet.{u} ⥤ SSet.{u+1} := SSet.uliftFunctor.{u+1,u}

private theorem final_of_ulift {X : SSet.{u}} {x : X _⦋0⦌}
    (h : IsFinal (LL.obj X) (ULift.up x)) : IsFinal X x := by
  intro n f hf
  let ff := fullyFaithfulSSetULift.{u,u+1}
  let b := liftBoundaryIso.{u} (n+1)
  let d := uliftStdIso.{u,u+1} ⦋n+1⦌
  let f' := b.inv ≫ LL.map f
  have hv : f'.app (op ⦋0⦌) (boundaryLastVertex.{u+1} n) = ULift.up x := by
    change ULift.up (f.app (op ⦋0⦌) (boundaryLastVertex.{u} n)) = ULift.up x
    rw [hf]
  obtain ⟨g', hg'⟩ := h n f' hv
  refine ⟨ff.preimage (d.hom ≫ g'), ff.map_injective ?_⟩
  rw [Functor.map_comp, ff.map_preimage]
  have hi : LL.map (boundary (n + 1)).ι ≫ d.hom = b.hom ≫ (boundary (n + 1)).ι := rfl
  rw [← Category.assoc, hi, Category.assoc, hg', Iso.hom_inv_id_assoc]

private theorem isLimitDiagram_iff_uliftOriginalCone {K X : SSet.{u}}
    (q : simplicialLeftCone K ⟶ X) :
    IsLimitDiagram q ↔
      IsLimitDiagram ((printedYonedaLiftedConeIso K).inv ≫ LL.map q) := by
  refine ⟨isLimitDiagram_printedYonedaLiftedCone q, ?_⟩
  intro h
  let p := simplicialLeftConeDiagram.app K ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let x := (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c
  let q' := (printedYonedaLiftedConeIso K).inv ≫ LL.map q
  have hq' : simplicialLeftConeDiagram.app (LL.obj K) ≫ q' = LL.map p := by
    rw [← Category.assoc, printedYonedaLiftedConeIso_diagram, ← Functor.map_comp]
  let e := uliftLeftJoinExtensionsIso.{u,u+1} p
  have he : e.hom.app (op ⦋0⦌) (ULift.up x) =
      (CategoryTheory.Under.homMk q' hq' : (leftJoinExtensions (LL.map p)) _⦋0⦌) := by
    apply Under.UnderMorphism.ext
    rw [show x = CategoryTheory.Under.homMk q rfl from sharedConeVertex _ _ _]
    simp only [e, uliftLeftJoinExtensionsIso, NatIso.ofComponents_hom_app]
    change (q' ≫ 𝟙 _ : _ ⟶ _) = q'
    exact Category.comp_id _
  let c' := (simplicialOvercategoryVertexEquiv (LL.map p)).symm ⟨q', hq'⟩
  have hf : IsInfinityLimit (LL.map p) c' := by
    apply (isInfinityLimit_iff_isLimitDiagram _ _).2
    change IsLimitDiagram ((simplicialOvercategoryVertexEquiv _)
      ((simplicialOvercategoryVertexEquiv _).symm ⟨q', hq'⟩)).val
    rwa [Equiv.apply_symm_apply]
  have hf' := IsFinal.map_iso hf (simplicialOvercategoryIsoShared (LL.map p))
  rw [show (simplicialOvercategoryIsoShared (LL.map p)).hom.app _ c' = CategoryTheory.Under.homMk q' hq'
    from sharedConeVertex _ _ _, ← he] at hf'
  have hf'' := IsFinal.map_iso hf' e.symm
  change IsFinal _ (e.inv.app _ (e.hom.app _ (ULift.up x))) at hf''
  rw [Iso.hom_inv_id_app_apply] at hf''
  have hx := final_of_ulift hf''
  have hc := IsFinal.map_iso hx (simplicialOvercategoryIsoShared p).symm
  change IsFinal _ ((simplicialOvercategoryIsoShared p).inv.app _
    ((simplicialOvercategoryIsoShared p).hom.app _ c)) at hc
  rwa [Iso.hom_inv_id_app_apply] at hc


end HigherToposTheory

namespace HigherToposTheory.StrictEnrichedCocone

variable {I C : Type u} [SmallCategory I] [SimplicialCategory I]
  [SmallCategory C] [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C}

local notation "Idx" => NativeCoherentOpposite.O (EnrichedCat.of SSet I)
local notation "Opp" => NativeCoherentOpposite.O (EnrichedCat.of SSet C)
local notation "U" => StrictSimplicialDiagrams.coefficientSupport (EnrichedCat.of SSet C)
local notation "P" => StrictSimplicialDiagrams.literalSupport (EnrichedCat.of SSet C) Idx
private abbrev recognitionLift : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1,u}
local notation "L" => recognitionLift
local notation "K" => (L).obj (SimplicialNerve I).op
local notation "T" => enrichedNerve (U).FullSubcategory
local notation "Ev" => originalEvaluation (I := I) (C := C)
local notation "GQ" => toSimplicialGeometricHomotopyCategory
local notation "RM" => LeanFormalizations.Quasicategories.rightMappingSpace

/-- The source-cylinder equality identifies the entire original
transformation with the actual Yoneda cone. This is the statement of
`ExactOpenClauses.lean`. -/
public def OriginalThinCylinderEquality (c : StrictEnrichedCocone F)
    (hK : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) : Prop :=
  SSet.yonedaEquiv.symm (originalEvaluatedRepresentableEdge c hK).edge =
    originalThinYonedaConeArrow c hK


private theorem leftConeCylinder_source (S : SSet.{u+1}) :
    S ◁ SSet.stdSimplex.δ (1 : Fin 2) ≫ leftConeCylinder S =
      snd S (Δ[0] : SSet.{u+1}) ≫ simplicialLeftConePoint.app S := by
  rw [leftConeCylinder, ← Category.assoc]
  have h : S ◁ SSet.stdSimplex.δ (1 : Fin 2) ≫
      lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (fst S Δ[1])) (snd S Δ[1]) =
        lift (snd S Δ[0]) (fst S Δ[0]) ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · rfl
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_snd, SSet.ι₀_snd, SSet.comp_const]
      rw [SSet.stdSimplex.δ_one_eq_const, SSet.comp_const]
  rw [h, Category.assoc, ι₀_fatJoinCylinderComparison, ← Category.assoc]
  rfl

private theorem leftConeCylinder_target (S : SSet.{u+1}) :
    S ◁ SSet.stdSimplex.δ (0 : Fin 2) ≫ leftConeCylinder S =
      fst S (Δ[0] : SSet.{u+1}) ≫ simplicialLeftConeDiagram.app S := by
  rw [leftConeCylinder, ← Category.assoc]
  have h : S ◁ SSet.stdSimplex.δ (0 : Fin 2) ≫
      lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (fst S Δ[1])) (snd S Δ[1]) =
        lift (snd S Δ[0]) (fst S Δ[0]) ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · rfl
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_snd, SSet.ι₁_snd, SSet.comp_const]
      rw [SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]
  rw [h, Category.assoc, ι₁_fatJoinCylinderComparison, ← Category.assoc]
  rfl

universe v

private def cylinderEdge {S X : SSet.{v}} (q : simplicialLeftCone S ⟶ X) (y : X _⦋0⦌)
    (hy : simplicialLeftConePoint.app S ≫ q = SSet.const y)
    (shape : S ⊗ (Δ[1] : SSet.{v}) ⟶ simplicialLeftCone S)
    (h₀ : S ◁ SSet.stdSimplex.δ (1 : Fin 2) ≫ shape =
      snd S (Δ[0] : SSet.{v}) ≫ simplicialLeftConePoint.app S)
    (h₁ : S ◁ SSet.stdSimplex.δ (0 : Fin 2) ≫ shape =
      fst S (Δ[0] : SSet.{v}) ≫ simplicialLeftConeDiagram.app S) :
    let δ : X ⟶ functorSimplicialSet S X := curry (snd S X)
    let z : (functorSimplicialSet S X) _⦋0⦌ := SSet.yonedaEquiv
      (curry (fst S (Δ[0] : SSet.{v}) ≫ simplicialLeftConeDiagram.app S ≫ q))
    Edge (δ.app _ y) z := by
  intro δ z
  let d : (Δ[1] : SSet.{v}) ⟶ functorSimplicialSet S X := curry (shape ≫ q)
  refine ⟨SSet.yonedaEquiv d, ?_, ?_⟩
  · change (functorSimplicialSet S X).map (SimplexCategory.δ (1 : Fin 2)).op
      (SSet.yonedaEquiv d) = δ.app _ y
    apply (SSet.yonedaEquiv (X := functorSimplicialSet S X) (n := ⦋0⦌)).symm.injective
    rw [← SSet.yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero,
      show d = _ from rfl, ← curry_natural_left, ← Category.assoc]
    change curry ((S ◁ SSet.stdSimplex.δ (1 : Fin 2) ≫ shape) ≫ q) =
      (SSet.const (δ.app (op ⦋0⦌) y) : (Δ[0] : SSet.{v}) ⟶ (ihom S).obj X)
    rw [h₀, Category.assoc, hy, ← SSet.const_comp y δ]
    exact curry_natural_left (SSet.const y) (snd S X)
  · change (functorSimplicialSet S X).map (SimplexCategory.δ (0 : Fin 2)).op
      (SSet.yonedaEquiv d) = z
    apply (SSet.yonedaEquiv (X := functorSimplicialSet S X) (n := ⦋0⦌)).symm.injective
    rw [← SSet.yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply, show d = _ from rfl,
      ← curry_natural_left, ← Category.assoc]
    change curry ((S ◁ SSet.stdSimplex.δ (0 : Fin 2) ≫ shape) ≫ q) = SSet.yonedaEquiv.symm z
    rw [h₁, Category.assoc]
    exact (Equiv.symm_apply_apply _ _).symm

private abbrev coefficientCategory :=
  simplicialEnrichmentULift.{u,u + 1} (U).FullSubcategory

private abbrev coefficientNerve :=
  simplicialNerveFunctor.obj (coefficientCategory (C := C))

private abbrev coefficientNerveIso :=
  simplicialNerveEnrichmentULiftIso.{u,u + 1} (ForgetEnrichment SSet.{u} (U).FullSubcategory)

private abbrev diagonalFunctor :=
  supportedEnrichedDiagonal Idx P U (fun X _ ↦ X.property)

private abbrev liftedDiagonal :=
  simplicialEnrichmentULiftMap.{u,u + 1} (U).FullSubcategory (diagonalFunctor (I := I) (C := C))

private abbrev evaluatedDiagonal :
    coefficientNerve (C := C) ⟶ functorSimplicialSet K T :=
  simplicialNerveFunctor.map (liftedDiagonal (I := I) (C := C)) ≫ Ev

private theorem evaluatedDiagonal_eq :
    evaluatedDiagonal (I := I) (C := C) =
      (coefficientNerveIso (C := C)).hom ≫ curry (snd K T) := by
  have h := simplicialNerveEnrichmentULiftIso_naturality.{u,u + 1} (U).FullSubcategory
    (diagonalFunctor (I := I) (C := C))
  have h' := evaluateOriginal_supportedEnrichedDiagonalNerve Idx P U
    (fun X i ↦ X.property i) (fun X _ ↦ X.property) (originalOppositeRealizationMap I)
  change supportedEnrichedDiagonalNerve Idx P U (fun X _ ↦ X.property) ≫ _ = _ at h'
  unfold evaluatedDiagonal
  rw [← h', ← Category.assoc]
  have h'' : simplicialNerveMapOfEnrichedFunctor.{u,u + 1} (U).FullSubcategory
      (diagonalFunctor (I := I) (C := C)) = supportedEnrichedDiagonalNerve Idx P U
      (fun X _ ↦ X.property) := rfl
  rw [← h'', ← Category.assoc (coefficientNerveIso (C := C)).hom, ← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

variable (hK : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)

private abbrev coefficientObject (W : C) : (U).FullSubcategory :=
  ⟨originalRepresentable W, covariantRepresentableProperty hK W⟩

private abbrev coefficientVertex (W : C) : coefficientNerve (C := C) _⦋0⦌ :=
  (coherentNerveVertexEquiv (coefficientCategory (C := C))).symm (coefficientObject hK W)

private theorem coefficientVertex_label (W : C) :
    coherentNerveVertexEquiv (coefficientCategory (C := C)) (coefficientVertex hK W) =
      coefficientObject hK W :=
  (coherentNerveVertexEquiv (coefficientCategory (C := C))).apply_symm_apply _

private theorem liftedDiagonal_vertex (W : C) :
    (simplicialNerveFunctor.map (liftedDiagonal (I := I) (C := C))).app _ (coefficientVertex hK W) =
      originalTestVertex (I := I) hK W := by
  apply (coherentNerveVertexEquiv (evaluationEnrichedCategory Idx P)).injective
  rw [coherentNerveVertexEquiv_naturality, coefficientVertex_label, diagramVertex_label]
  rfl

include hK in
private theorem diagonalToReplacement_kan {R : OppositePresheafDiagrams I C}
    (hR : letI : ModelCategory (OppositePresheafDiagrams I C) :=
      (nativeInjective (I := I) (C := C)).model; IsFibrant R) (W : C) :
    (diagramEnrichedHom (V := SSet.{u}) (C := Iᵒᵖ) (A := Presheaves Opp) (testDiagonal (I := I)
        W).toEnrichedFunctor R.toEnrichedFunctor).KanComplex :=
  (originalDiagramReplacementHomData Opp Idx (X := testDiagonal (I := I) W) (Y := R)
    (fun _ ↦ (covariantRepresentableProperty hK W).2) hR).literalHomKan

private theorem kan_of_iso {A B : SSet.{u}} (e : A ≅ B) (h : B.KanComplex) : A.KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  obtain ⟨g, hg⟩ := (kanComplex_iff_hornFilling _).1 h n i (f ≫ e.hom)
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

private abbrev coefficientHomIso (W V : C) :
    (originalRepresentable W ⟶[SSet.{u}] originalRepresentable V) ≅ (V ⟶[SSet.{u}] W) :=
  SimplicialPresheaf.nativeYonedaIso (B := Opp) (op W) (originalRepresentable V)

private theorem geometricWeakEquivalence_iff_localizedIso {A B : SSet.{u}} (f : A ⟶ B) :
    simplicialGeometricWeakEquivalences f ↔ IsIso ((GQ).map f) :=
  ⟨Localization.inverts GQ _ f, geometric_of_isIso_localized f⟩

private theorem coefficientHom_kan (X Y : coefficientCategory (C := C)) :
    (X ⟶[SSet.{u+1}] Y).KanComplex := by
  let M := coefficientProjectiveModel Opp
  let : ModelCategory (Presheaves Opp) := M.model
  let : IsCofibrant X.obj := X.property.2.1
  let : IsFibrant Y.obj := Y.property.2.2
  exact (kanComplex_ulift_iff _).2
    ((nativePresheafTensors Opp).nativeKanHom (nativePresheafCotensors Opp) M.compatible X.obj Y.obj)

private theorem coefficientNerve_kan :
    (coefficientNerve (C := C)).Quasicategory :=
  nerve_quasicategory_of_locallyKan _ coefficientHom_kan

private theorem coefficientTarget_quasicategory :
    (T).Quasicategory := by
  let : (simplicialNerveFunctor.obj (simplicialEnrichmentULift.{u,u + 1}
      (ForgetEnrichment SSet.{u} (U).FullSubcategory))).Quasicategory := coefficientNerve_kan
  exact quasicategory_of_iso (coefficientNerveIso (C := C)).symm

private theorem coefficientVertexIso_of_representative
    (hK : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)
    (Y : (U).FullSubcategory) :
    ∃ W : C, Nonempty (SSet.HomotopyCategory.mk (coefficientVertex hK W) ≅
      SSet.HomotopyCategory.mk ((coherentNerveVertexEquiv (coefficientCategory (C := C))).symm Y)) := by
  let M := coefficientProjectiveModel Opp
  let : ModelCategory (Presheaves Opp) := M.model
  let Q := (weakEquivalences (Presheaves Opp)).Q
  obtain ⟨W, ⟨e⟩⟩ := Y.property.1
  let X := coefficientObject hK W
  let : IsCofibrant X.obj := X.property.2.1
  let : IsFibrant Y.obj := Y.property.2.2
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization Q X.obj Y.obj e.hom
  let : IsIso (Q.map f) := hf.symm ▸ inferInstanceAs (IsIso e.hom)
  let : WeakEquivalence f := (weakEquivalence_iff_localization_isIso f).2 inferInstance
  let E := coefficientCategory (C := C)
  let x := coefficientVertex hK W
  let y := (coherentNerveVertexEquiv E).symm Y
  have hx : coherentNerveVertexEquiv E x = X := coefficientVertex_label hK W
  have hy : coherentNerveVertexEquiv E y = Y := (coherentNerveVertexEquiv E).apply_symm_apply _
  let p : 𝟙_ SSet.{u} ⟶ (X.obj ⟶[SSet.{u}] Y.obj) := eHomEquiv SSet.{u} f
  let l : 𝟙_ SSet.{u+1} ⟶ @EnrichedCategory.Hom SSet.{u+1} _ _ E _ X Y :=
    Functor.LaxMonoidal.ε L ≫ (L).map p
  let edge : Edge x y := coherentNerveSimplicialEdgeOfPoint
    (l ≫ eqToHom (congrArg₂ (fun a b : E ↦ a ⟶[SSet.{u+1}] b) hx.symm hy.symm))
  have hpre (Z : E) :
      simplicialGeometricWeakEquivalences (nativePrecompose
        (l ≫ eqToHom (congrArg₂ (fun a b : E ↦ a ⟶[SSet.{u+1}] b) hx.symm hy.symm)) Z) := by
    have step (a b : E) (ha : a = X) (hb : b = Y) :
        simplicialGeometricWeakEquivalences (nativePrecompose
          (l ≫ eqToHom (congrArg₂ (fun a b : E ↦ a ⟶[SSet.{u+1}] b) ha.symm hb.symm)) Z) := by
      subst a b
      rw [eqToHom_refl, Category.comp_id]
      change simplicialGeometricWeakEquivalences (nativePrecompose (C := E)
        (Functor.LaxMonoidal.ε L ≫ (L).map p) Z)
      rw [nativePrecompose_ulift.{u,u+1} (B := (U).FullSubcategory) (b := X) (c := Y) p Z]
      let : IsCofibrant Y.obj := Y.property.2.1
      let : IsFibrant Z.obj := Z.property.2.2
      exact (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
        ((nativePresheafTensors Opp).nativePrecompose_weakEquivalence (nativePresheafCotensors Opp)
          M.compatible Z.obj f)
    exact step _ _ hx hy
  let : (coefficientNerve (C := C)).Quasicategory := coefficientNerve_kan
  have h₁ := hpre (coherentNerveVertexEquiv E x)
  have h₂ := hpre (coherentNerveVertexEquiv E y)
  obtain ⟨inv⟩ := coherentNerveEdge_invStruct_of_nativePrecompose (A := E) coefficientHom_kan edge
    (by simpa only [edge, coherentNerveEdgePoint_ofPoint] using h₁)
    (by simpa only [edge, coherentNerveEdgePoint_ofPoint] using h₂)
  exact ⟨W, ⟨⟨SSet.HomotopyCategory.homMk edge, SSet.HomotopyCategory.homMk inv.inv,
    (SSet.HomotopyCategory.homMk_comp_homMk inv.homInvId).trans (SSet.HomotopyCategory.homMk_id _),
    (SSet.HomotopyCategory.homMk_comp_homMk inv.invHomId).trans (SSet.HomotopyCategory.homMk_id _)⟩⟩⟩


private theorem literalYoneda_vertex (W : C) :
    (liftedNerveMap (supportedCovariantYoneda hK)).app (op ⦋0⦌)
        (⟨(simplicialNerveVertexEquiv Cᵒᵖ).symm (op W)⟩ :
          ((L).obj (SimplicialNerve Cᵒᵖ)) _⦋0⦌) =
      (coefficientNerveIso (C := C)).hom.app _ (coefficientVertex hK W) := by
  apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} (U).FullSubcategory)).injective
  rw [simplicialNerveEnrichmentULiftIso_vertex]
  change _ = coherentNerveVertexEquiv (coefficientCategory (C := C)) (coefficientVertex hK W)
  rw [coefficientVertex_label]
  rfl

private theorem literalYoneda_categoricalEquivalence :
    SSet.categoricalEquivalences (liftedNerveMap (supportedCovariantYoneda hK)) := by
  let Y := liftedNerveMap (supportedCovariantYoneda hK)
  let : ∀ x y : Cᵒᵖ, (x ⟶[SSet.{u}] y).KanComplex := fun x y ↦ hK y.unop x.unop
  let : ((L).obj (SimplicialNerve Cᵒᵖ)).Quasicategory :=
    (quasicategory_ulift_iff _).2 (SimplicialNerve.quasicategory Cᵒᵖ)
  let : (T).Quasicategory := coefficientTarget_quasicategory
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse Y).2
  refine ⟨?_, (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap Y).1
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap Y).2
      (fun x y ↦ ?_))⟩
  · constructor
    intro v
    let J := coefficientNerveIso (C := C)
    let v' := J.inv.app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv v)
    let A := coherentNerveVertexEquiv (coefficientCategory (C := C)) v'
    obtain ⟨W, ⟨e⟩⟩ := coefficientVertexIso_of_representative hK A
    let w : ((L).obj (SimplicialNerve Cᵒᵖ)) _⦋0⦌ :=
      ⟨(simplicialNerveVertexEquiv Cᵒᵖ).symm (op W)⟩
    refine ⟨SSet.HomotopyCategory.mk w, ⟨?_⟩⟩
    have h₁ : (SSet.mapHomotopyCategory Y).obj (SSet.HomotopyCategory.mk w) =
        (SSet.mapHomotopyCategory J.hom).obj (SSet.HomotopyCategory.mk (coefficientVertex hK W)) :=
      congrArg SSet.HomotopyCategory.mk (literalYoneda_vertex hK W)
    have h₂ : (SSet.mapHomotopyCategory J.hom).obj (SSet.HomotopyCategory.mk
        ((coherentNerveVertexEquiv (coefficientCategory (C := C))).symm A)) = v := by
      apply SSet.HomotopyCategory.objEquiv.injective
      change J.hom.app _ ((coherentNerveVertexEquiv (coefficientCategory (C := C))).symm A) =
        SSet.HomotopyCategory.objEquiv v
      rw [show (coherentNerveVertexEquiv (coefficientCategory (C := C))).symm A = v' from
        Equiv.symm_apply_apply _ _]
      exact Iso.inv_hom_id_app_apply J _ _
    exact eqToIso h₁ ≪≫ (SSet.mapHomotopyCategory J.hom).mapIso e ≪≫ eqToIso h₂

  · let a := coherentNerveVertexEquiv (EnrichedCat.of SSet.{u} Cᵒᵖ) x.down
    let b := coherentNerveVertexEquiv (EnrichedCat.of SSet.{u} Cᵒᵖ) y.down
    have h := isIso_rightMappingSpaceMap_liftedSimplicialNerveMap
      (A := EnrichedCat.of SSet.{u} Cᵒᵖ) (supportedCovariantYoneda hK) x y
      (SimplicialPresheaf.nativeYoneda_map_isIso (B := Opp) a b)
    change IsIso (HigherToposTheory.rightMappingSpaceMap Y x y) at h
    exact hasSimplicialHomotopyInverse_of_isIso _


variable (c : StrictEnrichedCocone F)
  {R : OppositePresheafDiagrams I C} (r : originalOppositeRepresentableDiagram F ⟶ R)
  (hr : letI : ModelCategory (OppositePresheafDiagrams I C) :=
      (nativeInjective (I := I) (C := C)).model; trivialCofibrations (OppositePresheafDiagrams I C) r)
  (hR : letI : ModelCategory (OppositePresheafDiagrams I C) :=
      (nativeInjective (I := I) (C := C)).model; IsFibrant R)

private abbrev oppositeNerveCone :=
  oppositeCoconeDiagram c.nerve ≫ (simplicialNerveOppositeIso C).hom

private abbrev liftedOppositeNerveCone :=
  (printedYonedaLiftedConeIso (SimplicialNerve I).op).inv ≫ (L).map (oppositeNerveCone c)

private abbrev oppositeNerveVertex (W : C) : ((L).obj (SimplicialNerve Cᵒᵖ)) _⦋0⦌ :=
  ⟨(simplicialNerveVertexEquiv Cᵒᵖ).symm (op W)⟩

private theorem liftedOppositeNerveCone_apex :
    simplicialLeftConePoint.app ((L).obj (SimplicialNerve I).op) ≫ liftedOppositeNerveCone c =
      SSet.const (oppositeNerveVertex c.pt) := by
  let N := SimplicialNerve I
  let e := oppositeUnderJoinSimplexIso N ⦋0⦌
  let l := printedYonedaLiftedConeIso N.op
  let p := uliftStdIso.{u, u+1} ⦋0⦌
  have ha : simplicialLeftConePoint.app N.op ≫ e.inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (simplicialRightConePoint.app N) := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    have hp := oppositeUnderJoinSimplexIso_free N ⦋0⦌
    change SSet.opFunctor.map (simplicialRightConePoint.app N) ≫ e.hom =
      (stdSimplex.opIso ⦋0⦌).hom ≫ simplicialLeftConePoint.app N.op at hp
    rw [hp, Iso.inv_hom_id_assoc]
  have hsmall : simplicialLeftConePoint.app N.op ≫ oppositeNerveCone c =
      SSet.yonedaEquiv.symm (oppositeNerveVertex c.pt).down := by
    change simplicialLeftConePoint.app N.op ≫ ((e.inv ≫ SSet.opFunctor.map c.nerve) ≫
      (simplicialNerveOppositeIso C).hom) = _
    rw [← Category.assoc, ← Category.assoc, ha, Category.assoc (stdSimplex.opIso ⦋0⦌).inv,
      ← Functor.map_comp, c.nerve_apex, Category.assoc]
    apply SSet.yonedaEquiv.injective
    apply (simplicialNerveVertexEquiv Cᵒᵖ).injective
    rfl
  have hlarge : simplicialLeftConePoint.app ((L).obj N.op) ≫ l.inv =
      p.inv ≫ (L).map (simplicialLeftConePoint.app N.op) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    have hl := uliftStdJoinIso_inl.{u, u+1} ⦋0⦌ N.op
    change (L).map (simplicialLeftConePoint.app N.op) ≫ l.hom =
      p.hom ≫ simplicialLeftConePoint.app ((L).obj N.op) at hl
    rw [hl, Iso.inv_hom_id_assoc]
  change simplicialLeftConePoint.app ((L).obj N.op) ≫ l.inv ≫ _ = _
  rw [← Category.assoc, hlarge, Category.assoc, ← (L).map_comp, hsmall, SSet.yonedaEquiv_symm_zero]
  rfl


private abbrev evaluatedReplacementPostcompose [((functorSimplicialSet K T)).Quasicategory] (W : C) :=
  rightMappingSpacePostcompose ((Ev).app _ (originalTestVertex (I := I) hK W))
    (originalEvaluatedReplacementEdge c hK r hr hR)

private theorem testDiagonal_obj_eq (W : C) :
    (diagonalRepresentableObject (I := I) hK W).obj = testDiagonal (I := I) W := by
  rfl

include hK in
private theorem testDiagonal_kan_explicit (W V : C) :
    (diagramEnrichedHom (V := SSet.{u}) (C := Iᵒᵖ) (A := Presheaves Opp) (testDiagonal (I := I)
        W).toEnrichedFunctor (testDiagonal (I := I) V).toEnrichedFunctor).KanComplex :=
  diagonalHom_kan (J := Iᵒᵖ) (A := Presheaves Opp) (originalRepresentable W) (originalRepresentable V)
    (kan_of_iso (coefficientHomIso W V) (hK V W))

private theorem testDiagonal_kan_enr (W V : C) :
    ((diagonalRepresentableObject (I := I) hK W).obj ⟶[SSet.{u}]
      (diagonalRepresentableObject (I := I) hK V).obj).KanComplex := by
  rw [testDiagonal_obj_eq, testDiagonal_obj_eq]
  exact testDiagonal_kan_explicit (I := I) hK W V

set_option maxHeartbeats 2500000 in
/-- Postcomposition by the evaluated replacement edge, preceded by the
evaluated diagonal, is the native Hom test on the original cone. The two
vertical identifications are made in the geometric localization. -/
private theorem originalEvaluatedReplacement_homLimit_square
    [ModelCategory SmallSimplicialCategory.{u}]
    (hc : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (hw : weakEquivalences SmallSimplicialCategory.{u} = JoyalBergner.bergnerWeakEquivalences)
    (hI : ∀ x y : I, (x ⟶[SSet.{u}] y).KanComplex)
    [(T).Quasicategory] [(functorSimplicialSet K T).Quasicategory] (W : C) :
    let x := coefficientVertex hK W
    let y := coefficientVertex hK c.pt
    let a := originalTestVertex (I := I) hK W
    let d := originalReplacementVertex hK r hr hR
    let m := LeanFormalizations.Quasicategories.rightMappingSpaceMap (evaluatedDiagonal (I := I) (C := C)) x y ≫
      eqToHom (congrArg₂ (fun s t ↦ RM s t)
        (congrArg ((Ev).app (op ⦋0⦌)) (liftedDiagonal_vertex (I := I) hK W))
        (congrArg ((Ev).app (op ⦋0⦌)) (liftedDiagonal_vertex (I := I) hK c.pt)))
    ∃ (e : (GQ).obj ((L).obj (c.pt ⟶[SSet.{u}] W)) ≅ (GQ).obj (RM x y))
      (e' : (GQ).obj ((L).obj (SimplicialPresheaf.strictLimit (evaluatedReplacementDiagram R W))) ≅
        (GQ).obj (RM ((Ev).app _ a) ((Ev).app _ d))),
      e.hom ≫ (GQ).map m ≫ (GQ).map (evaluatedReplacementPostcompose hK c r hr hR W) =
        (GQ).map ((L).map (c.homLimitComparison W (evaluateOriginalReplacement F r W))) ≫ e'.hom := by
  intro x y a d m
  let D := liftedDiagonal (I := I) (C := C)
  let b := originalTestVertex (I := I) hK c.pt
  let E := evaluationEnrichedCategory Idx P
  let X := diagonalRepresentableObject (I := I) hK W
  let Y := diagonalRepresentableObject (I := I) hK c.pt
  let Z := originalFibrantReplacementObject hK r hr hR
  let α : Y.obj ⟶ Z.obj := c.originalReplacementTransformation r
  have hXY := testDiagonal_kan_enr (I := I) hK W c.pt
  have hab := literalKanHom Idx P (E := X) (F := Y) hXY
  have had := literalKanHom Idx P (E := X) (F := Z) (diagonalToReplacement_kan hK hR W)
  have hbd := literalKanHom Idx P (E := Y) (F := Z) (diagonalToReplacement_kan hK hR c.pt)
  have hb := literalHomIso Idx P (E := X) (F := Y) hXY
  obtain ⟨hd, hdIso⟩ := originalOppositeDiagonalReplacement_evaluation_isIso hc hw hK hI W r hr hR
  have hs := originalEvaluatedReplacement_square c hK r hr hR W hab had hbd hb hd
  let source := coefficientHomIso W c.pt
  let target := evaluatedReplacementHomLimitIso R W
  have hsrc : (coherentNerveVertexEquiv (coefficientCategory (C := C)) x ⟶[SSet.{u+1}]
      coherentNerveVertexEquiv (coefficientCategory (C := C)) y).KanComplex := by
    rw [coefficientVertex_label, coefficientVertex_label]
    apply (kanComplex_ulift_iff _).2
    exact kan_of_iso source (hK c.pt W)
  let hb₀ : IsIso (coherentNerveRightMappingToHom x y) := isIso_coherentNerveRightMappingToHom x y
  let e₀ := (GQ).mapIso ((L).mapIso source.symm)
  let f := namedHomComparison (B := coefficientCategory (C := C)) (coefficientObject hK W) (coefficientObject hK c.pt)
  let : IsIso f := by
    unfold f namedHomComparison
    change IsIso (coherentNerveRightMappingToHom x y ≫ _)
    infer_instance
  let e : (GQ).obj ((L).obj (c.pt ⟶[SSet.{u}] W)) ≅ (GQ).obj (RM x y) :=
    e₀ ≪≫ (asIso f).symm
  let e'₀ := (GQ).mapIso ((L).mapIso target.symm)
  let e'₁ := (GQ).mapIso (eqToIso (congrArg₂ (fun v w : E ↦ v ⟶[SSet.{u+1}] w)
    (diagramVertex_label Idx P X).symm (diagramVertex_label Idx P Z).symm))
  let e' : (GQ).obj ((L).obj (SimplicialPresheaf.strictLimit (evaluatedReplacementDiagram R W))) ≅
      (GQ).obj (RM ((Ev).app _ a) ((Ev).app _ d)) :=
    e'₀ ≪≫ e'₁ ≪≫ asIso (evaluatedEnrichedHom Ev a d hd)
  refine ⟨e, e', ?_⟩
  let δ : (originalRepresentable W ⟶[SSet.{u}] originalRepresentable c.pt) ⟶
      (X.obj ⟶[SSet.{u}] Y.obj) :=
    diagonalHom Iᵒᵖ (A := Presheaves Opp) (originalRepresentable W)
      (originalRepresentable c.pt)
  let j₀ := eqToHom (congrArg₂ (fun v w : E ↦ v ⟶[SSet.{u+1}] w)
      (diagramVertex_label Idx P X).symm (diagramVertex_label Idx P Y).symm)
  have hΔ : e.hom ≫ (GQ).map m =
      (GQ).map ((L).map (source.inv ≫ δ)) ≫ (GQ).map j₀ ≫ evaluatedEnrichedHom Ev a b hb := by
    have hD := namedHomComparison_evaluation_at D Ev (coefficientObject hK W)
      (coefficientObject hK c.pt) (liftedDiagonal_vertex hK W) (liftedDiagonal_vertex hK c.pt)
      (diagramVertex_label Idx P X) (diagramVertex_label Idx P Y) rfl rfl hb₀ hb
    have he : e.hom = (GQ).map ((L).map source.inv) ≫ inv f := rfl
    rw [he, Category.assoc]
    unfold m
    unfold f evaluatedDiagonal
    rw [(GQ).map_comp, hD]
    change (GQ).map ((L).map source.inv) ≫ (GQ).map ((L).map δ) ≫
      (GQ).map (eqToHom rfl) ≫ (GQ).map j₀ ≫ evaluatedEnrichedHom Ev a b hb = _
    rw [eqToHom_refl, (GQ).map_id, Category.id_comp, ← (GQ).map_comp_assoc, ← (L).map_comp]
  rw [reassoc_of% hΔ, hs]
  let l := eqToHom (congrArg₂ (fun v w : E ↦ v ⟶[SSet.{u+1}] w)
    (diagramVertex_label Idx P X) (diagramVertex_label Idx P Y))
  let k := eqToHom (congrArg₂ (fun v w : E ↦ v ⟶[SSet.{u+1}] w)
    (diagramVertex_label Idx P X).symm (diagramVertex_label Idx P Z).symm)
  let w := eHomWhiskerLeft SSet.{u} X.obj α
  have hl : j₀ ≫ l = 𝟙 _ := eqToHom_trans _ _
  have hp : j₀ ≫ enrichedHomPostcompose (coherentNerveVertexEquiv E a)
      (nativeTransformationPoint Idx P α) = (L).map w ≫ k := by
    rw [nativeTransformationPostcompose_eq Idx P X (F := Y) (G := Z) α]
    change j₀ ≫ l ≫ (L).map w ≫ k = _
    rw [← Category.assoc j₀, hl, Category.id_comp]
  have h := evaluatedReplacementHomLimit_comparison c r W
  let g := c.homLimitComparison W (evaluateOriginalReplacement F r W)
  have hc' : (source.inv ≫ δ) ≫ w = g ≫ target.inv := by
    have h' : (source.inv ≫ δ) ≫ w ≫ target.hom = g := by
      rw [Category.assoc source.inv]
      exact h
    let p := source.inv ≫ δ
    have hi : w ≫ target.hom ≫ target.inv = w :=
      (congrArg (w ≫ ·) target.hom_inv_id).trans (Category.comp_id w)
    calc
      p ≫ w = p ≫ w ≫ target.hom ≫ target.inv := (congrArg (p ≫ ·) hi).symm
      _ = (p ≫ w ≫ target.hom) ≫ target.inv := by simp only [Category.assoc]
      _ = g ≫ target.inv := congrArg (· ≫ target.inv) h'
  rw [← (GQ).map_comp_assoc j₀, hp, (GQ).map_comp, Category.assoc,
    ← (GQ).map_comp_assoc ((L).map (source.inv ≫ δ)), ← (L).map_comp, hc',
    (L).map_comp, (GQ).map_comp, Category.assoc]
  have he' : e'.hom =
      (GQ).map ((L).map target.inv) ≫ (GQ).map k ≫ evaluatedEnrichedHom Ev a d hd := rfl
  rw [he']

private abbrev evaluatedDiagonalTestMap (W : C) :=
  LeanFormalizations.Quasicategories.rightMappingSpaceMap (evaluatedDiagonal (I := I) (C := C))
    (coefficientVertex hK W) (coefficientVertex hK c.pt) ≫
      eqToHom (congrArg₂ (fun s t ↦ RM s t)
        (congrArg ((Ev).app (op ⦋0⦌)) (liftedDiagonal_vertex (I := I) hK W))
        (congrArg ((Ev).app (op ⦋0⦌)) (liftedDiagonal_vertex (I := I) hK c.pt)))

private theorem evaluatedDiagonal_replacementTest_iff
    [ModelCategory SmallSimplicialCategory.{u}]
    (hc : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (hw : weakEquivalences SmallSimplicialCategory.{u} = JoyalBergner.bergnerWeakEquivalences)
    (hI : ∀ x y : I, (x ⟶[SSet.{u}] y).KanComplex)
    [HasTerminal (Presheaves (EnrichedCat.of SSet.{u} I))]
    [(T).Quasicategory] [(functorSimplicialSet K T).Quasicategory] (W : C) :
    IsIso (toKanHomotopyCategory.map
      (evaluatedDiagonalTestMap hK c W ≫ evaluatedReplacementPostcompose hK c r hr hR W)) ↔
        simplicialGeometricWeakEquivalences
          (c.homLimitComparison W (evaluatedOriginalHomReplacement r hr hR W).hom) := by
  obtain ⟨e, e', h⟩ := originalEvaluatedReplacement_homLimit_square hK c r hr hR hc hw hI W
  let f := evaluatedDiagonalTestMap hK c W ≫ evaluatedReplacementPostcompose hK c r hr hR W
  let g := c.homLimitComparison W (evaluateOriginalReplacement F r W)
  change IsIso (toKanHomotopyCategory.map f) ↔ simplicialGeometricWeakEquivalences g
  rw [← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    geometricWeakEquivalence_iff_localizedIso,
    ← simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u,u+1} g,
    geometricWeakEquivalence_iff_localizedIso,
    ← isIso_comp_left_iff e.hom, ← isIso_comp_right_iff _ e'.hom, (GQ).map_comp]
  rw [h]

private theorem evaluatedDiagonal_representableTest_iff_replacementTest
    [(T).Quasicategory] [(functorSimplicialSet K T).Quasicategory] (W : C) :
    IsIso (toKanHomotopyCategory.map
      (evaluatedDiagonalTestMap hK c W ≫
        rightMappingSpacePostcompose ((Ev).app _ (originalTestVertex (I := I) hK W))
          (originalEvaluatedRepresentableEdge c hK))) ↔
    IsIso (toKanHomotopyCategory.map
      (evaluatedDiagonalTestMap hK c W ≫ evaluatedReplacementPostcompose hK c r hr hR W)) := by
  let X := diagonalRepresentableObject (I := I) hK c.pt
  let Y := originalRepresentableDiagramObject (F := F) hK
  let Z := originalFibrantReplacementObject hK r hr hR
  let M := coefficientProjectiveModel Opp
  let : ModelCategory (Presheaves Opp) := M.model
  let f := c.originalRepresentableTransformation
  have hweak : EnrichedFunctorCategory.diagramWeakEquivalences (V := SSet.{u})
      (C := Iᵒᵖ) (A := Presheaves Opp) r :=
    (nativeInjective (I := I) (C := C)).weakEquivalences_eq ▸ hr.2
  obtain ⟨t⟩ := evaluatedTransformationEdge_comp Idx P (originalOppositeRealizationMap I)
    U (fun G i ↦ G.property i) (X := X) (Y := Y) (Z := Z) f r
  obtain ⟨i⟩ := evaluatedTransformation_invStruct_of_componentwise Idx P U (fun G i ↦ G.property i)
    (originalOppositeRealizationMap I) (nativePresheafTensors Opp) (nativePresheafCotensors Opp)
    M.compatible (fun a ↦ a.property.2) (F := Y) (G := Z) r hweak
  let x := (Ev).app (op ⦋0⦌) (originalTestVertex (I := I) hK W)
  let p := rightMappingSpacePostcompose x (originalEvaluatedRepresentableEdge c hK)
  let q := rightMappingSpacePostcompose x (evaluatedTransformationEdge Idx P U (fun G i ↦ G.property i)
    (originalOppositeRealizationMap I) (F := Y) (G := Z) r)
  let H := toKanHomotopyCategory.{u+1}
  have hp : H.map p ≫ H.map q = H.map (evaluatedReplacementPostcompose hK c r hr hR W) :=
    rightMappingSpacePostcompose_comp_in_homotopyCategory x t
  let : IsIso (H.map q) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (geometric_of_isIso_localized _ (isIso_geometric_rightMappingSpacePostcompose x i))
  let m := evaluatedDiagonalTestMap hK c W
  let p' := evaluatedReplacementPostcompose hK c r hr hR W
  change IsIso (H.map (m ≫ p)) ↔ IsIso (H.map (m ≫ p'))
  have h : H.map (m ≫ p') = H.map (m ≫ p) ≫ H.map q := by
    rw [H.map_comp m p', ← hp, ← Category.assoc, ← H.map_comp]
  rw [h, isIso_comp_right_iff]

/-- The limit test in the opposite variance is transported along the literal
supported Yoneda map. The comparison uses the full supplied cylinder
equality and the evaluation of the original enriched diagonal. -/
private theorem nerveColimit_iff_evaluatedRepresentableTest
    (hCylinder : OriginalThinCylinderEquality c hK)
    [(T).Quasicategory] [(functorSimplicialSet K T).Quasicategory] :
    IsColimitDiagram c.nerve ↔ ∀ W : C,
      IsIso (toKanHomotopyCategory.map
        (evaluatedDiagonalTestMap hK c W ≫
          rightMappingSpacePostcompose ((Ev).app _ (originalTestVertex (I := I) hK W))
            (originalEvaluatedRepresentableEdge c hK))) := by
  let : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex := hK
  let : ∀ x y : Cᵒᵖ, (x ⟶[SSet.{u}] y).KanComplex := fun x y ↦ hK y.unop x.unop
  let : (SimplicialNerve C).Quasicategory := SimplicialNerve.quasicategory C
  let : (SimplicialNerve Cᵒᵖ).Quasicategory := SimplicialNerve.quasicategory Cᵒᵖ
  let : (SimplicialNerve C).op.Quasicategory := quasicategory_op
  let A := (L).obj (SimplicialNerve Cᵒᵖ)
  let : A.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (functorSimplicialSet K A).Quasicategory := functorSimplicialSet_quasicategory K A
  let : (coefficientNerve (C := C)).Quasicategory := coefficientNerve_kan
  let q := liftedOppositeNerveCone c
  let j : coefficientNerve (C := C) ⟶ (T) := (coefficientNerveIso (C := C)).hom
  let Y := liftedNerveMap (supportedCovariantYoneda hK)
  let Y' := (ihom K).map Y
  let δA : A ⟶ functorSimplicialSet K A := curry (snd K A)
  let δT : (T) ⟶ functorSimplicialSet K T := curry (snd K T)
  let e := cylinderEdge q (oppositeNerveVertex c.pt) (liftedOppositeNerveCone_apex c)
    (leftConeCylinder K) (leftConeCylinder_source K) (leftConeCylinder_target K)
  let E := originalEvaluatedRepresentableEdge c hK
  have he : SSet.yonedaEquiv.symm e.edge = curry (leftConeCylinder K ≫ q) :=
    Equiv.symm_apply_apply _ _
  have hY : SimplicialMap.IsCategoricalEquivalence Y :=
    .of_categoricalEquivalences _ (literalYoneda_categoricalEquivalence hK)
  have hY' : SimplicialMap.IsCategoricalEquivalence Y' := hY.functorSimplicialSet_postcomp K
  have hj : SimplicialMap.IsCategoricalEquivalence j := .of_isIso _
  have hde := evaluatedDiagonal_eq (I := I) (C := C)
  have hAt (W : C) : (j ≫ δT).app (op ⦋0⦌) (coefficientVertex hK W) =
      (Ev).app _ (originalTestVertex (I := I) hK W) := by
    rw [← hde]
    exact congrArg ((Ev).app (op ⦋0⦌)) (liftedDiagonal_vertex (I := I) hK W)
  have hVertex (W : C) : Y.app (op ⦋0⦌) (oppositeNerveVertex W) =
      j.app _ (coefficientVertex hK W) := literalYoneda_vertex hK W
  have heMap : (e.map Y').edge = E.edge := by
    apply SSet.yonedaEquiv.symm.injective
    calc
      SSet.yonedaEquiv.symm (e.map Y').edge = SSet.yonedaEquiv.symm e.edge ≫ Y' :=
        (SSet.yonedaEquiv_symm_comp e.edge Y').symm
      _ = curry (leftConeCylinder K ≫ q) ≫ Y' := congrArg (· ≫ Y') he
      _ = originalThinYonedaConeArrow c hK := by
        change curry (leftConeCylinder K ≫ q) ≫ (ihom K).map Y =
          curry (leftConeCylinder K ≫ originalThinYonedaCone c hK)
        rw [← curry_natural_right, Category.assoc]
        rfl
      _ = SSet.yonedaEquiv.symm E.edge := hCylinder.symm
  have hNerve : IsColimitDiagram c.nerve ↔ IsLimitDiagram q := calc
    IsColimitDiagram c.nerve ↔ IsLimitDiagram (oppositeCoconeDiagram c.nerve) :=
      isColimitDiagram_iff_isLimitDiagram_opposite _
    _ ↔ IsLimitDiagram (oppositeNerveCone c) :=
      (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
        (.of_isIso (simplicialNerveOppositeIso C).hom) (oppositeCoconeDiagram c.nerve)).symm
    _ ↔ IsLimitDiagram q := isLimitDiagram_iff_uliftOriginalCone _
  rw [hNerve, limitPostcompositionCriterion q (oppositeNerveVertex c.pt) (liftedOppositeNerveCone_apex c)
    (leftConeCylinder K) (leftConeCylinder_source K) (leftConeCylinder_target K) e he]
  let w : C ≃ A _⦋0⦌ := {
    toFun := oppositeNerveVertex
    invFun := fun z ↦ (simplicialNerveVertexEquiv Cᵒᵖ z.down).unop
    left_inv := fun W ↦ congrArg Opposite.unop ((simplicialNerveVertexEquiv Cᵒᵖ).apply_symm_apply (op W))
    right_inv := fun z ↦ ULift.ext ((simplicialNerveVertexEquiv Cᵒᵖ).symm_apply_apply z.down) }
  let test (x : A _⦋0⦌) := IsIso (toKanHomotopyCategory.map
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap δA x (oppositeNerveVertex c.pt) ≫
      rightMappingSpacePostcompose (δA.app _ x) e))
  have hw : (∀ x, test x) ↔ ∀ W : C, test (w W) :=
    ⟨fun h W ↦ h (w W), fun h x ↦ w.apply_symm_apply x ▸ h (w.symm x)⟩
  change (∀ x, test x) ↔ _
  rw [hw]
  apply forall_congr'
  intro W
  let a := w W
  let b := oppositeNerveVertex c.pt
  let x := coefficientVertex hK W
  let y := coefficientVertex hK c.pt
  let z := (Ev).app (op ⦋0⦌)
    (diagramVertex Idx P (originalRepresentableDiagramObject (F := F) hK))
  have hz : Y'.app (op ⦋0⦌) _ = z :=
    ((e.map Y').tgt_eq.symm.trans (congrArg (SimplicialObject.δ (functorSimplicialSet K T) 0) heMap)).trans
      E.tgt_eq
  let eY : Edge (δT.app _ (Y.app _ b)) z :=
    E.ofEq ((congrArg (δT.app (op ⦋0⦌)) (hVertex c.pt)).trans (hAt c.pt)).symm rfl
  let eJ : Edge ((j ≫ δT).app _ y) z := E.ofEq (hAt c.pt).symm rfl
  let eD : Edge ((evaluatedDiagonal (I := I) (C := C)).app _ y) z :=
    E.ofEq (congrArg ((Ev).app (op ⦋0⦌)) (liftedDiagonal_vertex (I := I) hK c.pt)).symm rfl
  have heY : (e.map Y').edge = eY.edge := heMap
  have heJ : eY.edge = eJ.edge := rfl
  have heD : eJ.edge = eD.edge := rfl
  refine (postcomposeTest_postcomp δA hY' a b e).trans ?_
  refine (postcomposeTest_congr (constantDiagram_naturality («K» := K) Y) a b
    (e.map Y') eY hz heY).trans ?_
  refine (postcomposeTest_precomp hY δT a b eY).trans ?_
  have hW : Y.app (op ⦋0⦌) a = j.app _ x := hVertex W
  have hP : Y.app (op ⦋0⦌) b = j.app _ y := hVertex c.pt
  have hxy : ∀ (s t : (T) _⦋0⦌) (hs : s = j.app (op ⦋0⦌) x)
      (ht : t = j.app (op ⦋0⦌) y) (f : Edge (δT.app _ t) z),
      f.edge = eJ.edge →
      (IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap δT s t ≫
          rightMappingSpacePostcompose (δT.app _ s) f)) ↔
        IsIso (toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap δT (j.app _ x) (j.app _ y) ≫
            rightMappingSpacePostcompose (δT.app _ (j.app _ x)) eJ))) := by
    intro s t hs ht f hf
    subst s t
    have hh : f = eJ := Edge.ext hf
    subst f
    rfl
  refine (hxy _ _ hW hP eY heJ).trans ?_
  refine (postcomposeTest_precomp (A := coefficientNerve (C := C)) (B := T)
    (F := j) hj δT x y eJ).symm.trans ?_
  refine (postcomposeTest_congr hde.symm x y eJ eD rfl heD).trans ?_
  have hX := congrArg ((Ev).app (op ⦋0⦌)) (liftedDiagonal_vertex (I := I) hK W)
  have hP' := congrArg ((Ev).app (op ⦋0⦌)) (liftedDiagonal_vertex (I := I) hK c.pt)
  rw [evaluatedDiagonalTestMap, Category.assoc]
  exact (postcomposeTest_cast x y hX hP' E eD rfl).symm

section NativeTest

open SimplicialPresheaf

variable {I C : Type u} [SmallCategory I] [SimplicialCategory I]
  [SmallCategory C] [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C}
  (c : StrictEnrichedCocone F)

local notation "B" => EnrichedCat.of SSet I

private theorem homLimitComparison_iff_of_replacements [HasTerminal (Presheaves B)]
    (W : C) (R S : InjectivePresheafReplacement (homConeTarget (F := F) W)) :
    simplicialGeometricWeakEquivalences (c.homLimitComparison W R.hom) ↔
      simplicialGeometricWeakEquivalences (c.homLimitComparison W S.hom) := by
  obtain ⟨M, hC, hW, hF⟩ := exists_nativeInjectivePresheafModel B
  let : ModelCategory (Presheaves B) := M
  let A : Presheaves B := of (homConeTarget (F := F) W)
  let S₀ := c.pt ⟶[SSet.{u}] W
  let d := MorphismProperty.factorizationData (trivialCofibrations (Presheaves B))
    (fibrations (Presheaves B)) (terminal.from A)
  let : IsFibrant d.Z :=
    (isFibrant_iff_of_isTerminal d.p terminalIsTerminal).2 ((fibration_iff _).2 d.hp)
  let : Cofibration d.i := (cofibration_iff _).2 d.hi.1
  let : WeakEquivalence d.i := (weakEquivalence_iff _).2 d.hi.2
  let α := (constantHomConeEquiv S₀ A).symm (c.homStrictCone W)
  have compare (Q₀ : InjectivePresheafReplacement (homConeTarget (F := F) W)) :
      WeakEquivalence ((nativeConstLimitAdjunction B).homEquiv S₀ d.Z (α ≫ d.i)) ↔
        simplicialGeometricWeakEquivalences (c.homLimitComparison W Q₀.hom) := by
    let Z : Presheaves B := of Q₀.diagram
    let j : A ⟶ Z := (homEquivBraidedUnit A Z).symm Q₀.hom
    have hj : asTransformation j = Q₀.hom := (homEquivBraidedUnit A Z).apply_symm_apply _
    let : IsFibrant Z := (isFibrant_iff_of_isTerminal (terminal.from Z) terminalIsTerminal).2
      ((fibration_iff _).2 (hF.symm ▸ Q₀.fibrant))
    let : WeakEquivalence j := (weakEquivalence_iff _).2 (hW.symm ▸ fun i ↦ by
      change simplicialGeometricWeakEquivalences (EnrichedFunctorCategory.component j i)
      rw [← asTransformation_value j i.unop, hj]
      exact Q₀.weakEquivalence i.unop)
    have hα (i : I) : EnrichedFunctorCategory.component α (op i) = (c.homStrictCone W).leg i := by
      have hh := (constantHomConeEquiv S₀ A).apply_symm_apply (c.homStrictCone W)
      have := congrArg (fun t : StrictCone (homConeTarget (F := F) W) S₀ ↦ t.leg i) hh
      exact (asTransformation_value α i).symm.trans this
    have hm : (nativeConstLimitAdjunction B).homEquiv S₀ Z (α ≫ j) = c.homLimitComparison W Q₀.hom := by
      apply strictLimit_hom_ext
      intro i
      simp only [nativeConstLimitAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
      rw [constLimitHomEquiv_projection, component_comp, hα, ← asTransformation_value j i, hj,
        c.homLimitComparison_projection]
      rfl
    have h := nativeStrictLimit_weakEquivalence_iff_of_replacements hC hW d.i j α
    rw [hm] at h
    exact h.trans (weakEquivalence_iff _)
  exact (compare R).symm.trans (compare S)

/-- The canonical mate of the original cocone has the same weak-equivalence test
for any two native injective replacements of its represented Hom presheaf. -/
public theorem conicalReplacementMate_weakEquivalence_iff_of_replacements
    [HasTerminal (Presheaves B)]
    (W : C) (R S : InjectivePresheafReplacement (homConeTarget (F := F) W)) :
    simplicialGeometricWeakEquivalences (c.conicalReplacementMate W R) ↔
      simplicialGeometricWeakEquivalences (c.conicalReplacementMate W S) :=
  (c.conicalReplacementMate_weakEquivalence_iff W R).trans
    ((c.homLimitComparison_iff_of_replacements W R S).trans
      (c.conicalReplacementMate_weakEquivalence_iff W S).symm)

/-- The native homotopy-colimit test may use the actual common replacement
evaluated at each test object. -/
private theorem exhibitsHomotopyColimit_iff_evaluatedOriginalHomReplacement
    [HasTerminal (Presheaves B)]
    {R : OppositePresheafDiagrams I C} (r : originalOppositeRepresentableDiagram F ⟶ R)
    (hr : letI : ModelCategory (OppositePresheafDiagrams I C) :=
        (nativeInjective (I := I) (C := C)).model
      trivialCofibrations (OppositePresheafDiagrams I C) r)
    (hR : letI : ModelCategory (OppositePresheafDiagrams I C) :=
        (nativeInjective (I := I) (C := C)).model
      IsFibrant R) :
    c.ExhibitsHomotopyColimit ↔ ∀ W : C, simplicialGeometricWeakEquivalences
      (c.homLimitComparison W (evaluatedOriginalHomReplacement r hr hR W).hom) := by
  constructor
  · intro h W
    obtain ⟨S, hS⟩ := h W
    exact (homLimitComparison_iff_of_replacements c W S (evaluatedOriginalHomReplacement r hr hR W)).1 hS
  · intro h W
    exact ⟨evaluatedOriginalHomReplacement r hr hR W, h W⟩

end NativeTest

include r hr hR in
private theorem isColimitDiagram_nerve_iff_exhibitsHomotopyColimit_of_replacement
    [ModelCategory SmallSimplicialCategory.{u}]
    (hc : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (hw : weakEquivalences SmallSimplicialCategory.{u} = JoyalBergner.bergnerWeakEquivalences)
    (hI : ∀ x y : I, (x ⟶[SSet.{u}] y).KanComplex)
    [HasTerminal (Presheaves (EnrichedCat.of SSet.{u} I))]
    (hCylinder : OriginalThinCylinderEquality c hK) :
    IsColimitDiagram c.nerve ↔ c.ExhibitsHomotopyColimit := by
  let : (T).Quasicategory := coefficientTarget_quasicategory
  let : (functorSimplicialSet K T).Quasicategory := functorSimplicialSet_quasicategory K T
  exact (nerveColimit_iff_evaluatedRepresentableTest hK c hCylinder).trans
    ((forall_congr' fun W ↦
      (evaluatedDiagonal_representableTest_iff_replacementTest hK c r hr hR W).trans
        (evaluatedDiagonal_replacementTest_iff hK c r hr hR hc hw hI W)).trans
      (exhibitsHomotopyColimit_iff_evaluatedOriginalHomReplacement c r hr hR).symm)

include hK in
/-- HTT 4.2.4.1 on the original strict enriched cocone, using the literal
Yoneda cylinder and the factorization of the original opposite
representable diagram. -/
public theorem isColimitDiagram_nerve_iff_exhibitsHomotopyColimit
    (hI : ∀ x y : I, (x ⟶[SSet.{u}] y).KanComplex) :
    letI : HasTerminal (Presheaves (EnrichedCat.of SSet.{u} I)) := hasTerminal_nativePresheaves _
    IsColimitDiagram c.nerve ↔ c.ExhibitsHomotopyColimit := by
  let : HasTerminal (Presheaves (EnrichedCat.of SSet.{u} I)) := hasTerminal_nativePresheaves _
  obtain ⟨Bergner, _, hc, hw, _⟩ := JoyalBergner.exists_bergnerModelCategory_quillenEquivalence.{u}
  let : ModelCategory SmallSimplicialCategory.{u} := Bergner
  let D := OppositePresheafDiagrams I C
  let : ModelCategory D := (nativeInjective (I := I) (C := C)).model
  let A : D := originalOppositeRepresentableDiagram F
  let d := MorphismProperty.factorizationData (trivialCofibrations D) (fibrations D) (terminal.from A)
  have hd : IsFibrant d.Z :=
    (isFibrant_iff_of_isTerminal d.p terminalIsTerminal).2 ((fibration_iff _).2 d.hp)
  have hCylinder : OriginalThinCylinderEquality c hK := c.originalEvaluatedRepresentableEdge_eq_thinConeArrow hK
  exact isColimitDiagram_nerve_iff_exhibitsHomotopyColimit_of_replacement hK c d.i d.hi hd hc hw hI hCylinder

open SimplicialPresheaf in
include hK in
/-- The nerve of the original strict cocone is a colimit exactly when the point-evaluated
canonical mates are weak equivalences for a supplied family of native injective replacements. -/
public theorem isColimitDiagram_nerve_iff_conicalReplacementMate
    (hI : ∀ x y : I, (x ⟶[SSet.{u}] y).KanComplex) :
    letI : HasTerminal (Presheaves (EnrichedCat.of SSet.{u} I)) := hasTerminal_nativePresheaves _
    ∀ R : (W : C) → InjectivePresheafReplacement (homConeTarget (F := F) W),
      IsColimitDiagram c.nerve ↔
        ∀ W, simplicialGeometricWeakEquivalences (c.conicalReplacementMate W (R W)) := by
  let : HasTerminal (Presheaves (EnrichedCat.of SSet.{u} I)) := hasTerminal_nativePresheaves _
  intro R
  rw [c.isColimitDiagram_nerve_iff_exhibitsHomotopyColimit hK hI]
  constructor
  · intro h W
    obtain ⟨S, hS⟩ := h W
    exact (c.conicalReplacementMate_weakEquivalence_iff_of_replacements W S (R W)).1
      ((c.conicalReplacementMate_weakEquivalence_iff W S).2 hS)
  · intro h W
    exact ⟨R W, (c.conicalReplacementMate_weakEquivalence_iff W (R W)).1 (h W)⟩

end HigherToposTheory.StrictEnrichedCocone

namespace HigherToposTheory.StrictEnrichedCone

variable {I C : Type u} [SmallCategory I] [SimplicialCategory I]
  [SmallCategory C] [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C}

/-- The limit property of the supplied strict cone is the colimit property of
its actual opposite nerve cocone. -/
public theorem isLimitDiagram_nerve_iff_isColimitDiagram_opposite (c : StrictEnrichedCone F)
    (hK : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) :
    IsLimitDiagram c.nerve ↔ IsColimitDiagram c.opposite.nerve := by
  let eI := nerveDoubleOppositeIso I
  let eC := nerveDoubleOppositeIso C
  let q := oppositeCoconeDiagram c.opposite.nerve
  let : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex := hK
  let : (SimplicialNerve C).Quasicategory := SimplicialNerve.quasicategory C
  let : ∀ x y : Cᵒᵖ, (x ⟶[SSet.{u}] y).KanComplex := fun x y ↦ hK y.unop x.unop
  let : (SimplicialNerve Cᵒᵖ).Quasicategory := SimplicialNerve.quasicategory Cᵒᵖ
  let : (SimplicialNerve Cᵒᵖ).op.Quasicategory := quasicategory_op
  change IsLimitDiagram (simplicialLeftConeFunctor.map eI.inv ≫ q ≫ eC.hom) ↔ _
  have h := isLimitDiagram_precomp_iso_iff eI.symm (q ≫ eC.hom)
  exact h.trans ((isLimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso eC.hom) q).trans
      (isColimitDiagram_iff_isLimitDiagram_opposite c.opposite.nerve).symm)

/-- The limit form of HTT 4.2.4.1 for the original strict enriched cone.
The native Hom-presheaf test in this variance is on the supplied cone's
actual opposite cocone. -/
public theorem isLimitDiagram_nerve_iff_exhibitsHomotopyLimit
    (c : StrictEnrichedCone F)
    (hI : ∀ x y : I, (x ⟶[SSet.{u}] y).KanComplex)
    (hK : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{u} Iᵒᵖ)) :=
      hasTerminal_nativePresheaves _
    IsLimitDiagram c.nerve ↔ c.ExhibitsHomotopyLimit :=
  (c.isLimitDiagram_nerve_iff_isColimitDiagram_opposite hK).trans
    (c.opposite.isColimitDiagram_nerve_iff_exhibitsHomotopyColimit
      (fun x y ↦ hK y.unop x.unop) (fun x y ↦ hI y.unop x.unop))

end HigherToposTheory.StrictEnrichedCone
