module

public import HigherToposTheory.Chapter7.WielandHomogeneousAction
public import HigherToposTheory.Chapter7.WielandLoopMappingComparison

import all HigherToposTheory.Chapter7.WielandSingularHomotopyQuotient
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonal

/-!
# The homotopy fixed-point comparison of the Wieland loop spaces

The homogeneous free-space model of the original kernel action gives a
simplicial homotopy fixed-point mapping space using equivariant maps from EG.
The actual smaller-circle singular loop space maps weakly equivalently into
this model, with evaluation at the identity EG vertex agreeing with the
original period-map restriction and the larger-circle mapping comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandProfiniteSite

variable (p : ℕ) [Fact p.Prime] {m n : ℕ} (h : n ≤ m)
attribute [local instance] singularCoverMulAction

/-- The equivariant mapping simplicial set out of the free homogeneous
product, with trivial action on the target. Its simplices are the families of
maps `EG × S × Δ[k] → Q` invariant under the diagonal finite group action.
Equivalently, by currying, this is the homogeneous model of the homotopy fixed
points of the internal mapping-space action. -/
def singularCoverEquivariantMappingSpace (Q : SSet.{0}) : SSet.{0} where
  obj k := {f : (singularCoverEG p h ⊗ (wielandSingularCircleFunctor p).obj ⟨m⟩) ⊗
      SSet.stdSimplex.obj k.unop ⟶ Q //
    ∀ a, (singularCoverHomogeneousAction p h a ▷ SSet.stdSimplex.obj k.unop) ≫ f = f}
  map t := ↾fun f => ⟨(_ ◁ SSet.stdSimplex.map t.unop) ≫ f.val, by
    intro a
    rw [← whisker_exchange_assoc, f.property]⟩
  map_id k := by
    apply ConcreteCategory.hom_ext
    intro f
    apply Subtype.ext
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro t
    apply Subtype.ext
    simp [Functor.map_comp, whiskerLeft_comp, Category.assoc]

/-- Currying identifies the invariant families on the homogeneous product
with equivariant families into the actual internal mapping space. The action
on maps is precomposition by the inverse source translation, as required for
a left group action. -/
def singularCoverEquivariantFamilyCurriedEquiv (T Q : SSet.{0}) :
    {f : (singularCoverEG p h ⊗ (wielandSingularCircleFunctor p).obj ⟨m⟩) ⊗ T ⟶ Q //
      ∀ a, (singularCoverHomogeneousAction p h a ▷ T) ≫ f = f} ≃
    {g : singularCoverEG p h ⊗ T ⟶ (ihom ((wielandSingularCircleFunctor p).obj ⟨m⟩)).obj Q //
      ∀ a, (singularCoverEGTranslation p h a ▷ T) ≫ g =
        g ≫ (pre (singularCoverTranslation p h a⁻¹)).app Q} := by
  let E := singularCoverEG p h
  let S := (wielandSingularCircleFunctor p).obj ⟨m⟩
  let e : S ⊗ (E ⊗ T) ≅ (E ⊗ S) ⊗ T := (α_ S E T).symm ≪≫ ((β_ S E) ⊗ᵢ Iso.refl T)
  let c : ((E ⊗ S) ⊗ T ⟶ Q) ≃ (E ⊗ T ⟶ (ihom S).obj Q) :=
    e.homFromEquiv.symm.trans ((ihom.adjunction S).homEquiv (E ⊗ T) Q)
  refine Equiv.subtypeEquiv c (fun f => ?_)
  change (∀ a, (singularCoverHomogeneousAction p h a ▷ T) ≫ f = f) ↔
    ∀ a, (singularCoverEGTranslation p h a ▷ T) ≫ curry (e.hom ≫ f) =
      curry (e.hom ≫ f) ≫ (pre (singularCoverTranslation p h a⁻¹)).app Q
  constructor
  · intro hf a
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_pre_app, uncurry_curry]
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨g, t⟩⟩
    change f.app k (((singularCoverEGTranslation p h a).app k g, x), t) =
      f.app k ((g, a⁻¹ • x), t)
    have he := congrArg (fun F : (E ⊗ S) ⊗ T ⟶ Q => F.app k ((g, a⁻¹ • x), t)) (hf a)
    change f.app k (((singularCoverEGTranslation p h a).app k g, a • (a⁻¹ • x)), t) = _ at he
    rw [smul_inv_smul] at he
    exact he
  · intro hf a
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨g, x⟩, t⟩
    have he := congrArg uncurry (hf a)
    rw [uncurry_natural_left, uncurry_pre_app, uncurry_curry] at he
    have hh := congrArg (fun F : S ⊗ (E ⊗ T) ⟶ Q => F.app k (a • x, (g, t))) he
    change f.app k (((singularCoverEGTranslation p h a).app k g, a • x), t) =
      f.app k ((g, a⁻¹ • (a • x)), t) at hh
    rw [inv_smul_smul] at hh
    exact hh

/-- The usual homotopy fixed-point model for the action on `S ⟹ Q`: equivariant
maps from the contractible free simplicial group-space EG, with a trivial
simplex parameter. The target action precomposes by the inverse translation. -/
def singularCoverHomotopyFixedPointSpace (Q : SSet.{0}) : SSet.{0} where
  obj k := {g : singularCoverEG p h ⊗ SSet.stdSimplex.obj k.unop ⟶
      (ihom ((wielandSingularCircleFunctor p).obj ⟨m⟩)).obj Q //
    ∀ a, (singularCoverEGTranslation p h a ▷ SSet.stdSimplex.obj k.unop) ≫ g =
      g ≫ (pre (singularCoverTranslation p h a⁻¹)).app Q}
  map t := ↾fun g => ⟨(_ ◁ SSet.stdSimplex.map t.unop) ≫ g.val, by
    intro a
    rw [← whisker_exchange_assoc, g.property, Category.assoc]⟩
  map_id k := by
    apply ConcreteCategory.hom_ext
    intro g
    apply Subtype.ext
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro t
    apply Subtype.ext
    simp [Functor.map_comp, whiskerLeft_comp, Category.assoc]

/-- The curried equivalence is compatible with every simplex operator, so the
homogeneous invariant-family model is isomorphic to the conventional
homotopy fixed-point simplicial mapping space. -/
def singularCoverEquivariantCurriedIso (Q : SSet.{0}) :
    singularCoverEquivariantMappingSpace p h Q ≅ singularCoverHomotopyFixedPointSpace p h Q :=
  NatIso.ofComponents (fun k => (singularCoverEquivariantFamilyCurriedEquiv p h
    (SSet.stdSimplex.obj k.unop) Q).toIso) (by
    intro k l t
    apply ConcreteCategory.hom_ext
    intro f
    apply Subtype.ext
    let E := singularCoverEG p h
    let S := (wielandSingularCircleFunctor p).obj ⟨m⟩
    let e (T : SSet.{0}) : S ⊗ (E ⊗ T) ≅ (E ⊗ S) ⊗ T :=
      (α_ S E T).symm ≪≫ ((β_ S E) ⊗ᵢ Iso.refl T)
    change curry ((e (SSet.stdSimplex.obj l.unop)).hom ≫ (_ ◁ SSet.stdSimplex.map t.unop) ≫ f.val) =
      (E ◁ SSet.stdSimplex.map t.unop) ≫ curry ((e (SSet.stdSimplex.obj k.unop)).hom ≫ f.val)
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
    rfl)

/-- Precomposing by the actual homogeneous quotient map identifies internal
mapping simplices of the native action nerve diagonal with invariant families
on the free contractible model. -/
def singularCoverEquivariantMappingEquiv (Q : SSet.{0}) (k : SimplexCategoryᵒᵖ) :
    ((ihom (singularCoverHomotopyQuotient p h)).obj Q).obj k ≃
      (singularCoverEquivariantMappingSpace p h Q).obj k := by
  let B := singularCoverHomotopyQuotient p h
  let T := SSet.stdSimplex.obj k.unop
  let q := singularCoverHomogeneousQuotientMap p h
  let f : ((ihom B).obj Q).obj k → (singularCoverEquivariantMappingSpace p h Q).obj k :=
    fun z => ⟨(q ▷ T) ≫ uncurry (SSet.yonedaEquiv.symm z), by
      intro a
      rw [← comp_whiskerRight_assoc, singularCoverHomogeneousAction_comp_quotient]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro z z' he
    have hh : (q ▷ T) ≫ uncurry (SSet.yonedaEquiv.symm z) =
        (q ▷ T) ≫ uncurry (SSet.yonedaEquiv.symm z') := congrArg Subtype.val he
    have hf := (f z).property
    obtain ⟨g, hg, hu⟩ := singularCoverHomogeneousQuotientMap_tensor_desc p h T Q (f z).val hf
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    exact (hu _ rfl).trans (hu _ hh.symm).symm
  · intro z
    obtain ⟨g, hg, hu⟩ := singularCoverHomogeneousQuotientMap_tensor_desc p h T Q z.val z.property
    refine ⟨SSet.yonedaEquiv (curry g), Subtype.ext ?_⟩
    change (q ▷ T) ≫ uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry g))) = z.val
    rw [Equiv.symm_apply_apply, uncurry_curry, hg]

/-- The degreewise identification is simplicial. The internal mapping space
of the actual homotopy quotient is the homogeneous equivariant mapping model. -/
def singularCoverEquivariantMappingIso (Q : SSet.{0}) :
    (ihom (singularCoverHomotopyQuotient p h)).obj Q ≅ singularCoverEquivariantMappingSpace p h Q :=
  NatIso.ofComponents (fun k => (singularCoverEquivariantMappingEquiv p h Q k).toIso) (by
    intro k l f
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    change (singularCoverHomogeneousQuotientMap p h ▷ SSet.stdSimplex.obj l.unop) ≫
      uncurry (SSet.yonedaEquiv.symm (((ihom (singularCoverHomotopyQuotient p h)).obj Q).map f z)) =
      (_ ◁ SSet.stdSimplex.map f.unop) ≫ (singularCoverHomogeneousQuotientMap p h ▷ SSet.stdSimplex.obj k.unop) ≫
        uncurry (SSet.yonedaEquiv.symm z)
    have he := SSet.yonedaEquiv_symm_naturality_left f.unop z
    change SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm z =
      SSet.yonedaEquiv.symm (((ihom (singularCoverHomotopyQuotient p h)).obj Q).map f z) at he
    rw [← he, uncurry_natural_left, whisker_exchange_assoc])

/-- The inclusion into the homogeneous product using the identity vertex of EG. -/
def singularCoverHomogeneousInclusion : (wielandSingularCircleFunctor p).obj ⟨m⟩ ⟶
    singularCoverEG p h ⊗ (wielandSingularCircleFunctor p).obj ⟨m⟩ :=
  CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm (Codiscrete.mk (1 : singularCoverGroup p h))))
    (𝟙 _)

/-- At the identity vertex of EG the homogeneous map is exactly the original
inclusion of the larger circle into the singular homotopy quotient. -/
theorem singularCoverHomogeneousInclusion_comp_quotient :
    singularCoverHomogeneousInclusion p h ≫ singularCoverHomogeneousQuotientMap p h =
      singularCoverHomotopyQuotientInclusion p h := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  apply actionChain_ext
  · intro i
    change (1 : singularCoverGroup p h)⁻¹ • x = x
    rw [inv_one, one_smul]
  · intro i j f
    change (1 : singularCoverGroup p h)⁻¹ * 1 = 1
    simp

/-- Evaluate an invariant family at the identity vertex of the free space,
retaining an actual internal mapping simplex of the larger circle. -/
def singularCoverEquivariantRestriction (Q : SSet.{0}) :
    singularCoverEquivariantMappingSpace p h Q ⟶
      (ihom ((wielandSingularCircleFunctor p).obj ⟨m⟩)).obj Q where
  app k := ↾fun f => SSet.yonedaEquiv (curry ((singularCoverHomogeneousInclusion p h ▷ SSet.stdSimplex.obj k.unop) ≫ f.val))
  naturality k l t := by
    apply ConcreteCategory.hom_ext
    intro f
    let v : (singularCoverEG p h ⊗ (wielandSingularCircleFunctor p).obj ⟨m⟩) ⊗
        SSet.stdSimplex.obj k.unop ⟶ Q := f.val
    let w := curry ((singularCoverHomogeneousInclusion p h ▷ SSet.stdSimplex.obj k.unop) ≫ v)
    change SSet.yonedaEquiv (curry ((singularCoverHomogeneousInclusion p h ▷ SSet.stdSimplex.obj l.unop) ≫
      (_ ◁ SSet.stdSimplex.map t.unop) ≫ v)) =
        ((ihom ((wielandSingularCircleFunctor p).obj ⟨m⟩)).obj Q).map t (SSet.yonedaEquiv w)
    have hn : ((ihom ((wielandSingularCircleFunctor p).obj ⟨m⟩)).obj Q).map t (SSet.yonedaEquiv w) =
        SSet.yonedaEquiv (SSet.stdSimplex.map t.unop ≫ w) := SSet.yonedaEquiv_naturality t.unop w
    rw [hn]
    apply congrArg (SSet.yonedaEquiv (X := (ihom ((wielandSingularCircleFunctor p).obj ⟨m⟩)).obj Q))
    dsimp only [w]
    rw [← curry_natural_left, whisker_exchange_assoc]

/-- The mapping-space quotient isomorphism respects evaluation at the identity
of the native homogeneous free space. -/
theorem singularCoverEquivariantMappingIso_restriction (Q : SSet.{0}) :
    (singularCoverEquivariantMappingIso p h Q).hom ≫ singularCoverEquivariantRestriction p h Q =
      (pre (singularCoverHomotopyQuotientInclusion p h)).app Q := by
  ext k z
  change SSet.yonedaEquiv (curry ((singularCoverHomogeneousInclusion p h ▷ SSet.stdSimplex.obj k.unop) ≫
    (singularCoverHomogeneousQuotientMap p h ▷ SSet.stdSimplex.obj k.unop) ≫
      uncurry (SSet.yonedaEquiv.symm z))) = _
  rw [← comp_whiskerRight_assoc, singularCoverHomogeneousInclusion_comp_quotient]
  rw [← curry_pre_app, curry_uncurry, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- The original lower-level continuous singular loop space maps to the
internal mapping space out of the genuine singular homotopy quotient. -/
def loopMappingToQuotient (K : CompactlyGeneratedWeakHausdorff.{0}) :
    (circleLoopSingularPresheaf p (cgForgetToTop.obj K)).obj (op ⟨n⟩) ⟶
      (ihom (singularCoverHomotopyQuotient p h)).obj (TopCat.toSSet.obj (cgForgetToTop.obj K)) :=
  (circleLoopMappingComparison p K).app (op ⟨n⟩) ≫
    (pre (singularCoverHomotopyQuotientProjection p h)).app (TopCat.toSSet.obj (cgForgetToTop.obj K))

local instance : simplicialGeometricWeakEquivalences.{0}.IsMultiplicative := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- The actual continuous loop-space comparison with the quotient mapping
space is a geometric weak equivalence. -/
theorem loopMappingToQuotient_weak (K : CompactlyGeneratedWeakHausdorff.{0}) :
    simplicialGeometricWeakEquivalences (loopMappingToQuotient p h K) := by
  let : (TopCat.toSSet.obj (cgForgetToTop.obj K)).KanComplex :=
    singularSet_kanComplex (cgForgetToTop.obj K)
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (circleLoopMappingComparison_weak p K (op ⟨n⟩))
    (simplicialGeometricWeakEquivalences_pre_app _ (singularCoverHomotopyQuotientProjection_weak p h))

/-- Restriction along the actual singular quotient inclusion recovers the
genuine period-map restriction followed by the upper-level loop comparison. -/
theorem loopMappingToQuotient_restriction (K : CompactlyGeneratedWeakHausdorff.{0}) :
    loopMappingToQuotient p h K ≫
        (pre (singularCoverHomotopyQuotientInclusion p h)).app (TopCat.toSSet.obj (cgForgetToTop.obj K)) =
      (circleLoopSingularPresheaf p (cgForgetToTop.obj K)).map (proj h).op ≫
        (circleLoopMappingComparison p K).app (op ⟨m⟩) := by
  let Q := TopCat.toSSet.obj (cgForgetToTop.obj K)
  let c : (circleLoopSingularPresheaf p (cgForgetToTop.obj K)).obj (op ⟨n⟩) ⟶
      (ihom ((wielandSingularCircleFunctor p).obj ⟨n⟩)).obj Q :=
    (circleLoopMappingComparison p K).app (op ⟨n⟩)
  change (c ≫ (pre (singularCoverHomotopyQuotientProjection p h)).app Q) ≫
    (pre (singularCoverHomotopyQuotientInclusion p h)).app Q = _
  rw [Category.assoc, ← NatTrans.comp_app, ← pre_map,
    singularCoverHomotopyQuotientInclusion_comp_projection]
  exact ((circleLoopMappingComparison p K).naturality (proj h).op).symm

/-- The genuine smaller-period continuous loop-space singular value maps to
the homogeneous equivariant mapping model of homotopy fixed points. -/
def loopMappingToEquivariant (K : CompactlyGeneratedWeakHausdorff.{0}) :
    (circleLoopSingularPresheaf p (cgForgetToTop.obj K)).obj (op ⟨n⟩) ⟶
      singularCoverEquivariantMappingSpace p h (TopCat.toSSet.obj (cgForgetToTop.obj K)) :=
  loopMappingToQuotient p h K ≫ (singularCoverEquivariantMappingIso p h _).hom

/-- This genuine comparison to the homogeneous homotopy fixed-point model is
a geometric weak equivalence. -/
theorem loopMappingToEquivariant_weak (K : CompactlyGeneratedWeakHausdorff.{0}) :
    simplicialGeometricWeakEquivalences (loopMappingToEquivariant p h K) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (loopMappingToQuotient_weak p h K)
    (simplicialGeometricWeakEquivalences.of_isIso _)

/-- The actual weak comparison into the homogeneous homotopy fixed-point
mapping space has evaluation at the chosen free-space vertex equal to the
actual period restriction and the upper continuous-loop comparison. -/
theorem loopMappingToEquivariant_restriction (K : CompactlyGeneratedWeakHausdorff.{0}) :
    loopMappingToEquivariant p h K ≫ singularCoverEquivariantRestriction p h
      (TopCat.toSSet.obj (cgForgetToTop.obj K)) =
      (circleLoopSingularPresheaf p (cgForgetToTop.obj K)).map (proj h).op ≫
        (circleLoopMappingComparison p K).app (op ⟨m⟩) := by
  rw [loopMappingToEquivariant, Category.assoc, singularCoverEquivariantMappingIso_restriction,
    loopMappingToQuotient_restriction]

/-- The actual smaller-period loop space compares to the homotopy fixed-point
space of the internal singular mapping-space action, by the conventional EG
model of equivariant maps. -/
def loopMappingToHomotopyFixedPoints (K : CompactlyGeneratedWeakHausdorff.{0}) :
    (circleLoopSingularPresheaf p (cgForgetToTop.obj K)).obj (op ⟨n⟩) ⟶
      singularCoverHomotopyFixedPointSpace p h (TopCat.toSSet.obj (cgForgetToTop.obj K)) :=
  loopMappingToEquivariant p h K ≫ (singularCoverEquivariantCurriedIso p h _).hom

/-- The source's smaller-circle loop-space value is genuinely weakly equivalent
to this homotopy fixed-point model. -/
theorem loopMappingToHomotopyFixedPoints_weak (K : CompactlyGeneratedWeakHausdorff.{0}) :
    simplicialGeometricWeakEquivalences (loopMappingToHomotopyFixedPoints p h K) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (loopMappingToEquivariant_weak p h K)
    (simplicialGeometricWeakEquivalences.of_isIso _)

/-- The conventional homogeneous homotopy fixed-point restriction is the
underlying upper-circle mapping space, obtained at the identity vertex of EG. -/
def singularCoverHomotopyFixedPointRestriction (Q : SSet.{0}) :
    singularCoverHomotopyFixedPointSpace p h Q ⟶
      (ihom ((wielandSingularCircleFunctor p).obj ⟨m⟩)).obj Q :=
  (singularCoverEquivariantCurriedIso p h Q).inv ≫ singularCoverEquivariantRestriction p h Q

/-- At each simplex this is literally evaluation of the equivariant family at
the identity vertex of the contractible free space. -/
theorem singularCoverHomotopyFixedPointRestriction_app (Q : SSet.{0}) (k : SimplexCategoryᵒᵖ)
    (g : (singularCoverHomotopyFixedPointSpace p h Q).obj k) :
    (singularCoverHomotopyFixedPointRestriction p h Q).app k g =
      SSet.yonedaEquiv ((CartesianMonoidalCategory.lift
        (SSet.const (nerveEquiv.symm (Codiscrete.mk (1 : singularCoverGroup p h))))
        (𝟙 (SSet.stdSimplex.obj k.unop))) ≫ g.val) := by
  apply congrArg (SSet.yonedaEquiv (X := (ihom ((wielandSingularCircleFunctor p).obj ⟨m⟩)).obj Q))
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left]
  rfl

/-- The weak equivalence from the actual lower-period continuous loop space
also respects the source's actual restriction to the upper period. -/
theorem loopMappingToHomotopyFixedPoints_restriction (K : CompactlyGeneratedWeakHausdorff.{0}) :
    loopMappingToHomotopyFixedPoints p h K ≫ singularCoverHomotopyFixedPointRestriction p h
      (TopCat.toSSet.obj (cgForgetToTop.obj K)) =
      (circleLoopSingularPresheaf p (cgForgetToTop.obj K)).map (proj h).op ≫
        (circleLoopMappingComparison p K).app (op ⟨m⟩) := by
  rw [loopMappingToHomotopyFixedPoints, singularCoverHomotopyFixedPointRestriction,
    Category.assoc, Iso.hom_inv_id_assoc, loopMappingToEquivariant_restriction]


end HigherToposTheory.WielandProfiniteSite
