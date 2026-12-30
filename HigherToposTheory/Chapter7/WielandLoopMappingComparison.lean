module

public import HigherToposTheory.Chapter1.SingularCompactOpenComparison
public import HigherToposTheory.Chapter7.WielandCircleRealization
public import HigherToposTheory.Chapter7.WielandLoopSpacePresheaf
public import HigherToposTheory.Chapter7.WielandSingularCircleCover

/-!
# Comparison of the actual Wieland loop-space diagram with internal mapping spaces

The native singular compact-open loop presheaf of HTT Warning 7.2.2.31 is
naturally pointwise weakly equivalent to the internal mapping-space presheaf
out of the singular circle diagram, for compactly generated weak Hausdorff
targets. Naturality uses the actual original finite quotient site maps, so
in particular it respects both the period reductions and the finite kernel
translations.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite

variable (p : ℕ) [Fact p.Prime]

/-- Each original positive-period circle, as a compactly generated weak
Hausdorff space with its native topology. -/
def wielandCircleCG (n : ℕ) : CompactlyGeneratedWeakHausdorff.{0} := by
  let : Fact (0 < (p : ℝ) ^ n) := ⟨wielandCircle_period_pos n⟩
  exact ⟨CompactlyGenerated.of (wielandCircle p n), isWeakHausdorff_of_t2 _⟩

/-- The original site diagram in compactly generated weak Hausdorff spaces. -/
def wielandCircleCGFunctor : WielandObj p ⥤ CompactlyGeneratedWeakHausdorff.{0} where
  obj X := wielandCircleCG p X.level
  map f := cgHom ((wielandCircleFunctor p).map f).hom
  map_id X := by
    apply cgForgetToTopFullyFaithful.map_injective
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun f : (wielandCircleFunctor p).obj X ⟶ (wielandCircleFunctor p).obj X => f x)
      ((wielandCircleFunctor p).map_id X)
  map_comp {X Y Z} f g := by
    apply cgForgetToTopFullyFaithful.map_injective
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun f : (wielandCircleFunctor p).obj X ⟶ (wielandCircleFunctor p).obj Z => f x)
      ((wielandCircleFunctor p).map_comp f g)

/-- The compactly generated circle is literally the compactly generated
realization of the standard simplicial circle. -/
def wielandCircleCGRealizationIso (n : ℕ) :
    cgGeometricRealization.obj simplicialCircle ≅ wielandCircleCG p n where
  hom := cgHom (wielandCircleRealizationIso p n).hom.hom
  inv := cgHom (wielandCircleRealizationIso p n).inv.hom
  hom_inv_id := by
    apply cgForgetToTopFullyFaithful.map_injective
    apply ConcreteCategory.hom_ext
    intro x
    exact (wielandCircleRealizationIso p n).hom_inv_id_apply x
  inv_hom_id := by
    apply cgForgetToTopFullyFaithful.map_injective
    apply ConcreteCategory.hom_ext
    intro x
    exact (wielandCircleRealizationIso p n).inv_hom_id_apply x

/-- The simplicial mapping-space presheaf on the same original opposite site. -/
def circleLoopInternalPresheaf (K : CompactlyGeneratedWeakHausdorff.{0}) :
    (WielandObj p)ᵒᵖ ⥤ SSet.{0} :=
  (wielandSingularCircleFunctor p).op ⋙
    internalHom.flip.obj (TopCat.toSSet.obj (cgForgetToTop.obj K))

/-- The literal comparison from the original singular compact-open loop
presheaf to the internal simplicial mapping-space presheaf. -/
def circleLoopMappingComparison (K : CompactlyGeneratedWeakHausdorff.{0}) :
    circleLoopSingularPresheaf p (cgForgetToTop.obj K) ⟶ circleLoopInternalPresheaf p K where
  app X := singularCompactOpenComparison (wielandCircleCG p X.unop.level) K
  naturality X Y f := by
    exact singularCompactOpenComparison_pre ((wielandCircleCGFunctor p).map f.unop) K

/-- This comparison is a geometric weak equivalence at every original finite
quotient, since its circle is genuinely a realization. -/
theorem circleLoopMappingComparison_weak (K : CompactlyGeneratedWeakHausdorff.{0})
    (X : (WielandObj p)ᵒᵖ) : simplicialGeometricWeakEquivalences ((circleLoopMappingComparison p K).app X) :=
  singularCompactOpenComparison_weak_of_realized (wielandCircleCGRealizationIso p X.unop.level) K

/-- The natural comparison carries the actual constant-loop map at every
original site object to the ordinary internal constant-map inclusion, in all
singular degrees. -/
theorem circleLoopMappingComparison_constant (K : CompactlyGeneratedWeakHausdorff.{0})
    (X : (WielandObj p)ᵒᵖ) :
    (circleLoopConstantSingular p (cgForgetToTop.obj K)).app X ≫ (circleLoopMappingComparison p K).app X =
      curry (CartesianMonoidalCategory.snd
        ((wielandSingularCircleFunctor p).obj X.unop) (TopCat.toSSet.obj (cgForgetToTop.obj K))) := by
  exact singularCompactOpenComparison_constant (wielandCircleCG p X.unop.level) K

end HigherToposTheory.WielandProfiniteSite
