module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLift
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.CategoryTheory.Whiskering

import HigherToposTheory.Appendix.TerminalExtension
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Products.Basic

/-!
# Shared lifting tests for injective replacement after enlargement

For an original-small shape, a fully faithful enlargement transports
injective fibrancy whenever the enlarged injective fibrations can be tested
against images of original objectwise trivial cofibrations. In this case the
replacement map used in the universe comparison for
[HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923)
is the identity.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

namespace HigherToposTheory

variable {K M N : Type*} [Category* K] [Category* M] [Category* N]
  [ModelCategory M] [ModelCategory N]

/-- An injectively fibrant diagram remains fibrant after a fully faithful
change of target if the target's lifting tests descend to objectwise trivial
cofibrations in the source diagram category. -/
theorem isInjectivelyFibrant_whiskerRight_of_sharedGenerators
    (L : M ⥤ N) (hL : L.FullyFaithful) (G : MorphismProperty (K ⥤ N))
    (hTest : G.rlp ≤ injectiveFibrations K N)
    (hLift : G ≤ (injectiveCofibrations K M ⊓ diagramWeakEquivalences K M).map
      ((Functor.whiskeringRight K M N).obj L))
    {P : K ⥤ M} (hP : IsInjectivelyFibrant P) : IsInjectivelyFibrant (P ⋙ L) := by
  let tM := Functor.isTerminalConst K (terminalIsTerminal (C := M))
  let tN := Functor.isTerminalConst K (terminalIsTerminal (C := N))
  refine hTest (tN.from (P ⋙ L)) ?_
  intro X Y i hi
  obtain ⟨X₀, Y₀, i₀, hi₀, ⟨e⟩⟩ := hLift i hi
  apply (HasLiftingProperty.iff_of_arrow_iso_left e _).1
  apply (TerminalExtension.hasLiftingProperty_iff_surjective_precomp _ _ tN).2
  let W : (K ⥤ M) ⥤ (K ⥤ N) := (Functor.whiskeringRight K M N).obj L
  let ff : W.FullyFaithful := hL.whiskeringRight K
  intro a
  obtain ⟨b, hb⟩ := (TerminalExtension.hasLiftingProperty_iff_surjective_precomp
    i₀ (tM.from P) tM).1 (hP i₀ hi₀) (ff.preimage a)
  refine ⟨W.map b, ?_⟩
  change i₀ ≫ b = ff.preimage a at hb
  change W.map i₀ ≫ W.map b = a
  rw [← W.map_comp, hb, ff.map_preimage]

/-- Enlarged lifting tests descend along a fully faithful functor reflecting
trivial cofibrations as soon as the two endpoint diagrams take values in its
essential image. The descended arrow is a single natural transformation. -/
theorem diagramGenerators_le_map_of_pointwise_essImage
    (L : M ⥤ N) (hL : L.FullyFaithful) (G : MorphismProperty (K ⥤ N))
    (hReflect : (trivialCofibrations N).inverseImage L ≤ trivialCofibrations M)
    (hTriv : G ≤ (trivialCofibrations N).functorCategory K)
    (hImage : ∀ a : G.toSet, ∀ k : K,
      L.essImage (a.val.left.obj k) ∧ L.essImage (a.val.right.obj k)) :
    G ≤ (injectiveCofibrations K M ⊓ diagramWeakEquivalences K M).map
      ((Functor.whiskeringRight K M N).obj L) := by
  let := hL.full
  let := hL.faithful
  let W := (Functor.whiskeringRight K M N).obj L
  let ff : W.FullyFaithful := hL.whiskeringRight K
  intro X Y i hi
  let eX := Functor.essImage.liftFunctorCompIso X L (fun k ↦ (hImage ⟨Arrow.mk i, hi⟩ k).1)
  let eY := Functor.essImage.liftFunctorCompIso Y L (fun k ↦ (hImage ⟨Arrow.mk i, hi⟩ k).2)
  let i₀ := ff.preimage (eX.hom ≫ i ≫ eY.inv)
  have hmap : W.map i₀ = eX.hom ≫ i ≫ eY.inv := ff.map_preimage _
  have e : Arrow.mk (W.map i₀) ≅ Arrow.mk i :=
    Arrow.isoMk' _ _ eX eY (by rw [hmap]; simp)
  have hi₀ : (trivialCofibrations M).functorCategory K i₀ := fun k ↦ by
    have ek : Arrow.mk (L.map (i₀.app k)) ≅ Arrow.mk (i.app k) :=
      ((evaluation K N).obj k).mapArrow.mapIso e
    exact hReflect _ (((trivialCofibrations N).arrow_mk_iso_iff ek).2 (hTriv i hi k))
  exact ⟨_, _, i₀, ⟨fun k ↦ (hi₀ k).1, fun k ↦ (hi₀ k).2⟩, ⟨e⟩⟩

/-- The strict limit cone is already a homotopy limit precisely when the map
from a diagram to an injectively fibrant replacement is weak on strict limits. -/
theorem isHomotopyLimit_limitCone_iff_exists_replacement [HasLimitsOfShape K N]
    (P : K ⥤ N) : IsHomotopyLimit (limit.cone P) ↔
      ∃ T : InjectiveFibrantReplacement P, WeakEquivalence (limMap T.hom) := by
  have hcomp (T : InjectiveFibrantReplacement P) :
      T.comparison (limit.cone P) = limMap T.hom := by
    apply limit.hom_ext
    intro j
    simp [InjectiveFibrantReplacement.comparison]
  exact exists_congr (fun T ↦ by rw [hcomp T])

universe r s

/-- If the enlarged category has a strong generator of presentable objects
in the old image, every object presentable at the same original rank is
in the image. The enlargement has to preserve only original-small colimits. -/
theorem isCardinalPresentable_le_essImage_of_strongGenerator
    {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) (hL : L.FullyFaithful)
    (κ : Cardinal.{r}) [Fact (Cardinal.lift.{s} κ).IsRegular]
    [HasColimitsOfSize.{r, r} C] [PreservesColimitsOfSize.{r, r} L]
    [HasColimitsOfSize.{max r s, max r s} D] [LocallySmall.{max r s} D]
    (P : ObjectProperty D) [ObjectProperty.Small.{max r s} P]
    (hStrong : P.IsStrongGenerator)
    (hPresentable : P ≤ isCardinalPresentable D (Cardinal.lift.{s} κ))
    (hImage : P ≤ L.essImage) :
    isCardinalPresentable D (Cardinal.lift.{s} κ) ≤ L.essImage := by
  let := hL.full
  let := hL.faithful
  rw [IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable hStrong hPresentable]
  refine P.colimitsCardinalClosure_le _ (fun J _ hJ ↦ ?_) hImage
  obtain ⟨S, ⟨e⟩⟩ := SmallCategoryCardinalLT.exists_equivalence κ J
    ((hasCardinalLT_lift_iff _ _).1 hJ)
  rw [ObjectProperty.isClosedUnderColimitsOfShape_iff_of_equivalence _ e.symm]
  infer_instance

namespace EnrichedModel

universe w v u u'

attribute [local instance] enrichedCategory

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [MonoidalCategory S'] (F : S ⥤ S')

set_option backward.isDefEq.respectTransparency false in
/-- A fully faithful strong monoidal functor induces fully faithful universe
change on small enriched categories. -/
noncomputable def fullyFaithful_changeBaseLift [F.Monoidal] (hF : F.FullyFaithful) :
    (changeBaseLift.{w, v} F).FullyFaithful where
  preimage {C D} g :=
    let hom (x y : C) : F.obj (x ⟶[S] y) ⟶
        F.obj ((g.obj (ULift.up x)).down ⟶[S] (g.obj (ULift.up y)).down) :=
      g.map (ULift.up x) (ULift.up y)
    { obj := fun x ↦ (g.obj (ULift.up x)).down
      map := fun x y ↦ hF.preimage (hom x y)
      map_id := fun x ↦ by
        apply hF.map_injective
        rw [F.map_comp, hF.map_preimage]
        have h := g.map_id (ULift.up x)
        change (Functor.LaxMonoidal.ε F ≫ F.map (eId S x)) ≫ hom x x =
          Functor.LaxMonoidal.ε F ≫ F.map (eId S (g.obj (ULift.up x)).down) at h
        rw [Category.assoc] at h
        exact (cancel_epi (Functor.LaxMonoidal.ε F)).1 h
      map_comp := fun x y z ↦ by
        apply hF.map_injective
        rw [F.map_comp, hF.map_preimage, F.map_comp]
        have h := g.map_comp (ULift.up x) (ULift.up y) (ULift.up z)
        change (Functor.LaxMonoidal.μ F _ _ ≫ F.map (eComp S x y z)) ≫ hom x z =
          (hom x y ⊗ₘ hom y z) ≫ Functor.LaxMonoidal.μ F _ _ ≫
            F.map (eComp S (g.obj (ULift.up x)).down (g.obj (ULift.up y)).down
              (g.obj (ULift.up z)).down) at h
        rw [Category.assoc, ← hF.map_preimage (hom x y), ← hF.map_preimage (hom y z),
          Functor.LaxMonoidal.μ_natural_assoc] at h
        exact (cancel_epi (Functor.LaxMonoidal.μ F _ _)).1 h }
  map_preimage {C D} g := by
    refine EnrichedFunctor.ext S' (fun ⟨_⟩ ↦ rfl) fun ⟨x⟩ ⟨y⟩ ↦ ?_
    exact (Category.comp_id _).trans (hF.map_preimage (g.map (ULift.up x) (ULift.up y)))
  preimage_map {C D} g := by
    refine EnrichedFunctor.ext S (fun _ ↦ rfl) fun x y ↦ ?_
    exact (Category.comp_id _).trans (hF.preimage_map (g.map x y))

variable [F.LaxMonoidal] [ModelCategory (EnrichedCat.{w, u, w} S)]
  [ModelCategory (EnrichedCat.{max w v, u', max w v} S')]
  {J : Type w} [SmallCategory J]
  [HasLimitsOfShape J (EnrichedCat.{max w v, u', max w v} S')]

/-- Shared injective lifting tests give the actual replacement required by
`changeBaseLift_preservesHomotopyLimit_of_compatibleReplacements`. Its
comparison on strict limits is a weak equivalence. -/
theorem changeBaseLift_exists_replacement_of_sharedGenerators
    (hF : (changeBaseLift.{w, v} F).FullyFaithful)
    (G : MorphismProperty (J ⥤ EnrichedCat.{max w v, u', max w v} S'))
    (hTest : G.rlp ≤ injectiveFibrations J (EnrichedCat.{max w v, u', max w v} S'))
    (hLift : G ≤ (injectiveCofibrations J (EnrichedCat.{w, u, w} S) ⊓
        diagramWeakEquivalences J (EnrichedCat.{w, u, w} S)).map
      ((Functor.whiskeringRight J _ _).obj (changeBaseLift.{w, v} F)))
    (P : J ⥤ EnrichedCat.{w, u, w} S) (hP : IsInjectivelyFibrant P) :
    ∃ T : InjectiveFibrantReplacement (P ⋙ changeBaseLift.{w, v} F),
      WeakEquivalence (limMap T.hom) := by
  refine ⟨⟨_, 𝟙 _, (diagramWeakEquivalences_iff _).2 (fun _ ↦ inferInstance),
    isInjectivelyFibrant_whiskerRight_of_sharedGenerators _ hF G hTest hLift hP⟩, ?_⟩
  change WeakEquivalence (limMap (𝟙 (P ⋙ changeBaseLift.{w, v} F)))
  infer_instance

end EnrichedModel

end HigherToposTheory
