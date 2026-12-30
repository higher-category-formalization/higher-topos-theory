module

import all Examples.EtaleGeometricMorphisms
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.EtaleComposites
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter7.OpenSubsetSlices
import HigherToposTheory.Chapter7.SheafTopos

/-!
# Nested open subsets, and sections of étale morphisms

Let `W` be an open subspace of an open subset `V` of a topological space `Y`. The restrictions of
sheaves of spaces from `Y` to `V` and from `Y` to `W` are étale. The cancellation in HTT Corollary
6.3.5.9 shows that the restriction from `V` to `W` is étale, without a description of `Shv(W)` as a
slice of `Shv(V)`.

A section of an étale geometric morphism is étale.
-/

open CategoryTheory HigherToposTheory MonoidalClosed Opposite SSet TopologicalSpace Topology

universe u

namespace HigherToposTheory.Examples.EtaleComposites

noncomputable section

/-! ### Nested open subsets -/

section Opens

variable {Y V W : Type (u + 1)} [TopologicalSpace Y] [TopologicalSpace V] [TopologicalSpace W]

/-- Restriction in two steps is restriction in one step. -/
theorem sheafOpenRestriction_comp {i : C(V, Y)} {j : C(W, V)} (hi : IsOpenEmbedding i)
    (hj : IsOpenEmbedding j) (hij : IsOpenEmbedding (i.comp j)) :
    sheafOpenRestriction hi spaces.{u} ≫ sheafOpenRestriction hj spaces.{u} =
      sheafOpenRestriction hij spaces.{u} := by
  apply (cancel_mono (sheavesOfSpace W spaces.{u}).ι).1
  have h : nerveMap (imageOpens hj).monotone.functor.op ≫
      nerveMap (imageOpens hi).monotone.functor.op =
        nerveMap (imageOpens hij).monotone.functor.op :=
    congrArg nerveMap (CategoryTheory.Functor.ext
      (F := (imageOpens hj).monotone.functor.op ⋙ (imageOpens hi).monotone.functor.op)
      (G := (imageOpens hij).monotone.functor.op)
      (fun O ↦ congrArg op (Opens.ext (Set.image_image i j O.unop.1)))
      fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [Category.assoc, sheafOpenRestriction_ι, sheafOpenRestriction_ι_assoc, sheafOpenRestriction_ι,
    ← NatTrans.comp_app, ← MonoidalClosed.pre_map, h]

/-- The restriction to an open subspace preserves small colimits and finite limits, because it has
adjoints on both sides. -/
theorem isInverseImageFunctor_sheafOpenRestriction [Small.{u} V] {j : C(W, V)}
    (hj : IsOpenEmbedding j) : IsInverseImageFunctor (sheafOpenRestriction hj spaces.{u}) := by
  obtain ⟨e, he, -⟩ := exists_leftAdjoint_sheafOpenRestriction hj
  exact ⟨fun q hq ↦ (sheafOpenRestriction_isLeftAdjoint hj spaces.{u}).isColimitDiagram_comp q hq,
    he.isLeftExact_right (isInfinityTopos_sheavesOfSpace V).admitsFiniteColimits_op⟩

end Opens

/-- Let `W ⊆ V` be open subsets of `Y`. The restriction from `V` to `W` is an étale inverse image,
because the restrictions from `Y` to `V` and to `W` are. -/
theorem isEtaleInverseImage_restriction_le {Y : Type (u + 1)} [TopologicalSpace Y] [Small.{u} Y]
    {V W : Opens Y} (h : W ≤ V) :
    IsEtaleInverseImage (sheafOpenRestriction (j := ⟨Set.inclusion h, continuous_inclusion h⟩)
      (Opens.isOpenEmbedding_of_le h) spaces.{u}) := by
  refine .of_comp (isInfinityTopos_sheavesOfSpace W) (isInfinityTopos_sheavesOfSpace V)
    (isInfinityTopos_sheavesOfSpace Y)
    (EtaleGeometricMorphisms.isEtaleInverseImage_restriction V)
    (isInverseImageFunctor_sheafOpenRestriction _) ?_
  have := sheafOpenRestriction_comp (i := ⟨((↑) : V → Y), continuous_subtype_val⟩)
    (j := ⟨Set.inclusion h, continuous_inclusion h⟩) V.isOpenEmbedding'
    (Opens.isOpenEmbedding_of_le h) W.isOpenEmbedding'
  rw [this]
  exact EtaleGeometricMorphisms.isEtaleInverseImage_restriction W

/-! ### Sections -/

/-- A section of an étale geometric morphism is étale. -/
theorem isEtale_of_section {X Y : SSet.{u + 1}} (s : GeometricMorphism.{u, u + 1} X Y)
    {g : GeometricMorphism.{u, u + 1} Y X} (hg : g.IsEtale)
    (h : AreHomotopic (𝟙 X) (g.inverseImage ≫ s.inverseImage)) : s.IsEtale := by
  have := s.sourceTopos.quasicategory_ambient
  obtain ⟨t, ht⟩ := s.sourceTopos.connectivityAmbient.exists_isFinal
  have hid : IsEtaleInverseImage (𝟙 X) :=
    (IsSlicewiseEquivalence.of_categoricalEquivalences
      (categoricalEquivalences.id_mem X)).isEtaleInverseImage
        (isQuasicategoryLeftAdjoint_of_areHomotopic_id (.refl _) (.refl _)) ht
  exact .of_comp s.sourceTopos s.targetTopos s.sourceTopos hg (.of_geometricMorphism s)
    (hid.of_areHomotopic h)

end

end HigherToposTheory.Examples.EtaleComposites
