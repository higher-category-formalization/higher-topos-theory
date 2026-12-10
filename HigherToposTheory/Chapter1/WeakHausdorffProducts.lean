module

public import HigherToposTheory.Chapter1.WeakHausdorffImages

/-!
# Weak Hausdorffness of the enriching product

The ordinary product of weakly Hausdorff spaces is weakly Hausdorff, and
compact generation preserves this property. This provides the weak Hausdorff
condition on the product topology used in HTT Definition 1.1.1.6.
-/

public section

open scoped Topology

universe u

namespace HigherToposTheory

variable {X Y : Type u} [tX : TopologicalSpace X] [TopologicalSpace Y]

/-- The ordinary topological product of two weakly Hausdorff spaces is weakly Hausdorff. -/
theorem IsWeakHausdorff.prod (hX : IsWeakHausdorff X) (hY : IsWeakHausdorff Y) :
    IsWeakHausdorff (X × Y) := by
  intro K f
  let fX : C(K, X) := ⟨Prod.fst ∘ f, continuous_fst.comp f.continuous⟩
  let fY : C(K, Y) := ⟨Prod.snd ∘ f, continuous_snd.comp f.continuous⟩
  have : T2Space (↥(Set.range fX)) := hX.t2Space_range K fX
  have : T2Space (↥(Set.range fY)) := hY.t2Space_range K fY
  let g : C(K, (↥(Set.range fX)) × (↥(Set.range fY))) :=
    ⟨fun k ↦ (⟨fX k, Set.mem_range_self k⟩, ⟨fY k, Set.mem_range_self k⟩),
      (fX.continuous.codRestrict _).prodMk (fY.continuous.codRestrict _)⟩
  let incl : (↥(Set.range fX)) × (↥(Set.range fY)) → X × Y :=
    Prod.map Subtype.val Subtype.val
  have hi : Topology.IsClosedEmbedding incl :=
    (hX K fX).isClosedEmbedding_subtypeVal.prodMap (hY K fY).isClosedEmbedding_subtypeVal
  have hImage := hi.isClosedMap (Set.range g) (isCompact_range g.continuous).isClosed
  have hComp : incl ∘ g = f := rfl
  rwa [← Set.range_comp, hComp] at hImage

/-- The compactly generated topology on a weakly Hausdorff space is weakly Hausdorff. -/
theorem IsWeakHausdorff.compactlyGenerated (h : IsWeakHausdorff X) :
    @IsWeakHausdorff X (TopologicalSpace.compactlyGenerated.{u} X) := by
  have hRefines : TopologicalSpace.compactlyGenerated.{u} X ≤ tX :=
    continuous_id_iff_le.1 (continuous_from_compactlyGenerated id (fun _ g ↦ g.continuous))
  rintro K ⟨f, hf⟩
  let g : C(K, X) := ⟨f, continuous_le_rng hRefines hf⟩
  exact (h K g).mono hRefines

example : @IsWeakHausdorff (Fin 2 × Fin 3) (TopologicalSpace.compactlyGenerated.{0} _) :=
  ((isWeakHausdorff_of_t2 (Fin 2)).prod (isWeakHausdorff_of_t2 (Fin 3))).compactlyGenerated

end HigherToposTheory
