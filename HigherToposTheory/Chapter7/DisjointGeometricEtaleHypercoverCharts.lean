module

public import HigherToposTheory.Chapter7.DisjointGeometricEtaleNativeShape
public import HigherToposTheory.Chapter7.StrictLocalLifting

/-! Original affine étale hypercovers evaluated at the actual geometric summands. -/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry SSet
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen
open HigherToposTheory.StrictLocalLifting HigherToposTheory.HypercoverIndex

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

set_option backward.isDefEq.respectTransparency false in
/-- Every actual étale cover of a geometric summand contains its identity. -/
theorem chart_cover_id (i : I) (R : Sieve (chart K i)) (hR : R ∈ etaleTopology K _) :
    R (𝟙 (chart K i)) := by
  obtain ⟨A, T, g, rfl⟩ := R.exists_eq_ofArrows
  have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff g).1 hR
  let x : summands K i := default
  have hx : x ∈ ⋃ a, Set.range (g a).left := hc ▸ Set.mem_univ _
  obtain ⟨a, y, _⟩ := Set.mem_iUnion.1 hx
  obtain ⟨j, f, _⟩ := exists_chart K (T a) y
  obtain rfl := chart_hom_index K (f ≫ g a)
  have he : f ≫ g a = 𝟙 (chart K j) := by
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono (Sigma.ι (summands K) j)).mp
    exact (MorphismProperty.Over.w (f ≫ g a)).trans
      (MorphismProperty.Over.w (𝟙 (chart K j))).symm
  exact he ▸ (Sieve.ofArrows _ g).downward_closed (Sieve.ofArrows_mk _ g a) f

variable [Finite I]

abbrev smallAffineSummand (i : I) := (smallAffineEquiv K).inverse.obj (affineChart K i)

omit [Finite I] in
set_option backward.isDefEq.respectTransparency false in
/-- In the actual small affine presentation every covering sieve of a geometric summand is maximal. -/
theorem smallAffineSummand_cover_id (i : I) (R : Sieve (smallAffineSummand K i))
    (hR : R ∈ smallAffineTopology K _) : R (𝟙 _) := by
  let E := (smallAffineEquiv K).functor
  let F := Scheme.AffineEtale.Spec (base K)
  have h₁ := (E.mem_inducedTopology_iff_of_isCoverDense _ R).1 hR
  have h₂ := (F.mem_inducedTopology_iff_of_isCoverDense _ (R.functorPushforward E)).1 h₁
  let P := (R.functorPushforward E).functorPushforward F
  let e : F.obj (E.obj (smallAffineSummand K i)) ≅ chart K i :=
    F.mapIso ((smallAffineEquiv K).counitIso.app (affineChart K i))
  have he := chart_cover_id K i (P.pullback e.inv) ((etaleTopology K).pullback_stable e.inv h₂)
  change P (𝟙 (chart K i) ≫ e.inv) at he
  rw [Category.id_comp] at he
  have hh := P.downward_closed he e.hom
  rw [Iso.hom_inv_id] at hh
  apply (Sieve.mem_functorPushforward_iff_of_full_of_faithful (F := E) R _).1
  apply (Sieve.mem_functorPushforward_iff_of_full_of_faithful (F := F) (R.functorPushforward E) _).1
  rw [E.map_id, F.map_id]
  exact hh

omit [Finite I] in
/-- Original strict local boundary fillers become actual fillers upon evaluation at a summand. -/
theorem trivialKanFibrations_atSummand {P Q : (SmallAffineEtale K)ᵒᵖ ⥤ SSet.{u}}
    {f : P ⟶ Q} (hf : StrictLocalAcyclic (smallAffineTopology K) f) (i : I) :
    trivialKanFibrations (f.app (op (smallAffineSummand K i))) := by
  refine (trivialKanFibrations_iff _).2 fun n ↦ ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨R, hR, hl⟩ := (locallyLift_iff_exists (smallAffineTopology K) _ f).1 (hf n)
    (smallAffineSummand K i) a b sq.w
  obtain ⟨l, h₁, h₂⟩ := hl (𝟙 _) (smallAffineSummand_cover_id K i R hR)
  rw [op_id, P.map_id, Category.comp_id] at h₁
  rw [op_id, Q.map_id, Category.comp_id] at h₂
  exact ⟨⟨l, h₁, h₂⟩⟩

abbrev OriginalHypercover :=
  HypercoverIndex.Index (ObjectClass.split (smallAffineTopology K) (smallAffineTerminal K))

/-- The evaluated augmentations are the original affine hypercover augmentations. -/
theorem originalAugmentation_atSummand (a : OriginalHypercover K) (i : I) :
    trivialKanFibrations (a.obj.hom.app (op (smallAffineSummand K i))) :=
  trivialKanFibrations_atSummand K a.property.1.1 i

/-- Evaluation on all geometric summands keeps the actual original refinement maps. -/
def originalSummandDiagram (i : I) : OriginalHypercover K ⥤ SSet.{u} where
  obj a := a.obj.left.obj (op (smallAffineSummand K i))
  map r := r.hom.left.app _
  map_id _ := rfl
  map_comp _ _ := rfl

omit [∀ i, IsSepClosed (K i)] in
theorem originalSummandDiagram_w {a b : OriginalHypercover K} (r : a ⟶ b) (i : I) :
    (originalSummandDiagram K i).map r ≫ b.obj.hom.app (op (smallAffineSummand K i)) =
      a.obj.hom.app (op (smallAffineSummand K i)) :=
  NatTrans.congr_app (Over.w r.hom) _

/-- Every original strict refinement is a weak equivalence at each geometric summand. -/
theorem originalSummandDiagram_weakEquivalence {a b : OriginalHypercover K} (r : a ⟶ b) (i : I) :
    simplicialGeometricWeakEquivalences ((originalSummandDiagram K i).map r) := by
  let : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  apply simplicialGeometricWeakEquivalences.of_postcomp _
    (b.obj.hom.app (op (smallAffineSummand K i)))
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations (originalAugmentation_atSummand K b i))
  exact (originalSummandDiagram_w K r i).symm ▸ simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    (originalAugmentation_atSummand K a i)

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
