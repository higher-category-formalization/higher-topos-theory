module

public import HigherToposTheory.Chapter7.SmallEtaleAffineEnrichedKan
import HigherToposTheory.Chapter4.MixedNerveInvariance

/-! The actual derived right Kan extension on the local model nerves. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure
open scoped Simplicial
attribute [local instance] diagramSimplicialEnrichment HigherToposTheory.kanQuillenModelCategory

namespace HigherToposTheory.SmallEtaleLimitSite

universe u

variable (X : Scheme.{u})

theorem affineRanLocal_bifibrant (P : (AffineSite X)ᵒᵖ ⥤ SSet.{u})
    (hP : BifibrantFor (affineModels X).M P) :
    BifibrantFor (hullModels X).M ((extendAffinePresheaves X).obj P) := by
  let := (affineModels X).M
  let := (hullModels X).M
  let : IsFibrant P := hP.2
  exact ⟨isCofibrant_of_injectiveCofibrations _ (hullModels X).hMcof _,
    (restrictAffineAdjunction_isQuillen X).isFibrant_obj P⟩

/-- The actual enriched right Kan extension on the chosen locally bifibrant presheaves. -/
def affineRanLocalEnriched : EnrichedFunctor SSet.{u}
    (BifibrantSubcategory (affineModels X).M) (BifibrantSubcategory (hullModels X).M) where
  obj P := ⟨(extendAffinePresheaves X).obj P.val, affineRanLocal_bifibrant X P.val P.property⟩
  map P Q := (extendAffineEnriched X).map P.val Q.val
  map_id P := (extendAffineEnriched X).map_id P.val
  map_comp P Q R := (extendAffineEnriched X).map_comp P.val Q.val R.val

abbrev affineRanLocalNerve :
    bifibrantNerve (affineModels X).M ⟶ bifibrantNerve (hullModels X).M :=
  ModelStructureChange.enrichedNerveMap (affineRanLocalEnriched X)

abbrev hullLocalSimplicial :
    letI := (hullModels X).M
    IsSimplicialModelCategory.{u} ((Site X)ᵒᵖ ⥤ SSet.{u}) :=
  ⟨_, isModelCompatible_local _ _ (hullModels X).hMcof (hullModels X).hMw⟩

abbrev affineLocalSimplicial :
    letI := (affineModels X).M
    IsSimplicialModelCategory.{u} ((AffineSite X)ᵒᵖ ⥤ SSet.{u}) :=
  ⟨_, isModelCompatible_local _ _ (affineModels X).hMcof (affineModels X).hMw⟩

set_option backward.isDefEq.respectTransparency false in
theorem affineRanLocalNerve_fullyFaithful : SimplicialMap.IsFullyFaithful (affineRanLocalNerve X) := by
  let := (hullModels X).M
  let := (affineModels X).M
  let hKan {C : Type u} [SmallCategory C] {M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})}
      (hM : letI := M; IsSimplicialModelCategory.{u} (Cᵒᵖ ⥤ SSet.{u}))
      (P Q : ForgetEnrichment SSet.{u} (BifibrantSubcategory M)) : (P ⟶[SSet.{u}] Q).KanComplex := by
    let := M
    let p := ForgetEnrichment.to SSet.{u} P
    let q := ForgetEnrichment.to SSet.{u} Q
    let : IsCofibrant p.val := p.property.1
    let : IsFibrant q.val := q.property.2
    exact IsSimplicialModelCategory.kanComplex_eHom hM p.val q.val
  let := hKan (hullLocalSimplicial X)
  let := hKan (affineLocalSimplicial X)
  apply (SimplicialFunctor.isFullyFaithful_iff_simplicialNerve
    (C := ForgetEnrichment SSet.{u} (BifibrantSubcategory (affineModels X).M))
    (D := ForgetEnrichment SSet.{u} (BifibrantSubcategory (hullModels X).M))
    (affineRanLocalEnriched X)).1
  intro P Q
  let p := (ForgetEnrichment.to SSet.{u} P).val
  let q := (ForgetEnrichment.to SSet.{u} Q).val
  have : IsIso ((extendAffineEnriched X).map p q) := by
    dsimp only [extendAffineEnriched]
    dsimp only [affineRanConjugationMap]
    let PR := (restrictAffinePresheaves X).obj ((extendAffinePresheaves X).obj p)
    have : IsIso (eHomWhiskerRight SSet.{u} (affineRanCounitIso X p).hom q) :=
      Functor.map_isIso ((eHomFunctor SSet.{u} _).flip.obj q)
        (affineRanCounitIso X p).hom.op
    have : IsIso (eHomWhiskerLeft SSet.{u} PR (affineRanCounitIso X q).inv) :=
      Functor.map_isIso ((eHomFunctor SSet.{u} _).obj (op PR)) (affineRanCounitIso X q).inv
    infer_instance
  exact Functor.map_isIso simplicialGeometricWeakEquivalences.Q ((extendAffineEnriched X).map p q)

set_option backward.isDefEq.respectTransparency false in
/-- Read the actual right Kan extension at an original local model vertex. -/
theorem affineRanLocalNerve_vertexPresheaf (x : (bifibrantNerve (affineModels X).M) _⦋0⦌) :
    vertexPresheaf _ ((affineRanLocalNerve X).app (op ⦋0⦌) x) =
      (extendAffinePresheaves X).obj (vertexPresheaf _ x) := rfl

end HigherToposTheory.SmallEtaleLimitSite
