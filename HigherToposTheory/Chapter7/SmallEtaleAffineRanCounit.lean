module

public import HigherToposTheory.Chapter7.SmallEtaleAffineDerivedNerve

/-! The original right Kan counit within the locally bifibrant affine model. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure HigherToposTheory.StrictHypercoverMapping
open scoped Simplicial
attribute [local instance] diagramSimplicialEnrichment HigherToposTheory.kanQuillenModelCategory

namespace HigherToposTheory.SmallEtaleLimitSite

universe u
variable (X : Scheme.{u})

/-- Literal restriction sends right Kan extensions of locally bifibrant presheaves
back to locally bifibrant presheaves, via the original counit. -/
theorem restrictRanLocal_bifibrant (P : (AffineSite X)ᵒᵖ ⥤ SSet.{u})
    (hP : BifibrantFor (affineModels X).M P) :
    BifibrantFor (affineModels X).M ((restrictAffinePresheaves X).obj
      ((extendAffinePresheaves X).obj P)) := by
  let := (affineModels X).M
  let : IsFibrant P := hP.2
  exact ⟨isCofibrant_of_injectiveCofibrations _ (affineModels X).hMcof _,
    isFibrant_of_fibration (affineRanCounitIso X P).hom⟩

/-- The actual enriched composite of right Kan extension and literal affine restriction,
corestricted to the original affine local model. -/
def restrictRanLocalEnriched : EnrichedFunctor SSet.{u}
    (BifibrantSubcategory (affineModels X).M) (BifibrantSubcategory (affineModels X).M) where
  obj P := ⟨(restrictAffinePresheaves X).obj ((extendAffinePresheaves X).obj P.val),
    restrictRanLocal_bifibrant X P.val P.property⟩
  map P Q := ((extendAffineEnriched X).comp SSet.{u} (restrictAffineEnriched X)).map P.val Q.val
  map_id P := ((extendAffineEnriched X).comp SSet.{u} (restrictAffineEnriched X)).map_id P.val
  map_comp P Q R := ((extendAffineEnriched X).comp SSet.{u} (restrictAffineEnriched X)).map_comp
    P.val Q.val R.val

/-- The affine model mapping complexes carry the actual right Kan counit conjugation. -/
theorem restrictRanLocalEnriched_map (P Q : BifibrantSubcategory (affineModels X).M) :
    (restrictRanLocalEnriched X).map P Q = affineRanConjugationMap X P.val Q.val :=
  extendAffineEnriched_map_restrict X P.val Q.val

end HigherToposTheory.SmallEtaleLimitSite
