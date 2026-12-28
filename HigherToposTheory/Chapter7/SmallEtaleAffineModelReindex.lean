module

public import HigherToposTheory.Chapter7.SmallEtaleAffineStrictEvaluation
public import HigherToposTheory.Chapter7.SmallEtaleAffineNativeValues
import all HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison

/-! Change of site on the exact chosen local-model comparisons. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure HigherToposTheory.StrictHypercoverMapping
open HigherToposTheory.HoyoisFullDHI HigherToposTheory.StrictSimplicialDiagrams
open scoped Simplicial SimplicialSelfEnrichment
attribute [local instance] diagramSimplicialEnrichment HigherToposTheory.kanQuillenModelCategory

namespace HigherToposTheory.SmallEtaleLimitSite

universe u

private theorem enrichedNerveMap_comp {B C D : Type (u + 1)}
    [EnrichedCategory SSet.{u} B] [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} B C) (G : EnrichedFunctor SSet.{u} C D) :
    ModelStructureChange.enrichedNerveMap (F.comp SSet.{u} G) =
      ModelStructureChange.enrichedNerveMap F ≫ ModelStructureChange.enrichedNerveMap G := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro s
  exact (HigherToposTheory.EnrichedFunctor.comp_assoc s F G).symm

/-- The strict diagram in the original local-model comparison. -/
def localToStrictKan {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) :
    EnrichedFunctor SSet.{u} (BifibrantSubcategory (fixedGlobalSectionsSiteData J).M)
      (objectwiseKan C).FullSubcategory :=
  let A := fixedGlobalSectionsSiteData J
  { obj := fun P ↦ ⟨(presheafToStrict C).obj P.val,
      kan_of_either C A.I A.hIcof A.hIw P.val (.inr ((bifibrant_second_iff C A.I P.val).1
        (bifibrantFor_injective_of_local J A.M A.I A.hMcof A.hMw A.hIcof A.hIw P.property)))⟩
    map := fun P Q ↦ (presheafToStrict C).map P.val Q.val
    map_id := fun P ↦ (presheafToStrict C).map_id P.val
    map_comp := fun P Q R ↦ (presheafToStrict C).map_comp P.val Q.val R.val }


set_option backward.isDefEq.respectTransparency false in
/-- Express the exact original comparison as strictification followed by coherent evaluation. -/
theorem modelToPresheaves_eq_localToStrictKan {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) :
    modelToPresheaves J = ModelStructureChange.enrichedNerveMap (localToStrictKan J) ≫
      objectwiseRestriction C ≫ (projectivePresheafTargetIso C).hom := by
  let A := fixedGlobalSectionsSiteData J
  change A.F ≫ hypersheavesToPresheaves J = _
  have hc : bifibrantNerveInclusion J A.M A.I A.hMcof A.hMw A.hIcof A.hIw ≫
      toObjectwiseKan A.I A.hIcof A.hIw = ModelStructureChange.enrichedNerveMap (localToStrictKan J) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro σ
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
    change ((((σ.map x y ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫
      (𝟙 _ ≫ (presheafToStrict C).map _ _)) ≫ 𝟙 _ = σ.map x y ≫ (presheafToStrict C).map _ _
    simp only [Category.comp_id, Category.id_comp]
  rw [A.hF, injectivePresheafComparison_eq, ← Category.assoc, ← Category.assoc, hc]
  simp only [Category.assoc]


variable (X : Scheme.{u})

set_option backward.isDefEq.respectTransparency false in
private theorem localToStrictKan_affine_reindex :
    (restrictRanLocalEnriched X).comp SSet.{u} (localToStrictKan (smallAffineTopology X)) =
    (affineRanLocalEnriched X).comp SSet.{u}
      ((localToStrictKan (topology X)).comp SSet.{u} (reindexAffineStrictKan X)) := by
  let L := (restrictRanLocalEnriched X).comp SSet.{u} (localToStrictKan (smallAffineTopology X))
  let R := (affineRanLocalEnriched X).comp SSet.{u}
    ((localToStrictKan (topology X)).comp SSet.{u} (reindexAffineStrictKan X))
  have ho (P) : L.obj P = R.obj P :=
    ObjectProperty.FullSubcategory.ext (congrArg EnrichedFunctorCategory.of
      (presheafObj_affine_restrict X ((extendAffinePresheaves X).obj P.val)))
  refine EnrichedFunctor.ext _ ho fun P Q ↦ ?_
  let S := (extendAffinePresheaves X).obj P.val
  let T := (extendAffinePresheaves X).obj Q.val
  let F := (presheafToStrict (Site X)).obj S
  let G := (presheafToStrict (Site X)).obj T
  let j := affinePresheafIndexMap X
  let J := EnrichedModel.DiagramCurrying.enrichedRestriction SSet.{u} j
  have hmap {K K' : EnrichedFunctor SSet.{u} ((Site X)ᵒᵖ ⥤ SSet.{u})
      (EnrichedFunctorCategory SSet.{u} (presheafIndex (AffineSite X)) SSet.{u})} (e : K = K') :
      K.map S T ≫ eqToHom (by rw [e]) = K'.map S T := by
    subst K'
    exact Category.comp_id _
  have h := hmap (presheafToStrict_affine_restrict X)
  change ((extendAffineEnriched X).map P.val Q.val ≫ (restrictAffineEnriched X).map S T) ≫
      (localToStrictKan (smallAffineTopology X)).map ((restrictRanLocalEnriched X).obj P)
        ((restrictRanLocalEnriched X).obj Q) ≫ eqToHom (congrArg₂
          (fun A B : (objectwiseKan (AffineSite X)).FullSubcategory ↦ A ⟶[SSet.{u}] B)
          (ho P) (ho Q)) =
    (extendAffineEnriched X).map P.val Q.val ≫
      (localToStrictKan (topology X)).map ((affineRanLocalEnriched X).obj P)
        ((affineRanLocalEnriched X).obj Q) ≫ J.map F G
  simp only [localToStrictKan, Category.assoc]
  exact congrArg ((extendAffineEnriched X).map P.val Q.val ≫ ·) h

set_option backward.isDefEq.respectTransparency false in
/-- Literal native restriction on the actual derived right Kan image is the chosen model
comparison of literal strict restriction, on every simplex. -/
theorem nativeAffineRan_reindex :
    affineRanLocalNerve X ≫ modelToPresheaves (topology X) ≫ restrictAffineSpaces X =
      ModelStructureChange.enrichedNerveMap (restrictRanLocalEnriched X) ≫
        modelToPresheaves (smallAffineTopology X) := by
  rw [modelToPresheaves_eq_localToStrictKan, modelToPresheaves_eq_localToStrictKan]
  simp only [Category.assoc]
  rw [← nativeObjectwiseRestriction_affine_reindex X]
  simp only [← Category.assoc]
  have h := congrArg (fun K ↦ ModelStructureChange.enrichedNerveMap K)
    (localToStrictKan_affine_reindex X)
  simp only [enrichedNerveMap_comp, ← Category.assoc] at h
  rw [← h]

end HigherToposTheory.SmallEtaleLimitSite
