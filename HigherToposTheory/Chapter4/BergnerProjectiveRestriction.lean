module

public import HigherToposTheory.Chapter1.EnrichedDiagramQuillenReduction
import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
public import HigherToposTheory.Chapter4.StrictEnrichedDiagramModel
import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
public import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Projective restriction along the Bergner cofibrant replacement

The Kan–Quillen model has cofibrant enriching objects. Thus the projective
half of HTT A.3.3.8 applies to the literal enriched restriction along the
Bergner replacement. The comparison applies to the projective models chosen
for the original chunk, via their pointwise weak-equivalence equations.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedModel
open HigherToposTheory.JoyalBergner HigherToposTheory.StrictSimplicialDiagrams
open scoped Simplicial

namespace HigherToposTheory.StrictSimplicialDiagrams

universe s a h

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

local instance : (weakEquivalences SSet.{s}).IsStableUnderFilteredColimits.{s,s} where
  isStableUnderColimitsOfShape J _ _ := by
    constructor
    intro X Y cX cY hX hY η hη f hf
    exact simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _
      (isIso_toKanHomotopyCategory_map_of_filtered_isColimit η hX hY f hf
        (fun j ↦ isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ (hη j)))

local instance : IsLocallyPresentable.{s} SSet.{s} := by
  let : Fact Cardinal.aleph0.{s}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

local instance (K : SSet.{s}) : PreservesColimitsOfSize.{s,s} (tensorRight K) :=
  kanQuillen_cartesian_monoidal_model.{s,s,s}.2.2.1 K

private theorem kanCofibrant (X : SSet.{s}) : IsCofibrant X :=
  (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance

private theorem kanPush (P Q : Arrow SSet.{s}) (hp : Cofibration P.hom) (hq : Cofibration Q.hom) :
    Cofibration (P □ Q).hom ∧
      (WeakEquivalence P.hom ∨ WeakEquivalence Q.hom → WeakEquivalence (P □ Q).hom) := by
  obtain ⟨hc, hw⟩ := kanQuillen_cartesian_pushoutProduct
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{s}) P.hom Q.hom) hp hq
  exact ⟨hc, fun hj ↦ ((mem_trivialCofibrations_iff _).1 (hw hj)).2⟩

private abbrev boundaries (n : ULift.{s} ℕ) := (SSet.boundary.{s} n.down).ι

private theorem boundaries_generate :
    weakSaturation.{s} (ofHoms boundaries.{s}) = cofibrations SSet.{s} := by
  rw [show ofHoms boundaries.{s} = SSet.modelCategoryQuillen.I from by
    ext X Y f
    constructor
    · rintro ⟨⟨n⟩⟩
      exact ofHoms.mk n
    · rintro ⟨n⟩
      exact ofHoms.mk (f := boundaries.{s}) (ULift.up n)]
  let : Small.{s} ℕ := small_lift.{0,0,s} _
  let : IsSmall.{s} SSet.modelCategoryQuillen.I.{s} := isSmall_ofHoms _
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, ← SSet.rlp_monomorphisms]
  change (cofibrations SSet.{s}).rlp.llp = _
  rw [cofibrations_rlp, trivialFibrations_llp]

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] [IsLocallyPresentable.{s} A]
  (T : EnrichedTensors SSet.{s} A) (S : EnrichedCotensors SSet.{s} A)

include S in
/-- This is the Bergner replacement map on the actual strict enriched index.
The chosen projective models can be those of the chunk construction. -/
theorem bergnerCofibrantReplacementLiteralRestriction
    [ModelCategory SmallSimplicialCategory.{s}] (D : SmallSimplicialCategory.{s})
    (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
    (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    let C := CofibrantObject.HoCat.resolutionObj D
    let p := CofibrantObject.HoCat.pResolutionObj D
    ∀ (Mc : ProjectiveModel C T) (Md : ProjectiveModel D T),
      letI := Mc.model
      letI := Md.model
      (modelLocalizedRestriction p Mc.weakEquivalences_eq Md.weakEquivalences_eq).IsEquivalence := by
  intro C p Mc Md
  let := Mc.model
  let := Md.model
  have hgen : bergnerGenerators.rlp p := by
    rw [← rlp_weakSaturation.{s}, ← hC, cofibrations_rlp]
    exact mem_trivialFibrations p
  obtain ⟨hobj, hhom⟩ := (bergnerGenerators_rlp_iff p).1 hgen
  let hpush (P Q : Arrow SSet.{s}) (hp : Cofibration P.hom) (hq : Cofibration Q.hom) :=
    (kanPush P Q hp hq).1
  let hleft (P Q : Arrow SSet.{s}) (hp : Cofibration P.hom) (hq : Cofibration Q.hom)
      (hw : WeakEquivalence P.hom) := (kanPush P Q hp hq).2 (.inl hw)
  let hright (P Q : Arrow SSet.{s}) (hp : Cofibration P.hom) (hq : Cofibration Q.hom)
      (hw : WeakEquivalence Q.hom) := (kanPush P Q hp hq).2 (.inr hw)
  let := weakEquivalences_isMonoidal_of_pushoutProduct kanCofibrant hleft hright
  have hp : enrichedWeakEquivalences SSet.{s} p := by
    apply enrichedWeakEquivalences_of_surjective _ _ hobj
    intro x y
    have h := hhom x y
    change (cofibrations SSet.{s}).rlp _ at h
    rw [cofibrations_rlp] at h
    exact ((mem_trivialFibrations_iff _).1 h).2
  have monoCof ⦃X Y : SSet.{s}⦄ (f : X ⟶ Y) [Mono f] : cofibrations SSet.{s} f :=
    monomorphisms.infer_property f
  have prodCof ⦃X Y X' Y' : SSet.{s}⦄ (f : X ⟶ Y) (g : X' ⟶ Y')
      (hf : cofibrations SSet.{s} f) (hg : cofibrations SSet.{s} g) :
      cofibrations SSet.{s} (prod.map f g) := by
    let : Mono f := hf
    let : Mono g := hg
    exact monoCof _
  let : IsSmall.{s} SSet.modelCategoryQuillen.J.{s} := by
    let : Small.{s} ℕ := small_lift.{0,0,s} _
    let (n : ℕ) : Small.{s} (Fin (n + 2)) := small_lift.{0,0,s} _
    unfold SSet.modelCategoryQuillen.J
    infer_instance
  have he := (enrichedDiagramRestrictionQuillenEquivalences T S I J boundaries
    SSet.modelCategoryQuillen.J kanCofibrant hT hI hJ boundaries_generate rfl
    hpush hleft hright @monoCof @prodCof p hp).1
  exact (modelLocalizedRestriction_isEquivalence_iff p Mc.weakEquivalences_eq
    Md.weakEquivalences_eq).2 he

include S in
/-- Literal restriction along the actual replacement preserves and reflects
isomorphism classes in the two chosen projective localizations. -/
theorem bergnerCofibrantReplacement_diagramIso_iff
    [ModelCategory SmallSimplicialCategory.{s}] (D : SmallSimplicialCategory.{s})
    (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
    (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    let C := CofibrantObject.HoCat.resolutionObj D
    let p := CofibrantObject.HoCat.pResolutionObj D
    ∀ (Mc : ProjectiveModel C T) (Md : ProjectiveModel D T),
      letI := Mc.model
      letI := Md.model
      let Lc := (weakEquivalences (EnrichedFunctorCategory SSet C A)).Q
      let Ld := (weakEquivalences (EnrichedFunctorCategory SSet D A)).Q
      ∀ F G, Nonempty (Lc.obj ((EnrichedFunctorCategory.restriction A p).obj F) ≅ Lc.obj ((EnrichedFunctorCategory.restriction A p).obj G)) ↔
        Nonempty (Ld.obj F ≅ Ld.obj G) := by
  intro C p Mc Md
  let := Mc.model
  let := Md.model
  let L := modelLocalizedRestriction p Mc.weakEquivalences_eq Md.weakEquivalences_eq
  let e := modelLocalizedRestrictionComparison p Mc.weakEquivalences_eq Md.weakEquivalences_eq
  let : L.IsEquivalence := bergnerCofibrantReplacementLiteralRestriction T S D hC hT I J hI hJ Mc Md
  intro Lc Ld F G
  exact ⟨fun ⟨i⟩ ↦ ⟨L.asEquivalence.fullyFaithfulFunctor.preimageIso
    (e.app F ≪≫ i ≪≫ (e.app G).symm)⟩,
    fun ⟨i⟩ ↦ ⟨(e.app F).symm ≪≫ L.mapIso i ≪≫ e.app G⟩⟩

include S in
/-- Every diagram on the actual replacement descends up to a projective
weak-equivalence class. The isomorphism is to the literal restriction
of a diagram on the original index. -/
theorem exists_projectiveDiagram_of_bergnerCofibrantReplacement
    [ModelCategory SmallSimplicialCategory.{s}] (D : SmallSimplicialCategory.{s})
    (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
    (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    let C := CofibrantObject.HoCat.resolutionObj D
    let p := CofibrantObject.HoCat.pResolutionObj D
    ∀ (Mc : ProjectiveModel C T) (Md : ProjectiveModel D T),
      letI := Mc.model
      letI := Md.model
      let Lc := (weakEquivalences (EnrichedFunctorCategory SSet C A)).Q
      ∀ G, ∃ F, Nonempty (Lc.obj ((EnrichedFunctorCategory.restriction A p).obj F) ≅ Lc.obj G) := by
  intro C p Mc Md
  let := Mc.model
  let := Md.model
  let Wd := weakEquivalences (EnrichedFunctorCategory SSet D A)
  let L := modelLocalizedRestriction p Mc.weakEquivalences_eq Md.weakEquivalences_eq
  let e := modelLocalizedRestrictionComparison p Mc.weakEquivalences_eq Md.weakEquivalences_eq
  let : L.IsEquivalence := bergnerCofibrantReplacementLiteralRestriction T S D hC hT I J hI hJ Mc Md
  intro Lc G
  obtain ⟨F, hF⟩ := (Localization.Construction.objEquiv Wd).surjective
    (L.asEquivalence.inverse.obj (Lc.obj G))
  exact ⟨F, ⟨(e.app F).symm ≪≫ L.mapIso (eqToIso hF) ≪≫
    L.asEquivalence.counitIso.app (Lc.obj G)⟩⟩


end

end HigherToposTheory.StrictSimplicialDiagrams
