module

public import HigherToposTheory.Chapter7.OrdinarySiteSheaves
public import HigherToposTheory.Chapter7.HomotopyCategorySheavesPullback
public import HigherToposTheory.Chapter7.WielandProfiniteSite
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams

/-!
# Internal zero-truncation of an ordinary-site sheaf infinity-category

Under the actual site-topos/reflectivity hypothesis of HTT Proposition 6.2.2.7, an internally
zero-truncated sheaf is ambient zero-truncated as a space presheaf. The converse uses the
actual fully faithful sheaf inclusion. The two full simplicial inclusions therefore induce an
ordinary equivalence from the homotopy category of internally zero-truncated sheaves to the
ambient zero-truncated site-local presheaves. This compares the former with ordinary sheaves on
the original site by the established ambient comparison.

For Wieland's actual profinite `ℤ_p` site, the ambient comparison identifies the ambient
zero-truncated sheaves with continuous `ℤ_p`-sets unconditionally, and the internal comparison
identifies `hτ≤0 Shv(N(C_p))` with that category under the named site-topos hypothesis.

Source: [HTT Proposition 6.2.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597),
[Proposition 5.5.6.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=514) and [Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
IAS April 2017. Hub #3956. General site-topos existence and the further cohomological-dimension
and nonhypercompleteness statements remain separate.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial
open HigherToposTheory.OrdinarySiteSheaves HigherToposTheory.OrdinaryTruncatedPresheaves
open HigherToposTheory.HomotopyCategorySheaves HigherToposTheory.SiteSheaves
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.WielandProfiniteSite

universe u

namespace HigherToposTheory.OrdinarySiteInternalTruncation

noncomputable section

variable (I : Type u) [SmallCategory I]
variable (J : CategoryTheory.GrothendieckTopology (nerve I).HomotopyCategory)

/-- The actual infinity-category of local sheaves for the corresponding topology. -/
abbrev SheafSpace : SSet.{u + 1} := sheavesOnSite (topology I J)

/-- The homotopy category of the original internally zero-truncated full subcategory. -/
abbrev InternalZeroSheaves := (truncatedObjects 0 (SheafSpace I J) : SSet.{u + 1}).HomotopyCategory

/-- The actual sheaf inclusion preserves and detects zero-truncated objects when it is the
right adjoint of the site-topos localization. Preservation uses left exactness of the right
adjoint, and detection uses the actual full-subcategory mapping spaces. -/
theorem internal_truncated_iff_ambient (hJ : IsSheafTopos (topology I J))
    (z : (SheafSpace I J) _⦋0⦌) : IsTruncatedObject 0 z ↔ IsTruncatedObject 0 z.val := by
  constructor
  · intro hz
    let : (SheafSpace I J).Quasicategory := hJ.isInfinityTopos.connectivityAmbient.quasicategory
    obtain ⟨L, adj, -⟩ := hJ.isGeometricMorphism_ι
    have hleft := adj.isLeftExact_right hJ.isInfinityTopos.admitsFiniteColimits_op
    exact hleft.isTruncatedObject_map (fun K hK p ↦ by
      let : K.Finite := hK
      exact (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hJ.isInfinityTopos.admitsFiniteColimits_op) K p) 0 hz
  · exact IsTruncatedObject.of_fullSubcategory

/-- The actual composite of the internal truncation inclusion and the sheaf inclusion. -/
@[expose] def internalInclusion : (truncatedObjects 0 (SheafSpace I J) : SSet.{u + 1}) ⟶
    presheaves (nerve I) :=
  (truncatedObjects 0 (SheafSpace I J)).ι ≫ (sheavesOnSite (topology I J)).ι

/-- The actual composite inclusion lifted to the ordinary ambient zero-truncated full subcategory. -/
@[expose] def internalTruncationFunctor (hJ : IsSheafTopos (topology I J)) :
    InternalZeroSheaves I J ⥤ TruncatedPresheaves I :=
  ObjectProperty.lift _ (mapHomotopyCategory (internalInclusion I J)) fun X ↦ by
    induction X using HomotopyCategory.rec with
    | mk x =>
      change IsTruncatedObject 0 x.val.val
      exact (internal_truncated_iff_ambient I J hJ x.val).1 ((mem_fullSubcategory_obj_zero
        (truncatedObjectProperty 0 (SheafSpace I J)) x.val).1 x.property)

/-- The actual inclusion induces a functor into the ambient zero-truncated site-local category. -/
@[expose] def internalToAmbient (hJ : IsSheafTopos (topology I J)) :
    InternalZeroSheaves I J ⥤ AmbientLocalSheaves I J :=
  ObjectProperty.lift _ (internalTruncationFunctor I J hJ) fun X ↦ by
    induction X using HomotopyCategory.rec with
    | mk x =>
      change IsLocal (coveringSubobjectMaps (topology I J)) x.val.val
      exact (mem_sheavesOnSite_iff (topology I J) x.val.val).1 x.val.property

/-- Forgetting the two ordinary full-subcategory predicates recovers the original map of
homotopy categories induced by the two simplicial inclusions. -/
theorem internalToAmbient_forget (hJ : IsSheafTopos (topology I J)) :
    internalToAmbient I J hJ ⋙ (localProperty I J).ι ⋙
      (truncatedObjectProperty 0 (printedPresheaves (nerve I))).ι =
        mapHomotopyCategory (internalInclusion I J) := by
  rfl

/-- The internal zero-truncation is equivalent, on its actual homotopy category, to the
ambient zero-truncated local presheaves under the existing site-topos hypothesis. -/
def internalAmbientEquivalence (hJ : IsSheafTopos (topology I J)) :
    InternalZeroSheaves I J ≌ AmbientLocalSheaves I J := by
  let : (SheafSpace I J).Quasicategory := hJ.isInfinityTopos.connectivityAmbient.quasicategory
  let ffA := Classical.choice ((isFullyFaithful_fullSubcategory_ι
    (truncatedObjectProperty 0 (SheafSpace I J))).ordinary)
  let ffB := Classical.choice ((isFullyFaithful_fullSubcategory_ι
    (fun F ↦ IsLocal (coveringSubobjectMaps (topology I J)) (HomotopyCategory.objEquiv F))).ordinary)
  have hmap : mapHomotopyCategory (internalInclusion I J) =
      mapHomotopyCategory (truncatedObjects 0 (SheafSpace I J)).ι ⋙
        mapHomotopyCategory (sheavesOnSite (topology I J)).ι :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  have ff₀ : (mapHomotopyCategory (internalInclusion I J)).FullyFaithful :=
    hmap.symm ▸ ffA.comp ffB
  have ff₁ : (internalToAmbient I J hJ ⋙ ((localProperty I J).ι ⋙
      (truncatedObjectProperty 0 (printedPresheaves (nerve I))).ι)).FullyFaithful := by
    rw [internalToAmbient_forget]
    exact ff₀
  let ff : (internalToAmbient I J hJ).FullyFaithful := ff₁.ofCompFaithful
  let : (internalToAmbient I J hJ).Full := ff.full
  let : (internalToAmbient I J hJ).Faithful := ff.faithful
  let : (internalToAmbient I J hJ).EssSurj := ⟨fun F ↦ by
    let z := HomotopyCategory.objEquiv F.obj.obj
    have hzTr : IsTruncatedObject 0 z := F.obj.property
    have hzLoc : IsLocal (coveringSubobjectMaps (topology I J)) z := F.property
    let v : (SheafSpace I J) _⦋0⦌ := ⟨z, (mem_sheavesOnSite_iff (topology I J) z).2 hzLoc⟩
    have hv := (internal_truncated_iff_ambient I J hJ v).2 hzTr
    let t : (truncatedObjects 0 (SheafSpace I J) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨v, (mem_fullSubcategory_obj_zero (truncatedObjectProperty 0 (SheafSpace I J)) v).2 hv⟩
    have e : (internalToAmbient I J hJ).obj (HomotopyCategory.mk t) = F := by
      apply ObjectProperty.FullSubcategory.ext
      apply ObjectProperty.FullSubcategory.ext
      change HomotopyCategory.objEquiv.symm (HomotopyCategory.objEquiv F.obj.obj) = F.obj.obj
      exact Equiv.symm_apply_apply _ _
    exact ⟨HomotopyCategory.mk t, ⟨eqToIso e⟩⟩⟩
  let : (internalToAmbient I J hJ).IsEquivalence := { }
  exact (internalToAmbient I J hJ).asEquivalence

@[simp]
theorem internalAmbientEquivalence_functor (hJ : IsSheafTopos (topology I J)) :
    (internalAmbientEquivalence I J hJ).functor = internalToAmbient I J hJ := by
  unfold internalAmbientEquivalence
  rfl

/-- For the original ordinary site, its actual internal zero-truncated sheaves are equivalent
on homotopy categories to its ordinary set-valued sheaves, under the site-topos hypothesis. -/
def internalOrdinarySiteEquivalence (K : CategoryTheory.GrothendieckTopology I)
    (hK : IsSheafTopos (topology I (ordinaryTopologyOnHomotopy I K))) :
    InternalZeroSheaves I (ordinaryTopologyOnHomotopy I K) ≌ CategoryTheory.Sheaf K (Type u) :=
  (internalAmbientEquivalence I (ordinaryTopologyOnHomotopy I K) hK).trans
    (ordinarySiteEquivalence I K)

section Wieland

variable (p : ℕ) [Fact p.Prime]

/-- The ordinary category of ambient zero-truncated local presheaves on the actual Wieland site. -/
abbrev WielandAmbient := AmbientLocalSheaves (WielandObj p)
  (ordinaryTopologyOnHomotopy (WielandObj p) (wielandTopology p))

/-- The ambient zero-truncated local sheaves on Wieland's actual site identify with the actual
category of continuous `ℤ_p`-sets. -/
def wielandAmbientEquivalence : WielandAmbient p ≌ ContinuousZpSet.{0} p :=
  (ordinarySiteEquivalence (WielandObj p) (wielandTopology p)).trans
    (wielandSheafEquivContinuousZpSet.{0} p)

/-- Under the actual site-topos hypothesis, the internally zero-truncated sheaves of Wieland's
site identify on homotopy categories with the ordinary category of continuous `ℤ_p`-sets. -/
def wielandInternalEquivalence (h : IsSheafTopos (wielandInfinityTopology p)) :
    (truncatedObjects 0 (wielandInfinitySheaves p : SSet.{1}) : SSet.{1}).HomotopyCategory ≌
      ContinuousZpSet.{0} p := by
  change IsSheafTopos (topology (WielandObj p)
    (ordinaryTopologyOnHomotopy (WielandObj p) (wielandTopology p))) at h
  exact (internalOrdinarySiteEquivalence (WielandObj p) (wielandTopology p) h).trans
    (wielandSheafEquivContinuousZpSet.{0} p)

end Wieland

end

end HigherToposTheory.OrdinarySiteInternalTruncation
