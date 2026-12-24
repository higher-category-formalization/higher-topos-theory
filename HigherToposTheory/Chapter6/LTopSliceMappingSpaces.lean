module

public import HigherToposTheory.Chapter6.LTopPushouts
public import HigherToposTheory.Chapter6.SliceClassifyingTopos
public import HigherToposTheory.Chapter6.SliceMappingSpaces
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import HigherToposTheory.Chapter6.SliceInverseImages
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Maps from a slice in `LTop`

Let `U` be an object of an ∞-topos `X`, with the pullback functor `π* : X ⟶ X_{/U}`. By
[HTT Remark 6.3.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=636), the maps from
`X_{/U}` to an ∞-topos `Z` in `LTop` under a given `φ : X ⟶ Z` form the space of global
sections of `φ(U)`. This module states this for the Hom complexes of the simplicial category
`lTopSimplicial`, whose coherent nerve is `LTop`.

- `lTopSectionPairs U Z` is the Kan complex of pairs of an inverse image functor `φ : X ⟶ Z` and an
  arrow `1 ⟶ φ(U)`.
- `fibration_lTopSectionPairsProjection`: the projection to the mapping space from `X` to `Z` is a
  Kan fibration.
- `exists_mappingSpace_equivalence_lTopSectionPairs_fiber`: its fibre over `φ` is equivalent to
  `Map_Z(1, φ(U))`.
- `categoricalEquivalences_lTopSectionEvaluation_slice`: evaluation at the diagonal section
  `1 ⟶ π*(U)` is an equivalence from the mapping space of `X_{/U}` to `lTopSectionPairs U Z`.
- `lTopSectionEvaluation_projection`: this equivalence lies over the composition with `π*`.

So `Map_Z(1, φ(U))` is the homotopy fibre over `φ` of the composition with `π*`. The mapping spaces
of the undercategory of `LTop` at `X` are not used.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open SliceClassification

noncomputable section

/-- The space of pairs of an inverse image functor `φ : X ⟶ Z` and an arrow `1 ⟶ φ(U)` of `Z` with
final source, in the universe of the mapping spaces of `LTop`. -/
@[expose] def lTopSectionPairs {X : SSet.{u + 1}} (U : X _⦋0⦌) (Z : SSet.{u + 1}) : SSet.{u + 2} :=
  (SSet.uliftFunctor.{u + 2, u + 1}).obj (equivalenceCore (sectionPairs U Z) : SSet.{u + 1})

/-- The projection from the pairs `(φ, 1 ⟶ φ(U))` to the mapping space of `LTop`. -/
@[expose] def lTopSectionPairsProjection {X : LTopStrict.{u}} (U : X.val.1 _⦋0⦌)
    (Z : LTopStrict.{u}) : lTopSectionPairs U Z.val.1 ⟶ (X ⟶[SSet.{u + 2}] Z) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (pullback.snd
    (pointedObjectsTarget Z.val.1) (inverseImageEvaluation U Z.val.1))) ≫ (lTopHomIso X Z).inv

/-- Let `p : X ⟶ A` be an inverse image functor and let `α : 1 ⟶ p(U)` be an arrow of `A` with final
source. This map sends `k : A ⟶ Z` in `LTop` to the pair of `p ≫ k` and `k(α)`. -/
@[expose] def lTopSectionEvaluation {X A : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    (hp : IsInverseImageFunctor p) {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌}
    (α : Edge o (p.app (op ⦋0⦌) U)) (ho : IsFinal A.val.1 o) (Z : LTopStrict.{u}) :
    (A ⟶[SSet.{u + 2}] Z) ⟶ lTopSectionPairs U Z.val.1 :=
  (lTopHomIso A Z).hom ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map
    (equivalenceCoreMap (sectionComparison hp α ho Z.val.1))

private theorem comp_iso_inv {C : Type*} [Category* C] {H H' E K K' : C} {a : H ⟶ H'} {c : H' ⟶ E}
    {q : E ⟶ K'} {k : H ⟶ K} {k' : H' ⟶ K'} (b : K ≅ K') (hk : k ≫ b.hom = a ≫ k')
    (hc : c ≫ q = k') : (a ≫ c) ≫ q ≫ b.inv = k := by
  rw [Category.assoc, ← Category.assoc c, hc, ← Category.assoc, ← hk, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The evaluation at `α` lies over the composition with `p`. -/
theorem lTopSectionEvaluation_projection {X A : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    (hp : IsInverseImageFunctor p) {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌}
    (α : Edge o (p.app (op ⦋0⦌) U)) (ho : IsFinal A.val.1 o) (Z : LTopStrict.{u}) :
    lTopSectionEvaluation hp α ho Z ≫ lTopSectionPairsProjection U Z =
      eHomWhiskerRight SSet.{u + 2} (LTopStrict.hom hp) Z := by
  refine comp_iso_inv (lTopHomIso X Z) (LTopStrict.eHomWhiskerRight_hom hp Z) ?_
  refine ((SSet.uliftFunctor.{u + 2, u + 1}).map_comp _ _).symm.trans (congrArg _ ?_)
  exact (equivalenceCoreFunctor.map_comp _ _).symm.trans
    (congrArg equivalenceCoreMap (sectionComparison_snd _ _ _ _))

private theorem fibration_comp_iso_inv {A B C : SSet.{u}} {q : A ⟶ B} (hq : Fibration q)
    (e : C ≅ B) : Fibration (q ≫ e.inv) :=
  inferInstance

/-- The projection from the pairs `(φ, 1 ⟶ φ(U))` is a Kan fibration. -/
theorem fibration_lTopSectionPairsProjection {X : LTopStrict.{u}} (U : X.val.1 _⦋0⦌)
    (Z : LTopStrict.{u}) : Fibration (lTopSectionPairsProjection U Z) := by
  have hZ := Z.property
  have := IsInfinityTopos.quasicategory_ambient hZ
  have := quasicategory_inverseImageFunctors X.val.1 Z.val.1
  have : (sectionPairs U Z.val.1).Quasicategory := quasicategory_sectionPairs hZ U
  have := (isLeftFibration_sectionPairs_snd hZ U).fibration_equivalenceCoreMap
  exact fibration_comp_iso_inv (SplitUniverseQuillen.fibration_ulift.{u + 1, u + 2} _) _

private theorem isPullback_uliftFunctor {P K L M : SSet.{u}} {f : P ⟶ K} {g : P ⟶ L} {a : K ⟶ M}
    {b : L ⟶ M} (h : IsPullback f g a b) :
    IsPullback ((SSet.uliftFunctor.{u + 1, u}).map f) ((SSet.uliftFunctor.{u + 1, u}).map g)
      ((SSet.uliftFunctor.{u + 1, u}).map a) ((SSet.uliftFunctor.{u + 1, u}).map b) := by
  have : CategoryTheory.Limits.PreservesFiniteLimits (SSet.uliftFunctor.{u + 1, u}) := by
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  exact h.map _

/-- A model for a fibre in a smaller universe. -/
private theorem exists_fibre_uliftFunctor {E B F : SSet.{u}} {q : E ⟶ B} {b : B _⦋0⦌}
    {H : SSet.{u + 1}} (e : H ≅ (SSet.uliftFunctor.{u + 1, u}).obj B) (h : H _⦋0⦌)
    (hh : e.hom.app (op ⦋0⦌) h = ULift.up b)
    (d : F ⟶ pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) (hd : categoricalEquivalences d) :
    ∃ d' : (SSet.uliftFunctor.{u + 1, u}).obj F ⟶ pullback
        ((SSet.uliftFunctor.{u + 1, u}).map q ≫ e.inv) (SSet.const h : (Δ[0] : SSet.{u + 1}) ⟶ H),
      categoricalEquivalences d' := by
  have hP := isPullback_uliftFunctor (IsPullback.of_hasPullback q
    (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))
  have hP' : IsPullback ((SSet.uliftFunctor.{u + 1, u}).map (pullback.fst q (SSet.const b)))
      ((SSet.uliftFunctor.{u + 1, u}).map (pullback.snd q (SSet.const b)) ≫
        (uliftStdIso.{u, u + 1} ⦋0⦌).hom)
      ((SSet.uliftFunctor.{u + 1, u}).map q ≫ e.inv) (SSet.const h) := by
    refine .of_iso hP (Iso.refl _) (Iso.refl _) (uliftStdIso.{u, u + 1} ⦋0⦌) e.symm ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, SSet.const_comp, hh]
      rfl
  exact ⟨(SSet.uliftFunctor.{u + 1, u}).map d ≫ hP'.isoPullback.hom,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hd)
      (categoricalEquivalences.of_isIso _)⟩

/-- The fibre of the projection over an inverse image functor `φ : X ⟶ Z` is equivalent to the space
of global sections `Map_Z(1, φ(U))`. -/
theorem exists_mappingSpace_equivalence_lTopSectionPairs_fiber {X Z : LTopStrict.{u}}
    {φ : X.val.1 ⟶ Z.val.1} (hφ : IsInverseImageFunctor φ) (U : X.val.1 _⦋0⦌) {t : Z.val.1 _⦋0⦌}
    (ht : IsFinal Z.val.1 t) :
    ∃ d : (SSet.uliftFunctor.{u + 2, u + 1}).obj (cylinderMappingFiber t (φ.app (op ⦋0⦌) U)) ⟶
        pullback (lTopSectionPairsProjection U Z)
          (SSet.const ((eHomEquiv SSet.{u + 2} (LTopStrict.hom hφ)).app (op ⦋0⦌) PUnit.unit) :
            (Δ[0] : SSet.{u + 2}) ⟶ (X ⟶[SSet.{u + 2}] Z)),
      categoricalEquivalences d := by
  obtain ⟨d, hd⟩ := exists_mappingSpace_equivalence_sectionPairs_fiber Z.property hφ U ht
  exact exists_fibre_uliftFunctor (lTopHomIso X Z) _ ((congrArg (fun a ↦
    (lTopHomIso X Z).hom.app (op ⦋0⦌) (a.app (op ⦋0⦌) PUnit.unit))
      (LTopStrict.eHomEquiv_hom hφ)).trans (lTopHomIso_lTopArrow hφ)) d hd

private theorem categoricalEquivalences_iso_comp {A B C : SSet.{u}} (e : A ≅ B) {f : B ⟶ C}
    (hf : categoricalEquivalences f) : categoricalEquivalences (e.hom ≫ f) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hf

/-- **[HTT Remark 6.3.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=636), maps from a
slice in `LTop`.** Let `U` be an object of an ∞-topos `X`, let `π* : X ⟶ X_{/U}` be right adjoint to
the projection, and let `α : 1 ⟶ π*(U)` be the component of the unit at the final object. For every
∞-topos `Z` the map from the mapping space of `LTop` which sends `k : X_{/U} ⟶ Z` to `k ∘ π*` and to
the section `k(α)` is an equivalence to the space of pairs of an inverse image functor `φ : X ⟶ Z`
and a global section `1 ⟶ φ(U)`. -/
theorem categoricalEquivalences_lTopSectionEvaluation_slice {X : SSet.{u + 1}} {U : X _⦋0⦌}
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (η : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π.inverseImage)
    (hη : η.IsUnit) (ho : IsFinal _ (overcategoryVertex (Edge.id U))) (Z : LTopStrict.{u}) :
    categoricalEquivalences (lTopSectionEvaluation (X := .of π.targetTopos)
      (A := .of π.sourceTopos) (.of_geometricMorphism π) (sliceUnitSection η) ho Z) := by
  have hZ := Z.property
  have := IsInfinityTopos.quasicategory_ambient hZ
  have h := categoricalEquivalences_sectionComparison_slice π.targetTopos π η hη _ rfl ho hZ
  have := quasicategory_inverseImageFunctors
    (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) Z.val.1
  have : (sectionPairs U Z.val.1).Quasicategory := quasicategory_sectionPairs hZ U
  have := equivalenceCore_kanComplex (sectionPairs U Z.val.1)
  have := equivalenceCore_kanComplex (inverseImageFunctors
    (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) Z.val.1 : SSet.{u + 1})
  have hcore : categoricalEquivalences (equivalenceCoreMap (sectionComparison
      (.of_geometricMorphism π) (sliceUnitSection η) ho Z.val.1)) :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences h)
  exact categoricalEquivalences_iso_comp _ (categoricalEquivalences_uliftFunctor_map hcore)

end

end HigherToposTheory
