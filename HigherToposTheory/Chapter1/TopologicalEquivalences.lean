module

public import HigherToposTheory.Chapter1.GeometricHomotopyComparison
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter1.TopologicalEquivalenceCriterion
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory

/-!
# Equivalences of topological categories

[HTT §1.1.3, printed p. 17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=35)
(April 9, 2017).

* Remark 1.1.3.5. The path-component category hC and the ordinary category underlying the
  H-enriched hC agree. The comparison `compareComponents` keeps the objects and acts on each
  hom set by the canonical bijection between path components of a CG space and maps out of
  the localized point. So it is bijective on objects and fully faithful.
* Definition 1.1.3.6. A topological functor is an equivalence when its H-enriched functor
  is an enriched equivalence. Concretely, every actual hom map is a weak homotopy equivalence
  and every object of the target is isomorphic in hD to an image. For the first condition we
  show that the localization of CG at weak homotopy equivalences inverts no other maps: we
  pass to singular complexes and use the Book's identification of simplicial geometric weak
  equivalences with the maps inverted in the Kan homotopy category.
* Remark 1.1.3.7. A point of a hom space is an equivalence when its path component is
  invertible in hC. An isomorphism of the underlying ordinary category is an equivalence. In
  the one-object category on the multiplicative monoid [0, 1] every point is an equivalence
  but only the unit is invertible.

The category H is the localization of the enriching category CG of compactly generated weakly
Hausdorff spaces, so the bijection of Remark 1.1.3.5 is stated for CG spaces.
-/

public section

open CategoryTheory MonoidalCategory EnrichedCategory
open LeanFormalizations.Quasicategories
open scoped unitInterval

universe u v w

namespace HigherToposTheory

noncomputable section

local notation "V" => CompactlyGeneratedWeakHausdorff
local notation "H" => GeometricHomotopyCategory
local notation "L" => toGeometricHomotopyCategory

/-- Two localizations at the same class detect the same invertible maps. -/
private theorem isIso_map_iff_of_isLocalization {C D₁ D₂ : Type*} [Category* C] [Category* D₁]
    [Category* D₂] (W : MorphismProperty C) (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂)
    [L₁.IsLocalization W] [L₂.IsLocalization W] {X Y : C} (f : X ⟶ Y) :
    IsIso (L₁.map f) ↔ IsIso (L₂.map f) :=
  (isIso_iff_of_reflects_iso (L₁.map f) (Localization.uniq L₁ L₂ W).functor).symm.trans
    (NatIso.isIso_map_iff (Localization.compUniqFunctor L₁ L₂ W) f)

/-- A map of CG spaces becomes invertible in H exactly when it is a weak homotopy
equivalence. -/
theorem isIso_toGeometricHomotopyCategory_map_iff {X Y : CompactlyGeneratedWeakHausdorff.{u}}
    (f : X ⟶ Y) : IsIso ((L).map f) ↔ cgWeakEquivalences f := by
  rw [isIso_localizedMap_iff_singular, ← cgSingular_weakEquivalence_iff,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  exact isIso_map_iff_of_isLocalization simplicialGeometricWeakEquivalences _ _ _

namespace TopologicalCategory

/-! ### Remark 1.1.3.5 -/

/-- **HTT Remark 1.1.3.5**, objects: the comparison of the path-component category with the
underlying category of the H-enrichment is a bijection on objects. -/
theorem compareComponents_obj_bijective (C : TopologicalCategory.{u, v}) :
    Function.Bijective (compareComponents C).obj :=
  Function.bijective_iff_has_inverse.2
    ⟨ForgetEnrichment.to H (C := geometricHomotopyEnrichment C), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **HTT Remark 1.1.3.5**, arrows: on the hom set from `x` to `y` the comparison is the
canonical bijection between the path components of the hom space and the maps from the unit
of H to its localization. -/
theorem compareComponents_map {C : TopologicalCategory.{u, v}} {x y : C}
    (f : toHo x ⟶ toHo y) :
    (compareComponents C).map f =
      geometricUnitHomEquiv ((show C from x) ⟶[V] (show C from y)) f :=
  rfl

/-! ### Definition 1.1.3.6 -/

variable {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}}

/-- **HTT Definition 1.1.3.6**: a topological functor is an equivalence (or weak equivalence)
when the induced functor of H-enriched homotopy categories is an enriched equivalence. -/
abbrev IsGeometricEquivalence (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D) :
    Prop :=
  EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F)

/-- The H-valued hom test holds exactly when every actual hom map is a weak homotopy
equivalence. -/
theorem isFullyFaithful_iff_weakHomotopyEquivalence
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D) :
    IsFullyFaithful F ↔ ∀ x y : C, IsWeakHomotopyEquivalence (cgContinuousMap (F.map x y)) :=
  (isFullyFaithful_iff F).trans (forall₂_congr fun _ _ ↦
    (isIso_toGeometricHomotopyCategory_map_iff _).trans (cgWeakEquivalences_iff _))

/-- **HTT Definition 1.1.3.6**, the concrete form: `F` is an equivalence exactly when each
map of hom spaces is a weak homotopy equivalence and each object of `D` is isomorphic in the
path-component category hD to an object `F x`. -/
theorem isGeometricEquivalence_iff_weakHomotopyEquivalence
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D) :
    IsGeometricEquivalence F ↔
      (∀ x y : C, IsWeakHomotopyEquivalence (cgContinuousMap (F.map x y))) ∧
        ∀ d : D, ∃ x : C, Nonempty (toHo (F.obj x) ≅ toHo d) := by
  rw [IsGeometricEquivalence, isGeometricEquivalence_iff,
    isFullyFaithful_iff_weakHomotopyEquivalence]
  exact and_congr Iff.rfl ⟨fun h d ↦ h.mem_essImage (toHo d), fun h ↦ ⟨fun d ↦ h d⟩⟩

/-! ### Remark 1.1.3.7 -/

/-- **HTT Remark 1.1.3.7**: a point of a hom space is an equivalence when its path component
is an isomorphism of the homotopy category. -/
@[expose] def IsMorphismEquivalence {x y : C} (f : homSpace x y) : Prop :=
  IsIso (classOf f)

/-- The same condition read in the ordinary category underlying the H-enriched hC. -/
theorem isMorphismEquivalence_iff_geometric {x y : C} (f : homSpace x y) :
    IsMorphismEquivalence f ↔ IsIso ((compareComponents C).map (classOf f)) :=
  ⟨fun (_ : IsIso (classOf f)) ↦ Functor.map_isIso _ (classOf f),
    fun _ ↦ (compareComponentsFullyFaithful C).isIso_of_isIso_map (classOf f)⟩

/-- An isomorphism of the ordinary category underlying `C` is an equivalence. -/
theorem isMorphismEquivalence_underlyingPoint {x y : C}
    (f : ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} x ⟶
      ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} y) [IsIso f] :
    IsMorphismEquivalence (underlyingPoint f) :=
  Functor.map_isIso (toHomotopyCategory C) f

private theorem continuous_uliftMul :
    Continuous (fun p : ULift.{u} I × ULift.{u} I ↦ ULift.up.{u} (p.1.down * p.2.down)) :=
  continuous_uliftUp.comp (Continuous.subtype_mk
    ((continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))) _)

/-- The multiplicative monoid [0, 1] regarded as a topological category with one object. Every
point of its hom space is an equivalence, but only the unit is invertible. -/
@[expose] def unitIntervalMonoid : TopologicalCategory.{u, v} where
  Obj := PUnit.{v + 1}
  enrichment :=
    { Hom := fun _ _ ↦ ⟨CompactlyGenerated.of (ULift.{u} I), isWeakHausdorff_of_t2 _⟩
      id := fun _ ↦ cgHom (ContinuousMap.const _ (ULift.up 1))
      comp := fun _ _ _ ↦ cgHom ⟨fun p ↦ ULift.up (p.1.down * p.2.down),
        by exact continuous_le_dom (compactGeneration_refines _) continuous_uliftMul.{u}⟩
      id_comp := by
        intro _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        exact congrArg ULift.up (one_mul f.down)
      comp_id := by
        intro _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        exact congrArg ULift.up (mul_one f.down)
      assoc := by
        intro _ _ _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        exact congrArg ULift.up (mul_assoc f.1.down f.2.1.down f.2.2.down) }

private abbrev monoidPoint : unitIntervalMonoid.{u, v} := PUnit.unit

/-- The point of the hom space given by an element of [0, 1]. -/
private abbrev monoidArrow (t : I) :
    ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} monoidPoint.{u, v} ⟶
      ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} monoidPoint.{u, v} :=
  ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{u}
    (cgHom (ContinuousMap.const _ (ULift.up t)))

private theorem monoid_isMorphismEquivalence (t : I) :
    IsMorphismEquivalence (underlyingPoint (monoidArrow.{u, v} t)) := by
  have h : classOf (underlyingPoint (monoidArrow.{u, v} t)) = 𝟙 (toHo monoidPoint.{u, v}) := by
    rw [← classOf_identityPoint, classOf_eq_iff]
    exact ⟨{
      toFun := fun s ↦ ULift.up (Set.Icc.convexComb t 1 s)
      continuous_toFun := continuous_uliftUp.comp (Set.Icc.continuous_convexComb _ _)
      source' := congrArg ULift.up (Set.Icc.convexComb_zero _ _)
      target' := congrArg ULift.up (Set.Icc.convexComb_one _ _) }⟩
  change IsIso (classOf (underlyingPoint (monoidArrow.{u, v} t)))
  rw [h]
  infer_instance

private theorem monoid_not_isIso {t : I} (ht : t ≠ 1) : ¬ IsIso (monoidArrow.{u, v} t) := by
  intro h
  have e := congrArg underlyingPoint (IsIso.hom_inv_id (monoidArrow.{u, v} t))
  let s : ULift.{u} I := underlyingPoint (inv (monoidArrow.{u, v} t))
  change (ULift.up (t * s.down) : ULift.{u} I) = ULift.up 1 at e
  have e' : t * s.down = 1 := congrArg ULift.down e
  refine ht (le_antisymm unitInterval.le_one' ?_)
  rw [← e']
  exact unitInterval.mul_le_left

/-- **HTT Remark 1.1.3.7**: being an equivalence is strictly weaker than being an isomorphism.
In the one-object category on the multiplicative monoid [0, 1], the point `1/2` is an
equivalence, while its arrow in the underlying ordinary category has no inverse. -/
theorem exists_isMorphismEquivalence_not_isIso :
    ∃ (D : TopologicalCategory.{u, v}) (x y : D)
      (f : ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} x ⟶
        ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} y),
      IsMorphismEquivalence (underlyingPoint f) ∧ ¬ IsIso f := by
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨unitIntervalMonoid, monoidPoint, monoidPoint, monoidArrow half,
    monoid_isMorphismEquivalence half, monoid_not_isIso fun h ↦ ?_⟩
  have := congrArg Subtype.val h
  norm_num [half] at this

end TopologicalCategory

end

end HigherToposTheory
