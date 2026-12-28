module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.LimitsClosure
public import Mathlib.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense

/-!
# A small finite-limit site for étale sheaves

For a scheme `X`, close the image of Mathlib's affine étale site in `X.Etale` under
terminal objects and pullbacks. Mathlib's limit-closure theorem makes this full subcategory
essentially small in the universe of `X`'s points. Its small model embeds fully faithfully in
the actual small étale site and preserves finite limits. The induced topology gives the same
set-valued sheaves by restriction along this inclusion.

This supplies a site for the étale topos of an arbitrary scheme in the opening of
[HTT Example 7.1.6.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733),
printed p. 715.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HigherToposTheory.SmallEtaleLimitSite

universe u

/-- The two shapes needed to close the affine basis under finite limits. -/
abbrev limitShape : Bool → Type
  | false => Discrete PEmpty
  | true => WalkingCospan

instance (b : Bool) : SmallCategory (limitShape b) :=
  match b with
  | false => inferInstanceAs (SmallCategory (Discrete PEmpty))
  | true => inferInstanceAs (SmallCategory WalkingCospan)

variable (X : Scheme.{u})

/-- The closure of the affine étale objects under terminal objects, pullbacks and isomorphisms. -/
def hull : ObjectProperty X.Etale :=
  (Scheme.AffineEtale.Spec X).essImage.limitsClosure limitShape

instance : ObjectProperty.EssentiallySmall.{u} (hull X) := by
  unfold hull
  have (b : Bool) : Small.{u} (limitShape b) := by cases b <;> infer_instance
  have (b : Bool) : LocallySmall.{u} (limitShape b) := by cases b <;> infer_instance
  infer_instance

instance : (hull X).IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) :=
  (Scheme.AffineEtale.Spec X).essImage.instIsClosedUnderLimitsOfShapeLimitsClosure limitShape false

instance : (hull X).IsClosedUnderLimitsOfShape WalkingCospan :=
  (Scheme.AffineEtale.Spec X).essImage.instIsClosedUnderLimitsOfShapeLimitsClosure limitShape true

instance : CreatesFiniteLimits (hull X).ι :=
  createsFiniteLimitsOfCreatesTerminalAndPullbacks _

instance : HasFiniteLimits (hull X).FullSubcategory :=
  hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits (hull X).ι

/-- A same-universe small model of the full subcategory. -/
abbrev Site : Type u :=
  SmallModel.{u} (hull X).FullSubcategory

/-- The equivalence from the small site to the full subcategory of actual étale schemes. -/
def toHull : Site X ≌ (hull X).FullSubcategory :=
  (equivSmallModel.{u} _).symm

instance : HasFiniteLimits (Site X) where
  out _ _ _ := Adjunction.hasLimitsOfShape_of_equivalence (toHull X).functor

/-- The fully faithful functor to the actual étale site. -/
def inclusion : Site X ⥤ X.Etale :=
  (toHull X).functor ⋙ (hull X).ι

instance : (inclusion X).Full := by unfold inclusion; infer_instance
instance : (inclusion X).Faithful := by unfold inclusion; infer_instance
instance : PreservesFiniteLimits (inclusion X) := by unfold inclusion; infer_instance

/-- The affine étale functor factors through the full subcategory of its limit closure. -/
def affineToHull : X.AffineEtale ⥤ (hull X).FullSubcategory :=
  (hull X).lift (Scheme.AffineEtale.Spec X) fun A ↦
    ObjectProperty.limitsClosure.of_mem _ ((Scheme.AffineEtale.Spec X).obj_mem_essImage A)

/-- Choose representatives of affine étale objects in the small site. -/
def affineInclusion : X.AffineEtale ⥤ Site X :=
  affineToHull X ⋙ (toHull X).inverse

/-- The representatives recover the original affine étale functor, naturally in the charts. -/
def affineInclusionIso :
    affineInclusion X ⋙ inclusion X ≅ Scheme.AffineEtale.Spec X := calc
  _ ≅ affineToHull X ⋙ ((toHull X).inverse ⋙ (toHull X).functor) ⋙ (hull X).ι :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm
  _ ≅ affineToHull X ⋙ (hull X).ι := Functor.isoWhiskerLeft _
    (Functor.isoWhiskerRight (toHull X).counitIso _ ≪≫ Functor.leftUnitor _)
  _ ≅ _ := Iso.refl _

set_option backward.isDefEq.respectTransparency false in
/-- The terminal object of the small model maps to the identity étale scheme over `X`. -/
def terminalIso : (inclusion X).obj (⊤_ (Site X)) ≅ Scheme.Etale.mk (𝟙 X) :=
  ((terminalIsTerminal (C := Site X)).isTerminalObj (inclusion X) _).uniqueUpToIso
    (MorphismProperty.Over.mkIdTerminal @AlgebraicGeometry.Etale.{u} X)

instance : (inclusion X).IsCoverDense X.smallEtaleTopology where
  is_cover Y := X.smallEtaleTopology.superset_covering (by
    rintro Z f ⟨⟨A, a, b, rfl⟩⟩
    let e := (affineInclusionIso X).app A
    exact ⟨⟨(affineInclusion X).obj A, a ≫ e.inv, e.hom ≫ b, by simp⟩⟩)
    ((Scheme.AffineEtale.Spec X).is_cover_of_isCoverDense X.smallEtaleTopology Y)

/-- The topology induced from the actual small étale topology. -/
def topology : GrothendieckTopology (Site X) :=
  (inclusion X).inducedTopology X.smallEtaleTopology

instance : (inclusion X).IsDenseSubsite (topology X) X.smallEtaleTopology := by
  unfold topology
  infer_instance

/-- Covering sieves are exactly those whose pushforwards cover in the actual étale site. -/
theorem mem_topology_iff {U : Site X} (S : Sieve U) :
    S ∈ topology X U ↔ S.functorPushforward (inclusion X) ∈
      X.smallEtaleTopology ((inclusion X).obj U) :=
  (inclusion X).mem_inducedTopology_iff_of_isCoverDense X.smallEtaleTopology S

/-- Every actual étale scheme admits a same-universe covering family from the small model. -/
theorem exists_cover (Y : X.Etale) :
    ∃ (I : Type u) (U : I → Site X) (f : ∀ i, (inclusion X).obj (U i) ⟶ Y),
      Sieve.ofArrows (fun i ↦ (inclusion X).obj (U i)) f ∈ X.smallEtaleTopology Y := by
  let d := (Scheme.AffineEtale.Spec X).oneHypercoverDenseData
    (Scheme.AffineEtale.topology X) X.smallEtaleTopology Y
  let e (i : d.I₀) := (affineInclusionIso X).app (d.X i)
  let f (i : d.I₀) := (e i).hom ≫ d.f i
  refine ⟨d.I₀, fun i ↦ (affineInclusion X).obj (d.X i), f, ?_⟩
  refine X.smallEtaleTopology.superset_covering
    (S := Sieve.ofArrows _ d.f) ?_ d.mem₀
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro i
  simpa [f] using (Sieve.ofArrows _ f).downward_closed
    (Sieve.ofArrows_mk _ f i) (e i).inv

instance : (inclusion X).IsOneHypercoverDense.{u} (topology X) X.smallEtaleTopology :=
  Functor.IsOneHypercoverDense.of_hasPullbacks (exists_cover X)

/-- Restriction along the actual inclusion compares ordinary étale sheaves with the small site. -/
def restrictSheaves :
    Sheaf X.smallEtaleTopology (Type u) ≌ Sheaf (topology X) (Type u) :=
  let F := (inclusion X).sheafPushforwardContinuous (Type u) (topology X) X.smallEtaleTopology
  have : F.IsEquivalence := Functor.isEquivalence_of_isOneHypercoverDense _ _ _ _
  F.asEquivalence

end HigherToposTheory.SmallEtaleLimitSite
