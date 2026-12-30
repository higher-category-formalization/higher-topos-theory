module

public import HigherToposTheory.Chapter6.FiniteLimitCategoryColimits
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter4.RightAnodyneJoins
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import all HigherToposTheory.Chapter4.FiniteColimits
import all HigherToposTheory.Chapter2.UndercategoryFiberLimits

/-!
# Strict cocone fibers for the finite-limit completion

Restriction in the original joined cone is computed on its actual family
of cocones. The strict fiber in Cat∞ˡᵉˣ is represented inside the
ambient strict fiber by its literal image.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

/-- The literal parametrized cone classified by a probe of a strict fiber. -/
abbrev fiberCone {K X T : SSet.{u}} (p : K ⟶ X) (y : (Δ[0] : SSet.{u}) ⟶ X)
    (f : T ⟶ simplicialUndercategoryFiber p y) : simplicialJoin K T ⟶ X :=
  (simplicialUndercategoryFiberHomEquiv p y T f).val

/-- Restrict along the supplied shape map with a specified resulting diagram. -/
abbrev restrictFiber {A K X : SSet.{u}} (p : K ⟶ X) (k : A ⟶ K) {r : A ⟶ X}
    (h : k ≫ p = r) (y : (Δ[0] : SSet.{u}) ⟶ X) :
    simplicialUndercategoryFiber p y ⟶ simplicialUndercategoryFiber r y :=
  simplicialUndercategoryFiberRestrictTo p k h y

/-- Restricting the actual strict fiber is precomposition of the joined cone. -/
theorem fiberCone_restrict {A K X T : SSet.{u}} (p : K ⟶ X) (k : A ⟶ K) {r : A ⟶ X}
    (h : k ≫ p = r) (y : (Δ[0] : SSet.{u}) ⟶ X)
    (f : T ⟶ simplicialUndercategoryFiber p y) :
    fiberCone r y (f ≫ restrictFiber p k h y) =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 T) ≫ fiberCone p y f := by
  exact simplicialUndercategoryFiberHomEquiv_restrict p k h y f

/-- Successive restrictions agree on the actual strict fibers. -/
theorem restrictFiber_comp {A B K X : SSet.{u}} (p : K ⟶ X) (k : B ⟶ K) {r : B ⟶ X}
    (h : k ≫ p = r) (l : A ⟶ B) {s : A ⟶ X} (hl : l ≫ r = s)
    (y : (Δ[0] : SSet.{u}) ⟶ X) :
    restrictFiber p k h y ≫ restrictFiber r l hl y =
      restrictFiber p (l ≫ k) ((Category.assoc _ _ _).trans (congrArg (l ≫ ·) h |>.trans hl)) y := by
  unfold restrictFiber simplicialUndercategoryFiberRestrictTo
  rw [simplicialUndercategoryFiberChange_comp]
  simp only [Category.id_comp]

/-- The strict left-exact cocone fiber is canonically the full ambient
subcomplex on the vertices admitting an exact lift. -/
def catInfinityLexConeFiberIso {J : SSet.{u+1}}
    (p : J ⟶ (catInfinityLex.{u} : SSet.{u+1}))
    (y : (Δ[0] : SSet.{u+1}) ⟶ (catInfinityLex.{u} : SSet.{u+1})) :
    simplicialUndercategoryFiber p y ≅
      (fullVertexImage (catInfinityLexConeFiberComparison p y) : SSet.{u+1}) :=
  asIso (Subcomplex.toRange (catInfinityLexConeFiberComparison p y)) ≪≫
    Subcomplex.eqToIso (range_catInfinityLexConeFiberComparison p y)

@[reassoc (attr := simp)]
theorem catInfinityLexConeFiberIso_hom_ι {J : SSet.{u+1}}
    (p : J ⟶ (catInfinityLex.{u} : SSet.{u+1}))
    (y : (Δ[0] : SSet.{u+1}) ⟶ (catInfinityLex.{u} : SSet.{u+1})) :
    (catInfinityLexConeFiberIso p y).hom ≫ (fullVertexImage (catInfinityLexConeFiberComparison p y)).ι =
      catInfinityLexConeFiberComparison p y := by
  unfold catInfinityLexConeFiberIso
  rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  exact Subcomplex.toRange_ι _


/-- A given fiber map restricts to a simplicial subcomplex and its strict preimage. -/
def fiberPreimageMap {A B : SSet.{u}} (f : A ⟶ B) (P : B.Subcomplex) :
    (P.preimage f).toSSet ⟶ P.toSSet :=
  Subcomplex.lift ((P.preimage f).ι ≫ f) (by
    rw [← Subcomplex.image_eq_range, Subcomplex.image_le_iff])

@[reassoc (attr := simp)]
theorem fiberPreimageMap_ι {A B : SSet.{u}} (f : A ⟶ B) (P : B.Subcomplex) :
    fiberPreimageMap f P ≫ P.ι = (P.preimage f).ι ≫ f :=
  Subcomplex.lift_ι _ _

/-- The restriction on the strict preimage is the actual pullback of the
given fiber map along the given inclusion. -/
theorem isPullback_fiberPreimageMap {A B : SSet.{u}} (f : A ⟶ B) (P : B.Subcomplex) :
    IsPullback (P.preimage f).ι (fiberPreimageMap f P) f P.ι := by
  have hw := (fiberPreimageMap_ι f P).symm
  let l (s : PullbackCone f P.ι) : s.pt ⟶ (P.preimage f).toSSet :=
    Subcomplex.lift s.fst (by
      rw [← Subcomplex.preimage_eq_top_iff, ← Subcomplex.preimage_comp, s.condition,
        Subcomplex.preimage_comp, Subcomplex.preimage_ι]
      rfl)
  have hl (s : PullbackCone f P.ι) : l s ≫ (P.preimage f).ι = s.fst :=
    Subcomplex.lift_ι _ _
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw l hl ?_ ?_)
  · intro s
    apply (cancel_mono P.ι).1
    rw [Category.assoc, ← hw, ← Category.assoc, hl, s.condition]
  · intro s m hm _
    exact (cancel_mono (P.preimage f).ι).1 (hm.trans (hl s).symm)

/-- Trivial Kan fiber restriction remains trivial on a strict selection of
the target cocones. -/
theorem trivialKanFibrations_fiberPreimageMap {A B : SSet.{u}} (f : A ⟶ B)
    (P : B.Subcomplex) (hf : trivialKanFibrations f) :
    trivialKanFibrations (fiberPreimageMap f P) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at *
  exact (monomorphisms _).rlp.of_isPullback (isPullback_fiberPreimageMap f P) hf

/-- The original fiber restriction along a right-anodyne inclusion remains
a trivial Kan fibration with the supplied target diagram. -/
theorem trivialKanFibrations_restrictFiber {A K X : SSet.{u}} [X.Quasicategory]
    (p : K ⟶ X) (k : A ⟶ K) (hk : IsRightAnodyne k) {r : A ⟶ X}
    (h : k ≫ p = r) (y : (Δ[0] : SSet.{u}) ⟶ X) :
    trivialKanFibrations (restrictFiber p k h y) := by
  subst r
  exact trivialKanFibrations_simplicialUndercategoryFiberRestrict p k hk y

/-- The completed end of the interval is right-anodyne as a subdiagram. -/
theorem completedEnd_rightAnodyne (J : SSet.{u}) :
    IsRightAnodyne (joinIntervalConeInclusion J 1) := by
  apply isRightAnodyne_simplicialJoin_map_id
  change IsRightAnodyne (stdSimplex.δ (0 : Fin 2))
  rw [stdSimplex.δ_zero_eq_const]
  exact isRightAnodyne_const_stdSimplex_last 1

/-- The entire apex edge can be kept when extending the probe of a supplied
joined cocone interval. -/
theorem apexInterval_rightAnodyne (J : SSet.{u}) :
    IsRightAnodyne (simplicialJoinInr J (Δ[1] : SSet.{u})) := by
  exact isRightAnodyne_simplicialJoinInr_of_anodyne_vertex (stdSimplex.δ (0 : Fin 2))
    anodyneExtensions_deltaZero

end
end HigherToposTheory.FiniteLimitColimit
