module

public import HigherToposTheory.Chapter7.WielandProfiniteSite
public import Mathlib.CategoryTheory.Galois.ContAction
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Galois.Examples
public import Mathlib.Algebra.Group.Action.TypeTags

/-!
# A finite-limit site for Wieland's orbits

For [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754)
(April 2017, p. 736), replace the category of single orbits by a small model of
finite continuous actions. This site has finite limits. Its topology is joint
surjectivity, and restriction along the original orbits gives an equivalence of
ordinary sheaf categories. The space-valued comparison remains separate.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits FintypeCatDiscrete

universe u

namespace HigherToposTheory.WielandProfiniteSite

variable (p : ℕ) [hp : Fact p.Prime]

/-- Finite continuous actions of the additive group of the p-adic integers. -/
abbrev FiniteActions := ContAction FintypeCat.{0} (Multiplicative ℤ_[p])

/-- Forgetting continuity and replacing each finite set by its skeletal model
embeds the finite actions fully faithfully in a small category. -/
theorem essentiallySmall_finiteActions : EssentiallySmall.{0} (FiniteActions p) :=
  essentiallySmall_of_fully_faithful
    ((Action.isContinuous FintypeCat.{0} (Multiplicative ℤ_[p])).ι ⋙
      (FintypeCat.Skeleton.equivalence.symm.mapAction (Multiplicative ℤ_[p])).functor)

attribute [local instance] essentiallySmall_finiteActions

/-- The small finite-limit site used to compare with the original orbits. -/
abbrev FiniteSite := SmallModel.{0} (FiniteActions p)

/-- Realization of the small model by actual finite continuous actions. -/
abbrev finiteSiteEquiv := (equivSmallModel.{0} (FiniteActions p)).symm

instance finiteSite_hasFiniteLimits : HasFiniteLimits (FiniteSite p) where
  out _ _ _ := Adjunction.hasLimitsOfShape_of_equivalence (finiteSiteEquiv p).functor

/-- Underlying sets in the small model. -/
abbrev finitePoints : FiniteSite p ⥤ Type :=
  (finiteSiteEquiv p).functor ⋙ (Action.isContinuous FintypeCat.{0} (Multiplicative ℤ_[p])).ι ⋙
    forget (Action FintypeCat.{0} (Multiplicative ℤ_[p]))

/-- A finite continuous set as a Mathlib finite action. -/
def asFiniteAction (X : ContinuousZpSet.{0} p) [Fintype X.carrier] : FiniteActions p :=
  ⟨Action.FintypeCat.ofMulAction (Multiplicative ℤ_[p]) (FintypeCat.of X.carrier), by
    apply (Action.isContinuous_def _).2
    exact X.continuous_vadd⟩

/-- The finite continuous action on a single quotient. -/
def orbitAction (X : WielandObj p) : FiniteActions p := by
  letI : NeZero (p ^ X.level) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  letI : Fintype (quotientContinuousZpSet p X.level).carrier :=
    inferInstanceAs (Fintype (ZMod (p ^ X.level)))
  exact asFiniteAction p (quotientContinuousZpSet p X.level)

/-- The original quotient actions and the original equivariant functions. -/
def orbitActions : WielandObj p ⥤ FiniteActions p where
  obj := orbitAction p
  map f := ⟨{ hom := FintypeCat.homMk f.toFun
              comm := fun g ↦ by
                ext x
                exact f.map_add_toZModPow g.toAdd x }⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The action comparison keeps exactly the morphisms of the orbit site. -/
def orbitActionsFullyFaithful : (orbitActions p).FullyFaithful where
  preimage f :=
    { toFun := fun x ↦ f.hom.hom x
      map_add_toZModPow := fun g x ↦
        ConcreteCategory.congr_hom (f.hom.comm (Multiplicative.ofAdd g)) x }
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (orbitActions p).Full := (orbitActionsFullyFaithful p).full
instance : (orbitActions p).Faithful := (orbitActionsFullyFaithful p).faithful

/-- The original orbits in the small finite-limit site. -/
abbrev orbitInclusion : WielandObj p ⥤ FiniteSite p :=
  orbitActions p ⋙ (finiteSiteEquiv p).inverse

/-- A covering sieve on the finite-action site hits every point. Stability is
computed on the underlying pullback of sets. -/
def finiteTopology : GrothendieckTopology (FiniteSite p) where
  sieves X := {S | ∀ x : (finitePoints p).obj X,
    ∃ (Y : FiniteSite p) (f : Y ⟶ X), S f ∧ ∃ y, (finitePoints p).map f y = x}
  top_mem' X x := ⟨X, 𝟙 X, trivial, x, by simp⟩
  pullback_stable' X Y S f hS y := by
    obtain ⟨Z, g, hg, z, hz⟩ := hS ((finitePoints p).map f y)
    have hpull := (IsPullback.of_hasPullback f g).map (finitePoints p)
    obtain ⟨w, hw, _⟩ := ((Types.isPullback_iff _ _ _ _).1 hpull).2.2 y z hz.symm
    refine ⟨_, pullback.fst f g, ?_, w, hw⟩
    change S (pullback.fst f g ≫ f)
    rw [pullback.condition]
    exact S.downward_closed hg _
  transitive' X S hS R hR x := by
    obtain ⟨Y, f, hf, y, rfl⟩ := hS x
    obtain ⟨Z, g, hg, z, rfl⟩ := hR hf y
    exact ⟨Z, g ≫ f, hg, z, by simp⟩

theorem mem_finiteTopology_iff {X : FiniteSite p} (S : Sieve X) :
    S ∈ finiteTopology p X ↔ ∀ x : (finitePoints p).obj X,
      ∃ (Y : FiniteSite p) (f : Y ⟶ X), S f ∧ ∃ y, (finitePoints p).map f y = x := Iff.rfl

/-- Every point in a finite continuous action is in the image of one of the
original quotients. The level is allowed to depend on the point. -/
theorem exists_orbit_map (X : FiniteActions p) (x : X.obj.V) :
    ∃ (Y : WielandObj p) (f : (orbitActions p).obj Y ⟶ X), f.hom.hom (0 : ZMod (p ^ Y.level)) = x := by
  let _ : AddAction ℤ_[p] X.obj.V :=
    { vadd := fun g y ↦ (X.obj.ρ (Multiplicative.ofAdd g)).asHom y
      zero_vadd := fun y ↦ by
        change (X.obj.ρ 1).asHom y = y
        rw [map_one]
        rfl
      add_vadd := fun a b y ↦ by
        change (X.obj.ρ (Multiplicative.ofAdd a * Multiplicative.ofAdd b)).asHom y = _
        rw [map_mul]
        rfl }
  have ho : IsOpen {g : ℤ_[p] | g +ᵥ x = x} := by
    have hh := (Action.isContinuous_def X.obj).1 X.property
    exact (hh.comp (continuous_id.prodMk (continuous_const (y := x)))).isOpen_preimage
      {x} (show @IsOpen X.obj.V ⊥ {x} from trivial)
  obtain ⟨n, hn⟩ := (isOpen_stabilizer_iff_exists_level x).1 ho
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have same (a b : ℤ_[p]) (h : PadicInt.toZModPow n a = PadicInt.toZModPow n b) :
      a +ᵥ x = b +ᵥ x := by
    have hfix := hn (a - b) (by rw [map_sub, h, sub_self])
    calc
      a +ᵥ x = (b + (a - b)) +ᵥ x := by rw [add_sub_cancel]
      _ = b +ᵥ x := by rw [add_vadd, hfix]
  let f : ZMod (p ^ n) → X.obj.V := fun z ↦ (z.val : ℤ_[p]) +ᵥ x
  refine ⟨⟨n⟩, ⟨⟨FintypeCat.homMk f, ?_⟩⟩, ?_⟩
  · intro g
    ext z
    change ZMod (p ^ n) at z
    change f (PadicInt.toZModPow n g.toAdd + z) = g.toAdd +ᵥ f z
    unfold f
    rw [← add_vadd]
    apply same
    rw [map_natCast, ZMod.natCast_zmod_val, map_add, map_natCast, ZMod.natCast_zmod_val]
  · change f 0 = x
    simp [f]

/-- Returning from the small model recovers the original quotient and its action. -/
abbrev orbitComparison (X : WielandObj p) :
    (finiteSiteEquiv p).functor.obj ((orbitInclusion p).obj X) ≅ (orbitActions p).obj X :=
  (finiteSiteEquiv p).counitIso.app ((orbitActions p).obj X)

/-- A point of a finite action in the small model comes from an actual orbit. -/
theorem exists_orbit_over (X : FiniteSite p) (x : (finitePoints p).obj X) :
    ∃ (Y : WielandObj p) (f : (orbitInclusion p).obj Y ⟶ X)
      (y : (finitePoints p).obj ((orbitInclusion p).obj Y)),
      (finitePoints p).map f y = x := by
  let E := finiteSiteEquiv p
  obtain ⟨Y, g, hg⟩ := exists_orbit_map p (E.functor.obj X) x
  let e := orbitComparison p Y
  let f := E.functor.preimage (e.hom ≫ g)
  let y := (0 : ZMod (p ^ Y.level))
  refine ⟨Y, f, e.inv.hom.hom y, ?_⟩
  change (E.functor.map f).hom.hom (e.inv.hom.hom y) = x
  unfold f
  rw [Functor.map_preimage]
  change (e.inv ≫ e.hom ≫ g).hom.hom y = x
  rw [Iso.inv_hom_id_assoc]
  exact hg

instance orbitInclusion_isCoverDense : (orbitInclusion p).IsCoverDense (finiteTopology p) where
  is_cover X := by
    intro x
    obtain ⟨Y, f, y, hy⟩ := exists_orbit_over p X x
    exact ⟨_, f, Presieve.in_coverByImage (orbitInclusion p) f, y, hy⟩

/-- Surjectivity of the quotient maps survives passage to the small model. -/
theorem orbitInclusion_surjective {X Y : WielandObj p} (f : X ⟶ Y) :
    Function.Surjective ((finitePoints p).map ((orbitInclusion p).map f)) := by
  intro y
  let eX := orbitComparison p X
  let eY := orbitComparison p Y
  obtain ⟨x, hx⟩ := surjective_hom f (eY.hom.hom.hom y)
  refine ⟨eX.inv.hom.hom x, ?_⟩
  let E := finiteSiteEquiv p
  have hn : eX.inv ≫ E.functor.map ((orbitInclusion p).map f) =
      (orbitActions p).map f ≫ eY.inv :=
    (E.counitIso.inv.naturality ((orbitActions p).map f)).symm
  change (eX.inv ≫ E.functor.map ((orbitInclusion p).map f)).hom.hom x = y
  rw [hn]
  change eY.inv.hom.hom (f.toFun x) = y
  rw [hx]
  change (eY.hom ≫ eY.inv).hom.hom y = y
  rw [Iso.hom_inv_id]
  rfl

/-- The induced topology is the original nonempty-sieve topology on orbits. -/
theorem orbit_pushforward_cover_iff {X : WielandObj p} (S : Sieve X) :
    S.functorPushforward (orbitInclusion p) ∈ finiteTopology p _ ↔ S ∈ wielandTopology p X := by
  rw [mem_wielandTopology_iff, mem_finiteTopology_iff]
  constructor
  · intro h
    let x := (orbitComparison p X).inv.hom.hom (0 : ZMod (p ^ X.level))
    obtain ⟨_, _, ⟨Y, g, _, hg, _⟩, _⟩ := h x
    exact ⟨Y, g, hg⟩
  · rintro ⟨Y, f, hf⟩ x
    obtain ⟨y, hy⟩ := orbitInclusion_surjective p f x
    exact ⟨_, (orbitInclusion p).map f, ⟨Y, f, 𝟙 _, hf, (Category.id_comp _).symm⟩, y, hy⟩

instance orbitInclusion_isDenseSubsite :
    (orbitInclusion p).IsDenseSubsite (wielandTopology p) (finiteTopology p) where
  functorPushforward_mem_iff := orbit_pushforward_cover_iff p _

/-- Restriction along the original quotient actions is an equivalence on
ordinary sheaves with values in any universe. -/
def finiteSiteSheafEquiv :
    Sheaf (finiteTopology p) (Type u) ≌ Sheaf (wielandTopology p) (Type u) :=
  ((orbitInclusion p).sheafPushforwardContinuous (Type u)
    (wielandTopology p) (finiteTopology p)).asEquivalence

/-- The forward functor is literally restriction of presheaves. -/
theorem finiteSiteSheafEquiv_obj (F : Sheaf (finiteTopology p) (Type u)) :
    ((finiteSiteSheafEquiv p).functor.obj F).obj = (orbitInclusion p).op ⋙ F.obj := rfl

/-- The finite-action presentation has the same ordinary topos of continuous sets. -/
def finiteSiteSheafEquivContinuousZpSet :
    Sheaf (finiteTopology p) (Type u) ≌ ContinuousZpSet.{u} p :=
  (finiteSiteSheafEquiv p).trans (wielandSheafEquivContinuousZpSet p)

end HigherToposTheory.WielandProfiniteSite

end
