module

public import HigherToposTheory.Chapter7.WielandFiniteSite
public import HigherToposTheory.Chapter7.WielandSieveElements
import Mathlib.GroupTheory.GroupAction.Basic

/-! # Restricted sieves on the finite Wieland site

For the finite-site presentation of HTT Warning 7.2.2.31, a map from an orbit
probe to a finite action lands in one invariant orbit subaction. -/

public section

open CategoryTheory Function Opposite FintypeCatDiscrete

namespace HigherToposTheory.WielandProfiniteSite
namespace SieveComponents

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]

/-- The actual orbit classes of the finite action represented by `X`. -/
abbrev Branch (X : FiniteSite p) :=
  MulAction.orbitRel.Quotient (Multiplicative ℤ_[p]) ((finiteSiteEquiv p).functor.obj X).obj.V

/-- An orbit with its restricted continuous action. -/
def orbitActionObj (A : FiniteActions p)
    (c : MulAction.orbitRel.Quotient (Multiplicative ℤ_[p]) A.obj.V) : FiniteActions p := by
  classical
  let B := Action.FintypeCat.ofMulAction (Multiplicative ℤ_[p]) (FintypeCat.of c.orbit)
  refine ⟨B, (Action.isContinuous_def _).2 ?_⟩
  let _ : TopologicalSpace A.obj.V := ⊥
  let _ : TopologicalSpace c.orbit := ⊥
  have : DiscreteTopology A.obj.V := ⟨rfl⟩
  have : DiscreteTopology c.orbit := ⟨rfl⟩
  change Continuous (fun z : Multiplicative ℤ_[p] × c.orbit ↦ z.1 • z.2)
  rw [continuous_discrete_rng]
  intro y
  have h := (Action.isContinuous_def A.obj).1 A.property
  have hv : Continuous (fun z : Multiplicative ℤ_[p] × c.orbit ↦ (z.1, z.2.val)) :=
    continuous_fst.prodMk (continuous_of_discreteTopology.comp continuous_snd)
  have ho := (h.comp hv).isOpen_preimage _ (isOpen_discrete ({y.val} : Set A.obj.V))
  convert ho using 1
  ext z
  exact Subtype.ext_iff

/-- Inclusion of the invariant subtype before transport to the small model. -/
def orbitIncl (A : FiniteActions p)
    (c : MulAction.orbitRel.Quotient (Multiplicative ℤ_[p]) A.obj.V) :
    orbitActionObj p A c ⟶ A :=
  ⟨{ hom := FintypeCat.homMk (Subtype.val : c.orbit → A.obj.V), comm := fun _ ↦ rfl }⟩

/-- The invariant orbit subtype transported back into the small finite site. -/
def branchObj (X : FiniteSite p) (c : Branch p X) : FiniteSite p :=
  (finiteSiteEquiv p).inverse.obj (orbitActionObj p ((finiteSiteEquiv p).functor.obj X) c)

/-- Inclusion of that orbit into the original finite action. -/
def branchι (X : FiniteSite p) (c : Branch p X) : branchObj p X c ⟶ X :=
  (finiteSiteEquiv p).functor.preimage ((finiteSiteEquiv p).counitIso.hom.app _ ≫ orbitIncl p _ c)

private abbrev coord (X : FiniteSite p) (c : Branch p X) :=
  (finiteSiteEquiv p).counitIso.app (orbitActionObj p ((finiteSiteEquiv p).functor.obj X) c)

private theorem branchι_apply (X : FiniteSite p) (c : Branch p X) (z : (finitePoints p).obj (branchObj p X c)) :
    (finitePoints p).map (branchι p X c) z = ((coord p X c).hom.hom.hom z : c.orbit).val := by
  change ((finiteSiteEquiv p).functor.map _).hom.hom z = _
  rw [branchι, Functor.map_preimage]
  rfl

private theorem point_mem (X : FiniteSite p) (c : Branch p X) (z : (finitePoints p).obj (branchObj p X c)) :
    (finitePoints p).map (branchι p X c) z ∈ c.orbit := by
  rw [branchι_apply]
  exact ((coord p X c).hom.hom.hom z : c.orbit).property

private instance pointsMulAction (X : FiniteSite p) :
    MulAction (Multiplicative ℤ_[p]) ((finitePoints p).obj X) :=
  inferInstanceAs (MulAction (Multiplicative ℤ_[p]) ((finiteSiteEquiv p).functor.obj X).obj.V)

private theorem equivariant {X Y : FiniteSite p} (f : X ⟶ Y) (g : Multiplicative ℤ_[p])
    (x : (finitePoints p).obj X) : (finitePoints p).map f (g • x) = g • (finitePoints p).map f x :=
  ConcreteCategory.congr_hom (((finiteSiteEquiv p).functor.map f).hom.comm g) x

private def probeZero (U : WielandObj p) : (finitePoints p).obj ((orbitInclusion p).obj U) :=
  (orbitComparison p U).inv.hom.hom (0 : ZMod (p ^ U.level))

private theorem probe_transitive (U : WielandObj p) (x : (finitePoints p).obj ((orbitInclusion p).obj U)) :
    ∃ g : Multiplicative ℤ_[p], g • probeZero p U = x := by
  let e := orbitComparison p U
  let z : ZMod (p ^ U.level) := e.hom.hom.hom x
  let g := Multiplicative.ofAdd (z.val : ℤ_[p])
  refine ⟨g, ?_⟩
  let zero : (orbitAction p U).obj.V := (0 : ZMod (p ^ U.level))
  have h : g • zero = z := by
    change PadicInt.toZModPow U.level (z.val : ℤ_[p]) + 0 = z
    rw [map_natCast, ZMod.natCast_zmod_val, add_zero]
  have w := ConcreteCategory.congr_hom (e.inv.hom.comm g) (0 : ZMod (p ^ U.level))
  change e.inv.hom.hom (g • zero) = g • probeZero p U at w
  rw [← w, h]
  change (e.hom ≫ e.inv).hom.hom x = x
  rw [Iso.hom_inv_id]
  rfl

/-- The orbit class of a point in the original finite-site object. -/
@[expose] def pointBranch {X : FiniteSite p} (x : (finitePoints p).obj X) : Branch p X :=
  Quotient.mk (MulAction.orbitRel (Multiplicative ℤ_[p]) ((finiteSiteEquiv p).functor.obj X).obj.V) x

/-- The image of a probe lands in the branch determined by its value at zero. -/
def probeBranch {U : WielandObj p} {X : FiniteSite p} (f : (orbitInclusion p).obj U ⟶ X) : Branch p X :=
  pointBranch p ((finitePoints p).map f (probeZero p U))

private theorem probe_mem {U : WielandObj p} {X : FiniteSite p} (f : (orbitInclusion p).obj U ⟶ X)
    (z : (finitePoints p).obj ((orbitInclusion p).obj U)) :
    (finitePoints p).map f z ∈ (probeBranch p f).orbit := by
  obtain ⟨g, rfl⟩ := probe_transitive p U z
  rw [equivariant]
  exact MulAction.mem_orbit (show ((finiteSiteEquiv p).functor.obj X).obj.V from
    (finitePoints p).map f (probeZero p U)) g

private def factorIn {X Y : FiniteSite p} (f : Y ⟶ X) (c : Branch p X)
    (h : ∀ z, (finitePoints p).map f z ∈ c.orbit) :
    (finiteSiteEquiv p).functor.obj Y ⟶ orbitActionObj p ((finiteSiteEquiv p).functor.obj X) c :=
  ⟨{ hom := FintypeCat.homMk fun z ↦ (⟨(finitePoints p).map f z, h z⟩ : c.orbit)
     comm := fun g ↦ by
       ext z
       exact Subtype.ext (equivariant p f g z) }⟩

private def corestrict {X Y : FiniteSite p} (f : Y ⟶ X) (c : Branch p X)
    (h : ∀ z, (finitePoints p).map f z ∈ c.orbit) : Y ⟶ branchObj p X c :=
  (finiteSiteEquiv p).functor.preimage (factorIn p f c h ≫ (coord p X c).inv)

private theorem corestrict_comp {X Y : FiniteSite p} (f : Y ⟶ X) (c : Branch p X)
    (h : ∀ z, (finitePoints p).map f z ∈ c.orbit) :
    corestrict p f c h ≫ branchι p X c = f := by
  apply (finiteSiteEquiv p).functor.map_injective
  rw [Functor.map_comp, corestrict, branchι, Functor.map_preimage, Functor.map_preimage,
    Category.assoc]
  change factorIn p f c h ≫ (coord p X c).inv ≫ (coord p X c).hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc]
  rfl

/-- The canonical factorization of a probe through its invariant orbit subtype. -/
def probeFactor {U : WielandObj p} {X : FiniteSite p} (f : (orbitInclusion p).obj U ⟶ X) :
    (orbitInclusion p).obj U ⟶ branchObj p X (probeBranch p f) :=
  corestrict p f _ (probe_mem p f)

theorem probeFactor_comp {U : WielandObj p} {X : FiniteSite p} (f : (orbitInclusion p).obj U ⟶ X) :
    probeFactor p f ≫ branchι p X (probeBranch p f) = f :=
  corestrict_comp p f _ _

private theorem branch_of_comp {U : WielandObj p} {X : FiniteSite p} {c : Branch p X}
    (g : (orbitInclusion p).obj U ⟶ branchObj p X c) : probeBranch p (g ≫ branchι p X c) = c := by
  unfold probeBranch pointBranch
  rw [Functor.map_comp]
  exact MulAction.orbitRel.Quotient.mem_orbit.mp (point_mem p X c ((finitePoints p).map g (probeZero p U)))

instance (X : FiniteSite p) (c : Branch p X) : Mono (branchι p X c) := by
  have : Mono (orbitIncl p ((finiteSiteEquiv p).functor.obj X) c) := by
    constructor
    intro Y f g h
    ext z
    exact Subtype.ext (ConcreteCategory.congr_hom (congrArg (fun k ↦ k.hom.hom) h) z)
  apply (finiteSiteEquiv p).functor.mono_of_mono_map
  rw [branchι, Functor.map_preimage]
  infer_instance

/-- Postcomposition by the inclusions is a bijection on arrows from every standard probe. -/
theorem branch_postcomp_bijective (X : FiniteSite p) (U : WielandObj p) :
    Bijective (fun t : Σ c : Branch p X, (orbitInclusion p).obj U ⟶ branchObj p X c ↦
      t.2 ≫ branchι p X t.1) := by
  constructor
  · rintro ⟨c, g⟩ ⟨d, k⟩ h
    obtain rfl : c = d := (branch_of_comp p g).symm.trans ((congrArg (probeBranch p) h).trans (branch_of_comp p k))
    exact congrArg (Sigma.mk c) ((cancel_mono _).1 h)
  · exact fun f ↦ ⟨⟨_, probeFactor p f⟩, probeFactor_comp p f⟩

/-- The actual sieve presheaf restricted to the original orbit probes. -/
abbrev restrictedSieve {X : FiniteSite p} (R : Sieve X) : (WielandObj p)ᵒᵖ ⥤ Type :=
  (orbitInclusion p).op ⋙ R.functor

/-- The presheaf on probes for each orbit pullback of the sieve. -/
abbrev branchPresheaf {X : FiniteSite p} (R : Sieve X) (c : Branch p X) :=
  restrictedSieve p (R.pullback (branchι p X c))

/-- The disjoint sum of the restricted pullbacks to the orbit subactions. -/
abbrev branches {X : FiniteSite p} (R : Sieve X) :=
  sigmaPresheaf (branchPresheaf (p := p) R)

private def assemble {X : FiniteSite p} (R : Sieve X) (U : (WielandObj p)ᵒᵖ) :
    (branches p R).obj U → (restrictedSieve p R).obj U :=
  fun ⟨c, g⟩ ↦ ⟨g.val ≫ branchι p X c, g.property⟩

private theorem assemble_bijective {X : FiniteSite p} (R : Sieve X) (U : (WielandObj p)ᵒᵖ) :
    Bijective (assemble p R U) := by
  constructor
  · rintro ⟨c, g⟩ ⟨d, k⟩ h
    have he : g.val ≫ branchι p X c = k.val ≫ branchι p X d := congrArg Subtype.val h
    obtain rfl : c = d := (branch_of_comp p g.val).symm.trans
      ((congrArg (probeBranch p) he).trans (branch_of_comp p k.val))
    exact congrArg (Sigma.mk c) (Subtype.ext ((cancel_mono _).1 he))
  · rintro ⟨f, hf⟩
    exact ⟨⟨probeBranch p f, ⟨probeFactor p f, show R (probeFactor p f ≫ _) from
      (probeFactor_comp p f).symm ▸ hf⟩⟩, Subtype.ext (probeFactor_comp p f)⟩

/-- Splitting of every restricted sieve by the orbit of the image of a probe. Its forward map
is postcomposition with the actual branch inclusions. -/
def restrictedSieveIso {X : FiniteSite p} (R : Sieve X) : branches p R ≅ restrictedSieve p R :=
  NatIso.ofComponents (fun U ↦ (Equiv.ofBijective _ (assemble_bijective p R U)).toIso) (by
    intro U V f
    apply ConcreteCategory.hom_ext
    rintro ⟨c, g⟩
    exact Subtype.ext (Category.assoc _ _ _))

theorem restrictedSieveIso_hom_apply {X : FiniteSite p} (R : Sieve X) (U : (WielandObj p)ᵒᵖ)
    (c : Branch p X) (g : (restrictedSieve p (R.pullback (branchι p X c))).obj U) :
    ((restrictedSieveIso p R).hom.app U ⟨c, g⟩).val = g.val ≫ branchι p X c := by
  unfold restrictedSieveIso
  rfl

/-- Enlargement of a restricted sieve on the orbit probes. -/
abbrev restrictedInclusion {X : FiniteSite p} {R T : Sieve X} (h : R ≤ T) :
    restrictedSieve p R ⟶ restrictedSieve p T :=
  Functor.whiskerLeft (orbitInclusion p).op (Sieve.natTransOfLe h)

/-- Enlarge the sieve on each branch without changing the orbit or its probe arrow. -/
@[expose] def branchesInclusion {X : FiniteSite p} {R T : Sieve X} (h : R ≤ T) :
    branches p R ⟶ branches p T where
  app _ := TypeCat.ofHom fun ⟨c,g⟩ ↦ ⟨c, ⟨g.val, h _ g.property⟩⟩
  naturality _ _ _ := rfl

/-- Splitting is natural for the inclusion of any two sieves, in particular for the map
from a sieve to the top sieve in the descent test. -/
@[reassoc] theorem restrictedSieveIso_inclusion {X : FiniteSite p} {R T : Sieve X} (h : R ≤ T) :
    branchesInclusion p h ≫ (restrictedSieveIso p T).hom =
      (restrictedSieveIso p R).hom ≫ restrictedInclusion p h := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  rintro ⟨c, g⟩
  apply Subtype.ext
  exact (restrictedSieveIso_hom_apply p T U c _).trans (restrictedSieveIso_hom_apply p R U c g).symm

/-- An equivariant map induces a map on orbit classes. -/
def mapBranch {X Y : FiniteSite p} (φ : X ⟶ Y) : Branch p X → Branch p Y :=
  Quotient.map ((finitePoints p).map φ) (by
    rintro x y ⟨γ, hγ⟩
    exact ⟨γ, (equivariant p φ γ y).symm.trans (congrArg ((finitePoints p).map φ) hγ)⟩)

@[simp] theorem mapBranch_pointBranch {X Y : FiniteSite p} (φ : X ⟶ Y)
    (x : (finitePoints p).obj X) :
    mapBranch p φ (pointBranch p x) = pointBranch p ((finitePoints p).map φ x) := by
  unfold mapBranch pointBranch
  rfl

private theorem branch_image_mem {X Y : FiniteSite p} (φ : X ⟶ Y) (c : Branch p X)
    (z : (finitePoints p).obj (branchObj p X c)) :
    (finitePoints p).map (branchι p X c ≫ φ) z ∈ (mapBranch p φ c).orbit := by
  rw [Functor.map_comp, types_comp_apply]
  apply MulAction.orbitRel.Quotient.mem_orbit.mpr
  exact congrArg (mapBranch p φ) (MulAction.orbitRel.Quotient.mem_orbit.mp (point_mem p X c z))

/-- The restriction of an equivariant map to a source orbit and its image orbit. -/
def branchMap {X Y : FiniteSite p} (φ : X ⟶ Y) (c : Branch p X) :
    branchObj p X c ⟶ branchObj p Y (mapBranch p φ c) :=
  corestrict p (branchι p X c ≫ φ) _ (branch_image_mem p φ c)

@[reassoc] theorem branchMap_comp {X Y : FiniteSite p} (φ : X ⟶ Y) (c : Branch p X) :
    branchMap p φ c ≫ branchι p Y (mapBranch p φ c) = branchι p X c ≫ φ :=
  corestrict_comp p _ _ _

/-- Postcompose the probes in a pullback sieve with the target map. -/
@[expose] def restrictedPostcomp {X Y : FiniteSite p} (φ : X ⟶ Y) (T : Sieve Y) :
    restrictedSieve p (T.pullback φ) ⟶ restrictedSieve p T where
  app _ := TypeCat.ofHom fun f ↦ ⟨f.val ≫ φ, f.property⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro f
    exact Subtype.ext (Category.assoc _ _ _)

/-- Postcompose branch probes with the restrictions of the target map to the image orbits. -/
@[expose] def branchesPostcomp {X Y : FiniteSite p} (φ : X ⟶ Y) (T : Sieve Y) :
    branches p (T.pullback φ) ⟶ branches p T where
  app _ := TypeCat.ofHom fun ⟨c, g⟩ ↦ ⟨mapBranch p φ c, ⟨g.val ≫ branchMap p φ c, by
    change T ((g.val ≫ branchMap p φ c) ≫ _)
    rw [Category.assoc, branchMap_comp, ← Category.assoc]
    exact g.property⟩⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨c, g⟩
    exact congrArg (Sigma.mk (mapBranch p φ c)) (Subtype.ext (Category.assoc _ _ _))

/-- The splitting commutes with postcomposition, even when distinct source orbits have
the same image. -/
@[reassoc] theorem restrictedSieveIso_postcomp {X Y : FiniteSite p} (φ : X ⟶ Y) (T : Sieve Y) :
    branchesPostcomp p φ T ≫ (restrictedSieveIso p T).hom =
      (restrictedSieveIso p (T.pullback φ)).hom ≫ restrictedPostcomp p φ T := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  rintro ⟨c, g⟩
  apply Subtype.ext
  change (g.val ≫ branchMap p φ c) ≫ branchι p Y (mapBranch p φ c) =
    (g.val ≫ branchι p X c) ≫ φ
  exact (Category.assoc _ _ _).trans ((congrArg (g.val ≫ ·) (branchMap_comp p φ c)).trans
    (Category.assoc _ _ _).symm)

/-- A covering sieve meets every branch at an actual standard orbit probe. The converse holds
because an equivariant image containing one point of an orbit contains every point of it. -/
theorem covering_iff_probe_on_each_branch {X : FiniteSite p} (R : Sieve X) :
    R ∈ finiteTopology p X ↔ ∀ c : Branch p X, ∃ U : WielandObj p,
      Nonempty ((restrictedSieve p (R.pullback (branchι p X c))).obj (op U)) := by
  rw [mem_finiteTopology_iff]
  constructor
  · intro h c
    obtain ⟨Y, k, hk, y, hy⟩ := h c.out
    obtain ⟨U, a, z, hz⟩ := exists_orbit_over p Y y
    let f := a ≫ k
    have wz : (finitePoints p).map f z = c.out := by
      change (finitePoints p).map (a ≫ k) z = _
      rw [Functor.map_comp, types_comp_apply, hz, hy]
    have hc : probeBranch p f = c := by
      have hh := MulAction.orbitRel.Quotient.mem_orbit.mp (probe_mem p f z)
      rw [wz] at hh
      exact hh.symm.trans c.out_eq
    obtain rfl := hc
    refine ⟨U, ⟨⟨probeFactor p f, ?_⟩⟩⟩
    change R (probeFactor p f ≫ _)
    rw [probeFactor_comp]
    exact R.downward_closed hk a
  · intro h x
    obtain ⟨U, ⟨g⟩⟩ := h (pointBranch p x)
    let f := g.val ≫ branchι p X (pointBranch p x)
    let z := probeZero p U
    have he : pointBranch p x = pointBranch p ((finitePoints p).map f z) :=
      (branch_of_comp p g.val).symm
    obtain ⟨γ, hγ⟩ := Quotient.exact he
    exact ⟨_, f, g.property, γ • z, (equivariant p f γ z).trans hγ⟩

section Chart

variable {X : FiniteSite p} (R : Sieve X) (c : Branch p X) {V : WielandObj p}
    (e : (orbitInclusion p).obj V ≅ branchObj p X c)

/-- The sieve on the original orbit site represented by a supplied chart of the branch. -/
def chartSieve : Sieve V :=
  (R.pullback (e.hom ≫ branchι p X c)).functorPullback (orbitInclusion p)

theorem mem_chartSieve {U : WielandObj p} (a : U ⟶ V) :
    chartSieve p R c e a ↔ R ((orbitInclusion p).map a ≫ e.hom ≫ branchι p X c) := Iff.rfl

private def chartSection (U : (WielandObj p)ᵒᵖ) :
    (chartSieve p R c e).functor.obj U → (branchPresheaf p R c).obj U :=
  fun a ↦ ⟨(orbitInclusion p).map a.val ≫ e.hom, by
    change R (((orbitInclusion p).map a.val ≫ e.hom) ≫ branchι p X c)
    rw [Category.assoc]
    exact a.property⟩

private theorem chartSection_bijective (U : (WielandObj p)ᵒᵖ) :
    Bijective (chartSection p R c e U) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply (orbitInclusion p).map_injective
    exact (cancel_mono e.hom).1 (congrArg Subtype.val h)
  · intro g
    let a := (orbitInclusion p).preimage (g.val ≫ e.inv)
    have ha : (orbitInclusion p).map a ≫ e.hom = g.val := by
      rw [show (orbitInclusion p).map a = g.val ≫ e.inv from (orbitInclusion p).map_preimage _]
      simp
    refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
    rw [mem_chartSieve, ← Category.assoc, ha]
    exact g.property

/-- A supplied orbit chart identifies the ordinary sieve presheaf with the branch
of the finite-site restricted sieve, naturally in the probe. -/
def chartSieveIso : (chartSieve p R c e).functor ≅ branchPresheaf p R c :=
  NatIso.ofComponents (fun U ↦ (Equiv.ofBijective _ (chartSection_bijective p R c e U)).toIso) (by
    intro U W f
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change (orbitInclusion p).map (f.unop ≫ a.val) ≫ e.hom =
      (orbitInclusion p).map f.unop ≫ (orbitInclusion p).map a.val ≫ e.hom
    rw [Functor.map_comp, Category.assoc])

theorem chartSieveIso_hom_apply (U : (WielandObj p)ᵒᵖ) (a : (chartSieve p R c e).functor.obj U) :
    ((chartSieveIso p R c e).hom.app U a).val = (orbitInclusion p).map a.val ≫ e.hom := by
  unfold chartSieveIso chartSection
  rfl

/-- On the original orbit site the chart sieve covers exactly when some probe has a
section in the finite-site branch. -/
theorem chartSieve_cover_iff :
    chartSieve p R c e ∈ wielandTopology p V ↔
      ∃ U : WielandObj p, Nonempty ((branchPresheaf p R c).obj (op U)) := by
  rw [mem_wielandTopology_iff]
  constructor
  · rintro ⟨U, a, ha⟩
    exact ⟨U, ⟨(chartSieveIso p R c e).hom.app (op U) ⟨a, ha⟩⟩⟩
  · rintro ⟨U, ⟨g⟩⟩
    let a := (chartSieveIso p R c e).inv.app (op U) g
    exact ⟨U, a.val, a.property⟩

end Chart

/-- With a chart for each orbit, the finite-site covering condition can be checked
on the original site one chart at a time. -/
theorem covering_iff_chartSieves {X : FiniteSite p} (R : Sieve X)
    {V : Branch p X → WielandObj p}
    (e : ∀ c, (orbitInclusion p).obj (V c) ≅ branchObj p X c) :
    R ∈ finiteTopology p X ↔ ∀ c, chartSieve p R c (e c) ∈ wielandTopology p (V c) := by
  rw [covering_iff_probe_on_each_branch]
  exact forall_congr' fun c ↦ (chartSieve_cover_iff p R c (e c)).symm

end
end SieveComponents
end HigherToposTheory.WielandProfiniteSite
