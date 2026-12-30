module

import HigherToposTheory.Chapter7.WielandFiniteOrbitProducts
import HigherToposTheory.Chapter6.ProductDiagramLegs

/-!
# Two level-one orbits at `p = 2`

The swap exchanges the tags. Translation by one moves only the false-tagged orbit.
For an arbitrary sheaf we compute the induced maps on its two product projections,
including the change of coordinates between independently chosen orbit parametrizations.
-/

open CategoryTheory Limits Function Opposite SSet FintypeCatDiscrete
open SSet.HomotopyCategory (homMk)
open HigherToposTheory HigherToposTheory.WielandProfiniteSite
open scoped Simplicial

namespace HigherToposTheoryExamples.WielandFiniteOrbitProductsTagged

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### 1. Two tagged copies of the level-one orbit at `p = 2` and real arrows -/

/-- Carrier of two tagged copies of the level-one `2`-adic orbit `ZMod 2`. -/
@[ext]
structure TaggedOrbitPair where
  tag : Bool
  val : ZMod (2 ^ 1)
  deriving DecidableEq

instance : Fintype TaggedOrbitPair :=
  Fintype.ofEquiv (Bool × ZMod (2 ^ 1))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.tag, x.val)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance : MulAction (Multiplicative ℤ_[2]) TaggedOrbitPair where
  smul g x := ⟨x.tag, PadicInt.toZModPow 1 g.toAdd + x.val⟩
  one_smul x := by
    refine TaggedOrbitPair.ext ?_ ?_
    · rfl
    show PadicInt.toZModPow 1 (1 : Multiplicative ℤ_[2]).toAdd + x.val = x.val
    change (PadicInt.toZModPow 1) 0 + x.val = x.val
    rw [map_zero, zero_add]
  mul_smul g h x := by
    refine TaggedOrbitPair.ext ?_ ?_
    · rfl
    show PadicInt.toZModPow 1 (g * h).toAdd + x.val =
      PadicInt.toZModPow 1 g.toAdd + (PadicInt.toZModPow 1 h.toAdd + x.val)
    change (PadicInt.toZModPow 1) (g.toAdd + h.toAdd) + x.val = _
    rw [map_add, add_assoc]

/-- Two tagged copies of the level-one orbit at `p = 2`, as a finite continuous `ℤ_[2]`-action. -/
def twoCopiesAction : FiniteActions 2 :=
  ⟨Action.FintypeCat.ofMulAction (Multiplicative ℤ_[2]) (FintypeCat.of TaggedOrbitPair), by
    apply (Action.isContinuous_def _).2
    let _ : TopologicalSpace TaggedOrbitPair := ⊥
    let _ : TopologicalSpace (ZMod (2 ^ 1)) := ⊥
    change Continuous (fun q : Multiplicative ℤ_[2] × TaggedOrbitPair ↦ q.1 • q.2)
    have h1 := (Action.isContinuous_def (orbitAction 2 ⟨1⟩).obj).1 (orbitAction 2 ⟨1⟩).property
    constructor
    intro s _
    have hpre : (fun q : Multiplicative ℤ_[2] × TaggedOrbitPair ↦ q.1 • q.2) ⁻¹' s =
        ⋃ x : TaggedOrbitPair,
          ((fun g : Multiplicative ℤ_[2] ↦ ((orbitAction 2 ⟨1⟩).obj.ρ g).asHom x.val) ⁻¹'
            (Set.ofPred fun z : ZMod (2 ^ 1) ↦ (⟨x.tag, z⟩ : TaggedOrbitPair) ∈ s)) ×ˢ
            ({x} : Set TaggedOrbitPair) := by
      ext ⟨g, x⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · intro h
        exact ⟨x, h, rfl⟩
      · rintro ⟨x', h, rfl⟩
        exact h
    rw [hpre]
    refine isOpen_iUnion fun x ↦ IsOpen.prod ?_ (show @IsOpen TaggedOrbitPair ⊥ {x} from trivial)
    exact (h1.comp (continuous_id.prodMk (continuous_const (y := x.val)))).isOpen_preimage
      _ (show @IsOpen (orbitAction 2 ⟨1⟩).obj.V ⊥ _ from trivial)⟩

/-- Inclusion of copy `b` (`false` or `true`) into `twoCopiesAction`. -/
def copyInclusionAction (b : Bool) : (orbitActions 2).obj ⟨1⟩ ⟶ twoCopiesAction :=
  ⟨{ hom := FintypeCat.homMk (fun z : ZMod (2 ^ 1) ↦ (⟨b, z⟩ : TaggedOrbitPair))
     comm := fun _ ↦ rfl }⟩

/-- Projection from `twoCopiesAction` onto the level-one orbit, forgetting the tag. -/
def projOrbitAction : twoCopiesAction ⟶ (orbitActions 2).obj ⟨1⟩ :=
  ⟨{ hom := FintypeCat.homMk (fun x : TaggedOrbitPair ↦ x.val)
     comm := fun _ ↦ rfl }⟩

/-- Exchange of the two tagged copies. -/
def swapAction : twoCopiesAction ⟶ twoCopiesAction :=
  ⟨{ hom := FintypeCat.homMk (fun x : TaggedOrbitPair ↦ ⟨!x.tag, x.val⟩)
     comm := fun _ ↦ rfl }⟩

/-- Translation by `1` on the `false` copy, fixing the `true` copy. -/
def translateLeftAction : twoCopiesAction ⟶ twoCopiesAction :=
  ⟨{ hom := FintypeCat.homMk (fun x : TaggedOrbitPair ↦
       if x.tag then x else ⟨false, x.val + 1⟩)
     comm := fun g ↦ by
       ext ⟨b, z⟩
       cases b
       · change (⟨false, PadicInt.toZModPow 1 g.toAdd + z + 1⟩ : TaggedOrbitPair) =
           ⟨false, PadicInt.toZModPow 1 g.toAdd + (z + 1)⟩
         rw [add_assoc]
       · rfl }⟩

theorem translate_one_apply (z : ZMod (2 ^ 1)) :
    (translate (p := 2) 1 1).toFun z = z + 1 := by
  have h := (translate (p := 2) 1 1).map_add_toZModPow (z.val : ℤ_[2]) 0
  rw [map_natCast, ZMod.natCast_zmod_val, add_zero, translate_zero_apply] at h
  exact h

private theorem translate_comp_translate :
    translate (p := 2) 1 1 ≫ translate (p := 2) 1 1 = 𝟙 (⟨1⟩ : WielandObj 2) := by
  apply (orbitActionsFullyFaithful 2).map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
  ext z
  change ZMod (2 ^ 1) at z
  change (translate (p := 2) 1 1).toFun ((translate (p := 2) 1 1).toFun z) = z
  rw [translate_one_apply, translate_one_apply]
  have h2 : (1 : ZMod (2 ^ 1)) + 1 = 0 := by decide
  rw [add_assoc, h2, add_zero]

private theorem copyInclusionAction_comp_projOrbit (b : Bool) :
    copyInclusionAction b ≫ projOrbitAction = 𝟙 ((orbitActions 2).obj ⟨1⟩) := rfl

theorem copyInclusionAction_comp_swap (b : Bool) :
    copyInclusionAction b ≫ swapAction = copyInclusionAction (!b) := rfl

theorem swapAction_comp_swapAction :
    swapAction ≫ swapAction = 𝟙 twoCopiesAction := by
  ext ⟨b, z⟩
  cases b <;> rfl

theorem copyInclusionAction_false_comp_translateLeft :
    copyInclusionAction false ≫ translateLeftAction =
      (orbitActions 2).map (translate (p := 2) 1 1) ≫ copyInclusionAction false := by
  ext z
  change ZMod (2 ^ 1) at z
  change (⟨false, z + 1⟩ : TaggedOrbitPair) = ⟨false, (translate (p := 2) 1 1).toFun z⟩
  rw [translate_one_apply]

theorem copyInclusionAction_true_comp_translateLeft :
    copyInclusionAction true ≫ translateLeftAction = copyInclusionAction true := rfl

theorem translateLeftAction_comp_translateLeftAction :
    translateLeftAction ≫ translateLeftAction = 𝟙 twoCopiesAction := by
  ext ⟨b, z⟩
  cases b
  · change (⟨false, z + 1 + 1⟩ : TaggedOrbitPair) = ⟨false, z⟩
    have h2 : (1 : ZMod (2 ^ 1)) + 1 = 0 := by decide
    rw [add_assoc, h2, add_zero]
  · rfl

/-- Two tagged copies of the level-one orbit at `p = 2`, as an object of `FiniteSite 2`. -/
abbrev twoCopiesSite : FiniteSite 2 :=
  (finiteSiteEquiv 2).inverse.obj twoCopiesAction

/-- The actual inclusion of copy `b` into `twoCopiesSite`. -/
def copyInclusion (b : Bool) : (orbitInclusion 2).obj ⟨1⟩ ⟶ twoCopiesSite :=
  (finiteSiteEquiv 2).inverse.map (copyInclusionAction b)

/-- Exchange of the two tagged copies in `FiniteSite 2`. -/
def swapCopies : twoCopiesSite ⟶ twoCopiesSite :=
  (finiteSiteEquiv 2).inverse.map swapAction

/-- Translation by `1` on the `false` copy, fixing the `true` copy, in `FiniteSite 2`. -/
def translateLeft : twoCopiesSite ⟶ twoCopiesSite :=
  (finiteSiteEquiv 2).inverse.map translateLeftAction

theorem copyInclusion_comp_swap (b : Bool) :
    copyInclusion b ≫ swapCopies = copyInclusion (!b) := by
  rw [copyInclusion, swapCopies, ← CategoryTheory.Functor.map_comp, copyInclusionAction_comp_swap]
  rfl

theorem swapCopies_comp_swapCopies :
    swapCopies ≫ swapCopies = 𝟙 twoCopiesSite := by
  rw [swapCopies, ← CategoryTheory.Functor.map_comp, swapAction_comp_swapAction,
    CategoryTheory.Functor.map_id]

theorem copyInclusion_false_comp_translateLeft :
    copyInclusion false ≫ translateLeft =
      (orbitInclusion 2).map (translate (p := 2) 1 1) ≫ copyInclusion false := by
  rw [copyInclusion, translateLeft, ← CategoryTheory.Functor.map_comp,
    copyInclusionAction_false_comp_translateLeft, CategoryTheory.Functor.map_comp]
  rfl

theorem copyInclusion_true_comp_translateLeft :
    copyInclusion true ≫ translateLeft = copyInclusion true := by
  rw [copyInclusion, translateLeft, ← CategoryTheory.Functor.map_comp,
    copyInclusionAction_true_comp_translateLeft]

theorem translateLeft_comp_translateLeft :
    translateLeft ≫ translateLeft = 𝟙 twoCopiesSite := by
  rw [translateLeft, ← CategoryTheory.Functor.map_comp, translateLeftAction_comp_translateLeftAction,
    CategoryTheory.Functor.map_id]

theorem swapCopies_ne_id : swapCopies ≠ 𝟙 twoCopiesSite := by
  intro h
  have h' : swapAction = 𝟙 twoCopiesAction :=
    (finiteSiteEquiv 2).inverse.map_injective (h.trans (CategoryTheory.Functor.map_id _ _).symm)
  have hval := congrArg (fun f : twoCopiesAction ⟶ twoCopiesAction ↦ f.hom.hom ⟨false, 0⟩) h'
  exact Bool.noConfusion (congrArg TaggedOrbitPair.tag hval)

theorem translateLeft_ne_id : translateLeft ≠ 𝟙 twoCopiesSite := by
  intro h
  have h' : translateLeftAction = 𝟙 twoCopiesAction :=
    (finiteSiteEquiv 2).inverse.map_injective (h.trans (CategoryTheory.Functor.map_id _ _).symm)
  have hval := congrArg (fun f : twoCopiesAction ⟶ twoCopiesAction ↦ f.hom.hom ⟨false, 0⟩) h'
  exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) (congrArg TaggedOrbitPair.val hval)

theorem translateLeft_ne_swapCopies : translateLeft ≠ swapCopies := by
  intro h
  have h' : translateLeftAction = swapAction :=
    (finiteSiteEquiv 2).inverse.map_injective h
  have hval := congrArg (fun f : twoCopiesAction ⟶ twoCopiesAction ↦ f.hom.hom ⟨false, 0⟩) h'
  exact Bool.noConfusion (congrArg TaggedOrbitPair.tag hval)

/-! ### 2. Orbit classification and comparison with `finiteOrbitι` -/

/-- Identification of the underlying small-model action of `twoCopiesSite` with `twoCopiesAction`. -/
abbrev twoCopiesComparison :
    (finiteSiteEquiv 2).functor.obj twoCopiesSite ≅ twoCopiesAction :=
  (finiteSiteEquiv 2).counitIso.app twoCopiesAction

private theorem twoCopiesComparison_hom_inv (x : TaggedOrbitPair) :
    twoCopiesComparison.hom.hom.hom (twoCopiesComparison.inv.hom.hom x) = x := by
  change (twoCopiesComparison.inv ≫ twoCopiesComparison.hom).hom.hom x = x
  rw [Iso.inv_hom_id]
  rfl

private theorem twoCopiesComparison_inv_hom
    (y : ((finiteSiteEquiv 2).functor.obj twoCopiesSite).obj.V) :
    twoCopiesComparison.inv.hom.hom (twoCopiesComparison.hom.hom.hom y) = y := by
  change (twoCopiesComparison.hom ≫ twoCopiesComparison.inv).hom.hom y = y
  rw [Iso.hom_inv_id]
  rfl

private theorem twoCopiesComparison_hom_smul (g : Multiplicative ℤ_[2])
    (y : ((finiteSiteEquiv 2).functor.obj twoCopiesSite).obj.V) :
    twoCopiesComparison.hom.hom.hom (g • y) = g • twoCopiesComparison.hom.hom.hom y :=
  ConcreteCategory.congr_hom (twoCopiesComparison.hom.hom.comm g) y

/-- The two orbit classes of `twoCopiesSite` correspond bijectively to `Bool`. -/
def orbitIndexEquivBool : finiteOrbitIndex 2 twoCopiesSite ≃ Bool where
  toFun c := Quotient.liftOn c (fun y ↦ (twoCopiesComparison.hom.hom.hom y).tag) (by
    intro y₁ y₂ h
    rcases h with ⟨g, rfl⟩
    rw [twoCopiesComparison_hom_smul]
    rfl)
  invFun b := Quotient.mk _ (twoCopiesComparison.inv.hom.hom ⟨b, 0⟩)
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h y =>
      apply Quotient.sound
      let z : ZMod (2 ^ 1) := (twoCopiesComparison.hom.hom.hom y).val
      refine ⟨Multiplicative.ofAdd (((-z).val : ℕ) : ℤ_[2]), ?_⟩
      apply Function.LeftInverse.injective twoCopiesComparison_inv_hom
      rw [twoCopiesComparison_hom_smul, twoCopiesComparison_hom_inv]
      apply TaggedOrbitPair.ext
      · rfl
      · change PadicInt.toZModPow 1 (((-z).val : ℕ) : ℤ_[2]) + z = 0
        rw [map_natCast, ZMod.natCast_zmod_val, neg_add_cancel]
  right_inv b := congrArg TaggedOrbitPair.tag (twoCopiesComparison_hom_inv ⟨b, 0⟩)

/-- Every orbit class of `twoCopiesSite` has exact level `1`. -/
theorem finiteOrbitLevel_twoCopiesSite (c : finiteOrbitIndex 2 twoCopiesSite) :
    finiteOrbitLevel 2 twoCopiesSite c = 1 := by
  let m := finiteOrbitLevel 2 twoCopiesSite c
  let i := finiteOrbitι 2 twoCopiesSite c
  let b := orbitIndexEquivBool c
  let : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  let f : ZMod (2 ^ m) → TaggedOrbitPair :=
    fun z ↦ twoCopiesComparison.hom.hom.hom
      ((finitePoints 2).map i ((orbitComparison 2 ⟨m⟩).inv.hom.hom z))
  have hf_inj : Injective f := by
    have h1 : Injective twoCopiesComparison.hom.hom.hom :=
      Function.LeftInverse.injective twoCopiesComparison_inv_hom
    have h2 : Injective ((finitePoints 2).map i) := finiteOrbitι_injective 2 twoCopiesSite c
    have h3 : Injective (orbitComparison 2 ⟨m⟩).inv.hom.hom :=
      Function.LeftInverse.injective fun z ↦ by
        change ((orbitComparison 2 ⟨m⟩).inv ≫ (orbitComparison 2 ⟨m⟩).hom).hom.hom z = z
        rw [Iso.inv_hom_id]; rfl
    exact h1.comp (h2.comp h3)
  have hf_tag : ∀ z : ZMod (2 ^ m), (f z).tag = b := by
    intro z
    let y0 : ((finiteSiteEquiv 2).functor.obj twoCopiesSite).obj.V :=
      (finitePoints 2).map i ((orbitComparison 2 ⟨m⟩).inv.hom.hom z)
    have hmem : y0 ∈ c.orbit := by
      rw [← range_finiteOrbitι 2 twoCopiesSite c]
      exact ⟨_, rfl⟩
    have hq := MulAction.orbitRel.Quotient.mem_orbit.mp hmem
    exact congrArg orbitIndexEquivBool hq
  have hval_bij : Bijective (fun z : ZMod (2 ^ m) ↦ (f z).val) := by
    constructor
    · intro z₁ z₂ h
      apply hf_inj
      exact TaggedOrbitPair.ext ((hf_tag z₁).trans (hf_tag z₂).symm) h
    · intro w
      let yw : ((finiteSiteEquiv 2).functor.obj twoCopiesSite).obj.V :=
        twoCopiesComparison.inv.hom.hom ⟨b, w⟩
      have hmem : yw ∈ c.orbit := by
        rw [MulAction.orbitRel.Quotient.mem_orbit]
        apply orbitIndexEquivBool.injective
        exact congrArg TaggedOrbitPair.tag (twoCopiesComparison_hom_inv ⟨b, w⟩)
      rw [← range_finiteOrbitι 2 twoCopiesSite c] at hmem
      obtain ⟨y, hy⟩ := hmem
      refine ⟨(orbitComparison 2 ⟨m⟩).hom.hom.hom y, ?_⟩
      have hy' : (orbitComparison 2 ⟨m⟩).inv.hom.hom ((orbitComparison 2 ⟨m⟩).hom.hom.hom y) = y := by
        change ((orbitComparison 2 ⟨m⟩).hom ≫ (orbitComparison 2 ⟨m⟩).inv).hom.hom y = y
        rw [Iso.hom_inv_id]; rfl
      change (twoCopiesComparison.hom.hom.hom ((finitePoints 2).map i _)).val = w
      rw [hy', hy, twoCopiesComparison_hom_inv]
  have hcard : 2 ^ m = 2 ^ 1 := by
    rw [← ZMod.card (2 ^ m), ← ZMod.card (2 ^ 1)]
    exact Fintype.card_of_bijective hval_bij
  exact Nat.pow_right_injective (by decide : 1 < 2) hcard

/-- The chosen `finiteOrbitι` leg on branch `b`, transported along `finiteOrbitLevel = 1`
to domain `(orbitInclusion 2).obj ⟨1⟩`. -/
def finiteOrbitιAtOne (b : Bool) : (orbitInclusion 2).obj ⟨1⟩ ⟶ twoCopiesSite :=
  (orbitInclusion 2).map
      (eqToHom (congrArg WielandObj.mk (finiteOrbitLevel_twoCopiesSite (orbitIndexEquivBool.symm b)).symm)) ≫
    finiteOrbitι 2 twoCopiesSite (orbitIndexEquivBool.symm b)

/-- Regardless of how `finiteOrbitι` is chosen, on each branch `b` it equals either
`copyInclusion b` or `translate 1 1 ≫ copyInclusion b`. -/
theorem finiteOrbitιAtOne_eq_or_translate (b : Bool) :
    finiteOrbitιAtOne b = copyInclusion b ∨
      finiteOrbitιAtOne b = (orbitInclusion 2).map (translate (p := 2) 1 1) ≫ copyInclusion b := by
  let c := orbitIndexEquivBool.symm b
  let j : (orbitActions 2).obj ⟨1⟩ ⟶ twoCopiesAction :=
    (orbitComparison 2 ⟨1⟩).inv ≫ (finiteSiteEquiv 2).functor.map (finiteOrbitιAtOne b) ≫
      twoCopiesComparison.hom
  have hj_site : (finiteSiteEquiv 2).inverse.map j = finiteOrbitιAtOne b := by
    apply (finiteSiteEquiv 2).functor.map_injective
    have hnat := congrArg (· ≫ twoCopiesComparison.inv)
      ((finiteSiteEquiv 2).counitIso.hom.naturality j)
    change ((finiteSiteEquiv 2).functor.map ((finiteSiteEquiv 2).inverse.map j) ≫
        twoCopiesComparison.hom) ≫ twoCopiesComparison.inv =
      ((orbitComparison 2 ⟨1⟩).hom ≫ j) ≫ twoCopiesComparison.inv at hnat
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc] at hnat
    rw [hnat]
    dsimp only [j]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have hj_tag : ∀ x : ((orbitActions 2).obj ⟨1⟩).obj.V, (j.hom.hom x).tag = b := by
    intro x
    let y : ((finiteSiteEquiv 2).functor.obj twoCopiesSite).obj.V :=
      (finitePoints 2).map (finiteOrbitιAtOne b) ((orbitComparison 2 ⟨1⟩).inv.hom.hom x)
    have hmem : y ∈ c.orbit := by
      rw [← range_finiteOrbitι 2 twoCopiesSite c]
      refine ⟨(finitePoints 2).map ((orbitInclusion 2).map
        (eqToHom (congrArg WielandObj.mk (finiteOrbitLevel_twoCopiesSite c).symm)))
        ((orbitComparison 2 ⟨1⟩).inv.hom.hom x), ?_⟩
      change ((finitePoints 2).map ((orbitInclusion 2).map _) ≫
        (finitePoints 2).map (finiteOrbitι 2 twoCopiesSite c)) _ = _
      rw [← CategoryTheory.Functor.map_comp]
      rfl
    have hq := MulAction.orbitRel.Quotient.mem_orbit.mp hmem
    exact (congrArg orbitIndexEquivBool hq).trans (orbitIndexEquivBool.apply_symm_apply b)
  let k : (⟨1⟩ : WielandObj 2) ⟶ ⟨1⟩ :=
    (orbitActionsFullyFaithful 2).preimage (j ≫ projOrbitAction)
  have hk_map : (orbitActions 2).map k = j ≫ projOrbitAction :=
    (orbitActionsFullyFaithful 2).map_preimage _
  have hk_val : ∀ z : ZMod (2 ^ 1), k.toFun z = z + k.toFun 0 := by
    intro z
    have h := k.map_add_toZModPow (z.val : ℤ_[2]) 0
    rw [map_natCast, ZMod.natCast_zmod_val, add_zero] at h
    exact h
  have htwo : ∀ a : ZMod (2 ^ 1), a = 0 ∨ a = 1 := by decide
  rcases htwo (k.toFun 0) with h0 | h1
  · left
    rw [← hj_site, copyInclusion]
    congr 1
    ext x
    have htag := hj_tag x
    have hv : (j.hom.hom x).val = ((orbitActions 2).map k).hom.hom x :=
      (ConcreteCategory.congr_hom (congrArg (fun f ↦ f.hom.hom) hk_map) x).symm
    apply TaggedOrbitPair.ext htag
    rw [hv]
    change ZMod (2 ^ 1) at x
    change k.toFun x = x
    rw [hk_val x, h0, add_zero]
  · right
    rw [← hj_site, copyInclusion]
    change _ = (finiteSiteEquiv 2).inverse.map ((orbitActions 2).map _) ≫ _
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    ext x
    have htag := hj_tag x
    have hv : (j.hom.hom x).val = ((orbitActions 2).map k).hom.hom x :=
      (ConcreteCategory.congr_hom (congrArg (fun f ↦ f.hom.hom) hk_map) x).symm
    apply TaggedOrbitPair.ext htag
    rw [hv]
    change ZMod (2 ^ 1) at x
    change k.toFun x = (translate (p := 2) 1 1).toFun x
    rw [hk_val x, h1, translate_one_apply]

/-- The chosen parametrization on each branch differs from the displayed inclusion
by an automorphism of the level-one orbit. -/
private theorem exists_chart (b : Bool) :
    ∃ t : (⟨1⟩ : WielandObj 2) ≅ ⟨1⟩,
      finiteOrbitιAtOne b = (orbitInclusion 2).map t.hom ≫ copyInclusion b := by
  rcases finiteOrbitιAtOne_eq_or_translate b with h | h
  · exact ⟨Iso.refl _, by simpa using h⟩
  · exact ⟨⟨translate 1 1, translate 1 1, translate_comp_translate, translate_comp_translate⟩, h⟩

private def chart (b : Bool) := (exists_chart b).choose

/-- Exchanging the two tags preserves the orbit coordinate in the displayed charts.
The transition between the two independently chosen parametrizations need not be the identity. -/
private def copyShift (b : Bool) := chart b ≪≫ (chart (!b)).symm

theorem finiteOrbitιAtOne_comp_swap (b : Bool) :
    finiteOrbitιAtOne b ≫ swapCopies =
      (orbitInclusion 2).map (copyShift b).hom ≫ finiteOrbitιAtOne (!b) := by
  have hc (t : Bool) := (exists_chart t).choose_spec
  change ∀ t, finiteOrbitιAtOne t = (orbitInclusion 2).map (chart t).hom ≫ copyInclusion t at hc
  rw [hc b, hc (!b), Category.assoc, copyInclusion_comp_swap]
  simp [copyShift, ← Functor.map_comp_assoc]

/-- On the chosen `false`-branch leg, `translateLeft` induces precomposition with `translate 1 1`
independently of `Classical.choose`. -/
theorem finiteOrbitιAtOne_false_comp_translateLeft :
    finiteOrbitιAtOne false ≫ translateLeft =
      (orbitInclusion 2).map (translate (p := 2) 1 1) ≫ finiteOrbitιAtOne false := by
  rcases finiteOrbitιAtOne_eq_or_translate false with h | h <;> rw [h]
  · exact copyInclusion_false_comp_translateLeft
  · rw [Category.assoc, copyInclusion_false_comp_translateLeft]

/-- On the chosen `true`-branch leg, `translateLeft` acts as the identity
independently of `Classical.choose`. -/
theorem finiteOrbitιAtOne_true_comp_translateLeft :
    finiteOrbitιAtOne true ≫ translateLeft = finiteOrbitιAtOne true := by
  rcases finiteOrbitιAtOne_eq_or_translate true with h | h <;> rw [h]
  · exact copyInclusion_true_comp_translateLeft
  · rw [Category.assoc, copyInclusion_true_comp_translateLeft]

/-! ### 3. Space-valued sheaf product, restriction equations, and equivalence detection -/

/-- Lifted opposite edge of `f` in `SSet.uliftFunctor.{1, 0}.obj (nerve (FiniteSite 2)).op`. -/
def liftedOpNerveEdge {X Y : FiniteSite 2} (f : X ⟶ Y) :
    ((SSet.uliftFunctor.{1, 0}).obj (nerve (FiniteSite 2)).op).Edge
      (ULift.up (SSet.opObjEquiv.symm (nerveEquiv.symm Y)))
      (ULift.up (SSet.opObjEquiv.symm (nerveEquiv.symm X))) :=
  SiteSheaves.uliftEdge (opEdge (nerve.edgeMk f))

theorem homMk_liftedOpNerveEdge_comp {X Y Z : FiniteSite 2} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homMk (liftedOpNerveEdge g) ≫ homMk (liftedOpNerveEdge f) =
      homMk (liftedOpNerveEdge (f ≫ g)) := by
  refine HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (ULift.up (SSet.opObjEquiv.symm (ComposableArrows.mk₂ f g))) ?_ ?_ ?_)
  · apply ULift.ext
    change (nerve (FiniteSite 2)).op.δ 2 (SSet.opObjEquiv.symm (ComposableArrows.mk₂ f g)) =
      SSet.opObjEquiv.symm (nerve.edgeMk g).edge
    rw [SSet.op_δ, Equiv.apply_symm_apply]
    exact congrArg SSet.opObjEquiv.symm (nerve.δ₀_mk₂_eq f g)
  · apply ULift.ext
    change (nerve (FiniteSite 2)).op.δ 0 (SSet.opObjEquiv.symm (ComposableArrows.mk₂ f g)) =
      SSet.opObjEquiv.symm (nerve.edgeMk f).edge
    rw [SSet.op_δ, Equiv.apply_symm_apply]
    exact congrArg SSet.opObjEquiv.symm (nerve.δ₂_mk₂_eq f g)
  · apply ULift.ext
    change (nerve (FiniteSite 2)).op.δ 1 (SSet.opObjEquiv.symm (ComposableArrows.mk₂ f g)) =
      SSet.opObjEquiv.symm (nerve.edgeMk (f ≫ g)).edge
    rw [SSet.op_δ, Equiv.apply_symm_apply]
    exact congrArg SSet.opObjEquiv.symm (nerve.δ₁_mk₂_eq f g)

/-- The underlying space-valued presheaf of a finite-site sheaf. -/
abbrev sheafPresheaf (G : (finiteInfinitySheaves 2) _⦋0⦌) :
    (SSet.uliftFunctor.{1, 0}).obj (nerve (FiniteSite 2)).op ⟶ spaces.{0} :=
  (functionSpaceVertexEquiv _ _).symm G.val

private abbrev restriction (G : (finiteInfinitySheaves 2) _⦋0⦌) {X Y : FiniteSite 2} (f : X ⟶ Y) :=
  homMk ((liftedOpNerveEdge f).map (sheafPresheaf G))

private theorem restriction_comp (G : (finiteInfinitySheaves 2) _⦋0⦌)
    {X Y Z : FiniteSite 2} (f : X ⟶ Y) (g : Y ⟶ Z) :
    restriction G g ≫ restriction G f = restriction G (f ≫ g) := by
  have h := congrArg (mapHomotopyCategory (sheafPresheaf G)).map
    (homMk_liftedOpNerveEdge_comp f g)
  rw [Functor.map_comp] at h
  exact h

private abbrev branch (b : Bool) : liftedFiniteOrbitIndex 2 twoCopiesSite :=
  ULift.up (orbitIndexEquivBool.symm b)

private abbrev levelIdentification (b : Bool) :=
  (orbitInclusion 2).map
    (eqToHom (congrArg WielandObj.mk (finiteOrbitLevel_twoCopiesSite (branch b).down).symm))

/-- The actual projection from the product cone, with endpoints written as the two presheaf
values. Only the endpoints of the edge are transported. -/
private def projection (G : (finiteInfinitySheaves 2) _⦋0⦌) (b : Bool) :
    Edge ((sheafPresheaf G).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm (nerveEquiv.symm twoCopiesSite))))
      ((sheafPresheaf G).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm (nerveEquiv.symm
        ((orbitInclusion 2).obj ⟨finiteOrbitLevel 2 twoCopiesSite (branch b).down⟩))))) :=
  let a := branch b
  let π := limitConeLeg (finiteOrbitValueCone 2 twoCopiesSite G) (discreteVertex a)
  let r := (liftedOpNerveEdge (finiteOrbitι 2 twoCopiesSite a.down)).map (sheafPresheaf G)
  have h : π.edge = r.edge := finiteOrbitValueCone_projection 2 twoCopiesSite G a
  π.ofEq (π.src_eq.symm.trans ((congrArg _ h).trans r.src_eq))
    (π.tgt_eq.symm.trans ((congrArg _ h).trans r.tgt_eq))

/-- Projection onto the tagged orbit, identified with the level-one standard orbit. -/
private abbrev taggedProjection (G : (finiteInfinitySheaves 2) _⦋0⦌) (b : Bool) :=
  homMk (projection G b) ≫ restriction G (levelIdentification b)

private theorem taggedProjection_eq (G : (finiteInfinitySheaves 2) _⦋0⦌) (b : Bool) :
    taggedProjection G b = restriction G (finiteOrbitιAtOne b) := by
  have he : projection G b =
      (liftedOpNerveEdge (finiteOrbitι 2 twoCopiesSite (branch b).down)).map (sheafPresheaf G) :=
    Edge.ext (finiteOrbitValueCone_projection 2 twoCopiesSite G (branch b))
  unfold taggedProjection
  rw [he]
  exact restriction_comp G _ _

/-- The two factors of the limiting cone are both the value on the same level-one orbit. -/
example (G : (finiteInfinitySheaves 2) _⦋0⦌) :
    IsProductDiagram (finiteOrbitValueCone 2 twoCopiesSite G) ∧
    ∀ b : Bool, (simplicialJoinInr _ _ ≫ finiteOrbitValueCone 2 twoCopiesSite G).app
      (op ⦋0⦌) (discreteVertex (branch b)) =
        (finiteSheafEvaluation 2 ((orbitInclusion 2).obj ⟨1⟩)).app (op ⦋0⦌) G := by
  refine ⟨isProductDiagram_finiteOrbitValueCone _ _ _, fun b ↦ ?_⟩
  rw [finiteOrbitValueCone_factor, finiteOrbitLevel_twoCopiesSite]

/-- On the two displayed copies the swap simply exchanges the restrictions. On the product
projections it provides the transition between the two chosen level-one charts. -/
example (G : (finiteInfinitySheaves 2) _⦋0⦌) (b : Bool) :
    restriction G swapCopies ≫ restriction G (copyInclusion b) = restriction G (copyInclusion (!b)) ∧
    restriction G swapCopies ≫ taggedProjection G b =
      taggedProjection G (!b) ≫ restriction G ((orbitInclusion 2).map (copyShift b).hom) := by
  constructor
  · rw [restriction_comp, copyInclusion_comp_swap]
  · rw [taggedProjection_eq, taggedProjection_eq, restriction_comp, restriction_comp, finiteOrbitιAtOne_comp_swap]

/-- On the product of the two sheaf values, translating the false tag postcomposes its
projection with the restriction by translation and leaves the true projection fixed. -/
example (G : (finiteInfinitySheaves 2) _⦋0⦌) :
    restriction G translateLeft ≫ taggedProjection G false =
      taggedProjection G false ≫ restriction G ((orbitInclusion 2).map (translate (p := 2) 1 1)) ∧
    restriction G translateLeft ≫ taggedProjection G true = taggedProjection G true := by
  constructor
  · rw [taggedProjection_eq, restriction_comp, restriction_comp, finiteOrbitιAtOne_false_comp_translateLeft]
  · rw [taggedProjection_eq, restriction_comp, finiteOrbitιAtOne_true_comp_translateLeft]

end
end HigherToposTheoryExamples.WielandFiniteOrbitProductsTagged
