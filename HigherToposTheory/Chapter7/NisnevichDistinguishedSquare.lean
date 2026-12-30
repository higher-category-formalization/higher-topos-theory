module

public import HigherToposTheory.Chapter7.NisnevichClosedComplement
public import HigherToposTheory.Chapter7.NisnevichEtalePointHeight
public import HigherToposTheory.Chapter7.NisnevichGeometricCover
public import HigherToposTheory.Chapter7.NisnevichSchemeLifts
public import HigherToposTheory.Chapter7.NisnevichSite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Topology.KrullDimension

import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-!
# Quasi-compact étale schemes and Nisnevich distinguished squares

This module develops the geometric machinery over a Noetherian scheme `X` for the Nisnevich
variant of **HTT Remark 7.2.4.22** (April 9, 2017,
[PDF p. 767](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=767), printed p. 749;
cf. DAG XI §2 and SAG §3.7.5):

1. **The category `EtaleQc X`** of quasi-compact schemes étale over `X`, inheriting
   `IsNoetherian`, `NoetherianSpace`, and closure under open subschemes, pullbacks, `⊥`, and base
   change (`EtaleQc.restrictBase`).
2. **Coheight and Krull dimension bounds**: every point of every `U ∈ EtaleQc X` has
   `Order.coheight x ≤ topologicalKrullDim X`, and strict specialization strictly increases
   `Order.coheight`.
3. **Section-to-distinguished-square construction (`exists_nisnevichSquare_of_closed_section`)**:
   given an open immersion `j : W ↪ U`, an étale morphism `p : V ⟶ U`, and a scheme section
   `σ : closedComplement j ⟶ V` over the reduced closed complement, deleting the closed image of
   `(range σ_S)ᶜ` produces an open subscheme `V' ⊆ V` containing `range σ` such that
   `(j, V'.ι ≫ p)` is a Nisnevich distinguished square (`IsIso (pullback.snd (V'.ι ≫ p) (closedComplementι j))`).
4. **Local distinguished-square and height-shrinking steps** (`exists_local_nisnevichSquare_at_component`
   and `shrink_nisnevichSquare_avoiding_closed`), combining `NisnevichSchemeLifts.generic_open_lift_of_residuePoint`
   and `NisnevichEtalePointHeight.etale_height_shrink` (DAG XI, Lemma 2.20).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open HigherToposTheory.NisnevichGeometricCover
open HigherToposTheory.NisnevichEtalePointHeight
open HigherToposTheory.NisnevichSchemeLifts

universe u

namespace HigherToposTheory.NisnevichDistinguishedSquare

noncomputable section

/-! ### Section 1: Quasi-compact étale schemes over a Noetherian base -/

/-- The category of quasi-compact schemes étale over `X`. Over a Noetherian base `X`, every
object is automatically Noetherian. -/
def EtaleQc (X : Scheme.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun U : X.Etale ↦ CompactSpace U.left)

instance (X : Scheme.{u}) : Category.{u} (EtaleQc X) :=
  inferInstanceAs (Category.{u} (ObjectProperty.FullSubcategory _))

namespace EtaleQc

variable {X : Scheme.{u}}

/-- Underlying scheme of an object of `EtaleQc X`. -/
abbrev scheme (U : EtaleQc X) : Scheme.{u} := U.obj.left

/-- Structure morphism `U ⟶ X` of an object of `EtaleQc X`. -/
abbrev hom (U : EtaleQc X) : U.scheme ⟶ X := U.obj.hom

/-- Construct an object of `EtaleQc X` from an étale morphism with compact domain. -/
abbrev mk {Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] [CompactSpace Y] : EtaleQc X :=
  ⟨MorphismProperty.Over.mk ⊤ f ‹Etale f›, ‹CompactSpace Y›⟩

/-- Construct a morphism in `EtaleQc X` from a scheme morphism over `X`. -/
abbrev homMk {U V : EtaleQc X} (f : U.scheme ⟶ V.scheme) (w : f ≫ V.hom = U.hom) : U ⟶ V :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk f w)

@[simp]
theorem homMk_left {U V : EtaleQc X} (f : U.scheme ⟶ V.scheme) (w : f ≫ V.hom = U.hom) :
    (homMk f w).hom.left = f := rfl

@[ext]
theorem hom_ext {U V : EtaleQc X} {f g : U ⟶ V} (h : f.hom.left = g.hom.left) : f = g := by
  cases f; cases g
  congr 1
  exact MorphismProperty.Comma.Hom.ext h (Subsingleton.elim _ _)

@[reassoc (attr := simp)]
theorem hom_w {U V : EtaleQc X} (f : U ⟶ V) : f.hom.left ≫ V.hom = U.hom := by
  simp

instance instEtaleHom (U : EtaleQc X) : Etale U.hom := U.obj.prop

instance instCompactSpace (U : EtaleQc X) : CompactSpace U.scheme := U.property

instance instIsLocallyNoetherian [IsLocallyNoetherian X] (U : EtaleQc X) :
    IsLocallyNoetherian U.scheme :=
  LocallyOfFiniteType.isLocallyNoetherian U.hom

instance instIsNoetherian [IsLocallyNoetherian X] (U : EtaleQc X) :
    IsNoetherian U.scheme where

instance instNoetherianSpace [IsLocallyNoetherian X] (U : EtaleQc X) :
    NoetherianSpace U.scheme :=
  IsNoetherian.noetherianSpace

instance instEtaleMor {U V : EtaleQc X} (f : U ⟶ V) : Etale f.hom.left := by
  have : Etale (f.hom.left ≫ V.hom) := by rw [hom_w]; infer_instance
  exact Etale.of_comp f.hom.left V.hom

/-- Every morphism out of a Noetherian scheme is quasi-compact, since every open subset of a
Noetherian space is compact. -/
theorem quasiCompact_of_noetherianSpace {Y Z : Scheme.{u}} [NoetherianSpace Y] (f : Y ⟶ Z) :
    QuasiCompact f := by
  rw [quasiCompact_iff_isSpectralMap]
  exact ⟨f.continuous, fun _ _ _ ↦ NoetherianSpace.isCompact _⟩

instance instQuasiCompactMor [IsLocallyNoetherian X] {U V : EtaleQc X} (f : U ⟶ V) :
    QuasiCompact f.hom.left :=
  quasiCompact_of_noetherianSpace f.hom.left

/-- The base scheme `X` itself as an object of `EtaleQc X`. -/
def base (X : Scheme.{u}) [CompactSpace X] : EtaleQc X :=
  mk (𝟙 X)

/-- The canonical morphism from any `U ∈ EtaleQc X` to `base X`. -/
def toBase [CompactSpace X] (U : EtaleQc X) : U ⟶ base X :=
  homMk U.hom (Category.comp_id U.hom)

/-- The empty scheme as an object of `EtaleQc X`. -/
def bot (X : Scheme.{u}) : EtaleQc X :=
  haveI : CompactSpace (⊥_ Scheme.{u}) := inferInstance
  haveI : IsOpenImmersion (initial.to X) := inferInstance
  mk (initial.to X)

/-- The unique morphism from `bot X` to any `U ∈ EtaleQc X`. -/
def fromBot (U : EtaleQc X) : bot X ⟶ U :=
  homMk (initial.to U.scheme) (initial.hom_ext _ _)

/-- An open subscheme of `U ∈ EtaleQc X` as an object of `EtaleQc X` (when `X` is locally
Noetherian, every open subscheme of `U` is compact). -/
def openSub [IsLocallyNoetherian X] (U : EtaleQc X) (W : U.scheme.Opens) : EtaleQc X :=
  haveI : NoetherianSpace W.toScheme := W.ι.isOpenEmbedding.isInducing.noetherianSpace
  haveI : CompactSpace W.toScheme := inferInstance
  mk (W.ι ≫ U.hom)

/-- The open immersion `openSub U W ⟶ U` in `EtaleQc X`. -/
def openSubι [IsLocallyNoetherian X] (U : EtaleQc X) (W : U.scheme.Opens) :
    openSub U W ⟶ U :=
  homMk W.ι rfl

/-- Fiber product in `EtaleQc X`. -/
def pb [IsLocallyNoetherian X] {U V W : EtaleQc X} (f : V ⟶ U) (g : W ⟶ U) : EtaleQc X :=
  haveI : CompactSpace (Limits.pullback (C := Scheme.{u}) f.hom.left g.hom.left) :=
    QuasiCompact.compactSpace_of_compactSpace
      (Limits.pullback.snd (C := Scheme.{u}) f.hom.left g.hom.left)
  mk (Limits.pullback.fst (C := Scheme.{u}) f.hom.left g.hom.left ≫ V.hom)

/-- First projection from `pb f g`. -/
def pbFst [IsLocallyNoetherian X] {U V W : EtaleQc X} (f : V ⟶ U) (g : W ⟶ U) :
    pb f g ⟶ V :=
  homMk (Limits.pullback.fst (C := Scheme.{u}) f.hom.left g.hom.left) rfl

/-- Second projection from `pb f g`. -/
def pbSnd [IsLocallyNoetherian X] {U V W : EtaleQc X} (f : V ⟶ U) (g : W ⟶ U) :
    pb f g ⟶ W :=
  homMk (Limits.pullback.snd (C := Scheme.{u}) f.hom.left g.hom.left) (by
    change Limits.pullback.snd f.hom.left g.hom.left ≫ W.hom =
      Limits.pullback.fst f.hom.left g.hom.left ≫ V.hom
    rw [← hom_w g, ← Category.assoc, ← Limits.pullback.condition, Category.assoc, hom_w f])

theorem pb_condition [IsLocallyNoetherian X] {U V W : EtaleQc X} (f : V ⟶ U) (g : W ⟶ U) :
    pbFst f g ≫ f = pbSnd f g ≫ g := by
  apply hom_ext
  exact Limits.pullback.condition (f := f.hom.left) (g := g.hom.left)

/-- Universal lift into `pb f g`. -/
def pbLift [IsLocallyNoetherian X] {U V W T : EtaleQc X} (f : V ⟶ U) (g : W ⟶ U)
    (a : T ⟶ V) (b : T ⟶ W) (w : a ≫ f = b ≫ g) : T ⟶ pb f g :=
  homMk (Limits.pullback.lift (f := f.hom.left) (g := g.hom.left) a.hom.left b.hom.left
      (congrArg (fun k ↦ k.hom.left) w))
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ V.hom) (Limits.pullback.lift_fst (f := f.hom.left) (g := g.hom.left)
        a.hom.left b.hom.left _)).trans (hom_w a)))

@[simp]
theorem pbLift_fst [IsLocallyNoetherian X] {U V W T : EtaleQc X} (f : V ⟶ U) (g : W ⟶ U)
    (a : T ⟶ V) (b : T ⟶ W) (w : a ≫ f = b ≫ g) :
    pbLift f g a b w ≫ pbFst f g = a := by
  apply hom_ext
  exact Limits.pullback.lift_fst _ _ _

@[simp]
theorem pbLift_snd [IsLocallyNoetherian X] {U V W T : EtaleQc X} (f : V ⟶ U) (g : W ⟶ U)
    (a : T ⟶ V) (b : T ⟶ W) (w : a ≫ f = b ≫ g) :
    pbLift f g a b w ≫ pbSnd f g = b := by
  apply hom_ext
  exact Limits.pullback.lift_snd _ _ _

/-- Pullback cone for `pb f g` is limiting in `EtaleQc X`. -/
def pbIsLimit [IsLocallyNoetherian X] {U V W : EtaleQc X} (f : V ⟶ U) (g : W ⟶ U) :
    IsLimit (PullbackCone.mk (pbFst f g) (pbSnd f g) (pb_condition f g)) :=
  PullbackCone.IsLimit.mk _
    (fun s ↦ pbLift f g s.fst s.snd s.condition)
    (fun s ↦ pbLift_fst f g s.fst s.snd s.condition)
    (fun s ↦ pbLift_snd f g s.fst s.snd s.condition)
    (fun s m h₁ h₂ ↦ hom_ext (Limits.pullback.hom_ext
      (by
        have h1 : m.hom.left ≫ Limits.pullback.fst f.hom.left g.hom.left = s.fst.hom.left :=
          congrArg (fun k ↦ k.hom.left) h₁
        exact h1.trans (Limits.pullback.lift_fst _ _ _).symm)
      (by
        have h2 : m.hom.left ≫ Limits.pullback.snd f.hom.left g.hom.left = s.snd.hom.left :=
          congrArg (fun k ↦ k.hom.left) h₂
        exact h2.trans (Limits.pullback.lift_snd _ _ _).symm)))

instance instHasPullback [IsLocallyNoetherian X] {U V W : EtaleQc X} (f : V ⟶ U) (g : W ⟶ U) :
    HasPullback f g :=
  HasLimit.mk ⟨PullbackCone.mk (pbFst f g) (pbSnd f g) (pb_condition f g), pbIsLimit f g⟩

instance instHasPullbacks [IsLocallyNoetherian X] : HasPullbacks (EtaleQc X) :=
  hasPullbacks_of_hasLimit_cospan (EtaleQc X)

/-- Composition functor `EtaleQc U.scheme ⥤ EtaleQc X` sending `(V ⟶ U)` to `(V ⟶ U ⟶ X)`. -/
def restrictBase (U : EtaleQc X) : EtaleQc U.scheme ⥤ EtaleQc X where
  obj V := mk (V.hom ≫ U.hom)
  map {V W} f := homMk f.hom.left (by
    change f.hom.left ≫ W.hom ≫ U.hom = V.hom ≫ U.hom
    rw [← Category.assoc, hom_w f])
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

end EtaleQc

/-! ### Section 2: Coheight and Krull dimension bounds -/

/-- If `z ∈ closure {η}`, then `Order.coheight η ≤ Order.coheight z`. -/
theorem coheight_le_of_mem_closure {X : Scheme.{u}} {η z : X} (hz : z ∈ closure ({η} : Set X)) :
    Order.coheight η ≤ Order.coheight z :=
  Order.coheight_anti (Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hz))

/-- If `z ∈ closure {η}` and `z ≠ η`, then `Order.coheight η + 1 ≤ Order.coheight z`. -/
theorem coheight_add_one_le_of_mem_closure_ne {X : Scheme.{u}} {η z : X}
    (hz : z ∈ closure ({η} : Set X)) (hne : z ≠ η) :
    Order.coheight η + 1 ≤ Order.coheight z := by
  have hle : z ≤ η := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hz)
  have hlt : z < η := lt_of_le_not_ge hle fun hge ↦
    hne ((Scheme.le_iff_specializes.mp hle).antisymm (Scheme.le_iff_specializes.mp hge)).eq.symm
  exact Order.coheight_add_one_le hlt

/-- For every point `x` of a scheme `X`, `Order.coheight x ≤ topologicalKrullDim X`. -/
theorem coheight_le_topologicalKrullDim {X : Scheme.{u}} (x : X) :
    (Order.coheight x : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  have hmap : StrictMono (fun y : X ↦ (⟨closure ({y} : Set X), isIrreducible_singleton.closure,
      isClosed_closure⟩ : IrreducibleCloseds X)) := by
    intro a b hab
    have hsp : b ⤳ a := Scheme.le_iff_specializes.mp hab.le
    have hle : closure ({a} : Set X) ⊆ closure ({b} : Set X) :=
      isClosed_closure.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hsp))
    refine lt_of_le_not_ge hle fun hge ↦ hab.not_ge ?_
    have hba : a ⤳ b := specializes_iff_mem_closure.mpr (hge (subset_closure rfl))
    exact Scheme.le_iff_specializes.mpr hba
  have htop : ∀ p : LTSeries X, ((p.length : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim X := fun p ↦ by
    let q : LTSeries (IrreducibleCloseds X) := p.map _ hmap
    have hq : ((q.length : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim X :=
      le_iSup (fun s : LTSeries (IrreducibleCloseds X) ↦ (s.length : WithBot ℕ∞)) q
    simpa [q] using hq
  cases ht : topologicalKrullDim X with
  | bot =>
    have h0 := htop (RelSeries.singleton _ x)
    rw [ht] at h0
    exact absurd h0 (by simp)
  | coe d =>
    rw [WithBot.coe_le_coe, Order.coheight_eq_iSup_head_eq]
    refine iSup₂_le fun p _ ↦ WithBot.coe_le_coe.mp (ht ▸ htop p)

/-- If `topologicalKrullDim X ≤ d`, then every point of every `U ∈ EtaleQc X` has
`Order.coheight x ≤ d`. -/
theorem coheight_le_of_topologicalKrullDim_le {X : Scheme.{u}} {d : ℕ}
    (hX : topologicalKrullDim X ≤ ((d : ℕ∞) : WithBot ℕ∞)) (U : EtaleQc X) (x : U.scheme) :
    Order.coheight x ≤ (d : ℕ∞) := by
  rw [coheight_eq_of_etale U.hom x]
  exact WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim (U.hom x)).trans hX)

/-- If `topologicalKrullDim X ≤ d` and `K ⊆ X` is a set whose points all have
`Order.coheight x ≥ d + 1`, then `K = ∅`. -/
theorem eq_empty_of_forall_coheight_ge_succ {X : Scheme.{u}} {d : ℕ}
    (hX : topologicalKrullDim X ≤ ((d : ℕ∞) : WithBot ℕ∞)) {K : Set X}
    (hK : ∀ x ∈ K, ((d + 1 : ℕ) : ℕ∞) ≤ Order.coheight x) : K = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have h1 : ((d + 1 : ℕ) : ℕ∞) ≤ Order.coheight x := hK x hx
  have h2 : Order.coheight x ≤ (d : ℕ∞) :=
    WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim x).trans hX)
  have h3 : ((d + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := h1.trans h2
  exact absurd (ENat.natCast_le_natCast.mp h3) (by omega)

/-! ### Section 3: Nisnevich distinguished squares and section-to-square construction -/

/-- A pair `(j : W ⟶ U, p : V ⟶ U)` of morphisms in `Scheme.{u}` forms a **Nisnevich
distinguished square** if `j` is an open immersion, `p` is étale, and the base change of `p` over
the reduced closed complement `closedComplement j` is an isomorphism. -/
structure IsNisnevichDistinguished {W V U : Scheme.{u}} (j : W ⟶ U) (p : V ⟶ U) : Prop where
  openImmersion : IsOpenImmersion j
  etale : Etale p
  isIso_closedComplement :
    letI := openImmersion
    IsIso (pullback.snd p (closedComplementι j))

/-- In any category with pullbacks, a section `σ : S ⟶ P` of a morphism `p : P ⟶ S` is the
pullback of the diagonal `pullback.diagonal p : P ⟶ pullback p p` along `(p ≫ σ, 𝟙 P)`. -/
private theorem isPullback_section_diagonal {C : Type*} [Category C] [HasPullbacks C]
    {S P : C} (p : P ⟶ S) (σ : S ⟶ P) (hσ : σ ≫ p = 𝟙 S) :
    IsPullback σ σ
      (pullback.lift (p ≫ σ) (𝟙 P) (by simp [Category.assoc, hσ]))
      (pullback.diagonal p) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (by
      apply pullback.hom_ext
      · simp [Category.assoc, reassoc_of% hσ]
      · simp)
    (fun s ↦ s.fst ≫ p)
    (fun s ↦ by
      have h1 : s.fst ≫ p ≫ σ = s.snd := by
        have := congrArg (· ≫ pullback.fst p p) s.condition
        simpa [Category.assoc] using this
      have h2 : s.fst = s.snd := by
        have := congrArg (· ≫ pullback.snd p p) s.condition
        simpa [Category.assoc] using this
      exact (Category.assoc s.fst p σ).trans (h1.trans h2.symm))
    (fun s ↦ by
      have h1 : s.fst ≫ p ≫ σ = s.snd := by
        have := congrArg (· ≫ pullback.fst p p) s.condition
        simpa [Category.assoc] using this
      exact (Category.assoc s.fst p σ).trans h1)
    (fun s m hm₁ _ ↦ by
      exact ((Category.comp_id m).symm.trans (congrArg (m ≫ ·) hσ.symm)).trans
        ((Category.assoc m σ p).symm.trans (congrArg (· ≫ p) hm₁))))

/-- A section of an étale morphism of schemes is an open immersion (as the pullback of the open
diagonal `pullback.diagonal p`). -/
theorem isOpenImmersion_section_of_etale {S P : Scheme.{u}} (p : P ⟶ S) [Etale p]
    (σ : S ⟶ P) (hσ : σ ≫ p = 𝟙 S) : IsOpenImmersion σ := by
  have hPb := isPullback_section_diagonal p σ hσ
  have hDiag : IsOpenImmersion (pullback.diagonal p) := inferInstance
  exact MorphismProperty.of_isPullback hPb.flip hDiag

/-- **Section-to-distinguished-square construction.** Given an open immersion `j : W ⟶ U`, an étale
morphism `p : V ⟶ U`, and a scheme section `σ : closedComplement j ⟶ V` over the reduced closed
complement `c = closedComplementι j`, deleting the closed image of `(Set.range σ_S)ᶜ` in `V` yields
an open subscheme `V' : V.Opens` such that:
1. `Set.range σ ⊆ V'`,
2. `IsIso (pullback.snd (V'.ι ≫ p) (closedComplementι j))`, i.e., `(j, V'.ι ≫ p)` is a Nisnevich
   distinguished square! -/
theorem exists_nisnevichSquare_of_closed_section {W V U : Scheme.{u}}
    (j : W ⟶ U) [IsOpenImmersion j] (p : V ⟶ U) [Etale p]
    (σ : closedComplement j ⟶ V) (hσ : σ ≫ p = closedComplementι j) :
    ∃ (V' : V.Opens), Set.range σ ⊆ (V' : Set V) ∧
      IsNisnevichDistinguished j (V'.ι ≫ p) := by
  let c := closedComplementι j
  let S := closedComplement j
  let P := pullback p c
  let pV : P ⟶ V := pullback.fst p c
  let pS : P ⟶ S := pullback.snd p c
  have : IsClosedImmersion pV := inferInstance
  have : Etale pS := inferInstance
  let σS : S ⟶ P := pullback.lift σ (𝟙 S) (by simpa [c] using hσ)
  have hσS_pS : σS ≫ pS = 𝟙 S := pullback.lift_snd _ _ _
  have hσS_pV : σS ≫ pV = σ := pullback.lift_fst _ _ _
  have hσS_open : IsOpenImmersion σS := isOpenImmersion_section_of_etale pS σS hσS_pS
  let KP : Set P := (Set.range σS)ᶜ
  have hKP_closed : IsClosed KP := hσS_open.isOpen_range.isClosed_compl
  let KV : Set V := pV '' KP
  have hKV_closed : IsClosed KV := pV.isClosedEmbedding.isClosedMap KP hKP_closed
  let V' : V.Opens := ⟨KVᶜ, hKV_closed.isOpen_compl⟩
  have hrange : Set.range σ ⊆ (V' : Set V) := by
    rintro _ ⟨s, rfl⟩ ⟨z, hzKP, hzEq⟩
    have hEq : pV z = pV (σS s) := hzEq.trans (congrArg (fun f : S ⟶ V ↦ f s) hσS_pV.symm)
    have hz : z = σS s := pV.isClosedEmbedding.injective hEq
    exact hzKP ⟨s, hz.symm⟩
  refine ⟨V', hrange, ⟨inferInstance, inferInstance, ?_⟩⟩
  let Q := pullback (V'.ι ≫ p) c
  let qV' : Q ⟶ V'.toScheme := pullback.fst (V'.ι ≫ p) c
  let qS : Q ⟶ S := pullback.snd (V'.ι ≫ p) c
  let φ : Q ⟶ P := pullback.lift (qV' ≫ V'.ι) qS (by rw [Category.assoc]; exact pullback.condition)
  have hφ_pV : φ ≫ pV = qV' ≫ V'.ι := pullback.lift_fst _ _ _
  have hφ_pS : φ ≫ pS = qS := pullback.lift_snd _ _ _
  have hφ_pb : IsPullback qV' φ V'.ι pV :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk hφ_pV.symm
      (fun s ↦ pullback.lift s.fst (s.snd ≫ pS) (by
        have hpc : pV ≫ p = pS ≫ c := pullback.condition
        rw [← Category.assoc, s.condition, Category.assoc, hpc, Category.assoc]))
      (fun s ↦ pullback.lift_fst _ _ _)
      (fun s ↦ by
        apply pullback.hom_ext
        · rw [Category.assoc, hφ_pV, ← Category.assoc, pullback.lift_fst, s.condition]
        · rw [Category.assoc, hφ_pS, pullback.lift_snd])
      (fun s m hm₁ hm₂ ↦ by
        apply pullback.hom_ext
        · simpa [qV'] using hm₁
        · rw [pullback.lift_snd]
          change m ≫ qS = s.snd ≫ pS
          rw [← hφ_pS, ← Category.assoc, hm₂]))
  have : IsOpenImmersion φ := MorphismProperty.of_isPullback hφ_pb inferInstance
  have hrange' : Set.range σ ⊆ Set.range V'.ι := by
    have hV' : Set.range V'.ι = (V' : Set V) :=
      congrArg (fun W : V.Opens ↦ (W : Set V)) (Scheme.Opens.opensRange_ι V')
    rw [hV']
    exact hrange
  let σ' : S ⟶ V'.toScheme := IsOpenImmersion.lift V'.ι σ hrange'
  have hσ'_fac : σ' ≫ V'.ι = σ := IsOpenImmersion.lift_fac V'.ι σ hrange'
  let σQ : S ⟶ Q := pullback.lift σ' (𝟙 S) (by rw [← Category.assoc, hσ'_fac, hσ, Category.id_comp])
  have hσQ_qS : σQ ≫ qS = 𝟙 S := pullback.lift_snd _ _ _
  have hσQ_φ : σQ ≫ φ = σS := by
    apply pullback.hom_ext
    · rw [Category.assoc, hφ_pV, ← Category.assoc, pullback.lift_fst, hσ'_fac, hσS_pV]
    · rw [Category.assoc, hφ_pS, hσQ_qS, hσS_pS]
  have : Etale qS := inferInstance
  have : IsOpenImmersion σQ := isOpenImmersion_section_of_etale qS σQ hσQ_qS
  have hσQ_top : σQ.opensRange = ⊤ := by
    apply TopologicalSpace.Opens.ext
    ext q
    simp only [Scheme.Hom.coe_opensRange, TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    have hmem : pV (φ q) ∈ (V' : Set V) := by
      have h1 : pV (φ q) = V'.ι (qV' q) := congrArg (fun f : Q ⟶ V ↦ f q) hφ_pV
      rw [h1]
      exact (Scheme.Opens.opensRange_ι V').le ⟨qV' q, rfl⟩
    have hnotKP : φ q ∉ KP := fun hKP ↦ hmem ⟨φ q, hKP, rfl⟩
    have hmemRange : φ q ∈ Set.range σS := by
      simpa only [KP, Set.mem_compl_iff, not_not] using hnotKP
    obtain ⟨s, hs⟩ := hmemRange
    have hEq : φ (σQ s) = φ q := (congrArg (fun f : S ⟶ P ↦ f s) hσQ_φ).trans hs
    exact ⟨s, φ.isOpenEmbedding.injective hEq⟩
  have : IsIso σQ := isIso_of_isOpenImmersion_of_opensRange_eq_top σQ hσQ_top
  have hqS_eq : qS = inv σQ := by
    rw [← Category.comp_id (inv σQ), ← hσQ_qS, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  change IsIso qS
  rw [hqS_eq]
  infer_instance

/-- On a reduced scheme, the vanishing ideal sheaf of `⊤` is `⊥`. -/
theorem vanishingIdeal_top_eq_bot (S : Scheme.{u}) [IsReduced S] :
    Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds S) = ⊥ := by
  apply Scheme.IdealSheafData.ext
  funext U
  have h1 : (Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds S)).ideal U =
      PrimeSpectrum.vanishingIdeal (Set.univ : Set (PrimeSpectrum Γ(S, U))) := by
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
    congr 1
  rw [h1, PrimeSpectrum.vanishingIdeal_univ]
  exact nilradical_eq_zero _

/-! ### Section 4: Local distinguished squares at a component and height-shrinking -/

/-- Transferring `IsNisnevichDistinguished` along an isomorphism of the étale source. -/
theorem IsNisnevichDistinguished.comp_iso_left {W V₁ V₂ U : Scheme.{u}}
    {j : W ⟶ U} {p : V₂ ⟶ U} (h : IsNisnevichDistinguished j p)
    (e : V₁ ⟶ V₂) [IsIso e] : IsNisnevichDistinguished j (e ≫ p) := by
  have := h.openImmersion
  have := h.etale
  have := h.isIso_closedComplement
  refine ⟨inferInstance, inferInstance, ?_⟩
  let c := closedComplementι j
  let φ : pullback (e ≫ p) c ⟶ pullback p c :=
    pullback.lift (pullback.fst (e ≫ p) c ≫ e) (pullback.snd (e ≫ p) c)
      (by rw [Category.assoc]; exact pullback.condition)
  let ψ : pullback p c ⟶ pullback (e ≫ p) c :=
    pullback.lift (pullback.fst p c ≫ inv e) (pullback.snd p c)
      (by rw [Category.assoc, IsIso.inv_hom_id_assoc]; exact pullback.condition)
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [φ, ψ, Category.assoc]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [φ, ψ, Category.assoc]
  have : IsIso φ := ⟨ψ, hφψ, hψφ⟩
  have hSnd : pullback.snd (e ≫ p) c = φ ≫ pullback.snd p c := (pullback.lift_snd _ _ _).symm
  rw [hSnd]
  infer_instance

/-- The open immersion of the complement of a closed set `K` in `X`. -/
def complOpen {X : Scheme.{u}} {K : Set X} (hK : IsClosed K) : X.Opens :=
  ⟨Kᶜ, hK.isOpen_compl⟩

@[simp]
theorem mem_complOpen {X : Scheme.{u}} {K : Set X} (hK : IsClosed K) (x : X) :
    x ∈ complOpen hK ↔ x ∉ K := Iff.rfl

/-- Given a closed subset `K ⊆ X` of a Noetherian scheme, an irreducible component `C₀` of `K` with
generic point `η`, and an étale morphism `p : V ⟶ X` lifting `Spec(κ(η)) ⟶ X`, there exist:
- an open neighborhood `U₀ : X.Opens` of `η` meeting `K` only inside `C₀`,
- an open subscheme `V'' : V.Opens` with `V''.ι ≫ p` factoring through `U₀.ι` via `p''`,
- a point `x' : V''.toScheme` lying over `⟨η, hη⟩`,
such that `(j₀ : (U₀ \ K) ↪ U₀, p'' : V'' ⟶ U₀)` is a Nisnevich distinguished square. -/
theorem exists_local_nisnevichSquare_at_component {X V : Scheme.{u}} [IsNoetherian X]
    (p : V ⟶ X) [Etale p] {K : Set X} (hK : IsClosed K)
    {C₀ : Set K} (hC₀ : C₀ ∈ irreducibleComponents K)
    {η : X} (hηK : η ∈ K) (hηC : (⟨η, hηK⟩ : K) ∈ C₀)
    (hηGen : closure ({(⟨η, hηK⟩ : K)} : Set K) = C₀)
    (t : Spec (X.residueField η) ⟶ V) (ht : t ≫ p = X.fromSpecResidueField η) :
    ∃ (U₀ : X.Opens) (_ : η ∈ U₀)
      (_ : K ∩ (U₀ : Set X) ⊆ Subtype.val '' C₀)
      (V'' : V.Opens) (p'' : V''.toScheme ⟶ U₀.toScheme)
      (_ : p'' ≫ U₀.ι = V''.ι ≫ p)
      (x' : V''.toScheme) (_ : U₀.ι (p'' x') = η),
      let j₀ : (complOpen (hK.preimage U₀.ι.continuous)).toScheme ⟶ U₀.toScheme :=
        (complOpen (hK.preimage U₀.ι.continuous)).ι
      IsNisnevichDistinguished j₀ p'' := by
  -- Closed subscheme `Z₀ = closedComplement (X \ Subtype.val '' C₀)` has underlying set `Subtype.val '' C₀`
  -- and is reduced and locally Noetherian.
  have hC₀_closed_K : IsClosed C₀ := isClosed_of_mem_irreducibleComponents C₀ hC₀
  have hC₀_closed : IsClosed (Subtype.val '' C₀ : Set X) :=
    hK.isClosedEmbedding_subtypeVal.isClosedMap C₀ hC₀_closed_K
  let jC : (complOpen hC₀_closed).toScheme ⟶ X := (complOpen hC₀_closed).ι
  let Z₀ : Scheme.{u} := closedComplement jC
  let c₀ : Z₀ ⟶ X := closedComplementι jC
  have hc₀_range : Set.range c₀ = Subtype.val '' C₀ := by
    rw [range_closedComplementι]
    have h1 : Set.range jC = (Subtype.val '' C₀)ᶜ :=
      congrArg (fun W : X.Opens ↦ (W : Set X)) (Scheme.Opens.opensRange_ι (complOpen hC₀_closed))
    rw [h1, compl_compl]
  have : IsLocallyNoetherian Z₀ := LocallyOfFiniteType.isLocallyNoetherian c₀
  -- Lift `η` to `ηZ : Z₀`, which is a generic point of `Z₀`.
  obtain ⟨ηZ, hηZ⟩ : ∃ ηZ : Z₀, c₀ ηZ = η := by
    have : η ∈ Set.range c₀ := by rw [hc₀_range]; exact ⟨⟨η, hηK⟩, hηC, rfl⟩
    exact this
  have hηZ_irred : closure ({ηZ} : Set Z₀) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    have hz : c₀ z ∈ Subtype.val '' C₀ := hc₀_range ▸ ⟨z, rfl⟩
    obtain ⟨⟨y, hyK⟩, hyC, hyEq⟩ := hz
    have hyCl : (⟨y, hyK⟩ : K) ∈ closure ({(⟨η, hηK⟩ : K)} : Set K) := hηGen.symm ▸ hyC
    have hySp : (⟨η, hηK⟩ : K) ⤳ ⟨y, hyK⟩ := specializes_iff_mem_closure.mpr hyCl
    have hXSp : c₀ ηZ ⤳ c₀ z := by
      rw [hηZ, ← hyEq]
      exact hySp.map continuous_subtype_val
    have hZSp : ηZ ⤳ z := (c₀.isClosedEmbedding.isInducing.specializes_iff).1 hXSp
    exact specializes_iff_mem_closure.mp hZSp
  have hηZ_comp : closure ({ηZ} : Set Z₀) ∈ irreducibleComponents Z₀ := by
    rw [hηZ_irred]
    have hIrred : IsIrreducible (Set.univ : Set Z₀) := by
      rw [← hηZ_irred]
      exact isIrreducible_singleton.closure
    refine ⟨hIrred, fun s hs hsub ↦ Set.subset_univ _⟩
  -- Pull `t : Spec (X.residueField η) ⟶ V` back to `Spec (Z₀.residueField ηZ) ⟶ V`.
  let resMap : X.residueField η ⟶ Z₀.residueField ηZ :=
    (X.residueFieldCongr hηZ.symm).hom ≫ c₀.residueFieldMap ηZ
  let tZ : Spec (Z₀.residueField ηZ) ⟶ V := Spec.map resMap ≫ t
  have htZ : tZ ≫ p = Z₀.fromSpecResidueField ηZ ≫ c₀ := by
    dsimp only [tZ, resMap]
    rw [Category.assoc, ht, Spec.map_comp, Category.assoc,
      Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  -- Spread the étale generic lift on `Z₀` to an open neighborhood `W_Z ⊆ Z₀` of `ηZ`.
  obtain ⟨WZ, hηWZ, σZ, hσZ, _⟩ :=
    generic_open_lift_of_residuePoint (I := PUnit.{1}) (Y := fun _ ↦ V) (fun _ ↦ p) PUnit.unit c₀
      ηZ hηZ_comp tZ htZ
  -- Delete `Z₀ \ WZ` and all other irreducible components of `K` from `X` to get `U₀`.
  have hFinK : (irreducibleComponents K).Finite := NoetherianSpace.finite_irreducibleComponents
  let S_rem : Set X := c₀ '' (WZ : Set Z₀)ᶜ
  have hS_rem_closed : IsClosed S_rem :=
    c₀.isClosedEmbedding.isClosedMap _ WZ.isOpen.isClosed_compl
  let S_other : Set X := ⋃ C ∈ (irreducibleComponents K \ {C₀}), Subtype.val '' C
  have hS_other_closed : IsClosed S_other := by
    refine (hFinK.subset Set.sdiff_subset).isClosed_biUnion fun C hC ↦ ?_
    exact hK.isClosedEmbedding_subtypeVal.isClosedMap C (isClosed_of_mem_irreducibleComponents C hC.1)
  let S_del : Set X := S_rem ∪ S_other
  have hS_del_closed : IsClosed S_del := hS_rem_closed.union hS_other_closed
  let U₀ : X.Opens := complOpen hS_del_closed
  have hηU₀ : η ∈ U₀ := by
    rintro (h1 | h2)
    · obtain ⟨z, hz, hzEq⟩ := h1
      have : z = ηZ := c₀.isClosedEmbedding.injective (hzEq.trans hηZ.symm)
      exact hz (this ▸ hηWZ)
    · rw [Set.mem_iUnion₂] at h2
      obtain ⟨C, ⟨hCK, hCne⟩, ⟨y, hyK⟩, hyC, hyEq⟩ := h2
      have hηC' : (⟨η, hηK⟩ : K) ∈ C := by
        convert hyC using 1
        exact Subtype.ext hyEq.symm
      have hSub : C₀ ⊆ C := by
        rw [← hηGen]
        exact (isClosed_of_mem_irreducibleComponents C hCK).closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr hηC')
      exact hCne (hC₀.eq_of_le hCK.1 hSub).symm
  have hKU₀ : K ∩ (U₀ : Set X) ⊆ Subtype.val '' C₀ := by
    intro x ⟨hxK, hxU₀⟩
    let C := irreducibleComponent (⟨x, hxK⟩ : K)
    have hCK : C ∈ irreducibleComponents K := irreducibleComponent_mem_irreducibleComponents _
    have hxC : (⟨x, hxK⟩ : K) ∈ C := mem_irreducibleComponent
    by_cases hEq : C = C₀
    · exact ⟨⟨x, hxK⟩, hEq ▸ hxC, rfl⟩
    · exfalso
      apply hxU₀
      right
      exact Set.mem_iUnion₂.mpr ⟨C, ⟨hCK, hEq⟩, ⟨x, hxK⟩, hxC, rfl⟩
  -- Restrict `p : V ⟶ X` to `U₀`, and pull back `σZ` to the reduced closed complement of `U₀ \ K` in `U₀`.
  let j₀ : (complOpen (hK.preimage U₀.ι.continuous)).toScheme ⟶ U₀.toScheme :=
    (complOpen (hK.preimage U₀.ι.continuous)).ι
  let S₀ : Scheme.{u} := closedComplement j₀
  let cS₀ : S₀ ⟶ U₀.toScheme := closedComplementι j₀
  have hj₀_range : Set.range j₀ = (U₀.ι ⁻¹' K)ᶜ :=
    congrArg (fun W : U₀.toScheme.Opens ↦ (W : Set U₀.toScheme))
      (Scheme.Opens.opensRange_ι (complOpen (hK.preimage U₀.ι.continuous)))
  have hcS₀_range : Set.range (cS₀ ≫ U₀.ι) ⊆ Set.range (WZ.ι ≫ c₀) := by
    rintro _ ⟨s, rfl⟩
    have hsK : U₀.ι (cS₀ s) ∈ K := by
      have hs : cS₀ s ∈ (Set.range j₀)ᶜ := by
        rw [← range_closedComplementι]; exact ⟨s, rfl⟩
      rw [hj₀_range, compl_compl] at hs
      exact hs
    have hsU₀ : U₀.ι (cS₀ s) ∈ (U₀ : Set X) :=
      (Scheme.Opens.opensRange_ι U₀).le ⟨cS₀ s, rfl⟩
    have hsC₀ : U₀.ι (cS₀ s) ∈ Set.range c₀ := by
      rw [hc₀_range]; exact hKU₀ ⟨hsK, hsU₀⟩
    obtain ⟨z, hz⟩ := hsC₀
    have hzWZ : z ∈ WZ := by
      by_contra hnot
      exact hsU₀ (Or.inl ⟨z, hnot, hz⟩)
    obtain ⟨w, hw⟩ : ∃ w : WZ.toScheme, WZ.ι w = z :=
      (Scheme.Opens.opensRange_ι WZ).ge hzWZ
    exact ⟨w, by change c₀ (WZ.ι w) = U₀.ι (cS₀ s); rw [hw, hz]⟩
  -- Factor `cS₀ ≫ U₀.ι : S₀ ⟶ X` through `c₀ : Z₀ ⟶ X` using `IsReduced S₀` and `vanishingIdeal`.
  have hS₀_red : IsReduced S₀ := inferInstance
  have hcS₀_range_c₀ : Set.range (cS₀ ≫ U₀.ι) ⊆ Set.range c₀ :=
    hcS₀_range.trans (by rintro _ ⟨w, rfl⟩; exact ⟨WZ.ι w, rfl⟩)
  have hVanTop : Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds S₀) = ⊥ :=
    vanishingIdeal_top_eq_bot S₀
  have hLeKer : closedComplementIdeal jC ≤ (cS₀ ≫ U₀.ι).ker := by
    have hKer : (cS₀ ≫ U₀.ι).ker =
        Scheme.IdealSheafData.vanishingIdeal (.closure ((cS₀ ≫ U₀.ι) '' (⊤ : Closeds S₀))) := by
      rw [← Scheme.IdealSheafData.map_vanishingIdeal, hVanTop, Scheme.IdealSheafData.map_bot]
    rw [hKer]
    apply Scheme.IdealSheafData.vanishingIdeal_antimono
    change closure ((cS₀ ≫ U₀.ι) '' Set.univ) ⊆ (Set.range jC)ᶜ
    rw [Set.image_univ]
    have hC_eq : (Set.range jC)ᶜ = Set.range c₀ := (range_closedComplementι jC).symm
    rw [hC_eq]
    exact c₀.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr hcS₀_range_c₀
  let fZ : S₀ ⟶ Z₀ := (cS₀ ≫ U₀.ι).toImage ≫ Scheme.IdealSheafData.inclusion hLeKer
  have hfZ : fZ ≫ c₀ = cS₀ ≫ U₀.ι := by
    dsimp only [fZ, c₀]
    rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, Scheme.Hom.toImage_imageι]
  -- Lift `fZ : S₀ ⟶ Z₀` into `WZ.toScheme` (since its range lies in `WZ`).
  have hfZ_range : Set.range fZ ⊆ Set.range WZ.ι := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨w, hw⟩ := hcS₀_range ⟨s, rfl⟩
    have hEq : c₀ (WZ.ι w) = c₀ (fZ s) := hw.trans (congrArg (fun g : S₀ ⟶ X ↦ g s) hfZ.symm)
    exact ⟨w, c₀.isClosedEmbedding.injective hEq⟩
  let fWZ : S₀ ⟶ WZ.toScheme := IsOpenImmersion.lift WZ.ι fZ hfZ_range
  have hfWZ : fWZ ≫ WZ.ι = fZ := IsOpenImmersion.lift_fac WZ.ι fZ hfZ_range
  -- Base change `p : V ⟶ X` to `U₀`, producing `p₀ : V₀ ⟶ U₀` where `V₀ = p ⁻¹ᵁ U₀`.
  let V₀ : V.Opens := p ⁻¹ᵁ U₀
  have hp₀_range : Set.range (V₀.ι ≫ p) ⊆ Set.range U₀.ι := by
    rintro _ ⟨v, rfl⟩
    have hv : p (V₀.ι v) ∈ U₀ := (Scheme.Opens.opensRange_ι V₀).le ⟨v, rfl⟩
    exact (Scheme.Opens.opensRange_ι U₀).ge hv
  let p₀ : V₀.toScheme ⟶ U₀.toScheme := IsOpenImmersion.lift U₀.ι (V₀.ι ≫ p) hp₀_range
  have hp₀_fac : p₀ ≫ U₀.ι = V₀.ι ≫ p := IsOpenImmersion.lift_fac U₀.ι (V₀.ι ≫ p) hp₀_range
  have : Etale (p₀ ≫ U₀.ι) := by rw [hp₀_fac]; infer_instance
  have hp₀_etale : Etale p₀ := Etale.of_comp p₀ U₀.ι
  -- Lift `fWZ ≫ σZ : S₀ ⟶ V` to a section `σ₀ : S₀ ⟶ V₀` of `p₀`.
  have hσ₀_range : Set.range (fWZ ≫ σZ) ⊆ Set.range V₀.ι := by
    rintro _ ⟨s, rfl⟩
    have h1 : p (σZ (fWZ s)) = U₀.ι (cS₀ s) := by
      have hcomp : fWZ ≫ σZ ≫ p = cS₀ ≫ U₀.ι := by
        rw [hσZ, ← Category.assoc, hfWZ, hfZ]
      exact congrArg (fun g : S₀ ⟶ X ↦ g s) hcomp
    have hmem : σZ (fWZ s) ∈ V₀ := by
      change p (σZ (fWZ s)) ∈ U₀
      rw [h1]
      exact (Scheme.Opens.opensRange_ι U₀).le ⟨cS₀ s, rfl⟩
    exact (Scheme.Opens.opensRange_ι V₀).ge hmem
  let σ₀ : S₀ ⟶ V₀.toScheme := IsOpenImmersion.lift V₀.ι (fWZ ≫ σZ) hσ₀_range
  have hσ₀_V₀ : σ₀ ≫ V₀.ι = fWZ ≫ σZ := IsOpenImmersion.lift_fac V₀.ι (fWZ ≫ σZ) hσ₀_range
  have hσ₀_p₀ : σ₀ ≫ p₀ = cS₀ := by
    rw [← cancel_mono U₀.ι, Category.assoc, hp₀_fac, ← Category.assoc, hσ₀_V₀, Category.assoc,
      hσZ, ← Category.assoc, hfWZ, hfZ]
  -- Apply `exists_nisnevichSquare_of_closed_section` to `(j₀, p₀, σ₀)`.
  obtain ⟨V'sub, hσ₀_sub, hDist'⟩ := exists_nisnevichSquare_of_closed_section j₀ p₀ σ₀ hσ₀_p₀
  -- Re-express `V'sub : V₀.toScheme.Opens` as an open `V'' : V.Opens` via `V₀.ι ''ᵁ V'sub`.
  let V'' : V.Opens := V₀.ι ''ᵁ V'sub
  have hV''_range : Set.range (V'sub.ι ≫ V₀.ι) = Set.range V''.ι := by
    have h1 : (V'sub.ι ≫ V₀.ι).opensRange = V''.ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact congrArg (fun W : V.Opens ↦ (W : Set V)) h1
  let eV : V''.toScheme ⟶ V'sub.toScheme :=
    IsOpenImmersion.lift (V'sub.ι ≫ V₀.ι) V''.ι hV''_range.symm.subset
  have heV_fac : eV ≫ (V'sub.ι ≫ V₀.ι) = V''.ι :=
    IsOpenImmersion.lift_fac (V'sub.ι ≫ V₀.ι) V''.ι hV''_range.symm.subset
  have : IsOpenImmersion (eV ≫ V'sub.ι ≫ V₀.ι) := by rw [heV_fac]; infer_instance
  have heV_open : IsOpenImmersion eV := IsOpenImmersion.of_comp eV (V'sub.ι ≫ V₀.ι)
  have heV_iso : IsIso eV := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    apply TopologicalSpace.Opens.ext
    ext y
    simp only [Scheme.Hom.coe_opensRange, TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    have hmem : (V'sub.ι ≫ V₀.ι) y ∈ Set.range V''.ι := hV''_range ▸ ⟨y, rfl⟩
    obtain ⟨v, hv⟩ := hmem
    refine ⟨v, (V'sub.ι ≫ V₀.ι).isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun g : V''.toScheme ⟶ V ↦ g v) heV_fac).trans hv
  let p'' : V''.toScheme ⟶ U₀.toScheme := eV ≫ V'sub.ι ≫ p₀
  have hp''_fac : p'' ≫ U₀.ι = V''.ι ≫ p := by
    dsimp only [p'']
    rw [Category.assoc, Category.assoc, hp₀_fac, ← Category.assoc V'sub.ι, ← Category.assoc eV,
      heV_fac]
  -- Locate the point `x' : V''.toScheme` over `η`.
  obtain ⟨ηU₀, hηU₀_eq⟩ : ∃ ηU₀ : U₀.toScheme, U₀.ι ηU₀ = η :=
    (Scheme.Opens.opensRange_ι U₀).ge hηU₀
  have hη_in_cS₀ : ηU₀ ∈ Set.range cS₀ := by
    rw [range_closedComplementι]
    intro hmem
    rw [hj₀_range] at hmem
    exact hmem (show U₀.ι ηU₀ ∈ K by rw [hηU₀_eq]; exact hηK)
  obtain ⟨sη, hsη⟩ := hη_in_cS₀
  have hσ₀_sη_mem : σ₀ sη ∈ Set.range V'sub.ι := by
    rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι]
    exact hσ₀_sub ⟨sη, rfl⟩
  obtain ⟨y', hy'⟩ := hσ₀_sη_mem
  let x' : V''.toScheme := inv eV y'
  have hx'_eq : U₀.ι (p'' x') = η := by
    have h1 : p'' x' = (V'sub.ι ≫ p₀) y' := by
      dsimp only [p'', x']
      have := congrArg (fun g : V'sub.toScheme ⟶ U₀.toScheme ↦ g y')
        (show inv eV ≫ eV ≫ V'sub.ι ≫ p₀ = V'sub.ι ≫ p₀ by
          rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp])
      exact this
    rw [h1]
    have h2 : p₀ (V'sub.ι y') = p₀ (σ₀ sη) := congrArg p₀ hy'
    have h3 : p₀ (σ₀ sη) = cS₀ sη := congrArg (fun g : S₀ ⟶ U₀.toScheme ↦ g sη) hσ₀_p₀
    rw [show U₀.ι ((V'sub.ι ≫ p₀) y') = U₀.ι (p₀ (V'sub.ι y')) from rfl, h2, h3, hsη, hηU₀_eq]
  -- Transfer `IsNisnevichDistinguished` from `V'sub.ι ≫ p₀` to `p'' = eV ≫ V'sub.ι ≫ p₀` via `IsIso eV`.
  have hDist'' : IsNisnevichDistinguished j₀ p'' := hDist'.comp_iso_left eV
  exact ⟨U₀, hηU₀, hKU₀, V'', p'', hp''_fac, x', hx'_eq, hDist''⟩

/-- **Height-shrinking step for a Nisnevich distinguished square (DAG XI, Lemma 2.20).**
Given a closed subset `K ⊆ X` of a Noetherian scheme `X`, a local Nisnevich distinguished square
`(j₀ : (U₀ \ K) ↪ U₀, p'' : V'' ⟶ U₀)` around a point `η ∈ K ∩ U₀` of finite height `r` (with
`x' ∈ V''`, `U₀.ι (p'' x') = η`), and a closed subset `L ⊆ E = pullback j₀ p''` whose points all
have height `≥ r`, deleting `L_bar = closure_{V''}(L)` and its image `B ⊆ U₀` produces:
- an open `U_new : X.Opens` containing both `Kᶜ` and `η`,
- an open `V₁ : V''.Opens` containing `x'` with `p₁ : V₁.toScheme ⟶ U_new.toScheme`,
- a Nisnevich distinguished square `(j_new : Kᶜ ↪ U_new, p₁ : V₁ ⟶ U_new)`, and
- a morphism `e : pullback j_new p₁ ⟶ (complOpen hL).toScheme` commuting with the projections to
  `V''` and `X \ K`. -/
theorem shrink_nisnevichSquare_avoiding_closed {X V'' : Scheme.{u}} [IsNoetherian X]
    [CompactSpace V''] {K : Set X} (hK : IsClosed K)
    {U₀ : X.Opens} {η : X} (hηK : η ∈ K) {r : ℕ} (hη_ht : Order.coheight η = r)
    (p'' : V'' ⟶ U₀.toScheme) [Etale p'']
    (x' : V'') (hx' : U₀.ι (p'' x') = η)
    (hDist : IsNisnevichDistinguished
      (complOpen (hK.preimage U₀.ι.continuous)).ι p'')
    {L : Set (pullback (C := Scheme.{u}) (complOpen (hK.preimage U₀.ι.continuous)).ι p'')} (hL : IsClosed L)
    (hL_ht : ∀ y ∈ L, (r : ℕ∞) ≤ Order.coheight y) :
    let j₀ := (complOpen (hK.preimage U₀.ι.continuous)).ι
    ∃ (U_new : X.Opens) (hK_le : complOpen hK ≤ U_new) (_ : η ∈ U_new)
      (V₁ : V''.Opens) (_ : x' ∈ V₁)
      (p₁ : V₁.toScheme ⟶ U_new.toScheme)
      (_ : p₁ ≫ U_new.ι = V₁.ι ≫ p'' ≫ U₀.ι),
      let j_new : (complOpen hK).toScheme ⟶ U_new.toScheme :=
        IsOpenImmersion.lift U_new.ι (complOpen hK).ι
          (by
            have h1 : Set.range (complOpen hK).ι = (complOpen hK : Set X) :=
              congrArg (fun W : X.Opens ↦ (W : Set X)) (Scheme.Opens.opensRange_ι (complOpen hK))
            have h2 : Set.range U_new.ι = (U_new : Set X) :=
              congrArg (fun W : X.Opens ↦ (W : Set X)) (Scheme.Opens.opensRange_ι U_new)
            rw [h1, h2]
            exact hK_le)
      IsNisnevichDistinguished j_new p₁ ∧
      ∃ (e : pullback j_new p₁ ⟶ (complOpen hL).toScheme),
        e ≫ (complOpen hL).ι ≫ pullback.snd j₀ p'' = pullback.snd j_new p₁ ≫ V₁.ι ∧
        e ≫ (complOpen hL).ι ≫ pullback.fst j₀ p'' ≫ j₀ ≫ U₀.ι =
          pullback.fst j_new p₁ ≫ (complOpen hK).ι := by
  intro j₀
  have : IsLocallyNoetherian U₀.toScheme := inferInstance
  have : IsLocallyNoetherian V'' := LocallyOfFiniteType.isLocallyNoetherian p''
  have : IsNoetherian V'' := ⟨⟩
  have : NoetherianSpace V'' := IsNoetherian.noetherianSpace
  let E : Scheme.{u} := pullback (C := Scheme.{u}) j₀ p''
  let jE : E ⟶ V'' := pullback.snd j₀ p''
  have : IsOpenImmersion jE := inferInstance
  have : NoetherianSpace E := jE.isOpenEmbedding.isInducing.noetherianSpace
  -- Write `L = ⋃ i, closure_E {y i}` over the finitely many irreducible components of `L`.
  have hFinL : (irreducibleComponents L).Finite := NoetherianSpace.finite_irreducibleComponents
  have : Finite (irreducibleComponents L) := hFinL.to_subtype
  have hGenL : ∀ C : irreducibleComponents L,
      ∃ y : L, closure ({y} : Set L) = C.1 := fun C ↦ by
    have hCl : IsClosed (Subtype.val '' C.1 : Set E) :=
      hL.isClosedEmbedding_subtypeVal.isClosedMap C.1 (isClosed_of_mem_irreducibleComponents _ C.2)
    have hIrred : IsIrreducible (Subtype.val '' C.1 : Set E) :=
      C.2.1.image Subtype.val continuous_subtype_val.continuousOn
    let g : E := hIrred.genericPoint
    have hSpec : IsGenericPoint g (Subtype.val '' C.1) :=
      hIrred.isGenericPoint_genericPoint hCl
    have hg_mem : g ∈ Subtype.val '' C.1 := hSpec.mem
    obtain ⟨y, hyC, hyg⟩ := hg_mem
    refine ⟨y, ?_⟩
    apply Set.Subset.antisymm
    · exact (isClosed_of_mem_irreducibleComponents _ C.2).closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hyC)
    · intro z hz
      have hzCl : z.1 ∈ closure ({g} : Set E) := by
        rw [hSpec.def]
        exact ⟨z, hz, rfl⟩
      rw [← hyg] at hzCl
      have hsp : y.1 ⤳ z.1 := specializes_iff_mem_closure.mpr hzCl
      exact specializes_iff_mem_closure.mp
        ((Topology.IsInducing.subtypeVal.specializes_iff).1 hsp)
  choose yL hyL using hGenL
  let y : irreducibleComponents L → E := fun C ↦ (yL C).1
  have hL_eq_iUnion : L = ⋃ C, closure ({y C} : Set E) := by
    apply Set.Subset.antisymm
    · intro z hz
      let C := irreducibleComponent (⟨z, hz⟩ : L)
      have hCL : C ∈ irreducibleComponents L := irreducibleComponent_mem_irreducibleComponents _
      have hzC : (⟨z, hz⟩ : L) ∈ C := mem_irreducibleComponent
      refine Set.mem_iUnion.mpr ⟨⟨C, hCL⟩, ?_⟩
      have hz' : (⟨z, hz⟩ : L) ∈ closure ({yL ⟨C, hCL⟩} : Set L) := (hyL ⟨C, hCL⟩).symm ▸ hzC
      have hsp : yL ⟨C, hCL⟩ ⤳ ⟨z, hz⟩ := specializes_iff_mem_closure.mpr hz'
      exact specializes_iff_mem_closure.mp (hsp.map continuous_subtype_val)
    · refine Set.iUnion_subset fun C ↦ ?_
      exact hL.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr (yL C).2)
  have hj₀_range : Set.range j₀ = (U₀.ι ⁻¹' K)ᶜ :=
    congrArg (fun W : U₀.toScheme.Opens ↦ (W : Set U₀.toScheme))
      (Scheme.Opens.opensRange_ι (complOpen (hK.preimage U₀.ι.continuous)))
  have hy_ht : ∀ C, (r : ℕ∞) ≤ Order.coheight (y C) := fun C ↦ hL_ht (y C) (yL C).2
  have hy_ne : ∀ C, jE (y C) ≠ x' := fun C hEq ↦ by
    have h1 : p'' (jE (y C)) = j₀ (pullback.fst j₀ p'' (y C)) :=
      congrArg (fun g : E ⟶ U₀.toScheme ↦ g (y C)) pullback.condition.symm
    have h2 : U₀.ι (p'' x') ∈ K := hx'.symm ▸ hηK
    rw [← hEq, h1] at h2
    have hmem : j₀ (pullback.fst j₀ p'' (y C)) ∈ Set.range j₀ := ⟨_, rfl⟩
    rw [hj₀_range] at hmem
    exact hmem h2
  have hx'_ht : Order.coheight (p'' x') = r := by
    rw [coheight_eq_of_etale U₀.ι (p'' x'), hx', hη_ht]
  -- Apply `etale_height_shrink` (DAG XI, Lemma 2.20).
  obtain ⟨hLbar_open_compl, hx'_not_Lbar, hjE_pre⟩ :=
    etale_height_shrink jE p'' x' hx'_ht y hy_ht hy_ne
  let L_bar : Set V'' := ⋃ C, closure ({jE (y C)} : Set V'')
  have hLbar_closed : IsClosed L_bar := isOpen_compl_iff.mp hLbar_open_compl
  have hjE_pre_L : jE ⁻¹' L_bar = L := by
    ext z
    have h := Set.ext_iff.mp hjE_pre z
    simp only [Set.mem_preimage, Set.mem_compl_iff, not_iff_not] at h
    rw [hL_eq_iUnion]
    exact h
  -- Push `L_bar ∩ p''⁻¹(S₀)` down to a closed subset `B ⊆ U₀` avoiding `p'' x'`.
  let c₀ := closedComplementι j₀
  let S₀ := closedComplement j₀
  have : IsIso (pullback.snd p'' c₀) := hDist.isIso_closedComplement
  let pV : pullback p'' c₀ ⟶ V'' := pullback.fst p'' c₀
  let pS : pullback p'' c₀ ⟶ S₀ := pullback.snd p'' c₀
  let σ₀ : S₀ ⟶ V'' := inv pS ≫ pV
  have hσ₀_p'' : σ₀ ≫ p'' = c₀ := by
    dsimp only [σ₀, pV, pS]
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  let B_S : Set S₀ := σ₀ ⁻¹' L_bar
  have hBS_closed : IsClosed B_S := hLbar_closed.preimage σ₀.continuous
  let B : Set U₀.toScheme := c₀ '' B_S
  have hB_closed : IsClosed B := c₀.isClosedEmbedding.isClosedMap B_S hBS_closed
  have hp''x'_not_B : p'' x' ∉ B := by
    rintro ⟨s, hsBS, hsEq⟩
    obtain ⟨z, hzV, hzS⟩ := Scheme.Pullback.exists_preimage_pullback x' s hsEq.symm
    have hz_eq : z = inv pS s := by
      have hinv := congrArg (fun g : pullback p'' c₀ ⟶ pullback p'' c₀ ↦ g z) (IsIso.hom_inv_id pS)
      exact hinv.symm.trans (congrArg (inv pS) hzS)
    have hσ₀s : σ₀ s = x' := by
      change pV (inv pS s) = x'
      rw [← hz_eq]
      exact hzV
    exact hx'_not_Lbar (hσ₀s ▸ hsBS)
  -- Define `U₁ = U₀ \ B`, `U_new = Kᶜ ⊔ U₁`, and `V₁ = V'' \ (L_bar ∪ p''⁻¹(B))`.
  let U₁_sub : U₀.toScheme.Opens := complOpen hB_closed
  let U₁ : X.Opens := U₀.ι ''ᵁ U₁_sub
  let U_new : X.Opens := complOpen hK ⊔ U₁
  have hK_le : complOpen hK ≤ U_new := le_sup_left
  have hη_U_new : η ∈ U_new := by
    right
    exact ⟨p'' x', hp''x'_not_B, hx'⟩
  have hV₁_closed : IsClosed (L_bar ∪ p'' ⁻¹' B) :=
    hLbar_closed.union (hB_closed.preimage p''.continuous)
  let V₁ : V''.Opens := complOpen hV₁_closed
  have hx'_V₁ : x' ∈ V₁ := by
    rintro (h1 | h2)
    · exact hx'_not_Lbar h1
    · exact hp''x'_not_B h2
  have hp₁_range : Set.range (V₁.ι ≫ p'' ≫ U₀.ι) ⊆ Set.range U_new.ι := by
    rintro _ ⟨v, rfl⟩
    have hv : V₁.ι v ∈ V₁ := (Scheme.Opens.opensRange_ι V₁).le ⟨v, rfl⟩
    have hnotB : p'' (V₁.ι v) ∉ B := fun hB ↦ hv (Or.inr hB)
    have hmem : U₀.ι (p'' (V₁.ι v)) ∈ U_new := Or.inr ⟨p'' (V₁.ι v), hnotB, rfl⟩
    exact (Scheme.Opens.opensRange_ι U_new).ge hmem
  let p₁ : V₁.toScheme ⟶ U_new.toScheme :=
    IsOpenImmersion.lift U_new.ι (V₁.ι ≫ p'' ≫ U₀.ι) hp₁_range
  have hp₁_fac : p₁ ≫ U_new.ι = V₁.ι ≫ p'' ≫ U₀.ι :=
    IsOpenImmersion.lift_fac U_new.ι (V₁.ι ≫ p'' ≫ U₀.ι) hp₁_range
  have : Etale (p₁ ≫ U_new.ι) := by rw [hp₁_fac]; infer_instance
  have hp₁_etale : Etale p₁ := Etale.of_comp p₁ U_new.ι
  have hj_new_sub : Set.range (complOpen hK).ι ⊆ Set.range U_new.ι := by
    have h1 : Set.range (complOpen hK).ι = (complOpen hK : Set X) :=
      congrArg (fun W : X.Opens ↦ (W : Set X)) (Scheme.Opens.opensRange_ι (complOpen hK))
    have h2 : Set.range U_new.ι = (U_new : Set X) :=
      congrArg (fun W : X.Opens ↦ (W : Set X)) (Scheme.Opens.opensRange_ι U_new)
    rw [h1, h2]
    exact hK_le
  let j_new : (complOpen hK).toScheme ⟶ U_new.toScheme :=
    IsOpenImmersion.lift U_new.ι (complOpen hK).ι hj_new_sub
  have hj_new_fac : j_new ≫ U_new.ι = (complOpen hK).ι :=
    IsOpenImmersion.lift_fac U_new.ι (complOpen hK).ι hj_new_sub
  have : IsOpenImmersion (j_new ≫ U_new.ι) := by rw [hj_new_fac]; infer_instance
  have hj_new_open : IsOpenImmersion j_new := IsOpenImmersion.of_comp j_new U_new.ι
  -- Show `(j_new, p₁)` is a Nisnevich distinguished square.
  have hDist_new : IsNisnevichDistinguished j_new p₁ := by
    refine ⟨hj_new_open, hp₁_etale, ?_⟩
    let S_new := closedComplement j_new
    let c_new : S_new ⟶ U_new.toScheme := closedComplementι j_new
    -- `c_new ≫ U_new.ι` lands in `U₁ ⊆ U₀`, and in `K`, hence in `c₀` (away from `B`).
    have hc_new_K : ∀ s : S_new, U_new.ι (c_new s) ∈ K := fun s ↦ by
      by_contra hnotK
      have h1 : c_new s ∈ (Set.range j_new)ᶜ := by
        rw [← range_closedComplementι]; exact ⟨s, rfl⟩
      have h2 : U_new.ι (c_new s) ∈ Set.range (complOpen hK).ι :=
        (Scheme.Opens.opensRange_ι (complOpen hK)).ge hnotK
      obtain ⟨w, hw⟩ := h2
      have h3 : U_new.ι (j_new w) = U_new.ι (c_new s) :=
        (congrArg (fun g : (complOpen hK).toScheme ⟶ X ↦ g w) hj_new_fac).trans hw
      exact h1 ⟨w, U_new.ι.isOpenEmbedding.injective h3⟩
    have hc_new_U₁ : ∀ s : S_new, U_new.ι (c_new s) ∈ U₁ := fun s ↦ by
      have hmem : U_new.ι (c_new s) ∈ U_new :=
        (Scheme.Opens.opensRange_ι U_new).le ⟨c_new s, rfl⟩
      rcases hmem with hnotK | hU₁
      · exact (hnotK (hc_new_K s)).elim
      · exact hU₁
    have hc_new_U₀ : Set.range (c_new ≫ U_new.ι) ⊆ Set.range U₀.ι := by
      rintro _ ⟨s, rfl⟩
      obtain ⟨u, _, hu⟩ := hc_new_U₁ s
      exact ⟨u, hu⟩
    let fU₀ : S_new ⟶ U₀.toScheme := IsOpenImmersion.lift U₀.ι (c_new ≫ U_new.ι) hc_new_U₀
    have hfU₀_fac : fU₀ ≫ U₀.ι = c_new ≫ U_new.ι :=
      IsOpenImmersion.lift_fac U₀.ι (c_new ≫ U_new.ι) hc_new_U₀
    have hfU₀_range : Set.range fU₀ ⊆ Set.range c₀ := by
      rintro _ ⟨s, rfl⟩
      rw [range_closedComplementι]
      intro hmem
      rw [hj₀_range] at hmem
      have h1 : U₀.ι (fU₀ s) = U_new.ι (c_new s) :=
        congrArg (fun g : S_new ⟶ X ↦ g s) hfU₀_fac
      exact hmem (show U₀.ι (fU₀ s) ∈ K by rw [h1]; exact hc_new_K s)
    -- Factor `fU₀` through `c₀ : S₀ ⟶ U₀.toScheme` using `IsReduced S_new`.
    have hVanTop : Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds S_new) = ⊥ :=
      vanishingIdeal_top_eq_bot S_new
    have hLeKer : closedComplementIdeal j₀ ≤ fU₀.ker := by
      have hKer : fU₀.ker =
          Scheme.IdealSheafData.vanishingIdeal (.closure (fU₀ '' (⊤ : Closeds S_new))) := by
        rw [← Scheme.IdealSheafData.map_vanishingIdeal, hVanTop, Scheme.IdealSheafData.map_bot]
      rw [hKer]
      apply Scheme.IdealSheafData.vanishingIdeal_antimono
      change closure (fU₀ '' Set.univ) ⊆ (Set.range j₀)ᶜ
      rw [Set.image_univ, ← range_closedComplementι j₀]
      exact c₀.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr hfU₀_range
    let α : S_new ⟶ S₀ := fU₀.toImage ≫ Scheme.IdealSheafData.inclusion hLeKer
    have hα_fac : α ≫ c₀ = fU₀ := by
      dsimp only [α, c₀]
      rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, Scheme.Hom.toImage_imageι]
    -- `α ≫ σ₀ : S_new ⟶ V''` lands in `V₁`!
    have hα_not_BS : ∀ s : S_new, α s ∉ B_S := fun s hsBS ↦ by
      obtain ⟨u, huNotB, huEq⟩ := hc_new_U₁ s
      have h1 : U₀.ι (fU₀ s) = U₀.ι u :=
        (congrArg (fun g : S_new ⟶ X ↦ g s) hfU₀_fac).trans huEq.symm
      have h2 : fU₀ s = u := U₀.ι.isOpenEmbedding.injective h1
      have h3 : c₀ (α s) = fU₀ s := congrArg (fun g : S_new ⟶ U₀.toScheme ↦ g s) hα_fac
      exact huNotB (h2 ▸ h3 ▸ ⟨α s, hsBS, rfl⟩)
    have hσ_new_range : Set.range (α ≫ σ₀) ⊆ Set.range V₁.ι := by
      rintro _ ⟨s, rfl⟩
      have hmem : σ₀ (α s) ∈ V₁ := by
        rintro (h1 | h2)
        · exact hα_not_BS s h1
        · have h3 : p'' (σ₀ (α s)) = c₀ (α s) :=
            congrArg (fun g : S₀ ⟶ U₀.toScheme ↦ g (α s)) hσ₀_p''
          change p'' (σ₀ (α s)) ∈ B at h2
          rw [h3] at h2
          obtain ⟨s', hs', hs'Eq⟩ := h2
          exact hα_not_BS s (c₀.isClosedEmbedding.injective hs'Eq ▸ hs')
      exact (Scheme.Opens.opensRange_ι V₁).ge hmem
    let σ_new : S_new ⟶ V₁.toScheme := IsOpenImmersion.lift V₁.ι (α ≫ σ₀) hσ_new_range
    have hσ_new_V₁ : σ_new ≫ V₁.ι = α ≫ σ₀ := IsOpenImmersion.lift_fac V₁.ι (α ≫ σ₀) hσ_new_range
    have hσ_new_p₁ : σ_new ≫ p₁ = c_new := by
      rw [← cancel_mono U_new.ι, Category.assoc, hp₁_fac, ← Category.assoc, hσ_new_V₁,
        Category.assoc, ← Category.assoc σ₀, hσ₀_p'', ← Category.assoc, hα_fac, hfU₀_fac]
    -- Build section `σQ : S_new ⟶ pullback p₁ c_new` of the étale map `pullback.snd p₁ c_new` and show it is surjective!
    let Q := pullback p₁ c_new
    let qV₁ : Q ⟶ V₁.toScheme := pullback.fst p₁ c_new
    let qS : Q ⟶ S_new := pullback.snd p₁ c_new
    have : Etale qS := inferInstance
    let σQ : S_new ⟶ Q := pullback.lift σ_new (𝟙 S_new) (by simpa using hσ_new_p₁)
    have hσQ_qS : σQ ≫ qS = 𝟙 S_new := pullback.lift_snd _ _ _
    have : IsOpenImmersion σQ := isOpenImmersion_section_of_etale qS σQ hσQ_qS
    -- Show `σQ` is surjective on points, hence an isomorphism, hence `qS` is an isomorphism!
    have hσQ_top : σQ.opensRange = ⊤ := by
      apply TopologicalSpace.Opens.ext
      ext q
      simp only [Scheme.Hom.coe_opensRange, TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
      -- Map `q` to `pullback p'' c₀` and compare with `σQ (qS q)`!
      let s : S_new := qS q
      have hV_eq : V₁.ι (qV₁ q) = V₁.ι (σ_new s) := by
        have h1 : p'' (V₁.ι (qV₁ q)) = c₀ (α s) := by
          apply U₀.ι.isOpenEmbedding.injective
          have ha : (qV₁ ≫ V₁.ι ≫ p'' ≫ U₀.ι) q = (qS ≫ c_new ≫ U_new.ι) q := by
            rw [← hp₁_fac, ← Category.assoc, pullback.condition, Category.assoc]
          have hb : (α ≫ c₀ ≫ U₀.ι) s = (c_new ≫ U_new.ι) s := by
            rw [← Category.assoc, hα_fac, hfU₀_fac]
          exact ha.trans hb.symm
        obtain ⟨z, hzV, hzS⟩ := Scheme.Pullback.exists_preimage_pullback (V₁.ι (qV₁ q)) (α s) h1
        have hz_eq : z = inv pS (α s) := by
          have hinv := congrArg (fun g : pullback p'' c₀ ⟶ pullback p'' c₀ ↦ g z) (IsIso.hom_inv_id pS)
          exact hinv.symm.trans (congrArg (inv pS) hzS)
        have h2 : V₁.ι (σ_new s) = pV (inv pS (α s)) :=
          congrArg (fun g : S_new ⟶ V'' ↦ g s) hσ_new_V₁
        rw [h2, ← hz_eq]
        exact hzV.symm
      have hqV₁_eq : qV₁ q = σ_new s := V₁.ι.isOpenEmbedding.injective hV_eq
      have : IsClosedImmersion qV₁ := inferInstance
      refine ⟨s, qV₁.isClosedEmbedding.injective ?_⟩
      have hσQ_qV₁ : qV₁ (σQ s) = σ_new s :=
        congrArg (fun g : S_new ⟶ V₁.toScheme ↦ g s) (pullback.lift_fst _ _ _)
      exact hσQ_qV₁.trans hqV₁_eq.symm
    have : IsIso σQ := isIso_of_isOpenImmersion_of_opensRange_eq_top σQ hσQ_top
    have hqS_eq : qS = inv σQ := by
      rw [← Category.comp_id (inv σQ), ← hσQ_qS, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    change IsIso qS
    rw [hqS_eq]
    infer_instance
  -- Build the comparison morphism `e : pullback j_new p₁ ⟶ (complOpen hL).toScheme`.
  let Pb := pullback j_new p₁
  have hPb_U₀ : Set.range (pullback.fst j_new p₁ ≫ (complOpen hK).ι) ⊆
      Set.range (j₀ ≫ U₀.ι) := by
    rintro _ ⟨q, rfl⟩
    have h1 : (complOpen hK).ι (pullback.fst j_new p₁ q) = U₀.ι (p'' (V₁.ι (pullback.snd j_new p₁ q))) := by
      have hcomp : pullback.fst j_new p₁ ≫ (complOpen hK).ι =
          pullback.snd j_new p₁ ≫ V₁.ι ≫ p'' ≫ U₀.ι := by
        rw [← hj_new_fac, ← Category.assoc, pullback.condition, Category.assoc, hp₁_fac]
      exact congrArg (fun g : Pb ⟶ X ↦ g q) hcomp
    have hnotK : U₀.ι (p'' (V₁.ι (pullback.snd j_new p₁ q))) ∉ K := by
      rw [← h1]
      exact (Scheme.Opens.opensRange_ι (complOpen hK)).le ⟨pullback.fst j_new p₁ q, rfl⟩
    have hmem : p'' (V₁.ι (pullback.snd j_new p₁ q)) ∈ Set.range j₀ :=
      (Scheme.Opens.opensRange_ι (complOpen (hK.preimage U₀.ι.continuous))).ge hnotK
    obtain ⟨w, hw⟩ := hmem
    exact ⟨w, by change U₀.ι (j₀ w) = (complOpen hK).ι (pullback.fst j_new p₁ q); rw [hw, ← h1]⟩
  let fW₀ : Pb ⟶ (complOpen (hK.preimage U₀.ι.continuous)).toScheme :=
    IsOpenImmersion.lift (j₀ ≫ U₀.ι) (pullback.fst j_new p₁ ≫ (complOpen hK).ι) hPb_U₀
  have hfW₀_fac : fW₀ ≫ j₀ ≫ U₀.ι = pullback.fst j_new p₁ ≫ (complOpen hK).ι :=
    IsOpenImmersion.lift_fac (j₀ ≫ U₀.ι) (pullback.fst j_new p₁ ≫ (complOpen hK).ι) hPb_U₀
  have hPb_cond : fW₀ ≫ j₀ = pullback.snd j_new p₁ ≫ V₁.ι ≫ p'' := by
    rw [← cancel_mono U₀.ι, Category.assoc, hfW₀_fac, ← hj_new_fac, ← Category.assoc,
      pullback.condition, Category.assoc, hp₁_fac, Category.assoc, Category.assoc]
  let eE : Pb ⟶ E := pullback.lift fW₀ (pullback.snd j_new p₁ ≫ V₁.ι) hPb_cond
  have heE_fst : eE ≫ pullback.fst j₀ p'' = fW₀ := pullback.lift_fst _ _ _
  have heE_snd : eE ≫ jE = pullback.snd j_new p₁ ≫ V₁.ι := pullback.lift_snd _ _ _
  have heE_range : Set.range eE ⊆ Set.range (complOpen hL).ι := by
    rintro _ ⟨q, rfl⟩
    have hmem : eE q ∉ L := by
      rw [← hjE_pre_L]
      have h1 : jE (eE q) = V₁.ι (pullback.snd j_new p₁ q) :=
        congrArg (fun g : Pb ⟶ V'' ↦ g q) heE_snd
      have hv : V₁.ι (pullback.snd j_new p₁ q) ∈ V₁ :=
        (Scheme.Opens.opensRange_ι V₁).le ⟨pullback.snd j_new p₁ q, rfl⟩
      exact fun hLbar ↦ hv (Or.inl (h1 ▸ hLbar))
    exact (Scheme.Opens.opensRange_ι (complOpen hL)).ge hmem
  let e : Pb ⟶ (complOpen hL).toScheme := IsOpenImmersion.lift (complOpen hL).ι eE heE_range
  have he_fac : e ≫ (complOpen hL).ι = eE := IsOpenImmersion.lift_fac (complOpen hL).ι eE heE_range
  refine ⟨U_new, hK_le, hη_U_new, V₁, hx'_V₁, p₁, hp₁_fac, hDist_new, e, ?_, ?_⟩
  · rw [← Category.assoc, he_fac, heE_snd]
  · rw [← Category.assoc, he_fac, ← Category.assoc, ← Category.assoc, heE_fst, Category.assoc,
      hfW₀_fac]

end

end HigherToposTheory.NisnevichDistinguishedSquare
